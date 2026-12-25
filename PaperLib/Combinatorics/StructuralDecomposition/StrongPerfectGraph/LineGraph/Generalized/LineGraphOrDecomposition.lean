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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.AttachmentsInEndSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.MajorSaturation
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.NoMajorVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.StripSide
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.OvershadowedAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.LocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.EnlargementRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.FromAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.MaximalEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.NondegenerateChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import Mathlib.Tactic.TypeStar

/-!
# Berge graphs containing a large line graph

This file proves the main result about appearances of line graphs. Let `L(H₀)` be an appearance in a
Berge graph `G` of a 3-connected graph `J`, and suppose no `J`-enlargement has a nondegenerate
appearance in `G`. If `L(H₀)` is degenerate, suppose also that `H₀` and `J` are both `K₃,₃` and that
no `J`-enlargement appears in `Gᶜ`. Then `G` is `L(H₀)`, or `G` has a proper 2-join or a balanced
skew partition.

The proof enlarges the strip system of the appearance to a maximal one. Suppose `G` has no balanced
skew partition. Then no vertex is major for this strip system, so every component outside it
attaches inside a single strip. If the strips with these components are only the rungs of the
appearance, then `G` is `L(H₀)`. Otherwise some strip with its components gives one side of a proper
2-join or a balanced skew partition.

## Main results

* `lineGraph_or_proper2Join_or_balancedSkewPartition`: under these hypotheses, `G` is isomorphic to
  `L(H₀)`, or `H₀` is not `K₃,₃` and `G` has a proper 2-join, or `G` has a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let the rungs `R` of a strip system form `L(H₀)`. If the ends of some rung are different, then
`H₀` is not `K₃,₃`. The branch of this rung has an interior vertex, but all vertices of `K₃,₃` are
branch-vertices. -/
private theorem isEmpty_iso_k33_of_disjoint_ends {U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} {H₀ : SimpleGraph W} {S : U → U → Set V}
    {N : U → Set V} {R : U → U → List V} (hJ : J.IsVertexConnected 3) (hS : IsJStripSystem G J S N)
    (hF : FormsLineGraph G J S N R H₀) {b₁ b₂ : U} (hb : J.Adj b₁ b₂)
    (hdisj : Disjoint (N b₁ ∩ {x | x ∈ R b₁ b₂}) (N b₂ ∩ {x | x ∈ R b₁ b₂})) :
    IsEmpty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨φ⟩ := hF.isAppearance.nonempty_iso
  obtain ⟨_, B, hB⟩ := exists_branch_dictionary hJ hS hF φ
  obtain ⟨s, t, hp, hs, ht⟩ := (hF.isUVRung b₁ b₂ hb).exists_isPathFrom
  have hsR := hp.ends_mem.1
  have hpos := hp.one_le_pathLength_of_ends_ne fun h =>
    Set.disjoint_left.mp hdisj ⟨(hs s hsR).mpr rfl, hsR⟩ ⟨(ht s hsR).mpr h, hsR⟩
  have hlen := hB.pathLength_eq hb
  have hB3 : 3 ≤ (B b₁ b₂).length := by
    simp only [pathLength] at hlen hpos
    omega
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (interior_ne_nil hB3)
  exact (hB.isBranch hb).notMem_branchVertices w hw (mem_branchVertices_iff.mpr
    ((Nat.card_congr (e.mapNeighborSet w)).trans (ncard_neighborSet_k33 _)).ge)

/-- Let `G` be Berge and let `L(H₀)` be an appearance in `G` of a 3-connected graph `J`, where no
`J`-enlargement has a nondegenerate appearance in `G`. Suppose also that if the appearance is
degenerate then `H₀` and `J` are `K₃,₃` and no `J`-enlargement appears in `Gᶜ`. Then `G` is
isomorphic to `L(H₀)`, or `H₀` is not `K₃,₃` and `G` admits a proper 2-join, or `G` admits a
balanced skew partition. This is statement 8.6 of Chudnovsky, Robertson, Seymour and Thomas (2006),
which is announced there as statement 5.4. -/
theorem lineGraph_or_proper2Join_or_balancedSkewPartition [Finite V] {U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : J.IsVertexConnected 3)
    (hnoenl : ¬ HasNondegenerateEnlargement G J)
    (n : ℕ) (H₀ : SimpleGraph (Fin n)) (K₀ : Set V)
    (happ : IsAppearance G J H₀ K₀)
    (hdeg : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ Appears Gᶜ J') :
    Nonempty (G ≃g H₀.lineGraph) ∨
    (¬ Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ AdmitsProper2Join G) ∨
    AdmitsBalancedSkewPartition G := by
  by_contra! hgoal
  obtain ⟨hline, hjoin, hskew⟩ := hgoal
  have hnoover : ¬ HasOvershadowedAppearance G J := fun h =>
    (enlargement_or_balancedSkewPartition_of_overshadowed hG hJ h).elim hnoenl hskew
  -- take a maximal strip system, and rungs in it that form `L(H₀)`
  obtain ⟨S₀, N₀, R, hS₀, hF₀, -, -⟩ := happ.exists_stripSystem
  obtain ⟨S, N, hS, hE, hmax⟩ := hS₀.exists_maximal_enlargement
  have hF := formsLineGraph_of_enlarges hJ hS₀ hS hE hF₀
  -- if some choice of rungs is degenerate, then so is the appearance `L(H₀)`
  have hdeg' : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (R' : U → U → List V),
      FormsLineGraph G J S N R' H → DegenerateAppearance J H → DegenerateAppearance J H₀ :=
    fun m H R' hF' h => by_contra fun h₀ => nondegenerateAppearance_of_formsLineGraph hG hJ hS
      ⟨n, H₀, R, hF, h₀⟩ hnoover hF' h
  have hlocal := localForStripSystem_attachments_of_no_major G hG J hJ S N hS hmax hnoenl fun h₄ =>
    ⟨⟨n, H₀, R, hF, fun h => not_nonempty_iso_top_four_of_iso_k33 (hdeg h).2.1 h₄⟩, hnoover⟩
  have hmajor := not_majorForStripSystem hG hJ hS hskew hlocal
    (fun Y hY hYm => saturatesStripSystem_of_anticonnected_major hG hJ hS hskew hnoover
      (fun m H R' hF' h => (hdeg (hdeg' m H R' hF' h)).2) hY hYm) hF fun h => (hdeg h).2.1
  -- so every component outside the strip system attaches inside a single strip
  have hstrips : AttachesToStrips G J S := by
    intro F hFc hFne
    have hnot : ∀ v, ¬ attachments G F (stripSystemVertices J S) ⊆ N v := fun v hv =>
      hskew (balancedSkewPartition_of_attachments_subset_N hG hJ hS hFc hFne hv)
    rcases hlocal F hFc.subset hFc.connectedSet fun f _ => hmajor f with ⟨v, hv⟩ | ⟨u, v, huv, hsub⟩
    · exact absurd hv (hnot v)
    · exact ⟨u, v, huv, Set.ne_empty_iff_nonempty.mp fun h => hnot u (h ▸ Set.empty_subset _),
        hsub⟩
  by_cases hall : ∀ b₁ b₂, J.Adj b₁ b₂ → {x | x ∈ R b₁ b₂} = stripSide G J S b₁ b₂
  · -- the rungs contain all vertices of `G`
    obtain ⟨φ⟩ := hF.isAppearance.nonempty_iso
    have huniv : rungUnion J R = Set.univ := Set.eq_univ_of_forall fun x => by
      obtain ⟨b₁, b₂, hb, hx⟩ := hstrips.exists_mem_stripSide x
      exact mem_rungUnion.mpr ⟨b₁, b₂, hb, (hall b₁ b₂ hb).superset hx⟩
    rw [huniv] at φ
    exact hline.false (SimpleGraph.induceUnivIso G |>.symm.trans φ.symm)
  · push Not at hall
    obtain ⟨b₁, b₂, hb, hne⟩ := hall
    have hRb := hF.isUVRung b₁ b₂ hb
    by_cases hdisj : Disjoint (N b₁ ∩ stripSide G J S b₁ b₂) (N b₂ ∩ stripSide G J S b₁ b₂)
    · have hsub := fun u => Set.inter_subset_inter_right (N u) hRb.subset_stripSide
      exact hjoin (isEmpty_iso_k33_of_disjoint_ends hJ hS hF hb (hdisj.mono (hsub b₁) (hsub b₂)))
        ⟨_, _, _, _, _, _, isProper2Join_stripSide hJ hS hstrips hRb hne hdisj⟩
    · exact hskew (balancedSkewPartition_of_not_disjoint_ends hG hJ hS hstrips hRb hne hdisj)

end PaperLib.PerfectGraph
