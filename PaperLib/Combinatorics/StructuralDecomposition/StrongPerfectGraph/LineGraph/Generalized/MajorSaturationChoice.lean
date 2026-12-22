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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.OvershadowedAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.NondegenerateChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.SixVertices
import Mathlib.Tactic.TypeStar

/-!
# Major vertices saturate a line graph formed by rungs

Let `S` be a `J`-strip system in a Berge graph with no balanced skew partition and no overshadowed
appearance, and let a choice of rungs form `L(H)`. Let `Y'` be an anticonnected set of major
vertices and `X` the set of vertices complete to `Y'`. This file shows that the edges of `H` whose
vertices lie in `X` saturate `H`. It uses the results on major vertices of line graphs and on
overshadowed appearances.

## Main results

* `saturatesLineGraph_of_major_anticomponent`: the saturation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no balanced skew partition and no overshadowed appearance of `J`, and let
the rungs `R` of a `J`-strip system form `L(H)`. If `Y'` is anticonnected, every vertex of `Y'` is
major for `L(H)`, and `X` is the set of vertices complete to `Y'`, then the edges of `H` whose
images lie in `X` saturate `H`. -/
theorem saturatesLineGraph_of_major_anticomponent
    {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V)
    (hS : IsJStripSystem G J S N)
    (n₀ : ℕ) (H₀ : SimpleGraph (Fin n₀)) (R₀ : U → U → List V)
    (hR₀ : FormsLineGraph G J S N R₀ H₀)
    (hNoBalancedSkew : ¬ AdmitsBalancedSkewPartition G)
    (hNoOvershadowed :
      (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∨
        Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3))) →
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
          IsAppearance G J H K ∧ IsOvershadowedAppearance G H K φ)
    (hDegenerate : DegenerateAppearance J H₀ →
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
        IsJEnlargement J J' ∧ Appears Gᶜ J')
    (YPrime : Set V) (hYPrime : AnticonnectedSet G YPrime)
    (X : Set V) (hX : X = {x : V | VertexComplete G x YPrime})
    (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V)
    (hR : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce
      (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}))
    (hMajor : ∀ y ∈ YPrime,
      MajorForLineGraph G H
        (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}) φ y) :
    SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ X} := by
  classical
  let K : Set V :=
    ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}
  by_contra hnotsat
  have hnotsatVC : ¬ SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        VertexComplete G (↑(φ ⟨e, he⟩) : V) YPrime} := by
    simpa [hX] using hnotsat
  obtain ⟨Jf, ⟨eJ⟩⟩ := exists_iso_fin J
  have hJf : IsKConnected Jf 3 :=
    isKConnected_of_iso eJ hJ
  have hsubf : IsBipartiteSubdivision Jf H :=
    ⟨isSubdivision_of_iso_base eJ hR.2.isBipartiteSubdivision.1, hR.2.isBipartiteSubdivision.2⟩
  have hshape_transport :
      (Nonempty (Jf ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
        Nonempty (Jf ≃g (⊤ : SimpleGraph (Fin 4)))) →
      (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∨
        Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3))) := by
    intro hshape
    rcases hshape with h33 | h4
    · exact Or.inr ⟨eJ.trans h33.some⟩
    · exact Or.inl ⟨eJ.trans h4.some⟩
  have hdeg_transport (hdeg : DegenerateAppearance Jf H) :
      DegenerateAppearance J H := by
    rcases hdeg with ⟨h4, hcycle⟩ | ⟨hnot4, h33, hH33⟩
    · exact Or.inl ⟨⟨eJ.trans h4.some⟩, hcycle⟩
    · exact Or.inr ⟨(fun h4 => hnot4 ⟨eJ.symm.trans h4.some⟩),
        ⟨eJ.trans h33.some⟩, hH33⟩
  have happ_transport {q : ℕ} {A : SimpleGraph (Fin q)} {L : Set V}
      (happ : IsAppearance G Jf A L) : IsAppearance G J A L :=
    ⟨⟨isSubdivision_of_iso_base eJ.symm happ.isBipartiteSubdivision.1,
        happ.isBipartiteSubdivision.2⟩, happ.nonempty_iso⟩
  have happ_compl_transport {q : ℕ} {A : SimpleGraph (Fin q)} {L : Set V}
      (happ : IsAppearance Gᶜ Jf A L) : IsAppearance Gᶜ J A L :=
    ⟨⟨isSubdivision_of_iso_base eJ.symm happ.isBipartiteSubdivision.1,
        happ.isBipartiteSubdivision.2⟩, happ.nonempty_iso⟩
  have henl_transport {m' : ℕ} {J' : SimpleGraph (Fin m')}
      (henl : IsJEnlargement Jf J') : IsJEnlargement J J' := by
    rcases henl with ⟨hconn, T, hproper, q, D, hsub, hiso⟩
    exact ⟨hconn, T, hproper, q, D,
      isSubdivision_of_iso_base eJ.symm hsub, hiso⟩
  have hdeg_old
      (hshape : Nonempty (Jf ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
        Nonempty (Jf ≃g (⊤ : SimpleGraph (Fin 4))))
      (hdeg : DegenerateAppearance Jf H) : DegenerateAppearance J H₀ := by
    have hshapeJ := hshape_transport hshape
    have hdegJ := hdeg_transport hdeg
    by_contra hnd₀
    have hndStrip : NondegenerateStripSystem G J S N :=
      ⟨n₀, H₀, R₀, hR₀, hnd₀⟩
    have hnoover : ¬ ∃ (q : ℕ) (A : SimpleGraph (Fin q)) (L : Set V)
        (ψ : A.lineGraph ≃g G.induce L),
          IsAppearance G J A L ∧ IsOvershadowedAppearance G A L ψ :=
      hNoOvershadowed hshapeJ
    have hndH := nondegenerateAppearance_of_formsLineGraph
      G hG J hJ S N hS hndStrip hnoover n H R hR
    exact hndH hdegJ
  have hcases := majorAttachmentOutcome_of_not_saturates
    G hG (Nat.card U) Jf hJf n H K hsubf φ YPrime hYPrime hMajor hnotsatVC
  rcases hcases with h₁ | h₂ | h₃ | h₄ | h₅
  · rcases h₁ with ⟨hshape, q, A, L, ψ, happ, hover⟩
    exact hNoOvershadowed (hshape_transport hshape)
      ⟨q, A, L, ψ, happ_transport happ, hover⟩
  · rcases h₂ with ⟨hshape, hdeg, q, A, L, ψ, happ, hover⟩
    obtain ⟨hJ33, hnoenl⟩ := hDegenerate (hdeg_old hshape hdeg)
    rcases enlargement_or_balancedSkewPartition_of_overshadowed Gᶜ
        hG.compl J hJ A L ψ
        (happ_compl_transport happ) hover with henl | hbsp
    · rcases henl with ⟨m', J', hJ', q', A', L', happ', hnd'⟩
      exact hnoenl ⟨m', J', hJ', q', A', L', happ'⟩
    · exact hNoBalancedSkew
        (admitsBalancedSkewPartition_compl.mp hbsp)
  · rcases h₃ with ⟨hJf33, hdeg, m', J', henl, happ⟩
    obtain ⟨hJ33, hnoenl⟩ := hDegenerate
      (hdeg_old (Or.inl hJf33) hdeg)
    exact hnoenl ⟨m', J', henl_transport henl, happ⟩
  · rcases h₄ with ⟨hJf4, hcard⟩
    have hdeg : DegenerateAppearance Jf H :=
      degenerateAppearance_of_six_vertices Jf H hJf4 hsubf
        (Nat.card_eq_fintype_card.trans hcard)
    obtain ⟨hJ33, hnoenl⟩ := hDegenerate
      (hdeg_old (Or.inr hJf4) hdeg)
    obtain ⟨e4⟩ := hJf4
    obtain ⟨e33⟩ := hJ33
    have hcard' : Fintype.card (Fin 4) = Fintype.card (Fin 3 ⊕ Fin 3) :=
      Fintype.card_congr (e4.symm.trans (eJ.symm.trans e33)).toEquiv
    simp at hcard'
  · rcases h₅ with ⟨hJf4, hdeg, hrest⟩
    obtain ⟨hJ33, hnoenl⟩ := hDegenerate
      (hdeg_old (Or.inr hJf4) hdeg)
    obtain ⟨e4⟩ := hJf4
    obtain ⟨e33⟩ := hJ33
    have hcard' : Fintype.card (Fin 4) = Fintype.card (Fin 3 ⊕ Fin 3) :=
      Fintype.card_congr (e4.symm.trans (eJ.symm.trans e33)).toEquiv
    simp at hcard'

end PaperLib.PerfectGraph
