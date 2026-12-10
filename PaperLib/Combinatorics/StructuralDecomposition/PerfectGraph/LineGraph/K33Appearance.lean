/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MaximalAppearance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.K33OrK4Subdivision
import Mathlib.Tactic.TypeStar

/-!
# Induced line graphs of `K₃,₃`

If a Berge graph contains the line graph of `K₃,₃` as an induced subgraph, then it is that line
graph, or it or its complement contains a nondegenerate appearance of `K₄`, or it admits a balanced
skew partition.

## Main results

* `k33_lineGraph_or_k4_appearance_or_balancedSkewPartition`: the outcomes for an induced line graph
  of `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- If `Gx` contains no nondegenerate appearance of `K₄`, then no enlargement of `K₃,₃` appears in
`Gx`. -/
private theorem no_k33_enlargement_of_no_k4_appearance [Finite V]
    {J₆ : SimpleGraph (Fin 6)} (e6 : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J₆)
    (Gx : SimpleGraph V)
    (hno : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ∧
        ∃ K' : Set V, Nonempty (H.lineGraph ≃g Gx.induce K')) :
    ¬ ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')), IsJEnlargement J₆ J' ∧ Appears Gx J' := by
  have := Fintype.ofFinite V
  classical
  rintro ⟨m', J', ⟨hJ'3, S, hSne, nD, Dg, hDsub, ⟨φD⟩⟩, n', H', K', ⟨hsubJ', hbip'⟩, ⟨φ'⟩⟩
  have hc3 : CyclicallyThreeConnected H' := ⟨m', J', hJ'3, hsubJ'⟩
  rcases k33_or_k4Subdivision_or_nondegenerate_subgraph H' hbip' hc3 with
      ⟨eH⟩ | hsub4 | ⟨Ssub, hsubK4, hnondeg⟩
  · -- `H' = K₃,₃`: an edge count.
    have h1 : J'.edgeSet.ncard ≤ H'.edgeSet.ncard :=
      edgeSet_ncard_le_of_isSubdivision J' H' hsubJ'
    have h2 : H'.edgeSet.ncard = (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard := by
      simpa only [Nat.card_coe_set_eq] using Nat.card_congr eH.some.mapEdgeSet
    have h3 : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = J₆.edgeSet.ncard := by
      simpa only [Nat.card_coe_set_eq] using Nat.card_congr e6.mapEdgeSet
    have h4 : J₆.edgeSet.ncard ≤ Dg.edgeSet.ncard :=
      edgeSet_ncard_le_of_isSubdivision J₆ Dg hDsub
    have h5 : Dg.edgeSet.ncard < J'.edgeSet.ncard :=
      edgeSet_ncard_lt_of_ne_top J' hJ'3 S hSne Dg φD
    omega
  · -- `H'` is a subdivision of `K₄`: the branch-vertices pin `|V(J')|` to `≤ 4`.
    obtain ⟨ι', T', hι', htrack', hlen', -, hdisj', hnew', -, -⟩ := hsubJ'
    obtain ⟨ι4, T4, hι4, htrack4, -, hrev4, hdisj4, -, hcover4, hedges4⟩ := hsub4
    have hdeg' : ∀ u : Fin m', 3 ≤ (J'.neighborSet u).ncard :=
      three_le_degree_of_three_connected J' hJ'3
    have hA : Set.range ι' ⊆ branchVertices H' :=
      range_subset_branchVertices hι' htrack' hlen' hdisj' hnew' hdeg'
    have hB : branchVertices H' ⊆ Set.range ι4 :=
      branchVertices_subset_range htrack4 hrev4 hdisj4 hcover4 hedges4
    have hcardA : (Set.range ι').ncard = m' := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hι', Set.ncard_univ]; simp
    have hcardB : (Set.range ι4).ncard = 4 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hι4, Set.ncard_univ]; simp
    have hle : m' ≤ 4 := by
      have := Set.ncard_le_ncard (hA.trans hB) (Set.toFinite _)
      omega
    obtain ⟨ιD, _, hιD, -, -, -, -, -, -, -⟩ := hDsub
    have h6 : 6 ≤ nD := by simpa using Fintype.card_le_of_injective ιD hιD
    have hSD : Nat.card ↥S.verts = nD := by simpa using Nat.card_congr φD.toEquiv
    have hSle : S.verts.ncard ≤ m' := by
      have h1 := Set.ncard_le_ncard (Set.subset_univ S.verts) (Set.toFinite _)
      rw [Set.ncard_univ] at h1
      simpa using h1
    rw [Nat.card_coe_set_eq] at hSD
    omega
  · -- A nondegenerate `K₄`-subdivision inside `H'`, hence inside `Gx`.
    have : Fintype ↥Ssub.verts := Fintype.ofFinite _
    obtain ⟨K'', -, ⟨θ⟩⟩ := exists_lineGraph_iso_induce_of_subgraph φ' Ssub
    obtain ⟨H'', ⟨ψ⟩⟩ : ∃ H'' : SimpleGraph (Fin (Fintype.card ↥Ssub.verts)),
        Nonempty (Ssub.coe ≃g H'') := ⟨_, ⟨Ssub.coe.overFinIso rfl⟩⟩
    refine hno ⟨_, H'', ⟨isSubdivision_of_iso ψ hsubK4, ?_⟩, ?_, K'', ⟨ψ.lineGraph.symm.trans θ⟩⟩
    · exact SimpleGraph.Colorable.of_hom ψ.symm.toHom
        (SimpleGraph.Colorable.of_hom (subgraphCopy Ssub).toHom hbip')
    · intro hd
      rcases hd with ⟨-, hdk⟩ | ⟨hnk, -, -⟩
      · exact hnondeg (Or.inl ⟨⟨SimpleGraph.Iso.refl⟩,
          degenerateK4Appearance_of_iso ψ.symm hdk⟩)
      · exact hnk ⟨SimpleGraph.Iso.refl⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and contain the line graph of `K₃,₃` as an induced subgraph. Then `G` is
isomorphic to that line graph, or `G` or its complement contains the line graph of a bipartite
subdivision of `K₄` that is nondegenerate, or `G` admits a balanced skew partition. This is
statement 5.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem k33_lineGraph_or_k4_appearance_or_balancedSkewPartition [Finite V] (G : SimpleGraph V) (hG
    : IsBerge G) (K : Set V)
    (hK : Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    Nonempty (G ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) ∨
    (∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ∧
      ((∃ K' : Set V, Nonempty (H.lineGraph ≃g G.induce K')) ∨
       (∃ K' : Set V, Nonempty (H.lineGraph ≃g Gᶜ.induce K')))) ∨
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  by_cases hmid : (∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ∧
      ((∃ K' : Set V, Nonempty (H.lineGraph ≃g G.induce K')) ∨
       (∃ K' : Set V, Nonempty (H.lineGraph ≃g Gᶜ.induce K'))))
  · exact Or.inr (Or.inl hmid)
  have hnoG : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ∧
      ∃ K' : Set V, Nonempty (H.lineGraph ≃g G.induce K') := by
    rintro ⟨n, H, h1, h2, h3⟩
    exact hmid ⟨n, H, h1, h2, Or.inl h3⟩
  have hnoGc : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ∧
      ∃ K' : Set V, Nonempty (H.lineGraph ≃g Gᶜ.induce K') := by
    rintro ⟨n, H, h1, h2, h3⟩
    exact hmid ⟨n, H, h1, h2, Or.inr h3⟩
  have hc6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
  obtain ⟨J₆, ⟨e6⟩⟩ : ∃ J : SimpleGraph (Fin 6),
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)) ≃g J) :=
    ⟨_, ⟨(completeBipartiteGraph (Fin 3) (Fin 3)).overFinIso hc6⟩⟩
  have hJ₆3 : IsKConnected J₆ 3 := isKConnected_of_iso e6 k33_three_connected
  have hbip6 : J₆.IsBipartite := SimpleGraph.Colorable.of_hom e6.symm.toHom k33_bipartite
  have happ6 : IsAppearance G J₆ J₆ K :=
    ⟨⟨isSubdivision_self J₆, hbip6⟩, ⟨(e6.lineGraph).symm.trans hK.some⟩⟩
  have hres := eq_lineGraph_or_proper2Join_or_balancedSkewPartition_of_no_enlargement G hG 6 J₆ hJ₆3
    (by
      rintro ⟨m', J', henl, n', H', K', happ', -⟩
      exact no_k33_enlargement_of_no_k4_appearance e6 G hnoG ⟨m', J', henl, n', H', K', happ'⟩)
    6 J₆ K happ6
    (fun _ => ⟨⟨e6.symm⟩, ⟨e6.symm⟩, no_k33_enlargement_of_no_k4_appearance e6 Gᶜ hnoGc⟩)
  rcases hres with ⟨eG⟩ | ⟨hne, -⟩ | hskew
  · exact Or.inl ⟨eG.some.trans (e6.lineGraph).symm⟩
  · exact absurd ⟨e6.symm⟩ hne
  · exact Or.inr (Or.inr hskew)

end PaperLib.PerfectGraph
