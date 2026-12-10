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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.K33OrK4Subdivision
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# No `K₄`-enlargement appears

Suppose every appearance of `K₄` in a graph is degenerate and no induced subgraph is the line graph
of `K₃,₃`. An appearance of a `K₄`-enlargement `L(H₀)` would give, by the result on `K₃,₃` and `K₄`
subdivisions, either `H₀ = K₃,₃` or a nondegenerate appearance of `K₄`. This file proves that no
`K₄`-enlargement appears.

## Main results

* `no_k4_enlargement_appears`: no `K₄`-enlargement appears

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- If every appearance of `K₄` in `Gx` is degenerate and no induced subgraph of `Gx` is isomorphic
to the line graph of `K₃,₃`, then no `K₄`-enlargement appears in `Gx`. -/
theorem no_k4_enlargement_appears (Gx : SimpleGraph V)
    (hdeg : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g Gx.induce K)) :
    ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ Appears Gx J' := by
  classical
  rintro ⟨m', J', ⟨hJ'3, S, hSne, nD, Dg, hDsub, ⟨φD⟩⟩, n', H', K', hsub', φ'⟩
  obtain ⟨hsubJ', hbip'⟩ := hsub'
  obtain ⟨φ'⟩ := φ'
  have hc3 : CyclicallyThreeConnected H' := ⟨m', J', hJ'3, hsubJ'⟩
  rcases k33_or_k4Subdivision_or_nondegenerate_subgraph H' hbip' hc3 with
    heH | hsub4 | ⟨Ssub, hsubK4, hnondeg⟩
  · -- (a) `H' = K₃,₃`: then `L(K₃,₃)` is an induced subgraph of `Gx`.
    obtain ⟨eH⟩ := heH
    exact hnoL33 ⟨K', ⟨(eH.lineGraph).symm.trans φ'⟩⟩
  · -- (b) `H'` is a subdivision of `K₄`: the branch-vertices pin `|V(J')|` to `4`.
    obtain ⟨ι', T', hι', htrack', hlen', hrev', hdisj', hnew', hcover', hedges'⟩ := hsubJ'
    obtain ⟨ι4, T4, hι4, htrack4, hlen4, hrev4, hdisj4, hnew4, hcover4, hedges4⟩ := hsub4
    have hdeg' : ∀ u : Fin m', 3 ≤ (J'.neighborSet u).ncard :=
      three_le_degree_of_three_connected J' hJ'3
    have hA : Set.range ι' ⊆ branchVertices H' :=
      range_subset_branchVertices hι' htrack' hlen' hdisj' hnew' hdeg'
    have hB : branchVertices H' ⊆ Set.range ι4 :=
      branchVertices_subset_range htrack4 hrev4 hdisj4 hcover4 hedges4
    have hcardA : (Set.range ι').ncard = m' := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hι', Set.ncard_univ]
      simp
    have hcardB : (Set.range ι4).ncard = 4 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hι4, Set.ncard_univ]
      simp
    have hle : m' ≤ 4 := by
      have := Set.ncard_le_ncard (hA.trans hB) (Set.toFinite _)
      omega
    have hgt : 3 < m' := by simpa using hJ'3.1
    obtain rfl : m' = 4 := by omega
    -- `|E(K₄)| ≤ |E(D)| < |E(J')| ≤ |E(K₄)|`.
    have h1 : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard ≤ Dg.edgeSet.ncard :=
      edgeSet_ncard_le_of_isSubdivision (⊤ : SimpleGraph (Fin 4)) Dg hDsub
    have h2 : Dg.edgeSet.ncard < J'.edgeSet.ncard :=
      edgeSet_ncard_lt_of_ne_top J' hJ'3 S hSne Dg φD
    have h3 : J'.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono le_top) (Set.toFinite _)
    omega
  · -- (c) a nondegenerate `K₄`-subdivision inside `H'`, hence an appearance of `K₄` in `Gx`.
    have : Fintype ↥Ssub.verts := Fintype.ofFinite _
    obtain ⟨K'', -, θ⟩ := exists_lineGraph_iso_induce_of_subgraph φ' Ssub
    obtain ⟨θ⟩ := θ
    obtain ⟨H'', ψ⟩ : ∃ H'' : SimpleGraph (Fin (Fintype.card ↥Ssub.verts)),
        Nonempty (Ssub.coe ≃g H'') := ⟨_, ⟨Ssub.coe.overFinIso rfl⟩⟩
    obtain ⟨ψ⟩ := ψ
    have happ : IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H'' K'' :=
      ⟨⟨isSubdivision_of_iso ψ hsubK4,
        SimpleGraph.Colorable.of_hom ψ.symm.toHom
          (SimpleGraph.Colorable.of_hom (subgraphCopy Ssub).toHom hbip')⟩,
       ⟨ψ.lineGraph.symm.trans θ⟩⟩
    rcases hdeg _ H'' K'' happ with ⟨-, hdk⟩ | ⟨hnk, -, -⟩
    · exact hnondeg (Or.inl ⟨⟨SimpleGraph.Iso.refl⟩,
        degenerateK4Appearance_of_iso ψ.symm hdk⟩)
    · exact hnk ⟨SimpleGraph.Iso.refl⟩

end PaperLib.PerfectGraph
