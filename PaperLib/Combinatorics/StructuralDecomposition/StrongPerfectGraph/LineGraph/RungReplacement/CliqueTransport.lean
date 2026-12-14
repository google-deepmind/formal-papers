/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import Mathlib.Tactic.TypeStar

/-!
# Moving cliques along an isomorphism

The construction of the new appearance builds the new subdivision on a sum type and then moves it to
`Fin m` by an isomorphism `χ`. The output is stated through the cliques `N_v`, so they must move
with the graph. This file shows that the clique `N_v` of an appearance is unchanged when the
subdivision is renamed by `χ`.

## Main results

* `nset_map`: the cliques move with `χ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V α β : Type*}

/-- The clique `Nv` of an appearance is unchanged when the subdivision is renamed. -/
theorem nset_map {A : SimpleGraph α} {B : SimpleGraph β} (χ : A ≃g B)
    {G : SimpleGraph V} {K : Set V} (φ : A.lineGraph ≃g G.induce K) (z : α) :
    vertexStar G B K ((lineGraphIso χ).symm.trans φ) (χ z) =
        vertexStar G A K φ z := by
  ext x
  constructor
  · rintro ⟨e', he', hinc, rfl⟩
    have heA : Sym2.map χ.symm e' ∈ A.edgeSet :=
      map_mem_edgeSet χ.symm e' he'
    have hmap : Sym2.map χ (Sym2.map χ.symm e') = e' :=
        sym2_map_symm' χ e'
    have hinc' : Sym2.map χ.symm e' ∈ incidentEdges A z := by
      rw [← mem_incidentEdges_map χ z, hmap]
      exact hinc
    refine ⟨Sym2.map χ.symm e', heA, hinc', ?_⟩
    have hb := phi_bridge χ φ (Sym2.map χ.symm e') heA
    rw [show (⟨Sym2.map χ (Sym2.map χ.symm e'),
      map_mem_edgeSet χ (Sym2.map χ.symm e') heA⟩ :
          B.edgeSet)
        = ⟨e', he'⟩ from Subtype.ext hmap] at hb
    exact hb.symm
  · rintro ⟨e, he, hinc, rfl⟩
    refine ⟨Sym2.map χ e, map_mem_edgeSet χ e he,
      (mem_incidentEdges_map χ z e).mpr hinc, ?_⟩
    exact (phi_bridge χ φ e he).symm

end PaperLib.PerfectGraph
