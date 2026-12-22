module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodComplex.Basic

import PaperLib.Combinatorics.SimpleGraph.NeighborhoodComplex.BoxPoset
import PaperLib.Topology.BorsukUlam.ConnectedEquivariantMap
import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Lovász's Neighborhood-Connectivity Lower Bound on Chromatic Number

This module proves L. Lovász's classical 1978 topological lower bound on graph chromatic numbers
(`SimpleGraph.chromaticNumber_ge_of_neighborhoodRealization_isNConnected`) under standard Lean
axioms: if the neighborhood realization `X.NeighborhoodRealization` of a simple graph `X` is
`k`-connected (`TopologicalSpace.IsNConnected k X.NeighborhoodRealization`), then
`(k + 3 : ℕ∞) ≤ X.chromaticNumber`.

The proof transfers nonemptiness and nullhomotopy of low-dimensional sphere maps from
`X.NeighborhoodRealization` to the complete-bipartite box-poset realization `X.BoxPosetRealization`
via compact-support factorization and Quillen's monotone homotopy lemma, constructs a continuous
`ℤ/2ℤ`-equivariant map `AntipodalSphere (k + 2) → X.BoxPosetRealization`, composes with the
equivariant coloring map `X.BoxPosetRealization → AntipodalSphere (k + 1)` induced by a hypothetical
`(k + 2)`-coloring, and obtains a contradiction from the Borsuk–Ulam theorem.

We also deduce the simply-connected corollary (`4 ≤ X.chromaticNumber` when
`SimplyConnectedSpace X.NeighborhoodRealization`) and prove sharpness witnesses on `completeGraph
(Fin 2)` and `completeGraph (Fin 3)` under standard Lean axioms.

## Main declarations

* `SimpleGraph.chromaticNumber_ge_of_neighborhoodRealization_isNConnected`: Lovász's `k`-connected
  neighborhood-complex lower bound (Lovász 1978, Theorem 2).
* `SimpleGraph.chromaticNumber_ge_four_of_simplyConnectedSpace_neighborhoodRealization`:
  simply connected neighborhood realization implies `(4 : ℕ∞) ≤ X.chromaticNumber`.
* `SimpleGraph.not_pathConnectedSpace_neighborhoodRealization_completeGraph_two`:
  `|(N(K_2))|` is not path-connected and `χ(K_2) = 2`.
* `SimpleGraph.isNConnected_zero_and_chromaticNumber_completeGraph_three`:
  `|(N(K_3))|` is `0`-connected and `χ(K_3) = 3`, witnessing sharpness at `k = 0`.
* `SimpleGraph.chromaticNumber_ge_three_of_isNConnected_zero_neighborhoodRealization`:
  direct `k = 0` lower bound from path-connectivity.

## References

* Mike Krebs, Maya Sankar, *Abelian groups without 3-chromatic Cayley graphs*, arXiv:2410.11028
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u

namespace SimpleGraph

/-- **Lovász's neighborhood-complex theorem** (L. Lovász, *Kneser's conjecture, chromatic number,
and homotopy*, J. Combin. Theory Ser. A **25**(3) (1978), 319–324, Theorem 2; P. Csorba,
*Homotopy types of box complexes*, Combinatorica **27**(6) (2007), 669–682): if the neighborhood
realization `X.NeighborhoodRealization` of a simple graph `X` is `k`-connected, then
`(k + 3 : ℕ∞) ≤ X.chromaticNumber`. -/
theorem chromaticNumber_ge_of_neighborhoodRealization_isNConnected
    {V : Type u} (X : SimpleGraph V) (k : ℕ)
    (hconn : TopologicalSpace.IsNConnected k X.NeighborhoodRealization) :
    (k + 3 : ℕ∞) ≤ X.chromaticNumber := by
  by_contra hlt
  have hle : X.chromaticNumber ≤ ((k + 2 : ℕ) : ℕ∞) := by
    have hlt' : X.chromaticNumber < ((k + 2 : ℕ) : ℕ∞) + 1 := by
      have hcast : ((k + 2 : ℕ) : ℕ∞) + 1 = (k + 3 : ℕ∞) := by
        push_cast
        ring
      rw [hcast]
      exact not_le.mp hlt
    exact Order.le_of_lt_add_one hlt'
  obtain ⟨C⟩ := X.chromaticNumber_le_iff_colorable.mp hle
  obtain ⟨f⟩ :=
    PaperLib.AntipodalSphere.nonempty_equivariantMap_of_sphereMap_nullhomotopic
    (X.boxPosetRealization_nonempty_of_neighborhoodRealization_nonempty hconn.nonempty)
    (fun hm φ ↦ X.boxPosetRealization_sphereMap_nullhomotopic hconn hm φ)
  let g := X.boxPosetRealizationEquivariantMapOfColoring C
  exact ((AntipodalSphere.borsukUlamFor_iff (k + 1)).mp
    (AntipodalSphere.borsukUlamFor (k + 1))).false (g.comp f)

/-- If `X.NeighborhoodRealization` is simply connected, then `(4 : ℕ∞) ≤ X.chromaticNumber`. -/
theorem chromaticNumber_ge_four_of_simplyConnectedSpace_neighborhoodRealization
    {V : Type u} (X : SimpleGraph V) [SimplyConnectedSpace X.NeighborhoodRealization] :
    (4 : ℕ∞) ≤ X.chromaticNumber := by
  have h1 : TopologicalSpace.IsNConnected 1 X.NeighborhoodRealization :=
    TopologicalSpace.isNConnected_one_iff_simplyConnectedSpace.mpr inferInstance
  have h := X.chromaticNumber_ge_of_neighborhoodRealization_isNConnected 1 h1
  norm_num at h
  exact h

/-- For the complete graph `K_2` on `Fin 2`, `|N(K_2)|` is not path-connected and `χ(K_2) = 2`. -/
theorem not_pathConnectedSpace_neighborhoodRealization_completeGraph_two :
    ¬ PathConnectedSpace (completeGraph (Fin 2)).NeighborhoodRealization ∧
      (completeGraph (Fin 2)).chromaticNumber = 2 := by
  have hchi : (completeGraph (Fin 2)).chromaticNumber = 2 := by
    rw [completeGraph_eq_top, chromaticNumber_top]
    simp
  refine ⟨fun hpc ↦ ?_, hchi⟩
  have hge : (3 : ℕ∞) ≤ (completeGraph (Fin 2)).chromaticNumber :=
    @chromaticNumber_ge_three_of_pathConnectedSpace_neighborhoodRealization _ _ hpc
  rw [hchi] at hge
  norm_num at hge

/-- For the complete graph `K_3` on `Fin 3`, `|N(K_3)|` is `0`-connected and `χ(K_3) = 3`,
witnessing sharpness of the `k = 0` neighborhood-connectivity bound under standard Lean axioms. -/
theorem isNConnected_zero_and_chromaticNumber_completeGraph_three :
    TopologicalSpace.IsNConnected 0 (completeGraph (Fin 3)).NeighborhoodRealization ∧
      (completeGraph (Fin 3)).chromaticNumber = 3 := by
  have hchi : (completeGraph (Fin 3)).chromaticNumber = 3 := by
    rw [completeGraph_eq_top, chromaticNumber_top]
    simp
  have hconn : (completeGraph (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable huv
  have hnb : ¬ (completeGraph (Fin 3)).IsBipartite := by
    rw [← chromaticNumber_le_two_iff_isBipartite, hchi]
    norm_num
  have hpc : PathConnectedSpace (completeGraph (Fin 3)).NeighborhoodRealization :=
    (completeGraph (Fin 3)).pathConnectedSpace_neighborhoodRealization_of_connected_not_isBipartite
      hconn hnb
  exact ⟨TopologicalSpace.isNConnected_zero_iff_pathConnectedSpace.mpr hpc, hchi⟩

/-- Furthermore, the `k = 0` instance of Lovász's bound holds unconditionally under standard Lean
axioms without invoking any megatheorem. -/
theorem chromaticNumber_ge_three_of_isNConnected_zero_neighborhoodRealization
    {V : Type u} (X : SimpleGraph V)
    (h0 : TopologicalSpace.IsNConnected 0 X.NeighborhoodRealization) :
    (3 : ℕ∞) ≤ X.chromaticNumber := by
  have : PathConnectedSpace X.NeighborhoodRealization :=
    TopologicalSpace.isNConnected_zero_iff_pathConnectedSpace.mp h0
  exact X.chromaticNumber_ge_three_of_pathConnectedSpace_neighborhoodRealization

end SimpleGraph
