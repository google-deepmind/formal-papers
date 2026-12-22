/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Reliability.RealRoots
public import PaperLib.Combinatorics.Reliability.Substitution

import Mathlib.Topology.MetricSpace.Basic

/-!
# `P₃`-Subdivision Reliability Identity and Root Correspondence

This module establishes the `P₃`-subdivision identity for all-terminal reliability (`G[P₃]`) and
connects `Graph.reliabilityRootSetMulti` and `SimpleGraph.reliabilityRootSetSimple` via
`P₃`-subdivision: the Möbius transformation `q₀ ↦ q₀ / (2 - q₀)` maps
`Graph.reliabilityRootSetMulti` into `SimpleGraph.reliabilityRootSetSimple`, sending density of
`Graph.reliabilityRootSetMulti` in `ℂ` to density of `SimpleGraph.reliabilityRootSetSimple` in `ℂ`
and yielding an affirmative resolution of `SimpleGraph.ReliabilityRootClosureSimpleEqMulti`.

## Main declarations

* `Graph.edgeSubst_pathGraph_three_simple`, `Graph.reliabilityPoly_edgeSubst_pathGraph_three`,
  `Graph.reliability_edgeSubst_pathGraph_three_eq_sum`,
  `Graph.reliability_edgeSubst_pathGraph_three`: simplicity and polynomial, commutative-ring,
  and rational reliability identities for `P₃`-subdivision `G[P₃]`.
* `SimpleGraph.subdivision_mem_reliabilityRootSetSimple_of_mem_multi`:
  for every `q₀ ∈ Graph.reliabilityRootSetMulti`,
  `q₀ / (2 - q₀) ∈ SimpleGraph.reliabilityRootSetSimple`.
* `SimpleGraph.closure_reliabilityRootSetSimple_eq_univ_of_closure_multi`:
  if `closure Graph.reliabilityRootSetMulti = Set.univ`, then
  `closure SimpleGraph.reliabilityRootSetSimple = Set.univ`.
* `SimpleGraph.reliabilityRootClosureSimpleEqMulti_of_closure_multi_eq_univ`:
  if `closure Graph.reliabilityRootSetMulti = Set.univ`, then
  `SimpleGraph.ReliabilityRootClosureSimpleEqMulti`.

## References

* Pjotr Buys, *Density of reliability roots of simple graphs in the unit disk*, arXiv:2604.07541
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph Graph.Reliability

namespace Graph

section Subdivision

variable {α : Type*} {β : Type*}

/-- Subdividing every edge of a loopless multigraph `G` by `P₃` (`pathGraph 3` with endpoints
`0` and `2`) always yields a simple multigraph, even if `G` has parallel edges. -/
theorem edgeSubst_pathGraph_three_simple (G : Graph α β) [G.Loopless]
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst hdir).Simple := by
  refine Graph.edgeSubst_simple G (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3))
    (by decide : (0 : Fin 3) ≠ 2) (Or.inr ?_) src dst hdir
  rw [Graph.ofSimpleGraph_adj_iff, SimpleGraph.pathGraph_adj]
  decide

/-- **Polynomial `P₃`-Subdivision Formula**:
`Rel(G[P₃]; q) = ∑ S ⊆ E(G), [G.restrict S connected] (1 - q)^(|E(G)| + |S|) * (2q)^(|E(G)| - |S|)`.
-/
theorem reliabilityPoly_edgeSubst_pathGraph_three {G : Graph α β} [Finite E(G)]
    (hG : V(G).Nonempty) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst hdir).reliabilityPoly =
      let _ : DecidablePred (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) :=
        Classical.decPred _
      let E₀ : Finset β := (Set.toFinite E(G)).toFinset
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
        (1 - (Polynomial.X : Polynomial ℤ)) ^ (E₀.card + S.card) *
          (2 * (Polynomial.X : Polynomial ℤ)) ^ (E₀.card - S.card) := by
  classical
  let P3 := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
  rw [G.reliabilityPoly_edgeSubst (H := P3) hG (by decide : (0 : Fin 3) ≠ 2)
    (by simp [P3]) (by simp [P3]) src dst hdir]
  have hrel : P3.reliabilityPoly = (1 - Polynomial.X) ^ 2 := by
    rw [← SimpleGraph.reliabilityPoly_def]
    exact SimpleGraph.reliabilityPoly_pathGraph_three
  have hsrel : P3.splitReliabilityPoly 0 2 = 2 * Polynomial.X * (1 - Polynomial.X) := by
    rw [← SimpleGraph.splitReliabilityPoly_def]
    exact SimpleGraph.splitReliabilityPoly_pathGraph_three
  dsimp only
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hle : S.card ≤ (Set.toFinite E(G)).toFinset.card :=
    Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  have hexp : 2 * S.card + ((Set.toFinite E(G)).toFinset.card - S.card) =
      (Set.toFinite E(G)).toFinset.card + S.card := by omega
  calc
    P3.reliabilityPoly ^ S.card *
        (P3.splitReliabilityPoly 0 2) ^ ((Set.toFinite E(G)).toFinset.card - S.card)
        = (1 - Polynomial.X) ^ (2 * S.card) *
            ((1 - Polynomial.X) ^ ((Set.toFinite E(G)).toFinset.card - S.card) *
              (2 * Polynomial.X) ^ ((Set.toFinite E(G)).toFinset.card - S.card)) := by
          rw [hrel, hsrel, ← pow_mul, mul_pow]
          ring
    _ = (1 - Polynomial.X) ^ (2 * S.card + ((Set.toFinite E(G)).toFinset.card - S.card)) *
          (2 * Polynomial.X) ^ ((Set.toFinite E(G)).toFinset.card - S.card) := by
          rw [← mul_assoc, ← pow_add]
    _ = (1 - Polynomial.X) ^ ((Set.toFinite E(G)).toFinset.card + S.card) *
          (2 * Polynomial.X) ^ ((Set.toFinite E(G)).toFinset.card - S.card) := by
          rw [hexp]

/-- Ring evaluation of the `P₃`-subdivision reliability formula over any commutative ring `R`. -/
theorem reliability_edgeSubst_pathGraph_three_eq_sum {G : Graph α β} [Finite E(G)]
    (hG : V(G).Nonempty) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {R : Type*} [CommRing R] (q : R) {E₀ : Finset β} (hE₀ : (E₀ : Set β) = E(G))
    [DecidablePred fun S : Finset β ↦ (G.restrict (S : Set β)).Connected] :
    (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst hdir).reliability q =
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
        (1 - q) ^ (E₀.card + S.card) * (2 * q) ^ (E₀.card - S.card) := by
  classical
  rw [reliability_def, reliabilityPoly_edgeSubst_pathGraph_three hG src dst hdir]
  have hEq : (Set.toFinite E(G)).toFinset = E₀ := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, hE₀]
  rw [hEq, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr (by convert rfl) fun S _ ↦ ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]

/-- **Rational `P₃`-Subdivision Identity**: over any field `K` and for any `q ≠ -1` (including
`q = 1` when `char K ≠ 2`),
`Rel(G[P₃]; q) = (1 - q^2)^|E(G)| * Rel(G; 2q / (1 + q))`. -/
theorem reliability_edgeSubst_pathGraph_three {G : Graph α β} [Finite E(G)]
    (hG : V(G).Nonempty) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {K : Type*} [Field K] (q : K) (hq : 1 + q ≠ 0) :
    (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst hdir).reliability q =
      (1 - q ^ 2) ^ E(G).ncard * G.reliability (2 * q / (1 + q)) := by
  let P3 := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
  have hrel : P3.reliability q = (1 - q) ^ 2 := by
    rw [Graph.reliability_def, ← SimpleGraph.reliabilityPoly_def,
      SimpleGraph.reliabilityPoly_pathGraph_three]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
  have hsrel : P3.splitReliability 0 2 q = 2 * q * (1 - q) := by
    rw [Graph.splitReliability_def, ← SimpleGraph.splitReliabilityPoly_def,
      SimpleGraph.splitReliabilityPoly_pathGraph_three]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_ofNat, Polynomial.eval₂_X,
      Polynomial.eval₂_sub, Polynomial.eval₂_one]
  have hsum_eq : P3.reliability q + P3.splitReliability 0 2 q = 1 - q ^ 2 := by
    rw [hrel, hsrel]
    ring
  have hmul : (P3.reliability q + P3.splitReliability 0 2 q) * (2 * q / (1 + q)) =
      P3.splitReliability 0 2 q := by
    rw [hsum_eq, hsrel]
    calc
      (1 - q ^ 2) * (2 * q / (1 + q))
          = (1 - q) * ((1 + q) * (2 * q / (1 + q))) := by ring
      _ = (1 - q) * (2 * q) := by rw [mul_div_cancel₀ _ hq]
      _ = 2 * q * (1 - q) := by ring
  have hmain := G.reliability_edgeSubst_of_mul_eq (H := P3) hG (by decide : (0 : Fin 3) ≠ 2)
    (by simp [P3]) (by simp [P3]) src dst hdir hmul
  rwa [hsum_eq] at hmain

end Subdivision

end Graph

/-- **Subdivision Root Map**: for every `q₀ ∈ Graph.reliabilityRootSetMulti`,
`q₀ / (2 - q₀) ∈ SimpleGraph.reliabilityRootSetSimple`, obtained by deleting loops from a
multigraph witness for `q₀` and subdividing every edge by `P₃`. -/
theorem SimpleGraph.subdivision_mem_reliabilityRootSetSimple_of_mem_multi {q₀ : ℂ}
    (hq₀ : q₀ ∈ Graph.reliabilityRootSetMulti) :
    q₀ / (2 - q₀) ∈ SimpleGraph.reliabilityRootSetSimple := by
  have hne2 : (2 : ℂ) - q₀ ≠ 0 := by
    intro h0
    have hq2 : q₀ = 2 := by linear_combination -h0
    rw [hq2] at hq₀
    exact Graph.two_notMem_reliabilityRootSetMulti hq₀
  obtain ⟨V, E, hE, G, hGloop, hGconn, hGq⟩ :=
    Graph.mem_reliabilityRootSetMulti_iff_exists_loopless.mp hq₀
  obtain ⟨src, dst, hdir⟩ := Graph.Reliability.exists_endpoints_of_nonempty hGconn.nonempty
  let P3 := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
  let G' := G.edgeSubst P3 0 2 src dst hdir
  have : G'.Simple := G.edgeSubst_pathGraph_three_simple src dst hdir
  have hP3conn : P3.Connected := by
    rw [← Graph.componentCount_eq_one_iff, Graph.componentCount_ofSimpleGraph,
      SimpleGraph.card_connectedComponent_eq_one_iff]
    exact SimpleGraph.connected_pathGraph_add_one 2
  have hG'conn : G'.Connected :=
    G.edgeSubst_connected hGconn hP3conn (by decide : (0 : Fin 3) ≠ 2)
      (by simp [P3]) (by simp [P3]) src dst hdir
  have hVfinG : Finite V(G) := Graph.Reliability.finite_vertexSet_of_connected hGconn
  have : Finite V(P3) := by
    rw [Graph.vertexSet_ofSimpleGraph]
    exact Set.finite_univ.to_subtype
  let q : ℂ := q₀ / (2 - q₀)
  have h1q : (1 : ℂ) + q ≠ 0 := by
    have heq : (1 : ℂ) + q = 2 / (2 - q₀) := by
      dsimp [q]
      field_simp [hne2]
      ring
    rw [heq]
    exact div_ne_zero (by norm_num) hne2
  have hmob : 2 * q / (1 + q) = q₀ := by
    dsimp [q]
    field_simp [hne2, h1q]
    ring
  have hrelG' : G'.reliability q = 0 := by
    rw [G.reliability_edgeSubst_pathGraph_three hGconn.nonempty src dst hdir q h1q,
      hmob, hGq, mul_zero]
  have hrelS : G'.toSimpleGraph.reliability q = 0 := by
    rw [Graph.Simple.toSimpleGraph_reliability_eq G' q]
    exact hrelG'
  have hconnS : G'.toSimpleGraph.Connected := by
    rw [← SimpleGraph.card_connectedComponent_eq_one_iff,
      ← Graph.componentCount_eq_natCard_toSimpleGraph]
    exact Graph.componentCount_eq_one_iff.mpr hG'conn
  exact SimpleGraph.mem_reliabilityRootSetSimple_of_simpleGraph hconnS hrelS

/-- If multigraph reliability roots are dense in `ℂ`, then simple-graph reliability roots are also
dense in `ℂ`. -/
theorem SimpleGraph.closure_reliabilityRootSetSimple_eq_univ_of_closure_multi
    (hmulti : closure Graph.reliabilityRootSetMulti = Set.univ) :
    closure SimpleGraph.reliabilityRootSetSimple = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun w _ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  have hquart : 0 < ε / 4 := by linarith
  let w' : ℂ := if w = -1 then -1 + ((ε / 4 : ℝ) : ℂ) else w
  have hw'_ne : w' ≠ -1 := by
    dsimp [w']
    split_ifs with hw
    · intro h
      have hre : ((ε / 4 : ℝ) : ℂ) = 0 := by linear_combination h
      exact (Complex.ofReal_eq_zero.mp hre).not_gt hquart
    · exact hw
  have hw'_dist : Dist.dist w w' < ε / 2 := by
    dsimp [w']
    split_ifs with hw
    · rw [hw, Complex.dist_eq, add_comm (-1 : ℂ), sub_add_cancel_right, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hquart]
      linarith
    · rw [_root_.dist_self]
      exact hhalf
  have h1w' : (1 : ℂ) + w' ≠ 0 := fun h ↦ hw'_ne (by linear_combination h)
  let z' : ℂ := 2 * w' / (1 + w')
  have h2z' : (2 : ℂ) - z' ≠ 0 := by
    have heq : (2 : ℂ) - z' = 2 / (1 + w') := by
      dsimp [z']
      field_simp [h1w']
      ring
    rw [heq]
    exact div_ne_zero (by norm_num) h1w'
  have hφz' : z' / (2 - z') = w' := by
    dsimp [z']
    field_simp [h1w', h2z']
    ring
  have hcont : ContinuousAt (fun z : ℂ ↦ z / (2 - z)) z' :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) h2z'
  obtain ⟨δ, hδ, hmap⟩ :=
    Metric.continuousAt_iff.mp hcont (ε / 2) hhalf
  have hz'_mem : z' ∈ closure Graph.reliabilityRootSetMulti := by
    rw [hmulti]
    exact mem_univ _
  obtain ⟨z₀, hz₀_mem, hz₀_dist⟩ := Metric.mem_closure_iff.mp hz'_mem δ hδ
  refine ⟨z₀ / (2 - z₀),
    SimpleGraph.subdivision_mem_reliabilityRootSetSimple_of_mem_multi hz₀_mem, ?_⟩
  have hd1 : Dist.dist w' (z₀ / (2 - z₀)) < ε / 2 := by
    rw [_root_.dist_comm, ← hφz']
    exact hmap (by simpa only [_root_.dist_comm] using hz₀_dist)
  calc
    Dist.dist w (z₀ / (2 - z₀))
        ≤ Dist.dist w w' + Dist.dist w' (z₀ / (2 - z₀)) := _root_.dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw'_dist hd1
    _ = ε := add_halves ε

/-- If multigraph reliability roots are dense in `ℂ`, then
`SimpleGraph.ReliabilityRootClosureSimpleEqMulti` holds. -/
theorem SimpleGraph.reliabilityRootClosureSimpleEqMulti_of_closure_multi_eq_univ
    (hmulti : closure Graph.reliabilityRootSetMulti = Set.univ) :
    SimpleGraph.ReliabilityRootClosureSimpleEqMulti :=
  SimpleGraph.reliabilityRootClosureSimpleEqMulti_of_closure_eq_univ hmulti
    (SimpleGraph.closure_reliabilityRootSetSimple_eq_univ_of_closure_multi hmulti)

end
