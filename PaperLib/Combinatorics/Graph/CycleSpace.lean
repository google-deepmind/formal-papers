/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Combinatorics.Graph.Orientation.Walk

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Oriented Cycle Space, Fundamental Cycle Bases, and Berge's Bound on Multigraphs

This module develops the cellular `1`-chain homology and cycle space of an oriented multigraph
`(G, o)` (`G : Graph α β`, `o : G.Orientation`) over an arbitrary ring `R`, without finiteness
assumptions on `G` or commutativity assumptions on `R` for the structural theory, and specializes to
exact `Module.finrank` formulas, `ZMod 2` cardinalities, incidence-matrix kernels, and Berge's
bound on linearly independent cycle chains in the finite regime.

## Main declarations

* `Graph.Orientation.boundaryMap`, `cycleSpace`, `coboundaryMap`, `mapCycleSpaceOfLE`,
  `mem_cycleSpace_iff_forall_vertex`, `cycleSpace_reverse`, `cycleSpace_zmodTwo_eq`,
  `sum_mul_coboundaryMap_eq_zero`, `sum_cut_balance`, `mapCycleSpaceOfLE_injective`.
* `Graph.Orientation.stepChain`, `walkChain`, `walkChain_apply_of_followsOrientation`,
  `walkChain_apply_of_followsOrientation_of_isTrail`, `walkChain_ne_zero_of_isCycle`,
  `walkChain_reverse`, `boundaryMap_walkChain`, `walkChain_mem_cycleSpace`.
* `Graph.Orientation.eq_zero_of_isForest_restrict_of_mem_cycleSpace`,
  `cycleSpace_eq_bot_iff_isForest`, `Graph.IsSpanningForest.fundamentalCycleBasis`,
  `instModuleFreeCycleSpace`, `instModuleFiniteCycleSpace`.
* `Graph.Orientation.componentSum`, `range_boundaryMap_eq_ker_componentSum`,
  `range_boundaryMap_basis`, `finrank_range_boundaryMap`, `finrank_cycleSpace`, `rank_cycleSpace`,
  `card_cycleSpace_zmodTwo`, `natCard_le_cyclomaticNumber_of_linearIndependent`,
  `fintype_card_le_cyclomaticNumber_of_linearIndependent`,
  `fintype_card_le_cyclomaticNumber_of_linearIndependent_walkChain`.
* `Graph.Orientation.cycleSpaceFunEquiv`, `finrank_ker_mulVecLin_incidenceMatrix`,
  `finrank_range_mulVecLin_incidenceMatrix`, `fintype_card_le_cyclomaticNumber_of_mulVec_eq_zero`,
  `dotProduct_vecMul_incidenceMatrix_eq_zero`.
* Witnesses: `twoVertexTree_cycleSpace_witness`, `thetaGraph_cycleSpace_and_unsigned_sharpness`,
  `lollipopGraph_cycleSpace_witness`, `disconnected_cycleSpace_witness`.

## References

* Srečko Brlek, Shuo Li, *On the number of squares in a finite word*, arXiv:2204.10204 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

universe u v

namespace Graph

/-! ### 1. Oriented 1-Chain Boundary Map, Cycle Space, and Coboundary Map -/

namespace Orientation

section BoundaryAndCycleSpace

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- Oriented `1`-chain boundary map `(E(G) →₀ R) →ₗ[R] (V(G) →₀ R)` sending each actual edge `e`
to `Finsupp.single (o.tail e) 1 - Finsupp.single (o.head e) 1`. -/
noncomputable def boundaryMap (o : G.Orientation) (R : Type*) [Ring R] :
    (E(G) →₀ R) →ₗ[R] (V(G) →₀ R) :=
  Finsupp.linearCombination R fun e : E(G) ↦
    Finsupp.single (o.tail e) (1 : R) - Finsupp.single (o.head e) 1

/-- Unfolding characterization of `Graph.Orientation.boundaryMap`. -/
theorem boundaryMap_def (o : G.Orientation) (R : Type*) [Ring R] :
    o.boundaryMap R = Finsupp.linearCombination R fun e : E(G) ↦
      Finsupp.single (o.tail e) (1 : R) - Finsupp.single (o.head e) 1 := rfl

/-- Evaluation of `Graph.Orientation.boundaryMap` on a scaled single edge. -/
@[simp, grind =]
theorem boundaryMap_single (o : G.Orientation) (R : Type*) [Ring R] (e : E(G)) (c : R) :
    o.boundaryMap R (Finsupp.single e c) =
      Finsupp.single (o.tail e) c - Finsupp.single (o.head e) c := by
  rw [boundaryMap_def, Finsupp.linearCombination_single, smul_sub, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Any edge with equal tail and head has zero boundary. -/
theorem boundaryMap_single_of_tail_eq_head (o : G.Orientation) (R : Type*) [Ring R]
    {e : E(G)} (h : o.tail e = o.head e) (c : R) :
    o.boundaryMap R (Finsupp.single e c) = 0 := by simp [h]

/-- Every loop edge has zero boundary. -/
theorem boundaryMap_single_of_isLoopAt (o : G.Orientation) (R : Type*) [Ring R]
    {e : E(G)} {x : α} (hl : G.IsLoopAt e.val x) (c : R) :
    o.boundaryMap R (Finsupp.single e c) = 0 := by
  have hx : x = (o.tail e).val := by
    rcases (isLink_self_iff.mpr hl).eq_and_eq_or_eq_and_eq (o.isLink e) with ⟨h, _⟩ | ⟨_, h⟩ <;>
      exact h
  exact o.boundaryMap_single_of_tail_eq_head R ((o.tail_eq_head_iff_isLoopAt e).mpr (hx ▸ hl)) c

/-- Expansion of `o.boundaryMap R z` as a finite sum over `z.support`. -/
theorem boundaryMap_apply_eq_sum (o : G.Orientation) (R : Type*) [Ring R] (z : E(G) →₀ R) :
    o.boundaryMap R z =
      z.sum fun e c ↦ Finsupp.single (o.tail e) c - Finsupp.single (o.head e) c := by
  rw [boundaryMap_def, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun _ _ ↦ by
    rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Vertex-wise evaluation of `o.boundaryMap R z` when `[DecidableEq α]`. -/
theorem boundaryMap_apply_vertex [DecidableEq α] (o : G.Orientation) (R : Type*) [Ring R]
    (z : E(G) →₀ R) (v : V(G)) :
    o.boundaryMap R z v =
      z.sum fun e c ↦ (if o.tail e = v then c else 0) - (if o.head e = v then c else 0) := by
  rw [boundaryMap_apply_eq_sum, Finsupp.sum_apply]
  exact Finsupp.sum_congr fun _ _ ↦ by simp [Finsupp.single_apply, eq_comm]

/-- Reversing an orientation negates its boundary map. -/
@[simp] theorem boundaryMap_reverse (o : G.Orientation) (R : Type*) [Ring R] :
    o.reverse.boundaryMap R = -o.boundaryMap R := by
  refine Finsupp.lhom_ext fun e c ↦ ?_; simp [neg_sub]

/-- The sum of all vertex coefficients of any boundary `o.boundaryMap R z` is `0`. -/
theorem sum_boundaryMap_eq_zero (o : G.Orientation) (R : Type*) [Ring R] (z : E(G) →₀ R) :
    (o.boundaryMap R z).sum (fun _ n ↦ n) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    rw [map_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx, hy, add_zero]
  | single _ _ =>
    rw [boundaryMap_single, Finsupp.sum_sub_index (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]

/-- The oriented `1`-cycle space `Z₁(G, o; R) := ker ∂_o` of a multigraph orientation `o` over a
ring `R`. -/
noncomputable def cycleSpace (o : G.Orientation) (R : Type*) [Ring R] : Submodule R (E(G) →₀ R) :=
  LinearMap.ker (o.boundaryMap R)

/-- Unfolding characterization of `Graph.Orientation.cycleSpace`. -/
theorem cycleSpace_def (o : G.Orientation) (R : Type*) [Ring R] :
    o.cycleSpace R = LinearMap.ker (o.boundaryMap R) := rfl

/-- Membership in `o.cycleSpace R` holds if and only if `o.boundaryMap R z = 0`. -/
@[simp, grind =] theorem mem_cycleSpace_iff {o : G.Orientation} {R : Type*} [Ring R]
    {z : E(G) →₀ R} : z ∈ o.cycleSpace R ↔ o.boundaryMap R z = 0 := Iff.rfl

/-- Kirchhoff flow-balance characterization: `z ∈ o.cycleSpace R` if and only if at every vertex
`v : V(G)`, the total outgoing flow equals the total incoming flow. -/
theorem mem_cycleSpace_iff_forall_vertex [DecidableEq α] (o : G.Orientation) (R : Type*) [Ring R]
    {z : E(G) →₀ R} :
    z ∈ o.cycleSpace R ↔
      ∀ v : V(G), (z.sum fun e c ↦ if o.tail e = v then c else 0) =
        z.sum fun e c ↦ if o.head e = v then c else 0 := by
  rw [mem_cycleSpace_iff, Finsupp.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [boundaryMap_apply_vertex, zero_apply, Finsupp.sum, Finsupp.sum, Finsupp.sum,
    Finset.sum_sub_distrib, sub_eq_zero]

/-- Reversing an orientation does not change its cycle space. -/
@[simp] theorem cycleSpace_reverse (o : G.Orientation) (R : Type*) [Ring R] :
    o.reverse.cycleSpace R = o.cycleSpace R := by ext z; simp

/-- Over `ZMod 2`, the boundary map is independent of the chosen orientation. -/
theorem boundaryMap_zmodTwo_eq (o₁ o₂ : G.Orientation) :
    o₁.boundaryMap (ZMod 2) = o₂.boundaryMap (ZMod 2) := by
  refine Finsupp.lhom_ext fun e c ↦ ?_
  rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ e with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · simp [ht, hh]
  · simp only [boundaryMap_single, sub_eq_add_neg, ht, hh]
    rw [← Finsupp.single_neg, ← Finsupp.single_neg, CharTwo.neg_eq, add_comm]

/-- Over `ZMod 2`, the binary cycle space is independent of the chosen orientation. -/
theorem cycleSpace_zmodTwo_eq (o₁ o₂ : G.Orientation) :
    o₁.cycleSpace (ZMod 2) = o₂.cycleSpace (ZMod 2) := by
  rw [cycleSpace_def, cycleSpace_def, boundaryMap_zmodTwo_eq o₁ o₂]

/-- The oriented `0`-coboundary map `(V(G) → R) →ₗ[R] (E(G) → R)` sending a vertex potential `f`
to `e ↦ f (o.tail e) - f (o.head e)`. -/
noncomputable def coboundaryMap (o : G.Orientation) (R : Type*) [Ring R] :
    (V(G) → R) →ₗ[R] (E(G) → R) where
  toFun f e := f (o.tail e) - f (o.head e)
  map_add' _ _ := by ext _; simp [sub_eq_add_neg]; abel
  map_smul' _ _ := by ext _; simp [mul_sub]

/-- Evaluation of `Graph.Orientation.coboundaryMap`. -/
@[simp, grind =] theorem coboundaryMap_apply (o : G.Orientation) (R : Type*) [Ring R]
    (f : V(G) → R) (e : E(G)) : o.coboundaryMap R f e = f (o.tail e) - f (o.head e) := rfl

/-- Reversing an orientation negates its coboundary map. -/
@[simp] theorem coboundaryMap_reverse (o : G.Orientation) (R : Type*) [Ring R] :
    o.reverse.coboundaryMap R = -o.coboundaryMap R := by ext _ _; simp [neg_sub]

/-- A vertex potential `f` lies in `ker (o.coboundaryMap R)` if and only if `f` is constant on
every connected component (takes equal values on mutually reachable vertices). -/
theorem mem_ker_coboundaryMap_iff_reachable (o : G.Orientation) (R : Type*) [Ring R]
    (f : V(G) → R) :
    f ∈ LinearMap.ker (o.coboundaryMap R) ↔
      ∀ ⦃u v : V(G)⦄, G.Reachable u.val v.val → f u = f v := by
  have hiff : f ∈ LinearMap.ker (o.coboundaryMap R) ↔ ∀ e : E(G), f (o.tail e) = f (o.head e) := by
    simp [LinearMap.mem_ker, funext_iff, sub_eq_zero]
  rw [hiff]
  refine ⟨fun h u v huv ↦ ?_, fun h e ↦ h (o.isLink e).reachable⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp huv; clear huv
  have hwalk : ∀ {a b : α} (q : G.Walk a b) (ha : a ∈ V(G)) (hb : b ∈ V(G)),
      f ⟨a, ha⟩ = f ⟨b, hb⟩ := fun q ha hb ↦ by
    induction q with
    | nil => rfl
    | @cons a m _ e he _ ih =>
      have ham : f ⟨a, ha⟩ = f ⟨m, he.right_mem⟩ := by
        rcases he.eq_and_eq_or_eq_and_eq (o.isLink ⟨e, he.edge_mem⟩) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (Subtype.ext h1 : (⟨a, ha⟩ : V(G)) = o.tail ⟨e, he.edge_mem⟩) ▸
            (Subtype.ext h2 : (⟨m, he.right_mem⟩ : V(G)) = o.head ⟨e, he.edge_mem⟩) ▸
            h ⟨e, he.edge_mem⟩
        · exact ((Subtype.ext h2 : (⟨m, he.right_mem⟩ : V(G)) = o.tail ⟨e, he.edge_mem⟩) ▸
            (Subtype.ext h1 : (⟨a, ha⟩ : V(G)) = o.head ⟨e, he.edge_mem⟩) ▸
            h ⟨e, he.edge_mem⟩).symm
      exact ham.trans (ih he.right_mem hb)
  exact hwalk p u.property v.property

/-- **Adjointness of boundary and coboundary**: pairing a `1`-chain `z` with `o.coboundaryMap R f`
equals pairing `o.boundaryMap R z` with `f`. -/
theorem sum_mul_coboundaryMap (o : G.Orientation) (R : Type*) [Ring R]
    (z : E(G) →₀ R) (f : V(G) → R) :
    z.sum (fun e c ↦ c * o.coboundaryMap R f e) = (o.boundaryMap R z).sum (fun v c ↦ c * f v) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      map_add, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), hx, hy]
  | single e c =>
    rw [Finsupp.sum_single_index (zero_mul _), coboundaryMap_apply, mul_sub, boundaryMap_single,
      Finsupp.sum_sub_index (fun _ _ _ ↦ sub_mul _ _ _), Finsupp.sum_single_index (zero_mul _),
      Finsupp.sum_single_index (zero_mul _)]

/-- **Cycle--coboundary orthogonality**: every cycle `z ∈ o.cycleSpace R` is orthogonal to every
coboundary `o.coboundaryMap R f`. -/
theorem sum_mul_coboundaryMap_eq_zero (o : G.Orientation) (R : Type*) [Ring R]
    {z : E(G) →₀ R} (hz : z ∈ o.cycleSpace R) (f : V(G) → R) :
    z.sum (fun e c ↦ c * o.coboundaryMap R f e) = 0 := by
  rw [sum_mul_coboundaryMap, mem_cycleSpace_iff.mp hz, Finsupp.sum_zero_index]

/-- **Oriented cycle--cut balance**: for every `z ∈ o.cycleSpace R` and vertex set `S : Set α`,
the sum of `z` over edges leaving `S` equals the sum of `z` over edges entering `S`. -/
theorem sum_cut_balance (o : G.Orientation) (R : Type*) [Ring R]
    {z : E(G) →₀ R} (hz : z ∈ o.cycleSpace R) (S : Set α) :
    z.sum (fun e c ↦ @ite R ((o.tail e).val ∈ S ∧ (o.head e).val ∉ S) (Classical.propDecidable _)
      c 0) =
    z.sum (fun e c ↦ @ite R ((o.tail e).val ∉ S ∧ (o.head e).val ∈ S) (Classical.propDecidable _)
      c 0) := by
  classical
  let f : V(G) → R := fun v ↦ if v.val ∈ S then 1 else 0
  have horth := o.sum_mul_coboundaryMap_eq_zero R hz f
  rw [Finsupp.sum] at horth
  rw [← sub_eq_zero, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  trans (∑ a ∈ z.support, z a * o.coboundaryMap R f a)
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [f, coboundaryMap_apply]
    by_cases ht : (o.tail e).val ∈ S <;> by_cases hh : (o.head e).val ∈ S <;> simp [ht, hh]
  · exact horth

/-- Pushing forward a `1`-chain of a subgraph `H ≤ G` along `Set.inclusion h.edgeSet_mono`
intertwines `(o.restrict h).boundaryMap R` and `o.boundaryMap R`. -/
theorem boundaryMap_mapDomain_of_le (o : G.Orientation) (h : H ≤ G) (R : Type*) [Ring R]
    (z : E(H) →₀ R) :
    o.boundaryMap R (Finsupp.mapDomain (Set.inclusion h.edgeSet_mono) z) =
      Finsupp.mapDomain (Set.inclusion h.vertexSet_mono) ((o.restrict h).boundaryMap R z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    rw [Finsupp.mapDomain_add, map_add, hx, hy, map_add, Finsupp.mapDomain_add]
  | single e c =>
    rw [Finsupp.mapDomain_single, boundaryMap_single, boundaryMap_single,
      Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rw [(Subtype.ext (o.coe_restrict_tail h e).symm :
        o.tail (Set.inclusion h.edgeSet_mono e) =
          Set.inclusion h.vertexSet_mono ((o.restrict h).tail e)),
      (Subtype.ext (o.coe_restrict_head h e).symm :
        o.head (Set.inclusion h.edgeSet_mono e) =
          Set.inclusion h.vertexSet_mono ((o.restrict h).head e))]

/-- Subgraph inclusion `H ≤ G` embeds `(o.restrict h).cycleSpace R` into `o.cycleSpace R`. -/
noncomputable def mapCycleSpaceOfLE (o : G.Orientation) (h : H ≤ G) (R : Type*) [Ring R] :
    (o.restrict h).cycleSpace R →ₗ[R] o.cycleSpace R :=
  ((Finsupp.lmapDomain R R (Set.inclusion h.edgeSet_mono)).domRestrict
      ((o.restrict h).cycleSpace R)).codRestrict (o.cycleSpace R) fun z ↦ by
    have hz0 : (o.restrict h).boundaryMap R z.val = 0 := z.property
    rw [mem_cycleSpace_iff, LinearMap.domRestrict_apply, Finsupp.lmapDomain_apply,
      o.boundaryMap_mapDomain_of_le h R, hz0, Finsupp.mapDomain_zero]

/-- Underlying `1`-chain of `o.mapCycleSpaceOfLE h R z`. -/
@[simp, grind =]
theorem coe_mapCycleSpaceOfLE (o : G.Orientation) (h : H ≤ G) (R : Type*) [Ring R]
    (z : (o.restrict h).cycleSpace R) :
    (o.mapCycleSpaceOfLE h R z : E(G) →₀ R) =
      Finsupp.mapDomain (Set.inclusion h.edgeSet_mono) z := rfl

/-- The cycle-space embedding `o.mapCycleSpaceOfLE h R` is injective for every `H ≤ G`. -/
theorem mapCycleSpaceOfLE_injective (o : G.Orientation) (h : H ≤ G) (R : Type*) [Ring R] :
    Function.Injective (o.mapCycleSpaceOfLE h R) := fun _ _ hz ↦ Subtype.ext <|
  Finsupp.mapDomain_injective (Set.inclusion_injective h.edgeSet_mono)
    (by simpa only [coe_mapCycleSpaceOfLE] using congrArg Subtype.val hz)

end BoundaryAndCycleSpace

/-! ### 2. Signed 1-Chains of Walks and Closed Walks -/

section WalkChains

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Signed `1`-chain of a single incidence step `h : G.IsLink e x y`: equals `+single e 1` when
`e` is oriented from `x` to `y` (including every loop `x = y`), and `-single e 1` otherwise. -/
noncomputable def stepChain (o : G.Orientation) (R : Type*) [Ring R]
    {e : β} {x y : α} (h : G.IsLink e x y) : E(G) →₀ R :=
  @ite (E(G) →₀ R) ((o.tail ⟨e, h.edge_mem⟩ : α) = x) (Classical.propDecidable _)
    (Finsupp.single ⟨e, h.edge_mem⟩ (1 : R))
    (-Finsupp.single ⟨e, h.edge_mem⟩ (1 : R))

/-- Unfolding characterization of `Graph.Orientation.stepChain`. -/
theorem stepChain_def (o : G.Orientation) (R : Type*) [Ring R]
    {e : β} {x y : α} (h : G.IsLink e x y) :
    o.stepChain R h =
      @ite (E(G) →₀ R) ((o.tail ⟨e, h.edge_mem⟩ : α) = x) (Classical.propDecidable _)
        (Finsupp.single ⟨e, h.edge_mem⟩ (1 : R))
        (-Finsupp.single ⟨e, h.edge_mem⟩ (1 : R)) := rfl

/-- Forward step evaluation of `Graph.Orientation.stepChain`. -/
theorem stepChain_of_tail_eq (o : G.Orientation) (R : Type*) [Ring R]
    {e : β} {x y : α} (h : G.IsLink e x y) (ht : (o.tail ⟨e, h.edge_mem⟩ : α) = x) :
    o.stepChain R h = Finsupp.single ⟨e, h.edge_mem⟩ 1 := by simp [stepChain_def, ht]

/-- Backward step evaluation of `Graph.Orientation.stepChain`. -/
theorem stepChain_of_tail_ne (o : G.Orientation) (R : Type*) [Ring R]
    {e : β} {x y : α} (h : G.IsLink e x y) (ht : (o.tail ⟨e, h.edge_mem⟩ : α) ≠ x) :
    o.stepChain R h = -Finsupp.single ⟨e, h.edge_mem⟩ 1 := by simp [stepChain_def, ht]

private lemma tail_head_of_isLink_of_tail_ne (o : G.Orientation)
    {e : β} {x y : α} (h : G.IsLink e x y) (ht : (o.tail ⟨e, h.edge_mem⟩ : α) ≠ x) :
    (o.tail ⟨e, h.edge_mem⟩ : α) = y ∧ (o.head ⟨e, h.edge_mem⟩ : α) = x := by
  rcases h.eq_and_eq_or_eq_and_eq (o.isLink ⟨e, h.edge_mem⟩) with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact absurd h1.symm ht
  · exact ⟨h2.symm, h1.symm⟩

private lemma tail_head_of_isLink_of_tail_eq (o : G.Orientation)
    {e : β} {x y : α} (h : G.IsLink e x y) (ht : (o.tail ⟨e, h.edge_mem⟩ : α) = x) :
    (o.head ⟨e, h.edge_mem⟩ : α) = y := by
  have hlink := o.isLink ⟨e, h.edge_mem⟩; rw [ht] at hlink; exact (h.right_unique hlink).symm

/-- Reversing a nonloop link `x ≠ y` negates its `stepChain`. -/
theorem stepChain_symm_of_ne (o : G.Orientation) (R : Type*) [Ring R]
    {e : β} {x y : α} (h : G.IsLink e x y) (hne : x ≠ y) :
    o.stepChain R h.symm = -o.stepChain R h := by
  by_cases ht : (o.tail ⟨e, h.edge_mem⟩ : α) = x
  · rw [stepChain_of_tail_eq o R h ht, stepChain_of_tail_ne o R h.symm
      (fun heq ↦ hne (ht.symm.trans heq))]
  · rw [stepChain_of_tail_ne o R h ht,
      stepChain_of_tail_eq o R h.symm (tail_head_of_isLink_of_tail_ne o h ht).1, neg_neg]

/-- Over `ZMod 2`, `o.stepChain (ZMod 2) h` is `Finsupp.single ⟨e, h.edge_mem⟩ 1`. -/
@[simp]
theorem stepChain_zmodTwo (o : G.Orientation) {e : β} {x y : α} (h : G.IsLink e x y) :
    o.stepChain (ZMod 2) h = Finsupp.single ⟨e, h.edge_mem⟩ 1 := by
  by_cases ht : (o.tail ⟨e, h.edge_mem⟩ : α) = x
  · exact stepChain_of_tail_eq o (ZMod 2) h ht
  · rw [stepChain_of_tail_ne o (ZMod 2) h ht, ← Finsupp.single_neg, CharTwo.neg_eq]

/-- Boundary of a single-step chain `o.stepChain R h`. -/
@[simp]
theorem boundaryMap_stepChain (o : G.Orientation) (R : Type*) [Ring R]
    {e : β} {x y : α} (h : G.IsLink e x y) :
    o.boundaryMap R (o.stepChain R h) =
      Finsupp.single ⟨x, h.left_mem⟩ 1 - Finsupp.single ⟨y, h.right_mem⟩ 1 := by
  by_cases ht : (o.tail ⟨e, h.edge_mem⟩ : α) = x
  · rw [stepChain_of_tail_eq o R h ht, boundaryMap_single, (Subtype.ext ht : o.tail _ = ⟨x, _⟩),
      (Subtype.ext (tail_head_of_isLink_of_tail_eq o h ht) : o.head _ = ⟨y, _⟩)]
  · obtain ⟨hty, hhx⟩ := tail_head_of_isLink_of_tail_ne o h ht
    rw [stepChain_of_tail_ne o R h ht, map_neg, boundaryMap_single, neg_sub,
      (Subtype.ext hty : o.tail _ = ⟨y, _⟩), (Subtype.ext hhx : o.head _ = ⟨x, _⟩)]

/-- Signed `1`-chain associated to a walk `p : G.Walk x y` with respect to orientation `o`. -/
noncomputable def walkChain (o : G.Orientation) (R : Type*) [Ring R] :
    ∀ {x y : α}, G.Walk x y → (E(G) →₀ R)
  | _, _, .nil => 0
  | _, _, .cons _ h q => o.stepChain R h + o.walkChain R q

/-- Stationary walk has zero `walkChain`. -/
@[simp, grind =] theorem walkChain_nil (o : G.Orientation) (R : Type*) [Ring R] (x : α) :
    o.walkChain R (Walk.nil : G.Walk x x) = 0 := rfl

/-- Step-extension formula for `Graph.Orientation.walkChain`. -/
@[simp, grind =] theorem walkChain_cons (o : G.Orientation) (R : Type*) [Ring R]
    {e : β} {x y z : α} (h : G.IsLink e x y) (q : G.Walk y z) :
    o.walkChain R (Walk.cons e h q) = o.stepChain R h + o.walkChain R q := rfl

/-- Single-link walk has `walkChain` equal to `stepChain`. -/
@[simp] theorem walkChain_toWalk (o : G.Orientation) (R : Type*) [Ring R]
    {e : β} {x y : α} (h : G.IsLink e x y) :
    o.walkChain R h.toWalk = o.stepChain R h := by
  rw [h.toWalk_eq_cons, walkChain_cons, walkChain_nil, add_zero]

/-- Concatenating walks adds their `walkChain`s. -/
@[simp, grind =] theorem walkChain_append (o : G.Orientation) (R : Type*) [Ring R]
    {x y z : α} (p : G.Walk x y) (q : G.Walk y z) :
    o.walkChain R (p.append q) = o.walkChain R p + o.walkChain R q := by
  induction p with | nil => simp | cons _ _ _ ih => simp [Walk.cons_append, ih, add_assoc]

/-- Endpoint coercion `Walk.copy` preserves `walkChain`. -/
@[simp] theorem walkChain_copy (o : G.Orientation) (R : Type*) [Ring R]
    {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    o.walkChain R (p.copy hx hy) = o.walkChain R p := by subst hx hy; simp

/-- Edges outside `p.edges` have zero coefficient in `o.walkChain R p`. -/
theorem walkChain_apply_eq_zero_of_notMem (o : G.Orientation) (R : Type*) [Ring R]
    {x y : α} (p : G.Walk x y) {e : E(G)} (he : e.val ∉ p.edges) :
    o.walkChain R p e = 0 := by
  induction p with
  | nil => simp
  | @cons u _ _ f h _ ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    have hne : (⟨f, h.edge_mem⟩ : E(G)) ≠ e := fun heq ↦ he.1 (congrArg Subtype.val heq).symm
    rw [walkChain_cons, add_apply, ih he.2, add_zero]
    by_cases ht : (o.tail ⟨f, h.edge_mem⟩ : α) = u
    · rw [stepChain_of_tail_eq o R h ht, Finsupp.single_eq_of_ne hne.symm]
    · rw [stepChain_of_tail_ne o R h ht, neg_apply, Finsupp.single_eq_of_ne hne.symm,
        neg_zero]

/-- For a walk following orientation `o`, every edge coefficient of `o.walkChain R p` equals its
traversal multiplicity `(p.edges.count e.1 : R)`. -/
theorem walkChain_apply_of_followsOrientation [DecidableEq β] (o : G.Orientation) (R : Type*)
    [Ring R] {x y : α} {p : G.Walk x y} (hp : p.FollowsOrientation o) (e : E(G)) :
    o.walkChain R p e = (p.edges.count e.val : R) := by
  classical
  induction p with
  | nil => simp
  | @cons _ _ _ f h _ ih =>
    obtain ⟨ht, _, hq⟩ := (Walk.followsOrientation_cons h _).mp hp
    rw [walkChain_cons, stepChain_of_tail_eq o R h ht, add_apply, Finsupp.single_apply,
      ih hq, Walk.edges_cons, List.count_cons]
    by_cases hfe : f = e.val
    · simp [hfe, add_comm]
    · have hne : (⟨f, h.edge_mem⟩ : E(G)) ≠ e := fun eq ↦ hfe (congrArg Subtype.val eq)
      simp [hfe, hne.symm]

/-- For a trail following orientation `o` (such as a directed elementary circuit), `o.walkChain R p`
is the `0`/`1` indicator of `p.edges`. -/
theorem walkChain_apply_of_followsOrientation_of_isTrail (o : G.Orientation) (R : Type*) [Ring R]
    {x y : α} {p : G.Walk x y} (hp : p.FollowsOrientation o) (htr : p.IsTrail)
    [DecidablePred (· ∈ p.edges)] (e : E(G)) :
    o.walkChain R p e = if e.val ∈ p.edges then 1 else 0 := by
  classical
  rw [walkChain_apply_of_followsOrientation o R hp e]
  by_cases he : e.val ∈ p.edges
  · simp [he, List.count_eq_one_of_mem ((Walk.isTrail_def p).mp htr) he]
  · simp [he, List.count_eq_zero_of_not_mem he]

/-- In any trail `p`, every edge `e` traversed by `p` has coefficient `1` or `-1` in
`o.walkChain R p`. -/
theorem walkChain_apply_mem_edges_of_isTrail (o : G.Orientation) (R : Type*) [Ring R]
    {x y : α} {p : G.Walk x y} (htr : p.IsTrail) {e : E(G)} (he : e.val ∈ p.edges) :
    o.walkChain R p e = 1 ∨ o.walkChain R p e = -1 := by
  induction p with
  | nil => simp at he
  | @cons u _ _ f h q ih =>
    have hnodup : (f :: q.edges).Nodup := by
      simpa only [Walk.isTrail_def, Walk.edges_cons] using htr
    obtain ⟨hf_not_q, hq_nodup⟩ := List.nodup_cons.mp hnodup
    rw [Walk.edges_cons, List.mem_cons] at he
    rw [walkChain_cons, add_apply]
    rcases he with hfe | heq
    · have hf : (⟨f, h.edge_mem⟩ : E(G)) = e := Subtype.ext hfe.symm
      rw [walkChain_apply_eq_zero_of_notMem o R q (hfe ▸ hf_not_q), add_zero]
      by_cases ht : (o.tail ⟨f, h.edge_mem⟩ : α) = u
      · rw [stepChain_of_tail_eq o R h ht, hf, Finsupp.single_eq_same]; exact Or.inl rfl
      · rw [stepChain_of_tail_ne o R h ht, neg_apply, hf, Finsupp.single_eq_same]
        exact Or.inr rfl
    · have hne : (⟨f, h.edge_mem⟩ : E(G)) ≠ e := fun eq ↦ by
        have heqf : f = e.val := congrArg Subtype.val eq
        exact hf_not_q (heqf ▸ heq)
      have hs0 : o.stepChain R h e = 0 := by
        by_cases ht : (o.tail ⟨f, h.edge_mem⟩ : α) = u
        · rw [stepChain_of_tail_eq o R h ht, Finsupp.single_eq_of_ne hne.symm]
        · rw [stepChain_of_tail_ne o R h ht, neg_apply, Finsupp.single_eq_of_ne hne.symm,
            neg_zero]
      rw [hs0, zero_add]
      exact ih ((Walk.isTrail_def q).mpr hq_nodup) heq

/-- Every cycle `c : G.Walk x x` (`c.IsCycle`) has nonzero `walkChain` over any nontrivial ring. -/
theorem walkChain_ne_zero_of_isCycle (o : G.Orientation) (R : Type*) [Ring R] [Nontrivial R]
    {x : α} {c : G.Walk x x} (hc : c.IsCycle) : o.walkChain R c ≠ 0 := by
  have henil : c.edges ≠ [] := by cases c with | nil => exact absurd rfl hc.ne_nil | cons => simp
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges henil
  intro hz
  have hval := congrArg (fun z : E(G) →₀ R ↦ z ⟨e, c.edges_subset_edgeSet he⟩) hz
  rw [zero_apply] at hval
  rcases o.walkChain_apply_mem_edges_of_isTrail R hc.isTrail
      (e := ⟨e, c.edges_subset_edgeSet he⟩) he with h1 | h1
  · exact one_ne_zero (h1.symm.trans hval)
  · exact neg_ne_zero.mpr one_ne_zero (h1.symm.trans hval)

/-- Reversing a walk without loop edges negates its `walkChain`. -/
theorem walkChain_reverse_of_forall_not_isLoopAt (o : G.Orientation) (R : Type*) [Ring R]
    {x y : α} {p : G.Walk x y} (hnl : ∀ e ∈ p.edges, ∀ v, ¬ G.IsLoopAt e v) :
    o.walkChain R p.reverse = -o.walkChain R p := by
  induction p with
  | nil => simp
  | @cons u _ _ f h _ ih =>
    rw [Walk.reverse_cons, walkChain_append, walkChain_toWalk, walkChain_cons,
      ih (fun e he ↦ hnl e (by simp [he])),
      stepChain_symm_of_ne o R h (fun huv ↦ hnl f (by simp) u (huv ▸ h)), neg_add, add_comm]

end WalkChains

end Orientation

/-- Reversing a path always negates its `walkChain`. -/
theorem Walk.IsPath.walkChain_reverse {α : Type u} {β : Type v} {G : Graph α β}
    (o : G.Orientation) (R : Type*) [Ring R] {x y : α} {p : G.Walk x y} (hp : p.IsPath) :
    o.walkChain R p.reverse = -o.walkChain R p :=
  o.walkChain_reverse_of_forall_not_isLoopAt R fun _ he v hl ↦
    hp.not_isLoopAt_of_mem_edges he v hl

namespace Orientation

section WalkChains

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- On a loopless multigraph, reversing any walk negates its `walkChain`. -/
@[simp] theorem walkChain_reverse [G.Loopless] (o : G.Orientation) (R : Type*) [Ring R]
    {x y : α} (p : G.Walk x y) : o.walkChain R p.reverse = -o.walkChain R p :=
  o.walkChain_reverse_of_forall_not_isLoopAt R fun e _ v ↦ G.not_isLoopAt e v

/-- Over `ZMod 2`, reversing any walk preserves its `walkChain`. -/
@[simp] theorem walkChain_reverse_zmodTwo (o : G.Orientation) {x y : α} (p : G.Walk x y) :
    o.walkChain (ZMod 2) p.reverse = o.walkChain (ZMod 2) p := by
  induction p with | nil => simp | cons _ _ _ ih =>
    rw [Walk.reverse_cons, walkChain_append, walkChain_toWalk, walkChain_cons, ih,
      stepChain_zmodTwo, stepChain_zmodTwo, add_comm]

/-- **Telescoping boundary formula**: for any walk `p : G.Walk x y` starting at `hx : x ∈ V(G)`,
`o.boundaryMap R (o.walkChain R p) = Finsupp.single ⟨x, hx⟩ 1 - Finsupp.single ⟨y, _⟩ 1`. -/
@[simp] theorem boundaryMap_walkChain (o : G.Orientation) (R : Type*) [Ring R]
    {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    o.boundaryMap R (o.walkChain R p) =
      Finsupp.single ⟨x, hx⟩ 1 - Finsupp.single ⟨y, p.end_mem_vertexSet hx⟩ 1 := by
  induction p with
  | nil => simp
  | @cons _ _ _ _ h _ ih =>
    rw [walkChain_cons, map_add, boundaryMap_stepChain, ih h.right_mem]; abel

/-- Every closed walk `p : G.Walk x x` defines a cycle in `o.cycleSpace R`. -/
theorem walkChain_mem_cycleSpace (o : G.Orientation) (R : Type*) [Ring R]
    {x : α} (p : G.Walk x x) : o.walkChain R p ∈ o.cycleSpace R := by
  cases p with | nil => simp | cons e h q =>
    rw [mem_cycleSpace_iff, boundaryMap_walkChain o R (Walk.cons e h q) h.left_mem, sub_self]

end WalkChains

/-! ### 3. Forest Vanishing, Fundamental Cycles, and Free Basis -/

section FundamentalCycleBasis

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Forest vanishing by leaf peeling**: if `z ∈ o.cycleSpace R` is supported on an edge subset
`B` such that `G.restrict B` is a forest, then `z = 0`. Holds with no finiteness assumptions on
`G` and over any ring `R`. -/
theorem eq_zero_of_isForest_restrict_of_mem_cycleSpace (o : G.Orientation) (R : Type*) [Ring R]
    {B : Set β} (hBF : (G.restrict B).IsForest) {z : E(G) →₀ R}
    (hz : z ∈ o.cycleSpace R) (hsupp : ∀ e ∈ z.support, e.val ∈ B) : z = 0 := by
  classical
  by_contra hz0
  let S : Finset β := z.support.image Subtype.val
  have hSne : S.Nonempty := Finset.image_nonempty.mpr (Finsupp.support_nonempty_iff.mpr hz0)
  let U : Set α := {v : α | ∃ f ∈ (S : Set β), G.Inc f v}
  let K : Graph α β := (G.induce U).restrict (S : Set β)
  have hKG : K ≤ G := restrict_le.trans (induce_le fun _ ⟨_, _, hinc⟩ ↦ hinc.vertex_mem)
  have hKB : K ≤ G.restrict B := by
    refine (Compatible.of_le_le hKG restrict_le).le_iff.mpr
      ⟨fun _ hx ↦ hKG.vertexSet_mono hx, fun f hf ↦ ?_⟩
    obtain ⟨_, _, hxy⟩ := exists_isLink_of_mem_edgeSet hf; rw [restrict_isLink] at hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hxy.1) with ⟨e, he, rfl⟩
    exact ⟨e.property, hsupp e he⟩
  have hKF : K.IsForest := hBF.anti hKB
  have hVKfin : Finite V(K) := by
    let W : Finset α := z.support.image (fun e ↦ (o.tail e).val) ∪
      z.support.image (fun e ↦ (o.head e).val)
    refine Set.Finite.to_subtype (W.finite_toSet.subset fun v hv ↦ ?_)
    simp only [K, vertexSet_restrict, vertexSet_induce, U] at hv
    rcases hv with ⟨f, hfS, ⟨w, hw⟩⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hfS) with ⟨e, he, rfl⟩
    rcases hw.eq_and_eq_or_eq_and_eq (o.isLink e) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, h1.symm⟩))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, h1.symm⟩))
  obtain ⟨e₀, he₀S⟩ := hSne; rcases Finset.mem_image.mp he₀S with ⟨e₀', _, rfl⟩
  have he₀K : K.IsLink e₀'.val (o.tail e₀').val (o.head e₀').val :=
    ⟨Finset.mem_coe.mpr he₀S, o.isLink e₀',
      ⟨e₀'.val, Finset.mem_coe.mpr he₀S, (o.isLink e₀').inc_left⟩,
      ⟨e₀'.val, Finset.mem_coe.mpr he₀S, (o.isLink e₀').inc_right⟩⟩
  let C : K.ConnectedComponent := K.connectedComponentOf (o.tail e₀').val he₀K.left_mem
  have hCtree : C.val.IsTree := (isTree_def _).mpr ⟨C.property.connected, hKF.anti C.property.le⟩
  have hCfin : Finite V(C.val) :=
    Set.Finite.to_subtype ((Set.toFinite V(K)).subset C.property.le.vertexSet_mono)
  have hne_xy : (o.tail e₀').val ≠ (o.head e₀').val := fun h ↦
    hKF.loopless.not_isLoopAt e₀'.val (o.tail e₀').val (h ▸ he₀K)
  have hCcard : 2 ≤ V(C.val).ncard := by
    have hpair : ({(o.tail e₀').val, (o.head e₀').val} : Set α) ⊆ V(C.val) :=
      Set.insert_subset (mem_vertexSet_connectedComponentOf_self _)
        (Set.singleton_subset_iff.mpr ((mem_vertexSet_connectedComponentOf_iff _).mpr
          he₀K.reachable))
    calc 2 = ({(o.tail e₀').val, (o.head e₀').val} : Set α).ncard := (ncard_pair hne_xy).symm
      _ ≤ V(C.val).ncard := ncard_le_ncard hpair (Set.toFinite V(C.val))
  obtain ⟨v, -, -, hvC, -⟩ := hCtree.exists_ne_isLeaf hCcard
  have hvK : K.IsLeaf v := by
    have hinc : K.incidenceSet v = C.val.incidenceSet v :=
      Set.ext fun f ↦ (C.property.isClosedSubgraph.inc_congr hvC.vertex_mem).symm
    have hloop : K.loopSet v = C.val.loopSet v :=
      Set.ext fun f ↦ (C.property.isClosedSubgraph.isLink_congr hvC.vertex_mem).symm
    rw [isLeaf_def, hinc, hloop]
    exact ⟨C.property.le.vertexSet_mono hvC.vertex_mem, hvC.loopSet_eq_empty,
        hvC.encard_incidenceSet⟩
  obtain ⟨⟨f₁, hf₁K, hf₁_uniq⟩, _⟩ := isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hvK
  have hf₁S : f₁ ∈ S := by
    obtain ⟨w, hw⟩ := hf₁K; rw [restrict_isLink] at hw; exact Finset.mem_coe.mp hw.1
  rcases Finset.mem_image.mp hf₁S with ⟨e₁, he₁, rfl⟩
  have hlink_mem : ∀ e : E(G), e ∈ z.support → K.IsLink e.val (o.tail e).val (o.head e).val :=
    fun e he ↦ ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he), o.isLink e,
      ⟨e.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he), o.tail_inc e⟩,
      ⟨e.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he), o.head_inc e⟩⟩
  have hneq_th : o.tail e₁ ≠ o.head e₁ := fun hth ↦ by
    obtain ⟨_, hw⟩ := hf₁K
    have hv1 : v = (o.tail e₁).val := by
      rcases (hw.mono hKG).eq_and_eq_or_eq_and_eq (o.isLink e₁) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact h1.trans (congrArg Subtype.val hth.symm)
    exact hKF.loopless.not_isLoopAt e₁.val v <| by simpa [hv1, hth] using hlink_mem e₁ he₁
  have hvG : v ∈ V(G) := hKG.vertexSet_mono hvK.vertex_mem
  have hbv := congrArg (fun t : V(G) →₀ R ↦ t ⟨v, hvG⟩) (mem_cycleSpace_iff.mp hz)
  rw [boundaryMap_apply_vertex, zero_apply, Finsupp.sum, Finset.sum_eq_single e₁] at hbv
  · obtain ⟨_, hw⟩ := hf₁K
    rcases (hw.mono hKG).eq_and_eq_or_eq_and_eq (o.isLink e₁) with ⟨ht1, _⟩ | ⟨hh1, _⟩
    · have ht1' : o.tail e₁ = ⟨v, hvG⟩ := Subtype.ext ht1.symm
      have hh1' : o.head e₁ ≠ ⟨v, hvG⟩ := fun hh ↦ hneq_th (ht1'.trans hh.symm)
      simp only [ht1', hh1', ↓reduceIte, sub_zero] at hbv; exact Finsupp.mem_support_iff.mp he₁ hbv
    · have hh1' : o.head e₁ = ⟨v, hvG⟩ := Subtype.ext hh1.symm
      have ht1' : o.tail e₁ ≠ ⟨v, hvG⟩ := fun ht ↦ hneq_th (ht.trans hh1'.symm)
      simp only [ht1', hh1', ↓reduceIte, zero_sub, neg_eq_zero] at hbv
      exact Finsupp.mem_support_iff.mp he₁ hbv
  · intro e he hne
    have hnot : ¬ ((o.tail e).val = v ∨ (o.head e).val = v) := fun hinc ↦ hne <| Subtype.ext <|
      hf₁_uniq e.val (hinc.elim (fun h1 ↦ h1 ▸ (hlink_mem e he).inc_left)
        (fun h2 ↦ h2 ▸ (hlink_mem e he).inc_right))
    push Not at hnot
    have ht' : o.tail e ≠ ⟨v, hvG⟩ := fun ht ↦ hnot.1 (congrArg Subtype.val ht)
    have hh' : o.head e ≠ ⟨v, hvG⟩ := fun hh ↦ hnot.2 (congrArg Subtype.val hh)
    simp [ht', hh']
  · exact fun hnot ↦ absurd he₁ hnot

/-- In any forest `G` (finite or infinite), every cycle `z ∈ o.cycleSpace R` is `0`. -/
theorem eq_zero_of_isForest_of_mem_cycleSpace (o : G.Orientation) (R : Type*) [Ring R]
    (hF : G.IsForest) {z : E(G) →₀ R} (hz : z ∈ o.cycleSpace R) : z = 0 :=
  o.eq_zero_of_isForest_restrict_of_mem_cycleSpace R (by simpa using hF) hz fun e _ ↦ e.property

/-- **Forest vanishing characterization**: over any nontrivial ring `R` and any multigraph `G`
(finite or infinite), `o.cycleSpace R = ⊥` if and only if `G.IsForest`. -/
theorem cycleSpace_eq_bot_iff_isForest (o : G.Orientation) (R : Type*) [Ring R] [Nontrivial R] :
    o.cycleSpace R = ⊥ ↔ G.IsForest := by
  refine ⟨fun hbot ↦ isForest_def.mpr fun _ c hc ↦ ?_, fun hF ↦ ?_⟩
  · have hmem := o.walkChain_mem_cycleSpace R c
    rw [hbot, Submodule.mem_bot] at hmem
    exact o.walkChain_ne_zero_of_isCycle R hc hmem
  · rw [Submodule.eq_bot_iff]; exact fun _ hz ↦ o.eq_zero_of_isForest_of_mem_cycleSpace R hF hz

end FundamentalCycleBasis

end Orientation

section FundamentalCycles

variable {α : Type u} {β : Type v} {G F : Graph α β}

/-- The unique path in a spanning forest `F` joining `o.head e` back to `o.tail e` for a
co-forest edge `e ∈ E(G) \ E(F)`. -/
noncomputable def IsSpanningForest.chordPath (hF : F.IsSpanningForest G)
    (o : G.Orientation) (e : ↑(E(G) \ E(F))) :
    F.Walk (o.head ⟨e.val, e.property.1⟩).val (o.tail ⟨e.val, e.property.1⟩).val :=
  Classical.choose (hF.reachable_iff.mpr
      (o.isLink ⟨e.val, e.property.1⟩).reachable.symm).exists_isPath

/-- `Graph.IsSpanningForest.chordPath` is a path in `F`. -/
theorem IsSpanningForest.chordPath_isPath (hF : F.IsSpanningForest G)
    (o : G.Orientation) (e : ↑(E(G) \ E(F))) : (hF.chordPath o e).IsPath :=
  Classical.choose_spec (hF.reachable_iff.mpr
      (o.isLink ⟨e.val, e.property.1⟩).reachable.symm).exists_isPath

/-- The fundamental cycle walk in `G` associated to a co-forest edge `e ∈ E(G) \ E(F)` of a
spanning forest `F`: traverse `e` from `o.tail e` to `o.head e`, then return via `chordPath`. -/
noncomputable def IsSpanningForest.fundamentalCycleWalk (hF : F.IsSpanningForest G)
    (o : G.Orientation) (e : ↑(E(G) \ E(F))) :
    G.Walk (o.tail ⟨e.val, e.property.1⟩).val (o.tail ⟨e.val, e.property.1⟩).val :=
  Walk.cons e.val (o.isLink ⟨e.val, e.property.1⟩) ((hF.chordPath o e).mapLe hF.le)

/-- Every fundamental cycle walk is a genuine cycle (`Walk.IsCycle`) in `G`. -/
theorem IsSpanningForest.fundamentalCycleWalk_isCycle (hF : F.IsSpanningForest G)
    (o : G.Orientation) (e : ↑(E(G) \ E(F))) : (hF.fundamentalCycleWalk o e).IsCycle := by
  dsimp only [IsSpanningForest.fundamentalCycleWalk]; rw [Walk.cons_isCycle_iff]
  refine ⟨(hF.chordPath_isPath o e).mapLe hF.le, fun he ↦ ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at he; exact e.property.2
      ((hF.chordPath o e).edges_subset_edgeSet he)

/-- The fundamental cycle vector in `o.cycleSpace R` for a co-forest edge `e ∈ E(G) \ E(F)`. -/
noncomputable def IsSpanningForest.fundamentalCycle (hF : F.IsSpanningForest G)
    (o : G.Orientation) (R : Type*) [Ring R] (e : ↑(E(G) \ E(F))) : o.cycleSpace R :=
  ⟨o.walkChain R (hF.fundamentalCycleWalk o e), o.walkChain_mem_cycleSpace R _⟩

/-- Every fundamental cycle evaluates to `1` on its defining co-forest edge. -/
@[simp] theorem IsSpanningForest.fundamentalCycle_apply_self (hF : F.IsSpanningForest G)
    (o : G.Orientation) (R : Type*) [Ring R] (e : ↑(E(G) \ E(F))) :
    (hF.fundamentalCycle o R e : E(G) →₀ R) ⟨e.val, e.property.1⟩ = 1 := by
  dsimp only [IsSpanningForest.fundamentalCycle, IsSpanningForest.fundamentalCycleWalk]
  rw [Orientation.walkChain_cons, add_apply,
    Orientation.stepChain_of_tail_eq o R
        (o.isLink ⟨e.val, e.property.1⟩) rfl, Finsupp.single_eq_same,
    o.walkChain_apply_eq_zero_of_notMem R _ (fun he ↦ by
      rw [Walk.edges_mapLe_eq_edges] at he
      exact e.property.2 ((hF.chordPath o e).edges_subset_edgeSet he)), add_zero]

/-- A fundamental cycle evaluates to `0` on every edge outside `E(F)` other than its defining
co-forest edge. -/
theorem IsSpanningForest.fundamentalCycle_apply_of_ne (hF : F.IsSpanningForest G)
    (o : G.Orientation) (R : Type*) [Ring R] (e : ↑(E(G) \ E(F)))
    {f : E(G)} (hfF : f.val ∉ E(F)) (hne : f.val ≠ e.val) :
    (hF.fundamentalCycle o R e : E(G) →₀ R) f = 0 := by
  dsimp only [IsSpanningForest.fundamentalCycle, IsSpanningForest.fundamentalCycleWalk]
  refine o.walkChain_apply_eq_zero_of_notMem R _ ?_
  rw [Walk.edges_cons, Walk.edges_mapLe_eq_edges, List.mem_cons, not_or]
  exact ⟨hne, fun hf ↦ hfF ((hF.chordPath o e).edges_subset_edgeSet hf)⟩

/-- **Fundamental cycle basis**: for any spanning forest `F` of an arbitrary multigraph `G`, any
orientation `o : G.Orientation`, and any ring `R`, the fundamental cycles indexed by
`↑(E(G) \ E(F))` form an `R`-module basis of `o.cycleSpace R`. -/
noncomputable def IsSpanningForest.fundamentalCycleBasis
    (hF : F.IsSpanningForest G) (o : G.Orientation) (R : Type*) [Ring R] :
    Module.Basis ↑(E(G) \ E(F)) R (o.cycleSpace R) := by
  classical
  let v : ↑(E(G) \ E(F)) → o.cycleSpace R := hF.fundamentalCycle o R
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff]; intro l hl; ext e
    have hval := congrArg (fun z : o.cycleSpace R ↦ (z : E(G) →₀ R) ⟨e.val, e.property.1⟩) hl
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hval
    change (∑ d ∈ l.support, (l d • v d : o.cycleSpace R)).val ⟨e.val, e.property.1⟩ = 0 at hval
    have hterm : ∀ d ∈ l.support,
        ((l d • v d : o.cycleSpace R) : E(G) →₀ R) ⟨e.val, e.property.1⟩ =
          if d = e then l e else 0 := fun d _ ↦ by
      by_cases hde : d = e
      · subst hde; simp [v]
      · have hne : (⟨e.val, e.property.1⟩ : E(G)).val ≠ d.val := fun h ↦ hde (Subtype.ext h.symm)
        simp [v, hde, hF.fundamentalCycle_apply_of_ne o R d e.property.2 hne]
    rw [Submodule.coe_sum, sum_apply, Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq'] at hval
    by_cases he : e ∈ l.support <;> [simpa [he] using hval; exact Finsupp.notMem_support_iff.mp he]
  have hspan : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro z _
    let j : ↑(E(G) \ E(F)) → E(G) := fun e ↦ ⟨e.val, e.property.1⟩
    have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : E(G) → β) h)
    let s : Finset ↑(E(G) \ E(F)) := (z : E(G) →₀ R).support.preimage j hj.injOn
    let w : o.cycleSpace R := ∑ e ∈ s, (z : E(G) →₀ R) (j e) • v e
    have hr_supp : ∀ f ∈ ((z - w : o.cycleSpace R) : E(G) →₀ R).support, f.val ∈ E(F) := by
      intro f hf; by_contra hfF
      let e : ↑(E(G) \ E(F)) := ⟨f.val, f.property, hfF⟩
      have hwe : (w : E(G) →₀ R) f = (z : E(G) →₀ R) f := by
        simp only [w, Submodule.coe_sum, sum_apply]
        have hterm : ∀ d ∈ s,
            (((z : E(G) →₀ R) (j d) • v d : o.cycleSpace R) : E(G) →₀ R) f =
              if d = e then (z : E(G) →₀ R) f else 0 := fun d _ ↦ by
          by_cases hde : d = e
          · subst hde
            change (z : E(G) →₀ R) f *
                (hF.fundamentalCycle o R e : E(G) →₀ R) ⟨e.val, e.property.1⟩ = _
            simp
          · have hne : f.val ≠ d.val := fun h ↦ hde (Subtype.ext h.symm)
            simp [v, hde, hF.fundamentalCycle_apply_of_ne o R d hfF hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        by_cases he_mem : e ∈ s
        · simp [he_mem]
        · simp only [he_mem, ↓reduceIte]
          exact (Finsupp.notMem_support_iff.mp fun h ↦ he_mem (Finset.mem_preimage.mpr h)).symm
      exact Finsupp.mem_support_iff.mp hf
        (by change (z : E(G) →₀ R) f - (w : E(G) →₀ R) f = 0; rw [hwe, sub_self])
    have hBF : (G.restrict E(F)).IsForest := by
      have hEq : G.restrict E(F) = F := Graph.ext (by simp [hF.vertexSet_eq]) fun f a b ↦ by
        simp only [restrict_isLink]
        exact ⟨fun ⟨hf, hab⟩ ↦ (hF.le.isLink_iff hf).mpr hab,
          fun hab ↦ ⟨hab.edge_mem, hab.mono hF.le⟩⟩
      rw [hEq]; exact hF.isForest
    have hzw : z = w := sub_eq_zero.mp (Subtype.ext
      (o.eq_zero_of_isForest_restrict_of_mem_cycleSpace R hBF (z - w).property hr_supp))
    exact hzw ▸ Submodule.sum_mem _
      fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  exact Module.Basis.mk hli hspan

namespace Orientation

/-- Every oriented cycle space `o.cycleSpace R` is a free `R`-module, with no finiteness
assumption on `G` and no commutativity assumption on `R`. -/
noncomputable instance instModuleFreeCycleSpace (o : G.Orientation) (R : Type*) [Ring R] :
    Module.Free R (o.cycleSpace R) := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  exact Module.Free.of_basis (hF.fundamentalCycleBasis o R)

/-- When `E(G)` is finite, `o.cycleSpace R` is a finitely generated free `R`-module. -/
instance instModuleFiniteCycleSpace [Finite E(G)] (o : G.Orientation) (R : Type*) [Ring R] :
    Module.Finite R (o.cycleSpace R) := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  have : Finite ↑(E(G) \ E(F)) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset Set.sdiff_subset)
  exact Module.Finite.of_basis (hF.fundamentalCycleBasis o R)

end Orientation

end FundamentalCycles

/-! ### 4. Boundary Image, Cycle-Space Dimension, and Berge's Bound -/

namespace Orientation

section DimensionAndBerge

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Connected-component sum map `(V(G) →₀ R) →ₗ[R] (G.ConnectedComponent →₀ R)` summing the
coefficients of vertices within each connected component of `G`. -/
noncomputable def componentSum (G : Graph α β) (R : Type*) [Ring R] :
    (V(G) →₀ R) →ₗ[R] (G.ConnectedComponent →₀ R) :=
  Finsupp.lmapDomain R R fun v : V(G) ↦ G.connectedComponentOf v.val v.property

/-- Evaluation of `Graph.Orientation.componentSum` on a single vertex. -/
@[simp] theorem componentSum_single (G : Graph α β) (R : Type*) [Ring R] (v : V(G)) (c : R) :
    componentSum G R (Finsupp.single v c) =
      Finsupp.single (G.connectedComponentOf v.val v.property) c := by
  rw [componentSum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Every boundary `o.boundaryMap R z` vanishes under `componentSum G R`. -/
@[simp] theorem componentSum_comp_boundaryMap (o : G.Orientation) (R : Type*) [Ring R] :
    (componentSum G R).comp (o.boundaryMap R) = 0 := by
  refine Finsupp.lhom_ext fun e c ↦ ?_
  have hcomp : G.connectedComponentOf (o.tail e).val (o.tail e).property =
      G.connectedComponentOf (o.head e).val (o.head e).property :=
    (connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr (o.isLink e).reachable
  simp [hcomp]

private lemma exists_component_roots (G : Graph α β) :
    ∃ root : G.ConnectedComponent → V(G),
      ∀ C, G.connectedComponentOf (root C).val (root C).property = C := by
  choose root hr using fun C : G.ConnectedComponent ↦ C.property.nonempty
  exact ⟨fun C ↦ ⟨root C, C.property.le.vertexSet_mono (hr C)⟩,
    fun C ↦ (ConnectedComponent.eq_connectedComponentOf (hr C)).symm⟩

private lemma componentSum_apply_eq_sum (G : Graph α β) (R : Type*) [Ring R] (g : V(G) →₀ R)
    (C : G.ConnectedComponent) :
    componentSum G R g C =
      ∑ v ∈ g.support, @ite R (G.connectedComponentOf v.val v.property = C)
        (Classical.propDecidable _) (g v) 0 := by
  classical
  rw [componentSum, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [Finsupp.single_apply, eq_comm]

/-- **Image of the oriented boundary map**: for any multigraph `G` and ring `R`,
`LinearMap.range (o.boundaryMap R) = LinearMap.ker (componentSum G R)`. -/
theorem range_boundaryMap_eq_ker_componentSum (o : G.Orientation) (R : Type*) [Ring R] :
    LinearMap.range (o.boundaryMap R) = LinearMap.ker (componentSum G R) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩; exact LinearMap.congr_fun (o.componentSum_comp_boundaryMap R) z
  · intro g hg
    rw [LinearMap.mem_ker] at hg
    obtain ⟨root, hroot⟩ := exists_component_roots G
    have hwalk : ∀ v : V(G), ∃ _ : G.Walk v.val (root
        (G.connectedComponentOf v.val v.property)).val, True :=
      fun v ↦ by
        have hreach : G.Reachable v.val (root (G.connectedComponentOf v.val v.property)).val := by
          rw [← connectedComponentOf_eq_connectedComponentOf_iff v.property _]; exact (hroot _).symm
        obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hreach; exact ⟨p, trivial⟩
    choose p _ using hwalk
    refine ⟨g.sum (fun v c ↦ c • o.walkChain R (p v)), ?_⟩
    rw [Finsupp.sum, map_sum]
    simp_rw [map_smul, boundaryMap_walkChain o R (p _) (Subtype.prop _)]
    have hend : ∀ v : V(G), (⟨(root (G.connectedComponentOf v.val v.property)).val,
        (p v).end_mem_vertexSet v.property⟩ : V(G)) =
            root (G.connectedComponentOf v.val v.property) :=
      fun _ ↦ Subtype.ext rfl
    simp_rw [hend, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Finset.sum_sub_distrib]
    have hsum_g : (∑ v ∈ g.support, Finsupp.single v (g v)) = g := by
      change (g.sum fun v c ↦ Finsupp.single v c) = g; exact Finsupp.sum_single g
    suffices hzero : (∑ v ∈ g.support,
        Finsupp.single (root (G.connectedComponentOf v.val v.property)) (g v)) = 0 by
      rw [hsum_g, hzero, sub_zero]
    ext w
    rw [sum_apply, zero_apply]
    by_cases hw : ∃ C : G.ConnectedComponent, root C = w
    · obtain ⟨C, rfl⟩ := hw
      have hC := congrArg (fun t : G.ConnectedComponent →₀ R ↦ t C) hg
      rw [componentSum_apply_eq_sum, zero_apply] at hC
      rw [← hC]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finsupp.single_apply]
      by_cases hvc : G.connectedComponentOf v.val v.property = C
      · simp [hvc]
      · have hne : root (G.connectedComponentOf v.val v.property) ≠ root C := fun hreq ↦
          hvc (by rw [← hroot (G.connectedComponentOf v.val v.property), hreq, hroot C])
        simp [hvc, hne.symm]
    · push Not at hw
      exact Finset.sum_eq_zero fun v _ ↦
        Finsupp.single_eq_of_ne (hw (G.connectedComponentOf v.val v.property)).symm

/-- **Free basis of the boundary image**: `LinearMap.range (o.boundaryMap R)` is a free `R`-module
with basis indexed by the non-root vertices of `G`. -/
theorem range_boundaryMap_basis (o : G.Orientation) (R : Type*) [Ring R] :
    ∃ (root : G.ConnectedComponent → V(G)),
      (∀ C, G.connectedComponentOf (root C).val (root C).property = C) ∧
      Nonempty (Module.Basis {v : V(G) // v ≠ root (G.connectedComponentOf v.val v.property)} R
        (LinearMap.range (o.boundaryMap R))) := by
  classical
  obtain ⟨root, hroot⟩ := exists_component_roots G
  refine ⟨root, hroot, ⟨?_⟩⟩
  let I := {v : V(G) // v ≠ root (G.connectedComponentOf v.val v.property)}
  let bvec : I → V(G) →₀ R := fun v ↦
    Finsupp.single v.val (1 : R) -
        Finsupp.single (root (G.connectedComponentOf v.val.val v.val.property)) 1
  have hbmem : ∀ v : I, bvec v ∈ LinearMap.range (o.boundaryMap R) := fun v ↦ by
    rw [o.range_boundaryMap_eq_ker_componentSum, LinearMap.mem_ker, map_sub,
      componentSum_single, componentSum_single, hroot, sub_self]
  let b : I → LinearMap.range (o.boundaryMap R) := fun v ↦ ⟨bvec v, hbmem v⟩
  have hne_root : ∀ (u : I) {w : V(G)}, w ≠ root (G.connectedComponentOf w.val w.property) →
      root (G.connectedComponentOf u.val.val u.val.property) ≠ w := fun u w hw heq ↦
    hw (by rw [(by rw [← heq, hroot] : G.connectedComponentOf w.val w.property =
        _)]; exact heq.symm)
  have hli : LinearIndependent R b := by
    rw [linearIndependent_iff]; intro l hl; ext v
    have hval := congrArg (fun x : LinearMap.range (o.boundaryMap R) ↦ (x : V(G) →₀ R) v.val) hl
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hval
    change (∑ u ∈ l.support, (l u • b u : LinearMap.range (o.boundaryMap R))).val v.val = 0 at hval
    have hterm : ∀ u ∈ l.support,
        ((l u • b u : LinearMap.range (o.boundaryMap R)) : V(G) →₀ R) v.val =
          if u = v then l v else 0 := fun u _ ↦ by
      by_cases huv : u = v
      · subst huv; simp only [Submodule.coe_smul, smul_apply, smul_eq_mul,
          b, bvec, sub_apply, Finsupp.single_eq_same]
        rw [Finsupp.single_eq_of_ne (hne_root u u.property).symm]; simp
      · simp only [Submodule.coe_smul, smul_apply, smul_eq_mul, b, bvec,
          sub_apply]
        rw [Finsupp.single_eq_of_ne (fun h ↦ huv (Subtype.ext h.symm)),
          Finsupp.single_eq_of_ne (hne_root u v.property).symm]; simp [huv]
    rw [Submodule.coe_sum, sum_apply, Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq'] at hval
    by_cases hv : v ∈ l.support <;> [simpa [hv] using hval; exact Finsupp.notMem_support_iff.mp hv]
  have hspan : ⊤ ≤ Submodule.span R (Set.range b) := by
    intro g _
    have hker : (g : V(G) →₀ R) ∈ LinearMap.ker (componentSum G R) :=
      o.range_boundaryMap_eq_ker_componentSum R ▸ g.property
    rw [LinearMap.mem_ker] at hker
    let term : V(G) → R → LinearMap.range (o.boundaryMap R) := fun u c ↦
      if h : u = root (G.connectedComponentOf u.val u.property) then 0 else c • b ⟨u, h⟩
    let w : LinearMap.range (o.boundaryMap R) := (g : V(G) →₀ R).sum term
    have hw_mem : w ∈ Submodule.span R (Set.range b) := by
      refine Submodule.sum_mem _ fun u _ ↦ ?_; dsimp only [term]; split_ifs with h
      · exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u, h⟩, rfl⟩)
    have hgw : g = w := Subtype.ext <| by
      ext u₀
      simp only [w, Finsupp.sum, Submodule.coe_sum, sum_apply]
      by_cases hu₀ : u₀ = root (G.connectedComponentOf u₀.val u₀.property)
      · obtain ⟨C, rfl⟩ : ∃ C : G.ConnectedComponent, root C = u₀ :=
          ⟨G.connectedComponentOf u₀.val u₀.property, hu₀.symm⟩
        have hC := congrArg (fun t : G.ConnectedComponent →₀ R ↦ t C) hker
        rw [componentSum_apply_eq_sum, zero_apply] at hC
        have hterm : ∀ u ∈ (g : V(G) →₀ R).support,
            ((term u ((g : V(G) →₀ R) u) : LinearMap.range (o.boundaryMap R)) : V(G) →₀ R)
              (root C) = (if G.connectedComponentOf u.val u.property =
                  C then -(g : V(G) →₀ R) u else 0) +
                (if u = root C then (g : V(G) →₀ R) (root C) else 0) := fun u _ ↦ by
          by_cases hru : u = root (G.connectedComponentOf u.val u.property)
          · dsimp only [term]; rw [dite_eq_left hru, Submodule.coe_zero, zero_apply]
            by_cases huc : G.connectedComponentOf u.val u.property = C
            · have hur : u = root C := hru.trans (congrArg root huc); subst hur; simp [huc]
            · have hur : u ≠ root C := fun heq ↦ huc (by rw [heq, hroot C]); simp [huc, hur]
          · dsimp only [term]; rw [dite_eq_right hru]
            simp only [Submodule.coe_smul, smul_apply, smul_eq_mul, b, bvec,
              sub_apply]
            by_cases huc : G.connectedComponentOf u.val u.property = C
            · have hur : u ≠ root C := fun heq ↦ hru (by rw [heq, hroot C])
              rw [Finsupp.single_eq_of_ne hur.symm, huc, Finsupp.single_eq_same]; simp [hur]
            · have hur : u ≠ root C := fun heq ↦ huc (by rw [heq, hroot C])
              have hner : root (G.connectedComponentOf u.val u.property) ≠ root C := fun heq ↦
                huc (by rw [← hroot (G.connectedComponentOf u.val u.property), heq, hroot C])
              rw [Finsupp.single_eq_of_ne hur.symm, Finsupp.single_eq_of_ne hner.symm]
              simp [huc, hur]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have hneg0 : (∑ u ∈ (g : V(G) →₀ R).support,
            if G.connectedComponentOf u.val u.property = C then -(g : V(G) →₀ R) u else 0) = 0 := by
          refine Eq.trans ?_ ((congrArg Neg.neg hC).trans neg_zero)
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huc : G.connectedComponentOf u.val u.property = C <;> simp [huc]
        rw [hneg0, zero_add, Finset.sum_ite_eq']
        by_cases hmem : root C ∈ (g : V(G) →₀ R).support <;>
          simp [hmem, Finsupp.notMem_support_iff.mp]
      · have hterm : ∀ u ∈ (g : V(G) →₀ R).support,
            ((term u ((g : V(G) →₀ R) u) : LinearMap.range (o.boundaryMap R)) : V(G) →₀ R) u₀ =
              if u = u₀ then (g : V(G) →₀ R) u₀ else 0 := fun u _ ↦ by
          by_cases hru : u = root (G.connectedComponentOf u.val u.property)
          · dsimp only [term]; rw [dite_eq_left hru, Submodule.coe_zero, zero_apply]
            by_cases huu : u = u₀ <;> [(subst huu; exact absurd hru hu₀); simp [huu]]
          · dsimp only [term]; rw [dite_eq_right hru]
            simp only [Submodule.coe_smul, smul_apply, smul_eq_mul, b, bvec,
              sub_apply]
            rw [Finsupp.single_eq_of_ne (hne_root ⟨u, hru⟩ hu₀).symm, sub_zero]
            by_cases huu : u = u₀
            · subst huu; simp
            · rw [Finsupp.single_eq_of_ne (Ne.symm huu)]; simp [huu]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        by_cases hu_mem : u₀ ∈ (g : V(G) →₀ R).support <;>
          simp [hu_mem, Finsupp.notMem_support_iff.mp]
    exact hgw ▸ hw_mem
  exact Module.Basis.mk hli hspan

/-- `LinearMap.range (o.boundaryMap R)` is a free `R`-module for any multigraph `G` and ring `R`. -/
noncomputable instance instModuleFreeRangeBoundaryMap (o : G.Orientation) (R : Type*) [Ring R] :
    Module.Free R (LinearMap.range (o.boundaryMap R)) := by
  obtain ⟨_, _, ⟨b⟩⟩ := o.range_boundaryMap_basis R; exact Module.Free.of_basis b

/-- **Rank of the boundary image**: when `V(G)` is finite,
`Module.finrank R (LinearMap.range (o.boundaryMap R)) = V(G).ncard - G.componentCount` over any
ring `R` satisfying `StrongRankCondition R`. -/
theorem finrank_range_boundaryMap [Finite V(G)] (o : G.Orientation) (R : Type*) [Ring R]
    [StrongRankCondition R] :
    Module.finrank R (LinearMap.range (o.boundaryMap R)) = V(G).ncard - G.componentCount := by
  classical
  obtain ⟨root, hroot, ⟨b⟩⟩ := o.range_boundaryMap_basis R
  rw [Module.finrank_eq_nat_card_basis b]
  let e : {v : V(G) // v ≠ root (G.connectedComponentOf v.val v.property)} ⊕ G.ConnectedComponent ≃
      V(G) :=
    { toFun := Sum.elim Subtype.val root
      invFun := fun v ↦
        if h : v = root (G.connectedComponentOf v.val v.property) then
          Sum.inr (G.connectedComponentOf v.val v.property)
        else Sum.inl ⟨v, h⟩
      left_inv := fun x ↦ by
        rcases x with v | C
        · simp [v.property]
        · dsimp only [Sum.elim]
          split_ifs with h <;> [rw [hroot C]; exact absurd (by rw [hroot C]) h]
      right_inv := fun v ↦ by dsimp only; split_ifs with h <;> [exact h.symm; rfl] }
  have heq := Nat.card_congr e
  rw [Nat.card_sum, ← componentCount_def, Nat.card_coe_set_eq] at heq; omega

end DimensionAndBerge

end Orientation

section ConnectedCyclomatic

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- For any connected multigraph `G`, `G.cyclomaticNumber = E(G).ncard + 1 - V(G).ncard`. -/
theorem Connected.cyclomaticNumber_eq (hG : G.Connected) :
    G.cyclomaticNumber = E(G).ncard + 1 - V(G).ncard := by
  rw [cyclomaticNumber_def, componentCount_eq_one_iff.mpr hG]

/-- For a connected finite multigraph `G`, `V(G).ncard + G.cyclomaticNumber = E(G).ncard + 1`. -/
theorem Connected.ncard_vertexSet_add_cyclomaticNumber [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) : V(G).ncard + G.cyclomaticNumber = E(G).ncard + 1 := by
  have hadd := G.ncard_vertexSet_add_cyclomaticNumber
  rwa [componentCount_eq_one_iff.mpr hG] at hadd

/-- Integer-cast cyclomatic identity for a connected finite multigraph `G`:
`(G.cyclomaticNumber : ℤ) = (E(G).ncard : ℤ) + 1 - (V(G).ncard : ℤ)`. -/
theorem Connected.intCast_cyclomaticNumber_eq [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) :
    (G.cyclomaticNumber : ℤ) = (E(G).ncard : ℤ) + 1 - (V(G).ncard : ℤ) := by
  have hadd := hG.ncard_vertexSet_add_cyclomaticNumber; omega

end ConnectedCyclomatic

namespace Orientation

section DimensionAndBerge

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Dimension of the oriented cycle space**: for any finite multigraph `G`, orientation `o`, and
ring `R` satisfying `StrongRankCondition R`,
`Module.finrank R (o.cycleSpace R) = G.cyclomaticNumber`. -/
theorem finrank_cycleSpace [Finite V(G)] [Finite E(G)] (o : G.Orientation) (R : Type*) [Ring R]
    [StrongRankCondition R] : Module.finrank R (o.cycleSpace R) = G.cyclomaticNumber := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  rw [Module.finrank_eq_nat_card_basis (hF.fundamentalCycleBasis o R), Nat.card_coe_set_eq,
    hF.ncard_sdiff_edgeSet_eq_cyclomaticNumber]

/-- **Cardinal rank of the oriented cycle space**: under `[Finite V(G)] [Finite E(G)]` and
`[StrongRankCondition R]`, `Module.rank R (o.cycleSpace R) = (G.cyclomaticNumber : Cardinal)`. -/
theorem rank_cycleSpace [Finite V(G)] [Finite E(G)] (o : G.Orientation) (R : Type*) [Ring R]
    [StrongRankCondition R] : Module.rank R (o.cycleSpace R) = (G.cyclomaticNumber : Cardinal) := by
  rw [← Module.finrank_eq_rank, o.finrank_cycleSpace R]

end DimensionAndBerge

end Orientation

/-- For a connected finite multigraph `G`,
`Module.finrank R (o.cycleSpace R) = E(G).ncard + 1 - V(G).ncard`. -/
theorem Connected.finrank_cycleSpace {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R] :
    Module.finrank R (o.cycleSpace R) = E(G).ncard + 1 - V(G).ncard := by
  rw [o.finrank_cycleSpace R, hG.cyclomaticNumber_eq]

namespace Orientation

section DimensionAndBerge

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Binary cycle-space cardinality**: for any finite multigraph `G` and any orientation `o`,
`Nat.card (o.cycleSpace (ZMod 2)) = 2 ^ G.cyclomaticNumber`. -/
theorem card_cycleSpace_zmodTwo [Finite V(G)] [Finite E(G)] (o : G.Orientation) :
    Nat.card (o.cycleSpace (ZMod 2)) = 2 ^ G.cyclomaticNumber := by
  have : Finite (E(G) →₀ ZMod 2) :=
    Finite.of_equiv _ (Finsupp.equivFunOnFinite : (E(G) →₀ ZMod 2) ≃ (E(G) → ZMod 2)).symm
  have : Finite (o.cycleSpace (ZMod 2)) := Subtype.finite
  cases nonempty_fintype (o.cycleSpace (ZMod 2))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2,
    o.finrank_cycleSpace (ZMod 2)]

/-- **Berge's Cycle-Space Bound (arbitrary index type)**: any linearly independent family of
cycle vectors `v : ι → (E(G) →₀ R)` with `∀ i, v i ∈ o.cycleSpace R` in a finite multigraph
`G` has finite index type `ι` of cardinality at most `G.cyclomaticNumber`. -/
theorem natCard_le_cyclomaticNumber_of_linearIndependent [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R] {ι : Type*}
    {v : ι → (E(G) →₀ R)} (hv_li : LinearIndependent R v) (hv_mem : ∀ i, v i ∈ o.cycleSpace R) :
    Finite ι ∧ Nat.card ι ≤ G.cyclomaticNumber := by
  let w : ι → o.cycleSpace R := fun i ↦ ⟨v i, hv_mem i⟩
  have hcomp : (o.cycleSpace R).subtype ∘ w = v := rfl
  have hw_li : LinearIndependent R w :=
    LinearIndependent.of_comp (o.cycleSpace R).subtype (hcomp.symm ▸ hv_li)
  have hfin : Finite ι := hw_li.finite; cases nonempty_fintype ι
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card, ← o.finrank_cycleSpace R]; exact hw_li.fintype_card_le_finrank

/-- **Berge's Cycle-Space Bound (`Fintype` index)**: any linearly independent family of cycle
vectors `v : ι → (E(G) →₀ R)` with `∀ i, v i ∈ o.cycleSpace R` satisfies
`Fintype.card ι ≤ G.cyclomaticNumber`. -/
theorem fintype_card_le_cyclomaticNumber_of_linearIndependent [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R] {ι : Type*} [Fintype ι]
    {v : ι → (E(G) →₀ R)} (hv_li : LinearIndependent R v) (hv_mem : ∀ i, v i ∈ o.cycleSpace R) :
    Fintype.card ι ≤ G.cyclomaticNumber := by
  rw [← Nat.card_eq_fintype_card]
  exact (o.natCard_le_cyclomaticNumber_of_linearIndependent R hv_li hv_mem).2

/-- **Berge's Independent Cycles Bound**: any family of closed walks `c : ∀ i, G.Walk (u i) (u i)`
whose signed `walkChain`s are linearly independent over `R` has cardinality at most
`G.cyclomaticNumber`. -/
theorem fintype_card_le_cyclomaticNumber_of_linearIndependent_walkChain [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R] {ι : Type*} [Fintype ι]
    {u : ι → α} (c : ∀ i : ι, G.Walk (u i) (u i))
    (hc_li : LinearIndependent R fun i ↦ o.walkChain R (c i)) :
    Fintype.card ι ≤ G.cyclomaticNumber :=
  o.fintype_card_le_cyclomaticNumber_of_linearIndependent R hc_li
    fun i ↦ o.walkChain_mem_cycleSpace R (c i)

end DimensionAndBerge

/-! ### 5. Finite Incidence Matrix Kernel & Rank-Nullity Bridge -/

section IncidenceMatrixBridge

variable {α : Type u} {β : Type v} {G : Graph α β} {R : Type*}

/-- Over a commutative ring `R`, `Finsupp.linearEquivFunOnFinite` intertwines `o.boundaryMap R`
with `(o.incidenceMatrix R).mulVecLin`. -/
theorem linearEquivFunOnFinite_comp_boundaryMap (o : G.Orientation) [CommRing R] [Finite V(G)]
    [Fintype E(G)] :
    (Finsupp.linearEquivFunOnFinite R R V(G)).toLinearMap.comp (o.boundaryMap R) =
      (o.incidenceMatrix R).mulVecLin.comp
        (Finsupp.linearEquivFunOnFinite R R E(G)).toLinearMap := by
  classical
  refine Finsupp.lhom_ext fun e c ↦ ?_; ext w
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Finsupp.linearEquivFunOnFinite_apply, boundaryMap_single, sub_apply,
    Finsupp.single_apply, Finsupp.linearEquivFunOnFinite_single, Matrix.mulVecLin_apply,
    Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [incidenceMatrix_apply]
  by_cases ht : w = o.tail e <;> by_cases hh : w = o.head e <;>
    by_cases heq : o.tail e = o.head e <;> simp [ht, hh, heq, eq_comm]

/-- For a finite multigraph over a commutative ring `R`, the cycle space `o.cycleSpace R` is
linearly equivalent to `LinearMap.ker (o.incidenceMatrix R).mulVecLin`. -/
noncomputable def cycleSpaceFunEquiv (o : G.Orientation) [Finite V(G)] [Fintype E(G)] (R : Type*)
    [CommRing R] : o.cycleSpace R ≃ₗ[R] LinearMap.ker (o.incidenceMatrix R).mulVecLin where
  toFun z := ⟨Finsupp.linearEquivFunOnFinite R R E(G) z.val, by
    rw [LinearMap.mem_ker]
    have hcomp := LinearMap.congr_fun (o.linearEquivFunOnFinite_comp_boundaryMap (R := R)) z.val
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply] at hcomp
    rw [← hcomp, mem_cycleSpace_iff.mp z.property, map_zero]⟩
  invFun f := ⟨(Finsupp.linearEquivFunOnFinite R R E(G)).symm f.val, by
    rw [mem_cycleSpace_iff]; apply (Finsupp.linearEquivFunOnFinite R R V(G)).injective
    have hcomp := LinearMap.congr_fun (o.linearEquivFunOnFinite_comp_boundaryMap (R := R))
      ((Finsupp.linearEquivFunOnFinite R R E(G)).symm f.val)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.apply_symm_apply] at hcomp
    rw [hcomp, LinearMap.mem_ker.mp f.property, map_zero]⟩
  left_inv z := Subtype.ext ((Finsupp.linearEquivFunOnFinite R R E(G)).symm_apply_apply z.val)
  right_inv f := Subtype.ext ((Finsupp.linearEquivFunOnFinite R R E(G)).apply_symm_apply f.val)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Forward application of `Graph.Orientation.cycleSpaceFunEquiv`. -/
@[simp] theorem cycleSpaceFunEquiv_apply (o : G.Orientation) [Finite V(G)] [Fintype E(G)]
    (R : Type*) [CommRing R] (z : o.cycleSpace R) : (o.cycleSpaceFunEquiv R z : E(G) → R) = z := rfl

/-- Inverse application of `Graph.Orientation.cycleSpaceFunEquiv`. -/
@[simp] theorem cycleSpaceFunEquiv_symm_apply (o : G.Orientation) [Finite V(G)] [Fintype E(G)]
    (R : Type*) [CommRing R] (f : LinearMap.ker (o.incidenceMatrix R).mulVecLin) :
    ((o.cycleSpaceFunEquiv R).symm f : E(G) →₀ R) =
      (Finsupp.linearEquivFunOnFinite R R E(G)).symm f.val := rfl

/-- Nullity of the oriented incidence matrix `o.incidenceMatrix R`:
`Module.finrank R (LinearMap.ker (o.incidenceMatrix R).mulVecLin) = G.cyclomaticNumber`. -/
theorem finrank_ker_mulVecLin_incidenceMatrix (o : G.Orientation) [Finite V(G)] [Fintype E(G)]
    (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (LinearMap.ker (o.incidenceMatrix R).mulVecLin) = G.cyclomaticNumber := by
  rw [← (o.cycleSpaceFunEquiv R).finrank_eq, o.finrank_cycleSpace R]

/-- Rank of the oriented incidence matrix `o.incidenceMatrix R`:
`Module.finrank R (LinearMap.range (o.incidenceMatrix R).mulVecLin) =
  V(G).ncard - G.componentCount`. -/
theorem finrank_range_mulVecLin_incidenceMatrix (o : G.Orientation) [Finite V(G)] [Fintype E(G)]
    (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (LinearMap.range (o.incidenceMatrix R).mulVecLin) =
      V(G).ncard - G.componentCount := by
  have hrange : LinearMap.range (o.incidenceMatrix R).mulVecLin =
      (LinearMap.range (o.boundaryMap R)).map
        (Finsupp.linearEquivFunOnFinite R R V(G)).toLinearMap := by
    have h1 := congrArg LinearMap.range (o.linearEquivFunOnFinite_comp_boundaryMap (R := R))
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top] at h1
    exact h1.symm
  rw [hrange, LinearEquiv.finrank_map_eq, o.finrank_range_boundaryMap R]

/-- **Matrix-kernel Berge bound**: any linearly independent family of vectors
`v : ι → (E(G) → R)` satisfying `o.incidenceMatrix R *ᵥ v i = 0` has cardinality at most
`G.cyclomaticNumber`. -/
theorem fintype_card_le_cyclomaticNumber_of_mulVec_eq_zero (o : G.Orientation) [Finite V(G)]
    [Fintype E(G)] (R : Type*) [CommRing R] [Nontrivial R] {ι : Type*} [Fintype ι]
    {v : ι → (E(G) → R)} (hv_li : LinearIndependent R v)
    (hv_ker : ∀ i, (o.incidenceMatrix R).mulVec (v i) = 0) :
    Fintype.card ι ≤ G.cyclomaticNumber := by
  let w : ι → LinearMap.ker (o.incidenceMatrix R).mulVecLin := fun i ↦ ⟨v i, hv_ker i⟩
  have hcomp : (LinearMap.ker (o.incidenceMatrix R).mulVecLin).subtype ∘ w = v := rfl
  have hw_li : LinearIndependent R w :=
    LinearIndependent.of_comp (LinearMap.ker (o.incidenceMatrix R).mulVecLin).subtype
      (hcomp.symm ▸ hv_li)
  have : Module.Finite R (LinearMap.ker (o.incidenceMatrix R).mulVecLin) :=
    Module.Finite.equiv (o.cycleSpaceFunEquiv R)
  rw [← o.finrank_ker_mulVecLin_incidenceMatrix R]; exact hw_li.fintype_card_le_finrank

/-- For any closed walk `c : G.Walk u u`, its signed chain vector satisfies
`(o.incidenceMatrix R).mulVec (fun e ↦ o.walkChain R c e) = 0`. -/
theorem incidenceMatrix_mulVec_walkChain_eq_zero (o : G.Orientation) [Finite V(G)] [Fintype E(G)]
    (R : Type*) [CommRing R] {u : α} (c : G.Walk u u) :
    (o.incidenceMatrix R).mulVec (fun e ↦ o.walkChain R c e) = 0 := by
  simpa [LinearMap.mem_ker] using
    (o.cycleSpaceFunEquiv R ⟨o.walkChain R c, o.walkChain_mem_cycleSpace R c⟩).property

/-- Finite dot-product cycle--cut orthogonality: for `z ∈ o.cycleSpace R` and any vertex potential
`f : V(G) → R`, `dotProduct (fun e ↦ z e) (Matrix.vecMul f (o.incidenceMatrix R)) = 0`. -/
theorem dotProduct_vecMul_incidenceMatrix_eq_zero (o : G.Orientation) [Fintype V(G)] [Fintype E(G)]
    (R : Type*) [CommRing R] {z : E(G) →₀ R} (hz : z ∈ o.cycleSpace R) (f : V(G) → R) :
    dotProduct (fun e ↦ z e) (Matrix.vecMul f (o.incidenceMatrix R)) = 0 := by
  have hsum := o.sum_mul_coboundaryMap_eq_zero R hz f
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hsum
  convert hsum using 1
  exact Finset.sum_congr rfl fun e _ ↦ by rw [coboundaryMap_apply, o.vecMul_incidenceMatrix_apply]

end IncidenceMatrixBridge

/-! ### 6. Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

/-- **Two-vertex tree witness**: on `Graph.banana (0 : Fin 2) 1 {0}`, `V(G)` is nontrivial,
`G.IsTree`, `G.cyclomaticNumber = 0`, `o.cycleSpace ℚ = ⊥`, and
`Module.finrank ℚ (o.cycleSpace ℚ) = 0`. -/
theorem twoVertexTree_cycleSpace_witness :
    let G : Graph (Fin 2) (Fin 1) := Graph.banana 0 1 {0}
    ∃ o : G.Orientation, V(G).Nontrivial ∧ G.IsTree ∧ G.cyclomaticNumber = 0 ∧
      o.cycleSpace ℚ = ⊥ ∧ Module.finrank ℚ (o.cycleSpace ℚ) = 0 := by
  dsimp only; let G : Graph (Fin 2) (Fin 1) := Graph.banana 0 1 {0}
  let o : G.Orientation := Orientation.ofEdgeEnds G
  have ht : G.IsTree := isTree_banana_singleton (by decide) (0 : Fin 1)
  have hcyc : G.cyclomaticNumber = 0 := cyclomaticNumber_eq_zero_iff_isForest.mpr ht.isForest
  exact ⟨o, ⟨0, by simp, 1, by simp, by decide⟩, ht, hcyc,
    (o.cycleSpace_eq_bot_iff_isForest ℚ).mpr ht.isForest, by rw [o.finrank_cycleSpace ℚ, hcyc]⟩

/-- **Theta-graph witness and sharpness of orientation signs**: on `Graph.banana 0 1 Set.univ`
over `Fin 2` and `Fin 3`, `G.cyclomaticNumber = 2`, `Module.finrank ℚ (o.cycleSpace ℚ) = 2`,
`Nat.card (o.cycleSpace (ZMod 2)) = 4`, and two cycle chains are linearly independent, while the
unsigned 2-cycle indicators `![1, 1, 0], ![1, 0, 1], ![0, 1, 1]` are linearly independent over `ℚ`
(`3 > G.cyclomaticNumber`). -/
theorem thetaGraph_cycleSpace_and_unsigned_sharpness :
    let G : Graph (Fin 2) (Fin 3) := Graph.banana 0 1 Set.univ
    ∃ o : G.Orientation, G.Connected ∧ G.Loopless ∧ G.cyclomaticNumber = 2 ∧
      Module.finrank ℚ (o.cycleSpace ℚ) = 2 ∧ Nat.card (o.cycleSpace (ZMod 2)) = 4 ∧
      (∃ c : Fin 2 → G.Walk 0 0,
        (∀ i, (c i).IsCycle) ∧ LinearIndependent ℚ fun i ↦ o.walkChain ℚ (c i)) ∧
      LinearIndependent ℚ (![(![1, 1, 0] : Fin 3 → ℚ), ![1, 0, 1], ![0, 1, 1]]) := by
  dsimp only
  let G : Graph (Fin 2) (Fin 3) := Graph.banana 0 1 Set.univ
  let o : G.Orientation :=
    { tail := fun _ ↦ ⟨0, by simp [G]⟩
      head := fun _ ↦ ⟨1, by simp [G]⟩
      isLink := fun _ ↦ by simp [G] }
  have hconn : G.Connected := componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)
  have hcyc : G.cyclomaticNumber = 2 := by
    rw [hconn.cyclomaticNumber_eq, edgeSet_banana, vertexSet_banana, ncard_pair (by decide)]; simp
  let w0 : G.Walk 0 0 := Walk.cons 0 (by simp [G]) ((by simp [G] : G.IsLink 1 1 0).toWalk)
  let w1 : G.Walk 0 0 := Walk.cons 0 (by simp [G]) ((by simp [G] : G.IsLink 2 1 0).toWalk)
  have hw_cyc : ∀ i : Fin 2, (![w0, w1] i).IsCycle := fun i ↦ by
    fin_cases i <;> dsimp <;> rw [Walk.cons_isCycle_iff] <;>
      exact ⟨by simp [IsLink.toWalk_eq_cons], by simp⟩
  let e1 : E(G) := ⟨1, by simp [G]⟩; let e2 : E(G) := ⟨2, by simp [G]⟩
  have hli_signed : LinearIndependent ℚ (fun i : Fin 2 ↦ o.walkChain ℚ (![w0, w1] i)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have h1 := congrArg (fun z : E(G) →₀ ℚ ↦ z e1) ha
    have h2 := congrArg (fun z : E(G) →₀ ℚ ↦ z e2) ha
    have hw01 : o.walkChain ℚ w0 e1 = -1 := by
      simp [w0, walkChain_cons, stepChain_of_tail_eq, stepChain_of_tail_ne, o, e1]
    have hw02 : o.walkChain ℚ w0 e2 = 0 :=
      o.walkChain_apply_eq_zero_of_notMem ℚ w0 (by simp [w0, e2])
    have hw11 : o.walkChain ℚ w1 e1 = 0 :=
      o.walkChain_apply_eq_zero_of_notMem ℚ w1 (by simp [w1, e1])
    have hw12 : o.walkChain ℚ w1 e2 = -1 := by
      simp [w1, walkChain_cons, stepChain_of_tail_eq, stepChain_of_tail_ne, o, e2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
      smul_apply, smul_eq_mul, hw01, hw02, hw11, hw12, zero_apply] at h1 h2
    fin_cases i <;> dsimp at * <;> linarith
  have hli_unsigned :
      LinearIndependent ℚ (![(![1, 1, 0] : Fin 3 → ℚ), ![1, 0, 1], ![0, 1, 1]]) := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have h0 := congrFun ha 0; have h1 := congrFun ha 1; have h2 := congrFun ha 2
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Fin.isValue] at h0 h1 h2
    fin_cases i <;> dsimp at * <;> linarith
  exact ⟨o, hconn, ⟨fun _ _ hx ↦ by simp at hx⟩, hcyc,
    by rw [o.finrank_cycleSpace ℚ, hcyc], by rw [o.card_cycleSpace_zmodTwo, hcyc]; norm_num,
    ⟨![w0, w1], hw_cyc, hli_signed⟩, hli_unsigned⟩

/-- **Lollipop-graph witness**: compatible union of a loop at `0` and a pendant edge `0`--`1`
is connected and non-loopless, with `G.cyclomaticNumber = 1`, `finrank ℚ (o.cycleSpace ℚ) = 1`,
and a nonzero loop generator `Finsupp.single e 1 ∈ o.cycleSpace ℚ`. -/
theorem lollipopGraph_cycleSpace_witness :
    let B : Graph (Fin 2) (Fin 2) := Graph.bouquet (0 : Fin 2) ({0} : Set (Fin 2))
    let T : Graph (Fin 2) (Fin 2) := Graph.banana (0 : Fin 2) 1 ({1} : Set (Fin 2))
    let hcomp : B.Compatible T := Compatible.of_disjoint_edgeSet (by
      rw [edgeSet_banana, edgeSet_banana]; exact Set.disjoint_singleton.mpr (by decide))
    let G : Graph (Fin 2) (Fin 2) := hcomp.union
    ∃ o : G.Orientation, G.Connected ∧ ¬ G.Loopless ∧ G.cyclomaticNumber = 1 ∧
      Module.finrank ℚ (o.cycleSpace ℚ) = 1 ∧
      ∃ e : E(G), e.val = 0 ∧ Finsupp.single e (1 : ℚ) ∈ o.cycleSpace ℚ := by
  dsimp only
  let B : Graph (Fin 2) (Fin 2) := Graph.bouquet 0 {0}
  let T : Graph (Fin 2) (Fin 2) := Graph.banana 0 1 {1}
  have hcomp : B.Compatible T := Compatible.of_disjoint_edgeSet (by
    rw [edgeSet_banana, edgeSet_banana]; exact Set.disjoint_singleton.mpr (by decide))
  let G : Graph (Fin 2) (Fin 2) := hcomp.union; let o : G.Orientation := Orientation.ofEdgeEnds G
  have h0 : G.IsLink 0 0 0 := hcomp.union_isLink.mpr (Or.inl (by simp [B]))
  have h1 : G.IsLink 1 0 1 := hcomp.union_isLink.mpr (Or.inr (by simp [T]))
  have hV : V(G) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    fin_cases x <;> [exact h0.left_mem; exact h1.right_mem]
  have hE : E(G) = Set.univ := Set.eq_univ_iff_forall.mpr fun e ↦ by
    fin_cases e <;> [exact h0.edge_mem; exact h1.edge_mem]
  have hconn : G.Connected := by
    rw [connected_iff_forall_reachable]; refine ⟨⟨0, h0.left_mem⟩, fun x y _ _ ↦ ?_⟩
    fin_cases x <;> fin_cases y <;>
      [exact Reachable.refl h0.left_mem; exact h1.reachable;
        exact h1.reachable.symm; exact Reachable.refl h1.right_mem]
  have hcyc : G.cyclomaticNumber = 1 := by rw [hconn.cyclomaticNumber_eq, hV, hE]; simp
  exact ⟨o, hconn, fun hl ↦ hl.not_isLoopAt 0 0 (isLink_self_iff.mp h0), hcyc,
    by rw [o.finrank_cycleSpace ℚ, hcyc], ⟨0, h0.edge_mem⟩, rfl,
    by rw [mem_cycleSpace_iff]; exact o.boundaryMap_single_of_isLoopAt ℚ (isLink_self_iff.mp h0) 1⟩

/-- **Disconnected 2-component witness**: union of a 2-edge digon on `{0, 1}` and a single edge on
`{2, 3}` in `Fin 4` has `G.componentCount = 2`, `G.cyclomaticNumber = 1`,
`Module.finrank ℚ (o.cycleSpace ℚ) = 1`, and `Module.finrank ℚ (range (o.boundaryMap ℚ)) = 2`. -/
theorem disconnected_cycleSpace_witness :
    let G₁ : Graph (Fin 4) (Fin 3) := Graph.banana (0 : Fin 4) 1 ({0, 1} : Set (Fin 3))
    let G₂ : Graph (Fin 4) (Fin 3) := Graph.banana (2 : Fin 4) 3 ({2} : Set (Fin 3))
    let hcomp : G₁.Compatible G₂ := Compatible.of_disjoint_edgeSet (by
      rw [edgeSet_banana, edgeSet_banana]
      exact Set.disjoint_left.mpr fun e he1 he2 ↦ by fin_cases e <;> simp at he1 he2)
    let G : Graph (Fin 4) (Fin 3) := hcomp.union
    ∃ o : G.Orientation, G.componentCount = 2 ∧ G.cyclomaticNumber = 1 ∧
      Module.finrank ℚ (o.cycleSpace ℚ) = 1 ∧
      Module.finrank ℚ (LinearMap.range (o.boundaryMap ℚ)) = 2 := by
  dsimp only
  let G₁ : Graph (Fin 4) (Fin 3) := Graph.banana 0 1 {0, 1}
  let G₂ : Graph (Fin 4) (Fin 3) := Graph.banana 2 3 {2}
  have hcomp : G₁.Compatible G₂ := Compatible.of_disjoint_edgeSet (by
    rw [edgeSet_banana, edgeSet_banana]
    exact Set.disjoint_left.mpr fun e he1 he2 ↦ by fin_cases e <;> simp at he1 he2)
  let G : Graph (Fin 4) (Fin 3) := hcomp.union; let o : G.Orientation := Orientation.ofEdgeEnds G
  have h0 : G.IsLink 0 0 1 := hcomp.union_isLink.mpr (Or.inl (by simp [G₁]))
  have h1 : G.IsLink 1 0 1 := hcomp.union_isLink.mpr (Or.inl (by simp [G₁]))
  have h2 : G.IsLink 2 2 3 := hcomp.union_isLink.mpr (Or.inr (by simp [G₂]))
  have hV : V(G) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    fin_cases x <;> [exact h0.left_mem; exact h0.right_mem; exact h2.left_mem; exact h2.right_mem]
  have hE : E(G) = Set.univ := Set.eq_univ_iff_forall.mpr fun e ↦ by
    fin_cases e <;> [exact h0.edge_mem; exact h1.edge_mem; exact h2.edge_mem]
  have hnot02 : ¬ G.Reachable 0 2 := fun hr ↦ by
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
    have hstep : ∀ {a b : Fin 4}, (a = 0 ∨ a = 1) → G.Adj a b → (b = 0 ∨ b = 1) := by
      rintro a b ha ⟨e, he⟩; rw [hcomp.union_isLink] at he; rcases he with he1 | he2
      · simp only [G₁, banana_isLink] at he1; rcases he1.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      · simp only [G₂, banana_isLink] at he2; rcases he2.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at ha
    have hwalk : ∀ {a b : Fin 4}, G.Walk a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
      intro a b q; induction q with
      | nil => exact id | cons e he _ ih => exact fun ha ↦ ih (hstep ha ⟨e, he⟩)
    rcases hwalk p (Or.inl rfl) with h | h <;> exact absurd h (by decide)
  have hcomp_eq : G.componentCount = 2 := by
    classical
    rw [componentCount_def]
    let f : G.ConnectedComponent → Bool := fun C ↦ decide (0 ∈ V(C.val))
    have hbij : Function.Bijective f := by
      refine ⟨fun C₁ C₂ heq ↦ ?_, fun b ↦ ?_⟩
      · by_cases h01 : (0 : Fin 4) ∈ V(C₁.val) <;> by_cases h02 : (0 : Fin 4) ∈ V(C₂.val)
        · exact ConnectedComponent.eq_of_mem_of_mem h01 h02
        · simp [f, h01, h02] at heq
        · simp [f, h01, h02] at heq
        · obtain ⟨x₁, hx₁⟩ := C₁.property.nonempty; obtain ⟨x₂, hx₂⟩ := C₂.property.nonempty
          have h23 : ∀ x, ¬ G.Reachable 0 x → x = 2 ∨ x = 3 := fun x hnr ↦ by
            fin_cases x <;> [exact absurd (Reachable.refl h0.left_mem) hnr;
              exact absurd h0.reachable hnr; exact Or.inl rfl; exact Or.inr rfl]
          have hr12 : G.Reachable x₁ x₂ := by
            rcases h23 x₁ (fun hr ↦ h01 (C₁.property.isClosedSubgraph.mem_vertexSet_of_reachable
                hx₁ hr.symm)) with rfl | rfl <;>
              rcases h23 x₂ (fun hr ↦ h02 (C₂.property.isClosedSubgraph.mem_vertexSet_of_reachable
                hx₂ hr.symm)) with rfl | rfl <;>
              [exact Reachable.refl h2.left_mem; exact h2.reachable;
                exact h2.reachable.symm; exact Reachable.refl h2.right_mem]
          rw [ConnectedComponent.eq_connectedComponentOf hx₁,
            ConnectedComponent.eq_connectedComponentOf hx₂,
            connectedComponentOf_eq_connectedComponentOf_iff]; exact hr12
      · cases b
        · exact ⟨G.connectedComponentOf 2 h2.left_mem, by
            simp only [f, mem_vertexSet_connectedComponentOf_iff]
            exact decide_eq_false (fun h ↦ hnot02 h.symm)⟩
        · exact ⟨G.connectedComponentOf 0 h0.left_mem, by simp [f, h0.left_mem]⟩
    rw [Nat.card_congr (Equiv.ofBijective f hbij)]; simp
  have hcyc : G.cyclomaticNumber = 1 := by rw [cyclomaticNumber_def, hcomp_eq, hV, hE]; simp
  exact ⟨o, hcomp_eq, hcyc, by rw [o.finrank_cycleSpace ℚ, hcyc],
    by rw [o.finrank_range_boundaryMap ℚ, hV, hcomp_eq]; simp⟩
end Witnesses
end Orientation
end Graph
