/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerConfiguration.BrauerTree
public import PaperLib.RingTheory.DerivedMorita.Rickard
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.RepresentationTheory.BrauerBlock.BrauerTreeDerived.DerivedEquivalence
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.RepresentationTheory.Quiver.Zigzag.Center

/-!
# Rickard's Derived Equivalence Theorem for Brauer Tree Algebras

This module establishes unconditional base cases, hypothesis-sharpness counterexamples, and
Rickard's derived Morita classification of Brauer tree algebras over an arbitrary field `K` under
standard Lean axioms:

1. **Single-edge base case and path-zigzag equivalence**:
   - Every multiplicity-free single-edge Brauer tree (`Nat.card Γ.Polygon = 1`) has unpruned full
     Brauer algebra canonically isomorphic over any commutative ring `R` to `DualNumber R`, so any
     two multiplicity-free single-edge Brauer trees are `R`-linearly derived Morita equivalent
     (`isDerivedMoritaEquivalent_fullBrauerAlgebra_of_card_polygon_eq_one`).
   - For every `e ≥ 1`, `(pathBrauerTree e).FullBrauerAlgebra R` is `R`-linearly derived Morita
     equivalent to `TauCeti.zigzagAlgebra R (SimpleGraph.pathGraph e)`
     (`isDerivedMoritaEquivalent_pathBrauerTree_zigzagAlgebra`), with center dimension `e + 1` over
     any field `K` (`finrank_center_fullBrauerAlgebra_pathBrauerTree`).
2. **Hypothesis-sharpness counterexamples**:
   - Dropping equal polygon (edge) count fails over every field `K`: for `e₁ ≠ e₂` (`e₁, e₂ ≥ 1`),
     `(pathBrauerTree e₁).FullBrauerAlgebra K` and `(pathBrauerTree e₂).FullBrauerAlgebra K` are
     not derived Morita equivalent (`not_isDerivedMoritaEquivalent_pathBrauerTree_of_ne`).
   - Dropping equal exceptional multiplicity fails over every field `K` even when both Brauer trees
     have `1` edge: `allTruncatedEdgeBrauerConfig` (`exceptionalMult = 1`) and
     `intervalBrauerGraph` (`exceptionalMult = 2`) have non-isomorphic centers of dimensions `2`
     and `3` and are not derived Morita equivalent
     (`not_isDerivedMoritaEquivalent_allTruncatedEdge_intervalBrauerGraph`).
3. **Rickard's Brauer tree theorem and pruned/zigzag transfers**:
   - `rickard_brauerTree_isDerivedMoritaEquivalent`: over any field `K`, two Brauer trees with the
     same polygon count and exceptional multiplicity have derived Morita equivalent full Brauer
     algebras (Rickard 1989, Theorem 4.2; Zimmermann 2014, Theorem 6.6.7).
   - Transfers to pruned nondegenerate Brauer tree algebras
     (`isDerivedMoritaEquivalent_brauerAlgebra_of_isBrauerTree`) and to type-`A` path-graph zigzag
     algebras (`isDerivedMoritaEquivalent_fullBrauerAlgebra_zigzagAlgebra_pathGraph`,
     `isDerivedMoritaEquivalent_brauerAlgebra_zigzagAlgebra_pathGraph`,
     `isDerivedMoritaEquivalent_brauerAlgebra_zigzagAlgebra_pathGraph_of_two_le`).

## Main declarations

* Base cases and sharpness counterexamples:
  `BrauerConfiguration.IsBrauerTree.specialCycleLength_eq_one_of_card_polygon_eq_one`,
  `BrauerConfiguration.fullBrauerAlgEquivDualNumberOfBrauerTreeCardOne`,
  `BrauerConfiguration.fullBrauerAlgEquivOfCardPolygonEqOne`,
  `BrauerConfiguration.isDerivedMoritaEquivalent_fullBrauerAlgebra_of_card_polygon_eq_one`,
  `BrauerConfiguration.isDerivedMoritaEquivalent_pathBrauerTree_zigzagAlgebra`,
  `BrauerConfiguration.finrank_center_fullBrauerAlgebra_pathBrauerTree`,
  `BrauerConfiguration.not_isDerivedMoritaEquivalent_pathBrauerTree_of_ne`,
  `BrauerConfiguration.not_isDerivedMoritaEquivalent_allTruncatedEdge_intervalBrauerGraph`.
* Rickard's classification theorem:
  `BrauerConfiguration.rickard_brauerTree_isDerivedMoritaEquivalent`.
* Pruned and type-`A` zigzag transfers:
  `BrauerConfiguration.isDerivedMoritaEquivalent_brauerAlgebra_of_isBrauerTree`,
  `BrauerConfiguration.isDerivedMoritaEquivalent_fullBrauerAlgebra_zigzagAlgebra_pathGraph`,
  `BrauerConfiguration.isDerivedMoritaEquivalent_brauerAlgebra_zigzagAlgebra_pathGraph`,
  `BrauerConfiguration.isDerivedMoritaEquivalent_brauerAlgebra_zigzagAlgebra_pathGraph_of_two_le`.

## References

* J. Rickard, *Derived categories and stable equivalence*, J. Pure Appl. Algebra 61 (1989),
  303–317, Theorem 4.2.
* A. Zimmermann, *Representation Theory: A Homological Algebra Point of View*, Springer (2014),
  Theorem 6.6.7.
* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

universe w u u₁ u₂

namespace BrauerConfiguration

/-! ### Part 1: Unmarked Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

section BaseCasesAndSharpness

/-- In a multiplicity-free single-edge Brauer tree (`Nat.card Γ.Polygon = 1`), every half-edge has
special-cycle length `1`. -/
theorem IsBrauerTree.specialCycleLength_eq_one_of_card_polygon_eq_one {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] [Γ.IsMultiplicityFree]
    (hcard : Nat.card Γ.Polygon = 1) (h : H) :
    Γ.specialCycleLength h = 1 := by
  classical
  cases nonempty_fintype H
  have hcardP : Fintype.card Γ.Polygon = 1 := by
    rwa [← Nat.card_eq_fintype_card]
  have hedge : ∀ U : Γ.Polygon, Γ.IsEdge U := ((Γ.isBrauerTree_iff).mp ‹_›).1
  have hcardH : Fintype.card H = 2 := by
    rw [Γ.card_eq_two_mul_card_polygon_of_forall_isEdge hedge, hcardP]
  have hcardV : Fintype.card Γ.Vertex = 2 := by
    have hV := IsBrauerTree.card_vertex_eq_card_polygon_add_one (Γ := Γ)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardP] at hV
    exact hV
  have hbij : Function.Bijective Γ.s :=
    (Fintype.bijective_iff_surjective_and_card Γ.s).mpr ⟨Γ.s_surjective, hcardH.trans hcardV.symm⟩
  have hfix : Γ.σ h = h := hbij.1 (Γ.s_σ h)
  have hval : Γ.valency (Γ.s h) = 1 := by
    rw [Γ.valency_s, Γ.anglePeriod_def]
    exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  rw [Γ.specialCycleLength_apply, Γ.m_eq_one_of_isMultiplicityFree, hval]

/-- Over any commutative ring `R`, the unpruned full Brauer algebra of a multiplicity-free
single-edge Brauer tree (`Nat.card Γ.Polygon = 1`) is canonically isomorphic to `DualNumber R`. -/
noncomputable def fullBrauerAlgEquivDualNumberOfBrauerTreeCardOne (R : Type w) [CommRing R]
    {H : Type u} [Finite H] (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] [Γ.IsMultiplicityFree]
    (hcard : Nat.card Γ.Polygon = 1) :
    Γ.FullBrauerAlgebra R ≃ₐ[R] DualNumber R :=
  Γ.fullBrauerAlgEquivDualNumberOfCardOne R hcard
    (IsBrauerTree.specialCycleLength_eq_one_of_card_polygon_eq_one Γ hcard)

/-- Any two multiplicity-free single-edge Brauer trees have canonically isomorphic full Brauer
algebras over any commutative ring `R`. -/
noncomputable def fullBrauerAlgEquivOfCardPolygonEqOne (R : Type w) [CommRing R]
    {H₁ : Type u₁} [Finite H₁] (Γ₁ : BrauerConfiguration H₁)
    [Γ₁.IsBrauerTree] [Γ₁.IsMultiplicityFree]
    {H₂ : Type u₂} [Finite H₂] (Γ₂ : BrauerConfiguration H₂)
    [Γ₂.IsBrauerTree] [Γ₂.IsMultiplicityFree]
    (h₁ : Nat.card Γ₁.Polygon = 1) (h₂ : Nat.card Γ₂.Polygon = 1) :
    Γ₁.FullBrauerAlgebra R ≃ₐ[R] Γ₂.FullBrauerAlgebra R :=
  (fullBrauerAlgEquivDualNumberOfBrauerTreeCardOne R Γ₁ h₁).trans
    (fullBrauerAlgEquivDualNumberOfBrauerTreeCardOne R Γ₂ h₂).symm

/-- Base case (`e = 1, m = 1`) of Rickard's Brauer tree theorem under standard Lean axioms: over
any commutative ring `R`, any two multiplicity-free single-edge Brauer trees have derived Morita
equivalent full Brauer algebras. -/
theorem isDerivedMoritaEquivalent_fullBrauerAlgebra_of_card_polygon_eq_one
    (R : Type w) [CommRing R]
    {H₁ : Type u₁} [Finite H₁] (Γ₁ : BrauerConfiguration H₁)
    [Γ₁.IsBrauerTree] [Γ₁.IsMultiplicityFree]
    {H₂ : Type u₂} [Finite H₂] (Γ₂ : BrauerConfiguration H₂)
    [Γ₂.IsBrauerTree] [Γ₂.IsMultiplicityFree]
    (h₁ : Nat.card Γ₁.Polygon = 1) (h₂ : Nat.card Γ₂.Polygon = 1) :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent R
      (Γ₁.FullBrauerAlgebra R) (Γ₂.FullBrauerAlgebra R) :=
  PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
    (fullBrauerAlgEquivOfCardPolygonEqOne R Γ₁ Γ₂ h₁ h₂)

/-- Over any commutative ring `R` and any `e ≥ 1`, the full Brauer algebra of `pathBrauerTree e`
is derived Morita equivalent to `TauCeti.zigzagAlgebra R (SimpleGraph.pathGraph e)`. -/
theorem isDerivedMoritaEquivalent_pathBrauerTree_zigzagAlgebra
    (R : Type w) [CommRing R] (e : ℕ) [NeZero e] :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent R
      ((pathBrauerTree e).FullBrauerAlgebra R)
      (TauCeti.zigzagAlgebra R (SimpleGraph.pathGraph e)) :=
  PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
    (pathBrauerTreeFullAlgEquivZigzag R e)

/-- Over any field `K` and any `e ≥ 1`, the center of `(pathBrauerTree e).FullBrauerAlgebra K` has
`K`-dimension `e + 1`. -/
theorem finrank_center_fullBrauerAlgebra_pathBrauerTree
    (K : Type w) [Field K] (e : ℕ) [NeZero e] :
    Module.finrank K (Subalgebra.center K ((pathBrauerTree e).FullBrauerAlgebra K)) = e + 1 := by
  obtain ⟨φ⟩ := (isDerivedMoritaEquivalent_pathBrauerTree_zigzagAlgebra K e).nonempty_centerAlgEquiv
  rw [φ.toLinearEquiv.finrank_eq,
    TauCeti.finrank_center_zigzagAlgebra_of_connected K (SimpleGraph.pathGraph e)
      (SimpleGraph.connected_pathGraph.mpr (NeZero.ne e)),
    Nat.card_fin]

/-- Sharpness of equal edge counts in Rickard's Brauer tree theorem: over any field `K`, if
`e₁ ≠ e₂` (`e₁, e₂ ≥ 1`), then the full Brauer algebras of `pathBrauerTree e₁` and
`pathBrauerTree e₂` are not derived Morita equivalent over `K`. -/
theorem not_isDerivedMoritaEquivalent_pathBrauerTree_of_ne
    (K : Type w) [Field K] {e₁ e₂ : ℕ} [NeZero e₁] [NeZero e₂] (hne : e₁ ≠ e₂) :
    ¬ PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      ((pathBrauerTree e₁).FullBrauerAlgebra K)
      ((pathBrauerTree e₂).FullBrauerAlgebra K) := by
  intro hEq
  obtain ⟨φ⟩ := hEq.nonempty_centerAlgEquiv
  have hfr := φ.toLinearEquiv.finrank_eq
  rw [finrank_center_fullBrauerAlgebra_pathBrauerTree,
    finrank_center_fullBrauerAlgebra_pathBrauerTree] at hfr
  exact hne (Nat.add_right_cancel hfr)

private theorem subsingleton_polygon_intervalBrauerGraph :
    Subsingleton intervalBrauerGraph.Polygon :=
  ⟨fun U V ↦ by
    obtain ⟨h₁, rfl⟩ := intervalBrauerGraph.exists_polygonOf_eq U
    obtain ⟨h₂, rfl⟩ := intervalBrauerGraph.exists_polygonOf_eq V
    exact (intervalBrauerGraph.polygonOf_eq_iff).mpr trivial⟩

private theorem anglePeriod_intervalBrauerGraph (h : Fin 2) :
    intervalBrauerGraph.anglePeriod h = 1 := by
  rw [intervalBrauerGraph.anglePeriod_def, intervalBrauerGraph_σ]
  exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl

private theorem mul_comm_intervalBrauerGraph_brauerAlgebra (K : Type w) [CommRing K]
    (x y : intervalBrauerGraph.BrauerAlgebra K) : x * y = y * x := by
  classical
  have hsub : Subsingleton intervalBrauerGraph.Polygon := subsingleton_polygon_intervalBrauerGraph
  have hidem : ∀ U : intervalBrauerGraph.Polygon, intervalBrauerGraph.vertexIdem K U = 1 := by
    intro U
    rw [← intervalBrauerGraph.sum_vertexIdem K]
    exact (Finset.sum_eq_single U (fun V _ hne ↦ False.elim (hne (hsub.elim V U)))
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ U)))).symm
  have hcomm_basis : ∀ b₁ b₂ : intervalBrauerGraph.BasisIndex,
      b₁.toAlgebra K * b₂.toAlgebra K = b₂.toAlgebra K * b₁.toAlgebra K := by
    intro b₁ b₂
    cases b₁ with
    | idem U₁ =>
      rw [BasisIndex.toAlgebra_idem, hidem, one_mul, mul_one]
    | specialCycle U₁ =>
      cases b₂ with
      | idem U₂ =>
        rw [BasisIndex.toAlgebra_idem, hidem, one_mul, mul_one]
      | properOrbit h₂ m₂ hp₂ hlt₂ =>
        rw [BasisIndex.toAlgebra_specialCycle,
          intervalBrauerGraph.polygonSpecialCycle_mul_toAlgebra_of_ne_idem K U₁
            (fun _ h ↦ by cases h),
          intervalBrauerGraph.toAlgebra_mul_polygonSpecialCycle_of_ne_idem K
            (fun _ h ↦ by cases h) U₁]
      | specialCycle U₂ =>
        rw [BasisIndex.toAlgebra_specialCycle, BasisIndex.toAlgebra_specialCycle,
          intervalBrauerGraph.polygonSpecialCycle_mul_polygonSpecialCycle K,
          intervalBrauerGraph.polygonSpecialCycle_mul_polygonSpecialCycle K]
    | properOrbit h₁ m₁ hp₁ hlt₁ =>
      cases b₂ with
      | idem U₂ =>
        rw [BasisIndex.toAlgebra_idem, hidem, one_mul, mul_one]
      | specialCycle U₂ =>
        rw [BasisIndex.toAlgebra_specialCycle,
          intervalBrauerGraph.polygonSpecialCycle_mul_toAlgebra_of_ne_idem K U₂
            (fun _ h ↦ by cases h),
          intervalBrauerGraph.toAlgebra_mul_polygonSpecialCycle_of_ne_idem K
            (fun _ h ↦ by cases h) U₂]
      | properOrbit h₂ m₂ hp₂ hlt₂ =>
        have ht₁ := not_isTruncated_of_lt_specialCycleLength hp₁ hlt₁
        have ht₂ := not_isTruncated_of_lt_specialCycleLength hp₂ hlt₂
        have hh₁ : h₁ = 0 := by
          fin_cases h₁
          · rfl
          · exact False.elim (ht₁ isTruncated_intervalBrauerGraph_one)
        have hh₂ : h₂ = 0 := by
          fin_cases h₂
          · rfl
          · exact False.elim (ht₂ isTruncated_intervalBrauerGraph_one)
        subst hh₁ hh₂
        have hlen : intervalBrauerGraph.specialCycleLength 0 = 2 := by
          rw [intervalBrauerGraph.specialCycleLength_apply, intervalBrauerGraph_m_s,
            intervalBrauerGraph.valency_s, anglePeriod_intervalBrauerGraph]
          rfl
        have hm₁ : m₁ = 1 := by omega
        have hm₂ : m₂ = 1 := by omega
        subst hm₁ hm₂
        rfl
  let B := intervalBrauerGraph.brauerBasis K
  have hlin : LinearMap.mul K (intervalBrauerGraph.BrauerAlgebra K) =
      (LinearMap.mul K (intervalBrauerGraph.BrauerAlgebra K)).flip := by
    apply B.ext
    intro b₁
    apply B.ext
    intro b₂
    simp only [LinearMap.mul_apply', LinearMap.flip_apply, B, coe_brauerBasis]
    exact hcomm_basis b₁ b₂
  exact LinearMap.congr_fun (LinearMap.congr_fun hlin x) y

/-- Sharpness of equal exceptional multiplicities in Rickard's Brauer tree theorem: over any field
`K`, the single-edge Brauer trees `allTruncatedEdgeBrauerConfig` (`exceptionalMult = 1`) and
`intervalBrauerGraph` (`exceptionalMult = 2`) are not derived Morita equivalent over `K`. -/
theorem not_isDerivedMoritaEquivalent_allTruncatedEdge_intervalBrauerGraph
    (K : Type w) [Field K] :
    ¬ PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      (allTruncatedEdgeBrauerConfig.FullBrauerAlgebra K)
      (intervalBrauerGraph.FullBrauerAlgebra K) := by
  classical
  intro hEq
  have hChain : PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      ((pathBrauerTree 1).FullBrauerAlgebra K)
      (intervalBrauerGraph.BrauerAlgebra K) :=
    (isDerivedMoritaEquivalent_fullBrauerAlgebra_of_card_polygon_eq_one K
      (pathBrauerTree 1) allTruncatedEdgeBrauerConfig
      (card_polygon_pathBrauerTree 1) card_polygon_allTruncatedEdgeBrauerConfig).trans
      (hEq.trans (PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
        (intervalBrauerGraph.fullBrauerAlgEquiv K)))
  obtain ⟨φ⟩ := hChain.nonempty_centerAlgEquiv
  have htop : Subalgebra.center K (intervalBrauerGraph.BrauerAlgebra K) = ⊤ := by
    ext z
    simp only [Subalgebra.mem_center_iff, Algebra.mem_top, iff_true]
    intro x
    exact mul_comm_intervalBrauerGraph_brauerAlgebra K x z
  have hs_bij : Function.Bijective intervalBrauerGraph.s := by
    refine (Fintype.bijective_iff_injective_and_card intervalBrauerGraph.s).mpr ⟨?_, ?_⟩
    · intro a b hab
      rw [intervalBrauerGraph.s_eq_iff, intervalBrauerGraph_σ] at hab
      rcases hab with ⟨k, hk⟩
      simpa using hk
    · have hV := IsBrauerTree.card_vertex_eq_card_polygon_add_one (Γ := intervalBrauerGraph)
      rw [Nat.card_eq_fintype_card, card_polygon_intervalBrauerGraph] at hV
      simp [hV]
  have hfr₂ : Module.finrank K (Subalgebra.center K (intervalBrauerGraph.BrauerAlgebra K)) = 3 := by
    rw [htop, Subalgebra.topEquiv.toLinearEquiv.finrank_eq,
      finrank_brauerAlgebra_of_isBrauerGraph K intervalBrauerGraph]
    rw [← Equiv.sum_comp (Equiv.ofBijective intervalBrauerGraph.s hs_bij)]
    simp [Equiv.ofBijective_apply, anglePeriod_intervalBrauerGraph, Fin.sum_univ_two,
      intervalBrauerGraph_m_s]
  have hfr := φ.toLinearEquiv.finrank_eq
  rw [finrank_center_fullBrauerAlgebra_pathBrauerTree K 1, hfr₂] at hfr
  omega

end BaseCasesAndSharpness

/-! ### Part 2: Rickard's Derived Equivalence Theorem for Brauer Trees -/

/-- **Rickard's Derived Equivalence Theorem for Brauer Tree Algebras**
(J. Rickard, *Derived categories and stable equivalence*, J. Pure Appl. Algebra 61 (1989),
303–317, Theorem 4.2; A. Zimmermann, *Representation Theory: A Homological Algebra Point of View*,
Springer (2014), Theorem 6.6.7):

Over any field `K`, if two finite Brauer trees `Γ₁` and `Γ₂` have the same number of edges
(`Nat.card Γ₁.Polygon = Nat.card Γ₂.Polygon`) and the same exceptional multiplicity
(`Γ₁.exceptionalMult = Γ₂.exceptionalMult`), then their unpruned full Brauer tree algebras
`Γ₁.FullBrauerAlgebra K` and `Γ₂.FullBrauerAlgebra K` are `K`-linearly derived Morita equivalent. -/
theorem rickard_brauerTree_isDerivedMoritaEquivalent
    (K : Type w) [Field K]
    {H₁ : Type u₁} [Finite H₁] (Γ₁ : BrauerConfiguration H₁) [Γ₁.IsBrauerTree]
    {H₂ : Type u₂} [Finite H₂] (Γ₂ : BrauerConfiguration H₂) [Γ₂.IsBrauerTree]
    (hEdges : Nat.card Γ₁.Polygon = Nat.card Γ₂.Polygon)
    (hMult : Γ₁.exceptionalMult = Γ₂.exceptionalMult) :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      (Γ₁.FullBrauerAlgebra K) (Γ₂.FullBrauerAlgebra K) :=
  PaperLib.BrauerTreeDerived.rickard_brauerTree_isDerivedMoritaEquivalent K Γ₁ Γ₂ hEdges hMult

/-! ### Part 3: Pruned and Type-`A` Zigzag Algebra Corollaries -/

section DerivedEquivalenceCorollaries

/-- Over any field `K`, two nondegenerate Brauer trees with the same number of edges and the same
exceptional multiplicity have derived Morita equivalent pruned Brauer algebras. -/
theorem isDerivedMoritaEquivalent_brauerAlgebra_of_isBrauerTree
    (K : Type w) [Field K]
    {H₁ : Type u₁} [Finite H₁] (Γ₁ : BrauerConfiguration H₁)
    [Γ₁.IsBrauerTree] [Γ₁.IsNondegenerate]
    {H₂ : Type u₂} [Finite H₂] (Γ₂ : BrauerConfiguration H₂)
    [Γ₂.IsBrauerTree] [Γ₂.IsNondegenerate]
    (hEdges : Nat.card Γ₁.Polygon = Nat.card Γ₂.Polygon)
    (hMult : Γ₁.exceptionalMult = Γ₂.exceptionalMult) :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      (Γ₁.BrauerAlgebra K) (Γ₂.BrauerAlgebra K) :=
  (PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
    (Γ₁.fullBrauerAlgEquiv K).symm).trans
    ((rickard_brauerTree_isDerivedMoritaEquivalent K Γ₁ Γ₂ hEdges hMult).trans
      (PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
        (Γ₂.fullBrauerAlgEquiv K)))

/-- Over any field `K`, the unpruned full Brauer algebra of any multiplicity-free Brauer tree `Γ`
is `K`-linearly derived Morita equivalent to the type-`A` zigzag algebra
`TauCeti.zigzagAlgebra K (SimpleGraph.pathGraph (Nat.card Γ.Polygon))`. -/
theorem isDerivedMoritaEquivalent_fullBrauerAlgebra_zigzagAlgebra_pathGraph
    (K : Type w) [Field K]
    {H : Type u} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsMultiplicityFree] :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K (Γ.FullBrauerAlgebra K)
      (TauCeti.zigzagAlgebra K (SimpleGraph.pathGraph (Nat.card Γ.Polygon))) := by
  have hpos : 0 < Nat.card Γ.Polygon := by
    have : Nonempty Γ.Polygon := Γ.polygon_nonempty
    exact Nat.card_pos
  have : NeZero (Nat.card Γ.Polygon) := ⟨Nat.ne_of_gt hpos⟩
  have hEdges : Nat.card Γ.Polygon = Nat.card (pathBrauerTree (Nat.card Γ.Polygon)).Polygon :=
    (card_polygon_pathBrauerTree (Nat.card Γ.Polygon)).symm
  have hMult : Γ.exceptionalMult = (pathBrauerTree (Nat.card Γ.Polygon)).exceptionalMult := by
    rw [(Γ.exceptionalMult_eq_one_iff).mpr inferInstance,
      exceptionalMult_pathBrauerTree (Nat.card Γ.Polygon)]
  exact (rickard_brauerTree_isDerivedMoritaEquivalent K Γ
    (pathBrauerTree (Nat.card Γ.Polygon)) hEdges hMult).trans
    (isDerivedMoritaEquivalent_pathBrauerTree_zigzagAlgebra K (Nat.card Γ.Polygon))

/-- Over any field `K`, the pruned Brauer algebra of any nondegenerate multiplicity-free Brauer
tree `Γ` is `K`-linearly derived Morita equivalent to
`TauCeti.zigzagAlgebra K (SimpleGraph.pathGraph (Nat.card Γ.Polygon))`. -/
theorem isDerivedMoritaEquivalent_brauerAlgebra_zigzagAlgebra_pathGraph
    (K : Type w) [Field K]
    {H : Type u} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsMultiplicityFree] [Γ.IsNondegenerate] :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K (Γ.BrauerAlgebra K)
      (TauCeti.zigzagAlgebra K (SimpleGraph.pathGraph (Nat.card Γ.Polygon))) :=
  (PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
    (Γ.fullBrauerAlgEquiv K).symm).trans
    (isDerivedMoritaEquivalent_fullBrauerAlgebra_zigzagAlgebra_pathGraph K Γ)

/-- Over any field `K`, the pruned Brauer algebra of any multiplicity-free Brauer tree `Γ` with at
least two polygons (`2 ≤ Nat.card Γ.Polygon`) is `K`-linearly derived Morita equivalent to
`TauCeti.zigzagAlgebra K (SimpleGraph.pathGraph (Nat.card Γ.Polygon))`. -/
theorem isDerivedMoritaEquivalent_brauerAlgebra_zigzagAlgebra_pathGraph_of_two_le
    (K : Type w) [Field K]
    {H : Type u} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsMultiplicityFree] (h2 : 2 ≤ Nat.card Γ.Polygon) :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K (Γ.BrauerAlgebra K)
      (TauCeti.zigzagAlgebra K (SimpleGraph.pathGraph (Nat.card Γ.Polygon))) := by
  have : Γ.IsNondegenerate := IsBrauerTree.isNondegenerate_of_two_le_card_polygon h2
  exact isDerivedMoritaEquivalent_brauerAlgebra_zigzagAlgebra_pathGraph K Γ

end DerivedEquivalenceCorollaries

end BrauerConfiguration
