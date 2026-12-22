/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Category.DirectedInverseLimit
public import Mathlib.Topology.DiscreteQuotient
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Separation.Regular

/-!
# Profinite Spaces via Directed Inverse Limits

This module characterizes profinite topological spaces (`IsProfiniteSpace`) as spaces homeomorphic
to directed inverse limits of finite discrete spaces over nonempty directed posets, proves the
three-way equivalence with compact Hausdorff totally disconnected spaces and compact Hausdorff
zero-dimensional spaces (`isProfiniteSpace_tfae`), provides permanence under finite/arbitrary
products, closed subspaces, homeomorphisms, and directed inverse limits, together with the
Cantor space `ℕ → Bool` and the unit interval `unitInterval` as example and counterexample.

## Main definitions

* `IsProfiniteSpace`: typeclass asserting that a topological space `(X : Type u)` is homeomorphic
  to `Topology.DirectedInverseLimit P f` for a functorial inverse system of finite discrete
  spaces `(P : ι → Type u)` over a nonempty directed poset `(ι : Type u)`.
* `discreteQuotientFibre`, `discreteQuotientBond`: inverse system of finite discrete quotients
  indexed by `(DiscreteQuotient X)ᵒᵈ`.
* `discreteQuotientInverseLimitHomeomorph`: explicit homeomorphism
  `X ≃ₜ Topology.DirectedInverseLimit (discreteQuotientFibre X) (discreteQuotientBond X)` for
  any compact Hausdorff totally disconnected space `X`, obtained via
  `Topology.DirectedInverseLimit.liftHomeomorph`.

## Main results

* `IsProfiniteSpace.compactSpace`, `IsProfiniteSpace.t2Space`,
  `IsProfiniteSpace.totallyDisconnectedSpace`, and `IsProfiniteSpace.zeroDimensionalSpace`:
  topological properties implied by profiniteness.
* `isProfiniteSpace_of_compact_t2_totallyDisconnected`,
  `isProfiniteSpace_tfae`, `isProfiniteSpace_iff_compact_t2_totallyDisconnected`, and
  `isProfiniteSpace_iff_compact_t2_zeroDimensional`: full three-way equivalence characterizing
  profinite spaces.
* `IsProfiniteSpace.of_homeomorph`, `Homeomorph.isProfiniteSpace_iff`,
  `IsProfiniteSpace.of_finite_discrete`, `IsProfiniteSpace.prod`, `IsProfiniteSpace.pi`,
  `IsProfiniteSpace.subtype_isClosed`, and `IsProfiniteSpace.directedInverseLimit`: structural
  constructors and permanence theorems.
* `isProfiniteSpace_nat_bool` and `not_isProfiniteSpace_unitInterval`: Cantor space example and
  connected compact Hausdorff counterexample.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Springer-Verlag, Berlin, 2010.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics, vol. 6,
  Heldermann Verlag, Berlin, 1989, `ISBN 3-88538-006-4`, `MR1039321`, `Zbl 0684.54001`.
* Jiang Yang, Pengfei He, Juntao Wang, *On profiniteness and Hausdorffness of topological
  residuated lattices*, arXiv:2302.11333 (2023) (source licensed under CC BY 4.0).

## Tags

profinite space, inverse limit, discrete quotient, totally disconnected, zero-dimensional
-/

public section

open Set Topology

universe u v

section ProfiniteDefinition

/-- A topological space `X : Type u` is *profinite* if it is homeomorphic to the directed inverse
limit `Topology.DirectedInverseLimit P f` of a functorial inverse system of finite discrete spaces
`(P : ι → Type u)` indexed by a nonempty directed poset `(ι : Type u)`. -/
@[mk_iff]
class IsProfiniteSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Existence of a homeomorphism onto a directed inverse limit of finite discrete spaces. -/
  exists_homeomorph_directedInverseLimit :
    ∃ (ι : Type u) (_ : PartialOrder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (P : ι → Type u) (_ : ∀ i : ι, TopologicalSpace (P i))
      (_ : ∀ i : ι, DiscreteTopology (P i)) (_ : ∀ i : ι, Finite (P i))
      (f : ∀ ⦃i j : ι⦄, i ≤ j → P j → P i),
      (∀ i : ι, f (le_refl i) = id) ∧
      (∀ ⦃i j k : ι⦄ (h₁ : i ≤ j) (h₂ : j ≤ k), f (h₁.trans h₂) = f h₁ ∘ f h₂) ∧
      Nonempty (X ≃ₜ Topology.DirectedInverseLimit P f)

end ProfiniteDefinition

section ForwardAndInverseImplication

private lemma homeomorph_totallyDisconnectedSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) [TotallyDisconnectedSpace Y] :
    TotallyDisconnectedSpace X := by
  rw [← e.isEmbedding.isTotallyDisconnected_range]
  exact isTotallyDisconnected_of_totallyDisconnectedSpace (Set.range e)

namespace IsProfiniteSpace

variable {X : Type u} [TopologicalSpace X]

/-- Every profinite space is compact. -/
theorem compactSpace (hX : IsProfiniteSpace X) : CompactSpace X := by
  rcases hX.exists_homeomorph_directedInverseLimit with
    ⟨ι, _, _, _, P, _, _, _, f, _, _, ⟨e⟩⟩
  have hcont : ∀ ⦃i j : ι⦄ (h : i ≤ j), Continuous (f h) := fun _ _ _ ↦
    continuous_of_discreteTopology
  have : CompactSpace (Topology.DirectedInverseLimit P f) :=
    Topology.compactSpace_directedInverseLimit hcont
  exact e.symm.compactSpace

/-- Every profinite space is Hausdorff (`T2Space`). -/
theorem t2Space (hX : IsProfiniteSpace X) : T2Space X := by
  rcases hX.exists_homeomorph_directedInverseLimit with
    ⟨ι, _, _, _, P, _, _, _, f, _, _, ⟨e⟩⟩
  have : T2Space (Topology.DirectedInverseLimit P f) :=
    Topology.DirectedInverseLimit.instT2Space
  exact e.symm.t2Space

/-- Every profinite space is totally disconnected. -/
theorem totallyDisconnectedSpace (hX : IsProfiniteSpace X) : TotallyDisconnectedSpace X := by
  rcases hX.exists_homeomorph_directedInverseLimit with
    ⟨ι, _, _, _, P, _, _, _, f, _, _, ⟨e⟩⟩
  have : ∀ i : ι, TotallyDisconnectedSpace (P i) := fun i ↦
    TotallySeparatedSpace.totallyDisconnectedSpace (P i)
  have : TotallyDisconnectedSpace (Topology.DirectedInverseLimit P f) :=
    Subtype.totallyDisconnectedSpace
  exact homeomorph_totallyDisconnectedSpace e

/-- Every profinite space is zero-dimensional. -/
theorem zeroDimensionalSpace (hX : IsProfiniteSpace X) : ZeroDimensionalSpace X := by
  have : CompactSpace X := hX.compactSpace
  have : T2Space X := hX.t2Space
  have : TotallyDisconnectedSpace X := hX.totallyDisconnectedSpace
  exact inferInstance

end IsProfiniteSpace

section DiscreteQuotientLimit

variable (X : Type u) [TopologicalSpace X]

/-- The fibre space at `S : (DiscreteQuotient X)ᵒᵈ`, namely the discrete quotient
`↥(OrderDual.ofDual S)`. -/
@[expose]
def discreteQuotientFibre (S : (DiscreteQuotient X)ᵒᵈ) : Type u :=
  ↥(OrderDual.ofDual S)

/-- Discrete quotient topology on `discreteQuotientFibre X S`. -/
instance instTopologicalSpaceDiscreteQuotientFibre (S : (DiscreteQuotient X)ᵒᵈ) :
    TopologicalSpace (discreteQuotientFibre X S) :=
  inferInstanceAs (TopologicalSpace ↥(OrderDual.ofDual S))

/-- Discrete topology witness on `discreteQuotientFibre X S`. -/
@[expose]
instance instDiscreteTopologyDiscreteQuotientFibre (S : (DiscreteQuotient X)ᵒᵈ) :
    DiscreteTopology (discreteQuotientFibre X S) :=
  inferInstanceAs (DiscreteTopology ↥(OrderDual.ofDual S))

/-- Finiteness of `discreteQuotientFibre X S` when `X` is compact. -/
@[expose]
instance instFiniteDiscreteQuotientFibre [CompactSpace X] (S : (DiscreteQuotient X)ᵒᵈ) :
    Finite (discreteQuotientFibre X S) :=
  inferInstanceAs (Finite ↥(OrderDual.ofDual S))

/-- The functorial bonding maps on `(DiscreteQuotient X)ᵒᵈ`, induced by `DiscreteQuotient.ofLE`. -/
@[expose]
def discreteQuotientBond ⦃S₁ S₂ : (DiscreteQuotient X)ᵒᵈ⦄ (h : S₁ ≤ S₂) :
    discreteQuotientFibre X S₂ → discreteQuotientFibre X S₁ :=
  DiscreteQuotient.ofLE h

/-- Definitional unfolding of `discreteQuotientBond`. -/
lemma discreteQuotientBond_def ⦃S₁ S₂ : (DiscreteQuotient X)ᵒᵈ⦄ (h : S₁ ≤ S₂) :
    discreteQuotientBond X h = DiscreteQuotient.ofLE h := rfl

@[simp, grind =]
lemma discreteQuotientBond_apply ⦃S₁ S₂ : (DiscreteQuotient X)ᵒᵈ⦄ (h : S₁ ≤ S₂)
    (a : discreteQuotientFibre X S₂) :
    discreteQuotientBond X h a = DiscreteQuotient.ofLE h a := rfl

@[simp]
lemma discreteQuotientBond_refl (S : (DiscreteQuotient X)ᵒᵈ) :
    discreteQuotientBond X (le_refl S) = id :=
  DiscreteQuotient.ofLE_refl

/-- Functoriality under composition for `discreteQuotientBond`. -/
lemma discreteQuotientBond_trans ⦃S₁ S₂ S₃ : (DiscreteQuotient X)ᵒᵈ⦄ (h₁ : S₁ ≤ S₂)
    (h₂ : S₂ ≤ S₃) :
    discreteQuotientBond X (h₁.trans h₂) =
      discreteQuotientBond X h₁ ∘ discreteQuotientBond X h₂ :=
  (DiscreteQuotient.ofLE_comp_ofLE h₂ h₁).symm

/-- For any compact Hausdorff totally disconnected space `X`, the quotient projections onto
`DiscreteQuotient X` induce a homeomorphism from `X` onto the directed inverse limit over
`(DiscreteQuotient X)ᵒᵈ`. -/
@[expose]
noncomputable def discreteQuotientInverseLimitHomeomorph
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    X ≃ₜ Topology.DirectedInverseLimit (discreteQuotientFibre X) (discreteQuotientBond X) :=
  Topology.DirectedInverseLimit.liftHomeomorph
    (fun S : (DiscreteQuotient X)ᵒᵈ ↦ ((OrderDual.ofDual S).proj : X → discreteQuotientFibre X S))
    (fun _ _ h x ↦ DiscreteQuotient.ofLE_proj h x)
    (fun S ↦ (OrderDual.ofDual S).proj_continuous)
    (fun S ↦ (OrderDual.ofDual S).proj_surjective)
    ((Topology.DirectedInverseLimit.injective_lift_iff _ _).mpr fun _ _ hxy ↦
      DiscreteQuotient.eq_of_forall_proj_eq fun Q ↦ hxy (OrderDual.toDual Q))

@[simp, grind =]
lemma discreteQuotientInverseLimitHomeomorph_apply
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (x : X) (S : (DiscreteQuotient X)ᵒᵈ) :
    (discreteQuotientInverseLimitHomeomorph X x).val S = (OrderDual.ofDual S).proj x := rfl

/-- Any compact Hausdorff totally disconnected space `X` satisfies `IsProfiniteSpace X`. -/
theorem isProfiniteSpace_of_compact_t2_totallyDisconnected
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] : IsProfiniteSpace X where
  exists_homeomorph_directedInverseLimit :=
    ⟨(DiscreteQuotient X)ᵒᵈ, inferInstance, inferInstance, ⟨OrderDual.toDual ⊤⟩,
      discreteQuotientFibre X, inferInstance, inferInstance,
      inferInstance, discreteQuotientBond X, discreteQuotientBond_refl X,
      fun _ _ _ h₁ h₂ ↦ discreteQuotientBond_trans X h₁ h₂,
      ⟨discreteQuotientInverseLimitHomeomorph X⟩⟩

end DiscreteQuotientLimit

end ForwardAndInverseImplication

section EquivalenceAndPermanence

/-- A topological space is profinite if and only if it is compact, Hausdorff, and totally
disconnected. -/
theorem isProfiniteSpace_iff_compact_t2_totallyDisconnected (X : Type u) [TopologicalSpace X] :
    IsProfiniteSpace X ↔ CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X :=
  ⟨fun h ↦ ⟨h.compactSpace, h.t2Space, h.totallyDisconnectedSpace⟩,
    fun ⟨_, _, _⟩ ↦ isProfiniteSpace_of_compact_t2_totallyDisconnected X⟩

/-- A topological space is profinite if and only if it is compact, Hausdorff, and
zero-dimensional. -/
theorem isProfiniteSpace_iff_compact_t2_zeroDimensional (X : Type u) [TopologicalSpace X] :
    IsProfiniteSpace X ↔ CompactSpace X ∧ T2Space X ∧ ZeroDimensionalSpace X := by
  rw [isProfiniteSpace_iff_compact_t2_totallyDisconnected]
  refine ⟨fun ⟨hC, hT2, hTD⟩ ↦ ?_, fun ⟨hC, hT2, hZD⟩ ↦ ?_⟩
  · have : CompactSpace X := hC
    have : T2Space X := hT2
    have : TotallyDisconnectedSpace X := hTD
    exact ⟨hC, hT2, inferInstance⟩
  · have : T2Space X := hT2
    have : ZeroDimensionalSpace X := hZD
    exact ⟨hC, hT2, TotallySeparatedSpace.totallyDisconnectedSpace X⟩

/-- Three-way characterization of profinite spaces: a topological space is profinite if and only if
it is compact, Hausdorff, and totally disconnected, if and only if it is compact, Hausdorff, and
zero-dimensional. -/
theorem isProfiniteSpace_tfae (X : Type u) [TopologicalSpace X] :
    List.TFAE [
      IsProfiniteSpace X,
      CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X,
      CompactSpace X ∧ T2Space X ∧ ZeroDimensionalSpace X
    ] := by
  refine List.tfae_of_forall (b := IsProfiniteSpace X) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isProfiniteSpace_iff_compact_t2_totallyDisconnected X).symm
  · exact (isProfiniteSpace_iff_compact_t2_zeroDimensional X).symm

namespace IsProfiniteSpace

/-- Profiniteness is preserved under homeomorphisms. -/
theorem of_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsProfiniteSpace X) (e : X ≃ₜ Y) : IsProfiniteSpace Y := by
  have : CompactSpace X := hX.compactSpace
  have : T2Space X := hX.t2Space
  have : TotallyDisconnectedSpace X := hX.totallyDisconnectedSpace
  exact (isProfiniteSpace_iff_compact_t2_totallyDisconnected Y).mpr
    ⟨e.compactSpace, e.t2Space, homeomorph_totallyDisconnectedSpace e.symm⟩

/-- Every finite discrete space is profinite. -/
theorem of_finite_discrete (X : Type u) [TopologicalSpace X] [Finite X] [DiscreteTopology X] :
    IsProfiniteSpace X :=
  (isProfiniteSpace_iff_compact_t2_totallyDisconnected X).mpr
    ⟨inferInstance, inferInstance, TotallySeparatedSpace.totallyDisconnectedSpace X⟩

/-- The binary product of two profinite spaces is profinite. -/
theorem prod {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsProfiniteSpace X) (hY : IsProfiniteSpace Y) : IsProfiniteSpace (X × Y) := by
  have : CompactSpace X := hX.compactSpace
  have : T2Space X := hX.t2Space
  have : TotallyDisconnectedSpace X := hX.totallyDisconnectedSpace
  have : CompactSpace Y := hY.compactSpace
  have : T2Space Y := hY.t2Space
  have : TotallyDisconnectedSpace Y := hY.totallyDisconnectedSpace
  exact (isProfiniteSpace_iff_compact_t2_totallyDisconnected (X × Y)).mpr
    ⟨inferInstance, inferInstance, Prod.totallyDisconnectedSpace⟩

/-- Any indexed product of profinite spaces is profinite. -/
theorem pi {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsProfiniteSpace (X i)) : IsProfiniteSpace (∀ i, X i) := by
  have : ∀ i, CompactSpace (X i) := fun i ↦ (hX i).compactSpace
  have : ∀ i, T2Space (X i) := fun i ↦ (hX i).t2Space
  have : ∀ i, TotallyDisconnectedSpace (X i) := fun i ↦ (hX i).totallyDisconnectedSpace
  exact (isProfiniteSpace_iff_compact_t2_totallyDisconnected (∀ i, X i)).mpr
    ⟨inferInstance, inferInstance, Pi.totallyDisconnectedSpace⟩

/-- Every closed subspace of a profinite space is profinite. -/
theorem subtype_isClosed {X : Type u} [TopologicalSpace X] (hX : IsProfiniteSpace X)
    {s : Set X} (hs : IsClosed s) : IsProfiniteSpace s := by
  have : CompactSpace X := hX.compactSpace
  have : T2Space X := hX.t2Space
  have : TotallyDisconnectedSpace X := hX.totallyDisconnectedSpace
  exact (isProfiniteSpace_iff_compact_t2_totallyDisconnected s).mpr
    ⟨isCompact_iff_compactSpace.mp hs.isCompact, inferInstance, Subtype.totallyDisconnectedSpace⟩

/-- The directed inverse limit of a continuous inverse system of profinite spaces is profinite. -/
theorem directedInverseLimit {Γ : Type*} [Preorder Γ] {P : Γ → Type u}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    [∀ γ, TopologicalSpace (P γ)]
    (hP : ∀ γ, IsProfiniteSpace (P γ))
    (hf : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) :
    IsProfiniteSpace (Topology.DirectedInverseLimit P f) := by
  have : ∀ γ, CompactSpace (P γ) := fun γ ↦ (hP γ).compactSpace
  have : ∀ γ, T2Space (P γ) := fun γ ↦ (hP γ).t2Space
  have : ∀ γ, TotallyDisconnectedSpace (P γ) := fun γ ↦ (hP γ).totallyDisconnectedSpace
  exact (isProfiniteSpace_iff_compact_t2_totallyDisconnected _).mpr
    ⟨Topology.compactSpace_directedInverseLimit hf,
      Topology.DirectedInverseLimit.instT2Space,
      Subtype.totallyDisconnectedSpace⟩

end IsProfiniteSpace

namespace Homeomorph

/-- Homeomorphic spaces are simultaneously profinite. -/
theorem isProfiniteSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsProfiniteSpace X ↔ IsProfiniteSpace Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

end Homeomorph

end EquivalenceAndPermanence

section Witnesses

/-- The Cantor space `ℕ → Bool` is nontrivial and profinite. -/
theorem isProfiniteSpace_nat_bool :
    Nontrivial (ℕ → Bool) ∧ IsProfiniteSpace (ℕ → Bool) :=
  ⟨inferInstance, IsProfiniteSpace.pi fun _ ↦ IsProfiniteSpace.of_finite_discrete Bool⟩

/-- The unit interval `unitInterval` is compact, Hausdorff, nontrivial, and connected, and
therefore not profinite. -/
theorem not_isProfiniteSpace_unitInterval :
    CompactSpace unitInterval ∧ T2Space unitInterval ∧ Nontrivial unitInterval ∧
      ConnectedSpace unitInterval ∧ ¬ IsProfiniteSpace unitInterval := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun hprof ↦ ?_⟩
  have : TotallyDisconnectedSpace unitInterval := hprof.totallyDisconnectedSpace
  have : Subsingleton unitInterval := subsingleton_of_preconnected_totallyDisconnected
  exact false_of_nontrivial_of_subsingleton unitInterval

end Witnesses
