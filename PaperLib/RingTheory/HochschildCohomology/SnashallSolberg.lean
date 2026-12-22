module

public import PaperLib.RingTheory.HochschildCohomology.Retraction
public import PaperLib.RingTheory.HochschildCohomology.TrivialExtension

import PaperLib.RingTheory.HochschildCohomology.TrivialExtensionSection
import Mathlib.Algebra.Ring.TransferInstance

/-!
# The Snashall--Solberg Conjecture and Symmetric Specializations

This module formalizes the Snashall--Solberg finite-generation conjecture for Hochschild
cohomology rings modulo homogeneous nilpotent elements (`RingTheory.SnashallSolbergConjecture`),
together with its self-injective (`RingTheory.SnashallSolbergSelfInjectiveConjecture`) and
symmetric (`RingTheory.SnashallSolbergSymmetricConjecture`) specializations over a field `K`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `RingTheory.SnashallSolbergConjecture`, `RingTheory.SnashallSolbergSelfInjectiveConjecture`,
  `RingTheory.SnashallSolbergSymmetricConjecture`: the general, self-injective, and symmetric
  Snashall--Solberg conjectures over a field `K`, with `_def` and `_iff` APIs.

## Main results

* `RingTheory.SnashallSolbergConjecture.to_selfInjective`,
  `RingTheory.SnashallSolbergSelfInjectiveConjecture.to_symmetric`,
  `RingTheory.SnashallSolbergConjecture.to_symmetric`: implication hierarchy among the variants.
* `RingTheory.algebraFiniteType_modHomogeneousNilpotent_of_algEquiv`,
  `RingTheory.algebraFiniteType_modHomogeneousNilpotent_iff_of_algEquiv`: universe-polymorphic
  invariance under `R`-algebra equivalence.
* `RingTheory.not_snashallSolbergConjecture_of_not_finiteType`,
  `RingTheory.not_snashallSolbergSelfInjectiveConjecture_of_not_finiteType`,
  `RingTheory.not_snashallSolbergSymmetricConjecture_of_not_finiteType`,
  `RingTheory.not_snashallSolbergSymmetricConjecture_of_base_not_finiteType`,
  `RingTheory.not_snashallSolbergSelfInjectiveConjecture_of_base_not_finiteType`,
  `RingTheory.not_snashallSolbergConjecture_of_base_not_finiteType`,
  `RingTheory.trivialExtension_symmetricCounterexample_of_base_not_finiteType`: refutation
  criteria across arbitrary universes and trivial-extension counterexample upgrades.
* `RingTheory.algebraFiniteType_hochschildCohomology_self`,
  `RingTheory.algebraFiniteType_modHomogeneousNilpotent_hochschildCohomology_self`,
  `RingTheory.isReduced_hochschildCohomology_self`,
  `RingTheory.hochschildCohomologySelfModNilAlgEquiv`,
  `RingTheory.isSymmetricFrobeniusFunctional_id`: unconditional ground-ring finite-type theorems
  and field base case.

## References

* N. Snashall and Ø. Solberg, *Support varieties and Hochschild cohomology rings*, Proc. London
  Math. Soc. (3) 88 (2004), no. 3, 705--732.
* K. Erdmann, M. Holloway, N. Snashall, Ø. Solberg, and R. Taillefer, *Support varieties for
  selfinjective algebras*, K-Theory 33 (2004), no. 1, 67--87.
* I. Assem, M. A. Gatica, R. Schiffler, and R. Taillefer, *Hochschild cohomology of relation
  extension algebras*, J. Pure Appl. Algebra 220 (2016), no. 7, 2471--2499.
* Kai Wang, Guodong Zhou, *A Symmetric Counterexample to the Snashall--Solberg Conjecture*,
  arXiv:2608.17706 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace RingTheory

section Conjectures

/-- The **Snashall--Solberg conjecture** over a field `K`: for every finite-dimensional
associative unital `K`-algebra `Λ`, the Hochschild cohomology algebra modulo its homogeneous
nilpotence ideal is finitely generated as a `K`-algebra. -/
def SnashallSolbergConjecture (K : Type u) [Field K] : Prop :=
  ∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ],
    Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))

/-- Definitional unfolding of `SnashallSolbergConjecture`. -/
theorem snashallSolbergConjecture_def {K : Type u} [Field K] :
    SnashallSolbergConjecture K =
      (∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ],
        Algebra.FiniteType K
          (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :=
  propext Iff.rfl

/-- Characterization of `SnashallSolbergConjecture`. -/
theorem snashallSolbergConjecture_iff {K : Type u} [Field K] :
    SnashallSolbergConjecture K ↔
      ∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ],
        Algebra.FiniteType K
          (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ)) :=
  Iff.rfl

/-- The **self-injective Snashall--Solberg conjecture** over a field `K`: for every
finite-dimensional two-sided self-injective `K`-algebra `Λ`, the Hochschild cohomology algebra
modulo its homogeneous nilpotence ideal is finitely generated as a `K`-algebra. -/
def SnashallSolbergSelfInjectiveConjecture (K : Type u) [Field K] : Prop :=
  ∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ] [Ring.IsSelfInjective Λ],
    Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))

/-- Definitional unfolding of `SnashallSolbergSelfInjectiveConjecture`. -/
theorem snashallSolbergSelfInjectiveConjecture_def {K : Type u} [Field K] :
    SnashallSolbergSelfInjectiveConjecture K =
      (∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ] [Ring.IsSelfInjective Λ],
        Algebra.FiniteType K
          (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :=
  propext Iff.rfl

/-- Characterization of `SnashallSolbergSelfInjectiveConjecture`. -/
theorem snashallSolbergSelfInjectiveConjecture_iff {K : Type u} [Field K] :
    SnashallSolbergSelfInjectiveConjecture K ↔
      ∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ] [Ring.IsSelfInjective Λ],
        Algebra.FiniteType K
          (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ)) :=
  Iff.rfl

/-- The **symmetric Snashall--Solberg conjecture** over a field `K`: for every finite-dimensional
symmetric `K`-algebra `Λ` (carrying a symmetric Frobenius functional `φ : Λ →ₗ[K] K`), the
Hochschild cohomology algebra modulo its homogeneous nilpotence ideal is finitely generated as a
`K`-algebra. -/
def SnashallSolbergSymmetricConjecture (K : Type u) [Field K] : Prop :=
  ∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ],
    (∃ φ : Λ →ₗ[K] K, φ.IsSymmetricFrobeniusFunctional) →
      Algebra.FiniteType K
        (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))

/-- Definitional unfolding of `SnashallSolbergSymmetricConjecture`. -/
theorem snashallSolbergSymmetricConjecture_def {K : Type u} [Field K] :
    SnashallSolbergSymmetricConjecture K =
      (∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ],
        (∃ φ : Λ →ₗ[K] K, φ.IsSymmetricFrobeniusFunctional) →
          Algebra.FiniteType K
            (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :=
  propext Iff.rfl

/-- Characterization of `SnashallSolbergSymmetricConjecture`. -/
theorem snashallSolbergSymmetricConjecture_iff {K : Type u} [Field K] :
    SnashallSolbergSymmetricConjecture K ↔
      ∀ (Λ : Type u) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ],
        (∃ φ : Λ →ₗ[K] K, φ.IsSymmetricFrobeniusFunctional) →
          Algebra.FiniteType K
            (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ)) :=
  Iff.rfl

end Conjectures

section Implications

/-- The general Snashall--Solberg conjecture over `K` implies its self-injective
specialization. -/
theorem SnashallSolbergConjecture.to_selfInjective {K : Type u} [Field K]
    (h : SnashallSolbergConjecture K) : SnashallSolbergSelfInjectiveConjecture K := by
  rw [snashallSolbergConjecture_iff] at h
  rw [snashallSolbergSelfInjectiveConjecture_iff]
  intro Λ _ _ _ _
  exact h Λ

/-- The self-injective Snashall--Solberg conjecture over `K` implies its symmetric specialization,
because any finite-dimensional symmetric algebra over a field is quasi-Frobenius and hence
two-sided self-injective. -/
theorem SnashallSolbergSelfInjectiveConjecture.to_symmetric {K : Type u} [Field K]
    (h : SnashallSolbergSelfInjectiveConjecture K) : SnashallSolbergSymmetricConjecture K := by
  rw [snashallSolbergSelfInjectiveConjecture_iff] at h
  rw [snashallSolbergSymmetricConjecture_iff]
  intro Λ _ _ _ ⟨_, hφ⟩
  have : Ring.IsQuasiFrobenius Λ := hφ.isFrobeniusFunctional.isQuasiFrobenius
  exact h Λ

/-- The general Snashall--Solberg conjecture over `K` implies its symmetric specialization. -/
theorem SnashallSolbergConjecture.to_symmetric {K : Type u} [Field K]
    (h : SnashallSolbergConjecture K) : SnashallSolbergSymmetricConjecture K :=
  h.to_selfInjective.to_symmetric

end Implications

section EquivalenceInvariance

/-- Finite-type generation of Hochschild cohomology modulo homogeneous nilpotents transfers along
any `R`-algebra equivalence `e : Λ ≃ₐ[R] Γ` across arbitrary universes. -/
theorem algebraFiniteType_modHomogeneousNilpotent_of_algEquiv {R : Type*} {Λ : Type u}
    {Γ : Type v} [CommRing R] [Ring Λ] [Ring Γ] [Algebra R Λ] [Algebra R Γ]
    (e : Λ ≃ₐ[R] Γ)
    [hΛ : Algebra.FiniteType R
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Λ))] :
    Algebra.FiniteType R
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Γ)) :=
  Algebra.FiniteType.equiv hΛ
    (GradedAlgebra.equivModHomogeneousNilpotent (cohomologyAlgEquivOfAlgEquiv e)).toAlgEquiv

/-- Finite-type generation of Hochschild cohomology modulo homogeneous nilpotents is invariant
under `R`-algebra equivalence across arbitrary universes. -/
theorem algebraFiniteType_modHomogeneousNilpotent_iff_of_algEquiv {R : Type*} {Λ : Type u}
    {Γ : Type v} [CommRing R] [Ring Λ] [Ring Γ] [Algebra R Λ] [Algebra R Γ]
    (e : Λ ≃ₐ[R] Γ) :
    Algebra.FiniteType R
        (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Λ)) ↔
      Algebra.FiniteType R
        (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Γ)) :=
  ⟨fun h ↦
      have : Algebra.FiniteType R
          (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Λ)) := h
      algebraFiniteType_modHomogeneousNilpotent_of_algEquiv e,
    fun h ↦
      have : Algebra.FiniteType R
          (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Γ)) := h
      algebraFiniteType_modHomogeneousNilpotent_of_algEquiv e.symm⟩

end EquivalenceInvariance

section SmallModel

private structure SmallModel (K : Type u) (Λ : Type v) [Field K] [Ring Λ] [Algebra K Λ]
    [FiniteDimensional K Λ] : Type u where
  coords : Fin (Module.finrank K Λ) → K

private noncomputable def smallEquiv (K : Type u) (Λ : Type v) [Field K] [Ring Λ] [Algebra K Λ]
    [FiniteDimensional K Λ] : SmallModel K Λ ≃ Λ where
  toFun x := (Module.finBasis K Λ).equivFun.symm x.coords
  invFun a := ⟨(Module.finBasis K Λ).equivFun a⟩
  left_inv _ := congrArg SmallModel.mk ((Module.finBasis K Λ).equivFun.apply_symm_apply _)
  right_inv a := (Module.finBasis K Λ).equivFun.symm_apply_apply a

private noncomputable instance instRingSmallModel (K : Type u) (Λ : Type v) [Field K] [Ring Λ]
    [Algebra K Λ] [FiniteDimensional K Λ] : Ring (SmallModel K Λ) :=
  (smallEquiv K Λ).ring

private noncomputable def smallRingEquiv (K : Type u) (Λ : Type v) [Field K] [Ring Λ]
    [Algebra K Λ] [FiniteDimensional K Λ] : SmallModel K Λ ≃+* Λ where
  __ := smallEquiv K Λ
  map_mul' _ _ := (smallEquiv K Λ).apply_symm_apply _
  map_add' _ _ := (smallEquiv K Λ).apply_symm_apply _

private noncomputable instance instAlgebraSmallModel (K : Type u) (Λ : Type v) [Field K] [Ring Λ]
    [Algebra K Λ] [FiniteDimensional K Λ] : Algebra K (SmallModel K Λ) :=
  RingHom.toAlgebra' ((smallRingEquiv K Λ).symm.toRingHom.comp (algebraMap K Λ)) fun c x ↦
    (smallRingEquiv K Λ).injective (by
      rw [map_mul, map_mul, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, Algebra.commutes])

private noncomputable def smallModelAlgEquiv (K : Type u) (Λ : Type v) [Field K] [Ring Λ]
    [Algebra K Λ] [FiniteDimensional K Λ] : Λ ≃ₐ[K] SmallModel K Λ :=
  AlgEquiv.ofCommutes (smallRingEquiv K Λ).symm fun _ ↦ rfl

private theorem smallModel_finiteDimensional (K : Type u) (Λ : Type v) [Field K] [Ring Λ]
    [Algebra K Λ] [FiniteDimensional K Λ] : FiniteDimensional K (SmallModel K Λ) :=
  (smallModelAlgEquiv K Λ).toLinearEquiv.finiteDimensional

private theorem isSymmetricFrobeniusFunctional_comp_algEquiv_symm {K : Type u} [Field K]
    {Λ : Type v} {Γ : Type*} [Ring Λ] [Ring Γ] [Algebra K Λ] [Algebra K Γ]
    (e : Λ ≃ₐ[K] Γ) {φ : Λ →ₗ[K] K} (hφ : φ.IsSymmetricFrobeniusFunctional) :
    (φ ∘ₗ e.symm.toLinearMap).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun a ha ↦ e.symm.injective (by
        rw [map_zero]
        refine hφ.isFrobeniusFunctional.eq_zero_of_forall_left fun b ↦ ?_
        have hb := ha (e b)
        simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
          AlgEquiv.symm_apply_apply] at hb
        exact hb),
     fun b hb ↦ e.symm.injective (by
        rw [map_zero]
        refine hφ.isFrobeniusFunctional.eq_zero_of_forall_right fun a ↦ ?_
        have ha := hb (e a)
        simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
          AlgEquiv.symm_apply_apply] at ha
        exact ha)⟩
  apply_mul_comm a b := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
    exact hφ.apply_mul_comm _ _

end SmallModel

section Refutations

/-- Any finite-dimensional `K`-algebra `Λ` (in an arbitrary universe `v`) whose Hochschild
cohomology modulo homogeneous nilpotents is not of finite type over `K` refutes
`SnashallSolbergConjecture K`. -/
theorem not_snashallSolbergConjecture_of_not_finiteType {K : Type u} [Field K] {Λ : Type v}
    [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ]
    (hnot : ¬ Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :
    ¬ SnashallSolbergConjecture K := by
  intro hconj
  rw [snashallSolbergConjecture_iff] at hconj
  have : FiniteDimensional K (SmallModel K Λ) := smallModel_finiteDimensional K Λ
  have hsmall := hconj (SmallModel K Λ)
  exact hnot ((algebraFiniteType_modHomogeneousNilpotent_iff_of_algEquiv
    (smallModelAlgEquiv K Λ)).mpr hsmall)

/-- Any finite-dimensional two-sided self-injective `K`-algebra `Λ` (in an arbitrary universe `v`)
whose Hochschild cohomology modulo homogeneous nilpotents is not of finite type over `K` refutes
`SnashallSolbergSelfInjectiveConjecture K`. -/
theorem not_snashallSolbergSelfInjectiveConjecture_of_not_finiteType {K : Type u} [Field K]
    {Λ : Type v} [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ] [Ring.IsSelfInjective Λ]
    (hnot : ¬ Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :
    ¬ SnashallSolbergSelfInjectiveConjecture K := by
  intro hconj
  rw [snashallSolbergSelfInjectiveConjecture_iff] at hconj
  have : FiniteDimensional K (SmallModel K Λ) := smallModel_finiteDimensional K Λ
  have : Ring.IsSelfInjective (SmallModel K Λ) :=
    (smallModelAlgEquiv K Λ).toRingEquiv.isSelfInjective
  have hsmall := hconj (SmallModel K Λ)
  exact hnot ((algebraFiniteType_modHomogeneousNilpotent_iff_of_algEquiv
    (smallModelAlgEquiv K Λ)).mpr hsmall)

/-- Any finite-dimensional symmetric `K`-algebra `Λ` (in an arbitrary universe `v`) whose
Hochschild cohomology modulo homogeneous nilpotents is not of finite type over `K` refutes
`SnashallSolbergSymmetricConjecture K`. -/
theorem not_snashallSolbergSymmetricConjecture_of_not_finiteType {K : Type u} [Field K]
    {Λ : Type v} [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ]
    (hsym : ∃ φ : Λ →ₗ[K] K, φ.IsSymmetricFrobeniusFunctional)
    (hnot : ¬ Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :
    ¬ SnashallSolbergSymmetricConjecture K := by
  intro hconj
  rw [snashallSolbergSymmetricConjecture_iff] at hconj
  obtain ⟨φ, hφ⟩ := hsym
  have : FiniteDimensional K (SmallModel K Λ) := smallModel_finiteDimensional K Λ
  have hsmall := hconj (SmallModel K Λ) ⟨φ ∘ₗ (smallModelAlgEquiv K Λ).symm.toLinearMap,
    isSymmetricFrobeniusFunctional_comp_algEquiv_symm (smallModelAlgEquiv K Λ) hφ⟩
  exact hnot ((algebraFiniteType_modHomogeneousNilpotent_iff_of_algEquiv
    (smallModelAlgEquiv K Λ)).mpr hsmall)

/-- **Trivial-extension counterexample upgrade (symmetric variant)**: any finite-dimensional
`K`-algebra `Λ` (in an arbitrary universe `v`) with non-finite-type `HH^*(Λ)/𝒩` produces a
finite-dimensional symmetric trivial extension `TrivialExtension K Λ` refuting
`SnashallSolbergSymmetricConjecture K`. -/
theorem not_snashallSolbergSymmetricConjecture_of_base_not_finiteType {K : Type u} [Field K]
    {Λ : Type v} [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ]
    (hnot : ¬ Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :
    ¬ SnashallSolbergSymmetricConjecture K :=
  not_snashallSolbergSymmetricConjecture_of_not_finiteType
    ⟨TrivialExtension.frobeniusFunctional K Λ,
      TrivialExtension.isSymmetricFrobeniusFunctional_frobeniusFunctional K Λ⟩
    (TrivialExtension.not_finiteType_trivialExtension_modNil_of_not_finiteType K Λ hnot)

/-- **Trivial-extension counterexample upgrade (self-injective variant)**: any finite-dimensional
`K`-algebra `Λ` with non-finite-type `HH^*(Λ)/𝒩` refutes
`SnashallSolbergSelfInjectiveConjecture K`. -/
theorem not_snashallSolbergSelfInjectiveConjecture_of_base_not_finiteType {K : Type u} [Field K]
    {Λ : Type v} [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ]
    (hnot : ¬ Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :
    ¬ SnashallSolbergSelfInjectiveConjecture K := fun h ↦
  not_snashallSolbergSymmetricConjecture_of_base_not_finiteType hnot h.to_symmetric

/-- **Trivial-extension counterexample upgrade (general variant)**: any finite-dimensional
`K`-algebra `Λ` with non-finite-type `HH^*(Λ)/𝒩` refutes `SnashallSolbergConjecture K`. -/
theorem not_snashallSolbergConjecture_of_base_not_finiteType {K : Type u} [Field K]
    {Λ : Type v} [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ]
    (hnot : ¬ Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :
    ¬ SnashallSolbergConjecture K := fun h ↦
  not_snashallSolbergSymmetricConjecture_of_base_not_finiteType hnot h.to_symmetric

/-- Full trivial-extension counterexample package from any base finite-dimensional `K`-algebra `Λ`
whose `HH^*(Λ)/𝒩` is not of finite type: `TrivialExtension K Λ` is finite-dimensional, symmetric
Frobenius, quasi-Frobenius, two-sided self-injective, has non-finite-type `HH^*(T(Λ))/𝒩`, and
refutes all three Snashall--Solberg conjecture variants over `K`. -/
theorem trivialExtension_symmetricCounterexample_of_base_not_finiteType {K : Type u} [Field K]
    {Λ : Type v} [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ]
    (hnot : ¬ Algebra.FiniteType K
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading K Λ))) :
    FiniteDimensional K (TrivialExtension K Λ) ∧
      (TrivialExtension.frobeniusFunctional K Λ).IsSymmetricFrobeniusFunctional ∧
      Ring.IsQuasiFrobenius (TrivialExtension K Λ) ∧
      Ring.IsSelfInjective (TrivialExtension K Λ) ∧
      ¬ Algebra.FiniteType K (GradedAlgebra.ModHomogeneousNilpotent
        (hochschildCohomologyGrading K (TrivialExtension K Λ))) ∧
      ¬ SnashallSolbergSymmetricConjecture K ∧
      ¬ SnashallSolbergSelfInjectiveConjecture K ∧
      ¬ SnashallSolbergConjecture K :=
  ⟨inferInstance, TrivialExtension.isSymmetricFrobeniusFunctional_frobeniusFunctional K Λ,
    TrivialExtension.isQuasiFrobenius_trivialExtension K Λ,
    TrivialExtension.isSelfInjective_trivialExtension K Λ,
    TrivialExtension.not_finiteType_trivialExtension_modNil_of_not_finiteType K Λ hnot,
    not_snashallSolbergSymmetricConjecture_of_base_not_finiteType hnot,
    not_snashallSolbergSelfInjectiveConjecture_of_base_not_finiteType hnot,
    not_snashallSolbergConjecture_of_base_not_finiteType hnot⟩

end Refutations

section UnconditionalBaseCases

/-- Over any commutative ring `R`, the Hochschild cohomology algebra `HH^*(R)` is of finite type
as an `R`-algebra. -/
theorem algebraFiniteType_hochschildCohomology_self (R : Type*) [CommRing R] :
    Algebra.FiniteType R (HochschildCohomology R R) :=
  Algebra.FiniteType.equiv inferInstance (hochschildCohomologySelfAlgEquiv R)

/-- Over any commutative ring `R`, the Hochschild cohomology algebra of `R` modulo homogeneous
nilpotents is of finite type as an `R`-algebra. -/
theorem algebraFiniteType_modHomogeneousNilpotent_hochschildCohomology_self (R : Type*)
    [CommRing R] :
    Algebra.FiniteType R
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R R)) :=
  have : Algebra.FiniteType R (HochschildCohomology R R) :=
    algebraFiniteType_hochschildCohomology_self R
  Algebra.FiniteType.of_surjective
    (GradedAlgebra.quotientMkModNil (hochschildCohomologyGrading R R)).toAlgHom
    (GradedAlgebra.quotientMkModNil_surjective (hochschildCohomologyGrading R R))

/-- Over any reduced commutative ring `R`, the Hochschild cohomology algebra `HH^*(R)` is
reduced. -/
theorem isReduced_hochschildCohomology_self (R : Type*) [CommRing R] [IsReduced R] :
    IsReduced (HochschildCohomology R R) :=
  ⟨fun x ⟨n, hn⟩ ↦ by
    let e := hochschildCohomologySelfAlgEquiv R
    have hx : (e.symm x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    have h0 : e.symm x = 0 := IsReduced.eq_zero _ ⟨n, hx⟩
    simpa using congrArg e h0⟩

/-- Over any reduced commutative ring `R` (in particular, any field `K`), `HH^*(R)/𝒩` is
canonically `R`-algebra isomorphic to `R`. -/
noncomputable def hochschildCohomologySelfModNilAlgEquiv (R : Type*)
    [CommRing R] [IsReduced R] :
    GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R R) ≃ₐ[R] R :=
  have : IsReduced (HochschildCohomology R R) := isReduced_hochschildCohomology_self R
  (GradedAlgebra.modHomogeneousNilpotentEquivSelfOfIsReduced
    (hochschildCohomologyGrading R R)).toAlgEquiv.trans
    (hochschildCohomologySelfAlgEquiv R).symm

/-- Every field `K` is a symmetric Frobenius `K`-algebra via the identity functional
`LinearMap.id : K →ₗ[K] K`. -/
theorem isSymmetricFrobeniusFunctional_id (K : Type u) [Field K] :
    (LinearMap.id : K →ₗ[K] K).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun a h ↦ by simpa using h 1, fun b h ↦ by simpa using h 1⟩
  apply_mul_comm a b := mul_comm a b

end UnconditionalBaseCases

end RingTheory
