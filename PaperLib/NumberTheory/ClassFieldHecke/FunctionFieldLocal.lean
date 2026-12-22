/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Congr
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Extension
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalDegree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.Topology.Algebra.ValuativeRel.Completion
public import TauCeti.Topology.Algebra.Valued.WithVal
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdele

import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing

/-!
# Local-Field Structure of Function-Field Completions

This module bridges the canonical `ValuativeRel` structure on the completion `P.Completion` at a
place `P : Place k F` of a global function field `F / k` (from
`Mathlib.Topology.Algebra.ValuativeRel.Completion` and `TauCeti.Topology.Algebra.Valued.WithVal`)
with its `IsNonarchimedeanLocalField` structure, ring of integers, residue field, normalized
valuation, unit filtration, ramification index, inertia degree, and local Galois group, and bridges
the local Frobenius automorphism `TauCeti.frobeniusAlgEquiv` and
`TauCeti.ClassFieldTheory.localArtinMap` to `HasUnramifiedPlaceArtinSymbol`.
-/

open scoped ValuativeRel WithZero

namespace TauCeti.FunctionField

public section

section SingleCompletion

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The valuation `Valued.v` on `P.Completion` is surjective onto `ℤᵐ⁰`. -/
theorem valuation_surjective_completion (P : Place k F) :
    Function.Surjective (Valued.v : Valuation P.Completion ℤᵐ⁰) := fun γ ↦ by
  obtain ⟨x, hx⟩ := P.completionPlace.valuation_surjective γ
  exact ⟨x, by rwa [← P.completionPlace_valuation]⟩

/-- The valuation on `P.Completion` is nontrivial. -/
instance isNontrivialCompletion (P : Place k F) :
    ValuativeRel.IsNontrivial P.Completion :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation P.Completion ℤᵐ⁰)).mpr
    (Valuation.isNontrivial_of_surjective (valuation_surjective_completion P))

/-- The valuative ring of integers `𝒪[P.Completion]` coincides with
`P.completionPlace.integers.toSubring`. -/
theorem integer_eq_completionIntegers (P : Place k F) :
    𝒪[P.Completion] = P.completionPlace.integers.toSubring := by
  ext x
  rw [ValuationSubring.mem_toSubring, Place.mem_integers_iff, Place.completionPlace_valuation,
    Valuation.mem_integer_iff]
  exact (Valuation.vle_one_iff (ValuativeRel.valuation P.Completion)).symm.trans
    (Valuation.vle_one_iff (Valued.v : Valuation P.Completion ℤᵐ⁰))

/-- Canonical ring isomorphism between `𝒪[P.Completion]` and `P.completionPlace.integers`. -/
noncomputable def integerEquivCompletionIntegers (P : Place k F) :
    𝒪[P.Completion] ≃+* P.completionPlace.integers :=
  RingEquiv.subringCongr (integer_eq_completionIntegers P)

@[simp]
theorem coe_integerEquivCompletionIntegers (P : Place k F) (x : 𝒪[P.Completion]) :
    (integerEquivCompletionIntegers P x : P.Completion) = (x : P.Completion) := by rfl

@[simp]
theorem coe_integerEquivCompletionIntegers_symm (P : Place k F)
    (x : P.completionPlace.integers) :
    ((integerEquivCompletionIntegers P).symm x : P.Completion) = (x : P.Completion) := by rfl

/-- Canonical ring isomorphism between the function-field residue field `P.ResidueField` and the
valuative residue field `𝓀[P.Completion]`. -/
noncomputable def residueFieldEquivValuativeCompletion (P : Place k F) :
    P.ResidueField ≃+* 𝓀[P.Completion] :=
  P.residueFieldEquivCompletion.toRingEquiv.trans
    (IsLocalRing.ResidueField.mapEquiv (integerEquivCompletionIntegers P).symm)

@[simp]
theorem residueFieldEquivValuativeCompletion_apply_residue (P : Place k F) (x : P.integers) :
    residueFieldEquivValuativeCompletion P (IsLocalRing.residue P.integers x) =
      IsLocalRing.residue 𝒪[P.Completion]
        ⟨P.completionEmbedding x,
          (integer_eq_completionIntegers P).ge ((ValuationSubring.mem_toSubring _ _).mpr
            (P.completionIntegersEmbedding_apply x ▸
                (P.completionIntegersEmbedding x).property))⟩ := by
  rw [residueFieldEquivValuativeCompletion, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    P.residueFieldEquivCompletion_apply_residue, IsLocalRing.ResidueField.mapEquiv_apply,
    IsLocalRing.ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue _) (Subtype.ext (P.completionIntegersEmbedding_apply x))

/-- Every completion `P.Completion` of a global function field over a finite constant field is a
nonarchimedean local field. -/
theorem isNonarchimedeanLocalField_completion [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) : IsNonarchimedeanLocalField P.Completion := by
  have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have _ : Finite P.ResidueField := Module.finite_of_finite k
  have _ : (Valued.v : Valuation P.Completion ℤᵐ⁰).IsRankOneDiscrete :=
    P.completionPlace_valuation_eq ▸ inferInstance
  let e : Valued.integer P.Completion ≃+* P.completionPlace.integers :=
    RingEquiv.subringCongr <| by
      ext x
      simp [Valued.integer, Valuation.mem_integer_iff]
  have _ : Finite (IsLocalRing.ResidueField (Valued.integer P.Completion)) :=
    Finite.of_equiv _ (P.residueFieldEquivCompletion.toRingEquiv.trans
      (IsLocalRing.ResidueField.mapEquiv e.symm)).toEquiv
  have _ : LocallyCompactSpace P.Completion :=
    Valued.integer.locallyCompactSpace_of_finite_residueField
  exact ⟨⟩

/-- The cardinality of the valuative residue field `𝓀[P.Completion]` is `|k| ^ P.degree`. -/
theorem natCard_residueField_completion (hF : IsFunctionField k F) (P : Place k F) :
    Nat.card 𝓀[P.Completion] = Nat.card k ^ P.degree := by
  have _ := P.finiteDimensional_residueField hF
  rw [← Nat.card_congr (residueFieldEquivValuativeCompletion P).toEquiv,
    P.degree_eq_finrank]
  exact Module.natCard_eq_pow_finrank

/-- On `P.Completion`, TauCeti's `normalizedValuationWithZero` is the reciprocal of `Valued.v`. -/
@[simp]
theorem normalizedValuationWithZero_completion (P : Place k F)
    [IsNonarchimedeanLocalField P.Completion] (x : P.Completion) :
    TauCeti.normalizedValuationWithZero P.Completion x = (Valued.v x)⁻¹ :=
  Valuation.normalizedValuationWithZero_eq_inv_of_surjective _
    (valuation_surjective_completion P) x

/-- The additive normalized valuation of a unit `u : P.Completionˣ` equals
`P.completionPlace.ord u`. -/
theorem toAdd_normalizedValuation_completion (P : Place k F)
    [IsNonarchimedeanLocalField P.Completion] (u : P.Completionˣ) :
    (TauCeti.normalizedValuation P.Completion u).toAdd =
      P.completionPlace.ord (u : P.Completion) := by
  have h := normalizedValuationWithZero_completion P (u : P.Completion)
  rw [TauCeti.normalizedValuationWithZero_coe, ← P.completionPlace_valuation,
    P.completionPlace.valuation_eq_exp_neg_ord u.ne_zero, ← WithZero.exp_neg, neg_neg,
    WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  simpa using congrArg Multiplicative.toAdd h

/-- A unit `u : P.Completionˣ` lies in `unitFiltration P.Completion 0` iff `Valued.v u = 1`. -/
theorem mem_unitFiltration_zero_completion_iff (P : Place k F)
    [IsNonarchimedeanLocalField P.Completion] {u : P.Completionˣ} :
    u ∈ TauCeti.unitFiltration P.Completion 0 ↔ Valued.v (u : P.Completion) = 1 := by
  rw [TauCeti.mem_unitFiltration_zero]
  exact (ValuativeRel.isEquiv (ValuativeRel.valuation P.Completion)
    (Valued.v : Valuation P.Completion ℤᵐ⁰)).eq_one_iff_eq_one

/-- A unit `u : P.Completionˣ` lies in `unitFiltration P.Completion 0` iff
`P.completionPlace.ord u = 0`. -/
theorem mem_unitFiltration_zero_completion_iff_ord_eq_zero (P : Place k F)
    [IsNonarchimedeanLocalField P.Completion] {u : P.Completionˣ} :
    u ∈ TauCeti.unitFiltration P.Completion 0 ↔
      P.completionPlace.ord (u : P.Completion) = 0 := by
  rw [mem_unitFiltration_zero_completion_iff, ← P.completionPlace_valuation,
    P.completionPlace.valuation_eq_exp_neg_ord u.ne_zero]
  constructor
  · intro h
    have h1 : WithZero.exp (-(P.completionPlace.ord (u : P.Completion))) = WithZero.exp (0 : ℤ) :=
      by simpa using h
    have h2 : -(P.completionPlace.ord (u : P.Completion)) = 0 :=
      WithZero.exp_injective h1
    omega
  · intro h
    simp [h]

end SingleCompletion

section CompletionExtension

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
variable (P : Place k F) (P' : Place k F') (hP : P'.restrict k F = P)

/-- The completion extension `P.Completion → P'.Completion` is a `ValuativeExtension`. -/
theorem completionValuativeExtension :
    let _ := P.completionExtensionAlgebra P' hP
    ValuativeExtension P.Completion P'.Completion := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  refine ⟨fun {a b} ↦ ?_⟩
  rw [P.algebraMap_completionExtensionAlgebra P' hP,
    Valuation.vle_iff_le (Valued.v : Valuation P'.Completion ℤᵐ⁰),
    Valuation.vle_iff_le (Valued.v : Valuation P.Completion ℤᵐ⁰),
    P.valuation_completionExtension, P.valuation_completionExtension]
  exact pow_le_pow_iff_left₀ zero_le zero_le (Place.ramificationIdx_pos F P').ne'

/-- The local-field ramification index of `P'.Completion / P.Completion` equals
`Place.ramificationIdx F P'`. -/
theorem ramificationIndex_completion [IsNonarchimedeanLocalField P.Completion]
    [IsNonarchimedeanLocalField P'.Completion] [FiniteDimensional F F'] :
    let _ := P.completionExtensionAlgebra P' hP
    TauCeti.ramificationIndex P.Completion P'.Completion = Place.ramificationIdx F P' := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have _ : FiniteDimensional P.Completion P'.Completion := P.finiteDimensional_completion P' hP
  refine TauCeti.ramificationIndex_eq_iff.2 fun x ↦ WithZero.coe_injective ?_
  rw [WithZero.coe_pow, ← TauCeti.normalizedValuationWithZero_coe,
    ← TauCeti.normalizedValuationWithZero_coe, normalizedValuationWithZero_completion,
    normalizedValuationWithZero_completion, Units.coe_map, MonoidHom.coe_ofClass,
    P.algebraMap_completionExtensionAlgebra P' hP, P.valuation_completionExtension, inv_pow]

/-- The local-field inertia degree of `P'.Completion / P.Completion` equals
`Place.relativeDegree k F P'`. -/
theorem inertiaDegree_completion [IsNonarchimedeanLocalField P.Completion]
    [IsNonarchimedeanLocalField P'.Completion] [FiniteDimensional F F'] :
    let _ := P.completionExtensionAlgebra P' hP
    have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
    TauCeti.inertiaDegree P.Completion P'.Completion = Place.relativeDegree k F P' := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have _ : FiniteDimensional P.Completion P'.Completion := P.finiteDimensional_completion P' hP
  have h := TauCeti.ramificationIndex_mul_inertiaDegree P.Completion P'.Completion
  have hram : TauCeti.ramificationIndex P.Completion P'.Completion = Place.ramificationIdx F P' :=
    ramificationIndex_completion P P' hP
  have hfin : Module.finrank P.Completion P'.Completion =
      Place.ramificationIdx F P' * Place.relativeDegree k F P' := P.finrank_completion P' hP
  rw [hram, hfin] at h
  exact Nat.eq_of_mul_eq_mul_left (Place.ramificationIdx_pos F P') h

/-- `P'.Completion / P.Completion` is unramified iff `Place.ramificationIdx F P' = 1`. -/
theorem isUnramified_completion_iff [IsNonarchimedeanLocalField P.Completion]
    [IsNonarchimedeanLocalField P'.Completion] [FiniteDimensional F F'] :
    let _ := P.completionExtensionAlgebra P' hP
    TauCeti.IsUnramified P.Completion P'.Completion ↔ Place.ramificationIdx F P' = 1 := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have _ : FiniteDimensional P.Completion P'.Completion := P.finiteDimensional_completion P' hP
  have hram : TauCeti.ramificationIndex P.Completion P'.Completion = Place.ramificationIdx F P' :=
    ramificationIndex_completion P P' hP
  rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one, hram]

end CompletionExtension

section DecompositionGroup

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
variable (P : Place k F) (P' : Place k F') (hP : P'.restrict k F = P)

/-- An element of the decomposition group of `P'` induces a `P.Completion`-algebra automorphism
of `P'.Completion`. -/
noncomputable def completionDecompositionAlgEquiv
    (g : P'.integers.decompositionSubgroup F) :
    let _ := P.completionExtensionAlgebra P' hP
    P'.Completion ≃ₐ[P.Completion] P'.Completion := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  let hval : ∀ y : F', P'.valuation ((g : F' ≃ₐ[F] F').restrictScalars k y) = P'.valuation y :=
    fun y ↦ Place.valuation_decompositionSubgroup_apply F P' g y
  let e := Place.completionCongr P' P' ((g : F' ≃ₐ[F] F').restrictScalars k) hval
  refine AlgEquiv.ofCommutes (e := e.toRingEquiv) fun a ↦ ?_
  have hcomp : e.toRingEquiv.toRingHom.comp (P.completionExtension P' hP) =
      P.completionExtension P' hP :=
    P.eq_completionExtension_of_continuous P' hP
      ((Place.continuous_completionCongr _).comp (P.continuous_completionExtension P' hP))
      fun x ↦ by
        rw [RingHom.comp_apply, P.completionExtension_completionEmbedding]
        change e (P'.completionEmbedding (algebraMap F F' x)) = _
        rw [Place.completionCongr_completionEmbedding]
        exact congrArg P'.completionEmbedding (g.val.commutes x)
  rw [P.algebraMap_completionExtensionAlgebra P' hP]
  exact RingHom.congr_fun hcomp a

/-- Action of `completionDecompositionAlgEquiv` on the dense subfield `F'`. -/
@[simp]
theorem completionDecompositionAlgEquiv_completionEmbedding
    (g : P'.integers.decompositionSubgroup F) (x : F') :
    let _ := P.completionExtensionAlgebra P' hP
    completionDecompositionAlgEquiv P P' hP g (P'.completionEmbedding x) =
      P'.completionEmbedding ((g : F' ≃ₐ[F] F') x) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  exact Place.completionCongr_completionEmbedding (σ := (g : F' ≃ₐ[F] F').restrictScalars k)
    (fun y ↦ Place.valuation_decompositionSubgroup_apply F P' g y) x

/-- Continuous action of `completionDecompositionAlgEquiv`. -/
theorem continuous_completionDecompositionAlgEquiv
    (g : P'.integers.decompositionSubgroup F) :
    let _ := P.completionExtensionAlgebra P' hP
    Continuous (completionDecompositionAlgEquiv P P' hP g) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  exact Place.continuous_completionCongr (σ := (g : F' ≃ₐ[F] F').restrictScalars k)
    (fun y ↦ Place.valuation_decompositionSubgroup_apply F P' g y)

/-- The canonical group homomorphism from the decomposition group of `P'` to the local Galois
group `P'.Completion ≃ₐ[P.Completion] P'.Completion`. -/
noncomputable def completionDecompositionHom :
    let _ := P.completionExtensionAlgebra P' hP
    P'.integers.decompositionSubgroup F →* (P'.Completion ≃ₐ[P.Completion] P'.Completion) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  refine
    { toFun := completionDecompositionAlgEquiv P P' hP
      map_one' := AlgEquiv.ext fun x ↦ ?_
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦ ?_ }
  · have h := P'.denseRange_completionEmbedding.equalizer
      (continuous_completionDecompositionAlgEquiv P P' hP 1) continuous_id
      (funext fun y ↦ by
        change completionDecompositionAlgEquiv P P' hP 1 (P'.completionEmbedding y) =
          P'.completionEmbedding y
        rw [completionDecompositionAlgEquiv_completionEmbedding]
        simp)
    exact congrFun h x
  · have h := P'.denseRange_completionEmbedding.equalizer
      (continuous_completionDecompositionAlgEquiv P P' hP (g₁ * g₂))
      ((continuous_completionDecompositionAlgEquiv P P' hP g₁).comp
        (continuous_completionDecompositionAlgEquiv P P' hP g₂))
      (funext fun y ↦ by
        change completionDecompositionAlgEquiv P P' hP (g₁ * g₂) (P'.completionEmbedding y) =
          completionDecompositionAlgEquiv P P' hP g₁
            (completionDecompositionAlgEquiv P P' hP g₂ (P'.completionEmbedding y))
        rw [completionDecompositionAlgEquiv_completionEmbedding,
          completionDecompositionAlgEquiv_completionEmbedding,
          completionDecompositionAlgEquiv_completionEmbedding]
        rfl)
    exact congrFun h x

@[simp]
theorem completionDecompositionHom_completionEmbedding
    (g : P'.integers.decompositionSubgroup F) (x : F') :
    let _ := P.completionExtensionAlgebra P' hP
    completionDecompositionHom P P' hP g (P'.completionEmbedding x) =
      P'.completionEmbedding ((g : F' ≃ₐ[F] F') x) :=
  completionDecompositionAlgEquiv_completionEmbedding P P' hP g x

/-- The decomposition homomorphism into the local Galois group is injective. -/
theorem completionDecompositionHom_injective :
    let _ := P.completionExtensionAlgebra P' hP
    Function.Injective (completionDecompositionHom P P' hP) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  rw [injective_iff_map_eq_one]
  intro g hg
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  have hx := congrArg (fun f : P'.Completion ≃ₐ[P.Completion] P'.Completion ↦
    f (P'.completionEmbedding x)) hg
  rw [completionDecompositionHom_completionEmbedding, AlgEquiv.one_apply] at hx
  exact P'.completionEmbedding.injective hx

/-- For a finite Galois extension `F' / F`, the decomposition group has order equal to the local
degree `[P'.Completion : P.Completion]`. -/
theorem card_decompositionSubgroup_eq_finrank_completion [FiniteDimensional F F']
    [IsGalois F F'] :
    let _ := P.completionExtensionAlgebra P' hP
    Nat.card (P'.integers.decompositionSubgroup F) =
      Module.finrank P.Completion P'.Completion := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have hfin : Module.finrank P.Completion P'.Completion =
      Place.ramificationIdx F P' * Place.relativeDegree k F P' := P.finrank_completion P' hP
  rw [Place.card_decompositionSubgroup F P', hfin]

/-- For a finite Galois extension `F' / F`, the decomposition homomorphism is surjective. -/
theorem completionDecompositionHom_surjective [FiniteDimensional F F'] [IsGalois F F'] :
    let _ := P.completionExtensionAlgebra P' hP
    Function.Surjective (completionDecompositionHom P P' hP) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have _ : FiniteDimensional P.Completion P'.Completion := P.finiteDimensional_completion P' hP
  have _ : Finite (P'.integers.decompositionSubgroup F) := inferInstance
  have _ : Finite (P'.Completion ≃ₐ[P.Completion] P'.Completion) := inferInstance
  have hinj : Function.Injective (completionDecompositionHom P P' hP) :=
    completionDecompositionHom_injective P P' hP
  refine ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, le_antisymm ?_ ?_⟩).surjective
  · exact Nat.card_le_card_of_injective _ hinj
  · have hcard : Nat.card (P'.integers.decompositionSubgroup F) =
        Module.finrank P.Completion P'.Completion :=
      card_decompositionSubgroup_eq_finrank_completion P P' hP
    rw [hcard]
    exact Nat.card_eq_fintype_card.trans_le AlgEquiv.card_le

/-- The isomorphism between the decomposition group of `P'` and the local Galois group
`P'.Completion ≃ₐ[P.Completion] P'.Completion`. -/
noncomputable def completionDecompositionEquiv [FiniteDimensional F F'] [IsGalois F F'] :
    let _ := P.completionExtensionAlgebra P' hP
    P'.integers.decompositionSubgroup F ≃*
      (P'.Completion ≃ₐ[P.Completion] P'.Completion) :=
  let _ := P.completionExtensionAlgebra P' hP
  MulEquiv.ofBijective (completionDecompositionHom P P' hP)
    ⟨completionDecompositionHom_injective P P' hP,
      completionDecompositionHom_surjective P P' hP⟩

/-- The completion of a finite Galois extension of function fields is Galois. -/
theorem isGalois_completion [FiniteDimensional F F'] [IsGalois F F'] :
    let _ := P.completionExtensionAlgebra P' hP
    IsGalois P.Completion P'.Completion := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have _ : FiniteDimensional P.Completion P'.Completion := P.finiteDimensional_completion P' hP
  exact IsGalois.of_card_aut_eq_finrank _ _
    ((Nat.card_congr (completionDecompositionEquiv P P' hP).toEquiv).symm.trans
      (card_decompositionSubgroup_eq_finrank_completion P P' hP))

/-- The completion of a finite abelian Galois extension is abelian. -/
theorem isMulCommutative_completion [FiniteDimensional F F'] [IsGalois F F']
    [IsMulCommutative (F' ≃ₐ[F] F')] :
    let _ := P.completionExtensionAlgebra P' hP
    IsMulCommutative (P'.Completion ≃ₐ[P.Completion] P'.Completion) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨g₁, rfl⟩ := completionDecompositionHom_surjective P P' hP a
  obtain ⟨g₂, rfl⟩ := completionDecompositionHom_surjective P P' hP b
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (IsMulCommutative.is_comm.comm g₁.val g₂.val)

end DecompositionGroup

section FrobeniusBridge

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
variable (P : Place k F) (P' : Place k F') (hP : P'.restrict k F = P)

/-- Under `residueFieldEquivValuativeCompletion`, the action of the decomposition group on
`P'.ResidueField` coincides with the local Galois action on `𝓀[P'.Completion]`. -/
theorem residueFieldEquivValuativeCompletion_residueAut
    [IsNonarchimedeanLocalField P.Completion] [IsNonarchimedeanLocalField P'.Completion]
    [FiniteDimensional F F'] (g : P'.integers.decompositionSubgroup F) (x : P'.ResidueField) :
    let _ := P.completionExtensionAlgebra P' hP
    have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
    have _ : FiniteDimensional P.Completion P'.Completion :=
      have _ := Place.finiteDimensional_residueField_restrict k F P'
      P.finiteDimensional_completion P' hP
    residueFieldEquivValuativeCompletion P' (Place.residueAut F P' g x) =
      MulSemiringAction.toAlgAut (P'.Completion ≃ₐ[P.Completion] P'.Completion)
        𝓀[P.Completion] 𝓀[P'.Completion] (completionDecompositionHom P P' hP g)
        (residueFieldEquivValuativeCompletion P' x) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have _ : FiniteDimensional P.Completion P'.Completion := P.finiteDimensional_completion P' hP
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := P'.integers) x
  rw [Place.residueAut_residue, residueFieldEquivValuativeCompletion_apply_residue,
    residueFieldEquivValuativeCompletion_apply_residue, TauCeti.residueField_toAlgAut_apply,
    AlgEquiv.residueFieldEquiv_apply, ← IsLocalRing.ResidueField.residue_smul]
  apply congrArg (IsLocalRing.residue _)
  apply Subtype.ext
  rw [AlgEquiv.coe_smul_integerRing, completionDecompositionHom_completionEmbedding]
  rfl

/-- An element `g` of the decomposition group maps to the local Frobenius automorphism
`TauCeti.frobeniusAlgEquiv` iff `Place.residueAut F P' g` acts as `x ↦ x ^ (|k| ^ deg P)`. -/
theorem completionDecompositionHom_eq_frobeniusAlgEquiv_iff [Fintype k]
    (hF : IsFunctionField k F) [FiniteDimensional F F'] [IsGalois F F']
    [IsNonarchimedeanLocalField P.Completion] [IsNonarchimedeanLocalField P'.Completion]
    (hunram : Place.ramificationIdx F P' = 1)
    (g : P'.integers.decompositionSubgroup F) :
    let _ := P.completionExtensionAlgebra P' hP
    have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
    have _ : FiniteDimensional P.Completion P'.Completion :=
      have _ := Place.finiteDimensional_residueField_restrict k F P'
      P.finiteDimensional_completion P' hP
    have _ : IsGalois P.Completion P'.Completion := isGalois_completion P P' hP
    have _ : TauCeti.IsUnramified P.Completion P'.Completion :=
      (isUnramified_completion_iff P P' hP).mpr hunram
    completionDecompositionHom P P' hP g =
      TauCeti.frobeniusAlgEquiv (K := P.Completion) (L := P'.Completion) ↔
    ∀ x : P'.ResidueField,
      Place.residueAut F P' g x = x ^ (Fintype.card k ^ P.degree) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have _ : FiniteDimensional P.Completion P'.Completion := P.finiteDimensional_completion P' hP
  have _ : IsGalois P.Completion P'.Completion := isGalois_completion P P' hP
  have _ : TauCeti.IsUnramified P.Completion P'.Completion :=
    (isUnramified_completion_iff P P' hP).mpr hunram
  have hcard : Nat.card 𝓀[P.Completion] = Fintype.card k ^ P.degree := by
    rw [natCard_residueField_completion hF P, Nat.card_eq_fintype_card]
  have hfrob_apply (x : P'.ResidueField) :
      MulSemiringAction.toAlgAut (P'.Completion ≃ₐ[P.Completion] P'.Completion)
          𝓀[P.Completion] 𝓀[P'.Completion]
          (TauCeti.frobeniusAlgEquiv (K := P.Completion) (L := P'.Completion))
          (residueFieldEquivValuativeCompletion P' x) =
        residueFieldEquivValuativeCompletion P' (x ^ (Fintype.card k ^ P.degree)) := by
    have h := congrArg
      (fun e : 𝓀[P'.Completion] ≃ₐ[𝓀[P.Completion]] 𝓀[P'.Completion] ↦
        e (residueFieldEquivValuativeCompletion P' x))
      (TauCeti.residueField_toAlgEquiv_frobeniusAlgEquiv (K := P.Completion) (L := P'.Completion))
    rw [MulSemiringAction.toAlgEquiv_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      Fintype.card_eq_nat_card, hcard] at h
    have h1 := congrArg (fun f : 𝓀[P'.Completion] ≃ₐ[𝓀[P.Completion]] 𝓀[P'.Completion] ↦
        f (residueFieldEquivValuativeCompletion P' x))
      (MulSemiringAction.toAlgAut_apply (P'.Completion ≃ₐ[P.Completion] P'.Completion)
        𝓀[P.Completion] 𝓀[P'.Completion]
        (TauCeti.frobeniusAlgEquiv (K := P.Completion) (L := P'.Completion)))
    exact h1.trans (h.trans (map_pow (residueFieldEquivValuativeCompletion P') x _).symm)
  let eqv := TauCeti.residueFieldAutEquiv (K := P.Completion) (L := P'.Completion)
  let e' := residueFieldEquivValuativeCompletion P'
  have hL (x : P'.ResidueField) :
      eqv (completionDecompositionHom P P' hP g) (e' x) = e' (Place.residueAut F P' g x) :=
    (congrArg (fun f ↦ f (e' x))
      (TauCeti.residueFieldAutEquiv_apply (K := P.Completion) (L := P'.Completion)
        (completionDecompositionHom P P' hP g))).trans
      (residueFieldEquivValuativeCompletion_residueAut P P' hP g x).symm
  have hR (x : P'.ResidueField) :
      eqv (TauCeti.frobeniusAlgEquiv (K := P.Completion) (L := P'.Completion)) (e' x) =
        e' (x ^ (Fintype.card k ^ P.degree)) :=
    (congrArg (fun f ↦ f (e' x))
      (TauCeti.residueFieldAutEquiv_apply (K := P.Completion) (L := P'.Completion)
        (TauCeti.frobeniusAlgEquiv (K := P.Completion) (L := P'.Completion)))).trans
      (hfrob_apply x)
  constructor
  · intro h x
    exact e'.injective ((hL x).symm.trans ((congrArg (fun σ ↦ eqv σ (e' x)) h).trans (hR x)))
  · intro h
    apply eqv.injective
    refine AlgEquiv.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := e'.surjective y
    exact (hL x).trans ((congrArg e' (h x)).trans (hR x).symm)

/-- In an unramified finite Galois extension at `P' ∣ P`, an element `g` of the decomposition
group of `P'` that maps to `TauCeti.frobeniusAlgEquiv` satisfies
`HasUnramifiedPlaceArtinSymbol` at `P`. -/
theorem hasUnramifiedPlaceArtinSymbol_of_frobeniusAlgEquiv [Fintype k]
    (hF : IsFunctionField k F) [FiniteDimensional F F'] [IsGalois F F']
    [IsNonarchimedeanLocalField P.Completion] [IsNonarchimedeanLocalField P'.Completion]
    (hunramP : P.IsUnramified (k' := k) (F' := F'))
    (g : P'.integers.decompositionSubgroup F)
    (hfrob :
      let _ := P.completionExtensionAlgebra P' hP
      have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
      have _ : FiniteDimensional P.Completion P'.Completion :=
        have _ := Place.finiteDimensional_residueField_restrict k F P'
        P.finiteDimensional_completion P' hP
      have _ : IsGalois P.Completion P'.Completion := isGalois_completion P P' hP
      have _ : TauCeti.IsUnramified P.Completion P'.Completion :=
        (isUnramified_completion_iff P P' hP).mpr (hunramP.ramificationIdx_eq_one hP)
      completionDecompositionHom P P' hP g =
        TauCeti.frobeniusAlgEquiv (K := P.Completion) (L := P'.Completion)) :
    HasUnramifiedPlaceArtinSymbol k F F' P (g : F' ≃ₐ[F] F') :=
  ⟨hunramP, P', hP, g.property, fun x ↦
    (completionDecompositionHom_eq_frobeniusAlgEquiv_iff P P' hP hF
      (hunramP.ramificationIdx_eq_one hP) g).mp hfrob x⟩

end FrobeniusBridge

section LocalArtinBridge

variable {k F F' : Type} [Field k] [Finite k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

/-- At an unramified place `P' ∣ P` of a finite Galois extension of `Type 0` global function
fields, the local Artin map on `P.Completionˣ` sends `x` to the `(ord x)`-th power of
`TauCeti.frobeniusAlgEquiv`. -/
theorem localArtinMap_completion_of_unramified (hF : IsFunctionField k F)
    [FiniteDimensional F F'] [IsGalois F F']
    (P : Place k F) (P' : Place k F') (hP : P'.restrict k F = P)
    (hunram : Place.ramificationIdx F P' = 1)
    (ι :
      let _ := P.completionExtensionAlgebra P' hP
      P'.Completion →ₐ[P.Completion] SeparableClosure P.Completion)
    (x : P.Completionˣ) :
    let _ := P.completionExtensionAlgebra P' hP
    have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
    have _ : IsNonarchimedeanLocalField P'.Completion :=
      isNonarchimedeanLocalField_completion (hF.finite_extension (E := F')) P'
    have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
    have _ : FiniteDimensional P.Completion P'.Completion :=
      have _ := Place.finiteDimensional_residueField_restrict k F P'
      P.finiteDimensional_completion P' hP
    have _ : IsGalois P.Completion P'.Completion := isGalois_completion P P' hP
    have _ : TauCeti.IsUnramified P.Completion P'.Completion :=
      (isUnramified_completion_iff P P' hP).mpr hunram
    TauCeti.ClassFieldTheory.localArtinMap P.Completion P'.Completion ι (Additive.ofMul x) =
      Additive.ofMul (Group.Abelianization.of
        (TauCeti.frobeniusAlgEquiv (K := P.Completion) (L := P'.Completion) ^
          P.completionPlace.ord (x : P.Completion))) := by
  let _ := P.completionExtensionAlgebra P' hP
  dsimp only
  have _ : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  have _ : IsNonarchimedeanLocalField P'.Completion :=
    isNonarchimedeanLocalField_completion (hF.finite_extension (E := F')) P'
  have _ : ValuativeExtension P.Completion P'.Completion := completionValuativeExtension P P' hP
  have _ := Place.finiteDimensional_residueField_restrict k F P'
  have _ : FiniteDimensional P.Completion P'.Completion := P.finiteDimensional_completion P' hP
  have _ : IsGalois P.Completion P'.Completion := isGalois_completion P P' hP
  have _ : TauCeti.IsUnramified P.Completion P'.Completion :=
    (isUnramified_completion_iff P P' hP).mpr hunram
  rw [TauCeti.ClassFieldTheory.localArtinMap_eq_frobenius_pow_valuation,
    toAdd_normalizedValuation_completion]

end LocalArtinBridge

end

end TauCeti.FunctionField
