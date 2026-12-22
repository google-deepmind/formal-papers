/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.AffineClassNumber
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldConductor
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldHecke
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdele
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLocal
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldRay

import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Idelic Hecke Characters: Converse Bijection, Extensions, Place Values, and Norm Twists

Building on `FunctionFieldHecke.lean` and `FunctionFieldConductor.lean`, this module develops the
remaining idelic Hecke character theory over a global function field $K / \mathbb{F}_q$:

1. **Converse and uniqueness of **:
   constructing the unique idelic Hecke character from a compatible tuple $(\chi_I, \chi_0,
   (\tilde{\chi}_w)_{w \in S_\infty})$, proving $\mathfrak{f}(\xi) \mid \mathfrak{f}$ and
   $c_w(\xi) = c_w(\tilde{\chi}_w)$.
2. **Extension from $P(\mathfrak{f})$ to $I(\mathfrak{f})$**:
   existence, bijection with class-group characters, and the exact count
   $h_K = \#\mathrm{Cl}(\mathcal{O})$.
3. **Place values**:
   `heckePlaceValue`, uniformizer independence, finite agreement, and $q^{i d_w v_w}$ at
   unramified infinite places.
4. **Norm twists and finite-order reduction**:
   `normTwistChar`, `IsNormTwist`, `isNormTwist_iff_forall_ideleDegree_eq_zero`, and
   `exists_finOrder_mul_normTwist`.

## Main declarations

* `TauCeti.FunctionField.exists_principal_mul_mem_ideal_filtration`,
  `TauCeti.FunctionField.idelicHeckeCharOfIdealData`,
  `TauCeti.FunctionField.isIdelicHeckeChar_idelicHeckeCharOfIdealData`,
  `TauCeti.FunctionField.localComponent_infinite_idelicHeckeCharOfIdealData`,
  `TauCeti.FunctionField.localConductorExp_infinite_idelicHeckeCharOfIdealData`,
  `TauCeti.FunctionField.finiteConductor_dvd_idelicHeckeCharOfIdealData`,
  `TauCeti.FunctionField.heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData`,
  `TauCeti.FunctionField.idelicHeckeChar_unique_of_idealData`,
  `TauCeti.FunctionField.existsUnique_idelicHeckeChar_of_idealData`.
* `TauCeti.FunctionField.exists_extension_coprimeFracIdeals`,
  `TauCeti.FunctionField.extensionsCoprimeFracIdealsEquivClassGroupChars`,
  `TauCeti.FunctionField.natCard_extensions_coprimeFracIdeals_eq`.
* `TauCeti.FunctionField.heckePlaceValue`,
  `TauCeti.FunctionField.heckePlaceValue_eq_of_isUnramified`,
  `TauCeti.FunctionField.heckePlaceValue_ofPrime_eq_heckeIdealCharOfIdelic`,
  `TauCeti.FunctionField.localConductorExp_eq_zero_iff_of_localCharOfData`,
  `TauCeti.FunctionField.heckePlaceValue_of_localCharOfData_unramified`.
* `TauCeti.FunctionField.normTwistChar`, `TauCeti.FunctionField.isIdelicHeckeChar_normTwistChar`,
  `TauCeti.FunctionField.IsNormTwist`,
  `TauCeti.FunctionField.isNormTwist_iff_forall_ideleDegree_eq_zero`,
  `TauCeti.FunctionField.exists_finOrder_mul_normTwist`.
-/

@[expose] public section

open TauCeti IsDedekindDomain Filter Topology
open scoped nonZeroDivisors BigOperators WithZero ValuativeRel RestrictedProduct

namespace TauCeti.FunctionField

section AffineIdelicConverse

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
variable (hK : IsFunctionField Fq K) (O : Type*) [CommRing O] [IsDedekindDomain O]
  [Algebra O K] [Algebra Fq O] [IsScalarTower Fq O K] [IsFractionRing O K]

/-! ### Converse and uniqueness of -/

/-- Weak approximation at the finite primes dividing a nonzero ideal $\mathfrak{f}$. -/
lemma exists_principal_mul_mem_ideal_filtration {f : Ideal O} (hf : f ≠ ⊥)
    (x : FunctionFieldIdeleGroup Fq K) :
    ∃ β : Kˣ, ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      let P := Place.ofPrime Fq K p
      let _ := isNonarchimedeanLocalField_completion hK P
      Units.map P.completionEmbedding.toMonoidHom β * ideleCoordUnit P x ∈
        unitFiltration P.Completion
          (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat := by
  classical
  let Sf : Finset (Place Fq K) := (finite_primes_ge O hf).toFinset.image (Place.ofPrime Fq K)
  let mf : Place Fq K → ℕ := fun P ↦
    if h : ∃ p : HeightOneSpectrum O, Place.ofPrime Fq K p = P then
      (FractionalIdeal.count K h.choose (f : FractionalIdeal O⁰ K)).toNat
    else 1
  have hmf : ∀ P ∈ Sf, 1 ≤ mf P := fun P hP ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
    have hex : ∃ q : HeightOneSpectrum O, Place.ofPrime Fq K q = Place.ofPrime Fq K p := ⟨p, rfl⟩
    dsimp only [mf]; rw [dite_eq_left hex, Place.ofPrime_injective Fq K hex.choose_spec]
    have hf0 : f ≠ 0 := by rwa [Ideal.zero_eq_bot]
    rw [FractionalIdeal.count_coeIdeal K p hf0, Int.toNat_natCast]
    exact (p.le_count_associates_iff_le_pow hf 1).mpr
      (by simpa using (Set.Finite.mem_toFinset _).mp hp)
  obtain ⟨β, hβ⟩ := exists_principal_mul_mem_unitFiltration hK Sf mf hmf x
  refine ⟨β, fun p hfp ↦ ?_⟩
  let P := Place.ofPrime Fq K p
  have hPS : P ∈ Sf := Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hfp)
  have hex : ∃ q : HeightOneSpectrum O, Place.ofPrime Fq K q = P := ⟨p, rfl⟩
  have hmf_eq : mf P = (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat := by
    dsimp only [mf]; rw [dite_eq_left hex, Place.ofPrime_injective Fq K hex.choose_spec]
  simpa [hmf_eq] using hβ P hPS

section ConverseData

variable [Algebra.FiniteType Fq O]

private noncomputable def idealDataRaw {f : Ideal O} (χ_I : coprimeFracIdeals O K f →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle) :
    FunctionFieldIdeleGroup Fq K →* Circle where
  toFun y := χ_I (ideleToCoprimeFracIdeal O f y) *
    ∏ w : infinitePlacesFinset Fq K O hK, (χ_inf w.val w.property (ideleCoordUnit w.val y))⁻¹
  map_one' := by rw [map_one, map_one, one_mul]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  map_mul' y₁ y₂ := by
    rw [map_mul, map_mul]
    have hpinf : (∏ w : infinitePlacesFinset Fq K O hK,
        (χ_inf w.val w.property (ideleCoordUnit w.val (y₁ * y₂)))⁻¹) =
        (∏ w : infinitePlacesFinset Fq K O hK, (χ_inf w.val w.property
            (ideleCoordUnit w.val y₁))⁻¹) *
        (∏ w : infinitePlacesFinset Fq K O hK, (χ_inf w.val w.property
            (ideleCoordUnit w.val y₂))⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w _ ↦ by rw [map_mul, map_mul, mul_inv]
    rw [hpinf]; ac_rfl

private lemma idealData_well {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val))
    (x : FunctionFieldIdeleGroup Fq K) (β₁ β₂ : Kˣ)
    (h₁ : ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      let P := Place.ofPrime Fq K p
      let _ := isNonarchimedeanLocalField_completion hK P
      Units.map P.completionEmbedding.toMonoidHom β₁ * ideleCoordUnit P x ∈
        unitFiltration P.Completion (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat)
    (h₂ : ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      let P := Place.ofPrime Fq K p
      let _ := isNonarchimedeanLocalField_completion hK P
      Units.map P.completionEmbedding.toMonoidHom β₂ * ideleCoordUnit P x ∈
        unitFiltration P.Completion (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat) :
    idealDataRaw hK O χ_I χ_inf (functionFieldPrincipalIdeleHom hK β₁ * x) =
      idealDataRaw hK O χ_I χ_inf (functionFieldPrincipalIdeleHom hK β₂ * x) := by
  let δ : Kˣ := β₂ * β₁⁻¹
  have hδ : ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      let P := Place.ofPrime Fq K p
      let _ := isNonarchimedeanLocalField_completion hK P
      Units.map P.completionEmbedding.toMonoidHom δ ∈ unitFiltration P.Completion
        (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat := fun p hfp ↦ by
    let P := Place.ofPrime Fq K p
    let _ := isNonarchimedeanLocalField_completion hK P
    have heq : Units.map P.completionEmbedding.toMonoidHom δ =
        (Units.map P.completionEmbedding.toMonoidHom β₂ * ideleCoordUnit P x) *
          (Units.map P.completionEmbedding.toMonoidHom β₁ * ideleCoordUnit P x)⁻¹ := by
      simp [δ, mul_assoc]
    change Units.map P.completionEmbedding.toMonoidHom δ ∈ _
    rw [heq]; exact (unitFiltration P.Completion _).mul_mem (h₂ p hfp)
      ((unitFiltration P.Completion _).inv_mem (h₁ p hfp))
  have hδ_cop : δ ∈ coprimeUnits O K f := fun p hfp ↦ by
    let P := Place.ofPrime Fq K p
    let _ := isNonarchimedeanLocalField_completion hK P
    have h0 := (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp
      (unitFiltration_antitone (Nat.zero_le _) (hδ p hfp))
    rw [← Place.valuation_ofPrime Fq K p, P.valuation_eq_exp_neg_ord δ.ne_zero,
      show P.ord (δ : K) = 0 by rw [← P.ord_completionEmbedding]; exact h0, neg_zero,
      WithZero.exp_zero]
  have hδ_congr : mulCongrMod O K f (δ : K) (algebraMap O K 1) := fun p hfp ↦ by
    let P := Place.ofPrime Fq K p
    let _ := isNonarchimedeanLocalField_completion hK P
    have hf0 : f ≠ 0 := by rwa [Ideal.zero_eq_bot]
    have hpos : 1 ≤ (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat := by
      rw [FractionalIdeal.count_coeIdeal K p hf0, Int.toNat_natCast]
      exact (p.le_count_associates_iff_le_pow hf 1).mpr (by simpa using hfp)
    have hsub := (mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero P
      (by omega)).mp (hδ p hfp)
    rw [map_one]
    have hmem : (δ : K) - 1 ∈
        P.filtration ((FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat : ℤ) := by
      rw [← P.completionEmbedding_mem_filtration_iff, map_sub, map_one]; exact hsub
    rw [P.mem_filtration_iff, Place.valuation_ofPrime Fq K p,
      Int.toNat_of_nonneg (FractionalIdeal.count_coeIdeal_nonneg K p f)] at hmem
    exact hmem
  have hu1 : IsUnit (Ideal.Quotient.mk f (1 : O)) := by simp
  have hχ₀_one : extendDirichletChar O K hf χ₀ ⟨δ, hδ_cop⟩ = 1 := by
    rw [extendDirichletChar_eq_of_mulCongrMod O K hf χ₀ ⟨δ, hδ_cop⟩ hu1 hδ_congr,
      show hu1.unit = (1 : (O ⧸ f)ˣ) from Units.ext (by simp), map_one]
  have hcompat_δ := hcompat ⟨δ, hδ_cop⟩
  rw [hχ₀_one, one_mul] at hcompat_δ
  have hraw_δ : idealDataRaw hK O χ_I χ_inf (functionFieldPrincipalIdeleHom hK δ) = 1 := by
    change χ_I (ideleToCoprimeFracIdeal O f (functionFieldPrincipalIdeleHom hK δ)) *
      ∏ w : infinitePlacesFinset Fq K O hK,
        (χ_inf w.val w.property (ideleCoordUnit w.val (functionFieldPrincipalIdeleHom hK δ)))⁻¹ = 1
    rw [ideleToCoprimeFracIdeal_principal_of_coprime hK O hδ_cop, hcompat_δ,
      Finset.prod_inv_distrib]
    have hpinf : (∏ w : infinitePlacesFinset Fq K O hK,
        χ_inf w.val w.property (ideleCoordUnit w.val (functionFieldPrincipalIdeleHom hK δ))) =
        ∏ w : infinitePlacesFinset Fq K O hK,
          χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom δ) :=
      Finset.prod_congr rfl fun _ _ ↦ by rw [ideleCoordUnit_principal]
    rw [hpinf, mul_inv_cancel]
  have heq : functionFieldPrincipalIdeleHom hK β₂ * x =
      functionFieldPrincipalIdeleHom hK δ * (functionFieldPrincipalIdeleHom hK β₁ * x) := by
    rw [← mul_assoc, ← map_mul]; simp [δ]
  symm; rw [heq, map_mul, hraw_δ, one_mul]

/-- **Converse construction of **: given $\mathfrak{f} \neq \bot$,
$\chi_I: I(\mathfrak{f}) \to^* \mathbb{T}$, $\chi_0: (\mathcal{O}/\mathfrak{f})^\times \to^*
\mathbb{T}$, and local characters $\tilde{\chi}_w: K_w^\times \to^* \mathbb{T}$ ($w \in S_\infty$)
satisfying $\chi_I((\alpha)) = \chi_0(\alpha) \prod_{w \in S_\infty} \tilde{\chi}_w(\alpha)$ on
$K(\mathfrak{f})$, construct the associated idelic character $\mathbb{A}_K^\times \to^*
\mathbb{T}$. -/
noncomputable def idelicHeckeCharOfIdealData {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val)) :
    FunctionFieldIdeleGroup Fq K →* Circle where
  toFun x :=
    let y := functionFieldPrincipalIdeleHom hK
      (exists_principal_mul_mem_ideal_filtration hK O hf x).choose * x
    χ_I (ideleToCoprimeFracIdeal O f y) *
      ∏ w : infinitePlacesFinset Fq K O hK, (χ_inf w.val w.property (ideleCoordUnit w.val y))⁻¹
  map_one' := by
    change idealDataRaw hK O χ_I χ_inf _ = 1
    rw [idealData_well hK O hf χ_I χ₀ χ_inf hcompat 1 _ 1
      (exists_principal_mul_mem_ideal_filtration hK O hf 1).choose_spec
      (fun p _ ↦ by let _ := isNonarchimedeanLocalField_completion hK (Place.ofPrime Fq K p); simp)]
    simp
  map_mul' x₁ x₂ := by
    set β₁ := (exists_principal_mul_mem_ideal_filtration hK O hf x₁).choose
    set β₂ := (exists_principal_mul_mem_ideal_filtration hK O hf x₂).choose
    change idealDataRaw hK O χ_I χ_inf _ =
      idealDataRaw hK O χ_I χ_inf _ * idealDataRaw hK O χ_I χ_inf _
    rw [idealData_well hK O hf χ_I χ₀ χ_inf hcompat (x₁ * x₂) _ (β₁ * β₂)
      (exists_principal_mul_mem_ideal_filtration hK O hf (x₁ * x₂)).choose_spec (fun p hfp ↦ by
        let P := Place.ofPrime Fq K p
        let _ := isNonarchimedeanLocalField_completion hK P
        change Units.map P.completionEmbedding.toMonoidHom (β₁ * β₂) * _ ∈ _
        rw [show Units.map P.completionEmbedding.toMonoidHom (β₁ * β₂) *
            ideleCoordUnit P (x₁ * x₂) =
            (Units.map P.completionEmbedding.toMonoidHom β₁ * ideleCoordUnit P x₁) *
            (Units.map P.completionEmbedding.toMonoidHom β₂ * ideleCoordUnit P x₂) by
          rw [map_mul, map_mul]; ac_rfl]
        exact (unitFiltration P.Completion _).mul_mem
          ((exists_principal_mul_mem_ideal_filtration hK O hf x₁).choose_spec p hfp)
          ((exists_principal_mul_mem_ideal_filtration hK O hf x₂).choose_spec p hfp)),
      show functionFieldPrincipalIdeleHom hK (β₁ * β₂) * (x₁ * x₂) =
        (functionFieldPrincipalIdeleHom hK β₁ * x₁) *
          (functionFieldPrincipalIdeleHom hK β₂ * x₂) by rw [map_mul]; ac_rfl, map_mul]

/-- Evaluation formula for `idelicHeckeCharOfIdealData` with any valid $\beta \in K^\times$. -/
lemma idelicHeckeCharOfIdealData_apply_with {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val))
    (x : FunctionFieldIdeleGroup Fq K) (β : Kˣ)
    (hβ : ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      let P := Place.ofPrime Fq K p
      let _ := isNonarchimedeanLocalField_completion hK P
      Units.map P.completionEmbedding.toMonoidHom β * ideleCoordUnit P x ∈
        unitFiltration P.Completion (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat) :
    idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat x =
      χ_I (ideleToCoprimeFracIdeal O f (functionFieldPrincipalIdeleHom hK β * x)) *
        ∏ w : infinitePlacesFinset Fq K O hK,
          (χ_inf w.val w.property (ideleCoordUnit w.val
              (functionFieldPrincipalIdeleHom hK β * x)))⁻¹ :=
  idealData_well hK O hf χ_I χ₀ χ_inf hcompat x _ β
    (exists_principal_mul_mem_ideal_filtration hK O hf x).choose_spec hβ

/-- `idelicHeckeCharOfIdealData` is an idelic Hecke character. -/
theorem isIdelicHeckeChar_idelicHeckeCharOfIdealData {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hχ_inf_cont : ∀ w hw, Continuous (χ_inf w hw))
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val)) :
    IsIdelicHeckeChar hK (idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat) := by
  classical
  refine ⟨?_, fun α ↦ ?_⟩
  · have hinf_m : ∀ w : infinitePlacesFinset Fq K O hK,
        ∃ m : ℕ, 1 ≤ m ∧ let _ := isNonarchimedeanLocalField_completion hK w.val
          unitFiltration w.val.Completion m ≤ (χ_inf w.val w.property).ker := fun w ↦ by
      let _ := isNonarchimedeanLocalField_completion hK w.val
      exact exists_unitFiltration_le_ker_of_continuous (hχ_inf_cont w.val w.property)
    choose m_inf _ hm_inf_ker using hinf_m
    let S : Finset (Place Fq K) :=
      (finite_primes_ge O hf).toFinset.image (Place.ofPrime Fq K) ∪ infinitePlacesFinset Fq K O hK
    let m : Place Fq K → ℕ := fun P ↦
      if hinf : P ∈ infinitePlacesFinset Fq K O hK then m_inf ⟨P, hinf⟩
      else if h : ∃ p : HeightOneSpectrum O, Place.ofPrime Fq K p = P then
        (FractionalIdeal.count K h.choose (f : FractionalIdeal O⁰ K)).toNat
      else 0
    have hU_nhds : {y : FunctionFieldIdeleGroup Fq K |
        (∀ P ∈ S, let _ := isNonarchimedeanLocalField_completion hK P
          ideleCoordUnit P y ∈ unitFiltration P.Completion (m P)) ∧
        (∀ P, y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers)} ∈
        𝓝 (1 : FunctionFieldIdeleGroup Fq K) :=
      (isOpen_ideleCongruenceSubgroup hK S m).mem_nhds
        ⟨fun P _ ↦ by let _ := isNonarchimedeanLocalField_completion hK P; simp,
         fun _ ↦ ⟨one_mem _, one_mem _⟩⟩
    refine continuous_of_continuousAt_one _ <| (continuousAt_const (y := (1 : Circle))).congr ?_
    filter_upwards [hU_nhds] with y hy
    symm
    rw [idelicHeckeCharOfIdealData_apply_with hK O hf χ_I χ₀ χ_inf hcompat y 1 (fun p hfp ↦ by
      let P := Place.ofPrime Fq K p
      let _ := isNonarchimedeanLocalField_completion hK P
      have hPS : P ∈ S := Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hfp))
      have hnotinf : P ∉ infinitePlacesFinset Fq K O hK := fun hinf ↦
        ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
          (mem_infinitePlacesFinset_iff Fq K O hK).mp hinf)) ⟨p, rfl⟩
      have hex : ∃ q : HeightOneSpectrum O, Place.ofPrime Fq K q = P := ⟨p, rfl⟩
      have hm_eq : m P = (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat := by
        dsimp only [m]
        rw [dite_eq_right hnotinf, dite_eq_left hex, Place.ofPrime_injective Fq K hex.choose_spec]
      simpa [hm_eq] using hy.1 P hPS), map_one, one_mul]
    have hideal_one : ideleToCoprimeFracIdeal O f y = 1 := by
      apply Subtype.ext; apply Units.ext
      change ((ideleToCoprimeFracIdeal O f y : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) = 1
      rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K)
        (ideleToCoprimeFracIdeal O f y).val.ne_zero]
      refine finprod_eq_one_of_forall_eq_one fun p ↦ ?_
      by_cases hfp : f ≤ p.asIdeal
      · rw [count_ideleToCoprimeFracIdeal_of_le O f y hfp, zpow_zero]
      · rw [count_ideleToCoprimeFracIdeal_of_not_le O f y hfp,
          ord_eq_zero_of_idele_mem_integers (hy.2 _).1 (hy.2 _).2, zpow_zero]
    rw [hideal_one, map_one, one_mul]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    let _ := isNonarchimedeanLocalField_completion hK w.val
    have hmw : m w.val = m_inf w := by dsimp only [m]; rw [dite_eq_left w.property]
    have hw_ker : χ_inf w.val w.property (ideleCoordUnit w.val y) = 1 :=
      hm_inf_ker w (by simpa [hmw] using hy.1 w.val (Finset.mem_union_right _ w.property))
    rw [hw_ker, inv_one]
  · rw [idelicHeckeCharOfIdealData_apply_with hK O hf χ_I χ₀ χ_inf hcompat
      (functionFieldPrincipalIdeleHom hK α) α⁻¹ (fun p _ ↦ by
        let P := Place.ofPrime Fq K p
        let _ := isNonarchimedeanLocalField_completion hK P
        dsimp only
        rw [ideleCoordUnit_principal, ← map_mul, inv_mul_cancel, map_one]; exact one_mem _)]
    rw [← map_mul, inv_mul_cancel, map_one, map_one, map_one, one_mul]
    exact Finset.prod_eq_one fun _ _ ↦ by simp

/-- Local component at $w \in S_\infty$ of `idelicHeckeCharOfIdealData`. -/
theorem localComponent_infinite_idelicHeckeCharOfIdealData {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val))
    {w : Place Fq K} (hw : w ∈ infinitePlacesFinset Fq K O hK) :
    localComponent (idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat) w =
      (χ_inf w hw)⁻¹ := by
  ext u
  have hne : ∀ p : HeightOneSpectrum O, Place.ofPrime Fq K p ≠ w := fun p h ↦
    ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
      (mem_infinitePlacesFinset_iff Fq K O hK).mp hw)) ⟨p, h⟩
  rw [localComponent_apply, idelicHeckeCharOfIdealData_apply_with hK O hf χ_I χ₀ χ_inf hcompat
    (ofPlaceCompletionUnits w u) 1 (fun p _ ↦ by
      let P := Place.ofPrime Fq K p
      let _ := isNonarchimedeanLocalField_completion hK P
      dsimp only
      rw [map_one, one_mul, ideleCoordUnit_ofPlaceCompletionUnits_of_ne (hne p)]; exact one_mem _),
    map_one, one_mul,
    ideleToCoprimeFracIdeal_ofPlaceCompletionUnits_eq_one O f u (fun p _ h ↦ absurd h (hne p)),
    map_one, one_mul, Finset.prod_eq_single (⟨w, hw⟩ : infinitePlacesFinset Fq K O hK)]
  · rw [ideleCoordUnit_ofPlaceCompletionUnits_same]; rfl
  · intro w' _ hne'
    rw [ideleCoordUnit_ofPlaceCompletionUnits_of_ne (fun h ↦ hne' (Subtype.ext h)), map_one,
      inv_one]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact infinite conductor exponent $c_w(\xi) = c_w(\tilde{\chi}_w)$ for
`idelicHeckeCharOfIdealData`. -/
theorem localConductorExp_infinite_idelicHeckeCharOfIdealData {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val))
    {w : Place Fq K} (hw : w ∈ infinitePlacesFinset Fq K O hK) :
    localConductorExp hK (idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat) w =
      localCharConductorExp hK w (χ_inf w hw) := by
  rw [localConductorExp_def,
    localComponent_infinite_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat hw,
    localCharConductorExp_inv]

/-- Finite conductor divisibility $\mathfrak{f}(\xi) \mid \mathfrak{f}$ for
`idelicHeckeCharOfIdealData`. -/
theorem finiteConductor_dvd_idelicHeckeCharOfIdealData {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hχ_inf_cont : ∀ w hw, Continuous (χ_inf w hw))
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val)) :
    finiteConductor hK O (idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat) ∣ f := by
  set ξ := idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hχ_inf_cont hcompat
  rw [Ideal.dvd_iff_le]
  have hf0 : f ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hc0 : finiteConductor hK O ξ ≠ 0 := by
    rw [Ideal.zero_eq_bot]; exact finiteConductor_ne_bot hK O hξ.continuous
  have hle_exp : ∀ p : HeightOneSpectrum O,
      localConductorExp hK ξ (Place.ofPrime Fq K p) ≤
        (Associates.mk p.asIdeal).count (Associates.mk f).factors := fun p ↦ by
    let P := Place.ofPrime Fq K p
    let _ := isNonarchimedeanLocalField_completion hK P
    rw [localConductorExp_le_iff hK hξ.continuous P]
    dsimp only; rw [le_iff_mem_imp_mem]; intro u hu
    rw [MonoidHom.mem_ker, localComponent_apply,
      idelicHeckeCharOfIdealData_apply_with hK O hf χ_I χ₀ χ_inf hcompat
        (ofPlaceCompletionUnits P u) 1 (fun q _ ↦ by
          let Q := Place.ofPrime Fq K q
          let _ := isNonarchimedeanLocalField_completion hK Q
          dsimp only; rw [map_one, one_mul]
          by_cases hqp : q = p
          · subst hqp
            rw [ideleCoordUnit_ofPlaceCompletionUnits_same, FractionalIdeal.count_coeIdeal K q hf0,
              Int.toNat_natCast]; exact hu
          · rw [ideleCoordUnit_ofPlaceCompletionUnits_of_ne
              (fun h ↦ hqp (Place.ofPrime_injective Fq K h))]; exact one_mem _),
      map_one, one_mul,
      ideleToCoprimeFracIdeal_ofPlaceCompletionUnits_eq_one O f u (fun _ _ _ ↦
        (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp
          (unitFiltration_antitone (Nat.zero_le _) hu)), map_one, one_mul]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hne : w.val ≠ P := fun h ↦ ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
      (mem_infinitePlacesFinset_iff Fq K O hK).mp w.property)) ⟨p, h.symm⟩
    rw [ideleCoordUnit_ofPlaceCompletionUnits_of_ne hne, map_one, inv_one]
  rw [← Ideal.finprod_heightOneSpectrum_factorization hf0,
    ← Ideal.finprod_heightOneSpectrum_factorization hc0]
  let d : HeightOneSpectrum O → ℕ := fun p ↦
    (Associates.mk p.asIdeal).count (Associates.mk f).factors -
      localConductorExp hK ξ (Place.ofPrime Fq K p)
  have hprod : (∏ᶠ p : HeightOneSpectrum O, p.maxPowDividing f) =
      (∏ᶠ p : HeightOneSpectrum O, p.maxPowDividing (finiteConductor hK O ξ)) *
        (∏ᶠ p : HeightOneSpectrum O, p.asIdeal ^ d p) := by
    rw [← finprod_mul_distrib (Ideal.hasFiniteMulSupport (finiteConductor hK O ξ))
      (Ideal.hasFiniteMulSupport_asIdeal_pow_of_le_count hf0 d fun _ ↦ Nat.sub_le _ _)]
    refine finprod_congr fun p ↦ ?_
    have hcnt : (Associates.mk p.asIdeal).count (Associates.mk (finiteConductor hK O ξ)).factors =
        localConductorExp hK ξ (Place.ofPrime Fq K p) := by
      rw [finiteConductor_def]
      exact Ideal.count_finprod_asIdeal_pow (finite_mulSupport_finiteConductor hK O hξ.continuous) p
    simp only [HeightOneSpectrum.maxPowDividing, ← Ideal.count_associates_factors_eq_multiplicity,
      hcnt]
    rw [← pow_add, Nat.add_sub_cancel' (hle_exp p)]
  exact le_trans (le_of_eq hprod) Ideal.mul_le_left

/-- Agreement of `heckeIdealCharOfIdelic` with $\chi_I$ on $I(\mathfrak{f})$. -/
theorem heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hχ_inf_cont : ∀ w hw, Continuous (χ_inf w hw))
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val))
    (I : coprimeFracIdeals O K f) :
    let ξ := idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat
    have hle : f ≤ finiteConductor hK O ξ :=
      Ideal.dvd_iff_le.mp
        (finiteConductor_dvd_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hχ_inf_cont hcompat)
    heckeIdealCharOfIdelic hK O ξ ⟨I.val, fun p hp ↦ I.property p (hle.trans hp)⟩ = χ_I I := by
  classical
  intro ξ hle
  have hI_fin : {p : HeightOneSpectrum O |
      FractionalIdeal.count K p (I.val : FractionalIdeal O⁰ K) ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I.val : FractionalIdeal O⁰ K))
  let S := hI_fin.toFinset
  have hndiv : ∀ p ∈ S, ¬ (f ≤ p.asIdeal) := fun p hp hfp ↦
    (Set.Finite.mem_toFinset hI_fin).mp hp (I.property p hfp)
  let primeEl (p : S) : coprimeFracIdeals O K f :=
    ⟨Units.mk0 (p.val.asIdeal : FractionalIdeal O⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr p.val.ne_bot),
      fun q hq ↦ by
        rw [Units.val_mk0, FractionalIdeal.count_maximal_coprime K q
          (by rintro rfl; exact hndiv p.val p.property hq)]⟩
  have hI_eq : I = ∏ p ∈ S.attach,
      (primeEl p) ^ (FractionalIdeal.count K p.val (I.val : FractionalIdeal O⁰ K)) := by
    apply Subtype.ext; apply Units.ext
    rw [show ((∏ p ∈ S.attach, (primeEl p) ^ FractionalIdeal.count K p.val
          (I.val : FractionalIdeal O⁰ K) : coprimeFracIdeals O K f) : (FractionalIdeal O⁰ K)ˣ) =
        ∏ p ∈ S.attach, (primeEl p).val ^ FractionalIdeal.count K p.val
          (I.val : FractionalIdeal O⁰ K) from map_prod (coprimeFracIdeals O K f).subtype _ _,
      show ((∏ p ∈ S.attach, (primeEl p).val ^ FractionalIdeal.count K p.val
          (I.val : FractionalIdeal O⁰ K) : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) =
        ∏ p ∈ S.attach, (((primeEl p).val ^ FractionalIdeal.count K p.val
          (I.val : FractionalIdeal O⁰ K) : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) from
        map_prod (Units.coeHom (FractionalIdeal O⁰ K)) _ _]
    conv_lhs =>
      rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) I.val.ne_zero]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · rw [← Finset.prod_attach S]
      exact Finset.prod_congr rfl fun p _ ↦ by
        rw [Units.val_zpow_eq_zpow_val]; rfl
    · intro p hp; rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact fun h0 ↦ hp (by dsimp only; rw [h0, zpow_zero])
  rw [heckeIdealCharOfIdelic_apply, finprod_eq_prod_of_mulSupport_subset _ (s := S)]
  · conv_rhs => rw [hI_eq]
    rw [map_prod, ← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [map_zpow]; dsimp only; congr 1
    let P := Place.ofPrime Fq K p.val
    let _ := isNonarchimedeanLocalField_completion hK P
    let hϖ := exists_isUniformizer P.Completion
    have hϖ_ord : P.completionPlace.ord (hϖ.choose : P.Completion) = 1 := by
      have hu := (isUniformizer_def hϖ.choose).mp hϖ.choose_spec
      rw [← toAdd_normalizedValuation_completion P hϖ.choose, hu, toAdd_ofAdd]
    rw [localComponent_apply,
      idelicHeckeCharOfIdealData_apply_with hK O hf χ_I χ₀ χ_inf hcompat
        (ofPlaceCompletionUnits P hϖ.choose) 1 (fun q hfq ↦ by
          let Q := Place.ofPrime Fq K q
          let _ := isNonarchimedeanLocalField_completion hK Q
          have hne : Q ≠ P := fun h ↦ hndiv p.val p.property (Place.ofPrime_injective Fq K h ▸ hfq)
          dsimp only; rw [map_one, one_mul, ideleCoordUnit_ofPlaceCompletionUnits_of_ne hne]
          exact one_mem _), map_one, one_mul]
    have hinf1 : (∏ w : infinitePlacesFinset Fq K O hK,
        (χ_inf w.val w.property (ideleCoordUnit w.val
            (ofPlaceCompletionUnits P hϖ.choose)))⁻¹) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by
        have hne : w.val ≠ P := fun h ↦ ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
          (mem_infinitePlacesFinset_iff Fq K O hK).mp w.property)) ⟨p.val, h.symm⟩
        rw [ideleCoordUnit_ofPlaceCompletionUnits_of_ne hne, map_one, inv_one]
    have hideal : ideleToCoprimeFracIdeal O f (ofPlaceCompletionUnits P hϖ.choose) = primeEl p := by
      apply Subtype.ext; apply Units.ext
      rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K)
          (ideleToCoprimeFracIdeal O f (ofPlaceCompletionUnits P hϖ.choose)).val.ne_zero,
        ← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) (primeEl p).val.ne_zero]
      refine finprod_congr fun q ↦ ?_
      by_cases hqp : q = p.val
      · rw [hqp, count_ideleToCoprimeFracIdeal_of_not_le O f _ (hndiv p.val p.property),
          ofPlaceCompletionUnits_val_same, hϖ_ord]
        simp [primeEl, FractionalIdeal.count_self]
      · by_cases hfq : f ≤ q.asIdeal
        · rw [count_ideleToCoprimeFracIdeal_of_le O f _ hfq]
          simp [primeEl, FractionalIdeal.count_maximal_coprime K q (Ne.symm hqp)]
        · rw [count_ideleToCoprimeFracIdeal_of_not_le O f _ hfq,
            ofPlaceCompletionUnits_val_of_ne (fun h ↦ hqp (Place.ofPrime_injective Fq K h)),
            (Place.ofPrime Fq K q).completionPlace.ord_one]
          simp [primeEl, FractionalIdeal.count_maximal_coprime K q (Ne.symm hqp)]
    rw [hinf1, mul_one, hideal]
  · intro p hp; rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact fun h0 ↦ hp (by dsimp only; rw [h0, zpow_zero])

/-- Uniqueness in: an idelic Hecke character is uniquely determined by its
finite conductor bound, ideal character on $I(\mathfrak{f})$, and infinite components. -/
theorem idelicHeckeChar_unique_of_idealData {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    {ξ₁ ξ₂ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ₁ : IsIdelicHeckeChar hK ξ₁) (hξ₂ : IsIdelicHeckeChar hK ξ₂)
    (hdvd₁ : finiteConductor hK O ξ₁ ∣ f) (hdvd₂ : finiteConductor hK O ξ₂ ∣ f)
    (hI₁ : ∀ I : coprimeFracIdeals O K f,
      heckeIdealCharOfIdelic hK O ξ₁
        ⟨I.val, fun p hp ↦ I.property p ((Ideal.dvd_iff_le.mp hdvd₁).trans hp)⟩ = χ_I I)
    (hI₂ : ∀ I : coprimeFracIdeals O K f,
      heckeIdealCharOfIdelic hK O ξ₂
        ⟨I.val, fun p hp ↦ I.property p ((Ideal.dvd_iff_le.mp hdvd₂).trans hp)⟩ = χ_I I)
    (hinf₁ : ∀ w (hw : w ∈ infinitePlacesFinset Fq K O hK), localComponent ξ₁ w = (χ_inf w hw)⁻¹)
    (hinf₂ : ∀ w (hw : w ∈ infinitePlacesFinset Fq K O hK), localComponent ξ₂ w = (χ_inf w hw)⁻¹) :
    ξ₁ = ξ₂ := by
  have heval : ∀ (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (hξ : IsIdelicHeckeChar hK ξ)
      (hdvd : finiteConductor hK O ξ ∣ f)
      (hI : ∀ I : coprimeFracIdeals O K f,
        heckeIdealCharOfIdelic hK O ξ
          ⟨I.val, fun p hp ↦ I.property p ((Ideal.dvd_iff_le.mp hdvd).trans hp)⟩ = χ_I I)
      (hinf : ∀ w (hw : w ∈ infinitePlacesFinset Fq K O hK), localComponent ξ w = (χ_inf w hw)⁻¹)
      (x : FunctionFieldIdeleGroup Fq K),
      let β := (exists_principal_mul_mem_ideal_filtration hK O hf x).choose
      let y := functionFieldPrincipalIdeleHom hK β * x
      ξ x = χ_I (ideleToCoprimeFracIdeal O f y) *
        ∏ w : infinitePlacesFinset Fq K O hK, (χ_inf w.val w.property
            (ideleCoordUnit w.val y))⁻¹ := by
    intro ξ hξ hdvd hI hinf x β y
    have hβ := (exists_principal_mul_mem_ideal_filtration hK O hf x).choose_spec
    have hle : f ≤ finiteConductor hK O ξ := Ideal.dvd_iff_le.mp hdvd
    rw [show ξ x = ξ y by dsimp only [y]; rw [map_mul, hξ.map_principal, one_mul],
      idelic_eval_split_finite_infinite hK O hξ.continuous hf hle y, hI]
    have hmid : (∏ p ∈ (finite_primes_ge O hf).toFinset,
        localComponent ξ (Place.ofPrime Fq K p) (ideleCoordUnit (Place.ofPrime Fq K p) y)) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hfp : f ≤ p.asIdeal := (Set.Finite.mem_toFinset _).mp hp
        let P := Place.ofPrime Fq K p
        let _ := isNonarchimedeanLocalField_completion hK P
        have hcnt_le : localConductorExp hK ξ P ≤
            (FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)).toNat := by
          have h1 := FractionalIdeal.count_mono (K := K) (v := p)
            (FractionalIdeal.coeIdeal_ne_zero.mpr hf)
            (FractionalIdeal.coeIdeal_le_coeIdeal (K := K).mpr hle)
          rw [count_finiteConductor_eq_localConductorExp hK O hξ.continuous p] at h1
          have hnn := FractionalIdeal.count_coeIdeal_nonneg K p f
          exact Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg hnn]; exact h1)
        exact unitFiltration_localConductorExp_le_ker hK hξ.continuous P
          (unitFiltration_antitone hcnt_le
            (by simpa [y, map_mul, ideleCoordUnit_principal] using hβ p hfp))
    rw [hmid, mul_one, ← Finset.prod_attach (infinitePlacesFinset Fq K O hK)]
    congr 1; exact Finset.prod_congr rfl fun w _ ↦ by rw [hinf w.val w.property]; rfl
  ext x; rw [heval ξ₁ hξ₁ hdvd₁ hI₁ hinf₁ x, heval ξ₂ hξ₂ hdvd₂ hI₂ hinf₂ x]

/-- **Complete converse and uniqueness of **. -/
theorem existsUnique_idelicHeckeChar_of_idealData {f : Ideal O} (hf : f ≠ ⊥)
    (χ_I : coprimeFracIdeals O K f →* Circle) (χ₀ : (O ⧸ f)ˣ →* Circle)
    (χ_inf : ∀ w ∈ infinitePlacesFinset Fq K O hK, w.Completionˣ →* Circle)
    (hχ_inf_cont : ∀ w hw, Continuous (χ_inf w hw))
    (hcompat : ∀ α : coprimeUnits O K f,
      χ_I ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
        extendDirichletChar O K hf χ₀ α *
          ∏ w : infinitePlacesFinset Fq K O hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val)) :
    ∃! ξ : FunctionFieldIdeleGroup Fq K →* Circle,
      IsIdelicHeckeChar hK ξ ∧
      (∃ hdvd : finiteConductor hK O ξ ∣ f,
        ∀ I : coprimeFracIdeals O K f,
          heckeIdealCharOfIdelic hK O ξ
            ⟨I.val, fun p hp ↦ I.property p ((Ideal.dvd_iff_le.mp hdvd).trans hp)⟩ = χ_I I) ∧
      (∀ w (hw : w ∈ infinitePlacesFinset Fq K O hK), localComponent ξ w = (χ_inf w hw)⁻¹) :=
  ⟨idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat,
    ⟨isIdelicHeckeChar_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hχ_inf_cont hcompat,
     ⟨finiteConductor_dvd_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hχ_inf_cont hcompat,
      heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hχ_inf_cont hcompat⟩,
     fun _ hw ↦ localComponent_infinite_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hcompat hw⟩,
    fun _ ⟨hξ, ⟨hdvd, hI⟩, hinf⟩ ↦
      idelicHeckeChar_unique_of_idealData hK O hf χ_I χ_inf hξ
        (isIdelicHeckeChar_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hχ_inf_cont hcompat)
        hdvd
        (finiteConductor_dvd_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hχ_inf_cont hcompat)
        hI
        (heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf hχ_inf_cont hcompat)
        hinf
        (fun _ hw ↦ localComponent_infinite_idelicHeckeCharOfIdealData hK O hf χ_I χ₀ χ_inf
          hcompat hw)⟩

end ConverseData

/-! ### Extension from $P(\mathfrak{f})$ to $I(\mathfrak{f})$ -/

include hK in
/-- **Existence part of **: every character of $P(\mathfrak{f})$ extends
to $I(\mathfrak{f})$. -/
theorem exists_extension_coprimeFracIdeals {f : Ideal O} (hf : f ≠ ⊥)
    (χ_P : principalCoprimeFracIdeals O K f →* Circle) :
    ∃ χ_I : coprimeFracIdeals O K f →* Circle,
      ∀ I : coprimeFracIdeals O K f, (hI : I.val ∈ principalCoprimeFracIdeals O K f) →
        χ_I I = χ_P ⟨I.val, hI⟩ := by
  have _ := finite_coprimeFracIdealsQuot O K (Fq := Fq) hK hf
  let Psub := (principalCoprimeFracIdeals O K f).subgroupOf (coprimeFracIdeals O K f)
  let φ : Psub →* Circle :=
    { toFun := fun x ↦ χ_P ⟨x.val.val, x.property⟩
      map_one' := χ_P.map_one
      map_mul' := fun x y ↦ χ_P.map_mul ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩ }
  obtain ⟨χ_I, hχ⟩ := exists_monoidHom_extension_of_finite_quotient Psub φ
  exact ⟨χ_I, fun I hI ↦ DFunLike.congr_fun hχ ⟨I, hI⟩⟩

include hK in
/-- **Torsor / bijection part of **: extensions of
$\chi_P: P(\mathfrak{f}) \to^* \mathbb{T}$ to $I(\mathfrak{f})$ are in bijection with class-group
characters $\mathrm{Cl}(\mathcal{O}) \to^* \mathbb{T}$. -/
noncomputable def extensionsCoprimeFracIdealsEquivClassGroupChars {f : Ideal O} (hf : f ≠ ⊥)
    (χ_P : principalCoprimeFracIdeals O K f →* Circle) :
    {χ_I : coprimeFracIdeals O K f →* Circle |
      ∀ I : coprimeFracIdeals O K f, (hI : I.val ∈ principalCoprimeFracIdeals O K f) →
        χ_I I = χ_P ⟨I.val, hI⟩} ≃ (ClassGroup O →* Circle) := by
  let Psub := (principalCoprimeFracIdeals O K f).subgroupOf (coprimeFracIdeals O K f)
  let eCl := coprimeFracIdealsQuotEquivClassGroup O K (Fq := Fq) hf
  let χ₀ := (exists_extension_coprimeFracIdeals hK O hf χ_P).choose
  have hχ₀ := (exists_extension_coprimeFracIdeals hK O hf χ_P).choose_spec
  let toCl (χ : {χ_I : coprimeFracIdeals O K f →* Circle |
      ∀ I : coprimeFracIdeals O K f, (hI : I.val ∈ principalCoprimeFracIdeals O K f) →
        χ_I I = χ_P ⟨I.val, hI⟩}) : ClassGroup O →* Circle :=
    (QuotientGroup.lift Psub (χ.val * χ₀⁻¹) (fun x hx ↦ by
      change χ.val x * (χ₀ x)⁻¹ = 1; rw [χ.property x hx, hχ₀ x hx, mul_inv_cancel])).comp
      eCl.symm.toMonoidHom
  let ofCl (lam : ClassGroup O →* Circle) :
      {χ_I : coprimeFracIdeals O K f →* Circle |
        ∀ I : coprimeFracIdeals O K f, (hI : I.val ∈ principalCoprimeFracIdeals O K f) →
          χ_I I = χ_P ⟨I.val, hI⟩} :=
    ⟨lam.comp (eCl.toMonoidHom.comp (QuotientGroup.mk' Psub)) * χ₀, fun I hI ↦ by
      change lam (eCl (QuotientGroup.mk I)) * χ₀ I = χ_P ⟨I.val, hI⟩
      rw [(QuotientGroup.eq_one_iff I).mpr hI, map_one, map_one, one_mul, hχ₀ I hI]⟩
  refine { toFun := toCl, invFun := ofCl, left_inv := fun χ ↦ ?_, right_inv := fun lam ↦ ?_ }
  · apply Subtype.ext; apply MonoidHom.ext; intro I
    dsimp only [ofCl, toCl]
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      QuotientGroup.mk'_apply, eCl.symm_apply_apply, QuotientGroup.lift_mk, MonoidHom.inv_apply]
    rw [mul_assoc, inv_mul_cancel, mul_one]
  · apply MonoidHom.ext; intro c
    obtain ⟨q, rfl⟩ := eCl.surjective c
    induction q using QuotientGroup.induction_on with | H I =>
      dsimp only [ofCl, toCl]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eCl.symm_apply_apply,
        QuotientGroup.lift_mk, MonoidHom.mul_apply, MonoidHom.inv_apply, QuotientGroup.mk'_apply]
      rw [mul_assoc, mul_inv_cancel, mul_one]

include hK in
/-- **Exact count of **: every character of $P(\mathfrak{f})$ has
exactly $h_K = \#\mathrm{Cl}(\mathcal{O})$ extensions to $I(\mathfrak{f})$. -/
theorem natCard_extensions_coprimeFracIdeals_eq {f : Ideal O} (hf : f ≠ ⊥)
    (χ_P : principalCoprimeFracIdeals O K f →* Circle) :
    Nat.card {χ_I : coprimeFracIdeals O K f →* Circle |
      ∀ I : coprimeFracIdeals O K f, (hI : I.val ∈ principalCoprimeFracIdeals O K f) →
        χ_I I = χ_P ⟨I.val, hI⟩} = Nat.card (ClassGroup O) := by
  have _ : Finite (ClassGroup O) := Divisor.finite_classGroup_of_finite O hK
  rw [Nat.card_congr (extensionsCoprimeFracIdealsEquivClassGroupChars hK O hf χ_P),
    natCard_monoidHom_circle_eq]

end AffineIdelicConverse

/-! ### Place values -/

section PlaceValues

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- The complex place value $\chi_{\mathrm{Hecke}}(P) \in \mathbb{C}$:
equals $\xi_P(\varpi_P)$ when $\xi$ is unramified at $P$, and $0$ when ramified. -/
noncomputable def heckePlaceValue (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) : ℂ :=
  if localConductorExp hK ξ P = 0 then
    let _ := isNonarchimedeanLocalField_completion hK P
    ((localComponent ξ P (exists_isUniformizer P.Completion).choose : Circle) : ℂ)
  else 0

lemma heckePlaceValue_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) :
    heckePlaceValue hK ξ P =
      if localConductorExp hK ξ P = 0 then
        let _ := isNonarchimedeanLocalField_completion hK P
        ((localComponent ξ P (exists_isUniformizer P.Completion).choose : Circle) : ℂ)
      else 0 := rfl

@[simp] lemma heckePlaceValue_of_ramified (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) {P : Place Fq K}
    (hram : localConductorExp hK ξ P ≠ 0) :
    heckePlaceValue hK ξ P = 0 := ite_eq_right hram

/-- Uniformizer independence of `heckePlaceValue` at unramified places. -/
theorem heckePlaceValue_eq_of_isUnramified (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) {P : Place Fq K}
    (hunram : localConductorExp hK ξ P = 0) {ϖ : P.Completionˣ}
    (hϖ : P.completionPlace.ord (ϖ : P.Completion) = 1) :
    heckePlaceValue hK ξ P = ((localComponent ξ P ϖ : Circle) : ℂ) := by
  rw [heckePlaceValue_def, ite_eq_left hunram]
  let _ := isNonarchimedeanLocalField_completion hK P
  have hϖ₀ : P.completionPlace.ord ((exists_isUniformizer P.Completion).choose : P.Completion) =
      1 := by
    have hu := (isUniformizer_def _).mp (exists_isUniformizer P.Completion).choose_spec
    rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
  have h := localComponent_eq_uniformizer_zpow_of_unramified hK hξ hunram hϖ
    (exists_isUniformizer P.Completion).choose
  rw [hϖ₀, zpow_one] at h
  exact congrArg Subtype.val h

lemma norm_heckePlaceValue_eq_one_of_unramified (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) {P : Place Fq K}
    (hunram : localConductorExp hK ξ P = 0) :
    ‖heckePlaceValue hK ξ P‖ = 1 := by
  rw [heckePlaceValue_def, ite_eq_left hunram]; exact Circle.norm_coe _

lemma norm_heckePlaceValue_le_one (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) :
    ‖heckePlaceValue hK ξ P‖ ≤ 1 := by
  by_cases h : localConductorExp hK ξ P = 0
  · rw [norm_heckePlaceValue_eq_one_of_unramified hK ξ h]
  · rw [heckePlaceValue_of_ramified hK ξ h, norm_zero]; exact zero_le_one

/-- Agreement of `heckePlaceValue` with `heckeIdealCharOfIdelic` at finite unramified places. -/
theorem heckePlaceValue_ofPrime_eq_heckeIdealCharOfIdelic (hK : IsFunctionField Fq K) (O : Type*)
    [CommRing O] [IsDedekindDomain O] [Algebra O K] [Algebra Fq O] [IsScalarTower Fq O K]
    [IsFractionRing O K] {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ)
    (p : HeightOneSpectrum O) (hp : ¬ (finiteConductor hK O ξ ≤ p.asIdeal)) :
    let pI : coprimeFracIdeals O K (finiteConductor hK O ξ) :=
      ⟨Units.mk0 (p.asIdeal : FractionalIdeal O⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot),
        fun q hq ↦ by
          rw [Units.val_mk0, FractionalIdeal.count_maximal_coprime K q
            (by rintro rfl; exact hp hq)]⟩
    heckePlaceValue hK ξ (Place.ofPrime Fq K p) =
      ((heckeIdealCharOfIdelic hK O ξ pI : Circle) : ℂ) := by
  intro pI
  have hc0 : localConductorExp hK ξ (Place.ofPrime Fq K p) = 0 :=
    by_contra fun hne ↦ hp ((finiteConductor_le_prime_iff hK O hξ p).mpr hne)
  let _ := isNonarchimedeanLocalField_completion hK (Place.ofPrime Fq K p)
  let hϖ := exists_isUniformizer (Place.ofPrime Fq K p).Completion
  have hϖ_ord : (Place.ofPrime Fq K p).completionPlace.ord
      (hϖ.choose : (Place.ofPrime Fq K p).Completion) = 1 := by
    have hu := (isUniformizer_def hϖ.choose).mp hϖ.choose_spec
    rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
  rw [heckePlaceValue_eq_of_isUnramified hK hξ hc0 hϖ_ord,
    heckeIdealCharOfIdelic_prime hK O hξ p hp hϖ_ord]

/-- Characterization of unramifiedness in terms of $(\omega_w, \eta_w, v_w)$
: $c_w(\xi) = 0 \iff \omega_w = 1 \land \eta_w = 1$. -/
theorem localConductorExp_eq_zero_iff_of_localCharOfData (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (w : Place Fq K)
    (ϖ : w.Completionˣ) (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (ω : let _ := isNonarchimedeanLocalField_completion hK w
      rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion →* Circle)
    (η : let _ := isNonarchimedeanLocalField_completion hK w
      unitFiltration w.Completion 1 →* Circle)
    (v : ℝ)
    (hcomp : let _ := isNonarchimedeanLocalField_completion hK w
      localComponent ξ w = (localCharOfData w ϖ hϖ ω η v)⁻¹) :
    localConductorExp hK ξ w = 0 ↔ ω = 1 ∧ η = 1 := by
  let _ := isNonarchimedeanLocalField_completion hK w
  rw [← isUnramifiedAt_def, isUnramifiedAt_iff hK hξ w, hcomp]
  constructor
  · intro hU0
    refine ⟨MonoidHom.ext fun ζ ↦ ?_, MonoidHom.ext fun u ↦ ?_⟩
    · have hmem : (ζ : w.Completionˣ) ∈ unitFiltration w.Completion 0 :=
        rootsOfUnity_le_unitFiltration_zero w.Completion
          (Nat.sub_ne_zero_of_lt Finite.one_lt_card) ζ.property
      have hord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero w).mp hmem
      have h1 : ((localCharOfData w ϖ hϖ ω η v) (ζ : w.Completionˣ))⁻¹ = 1 := hU0 hmem
      simpa [localCharOfData_apply, hord] using h1
    · have hmem : (u : w.Completionˣ) ∈ unitFiltration w.Completion 0 :=
        unitFiltration_antitone (Nat.zero_le 1) u.property
      have hord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero w).mp hmem
      have h1 : ((localCharOfData w ϖ hϖ ω η v) (u : w.Completionˣ))⁻¹ = 1 := hU0 hmem
      simpa [localCharOfData_apply, hord] using h1
  · rintro ⟨rfl, rfl⟩
    dsimp only; rw [le_iff_mem_imp_mem]; intro u hu
    have hord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero w).mp hu
    change ((localCharOfData w ϖ hϖ 1 1 v) u)⁻¹ = 1
    simp [localCharOfData_apply, hord]

/-- **Infinite-place value formula**: at an unramified place with
$\xi_w = \tilde{\chi}_w^{-1}$ and exponent $v_w$,
$\chi_{\mathrm{Hecke}}(w) = q^{i d_w v_w} = |\varpi_w|_w^{-i v_w}$. -/
theorem heckePlaceValue_of_localCharOfData_unramified (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (w : Place Fq K)
    (ϖ : w.Completionˣ) (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1) (v : ℝ)
    (hcomp : let _ := isNonarchimedeanLocalField_completion hK w
      localComponent ξ w = (localCharOfData w ϖ hϖ 1 1 v)⁻¹) :
    heckePlaceValue hK ξ w =
      (Nat.card Fq : ℂ) ^ (Complex.I * (w.degree : ℂ) * (v : ℂ)) ∧
    heckePlaceValue hK ξ w =
      (placeCompletionAbs Fq w (ϖ : w.Completion) : ℂ) ^ (-(Complex.I * (v : ℂ))) := by
  let _ := isNonarchimedeanLocalField_completion hK w
  have hc0 : localConductorExp hK ξ w = 0 :=
    (localConductorExp_eq_zero_iff_of_localCharOfData hK hξ w ϖ hϖ 1 1 v hcomp).mpr ⟨rfl, rfl⟩
  rw [heckePlaceValue_eq_of_isUnramified hK hξ hc0 hϖ, hcomp]
  have hval : ((localCharOfData w ϖ hϖ 1 1 v)⁻¹ ϖ : Circle) =
      Circle.exp (v * (w.degree : ℝ) * Real.log (Nat.card Fq)) := by
    change (localCharOfData w ϖ hϖ 1 1 v ϖ)⁻¹ = _
    simp [localCharOfData_apply, hϖ, ← Circle.exp_neg]
  rw [hval, Circle.coe_exp]
  have hqpos : (0 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have h1 : Complex.exp ((v * (w.degree : ℝ) * Real.log (Nat.card Fq) : ℝ) * Complex.I) =
      (Nat.card Fq : ℂ) ^ (Complex.I * (w.degree : ℂ) * (v : ℂ)) := by
    rw [← Complex.ofReal_natCast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hqpos.ne'),
      ← Complex.ofReal_log hqpos.le]
    congr 1; push_cast; ring
  have h2 : Complex.exp ((v * (w.degree : ℝ) * Real.log (Nat.card Fq) : ℝ) * Complex.I) =
      (placeCompletionAbs Fq w (ϖ : w.Completion) : ℂ) ^ (-(Complex.I * (v : ℂ))) := by
    have habs := placeCompletionAbs_pos Fq w ϖ.ne_zero
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs.ne'),
      ← Complex.ofReal_log habs.le, placeCompletionAbs_of_ne_zero Fq w ϖ.ne_zero, hϖ, mul_one,
      Real.log_zpow]
    congr 1; push_cast; ring
  exact ⟨h1, h2⟩

end PlaceValues

/-! ### Norm twists and finite-order reduction -/

section NormTwists

variable (Fq K : Type*) [Field Fq] [Field K] [Algebra Fq K]

/-- Norm-twist character $x \mapsto \exp(-i t \log q \cdot \deg x)$ on $\mathbb{A}_K^\times$. -/
noncomputable def normTwistChar (t : ℝ) : FunctionFieldIdeleGroup Fq K →* Circle where
  toFun x := Circle.exp (-(t * Real.log (Nat.card Fq) * (ideleDegree x : ℝ)))
  map_one' := by simp [ideleDegree_one]
  map_mul' x y := by rw [ideleDegree_mul, Int.cast_add, mul_add, neg_add, Circle.exp_add]

lemma normTwistChar_def (t : ℝ) :
    normTwistChar Fq K t =
      { toFun := fun x ↦ Circle.exp (-(t * Real.log (Nat.card Fq) * (ideleDegree x : ℝ)))
        map_one' := by simp [ideleDegree_one]
        map_mul' := fun x y ↦ by
          rw [ideleDegree_mul, Int.cast_add, mul_add, neg_add, Circle.exp_add] } := rfl

@[simp, grind =] lemma normTwistChar_apply (t : ℝ) (x : FunctionFieldIdeleGroup Fq K) :
    normTwistChar Fq K t x =
      Circle.exp (-(t * Real.log (Nat.card Fq) * (ideleDegree x : ℝ))) := rfl

/-- Every norm twist is an idelic Hecke character. -/
theorem isIdelicHeckeChar_normTwistChar [Finite Fq] (hK : IsFunctionField Fq K) (t : ℝ) :
    IsIdelicHeckeChar hK (normTwistChar Fq K t) := by
  refine ⟨?_, fun α ↦ by rw [normTwistChar_apply, ideleDegree_principal hK α]; simp⟩
  have hU_nhds : {y : FunctionFieldIdeleGroup Fq K |
      (∀ P ∈ (∅ : Finset (Place Fq K)), let _ := isNonarchimedeanLocalField_completion hK P
        ideleCoordUnit P y ∈ unitFiltration P.Completion 0) ∧
      (∀ P, y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers)} ∈
      𝓝 (1 : FunctionFieldIdeleGroup Fq K) :=
    (isOpen_ideleCongruenceSubgroup hK ∅ (fun _ ↦ 0)).mem_nhds
      ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ ⟨one_mem _, one_mem _⟩⟩
  refine continuous_of_continuousAt_one _ <| (continuousAt_const (y := (1 : Circle))).congr ?_
  filter_upwards [hU_nhds] with y hy
  symm
  have hdeg : ideleDegree y = 0 := by
    rw [ideleDegree_def]
    exact finsum_eq_zero_of_forall_eq_zero fun P ↦ by
      rw [ord_eq_zero_of_idele_mem_integers (hy.2 P).1 (hy.2 P).2, mul_zero]
  rw [normTwistChar_apply, hdeg]; simp

/-- An idelic character is a norm twist iff it has the form `normTwistChar Fq K t`. -/
def IsNormTwist (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : Prop :=
  ∃ t : ℝ, ξ = normTwistChar Fq K t

lemma isNormTwist_def (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    IsNormTwist Fq K ξ ↔ ∃ t : ℝ, ξ = normTwistChar Fq K t := Iff.rfl

private lemma exists_ideleDegree_gen (hK : IsFunctionField Fq K) :
    ∃ (δ : ℕ) (z₀ : FunctionFieldIdeleGroup Fq K),
      0 < δ ∧ ideleDegree z₀ = δ ∧ ∀ x : FunctionFieldIdeleGroup Fq K, (δ : ℤ) ∣ ideleDegree x := by
  obtain ⟨P⟩ := Place.infinite hK |>.nonempty
  obtain ⟨zP, hzP⟩ := exists_ideleDegree_eq_degree P
  let img : AddSubgroup ℤ := (ideleDegreeHom (k := Fq) (F := K)).range
  obtain ⟨a, ha⟩ := img.isAddCyclic.exists_generator
  have ha0 : (a : ℤ) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := ha ⟨(P.degree : ℤ), ⟨Additive.ofMul zP, hzP⟩⟩
    have hval : k * (a : ℤ) = (P.degree : ℤ) := by
      simpa [AddSubgroup.coe_zsmul, zsmul_eq_mul] using congrArg Subtype.val hk
    rw [h0, mul_zero] at hval
    have := P.one_le_degree_of_isFunctionField hK; omega
  set δ : ℕ := (a : ℤ).natAbs
  have hδpos : 0 < δ := Int.natAbs_pos.mpr ha0
  have hδmem : (δ : ℤ) ∈ img := by
    rcases Int.natAbs_eq (a : ℤ) with h | h
    · exact h ▸ a.property
    · rw [show (δ : ℤ) = -(a : ℤ) by omega]; exact img.neg_mem a.property
  obtain ⟨z₀, hz₀⟩ := hδmem
  refine ⟨δ, Additive.toMul z₀, hδpos, hz₀, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := ha ⟨ideleDegree x, ⟨Additive.ofMul x, rfl⟩⟩
  have hval : k * (a : ℤ) = ideleDegree x := by
    simpa [AddSubgroup.coe_zsmul, zsmul_eq_mul] using congrArg Subtype.val hk
  rcases Int.natAbs_eq (a : ℤ) with h | h
  · exact ⟨k, by rw [← hval, ← h]; ring⟩
  · exact ⟨-k, by rw [← hval, show (a : ℤ) = -(δ : ℤ) by omega]; ring⟩

/-- An idele character is a norm twist iff it vanishes on $\ker(\mathrm{ideleDegree})$. -/
theorem isNormTwist_iff_forall_ideleDegree_eq_zero [Finite Fq] (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    IsNormTwist Fq K ξ ↔ ∀ x : FunctionFieldIdeleGroup Fq K, ideleDegree x = 0 → ξ x = 1 := by
  constructor
  · rintro ⟨t, rfl⟩ x hx; rw [normTwistChar_apply, hx]; simp
  · intro hker
    obtain ⟨δ, z₀, hδpos, hdeg_z₀, hdvd⟩ := exists_ideleDegree_gen Fq K hK
    have hδ0 : (δ : ℝ) ≠ 0 := by exact_mod_cast hδpos.ne'
    have hlog0 : Real.log (Nat.card Fq) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := Fq))).ne'
    let t : ℝ := -(Complex.arg (ξ z₀ : ℂ)) / ((δ : ℝ) * Real.log (Nat.card Fq))
    have ht_z₀ : normTwistChar Fq K t z₀ = ξ z₀ := Subtype.ext (by
      rw [normTwistChar_apply, hdeg_z₀, Circle.coe_exp,
        show -(t * Real.log (Nat.card Fq) * ((δ : ℤ) : ℝ)) = Complex.arg (ξ z₀ : ℂ) by
          dsimp only [t]; push_cast; field_simp [hδ0, hlog0]]
      simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (ξ z₀ : ℂ))
    refine ⟨t, MonoidHom.ext fun x ↦ ?_⟩
    obtain ⟨q, hq⟩ := hdvd x
    have h0 : ideleDegree (x * (z₀ ^ q)⁻¹) = 0 := by
      rw [ideleDegree_mul, ideleDegree_inv, ideleDegree_zpow, hdeg_z₀, hq]; ring
    have hEq := hker _ h0
    rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at hEq
    rw [hEq, ← ht_z₀, ← map_zpow, normTwistChar_apply, normTwistChar_apply, ideleDegree_zpow,
      hdeg_z₀, hq]
    congr 1; push_cast; ring

/-- **Finite-order reduction for idelic Hecke characters**: every idelic Hecke character $\xi$ of a
global function field $K / \mathbb{F}_q$ factors as $\xi = \xi_0 \cdot \xi_{\mathrm{norm}}$ where
$\xi_{\mathrm{norm}}$ is a norm twist and $\xi_0$ is a finite-order idelic Hecke character whose
kernel is open, of finite index in $\mathbb{A}_K^\times$, and contains $K^\times$. -/
theorem exists_finOrder_mul_normTwist [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ) :
    ∃ (ξ₀ : FunctionFieldIdeleGroup Fq K →* Circle) (t : ℝ),
      IsIdelicHeckeChar hK ξ₀ ∧
      (∃ n : ℕ, 0 < n ∧ ∀ x, ξ₀ x ^ n = 1) ∧
      ξ = ξ₀ * normTwistChar Fq K t ∧
      IsOpen (ξ₀.ker : Set (FunctionFieldIdeleGroup Fq K)) ∧
      Finite (FunctionFieldIdeleGroup Fq K ⧸ ξ₀.ker) ∧
      (functionFieldPrincipalIdeleHom hK).range ≤ ξ₀.ker := by
  classical
  let S : Finset (Place Fq K) := (finite_ramifiedPlaces hK hξ.continuous).toFinset
  let m : Place Fq K → ℕ := fun P ↦ max 1 (localConductorExp hK ξ P)
  have hm : ∀ P ∈ S, 1 ≤ m P := fun P _ ↦ le_max_left 1 _
  obtain ⟨δ, z₀, hδpos, hdeg_z₀, hdvd⟩ := exists_ideleDegree_gen Fq K hK
  have hδ0 : (δ : ℝ) ≠ 0 := by exact_mod_cast hδpos.ne'
  have hlog0 : Real.log (Nat.card Fq) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := Fq))).ne'
  let t : ℝ := -(Complex.arg (ξ z₀ : ℂ)) / ((δ : ℝ) * Real.log (Nat.card Fq))
  have ht_z₀ : normTwistChar Fq K t z₀ = ξ z₀ := Subtype.ext (by
    rw [normTwistChar_apply, hdeg_z₀, Circle.coe_exp,
      show -(t * Real.log (Nat.card Fq) * ((δ : ℤ) : ℝ)) = Complex.arg (ξ z₀ : ℂ) by
        dsimp only [t]; push_cast; field_simp [hδ0, hlog0]]
    simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (ξ z₀ : ℂ))
  let ξ₀ : FunctionFieldIdeleGroup Fq K →* Circle := ξ * (normTwistChar Fq K t)⁻¹
  have hξ₀_hecke : IsIdelicHeckeChar hK ξ₀ :=
    ⟨hξ.continuous.mul ((isIdelicHeckeChar_normTwistChar Fq K hK t).continuous.inv),
     fun α ↦ by
       change ξ (functionFieldPrincipalIdeleHom hK α) *
         (normTwistChar Fq K t (functionFieldPrincipalIdeleHom hK α))⁻¹ = 1
       rw [hξ.map_principal, (isIdelicHeckeChar_normTwistChar Fq K hK t).map_principal,
         inv_one, mul_one]⟩
  have hξ₀_z₀ : ξ₀ z₀ = 1 := by
    change ξ z₀ * (normTwistChar Fq K t z₀)⁻¹ = 1; rw [ht_z₀, mul_inv_cancel]
  have hξ₀_vanish_U : ∀ y : FunctionFieldIdeleGroup Fq K,
      (∀ P ∈ S, let _ := isNonarchimedeanLocalField_completion hK P
        ideleCoordUnit P y ∈ unitFiltration P.Completion (m P)) →
      (∀ P ∉ S, P.completionPlace.ord (y.val P) = 0) →
      ξ₀ y = 1 := fun y hyS hyOut ↦ by
    obtain ⟨S', _, hprod⟩ := idelic_eq_prod_localComponent hK hξ₀_hecke.continuous y
    rw [hprod]
    refine Finset.prod_eq_one fun P _ ↦ ?_
    change localComponent ξ P (ideleCoordUnit P y) *
      (localComponent (normTwistChar Fq K t) P (ideleCoordUnit P y))⁻¹ = 1
    have hord0 : P.completionPlace.ord (y.val P) = 0 := by
      by_cases hPS : P ∈ S
      · let _ := isNonarchimedeanLocalField_completion hK P
        exact (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp
          (unitFiltration_antitone (Nat.zero_le _) (hyS P hPS))
      · exact hyOut P hPS
    have hnt1 : localComponent (normTwistChar Fq K t) P (ideleCoordUnit P y) = 1 := by
      rw [localComponent_apply, normTwistChar_apply, ideleDegree_ofPlaceCompletionUnits,
        coe_ideleCoordUnit, hord0]; simp
    rw [hnt1, inv_one, mul_one]
    let _ := isNonarchimedeanLocalField_completion hK P
    by_cases hPS : P ∈ S
    · exact unitFiltration_localConductorExp_le_ker hK hξ.continuous P
        (unitFiltration_antitone (le_max_right 1 _) (hyS P hPS))
    · have hc0' : localConductorExp hK ξ P = 0 :=
        by_contra fun hne ↦ hPS ((Set.Finite.mem_toFinset _).mpr hne)
      exact (isUnramifiedAt_iff hK hξ.continuous P).mp hc0'
        ((mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mpr hord0)
  have _ : Finite (rayDeg hK S m hm).ker := finite_ker_rayDeg hK S m hm
  let N : ℕ := Nat.card (rayDeg hK S m hm).ker
  have hN_pos : 0 < N := Nat.card_pos
  have hξ₀_pow : ∀ x : FunctionFieldIdeleGroup Fq K, ξ₀ x ^ N = 1 := fun x ↦ by
    obtain ⟨q, hq⟩ := hdvd x
    let x₀ : FunctionFieldIdeleGroup Fq K := x * (z₀ ^ q)⁻¹
    have hdeg_x₀ : ideleDegree x₀ = 0 := by
      dsimp only [x₀]; rw [ideleDegree_mul, ideleDegree_inv, ideleDegree_zpow, hdeg_z₀, hq]; ring
    rw [show ξ₀ x = ξ₀ x₀ by
      dsimp only [x₀]; rw [map_mul, map_inv, map_zpow, hξ₀_z₀, one_zpow, inv_one, mul_one]]
    obtain ⟨β, hβ⟩ := exists_principal_mul_mem_unitFiltration hK S m hm x₀
    let y := functionFieldPrincipalIdeleHom hK β * x₀
    have hyS : ∀ P ∈ S, let _ := isNonarchimedeanLocalField_completion hK P
        ideleCoordUnit P y ∈ unitFiltration P.Completion (m P) := fun P hPS ↦ by
      simpa [y, map_mul, ideleCoordUnit_principal] using hβ P hPS
    have hdeg_y : ideleDegree y = 0 := by
      dsimp only [y]; rw [ideleDegree_mul, ideleDegree_principal, zero_add, hdeg_x₀]
    let D : divAway S :=
      ⟨Finsupp.ofSupportFinite (fun P : Place Fq K ↦ P.completionPlace.ord (y.val P)) (by
          have hfin : {P : Place Fq K |
              ¬ (y.val P ∈ P.completionPlace.integers ∧
                y⁻¹.val P ∈ P.completionPlace.integers)}.Finite :=
            ((Filter.eventually_cofinite.mp y.val.property).union
              (Filter.eventually_cofinite.mp y⁻¹.val.property)).subset fun P hP ↦ by
              simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
          exact hfin.subset fun P hP ↦ by_contra fun hint ↦ by
            simp only [Set.mem_ofPred_eq, not_not] at hint
            exact hP (ord_eq_zero_of_idele_mem_integers hint.1 hint.2)),
       fun P hPS ↦ by
        let _ := isNonarchimedeanLocalField_completion hK P
        exact (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp
          (unitFiltration_antitone (Nat.zero_le _) (hyS P hPS))⟩
    have hD_deg : Divisor.degree D.val = 0 := by
      rw [← hdeg_y, ideleDegree_def, Divisor.degree_apply]
      have hfin := hasFiniteSupport_completionOrd_mul_degree y
      rw [finsum_eq_sum _ hfin, Finsupp.sum]
      refine Finset.sum_subset (fun P hP ↦ (Set.Finite.mem_toFinset hfin).mpr fun h0 ↦ ?_)
        (fun P _ hPn ↦ by rw [Finsupp.notMem_support_iff.mp hPn, zero_mul]) |>.trans
        (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      have hpos : (P.degree : ℤ) ≠ 0 := by have := P.one_le_degree_of_isFunctionField hK; omega
      exact (Finsupp.mem_support_iff.mp hP) ((mul_eq_zero.mp h0).resolve_left hpos)
    have hDc_mem : (QuotientAddGroup.mk D : RayCl hK S m hm) ∈ (rayDeg hK S m hm).ker := by
      rw [AddMonoidHom.mem_ker, rayDeg_mk, hD_deg]
    have hND : N • D ∈ rayPrincipalSubgroup hK S m hm := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      let g : (rayDeg hK S m hm).ker := ⟨QuotientAddGroup.mk D, hDc_mem⟩
      obtain ⟨r, hr⟩ := addOrderOf_dvd_natCard g
      exact congrArg Subtype.val (show N • g = 0 by
        rw [show N = r * addOrderOf g by rw [mul_comm]; exact hr, mul_nsmul',
          addOrderOf_nsmul_eq_zero, smul_zero])
    obtain ⟨γ, hγD, hγfilt⟩ := hND
    have hyN_ord : ∀ P ∉ S,
        P.completionPlace.ord ((functionFieldPrincipalIdeleHom hK γ⁻¹ * y ^ N).val P) = 0 := by
      intro P _
      have hcoeff := congrArg (fun E : Divisor Fq K ↦ E.coeff P) hγD
      simp only [AddSubgroup.coe_nsmul, Divisor.coeff_principal] at hcoeff
      change (N : ℤ) * P.completionPlace.ord (y.val P) = P.ord (γ : K) at hcoeff
      have h1 : ((functionFieldPrincipalIdeleHom hK γ⁻¹ * y ^ N).val P) =
          P.completionEmbedding ((γ⁻¹ : Kˣ) : K) * (y.val P) ^ N := rfl
      have hne1 : P.completionEmbedding ((γ⁻¹ : Kˣ) : K) ≠ 0 := by simp
      have hne2 : (y.val P) ^ N ≠ 0 := pow_ne_zero N (ideleCoordUnit P y).ne_zero
      rw [h1, P.completionPlace.ord_mul hne1 hne2, P.ord_completionEmbedding,
        Units.val_inv_eq_inv_val, P.ord_inv, P.completionPlace.ord_pow]; omega
    have hyN_S : ∀ P ∈ S, let _ := isNonarchimedeanLocalField_completion hK P
        ideleCoordUnit P (functionFieldPrincipalIdeleHom hK γ⁻¹ * y ^ N) ∈
          unitFiltration P.Completion (m P) := fun P hPS ↦ by
      let _ := isNonarchimedeanLocalField_completion hK P
      rw [map_mul, ideleCoordUnit_principal, map_pow]
      have hmne : m P ≠ 0 := by have := hm P hPS; omega
      have hγ_mem : Units.map P.completionEmbedding.toMonoidHom γ ∈
          unitFiltration P.Completion (m P) := by
        rw [mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero P hmne]
        have hsub : ((Units.map P.completionEmbedding.toMonoidHom γ : P.Completionˣ) :
            P.Completion) - 1 = P.completionEmbedding ((γ : K) - 1) := by
          rw [map_sub, map_one]; rfl
        rw [hsub, P.completionEmbedding_mem_filtration_iff]; exact hγfilt P hPS
      exact (unitFiltration P.Completion (m P)).mul_mem
        (by rw [map_inv]; exact (unitFiltration P.Completion (m P)).inv_mem hγ_mem)
        ((unitFiltration P.Completion (m P)).pow_mem (hyS P hPS) N)
    have h1 := hξ₀_vanish_U (functionFieldPrincipalIdeleHom hK γ⁻¹ * y ^ N) hyN_S hyN_ord
    rw [map_mul, hξ₀_hecke.map_principal, one_mul, map_pow] at h1
    simpa [y, map_mul, hξ₀_hecke.map_principal] using h1
  have hker_open : IsOpen (ξ₀.ker : Set (FunctionFieldIdeleGroup Fq K)) := by
    have hU : {y : FunctionFieldIdeleGroup Fq K |
        (∀ P ∈ S, let _ := isNonarchimedeanLocalField_completion hK P
          ideleCoordUnit P y ∈ unitFiltration P.Completion (m P)) ∧
        (∀ P, y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers)} ∈
        𝓝 (1 : FunctionFieldIdeleGroup Fq K) :=
      (isOpen_ideleCongruenceSubgroup hK S m).mem_nhds
        ⟨fun P _ ↦ by let _ := isNonarchimedeanLocalField_completion hK P; simp,
         fun _ ↦ ⟨one_mem _, one_mem _⟩⟩
    exact Subgroup.isOpen_of_mem_nhds ξ₀.ker (Filter.mem_of_superset hU fun y hy ↦
      hξ₀_vanish_U y hy.1 fun P _ ↦ ord_eq_zero_of_idele_mem_integers (hy.2 P).1 (hy.2 P).2)
  have hker_fin : Finite (FunctionFieldIdeleGroup Fq K ⧸ ξ₀.ker) := by
    have _ : NeZero N := ⟨hN_pos.ne'⟩
    let g : (FunctionFieldIdeleGroup Fq K ⧸ ξ₀.ker) → rootsOfUnity N ℂ := fun q ↦
      ⟨Units.mk0 (QuotientGroup.lift ξ₀.ker ξ₀ (fun _ h ↦ h) q : ℂ) (Circle.coe_ne_zero _), by
        rw [mem_rootsOfUnity]; apply Units.ext
        induction q using QuotientGroup.induction_on with | H x =>
          change (ξ₀ x : ℂ) ^ N = 1
          rw [← Circle.coe_pow, hξ₀_pow x, Circle.coe_one]⟩
    refine Finite.of_injective g fun a b hab ↦
      Quotient.inductionOn₂ a b (fun x y hxy ↦ ?_) hab
    rw [QuotientGroup.eq]; change ξ₀ (x⁻¹ * y) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact Subtype.ext (congrArg (fun u : rootsOfUnity N ℂ ↦ ((u.val : ℂˣ) : ℂ)) hxy)
  refine ⟨ξ₀, t, hξ₀_hecke, ⟨N, hN_pos, hξ₀_pow⟩, ?_, hker_open, hker_fin, ?_⟩
  · exact MonoidHom.ext fun x ↦ by
      change ξ x = ξ x * (normTwistChar Fq K t x)⁻¹ * normTwistChar Fq K t x
      rw [mul_assoc, inv_mul_cancel, mul_one]
  · rintro _ ⟨α, rfl⟩; exact hξ₀_hecke.map_principal α

end NormTwists

end TauCeti.FunctionField
