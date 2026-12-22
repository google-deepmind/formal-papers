module

public import PaperLib.NumberTheory.ClassFieldTheory.UnramifiedClosure
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower

import TauCeti.NumberTheory.NumberField.Global.Ideles.IdealExtension

/-!
# Second Hilbert Class Fields, Commutator Structure, and Narrow Principal Ideal Theorem

This module complements `TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower` and
`TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrincipalIdeal` with:

* commutator subgroup identifications for the second ordinary Hilbert class field
  `hilbertClassFieldOver K (hilbertClassField K)` and the second narrow Hilbert class field
  `narrowHilbertClassFieldOver K (narrowHilbertClassField K)` over `K`;
* the narrow maximal-abelian-layer identification and the **Narrow Principal Ideal Theorem**
  (idelic, narrow-class-group, and totally-positive generator forms);
* explicit unit and `FractionalIdeal.spanSingleton` generator forms of the ordinary Principal Ideal
  Theorem;
* capitulation-kernel characterizations and explicit `[Nontrivial]` positive (`ℚ(√-5)`) and
  negative (`ℚ`) capitulation witnesses.

## Main declarations

* `ClassFieldTheory.fixedField_commutator_hilbertClassFieldOver_hilbertClassField`,
  `ClassFieldTheory.commutator_gal_hilbertClassFieldOver_hilbertClassField`:
  the fixed field of `[Gal(H₂/K), Gal(H₂/K)]` is `H(K)` and
  `[Gal(H₂/K), Gal(H₂/K)] = Gal(H₂/H(K))`.
* `ClassFieldTheory.fixedField_commutator_narrowHilbertClassFieldOver_narrowHilbertClassField`,
  `ClassFieldTheory.commutator_gal_narrowHilbertClassFieldOver_narrowHilbertClassField`,
  `ClassFieldTheory.classField_maximalAbelianLayer_eq_narrowHilbertClassField`:
  the narrow commutator and maximal-abelian-layer identifications.
* `ClassFieldTheory.ideleClassExtension_narrowHilbertClassField_mem_raySubgroup`,
  `NumberField.NarrowClassGroup.extendedHom_narrowHilbertClassField_eq_one`,
  `NumberField.NarrowClassGroup.extendedHom_narrowHilbertClassField_apply`,
  `ClassFieldTheory.exists_isTotallyPositive_toPrincipalIdeal_eq_extendedHom`:
  the Narrow Principal Ideal Theorem in idelic, narrow-class-group, and totally-positive generator
  forms.
* `ClassFieldTheory.exists_toPrincipalIdeal_eq_extendedHom_hilbertClassField`,
  `ClassFieldTheory.exists_spanSingleton_eq_extendedHom_hilbertClassField`:
  fractional-ideal generator forms of the ordinary Principal Ideal Theorem.
* `ClassFieldTheory.ker_extendedHom_hilbertClassField_eq_top`,
  `ClassFieldTheory.natCard_ker_extendedHom_sqrt_neg_five`,
  `ClassFieldTheory.nontrivial_ker_extendedHom_sqrt_neg_five`,
  `ClassFieldTheory.subsingleton_ker_extendedHom_rat`,
  `ClassFieldTheory.natCard_ker_extendedHom_rat`:
  capitulation-kernel characterizations and witnesses over `ℚ(√-5)` and `ℚ`.

## References

* Ehsan Shahoseini, Abbas Maarefparvar, *The $S$-relative P\'olya groups and $S$-Ostrowski
  quotients of number fields*, arXiv:2312.09362 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open FractionalIdeal IntermediateField IsDedekindDomain NumberField
open TauCeti (AbsoluteGaloisGroup)
open TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields
open TauCeti.Multiquadratic (candidateGenusFieldBase)
open scoped nonZeroDivisors

namespace ClassFieldTheory

/-! ### Commutator structure of the second Hilbert and second narrow Hilbert class fields -/

section CommutatorStructure

private theorem fixedField_commutator_eq_restrict {K : Type} [Field K]
    {H₁ H₂ : IntermediateField K (SeparableClosure K)}
    [IsAbelianGalois K H₁] [FiniteDimensional K H₂] [IsGalois K H₂] (h12 : H₁ ≤ H₂)
    (hmax : ∀ M ≤ H₂, FiniteDimensional K M → IsAbelianGalois K M → M ≤ H₁) :
    fixedField (commutator Gal(H₂/K)) = IntermediateField.restrict h12 := by
  set F := fixedField (commutator Gal(H₂/K))
  let R := IntermediateField.restrict h12
  have : IsGalois K F := ⟨⟩
  have : IsAbelianGalois K F := by
    refine { toIsMulCommutative := ⟨⟨fun a b ↦ ?_⟩⟩ }
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective H₂ a
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective H₂ b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ)
  apply IntermediateField.lift_injective H₂; rw [IntermediateField.lift_restrict]
  apply le_antisymm
  · have : IsAbelianGalois K ↥(IntermediateField.lift F) :=
      IsAbelianGalois.of_algHom (IntermediateField.liftAlgEquiv F).symm.toAlgHom
    have : FiniteDimensional K ↥(IntermediateField.lift F) :=
      Module.Finite.equiv (IntermediateField.liftAlgEquiv F).toLinearEquiv
    exact hmax (IntermediateField.lift F) (IntermediateField.lift_le F) inferInstance inferInstance
  · let eR : ↥R ≃ₐ[K] H₁ := (IntermediateField.liftAlgEquiv R).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict h12))
    have : Normal K ↥R := Normal.of_algEquiv eR.symm
    have : IsAbelianGalois K ↥R := IsAbelianGalois.of_algHom eR.toAlgHom
    rw [← IntermediateField.lift_restrict h12, IntermediateField.lift_le_lift_iff,
      le_fixedField_iff_le_fixingSubgroup, ← IntermediateField.restrictNormalHom_ker]
    exact Subgroup.commutator_le.mpr fun σ _ τ _ ↦ by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (TauCeti.algEquiv_commute_of_isAbelianGalois (K := K) (L := ↥R) _ _).eq

variable (K : Type) [Field K] [NumberField K]

/-- **Maximal abelian subextension of `H₂(K)/K`**: the fixed field of `[Gal(H₂/K), Gal(H₂/K)]`
inside `hilbertClassFieldOver K (hilbertClassField K)` is `hilbertClassField K`. -/
theorem fixedField_commutator_hilbertClassFieldOver_hilbertClassField :
    fixedField (commutator Gal(hilbertClassFieldOver K (hilbertClassField K)/K)) =
      IntermediateField.restrict
        (le_rayClassFieldOver (hilbertClassField K) (Modulus.one (hilbertClassField K))) := by
  let H := hilbertClassField K
  let H₂ := hilbertClassFieldOver K H
  let _ := algebraRayClassFieldOver K (Modulus.one H)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one H)
  exact fixedField_commutator_eq_restrict (le_rayClassFieldOver H (Modulus.one H))
    fun M hM hfin hab ↦ by
      let _ := hfin; let _ := hab; have : NumberField M := .of_module_finite K M
      let _ : Algebra M H₂ := (IntermediateField.inclusion hM).toAlgebra
      have : IsScalarTower K M H₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hMfin (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
        obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 H₂)))
        have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
          isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt K H
            (w := ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩)
            (isUnramifiedAt_hilbertClassField K _)
        exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) w.asIdeal Q
      simpa only [fieldRange_val] using (fieldRange_le_hilbertClassField_iff M.val).mpr
        ⟨hMfin, IsUnramifiedAtInfinitePlaces.bot K M H₂⟩

/-- **Commutator subgroup of `Gal(H₂(K)/K)`**: `[Gal(H₂(K)/K), Gal(H₂(K)/K)] = Gal(H₂(K)/H(K))`. -/
theorem commutator_gal_hilbertClassFieldOver_hilbertClassField :
    commutator Gal(hilbertClassFieldOver K (hilbertClassField K)/K) =
      (IntermediateField.restrict
        (le_rayClassFieldOver (hilbertClassField K)
          (Modulus.one (hilbertClassField K)))).fixingSubgroup := by
  rw [← fixedField_commutator_hilbertClassFieldOver_hilbertClassField K,
    IntermediateField.fixingSubgroup_fixedField]

/-- **Maximal abelian subextension of `H₂⁺(K)/K`**: the fixed field of `[Gal(H₂⁺/K), Gal(H₂⁺/K)]`
inside `narrowHilbertClassFieldOver K (narrowHilbertClassField K)` is
`narrowHilbertClassField K`. -/
theorem fixedField_commutator_narrowHilbertClassFieldOver_narrowHilbertClassField :
    fixedField (commutator Gal(narrowHilbertClassFieldOver K (narrowHilbertClassField K)/K)) =
      IntermediateField.restrict
        (le_rayClassFieldOver (narrowHilbertClassField K)
          (narrowModulus (narrowHilbertClassField K))) := by
  let H := narrowHilbertClassField K
  let H₂ := narrowHilbertClassFieldOver K H
  let _ := algebraRayClassFieldOver K (narrowModulus H)
  have := isScalarTower_right_rayClassFieldOver K (narrowModulus H)
  exact fixedField_commutator_eq_restrict (le_rayClassFieldOver H (narrowModulus H))
    fun M hM hfin hab ↦ by
      let _ := hfin; let _ := hab; have : NumberField M := .of_module_finite K M
      let _ : Algebra M H₂ := (IntermediateField.inclusion hM).toAlgebra
      have : IsScalarTower K M H₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hMfin (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
        obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 H₂)))
        have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
          isUnramifiedAt_narrowHilbertClassFieldOver_of_isUnramifiedAt K H
            (w := ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩)
            (isUnramifiedAt_narrowHilbertClassField K _)
        exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) w.asIdeal Q
      simpa only [fieldRange_val] using (fieldRange_le_narrowHilbertClassField_iff M.val).mpr hMfin

/-- **Commutator subgroup of `Gal(H₂⁺(K)/K)`**:
`[Gal(H₂⁺(K)/K), Gal(H₂⁺(K)/K)] = Gal(H₂⁺(K)/H⁺(K))`. -/
theorem commutator_gal_narrowHilbertClassFieldOver_narrowHilbertClassField :
    commutator Gal(narrowHilbertClassFieldOver K (narrowHilbertClassField K)/K) =
      (IntermediateField.restrict
        (le_rayClassFieldOver (narrowHilbertClassField K)
          (narrowModulus (narrowHilbertClassField K)))).fixingSubgroup := by
  rw [← fixedField_commutator_narrowHilbertClassFieldOver_narrowHilbertClassField K,
    IntermediateField.fixingSubgroup_fixedField]

/-! ### The Narrow Principal Ideal Theorem -/

/-- For any finite Galois extension of `K` unramified at all finite primes and containing
`narrowHilbertClassField K`, its maximal abelian sublayer cuts out `narrowHilbertClassField K`. -/
theorem classField_maximalAbelianLayer_eq_narrowHilbertClassField
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hH : narrowHilbertClassField K ≤ classField K V)
    (hur : ∀ w : HeightOneSpectrum (𝓞 (classField K V)), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    classField K V.maximalAbelianLayer = narrowHilbertClassField K := by
  let M := classField K V.maximalAbelianLayer
  have hML : M ≤ classField K V :=
    (classField_le_classField_iff K V V.maximalAbelianLayer).2 V.le_maximalAbelianLayer
  let _ : Algebra M (classField K V) := (IntermediateField.inclusion hML).toAlgebra
  have : IsScalarTower K M (classField K V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsAbelianGalois K M :=
    isAbelianGalois_classField_iff.2 V.isAbelianClassFieldLayer_maximalAbelianLayer
  apply le_antisymm
  · have hMfin (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
      obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 (classField K V))))
      have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
        hur ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
      exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) w.asIdeal Q
    simpa only [fieldRange_val] using (fieldRange_le_narrowHilbertClassField_iff M.val).2 hMfin
  · rw [narrowHilbertClassField, rayClassField_def] at hH ⊢
    exact (classField_le_classField_iff K V.maximalAbelianLayer _).2
      (OpenNormalSubgroup.maximalAbelianLayer_le ((classField_le_classField_iff K V _).1 hH)
        (globalClassField (rayNormSubgroup (narrowModulus K))).property)

private theorem ideleClassExtension_mem_range_ideleClassNormMap_narrow_of_isGalois
    (E : IntermediateField K (SeparableClosure K)) [NumberField E] [IsGalois K E]
    [Algebra (narrowHilbertClassField K) E]
    [IsScalarTower (narrowHilbertClassField K) E (SeparableClosure K)]
    (hur : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (narrowHilbertClassField K) c ∈
      (ideleClassNormMap (narrowHilbertClassField K) E :
        IdeleClassGroup (𝓞 E) E →*
          IdeleClassGroup (𝓞 (narrowHilbertClassField K)) (narrowHilbertClassField K)).range := by
  obtain ⟨V, rfl⟩ := (exists_classField_eq_iff E).2 ⟨inferInstance, inferInstance⟩
  refine ideleClassExtension_mem_range_ideleClassNormMap_commutator_ofOpenNormal V ?_
    (fixedField_top_ofOpenNormal_eq_classField V) c
  rw [NormalLayer.ground_subgroupLayer, V.subgroupGround_commutator,
    show fixedField V.maximalAbelianLayer.toSubgroup = classField K V.maximalAbelianLayer by
      simpa only [NormalLayer.top_ofOpenNormal] using
        fixedField_top_ofOpenNormal_eq_classField V.maximalAbelianLayer]
  exact classField_maximalAbelianLayer_eq_narrowHilbertClassField K V
    IntermediateField.le_of_isScalarTower hur

/-- **Idelic Narrow Principal Ideal Theorem**: every idele class of `K`, extended to
`narrowHilbertClassField K`, lies in `raySubgroup (narrowModulus (narrowHilbertClassField K))`. -/
theorem ideleClassExtension_narrowHilbertClassField_mem_raySubgroup
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (narrowHilbertClassField K) c ∈
      raySubgroup (narrowModulus (narrowHilbertClassField K)) := by
  let H := narrowHilbertClassField K
  let H₂ := narrowHilbertClassFieldOver K H
  let _ := algebraRayClassFieldOver K (narrowModulus H)
  have := isScalarTower_right_rayClassFieldOver K (narrowModulus H)
  rw [← range_ideleClassNormMap_rayClassFieldOver K (narrowModulus H)]
  exact ideleClassExtension_mem_range_ideleClassNormMap_narrow_of_isGalois K H₂
    (fun _ ↦ isUnramifiedAt_narrowHilbertClassFieldOver_of_isUnramifiedAt K H
      (isUnramifiedAt_narrowHilbertClassField K _)) c

end CommutatorStructure

end ClassFieldTheory

namespace NumberField.NarrowClassGroup

open ClassFieldTheory

/-- **Narrow Principal Ideal Theorem**: `NarrowClassGroup.extendedHom` from `K` to
`narrowHilbertClassField K` is trivial. -/
@[simp]
theorem extendedHom_narrowHilbertClassField_eq_one (K : Type) [Field K] [NumberField K] :
    NarrowClassGroup.extendedHom K (narrowHilbertClassField K) = 1 :=
  narrowExtendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup.mpr
    (ideleClassExtension_narrowHilbertClassField_mem_raySubgroup K)

/-- Every narrow ideal class `c` of `K` maps to `1` in
`NarrowClassGroup (narrowHilbertClassField K)`. -/
@[grind =]
theorem extendedHom_narrowHilbertClassField_apply (K : Type) [Field K] [NumberField K]
    (c : NarrowClassGroup K) :
    NarrowClassGroup.extendedHom K (narrowHilbertClassField K) c = 1 := by
  rw [NarrowClassGroup.extendedHom_narrowHilbertClassField_eq_one, MonoidHom.one_apply]

end NumberField.NarrowClassGroup

namespace ClassFieldTheory

section GeneratorFormsAndCapitulation

variable (K : Type) [Field K] [NumberField K]

/-- **Totally-positive generator form of the Narrow Principal Ideal Theorem**: every invertible
fractional ideal `I` of `𝓞 K` extends in `narrowHilbertClassField K` to `toPrincipalIdeal _ _ β`
for a totally positive unit `β : (narrowHilbertClassField K)ˣ`. -/
theorem exists_isTotallyPositive_toPrincipalIdeal_eq_extendedHom
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ β : (narrowHilbertClassField K)ˣ, IsTotallyPositive (β : narrowHilbertClassField K) ∧
      toPrincipalIdeal (𝓞 (narrowHilbertClassField K)) (narrowHilbertClassField K) β =
        Units.map (FractionalIdeal.extendedHom (narrowHilbertClassField K)
          (𝓞 (narrowHilbertClassField K)) : FractionalIdeal (𝓞 K)⁰ K →+*
            FractionalIdeal (𝓞 (narrowHilbertClassField K))⁰
              (narrowHilbertClassField K)).toMonoidHom I := by
  have h1 := NarrowClassGroup.extendedHom_narrowHilbertClassField_apply K (NarrowClassGroup.mk I)
  rwa [NarrowClassGroup.extendedHom_mk, NarrowClassGroup.mk_eq_one_iff,
    mem_narrowPrincipalSubgroup] at h1

/-- For every number field `K`, the capitulation kernel
`ker(Cl(𝓞 K) → Cl(𝓞 (hilbertClassField K)))` equals `⊤`. -/
theorem ker_extendedHom_hilbertClassField_eq_top :
    (ClassGroup.extendedHom (𝓞 K) (𝓞 (hilbertClassField K))).ker = ⊤ := by
  have h1 : ClassGroup.extendedHom (𝓞 K) (𝓞 (hilbertClassField K)) = 1 :=
    extendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup.mpr fun c ↦ by
      let H := hilbertClassField K
      let H₂ := hilbertClassFieldOver K H
      let _ := algebraRayClassFieldOver K (Modulus.one H)
      have := isScalarTower_right_rayClassFieldOver K (Modulus.one H)
      rw [← range_ideleClassNormMap_rayClassFieldOver K (Modulus.one H)]
      exact ideleClassExtension_mem_range_ideleClassNormMap_of_isGalois_of_unramified H₂
        (fun _ ↦ isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt K H
          (isUnramifiedAt_hilbertClassField K _)) c
  ext c
  simp [h1]

/-- **Fractional-ideal Principal Ideal Theorem (unit generator)**: every invertible fractional ideal
`I` of `𝓞 K` extends to `toPrincipalIdeal _ _ α` for some `α : (hilbertClassField K)ˣ`. -/
theorem exists_toPrincipalIdeal_eq_extendedHom_hilbertClassField
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ α : (hilbertClassField K)ˣ,
      toPrincipalIdeal (𝓞 (hilbertClassField K)) (hilbertClassField K) α =
        Units.map (FractionalIdeal.extendedHom (hilbertClassField K) (𝓞 (hilbertClassField K)) :
          FractionalIdeal (𝓞 K)⁰ K →+*
            FractionalIdeal (𝓞 (hilbertClassField K))⁰ (hilbertClassField K)).toMonoidHom I := by
  have h1 : ClassGroup.extendedHom (𝓞 K) (𝓞 (hilbertClassField K)) (ClassGroup.mk K I) = 1 :=
    MonoidHom.mem_ker.mp ((ker_extendedHom_hilbertClassField_eq_top K).symm ▸ Subgroup.mem_top _)
  rwa [ClassGroup.extendedHom_mk_of_isFractionRing (L := hilbertClassField K),
    ClassGroup.mk_eq_one_iff_exists] at h1

/-- **Fractional-ideal Principal Ideal Theorem (`spanSingleton` form)**: every fractional ideal `I`
of `𝓞 K` (including `I = 0`) extends to `spanSingleton _ α` in `hilbertClassField K`. -/
theorem exists_spanSingleton_eq_extendedHom_hilbertClassField (I : FractionalIdeal (𝓞 K)⁰ K) :
    ∃ α : hilbertClassField K,
      FractionalIdeal.extendedHom (hilbertClassField K) (𝓞 (hilbertClassField K)) I =
        FractionalIdeal.spanSingleton (𝓞 (hilbertClassField K))⁰ α := by
  by_cases hI : I = 0
  · exact ⟨0, by rw [hI, map_zero, map_zero]⟩
  · obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr hI
    obtain ⟨α, hα⟩ := exists_toPrincipalIdeal_eq_extendedHom_hilbertClassField K u
    exact ⟨α, by simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      coe_toPrincipalIdeal] using congrArg Units.val hα.symm⟩

end GeneratorFormsAndCapitulation

section CapitulationWitnesses

section SqrtNegFive

variable (hd : Squarefree (-5 : ℤ))

/-- Canonical base action of `candidateGenusFieldBase hd` on its separable closure. -/
local instance instAlgebraSqrtNegFiveSepClosure :
    Algebra (candidateGenusFieldBase hd) (SeparableClosure (candidateGenusFieldBase hd)) :=
  (separableClosure (candidateGenusFieldBase hd)
    (AlgebraicClosure (candidateGenusFieldBase hd))).toSubalgebra.algebra

/-- Canonical base algebra structure on intermediate fields over `candidateGenusFieldBase hd`. -/
local instance instAlgebraSqrtNegFiveSubfield
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Algebra (candidateGenusFieldBase hd) F := F.toSubalgebra.algebra

/-- Canonical base module structure on intermediate fields over `candidateGenusFieldBase hd`. -/
local instance instModuleSqrtNegFiveSubfield
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Module (candidateGenusFieldBase hd) F := Algebra.toModule

/-- Canonical ring-of-integers algebra over `candidateGenusFieldBase hd`. -/
local instance instAlgebraRingOfIntegersSqrtNegFive
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Algebra (𝓞 (candidateGenusFieldBase hd)) (𝓞 F) :=
  NumberField.inst_ringOfIntegersAlgebra (candidateGenusFieldBase hd) F

/-- Canonical ring-of-integers module over `candidateGenusFieldBase hd`. -/
local instance instModuleRingOfIntegersSqrtNegFive
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Module (𝓞 (candidateGenusFieldBase hd)) (𝓞 F) := Algebra.toModule

/-- Torsion-freeness of `𝓞 F` over `𝓞 (candidateGenusFieldBase hd)`. -/
local instance instIsTorsionFreeRingOfIntegersSqrtNegFive
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Module.IsTorsionFree (𝓞 (candidateGenusFieldBase hd)) (𝓞 F) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r _ hrm ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at hrm
    refine hrm.imp (fun hr ↦ RingOfIntegers.coe_injective ?_) id
    apply (algebraMap (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))).injective
    rw [map_zero, map_zero]
    exact congrArg (fun z : 𝓞 F ↦ ((z : F) :
      SeparableClosure (candidateGenusFieldBase hd))) hr

/-- **Nontrivial capitulation order over `ℚ(√-5)`**: for `K = candidateGenusFieldBase hd`
(`hd : Squarefree (-5 : ℤ)`), `ker(Cl(𝓞 K) → Cl(𝓞 (hilbertClassField K)))` has cardinality `2`. -/
theorem natCard_ker_extendedHom_sqrt_neg_five :
    Nat.card (ClassGroup.extendedHom (𝓞 (candidateGenusFieldBase hd))
      (𝓞 (hilbertClassField (candidateGenusFieldBase hd)))).ker = 2 := by
  rw [ker_extendedHom_hilbertClassField_eq_top (candidateGenusFieldBase hd), Subgroup.card_top,
    Nat.card_eq_fintype_card]
  exact NumberField.classNumber_candidateGenusFieldBase_neg_five hd

/-- **Positive `[Nontrivial]` capitulation witness over `ℚ(√-5)`**: the capitulation kernel of
`candidateGenusFieldBase hd` into its Hilbert class field is nontrivial. -/
theorem nontrivial_ker_extendedHom_sqrt_neg_five :
    Nontrivial (ClassGroup.extendedHom (𝓞 (candidateGenusFieldBase hd))
      (𝓞 (hilbertClassField (candidateGenusFieldBase hd)))).ker :=
  Finite.one_lt_card_iff_nontrivial.mp
    (by rw [natCard_ker_extendedHom_sqrt_neg_five hd]; decide)

end SqrtNegFive

/-- **Negative capitulation witness over `ℚ`**: the capitulation kernel of `ℚ` into its Hilbert
class field is a subsingleton. -/
theorem subsingleton_ker_extendedHom_rat :
    Subsingleton (ClassGroup.extendedHom (𝓞 ℚ) (𝓞 (hilbertClassField ℚ))).ker :=
  let _ := NumberField.subsingleton_classGroup_rat
  inferInstance

/-- **Negative capitulation witness over `ℚ` (cardinality form)**: the capitulation kernel of `ℚ`
into its Hilbert class field has cardinality `1`. -/
theorem natCard_ker_extendedHom_rat :
    Nat.card (ClassGroup.extendedHom (𝓞 ℚ) (𝓞 (hilbertClassField ℚ))).ker = 1 := by
  have := subsingleton_ker_extendedHom_rat
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

end CapitulationWitnesses

end ClassFieldTheory
