/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# Primitive ray-class Gauss sums over number fields

This file develops the finite-ring multiplicative and trace-dual additive characters attached to a
primitive ray class character `χ : PrimitiveRayClassCharacter K` of a number field `K`, defines
its Gauss sum `rayClassGaussSum χ y hy`, and establishes its core arithmetic and Fourier-analytic
properties needed for Hecke's functional equation.

## Main definitions

* `TauCeti.LFunctions.finiteUnitChar`: the character `(𝓞 K ⧸ 𝔪.finitePart)ˣ →* ℂˣ` extracted from
  a ray class character `χ : RayClassCharacter 𝔪`.
* `TauCeti.LFunctions.finiteMulChar`: the `MulChar (𝓞 K ⧸ 𝔪.finitePart) ℂ` extending
  `finiteUnitChar χ` by zero on non-units.
* `TauCeti.LFunctions.infiniteSignChar`: the sign character `(𝔪.infinitePart → ℤˣ) →* ℂˣ`
  extracted from `χ : RayClassCharacter 𝔪`.
* `TauCeti.LFunctions.dualSubmodule`, `TauCeti.LFunctions.invDifferentSubmodule`,
  `TauCeti.LFunctions.traceAddChar`, and `TauCeti.LFunctions.dualQuotientEquivAddChar`: the
  additive character `x ↦ exp(2πi Tr_{K/ℚ}(x y))` on `𝓞 K ⧸ 𝔣` and the resulting isomorphism
  `(𝔣⁻¹ 𝔇⁻¹) / 𝔇⁻¹ ≃+ AddChar (𝓞 K ⧸ 𝔣) ℂ`.
* `TauCeti.LFunctions.rayClassGaussSum`: the ray-class Gauss sum `τ(χ, y)` of a primitive ray class
  character `χ : PrimitiveRayClassCharacter K`.

## Main results

* `TauCeti.LFunctions.infiniteSignChar_mulSingle_neg_one`,
  `TauCeti.LFunctions.finiteUnitChar_neg_one_of_primitive`, and
  `TauCeti.LFunctions.exists_ker_finiteUnitsMap_finiteUnitChar_ne_one`: primitivity at both the
  infinite and finite places of the conductor.
* `TauCeti.LFunctions.exists_isPrimitive_traceAddChar`,
  `TauCeti.LFunctions.isPrimitive_traceAddChar_iff_forall_dvd`, and
  `TauCeti.LFunctions.isPrimitive_traceAddChar_iff_coprime`: existence and characterization of
  primitive trace-dual additive characters modulo `𝔣`.
* `TauCeti.LFunctions.rayClassGaussSum_eq_zero_of_not_isPrimitive` and
  `TauCeti.LFunctions.rayClassGaussSum_mul`: vanishing at imprimitive additive characters and full
  separability `τ(χ, b y) = χ_f⁻¹(b) τ(χ, y)` for all `b : 𝓞 K`.
* `TauCeti.LFunctions.norm_rayClassGaussSum_sq`, `TauCeti.LFunctions.norm_rayClassGaussSum`,
  `TauCeti.LFunctions.rayClassGaussSum_ne_zero`, and
  `TauCeti.LFunctions.finiteMulChar_mk_eq_fourierInversion`: exact Parseval norm
  `‖τ(χ, y₀)‖ = √(Ideal.absNorm χ.conductor.finitePart)` and exact finite-ring Fourier inversion.
* `TauCeti.LFunctions.conj_rayClassGaussSum_eq_neg_one_pow` and
  `TauCeti.LFunctions.rayClassGaussSum_mul_inv`: conjugation and inversion identities relating
  `τ(χ, y)` and `τ(χ⁻¹, y)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6–7.
-/

public section
noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### Finite-part multiplicative character and infinite-part sign character -/

section FiniteInfiniteChars

variable {𝔪 𝔫 : Modulus K}

/-- The finite-part unit character `(𝓞 K ⧸ 𝔪.finitePart)ˣ →* ℂˣ` extracted from a ray class
character `χ` via `residueSignRayClass 𝔪 (u, 1)`. -/
def finiteUnitChar (χ : RayClassCharacter 𝔪) : (𝓞 K ⧸ 𝔪.finitePart)ˣ →* ℂˣ :=
  χ.comp ((residueSignRayClass 𝔪).comp (MonoidHom.inl _ _))

@[simp] theorem finiteUnitChar_apply (χ : RayClassCharacter 𝔪) (u : (𝓞 K ⧸ 𝔪.finitePart)ˣ) :
    finiteUnitChar χ u = χ (residueSignRayClass 𝔪 (u, 1)) := by simp [finiteUnitChar]

@[simp] theorem finiteUnitChar_one : finiteUnitChar (1 : RayClassCharacter 𝔪) = 1 := by ext u; simp

@[simp] theorem finiteUnitChar_mul (χ ψ : RayClassCharacter 𝔪) :
    finiteUnitChar (χ * ψ) = finiteUnitChar χ * finiteUnitChar ψ := by ext u; simp

@[simp] theorem finiteUnitChar_inv (χ : RayClassCharacter 𝔪) :
    finiteUnitChar χ⁻¹ = (finiteUnitChar χ)⁻¹ := by ext u; simp

/-- The finite-part multiplicative character `MulChar (𝓞 K ⧸ 𝔪.finitePart) ℂ` obtained by extending
`finiteUnitChar χ` by zero on non-units. -/
def finiteMulChar (χ : RayClassCharacter 𝔪) : MulChar (𝓞 K ⧸ 𝔪.finitePart) ℂ :=
  MulChar.ofUnitHom (finiteUnitChar χ)

@[simp] theorem finiteMulChar_coe_unit (χ : RayClassCharacter 𝔪) (u : (𝓞 K ⧸ 𝔪.finitePart)ˣ) :
    finiteMulChar χ (u : 𝓞 K ⧸ 𝔪.finitePart) = (finiteUnitChar χ u : ℂ) := by
  rw [finiteMulChar, MulChar.ofUnitHom_coe]

@[simp] theorem finiteMulChar_one : finiteMulChar (1 : RayClassCharacter 𝔪) = 1 := by ext u; simp

@[simp] theorem finiteMulChar_mul (χ ψ : RayClassCharacter 𝔪) :
    finiteMulChar (χ * ψ) = finiteMulChar χ * finiteMulChar ψ := by ext u; simp

@[simp] theorem finiteMulChar_inv (χ : RayClassCharacter 𝔪) :
    finiteMulChar χ⁻¹ = (finiteMulChar χ)⁻¹ := by
  ext u
  rw [finiteMulChar_coe_unit, finiteUnitChar_inv, MonoidHom.inv_apply,
    Units.val_inv_eq_inv_val, MulChar.inv_apply, Ring.inverse_unit, finiteMulChar_coe_unit,
    map_inv, Units.val_inv_eq_inv_val]

/-- The infinite-part sign character `(𝔪.infinitePart → ℤˣ) →* ℂˣ` extracted from a ray class
character `χ` via `residueSignRayClass 𝔪 (1, s)`. -/
def infiniteSignChar (χ : RayClassCharacter 𝔪) : (𝔪.infinitePart → ℤˣ) →* ℂˣ :=
  χ.comp ((residueSignRayClass 𝔪).comp (MonoidHom.inr _ _))

@[simp] theorem infiniteSignChar_apply (χ : RayClassCharacter 𝔪) (s : 𝔪.infinitePart → ℤˣ) :
    infiniteSignChar χ s = χ (residueSignRayClass 𝔪 (1, s)) := by simp [infiniteSignChar]

@[simp] theorem infiniteSignChar_one : infiniteSignChar (1 : RayClassCharacter 𝔪) = 1 := by
  ext s; simp

@[simp] theorem infiniteSignChar_mul (χ ψ : RayClassCharacter 𝔪) :
    infiniteSignChar (χ * ψ) = infiniteSignChar χ * infiniteSignChar ψ := by ext s; simp

@[simp] theorem infiniteSignChar_inv (χ : RayClassCharacter 𝔪) :
    infiniteSignChar χ⁻¹ = (infiniteSignChar χ)⁻¹ := by ext s; simp

/-- On a principal ray class, a ray class character splits as the product of its finite-part
character and its infinite-part sign character. -/
theorem apply_principalRayClass (χ : RayClassCharacter 𝔪) (x : primeToSubgroup 𝔪) :
    χ (principalRayClass 𝔪 x) =
      finiteUnitChar χ (residueHom 𝔪 x) * infiniteSignChar χ (modulusSignHom 𝔪 (x : Kˣ)) := by
  rw [← residueSignRayClass_residueSignHom]
  have hprod : residueSignHom 𝔪 x =
      (residueHom 𝔪 x, (1 : 𝔪.infinitePart → ℤˣ)) * (1, modulusSignHom 𝔪 (x : Kˣ)) := by
    ext <;> simp
  rw [hprod, map_mul, map_mul, finiteUnitChar_apply, infiniteSignChar_apply]

/-- On a global unit `u ∈ (𝓞 K)ˣ`, the finite and infinite characters cancel. -/
theorem finiteUnitChar_mul_infiniteSignChar_unit (χ : RayClassCharacter 𝔪) (u : (𝓞 K)ˣ) :
    finiteUnitChar χ (residueHom 𝔪 (unitsToPrimeToSubgroup 𝔪 u)) *
      infiniteSignChar χ (modulusSignHom 𝔪 (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) =
        1 := by
  have hker : unitsResidueSignHom 𝔪 u ∈ (residueSignRayClass 𝔪).ker := by
    rw [ker_residueSignRayClass]
    exact ⟨u, rfl⟩
  rw [MonoidHom.mem_ker, unitsResidueSignHom_apply, residueSignRayClass_residueSignHom] at hker
  have hval := congrArg χ hker
  rw [apply_principalRayClass, coe_unitsToPrimeToSubgroup, map_one] at hval
  exact hval

/-- The finite-part character at `-1` agrees with the infinite-part character at the all-minus-one
sign pattern. -/
theorem finiteUnitChar_neg_one (χ : RayClassCharacter 𝔪) :
    finiteUnitChar χ (-1) = infiniteSignChar χ (fun _ ↦ -1) := by
  have hker : unitsResidueSignHom 𝔪 (-1) ∈ (residueSignRayClass 𝔪).ker := by
    rw [ker_residueSignRayClass]
    exact ⟨-1, rfl⟩
  rw [MonoidHom.mem_ker, unitsResidueSignHom_neg_one] at hker
  have hmul : finiteUnitChar χ (-1) * infiniteSignChar χ (fun _ ↦ -1) = 1 := by
    rw [finiteUnitChar_apply, infiniteSignChar_apply, ← map_mul, ← map_mul]
    have hp : ((-1 : (𝓞 K ⧸ 𝔪.finitePart)ˣ), (1 : 𝔪.infinitePart → ℤˣ)) *
        (1, fun _ ↦ -1) = (-1, fun _ ↦ -1) := by ext <;> simp
    rw [hp, hker, map_one]
  have hsq : infiniteSignChar χ (fun _ ↦ -1) * infiniteSignChar χ (fun _ ↦ -1) = 1 := by
    rw [← map_mul]
    have h1 : (fun _ : 𝔪.infinitePart ↦ (-1 : ℤˣ)) * (fun _ ↦ -1) = 1 := by ext w; simp
    rw [h1, map_one]
  exact mul_right_cancel (hmul.trans hsq.symm)

/-- A nonzero algebraic integer `a : 𝓞 K` projects to a unit modulo `𝔪.finitePart` if and only if
the principal ideal `(a)` is coprime to `𝔪`. -/
theorem isUnit_mk_iff_isCoprimeTo (𝔪 : Modulus K) {a : 𝓞 K} (ha : a ≠ 0) :
    IsUnit (Ideal.Quotient.mk 𝔪.finitePart a) ↔ 𝔪.IsCoprimeTo (Ideal.span {a}) := by
  rw [Modulus.isCoprimeTo_iff_sup_eq_top, and_iff_right (Ideal.span_singleton_eq_bot.not.mpr ha)]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hsup ↦ ?_⟩
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (𝓞 K ⧸ 𝔪.finitePart)ˣ).val
    have hmem : b * a - 1 ∈ 𝔪.finitePart := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [map_sub, map_mul, map_one, hb, ← hu]; exact sub_eq_zero.mpr (Units.inv_mul u)
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [show x = (x * b) * a + x * (1 - b * a) by ring]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_left a (x * b))))
      (Submodule.mem_sup_right (𝔪.finitePart.mul_mem_left x
        (by simpa only [neg_sub] using 𝔪.finitePart.neg_mem hmem)))
  · obtain ⟨c, hc, d, hd, hcd⟩ :=
      Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ Ideal.span {a} ⊔ 𝔪.finitePart)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk 𝔪.finitePart b, sub_eq_zero.mp ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪.finitePart), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [show a * b - 1 = -d by linear_combination hcd]; exact 𝔪.finitePart.neg_mem hd)

/-- Evaluation of a ray class character on a principal integral ideal `(a)` prime to `𝔪`. -/
theorem onIdeals_span_singleton (χ : RayClassCharacter 𝔪) {a : 𝓞 K}
    (ha : Ideal.span {a} ∈ integralIdealsPrimeTo 𝔪) (ha0 : (a : K) ≠ 0)
    (u : (𝓞 K ⧸ 𝔪.finitePart)ˣ)
    (hu : (u : 𝓞 K ⧸ 𝔪.finitePart) = Ideal.Quotient.mk 𝔪.finitePart a) :
    χ.onIdeals ⟨Ideal.span {a}, ha⟩ =
      finiteUnitChar χ u * infiniteSignChar χ (modulusSignHom 𝔪 (Units.mk0 (a : K) ha0)) := by
  obtain ⟨x, hxa, hcl⟩ := exists_idealClass_eq_principalRayClass (J := ⟨Ideal.span {a}, ha⟩) rfl
  rw [RayClassCharacter.onIdeals_apply, hcl, apply_principalRayClass]
  have hx_eq : (x : Kˣ) = Units.mk0 (a : K) ha0 := Units.ext hxa
  have hres : residueHom 𝔪 x = u := Units.ext <| by
    rw [coe_residueHom, hu, residue_eq (a := a) (b := 1) x (by simp) (by simpa using hxa.symm)]
  rw [hres, hx_eq]

/-- For every nonzero `a : 𝓞 K`, the multiplicative ideal weight of `χ` at `(a)` equals the finite
multiplicative character at `a mod 𝔪.finitePart` times the infinite sign character of `a`. -/
theorem toMultiplicativeIdealWeight_span_singleton (χ : RayClassCharacter 𝔪) {a : 𝓞 K}
    (ha : a ≠ 0) :
    χ.toMultiplicativeIdealWeight (Ideal.span {a}) =
      finiteMulChar χ (Ideal.Quotient.mk 𝔪.finitePart a) *
        (infiniteSignChar χ
          (modulusSignHom 𝔪 (Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha))) : ℂ) := by
  let ax : Kˣ := Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  by_cases hcop : 𝔪.IsCoprimeTo (Ideal.span {a})
  · have hprime : Ideal.IsPrimeTo (Ideal.span {a}) (𝔪.support : Set _) :=
      Ideal.isPrimeTo_iff.mpr (Modulus.isCoprimeTo_iff.mp hcop)
    have hunit : IsUnit (Ideal.Quotient.mk 𝔪.finitePart a) :=
      (isUnit_mk_iff_isCoprimeTo 𝔪 ha).mpr hcop
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo χ hprime]
    have heval := onIdeals_span_singleton χ (Modulus.mem_integralIdealsPrimeTo.mpr hcop)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha) hunit.unit hunit.unit_spec
    have hcast :
        ((χ.onIdeals ⟨Ideal.span {a}, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩ : ℂˣ) : ℂ) =
          (finiteUnitChar χ hunit.unit : ℂ) * (infiniteSignChar χ (modulusSignHom 𝔪 ax) : ℂ) := by
      exact_mod_cast heval
    rw [hcast, ← finiteMulChar_coe_unit, hunit.unit_spec]
  · have hnotprime : ¬ Ideal.IsPrimeTo (Ideal.span {a}) (𝔪.support : Set _) :=
      fun h ↦ hcop (Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h))
    have hnonunit : ¬ IsUnit (Ideal.Quotient.mk 𝔪.finitePart a) :=
      mt (isUnit_mk_iff_isCoprimeTo 𝔪 ha).mp hcop
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo χ hnotprime,
      MulChar.map_nonunit _ hnonunit, zero_mul]

/-- Unitary ideal weight form of `toMultiplicativeIdealWeight_span_singleton`. -/
theorem toUnitaryIdealWeight_span_singleton (χ : RayClassCharacter 𝔪) {a : 𝓞 K} (ha : a ≠ 0) :
    χ.toUnitaryIdealWeight.val (Ideal.span {a}) =
      finiteMulChar χ (Ideal.Quotient.mk 𝔪.finitePart a) *
        (infiniteSignChar χ
          (modulusSignHom 𝔪 (Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha))) : ℂ) := by
  rw [RayClassCharacter.val_toUnitaryIdealWeight]
  exact toMultiplicativeIdealWeight_span_singleton χ ha

end FiniteInfiniteChars

/-! ### Primitivity of the finite and infinite characters -/

section Primitivity

variable {𝔪 𝔫 : Modulus K}

/-- When `𝔫 ∣ 𝔪` have the same infinite part, the kernel of `classMap h : RayClassGroup 𝔪 →*
RayClassGroup 𝔫` consists exactly of the classes `residueSignRayClass 𝔪 (u, 1)` where
`finiteUnitsMap hfin u = 1`. -/
theorem classMap_eq_one_iff_of_infinitePart_eq (h : 𝔫 ∣ 𝔪)
    (hinf : 𝔫.infinitePart = 𝔪.infinitePart) (c : RayClassGroup 𝔪) :
    classMap h c = 1 ↔
      ∃ u : (𝓞 K ⧸ 𝔪.finitePart)ˣ,
        finiteUnitsMap (Modulus.dvd_iff.mp h).1 u = 1 ∧ residueSignRayClass 𝔪 (u, 1) = c := by
  have hfin : 𝔫.finitePart ∣ 𝔪.finitePart := (Modulus.dvd_iff.mp h).1
  constructor
  · intro hc
    obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔪 c
    rw [classMap_rayClassMk, rayClassMk_eq_one_iff, mem_ray_iff] at hc
    obtain ⟨x, hx, hxI⟩ := hc
    rw [NumberFieldArithmetic.coe_idealsAwayInclusion] at hxI
    have hxm : x ∈ primeToSubgroup 𝔪 :=
      NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mp (hxI ▸ I.property)
    have hsign : modulusSignHom 𝔪 x = 1 :=
      (modulusSignHom_eq_one_iff x).mpr fun w hw ↦ hx.pos (hinf ▸ hw)
    have hres : finiteUnitsMap hfin (residueHom 𝔪 ⟨x, hxm⟩) = 1 := by
      rw [finiteUnitsMap_residueHom]
      exact residueHom_eq_one_of_mem_congruenceSubgroup (mem_congruenceSubgroup.mpr hx)
    refine ⟨residueHom 𝔪 ⟨x, hxm⟩, hres, ?_⟩
    have hI : NumberFieldArithmetic.principalIdealAway K 𝔪.support ⟨x, hxm⟩ = I :=
      Subtype.ext (Units.ext (by rw [NumberFieldArithmetic.coe_principalIdealAway, hxI]))
    rw [← hI, ← principalRayClass_apply, ← residueSignRayClass_residueSignHom]
    exact congrArg _ (Prod.ext (by simp) (by simp [hsign]))
  · rintro ⟨u, hu, rfl⟩
    rw [classMap_residueSignRayClass, hu]
    have h1 : (fun w : 𝔫.infinitePart ↦ (1 : 𝔪.infinitePart → ℤˣ)
        ⟨w.val, (Modulus.dvd_iff.mp h).2 w.property⟩) = 1 := rfl
    rw [h1, Prod.mk_one_one, map_one]

/-- When `𝔫 ∣ 𝔪` have the same infinite part, a ray class character `η` of `𝔪` is induced from `𝔫`
if and only if `finiteUnitChar η` vanishes on the kernel of `finiteUnitsMap`. -/
theorem exists_induced_eq_iff_of_infinitePart_eq (h : 𝔫 ∣ 𝔪)
    (hinf : 𝔫.infinitePart = 𝔪.infinitePart) (η : RayClassCharacter 𝔪) :
    (∃ ψ : RayClassCharacter 𝔫, ψ.induced h = η) ↔
      ∀ u : (𝓞 K ⧸ 𝔪.finitePart)ˣ,
        finiteUnitsMap (Modulus.dvd_iff.mp h).1 u = 1 → finiteUnitChar η u = 1 := by
  constructor
  · rintro ⟨ψ, rfl⟩ u hu
    rw [finiteUnitChar_apply, RayClassCharacter.induced_apply,
      (classMap_eq_one_iff_of_infinitePart_eq h hinf _).mpr ⟨u, hu, rfl⟩, map_one]
  · intro hη
    have hker : (classMap h).ker ≤ η.ker := fun c hc ↦ by
      obtain ⟨u, hu, rfl⟩ := (classMap_eq_one_iff_of_infinitePart_eq h hinf c).mp hc
      exact hη u hu
    refine ⟨MonoidHom.liftOfSurjective (classMap h) (classMap_surjective h) ⟨η, hker⟩,
      MonoidHom.ext fun c ↦ ?_⟩
    rw [RayClassCharacter.induced_apply, MonoidHom.liftOfRightInverse_comp_apply]

/-- A primitive ray class character is genuinely odd at every real place in its conductor. -/
theorem infiniteSignChar_mulSingle_neg_one (χ : PrimitiveRayClassCharacter K)
    [DecidableEq χ.conductor.infinitePart] (w : χ.conductor.infinitePart) :
    infiniteSignChar χ.character (Pi.mulSingle w (-1)) = -1 := by
  classical
  let 𝔪 := χ.conductor
  let 𝔫 : Modulus K := ⟨𝔪.finitePart, 𝔪.finitePart_ne_bot, 𝔪.infinitePart.erase w.val⟩
  have hdvd : 𝔫 ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨dvd_rfl, Finset.erase_subset _ _⟩
  have hne : 𝔫 ≠ 𝔪 := fun heq ↦
    Finset.notMem_erase w.val 𝔪.infinitePart (show w.val ∈ 𝔫.infinitePart from heq ▸ w.property)
  have hnot : ¬ ∃ ψ : RayClassCharacter 𝔫, ψ.induced hdvd = χ.character := fun ⟨ψ, hψ⟩ ↦
    hne ((RayClassCharacter.isPrimitive_iff χ.character).mp χ.isPrimitive 𝔫 hdvd ψ hψ)
  rw [RayClassCharacter.exists_induced_eq_iff_of_finitePart_eq hdvd rfl] at hnot
  push Not at hnot; obtain ⟨s, hs, hsne⟩ := hnot
  have hsw : s w = -1 := by
    rcases Int.units_eq_one_or (s w) with h1 | hm1
    · exfalso
      have hs1 : s = 1 := funext fun w' ↦ if hw' : w' = w then hw' ▸ h1 else
        hs w' (Finset.mem_erase.mpr ⟨fun hval ↦ hw' (Subtype.ext hval), w'.property⟩)
      rw [hs1, Prod.mk_one_one, map_one, map_one] at hsne; exact hsne rfl
    · exact hm1
  have hs_eq : s = Pi.mulSingle w (-1) := funext fun w' ↦ by
    by_cases hw' : w' = w
    · subst hw'; simp [hsw]
    · rw [Pi.mulSingle_eq_of_ne hw']
      exact hs w' (Finset.mem_erase.mpr ⟨fun hval ↦ hw' (Subtype.ext hval), w'.property⟩)
  have hne1 : infiniteSignChar χ.character (Pi.mulSingle w (-1)) ≠ 1 := by
    rw [infiniteSignChar_apply, ← hs_eq]; exact hsne
  have hsq : (infiniteSignChar χ.character (Pi.mulSingle w (-1)) : ℂ) ^ 2 = 1 := by
    have h2 : (Pi.mulSingle w (-1) : χ.conductor.infinitePart → ℤˣ) ^ 2 = 1 := funext fun w' ↦
      if hw' : w' = w then by subst hw'; simp else by simp [Pi.mulSingle_eq_of_ne hw']
    have hu : (infiniteSignChar χ.character (Pi.mulSingle w (-1))) ^ 2 = 1 := by
      rw [← map_pow, h2, map_one]
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact absurd (Units.ext h1) hne1
  · exact Units.ext hm1

/-- For a primitive ray class character, the infinite-part sign character is the product of the
signs at all real places dividing the conductor. -/
theorem infiniteSignChar_eq_prod (χ : PrimitiveRayClassCharacter K)
    (s : χ.conductor.infinitePart → ℤˣ) :
    (infiniteSignChar χ.character s : ℂ) =
      ∏ w : χ.conductor.infinitePart, ((s w : ℤ) : ℂ) := by
  classical
  have hs : s = ∏ w : χ.conductor.infinitePart, Pi.mulSingle w (s w) := funext fun w' ↦ by
    simp [Finset.prod_apply, Pi.mulSingle_apply]
  conv_lhs => rw [hs, map_prod]
  push_cast
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rcases Int.units_eq_one_or (s w) with h1 | hm1
  · rw [h1, Pi.mulSingle_one, map_one]; simp
  · rw [hm1, infiniteSignChar_mulSingle_neg_one]; simp

/-- Parity of the finite-part unit character of a primitive ray class character:
`χ_f(-1) = (-1)^{#𝔪_∞}`. -/
theorem finiteUnitChar_neg_one_of_primitive (χ : PrimitiveRayClassCharacter K) :
    (finiteUnitChar χ.character (-1) : ℂ) = (-1 : ℂ) ^ χ.conductor.infinitePart.card := by
  rw [finiteUnitChar_neg_one, infiniteSignChar_eq_prod]
  simp

/-- Parity of `finiteMulChar` at `-1` for a primitive ray class character. -/
theorem finiteMulChar_neg_one_of_primitive (χ : PrimitiveRayClassCharacter K) :
    finiteMulChar χ.character (-1) = (-1 : ℂ) ^ χ.conductor.infinitePart.card := by
  have hneg : (-1 : 𝓞 K ⧸ χ.conductor.finitePart) =
      ((-1 : (𝓞 K ⧸ χ.conductor.finitePart)ˣ) : 𝓞 K ⧸ χ.conductor.finitePart) := by simp
  rw [hneg, finiteMulChar_coe_unit, finiteUnitChar_neg_one_of_primitive]

/-- Primitivity of `finiteUnitChar χ.character`: for every proper ideal divisor `𝔣' ∣ 𝔣`
(`𝔣' ≠ 𝔣`), there is a unit `u ∈ (𝓞 K ⧸ 𝔣)ˣ` reducing to `1` modulo `𝔣'` with
`finiteUnitChar χ.character u ≠ 1`. -/
theorem exists_ker_finiteUnitsMap_finiteUnitChar_ne_one (χ : PrimitiveRayClassCharacter K)
    {𝔣' : Ideal (𝓞 K)} (hdvd : 𝔣' ∣ χ.conductor.finitePart)
    (hne : 𝔣' ≠ χ.conductor.finitePart) :
    ∃ u : (𝓞 K ⧸ χ.conductor.finitePart)ˣ,
      Units.map (Ideal.Quotient.factor (Ideal.le_of_dvd hdvd)).toMonoidHom u = 1 ∧
        finiteUnitChar χ.character u ≠ 1 := by
  have h𝔣'_ne : 𝔣' ≠ ⊥ := fun hbot ↦
    χ.conductor.finitePart_ne_bot (le_bot_iff.mp (hbot ▸ Ideal.le_of_dvd hdvd))
  let 𝔫 : Modulus K := ⟨𝔣', h𝔣'_ne, χ.conductor.infinitePart⟩
  have h𝔫 : 𝔫 ∣ χ.conductor := Modulus.dvd_iff.mpr ⟨hdvd, Finset.Subset.refl _⟩
  have h𝔫_ne : 𝔫 ≠ χ.conductor := fun heq ↦ hne (congrArg Modulus.finitePart heq)
  have hnot : ¬ ∃ ψ : RayClassCharacter 𝔫, ψ.induced h𝔫 = χ.character := by
    rintro ⟨ψ, hψ⟩
    exact h𝔫_ne ((RayClassCharacter.isPrimitive_iff χ.character).mp χ.isPrimitive 𝔫 h𝔫 ψ hψ)
  rw [exists_induced_eq_iff_of_infinitePart_eq h𝔫 rfl] at hnot
  push Not at hnot
  obtain ⟨u, hu1, hu2⟩ := hnot
  refine ⟨u, Units.ext ?_, hu2⟩
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← coe_finiteUnitsMap (Modulus.dvd_iff.mp h𝔫).1 u, hu1, Units.val_one]

end Primitivity

/-! ### Additive characters on `𝓞 K ⧸ 𝔣` via the trace dual -/

section TraceAddChar

/-- The `𝓞 K`-submodule of `K` given by `FractionalIdeal.dual ℤ ℚ 𝔣`. -/
abbrev dualSubmodule (𝔣 : Ideal (𝓞 K)) : Submodule (𝓞 K) K :=
  (FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)

/-- The inverse different viewed as a submodule of `dualSubmodule 𝔣`. -/
abbrev invDifferentSubmodule (𝔣 : Ideal (𝓞 K)) : Submodule (𝓞 K) (dualSubmodule 𝔣) :=
  (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).comap
    (dualSubmodule 𝔣).subtype

private theorem exp_two_pi_I_rat_eq_one_iff (q : ℚ) :
    Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) = 1 ↔ ∃ n : ℤ, q = n := by
  rw [Complex.exp_eq_one_iff]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hcast : (q : ℂ) = (n : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hn)
    exact_mod_cast hcast
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- Negation preserves membership in `FractionalIdeal.dual ℤ ℚ 𝔣`. -/
theorem neg_mem_dual {𝔣 : Ideal (𝓞 K)} {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    -y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) :=
  FractionalIdeal.mem_coeToSubmodule.mp
    ((dualSubmodule 𝔣).neg_mem (FractionalIdeal.mem_coeToSubmodule.mpr hy))

/-- Addition preserves membership in `FractionalIdeal.dual ℤ ℚ 𝔣`. -/
theorem add_mem_dual {𝔣 : Ideal (𝓞 K)} {y₁ y₂ : K}
    (hy₁ : y₁ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K))
    (hy₂ : y₂ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    y₁ + y₂ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) :=
  FractionalIdeal.mem_coeToSubmodule.mp
    ((dualSubmodule 𝔣).add_mem (FractionalIdeal.mem_coeToSubmodule.mpr hy₁)
      (FractionalIdeal.mem_coeToSubmodule.mpr hy₂))

/-- Subtraction preserves membership in `FractionalIdeal.dual ℤ ℚ 𝔣`. -/
theorem sub_mem_dual {𝔣 : Ideal (𝓞 K)} {y₁ y₂ : K}
    (hy₁ : y₁ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K))
    (hy₂ : y₂ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    y₁ - y₂ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) :=
  FractionalIdeal.mem_coeToSubmodule.mp
    ((dualSubmodule 𝔣).sub_mem (FractionalIdeal.mem_coeToSubmodule.mpr hy₁)
      (FractionalIdeal.mem_coeToSubmodule.mpr hy₂))

/-- Scaling by an algebraic integer preserves membership in `FractionalIdeal.dual ℤ ℚ 𝔣`. -/
theorem algebraMap_mul_mem_dual {𝔣 : Ideal (𝓞 K)} {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) (a : 𝓞 K) :
    algebraMap (𝓞 K) K a * y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) :=
  FractionalIdeal.mem_coeToSubmodule.mp (by
    simpa only [Algebra.smul_def] using
      (dualSubmodule 𝔣).smul_mem a (FractionalIdeal.mem_coeToSubmodule.mpr hy))

/-- If `y ∈ FractionalIdeal.dual ℤ ℚ 𝔣` and `x ∈ 𝔣`, then `Tr_{K/ℚ}(x y) ∈ ℤ`. -/
theorem trace_mul_mem_int_of_mem_dual {𝔣 : Ideal (𝓞 K)} {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) {x : 𝓞 K} (hx : x ∈ 𝔣) :
    ∃ n : ℤ, Algebra.trace ℚ K (algebraMap (𝓞 K) K x * y) = n := by
  by_cases h𝔣 : 𝔣 = ⊥
  · subst h𝔣; rw [Ideal.mem_bot] at hx; subst hx; exact ⟨0, by simp⟩
  · rw [FractionalIdeal.mem_dual (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣)] at hy
    obtain ⟨n, hn⟩ := hy (algebraMap (𝓞 K) K x) (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hx)
    exact ⟨n, by simpa [Algebra.traceForm_apply, mul_comm] using hn.symm⟩

/-- The additive character `x ↦ exp(2πi Tr_{K/ℚ}(x y))` on `𝓞 K ⧸ 𝔣` associated to
`y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)`. -/
def traceAddChar (𝔣 : Ideal (𝓞 K)) (y : K)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    AddChar (𝓞 K ⧸ 𝔣) ℂ where
  toFun x := Quotient.liftOn' x
    (fun r : 𝓞 K ↦ Complex.exp (2 * Real.pi * Complex.I *
      (Algebra.trace ℚ K (algebraMap (𝓞 K) K r * y) : ℂ)))
    (fun r₁ r₂ hr ↦ by
      obtain ⟨n, hn⟩ := trace_mul_mem_int_of_mem_dual hy
        ((QuotientAddGroup.leftRel_apply (s := 𝔣.toAddSubgroup)).mp hr)
      have htr : Algebra.trace ℚ K (algebraMap (𝓞 K) K r₂ * y) =
          Algebra.trace ℚ K (algebraMap (𝓞 K) K r₁ * y) + n := by
        rw [map_add, map_neg, add_mul, neg_mul, map_add, map_neg] at hn; linarith
      rw [htr]; push_cast; rw [mul_add, Complex.exp_add,
        show (2 * Real.pi * Complex.I * (n : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one])
  map_zero_eq_one' := by
    change Complex.exp (2 * Real.pi * Complex.I *
      (Algebra.trace ℚ K (algebraMap (𝓞 K) K 0 * y) : ℂ)) = 1; simp
  map_add_eq_mul' a b := Quotient.inductionOn₂ a b fun r₁ r₂ ↦ by
    change Complex.exp (_ * (Algebra.trace ℚ K (algebraMap (𝓞 K) K (r₁ + r₂) * y) : ℂ)) =
      Complex.exp (_ * (Algebra.trace ℚ K (algebraMap (𝓞 K) K r₁ * y) : ℂ)) *
      Complex.exp (_ * (Algebra.trace ℚ K (algebraMap (𝓞 K) K r₂ * y) : ℂ))
    rw [map_add, add_mul, map_add]; push_cast; rw [mul_add, Complex.exp_add]

@[simp] theorem traceAddChar_mk (𝔣 : Ideal (𝓞 K)) (y : K)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) (r : 𝓞 K) :
    traceAddChar 𝔣 y hy (Ideal.Quotient.mk 𝔣 r) =
      Complex.exp (2 * Real.pi * Complex.I *
        (Algebra.trace ℚ K (algebraMap (𝓞 K) K r * y) : ℂ)) := by rw [traceAddChar]; rfl

/-- `traceAddChar 𝔣 y hy` is trivial if and only if `y` lies in the inverse different `𝔇⁻¹`. -/
theorem traceAddChar_eq_one_iff {𝔣 : Ideal (𝓞 K)} {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    traceAddChar 𝔣 y hy = 1 ↔ y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [AddChar.eq_one_iff, FractionalIdeal.mem_dual one_ne_zero]
  refine ⟨fun h a ha ↦ ?_, fun h x ↦ ?_⟩
  · rw [FractionalIdeal.mem_one_iff] at ha; obtain ⟨r, rfl⟩ := ha
    obtain ⟨n, hn⟩ := (exp_two_pi_I_rat_eq_one_iff _).mp (traceAddChar_mk 𝔣 y hy r ▸ h _)
    exact ⟨n, by simpa [Algebra.traceForm_apply, mul_comm] using hn.symm⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [traceAddChar_mk, exp_two_pi_I_rat_eq_one_iff]
    obtain ⟨n, hn⟩ := h _ (by rw [FractionalIdeal.mem_one_iff]; exact ⟨r, rfl⟩)
    exact ⟨n, by simpa [Algebra.traceForm_apply, mul_comm] using hn.symm⟩

/-- Addition in the trace dual corresponds to multiplication of additive characters. -/
theorem traceAddChar_add {𝔣 : Ideal (𝓞 K)} {y₁ y₂ : K}
    (hy₁ : y₁ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K))
    (hy₂ : y₂ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    traceAddChar 𝔣 (y₁ + y₂) (add_mem_dual hy₁ hy₂) =
      traceAddChar 𝔣 y₁ hy₁ * traceAddChar 𝔣 y₂ hy₂ := by
  ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change traceAddChar 𝔣 (y₁ + y₂) (add_mem_dual hy₁ hy₂) (Ideal.Quotient.mk 𝔣 r) =
    traceAddChar 𝔣 y₁ hy₁ (Ideal.Quotient.mk 𝔣 r) * traceAddChar 𝔣 y₂ hy₂ (Ideal.Quotient.mk 𝔣 r)
  simp only [traceAddChar_mk, mul_add, map_add]; push_cast; rw [mul_add, Complex.exp_add]

/-- Negation in the trace dual corresponds to inversion of the additive character. -/
theorem traceAddChar_neg {𝔣 : Ideal (𝓞 K)} {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    traceAddChar 𝔣 (-y) (neg_mem_dual hy) = (traceAddChar 𝔣 y hy)⁻¹ := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [AddChar.inv_apply, ← map_neg (Ideal.Quotient.mk 𝔣), traceAddChar_mk, traceAddChar_mk,
    map_neg, neg_mul, mul_neg]

/-- Two elements of `FractionalIdeal.dual ℤ ℚ 𝔣` induce the same additive character on `𝓞 K ⧸ 𝔣`
if and only if their difference lies in `FractionalIdeal.dual ℤ ℚ 1`. -/
theorem traceAddChar_eq_iff {𝔣 : Ideal (𝓞 K)} {y₁ y₂ : K}
    (hy₁ : y₁ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K))
    (hy₂ : y₂ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    traceAddChar 𝔣 y₁ hy₁ = traceAddChar 𝔣 y₂ hy₂ ↔
      y₁ - y₂ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  have hsub : traceAddChar 𝔣 (y₁ - y₂) (sub_mem_dual hy₁ hy₂) =
      traceAddChar 𝔣 y₁ hy₁ * (traceAddChar 𝔣 y₂ hy₂)⁻¹ := by
    rw [← traceAddChar_neg hy₂, ← traceAddChar_add hy₁ (neg_mem_dual hy₂)]
    congr 1
    exact sub_eq_add_neg y₁ y₂
  rw [← traceAddChar_eq_one_iff (sub_mem_dual hy₁ hy₂), hsub, mul_inv_eq_one]

/-- Multiplicative shift of `traceAddChar 𝔣 y hy` by `a mod 𝔣` corresponds to scaling `y` by `a`. -/
theorem traceAddChar_mulShift {𝔣 : Ideal (𝓞 K)} {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) (a : 𝓞 K) :
    (traceAddChar 𝔣 y hy).mulShift (Ideal.Quotient.mk 𝔣 a) =
      traceAddChar 𝔣 (algebraMap (𝓞 K) K a * y) (algebraMap_mul_mem_dual hy a) := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [AddChar.mulShift_apply, ← map_mul, traceAddChar_mk, traceAddChar_mk,
    map_mul (algebraMap (𝓞 K) K)]
  have hring : algebraMap (𝓞 K) K a * algebraMap (𝓞 K) K r * y =
      algebraMap (𝓞 K) K r * (algebraMap (𝓞 K) K a * y) := by ring
  rw [hring]

/-- For any nonzero ideal `𝔣` of `𝓞 K`, there exists `y₀ ∈ Kˣ` lying in `𝔣⁻¹ 𝔇⁻¹` such that
`(y₀) * 𝔣 * 𝔇` is an integral ideal coprime to `𝔣`. -/
theorem exists_dual_mul_coprime (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ (y₀ : Kˣ) (𝔟 : Ideal (𝓞 K)),
      𝔟 ≠ ⊥ ∧ 𝔟 ⊔ 𝔣 = ⊤ ∧
        (y₀ : K) ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) ∧
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
          (𝔟 : FractionalIdeal (𝓞 K)⁰ K) := by
  let 𝔪 : Modulus K := ⟨𝔣, h𝔣, ∅⟩
  let I : Ideal (𝓞 K) := 𝔣 * differentIdeal ℤ (𝓞 K)
  have hI_ne : I ≠ ⊥ := mul_ne_zero h𝔣 (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
  let Iu : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne)
  obtain ⟨c, hc⟩ := rayClassToClassGroup_surjective 𝔪 (ClassGroup.mk K Iu)
  obtain ⟨𝔟, rfl⟩ := idealClass_surjective 𝔪 c
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk] at hc
  obtain ⟨y₀, hy₀⟩ := (ClassGroup.mk_eq_one_iff_exists (K := K)).mp
    (show ClassGroup.mk K ((NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support 𝔟 :
      (FractionalIdeal (𝓞 K)⁰ K)ˣ) * Iu⁻¹) = 1 by rw [map_mul, map_inv, hc, mul_inv_cancel])
  have hspan_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) =
      ((𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    simpa [coe_toPrincipalIdeal, NumberFieldArithmetic.coe_integralIdealsAwayHom, Iu] using
      congrArg Units.val hy₀
  have hdual_eq : (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ =
      FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [show I = 𝔣 * differentIdeal ℤ (𝓞 K) from rfl, FractionalIdeal.coeIdeal_mul,
      coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), mul_inv, inv_inv, mul_comm,
      FractionalIdeal.dual_eq_mul_inv ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)]
  have hy₀_mem : (y₀ : K) ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← FractionalIdeal.spanSingleton_le_iff_mem, hspan_eq, hdual_eq]
    simpa only [one_mul] using mul_le_mul_left
      (FractionalIdeal.coeIdeal_le_one (I := (𝔟 : Ideal (𝓞 K)))) _
  have hmul_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
      ((𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [mul_assoc, ← FractionalIdeal.coeIdeal_mul, hspan_eq, mul_assoc,
      inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne), mul_one]
  obtain ⟨h𝔟_ne, h𝔟_sup⟩ :=
    Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.property)
  exact ⟨y₀, 𝔟.val, h𝔟_ne, h𝔟_sup, hy₀_mem, hmul_eq⟩

/-- If `y ∈ dual 𝔣` satisfies `(y) * 𝔣 * 𝔇 = 𝔟` for an integral ideal `𝔟` coprime to `𝔣`, then
`traceAddChar 𝔣 y hy` is a primitive additive character on `𝓞 K ⧸ 𝔣`. -/
theorem isPrimitive_traceAddChar_of_coprime {𝔣 : Ideal (𝓞 K)} {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) {𝔟 : Ideal (𝓞 K)}
    (hcop : 𝔟 ⊔ 𝔣 = ⊤)
    (heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ y * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = (𝔟 : FractionalIdeal (𝓞 K)⁰ K)) :
    (traceAddChar 𝔣 y hy).IsPrimitive := by
  intro a ha hshift
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [traceAddChar_mulShift, traceAddChar_eq_one_iff] at hshift
  have hle : (Ideal.span {r} * 𝔟 : Ideal (𝓞 K)) ≤ 𝔣 := by
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal (K := K), FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_span_singleton, ← heq]
    have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K r * y) ≤
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hshift
    have h2 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K r * y) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
      rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)]
      calc _ ≤ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    have h3 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K r) *
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ y * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
          (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)) =
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K r * y) *
          (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)) *
          (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰)]; ring
    rw [h3]; simpa only [one_mul] using mul_le_mul_left h2 (𝔣 : FractionalIdeal (𝓞 K)⁰ K)
  obtain ⟨b, hb, f, hf, hbf⟩ :=
    Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ 𝔟 ⊔ 𝔣)
  have hr : r ∈ 𝔣 := by
    rw [show r = r * b + r * f by linear_combination r * hbf.symm]
    exact 𝔣.add_mem (hle (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self r) hb))
      (𝔣.mul_mem_left r hf)
  exact ha (Ideal.Quotient.eq_zero_iff_mem.mpr hr)

/-- Every nonzero ideal `𝔣` of `𝓞 K` admits a primitive trace-dual additive character on
`𝓞 K ⧸ 𝔣`. -/
theorem exists_isPrimitive_traceAddChar (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ (y₀ : K) (hy₀ : y₀ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)),
      (traceAddChar 𝔣 y₀ hy₀).IsPrimitive := by
  obtain ⟨y₀, 𝔟, _, hcop, hy₀, heq⟩ := exists_dual_mul_coprime 𝔣 h𝔣
  exact ⟨y₀, hy₀, isPrimitive_traceAddChar_of_coprime hy₀ hcop heq⟩

/-- `traceAddChar 𝔣 y hy` is primitive if and only if `y` does not belong to
`FractionalIdeal.dual ℤ ℚ 𝔣'` for any proper divisor `𝔣' ∣ 𝔣`. -/
theorem isPrimitive_traceAddChar_iff_forall_dvd {𝔣 : Ideal (𝓞 K)} (h𝔣 : 𝔣 ≠ ⊥) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    (traceAddChar 𝔣 y hy).IsPrimitive ↔
      ∀ 𝔣' : Ideal (𝓞 K), 𝔣' ∣ 𝔣 →
        y ∈ FractionalIdeal.dual ℤ ℚ (𝔣' : FractionalIdeal (𝓞 K)⁰ K) → 𝔣' = 𝔣 := by
  refine ⟨fun hprim 𝔣' hdvd hy' ↦ le_antisymm (fun r hr ↦ ?_) (Ideal.le_of_dvd hdvd),
    fun hmin a ha hshift ↦ ?_⟩
  · by_contra hr_not
    apply hprim (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem] : Ideal.Quotient.mk 𝔣 r ≠ 0)
    rw [traceAddChar_mulShift, traceAddChar_eq_one_iff, FractionalIdeal.mem_dual one_ne_zero]
    intro a ha; rw [FractionalIdeal.mem_one_iff] at ha; obtain ⟨s, rfl⟩ := ha
    obtain ⟨n, hn⟩ := trace_mul_mem_int_of_mem_dual hy' (𝔣'.mul_mem_left s hr)
    have hring : algebraMap (𝓞 K) K r * y * algebraMap (𝓞 K) K s =
        algebraMap (𝓞 K) K (s * r) * y := by rw [map_mul]; ring
    exact ⟨n, by simpa only [Algebra.traceForm_apply, hring, eq_intCast] using hn.symm⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hr_not : r ∉ 𝔣 := fun hr ↦ ha (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
    rw [traceAddChar_mulShift, traceAddChar_eq_one_iff] at hshift
    let 𝔣' : Ideal (𝓞 K) := 𝔣 ⊔ Ideal.span {r}
    have hy' : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣' : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.mem_dual (FractionalIdeal.coeIdeal_ne_zero.mpr
        (ne_bot_of_le_ne_bot h𝔣 le_sup_left))]
      intro z hz; rw [FractionalIdeal.mem_coeIdeal] at hz; obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hc
      obtain ⟨n₁, hn₁⟩ := trace_mul_mem_int_of_mem_dual hy hf
      obtain ⟨n₂, hn₂⟩ := (FractionalIdeal.mem_dual one_ne_zero).mp hshift _
        (by rw [FractionalIdeal.mem_one_iff]; exact ⟨s, rfl⟩)
      refine ⟨n₁ + n₂, ?_⟩
      simp only [Algebra.traceForm_apply, map_add, map_mul] at hn₁ hn₂ ⊢
      have hcomm1 : Algebra.trace ℚ K (y * algebraMap (𝓞 K) K f) = (n₁ : ℚ) := by rwa [mul_comm]
      have hcomm2 :
          Algebra.trace ℚ K (y * (algebraMap (𝓞 K) K r * algebraMap (𝓞 K) K s)) = (n₂ : ℚ) := by
        rw [show y * (algebraMap (𝓞 K) K r * algebraMap (𝓞 K) K s) =
          algebraMap (𝓞 K) K r * y * algebraMap (𝓞 K) K s by ring]; simpa using hn₂.symm
      rw [hcomm1, hcomm2]; rfl
    exact hr_not ((hmin 𝔣' (Ideal.dvd_iff_le.mpr le_sup_left) hy') ▸
      Submodule.mem_sup_right (Ideal.mem_span_singleton_self r))

/-- `traceAddChar 𝔣 y hy` is primitive if and only if `(y) * 𝔣 * 𝔇` is an integral ideal coprime
to `𝔣`. -/
theorem isPrimitive_traceAddChar_iff_coprime {𝔣 : Ideal (𝓞 K)} (h𝔣 : 𝔣 ≠ ⊥) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    (traceAddChar 𝔣 y hy).IsPrimitive ↔
      ∃ 𝔟 : Ideal (𝓞 K), 𝔟 ⊔ 𝔣 = ⊤ ∧
        FractionalIdeal.spanSingleton (𝓞 K)⁰ y * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
          (𝔟 : FractionalIdeal (𝓞 K)⁰ K) := by
  refine ⟨fun hprim ↦ ?_, fun ⟨𝔟, hcop, heq⟩ ↦ isPrimitive_traceAddChar_of_coprime hy hcop heq⟩
  let D : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.dual ℤ ℚ 1
  let F : FractionalIdeal (𝓞 K)⁰ K := (𝔣 : FractionalIdeal (𝓞 K)⁰ K)
  let Y : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.spanSingleton (𝓞 K)⁰ y
  have hD_ne : D ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hF_ne : F ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣
  have hle1 : Y * F * (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    have hspan : Y ≤ D * F⁻¹ := by
      rw [← FractionalIdeal.dual_eq_mul_inv ℤ ℚ F]
      exact FractionalIdeal.spanSingleton_le_iff_mem.mpr hy
    rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)]
    calc Y * F * D⁻¹ ≤ (D * F⁻¹) * F * D⁻¹ := by gcongr
      _ = (D * D⁻¹) * (F⁻¹ * F) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hD_ne, inv_mul_cancel₀ hF_ne, one_mul]
  obtain ⟨𝔟, h𝔟⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  refine ⟨𝔟, ?_, h𝔟.symm⟩
  let 𝔡 : Ideal (𝓞 K) := 𝔟 ⊔ 𝔣
  have h𝔡_ne : 𝔡 ≠ ⊥ := ne_bot_of_le_ne_bot h𝔣 le_sup_right
  obtain ⟨𝔣', h𝔣'⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : 𝔣 ≤ 𝔡)
  obtain ⟨𝔟', h𝔟'⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : 𝔟 ≤ 𝔡)
  have h𝔣'_ne : 𝔣' ≠ ⊥ := fun h0 ↦ h𝔣 (by rw [h𝔣', h0, Ideal.mul_bot])
  let F' : FractionalIdeal (𝓞 K)⁰ K := (𝔣' : FractionalIdeal (𝓞 K)⁰ K)
  have hcancel : Y * F' * (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
      (𝔟' : FractionalIdeal (𝓞 K)⁰ K) := by
    refine mul_right_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔡_ne) ?_
    calc Y * F' * (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) *
          (𝔡 : FractionalIdeal (𝓞 K)⁰ K)
        = Y * ((𝔡 : FractionalIdeal (𝓞 K)⁰ K) * F') *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by ring
      _ = (𝔟 : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [← FractionalIdeal.coeIdeal_mul, ← h𝔣', h𝔟.symm]
      _ = (𝔟' : FractionalIdeal (𝓞 K)⁰ K) * (𝔡 : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [h𝔟', FractionalIdeal.coeIdeal_mul, mul_comm]
  have hy' : y ∈ FractionalIdeal.dual ℤ ℚ F' := by
    rw [← FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.dual_eq_mul_inv ℤ ℚ F']
    have hstep : Y * F' * D⁻¹ ≤ 1 := by
      rw [← coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), hcancel]; exact FractionalIdeal.coeIdeal_le_one
    have hrew : Y = (Y * F' * D⁻¹) * (D * F'⁻¹) := by
      calc Y = Y * (F' * F'⁻¹) * (D⁻¹ * D) := by
            rw [mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣'_ne),
              inv_mul_cancel₀ hD_ne, mul_one, mul_one]
        _ = _ := by ring
    change Y ≤ D * F'⁻¹
    rw [hrew]; simpa only [one_mul] using mul_le_mul_left hstep (D * F'⁻¹)
  have h𝔣'_eq : 𝔣' = 𝔣 :=
    (isPrimitive_traceAddChar_iff_forall_dvd h𝔣 hy).mp hprim 𝔣' ⟨𝔡, by rw [h𝔣', mul_comm]⟩ hy'
  have hmul_top : (𝔡 : FractionalIdeal (𝓞 K)⁰ K) * F =
      ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * F := by
    change (𝔡 : FractionalIdeal (𝓞 K)⁰ K) * (𝔣 : FractionalIdeal (𝓞 K)⁰ K) =
      ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (𝔣 : FractionalIdeal (𝓞 K)⁰ K)
    rw [← FractionalIdeal.coeIdeal_mul, ← h𝔣'_eq, ← h𝔣', h𝔣'_eq, FractionalIdeal.coeIdeal_top,
      one_mul]
  exact (FractionalIdeal.coeIdeal_inj (K := K)).mp (mul_right_cancel₀ hF_ne hmul_top)

@[instance_reducible]
private def quotFintype (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) : Fintype (𝓞 K ⧸ 𝔣) :=
  let _ : Finite (𝓞 K ⧸ 𝔣) := Ring.HasFiniteQuotients.finiteQuotient h𝔣
  Fintype.ofFinite (𝓞 K ⧸ 𝔣)

/-- The additive group isomorphism `(𝔣⁻¹ 𝔇⁻¹) / 𝔇⁻¹ ≃+ AddChar (𝓞 K ⧸ 𝔣) ℂ` induced by
`y ↦ (x ↦ exp(2πi Tr_{K/ℚ}(x y)))`. -/
def dualQuotientEquivAddChar (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) :
    (dualSubmodule 𝔣 ⧸ invDifferentSubmodule 𝔣) ≃+ AddChar (𝓞 K ⧸ 𝔣) ℂ := by
  classical
  let φ : dualSubmodule 𝔣 →+ AddChar (𝓞 K ⧸ 𝔣) ℂ :=
    { toFun := fun y ↦ traceAddChar 𝔣 y.val y.property
      map_zero' := (traceAddChar_eq_one_iff
        (FractionalIdeal.zero_mem _)).mpr (FractionalIdeal.zero_mem _)
      map_add' := fun y₁ y₂ ↦ traceAddChar_add y₁.property y₂.property }
  have hker : ∀ y ∈ (invDifferentSubmodule 𝔣).toAddSubgroup, φ y = 0 := fun y hy ↦
    (traceAddChar_eq_one_iff y.property).mpr hy
  let ψ : (dualSubmodule 𝔣 ⧸ invDifferentSubmodule 𝔣) →+ AddChar (𝓞 K ⧸ 𝔣) ℂ :=
    QuotientAddGroup.lift (invDifferentSubmodule 𝔣).toAddSubgroup φ hker
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((traceAddChar_eq_one_iff y.property).mp hq)
  have hsurj : Function.Surjective ψ := by
    let _ : Fintype (𝓞 K ⧸ 𝔣) := quotFintype 𝔣 h𝔣
    obtain ⟨y₀, hy₀, hprim⟩ := exists_isPrimitive_traceAddChar 𝔣 h𝔣
    have hshift_surj : Function.Surjective (traceAddChar 𝔣 y₀ hy₀).mulShift :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨AddChar.to_mulShift_inj_of_isPrimitive hprim, AddChar.card_eq.symm⟩).2
    intro χ
    obtain ⟨a, ha⟩ := hshift_surj χ
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Submodule.Quotient.mk ⟨algebraMap (𝓞 K) K r * y₀, algebraMap_mul_mem_dual hy₀ r⟩, ?_⟩
    change traceAddChar 𝔣 (algebraMap (𝓞 K) K r * y₀) (algebraMap_mul_mem_dual hy₀ r) = χ
    rwa [← traceAddChar_mulShift hy₀ r]
  exact AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩

@[simp]
theorem dualQuotientEquivAddChar_mk (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) (y : dualSubmodule 𝔣) :
    dualQuotientEquivAddChar 𝔣 h𝔣 (Submodule.Quotient.mk y) = traceAddChar 𝔣 y.val y.property := by
  rw [dualQuotientEquivAddChar]; rfl

end TraceAddChar

/-! ### Primitive ray-class Gauss sums -/

section RayClassGaussSum

/-- The **ray-class Gauss sum** `τ(χ, y)` attached to a primitive ray class character
`χ : PrimitiveRayClassCharacter K` and `y ∈ FractionalIdeal.dual ℤ ℚ χ.conductor.finitePart`:
`∑ x ∈ (𝓞 K ⧸ 𝔣)ˣ, χ_f(x) * exp(2πi Tr_{K/ℚ}(x y))`. -/
def rayClassGaussSum (χ : PrimitiveRayClassCharacter K) (y : K)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K)) : ℂ :=
  ∑ᶠ x : (𝓞 K ⧸ χ.conductor.finitePart)ˣ,
    (finiteUnitChar χ.character x : ℂ) * traceAddChar χ.conductor.finitePart y hy x

/-- Expressing `rayClassGaussSum` as a `Finset` sum over `(𝓞 K ⧸ 𝔣)ˣ`. -/
theorem rayClassGaussSum_eq_sum (χ : PrimitiveRayClassCharacter K)
    [Fintype (𝓞 K ⧸ χ.conductor.finitePart)ˣ] (y : K)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassGaussSum χ y hy =
      ∑ x : (𝓞 K ⧸ χ.conductor.finitePart)ˣ,
        (finiteUnitChar χ.character x : ℂ) * traceAddChar χ.conductor.finitePart y hy x := by
  rw [rayClassGaussSum, finsum_eq_sum_of_fintype]

/-- `rayClassGaussSum` agrees with Mathlib's finite-ring `gaussSum` of `finiteMulChar` and
`traceAddChar`. -/
theorem rayClassGaussSum_eq_gaussSum (χ : PrimitiveRayClassCharacter K)
    [Fintype (𝓞 K ⧸ χ.conductor.finitePart)] (y : K)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassGaussSum χ y hy =
      gaussSum (finiteMulChar χ.character) (traceAddChar χ.conductor.finitePart y hy) := by
  classical
  rw [rayClassGaussSum_eq_sum, gaussSum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : 𝓞 K ⧸ χ.conductor.finitePart ↦ IsUnit a)]
  have hzero :
      ∑ a ∈ Finset.univ.filter (fun a : 𝓞 K ⧸ χ.conductor.finitePart ↦ ¬ IsUnit a),
        finiteMulChar χ.character a * traceAddChar χ.conductor.finitePart y hy a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [MulChar.map_nonunit _ (Finset.mem_filter.mp ha).2, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (u : (𝓞 K ⧸ χ.conductor.finitePart)ˣ) _ ↦ (u : 𝓞 K ⧸ _))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ h ↦ Units.ext h)
    (fun a ha ↦ ⟨(Finset.mem_filter.mp ha).2.unit, Finset.mem_univ _,
      (Finset.mem_filter.mp ha).2.unit_spec⟩)
    (fun u _ ↦ by rw [finiteMulChar_coe_unit])

/-- Well-definedness of `rayClassGaussSum`: shifting `y` by an element of `𝔇⁻¹` does not change
the Gauss sum. -/
theorem rayClassGaussSum_eq_of_sub_mem_dual_one (χ : PrimitiveRayClassCharacter K) {y₁ y₂ : K}
    (hy₁ : y₁ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hy₂ : y₂ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hdiff : y₁ - y₂ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassGaussSum χ y₁ hy₁ = rayClassGaussSum χ y₂ hy₂ := by
  simp only [rayClassGaussSum, (traceAddChar_eq_iff hy₁ hy₂).mpr hdiff]

/-- **Primitivity vanishing (general additive character form)**: for any primitive ray class
character `χ` and any imprimitive additive character `ψ` on `𝓞 K ⧸ 𝔣`, the Gauss sum vanishes. -/
theorem gaussSum_finiteMulChar_eq_zero_of_not_isPrimitive (χ : PrimitiveRayClassCharacter K)
    [Fintype (𝓞 K ⧸ χ.conductor.finitePart)]
    {ψ : AddChar (𝓞 K ⧸ χ.conductor.finitePart) ℂ} (hψ : ¬ ψ.IsPrimitive) :
    gaussSum (finiteMulChar χ.character) ψ = 0 := by
  classical
  let 𝔣 := χ.conductor.finitePart
  simp only [AddChar.IsPrimitive, not_forall, not_ne_iff] at hψ
  obtain ⟨a, ha_ne, hshift⟩ := hψ
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr_not : r ∉ 𝔣 := fun hr ↦ ha_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  let 𝔣' : Ideal (𝓞 K) := 𝔣 ⊔ Ideal.span {r}
  have hdvd : 𝔣' ∣ 𝔣 := Ideal.dvd_iff_le.mpr le_sup_left
  have hne : 𝔣' ≠ 𝔣 := fun heq ↦
    hr_not (heq ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self r))
  have hψ_triv : ∀ z ∈ 𝔣', ψ (Ideal.Quotient.mk 𝔣 z) = 1 := by
    intro z hz
    obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [map_add, AddChar.map_add_eq_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hf,
      AddChar.map_zero_eq_one, one_mul, map_mul]
    exact DFunLike.congr_fun hshift (Ideal.Quotient.mk 𝔣 s)
  obtain ⟨u, hu1, hu_ne⟩ := exists_ker_finiteUnitsMap_finiteUnitChar_ne_one χ hdvd hne
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ 𝔣)
  have hs_sub : s - 1 ∈ 𝔣' := by
    have hfac : Ideal.Quotient.factor (Ideal.le_of_dvd hdvd) (Ideal.Quotient.mk 𝔣 s) = 1 := by
      have hval := congrArg Units.val hu1
      simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← hs,
        Units.val_one] using hval
    rw [Ideal.Quotient.factor_mk] at hfac
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hfac, sub_self])
  have hψ_fix : ψ.mulShift (u : 𝓞 K ⧸ 𝔣) = ψ := by
    ext x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AddChar.mulShift_apply, ← hs, ← map_mul, show s * t = (s - 1) * t + t by ring,
      map_add, AddChar.map_add_eq_mul, hψ_triv _ (𝔣'.mul_mem_right t hs_sub), one_mul]
  have hmul : finiteMulChar χ.character (u : 𝓞 K ⧸ 𝔣) *
      gaussSum (finiteMulChar χ.character) ψ = gaussSum (finiteMulChar χ.character) ψ := by
    conv_lhs => rw [← hψ_fix]
    exact gaussSum_mulShift (finiteMulChar χ.character) ψ u
  have hne1 : finiteMulChar χ.character (u : 𝓞 K ⧸ 𝔣) ≠ 1 := by
    rw [finiteMulChar_coe_unit]
    exact fun h ↦ hu_ne (Units.ext h)
  exact eq_zero_of_mul_eq_self_left hne1 hmul

/-- **Separability for arbitrary shifts (general `AddChar` form)**: for any `a : 𝓞 K ⧸ 𝔣`,
`gaussSum χ_f (ψ.mulShift a) = χ_f⁻¹ a * gaussSum χ_f ψ`. -/
theorem gaussSum_finiteMulChar_mulShift (χ : PrimitiveRayClassCharacter K)
    [Fintype (𝓞 K ⧸ χ.conductor.finitePart)]
    (ψ : AddChar (𝓞 K ⧸ χ.conductor.finitePart) ℂ) (a : 𝓞 K ⧸ χ.conductor.finitePart) :
    gaussSum (finiteMulChar χ.character) (ψ.mulShift a) =
      (finiteMulChar χ.character)⁻¹ a * gaussSum (finiteMulChar χ.character) ψ := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec]
    exact gaussSum_mulShift_eq (finiteMulChar χ.character) ψ ha.unit
  · rw [MulChar.map_nonunit _ ha, zero_mul]
    exact gaussSum_finiteMulChar_eq_zero_of_not_isPrimitive χ
      (AddChar.not_isPrimitive_mulShift ψ ha)

/-- **Parseval product identity**: for any primitive additive character `ψ` on `𝓞 K ⧸ 𝔣`,
`gaussSum χ_f ψ * gaussSum χ_f⁻¹ ψ⁻¹ = Ideal.absNorm 𝔣`. -/
theorem gaussSum_finiteMulChar_mul_inv (χ : PrimitiveRayClassCharacter K)
    [Fintype (𝓞 K ⧸ χ.conductor.finitePart)]
    {ψ : AddChar (𝓞 K ⧸ χ.conductor.finitePart) ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (finiteMulChar χ.character) ψ * gaussSum (finiteMulChar χ.character)⁻¹ ψ⁻¹ =
      (Ideal.absNorm χ.conductor.finitePart : ℂ) := by
  classical
  let R := 𝓞 K ⧸ χ.conductor.finitePart
  let χf := finiteMulChar χ.character
  have hstar (a : R) : star (gaussSum χf (ψ.mulShift a)) = gaussSum χf⁻¹ (ψ⁻¹.mulShift a) := by
    rw [star_gaussSum_eq]; congr 1; ext x; simp [AddChar.inv_apply, AddChar.mulShift_apply]
  have hLHS : ∑ a : R, gaussSum χf (ψ.mulShift a) * star (gaussSum χf (ψ.mulShift a)) =
      (Fintype.card Rˣ : ℂ) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
    calc _ = (∑ a : R, χf⁻¹ a * star (χf⁻¹ a)) * (gaussSum χf ψ * star (gaussSum χf ψ)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [gaussSum_finiteMulChar_mulShift χ ψ a, star_mul]; ring
      _ = (∑ a : R, (1 : MulChar R ℂ) a) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
            rw [star_gaussSum_eq]; congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [MulChar.star_apply', inv_inv, ← MulChar.mul_apply, inv_mul_cancel]
      _ = (Fintype.card Rˣ : ℂ) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
            rw [MulChar.sum_one_eq_card_units]
  have hRHS : ∑ a : R, gaussSum χf (ψ.mulShift a) * star (gaussSum χf (ψ.mulShift a)) =
      (Fintype.card Rˣ : ℂ) * (Fintype.card R : ℂ) := by
    calc _ = ∑ a : R, (∑ x : R, χf x * ψ (a * x)) * (∑ y : R, χf⁻¹ y * ψ⁻¹ (a * y)) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [hstar a, gaussSum, gaussSum]; simp only [AddChar.mulShift_apply]; rfl
      _ = ∑ x : R, ∑ y : R, χf x * χf⁻¹ y * ∑ a : R, ψ (a * (x - y)) := by
            simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [AddChar.inv_apply, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
      _ = ∑ x : R, χf x * χf⁻¹ x * (Fintype.card R : ℂ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hinner (y : R) : χf x * χf⁻¹ y * ∑ a : R, ψ (a * (x - y)) =
                if x = y then χf x * χf⁻¹ x * (Fintype.card R : ℂ) else 0 := by
              rw [AddChar.sum_mulShift (x - y) hψ, sub_eq_zero]
              by_cases hxy : x = y
              · subst hxy; simp
              · simp [hxy]
            simp_rw [hinner]; rw [Finset.sum_ite_eq Finset.univ x]; simp
      _ = (∑ x : R, (1 : MulChar R ℂ) x) * (Fintype.card R : ℂ) := by
            rw [← Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun x _ ↦ by rw [← MulChar.mul_apply, mul_inv_cancel]
      _ = (Fintype.card Rˣ : ℂ) * (Fintype.card R : ℂ) := by rw [MulChar.sum_one_eq_card_units]
  have heq : gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹ = (Fintype.card R : ℂ) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (hLHS.symm.trans hRHS)
  rw [heq, Fintype.card_eq_nat_card, Ideal.absNorm_eq_natCard]

/-- **Exact squared norm (general `AddChar` form)**: for any primitive additive character `ψ` on
`𝓞 K ⧸ 𝔣`, `‖gaussSum χ_f ψ‖ ^ 2 = Ideal.absNorm 𝔣`. -/
theorem norm_gaussSum_finiteMulChar_sq (χ : PrimitiveRayClassCharacter K)
    [Fintype (𝓞 K ⧸ χ.conductor.finitePart)]
    {ψ : AddChar (𝓞 K ⧸ χ.conductor.finitePart) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum (finiteMulChar χ.character) ψ‖ ^ 2 = (Ideal.absNorm χ.conductor.finitePart : ℝ) := by
  have hprod := gaussSum_finiteMulChar_mul_inv χ hψ
  rw [← star_gaussSum_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
  exact_mod_cast hprod

/-- **Primitivity vanishing for `rayClassGaussSum`**: if `traceAddChar 𝔣 y hy` is not primitive,
then `rayClassGaussSum χ y hy = 0`. -/
theorem rayClassGaussSum_eq_zero_of_not_isPrimitive (χ : PrimitiveRayClassCharacter K) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hnot : ¬ (traceAddChar χ.conductor.finitePart y hy).IsPrimitive) :
    rayClassGaussSum χ y hy = 0 := by
  let _ : Fintype (𝓞 K ⧸ χ.conductor.finitePart) :=
    quotFintype χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  rw [rayClassGaussSum_eq_gaussSum]
  exact gaussSum_finiteMulChar_eq_zero_of_not_isPrimitive χ hnot

/-- **Primitivity vanishing at proper divisors**: if `y` already lies in
`FractionalIdeal.dual ℤ ℚ 𝔣'` for a proper divisor `𝔣' ∣ 𝔣` (`𝔣' ≠ 𝔣`), then
`rayClassGaussSum χ y hy = 0`. -/
theorem rayClassGaussSum_eq_zero_of_mem_dual_proper_dvd (χ : PrimitiveRayClassCharacter K) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    {𝔣' : Ideal (𝓞 K)} (hdvd : 𝔣' ∣ χ.conductor.finitePart) (hne : 𝔣' ≠ χ.conductor.finitePart)
    (hy' : y ∈ FractionalIdeal.dual ℤ ℚ (𝔣' : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassGaussSum χ y hy = 0 :=
  rayClassGaussSum_eq_zero_of_not_isPrimitive χ hy fun hprim ↦ hne <|
    (isPrimitive_traceAddChar_iff_forall_dvd χ.conductor.finitePart_ne_bot hy).mp hprim 𝔣' hdvd hy'

/-- **Full separability of `rayClassGaussSum`**: for EVERY `b : 𝓞 K` (coprime to `𝔣` or not) and
every `y ∈ FractionalIdeal.dual ℤ ℚ 𝔣`,
`rayClassGaussSum χ (b * y) = χ_f⁻¹(b mod 𝔣) * rayClassGaussSum χ y`. -/
theorem rayClassGaussSum_mul (χ : PrimitiveRayClassCharacter K) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (b : 𝓞 K) :
    rayClassGaussSum χ (algebraMap (𝓞 K) K b * y) (algebraMap_mul_mem_dual hy b) =
      (finiteMulChar χ.character)⁻¹ (Ideal.Quotient.mk χ.conductor.finitePart b) *
        rayClassGaussSum χ y hy := by
  let _ : Fintype (𝓞 K ⧸ χ.conductor.finitePart) :=
    quotFintype χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  rw [rayClassGaussSum_eq_gaussSum, rayClassGaussSum_eq_gaussSum, ← traceAddChar_mulShift hy b]
  exact gaussSum_finiteMulChar_mulShift χ (traceAddChar χ.conductor.finitePart y hy)
    (Ideal.Quotient.mk χ.conductor.finitePart b)

/-- **Unit equivariance of `rayClassGaussSum`**: scaling `y` by an integer `a` with unit residue
`u = a mod 𝔣` multiplies `rayClassGaussSum χ y` by `(finiteUnitChar χ.character u)⁻¹`. -/
theorem rayClassGaussSum_mul_of_isUnit (χ : PrimitiveRayClassCharacter K) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    {a : 𝓞 K} {u : (𝓞 K ⧸ χ.conductor.finitePart)ˣ}
    (hu : (u : 𝓞 K ⧸ χ.conductor.finitePart) = Ideal.Quotient.mk χ.conductor.finitePart a) :
    rayClassGaussSum χ (algebraMap (𝓞 K) K a * y) (algebraMap_mul_mem_dual hy a) =
      ((finiteUnitChar χ.character u)⁻¹ : ℂˣ) * rayClassGaussSum χ y hy := by
  rw [rayClassGaussSum_mul χ hy a, ← hu, ← finiteMulChar_inv, finiteMulChar_coe_unit,
    finiteUnitChar_inv, MonoidHom.inv_apply]

/-- **Complex conjugation of `rayClassGaussSum` (negated argument form)**:
`conj (τ(χ, y)) = τ(χ⁻¹, -y)`. -/
theorem conj_rayClassGaussSum_eq_neg (χ : PrimitiveRayClassCharacter K) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hny : -y ∈ FractionalIdeal.dual ℤ ℚ (χ⁻¹.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :=
      neg_mem_dual hy) :
    starRingEnd ℂ (rayClassGaussSum χ y hy) = rayClassGaussSum χ⁻¹ (-y) hny := by
  let _ : Fintype (𝓞 K ⧸ χ.conductor.finitePart) :=
    quotFintype χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  rw [rayClassGaussSum_eq_gaussSum, rayClassGaussSum_eq_gaussSum,
    PrimitiveRayClassCharacter.character_inv, finiteMulChar_inv]
  change (starRingEnd ℂ) (gaussSum (finiteMulChar χ.character)
      (traceAddChar χ.conductor.finitePart y hy)) =
    gaussSum (finiteMulChar χ.character)⁻¹
      (traceAddChar χ.conductor.finitePart (-y) (neg_mem_dual hy))
  rw [traceAddChar_neg hy, ← Complex.star_def, star_gaussSum_eq]

/-- **Complex conjugation of `rayClassGaussSum`**: `conj (τ(χ, y)) = χ_f(-1) * τ(χ⁻¹, y)`. -/
theorem conj_rayClassGaussSum (χ : PrimitiveRayClassCharacter K) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K)) :
    starRingEnd ℂ (rayClassGaussSum χ y hy) =
      (finiteUnitChar χ.character (-1) : ℂ) * rayClassGaussSum χ⁻¹ y hy := by
  rw [conj_rayClassGaussSum_eq_neg χ hy (neg_mem_dual hy)]
  have heq : rayClassGaussSum χ⁻¹ (-y) (neg_mem_dual hy) =
      rayClassGaussSum χ⁻¹ (algebraMap (𝓞 K) K (-1) * y) (algebraMap_mul_mem_dual hy (-1)) := by
    congr 1; simp
  rw [heq, rayClassGaussSum_mul χ⁻¹ hy (-1), PrimitiveRayClassCharacter.character_inv,
    finiteMulChar_inv, inv_inv, map_neg, map_one,
    show (-1 : 𝓞 K ⧸ χ.conductor.finitePart) =
      ((-1 : (𝓞 K ⧸ χ.conductor.finitePart)ˣ) : 𝓞 K ⧸ χ.conductor.finitePart) by simp,
    finiteMulChar_coe_unit]

/-- **Complex conjugation of `rayClassGaussSum` with explicit sign**:
`conj (τ(χ, y)) = (-1)^{#𝔪_∞} * τ(χ⁻¹, y)`. -/
theorem conj_rayClassGaussSum_eq_neg_one_pow (χ : PrimitiveRayClassCharacter K) {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K)) :
    starRingEnd ℂ (rayClassGaussSum χ y hy) =
      (-1 : ℂ) ^ χ.conductor.infinitePart.card * rayClassGaussSum χ⁻¹ y hy := by
  rw [conj_rayClassGaussSum, finiteUnitChar_neg_one_of_primitive]

/-- **Product with the inverse Gauss sum at `-y₀`**: for a primitive `y₀`,
`τ(χ, y₀) * τ(χ⁻¹, -y₀) = Ideal.absNorm 𝔣`. -/
theorem rayClassGaussSum_mul_inv_neg (χ : PrimitiveRayClassCharacter K) {y₀ : K}
    (hy₀ : y₀ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hprim : (traceAddChar χ.conductor.finitePart y₀ hy₀).IsPrimitive)
    (hny₀ : -y₀ ∈ FractionalIdeal.dual ℤ ℚ (χ⁻¹.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :=
      neg_mem_dual hy₀) :
    rayClassGaussSum χ y₀ hy₀ * rayClassGaussSum χ⁻¹ (-y₀) hny₀ =
      (Ideal.absNorm χ.conductor.finitePart : ℂ) := by
  let _ : Fintype (𝓞 K ⧸ χ.conductor.finitePart) :=
    quotFintype χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  rw [rayClassGaussSum_eq_gaussSum, rayClassGaussSum_eq_gaussSum,
    PrimitiveRayClassCharacter.character_inv, finiteMulChar_inv]
  change gaussSum (finiteMulChar χ.character) (traceAddChar χ.conductor.finitePart y₀ hy₀) *
      gaussSum (finiteMulChar χ.character)⁻¹
        (traceAddChar χ.conductor.finitePart (-y₀) (neg_mem_dual hy₀)) = _
  rw [traceAddChar_neg hy₀]
  exact gaussSum_finiteMulChar_mul_inv χ hprim

/-- **Product with the inverse Gauss sum at `y₀`**: for a primitive `y₀`,
`τ(χ, y₀) * τ(χ⁻¹, y₀) = (-1)^{#𝔪_∞} * Ideal.absNorm 𝔣`. -/
theorem rayClassGaussSum_mul_inv (χ : PrimitiveRayClassCharacter K) {y₀ : K}
    (hy₀ : y₀ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hprim : (traceAddChar χ.conductor.finitePart y₀ hy₀).IsPrimitive) :
    rayClassGaussSum χ y₀ hy₀ * rayClassGaussSum χ⁻¹ y₀ hy₀ =
      (-1 : ℂ) ^ χ.conductor.infinitePart.card * (Ideal.absNorm χ.conductor.finitePart : ℂ) := by
  have h1 := rayClassGaussSum_mul_inv_neg χ hy₀ hprim (neg_mem_dual hy₀)
  rw [← conj_rayClassGaussSum_eq_neg χ hy₀ (neg_mem_dual hy₀),
    conj_rayClassGaussSum_eq_neg_one_pow χ hy₀] at h1
  have hsign : ((-1 : ℂ) ^ χ.conductor.infinitePart.card) *
      ((-1 : ℂ) ^ χ.conductor.infinitePart.card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc _ = ((-1 : ℂ) ^ χ.conductor.infinitePart.card * (-1 : ℂ) ^ χ.conductor.infinitePart.card) *
          (rayClassGaussSum χ y₀ hy₀ * rayClassGaussSum χ⁻¹ y₀ hy₀) := by rw [hsign, one_mul]
    _ = (-1 : ℂ) ^ χ.conductor.infinitePart.card *
          (rayClassGaussSum χ y₀ hy₀ *
            ((-1 : ℂ) ^ χ.conductor.infinitePart.card * rayClassGaussSum χ⁻¹ y₀ hy₀)) := by ring
    _ = _ := by rw [h1]

/-- **Exact squared norm of `rayClassGaussSum`**: for any primitive `y₀ ∈ dual 𝔣`,
`‖τ(χ, y₀)‖ ^ 2 = Ideal.absNorm 𝔣`. -/
theorem norm_rayClassGaussSum_sq (χ : PrimitiveRayClassCharacter K) {y₀ : K}
    (hy₀ : y₀ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hprim : (traceAddChar χ.conductor.finitePart y₀ hy₀).IsPrimitive) :
    ‖rayClassGaussSum χ y₀ hy₀‖ ^ 2 = (Ideal.absNorm χ.conductor.finitePart : ℝ) := by
  let _ : Fintype (𝓞 K ⧸ χ.conductor.finitePart) :=
    quotFintype χ.conductor.finitePart χ.conductor.finitePart_ne_bot
  rw [rayClassGaussSum_eq_gaussSum]
  exact norm_gaussSum_finiteMulChar_sq χ hprim

/-- **Exact norm of `rayClassGaussSum`**: for any primitive `y₀ ∈ dual 𝔣`,
`‖τ(χ, y₀)‖ = √(Ideal.absNorm 𝔣)`. -/
theorem norm_rayClassGaussSum (χ : PrimitiveRayClassCharacter K) {y₀ : K}
    (hy₀ : y₀ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hprim : (traceAddChar χ.conductor.finitePart y₀ hy₀).IsPrimitive) :
    ‖rayClassGaussSum χ y₀ hy₀‖ = Real.sqrt (Ideal.absNorm χ.conductor.finitePart : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_rayClassGaussSum_sq χ hy₀ hprim]

/-- **Nonvanishing of `rayClassGaussSum`** at any primitive `y₀ ∈ dual 𝔣`. -/
theorem rayClassGaussSum_ne_zero (χ : PrimitiveRayClassCharacter K) {y₀ : K}
    (hy₀ : y₀ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hprim : (traceAddChar χ.conductor.finitePart y₀ hy₀).IsPrimitive) :
    rayClassGaussSum χ y₀ hy₀ ≠ 0 := by
  intro h0
  have hsq := norm_rayClassGaussSum_sq χ hy₀ hprim
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : (0 : ℝ) < (Ideal.absNorm χ.conductor.finitePart : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr χ.conductor.finitePart_ne_bot))
  linarith

/-- **Exact finite-ring Fourier inversion (in terms of `rayClassGaussSum`)**: for any primitive
`y₀ ∈ dual 𝔣` and any `b : 𝓞 K`,
`χ_f(b mod 𝔣) = (Ideal.absNorm 𝔣)⁻¹ * τ(χ, y₀) * τ(χ⁻¹, b * (-y₀))`. -/
theorem finiteMulChar_mk_eq_fourierInversion (χ : PrimitiveRayClassCharacter K) {y₀ : K}
    (hy₀ : y₀ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hprim : (traceAddChar χ.conductor.finitePart y₀ hy₀).IsPrimitive) (b : 𝓞 K)
    (hby₀ : algebraMap (𝓞 K) K b * (-y₀) ∈
      FractionalIdeal.dual ℤ ℚ (χ⁻¹.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :=
        algebraMap_mul_mem_dual (neg_mem_dual hy₀) b) :
    finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart b) =
      (Ideal.absNorm χ.conductor.finitePart : ℂ)⁻¹ * rayClassGaussSum χ y₀ hy₀ *
        rayClassGaussSum χ⁻¹ (algebraMap (𝓞 K) K b * (-y₀)) hby₀ := by
  have hN : (Ideal.absNorm χ.conductor.finitePart : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr χ.conductor.finitePart_ne_bot)
  have hny₀ : -y₀ ∈
      FractionalIdeal.dual ℤ ℚ (χ⁻¹.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :=
    neg_mem_dual hy₀
  rw [rayClassGaussSum_mul χ⁻¹ hny₀ b, PrimitiveRayClassCharacter.character_inv,
    finiteMulChar_inv, inv_inv]
  calc _ = (Ideal.absNorm χ.conductor.finitePart : ℂ)⁻¹ *
          ((rayClassGaussSum χ y₀ hy₀ * rayClassGaussSum χ⁻¹ (-y₀) hny₀) *
            finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart b)) := by
              rw [rayClassGaussSum_mul_inv_neg χ hy₀ hprim hny₀, ← mul_assoc, inv_mul_cancel₀ hN,
                one_mul]
    _ = (Ideal.absNorm χ.conductor.finitePart : ℂ)⁻¹ * rayClassGaussSum χ y₀ hy₀ *
          (finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart b) *
            rayClassGaussSum χ⁻¹ (-y₀) hny₀) := by ring
    _ = _ := rfl

/-- **Exact finite-ring Fourier inversion (explicit sum form)**: for any primitive `y₀ ∈ dual 𝔣`
and any `b : 𝓞 K`,
`χ_f(b mod 𝔣) = (τ(χ, y₀) / Ideal.absNorm 𝔣) *
  ∑ᶠ x : (𝓞 K ⧸ 𝔣)ˣ, χ_f⁻¹(x) * exp(-2πi Tr(b x y₀))`. -/
theorem finiteMulChar_mk_eq_sum_fourierInversion (χ : PrimitiveRayClassCharacter K) {y₀ : K}
    (hy₀ : y₀ ∈ FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K))
    (hprim : (traceAddChar χ.conductor.finitePart y₀ hy₀).IsPrimitive) (b : 𝓞 K) :
    finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart b) =
      (rayClassGaussSum χ y₀ hy₀ / (Ideal.absNorm χ.conductor.finitePart : ℂ)) *
        ∑ᶠ x : (𝓞 K ⧸ χ.conductor.finitePart)ˣ,
          (finiteUnitChar χ⁻¹.character x : ℂ) *
            (traceAddChar χ.conductor.finitePart y₀ hy₀)
              (-(Ideal.Quotient.mk χ.conductor.finitePart b * (x : 𝓞 K ⧸ _))) := by
  have hny₀ : -y₀ ∈
      FractionalIdeal.dual ℤ ℚ (χ⁻¹.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :=
    neg_mem_dual hy₀
  rw [finiteMulChar_mk_eq_fourierInversion χ hy₀ hprim b (algebraMap_mul_mem_dual hny₀ b),
    div_eq_mul_inv, mul_comm _ (_⁻¹), rayClassGaussSum]
  congr 1; refine finsum_congr fun x ↦ ?_; congr 1
  have happ := DFunLike.congr_fun (traceAddChar_mulShift (neg_mem_dual hy₀) b)
    (x : 𝓞 K ⧸ χ.conductor.finitePart)
  rw [AddChar.mulShift_apply, traceAddChar_neg hy₀, AddChar.inv_apply] at happ
  exact happ.symm

end RayClassGaussSum

end TauCeti.LFunctions
