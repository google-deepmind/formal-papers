/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Homological.HochschildCohomology.BimoduleCohomology
public import TauCeti.RingTheory.HochschildCohomology.Coboundary
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.Algebra.DualNumber

/-!
# Hochschild bimodule cohomology, character bimodules, and 2-cocycle extensions

This module aliases `PaperLib.HochschildCohomology.BimoduleComplex` and
`PaperLib.HochschildCohomology.BimoduleCohomology` as
`HochschildCohomology.hochschildBimoduleCochainComplex` and
`HochschildCohomology.hochschildBimoduleCohomology`, and develops non-overlapping bimodule
wrappers `HochschildCohomology.CharacterBimodule` and `HochschildCohomology.RepCharacterBimodule`,
functorial pullback along character-preserving algebra homomorphisms, normalization of `2`-cocycles
with coefficients in `CharacterBimodule ε R`, and the Bichon--Franz--Gerhold 2-cocycle splitting
criterion (Lemma 5.4).

## Main definitions

* `HochschildCohomology.hochschildBimoduleCocycles`,
  `HochschildCohomology.hochschildBimoduleCoboundaries`: aliases for
  `PaperLib.HochschildCohomology.BimoduleCocycles` and
  `PaperLib.HochschildCohomology.BimoduleCoboundaries`.
* `HochschildCohomology.hochschildBimoduleCochainComplex`,
  `HochschildCohomology.hochschildBimoduleCohomology`: aliases for
  `PaperLib.HochschildCohomology.BimoduleComplex` and
  `PaperLib.HochschildCohomology.BimoduleCohomology`.
* `HochschildCohomology.hochschildBimoduleCohomology.mk`,
  `HochschildCohomology.hochschildBimoduleCohomology.desc`,
  `HochschildCohomology.hochschildBimoduleCohomology.descSemilinear`: cohomology classes and
  universal linear/semilinear descent from cocycles.
* `HochschildCohomology.hochschildBimoduleCohomologyOneEquivCocycles`: identification
  `H¹(A, M) ≃ₗ[R] Z¹(A, M)` for symmetric bimodules.
* `HochschildCohomology.CharacterBimodule`, `HochschildCohomology.RepCharacterBimodule`:
  non-overlapping type wrappers endowing an `R`-module with character and `(α, ε)`-representation
  bimodule structures.
* `HochschildCohomology.hochschildBimoduleCochainsComap`,
  `HochschildCohomology.hochschildBimoduleCohomologyComap`: contravariant functoriality for
  character-preserving algebra homomorphisms.
* `HochschildCohomology.normalizedTwoCocycleSub`: canonical normalized representative of a
  `2`-cocycle in `CharacterBimodule ε R`.
* `HochschildCohomology.characterExtensionLinearMap`, `HochschildCohomology.characterExtension`:
  the `3 × 3` block-upper-triangular matrix representation associated to a normalized `2`-cocycle
  and linear map `s`.

## Main results

* `HochschildCohomology.mem_hochschildBimoduleCocycles_zero_iff`: degree-`0` cocycles are
  centralizer elements.
* `HochschildCohomology.mem_hochschildBimoduleCoboundaries_one_iff`,
  `HochschildCohomology.hochschildBimoduleCoboundaries_one_eq_bot_of_comm`: degree-`1` coboundaries
  are inner derivations and vanish for symmetric bimodules.
* `HochschildCohomology.hochschildBimoduleCoboundary_comap`: pullback commutes with the coboundary.
* `HochschildCohomology.mem_cocycles_two_map_one_left`,
  `HochschildCohomology.mem_cocycles_two_map_one_right`: a `2`-cocycle in `CharacterBimodule ε R`
  vanishing at `(1, 1)` vanishes on `(1, a)` and `(a, 1)`.
* `HochschildCohomology.isAlgHom_characterExtension_neg_iff`: Bichon--Franz--Gerhold Lemma 5.4
  characterizing when `characterExtensionLinearMap` is a unital algebra homomorphism.

## References

* Biswarup Das, Uwe Franz, Anna Kula, Adam Skalski, *Second cohomology groups of the
  Hopf$^*$-algebras associated to universal unitary quantum groups*, arXiv:2104.07933 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory MulOpposite TauCeti

namespace HochschildCohomology

/-! ### Hochschild bimodule cocycles and coboundaries -/

section Cocycles

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The `n`-cocycles of `A` with coefficients in the `A`-bimodule `M`. -/
abbrev hochschildBimoduleCocycles (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :=
  PaperLib.HochschildCohomology.BimoduleCocycles R A M n

/-- A multilinear `n`-cochain is a Hochschild cocycle iff its coboundary vanishes. -/
theorem mem_hochschildBimoduleCocycles_iff {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M} :
    φ ∈ hochschildBimoduleCocycles R A M n ↔
      hochschildBimoduleCoboundary R A M n φ = 0 :=
  PaperLib.HochschildCohomology.mem_bimoduleCocycles_iff

/-- The `n`-coboundaries of `A` with coefficients in `M`: zero in degree `0` and the range of
`δⁿ` in degree `n + 1`. -/
abbrev hochschildBimoduleCoboundaries (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :=
  PaperLib.HochschildCohomology.BimoduleCoboundaries R A M n

/-- There are no nonzero Hochschild coboundaries in degree `0`. -/
theorem hochschildBimoduleCoboundaries_zero :
    hochschildBimoduleCoboundaries R A M 0 = ⊥ :=
  PaperLib.HochschildCohomology.bimoduleCoboundaries_zero R A M

/-- In positive degree `n + 1`, the coboundaries are the range of `δⁿ`. -/
theorem hochschildBimoduleCoboundaries_succ (n : ℕ) :
    hochschildBimoduleCoboundaries R A M (n + 1) =
      LinearMap.range (hochschildBimoduleCoboundary R A M n) :=
  PaperLib.HochschildCohomology.bimoduleCoboundaries_succ R A M n

/-- An `(n + 1)`-cochain is a Hochschild coboundary iff it lies in the image of `δⁿ`. -/
@[simp]
theorem mem_hochschildBimoduleCoboundaries_succ_iff {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} :
    φ ∈ hochschildBimoduleCoboundaries R A M (n + 1) ↔
      ∃ ψ, hochschildBimoduleCoboundary R A M n ψ = φ :=
  PaperLib.HochschildCohomology.mem_bimoduleCoboundaries_succ_iff

/-- Every Hochschild coboundary is a Hochschild cocycle when the left and right actions commute. -/
theorem hochschildBimoduleCoboundaries_le_cocycles [SMulCommClass A Aᵐᵒᵖ M] (n : ℕ) :
    hochschildBimoduleCoboundaries R A M n ≤ hochschildBimoduleCocycles R A M n :=
  PaperLib.HochschildCohomology.bimoduleCoboundaries_le_cocycles R A M n

/-- A degree-`0` cochain is a `0`-cocycle iff its value at the empty tuple commutes with the left
and right `A`-actions. -/
theorem mem_hochschildBimoduleCocycles_zero_iff
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M} :
    φ ∈ hochschildBimoduleCocycles R A M 0 ↔ ∀ a : A, a • φ 0 = op a • φ 0 :=
  PaperLib.HochschildCohomology.mem_bimoduleCocycles_zero_iff

/-- A degree-`1` cochain is a `1`-cocycle iff it satisfies the bimodule derivation Leibniz rule. -/
theorem mem_hochschildBimoduleCocycles_one_iff
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M} :
    φ ∈ hochschildBimoduleCocycles R A M 1 ↔
      ∀ x y : A, φ (fun _ ↦ x * y) = x • φ (fun _ ↦ y) + op y • φ (fun _ ↦ x) :=
  PaperLib.HochschildCohomology.mem_bimoduleCocycles_one_iff

/-- A degree-`1` cochain is a `1`-coboundary iff it is an inner derivation
`a ↦ a • m - op a • m`. -/
theorem mem_hochschildBimoduleCoboundaries_one_iff
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M} :
    φ ∈ hochschildBimoduleCoboundaries R A M 1 ↔
      ∃ m : M, ∀ a : A, φ (fun _ ↦ a) = a • m - op a • m :=
  PaperLib.HochschildCohomology.mem_bimoduleCoboundaries_one_iff R A M φ

/-- For a symmetric bimodule (`∀ a m, a • m = op a • m`), there are no nonzero `1`-coboundaries. -/
theorem hochschildBimoduleCoboundaries_one_eq_bot_of_comm
    (hcomm : ∀ (a : A) (m : M), a • m = op a • m) :
    hochschildBimoduleCoboundaries R A M 1 = ⊥ :=
  PaperLib.HochschildCohomology.bimoduleCoboundaries_one_eq_bot_of_comm R A M hcomm

end Cocycles

/-! ### The Hochschild bimodule cochain complex and cohomology -/

section Complex

variable (R A M : Type*) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The Hochschild bimodule cochain complex `C⁰(A, M) → C¹(A, M) → ⋯` of `A` with coefficients
in the `A`-bimodule `M`. -/
abbrev hochschildBimoduleCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  PaperLib.HochschildCohomology.BimoduleComplex R A M

/-- The degree-`n` term of `hochschildBimoduleCochainComplex` is the module of `n`-cochains. -/
abbrev hochschildBimoduleCochainComplexXIso (n : ℕ) :
    (hochschildBimoduleCochainComplex R A M).X n ≅
      ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :=
  PaperLib.HochschildCohomology.bimoduleComplexXIso R A M n

/-- Under `hochschildBimoduleCochainComplexXIso`, the differential of the complex is
`hochschildBimoduleCoboundary`. -/
@[reassoc, elementwise]
theorem hochschildBimoduleCochainComplex_d (n : ℕ) :
    (hochschildBimoduleCochainComplex R A M).d n (n + 1) ≫
        (hochschildBimoduleCochainComplexXIso R A M (n + 1)).hom =
      (hochschildBimoduleCochainComplexXIso R A M n).hom ≫
        ModuleCat.ofHom (hochschildBimoduleCoboundary R A M n) :=
  PaperLib.HochschildCohomology.bimoduleComplex_d R A M n

/-- The `n`-th Hochschild cohomology `Hⁿ(A, M)` of `A` with coefficients in the bimodule `M`. -/
abbrev hochschildBimoduleCohomology (n : ℕ) : ModuleCat R :=
  PaperLib.HochschildCohomology.BimoduleCohomology R A M n

/-- Membership in `hochschildBimoduleCocycles` corresponds to complex cycles. -/
theorem mem_hochschildBimoduleCocycles_iff_complex (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    φ ∈ hochschildBimoduleCocycles R A M n ↔
      (hochschildBimoduleCochainComplex R A M).d n (n + 1)
        ((hochschildBimoduleCochainComplexXIso R A M n).inv φ) = 0 :=
  PaperLib.HochschildCohomology.mem_bimoduleCocycles_iff_complex R A M n φ

/-- Membership in `hochschildBimoduleCoboundaries` corresponds to complex boundaries. -/
theorem mem_hochschildBimoduleCoboundaries_iff_complex (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    φ ∈ hochschildBimoduleCoboundaries R A M n ↔
      ∃ y : (hochschildBimoduleCochainComplex R A M).X ((ComplexShape.up ℕ).prev n),
        (hochschildBimoduleCochainComplex R A M).d ((ComplexShape.up ℕ).prev n) n y =
          (hochschildBimoduleCochainComplexXIso R A M n).inv φ :=
  PaperLib.HochschildCohomology.mem_bimoduleCoboundaries_iff_complex R A M n φ

namespace hochschildBimoduleCohomology

/-- The cohomology class in `Hⁿ(A, M)` represented by a Hochschild `n`-cocycle. -/
abbrev mk (n : ℕ) :
    hochschildBimoduleCocycles R A M n →ₗ[R] hochschildBimoduleCohomology R A M n :=
  PaperLib.HochschildCohomology.BimoduleCohomology.mk R A M n

/-- The cohomology class of a cocycle is the homology class of any cycle whose underlying
cochain coincides with it. -/
theorem mk_eq_homologyπ {n : ℕ} (φ : hochschildBimoduleCocycles R A M n)
    (z : (hochschildBimoduleCochainComplex R A M).cycles n)
    (hz : (hochschildBimoduleCochainComplexXIso R A M n).hom
      ((hochschildBimoduleCochainComplex R A M).iCycles n z) = φ) :
    mk R A M n φ = (hochschildBimoduleCochainComplex R A M).homologyπ n z :=
  PaperLib.HochschildCohomology.BimoduleCohomology.mk_eq_homologyπ R A M φ z hz

/-- Every Hochschild cohomology class is represented by a cocycle. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk R A M n) :=
  PaperLib.HochschildCohomology.BimoduleCohomology.mk_surjective R A M n

/-- A Hochschild cocycle represents zero in cohomology iff it is a coboundary. -/
theorem mk_eq_zero_iff (n : ℕ) (φ : hochschildBimoduleCocycles R A M n) :
    mk R A M n φ = 0 ↔
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n :=
  PaperLib.HochschildCohomology.BimoduleCohomology.mk_eq_zero_iff R A M n φ

/-- Two Hochschild cocycles represent the same cohomology class iff their difference is a
coboundary. -/
theorem mk_eq_mk_iff (n : ℕ) (φ ψ : hochschildBimoduleCocycles R A M n) :
    mk R A M n φ = mk R A M n ψ ↔
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) - ψ ∈
        hochschildBimoduleCoboundaries R A M n :=
  PaperLib.HochschildCohomology.BimoduleCohomology.mk_eq_mk_iff R A M n φ ψ

/-- In degree `0`, `mk` is injective because there are no nonzero `0`-coboundaries. -/
theorem mk_zero_injective : Function.Injective (mk R A M 0) :=
  PaperLib.HochschildCohomology.BimoduleCohomology.mk_zero_injective R A M

/-- `H⁰(A, M)` is linearly equivalent to the module of `0`-cocycles (centralizer elements). -/
abbrev zeroEquiv :
    hochschildBimoduleCohomology R A M 0 ≃ₗ[R] hochschildBimoduleCocycles R A M 0 :=
  PaperLib.HochschildCohomology.BimoduleCohomology.zeroCocyclesEquiv R A M

/-- Applying `zeroEquiv` to the class of a `0`-cocycle returns the cocycle. -/
theorem zeroEquiv_mk (φ : hochschildBimoduleCocycles R A M 0) :
    zeroEquiv R A M (mk R A M 0 φ) = φ :=
  PaperLib.HochschildCohomology.BimoduleCohomology.zeroCocyclesEquiv_mk R A M φ

/-- The inverse of `zeroEquiv` sends a `0`-cocycle to its cohomology class. -/
theorem zeroEquiv_symm_apply (φ : hochschildBimoduleCocycles R A M 0) :
    (zeroEquiv R A M).symm φ = mk R A M 0 φ :=
  PaperLib.HochschildCohomology.BimoduleCohomology.zeroCocyclesEquiv_symm_apply R A M φ

section Desc

variable {R A M} {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]

/-- Two semilinear maps out of Hochschild cohomology agree once they agree on classes of
cocycles. -/
@[ext]
theorem linearMap_ext {n : ℕ} {σ : R →+* S}
    {f g : hochschildBimoduleCohomology R A M n →ₛₗ[σ] N}
    (h : f ∘ₛₗ mk R A M n = g ∘ₛₗ mk R A M n) : f = g :=
  PaperLib.HochschildCohomology.BimoduleCohomology.semilinearMap_ext h

/-- A semilinear map on Hochschild cocycles that vanishes on coboundaries descends to a
semilinear map on cohomology. -/
@[expose]
def descSemilinear (n : ℕ) {σ : R →+* S}
    (f : hochschildBimoduleCocycles R A M n →ₛₗ[σ] N)
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0) :
    hochschildBimoduleCohomology R A M n →ₛₗ[σ] N :=
  PaperLib.HochschildCohomology.BimoduleCohomology.descSemilinear n f hf

/-- A descended semilinear map evaluates on the class of a cocycle as the original map. -/
@[simp]
theorem descSemilinear_mk (n : ℕ) {σ : R →+* S}
    (f : hochschildBimoduleCocycles R A M n →ₛₗ[σ] N)
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0)
    (φ : hochschildBimoduleCocycles R A M n) :
    descSemilinear n f hf (mk R A M n φ) = f φ :=
  PaperLib.HochschildCohomology.BimoduleCohomology.descSemilinear_mk n f hf φ

/-- A linear map on Hochschild cocycles vanishing on coboundaries descends to cohomology. -/
@[expose]
def desc (n : ℕ) {N' : Type*} [AddCommGroup N'] [Module R N']
    (f : hochschildBimoduleCocycles R A M n →ₗ[R] N')
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0) :
    hochschildBimoduleCohomology R A M n →ₗ[R] N' :=
  PaperLib.HochschildCohomology.BimoduleCohomology.desc n f hf

/-- A descended linear map evaluates on the class of a cocycle as the original map. -/
@[simp]
theorem desc_mk (n : ℕ) {N' : Type*} [AddCommGroup N'] [Module R N']
    (f : hochschildBimoduleCocycles R A M n →ₗ[R] N')
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0)
    (φ : hochschildBimoduleCocycles R A M n) :
    desc n f hf (mk R A M n φ) = f φ :=
  PaperLib.HochschildCohomology.BimoduleCohomology.desc_mk n f hf φ

/-- Composing `desc` with `mk` recovers the original map on cocycles. -/
@[simp]
theorem desc_comp_mk (n : ℕ) {N' : Type*} [AddCommGroup N'] [Module R N']
    (f : hochschildBimoduleCocycles R A M n →ₗ[R] N')
    (hf : ∀ φ : hochschildBimoduleCocycles R A M n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        hochschildBimoduleCoboundaries R A M n → f φ = 0) :
    desc n f hf ∘ₗ mk R A M n = f :=
  PaperLib.HochschildCohomology.BimoduleCohomology.desc_comp_mk n f hf

end Desc

end hochschildBimoduleCohomology

/-- For a symmetric bimodule (`∀ a m, a • m = op a • m`), `H¹(A, M)` is linearly equivalent to
the module of `1`-cocycles `Z¹(A, M)`. -/
abbrev hochschildBimoduleCohomologyOneEquivCocycles
    (hcomm : ∀ (a : A) (m : M), a • m = op a • m) :
    hochschildBimoduleCohomology R A M 1 ≃ₗ[R] hochschildBimoduleCocycles R A M 1 :=
  PaperLib.HochschildCohomology.BimoduleCohomology.oneEquivCocyclesOfComm R A M hcomm

/-- Applying `hochschildBimoduleCohomologyOneEquivCocycles` to the class of a `1`-cocycle
recovers the cocycle. -/
theorem hochschildBimoduleCohomologyOneEquivCocycles_mk
    (hcomm : ∀ (a : A) (m : M), a • m = op a • m)
    (φ : hochschildBimoduleCocycles R A M 1) :
    hochschildBimoduleCohomologyOneEquivCocycles R A M hcomm
        (hochschildBimoduleCohomology.mk R A M 1 φ) = φ :=
  PaperLib.HochschildCohomology.BimoduleCohomology.oneEquivCocyclesOfComm_mk R A M hcomm φ

/-- The inverse of `hochschildBimoduleCohomologyOneEquivCocycles` maps a `1`-cocycle to its
class in `H¹(A, M)`. -/
theorem hochschildBimoduleCohomologyOneEquivCocycles_symm_apply
    (hcomm : ∀ (a : A) (m : M), a • m = op a • m)
    (φ : hochschildBimoduleCocycles R A M 1) :
    (hochschildBimoduleCohomologyOneEquivCocycles R A M hcomm).symm φ =
      hochschildBimoduleCohomology.mk R A M 1 φ :=
  PaperLib.HochschildCohomology.BimoduleCohomology.oneEquivCocyclesOfComm_symm_apply R A M hcomm φ

end Complex

/-! ### Character and representation-character bimodules -/

section CharacterBimodule

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- An `R`-module `M` equipped with the symmetric `A`-bimodule structure induced by a character
`ε : A →ₐ[R] R`: both `a • m` and `op a • m` act by `ε a • m`. Wrapped as a `def` type synonym
so bimodule instances for distinct characters never overlap with each other or with `M`. -/
@[expose, nolint unusedArguments]
def CharacterBimodule (_ε : A →ₐ[R] R) (M : Type*) : Type _ := M

namespace CharacterBimodule

variable (ε : A →ₐ[R] R) (M : Type*)

/-- Embed an element of `M` into `CharacterBimodule ε M`. -/
@[expose]
def of (m : M) : CharacterBimodule ε M := m

/-- Extract the underlying element of `M` from `CharacterBimodule ε M`. -/
@[expose]
def val (m : CharacterBimodule ε M) : M := m

variable {ε M}

@[simp, grind =]
theorem val_of (m : M) : (of ε M m).val = m := rfl

@[simp, grind =]
theorem of_val (m : CharacterBimodule ε M) : of ε M m.val = m := rfl

@[ext]
theorem ext {m n : CharacterBimodule ε M} (h : m.val = n.val) : m = n := h

variable (ε M) [AddCommGroup M]

instance : AddCommGroup (CharacterBimodule ε M) := inferInstanceAs (AddCommGroup M)

@[simp, grind =]
theorem val_zero : (0 : CharacterBimodule ε M).val = 0 := rfl

@[simp, grind =]
theorem val_add (m n : CharacterBimodule ε M) : (m + n).val = m.val + n.val := rfl

@[simp, grind =]
theorem val_sub (m n : CharacterBimodule ε M) : (m - n).val = m.val - n.val := rfl

@[simp, grind =]
theorem val_neg (m : CharacterBimodule ε M) : (-m).val = -m.val := rfl

variable [Module R M]

instance : Module R (CharacterBimodule ε M) := inferInstanceAs (Module R M)

instance : SMul A (CharacterBimodule ε M) := ⟨fun a m ↦ of ε M (ε a • m.val)⟩

instance : SMul Aᵐᵒᵖ (CharacterBimodule ε M) := ⟨fun a m ↦ of ε M (ε a.unop • m.val)⟩

instance : Module A (CharacterBimodule ε M) where
  one_smul m := ext (by change ε 1 • m.val = m.val; simp)
  mul_smul a b m := ext (by change ε (a * b) • m.val = ε a • (ε b • m.val); simp [mul_smul])
  smul_zero a := ext (by change ε a • (0 : M) = 0; simp)
  smul_add a m n := ext (by change ε a • (m.val + n.val) = ε a • m.val + ε a • n.val; simp)
  add_smul a b m := ext (by
    change ε (a + b) • m.val = ε a • m.val + ε b • m.val
    simp [add_smul])
  zero_smul m := ext (by change ε 0 • m.val = 0; simp)

instance : Module Aᵐᵒᵖ (CharacterBimodule ε M) where
  one_smul m := ext (by change ε 1 • m.val = m.val; simp)
  mul_smul a b m := ext (by
    change ε (a * b).unop • m.val = ε a.unop • (ε b.unop • m.val)
    simp [mul_comm, mul_smul])
  smul_zero a := ext (by change ε a.unop • (0 : M) = 0; simp)
  smul_add a m n := ext (by
    change ε a.unop • (m.val + n.val) = ε a.unop • m.val + ε a.unop • n.val
    simp [smul_add])
  add_smul a b m := ext (by
    change ε (a + b).unop • m.val = ε a.unop • m.val + ε b.unop • m.val
    simp [add_smul])
  zero_smul m := ext (by change ε 0 • m.val = 0; simp)

instance : IsScalarTower R A (CharacterBimodule ε M) where
  smul_assoc r a m := ext (by change ε (r • a) • m.val = r • (ε a • m.val); simp [mul_smul])

instance : IsScalarTower R Aᵐᵒᵖ (CharacterBimodule ε M) where
  smul_assoc r a m := ext (by
    change ε (r • a).unop • m.val = r • (ε a.unop • m.val)
    simp [mul_smul])

instance : SMulCommClass A Aᵐᵒᵖ (CharacterBimodule ε M) where
  smul_comm a b m := ext (by
    change ε a • (ε b.unop • m.val) = ε b.unop • (ε a • m.val)
    rw [← mul_smul, ← mul_smul, mul_comm])

/-- Canonical `R`-linear equivalence between `CharacterBimodule ε M` and the underlying
`R`-module `M`. -/
@[expose]
def equiv : CharacterBimodule ε M ≃ₗ[R] M where
  toFun := val ε M
  invFun := of ε M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {ε M}

/-- Applying `CharacterBimodule.equiv` recovers the underlying value in `M`. -/
@[simp, grind =]
theorem equiv_apply (m : CharacterBimodule ε M) : equiv ε M m = m.val :=
  rfl

/-- Applying `(CharacterBimodule.equiv).symm` embeds an element of `M`. -/
@[simp, grind =]
theorem equiv_symm_apply (m : M) : (equiv ε M).symm m = of ε M m :=
  rfl

/-- Left `A`-action on `CharacterBimodule ε M` acts via `ε`. -/
@[simp, grind =]
theorem smul_eq (a : A) (m : CharacterBimodule ε M) : a • m = of ε M (ε a • m.val) :=
  rfl

/-- Right `Aᵐᵒᵖ`-action on `CharacterBimodule ε M` acts via `ε`. -/
@[simp, grind =]
theorem op_smul_eq (a : Aᵐᵒᵖ) (m : CharacterBimodule ε M) :
    a • m = of ε M (ε a.unop • m.val) :=
  rfl

@[simp, grind =]
theorem val_rsmul (r : R) (m : CharacterBimodule ε M) : (r • m).val = r • m.val := rfl

end CharacterBimodule

end CharacterBimodule

section RepCharacterBimodule

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- An `R`-module `M` equipped with the `(α, ε)`-bimodule structure induced by a representation
`α : A →ₐ[R] Module.End R M` on the left and a character `ε : A →ₐ[R] R` on the right:
`a • m = α a m` and `op a • m = ε a • m`. -/
@[expose, nolint unusedArguments]
def RepCharacterBimodule (_α : A →ₐ[R] Module.End R M) (_ε : A →ₐ[R] R) : Type _ := M

namespace RepCharacterBimodule

variable (α : A →ₐ[R] Module.End R M) (ε : A →ₐ[R] R)

/-- Embed an element of `M` into `RepCharacterBimodule α ε`. -/
@[expose]
def of (m : M) : RepCharacterBimodule α ε := m

/-- Extract the underlying element of `M` from `RepCharacterBimodule α ε`. -/
@[expose]
def val (m : RepCharacterBimodule α ε) : M := m

variable {α ε}

@[simp, grind =]
theorem val_of (m : M) : (of α ε m).val = m := rfl

@[simp, grind =]
theorem of_val (m : RepCharacterBimodule α ε) : of α ε m.val = m := rfl

@[ext]
theorem ext {m n : RepCharacterBimodule α ε} (h : m.val = n.val) : m = n := h

variable (α ε)

instance : AddCommGroup (RepCharacterBimodule α ε) := inferInstanceAs (AddCommGroup M)

instance : Module R (RepCharacterBimodule α ε) := inferInstanceAs (Module R M)

instance : SMul A (RepCharacterBimodule α ε) := ⟨fun a m ↦ of α ε (α a m.val)⟩

instance : SMul Aᵐᵒᵖ (RepCharacterBimodule α ε) := ⟨fun a m ↦ of α ε (ε a.unop • m.val)⟩

instance : Module A (RepCharacterBimodule α ε) where
  one_smul m := ext (by change α 1 m.val = m.val; simp)
  mul_smul a b m := ext (by change α (a * b) m.val = α a (α b m.val); simp)
  smul_zero a := ext (by change α a 0 = 0; simp)
  smul_add a m n := ext (by change α a (m.val + n.val) = α a m.val + α a n.val; simp)
  add_smul a b m := ext (by change α (a + b) m.val = α a m.val + α b m.val; simp)
  zero_smul m := ext (by change α 0 m.val = 0; simp)

instance : Module Aᵐᵒᵖ (RepCharacterBimodule α ε) where
  one_smul m := ext (by change ε 1 • m.val = m.val; simp)
  mul_smul a b m := ext (by
    change ε (a * b).unop • m.val = ε a.unop • (ε b.unop • m.val)
    simp [mul_comm, mul_smul])
  smul_zero a := ext (by change ε a.unop • (0 : M) = 0; simp)
  smul_add a m n := ext (by
    change ε a.unop • (m.val + n.val) = ε a.unop • m.val + ε a.unop • n.val
    simp [smul_add])
  add_smul a b m := ext (by
    change ε (a + b).unop • m.val = ε a.unop • m.val + ε b.unop • m.val
    simp [add_smul])
  zero_smul m := ext (by change ε 0 • m.val = 0; simp)

instance : IsScalarTower R A (RepCharacterBimodule α ε) where
  smul_assoc r a m := ext (by change α (r • a) m.val = r • α a m.val; simp)

instance : IsScalarTower R Aᵐᵒᵖ (RepCharacterBimodule α ε) where
  smul_assoc r a m := ext (by
    change ε (r • a).unop • m.val = r • (ε a.unop • m.val)
    simp [mul_smul])

instance : SMulCommClass A Aᵐᵒᵖ (RepCharacterBimodule α ε) where
  smul_comm a b m := ext (by
    change α a (ε b.unop • m.val) = ε b.unop • α a m.val
    simp)

/-- Canonical `R`-linear equivalence between `RepCharacterBimodule α ε` and the underlying
`R`-module `M`. -/
@[expose]
def equiv : RepCharacterBimodule α ε ≃ₗ[R] M where
  toFun := val α ε
  invFun := of α ε
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {α ε}

/-- Applying `RepCharacterBimodule.equiv` recovers the underlying value in `M`. -/
@[simp, grind =]
theorem equiv_apply (m : RepCharacterBimodule α ε) : equiv α ε m = m.val :=
  rfl

/-- Applying `(RepCharacterBimodule.equiv).symm` embeds an element of `M`. -/
@[simp, grind =]
theorem equiv_symm_apply (m : M) : (equiv α ε).symm m = of α ε m :=
  rfl

/-- Left `A`-action on `RepCharacterBimodule α ε` acts by `α`. -/
@[simp, grind =]
theorem smul_eq (a : A) (m : RepCharacterBimodule α ε) : a • m = of α ε (α a m.val) :=
  rfl

/-- Right `Aᵐᵒᵖ`-action on `RepCharacterBimodule α ε` acts via `ε`. -/
@[simp, grind =]
theorem op_smul_eq (a : Aᵐᵒᵖ) (m : RepCharacterBimodule α ε) :
    a • m = of α ε (ε a.unop • m.val) :=
  rfl

@[simp, grind =]
theorem val_zero : (0 : RepCharacterBimodule α ε).val = 0 := rfl

@[simp, grind =]
theorem val_add (m n : RepCharacterBimodule α ε) : (m + n).val = m.val + n.val := rfl

@[simp, grind =]
theorem val_sub (m n : RepCharacterBimodule α ε) : (m - n).val = m.val - n.val := rfl

@[simp, grind =]
theorem val_neg (m : RepCharacterBimodule α ε) : (-m).val = -m.val := rfl

@[simp, grind =]
theorem val_rsmul (r : R) (m : RepCharacterBimodule α ε) : (r • m).val = r • m.val := rfl

end RepCharacterBimodule

end RepCharacterBimodule

/-! ### Functorial pullback along character-preserving homomorphisms -/

section Pullback

variable {R A B C : Type*} [CommRing R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- Pullback of `CharacterBimodule`-valued cochains along a character-preserving algebra
homomorphism `φ : A →ₐ[R] B`. -/
@[expose]
def hochschildBimoduleCochainsComap {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (φ : A →ₐ[R] B) (_hε : εB.comp φ = εA) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) (CharacterBimodule εB M) →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (CharacterBimodule εA M) where
  toFun c :=
    ((CharacterBimodule.equiv εA M).symm.toLinearMap ∘ₗ
      (CharacterBimodule.equiv εB M).toLinearMap).compMultilinearMap
      (c.compLinearMap fun _ ↦ φ.toLinearMap)
  map_add' c₁ c₂ := by ext a; simp
  map_smul' r c := by ext a; simp

/-- Pointwise evaluation of `hochschildBimoduleCochainsComap`. -/
@[simp]
theorem hochschildBimoduleCochainsComap_apply {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (φ : A →ₐ[R] B) (hε : εB.comp φ = εA) (M : Type*) [AddCommGroup M] [Module R M]
    {n : ℕ} (c : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) (CharacterBimodule εB M))
    (a : Fin n → A) :
    hochschildBimoduleCochainsComap φ hε M n c a =
      CharacterBimodule.of εA M (c (φ ∘ a)).val :=
  rfl

/-- Pullback along a character-preserving homomorphism commutes with the Hochschild coboundary. -/
theorem hochschildBimoduleCoboundary_comap {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (φ : A →ₐ[R] B) (hε : εB.comp φ = εA) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) (c : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) (CharacterBimodule εB M)) :
    hochschildBimoduleCoboundary R A (CharacterBimodule εA M) n
        (hochschildBimoduleCochainsComap φ hε M n c) =
      hochschildBimoduleCochainsComap φ hε M (n + 1)
        (hochschildBimoduleCoboundary R B (CharacterBimodule εB M) n c) := by
  ext a
  rw [hochschildBimoduleCoboundary_apply, hochschildBimoduleCochainsComap_apply,
    hochschildBimoduleCoboundary_apply]
  simp only [CharacterBimodule.val_of]
  change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (hochschildBimoduleCoface R A (CharacterBimodule εA M) i
        (hochschildBimoduleCochainsComap φ hε M n c) a).val =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (hochschildBimoduleCoface R B (CharacterBimodule εB M) i c (φ ∘ a)).val
  simp only [← Int.cast_smul_eq_zsmul R]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  induction i using Fin.cases with
  | zero =>
    have hε0 : εB (φ (a 0)) = εA (a 0) := AlgHom.congr_fun hε (a 0)
    simp [hochschildBimoduleCoface_zero_apply, hε0, Function.comp_def, Fin.tail_def]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      have hεlast : εB (φ (a (Fin.last n))) = εA (a (Fin.last n)) :=
        AlgHom.congr_fun hε (a (Fin.last n))
      simp only [Fin.succ_last, hochschildBimoduleCoface_last_apply,
        hochschildBimoduleCochainsComap_apply, CharacterBimodule.op_smul_eq, unop_op,
        CharacterBimodule.val_of, Function.comp_def, Fin.init_def]
      rw [hεlast]
    | cast j =>
      simp only [hochschildBimoduleCoface_castSucc_succ_apply,
        hochschildBimoduleCochainsComap_apply, CharacterBimodule.val_of, Function.comp_def]
      congr 2
      ext k
      simp only [Fin.contractNth]
      split_ifs <;> simp [map_mul]

/-- Pullback sends `n`-cocycles to `n`-cocycles. -/
@[expose]
def hochschildBimoduleCocyclesComap {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (φ : A →ₐ[R] B) (hε : εB.comp φ = εA) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    hochschildBimoduleCocycles R B (CharacterBimodule εB M) n →ₗ[R]
      hochschildBimoduleCocycles R A (CharacterBimodule εA M) n where
  toFun c :=
    ⟨hochschildBimoduleCochainsComap φ hε M n c.val, by
      rw [mem_hochschildBimoduleCocycles_iff, hochschildBimoduleCoboundary_comap,
        (mem_hochschildBimoduleCocycles_iff _ _ _).1 c.property, map_zero]⟩
  map_add' c₁ c₂ := by ext a; simp
  map_smul' r c := by ext a; simp

/-- Coercion of `hochschildBimoduleCocyclesComap` to cochains. -/
@[simp]
theorem coe_hochschildBimoduleCocyclesComap {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (φ : A →ₐ[R] B) (hε : εB.comp φ = εA) (M : Type*) [AddCommGroup M] [Module R M]
    {n : ℕ} (c : hochschildBimoduleCocycles R B (CharacterBimodule εB M) n) :
    ((hochschildBimoduleCocyclesComap φ hε M n c :
      hochschildBimoduleCocycles R A (CharacterBimodule εA M) n) :
        MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (CharacterBimodule εA M)) =
      hochschildBimoduleCochainsComap φ hε M n c.val :=
  rfl

/-- Pullback sends `n`-coboundaries to `n`-coboundaries. -/
theorem hochschildBimoduleCochainsComap_mem_coboundaries {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (φ : A →ₐ[R] B) (hε : εB.comp φ = εA) (M : Type*) [AddCommGroup M] [Module R M]
    {n : ℕ} {c : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) (CharacterBimodule εB M)}
    (hc : c ∈ hochschildBimoduleCoboundaries R B (CharacterBimodule εB M) n) :
    hochschildBimoduleCochainsComap φ hε M n c ∈
      hochschildBimoduleCoboundaries R A (CharacterBimodule εA M) n := by
  cases n with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hc ⊢
    rw [hc, map_zero]
  | succ n =>
    obtain ⟨ψ, rfl⟩ := (mem_hochschildBimoduleCoboundaries_succ_iff R B _).1 hc
    exact (mem_hochschildBimoduleCoboundaries_succ_iff R A _).2
      ⟨hochschildBimoduleCochainsComap φ hε M n ψ,
        hochschildBimoduleCoboundary_comap φ hε M n ψ⟩

/-- Induced contravariant linear map on Hochschild cohomology `Hⁿ(B, M_εB) →ₗ[R] Hⁿ(A, M_εA)`. -/
def hochschildBimoduleCohomologyComap {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (φ : A →ₐ[R] B) (hε : εB.comp φ = εA) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    hochschildBimoduleCohomology R B (CharacterBimodule εB M) n →ₗ[R]
      hochschildBimoduleCohomology R A (CharacterBimodule εA M) n :=
  hochschildBimoduleCohomology.desc n
    ((hochschildBimoduleCohomology.mk R A (CharacterBimodule εA M) n).comp
      (hochschildBimoduleCocyclesComap φ hε M n))
    fun c hc ↦ by
      simp only [LinearMap.comp_apply, hochschildBimoduleCohomology.mk_eq_zero_iff,
        coe_hochschildBimoduleCocyclesComap]
      exact hochschildBimoduleCochainsComap_mem_coboundaries φ hε M hc

/-- `hochschildBimoduleCohomologyComap` sends the class of a cocycle to the class of its
pullback. -/
@[simp]
theorem hochschildBimoduleCohomologyComap_mk {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (φ : A →ₐ[R] B) (hε : εB.comp φ = εA) (M : Type*) [AddCommGroup M] [Module R M]
    {n : ℕ} (c : hochschildBimoduleCocycles R B (CharacterBimodule εB M) n) :
    hochschildBimoduleCohomologyComap φ hε M n
        (hochschildBimoduleCohomology.mk R B (CharacterBimodule εB M) n c) =
      hochschildBimoduleCohomology.mk R A (CharacterBimodule εA M) n
        (hochschildBimoduleCocyclesComap φ hε M n c) :=
  hochschildBimoduleCohomology.desc_mk n _ _ c

/-- Pullback along the identity homomorphism is the identity on cochains. -/
@[simp]
theorem hochschildBimoduleCochainsComap_id (ε : A →ₐ[R] R) (M : Type*) [AddCommGroup M]
    [Module R M] (n : ℕ) :
    hochschildBimoduleCochainsComap (εA := ε) (εB := ε) (AlgHom.id R A)
        (AlgHom.comp_id ε) M n = LinearMap.id := by
  ext c a
  simp

/-- Pullback along a composition of homomorphisms is contravariantly functorial on cochains. -/
theorem hochschildBimoduleCochainsComap_comp {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    {εC : C →ₐ[R] R} (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C)
    (hφ : εB.comp φ = εA) (hψ : εC.comp ψ = εB) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    hochschildBimoduleCochainsComap (ψ.comp φ)
        (by rw [← AlgHom.comp_assoc, hψ, hφ]) M n =
      (hochschildBimoduleCochainsComap φ hφ M n).comp
        (hochschildBimoduleCochainsComap ψ hψ M n) := by
  ext c a
  simp [Function.comp_def]

/-- Pullback along the identity homomorphism is the identity on Hochschild cohomology. -/
@[simp]
theorem hochschildBimoduleCohomologyComap_id (ε : A →ₐ[R] R) (M : Type*) [AddCommGroup M]
    [Module R M] (n : ℕ) :
    hochschildBimoduleCohomologyComap (εA := ε) (εB := ε) (AlgHom.id R A)
        (AlgHom.comp_id ε) M n = LinearMap.id := by
  refine hochschildBimoduleCohomology.linearMap_ext (LinearMap.ext fun c ↦ ?_)
  simp only [LinearMap.comp_apply, hochschildBimoduleCohomologyComap_mk, LinearMap.id_apply]
  congr 1

/-- Pullback along a composition of homomorphisms is contravariantly functorial on Hochschild
cohomology. -/
theorem hochschildBimoduleCohomologyComap_comp {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    {εC : C →ₐ[R] R} (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C)
    (hφ : εB.comp φ = εA) (hψ : εC.comp ψ = εB) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    hochschildBimoduleCohomologyComap (ψ.comp φ)
        (by rw [← AlgHom.comp_assoc, hψ, hφ]) M n =
      (hochschildBimoduleCohomologyComap φ hφ M n).comp
        (hochschildBimoduleCohomologyComap ψ hψ M n) := by
  refine hochschildBimoduleCohomology.linearMap_ext (LinearMap.ext fun c ↦ ?_)
  simp only [LinearMap.comp_apply, hochschildBimoduleCohomologyComap_mk]
  congr 1

end Pullback

/-! ### Normalization of 2-cocycles and Bichon--Franz--Gerhold Lemma 5.4 -/

section TwoCocycle

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (ε : A →ₐ[R] R)

private theorem hochschildBimoduleCoboundary_two_apply
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) (x y z : A) :
    hochschildBimoduleCoboundary R A (CharacterBimodule ε R) 2 c ![x, y, z] =
      x • c ![y, z] - c ![x * y, z] + c ![x, y * z] - op z • c ![x, y] := by
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_two]
  have h1 : Fin.tail ![x, y, z] = ![y, z] := by ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (0 : Fin 2).castSucc (· * ·) ![x, y, z] = ![x * y, z] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth (1 : Fin 2).castSucc (· * ·) ![x, y, z] = ![x, y * z] := by
    ext i; fin_cases i <;> rfl
  have h4 : Fin.init ![x, y, z] = ![x, y] := by ext i; fin_cases i <;> rfl
  simp only [Nat.reduceAdd, Fin.isValue, Fin.val_zero, pow_one, neg_smul, one_zsmul,
    Fin.val_one, h1, h2, h3, h4]
  rw [show Fin.last 2 = (2 : Fin 3) by rfl, Matrix.cons_val_two,
    show (-1 : ℤ) ^ 2 = 1 by decide, show (-1 : ℤ) ^ 3 = -1 by decide,
    one_zsmul, neg_smul, one_zsmul]
  dsimp [Matrix.vecHead, Matrix.vecTail]
  abel

/-- Explicit `2`-cocycle identity for `CharacterBimodule ε R`. -/
theorem mem_cocycles_two_iff
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) :
    c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2 ↔
      ∀ x y z : A,
        ε x * (c ![y, z]).val - (c ![x * y, z]).val +
          (c ![x, y * z]).val - ε z * (c ![x, y]).val = 0 := by
  rw [mem_hochschildBimoduleCocycles_iff]
  constructor
  · intro hc x y z
    have h0 := congrArg (fun m ↦ (m ![x, y, z]).val) hc
    rw [zero_apply, CharacterBimodule.val_zero, hochschildBimoduleCoboundary_two_apply] at h0
    simpa [smul_eq_mul] using h0
  · intro h
    ext a
    have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
    rw [ha, hochschildBimoduleCoboundary_two_apply, zero_apply, CharacterBimodule.val_zero]
    simpa [smul_eq_mul] using h (a 0) (a 1) (a 2)

/-- A `2`-cocycle in `CharacterBimodule ε R` vanishing at `(1, 1)` vanishes on `(1, a)` for all
`a : A`. -/
theorem mem_cocycles_two_map_one_left
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)}
    (hc : c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2)
    (h11 : c ![1, 1] = 0) (a : A) :
    c ![1, a] = 0 := by
  have h := (mem_cocycles_two_iff ε c).1 hc 1 1 a
  simp only [map_one, one_mul, mul_one, h11, CharacterBimodule.val_zero, mul_zero,
    sub_zero] at h
  exact CharacterBimodule.ext (by simpa using h)

/-- A `2`-cocycle in `CharacterBimodule ε R` vanishing at `(1, 1)` vanishes on `(a, 1)` for all
`a : A`. -/
theorem mem_cocycles_two_map_one_right
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)}
    (hc : c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2)
    (h11 : c ![1, 1] = 0) (a : A) :
    c ![a, 1] = 0 := by
  have h := (mem_cocycles_two_iff ε c).1 hc a 1 1
  simp only [h11, CharacterBimodule.val_zero, mul_zero, mul_one, map_one, one_mul,
    zero_sub] at h
  exact CharacterBimodule.ext (by simpa using h)

/-- Normalization of a `2`-cocycle `c` with coefficients in `CharacterBimodule ε R` by subtracting
the `1`-coboundary of `c ![1, 1] • ε`. -/
def normalizedTwoCocycleSub
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R) :=
  c - hochschildBimoduleCoboundary R A (CharacterBimodule ε R) 1
    (MultilinearMap.ofSubsingleton (RingHom.id R) A (CharacterBimodule ε R) (0 : Fin 1)
      (CharacterBimodule.equiv ε R (c ![1, 1]) •
        ((CharacterBimodule.equiv ε R).symm.toLinearMap ∘ₗ ε.toLinearMap)))

/-- The normalized representative of a `2`-cocycle is again a `2`-cocycle. -/
theorem normalizedTwoCocycleSub_mem_cocycles
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)}
    (hc : c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2) :
    normalizedTwoCocycleSub ε c ∈
      hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2 := by
  refine (hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2).sub_mem hc ?_
  exact hochschildBimoduleCoboundaries_le_cocycles R A (CharacterBimodule ε R) 2
    ((mem_hochschildBimoduleCoboundaries_succ_iff R A (CharacterBimodule ε R)).2 ⟨_, rfl⟩)

/-- The normalized representative vanishes at `(1, 1)`. -/
@[simp]
theorem normalizedTwoCocycleSub_map_one_one
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) :
    normalizedTwoCocycleSub ε c ![1, 1] = 0 := by
  have h1 : (fun _ : Fin 2 ↦ (1 : A)) = ![1, 1] := by ext i; fin_cases i <;> rfl
  dsimp only [normalizedTwoCocycleSub]
  rw [sub_apply, ← h1, hochschildBimoduleCoboundary_ofSubsingleton]
  ext
  simp [h1]

/-- If `c` is a `2`-cocycle, its normalized representative vanishes on `(1, a)`. -/
@[simp]
theorem normalizedTwoCocycleSub_map_one_left
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)}
    (hc : c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2) (a : A) :
    normalizedTwoCocycleSub ε c ![1, a] = 0 :=
  mem_cocycles_two_map_one_left ε (normalizedTwoCocycleSub_mem_cocycles ε hc)
    (normalizedTwoCocycleSub_map_one_one ε c) a

/-- If `c` is a `2`-cocycle, its normalized representative vanishes on `(a, 1)`. -/
@[simp]
theorem normalizedTwoCocycleSub_map_one_right
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)}
    (hc : c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2) (a : A) :
    normalizedTwoCocycleSub ε c ![a, 1] = 0 :=
  mem_cocycles_two_map_one_right ε (normalizedTwoCocycleSub_mem_cocycles ε hc)
    (normalizedTwoCocycleSub_map_one_one ε c) a

/-- The normalized representative has the same Hochschild cohomology class in `H²(A, R_ε)` as
`c`. -/
theorem mk_normalizedTwoCocycleSub
    (c : hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2) :
    hochschildBimoduleCohomology.mk R A (CharacterBimodule ε R) 2
        ⟨normalizedTwoCocycleSub ε c.val, normalizedTwoCocycleSub_mem_cocycles ε c.property⟩ =
      hochschildBimoduleCohomology.mk R A (CharacterBimodule ε R) 2 c := by
  rw [hochschildBimoduleCohomology.mk_eq_mk_iff]
  refine (mem_hochschildBimoduleCoboundaries_succ_iff R A (CharacterBimodule ε R)).2 ?_
  refine ⟨-(MultilinearMap.ofSubsingleton (RingHom.id R) A (CharacterBimodule ε R) (0 : Fin 1)
    (CharacterBimodule.equiv ε R (c.val ![1, 1]) •
      ((CharacterBimodule.equiv ε R).symm.toLinearMap ∘ₗ ε.toLinearMap))), ?_⟩
  rw [map_neg]
  dsimp only [normalizedTwoCocycleSub]
  abel

private theorem multilinear_two_add_right
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) (a b₁ b₂ : A) :
    c ![a, b₁ + b₂] = c ![a, b₁] + c ![a, b₂] := by
  have h12 : ![a, b₁ + b₂] = Function.update ![a, b₁] 1 (b₁ + b₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![a, b₁] = Function.update ![a, b₁] 1 b₁ := by ext i; fin_cases i <;> rfl
  have h2 : ![a, b₂] = Function.update ![a, b₁] 1 b₂ := by ext i; fin_cases i <;> rfl
  rw [h12, c.map_update_add, ← h1, ← h2]

private theorem multilinear_two_smul_right
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) (a : A) (r : R)
    (b : A) : c ![a, r • b] = r • c ![a, b] := by
  have h12 : ![a, r • b] = Function.update ![a, b] 1 (r • b) := by ext i; fin_cases i <;> rfl
  have h1 : ![a, b] = Function.update ![a, b] 1 b := by ext i; fin_cases i <;> rfl
  rw [h12, c.map_update_smul, ← h1]; rfl

private theorem multilinear_two_add_left
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) (a₁ a₂ b : A) :
    c ![a₁ + a₂, b] = c ![a₁, b] + c ![a₂, b] := by
  have h12 : ![a₁ + a₂, b] = Function.update ![a₁, b] 0 (a₁ + a₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![a₁, b] = Function.update ![a₁, b] 0 a₁ := by ext i; fin_cases i <;> rfl
  have h2 : ![a₂, b] = Function.update ![a₁, b] 0 a₂ := by ext i; fin_cases i <;> rfl
  rw [h12, c.map_update_add, ← h1, ← h2]

private theorem multilinear_two_smul_left
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) (r : R)
    (a b : A) : c ![r • a, b] = r • c ![a, b] := by
  have h12 : ![r • a, b] = Function.update ![a, b] 0 (r • a) := by ext i; fin_cases i <;> rfl
  have h1 : ![a, b] = Function.update ![a, b] 0 a := by ext i; fin_cases i <;> rfl
  rw [h12, c.map_update_smul, ← h1]; rfl

private theorem multilinear_two_sub_right
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) (a b₁ b₂ : A) :
    c ![a, b₁ - b₂] = c ![a, b₁] - c ![a, b₂] := by
  have hneg : c ![a, -b₂] = -c ![a, b₂] := by
    have := multilinear_two_smul_right ε c a (-1 : R) b₂
    simpa using this
  rw [sub_eq_add_neg, multilinear_two_add_right, hneg, ← sub_eq_add_neg]

private theorem multilinear_two_zero_right
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)) (a : A) :
    c ![a, 0] = 0 := by
  have h := multilinear_two_smul_right ε c a (0 : R) 0
  simpa using h

/-- The `3 × 3` block-upper-triangular linear representation on `R × ker ε × R` attached to a
`2`-cochain `c : A × A → R_ε` and an `R`-linear map `s : A →ₗ[R] R` (Bichon--Franz--Gerhold,
Lemma 5.4). -/
@[expose]
def characterExtensionLinearMap
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R))
    (s : A →ₗ[R] R) :
    A →ₗ[R] Module.End R (R × LinearMap.ker ε.toLinearMap × R) where
  toFun a :=
    { toFun v :=
        (ε a * v.1 + (c ![a, (v.2.1 : A)]).val + s a * v.2.2,
          ⟨a * (v.2.1 : A) + v.2.2 • (a - algebraMap R A (ε a)), by
            have hy : ε (v.2.1 : A) = 0 := LinearMap.mem_ker.1 v.2.1.property
            simp [LinearMap.mem_ker, hy]⟩,
          ε a * v.2.2)
      map_add' v w := by
        ext
        · simp only [Prod.fst_add, Prod.snd_add]
          change ε a * (v.1 + w.1) + (c ![a, (v.2.1 : A) + (w.2.1 : A)]).val +
              s a * (v.2.2 + w.2.2) =
            ε a * v.1 + (c ![a, (v.2.1 : A)]).val + s a * v.2.2 +
              (ε a * w.1 + (c ![a, (w.2.1 : A)]).val + s a * w.2.2)
          rw [multilinear_two_add_right, CharacterBimodule.val_add]
          ring
        · simp [mul_add, add_smul]; abel
        · simp [mul_add]
      map_smul' r v := by
        ext
        · simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul,
            multilinear_two_smul_right, CharacterBimodule.val_rsmul, smul_eq_mul,
            RingHom.id_apply]
          ring
        · simp only [Prod.smul_snd, smul_eq_mul, mul_comm, RingHom.id_apply]
          change a * (r • (v.2.1 : A)) + (r * v.2.2) • (a - algebraMap R A (ε a)) =
            r • (a * (v.2.1 : A) + v.2.2 • (a - algebraMap R A (ε a)))
          rw [mul_smul_comm, smul_add, mul_smul]
        · simp [smul_eq_mul]; ring }
  map_add' a b := by
    refine LinearMap.ext fun v ↦ Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ε (a + b) * v.1 + (c ![a + b, (v.2.1 : A)]).val + s (a + b) * v.2.2 =
        (ε a * v.1 + (c ![a, (v.2.1 : A)]).val + s a * v.2.2) +
          (ε b * v.1 + (c ![b, (v.2.1 : A)]).val + s b * v.2.2)
      rw [multilinear_two_add_left, CharacterBimodule.val_add, map_add, map_add]
      ring
    · apply Subtype.ext
      change (a + b) * (v.2.1 : A) + v.2.2 • (a + b - algebraMap R A (ε (a + b))) =
        a * (v.2.1 : A) + v.2.2 • (a - algebraMap R A (ε a)) +
          (b * (v.2.1 : A) + v.2.2 • (b - algebraMap R A (ε b)))
      simp only [map_add, add_mul, add_sub_add_comm, smul_add]
      abel
    · simp [add_mul]
  map_smul' r a := by
    refine LinearMap.ext fun v ↦ Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ε (r • a) * v.1 + (c ![r • a, (v.2.1 : A)]).val + s (r • a) * v.2.2 =
        r * (ε a * v.1 + (c ![a, (v.2.1 : A)]).val + s a * v.2.2)
      rw [multilinear_two_smul_left, CharacterBimodule.val_rsmul, map_smul, map_smul, smul_eq_mul]
      ring
    · apply Subtype.ext
      change (r • a) * (v.2.1 : A) + v.2.2 • (r • a - algebraMap R A (ε (r • a))) =
        r • (a * (v.2.1 : A) + v.2.2 • (a - algebraMap R A (ε a)))
      simp only [map_smul, smul_eq_mul, smul_mul_assoc, Algebra.algebraMap_eq_smul_one, smul_add]
      rw [smul_sub, mul_smul, ← mul_smul, ← mul_smul]
      congr 2
      rw [← smul_sub, mul_comm v.2.2 r, mul_smul]
    · simp [smul_eq_mul]; ring

/-- Pointwise evaluation of `characterExtensionLinearMap`. -/
@[simp]
theorem characterExtensionLinearMap_apply
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R))
    (s : A →ₗ[R] R) (a : A) (x : R) (y : LinearMap.ker ε.toLinearMap) (z : R) :
    characterExtensionLinearMap ε c s a (x, y, z) =
      (ε a * x + (c ![a, (y : A)]).val + s a * z,
        ⟨a * (y : A) + z • (a - algebraMap R A (ε a)), by
          have hy : ε (y : A) = 0 := LinearMap.mem_ker.1 y.property
          simp [LinearMap.mem_ker, hy]⟩,
        ε a * z) :=
  rfl

/-- **Bichon--Franz--Gerhold (2017), Lemma 5.4**: for a normalized `2`-cocycle `c` with
coefficients in `CharacterBimodule ε R`, `characterExtensionLinearMap ε c s` is a unital
`R`-algebra homomorphism iff `c = -δ¹ s`. -/
theorem isAlgHom_characterExtension_neg_iff
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)}
    (hc : c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2)
    (h11 : c ![1, 1] = 0) (s : A →ₗ[R] R) :
    (characterExtensionLinearMap ε c s 1 = 1 ∧
      ∀ a b : A, characterExtensionLinearMap ε c s (a * b) =
        characterExtensionLinearMap ε c s a * characterExtensionLinearMap ε c s b) ↔
      c = -hochschildBimoduleCoboundary R A (CharacterBimodule ε R) 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A (CharacterBimodule ε R) (0 : Fin 1)
          ((CharacterBimodule.equiv ε R).symm.toLinearMap ∘ₗ s)) := by
  have h1l : ∀ b : A, c ![1, b] = 0 := mem_cocycles_two_map_one_left ε hc h11
  have h1r : ∀ a : A, c ![a, 1] = 0 := mem_cocycles_two_map_one_right ε hc h11
  constructor
  · rintro ⟨_, hmul⟩
    have hs : ∀ a b : A, s (a * b) = ε a * s b + (c ![a, b]).val + s a * ε b := by
      intro a b
      have h0 := congrArg (fun f : Module.End R _ ↦
        (f ((0 : R), (0 : LinearMap.ker ε.toLinearMap), (1 : R))).1) (hmul a b)
      simp only [mul_apply_eq_comp, characterExtensionLinearMap_apply, ZeroMemClass.coe_zero,
        mul_zero, zero_add, mul_one, one_smul, multilinear_two_zero_right,
        multilinear_two_sub_right, multilinear_two_smul_right, Algebra.algebraMap_eq_smul_one,
        h1r a, CharacterBimodule.val_zero, smul_zero, sub_zero] at h0
      exact h0
    ext t
    have ht : t = ![t 0, t 1] := by ext i; fin_cases i <;> rfl
    rw [ht, neg_apply, CharacterBimodule.val_neg,
      hochschildBimoduleCoboundary_ofSubsingleton]
    simp only [CharacterBimodule.smul_eq, CharacterBimodule.op_smul_eq, unop_op,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, CharacterBimodule.equiv_symm_apply,
      CharacterBimodule.val_of, Matrix.cons_val_zero, Matrix.cons_val_one,
      CharacterBimodule.val_add, CharacterBimodule.val_sub, smul_eq_mul, hs (t 0) (t 1)]
    ring
  · intro hceq
    have hs : ∀ a b : A, s (a * b) = ε a * s b + (c ![a, b]).val + s a * ε b := by
      intro a b
      have h0 := congrArg (fun m ↦ (m ![a, b]).val) hceq
      rw [neg_apply, CharacterBimodule.val_neg,
        hochschildBimoduleCoboundary_ofSubsingleton] at h0
      simp only [CharacterBimodule.smul_eq, CharacterBimodule.op_smul_eq, unop_op,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, CharacterBimodule.equiv_symm_apply,
        CharacterBimodule.val_of, Matrix.cons_val_zero, Matrix.cons_val_one,
        CharacterBimodule.val_add, CharacterBimodule.val_sub, smul_eq_mul] at h0
      rw [h0]
      ring
    have hs1 : s 1 = 0 := by
      have h := hs 1 1
      simp only [mul_one, map_one, one_mul, h11, CharacterBimodule.val_zero, add_zero] at h
      have h' : s 1 + s 1 - s 1 = s 1 - s 1 := congrArg (· - s 1) h.symm
      simpa using h'
    refine ⟨?_, ?_⟩
    · refine LinearMap.ext fun ⟨x, y, z⟩ ↦ Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)
      · simp [characterExtensionLinearMap_apply, h1l, hs1]
      · simp [characterExtensionLinearMap_apply]
      · simp [characterExtensionLinearMap_apply]
    · intro a b
      refine LinearMap.ext fun ⟨x, y, z⟩ ↦ Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)
      · simp only [mul_apply_eq_comp, characterExtensionLinearMap_apply,
          multilinear_two_add_right, multilinear_two_sub_right, multilinear_two_smul_right,
          Algebra.algebraMap_eq_smul_one, h1r a, CharacterBimodule.val_add,
          CharacterBimodule.val_rsmul, smul_zero, sub_zero, smul_eq_mul, hs a b, map_mul]
        have hy : ε (y : A) = 0 := LinearMap.mem_ker.1 y.property
        have hc2 := (mem_cocycles_two_iff ε c).1 hc a b (y : A)
        rw [hy, zero_mul, sub_zero] at hc2
        have hc2' : (c ![a * b, (y : A)]).val =
            ε a * (c ![b, (y : A)]).val + (c ![a, b * (y : A)]).val := by
          apply eq_of_sub_eq_zero
          rw [← neg_zero, ← hc2]
          ring
        rw [hc2']
        ring
      · simp only [mul_apply_eq_comp, characterExtensionLinearMap_apply, map_mul,
          Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_sub, mul_one, smul_sub,
          smul_smul, mul_assoc]
        rw [mul_comm (ε b) z, mul_left_comm z (ε b) (ε a)]
        abel
      · simp only [mul_apply_eq_comp, characterExtensionLinearMap_apply, map_mul]
        ring

/-- The unital `R`-algebra homomorphism `A →ₐ[R] Module.End R (R × ker ε × R)` associated to a
normalized `2`-cocycle `c` and a splitting `s` satisfying `c = -δ¹ s`. -/
@[expose]
def characterExtension
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)}
    (hc : c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2)
    (h11 : c ![1, 1] = 0) (s : A →ₗ[R] R)
    (hs : c = -hochschildBimoduleCoboundary R A (CharacterBimodule ε R) 1
      (MultilinearMap.ofSubsingleton (RingHom.id R) A (CharacterBimodule ε R) (0 : Fin 1)
        ((CharacterBimodule.equiv ε R).symm.toLinearMap ∘ₗ s))) :
    A →ₐ[R] Module.End R (R × LinearMap.ker ε.toLinearMap × R) :=
  AlgHom.ofLinearMap (characterExtensionLinearMap ε c s)
    ((isAlgHom_characterExtension_neg_iff ε hc h11 s).2 hs).1
    ((isAlgHom_characterExtension_neg_iff ε hc h11 s).2 hs).2

/-- Evaluation of `characterExtension` agrees with `characterExtensionLinearMap`. -/
@[simp]
theorem characterExtension_apply
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε R)}
    (hc : c ∈ hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2)
    (h11 : c ![1, 1] = 0) (s : A →ₗ[R] R)
    (hs : c = -hochschildBimoduleCoboundary R A (CharacterBimodule ε R) 1
      (MultilinearMap.ofSubsingleton (RingHom.id R) A (CharacterBimodule ε R) (0 : Fin 1)
        ((CharacterBimodule.equiv ε R).symm.toLinearMap ∘ₗ s)))
    (a : A) :
    characterExtension ε hc h11 s hs a = characterExtensionLinearMap ε c s a :=
  rfl

/-- Cohomological splitting criterion (Bichon--Franz--Gerhold, Lemma 5.4): a normalized
`2`-cocycle `c` represents `0` in `H²(A, R_ε)` iff there exists `s : A →ₗ[R] R` making
`characterExtensionLinearMap ε c s` a unital `R`-algebra homomorphism. -/
theorem mk_two_eq_zero_iff_exists_characterExtension
    {c : hochschildBimoduleCocycles R A (CharacterBimodule ε R) 2}
    (h11 : c.val ![1, 1] = 0) :
    hochschildBimoduleCohomology.mk R A (CharacterBimodule ε R) 2 c = 0 ↔
      ∃ s : A →ₗ[R] R, characterExtensionLinearMap ε c.val s 1 = 1 ∧
        ∀ a b : A, characterExtensionLinearMap ε c.val s (a * b) =
          characterExtensionLinearMap ε c.val s a * characterExtensionLinearMap ε c.val s b := by
  rw [hochschildBimoduleCohomology.mk_eq_zero_iff, mem_hochschildBimoduleCoboundaries_succ_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    let s : A →ₗ[R] R := -((CharacterBimodule.equiv ε R).toLinearMap ∘ₗ
      (MultilinearMap.ofSubsingleton (RingHom.id R) A
        (CharacterBimodule ε R) (0 : Fin 1)).symm ψ)
    refine ⟨s, (isAlgHom_characterExtension_neg_iff ε c.property h11 s).2 ?_⟩
    have hof : MultilinearMap.ofSubsingleton (RingHom.id R) A (CharacterBimodule ε R) (0 : Fin 1)
        ((CharacterBimodule.equiv ε R).symm.toLinearMap ∘ₗ s) = -ψ := by
      ext a
      have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
      rw [ha]
      simp [s, MultilinearMap.ofSubsingleton]
    rw [hof, map_neg, neg_neg, hψ]
  · rintro ⟨s, hs⟩
    have hceq := (isAlgHom_characterExtension_neg_iff ε c.property h11 s).1 hs
    refine ⟨-(MultilinearMap.ofSubsingleton (RingHom.id R) A (CharacterBimodule ε R) (0 : Fin 1)
      ((CharacterBimodule.equiv ε R).symm.toLinearMap ∘ₗ s)), ?_⟩
    rw [map_neg, ← hceq]

end TwoCocycle

/-! ### Non-degeneracy checks -/

section Examples

/-- Over `DualNumber ℚ`, the projection character `TrivSqZeroExt.fstHom` admits a normalized
`2`-cocycle whose class in `H²` is nonzero. -/
example :
    ∃ c : hochschildBimoduleCocycles ℚ (DualNumber ℚ)
      (CharacterBimodule (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ℚ) 2,
      hochschildBimoduleCohomology.mk ℚ (DualNumber ℚ)
        (CharacterBimodule (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ℚ) 2 c ≠ 0 := by
  let ε : DualNumber ℚ →ₐ[ℚ] ℚ := TrivSqZeroExt.fstHom ℚ ℚ ℚ
  let c : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ DualNumber ℚ) (CharacterBimodule ε ℚ) :=
    MultilinearMap.mk' (fun a ↦ CharacterBimodule.of ε ℚ ((a 0).snd * (a 1).snd))
      (fun m i x y ↦ by
        fin_cases i
        · exact CharacterBimodule.ext (by simp [add_mul])
        · exact CharacterBimodule.ext (by simp [mul_add]))
      (fun m i r x ↦ by
        fin_cases i
        · exact CharacterBimodule.ext (by simp [smul_eq_mul, mul_assoc])
        · exact CharacterBimodule.ext (by simp [smul_eq_mul]; ring))
  have hc : c ∈ hochschildBimoduleCocycles ℚ (DualNumber ℚ) (CharacterBimodule ε ℚ) 2 := by
    rw [mem_cocycles_two_iff]
    intro x y z
    change (TrivSqZeroExt.fst x) * (y.snd * z.snd) - ((x * y).snd * z.snd) +
        (x.snd * (y * z).snd) - (TrivSqZeroExt.fst z) * (x.snd * y.snd) = 0
    simp only [DualNumber.snd_mul]
    ring
  refine ⟨⟨c, hc⟩, fun h0 ↦ ?_⟩
  rw [hochschildBimoduleCohomology.mk_eq_zero_iff,
    mem_hochschildBimoduleCoboundaries_succ_iff] at h0
  obtain ⟨ψ, hψ⟩ := h0
  have hval := congrArg (fun m ↦ (m ![DualNumber.eps, DualNumber.eps]).val) hψ
  have h1 : (fun _ : Fin 2 ↦ (DualNumber.eps : DualNumber ℚ)) =
      ![DualNumber.eps, DualNumber.eps] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hψ' : ψ = MultilinearMap.ofSubsingleton (RingHom.id ℚ) (DualNumber ℚ)
      (CharacterBimodule ε ℚ) (0 : Fin 1)
      ((MultilinearMap.ofSubsingleton (RingHom.id ℚ) (DualNumber ℚ) (CharacterBimodule ε ℚ)
        (0 : Fin 1)).symm ψ) :=
    ((MultilinearMap.ofSubsingleton (RingHom.id ℚ) (DualNumber ℚ) (CharacterBimodule ε ℚ)
      (0 : Fin 1)).apply_symm_apply ψ).symm
  rw [hψ', ← h1, hochschildBimoduleCoboundary_ofSubsingleton] at hval
  simp only [CharacterBimodule.smul_eq, CharacterBimodule.op_smul_eq, unop_op,
    DualNumber.eps_mul_eps, map_zero, CharacterBimodule.val_add, CharacterBimodule.val_sub,
    CharacterBimodule.val_of] at hval
  have hfst : ε (DualNumber.eps : DualNumber ℚ) = 0 := rfl
  rw [hfst, zero_smul] at hval
  dsimp only [c, ε] at hval
  simp only [MultilinearMap.mk'_apply, CharacterBimodule.val_of, CharacterBimodule.val_zero,
    sub_zero, add_zero, DualNumber.snd_eps, mul_one] at hval
  norm_num at hval

/-- On `ℚ × ℚ`, `characterExtension` yields a nontrivial unital algebra homomorphism for a
nonzero normalized `2`-coboundary. -/
example :
    ∃ (ε : ℚ × ℚ →ₐ[ℚ] ℚ)
      (c : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ ℚ × ℚ) (CharacterBimodule ε ℚ))
      (hc : c ∈ hochschildBimoduleCocycles ℚ (ℚ × ℚ) (CharacterBimodule ε ℚ) 2)
      (h11 : c ![1, 1] = 0) (s : ℚ × ℚ →ₗ[ℚ] ℚ)
      (hs : c = -hochschildBimoduleCoboundary ℚ (ℚ × ℚ) (CharacterBimodule ε ℚ) 1
        (MultilinearMap.ofSubsingleton (RingHom.id ℚ) (ℚ × ℚ) (CharacterBimodule ε ℚ) (0 : Fin 1)
          ((CharacterBimodule.equiv ε ℚ).symm.toLinearMap ∘ₗ s))),
      characterExtension ε hc h11 s hs (0, 1) ≠ 0 := by
  let ε : ℚ × ℚ →ₐ[ℚ] ℚ := AlgHom.fst ℚ ℚ ℚ
  let s : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ - LinearMap.fst ℚ ℚ ℚ
  let ψ := MultilinearMap.ofSubsingleton (RingHom.id ℚ) (ℚ × ℚ) (CharacterBimodule ε ℚ) (0 : Fin 1)
    ((CharacterBimodule.equiv ε ℚ).symm.toLinearMap ∘ₗ s)
  let c := -hochschildBimoduleCoboundary ℚ (ℚ × ℚ) (CharacterBimodule ε ℚ) 1 ψ
  have hc : c ∈ hochschildBimoduleCocycles ℚ (ℚ × ℚ) (CharacterBimodule ε ℚ) 2 := by
    refine (hochschildBimoduleCocycles ℚ (ℚ × ℚ) (CharacterBimodule ε ℚ) 2).neg_mem ?_
    exact hochschildBimoduleCoboundaries_le_cocycles ℚ (ℚ × ℚ) (CharacterBimodule ε ℚ) 2
      ((mem_hochschildBimoduleCoboundaries_succ_iff ℚ (ℚ × ℚ) (CharacterBimodule ε ℚ)).2
        ⟨ψ, rfl⟩)
  have h11 : c ![1, 1] = 0 := by
    have h1 : (fun _ : Fin 2 ↦ (1 : ℚ × ℚ)) = ![1, 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [← h1]
    simp only [c, ψ, neg_apply, hochschildBimoduleCoboundary_ofSubsingleton,
      CharacterBimodule.smul_eq, CharacterBimodule.op_smul_eq, unop_op]
    apply CharacterBimodule.ext
    simp [s, ε]
  refine ⟨ε, c, hc, h11, s, rfl, fun h0 ↦ ?_⟩
  have hval := congrArg (fun f : Module.End ℚ _ ↦
    (f ((0 : ℚ), (0 : LinearMap.ker ε.toLinearMap), (1 : ℚ))).1) h0
  simp only [characterExtension_apply, characterExtensionLinearMap_apply, ZeroMemClass.coe_zero,
    mul_zero, zero_add, mul_one, LinearMap.zero_apply, Prod.fst_zero] at hval
  rw [multilinear_two_zero_right, CharacterBimodule.val_zero, zero_add] at hval
  simp only [s, LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.fst_apply, sub_zero] at hval
  norm_num at hval

end Examples

end HochschildCohomology
