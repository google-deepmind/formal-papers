module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.Algebra.Subalgebra.Center.DividedCommutator
public import TauCeti.RingTheory.HochschildCohomology.Coboundary

import Mathlib.Algebra.BigOperators.Fin

/-!
# Algebraic Hochschild Cohomology with Coefficients in a Bimodule

This module constructs the algebraic Hochschild cochain complex
`PaperLib.HochschildCohomology.BimoduleComplex` and bimodule Hochschild cohomology
`PaperLib.HochschildCohomology.BimoduleCohomology R A M n` (`HHⁿ(A, M)`) on
`TauCeti.hochschildBimoduleCoboundary` for an associative `R`-algebra `A` over a commutative ring
`R` and an `R`-central `A`-bimodule `M`.

In contrast to `TauCeti.hochschildCohomology R A M n` (which uses scalar cochains `Aⁿ⁺¹ → M` and
computes `HHⁿ(A, Hom_R(A, M))`), `BimoduleCohomology R A M n` uses `M`-valued multilinear cochains
`Aⁿ → M` with `n` arguments. We establish:
- universal cocycle/coboundary interface (`mk`, `mk_surjective`, `mk_eq_zero_iff`, `desc`,
  `desc_mk`);
- degree-zero identification `zeroEquiv : HH⁰(A, A) ≃ₗ[R] Subalgebra.center R A`;
- degree-one identification `oneEquivDerQuotIDer : HH¹(A, A) ≃ₗ[R] (Der_R(A) ⧸ IDer_R(A))`;
- transport of `HHⁿ(A, A)` along an `R`-algebra isomorphism `e : A ≃ₐ[R] B`.

## Main declarations

* `PaperLib.HochschildCohomology.BimoduleCocycles`,
  `PaperLib.HochschildCohomology.BimoduleCoboundaries`: cocycles and coboundaries of the
  `M`-valued Hochschild cochain complex.
* `PaperLib.HochschildCohomology.BimoduleComplex`,
  `PaperLib.HochschildCohomology.BimoduleCohomology`: cochain complex in `ModuleCat R` and its
  cohomology `HHⁿ(A, M)`.
* `PaperLib.HochschildCohomology.BimoduleCohomology.zeroEquiv`:
  `BimoduleCohomology R A A 0 ≃ₗ[R] Subalgebra.center R A`.
* `PaperLib.HochschildCohomology.BimoduleCohomology.oneEquivDerQuotIDer`:
  `BimoduleCohomology R A A 1 ≃ₗ[R] (TauCeti.derivationLieAlgebra R A ⧸ innerDerivations R A)`.
* `PaperLib.AlgEquiv.bimoduleCohomologyEquiv`:
  `BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n` from `A ≃ₐ[R] B`.

## References

* G. Hochschild, *On the cohomology groups of an associative algebra*, Ann. of Math. 46 (1945),
  58–67.
* J.-L. Loday, *Cyclic Homology*, §1.5.
* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory MulOpposite TauCeti

universe w u v u'

namespace PaperLib.HochschildCohomology

section ComplexAndCohomology

section Cocycles

variable (R : Type w) (A : Type u) (M : Type v) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The algebraic Hochschild `n`-cocycles with coefficients in `M`. -/
def BimoduleCocycles (n : ℕ) : Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :=
  LinearMap.ker (hochschildBimoduleCoboundary R A M n)

variable {R A M} in
/-- Membership in `BimoduleCocycles` means vanishing of the coboundary. -/
@[simp]
theorem mem_bimoduleCocycles_iff {n : ℕ}
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M} :
    ψ ∈ BimoduleCocycles R A M n ↔ hochschildBimoduleCoboundary R A M n ψ = 0 :=
  LinearMap.mem_ker

/-- The algebraic Hochschild `n`-coboundaries with coefficients in `M`: `0` in degree `0` and
the range of the preceding coboundary in positive degree. -/
def BimoduleCoboundaries :
    (n : ℕ) → Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M)
  | 0 => ⊥
  | n + 1 => LinearMap.range (hochschildBimoduleCoboundary R A M n)

/-- There are no nonzero degree-zero coboundaries. -/
@[simp]
theorem bimoduleCoboundaries_zero : BimoduleCoboundaries R A M 0 = ⊥ :=
  (rfl)

/-- In positive degree the coboundaries are the range of the preceding differential. -/
theorem bimoduleCoboundaries_succ (n : ℕ) :
    BimoduleCoboundaries R A M (n + 1) = LinearMap.range (hochschildBimoduleCoboundary R A M n) :=
  (rfl)

variable {R A M} in
/-- A positive-degree cochain is a coboundary iff it lies in the image of `δ`. -/
theorem mem_bimoduleCoboundaries_succ_iff {n : ℕ}
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} :
    ψ ∈ BimoduleCoboundaries R A M (n + 1) ↔
      ∃ φ, hochschildBimoduleCoboundary R A M n φ = ψ :=
  LinearMap.mem_range

variable {R A M} in
/-- A degree-`0` cochain is a `0`-cocycle iff its value at `0` commutes with the left and right
`A`-actions. -/
theorem mem_bimoduleCocycles_zero_iff
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M} :
    ψ ∈ BimoduleCocycles R A M 0 ↔ ∀ a : A, a • ψ 0 = op a • ψ 0 := by
  have hconst :
      ψ = MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (ψ 0) := by
    ext a
    rw [MultilinearMap.constOfIsEmpty_apply]
    exact MultilinearMap.congr_arg ψ (Subsingleton.elim a 0)
  rw [mem_bimoduleCocycles_iff]
  conv_lhs => rw [hconst]
  exact hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff (ψ 0)

variable {R A M} in
/-- A degree-`1` cochain is a `1`-cocycle iff it satisfies the bimodule derivation Leibniz
rule. -/
theorem mem_bimoduleCocycles_one_iff
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M} :
    ψ ∈ BimoduleCocycles R A M 1 ↔
      ∀ x y : A, ψ (fun _ ↦ x * y) = x • ψ (fun _ ↦ y) + op y • ψ (fun _ ↦ x) := by
  have hsub : ψ = MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)
      ((MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).symm ψ) :=
    ((MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).apply_symm_apply ψ).symm
  rw [mem_bimoduleCocycles_iff]
  conv_lhs => rw [hsub]
  simpa [MultilinearMap.ofSubsingleton] using
    (hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff (R := R) (A := A) (M := M)
      ((MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).symm ψ))

/-- Every Hochschild coboundary is a cocycle. -/
theorem bimoduleCoboundaries_le_cocycles [SMulCommClass A Aᵐᵒᵖ M] (n : ℕ) :
    BimoduleCoboundaries R A M n ≤ BimoduleCocycles R A M n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨φ, rfl⟩
    exact hochschildBimoduleCoboundary_hochschildBimoduleCoboundary φ

end Cocycles

section Complex

variable (R : Type w) (A : Type u) (M : Type v) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The algebraic Hochschild cochain complex of `A` with coefficients in the bimodule `M`. -/
def BimoduleComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M))
    (fun n ↦ ModuleCat.ofHom (hochschildBimoduleCoboundary R A M n))
    fun _ ↦ ModuleCat.hom_ext hochschildBimoduleCoboundary_comp_hochschildBimoduleCoboundary

/-- Identification of the degree-`n` term of `BimoduleComplex` with multilinear `n`-cochains. -/
def bimoduleComplexXIso (n : ℕ) :
    (BimoduleComplex R A M).X n ≅
      ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :=
  Iso.refl _

/-- Under `bimoduleComplexXIso`, the complex differential is `hochschildBimoduleCoboundary`. -/
@[reassoc, elementwise]
theorem bimoduleComplex_d (n : ℕ) :
    (BimoduleComplex R A M).d n (n + 1) ≫ (bimoduleComplexXIso R A M (n + 1)).hom =
      (bimoduleComplexXIso R A M n).hom ≫
        ModuleCat.ofHom (hochschildBimoduleCoboundary R A M n) := by
  simp [BimoduleComplex, bimoduleComplexXIso]

/-- Algebraic Hochschild cohomology `HHⁿ(A, M)` of `A` with coefficients in an `R`-central
`A`-bimodule `M`. -/
abbrev BimoduleCohomology (n : ℕ) : ModuleCat R :=
  (BimoduleComplex R A M).homology n

/-- Membership in `BimoduleCocycles` corresponds to complex cycles via `bimoduleComplexXIso`. -/
theorem mem_bimoduleCocycles_iff_complex (n : ℕ)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    ψ ∈ BimoduleCocycles R A M n ↔
      (BimoduleComplex R A M).d n (n + 1) ((bimoduleComplexXIso R A M n).inv ψ) = 0 := by
  rw [mem_bimoduleCocycles_iff, (BimoduleComplex R A M).moduleCat_d_inv_eq_zero_iff
    (hochschildBimoduleCoboundary R A M) (bimoduleComplex_d R A M)]

/-- Membership in `BimoduleCoboundaries` corresponds to complex boundaries via
`bimoduleComplexXIso`. -/
theorem mem_bimoduleCoboundaries_iff_complex (n : ℕ)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    ψ ∈ BimoduleCoboundaries R A M n ↔
      ∃ y : (BimoduleComplex R A M).X ((ComplexShape.up ℕ).prev n),
        (BimoduleComplex R A M).d ((ComplexShape.up ℕ).prev n) n y =
          (bimoduleComplexXIso R A M n).inv ψ :=
  (BimoduleComplex R A M).moduleCat_mem_iff_exists_d_eq_inv
    (BimoduleCoboundaries R A M) (hochschildBimoduleCoboundary R A M)
    (bimoduleComplex_d R A M) (bimoduleCoboundaries_zero R A M)
    (bimoduleCoboundaries_succ R A M) n ψ

namespace BimoduleCohomology

/-- The cohomology class of a bimodule Hochschild cocycle. -/
def mk (n : ℕ) : BimoduleCocycles R A M n →ₗ[R] BimoduleCohomology R A M n :=
  (BimoduleComplex R A M).moduleCatCohomologyClassOfIso
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (BimoduleCocycles R A M)
    (bimoduleComplexXIso R A M) (mem_bimoduleCocycles_iff_complex R A M) n

/-- The cohomology class of a cocycle is the homology class of any cycle whose underlying
cochain coincides with it. -/
theorem mk_eq_homologyπ {n : ℕ} (ψ : BimoduleCocycles R A M n)
    (z : (BimoduleComplex R A M).cycles n)
    (hz : (bimoduleComplexXIso R A M n).hom ((BimoduleComplex R A M).iCycles n z) = ψ) :
    mk R A M n ψ = (BimoduleComplex R A M).homologyπ n z :=
  (BimoduleComplex R A M).moduleCatCohomologyClassOfIso_eq_homologyπ
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (BimoduleCocycles R A M)
    (bimoduleComplexXIso R A M) (mem_bimoduleCocycles_iff_complex R A M) ψ z hz

/-- Every cohomology class has a cocycle representative. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk R A M n) :=
  (BimoduleComplex R A M).moduleCatCohomologyClassOfIso_surjective
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (BimoduleCocycles R A M)
    (bimoduleComplexXIso R A M) (mem_bimoduleCocycles_iff_complex R A M) n

/-- A cocycle represents zero iff it is a coboundary. -/
@[simp]
theorem mk_eq_zero_iff (n : ℕ) (ψ : BimoduleCocycles R A M n) :
    mk R A M n ψ = 0 ↔
      (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n :=
  (BimoduleComplex R A M).moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (BimoduleCocycles R A M)
    (BimoduleCoboundaries R A M) (bimoduleComplexXIso R A M)
    (mem_bimoduleCocycles_iff_complex R A M) (mem_bimoduleCoboundaries_iff_complex R A M) n ψ

/-- Two cocycles represent the same class iff their difference is a coboundary. -/
theorem mk_eq_mk_iff (n : ℕ) (ψ φ : BimoduleCocycles R A M n) :
    mk R A M n ψ = mk R A M n φ ↔
      (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) - φ ∈
        BimoduleCoboundaries R A M n :=
  (BimoduleComplex R A M).moduleCatCohomologyClassOfIso_eq_iff
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (BimoduleCocycles R A M)
    (BimoduleCoboundaries R A M) (bimoduleComplexXIso R A M)
    (mem_bimoduleCocycles_iff_complex R A M) (mem_bimoduleCoboundaries_iff_complex R A M) n ψ φ

/-- In degree `0`, `mk` is injective because there are no nonzero `0`-coboundaries. -/
theorem mk_zero_injective : Function.Injective (mk R A M 0) := by
  refine (injective_iff_map_eq_zero _).2 fun ψ hψ ↦ ?_
  rw [mk_eq_zero_iff, bimoduleCoboundaries_zero, Submodule.mem_bot] at hψ
  exact Subtype.ext hψ

/-- `HH⁰(A, M)` is linearly equivalent to the module of `0`-cocycles. -/
def zeroCocyclesEquiv : BimoduleCohomology R A M 0 ≃ₗ[R] BimoduleCocycles R A M 0 :=
  (LinearEquiv.ofBijective (mk R A M 0)
    ⟨mk_zero_injective R A M, mk_surjective R A M 0⟩).symm

/-- Evaluating `zeroCocyclesEquiv` on the class of a `0`-cocycle returns the cocycle. -/
@[simp]
theorem zeroCocyclesEquiv_mk (ψ : BimoduleCocycles R A M 0) :
    zeroCocyclesEquiv R A M (mk R A M 0 ψ) = ψ :=
  (zeroCocyclesEquiv R A M).apply_symm_apply ψ

/-- The inverse of `zeroCocyclesEquiv` sends a `0`-cocycle to its cohomology class. -/
@[simp]
theorem zeroCocyclesEquiv_symm_apply (ψ : BimoduleCocycles R A M 0) :
    (zeroCocyclesEquiv R A M).symm ψ = mk R A M 0 ψ :=
  (zeroCocyclesEquiv R A M).symm_apply_eq.2 (zeroCocyclesEquiv_mk R A M ψ).symm

section LinearDesc

variable {R A M} {N : Type*} [AddCommGroup N] [Module R N]

/-- Linear maps out of bimodule cohomology are determined on cocycle classes. -/
@[ext]
theorem linearMap_ext {n : ℕ} {f g : BimoduleCohomology R A M n →ₗ[R] N}
    (h : f ∘ₗ mk R A M n = g ∘ₗ mk R A M n) : f = g :=
  LinearMap.ext fun z ↦ by
    obtain ⟨ψ, rfl⟩ := mk_surjective R A M n z
    exact LinearMap.congr_fun h ψ

/-- A linear map on cocycles vanishing on coboundaries descends to cohomology. -/
def desc (n : ℕ) (f : BimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ ψ : BimoduleCocycles R A M n,
      (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n →
        f ψ = 0) :
    BimoduleCohomology R A M n →ₗ[R] N :=
  (mk R A M n).liftOfSurjective (mk_surjective R A M n)
    ⟨f, fun ψ hψ ↦ LinearMap.mem_ker.2
      (hf ψ ((mk_eq_zero_iff R A M n ψ).1 (LinearMap.mem_ker.1 hψ)))⟩

/-- Evaluating `desc` on a cocycle class returns the value of the cocycle map. -/
@[simp]
theorem desc_mk (n : ℕ) (f : BimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ ψ : BimoduleCocycles R A M n,
      (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n →
        f ψ = 0)
    (ψ : BimoduleCocycles R A M n) :
    desc n f hf (mk R A M n ψ) = f ψ :=
  LinearMap.equivOfSurjective_apply _ _

/-- Composing `desc` with `mk` recovers the original map on cocycles. -/
@[simp]
theorem desc_comp_mk (n : ℕ) (f : BimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ ψ : BimoduleCocycles R A M n,
      (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n →
        f ψ = 0) :
    desc n f hf ∘ₗ mk R A M n = f :=
  LinearMap.ext (desc_mk n f hf)

end LinearDesc

section SemilinearDesc

variable {R A M} {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]

/-- Semilinear maps out of bimodule cohomology are determined on cocycle classes. -/
theorem semilinearMap_ext {n : ℕ} {σ : R →+* S}
    {f g : BimoduleCohomology R A M n →ₛₗ[σ] N}
    (h : f ∘ₛₗ mk R A M n = g ∘ₛₗ mk R A M n) : f = g :=
  LinearMap.ext fun z ↦ by
    obtain ⟨ψ, rfl⟩ := mk_surjective R A M n z
    exact LinearMap.congr_fun h ψ

/-- A semilinear map on cocycles vanishing on coboundaries descends to cohomology. -/
def descSemilinear (n : ℕ) {σ : R →+* S}
    (f : BimoduleCocycles R A M n →ₛₗ[σ] N)
    (hf : ∀ ψ : BimoduleCocycles R A M n,
      (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n →
        f ψ = 0) :
    BimoduleCohomology R A M n →ₛₗ[σ] N where
  toFun z := f (Function.surjInv (mk_surjective R A M n) z)
  map_add' z₁ z₂ := by
    let s := Function.surjInv (mk_surjective R A M n)
    have hsub : ((s (z₁ + z₂) - (s z₁ + s z₂) : BimoduleCocycles R A M n) :
        MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n := by
      rw [← mk_eq_zero_iff, map_sub, map_add,
        Function.surjInv_eq (mk_surjective R A M n),
        Function.surjInv_eq (mk_surjective R A M n),
        Function.surjInv_eq (mk_surjective R A M n), sub_self]
    have h0 := hf _ hsub
    rw [map_sub, map_add, sub_eq_zero] at h0
    exact h0
  map_smul' r z := by
    let s := Function.surjInv (mk_surjective R A M n)
    have hsub : ((s (r • z) - r • s z : BimoduleCocycles R A M n) :
        MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n := by
      rw [← mk_eq_zero_iff, map_sub, map_smul,
        Function.surjInv_eq (mk_surjective R A M n),
        Function.surjInv_eq (mk_surjective R A M n), sub_self]
    have h0 := hf _ hsub
    rw [map_sub, map_smulₛₗ, sub_eq_zero] at h0
    exact h0

/-- Evaluating `descSemilinear` on a cocycle class returns the value of the cocycle map. -/
@[simp]
theorem descSemilinear_mk (n : ℕ) {σ : R →+* S}
    (f : BimoduleCocycles R A M n →ₛₗ[σ] N)
    (hf : ∀ ψ : BimoduleCocycles R A M n,
      (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n →
        f ψ = 0)
    (ψ : BimoduleCocycles R A M n) :
    descSemilinear n f hf (mk R A M n ψ) = f ψ := by
  let s := Function.surjInv (mk_surjective R A M n)
  have hsub : ((s (mk R A M n ψ) - ψ : BimoduleCocycles R A M n) :
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ BimoduleCoboundaries R A M n := by
    rw [← mk_eq_zero_iff, map_sub, Function.surjInv_eq (mk_surjective R A M n), sub_self]
  have h0 := hf _ hsub
  rw [map_sub, sub_eq_zero] at h0
  exact h0

end SemilinearDesc

end BimoduleCohomology

end Complex

end ComplexAndCohomology

section Fin0Equiv

variable (R : Type w) (A : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommGroup M] [Module R M]

private def multilinearFin0Equiv :
    ((Fin 0 → A) →ₘₗ[R] M) ≃ₗ[R] M where
  toFun ψ := ψ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) m
  left_inv ψ := by
    ext v
    have hv : v = 0 := funext fun i ↦ i.elim0
    rw [hv]
    rfl
  right_inv _ := rfl

private lemma multilinearFin0Equiv_apply (ψ : (Fin 0 → A) →ₘₗ[R] M) :
    multilinearFin0Equiv R A M ψ = ψ 0 := rfl

private lemma multilinearFin0Equiv_symm_apply (m : M) :
    (multilinearFin0Equiv R A M).symm m =
      MultilinearMap.constOfIsEmpty (RingHom.id R) _ m := rfl

end Fin0Equiv

section DegreeZeroAndOneBase

variable (R : Type w) (A : Type u) (M : Type v) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The bimodule center `{m : M | ∀ a : A, a • m = op a • m}` as an `R`-submodule of `M`. -/
def bimoduleCenter : Submodule R M where
  carrier := {m : M | ∀ x : A, x • m = op x • m}
  add_mem' ha hb x := by rw [smul_add, smul_add, ha x, hb x]
  zero_mem' x := by rw [smul_zero, smul_zero]
  smul_mem' r m hm x := by
    have hL : x • (r • m) = r • (x • m) := by
      calc x • (r • m) = x • (algebraMap R A r • m) := by rw [algebraMap_smul]
        _ = (x * algebraMap R A r) • m := by rw [mul_smul]
        _ = (algebraMap R A r * x) • m := by rw [Algebra.commutes]
        _ = r • (x • m) := by rw [mul_smul, algebraMap_smul]
    have hR : op x • (r • m) = r • (op x • m) := by
      calc op x • (r • m) = op x • (algebraMap R Aᵐᵒᵖ r • m) := by rw [algebraMap_smul]
        _ = (op x * algebraMap R Aᵐᵒᵖ r) • m := by rw [mul_smul]
        _ = (algebraMap R Aᵐᵒᵖ r * op x) • m := by rw [Algebra.commutes]
        _ = r • (op x • m) := by rw [mul_smul, algebraMap_smul]
    rw [hL, hR, hm x]

variable {R A M} in
/-- Membership in `bimoduleCenter R A M` means `x • m = op x • m` for all `x : A`. -/
theorem mem_bimoduleCenter_iff {m : M} :
    m ∈ bimoduleCenter R A M ↔ ∀ x : A, x • m = op x • m :=
  Iff.rfl

/-- A one-cochain is a Hochschild coboundary iff it is an inner derivation
`a ↦ a • m - op a • m`. -/
theorem mem_bimoduleCoboundaries_one_iff
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) :
    ψ ∈ BimoduleCoboundaries R A M 1 ↔
      ∃ m : M, ∀ a : A, ψ (fun _ ↦ a) = a • m - op a • m := by
  rw [mem_bimoduleCoboundaries_succ_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨m, rfl⟩ := (multilinearFin0Equiv R A M).symm.surjective φ
    exact ⟨m, fun a ↦ hochschildBimoduleCoboundary_constOfIsEmpty m (fun _ ↦ a)⟩
  · rintro ⟨m, hm⟩
    refine ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) _ m, ?_⟩
    ext a
    rw [hochschildBimoduleCoboundary_constOfIsEmpty]
    have ha : (fun _ : Fin 1 ↦ a 0) = a :=
      funext fun i ↦ congrArg a (Subsingleton.elim 0 i)
    simpa only [ha] using (hm (a 0)).symm

/-- For a symmetric bimodule (`∀ a m, a • m = op a • m`), there are no nonzero `1`-coboundaries. -/
theorem bimoduleCoboundaries_one_eq_bot_of_comm
    (hcomm : ∀ (a : A) (m : M), a • m = op a • m) :
    BimoduleCoboundaries R A M 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨m, hm⟩ := (mem_bimoduleCoboundaries_one_iff R A M φ).1 hφ
  ext a
  have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
  rw [ha, hm (a 0), hcomm, sub_self, zero_apply]

end DegreeZeroAndOneBase

section DegreeZeroAndOne

variable (R : Type w) (A : Type u) (M : Type v) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

namespace BimoduleCohomology

/-- Degree-zero algebraic Hochschild cohomology `HH⁰(A, M)` identifies with the bimodule
center `bimoduleCenter R A M`. -/
def zeroBimoduleEquiv : BimoduleCohomology R A M 0 ≃ₗ[R] bimoduleCenter R A M :=
  (zeroCocyclesEquiv R A M).trans <|
    (multilinearFin0Equiv R A M).ofSubmodules
      (BimoduleCocycles R A M 0) (bimoduleCenter R A M) (by
        rw [Submodule.map_equiv_eq_comap_symm]
        ext m
        simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
          multilinearFin0Equiv_symm_apply,
          mem_bimoduleCocycles_iff, hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff,
          mem_bimoduleCenter_iff])

/-- Evaluating `zeroBimoduleEquiv` on the class of a `0`-cocycle returns its value at `0`. -/
@[simp]
theorem zeroBimoduleEquiv_mk (ψ : BimoduleCocycles R A M 0) :
    (zeroBimoduleEquiv R A M (mk R A M 0 ψ) : M) = ψ.val 0 := by
  rw [zeroBimoduleEquiv, LinearEquiv.trans_apply, zeroCocyclesEquiv_mk,
    LinearEquiv.ofSubmodules_apply, multilinearFin0Equiv_apply]

/-- The first cohomology class of a `1`-cocycle vanishes iff it is an inner derivation. -/
theorem mk_one_eq_zero_iff (ψ : BimoduleCocycles R A M 1) :
    mk R A M 1 ψ = 0 ↔
      ∃ m : M, ∀ a : A, ψ.val (fun _ ↦ a) = a • m - op a • m := by
  rw [mk_eq_zero_iff, mem_bimoduleCoboundaries_one_iff]

/-- For a symmetric bimodule (`∀ a m, a • m = op a • m`), `HH¹(A, M)` is linearly equivalent to
`BimoduleCocycles R A M 1`. -/
def oneEquivCocyclesOfComm (hcomm : ∀ (a : A) (m : M), a • m = op a • m) :
    BimoduleCohomology R A M 1 ≃ₗ[R] BimoduleCocycles R A M 1 :=
  (LinearEquiv.ofBijective (mk R A M 1)
    ⟨(injective_iff_map_eq_zero _).2 fun φ hφ ↦ by
        rw [mk_eq_zero_iff, bimoduleCoboundaries_one_eq_bot_of_comm R A M hcomm,
          Submodule.mem_bot] at hφ
        exact Subtype.ext hφ,
      mk_surjective R A M 1⟩).symm

/-- Applying `oneEquivCocyclesOfComm` to the class of a `1`-cocycle recovers the cocycle. -/
@[simp]
theorem oneEquivCocyclesOfComm_mk (hcomm : ∀ (a : A) (m : M), a • m = op a • m)
    (φ : BimoduleCocycles R A M 1) :
    oneEquivCocyclesOfComm R A M hcomm (mk R A M 1 φ) = φ :=
  (oneEquivCocyclesOfComm R A M hcomm).apply_symm_apply φ

/-- The inverse of `oneEquivCocyclesOfComm` maps a `1`-cocycle to its cohomology class. -/
@[simp]
theorem oneEquivCocyclesOfComm_symm_apply (hcomm : ∀ (a : A) (m : M), a • m = op a • m)
    (φ : BimoduleCocycles R A M 1) :
    (oneEquivCocyclesOfComm R A M hcomm).symm φ = mk R A M 1 φ :=
  (oneEquivCocyclesOfComm R A M hcomm).symm_apply_eq.2
    (oneEquivCocyclesOfComm_mk R A M hcomm φ).symm

end BimoduleCohomology

end DegreeZeroAndOne

section SelfCoefficients

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type w) (A : Type u) [CommRing R] [Ring A] [Algebra R A]

private lemma bimoduleCenter_self_eq_center :
    bimoduleCenter R A A = (Subalgebra.center R A).toSubmodule := by
  ext z
  · simp [mem_bimoduleCenter_iff, Subalgebra.mem_center_iff]

/-- Degree-zero algebraic Hochschild cohomology `HH⁰(A, A)` is linearly isomorphic to the
center `Subalgebra.center R A`. -/
def BimoduleCohomology.zeroEquiv :
    BimoduleCohomology R A A 0 ≃ₗ[R] Subalgebra.center R A :=
  (BimoduleCohomology.zeroBimoduleEquiv R A A).trans <|
    (LinearEquiv.ofEq _ _ (bimoduleCenter_self_eq_center R A)).trans
      (Subalgebra.toSubmoduleEquiv (Subalgebra.center R A))

/-- Evaluating `zeroEquiv` on the class of a `0`-cocycle returns its value at `0`. -/
@[simp]
theorem BimoduleCohomology.zeroEquiv_mk (ψ : BimoduleCocycles R A A 0) :
    (BimoduleCohomology.zeroEquiv R A (BimoduleCohomology.mk R A A 0 ψ) : A) = ψ.val 0 := by
  change (BimoduleCohomology.zeroBimoduleEquiv R A A
    (BimoduleCohomology.mk R A A 0 ψ) : A) = ψ.val 0
  exact BimoduleCohomology.zeroBimoduleEquiv_mk R A A ψ

/-- The `R`-submodule of inner derivations inside `TauCeti.derivationLieAlgebra R A`. -/
def innerDerivations : Submodule R (derivationLieAlgebra R A) :=
  LinearMap.range (innerDerivation R (A := A)).toLinearMap

variable {R A} in
/-- A derivation lies in `innerDerivations R A` iff it is of the form `a ↦ a * z - z * a`. -/
theorem mem_innerDerivations_iff {D : derivationLieAlgebra R A} :
    D ∈ innerDerivations R A ↔ ∃ z : A, ∀ a : A, (D : Module.End R A) a = a * z - z * a := by
  rw [innerDerivations, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨-w, fun a ↦ ?_⟩
    change ((innerDerivation R w : derivationLieAlgebra R A) : Module.End R A) a =
      a * (-w) - (-w) * a
    rw [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, mul_neg, neg_mul]
    abel
  · rintro ⟨z, hz⟩
    refine ⟨-z, derivationLieAlgebra.ext fun a ↦ ?_⟩
    change ((innerDerivation R (-z) : derivationLieAlgebra R A) : Module.End R A) a =
      (D : Module.End R A) a
    rw [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, hz a, mul_neg, neg_mul]
    abel

/-- Canonical `R`-linear isomorphism identifying `derivationLieAlgebra R A` with degree-one
Hochschild cocycles `BimoduleCocycles R A A 1`. -/
def derivationCocyclesEquiv :
    derivationLieAlgebra R A ≃ₗ[R] BimoduleCocycles R A A 1 :=
  (LinearEquiv.ofSubmodules
    (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) A A (0 : Fin 1))
    (derivationLieAlgebra R A).toSubmodule
    (BimoduleCocycles R A A 1) (by
      ext ψ
      rw [Submodule.mem_map, mem_bimoduleCocycles_iff]
      simp only [LinearEquiv.coe_toLinearMap, MultilinearMap.ofSubsingletonₗ_apply]
      constructor
      · rintro ⟨D, hD, rfl⟩
        have hleib : ∀ x y : A, D (x * y) = D x * y + x * D y :=
          (mem_derivationLieAlgebra (R := R) (A := A)).mp
            ((LieSubalgebra.mem_toSubmodule (derivationLieAlgebra R A)).mp hD)
        exact (hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff D).mpr fun x y ↦ by
          rw [smul_eq_mul, op_smul_eq_mul, hleib x y, add_comm]
      · intro hψ
        let D : A →ₗ[R] A :=
          (MultilinearMap.ofSubsingleton (RingHom.id R) A A (0 : Fin 1)).symm ψ
        refine ⟨D, (LieSubalgebra.mem_toSubmodule (derivationLieAlgebra R A)).mpr
          ((mem_derivationLieAlgebra (R := R) (A := A)).mpr fun x y ↦ ?_), ?_⟩
        · have hleib := (hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff D).mp <| by
            simpa [D] using hψ
          rw [hleib x y, smul_eq_mul, op_smul_eq_mul, add_comm]
        · exact (MultilinearMap.ofSubsingleton (RingHom.id R) A A
            (0 : Fin 1)).apply_symm_apply ψ))

/-- Evaluating the cocycle associated to a derivation returns the derivation applied to `a 0`. -/
@[simp]
theorem derivationCocyclesEquiv_apply_val (D : derivationLieAlgebra R A) (a : Fin 1 → A) :
    (derivationCocyclesEquiv R A D).val a = (D : Module.End R A) (a 0) := by
  rw [derivationCocyclesEquiv, LinearEquiv.ofSubmodules_apply]
  rfl

private def derivationToCohomology :
    derivationLieAlgebra R A →ₗ[R] BimoduleCohomology R A A 1 :=
  (BimoduleCohomology.mk R A A 1) ∘ₗ (derivationCocyclesEquiv R A).toLinearMap

private lemma derivationToCohomology_surjective :
    Function.Surjective (derivationToCohomology R A) :=
  (BimoduleCohomology.mk_surjective R A A 1).comp (derivationCocyclesEquiv R A).surjective

private lemma ker_derivationToCohomology :
    LinearMap.ker (derivationToCohomology R A) = innerDerivations R A := by
  ext D
  rw [LinearMap.mem_ker, derivationToCohomology, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, BimoduleCohomology.mk_one_eq_zero_iff, mem_innerDerivations_iff]
  simp only [derivationCocyclesEquiv_apply_val, smul_eq_mul, op_smul_eq_mul]

/-- Degree-one algebraic Hochschild cohomology `HH¹(A, A)` is linearly isomorphic to the
quotient of derivations by inner derivations `Der_R(A) ⧸ IDer_R(A)`. -/
def BimoduleCohomology.oneEquivDerQuotIDer :
    BimoduleCohomology R A A 1 ≃ₗ[R] (derivationLieAlgebra R A ⧸ innerDerivations R A) :=
  (LinearMap.quotKerEquivOfSurjective (derivationToCohomology R A)
    (derivationToCohomology_surjective R A)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_derivationToCohomology R A))

/-- `oneEquivDerQuotIDer` sends the class of a `1`-cocycle `D` to `[D] ∈ Der_R(A) ⧸ IDer_R(A)`. -/
@[simp]
theorem BimoduleCohomology.oneEquivDerQuotIDer_mk (D : derivationLieAlgebra R A) :
    BimoduleCohomology.oneEquivDerQuotIDer R A
      (BimoduleCohomology.mk R A A 1 (derivationCocyclesEquiv R A D)) =
      Submodule.Quotient.mk D := by
  rw [BimoduleCohomology.oneEquivDerQuotIDer, LinearEquiv.trans_apply]
  change (Submodule.quotEquivOfEq _ _ (ker_derivationToCohomology R A))
    ((LinearMap.quotKerEquivOfSurjective (derivationToCohomology R A)
      (derivationToCohomology_surjective R A)).symm (derivationToCohomology R A D)) = _
  have h1 : (LinearMap.quotKerEquivOfSurjective (derivationToCohomology R A)
      (derivationToCohomology_surjective R A)).symm (derivationToCohomology R A D) =
      Submodule.Quotient.mk D :=
    (LinearMap.quotKerEquivOfSurjective (derivationToCohomology R A)
      (derivationToCohomology_surjective R A)).symm_apply_eq.mpr rfl
  rw [h1]
  rfl

/-- Transport of `derivationCocyclesEquiv` back to a derivation from a `1`-cocycle. -/
def cocycleOneToDerivation (ψ : BimoduleCocycles R A A 1) : derivationLieAlgebra R A :=
  (derivationCocyclesEquiv R A).symm ψ

/-- Evaluating `cocycleOneToDerivation ψ` at `a : A` gives `ψ (fun _ ↦ a)`. -/
@[simp]
theorem cocycleOneToDerivation_apply (ψ : BimoduleCocycles R A A 1) (a : A) :
    (cocycleOneToDerivation R A ψ : Module.End R A) a = ψ.val (fun _ ↦ a) := by
  have h : derivationCocyclesEquiv R A (cocycleOneToDerivation R A ψ) = ψ :=
    (derivationCocyclesEquiv R A).apply_symm_apply ψ
  exact (derivationCocyclesEquiv_apply_val R A _ (fun _ ↦ a)).symm.trans
    (congrArg (fun x : BimoduleCocycles R A A 1 ↦ x.val (fun _ ↦ a)) h)

/-- `oneEquivDerQuotIDer` on the class of any `1`-cocycle `ψ` equals the quotient class of the
associated derivation `cocycleOneToDerivation R A ψ`. -/
theorem BimoduleCohomology.oneEquivDerQuotIDer_mk_cocycle (ψ : BimoduleCocycles R A A 1) :
    BimoduleCohomology.oneEquivDerQuotIDer R A (BimoduleCohomology.mk R A A 1 ψ) =
      Submodule.Quotient.mk (cocycleOneToDerivation R A ψ) := by
  have h := BimoduleCohomology.oneEquivDerQuotIDer_mk R A (cocycleOneToDerivation R A ψ)
  rwa [cocycleOneToDerivation, LinearEquiv.apply_symm_apply] at h

end SelfCoefficients

end PaperLib.HochschildCohomology

section AlgEquivInvariance

open PaperLib.HochschildCohomology

variable {R : Type w} {A : Type u} {B : Type u'} [CommRing R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B]

private def cochainEquivOfAlgEquiv (e : A ≃ₐ[R] B) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A ≃ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) B :=
  (LinearEquiv.multilinearMapCongrLeft (fun _ : Fin n ↦ e.symm.toLinearEquiv)).trans
    (LinearEquiv.multilinearMapCongrRight R e.toLinearEquiv)

private lemma cochainEquivOfAlgEquiv_apply (e : A ≃ₐ[R] B) (n : ℕ)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) (b : Fin n → B) :
    cochainEquivOfAlgEquiv e n ψ b = e (ψ (e.symm ∘ b)) := by
  simp [cochainEquivOfAlgEquiv]
  rfl

private lemma cochainEquivOfAlgEquiv_symm_eq (e : A ≃ₐ[R] B) (n : ℕ)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) :
    cochainEquivOfAlgEquiv e.symm n (cochainEquivOfAlgEquiv e n ψ) = ψ := by
  ext a
  rw [cochainEquivOfAlgEquiv_apply, cochainEquivOfAlgEquiv_apply, AlgEquiv.symm_symm,
    show (⇑e.symm ∘ ⇑e ∘ a) = a from funext fun i ↦ e.symm_apply_apply (a i),
    e.symm_apply_apply]

private lemma cochainEquivOfAlgEquiv_comm_coboundary (e : A ≃ₐ[R] B) (n : ℕ)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) :
    hochschildBimoduleCoboundary R B B n (cochainEquivOfAlgEquiv e n ψ) =
      cochainEquivOfAlgEquiv e (n + 1) (hochschildBimoduleCoboundary R A A n ψ) := by
  ext b
  rw [cochainEquivOfAlgEquiv_apply, hochschildBimoduleCoboundary_apply_eq_add_sum_add,
    hochschildBimoduleCoboundary_apply_eq_add_sum_add, map_add, map_add,
    map_sum, map_zsmul]
  simp only [cochainEquivOfAlgEquiv_apply, smul_eq_mul, op_smul_eq_mul]
  have hleft : b 0 * e (ψ (e.symm ∘ Fin.tail b)) =
      e (e.symm (b 0) * ψ (Fin.tail (e.symm ∘ b))) := by
    rw [map_mul, e.apply_symm_apply]; rfl
  have hright : (-1 : ℤ) ^ (n + 1) • (e (ψ (e.symm ∘ Fin.init b)) * b (Fin.last n)) =
      (-1 : ℤ) ^ (n + 1) • e (ψ (Fin.init (e.symm ∘ b)) * e.symm (b (Fin.last n))) := by
    rw [map_mul, e.apply_symm_apply]; rfl
  have hmid : ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
      e (ψ (e.symm ∘ Fin.contractNth j.castSucc (· * ·) b)) =
      ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
        e (ψ (Fin.contractNth j.castSucc (· * ·) (e.symm ∘ b))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine congrArg (fun x ↦ (-1 : ℤ) ^ ((j : ℕ) + 1) • e (ψ x)) (funext fun i ↦ ?_)
    simp only [Function.comp_apply, Fin.contractNth]
    split_ifs <;> simp
  rw [hleft, hright, hmid]
  simp only [map_zsmul]
  rfl

private def cocycleEquivOfAlgEquiv (e : A ≃ₐ[R] B) (n : ℕ) :
    BimoduleCocycles R A A n ≃ₗ[R] BimoduleCocycles R B B n :=
  LinearEquiv.ofSubmodules (cochainEquivOfAlgEquiv e n) (BimoduleCocycles R A A n)
    (BimoduleCocycles R B B n) (by
      ext φ
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_bimoduleCocycles_iff]
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        rw [cochainEquivOfAlgEquiv_comm_coboundary, hψ, map_zero]
      · intro hφ
        refine ⟨cochainEquivOfAlgEquiv e.symm n φ, ?_, cochainEquivOfAlgEquiv_symm_eq e.symm n φ⟩
        rw [cochainEquivOfAlgEquiv_comm_coboundary, hφ, map_zero])

private lemma cocycleEquivOfAlgEquiv_coe (e : A ≃ₐ[R] B) (n : ℕ)
    (ψ : BimoduleCocycles R A A n) :
    (cocycleEquivOfAlgEquiv e n ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) B) =
      cochainEquivOfAlgEquiv e n ψ.val := by
  rw [cocycleEquivOfAlgEquiv, LinearEquiv.ofSubmodules_apply]

private def cohomologyMapOfAlgEquiv (e : A ≃ₐ[R] B) (n : ℕ) :
    BimoduleCohomology R A A n →ₗ[R] BimoduleCohomology R B B n :=
  BimoduleCohomology.desc n
    ((BimoduleCohomology.mk R B B n) ∘ₗ (cocycleEquivOfAlgEquiv e n).toLinearMap) (fun ψ hψ ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, BimoduleCohomology.mk_eq_zero_iff]
      cases n with
      | zero =>
        rw [bimoduleCoboundaries_zero, Submodule.mem_bot] at hψ ⊢
        rw [cocycleEquivOfAlgEquiv_coe, hψ, map_zero]
      | succ n =>
        rw [mem_bimoduleCoboundaries_succ_iff] at hψ ⊢
        obtain ⟨φ, hφ⟩ := hψ
        refine ⟨cochainEquivOfAlgEquiv e n φ, ?_⟩
        rw [cochainEquivOfAlgEquiv_comm_coboundary, cocycleEquivOfAlgEquiv_coe, hφ])

private lemma cohomologyMapOfAlgEquiv_mk (e : A ≃ₐ[R] B) (n : ℕ)
    (ψ : BimoduleCocycles R A A n) :
    cohomologyMapOfAlgEquiv e n (BimoduleCohomology.mk R A A n ψ) =
      BimoduleCohomology.mk R B B n (cocycleEquivOfAlgEquiv e n ψ) :=
  BimoduleCohomology.desc_mk n _ _ ψ

private lemma cohomologyMapOfAlgEquiv_comp_symm (e : A ≃ₐ[R] B) (n : ℕ) :
    (cohomologyMapOfAlgEquiv e.symm n).comp (cohomologyMapOfAlgEquiv e n) = LinearMap.id := by
  refine BimoduleCohomology.linearMap_ext (LinearMap.ext fun ψ ↦ ?_)
  simp only [LinearMap.comp_apply, cohomologyMapOfAlgEquiv_mk, LinearMap.id_apply]
  congr 1
  apply Subtype.ext
  rw [cocycleEquivOfAlgEquiv_coe, cocycleEquivOfAlgEquiv_coe, cochainEquivOfAlgEquiv_symm_eq]

namespace PaperLib.AlgEquiv

/-- An `R`-algebra isomorphism `e : A ≃ₐ[R] B` induces an `R`-linear isomorphism
`HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)` in every degree `n`. -/
def bimoduleCohomologyEquiv (e : A ≃ₐ[R] B) (n : ℕ) :
    BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n :=
  LinearEquiv.ofLinearMap (cohomologyMapOfAlgEquiv e n) (cohomologyMapOfAlgEquiv e.symm n)
    (cohomologyMapOfAlgEquiv_comp_symm e.symm n)
    (cohomologyMapOfAlgEquiv_comp_symm e n)

/-- `AlgEquiv.bimoduleCohomologyEquiv` evaluates on a cocycle class via transport of the
underlying multilinear cocycle. -/
@[simp]
theorem bimoduleCohomologyEquiv_mk (e : A ≃ₐ[R] B) (n : ℕ)
    (ψ : BimoduleCocycles R A A n) :
    bimoduleCohomologyEquiv e n (BimoduleCohomology.mk R A A n ψ) =
      BimoduleCohomology.mk R B B n
        ⟨LinearEquiv.multilinearMapCongrRight R e.toLinearEquiv
            (LinearEquiv.multilinearMapCongrLeft (fun _ : Fin n ↦ e.symm.toLinearEquiv) ψ.val),
          by
            rw [mem_bimoduleCocycles_iff]
            change hochschildBimoduleCoboundary R B B n (cochainEquivOfAlgEquiv e n ψ.val) = 0
            rw [cochainEquivOfAlgEquiv_comm_coboundary,
              (mem_bimoduleCocycles_iff).mp ψ.property, map_zero]⟩ := by
  exact cohomologyMapOfAlgEquiv_mk e n ψ

end PaperLib.AlgEquiv

end AlgEquivInvariance

section SameUniverseComplexIso

open PaperLib.HochschildCohomology

variable {R : Type w} {A B : Type u} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

namespace PaperLib.AlgEquiv

/-- An `R`-algebra isomorphism `e : A ≃ₐ[R] B` between algebras in the same universe induces an
isomorphism of Hochschild cochain complexes `BimoduleComplex R A A ≅ BimoduleComplex R B B`. -/
def bimoduleComplexIso (e : A ≃ₐ[R] B) :
    BimoduleComplex R A A ≅ BimoduleComplex R B B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (cochainEquivOfAlgEquiv e n).toModuleIso)
    (fun n m hnm ↦ by
      obtain rfl : n + 1 = m := hnm
      refine ModuleCat.hom_ext (LinearMap.ext fun ψ ↦ ?_)
      simp only [ModuleCat.hom_comp, BimoduleComplex, CochainComplex.of_d]
      change hochschildBimoduleCoboundary R B B n (cochainEquivOfAlgEquiv e n ψ) =
        cochainEquivOfAlgEquiv e (n + 1) (hochschildBimoduleCoboundary R A A n ψ)
      exact cochainEquivOfAlgEquiv_comm_coboundary e n ψ)

/-- In degree `n`, `bimoduleComplexIso e` transports cochains via `e` and `e.symm`. -/
@[simp]
theorem bimoduleComplexIso_hom_f_apply (e : A ≃ₐ[R] B) (n : ℕ)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) (b : Fin n → B) :
    ((bimoduleComplexXIso R B B n).hom ((bimoduleComplexIso e).hom.f n
      ((bimoduleComplexXIso R A A n).inv ψ))) b = e (ψ (e.symm ∘ b)) := by
  change cochainEquivOfAlgEquiv e n ψ b = e (ψ (e.symm ∘ b))
  exact cochainEquivOfAlgEquiv_apply e n ψ b

end PaperLib.AlgEquiv

end SameUniverseComplexIso
