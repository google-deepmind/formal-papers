module

public import PaperLib.RingTheory.Azumaya.Separable
public import PaperLib.RingTheory.HochschildCohomology.BimoduleComplex
public import TauCeti.RingTheory.Derivation.Bimodule

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Separable Vanishing and Low-Degree Identifications in Hochschild Bimodule Cohomology

Building directly on the Hochschild bimodule cochain complex
`HochschildCohomology.hochschildBimoduleCochainComplex` and cohomology
`HochschildCohomology.hochschildBimoduleCohomology` from
`PaperLib.RingTheory.HochschildCohomology.BimoduleComplex`, this module establishes low-degree
identifications in degrees `0` and `1`, constructs an explicit contracting homotopy from any
enveloping element `z : A ⊗[R] Aᵐᵒᵖ`, and proves positive-degree Hochschild vanishing for
associative separable algebras and matrix algebras.

In degrees `0` and `1`, we construct canonical `R`-linear isomorphisms identifying `H⁰(A, M)` with
the bimodule center `Mᴬ = {m ∈ M | ∀ a : A, a • m = op a • m}` and `H¹(A, M)` with outer
bimodule derivations `Der_R(A, M) ⧸ InnDer_R(A, M)`.

In arbitrary degree, any enveloping element `z : A ⊗[R] Aᵐᵒᵖ` induces a cochain operator
`separableHomotopy R A M z n : Cⁿ⁺¹(A, M) →ₗ[R] Cⁿ(A, M)` sending `x ⊗ₜ op y` to
`(a₀, …, aₙ₋₁) ↦ x • ω(y, a₀, …, aₙ₋₁)`. We prove the general homotopy identity on
`A ⊗[R] Aᵐᵒᵖ`, deduce that an enveloping separability idempotent gives `δ ∘ s + s ∘ δ = id` in
positive degrees, and conclude that `Hⁿ(A, M)` is subsingleton for every `n ≥ 1` when `A` is
associative separable over `R`, and in particular for every matrix algebra `Matrix ι ι R`
(covering both empty and nonempty finite index types). Concrete nontriviality witnesses in degrees
`0` and `1` establish sharpness of both `1 ≤ n` and the separability assumption.

## Main definitions

* `HochschildCohomology.hochschildBimoduleCenter`,
  `HochschildCohomology.hochschildBimoduleCocyclesZeroCenterEquiv`,
  `HochschildCohomology.hochschildBimoduleCohomology.degreeZeroEquiv`: bimodule center `Mᴬ` and
  identification `H⁰(A, M) ≃ₗ[R] Mᴬ`.
* `HochschildCohomology.hochschildBimoduleDerivationSubmodule`,
  `HochschildCohomology.hochschildBimoduleInnerDerivationMap`,
  `HochschildCohomology.hochschildBimoduleInnerDerivationSubmodule`,
  `HochschildCohomology.hochschildBimoduleInnerInDerivationSubmodule`,
  `HochschildCohomology.hochschildBimoduleCocyclesOneEquiv`,
  `HochschildCohomology.hochschildBimoduleCohomology.degreeOneEquiv`: derivation and inner
  derivation submodules and identification `H¹(A, M) ≃ₗ[R] Der_R(A, M) ⧸ InnDer_R(A, M)`.
* `HochschildCohomology.separableHomotopyAux`, `HochschildCohomology.separableHomotopy`:
  enveloping contracting homotopy `Cⁿ⁺¹(A, M) →ₗ[R] Cⁿ(A, M)`.
* `HochschildCohomology.hochschildBimoduleCohomologyZeroSelfEquiv`: canonical equivalence
  `H⁰(R, R) ≃ₗ[R] R`.

## Main results

* `HochschildCohomology.coboundary_separableHomotopy_add_separableHomotopy_coboundary`,
  `HochschildCohomology.coboundary_separableHomotopy_add`: general enveloping homotopy identity
  and contracting homotopy equation `δₙ (sₙ ω) + sₙ₊₁ (δₙ₊₁ ω) = ω` for an enveloping
  separability idempotent.
* `HochschildCohomology.subsingleton_hochschildBimoduleCohomology_of_isAssociativeSeparable`,
  `HochschildCohomology.subsingleton_hochschildBimoduleCohomology_matrix`: vanishing of `Hⁿ(A, M)`
  for `n ≥ 1` over associative separable algebras and matrix algebras `Matrix ι ι R`.
* `HochschildCohomology.nontrivial_hochschildBimoduleCohomology_zero_self`,
  `HochschildCohomology.nontrivial_hochschildBimoduleCohomology_zero_matrix`,
  `HochschildCohomology.nontrivial_hochschildBimoduleCohomology_one_polynomial`: sharpness
  witnesses in degrees `0` and `1`.

## References

* Kwalombota Ilwale, *Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild
  cohomology*, arXiv:2304.08918 (2023) (source licensed under CC BY 4.0).
-/

public section

open MulOpposite
open scoped TensorProduct

namespace HochschildCohomology

universe u v w

/-! ### 1. Low-Degree Center and Derivation Identifications (`H⁰` and `H¹`) -/

section LowDegreeBase

variable {R : Type u} {A : Type v} {M : Type w}
  [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

omit [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] in
private theorem smul_comm_left (r : R) (a : A) (m : M) : a • (r • m) = r • (a • m) := by
  calc a • (r • m)
      = a • (algebraMap R A r • m) := by rw [algebraMap_smul]
    _ = (a * algebraMap R A r) • m := by rw [mul_smul]
    _ = (algebraMap R A r * a) • m := by rw [Algebra.commutes]
    _ = algebraMap R A r • (a • m) := by rw [mul_smul]
    _ = r • (a • m) := by rw [algebraMap_smul]

omit [Module A M] [IsScalarTower R A M] in
private theorem smul_comm_right (r : R) (a : A) (m : M) : op a • (r • m) = r • (op a • m) := by
  calc op a • (r • m)
      = op a • (algebraMap R Aᵐᵒᵖ r • m) := by rw [algebraMap_smul]
    _ = (op a * algebraMap R Aᵐᵒᵖ r) • m := by rw [mul_smul]
    _ = op (algebraMap R A r * a) • m := by rw [MulOpposite.algebraMap_apply, ← op_mul]
    _ = op (a * algebraMap R A r) • m := by rw [Algebra.commutes]
    _ = (algebraMap R Aᵐᵒᵖ r * op a) • m := by rw [op_mul, MulOpposite.algebraMap_apply]
    _ = algebraMap R Aᵐᵒᵖ r • (op a • m) := by rw [mul_smul]
    _ = r • (op a • m) := by rw [algebraMap_smul]

variable (R A M)

/-- The `R`-submodule `Mᴬ = {m ∈ M | ∀ a : A, a • m = op a • m}` of central elements of an
`A`-bimodule `M`. -/
def hochschildBimoduleCenter : Submodule R M where
  carrier := {m : M | ∀ a : A, a • m = op a • m}
  add_mem' hm₁ hm₂ a := by
    simp only [Set.mem_ofPred_eq] at hm₁ hm₂
    rw [smul_add, smul_add, hm₁ a, hm₂ a]
  zero_mem' a := by simp only [smul_zero]
  smul_mem' r m hm a := by
    simp only [Set.mem_ofPred_eq] at hm
    rw [smul_comm_left, smul_comm_right, hm a]

variable {R A M} in
/-- Membership in `hochschildBimoduleCenter R A M`. -/
@[simp, grind =]
theorem mem_hochschildBimoduleCenter_iff {m : M} :
    m ∈ hochschildBimoduleCenter R A M ↔ ∀ a : A, a • m = op a • m :=
  Iff.rfl

/-- Canonical `R`-linear isomorphism identifying degree-`0` Hochschild cocycles `Z⁰(A, M)` with
the center submodule `hochschildBimoduleCenter R A M`. -/
def hochschildBimoduleCocyclesZeroCenterEquiv :
    hochschildBimoduleCocycles R A M 0 ≃ₗ[R] hochschildBimoduleCenter R A M where
  toFun z := ⟨(z : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M) 0,
    (mem_hochschildBimoduleCocycles_zero_iff R A M).1 z.property⟩
  invFun c := ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) c.val,
    (mem_hochschildBimoduleCocycles_zero_iff R A M).2
        ((mem_hochschildBimoduleCenter_iff).1 c.property)⟩
  left_inv z := Subtype.ext <|
    (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R)
        (fun _ : Fin 0 ↦ A) M).right_inv z.val
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {R A M} in
/-- Underlying element of `hochschildBimoduleCocyclesZeroCenterEquiv R A M z` in `M`. -/
@[simp]
theorem coe_hochschildBimoduleCocyclesZeroCenterEquiv_apply
    (z : hochschildBimoduleCocycles R A M 0) :
    (hochschildBimoduleCocyclesZeroCenterEquiv R A M z : M) =
      (z : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M) 0 := by
  rfl

variable {R A M} in
/-- Underlying cochain of `(hochschildBimoduleCocyclesZeroCenterEquiv R A M).symm c`. -/
@[simp]
theorem coe_hochschildBimoduleCocyclesZeroCenterEquiv_symm_apply
    (c : hochschildBimoduleCenter R A M) :
    ((hochschildBimoduleCocyclesZeroCenterEquiv R A M).symm c :
        MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M) =
      MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (c : M) := by
  rfl

/-- The `R`-submodule `Der_R(A, M)` of `R`-linear maps `f : A →ₗ[R] M` satisfying the associative
bimodule Leibniz rule `f (a * b) = a • f b + op b • f a`. -/
def hochschildBimoduleDerivationSubmodule : Submodule R (A →ₗ[R] M) where
  carrier := {f : A →ₗ[R] M | ∀ a b : A, f (a * b) = a • f b + op b • f a}
  add_mem' hf₁ hf₂ a b := by
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at hf₁ hf₂ ⊢
    rw [hf₁ a b, hf₂ a b, smul_add, smul_add]
    abel
  zero_mem' _ _ := by simp only [LinearMap.zero_apply, smul_zero, add_zero]
  smul_mem' r f hf a b := by
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply] at hf ⊢
    rw [hf a b, smul_add, smul_comm_left, smul_comm_right]

variable {R A M} in
/-- Membership in `hochschildBimoduleDerivationSubmodule R A M`. -/
@[simp, grind =]
theorem mem_hochschildBimoduleDerivationSubmodule_iff {f : A →ₗ[R] M} :
    f ∈ hochschildBimoduleDerivationSubmodule R A M ↔
      ∀ a b : A, f (a * b) = a • f b + op b • f a :=
  Iff.rfl

variable {R A M} in
/-- Every `TauCeti.BimoduleDerivation R A M` lies in
`hochschildBimoduleDerivationSubmodule R A M`. -/
theorem mem_hochschildBimoduleDerivationSubmodule_of_bimoduleDerivation
    (D : TauCeti.BimoduleDerivation R A M) :
    (D : A →ₗ[R] M) ∈ hochschildBimoduleDerivationSubmodule R A M :=
  D.leibniz

/-- The `R`-linear map `M →ₗ[R] (A →ₗ[R] M)` sending `m` to the inner derivation
`a ↦ a • m - op a • m`. -/
def hochschildBimoduleInnerDerivationMap : M →ₗ[R] (A →ₗ[R] M) where
  toFun m :=
    { toFun := fun a ↦ a • m - op a • m
      map_add' := fun a b ↦ by
        rw [add_smul, op_add, add_smul]
        abel
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, smul_assoc, op_smul, smul_assoc, smul_sub] }
  map_add' m₁ m₂ := LinearMap.ext fun a ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add]
    abel
  map_smul' r m := LinearMap.ext fun a ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    rw [smul_comm_left, smul_comm_right, smul_sub]

/-- Evaluation of `hochschildBimoduleInnerDerivationMap R A M`. -/
@[simp, grind =]
theorem hochschildBimoduleInnerDerivationMap_apply (m : M) (a : A) :
    hochschildBimoduleInnerDerivationMap R A M m a = a • m - op a • m := by
  rfl

/-- The `R`-submodule `InnDer_R(A, M)` of inner derivations `a ↦ a • m - op a • m`. -/
def hochschildBimoduleInnerDerivationSubmodule : Submodule R (A →ₗ[R] M) :=
  LinearMap.range (hochschildBimoduleInnerDerivationMap R A M)

variable {R A M} in
/-- A linear map `f : A →ₗ[R] M` is an inner derivation iff `f a = a • m - op a • m` for some
`m : M`. -/
@[simp, grind =]
theorem mem_hochschildBimoduleInnerDerivationSubmodule_iff {f : A →ₗ[R] M} :
    f ∈ hochschildBimoduleInnerDerivationSubmodule R A M ↔
      ∃ m : M, ∀ a : A, f a = a • m - op a • m := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun a ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, LinearMap.ext fun a ↦ (hm a).symm⟩⟩
  rw [← hm, hochschildBimoduleInnerDerivationMap_apply]

/-- Every inner derivation satisfies the bimodule Leibniz rule when the left and right actions of
`A` on `M` commute. -/
theorem hochschildBimoduleInnerDerivationSubmodule_le_derivationSubmodule
    [SMulCommClass A Aᵐᵒᵖ M] :
    hochschildBimoduleInnerDerivationSubmodule R A M ≤
      hochschildBimoduleDerivationSubmodule R A M := by
  rintro _ ⟨m, rfl⟩ a b
  simp only [hochschildBimoduleInnerDerivationMap_apply, mul_smul, op_mul, smul_sub,
    smul_comm a (op b) m]
  abel

/-- The submodule of inner derivations viewed inside
`hochschildBimoduleDerivationSubmodule R A M`. -/
def hochschildBimoduleInnerInDerivationSubmodule [SMulCommClass A Aᵐᵒᵖ M] :
    Submodule R (hochschildBimoduleDerivationSubmodule R A M) :=
  LinearMap.range <| Submodule.inclusion
    (hochschildBimoduleInnerDerivationSubmodule_le_derivationSubmodule R A M)

variable {R A M} in
/-- A derivation lies in `hochschildBimoduleInnerInDerivationSubmodule R A M` iff its underlying
linear map is inner. -/
@[simp, grind =]
theorem mem_hochschildBimoduleInnerInDerivationSubmodule_iff [SMulCommClass A Aᵐᵒᵖ M]
    (d : hochschildBimoduleDerivationSubmodule R A M) :
    d ∈ hochschildBimoduleInnerInDerivationSubmodule R A M ↔
      (d : A →ₗ[R] M) ∈ hochschildBimoduleInnerDerivationSubmodule R A M :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hd ↦ ⟨⟨d.val, hd⟩, rfl⟩⟩

/-- Canonical `R`-linear isomorphism identifying degree-`1` Hochschild cocycles `Z¹(A, M)` with
`hochschildBimoduleDerivationSubmodule R A M`. -/
def hochschildBimoduleCocyclesOneEquiv :
    hochschildBimoduleCocycles R A M 1 ≃ₗ[R] hochschildBimoduleDerivationSubmodule R A M where
  toFun z :=
    ⟨(MultilinearMap.ofSubsingleton (RingHom.id R) A M 0).symm z.val,
      (TauCeti.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff _).1 <| by
        simpa using (mem_hochschildBimoduleCocycles_iff R A M).1 z.property⟩
  invFun d :=
    ⟨MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 (d : A →ₗ[R] M),
      (mem_hochschildBimoduleCocycles_iff R A M).2 <|
        (TauCeti.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff _).2 d.property⟩
  left_inv z := Subtype.ext <|
    (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0).apply_symm_apply z.val
  right_inv d := Subtype.ext <|
    (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0).symm_apply_apply d.val
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {R A M} in
/-- Underlying linear map of `hochschildBimoduleCocyclesOneEquiv R A M z`. -/
@[simp]
theorem coe_hochschildBimoduleCocyclesOneEquiv_apply (z : hochschildBimoduleCocycles R A M 1) :
    (hochschildBimoduleCocyclesOneEquiv R A M z : A →ₗ[R] M) =
      (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0).symm z.val := by
  rfl

variable {R A M} in
/-- Underlying cochain of `(hochschildBimoduleCocyclesOneEquiv R A M).symm d`. -/
@[simp]
theorem coe_hochschildBimoduleCocyclesOneEquiv_symm_apply
    (d : hochschildBimoduleDerivationSubmodule R A M) :
    ((hochschildBimoduleCocyclesOneEquiv R A M).symm d :
        MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) =
      MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 (d : A →ₗ[R] M) := by
  rfl

end LowDegreeBase

section LowDegreeCohomology

namespace hochschildBimoduleCohomology

variable (R : Type u) (A : Type v) (M : Type w)
  [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- Canonical `R`-linear isomorphism `H⁰(A, M) ≃ₗ[R] Mᴬ` identifying degree-`0` Hochschild
cohomology with the center of the bimodule `M`. -/
noncomputable def degreeZeroEquiv :
    hochschildBimoduleCohomology R A M 0 ≃ₗ[R] hochschildBimoduleCenter R A M :=
  (zeroEquiv R A M).trans (hochschildBimoduleCocyclesZeroCenterEquiv R A M)

variable {R A M} in
/-- Evaluation of `hochschildBimoduleCohomology.degreeZeroEquiv` on the class of a
degree-`0` cocycle. -/
@[simp]
theorem degreeZeroEquiv_mk (z : hochschildBimoduleCocycles R A M 0) :
    degreeZeroEquiv R A M (mk R A M 0 z) = hochschildBimoduleCocyclesZeroCenterEquiv R A M z := by
  rw [degreeZeroEquiv, LinearEquiv.trans_apply, zeroEquiv_mk]

variable {R A M} in
/-- Evaluation of `(hochschildBimoduleCohomology.degreeZeroEquiv R A M).symm` on a central
element of `M`. -/
@[simp]
theorem degreeZeroEquiv_symm_apply (c : hochschildBimoduleCenter R A M) :
    (degreeZeroEquiv R A M).symm c =
      mk R A M 0 ((hochschildBimoduleCocyclesZeroCenterEquiv R A M).symm c) := by
  rw [degreeZeroEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply, zeroEquiv_symm_apply]

private noncomputable def degreeOneToFun :
    hochschildBimoduleCohomology R A M 1 →ₗ[R]
      (hochschildBimoduleDerivationSubmodule R A M ⧸
        hochschildBimoduleInnerInDerivationSubmodule R A M) :=
  desc 1
    ((hochschildBimoduleInnerInDerivationSubmodule R A M).mkQ.comp
      (hochschildBimoduleCocyclesOneEquiv R A M).toLinearMap)
    fun z hz ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero,
        mem_hochschildBimoduleInnerInDerivationSubmodule_iff,
        mem_hochschildBimoduleInnerDerivationSubmodule_iff]
      obtain ⟨m, hm⟩ := (mem_hochschildBimoduleCoboundaries_one_iff R A M).1 hz
      refine ⟨m, fun a ↦ ?_⟩
      simpa [coe_hochschildBimoduleCocyclesOneEquiv_apply,
        MultilinearMap.ofSubsingleton] using hm a

private noncomputable def degreeOneInvFun :
    (hochschildBimoduleDerivationSubmodule R A M ⧸
      hochschildBimoduleInnerInDerivationSubmodule R A M) →ₗ[R]
        hochschildBimoduleCohomology R A M 1 :=
  (hochschildBimoduleInnerInDerivationSubmodule R A M).liftQ
    ((mk R A M 1).comp (hochschildBimoduleCocyclesOneEquiv R A M).symm.toLinearMap)
    fun d hd ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        mk_eq_zero_iff, mem_hochschildBimoduleCoboundaries_one_iff]
      rw [mem_hochschildBimoduleInnerInDerivationSubmodule_iff,
        mem_hochschildBimoduleInnerDerivationSubmodule_iff] at hd
      obtain ⟨m, hm⟩ := hd
      refine ⟨m, fun a ↦ ?_⟩
      simpa [coe_hochschildBimoduleCocyclesOneEquiv_symm_apply,
        MultilinearMap.ofSubsingleton] using hm a

/-- Canonical `R`-linear isomorphism `H¹(A, M) ≃ₗ[R] Der_R(A, M) ⧸ InnDer_R(A, M)` identifying
degree-`1` Hochschild cohomology with outer derivations of `A` into `M`. -/
noncomputable def degreeOneEquiv :
    hochschildBimoduleCohomology R A M 1 ≃ₗ[R]
      (hochschildBimoduleDerivationSubmodule R A M ⧸
        hochschildBimoduleInnerInDerivationSubmodule R A M) :=
  LinearEquiv.ofLinearMap (degreeOneToFun R A M) (degreeOneInvFun R A M)
    (LinearMap.ext fun q ↦ by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨d, rfl⟩
      change degreeOneToFun R A M (degreeOneInvFun R A M (Submodule.Quotient.mk d)) =
        Submodule.Quotient.mk d
      simp [degreeOneToFun, degreeOneInvFun])
    (linearMap_ext (LinearMap.ext fun z ↦ by
      simp [degreeOneToFun, degreeOneInvFun]))

variable {R A M} in
/-- Evaluation of `hochschildBimoduleCohomology.degreeOneEquiv` on the class of a degree-`1`
cocycle. -/
@[simp]
theorem degreeOneEquiv_mk (z : hochschildBimoduleCocycles R A M 1) :
    degreeOneEquiv R A M (mk R A M 1 z) =
      Submodule.Quotient.mk (hochschildBimoduleCocyclesOneEquiv R A M z) := by
  change degreeOneToFun R A M (mk R A M 1 z) = _
  simp [degreeOneToFun]

variable {R A M} in
/-- Evaluation of `(hochschildBimoduleCohomology.degreeOneEquiv R A M).symm` on the class of a
derivation. -/
theorem degreeOneEquiv_symm_mk (d : hochschildBimoduleDerivationSubmodule R A M) :
    (degreeOneEquiv R A M).symm (Submodule.Quotient.mk d) =
      mk R A M 1 ((hochschildBimoduleCocyclesOneEquiv R A M).symm d) := by
  rfl

end hochschildBimoduleCohomology

end LowDegreeCohomology

/-! ### 2. Separable-Algebra Contracting Homotopy and Vanishing in Positive Degree -/

section SeparableHomotopy

variable (R : Type u) (A : Type v) (M : Type w)
  [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Bilinear kernel for `separableHomotopy`, mapping `(x, op y)` and an `(n + 1)`-cochain `ω`
to `(a₀, …, aₙ₋₁) ↦ x • ω(y, a₀, …, aₙ₋₁)`. -/
def separableHomotopyAux (n : ℕ) (ω : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    A →ₗ[R] Aᵐᵒᵖ →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M where
  toFun x :=
    { toFun := fun y ↦
        MultilinearMap.mk' (fun a ↦ x • ω (Fin.cons y.unop a))
          (fun a i u v ↦ by simp only [Fin.cons_update, ω.map_update_add, smul_add])
          (fun a i r u ↦ by simp only [Fin.cons_update, ω.map_update_smul, smul_comm_left])
      map_add' := fun y₁ y₂ ↦ MultilinearMap.ext fun a ↦ by
        simp only [MultilinearMap.mk'_apply, MulOpposite.unop_add, ω.cons_add, smul_add,
          add_apply]
      map_smul' := fun r y ↦ MultilinearMap.ext fun a ↦ by
        simp only [MultilinearMap.mk'_apply, RingHom.id_apply, MulOpposite.unop_smul, ω.cons_smul,
          smul_comm_left, smul_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ MultilinearMap.ext fun a ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.mk'_apply, add_smul,
      LinearMap.add_apply, add_apply]
  map_smul' r x := LinearMap.ext fun y ↦ MultilinearMap.ext fun a ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.mk'_apply, RingHom.id_apply,
      smul_assoc, LinearMap.smul_apply, smul_apply]

variable {R A M} in
/-- Pointwise evaluation of `separableHomotopyAux`. -/
@[simp]
theorem separableHomotopyAux_apply (n : ℕ)
    (ω : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M)
    (x : A) (y : Aᵐᵒᵖ) (a : Fin n → A) :
    separableHomotopyAux R A M n ω x y a = x • ω (Fin.cons y.unop a) := by
  rfl

/-- Cochain contracting operator `Cⁿ⁺¹(A, M) →ₗ[R] Cⁿ(A, M)` induced by an enveloping element
`e : A ⊗[R] Aᵐᵒᵖ`, sending `x ⊗ₜ op y` to `ω ↦ (a ↦ x • ω (Fin.cons y a))`. -/
noncomputable def separableHomotopy (e : A ⊗[R] Aᵐᵒᵖ) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M where
  toFun ω := _root_.TensorProduct.lift (separableHomotopyAux R A M n ω) e
  map_add' ω₁ ω₂ := by
    induction e using TensorProduct.inductionOn with
    | tmul x y =>
      ext a
      simp only [TensorProduct.lift.tmul, separableHomotopyAux_apply, add_apply,
        smul_add]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂, add_add_add_comm]
  map_smul' r ω := by
    induction e using TensorProduct.inductionOn with
    | tmul x y =>
      ext a
      simp only [TensorProduct.lift.tmul, separableHomotopyAux_apply, RingHom.id_apply,
        smul_apply, smul_comm_left]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, RingHom.id_apply] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂, smul_add]

/-- Definitional characterization of `separableHomotopy`. -/
theorem separableHomotopy_def (e : A ⊗[R] Aᵐᵒᵖ) (n : ℕ)
    (ω : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    separableHomotopy R A M e n ω =
      _root_.TensorProduct.lift (separableHomotopyAux R A M n ω) e := by
  rfl

variable {R A M} in
/-- Evaluation of `separableHomotopy` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =]
theorem separableHomotopy_tmul (x : A) (y : Aᵐᵒᵖ) (n : ℕ)
    (ω : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) (a : Fin n → A) :
    separableHomotopy R A M (x ⊗ₜ[R] y) n ω a = x • ω (Fin.cons y.unop a) := by
  rw [separableHomotopy_def, TensorProduct.lift.tmul, separableHomotopyAux_apply]

/-- `separableHomotopy` vanishes at `0 : A ⊗[R] Aᵐᵒᵖ`. -/
@[simp]
theorem separableHomotopy_zero (n : ℕ) :
    separableHomotopy R A M (0 : A ⊗[R] Aᵐᵒᵖ) n = 0 :=
  LinearMap.ext fun ω ↦ by rw [separableHomotopy_def, map_zero, LinearMap.zero_apply]

/-- `separableHomotopy` is additive in the enveloping tensor. -/
@[simp]
theorem separableHomotopy_add (z₁ z₂ : A ⊗[R] Aᵐᵒᵖ) (n : ℕ) :
    separableHomotopy R A M (z₁ + z₂) n =
      separableHomotopy R A M z₁ n + separableHomotopy R A M z₂ n :=
  LinearMap.ext fun ω ↦ by rw [separableHomotopy_def, map_add]; rfl

/-- `separableHomotopy` is `R`-linear in the enveloping tensor. -/
@[simp]
theorem separableHomotopy_smul (r : R) (z : A ⊗[R] Aᵐᵒᵖ) (n : ℕ) :
    separableHomotopy R A M (r • z) n = r • separableHomotopy R A M z n :=
  LinearMap.ext fun ω ↦ by rw [separableHomotopy_def, map_smul]; rfl

private theorem fin_init_cons {α : Type*} {n : ℕ} (u : α) (a : Fin (n + 1) → α) :
    Fin.init (α := fun _ : Fin (n + 2) ↦ α) (Fin.cons u a) =
      Fin.cons (α := fun _ : Fin (n + 1) ↦ α) u
        (Fin.init (α := fun _ : Fin (n + 1) ↦ α) a) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ k => rfl

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

private theorem coboundary_separableHomotopy_tmul [SMulCommClass A Aᵐᵒᵖ M]
    (x : A) (y : Aᵐᵒᵖ) (n : ℕ) (ω : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M)
    (a : Fin (n + 1) → A) :
    (TauCeti.hochschildBimoduleCoboundary R A M n
        (separableHomotopy R A M (x ⊗ₜ[R] y) n ω) +
      separableHomotopy R A M (x ⊗ₜ[R] y) (n + 1)
        (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω)) a =
      Algebra.mulOpLinear R A (x ⊗ₜ[R] y) • ω a +
        (separableHomotopy R A M ((a 0 ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (x ⊗ₜ[R] y)) n ω (Fin.tail a) -
          separableHomotopy R A M (((1 : A) ⊗ₜ[R] op (a 0)) * (x ⊗ₜ[R] y)) n ω
            (Fin.tail a)) := by
  rw [add_apply, TauCeti.hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp only [separableHomotopy_tmul, Algebra.mulOpLinear_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
  rw [TauCeti.hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_succ]
  have hcons0 : Fin.cons (α := fun _ : Fin (n + 2) ↦ A) y.unop a 0 = y.unop := rfl
  have htail : Fin.tail (Fin.cons (α := fun _ : Fin (n + 2) ↦ A) y.unop a) = a := rfl
  have hlast :
      Fin.cons (α := fun _ : Fin (n + 2) ↦ A) y.unop a (Fin.last (n + 1)) = a (Fin.last n) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have h0 : Fin.contractNth (0 : Fin (n + 1)).castSucc (· * ·) (Fin.cons y.unop a) =
      Fin.cons (y.unop * a 0) (Fin.tail a) := by
    rw [Fin.castSucc_zero, Fin.contractNth_zero_cons]
  have hinner :
      (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
        (x • ω (Fin.cons y.unop (Fin.contractNth j.castSucc (· * ·) a)))) +
      x • (∑ j : Fin n, (-1 : ℤ) ^ ((j.succ : ℕ) + 1) •
        ω (Fin.contractNth j.succ.castSucc (· * ·) (Fin.cons y.unop a))) = 0 := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    cases n with
    | zero => exact j.elim0
    | succ m =>
      rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, Fin.val_succ,
        pow_succ' (-1 : ℤ) ((j : ℕ) + 1), neg_one_mul, neg_smul, smul_neg,
        smul_comm x ((-1 : ℤ) ^ ((j : ℕ) + 1)), add_neg_cancel]
  have hlast_cancel :
      (-1 : ℤ) ^ (n + 1) • op (a (Fin.last n)) • (x • ω (Fin.cons y.unop (Fin.init a))) +
      x • ((-1 : ℤ) ^ (n + 1 + 1) • op (a (Fin.last n)) •
        ω (Fin.init (α := fun _ : Fin (n + 2) ↦ A)
          (Fin.cons (α := fun _ : Fin (n + 2) ↦ A) y.unop a))) = 0 := by
    rw [fin_init_cons, pow_succ' (-1 : ℤ) (n + 1), neg_one_mul, neg_smul, smul_neg,
      smul_comm x ((-1 : ℤ) ^ (n + 1)), smul_comm x (op (a (Fin.last n))), add_neg_cancel]
  rw [hcons0, htail, hlast, h0]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, smul_add, smul_neg, ← mul_smul]
  calc (a 0 * x) • ω (Fin.cons y.unop (Fin.tail a)) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          (x • ω (Fin.cons y.unop (Fin.contractNth j.castSucc (· * ·) a))) +
        (-1 : ℤ) ^ (n + 1) • op (a (Fin.last n)) • (x • ω (Fin.cons y.unop (Fin.init a))) +
        ((x * y.unop) • ω a +
          (-(x • ω (Fin.cons (y.unop * a 0) (Fin.tail a))) +
            x • ∑ j : Fin n, (-1 : ℤ) ^ ((j.succ : ℕ) + 1) •
              ω (Fin.contractNth j.succ.castSucc (· * ·) (Fin.cons y.unop a))) +
          x • ((-1 : ℤ) ^ (n + 1 + 1) • op (a (Fin.last n)) •
            ω (Fin.init (α := fun _ : Fin (n + 2) ↦ A)
              (Fin.cons (α := fun _ : Fin (n + 2) ↦ A) y.unop a))))
      = (x * y.unop) • ω a +
          ((a 0 * x) • ω (Fin.cons y.unop (Fin.tail a)) -
            x • ω (Fin.cons (y.unop * a 0) (Fin.tail a))) +
          ((∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
              (x • ω (Fin.cons y.unop (Fin.contractNth j.castSucc (· * ·) a))) +
            x • ∑ j : Fin n, (-1 : ℤ) ^ ((j.succ : ℕ) + 1) •
              ω (Fin.contractNth j.succ.castSucc (· * ·) (Fin.cons y.unop a))) +
          ((-1 : ℤ) ^ (n + 1) • op (a (Fin.last n)) •
              (x • ω (Fin.cons y.unop (Fin.init a))) +
            x • ((-1 : ℤ) ^ (n + 1 + 1) • op (a (Fin.last n)) •
              ω (Fin.init (α := fun _ : Fin (n + 2) ↦ A)
                (Fin.cons (α := fun _ : Fin (n + 2) ↦ A) y.unop a))))) := by abel
    _ = (x * y.unop) • ω a +
          ((a 0 * x) • ω (Fin.cons y.unop (Fin.tail a)) -
            x • ω (Fin.cons (y.unop * a 0) (Fin.tail a))) := by
        rw [hinner, hlast_cancel, add_zero, add_zero]

/-- General homotopy identity for `separableHomotopy` on an arbitrary enveloping element
`z : A ⊗[R] Aᵐᵒᵖ`:
`(δ (s z ω) + s z (δ ω)) a =`
`μ(z) • ω a + s ((a₀ ⊗ 1) z) ω (tail a) - s ((1 ⊗ op a₀) z) ω (tail a)`. -/
theorem coboundary_separableHomotopy_add_separableHomotopy_coboundary [SMulCommClass A Aᵐᵒᵖ M]
    (z : A ⊗[R] Aᵐᵒᵖ) (n : ℕ) (ω : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M)
    (a : Fin (n + 1) → A) :
    (TauCeti.hochschildBimoduleCoboundary R A M n (separableHomotopy R A M z n ω) +
        separableHomotopy R A M z (n + 1)
          (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω)) a =
      Algebra.mulOpLinear R A z • ω a +
        (separableHomotopy R A M ((a 0 ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) n ω (Fin.tail a) -
          separableHomotopy R A M (((1 : A) ⊗ₜ[R] op (a 0)) * z) n ω (Fin.tail a)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    exact coboundary_separableHomotopy_tmul R A M x y n ω a
  | add z₁ z₂ hz₁ hz₂ =>
    have hL :
        (TauCeti.hochschildBimoduleCoboundary R A M n (separableHomotopy R A M (z₁ + z₂) n ω) +
            separableHomotopy R A M (z₁ + z₂) (n + 1)
              (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω)) a =
          (TauCeti.hochschildBimoduleCoboundary R A M n (separableHomotopy R A M z₁ n ω) +
              separableHomotopy R A M z₁ (n + 1)
                (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω)) a +
            (TauCeti.hochschildBimoduleCoboundary R A M n (separableHomotopy R A M z₂ n ω) +
              separableHomotopy R A M z₂ (n + 1)
                (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω)) a := by
      simp only [separableHomotopy_add, LinearMap.add_apply, map_add, add_apply]
      abel
    rw [hL, hz₁, hz₂]
    simp only [map_add, add_smul, mul_add, separableHomotopy_add, LinearMap.add_apply,
      add_apply]
    abel

/-- **Contracting homotopy from an enveloping separability idempotent**: for any
`he : Algebra.IsEnvelopingSeparabilityIdempotent R e`,
`δ_n (s_n ω) + s_{n+1} (δ_{n+1} ω) = ω` for every `n : ℕ` and `(n + 1)`-cochain `ω`. -/
theorem coboundary_separableHomotopy_add [SMulCommClass A Aᵐᵒᵖ M]
    {e : A ⊗[R] Aᵐᵒᵖ} (he : Algebra.IsEnvelopingSeparabilityIdempotent R e)
    (n : ℕ) (ω : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    TauCeti.hochschildBimoduleCoboundary R A M n (separableHomotopy R A M e n ω) +
        separableHomotopy R A M e (n + 1)
          (TauCeti.hochschildBimoduleCoboundary R A M (n + 1) ω) =
      ω := by
  obtain ⟨he1, he2⟩ := (Algebra.isEnvelopingSeparabilityIdempotent_iff R e).mp he
  ext a
  rw [coboundary_separableHomotopy_add_separableHomotopy_coboundary R A M e n ω a,
    he1, one_smul, he2 (a 0), sub_self, add_zero]

end SeparableHomotopy

section SeparableVanishing

/-- **Vanishing of positive-degree Hochschild cohomology for separable algebras**: if `A` is
associative separable over `R`, then `Hⁿ(A, M)` is subsingleton (hence trivial) for every `n ≥ 1`
and every `R`-central `A`-bimodule `M`. -/
theorem subsingleton_hochschildBimoduleCohomology_of_isAssociativeSeparable
    (R : Type u) (A : Type v) (M : Type w)
    [CommRing R] [Semiring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [Algebra.IsAssociativeSeparable R A] (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (hochschildBimoduleCohomology R A M n) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
    refine subsingleton_iff_forall_eq 0 |>.2 fun x ↦ ?_
    obtain ⟨z, rfl⟩ := hochschildBimoduleCohomology.mk_surjective R A M (m + 1) x
    rw [hochschildBimoduleCohomology.mk_eq_zero_iff, mem_hochschildBimoduleCoboundaries_succ_iff]
    refine ⟨separableHomotopy R A M (Algebra.envelopingSeparabilityIdempotent R A) m z.val, ?_⟩
    have h := coboundary_separableHomotopy_add R A M
      (Algebra.isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A) m z.val
    rw [(mem_hochschildBimoduleCocycles_iff R A M).1 z.property, map_zero, add_zero] at h
    exact h

/-- **Vanishing of positive-degree Hochschild cohomology for matrix algebras**: for any
commutative ring `R`, finite index type `ι`, and `R`-central `Matrix ι ι R`-bimodule `M`,
`Hⁿ(Matrix ι ι R, M)` is subsingleton for every `n ≥ 1` (covering both empty and nonempty `ι`). -/
theorem subsingleton_hochschildBimoduleCohomology_matrix
    {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module (Matrix ι ι R) M] [Module (Matrix ι ι R)ᵐᵒᵖ M]
    [IsScalarTower R (Matrix ι ι R) M] [IsScalarTower R (Matrix ι ι R)ᵐᵒᵖ M]
    [SMulCommClass (Matrix ι ι R) (Matrix ι ι R)ᵐᵒᵖ M]
    (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (hochschildBimoduleCohomology R (Matrix ι ι R) M n) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hmat : Subsingleton (Matrix ι ι R) :=
      ⟨fun X Y ↦ by ext i; exact isEmptyElim i⟩
    have h10 : (1 : Matrix ι ι R) = 0 := Subsingleton.elim _ _
    have hm : Subsingleton M :=
      ⟨fun m₁ m₂ ↦ by
        have hzero (m : M) : m = 0 := by
          calc m = (1 : Matrix ι ι R) • m := (one_smul _ _).symm
            _ = (0 : Matrix ι ι R) • m := by rw [h10]
            _ = 0 := zero_smul _ _
        rw [hzero m₁, hzero m₂]⟩
    have hco : Subsingleton (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ Matrix ι ι R) M) :=
      ⟨fun f g ↦ MultilinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact Function.Surjective.subsingleton (hochschildBimoduleCohomology.mk_surjective _ _ _ n)
  · exact subsingleton_hochschildBimoduleCohomology_of_isAssociativeSeparable
      R (Matrix ι ι R) M n hn

end SeparableVanishing

/-! ### 3. Nontriviality and Sharpness Witnesses in Degrees Zero and One -/

section Nontriviality

/-- Over any commutative ring `R`, `H⁰(R, R) ≃ₗ[R] R`. -/
noncomputable def hochschildBimoduleCohomologyZeroSelfEquiv (R : Type u) [CommRing R] :
    hochschildBimoduleCohomology R R R 0 ≃ₗ[R] R :=
  (hochschildBimoduleCohomology.degreeZeroEquiv R R R).trans <|
    { toFun := fun c ↦ (c : R)
      invFun := fun r ↦ ⟨r, fun a ↦ by
        rw [smul_eq_mul, op_smul_eq_mul, mul_comm]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Over any nontrivial commutative ring `R`, `H⁰(R, R)` is nontrivial, showing sharpness of the
`1 ≤ n` hypothesis in
`subsingleton_hochschildBimoduleCohomology_of_isAssociativeSeparable`. -/
theorem nontrivial_hochschildBimoduleCohomology_zero_self
    (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial (hochschildBimoduleCohomology R R R 0) :=
  (hochschildBimoduleCohomologyZeroSelfEquiv R).symm.injective.nontrivial

/-- Over any nontrivial commutative ring `R`, `H⁰(M₂(R), M₂(R))` is nontrivial (witnessed by the
identity matrix `1` in the center of `M₂(R)`), showing sharpness of `1 ≤ n` in
`subsingleton_hochschildBimoduleCohomology_matrix`. -/
theorem nontrivial_hochschildBimoduleCohomology_zero_matrix
    (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial
      (hochschildBimoduleCohomology R (Matrix (Fin 2) (Fin 2) R)
        (TauCeti.Bimodule (AlgHom.id R (Matrix (Fin 2) (Fin 2) R))) 0) := by
  let A := Matrix (Fin 2) (Fin 2) R
  let M := TauCeti.Bimodule (AlgHom.id R A)
  have hone : TauCeti.Bimodule.of (AlgHom.id R A) 1 ∈ hochschildBimoduleCenter R A M := by
    intro a
    rw [TauCeti.Algebra.TensorProduct.smul_moduleLeft,
      TauCeti.Algebra.TensorProduct.smul_moduleRight,
      TauCeti.Bimodule.smul_of, TauCeti.Bimodule.smul_of]
    simp
  have hne : (⟨TauCeti.Bimodule.of (AlgHom.id R A) 1, hone⟩ :
      hochschildBimoduleCenter R A M) ≠ 0 := by
    intro h
    have h10 : (1 : A) = 0 := (TauCeti.Bimodule.of (AlgHom.id R A)).injective
      ((congrArg Subtype.val h).trans (map_zero _).symm)
    exact one_ne_zero h10
  have hsub : Nontrivial (hochschildBimoduleCenter R A M) :=
    ⟨⟨⟨TauCeti.Bimodule.of (AlgHom.id R A) 1, hone⟩, 0, hne⟩⟩
  exact (hochschildBimoduleCohomology.degreeZeroEquiv R A M).symm.injective.nontrivial

/-- Over any nontrivial commutative ring `R`, `H¹(R[X], R[X])` is nontrivial (witnessed by the
formal derivative `Polynomial.derivative`), showing that separability cannot be omitted from
`subsingleton_hochschildBimoduleCohomology_of_isAssociativeSeparable` in degree `1`. -/
theorem nontrivial_hochschildBimoduleCohomology_one_polynomial
    (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial
      (hochschildBimoduleCohomology R (Polynomial R)
        (TauCeti.Bimodule (AlgHom.id R (Polynomial R))) 1) := by
  let A := Polynomial R
  let M := TauCeti.Bimodule (AlgHom.id R A)
  let dFun : A →ₗ[R] M :=
    (TauCeti.Bimodule.of (AlgHom.id R A)).toLinearMap.comp Polynomial.derivative
  have hd : dFun ∈ hochschildBimoduleDerivationSubmodule R A M := by
    intro a b
    change TauCeti.Bimodule.of (AlgHom.id R A) (Polynomial.derivative (a * b)) =
      a • TauCeti.Bimodule.of (AlgHom.id R A) (Polynomial.derivative b) +
        op b • TauCeti.Bimodule.of (AlgHom.id R A) (Polynomial.derivative a)
    rw [TauCeti.Algebra.TensorProduct.smul_moduleLeft,
      TauCeti.Algebra.TensorProduct.smul_moduleRight,
      TauCeti.Bimodule.smul_of, TauCeti.Bimodule.smul_of, AlgHom.id_apply, AlgHom.id_apply,
      unop_one, unop_op, mul_one, one_mul,
      ← map_add, Polynomial.derivative_mul, mul_comm (Polynomial.derivative a) b, add_comm]
  let d : hochschildBimoduleDerivationSubmodule R A M := ⟨dFun, hd⟩
  have hne : (Submodule.Quotient.mk d :
      hochschildBimoduleDerivationSubmodule R A M ⧸
        hochschildBimoduleInnerInDerivationSubmodule R A M) ≠ 0 := by
    intro hmk
    rw [Submodule.Quotient.mk_eq_zero, mem_hochschildBimoduleInnerInDerivationSubmodule_iff,
      mem_hochschildBimoduleInnerDerivationSubmodule_iff] at hmk
    obtain ⟨m, hm⟩ := hmk
    have hX := hm (Polynomial.X : A)
    have hinner : (Polynomial.X : A) • m - op (Polynomial.X : A) • m = 0 := by
      obtain ⟨p, rfl⟩ := (TauCeti.Bimodule.of (AlgHom.id R A)).surjective m
      rw [TauCeti.Algebra.TensorProduct.smul_moduleLeft,
        TauCeti.Algebra.TensorProduct.smul_moduleRight,
        TauCeti.Bimodule.smul_of, TauCeti.Bimodule.smul_of, AlgHom.id_apply, AlgHom.id_apply,
        unop_one, unop_op, mul_one, one_mul, mul_comm p Polynomial.X, sub_self]
    rw [hinner] at hX
    have h10 : (1 : A) = 0 := by
      have h' : TauCeti.Bimodule.of (AlgHom.id R A)
            (Polynomial.derivative (Polynomial.X : A)) =
          TauCeti.Bimodule.of (AlgHom.id R A) 0 :=
        hX.trans (map_zero _).symm
      simpa [Polynomial.derivative_X] using (TauCeti.Bimodule.of (AlgHom.id R A)).injective h'
    exact one_ne_zero h10
  have hsub : Nontrivial (hochschildBimoduleDerivationSubmodule R A M ⧸
      hochschildBimoduleInnerInDerivationSubmodule R A M) :=
    ⟨⟨Submodule.Quotient.mk d, 0, hne⟩⟩
  exact (hochschildBimoduleCohomology.degreeOneEquiv R A M).symm.injective.nontrivial

end Nontriviality

end HochschildCohomology
