module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.GroupWithZero.Action.FunLike
public import Mathlib.Algebra.Module.FunLike
public import TauCeti.Algebra.CentralSimple.Bimodule
public import TauCeti.RingTheory.Derivation.Bimodule

import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Enveloping Multiplication and Relative Universal One-Forms

For an associative unital `R`-algebra `A` with enveloping algebra `A ⊗[R] Aᵐᵒᵖ`, this module
constructs the bimodule of relative universal one-forms `RelativeOneForms R A` as the kernel left
ideal of `envelopingMul R A`, establishes the split fundamental exact sequence and universal
property representing associative bimodule derivations `BimoduleDerivation R A M`, and computes the
free `(F ⊗[R] Fᵐᵒᵖ)`-basis of `RelativeOneForms R F` for `F = FreeAlgebra R X`.

## Main declarations

* `TauCeti.EnvelopingBimodule` and `TauCeti.BimoduleEnveloping`: type synonyms bridging left
  `(A ⊗[R] Aᵐᵒᵖ)`-modules and `R`-central `A`-bimodules without typeclass diamonds.
* `TauCeti.envelopingMul`, `TauCeti.envelopingSection`, and `TauCeti.tensorEquivEnveloping`:
  enveloping multiplication, its left `A`-linear section `a ↦ a ⊗ₜ 1`, and tensor
  transposition `(A ⊗[R] A) ≃ₗ[R] (A ⊗[R] Aᵐᵒᵖ)`.
* `TauCeti.RelativeOneForms`, `TauCeti.RelativeOneForms.derivation`,
  `TauCeti.RelativeOneForms.retraction`, `TauCeti.RelativeOneForms.liftEquiv`, and
  `TauCeti.RelativeOneForms.bimoduleLiftEquiv`: relative universal one-forms, the universal
  derivation, the fundamental left `A`-linear retraction, and the universal property equivalences.
* `TauCeti.BimoduleDerivation.freeAlgebraEquiv` and `TauCeti.RelativeOneForms.freeAlgebraBasis`:
  generator evaluation for derivations on `FreeAlgebra R X` and the free enveloping basis of
  `RelativeOneForms R (FreeAlgebra R X)`.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

universe u v w

/-! ### Module structure and functoriality for bimodule derivations -/

namespace BimoduleDerivation

section AddCommMonoid
variable {k : Type u} {A : Type v} {M : Type w}
  [CommSemiring k] [Semiring A] [AddCommMonoid M] [Algebra k A]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

/-- Evaluating a `BimoduleDerivation` built directly from a linear map `f` yields `f a`. -/
@[simp, grind =] theorem mk_apply (f : A →ₗ[k] M) (h1 h2) (a : A) :
    ({ toLinearMap := f, map_one_eq_zero' := h1, leibniz' := h2 } : BimoduleDerivation k A M) a =
      f a := (rfl)

/-- The zero bimodule derivation sending every algebra element to `0`. -/
instance instZero : Zero (BimoduleDerivation k A M) :=
  ⟨{ toLinearMap := 0, map_one_eq_zero' := rfl, leibniz' := fun _ _ ↦ by simp }⟩

/-- Evaluating the zero bimodule derivation yields `0`. -/
instance instIsZeroApply : IsZeroApply (BimoduleDerivation k A M) where

/-- The underlying `k`-linear map of the zero bimodule derivation is `0`. -/
@[simp, grind =] theorem coe_zero_linearMap :
    ((0 : BimoduleDerivation k A M) : A →ₗ[k] M) = 0 := (rfl)

/-- Pointwise addition of bimodule derivations. -/
instance instAdd : Add (BimoduleDerivation k A M) :=
  ⟨fun D E ↦ { toLinearMap := D.toLinearMap + E.toLinearMap, map_one_eq_zero' := by simp
               leibniz' := fun a b ↦ by
                 simp only [LinearMap.add_apply, coe_toLinearMap, leibniz, smul_add,
                   add_add_add_comm] }⟩

/-- Pointwise evaluation of a sum of bimodule derivations. -/
instance instIsAddApply : IsAddApply (BimoduleDerivation k A M) where

/-- The underlying `k`-linear map of `D + E` is the sum of the underlying `k`-linear maps. -/
@[simp, grind =] theorem coe_add_linearMap (D E : BimoduleDerivation k A M) :
    ((D + E : BimoduleDerivation k A M) : A →ₗ[k] M) =
      (D : A →ₗ[k] M) + (E : A →ₗ[k] M) := (rfl)

/-- Pointwise scalar multiplication of bimodule derivations by commuting scalars. -/
instance instSMul {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass k S M]
    [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] : SMul S (BimoduleDerivation k A M) :=
  ⟨fun r D ↦ { toLinearMap := r • D.toLinearMap, map_one_eq_zero' := by simp
               leibniz' := fun a b ↦ by
                 simp only [LinearMap.smul_apply, coe_toLinearMap, leibniz, smul_add,
                   smul_comm r (_ : A) (_ : M), smul_comm r (_ : Aᵐᵒᵖ) (_ : M)] }⟩

/-- Pointwise evaluation of scalar multiples of bimodule derivations. -/
instance instIsSMulApply {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass k S M]
    [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] :
    IsSMulApply S (BimoduleDerivation k A M) where

/-- The underlying `k`-linear map of `r • D` is `r` times the underlying `k`-linear map of `D`. -/
@[simp, grind =] theorem coe_smul_linearMap {S : Type*} [Monoid S] [DistribMulAction S M]
    [SMulCommClass k S M] [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M]
    (r : S) (D : BimoduleDerivation k A M) :
    ((r • D : BimoduleDerivation k A M) : A →ₗ[k] M) = r • (D : A →ₗ[k] M) := (rfl)

/-- Bimodule derivations form an additive commutative monoid under pointwise addition. -/
instance instAddCommMonoid : AddCommMonoid (BimoduleDerivation k A M) :=
  fast_instance% FunLike.addCommMonoid

/-- Bimodule derivations carry `0` as default element. -/
instance instInhabited : Inhabited (BimoduleDerivation k A M) := ⟨0⟩

/-- Distributive multiplicative action on bimodule derivations. -/
instance instDistribMulAction {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass k S M]
    [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] :
    DistribMulAction S (BimoduleDerivation k A M) := fast_instance% FunLike.distribMulAction

/-- Module structure on bimodule derivations over any semiring of commuting scalars. -/
instance instModule {S : Type*} [Semiring S] [Module S M] [SMulCommClass k S M]
    [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] : Module S (BimoduleDerivation k A M) :=
  fast_instance% FunLike.module

/-- Postcomposing a bimodule derivation with a `k`-linear bimodule homomorphism. -/
def compBimoduleMap {N : Type*} [AddCommMonoid N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
    (f : M →ₗ[k] N) (hleft : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hright : ∀ (b : Aᵐᵒᵖ) (m : M), f (b • m) = b • f m)
    (D : BimoduleDerivation k A M) : BimoduleDerivation k A N where
  toLinearMap := f.comp D.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.comp_apply, coe_toLinearMap, D.leibniz, map_add, hleft, hright]

/-- Pointwise evaluation of `BimoduleDerivation.compBimoduleMap`. -/
@[simp, grind =] theorem compBimoduleMap_apply {N : Type*} [AddCommMonoid N] [Module k N]
    [Module A N] [Module Aᵐᵒᵖ N] (f : M →ₗ[k] N)
    (hleft : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hright : ∀ (b : Aᵐᵒᵖ) (m : M), f (b • m) = b • f m)
    (D : BimoduleDerivation k A M) (a : A) :
    compBimoduleMap f hleft hright D a = f (D a) := (rfl)

end AddCommMonoid

section AddCommGroup
variable {k : Type u} {A : Type v} {M : Type w}
  [CommSemiring k] [Semiring A] [AddCommGroup M] [Algebra k A]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

/-- Pointwise negation of a bimodule derivation into an additive group. -/
instance instNeg : Neg (BimoduleDerivation k A M) :=
  ⟨fun D ↦ { toLinearMap := -D.toLinearMap, map_one_eq_zero' := by simp
             leibniz' := fun a b ↦ by
               simp only [LinearMap.neg_apply, coe_toLinearMap, leibniz, smul_neg, neg_add_rev,
                 add_comm] }⟩

/-- Pointwise evaluation of a negated bimodule derivation. -/
instance instIsNegApply : IsNegApply (BimoduleDerivation k A M) where

/-- The underlying `k`-linear map of `-D` is the negation of the underlying `k`-linear map. -/
@[simp, grind =] theorem coe_neg_linearMap (D : BimoduleDerivation k A M) :
    ((-D : BimoduleDerivation k A M) : A →ₗ[k] M) = -(D : A →ₗ[k] M) := (rfl)

/-- Pointwise subtraction of bimodule derivations into an additive group. -/
instance instSub : Sub (BimoduleDerivation k A M) :=
  ⟨fun D E ↦ { toLinearMap := D.toLinearMap - E.toLinearMap, map_one_eq_zero' := by simp
               leibniz' := fun a b ↦ by
                 simp only [LinearMap.sub_apply, coe_toLinearMap, leibniz, smul_sub,
                   add_sub_add_comm] }⟩

/-- Pointwise evaluation of a difference of bimodule derivations. -/
instance instIsSubApply : IsSubApply (BimoduleDerivation k A M) where

/-- The underlying `k`-linear map of `D - E` is the difference of the underlying `k`-linear maps. -/
@[simp, grind =] theorem coe_sub_linearMap (D E : BimoduleDerivation k A M) :
    ((D - E : BimoduleDerivation k A M) : A →ₗ[k] M) =
      (D : A →ₗ[k] M) - (E : A →ₗ[k] M) := (rfl)

/-- Bimodule derivations into an additive commutative group form an additive commutative group. -/
instance instAddCommGroup : AddCommGroup (BimoduleDerivation k A M) :=
  fast_instance% FunLike.addCommGroup

end AddCommGroup

end BimoduleDerivation

/-! ### Bridges between enveloping-algebra modules and `R`-central bimodules -/

/-- Type synonym equipping a left `(A ⊗[R] Aᵐᵒᵖ)`-module `M` with its restricted left
`A`-action `a • m = (a ⊗ₜ 1) • m` and right `A`-action `b • m = (1 ⊗ₜ b) • m`,
avoiding typeclass diamonds when `M` already carries an unrelated `A`-action (such as
`M = A ⊗[R] Aᵐᵒᵖ`). -/
@[expose] def EnvelopingBimodule (_R _A : Type*) (M : Type*) : Type _ := M

namespace EnvelopingBimodule

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Additive commutative monoid structure transported to `EnvelopingBimodule R A M`. -/
instance instAddCommMonoid [AddCommMonoid M] : AddCommMonoid (EnvelopingBimodule R A M) :=
  inferInstanceAs (AddCommMonoid M)

/-- Additive commutative group structure transported to `EnvelopingBimodule R A M`. -/
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (EnvelopingBimodule R A M) :=
  inferInstanceAs (AddCommGroup M)

/-- Ground-semiring module structure transported to `EnvelopingBimodule R A M`. -/
instance instModuleGround [AddCommMonoid M] [Module R M] : Module R (EnvelopingBimodule R A M) :=
  inferInstanceAs (Module R M)

/-- Nontriviality transported to `EnvelopingBimodule R A M`. -/
instance instNontrivial [Nontrivial M] : Nontrivial (EnvelopingBimodule R A M) :=
  inferInstanceAs (Nontrivial M)

/-- Canonical `R`-linear carrier identification `M ≃ₗ[R] EnvelopingBimodule R A M`. -/
def of [AddCommMonoid M] [Module R M] : M ≃ₗ[R] EnvelopingBimodule R A M := LinearEquiv.refl R M

section EnvelopingAction
variable [AddCommMonoid M] [Module (A ⊗[R] Aᵐᵒᵖ) M]

/-- Left `(A ⊗[R] Aᵐᵒᵖ)`-module structure transported to `EnvelopingBimodule R A M`. -/
instance instModuleEnveloping : Module (A ⊗[R] Aᵐᵒᵖ) (EnvelopingBimodule R A M) :=
  inferInstanceAs (Module (A ⊗[R] Aᵐᵒᵖ) M)

/-- Restricted left `A`-module structure `a • m = (a ⊗ₜ 1) • m` on
`EnvelopingBimodule R A M`. -/
noncomputable instance instModuleLeft : Module A (EnvelopingBimodule R A M) :=
  Algebra.TensorProduct.moduleLeft (k := R) (A := A) (B := Aᵐᵒᵖ) (EnvelopingBimodule R A M)

/-- Restricted right `A`-module structure `b • m = (1 ⊗ₜ b) • m` on
`EnvelopingBimodule R A M`. -/
noncomputable instance instModuleRight : Module Aᵐᵒᵖ (EnvelopingBimodule R A M) :=
  Algebra.TensorProduct.moduleRight (k := R) (A := A) (B := Aᵐᵒᵖ) (EnvelopingBimodule R A M)

/-- The restricted left `A`-action and right `Aᵐᵒᵖ`-action on `EnvelopingBimodule R A M`
commute. -/
noncomputable instance instSMulCommClass : SMulCommClass A Aᵐᵒᵖ (EnvelopingBimodule R A M) :=
  Algebra.TensorProduct.moduleSMulCommClass (k := R) (A := A) (B := Aᵐᵒᵖ)
    (EnvelopingBimodule R A M)

/-- Ground-ring scalar tower over `A ⊗[R] Aᵐᵒᵖ` on `EnvelopingBimodule R A M`. -/
instance instIsScalarTowerEnveloping [Module R M] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M] :
    IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) (EnvelopingBimodule R A M) :=
  inferInstanceAs (IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M)

/-- Compatibility of the restricted left `A`-action with the `R`-action. -/
noncomputable instance instIsScalarTowerLeft
    [Module R M] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M] :
    IsScalarTower R A (EnvelopingBimodule R A M) :=
  Algebra.TensorProduct.moduleLeftIsScalarTower (k := R) (A := A) (B := Aᵐᵒᵖ)
    (EnvelopingBimodule R A M)

/-- Compatibility of the restricted right `Aᵐᵒᵖ`-action with the `R`-action. -/
noncomputable instance instIsScalarTowerRight
    [Module R M] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M] :
    IsScalarTower R Aᵐᵒᵖ (EnvelopingBimodule R A M) :=
  Algebra.TensorProduct.moduleRightIsScalarTower (k := R) (A := A) (B := Aᵐᵒᵖ)
    (EnvelopingBimodule R A M)

/-- Left `A`-action on `EnvelopingBimodule.of R A M m` is left action by `a ⊗ₜ 1`. -/
@[simp, grind =] theorem smul_left_of [Module R M] (a : A) (m : M) :
    a • of R A M m = of R A M ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • m) := (rfl)

/-- Right `A`-action (`Aᵐᵒᵖ`-action) on `EnvelopingBimodule.of R A M m` is action by
`1 ⊗ₜ b`. -/
@[simp, grind =] theorem smul_right_of [Module R M] (b : Aᵐᵒᵖ) (m : M) :
    b • of R A M m = of R A M (((1 : A) ⊗ₜ[R] b) • m) := (rfl)

/-- `(EnvelopingBimodule.of R A M).symm` converts left `A`-action to action by `a ⊗ₜ 1`. -/
@[simp, grind =] theorem symm_smul_left [Module R M] (a : A) (x : EnvelopingBimodule R A M) :
    (of R A M).symm (a • x) = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • (of R A M).symm x := (rfl)

/-- `(EnvelopingBimodule.of R A M).symm` converts right `Aᵐᵒᵖ`-action to action by
`1 ⊗ₜ b`. -/
@[simp, grind =] theorem symm_smul_right
    [Module R M] (b : Aᵐᵒᵖ) (x : EnvelopingBimodule R A M) :
    (of R A M).symm (b • x) = ((1 : A) ⊗ₜ[R] b) • (of R A M).symm x := (rfl)

/-- `EnvelopingBimodule.of R A M` intertwines the `(A ⊗[R] Aᵐᵒᵖ)`-action. -/
@[simp, grind =] theorem smul_enveloping_of [Module R M] (z : A ⊗[R] Aᵐᵒᵖ) (m : M) :
    z • of R A M m = of R A M (z • m) := (rfl)

/-- `(EnvelopingBimodule.of R A M).symm` intertwines the `(A ⊗[R] Aᵐᵒᵖ)`-action. -/
@[simp, grind =] theorem symm_smul_enveloping [Module R M] (z : A ⊗[R] Aᵐᵒᵖ)
    (x : EnvelopingBimodule R A M) :
    (of R A M).symm (z • x) = z • (of R A M).symm x := (rfl)

end EnvelopingAction

end EnvelopingBimodule

/-- Type synonym equipping an `R`-central `A`-bimodule `M` with its combined left
`(A ⊗[R] Aᵐᵒᵖ)`-module action `(a ⊗ₜ b) • m = a • b • m`. -/
@[expose] def BimoduleEnveloping (_R _A : Type*) (M : Type*) : Type _ := M

namespace BimoduleEnveloping

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Additive commutative monoid structure transported to `BimoduleEnveloping R A M`. -/
instance instAddCommMonoid [AddCommMonoid M] : AddCommMonoid (BimoduleEnveloping R A M) :=
  inferInstanceAs (AddCommMonoid M)

/-- Additive commutative group structure transported to `BimoduleEnveloping R A M`. -/
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (BimoduleEnveloping R A M) :=
  inferInstanceAs (AddCommGroup M)

/-- Ground-semiring module structure transported to `BimoduleEnveloping R A M`. -/
instance instModuleGround [AddCommMonoid M] [Module R M] : Module R (BimoduleEnveloping R A M) :=
  inferInstanceAs (Module R M)

/-- Nontriviality transported to `BimoduleEnveloping R A M`. -/
instance instNontrivial [Nontrivial M] : Nontrivial (BimoduleEnveloping R A M) :=
  inferInstanceAs (Nontrivial M)

/-- Canonical `R`-linear carrier identification `M ≃ₗ[R] BimoduleEnveloping R A M`. -/
def of [AddCommMonoid M] [Module R M] : M ≃ₗ[R] BimoduleEnveloping R A M := LinearEquiv.refl R M

section BimoduleAction
variable [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- Combined left `(A ⊗[R] Aᵐᵒᵖ)`-module structure on `BimoduleEnveloping R A M`. -/
noncomputable instance instModuleEnveloping :
    Module (A ⊗[R] Aᵐᵒᵖ) (BimoduleEnveloping R A M) :=
  TensorProduct.Algebra.module (R := R) (A := A) (B := Aᵐᵒᵖ) (M := M)

/-- Pure tensor action `(a ⊗ₜ b) • of R A M m = of R A M (a • b • m)`. -/
@[simp, grind =] theorem smul_tmul_of (a : A) (b : Aᵐᵒᵖ) (m : M) :
    (a ⊗ₜ[R] b : A ⊗[R] Aᵐᵒᵖ) • of R A M m = of R A M (a • b • m) := by
  let _ : Module (A ⊗[R] Aᵐᵒᵖ) M := TensorProduct.Algebra.module
  exact TensorProduct.Algebra.smul_def a b m

/-- `(BimoduleEnveloping.of R A M).symm` converts pure tensor action `(a ⊗ₜ b) • x` to
`a • b • (of R A M).symm x`. -/
@[simp, grind =] theorem symm_smul_tmul (a : A) (b : Aᵐᵒᵖ) (x : BimoduleEnveloping R A M) :
    (of R A M).symm ((a ⊗ₜ[R] b : A ⊗[R] Aᵐᵒᵖ) • x) = a • b • (of R A M).symm x :=
  smul_tmul_of R A M a b ((of R A M).symm x)

/-- Compatibility of the combined `(A ⊗[R] Aᵐᵒᵖ)`-action on `BimoduleEnveloping R A M`
with `R`. -/
instance instIsScalarTowerEnveloping :
    IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) (BimoduleEnveloping R A M) where
  smul_assoc r z x := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      apply (of R A M).symm.injective
      rw [TensorProduct.smul_tmul', symm_smul_tmul, map_smul, symm_smul_tmul, smul_assoc]
    | add u v hu hv => rw [smul_add, add_smul, add_smul, smul_add, hu, hv]

/-- Canonical `R`-linear equivalence between bimodule derivations into `M` and bimodule derivations
into `EnvelopingBimodule R A (BimoduleEnveloping R A M)`. -/
noncomputable def derivationEquiv :
    BimoduleDerivation R A (EnvelopingBimodule R A (BimoduleEnveloping R A M)) ≃ₗ[R]
      BimoduleDerivation R A M where
  toFun D := D.compBimoduleMap
    ((of R A M).symm.toLinearMap.comp
      (EnvelopingBimodule.of R A (BimoduleEnveloping R A M)).symm.toLinearMap)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  invFun D := D.compBimoduleMap
    ((EnvelopingBimodule.of R A (BimoduleEnveloping R A M)).toLinearMap.comp (of R A M).toLinearMap)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  left_inv D := by ext a; simp
  right_inv D := by ext a; simp
  map_add' D E := by ext a; simp
  map_smul' r D := by ext a; simp

/-- Pointwise evaluation of `BimoduleEnveloping.derivationEquiv R A M`. -/
@[simp, grind =] theorem derivationEquiv_apply
    (D : BimoduleDerivation R A (EnvelopingBimodule R A (BimoduleEnveloping R A M))) (a : A) :
    derivationEquiv R A M D a =
      (of R A M).symm ((EnvelopingBimodule.of R A (BimoduleEnveloping R A M)).symm (D a)) := (rfl)

/-- Pointwise evaluation of `(BimoduleEnveloping.derivationEquiv R A M).symm`. -/
@[simp, grind =] theorem derivationEquiv_symm_apply (D : BimoduleDerivation R A M) (a : A) :
    (derivationEquiv R A M).symm D a =
      EnvelopingBimodule.of R A (BimoduleEnveloping R A M) (of R A M (D a)) := (rfl)

end BimoduleAction

end BimoduleEnveloping

/-! ### Enveloping multiplication, left section, and tensor transposition -/

section EnvelopingSemiring
variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The enveloping multiplication map
`(A ⊗[R] Aᵐᵒᵖ) →ₗ[A ⊗[R] Aᵐᵒᵖ] Bimodule (AlgHom.id R A)`
sending `z` to `z • Bimodule.of (AlgHom.id R A) 1`, i.e., `x ⊗ₜ op y ↦ x * y`. -/
noncomputable def envelopingMul :
    (A ⊗[R] Aᵐᵒᵖ) →ₗ[A ⊗[R] Aᵐᵒᵖ] Bimodule (AlgHom.id R A) where
  toFun z := z • Bimodule.of (AlgHom.id R A) 1
  map_add' x y := add_smul x y _
  map_smul' z x := mul_smul z x _

/-- Explicit scalar-action formula for `TauCeti.envelopingMul`. -/
theorem envelopingMul_def (z : A ⊗[R] Aᵐᵒᵖ) :
    envelopingMul R A z = z • Bimodule.of (AlgHom.id R A) 1 := (rfl)

/-- `TauCeti.envelopingMul R A` maps `1` to `Bimodule.of (AlgHom.id R A) 1`. -/
@[simp, grind =] theorem envelopingMul_one :
    envelopingMul R A 1 = Bimodule.of (AlgHom.id R A) 1 := one_smul _ _

/-- `TauCeti.envelopingMul R A` sends a pure tensor `x ⊗ₜ op y` to `x * y`. -/
@[simp, grind =] theorem envelopingMul_tmul (x y : A) :
    envelopingMul R A (x ⊗ₜ[R] op y) = Bimodule.of (AlgHom.id R A) (x * y) := by
  rw [envelopingMul_def, Bimodule.smul_of, AlgHom.id_apply, mul_one, unop_op]

/-- `TauCeti.envelopingMul R A` sends `x ⊗ₜ 1` to `Bimodule.of (AlgHom.id R A) x`. -/
@[simp, grind =] theorem envelopingMul_tmul_one (x : A) :
    envelopingMul R A (x ⊗ₜ[R] (1 : Aᵐᵒᵖ)) = Bimodule.of (AlgHom.id R A) x := by
  rw [← op_one, envelopingMul_tmul, mul_one]

/-- Unwrapped value of `TauCeti.envelopingMul R A (x ⊗ₜ op y)` in `A` is `x * y`. -/
@[grind =] theorem symm_envelopingMul_tmul (x y : A) :
    (Bimodule.of (AlgHom.id R A)).symm (envelopingMul R A (x ⊗ₜ[R] op y)) = x * y := by simp

variable {R A} in
/-- `envelopingMul R A` is the unique left `(A ⊗[R] Aᵐᵒᵖ)`-linear map sending `1` to `1`. -/
theorem eq_envelopingMul_of_map_one
    {f : (A ⊗[R] Aᵐᵒᵖ) →ₗ[A ⊗[R] Aᵐᵒᵖ] Bimodule (AlgHom.id R A)}
    (hf : f 1 = Bimodule.of (AlgHom.id R A) 1) : f = envelopingMul R A := by
  ext; rw [hf, envelopingMul_one]

/-- The canonical left `A`-linear section `a ↦ a ⊗ₜ[R] 1` of `envelopingMul R A`. -/
def envelopingSection : A →ₗ[A] (A ⊗[R] Aᵐᵒᵖ) where
  toFun a := a ⊗ₜ[R] (1 : Aᵐᵒᵖ)
  map_add' a b := TensorProduct.add_tmul a b 1
  map_smul' a b := by simp only [RingHom.id_apply, smul_eq_mul, TensorProduct.smul_tmul']

/-- Pointwise evaluation of `TauCeti.envelopingSection R A` yields `a ⊗ₜ 1`. -/
@[simp, grind =] theorem envelopingSection_apply (a : A) :
    envelopingSection R A a = a ⊗ₜ[R] (1 : Aᵐᵒᵖ) := (rfl)

/-- `envelopingSection R A` is a right inverse to `envelopingMul R A`. -/
@[grind =] theorem envelopingMul_envelopingSection (a : A) :
    envelopingMul R A (envelopingSection R A a) = Bimodule.of (AlgHom.id R A) a := by simp

/-- The enveloping multiplication map `envelopingMul R A` is surjective. -/
theorem envelopingMul_surjective : Function.Surjective (envelopingMul R A) := fun y ↦
  ⟨envelopingSection R A ((Bimodule.of (AlgHom.id R A)).symm y), by simp⟩

/-- Canonical `R`-linear transposition `(A ⊗[R] A) ≃ₗ[R] (A ⊗[R] Aᵐᵒᵖ)`
(`x ⊗ₜ y ↦ x ⊗ₜ op y`). -/
noncomputable def tensorEquivEnveloping : (A ⊗[R] A) ≃ₗ[R] (A ⊗[R] Aᵐᵒᵖ) :=
  TensorProduct.congr (LinearEquiv.refl R A) (opLinearEquiv R)

/-- Explicit `TensorProduct.congr` formula for `TauCeti.tensorEquivEnveloping`. -/
theorem tensorEquivEnveloping_def :
    tensorEquivEnveloping R A = TensorProduct.congr (LinearEquiv.refl R A) (opLinearEquiv R) :=
  (rfl)

/-- Forward action of `TauCeti.tensorEquivEnveloping R A` on pure tensors. -/
@[simp, grind =] theorem tensorEquivEnveloping_tmul (x y : A) :
    tensorEquivEnveloping R A (x ⊗ₜ[R] y) = x ⊗ₜ[R] op y := (rfl)

/-- Inverse action of `TauCeti.tensorEquivEnveloping R A` on pure tensors. -/
@[simp, grind =] theorem tensorEquivEnveloping_symm_tmul (x : A) (b : Aᵐᵒᵖ) :
    (tensorEquivEnveloping R A).symm (x ⊗ₜ[R] b) = x ⊗ₜ[R] b.unop := (rfl)

/-- Under `tensorEquivEnveloping R A`, enveloping multiplication corresponds to algebra
multiplication `LinearMap.mul' R A`. -/
@[simp, grind =] theorem symm_envelopingMul_tensorEquivEnveloping (z : A ⊗[R] A) :
    (Bimodule.of (AlgHom.id R A)).symm (envelopingMul R A (tensorEquivEnveloping R A z)) =
      LinearMap.mul' R A z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Under `tensorEquivEnveloping R A`, left multiplication by `u ⊗ₜ op v` in
`A ⊗[R] Aᵐᵒᵖ` corresponds to the outer bimodule action `(u * x) ⊗ₜ (y * v)` on
`A ⊗[R] A`. -/
@[grind =] theorem tensorEquivEnveloping_outer_tmul (u v x y : A) :
    (u ⊗ₜ[R] op v) * tensorEquivEnveloping R A (x ⊗ₜ[R] y) =
      tensorEquivEnveloping R A ((u * x) ⊗ₜ[R] (y * v)) := by
  simp [Algebra.TensorProduct.tmul_mul_tmul, op_mul]

/-- Left outer multiplication `(LinearMap.mulLeft R a).rTensor A` on `A ⊗[R] A` intertwines with
left multiplication by `a ⊗ₜ 1` under `tensorEquivEnveloping R A`. -/
theorem tensorEquivEnveloping_rTensor_mulLeft (a : A) (z : A ⊗[R] A) :
    tensorEquivEnveloping R A ((LinearMap.mulLeft R a).rTensor A z) =
      (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * tensorEquivEnveloping R A z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add u v hu hv => simp [mul_add, hu, hv]

/-- Right outer multiplication `(LinearMap.mulRight R b).lTensor A` on `A ⊗[R] A` intertwines with
left multiplication by `1 ⊗ₜ op b` under `tensorEquivEnveloping R A`. -/
theorem tensorEquivEnveloping_lTensor_mulRight (b : A) (z : A ⊗[R] A) :
    tensorEquivEnveloping R A ((LinearMap.mulRight R b).lTensor A z) =
      ((1 : A) ⊗ₜ[R] op b) * tensorEquivEnveloping R A z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, op_mul]
  | add u v hu hv => simp [mul_add, hu, hv]

end EnvelopingSemiring

/-! ### Relative universal one-forms, split fundamental sequence, and universal property -/

section RelativeOneForms
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- The bimodule of relative universal one-forms `Ω¹_{A/R}` of an associative unital `R`-algebra
`A`, modeled directly as the kernel left ideal `LinearMap.ker (envelopingMul R A)` inside the
enveloping algebra `A ⊗[R] Aᵐᵒᵖ`. -/
noncomputable def RelativeOneForms : Submodule (A ⊗[R] Aᵐᵒᵖ) (A ⊗[R] Aᵐᵒᵖ) :=
  LinearMap.ker (envelopingMul R A)

/-- Explicit kernel formula for `TauCeti.RelativeOneForms`. -/
theorem relativeOneForms_def : RelativeOneForms R A = LinearMap.ker (envelopingMul R A) := (rfl)

/-- An enveloping tensor lies in `RelativeOneForms R A` iff it is annihilated by
`envelopingMul R A`. -/
@[simp, grind =] theorem mem_relativeOneForms_iff {z : A ⊗[R] Aᵐᵒᵖ} :
    z ∈ RelativeOneForms R A ↔ envelopingMul R A z = 0 := Iff.rfl

/-- Under `tensorEquivEnveloping R A`, membership in `RelativeOneForms R A` is equivalent to lying
in `LinearMap.ker (LinearMap.mul' R A)`. -/
@[grind =] theorem tensorEquivEnveloping_mem_relativeOneForms_iff {z : A ⊗[R] A} :
    tensorEquivEnveloping R A z ∈ RelativeOneForms R A ↔ LinearMap.mul' R A z = 0 := by
  rw [mem_relativeOneForms_iff, ← (Bimodule.of (AlgHom.id R A)).symm.map_eq_zero_iff,
    symm_envelopingMul_tensorEquivEnveloping]

namespace RelativeOneForms

/-- Right `A`-module action on `RelativeOneForms R A` restricted from the enveloping-algebra action
via `b • ω = (1 ⊗ₜ b) • ω`. -/
noncomputable instance instModuleRight : Module Aᵐᵒᵖ (RelativeOneForms R A) :=
  Algebra.TensorProduct.moduleRight (k := R) (A := A) (B := Aᵐᵒᵖ) (RelativeOneForms R A)

/-- Scalar action projection matching `instModuleRight`. -/
noncomputable instance instSMulRight : SMul Aᵐᵒᵖ (RelativeOneForms R A) :=
  (instModuleRight R A).toSMul

/-- Compatibility of the restricted right `A`-action on `RelativeOneForms R A` with `R`. -/
noncomputable instance instIsScalarTowerRight :
    IsScalarTower R Aᵐᵒᵖ (RelativeOneForms R A) :=
  Algebra.TensorProduct.moduleRightIsScalarTower (k := R) (A := A) (B := Aᵐᵒᵖ)
    (RelativeOneForms R A)

private theorem left_smul_enveloping_eq (a : A) (z : A ⊗[R] Aᵐᵒᵖ) :
    a • z = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z := by
  have ha : (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) = a • (1 : A ⊗[R] Aᵐᵒᵖ) := by
    simp [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
  rw [ha, smul_mul_assoc, one_mul]

/-- Coercion of left `A`-scalar multiplication on `RelativeOneForms R A` to
`A ⊗[R] Aᵐᵒᵖ`. -/
@[grind =] theorem coe_smul_left (a : A) (ω : RelativeOneForms R A) :
    ((a • ω : RelativeOneForms R A) : A ⊗[R] Aᵐᵒᵖ) =
      (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * ω.val := by
  rw [Submodule.coe_smul_of_tower, left_smul_enveloping_eq]

/-- Coercion of right `Aᵐᵒᵖ`-scalar multiplication on `RelativeOneForms R A` to
`A ⊗[R] Aᵐᵒᵖ`. -/
@[simp, grind =] theorem coe_smul_right (b : Aᵐᵒᵖ) (ω : RelativeOneForms R A) :
    ((b • ω : RelativeOneForms R A) : A ⊗[R] Aᵐᵒᵖ) =
      ((1 : A) ⊗ₜ[R] b) * ω.val := (rfl)

/-- Commutativity of the left `A`-action and right `Aᵐᵒᵖ`-action on `RelativeOneForms R A`. -/
noncomputable instance instSMulCommClass : SMulCommClass A Aᵐᵒᵖ (RelativeOneForms R A) where
  smul_comm a b ω := Subtype.ext <| by
    rw [coe_smul_left, coe_smul_right, coe_smul_right, coe_smul_left, ← mul_assoc, ← mul_assoc]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The universal relative derivation `d_{A/R} : A → RelativeOneForms R A` sending `a` to
`1 ⊗ₜ op a - a ⊗ₜ 1`. -/
noncomputable def derivation : BimoduleDerivation R A (RelativeOneForms R A) where
  toLinearMap :=
    { toFun a := ⟨(1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ), by
        rw [mem_relativeOneForms_iff, map_sub, envelopingMul_tmul, envelopingMul_tmul_one,
          one_mul, sub_self]⟩
      map_add' a b := Subtype.ext <| by
        simp only [Submodule.coe_add, op_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel
      map_smul' r a := Subtype.ext <| by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, smul_sub, op_smul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
  map_one_eq_zero' := Subtype.ext <| by simp [op_one]
  leibniz' a b := Subtype.ext <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, coe_smul_left, coe_smul_right,
      mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, op_mul]
    abel

/-- Coercion of `RelativeOneForms.derivation R A a` to `A ⊗[R] Aᵐᵒᵖ`. -/
@[simp, grind =] theorem coe_derivation_apply (a : A) :
    ((derivation R A a : RelativeOneForms R A) : A ⊗[R] Aᵐᵒᵖ) =
      (1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ) := (rfl)

/-- Image of `RelativeOneForms.derivation R A a` under `(tensorEquivEnveloping R A).symm`. -/
@[grind =] theorem tensorEquivEnveloping_symm_coe_derivation (a : A) :
    (tensorEquivEnveloping R A).symm (derivation R A a : A ⊗[R] Aᵐᵒᵖ) =
      (1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A) := by simp [coe_derivation_apply]

/-- The left `A`-linear retraction `(A ⊗[R] Aᵐᵒᵖ) →ₗ[A] RelativeOneForms R A` splitting
the fundamental sequence `0 → Ω¹_{A/R} → A^e → A → 0` via `z ↦ z - σ(μ(z))`,
sending pure tensors `x ⊗ₜ op y` to `x • d_{A/R}(y)`. -/
noncomputable def retraction : (A ⊗[R] Aᵐᵒᵖ) →ₗ[A] RelativeOneForms R A :=
  LinearMap.codRestrict ((RelativeOneForms R A).restrictScalars A)
    (LinearMap.id - (envelopingSection R A).comp
      { toFun z := (Bimodule.of (AlgHom.id R A)).symm (envelopingMul R A z)
        map_add' u v := by simp
        map_smul' a z := by
          rw [RingHom.id_apply, smul_eq_mul, left_smul_enveloping_eq, ← smul_eq_mul,
            LinearMap.map_smul, Bimodule.symm_smul, AlgHom.id_apply, unop_one, mul_one] })
    (fun z ↦ by
      simp only [Submodule.restrictScalars_mem, mem_relativeOneForms_iff, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sub,
        envelopingSection_apply, envelopingMul_tmul_one, LinearEquiv.apply_symm_apply, sub_self])

/-- Explicit enveloping-algebra coercion formula for `RelativeOneForms.retraction R A z`. -/
theorem coe_retraction_apply (z : A ⊗[R] Aᵐᵒᵖ) :
    ((retraction R A z : RelativeOneForms R A) : A ⊗[R] Aᵐᵒᵖ) =
      z - ((Bimodule.of (AlgHom.id R A)).symm (envelopingMul R A z)) ⊗ₜ[R] (1 : Aᵐᵒᵖ) :=
  (rfl)

/-- `RelativeOneForms.retraction R A` sends `x ⊗ₜ op y` to `x • derivation R A y`. -/
@[simp, grind =] theorem retraction_tmul (x y : A) :
    retraction R A (x ⊗ₜ[R] op y) = x • derivation R A y := Subtype.ext <| by
  rw [coe_retraction_apply, symm_envelopingMul_tmul, coe_smul_left, coe_derivation_apply, mul_sub]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- `RelativeOneForms.retraction R A` annihilates `x ⊗ₜ 1`. -/
@[simp, grind =] theorem retraction_tmul_one (x : A) :
    retraction R A (x ⊗ₜ[R] (1 : Aᵐᵒᵖ)) = 0 := by
  rw [← op_one, retraction_tmul, BimoduleDerivation.map_one_eq_zero, smul_zero]

/-- `RelativeOneForms.retraction R A` is a left inverse to the inclusion into
`A ⊗[R] Aᵐᵒᵖ`. -/
@[simp, grind =] theorem retraction_coe (ω : RelativeOneForms R A) :
    retraction R A ω.val = ω := Subtype.ext <| by
  rw [coe_retraction_apply, (mem_relativeOneForms_iff R A).1 ω.property, map_zero,
    TensorProduct.zero_tmul, sub_zero]

/-- Injectivity of the submodule inclusion `RelativeOneForms R A → A ⊗[R] Aᵐᵒᵖ`. -/
theorem subtype_injective : Function.Injective (RelativeOneForms R A).subtype :=
  Submodule.subtype_injective _

/-- Exactness of
`0 → RelativeOneForms R A → A ⊗[R] Aᵐᵒᵖ → Bimodule (AlgHom.id R A) → 0`
at `A ⊗[R] Aᵐᵒᵖ`. -/
theorem exact_subtype_envelopingMul :
    Function.Exact (RelativeOneForms R A).subtype (envelopingMul R A) := fun z ↦ by
  simp [← mem_relativeOneForms_iff]

/-- `RelativeOneForms R A` is generated as a left `A`-module by `Set.range (derivation R A)`. -/
theorem span_left_range_derivation :
    Submodule.span A (Set.range (derivation R A)) = ⊤ := by
  rw [eq_top_iff]; rintro ω -
  rw [← retraction_coe R A ω]
  induction ω.val using TensorProduct.inductionOn with
  | tmul x b =>
    have hb : b = op b.unop := (op_unop b).symm
    rw [hb, retraction_tmul]
    exact Submodule.smul_mem _ x (Submodule.subset_span ⟨b.unop, rfl⟩)
  | add u v hu hv => rw [map_add]; exact add_mem hu hv

/-- `RelativeOneForms R A` is generated as a left `(A ⊗[R] Aᵐᵒᵖ)`-module by
`Set.range (derivation R A)`. -/
theorem span_enveloping_range_derivation :
    Submodule.span (A ⊗[R] Aᵐᵒᵖ) (Set.range (derivation R A)) = ⊤ := by
  rw [eq_top_iff]; rintro ω -
  have hmem : ω ∈ Submodule.span A (Set.range (derivation R A)) := by
    rw [span_left_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have ha : a • x = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • x := Subtype.ext (coe_smul_left R A a x)
    rw [ha]; exact Submodule.smul_mem _ _ hx

variable {R A} in
/-- Two `(A ⊗[R] Aᵐᵒᵖ)`-linear maps out of `RelativeOneForms R A` are equal as soon as they
agree on `derivation R A a` for every `a : A`. -/
@[ext] theorem hom_ext {M : Type*} [AddCommMonoid M] [Module (A ⊗[R] Aᵐᵒᵖ) M]
    {f g : RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] M}
    (h : ∀ a : A, f (derivation R A a) = g (derivation R A a)) : f = g := by
  apply LinearMap.ext; intro ω
  have hω : ω ∈ Submodule.span (A ⊗[R] Aᵐᵒᵖ) (Set.range (derivation R A)) := by
    rw [span_enveloping_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul z x _ hx => simp [hx]

section TensorLift
variable (M : Type w) [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M]

/-- Given a bimodule derivation `D : BimoduleDerivation R A M`, `tensorLift R A M D` is the
`R`-linear map `(A ⊗[R] Aᵐᵒᵖ) →ₗ[R] M` sending a pure tensor `x ⊗ₜ op y` to
`x • D y`. -/
noncomputable def tensorLift (D : BimoduleDerivation R A M) : (A ⊗[R] Aᵐᵒᵖ) →ₗ[R] M :=
  TensorProduct.lift ((Algebra.lsmul R R M).toLinearMap.compl₂
    (D.toLinearMap.comp (opLinearEquiv R).symm.toLinearMap))

/-- Evaluation of `RelativeOneForms.tensorLift R A M D` on a pure tensor `x ⊗ₜ b`. -/
@[simp, grind =] theorem tensorLift_tmul (D : BimoduleDerivation R A M) (x : A) (b : Aᵐᵒᵖ) :
    tensorLift R A M D (x ⊗ₜ[R] b) = x • D b.unop := (rfl)

variable {M}

private theorem tensorLift_left_mul (D : BimoduleDerivation R A M) (a : A)
    (z : A ⊗[R] Aᵐᵒᵖ) :
    tensorLift R A M D ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) = a • tensorLift R A M D z := by
  induction z using TensorProduct.inductionOn with
  | tmul x b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_smul]
  | add u v hu hv => simp [mul_add, smul_add, hu, hv]

private theorem tensorLift_right_mul [SMulCommClass A Aᵐᵒᵖ M]
    (D : BimoduleDerivation R A M) (b : Aᵐᵒᵖ) (z : A ⊗[R] Aᵐᵒᵖ) :
    tensorLift R A M D (((1 : A) ⊗ₜ[R] b) * z) =
      b • tensorLift R A M D z +
        ((Bimodule.of (AlgHom.id R A)).symm (envelopingMul R A z)) • D b.unop := by
  induction z using TensorProduct.inductionOn with
  | tmul x c =>
    have hc : c = op c.unop := (op_unop c).symm
    have hb : b = op b.unop := (op_unop b).symm
    rw [hc, hb]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul, tensorLift_tmul, unop_op,
      D.leibniz, smul_add, mul_smul, symm_envelopingMul_tmul]
    rw [smul_comm x (op b.unop), add_comm]
  | add u v hu hv =>
    rw [mul_add, map_add, hu, hv, map_add, map_add, map_add, smul_add, add_smul]; abel

end TensorLift

section EnvelopingLift
variable (M : Type w) [AddCommGroup M] [Module R M] [Module (A ⊗[R] Aᵐᵒᵖ) M]
  [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) M]

private noncomputable def liftEnveloping
    (D : BimoduleDerivation R A (EnvelopingBimodule R A M)) :
    RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] M :=
  let e := EnvelopingBimodule.of R A M
  Algebra.TensorProduct.linearMapOfFactors (RelativeOneForms R A)
    { toFun ω := e.symm (tensorLift R A (EnvelopingBimodule R A M) D ω.val)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
    (fun a ω ↦ by
      change e.symm (tensorLift R A _ D ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * ω.val)) =
        (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • e.symm (tensorLift R A _ D ω.val)
      rw [tensorLift_left_mul, EnvelopingBimodule.symm_smul_left])
    (fun b ω ↦ by
      change e.symm (tensorLift R A _ D (((1 : A) ⊗ₜ[R] b) * ω.val)) =
        ((1 : A) ⊗ₜ[R] b) • e.symm (tensorLift R A _ D ω.val)
      rw [tensorLift_right_mul, (mem_relativeOneForms_iff R A).1 ω.property, map_zero, zero_smul,
        add_zero, EnvelopingBimodule.symm_smul_right])

private theorem liftEnveloping_apply
    (D : BimoduleDerivation R A (EnvelopingBimodule R A M)) (ω : RelativeOneForms R A) :
    liftEnveloping R A M D ω =
      (EnvelopingBimodule.of R A M).symm (tensorLift R A (EnvelopingBimodule R A M) D ω.val) :=
  Algebra.TensorProduct.linearMapOfFactors_apply (RelativeOneForms R A) _ _ _ ω

/-- Universal property of `RelativeOneForms R A` for arbitrary `(A ⊗[R] Aᵐᵒᵖ)`-modules `M`:
precomposition with `derivation R A` defines an `R`-linear isomorphism between
`(A ⊗[R] Aᵐᵒᵖ)`-linear maps `RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] M` and
bimodule derivations `BimoduleDerivation R A (EnvelopingBimodule R A M)`. -/
noncomputable def liftEquiv :
    (RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] M) ≃ₗ[R]
      BimoduleDerivation R A (EnvelopingBimodule R A M) where
  toFun f := (derivation R A).compBimoduleMap
    { toFun ω := EnvelopingBimodule.of R A M (f ω)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
    (fun a ω ↦ by
      have h : a • ω = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • ω :=
        Subtype.ext (coe_smul_left R A a ω)
      change EnvelopingBimodule.of R A M (f (a • ω)) = a • EnvelopingBimodule.of R A M (f ω)
      rw [h, f.map_smul, EnvelopingBimodule.smul_left_of])
    (fun b ω ↦ by
      change EnvelopingBimodule.of R A M (f (((1 : A) ⊗ₜ[R] b) • ω)) =
        b • EnvelopingBimodule.of R A M (f ω)
      rw [f.map_smul, EnvelopingBimodule.smul_right_of])
  invFun := liftEnveloping R A M
  left_inv f := by
    ext a
    rw [liftEnveloping_apply, coe_derivation_apply, map_sub, tensorLift_tmul, tensorLift_tmul,
      unop_op, unop_one, one_smul]
    change (EnvelopingBimodule.of R A M).symm
        (EnvelopingBimodule.of R A M (f (derivation R A a)) -
          a • EnvelopingBimodule.of R A M (f (derivation R A 1))) = f (derivation R A a)
    rw [(derivation R A).map_one_eq_zero, map_zero, map_zero, smul_zero, sub_zero,
      LinearEquiv.symm_apply_apply]
  right_inv D := by
    ext a
    change EnvelopingBimodule.of R A M (liftEnveloping R A M D (derivation R A a)) = D a
    rw [liftEnveloping_apply, LinearEquiv.apply_symm_apply, coe_derivation_apply, map_sub,
      tensorLift_tmul, tensorLift_tmul, unop_op, unop_one, one_smul, D.map_one_eq_zero,
      smul_zero, sub_zero]
  map_add' f g := by ext a; simp [BimoduleDerivation.compBimoduleMap_apply]
  map_smul' r f := by ext a; simp [BimoduleDerivation.compBimoduleMap_apply]

/-- Pointwise evaluation of `RelativeOneForms.liftEquiv R A M`. -/
@[simp, grind =] theorem liftEquiv_apply
    (f : RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] M) (a : A) :
    liftEquiv R A M f a = EnvelopingBimodule.of R A M (f (derivation R A a)) := (rfl)

/-- Evaluating `(RelativeOneForms.liftEquiv R A M).symm D` on `derivation R A a` recovers `D a`. -/
@[simp, grind =] theorem liftEquiv_symm_derivation
    (D : BimoduleDerivation R A (EnvelopingBimodule R A M)) (a : A) :
    (liftEquiv R A M).symm D (derivation R A a) = (EnvelopingBimodule.of R A M).symm (D a) := by
  apply (EnvelopingBimodule.of R A M).injective
  rw [LinearEquiv.apply_symm_apply, ← liftEquiv_apply, LinearEquiv.apply_symm_apply]

variable {M} in
/-- Uniqueness of the `(A ⊗[R] Aᵐᵒᵖ)`-linear lift of a bimodule derivation into
`EnvelopingBimodule R A M`. -/
theorem liftEquiv_symm_unique (D : BimoduleDerivation R A (EnvelopingBimodule R A M))
    (f : RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] M)
    (hf : ∀ a : A, f (derivation R A a) = (EnvelopingBimodule.of R A M).symm (D a)) :
    f = (liftEquiv R A M).symm D := by ext a; rw [hf, liftEquiv_symm_derivation]

end EnvelopingLift

section BimoduleLift
variable (M : Type w) [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- Universal property of `RelativeOneForms R A` for arbitrary `R`-central `A`-bimodules `M`:
precomposition with `derivation R A` defines an `R`-linear isomorphism between
`(A ⊗[R] Aᵐᵒᵖ)`-linear maps
`RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] BimoduleEnveloping R A M` and
`BimoduleDerivation R A M`. -/
noncomputable def bimoduleLiftEquiv :
    (RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] BimoduleEnveloping R A M) ≃ₗ[R]
      BimoduleDerivation R A M :=
  (liftEquiv R A (BimoduleEnveloping R A M)).trans (BimoduleEnveloping.derivationEquiv R A M)

/-- Pointwise evaluation of `RelativeOneForms.bimoduleLiftEquiv R A M`. -/
@[simp, grind =] theorem bimoduleLiftEquiv_apply
    (f : RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] BimoduleEnveloping R A M) (a : A) :
    bimoduleLiftEquiv R A M f a =
      (BimoduleEnveloping.of R A M).symm (f (derivation R A a)) := (rfl)

/-- Evaluating `(RelativeOneForms.bimoduleLiftEquiv R A M).symm D` on `derivation R A a` recovers
`D a` wrapped in `BimoduleEnveloping.of R A M`. -/
@[simp, grind =] theorem bimoduleLiftEquiv_symm_derivation
    (D : BimoduleDerivation R A M) (a : A) :
    (bimoduleLiftEquiv R A M).symm D (derivation R A a) = BimoduleEnveloping.of R A M (D a) := by
  apply (BimoduleEnveloping.of R A M).symm.injective
  rw [LinearEquiv.symm_apply_apply, ← bimoduleLiftEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Explicit pure-tensor restriction formula for `(bimoduleLiftEquiv R A M).symm D`. -/
theorem symm_bimoduleLiftEquiv_symm_apply
    (D : BimoduleDerivation R A M) (ω : RelativeOneForms R A) :
    (BimoduleEnveloping.of R A M).symm ((bimoduleLiftEquiv R A M).symm D ω) =
      tensorLift R A M D ω.val := by
  have h : (bimoduleLiftEquiv R A M).symm D ω =
      liftEnveloping R A (BimoduleEnveloping R A M)
        ((BimoduleEnveloping.derivationEquiv R A M).symm D) ω := rfl
  rw [h, liftEnveloping_apply]
  induction ω.val using TensorProduct.inductionOn with
  | tmul x b => simp
  | add u v hu hv => simp [hu, hv]

variable {M} in
/-- Uniqueness of the `(A ⊗[R] Aᵐᵒᵖ)`-linear lift of a bimodule derivation into `M`. -/
theorem bimoduleLiftEquiv_symm_unique (D : BimoduleDerivation R A M)
    (f : RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] BimoduleEnveloping R A M)
    (hf : ∀ a : A, f (derivation R A a) = BimoduleEnveloping.of R A M (D a)) :
    f = (bimoduleLiftEquiv R A M).symm D := by ext a; rw [hf, bimoduleLiftEquiv_symm_derivation]

end BimoduleLift

end RelativeOneForms

end RelativeOneForms

/-! ### Free associative algebras: generator evaluation and free enveloping basis -/

namespace BimoduleDerivation

section FreeAlgebra
variable (R X M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Module (FreeAlgebra R X) M] [Module (FreeAlgebra R X)ᵐᵒᵖ M]
  [IsScalarTower R (FreeAlgebra R X) M] [IsScalarTower R (FreeAlgebra R X)ᵐᵒᵖ M]
  [SMulCommClass (FreeAlgebra R X) (FreeAlgebra R X)ᵐᵒᵖ M]

private def toTrivSqZeroExtAlgHom {A : Type*} [Semiring A] [Algebra R A]
    {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [Module Aᵐᵒᵖ N]
    [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]
    (D : BimoduleDerivation R A N) : A →ₐ[R] TrivSqZeroExt A N where
  toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
  map_one' := by simp
  map_mul' a b := by ext <;> simp [D.leibniz, add_comm]
  map_zero' := by simp
  map_add' a b := by ext <;> simp
  commutes' r := by
    ext; · simp [Algebra.algebraMap_eq_smul_one]
    · rw [Algebra.algebraMap_eq_smul_one (A := TrivSqZeroExt A N) r]; simp

/-- Evaluation on free generators `FreeAlgebra.ι R x` defines an `R`-linear isomorphism
`BimoduleDerivation R (FreeAlgebra R X) M ≃ₗ[R] (X → M)`. -/
noncomputable def freeAlgebraEquiv :
    BimoduleDerivation R (FreeAlgebra R X) M ≃ₗ[R] (X → M) where
  toFun D x := D (FreeAlgebra.ι R x)
  invFun m :=
    let Φ : FreeAlgebra R X →ₐ[R] TrivSqZeroExt (FreeAlgebra R X) M :=
      FreeAlgebra.lift R fun x ↦ TrivSqZeroExt.inl (FreeAlgebra.ι R x) + TrivSqZeroExt.inr (m x)
    have hfst : (TrivSqZeroExt.fstHom R (FreeAlgebra R X) M).comp Φ =
        AlgHom.id R (FreeAlgebra R X) := by apply FreeAlgebra.hom_ext; ext x; simp [Φ]
    have hfst_apply : ∀ a : FreeAlgebra R X, (Φ a).fst = a := fun a ↦ congr($hfst a)
    { toLinearMap :=
        ((TrivSqZeroExt.sndHom (FreeAlgebra R X) M).restrictScalars R).comp Φ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' a b := by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
          TrivSqZeroExt.sndHom_apply, map_mul, TrivSqZeroExt.snd_mul, hfst_apply] }
  left_inv D := by
    ext a
    let Φ : FreeAlgebra R X →ₐ[R] TrivSqZeroExt (FreeAlgebra R X) M :=
      FreeAlgebra.lift R fun x ↦
        TrivSqZeroExt.inl (FreeAlgebra.ι R x) + TrivSqZeroExt.inr (D (FreeAlgebra.ι R x))
    have hΦ : Φ = toTrivSqZeroExtAlgHom R D := FreeAlgebra.hom_ext <| funext fun x ↦ by
      simp [Φ, toTrivSqZeroExtAlgHom]
    simpa [Φ, toTrivSqZeroExtAlgHom] using congrArg TrivSqZeroExt.snd congr($hΦ a)
  right_inv m := by funext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `BimoduleDerivation.freeAlgebraEquiv R X M`. -/
@[simp, grind =] theorem freeAlgebraEquiv_apply
    (D : BimoduleDerivation R (FreeAlgebra R X) M) (x : X) :
    freeAlgebraEquiv R X M D x = D (FreeAlgebra.ι R x) := (rfl)

/-- Evaluating `(BimoduleDerivation.freeAlgebraEquiv R X M).symm m` on `FreeAlgebra.ι R x` yields
`m x`. -/
@[simp, grind =] theorem freeAlgebraEquiv_symm_ι (m : X → M) (x : X) :
    (freeAlgebraEquiv R X M).symm m (FreeAlgebra.ι R x) = m x :=
  congrFun ((freeAlgebraEquiv R X M).apply_symm_apply m) x

end FreeAlgebra

end BimoduleDerivation

namespace RelativeOneForms

section FreeAlgebra
variable (R X : Type*) [CommRing R]

section FreeHom
variable (M : Type*) [AddCommGroup M] [Module R M]
  [Module (FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ) M]
  [IsScalarTower R (FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ) M]

/-- For `F = FreeAlgebra R X` and any `(F ⊗[R] Fᵐᵒᵖ)`-module `M` compatible with `R`,
evaluating on `derivation R F (FreeAlgebra.ι R x)` gives an `R`-linear isomorphism
`(RelativeOneForms R F →ₗ[F ⊗[R] Fᵐᵒᵖ] M) ≃ₗ[R] (X → M)`. -/
noncomputable def freeAlgebraHomEquiv :
    (RelativeOneForms R (FreeAlgebra R X)
      →ₗ[FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ] M) ≃ₗ[R] (X → M) :=
  ((liftEquiv R (FreeAlgebra R X) M).trans
    (BimoduleDerivation.freeAlgebraEquiv R X (EnvelopingBimodule R (FreeAlgebra R X) M))).trans
    (LinearEquiv.piCongrRight fun _ ↦ (EnvelopingBimodule.of R (FreeAlgebra R X) M).symm)

/-- Pointwise evaluation of `RelativeOneForms.freeAlgebraHomEquiv R X M`. -/
@[simp, grind =] theorem freeAlgebraHomEquiv_apply
    (f : RelativeOneForms R (FreeAlgebra R X)
      →ₗ[FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ] M)
    (x : X) :
    freeAlgebraHomEquiv R X M f x =
      f (derivation R (FreeAlgebra R X) (FreeAlgebra.ι R x)) := (rfl)

/-- Evaluating `(RelativeOneForms.freeAlgebraHomEquiv R X M).symm m` on
`derivation R (FreeAlgebra R X) (FreeAlgebra.ι R x)` yields `m x`. -/
@[simp, grind =] theorem freeAlgebraHomEquiv_symm_derivation_ι (m : X → M) (x : X) :
    (freeAlgebraHomEquiv R X M).symm m (derivation R (FreeAlgebra R X) (FreeAlgebra.ι R x)) =
      m x :=
  congrFun ((freeAlgebraHomEquiv R X M).apply_symm_apply m) x

end FreeHom

/-- The family `x ↦ derivation R (FreeAlgebra R X) (FreeAlgebra.ι R x)` is a free
`(FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ)`-basis of
`RelativeOneForms R (FreeAlgebra R X)`. -/
noncomputable def freeAlgebraBasis :
    Module.Basis X (FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ)
      (RelativeOneForms R (FreeAlgebra R X)) :=
  let F := FreeAlgebra R X
  let Ψ : (X →₀ (F ⊗[R] Fᵐᵒᵖ)) →ₗ[F ⊗[R] Fᵐᵒᵖ] RelativeOneForms R F :=
    Finsupp.linearCombination (F ⊗[R] Fᵐᵒᵖ)
      (fun x : X ↦ derivation R F (FreeAlgebra.ι R x))
  let Ξ : RelativeOneForms R F →ₗ[F ⊗[R] Fᵐᵒᵖ] (X →₀ (F ⊗[R] Fᵐᵒᵖ)) :=
    (freeAlgebraHomEquiv R X (X →₀ (F ⊗[R] Fᵐᵒᵖ))).symm
      (fun x : X ↦ Finsupp.single x 1)
  Module.Basis.ofRepr <| LinearEquiv.ofLinearMap Ξ Ψ
    (by apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring; simp [Ψ, Ξ, F])
    (by
      apply (freeAlgebraHomEquiv R X (RelativeOneForms R F)).injective
      funext x; simp [Ψ, Ξ, F])

/-- The `x`-th basis element of `RelativeOneForms.freeAlgebraBasis R X` is
`derivation R (FreeAlgebra R X) (FreeAlgebra.ι R x)`. -/
@[simp, grind =] theorem freeAlgebraBasis_apply (x : X) :
    freeAlgebraBasis R X x = derivation R (FreeAlgebra R X) (FreeAlgebra.ι R x) := by
  simp [freeAlgebraBasis]

/-- `RelativeOneForms R (FreeAlgebra R X)` is a free left module over the enveloping algebra
`FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ`. -/
instance instModuleFreeFreeAlgebra :
    Module.Free (FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ)
      (RelativeOneForms R (FreeAlgebra R X)) :=
  Module.Free.of_basis (freeAlgebraBasis R X)

/-- `RelativeOneForms R (FreeAlgebra R X)` is a projective left module over the enveloping algebra
`FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ`. -/
instance instModuleProjectiveFreeAlgebra :
    Module.Projective (FreeAlgebra R X ⊗[R] (FreeAlgebra R X)ᵐᵒᵖ)
      (RelativeOneForms R (FreeAlgebra R X)) :=
  Module.Projective.of_basis (freeAlgebraBasis R X)

end FreeAlgebra

/-! ### Non-vacuity and boundary witnesses -/

/-- When `algebraMap R A` is surjective, `RelativeOneForms R A` is a subsingleton. -/
theorem subsingleton_of_surjective {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (hsurj : Function.Surjective (algebraMap R A)) :
    Subsingleton (RelativeOneForms R A) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun ω ↦ ?_
  have hω : ω ∈ Submodule.span A (Set.range (derivation R A)) :=
    span_left_range_derivation R A ▸ Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hsurj a
    exact (derivation R A).map_algebraMap r
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul a x _ hx => rw [hx, smul_zero]

/-- Relative universal one-forms of any commutative ring over itself vanish. -/
instance instSubsingletonSelf (R : Type*) [CommRing R] :
    Subsingleton (RelativeOneForms R R) := subsingleton_of_surjective Function.surjective_id

/-- Concrete boundary witness: `RelativeOneForms ℤ ℤ` is a subsingleton. -/
theorem subsingleton_int : Subsingleton (RelativeOneForms ℤ ℤ) := inferInstance

/-- Relative universal one-forms of a free associative algebra on a nonempty generator set over a
nontrivial commutative ring are nontrivial. -/
instance instNontrivialFreeAlgebra (R X : Type*) [CommRing R] [Nontrivial R] [Nonempty X] :
    Nontrivial (RelativeOneForms R (FreeAlgebra R X)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let F := FreeAlgebra R X
  have : Nontrivial F := RingHom.domain_nontrivial (FreeAlgebra.lift R (0 : X → R)).toRingHom
  let M := Bimodule (AlgHom.id R F)
  let φ := (freeAlgebraHomEquiv R X M).symm (fun _ ↦ Bimodule.of (AlgHom.id R F) 1)
  refine ⟨⟨derivation R F (FreeAlgebra.ι R x₀), 0, fun h ↦ ?_⟩⟩
  have hφ : φ (derivation R F (FreeAlgebra.ι R x₀)) = φ 0 := congrArg φ h
  rw [freeAlgebraHomEquiv_symm_derivation_ι, map_zero, ← map_zero (Bimodule.of (AlgHom.id R F)),
    LinearEquiv.injective (Bimodule.of (AlgHom.id R F)) |>.eq_iff] at hφ
  exact one_ne_zero hφ

/-- Concrete nontrivial witness: `RelativeOneForms ℤ (FreeAlgebra ℤ (Fin 2))` is nontrivial. -/
theorem nontrivial_int_freeAlgebra_fin_two :
    Nontrivial (RelativeOneForms ℤ (FreeAlgebra ℤ (Fin 2))) := inferInstance

end RelativeOneForms

end TauCeti
