module

public import PaperLib.RingTheory.Etale.Separable
public import PaperLib.RingTheory.NoncommutativeGeometry.RelativeOneForms
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.Algebra.Subalgebra.Center.DividedCommutator
public import TauCeti.RingTheory.HochschildCohomology.Coboundary

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Associative Separable Algebras, Enveloping Idempotents, and Permanence

Auslander--Goldman separability for associative algebras over commutative semirings and rings on
top of `TauCeti.envelopingMul` and `TauCeti.RelativeOneForms`: enveloping separability idempotents,
the five-way projective / relative-one-form / inner-derivation equivalence and degree-one
Hochschild cocycle triviality, Casimir center retraction and Maschke relative projectivity, the
commutative bridge, functorial permanence, matrix non-uniqueness, and non-separability witnesses.

## Main declarations

* `Algebra.mulOpLinear`, `Algebra.IsEnvelopingSeparabilityIdempotent`,
  `Algebra.IsAssociativeSeparable`, `Algebra.envelopingSeparabilityIdempotent`,
  `Algebra.envelopingMulSection`, `Algebra.tfae_isAssociativeSeparable`,
  `Algebra.IsAssociativeSeparable.exists_inner_bimoduleDerivation`,
  `Algebra.IsAssociativeSeparable.hochschildBimoduleCoboundary_one_eq_zero_iff`
* `Algebra.IsEnvelopingSeparabilityIdempotent.centerRetraction`, `Algebra.centerRetraction`,
  `Algebra.tensorSMul`, `Algebra.tensorSMulSection`,
  `Algebra.IsAssociativeSeparable.projective_of_projective_base`
* `Algebra.isAssociativeSeparable_iff_isSeparableAlgebra`, `Algebra.IsAssociativeSeparable.matrix`,
  `Matrix.envelopingSeparabilityIdempotent`, `Matrix.envelopingSeparabilityIdempotent_zero_ne_one`,
  `Algebra.isAssociativeSeparable_mulOpposite_iff`, `AlgEquiv.isAssociativeSeparable_iff`,
  `Algebra.IsAssociativeSeparable.trans`, `Algebra.not_isEnvelopingSeparabilityIdempotent_zero`,
  `Algebra.not_isAssociativeSeparable_polynomial`,
  `Algebra.not_isAssociativeSeparable_trivSqZeroExt`
-/

public section
open MulOpposite Matrix Polynomial
open scoped TensorProduct
universe u v w

namespace Algebra
/-! ### 1. Enveloping Multiplication, Enveloping Separability Idempotents, and Sections -/
section EnvelopingSemiring
variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
/-- The `R`-linear enveloping multiplication map `A ⊗[R] Aᵐᵒᵖ →ₗ[R] A` (`a ⊗ₜ b ↦ a * b.unop`). -/
noncomputable def mulOpLinear : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A :=
  _root_.TensorProduct.lift ((LinearMap.mul R A).compl₂ (opLinearEquiv R).symm.toLinearMap)

/-- Definitional unfolding of `Algebra.mulOpLinear R A` as a tensor product lift. -/
theorem mulOpLinear_def : mulOpLinear R A =
    _root_.TensorProduct.lift ((LinearMap.mul R A).compl₂ (opLinearEquiv R).symm.toLinearMap) :=
  (rfl)

/-- Evaluation of `Algebra.mulOpLinear R A` on a pure tensor `a ⊗ₜ b` gives `a * b.unop`. -/
@[simp, grind =] theorem mulOpLinear_tmul (a : A) (b : Aᵐᵒᵖ) :
    mulOpLinear R A (a ⊗ₜ[R] b) = a * b.unop := (rfl)

/-- `Algebra.mulOpLinear R A` maps `1` to `1`. -/
@[simp, grind =] theorem mulOpLinear_one : mulOpLinear R A 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, mulOpLinear_tmul, unop_one, mul_one]

/-- `mulOpLinear R A z` agrees with evaluating `AlgHom.mulLeftRight R A z` at `1`. -/
theorem mulOpLinear_eq_mulLeftRight_one (z : A ⊗[R] Aᵐᵒᵖ) :
    mulOpLinear R A z = AlgHom.mulLeftRight R A z 1 := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- `TauCeti.envelopingMul R A` transports `mulOpLinear R A` along `TauCeti.Bimodule.of`. -/
@[grind =] theorem symm_envelopingMul_eq_mulOpLinear (z : A ⊗[R] Aᵐᵒᵖ) :
    (TauCeti.Bimodule.of (AlgHom.id R A)).symm (TauCeti.envelopingMul R A z) =
      mulOpLinear R A z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [← op_unop b, TauCeti.symm_envelopingMul_tmul, mulOpLinear_tmul, unop_op]
  | add x y hx hy => simp [hx, hy]

/-- `TauCeti.envelopingMul R A z = TauCeti.Bimodule.of (AlgHom.id R A) (mulOpLinear R A z)`. -/
theorem envelopingMul_eq_of_mulOpLinear (z : A ⊗[R] Aᵐᵒᵖ) :
    TauCeti.envelopingMul R A z = TauCeti.Bimodule.of (AlgHom.id R A) (mulOpLinear R A z) :=
  (TauCeti.Bimodule.of (AlgHom.id R A)).symm.injective <| by
    rw [symm_envelopingMul_eq_mulOpLinear, LinearEquiv.symm_apply_apply]
section
variable {R A}
private theorem mulLeftRight_tmul_one_mul (a : A) (z : A ⊗[R] Aᵐᵒᵖ) (x : A) :
    AlgHom.mulLeftRight R A ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) x = a * AlgHom.mulLeftRight R A z x := by
  rw [map_mul, mul_apply_eq_comp, AlgHom.mulLeftRight_apply, unop_one, mul_one]

private theorem mulLeftRight_one_tmul_op_mul (a : A) (z : A ⊗[R] Aᵐᵒᵖ) (x : A) :
    AlgHom.mulLeftRight R A (((1 : A) ⊗ₜ[R] op a) * z) x = AlgHom.mulLeftRight R A z x * a := by
  rw [map_mul, mul_apply_eq_comp, AlgHom.mulLeftRight_apply, unop_op, one_mul]
end
/-- Left outer multiplication by `a ⊗ₜ 1` inside `mulOpLinear R A` pulls `a` out on the left. -/
theorem mulOpLinear_tmul_one_mul (a : A) (z : A ⊗[R] Aᵐᵒᵖ) :
    mulOpLinear R A ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) = a * mulOpLinear R A z := by
  simp only [mulOpLinear_eq_mulLeftRight_one, mulLeftRight_tmul_one_mul]

/-- Left outer multiplication by `1 ⊗ₜ op a` inside `mulOpLinear R A` pulls `a` out on the right. -/
theorem mulOpLinear_one_tmul_op_mul (a : A) (z : A ⊗[R] Aᵐᵒᵖ) :
    mulOpLinear R A (((1 : A) ⊗ₜ[R] op a) * z) = mulOpLinear R A z * a := by
  simp only [mulOpLinear_eq_mulLeftRight_one, mulLeftRight_one_tmul_op_mul]
variable {A}
/-- `e : A ⊗[R] Aᵐᵒᵖ` is an *enveloping separability idempotent* of `A` over `R` if
`mulOpLinear R A e = 1` and `(a ⊗ₜ 1) * e = (1 ⊗ₜ op a) * e` for every `a : A`. -/
def IsEnvelopingSeparabilityIdempotent (e : A ⊗[R] Aᵐᵒᵖ) : Prop :=
  mulOpLinear R A e = 1 ∧ ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e = ((1 : A) ⊗ₜ[R] op a) * e

/-- Characterization of `Algebra.IsEnvelopingSeparabilityIdempotent R e` by its defining
multiplication and intertwining equations. -/
@[simp, grind =] theorem isEnvelopingSeparabilityIdempotent_iff (e : A ⊗[R] Aᵐᵒᵖ) :
    IsEnvelopingSeparabilityIdempotent R e ↔
      mulOpLinear R A e = 1 ∧ ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e = ((1 : A) ⊗ₜ[R] op a) * e :=
  Iff.rfl

variable (A) in
/-- An associative `R`-algebra `A` is *separable* over `R` if `A ⊗[R] Aᵐᵒᵖ` admits an enveloping
separability idempotent. -/
class IsAssociativeSeparable : Prop where
  /-- Existence of an enveloping separability idempotent in `A ⊗[R] Aᵐᵒᵖ`. -/
  exists_isEnvelopingSeparabilityIdempotent :
    ∃ e : A ⊗[R] Aᵐᵒᵖ, IsEnvelopingSeparabilityIdempotent R e

variable (A) in
/-- An `R`-algebra `A` is associative separable iff `A ⊗[R] Aᵐᵒᵖ` contains an enveloping
separability idempotent. -/
theorem isAssociativeSeparable_iff :
    IsAssociativeSeparable R A ↔ ∃ e : A ⊗[R] Aᵐᵒᵖ, IsEnvelopingSeparabilityIdempotent R e :=
  ⟨fun h ↦ h.exists_isEnvelopingSeparabilityIdempotent, fun h ↦ ⟨h⟩⟩
variable {R}
/-- Left absorption: `z * e = (mulOpLinear R A z ⊗ₜ 1) * e` for every `z : A ⊗[R] Aᵐᵒᵖ`. -/
theorem IsEnvelopingSeparabilityIdempotent.mul_eq_mulOpLinear_tmul_one_mul {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) (z : A ⊗[R] Aᵐᵒᵖ) :
    z * e = (mulOpLinear R A z ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    calc (a ⊗ₜ[R] b) * e = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (((1 : A) ⊗ₜ[R] op b.unop) * e) := by
          rw [op_unop, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = (mulOpLinear R A (a ⊗ₜ[R] b) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e := by
          rw [← he.2 b.unop, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            mulOpLinear_tmul]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.add_tmul, add_mul]

/-- Right absorption: `z * e = (1 ⊗ₜ op (mulOpLinear R A z)) * e` for every `z : A ⊗[R] Aᵐᵒᵖ`. -/
theorem IsEnvelopingSeparabilityIdempotent.mul_eq_one_tmul_op_mulOpLinear_mul {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) (z : A ⊗[R] Aᵐᵒᵖ) :
    z * e = ((1 : A) ⊗ₜ[R] op (mulOpLinear R A z)) * e := by
  rw [he.mul_eq_mulOpLinear_tmul_one_mul, he.2]

/-- Every enveloping separability idempotent is an idempotent element of `A ⊗[R] Aᵐᵒᵖ`. -/
theorem IsEnvelopingSeparabilityIdempotent.isIdempotentElem {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) : IsIdempotentElem e := by
  simpa [IsIdempotentElem, he.1, ← Algebra.TensorProduct.one_def] using
    he.mul_eq_mulOpLinear_tmul_one_mul e

/-- Scalar-action intertwining of an enveloping separability idempotent along `AlgHom.id R A`. -/
theorem IsEnvelopingSeparabilityIdempotent.smul_intertwine {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) (b : A) :
    (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • e = ((1 : A) ⊗ₜ[R] op (AlgHom.id R A b)) • e := he.2 b

/-- `(A ⊗[R] Aᵐᵒᵖ)`-linear section `x ↦ (1 ⊗ₜ op x) * e` of `TauCeti.envelopingMul R A`. -/
noncomputable def IsEnvelopingSeparabilityIdempotent.envelopingMulSection {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) :
    TauCeti.Bimodule (AlgHom.id R A) →ₗ[A ⊗[R] Aᵐᵒᵖ] A ⊗[R] Aᵐᵒᵖ :=
  TauCeti.Bimodule.lift (AlgHom.id R A) e he.smul_intertwine

/-- Definitional characterization of `IsEnvelopingSeparabilityIdempotent.envelopingMulSection`. -/
theorem IsEnvelopingSeparabilityIdempotent.envelopingMulSection_def {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) :
    he.envelopingMulSection = TauCeti.Bimodule.lift (AlgHom.id R A) e he.smul_intertwine := (rfl)

/-- Evaluation of `he.envelopingMulSection` on `TauCeti.Bimodule.of (AlgHom.id R A) a`. -/
@[simp, grind =] theorem IsEnvelopingSeparabilityIdempotent.envelopingMulSection_of
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) (a : A) :
    he.envelopingMulSection (TauCeti.Bimodule.of (AlgHom.id R A) a) = ((1 : A) ⊗ₜ[R] op a) * e := by
  rw [envelopingMulSection_def, TauCeti.Bimodule.lift_of, smul_eq_mul]

/-- `he.envelopingMulSection` sends `1` in the diagonal bimodule to the idempotent `e`. -/
@[grind =] theorem IsEnvelopingSeparabilityIdempotent.envelopingMulSection_of_one
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) :
    he.envelopingMulSection (TauCeti.Bimodule.of (AlgHom.id R A) 1) = e := by
  rw [envelopingMulSection_def, TauCeti.Bimodule.lift_of_one]

/-- `he.envelopingMulSection` is a right inverse to `TauCeti.envelopingMul R A`. -/
@[simp] theorem IsEnvelopingSeparabilityIdempotent.envelopingMul_comp_envelopingMulSection
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) :
    (TauCeti.envelopingMul R A).comp he.envelopingMulSection = LinearMap.id :=
  TauCeti.Bimodule.eq_of_apply_one_eq <| by
    rw [LinearMap.comp_apply, he.envelopingMulSection_of_one, LinearMap.id_apply,
      envelopingMul_eq_of_mulOpLinear, he.1]

/-- Evaluating any `(A ⊗[R] Aᵐᵒᵖ)`-linear section of `TauCeti.envelopingMul R A` at `1` produces
an enveloping separability idempotent. -/
theorem isEnvelopingSeparabilityIdempotent_of_envelopingMul_section
    {σ : TauCeti.Bimodule (AlgHom.id R A) →ₗ[A ⊗[R] Aᵐᵒᵖ] A ⊗[R] Aᵐᵒᵖ}
    (hσ : (TauCeti.envelopingMul R A).comp σ = LinearMap.id) :
    IsEnvelopingSeparabilityIdempotent R (σ (TauCeti.Bimodule.of (AlgHom.id R A) 1)) := by
  refine ⟨(TauCeti.Bimodule.of (AlgHom.id R A)).injective ?_, fun a ↦ ?_⟩
  · simpa [envelopingMul_eq_of_mulOpLinear] using
      DFunLike.congr_fun hσ (TauCeti.Bimodule.of (AlgHom.id R A) 1)
  · rw [← smul_eq_mul, ← smul_eq_mul, ← σ.map_smul, ← σ.map_smul, TauCeti.Bimodule.smul_of,
      TauCeti.Bimodule.smul_of]; simp
variable (R A) [IsAssociativeSeparable R A]
/-- Chosen enveloping separability idempotent of an associative separable `R`-algebra `A`. -/
noncomputable def envelopingSeparabilityIdempotent : A ⊗[R] Aᵐᵒᵖ :=
  (IsAssociativeSeparable.exists_isEnvelopingSeparabilityIdempotent (R := R) (A := A)).choose

/-- `envelopingSeparabilityIdempotent R A` satisfies `IsEnvelopingSeparabilityIdempotent`. -/
theorem isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent :
    IsEnvelopingSeparabilityIdempotent R (envelopingSeparabilityIdempotent R A) :=
  (IsAssociativeSeparable.exists_isEnvelopingSeparabilityIdempotent (R := R) (A := A)).choose_spec

/-- Applying `mulOpLinear R A` to `envelopingSeparabilityIdempotent R A` yields `1`. -/
@[simp, grind =] theorem mulOpLinear_envelopingSeparabilityIdempotent :
    mulOpLinear R A (envelopingSeparabilityIdempotent R A) = 1 :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A).1

/-- Applying `TauCeti.envelopingMul R A` to `envelopingSeparabilityIdempotent R A` yields the
diagonal image of `1`. -/
@[simp, grind =] theorem envelopingMul_envelopingSeparabilityIdempotent :
    TauCeti.envelopingMul R A (envelopingSeparabilityIdempotent R A) =
      TauCeti.Bimodule.of (AlgHom.id R A) 1 := by
  rw [envelopingMul_eq_of_mulOpLinear, mulOpLinear_envelopingSeparabilityIdempotent]

/-- Bimodule intertwining of `Algebra.envelopingSeparabilityIdempotent R A`. -/
theorem tmul_one_mul_envelopingSeparabilityIdempotent (a : A) :
    (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * envelopingSeparabilityIdempotent R A =
      ((1 : A) ⊗ₜ[R] op a) * envelopingSeparabilityIdempotent R A :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A).2 a

/-- `Algebra.envelopingSeparabilityIdempotent R A` is idempotent in `A ⊗[R] Aᵐᵒᵖ`. -/
theorem isIdempotentElem_envelopingSeparabilityIdempotent :
    IsIdempotentElem (envelopingSeparabilityIdempotent R A) :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A).isIdempotentElem

/-- Chosen `(A ⊗[R] Aᵐᵒᵖ)`-linear section of `TauCeti.envelopingMul R A`. -/
noncomputable def envelopingMulSection :
    TauCeti.Bimodule (AlgHom.id R A) →ₗ[A ⊗[R] Aᵐᵒᵖ] A ⊗[R] Aᵐᵒᵖ :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A).envelopingMulSection

/-- Definitional unfolding of `Algebra.envelopingMulSection R A`. -/
theorem envelopingMulSection_def : envelopingMulSection R A =
    (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent
      R A).envelopingMulSection := (rfl)

/-- Evaluation of `Algebra.envelopingMulSection R A` on `TauCeti.Bimodule.of (AlgHom.id R A) a`. -/
@[simp, grind =] theorem envelopingMulSection_of (a : A) :
    envelopingMulSection R A (TauCeti.Bimodule.of (AlgHom.id R A) a) =
      ((1 : A) ⊗ₜ[R] op a) * envelopingSeparabilityIdempotent R A :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A).envelopingMulSection_of
    a

/-- `Algebra.envelopingMulSection R A` maps `1` in the diagonal bimodule to
`envelopingSeparabilityIdempotent R A`. -/
@[grind =] theorem envelopingMulSection_of_one :
    envelopingMulSection R A (TauCeti.Bimodule.of (AlgHom.id R A) 1) =
      envelopingSeparabilityIdempotent R A :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent
    R A).envelopingMulSection_of_one

/-- `Algebra.envelopingMulSection R A` is a right inverse to `TauCeti.envelopingMul R A`. -/
@[simp] theorem envelopingMul_comp_envelopingMulSection :
    (TauCeti.envelopingMul R A).comp (envelopingMulSection R A) = LinearMap.id :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent
    R A).envelopingMul_comp_envelopingMulSection

/-- `TauCeti.Bimodule (AlgHom.id R A)` is projective over `A ⊗[R] Aᵐᵒᵖ` when `A` is separable. -/
instance instProjectiveBimodule :
    Module.Projective (A ⊗[R] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R A)) :=
  Module.Projective.of_split (envelopingMulSection R A) (TauCeti.envelopingMul R A)
    (envelopingMul_comp_envelopingMulSection R A)
end EnvelopingSemiring
/-! ### 2. Relative One-Forms, Bimodule Derivations, Hochschild H¹, and Five-Way TFAE -/
section EnvelopingRing
variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
/-- Over a commutative ring, `1 - e` lies in `TauCeti.RelativeOneForms R A` whenever `e` is an
enveloping separability idempotent. -/
theorem IsEnvelopingSeparabilityIdempotent.one_sub_mem_relativeOneForms {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) : 1 - e ∈ TauCeti.RelativeOneForms R A := by
  rw [TauCeti.mem_relativeOneForms_iff, map_sub, TauCeti.envelopingMul_one,
    envelopingMul_eq_of_mulOpLinear, he.1, sub_self]

/-- Left `(A ⊗[R] Aᵐᵒᵖ)`-linear retraction `z ↦ z * (1 - e)` onto `RelativeOneForms R A`. -/
noncomputable def IsEnvelopingSeparabilityIdempotent.relativeOneFormsRetraction {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) :
    (A ⊗[R] Aᵐᵒᵖ) →ₗ[A ⊗[R] Aᵐᵒᵖ] TauCeti.RelativeOneForms R A where
  toFun z :=
    ⟨z * (1 - e), (TauCeti.RelativeOneForms R A).smul_mem z he.one_sub_mem_relativeOneForms⟩
  map_add' x y := Subtype.ext (add_mul x y (1 - e))
  map_smul' z x := Subtype.ext (mul_assoc z x (1 - e))

/-- Underlying enveloping-algebra value of `he.relativeOneFormsRetraction z` is `z * (1 - e)`. -/
@[simp, grind =] theorem IsEnvelopingSeparabilityIdempotent.coe_relativeOneFormsRetraction_apply
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) (z : A ⊗[R] Aᵐᵒᵖ) :
    (he.relativeOneFormsRetraction z : A ⊗[R] Aᵐᵒᵖ) = z * (1 - e) := (rfl)

/-- `he.relativeOneFormsRetraction` is a left inverse to the inclusion of
`TauCeti.RelativeOneForms R A`. -/
@[simp] theorem IsEnvelopingSeparabilityIdempotent.relativeOneFormsRetraction_comp_subtype
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) :
    he.relativeOneFormsRetraction.comp (TauCeti.RelativeOneForms R A).subtype = LinearMap.id := by
  apply LinearMap.ext; intro ω; apply Subtype.ext
  have hω : mulOpLinear R A ω.val = 0 := by
    rw [← symm_envelopingMul_eq_mulOpLinear, (TauCeti.mem_relativeOneForms_iff R A).mp ω.property,
      map_zero]
  rw [LinearMap.comp_apply, Submodule.coe_subtype, he.coe_relativeOneFormsRetraction_apply,
    mul_sub, mul_one, he.mul_eq_mulOpLinear_tmul_one_mul ω.val, hω, TensorProduct.zero_tmul,
    zero_mul, sub_zero, LinearMap.id_apply]

/-- Universal inner generator `e - 1 ∈ Ω¹_{A/R}` associated to an enveloping separability
idempotent `e`. -/
noncomputable def IsEnvelopingSeparabilityIdempotent.universalInnerForm {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) : TauCeti.RelativeOneForms R A :=
  ⟨e - 1, neg_sub (1 : A ⊗[R] Aᵐᵒᵖ) e ▸ neg_mem he.one_sub_mem_relativeOneForms⟩

/-- The underlying enveloping-algebra element of `he.universalInnerForm` is `e - 1`. -/
@[simp, grind =] theorem IsEnvelopingSeparabilityIdempotent.coe_universalInnerForm {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) :
    (he.universalInnerForm : A ⊗[R] Aᵐᵒᵖ) = e - 1 := (rfl)

/-- The inner derivation of `e - 1 ∈ Ω¹_{A/R}` equals the universal derivation `d_{A/R}`. -/
theorem IsEnvelopingSeparabilityIdempotent.smul_sub_op_smul_universalInnerForm {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) (a : A) :
    a • he.universalInnerForm - op a • he.universalInnerForm =
      TauCeti.RelativeOneForms.derivation R A a :=
  Subtype.ext <| by
    rw [Submodule.coe_sub, TauCeti.RelativeOneForms.coe_smul_left,
      TauCeti.RelativeOneForms.coe_smul_right, he.coe_universalInnerForm,
      TauCeti.RelativeOneForms.coe_derivation_apply, mul_sub, mul_sub, mul_one, mul_one, he.2 a]
    abel

/-- **Universe-polymorphic innerness of bimodule derivations**: over an associative separable
`R`-algebra `A`, every `D : BimoduleDerivation R A M` into an `R`-central `A`-bimodule `M : Type w`
is inner (`D a = a • m - op a • m`). -/
theorem IsAssociativeSeparable.exists_inner_bimoduleDerivation [IsAssociativeSeparable R A]
    {M : Type w} [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (D : TauCeti.BimoduleDerivation R A M) : ∃ m : M, ∀ a : A, D a = a • m - op a • m := by
  have he := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A
  let f := (TauCeti.RelativeOneForms.bimoduleLiftEquiv R A M).symm D
  refine ⟨(TauCeti.BimoduleEnveloping.of R A M).symm (f he.universalInnerForm), fun a ↦ ?_⟩
  have hf := congrArg (fun ω ↦ (TauCeti.BimoduleEnveloping.of R A M).symm (f ω))
    (he.smul_sub_op_smul_universalInnerForm a).symm
  have hleft : f (a • he.universalInnerForm) =
      (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • f he.universalInnerForm := by
    rw [show a • he.universalInnerForm = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • he.universalInnerForm from
      Subtype.ext (TauCeti.RelativeOneForms.coe_smul_left R A a he.universalInnerForm), f.map_smul]
  have hright : f (op a • he.universalInnerForm) =
      ((1 : A) ⊗ₜ[R] op a) • f he.universalInnerForm :=
    f.map_smul ((1 : A) ⊗ₜ[R] op a) he.universalInnerForm
  rw [TauCeti.RelativeOneForms.bimoduleLiftEquiv_symm_derivation, LinearEquiv.symm_apply_apply,
    map_sub f, map_sub (TauCeti.BimoduleEnveloping.of R A M).symm, hleft, hright,
    TauCeti.BimoduleEnveloping.symm_smul_tmul, TauCeti.BimoduleEnveloping.symm_smul_tmul,
    one_smul, one_smul] at hf
  exact hf

/-- **Degree-one Hochschild cohomology vanishing**: on an associative separable `R`-algebra `A`,
`f : A →ₗ[R] M` into an `R`-central `A`-bimodule `M` is a Hochschild `1`-cocycle iff it is inner. -/
theorem IsAssociativeSeparable.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff
    [IsAssociativeSeparable R A] {M : Type w} [AddCommGroup M] [Module R M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (f : A →ₗ[R] M) :
    TauCeti.hochschildBimoduleCoboundary R A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 f) = 0 ↔
      ∃ m : M, ∀ a : A, f a = a • m - op a • m := by
  refine ⟨fun hf ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hleib := (TauCeti.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff f).mp hf
    have h11 := hleib 1 1; rw [mul_one, one_smul, op_one, one_smul] at h11
    exact IsAssociativeSeparable.exists_inner_bimoduleDerivation
      { toLinearMap := f, map_one_eq_zero' := left_eq_add.mp h11, leibniz' := hleib }
  · rw [TauCeti.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]; intro x y
    rw [hm (x * y), hm x, hm y, smul_sub, smul_sub, mul_smul, op_mul, mul_smul,
      smul_comm x (op y) m]; abel

/-- Cochain-level degree-one Hochschild exactness: `δ¹ φ = 0` iff `φ = δ⁰(m)`. -/
theorem IsAssociativeSeparable.hochschildBimoduleCoboundary_one_eq_zero_iff
    [IsAssociativeSeparable R A] {M : Type w} [AddCommGroup M] [Module R M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) :
    TauCeti.hochschildBimoduleCoboundary R A M 1 φ = 0 ↔
      ∃ m : M, TauCeti.hochschildBimoduleCoboundary R A M 0
        (MultilinearMap.constOfIsEmpty (RingHom.id R) _ m) = φ := by
  let e := MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)
  obtain ⟨f, rfl⟩ := e.surjective φ
  rw [IsAssociativeSeparable.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]
  refine exists_congr fun m ↦ ⟨fun hm ↦ ?_, fun hm a ↦ ?_⟩
  · ext v; have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Fin.eq_zero i)
    rw [TauCeti.hochschildBimoduleCoboundary_constOfIsEmpty, ← hm (v 0), hv]; simp [e]
  · have hv := DFunLike.congr_fun hm (fun _ ↦ a)
    rw [TauCeti.hochschildBimoduleCoboundary_constOfIsEmpty] at hv; simpa [e] using hv.symm

variable (R A) in
/-- **Five-way characterization of associative separable algebras**: separability of `A` over `R`,
`(A ⊗[R] Aᵐᵒᵖ)`-linear splitting of `TauCeti.envelopingMul R A`, `(A ⊗[R] Aᵐᵒᵖ)`-projectivity of
`TauCeti.Bimodule (AlgHom.id R A)`, `(A ⊗[R] Aᵐᵒᵖ)`-linear retraction onto
`TauCeti.RelativeOneForms R A`, and universal innerness of `TauCeti.BimoduleDerivation R A M` for
`R`-central `A`-bimodules `M : Type (max u v)` are equivalent. -/
theorem tfae_isAssociativeSeparable :
    List.TFAE
      [IsAssociativeSeparable R A,
        ∃ σ : TauCeti.Bimodule (AlgHom.id R A) →ₗ[A ⊗[R] Aᵐᵒᵖ] A ⊗[R] Aᵐᵒᵖ,
          (TauCeti.envelopingMul R A).comp σ = LinearMap.id,
        Module.Projective (A ⊗[R] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R A)),
        ∃ ρ : (A ⊗[R] Aᵐᵒᵖ) →ₗ[A ⊗[R] Aᵐᵒᵖ] TauCeti.RelativeOneForms R A,
          ρ.comp (TauCeti.RelativeOneForms R A).subtype = LinearMap.id,
        ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
          [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
          (D : TauCeti.BimoduleDerivation R A M), ∃ m : M, ∀ a : A, D a = a • m - op a • m] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨envelopingMulSection R A, envelopingMul_comp_envelopingMulSection R A⟩
  tfae_have 2 → 3 := fun ⟨σ, hσ⟩ ↦ Module.Projective.of_split σ (TauCeti.envelopingMul R A) hσ
  tfae_have 3 → 2 := fun _ ↦
    Module.projective_lifting_property (TauCeti.envelopingMul R A) LinearMap.id
      (TauCeti.envelopingMul_surjective R A)
  tfae_have 2 → 1 := fun ⟨σ, hσ⟩ ↦ ⟨⟨σ (TauCeti.Bimodule.of (AlgHom.id R A) 1),
    isEnvelopingSeparabilityIdempotent_of_envelopingMul_section hσ⟩⟩
  tfae_have 1 → 4 := fun _ ↦
    let he := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A
    ⟨he.relativeOneFormsRetraction, he.relativeOneFormsRetraction_comp_subtype⟩
  tfae_have 4 → 1 := fun ⟨ρ, hρ⟩ ↦ ⟨⟨1 - (ρ 1).val, by
    rw [map_sub, mulOpLinear_one, ← symm_envelopingMul_eq_mulOpLinear,
      (TauCeti.mem_relativeOneForms_iff R A).mp (ρ 1).property, map_zero, sub_zero], fun a ↦ by
    let d := TauCeti.RelativeOneForms.derivation R A a
    have hlin : ρ d.val = d.val • ρ 1 := by simpa using ρ.map_smul d.val 1
    have hval : (1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ) =
        ((1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (ρ 1).val := by
      simpa [d, TauCeti.RelativeOneForms.coe_derivation_apply] using
        congrArg Subtype.val ((DFunLike.congr_fun hρ d).symm.trans hlin)
    refine sub_eq_zero.mp ?_
    rw [← sub_mul, mul_sub, mul_one, ← neg_sub ((1 : A) ⊗ₜ[R] op a) (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)),
      neg_mul ((1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ)), ← hval, neg_sub_neg, sub_self]⟩⟩
  tfae_have 1 → 5 := fun _ M _ _ _ _ _ _ _ D ↦
    IsAssociativeSeparable.exists_inner_bimoduleDerivation D
  tfae_have 5 → 1 := fun h5 ↦ by
    let Ω := TauCeti.RelativeOneForms R A
    have : SMulCommClass A Aᵐᵒᵖ (ULift.{u} Ω) := ⟨fun a b x ↦ ULift.ext (smul_comm a b x.down)⟩
    let upL : Ω →ₗ[R] ULift.{u} Ω := ULift.moduleEquiv.symm.toLinearMap
    obtain ⟨m, hm⟩ := h5 (ULift.{u} Ω)
      ((TauCeti.RelativeOneForms.derivation R A).compBimoduleMap upL (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl))
    let ω : Ω := m.down
    refine ⟨⟨1 + ω.val, by
      rw [map_add, mulOpLinear_one, ← symm_envelopingMul_eq_mulOpLinear,
        (TauCeti.mem_relativeOneForms_iff R A).mp ω.property, map_zero, add_zero], fun a ↦ ?_⟩⟩
    have ha : ((TauCeti.RelativeOneForms.derivation R A a : Ω) : A ⊗[R] Aᵐᵒᵖ) =
        ((a • ω - op a • ω : Ω) : A ⊗[R] Aᵐᵒᵖ) :=
      congrArg (fun x : ULift.{u} Ω ↦ x.down.val) <|
        (TauCeti.BimoduleDerivation.compBimoduleMap_apply upL (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (TauCeti.RelativeOneForms.derivation R A) a).symm.trans (hm a)
    rw [TauCeti.RelativeOneForms.coe_derivation_apply, Submodule.coe_sub,
      TauCeti.RelativeOneForms.coe_smul_left, TauCeti.RelativeOneForms.coe_smul_right] at ha
    rw [mul_add, mul_add, mul_one, mul_one]; refine sub_eq_zero.mp ?_
    calc (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) + (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * ω.val -
          (((1 : A) ⊗ₜ[R] op a) + ((1 : A) ⊗ₜ[R] op a) * ω.val)
        = ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * ω.val - ((1 : A) ⊗ₜ[R] op a) * ω.val) -
            ((1 : A) ⊗ₜ[R] op a - a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) := by abel
      _ = 0 := by rw [← ha, sub_self]
  tfae_finish
end EnvelopingRing
/-! ### 3. Casimir Center Projection, Center Retraction, and Maschke Relative Projectivity -/
section CenterAndMaschke
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
/-- **Casimir center projection**: for any enveloping separability idempotent `e`, the operator
`AlgHom.mulLeftRight R A e` maps every element `x : A` into `Subalgebra.center R A`. -/
theorem IsEnvelopingSeparabilityIdempotent.mulLeftRight_mem_center {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) (x : A) :
    AlgHom.mulLeftRight R A e x ∈ Subalgebra.center R A :=
  Subalgebra.mem_center_iff.mpr fun a ↦ by
    rw [← mulLeftRight_tmul_one_mul, he.2 a, mulLeftRight_one_tmul_op_mul]

/-- `AlgHom.mulLeftRight R A w` commutes with left multiplication by central elements of `A`. -/
theorem mulLeftRight_center_mul (w : A ⊗[R] Aᵐᵒᵖ) {z : A} (hz : z ∈ Subalgebra.center R A)
    (x : A) : AlgHom.mulLeftRight R A w (z * x) = z * AlgHom.mulLeftRight R A w x := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [AlgHom.mulLeftRight_apply]
    rw [← mul_assoc u z x, Subalgebra.mem_center_iff.mp hz u, mul_assoc z u x, mul_assoc z (u * x)]
  | add w₁ w₂ hw₁ hw₂ => simp [mul_add, hw₁, hw₂]

/-- Every central element `z ∈ Subalgebra.center R A` is fixed by `AlgHom.mulLeftRight R A e`. -/
theorem IsEnvelopingSeparabilityIdempotent.mulLeftRight_eq_self_of_mem_center {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) {z : A} (hz : z ∈ Subalgebra.center R A) :
    AlgHom.mulLeftRight R A e z = z := by
  simpa [← mulOpLinear_eq_mulLeftRight_one, he.1] using mulLeftRight_center_mul e hz 1

/-- **Center direct-summand retraction**: an enveloping separability idempotent `e` induces an
explicit `Subalgebra.center R A`-linear retraction onto `Subalgebra.center R A` of
`Algebra.linearMap (Subalgebra.center R A) A`, exhibiting `Z(A)` as a `Z(A)`-linear direct summand
of `A`. -/
noncomputable def IsEnvelopingSeparabilityIdempotent.centerRetraction {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) :
    A →ₗ[Subalgebra.center R A] Subalgebra.center R A where
  toFun x := ⟨AlgHom.mulLeftRight R A e x, he.mulLeftRight_mem_center x⟩
  map_add' x y := Subtype.ext (map_add (AlgHom.mulLeftRight R A e) x y)
  map_smul' z x := Subtype.ext (mulLeftRight_center_mul e z.property x)

/-- Underlying element of `he.centerRetraction x` in `A` is `AlgHom.mulLeftRight R A e x`. -/
@[simp, grind =] theorem IsEnvelopingSeparabilityIdempotent.coe_centerRetraction_apply
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) (x : A) :
    (he.centerRetraction x : A) = AlgHom.mulLeftRight R A e x := (rfl)

/-- `he.centerRetraction` fixes every central element of `A`. -/
@[simp, grind =] theorem IsEnvelopingSeparabilityIdempotent.centerRetraction_coe
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) (z : Subalgebra.center R A) :
    he.centerRetraction (z : A) = z :=
  Subtype.ext (he.mulLeftRight_eq_self_of_mem_center z.property)

/-- `he.centerRetraction` splits `Algebra.linearMap (Subalgebra.center R A) A`. -/
@[simp] theorem IsEnvelopingSeparabilityIdempotent.centerRetraction_comp_linearMap
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) :
    he.centerRetraction.comp (Algebra.linearMap (Subalgebra.center R A) A) = LinearMap.id :=
  LinearMap.ext he.centerRetraction_coe

/-- Restricted to `R`-scalars, `he.centerRetraction` splits the center inclusion
`(Subalgebra.center R A).val.toLinearMap`. -/
@[simp] theorem IsEnvelopingSeparabilityIdempotent.centerRetraction_comp_val {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) :
    (he.centerRetraction.restrictScalars R).comp (Subalgebra.center R A).val.toLinearMap =
      LinearMap.id :=
  LinearMap.ext he.centerRetraction_coe

variable (R A) in
/-- Chosen `Subalgebra.center R A`-linear retraction onto `Subalgebra.center R A` on an associative
separable `R`-algebra `A`. -/
noncomputable def centerRetraction [IsAssociativeSeparable R A] :
    A →ₗ[Subalgebra.center R A] Subalgebra.center R A :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A).centerRetraction

/-- Underlying element of `Algebra.centerRetraction R A x` in `A` is
`AlgHom.mulLeftRight R A (envelopingSeparabilityIdempotent R A) x`. -/
@[simp, grind =] theorem coe_centerRetraction_apply [IsAssociativeSeparable R A] (x : A) :
    (centerRetraction R A x : A) =
      AlgHom.mulLeftRight R A (envelopingSeparabilityIdempotent R A) x := (rfl)

/-- `Algebra.centerRetraction R A` splits `Algebra.linearMap (Subalgebra.center R A) A`. -/
@[simp] theorem centerRetraction_comp_linearMap [IsAssociativeSeparable R A] :
    (centerRetraction R A).comp (Algebra.linearMap (Subalgebra.center R A) A) = LinearMap.id :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent
    R A).centerRetraction_comp_linearMap

/-- Restricted to `R`-scalars, `Algebra.centerRetraction R A` splits the center inclusion
`(Subalgebra.center R A).val.toLinearMap`. -/
@[simp] theorem centerRetraction_comp_val [IsAssociativeSeparable R A] :
    ((centerRetraction R A).restrictScalars R).comp (Subalgebra.center R A).val.toLinearMap =
      LinearMap.id :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent
    R A).centerRetraction_comp_val

section RelativeProjectivity
variable (R A) (M : Type*) [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
/-- Canonical left `A`-linear action map `A ⊗[R] M →ₗ[A] M` sending `a ⊗ₜ m` to `a • m`. -/
noncomputable def tensorSMul : A ⊗[R] M →ₗ[A] M :=
  _root_.TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦
        { toFun := fun m ↦ a • m, map_add' := smul_add a
          map_smul' := fun r m ↦ by rw [RingHom.id_apply, smul_comm] }
      map_add' := fun a b ↦ by ext m; exact add_smul a b m
      map_smul' := fun a b ↦ by ext m; exact mul_smul a b m }

/-- Definitional unfolding of `Algebra.tensorSMul R A M` as a tensor product lift. -/
theorem tensorSMul_def : tensorSMul R A M =
    _root_.TensorProduct.AlgebraTensorModule.lift
      { toFun := fun a ↦
          { toFun := fun m ↦ a • m, map_add' := smul_add a
            map_smul' := fun r m ↦ by rw [RingHom.id_apply, smul_comm] }
        map_add' := fun a b ↦ by ext m; exact add_smul a b m
        map_smul' := fun a b ↦ by ext m; exact mul_smul a b m } := (rfl)

/-- Evaluation of `Algebra.tensorSMul R A M` on a pure tensor `a ⊗ₜ m` gives `a • m`. -/
@[simp, grind =] theorem tensorSMul_tmul (a : A) (m : M) :
    tensorSMul R A M (a ⊗ₜ[R] m) = a • m := (rfl)
variable {R A}
private noncomputable def envelopingActTensor (m : M) : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A ⊗[R] M :=
  _root_.TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ u ⊗ₜ[R] (v.unop • m)
          map_add' := fun v₁ v₂ ↦ by rw [unop_add, add_smul, TensorProduct.tmul_add]
          map_smul' := fun r v ↦ by
            rw [RingHom.id_apply, unop_smul, smul_assoc, TensorProduct.tmul_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; exact TensorProduct.add_tmul u₁ u₂ (v.unop • m)
      map_smul' := fun r u ↦ by ext v; exact TensorProduct.smul_tmul' r u (v.unop • m) }

private theorem envelopingActTensor_tmul (m : M) (u : A) (v : Aᵐᵒᵖ) :
    envelopingActTensor M m (u ⊗ₜ[R] v) = u ⊗ₜ[R] (v.unop • m) := rfl

private theorem envelopingActTensor_add_left (m₁ m₂ : M) (z : A ⊗[R] Aᵐᵒᵖ) :
    envelopingActTensor M (m₁ + m₂) z =
      envelopingActTensor M m₁ z + envelopingActTensor M m₂ z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp [envelopingActTensor_tmul, smul_add, TensorProduct.tmul_add]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_add_add_comm]

private theorem envelopingActTensor_tmul_one_mul (m : M) (a : A) (z : A ⊗[R] Aᵐᵒᵖ) :
    envelopingActTensor M m ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) = a • envelopingActTensor M m z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, envelopingActTensor_tmul, TensorProduct.smul_tmul']
  | add x y hx hy => rw [mul_add, map_add, map_add, smul_add, hx, hy]

private theorem envelopingActTensor_one_tmul_op_mul (m : M) (a : A) (z : A ⊗[R] Aᵐᵒᵖ) :
    envelopingActTensor M m (((1 : A) ⊗ₜ[R] op a) * z) = envelopingActTensor M (a • m) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul, envelopingActTensor_tmul, mul_smul]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]

private theorem tensorSMul_envelopingActTensor (m : M) (z : A ⊗[R] Aᵐᵒᵖ) :
    tensorSMul R A M (envelopingActTensor M m z) = mulOpLinear R A z • m := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp [envelopingActTensor_tmul, mul_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, add_smul, hx, hy]

/-- **Maschke splitting**: an enveloping separability idempotent `e : A ⊗[R] Aᵐᵒᵖ` induces an
explicit left `A`-linear section `M →ₗ[A] A ⊗[R] M` of `tensorSMul R A M`. -/
noncomputable def IsEnvelopingSeparabilityIdempotent.tensorSMulSection {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) : M →ₗ[A] A ⊗[R] M where
  toFun m := envelopingActTensor M m e
  map_add' m₁ m₂ := envelopingActTensor_add_left M m₁ m₂ e
  map_smul' a m := by
    rw [RingHom.id_apply, ← envelopingActTensor_one_tmul_op_mul, ← he.2 a,
      envelopingActTensor_tmul_one_mul]

/-- `he.tensorSMulSection M` is a right inverse to `Algebra.tensorSMul R A M`. -/
@[simp] theorem IsEnvelopingSeparabilityIdempotent.tensorSMul_comp_tensorSMulSection
    {e : A ⊗[R] Aᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent R e) :
    (tensorSMul R A M).comp (he.tensorSMulSection M) = LinearMap.id := by
  ext m; change tensorSMul R A M (envelopingActTensor M m e) = m
  rw [tensorSMul_envelopingActTensor, he.1, one_smul]

variable (R A) in
/-- Chosen left `A`-linear section `M →ₗ[A] A ⊗[R] M` on an associative separable algebra `A`. -/
noncomputable def tensorSMulSection [IsAssociativeSeparable R A] : M →ₗ[A] A ⊗[R] M :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A).tensorSMulSection M

variable (R A) in
/-- `Algebra.tensorSMulSection R A M` is a right inverse to `Algebra.tensorSMul R A M`. -/
@[simp] theorem tensorSMul_comp_tensorSMulSection [IsAssociativeSeparable R A] :
    (tensorSMul R A M).comp (tensorSMulSection R A M) = LinearMap.id :=
  (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent
    R A).tensorSMul_comp_tensorSMulSection M

variable {M} in
/-- **Relative projectivity**: if `A` is associative separable over `R` and `M` is a left
`A`-module whose underlying `R`-module is `R`-projective, then `M` is `A`-projective. -/
theorem IsAssociativeSeparable.projective_of_projective_base [IsAssociativeSeparable R A]
    [Module.Projective R M] : Module.Projective A M :=
  Module.Projective.of_split (tensorSMulSection R A M) (tensorSMul R A M)
    (tensorSMul_comp_tensorSMulSection R A M)
end RelativeProjectivity
end CenterAndMaschke
/-! ### 4. Commutative Bridge, Permanence Properties, and Non-Uniqueness / Non-Separability -/
section CommutativeBridge
variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
/-- Enveloping separability idempotents in `S ⊗[R] Sᵐᵒᵖ` correspond under `AlgEquiv.toOpposite R S`
to commutative separability idempotents in `S ⊗[R] S`. -/
theorem isEnvelopingSeparabilityIdempotent_congr_toOpposite (e : S ⊗[R] S) :
    IsEnvelopingSeparabilityIdempotent R
        (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S) (AlgEquiv.toOpposite R S) e) ↔
      IsSeparabilityIdempotent R e := by
  let φ : S ⊗[R] S ≃ₐ[R] S ⊗[R] Sᵐᵒᵖ :=
    Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.toOpposite R S)
  have hmule : mulOpLinear R S (φ e) = Algebra.TensorProduct.lmul' R e :=
    DFunLike.congr_fun (by ext x y; simp [φ] :
      (mulOpLinear R S).comp φ.toLinearMap = (Algebra.TensorProduct.lmul' R).toLinearMap) e
  rw [isEnvelopingSeparabilityIdempotent_iff, isSeparabilityIdempotent_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hmule ▸ h1, fun s ↦ φ.injective (by simpa [φ, map_mul] using h2 s)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hmule.trans h1, fun s ↦ by simpa [φ, map_mul] using congrArg φ (h2 s)⟩⟩

/-- A commutative `R`-algebra `S` is associative separable over `R` iff `IsSeparableAlgebra R S`. -/
@[simp] theorem isAssociativeSeparable_iff_isSeparableAlgebra :
    IsAssociativeSeparable R S ↔ IsSeparableAlgebra R S := by
  let φ : S ⊗[R] S ≃ₐ[R] S ⊗[R] Sᵐᵒᵖ :=
    Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.toOpposite R S)
  rw [isAssociativeSeparable_iff, isSeparableAlgebra_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨φ.symm e, (isEnvelopingSeparabilityIdempotent_congr_toOpposite R S
    (φ.symm e)).mp ?_⟩,
    fun ⟨e, he⟩ ↦ ⟨φ e, (isEnvelopingSeparabilityIdempotent_congr_toOpposite R S e).mpr he⟩⟩
  change IsEnvelopingSeparabilityIdempotent R (φ (φ.symm e)); rwa [AlgEquiv.apply_symm_apply]
end CommutativeBridge

section SelfPermanence
variable (R : Type*) [CommSemiring R]
/-- Every commutative semiring `R` is associative separable over itself. -/
instance instIsAssociativeSeparableSelf : IsAssociativeSeparable R R :=
  (isAssociativeSeparable_iff_isSeparableAlgebra R R).mpr inferInstance

/-- `1 : R ⊗[R] Rᵐᵒᵖ` is an enveloping separability idempotent of `R` over itself. -/
theorem isEnvelopingSeparabilityIdempotent_one_self :
    IsEnvelopingSeparabilityIdempotent R (1 : R ⊗[R] Rᵐᵒᵖ) :=
  ⟨mulOpLinear_one R R, fun r ↦ by
    rw [mul_one, mul_one, ← mul_one r, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul, mul_one,
      ← op_one, ← op_smul, smul_eq_mul, mul_one]⟩
end SelfPermanence
end Algebra

namespace Matrix
section MatrixIdempotent
variable (R : Type*) [CommSemiring R] {n : Type*} [Fintype n] [DecidableEq n]
/-- Explicit `k`-th column-row enveloping separability idempotent
`∑ i, E_{i, k} ⊗ₜ op(E_{k, i})` inside `Matrix n n R ⊗[R] (Matrix n n R)ᵐᵒᵖ`. -/
noncomputable def envelopingSeparabilityIdempotent (k : n) :
    Matrix n n R ⊗[R] (Matrix n n R)ᵐᵒᵖ :=
  ∑ i : n, single i k (1 : R) ⊗ₜ[R] op (single k i (1 : R))

/-- Definitional unfolding of `Matrix.envelopingSeparabilityIdempotent R k` as a matrix-unit sum. -/
theorem envelopingSeparabilityIdempotent_def (k : n) : envelopingSeparabilityIdempotent R k =
    ∑ i : n, single i k (1 : R) ⊗ₜ[R] op (single k i (1 : R)) := (rfl)

/-- For every `k : n`, `Matrix.envelopingSeparabilityIdempotent R k` is an enveloping separability
idempotent for `Matrix n n R` over `R`. -/
theorem isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent (k : n) :
    Algebra.IsEnvelopingSeparabilityIdempotent R (envelopingSeparabilityIdempotent R k) := by
  refine ⟨?_, fun M ↦ ?_⟩
  · rw [envelopingSeparabilityIdempotent_def, map_sum]
    simp only [Algebra.mulOpLinear_tmul, unop_op, single_mul_single_same, mul_one]
    ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [Matrix.one_apply, single_apply]
  · have hsingle (p q : n) :
        (single p q (1 : R) ⊗ₜ[R] (1 : (Matrix n n R)ᵐᵒᵖ)) *
            envelopingSeparabilityIdempotent R k =
          ((1 : Matrix n n R) ⊗ₜ[R] op (single p q (1 : R))) *
            envelopingSeparabilityIdempotent R k := by
      rw [envelopingSeparabilityIdempotent_def, Finset.mul_sum, Finset.mul_sum]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]
      rw [Finset.sum_eq_single q (fun x _ hxq ↦ by
          rw [single_mul_single_of_ne 1 p q x hxq.symm 1, TensorProduct.zero_tmul])
          (fun hq ↦ absurd (Finset.mem_univ q) hq),
        Finset.sum_eq_single p (fun x _ hxp ↦ by
          rw [single_mul_single_of_ne 1 k x p hxp 1, op_zero, TensorProduct.tmul_zero])
          (fun hp ↦ absurd (Finset.mem_univ p) hp)]
      simp [single_mul_single_same]
    let fL : Matrix n n R →ₗ[R] Matrix n n R ⊗[R] (Matrix n n R)ᵐᵒᵖ :=
      { toFun := fun X ↦ (X ⊗ₜ[R] (1 : (Matrix n n R)ᵐᵒᵖ)) * envelopingSeparabilityIdempotent R k
        map_add' := fun X Y ↦ by rw [TensorProduct.add_tmul, add_mul]
        map_smul' := fun r X ↦ by
          rw [RingHom.id_apply, ← smul_mul_assoc, ← TensorProduct.smul_tmul'] }
    let fR : Matrix n n R →ₗ[R] Matrix n n R ⊗[R] (Matrix n n R)ᵐᵒᵖ :=
      { toFun := fun X ↦ ((1 : Matrix n n R) ⊗ₜ[R] op X) * envelopingSeparabilityIdempotent R k
        map_add' := fun X Y ↦ by rw [op_add, TensorProduct.tmul_add, add_mul]
        map_smul' := fun r X ↦ by simp }
    exact DFunLike.congr_fun ((Matrix.stdBasis R n n).ext fun ⟨p, q⟩ ↦ by
      change fL (stdBasis R n n (p, q)) = fR (stdBasis R n n (p, q))
      simpa [fL, fR, stdBasis_eq_single] using hsingle p q) M

/-- **Non-uniqueness of enveloping separability idempotents**: over any nontrivial commutative
semiring `R`, the `0`-th and `1`-st matrix enveloping separability idempotents in
`Matrix (Fin 2) (Fin 2) R ⊗[R] (Matrix (Fin 2) (Fin 2) R)ᵐᵒᵖ` are distinct. -/
theorem envelopingSeparabilityIdempotent_zero_ne_one [Nontrivial R] :
    envelopingSeparabilityIdempotent R (0 : Fin 2) ≠
      envelopingSeparabilityIdempotent R (1 : Fin 2) := fun h ↦ by
  have hentry := congrFun (congrFun (DFunLike.congr_fun
    (congrArg (AlgHom.mulLeftRight R (Matrix (Fin 2) (Fin 2) R)) h) (single 0 0 1)) 0) 0
  have hL : AlgHom.mulLeftRight R (Matrix (Fin 2) (Fin 2) R)
      (envelopingSeparabilityIdempotent R 0) (single 0 0 1) 0 0 = 1 := by
    simp [envelopingSeparabilityIdempotent_def, Fin.sum_univ_two, Matrix.add_apply]
  have hR : AlgHom.mulLeftRight R (Matrix (Fin 2) (Fin 2) R)
      (envelopingSeparabilityIdempotent R 1) (single 0 0 1) 0 0 = 0 := by
    simp [envelopingSeparabilityIdempotent_def, Fin.sum_univ_two, Matrix.add_apply]
  exact one_ne_zero (hL.symm.trans (hentry.trans hR))
end MatrixIdempotent
end Matrix

namespace Algebra
section FunctorialPermanence
variable {R : Type*} [CommSemiring R]
variable (R) in
/-- Every matrix algebra `Matrix n n R` over a finite nonempty index type `n` is associative
separable over `R`. -/
instance IsAssociativeSeparable.matrix (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    IsAssociativeSeparable R (Matrix n n R) :=
  let ⟨k⟩ := ‹Nonempty n›
  ⟨⟨Matrix.envelopingSeparabilityIdempotent R k,
    Matrix.isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R k⟩⟩

/-- Associative separability transfers along any surjective `R`-algebra homomorphism. -/
theorem IsAssociativeSeparable.of_surjective {A B : Type*} [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [IsAssociativeSeparable R A] (f : A →ₐ[R] B)
    (hf : Function.Surjective f) : IsAssociativeSeparable R B := by
  have he := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A
  let F := Algebra.TensorProduct.map f f.op
  have hmul (z : A ⊗[R] Aᵐᵒᵖ) : mulOpLinear R B (F z) = f (mulOpLinear R A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x b => simp [F]
    | add u v hu hv => simp [hu, hv]
  refine ⟨⟨F (envelopingSeparabilityIdempotent R A), by rw [hmul, he.1, map_one], fun b ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := hf b
  rw [show (f a ⊗ₜ[R] (1 : Bᵐᵒᵖ)) = F (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) by simp [F],
    show ((1 : B) ⊗ₜ[R] op (f a)) = F ((1 : A) ⊗ₜ[R] op a) by simp [F],
    ← map_mul, ← map_mul, he.2 a]

/-- Associative separability transfers along `R`-algebra equivalences. -/
theorem IsAssociativeSeparable.of_algEquiv {A B : Type*} [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [IsAssociativeSeparable R A] (e : A ≃ₐ[R] B) :
    IsAssociativeSeparable R B := IsAssociativeSeparable.of_surjective e.toAlgHom e.surjective

/-- If `A` is associative separable over `R`, then `Aᵐᵒᵖ` is associative separable over `R`. -/
instance instIsAssociativeSeparableMulOpposite {A : Type*} [Semiring A] [Algebra R A]
    [IsAssociativeSeparable R A] : IsAssociativeSeparable R Aᵐᵒᵖ := by
  have he := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A
  let ψ : A ⊗[R] Aᵐᵒᵖ ≃ₐ[R] Aᵐᵒᵖ ⊗[R] Aᵐᵒᵖᵐᵒᵖ :=
    (Algebra.TensorProduct.comm R A Aᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.opOp R A))
  have hmul (z : A ⊗[R] Aᵐᵒᵖ) : mulOpLinear R Aᵐᵒᵖ (ψ z) = op (mulOpLinear R A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x b => apply unop_injective; simp [ψ]
    | add u v hu hv => simp [hu, hv]
  refine ⟨⟨ψ (envelopingSeparabilityIdempotent R A), by rw [hmul, he.1, op_one], fun b ↦ ?_⟩⟩
  rw [show (b ⊗ₜ[R] (1 : Aᵐᵒᵖᵐᵒᵖ)) = ψ ((1 : A) ⊗ₜ[R] op b.unop) by simp [ψ],
    show ((1 : Aᵐᵒᵖ) ⊗ₜ[R] op b) = ψ (b.unop ⊗ₜ[R] (1 : Aᵐᵒᵖ)) by simp [ψ],
    ← map_mul, ← map_mul, he.2 b.unop]

variable (R) in
/-- `Aᵐᵒᵖ` is associative separable over `R` iff `A` is associative separable over `R`. -/
@[simp] theorem isAssociativeSeparable_mulOpposite_iff (A : Type*) [Semiring A] [Algebra R A] :
    IsAssociativeSeparable R Aᵐᵒᵖ ↔ IsAssociativeSeparable R A :=
  ⟨fun _ ↦ IsAssociativeSeparable.of_algEquiv (AlgEquiv.opOp R A).symm, fun _ ↦ inferInstance⟩

/-- Tensor products of associative separable `R`-algebras are associative separable over `R`. -/
instance instIsAssociativeSeparableTensorProduct {A B : Type*} [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [IsAssociativeSeparable R A] [IsAssociativeSeparable R B] :
    IsAssociativeSeparable R (A ⊗[R] B) := by
  have heA := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A
  have heB := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R B
  let Φ : (A ⊗[R] Aᵐᵒᵖ) ⊗[R] (B ⊗[R] Bᵐᵒᵖ) ≃ₐ[R] (A ⊗[R] B) ⊗[R] (A ⊗[R] B)ᵐᵒᵖ :=
    (Algebra.TensorProduct.tensorTensorTensorComm R R R R A Aᵐᵒᵖ B Bᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.opAlgEquiv R R A B))
  refine ⟨⟨Φ (envelopingSeparabilityIdempotent R A ⊗ₜ[R] envelopingSeparabilityIdempotent R B),
    ?_, fun z ↦ ?_⟩⟩
  · have hmul (u : A ⊗[R] Aᵐᵒᵖ) (v : B ⊗[R] Bᵐᵒᵖ) :
        mulOpLinear R (A ⊗[R] B) (Φ (u ⊗ₜ[R] v)) = mulOpLinear R A u ⊗ₜ[R] mulOpLinear R B v := by
      induction u using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        induction v using TensorProduct.inductionOn with
        | tmul b₁ b₂ => simp [Φ, Algebra.TensorProduct.tmul_mul_tmul]
        | add v₁ v₂ hv₁ hv₂ => simp [TensorProduct.tmul_add, hv₁, hv₂]
      | add u₁ u₂ hu₁ hu₂ => simp [TensorProduct.add_tmul, hu₁, hu₂]
    rw [hmul, heA.1, heB.1, Algebra.TensorProduct.one_def]
  · induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show ((a ⊗ₜ[R] b) ⊗ₜ[R] (1 : (A ⊗[R] B)ᵐᵒᵖ)) =
          Φ ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) ⊗ₜ[R] (b ⊗ₜ[R] (1 : Bᵐᵒᵖ))) by
          simp [Φ, ← Algebra.TensorProduct.one_def],
        show ((1 : A ⊗[R] B) ⊗ₜ[R] op (a ⊗ₜ[R] b)) =
          Φ (((1 : A) ⊗ₜ[R] op a) ⊗ₜ[R] ((1 : B) ⊗ₜ[R] op b)) by
          simp [Φ, Algebra.TensorProduct.one_def],
        ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, heA.2 a, heB.2 b]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, add_mul, op_add, TensorProduct.tmul_add, add_mul, hx, hy]

/-- **Base change**: if `A` is associative separable over `R` and `S` is any commutative
`R`-algebra, then `S ⊗[R] A` is associative separable over `S`. -/
instance instIsAssociativeSeparableBaseChange (S : Type*) {A : Type*} [CommSemiring S]
    [Semiring A] [Algebra R S] [Algebra R A] [IsAssociativeSeparable R A] :
    IsAssociativeSeparable S (S ⊗[R] A) := by
  have he := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A
  let E : S ⊗[R] (A ⊗[R] Aᵐᵒᵖ) ≃ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A Aᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A)
        (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R S A))
  let φ : A ⊗[R] Aᵐᵒᵖ →+* (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
    E.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨⟨φ (envelopingSeparabilityIdempotent R A), ?_, fun z ↦ ?_⟩⟩
  · have hmul (w : A ⊗[R] Aᵐᵒᵖ) :
        mulOpLinear S (S ⊗[R] A) (φ w) = (1 : S) ⊗ₜ[R] mulOpLinear R A w := by
      induction w using TensorProduct.inductionOn with
      | tmul x b => simp [φ, E, Algebra.TensorProduct.tmul_mul_tmul]
      | add u v hu hv => simp [TensorProduct.tmul_add, hu, hv]
    rw [hmul, he.1, Algebra.TensorProduct.one_def]
  · induction z using TensorProduct.inductionOn with
    | tmul s a =>
      have hs : op (s ⊗ₜ[R] a) = s • op ((1 : S) ⊗ₜ[R] a) :=
        unop_injective (by simp [TensorProduct.smul_tmul'])
      rw [show (s ⊗ₜ[R] a) ⊗ₜ[S] (1 : (S ⊗[R] A)ᵐᵒᵖ) = s • φ (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) by
          simp [φ, E, ← Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'],
        show (1 : S ⊗[R] A) ⊗ₜ[S] op (s ⊗ₜ[R] a) = s • φ ((1 : A) ⊗ₜ[R] op a) by
          rw [hs, TensorProduct.tmul_smul]; simp [φ, E, ← Algebra.TensorProduct.one_def],
        smul_mul_assoc, smul_mul_assoc, ← map_mul, ← map_mul, he.2 a]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, add_mul, op_add, TensorProduct.tmul_add, add_mul, hx, hy]

private noncomputable def opConj {A B : Type*} [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (ι : A →ₗ[R] B) : Aᵐᵒᵖ →ₗ[R] Bᵐᵒᵖ :=
  (opLinearEquiv R).toLinearMap.comp (ι.comp (opLinearEquiv R).symm.toLinearMap)

private theorem map_envelopingSeparabilityIdempotent_parts {A B : Type*} [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (ι : A →ₗ[R] B) (π : B →ₐ[R] A) (hm : ∀ x y, ι x * ι y = ι (x * y))
    (hl : ∀ b x, b * ι x = ι (π b * x)) (hr : ∀ x b, ι x * b = ι (x * π b)) {e : A ⊗[R] Aᵐᵒᵖ}
    (he : IsEnvelopingSeparabilityIdempotent R e) :
    mulOpLinear R B (_root_.TensorProduct.map ι (opConj ι) e) = ι 1 ∧
      ∀ b : B, (b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * _root_.TensorProduct.map ι (opConj ι) e =
        ((1 : B) ⊗ₜ[R] op b) * _root_.TensorProduct.map ι (opConj ι) e := by
  have hlmul (z : A ⊗[R] Aᵐᵒᵖ) :
      mulOpLinear R B (_root_.TensorProduct.map ι (opConj ι) z) = ι (mulOpLinear R A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x c => simp [opConj, hm]
    | add u v hu hv => simp [hu, hv]
  have hact (u : B) (v : Bᵐᵒᵖ) (z : A ⊗[R] Aᵐᵒᵖ) :
      (u ⊗ₜ[R] v) * _root_.TensorProduct.map ι (opConj ι) z =
        _root_.TensorProduct.map ι (opConj ι) ((π u ⊗ₜ[R] π.op v) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, _root_.TensorProduct.map_tmul]
      exact congrArg₂ _ (hl u x) (unop_injective (by simpa [opConj] using hr c.unop v.unop))
    | add z₁ z₂ hz₁ hz₂ => simp [mul_add, hz₁, hz₂]
  exact ⟨by rw [hlmul, he.1], fun b ↦ by
    rw [hact, hact, show π.op (1 : Bᵐᵒᵖ) = 1 from map_one _, map_one,
      show π.op (op b) = op (π b) from rfl, he.2 (π b)]⟩

/-- Binary products of associative separable `R`-algebras are associative separable over `R`. -/
instance instIsAssociativeSeparableProd {A B : Type*} [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [IsAssociativeSeparable R A] [IsAssociativeSeparable R B] :
    IsAssociativeSeparable R (A × B) := by
  have hA := map_envelopingSeparabilityIdempotent_parts (LinearMap.inl R A B) (AlgHom.fst R A B)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A)
  have hB := map_envelopingSeparabilityIdempotent_parts (LinearMap.inr R A B) (AlgHom.snd R A B)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R B)
  exact ⟨⟨_root_.TensorProduct.map (LinearMap.inl R A B) (opConj (LinearMap.inl R A B))
      (envelopingSeparabilityIdempotent R A) +
    _root_.TensorProduct.map (LinearMap.inr R A B) (opConj (LinearMap.inr R A B))
      (envelopingSeparabilityIdempotent R B),
    by rw [map_add, hA.1, hB.1]; ext <;> simp, fun x ↦ by rw [mul_add, mul_add, hA.2 x, hB.2 x]⟩⟩

variable (R) in
/-- **Transitivity**: if `S` is a commutative associative separable `R`-algebra and `A` is an
associative separable `S`-algebra in a scalar tower `R → S → A`, then `A` is associative separable
over `R`. -/
theorem IsAssociativeSeparable.trans (S A : Type*) [CommSemiring S] [Semiring A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    [IsAssociativeSeparable R S] [IsAssociativeSeparable S A] :
    IsAssociativeSeparable R A := by
  have : IsSeparableAlgebra R S := (isAssociativeSeparable_iff_isSeparableAlgebra R S).mp
    inferInstance
  obtain ⟨heS1, heS2⟩ := (isSeparabilityIdempotent_iff R (separabilityIdempotent R S)).mp
    (isSeparabilityIdempotent_separabilityIdempotent R S)
  have heA := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent S A
  let ι : S →ₐ[R] A := IsScalarTower.toAlgHom R S A
  let ιo : S →ₐ[R] Aᵐᵒᵖ := (Algebra.ofId S Aᵐᵒᵖ).restrictScalars R
  let eS' : A ⊗[R] Aᵐᵒᵖ := Algebra.TensorProduct.map ι ιo (separabilityIdempotent R S)
  have heS'_comm (s : S) : (algebraMap S A s ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * eS' =
      ((1 : A) ⊗ₜ[R] op (algebraMap S A s)) * eS' := by
    simpa [eS', ι, ιo, map_mul] using congrArg (Algebra.TensorProduct.map ι ιo) (heS2 s)
  let f : A →+ Aᵐᵒᵖ →+ A ⊗[R] Aᵐᵒᵖ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x ⊗ₜ[R] y) * eS', map_zero' := by simp
          map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, add_mul] }
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [TensorProduct.add_tmul, add_mul] }
  let Ψ : A ⊗[S] Aᵐᵒᵖ →+ A ⊗[R] Aᵐᵒᵖ := TensorProduct.liftAddHom f fun s x y ↦ by
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [show (s • x) ⊗ₜ[R] y = (x ⊗ₜ[R] y) * (algebraMap S A s ⊗ₜ[R] (1 : Aᵐᵒᵖ)) by
        rw [Algebra.smul_def, Algebra.commutes s x, Algebra.TensorProduct.tmul_mul_tmul, mul_one],
      show x ⊗ₜ[R] (s • y) = (x ⊗ₜ[R] y) * ((1 : A) ⊗ₜ[R] op (algebraMap S A s)) by
        rw [show s • y = y * op (algebraMap S A s) from
          unop_injective (by simp [Algebra.smul_def, Algebra.commutes]),
          Algebra.TensorProduct.tmul_mul_tmul, mul_one],
      mul_assoc, heS'_comm, ← mul_assoc]
  have hΨ (x : A) (y : Aᵐᵒᵖ) : Ψ (x ⊗ₜ[S] y) = (x ⊗ₜ[R] y) * eS' :=
    TensorProduct.liftAddHom_tmul _ _ x y
  have hmul_act (u : A) (v : Aᵐᵒᵖ) (z : A ⊗[S] Aᵐᵒᵖ) :
      (u ⊗ₜ[R] v) * Ψ z = Ψ ((u ⊗ₜ[S] v) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [hΨ, Algebra.TensorProduct.tmul_mul_tmul, hΨ, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul]
    | add _ _ h₁ h₂ => rw [map_add, mul_add, mul_add, map_add, h₁, h₂]
  have heS'_mul (x : A) (y : Aᵐᵒᵖ) : mulOpLinear R A ((x ⊗ₜ[R] y) * eS') = x * y.unop := by
    have hlin (w : S ⊗[R] S) :
        mulOpLinear R A ((x ⊗ₜ[R] y) * Algebra.TensorProduct.map ι ιo w) =
          algebraMap S A (Algebra.TensorProduct.lmul' R w) * (x * y.unop) := by
      induction w using TensorProduct.inductionOn with
      | tmul s₁ s₂ =>
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mulOpLinear_tmul, Algebra.TensorProduct.lmul'_apply_tmul, map_mul, unop_mul]
        change (x * algebraMap S A s₁) * (algebraMap S A s₂ * y.unop) =
          algebraMap S A s₁ * algebraMap S A s₂ * (x * y.unop)
        rw [← Algebra.commutes s₁ x, mul_assoc (algebraMap S A s₁), ← mul_assoc x,
          ← Algebra.commutes s₂ x]; simp [mul_assoc]
      | add w₁ w₂ hw₁ hw₂ => rw [map_add, mul_add, map_add, hw₁, hw₂, map_add, map_add, add_mul]
    simpa [eS', heS1] using hlin (separabilityIdempotent R S)
  refine ⟨⟨Ψ (envelopingSeparabilityIdempotent S A), ?_, fun a ↦ by
    rw [hmul_act, heA.2 a, ← hmul_act]⟩⟩
  have hΨ_mul (z : A ⊗[S] Aᵐᵒᵖ) : mulOpLinear R A (Ψ z) = mulOpLinear S A z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [hΨ, heS'_mul, mulOpLinear_tmul]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  rw [hΨ_mul, heA.1]
end FunctorialPermanence
end Algebra

namespace AlgEquiv
/-- `R`-algebra equivalences preserve `Algebra.IsAssociativeSeparable`. -/
theorem isAssociativeSeparable_iff {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Algebra.IsAssociativeSeparable R A ↔ Algebra.IsAssociativeSeparable R B :=
  ⟨fun _ ↦ Algebra.IsAssociativeSeparable.of_algEquiv e,
    fun _ ↦ Algebra.IsAssociativeSeparable.of_algEquiv e.symm⟩
end AlgEquiv

namespace Algebra
/-! ### 5. Negative Non-Tautology and Non-Separability Witnesses -/
/-- Over any nontrivial associative `R`-algebra `A`, `0 : A ⊗[R] Aᵐᵒᵖ` is not an enveloping
separability idempotent. -/
theorem not_isEnvelopingSeparabilityIdempotent_zero (R : Type*) {A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Nontrivial A] :
    ¬ IsEnvelopingSeparabilityIdempotent R (0 : A ⊗[R] Aᵐᵒᵖ) := fun h ↦
  zero_ne_one ((map_zero (mulOpLinear R A)).symm.trans h.1)

/-- Over any nontrivial commutative semiring `R`, the polynomial algebra `R[X]` is NOT associative
separable over `R`. -/
theorem not_isAssociativeSeparable_polynomial (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ IsAssociativeSeparable R R[X] := by
  rw [isAssociativeSeparable_iff_isSeparableAlgebra, isSeparableAlgebra_iff]
  rintro ⟨e, he⟩; obtain ⟨h1, h2⟩ := (isSeparabilityIdempotent_iff R e).mp he
  let ev0 : R[X] →ₐ[R] R := Polynomial.aeval 0
  let φ : R[X] ⊗[R] R[X] →ₐ[R] R[X] :=
    Algebra.TensorProduct.productMap (AlgHom.id R R[X]) ((Polynomial.CAlgHom).comp ev0)
  have hev : ev0.comp φ = ev0.comp (Algebra.TensorProduct.lmul' R) := by ext <;> simp [φ, ev0]
  have he1 : ev0 (φ e) = 1 := by simpa [h1] using AlgHom.congr_fun hev e
  have hX : X * φ e = 0 := by simpa [φ, ev0] using congrArg φ (h2 X)
  have hφe : φ e = 0 := by
    ext n; simpa [coeff_X_mul] using congrArg (fun p : R[X] ↦ p.coeff (n + 1)) hX
  rw [hφe, map_zero] at he1; exact zero_ne_one he1

/-- Over any nontrivial commutative ring `R`, the trivial square-zero extension
`TrivSqZeroExt R R` is NOT associative separable over `R`. -/
theorem not_isAssociativeSeparable_trivSqZeroExt (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsAssociativeSeparable R (TrivSqZeroExt R R) := by
  rw [isAssociativeSeparable_iff_isSeparableAlgebra, isSeparableAlgebra_iff]
  rintro ⟨e, he⟩; obtain ⟨h1, h2⟩ := (isSeparabilityIdempotent_iff R e).mp he
  let T := TrivSqZeroExt R R; let fst : T →ₐ[R] R := TrivSqZeroExt.fstHom R R R
  let φ : T ⊗[R] T →ₐ[R] T :=
    Algebra.TensorProduct.productMap (AlgHom.id R T) ((Algebra.ofId R T).comp fst)
  have hfst : fst.comp φ = fst.comp (Algebra.TensorProduct.lmul' R) := by
    ext <;> simp [T, φ, fst]
  have he1 : (φ e).fst = 1 := by change fst (φ e) = 1; simpa [h1] using AlgHom.congr_fun hfst e
  have hinr : TrivSqZeroExt.inr (1 : R) * φ e = 0 := by
    have hL : φ ((TrivSqZeroExt.inr (1 : R) ⊗ₜ[R] (1 : T)) * e) =
        TrivSqZeroExt.inr (1 : R) * φ e := by simp [φ, map_mul]
    have h0 : fst (TrivSqZeroExt.inr (1 : R)) = 0 := by
      rw [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inr]
    have hR : φ (((1 : T) ⊗ₜ[R] TrivSqZeroExt.inr (1 : R)) * e) = 0 := by
      rw [map_mul, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
        h0, map_zero, mul_zero, zero_mul]
    exact hL.symm.trans ((congrArg φ (h2 (TrivSqZeroExt.inr 1))).trans hR)
  have hsnd := congrArg TrivSqZeroExt.snd hinr
  rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_smul, zero_add,
    he1, MulOpposite.op_one, one_smul, TrivSqZeroExt.snd_zero] at hsnd
  exact one_ne_zero hsnd
end Algebra
