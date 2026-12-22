module

public import PaperLib.RingTheory.QuasiFrobenius.Defs

import Mathlib.RingTheory.Finiteness.Prod

/-!
# Trivial Extensions and Symmetric Frobenius Structure

Let `R` be a commutative ring and `Λ` an associative unital `R`-algebra. Its **trivial extension**
by its `R`-linear dual bimodule `RingTheory.TrivialExtensionDual R Λ` (wrapping `Λ →ₗ[R] R` with
bimodule actions `(a • f) x = f (x * a)` and `(op b • f) x = f (b * x)`) is
`RingTheory.TrivialExtension R Λ := TrivSqZeroExt Λ (RingTheory.TrivialExtensionDual R Λ)`.

This module constructs `TrivialExtensionDual` and `TrivialExtension`, defines the canonical
retraction `(fstHom, inlAlgHom)`, and proves that `frobeniusFunctional R Λ x = x.snd 1` is a
symmetric Frobenius functional over any field `K`, making `TrivialExtension K Λ` quasi-Frobenius
and two-sided self-injective whenever `Λ` is finite-dimensional.

## Main definitions

* `RingTheory.TrivialExtensionDual`, `RingTheory.TrivialExtensionDual.linearEquivDual`: wrapped
  dual bimodule and `R`-linear equivalence with `Module.Dual R Λ`.
* `RingTheory.TrivialExtension`, `RingTheory.TrivialExtension.fstHom`,
  `RingTheory.TrivialExtension.inlAlgHom`: trivial extension algebra and split
  projection/inclusion.
* `RingTheory.TrivialExtension.frobeniusFunctional`: the trace functional `x ↦ x.snd 1`.

## Main results

* `RingTheory.TrivialExtension.fstHom_comp_inlAlgHom`,
  `RingTheory.TrivialExtension.frobeniusFunctional_mul`,
  `RingTheory.TrivialExtension.isFrobeniusFunctional_frobeniusFunctional`,
  `RingTheory.TrivialExtension.isSymmetricFrobeniusFunctional_frobeniusFunctional`,
  `RingTheory.TrivialExtension.isQuasiFrobenius_trivialExtension`,
  `RingTheory.TrivialExtension.isSelfInjective_trivialExtension`.

## References

* Kai Wang, Guodong Zhou, *A Symmetric Counterexample to the Snashall--Solberg Conjecture*,
  arXiv:2608.17706 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace RingTheory

section DualBimodule

/-- Wrapper around `Λ →ₗ[R] R` equipping the `R`-dual of an `R`-algebra `Λ` with its canonical
`(Λ, Λ)`-bimodule actions `(a • f) x = f (x * a)` and `(op b • f) x = f (b * x)` without
creating typeclass diamonds with pointwise `R`-module instances when `Λ = R`. -/
@[ext]
structure TrivialExtensionDual (R : Type*) (Λ : Type*) [CommSemiring R] [Semiring Λ]
    [Algebra R Λ] where
  /-- The underlying `R`-linear functional `Λ →ₗ[R] R`. -/
  toLinearMap : Λ →ₗ[R] R

namespace TrivialExtensionDual

section Semiring

variable {R Λ : Type*} [CommSemiring R] [Semiring Λ] [Algebra R Λ]

/-- `TrivialExtensionDual.toLinearMap` is injective. -/
theorem toLinearMap_injective : Function.Injective (toLinearMap (R := R) (Λ := Λ)) :=
  fun f g h ↦ by cases f; cases g; congr 1

/-- `TrivialExtensionDual R Λ` coerces to a function `Λ → R`. -/
instance : FunLike (TrivialExtensionDual R Λ) Λ R where
  coe f := f.toLinearMap; coe_injective _ _ h := toLinearMap_injective (LinearMap.coe_injective h)

/-- Two dual elements are equal when they agree pointwise on `Λ`. -/
@[ext] theorem ext_apply {f g : TrivialExtensionDual R Λ} (h : ∀ x : Λ, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Zero dual functional. -/
instance : Zero (TrivialExtensionDual R Λ) := ⟨⟨0⟩⟩

/-- Pointwise addition of dual functionals. -/
instance : Add (TrivialExtensionDual R Λ) := ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap⟩⟩

/-- Default inhabitant of `TrivialExtensionDual R Λ` is `0`. -/
instance : Inhabited (TrivialExtensionDual R Λ) := ⟨0⟩

/-- Right-regular action `(a • f) x = f (x * a)` of `Λ` on `TrivialExtensionDual R Λ`. -/
instance instSMul : SMul Λ (TrivialExtensionDual R Λ) :=
  ⟨fun a f ↦ ⟨f.toLinearMap ∘ₗ LinearMap.mulRight R a⟩⟩

/-- Left-regular action `(op b • f) x = f (b * x)` of `Λᵐᵒᵖ` on `TrivialExtensionDual R Λ`. -/
instance instSMulOp : SMul Λᵐᵒᵖ (TrivialExtensionDual R Λ) :=
  ⟨fun b f ↦ ⟨f.toLinearMap ∘ₗ LinearMap.mulLeft R b.unop⟩⟩

/-- Base-ring scalar action `r • f` on `TrivialExtensionDual R Λ` via `algebraMap R Λ`. -/
instance instSMulScalar : SMul R (TrivialExtensionDual R Λ) := ⟨fun r f ↦ algebraMap R Λ r • f⟩

@[simp] theorem coe_mk (f : Λ →ₗ[R] R) : ⇑(mk f : TrivialExtensionDual R Λ) = f := rfl

@[simp] theorem toLinearMap_mk (f : Λ →ₗ[R] R) :
    (mk f : TrivialExtensionDual R Λ).toLinearMap = f := rfl

@[simp] theorem coe_toLinearMap (f : TrivialExtensionDual R Λ) : ⇑f.toLinearMap = f := rfl

@[simp] theorem zero_apply (x : Λ) : (0 : TrivialExtensionDual R Λ) x = 0 := rfl

@[simp] theorem add_apply (f g : TrivialExtensionDual R Λ) (x : Λ) : (f + g) x = f x + g x := rfl

@[simp] theorem smul_apply (a : Λ) (f : TrivialExtensionDual R Λ) (x : Λ) :
    (a • f) x = f (x * a) := rfl

@[simp] theorem op_smul_apply (b : Λᵐᵒᵖ) (f : TrivialExtensionDual R Λ) (x : Λ) :
    (b • f) x = f (b.unop * x) := rfl

/-- Scalar multiplication on `TrivialExtensionDual R Λ` agrees with scalar multiplication in `R`. -/
theorem scalar_smul_apply (r : R) (f : TrivialExtensionDual R Λ) (x : Λ) :
    (r • f) x = r * f x := by
  change (algebraMap R Λ r • f) x = r * f x
  rw [smul_apply, ← Algebra.commutes, ← Algebra.smul_def, ← coe_toLinearMap,
    f.toLinearMap.map_smul, smul_eq_mul]

/-- `R`-linear map class structure on `TrivialExtensionDual R Λ`. -/
instance instLinearMapClass : LinearMapClass (TrivialExtensionDual R Λ) R Λ R where
  map_add f x y := f.toLinearMap.map_add x y; map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- Additive commutative monoid structure on `TrivialExtensionDual R Λ`. -/
instance instAddCommMonoid : AddCommMonoid (TrivialExtensionDual R Λ) where
  add := (· + ·); zero := 0; nsmul n f := (n : R) • f
  nsmul_zero f := by ext x; change (((0 : ℕ) : R) • f) x = (0 : TrivialExtensionDual R Λ) x
                     rw [scalar_smul_apply, Nat.cast_zero, zero_mul, zero_apply]
  nsmul_succ n f := by ext x; change (((n + 1 : ℕ) : R) • f) x = ((n : R) • f) x + f x
                       rw [scalar_smul_apply, scalar_smul_apply, Nat.cast_succ, add_mul, one_mul]
  add_assoc f g h := toLinearMap_injective (add_assoc f.toLinearMap g.toLinearMap h.toLinearMap)
  zero_add f := toLinearMap_injective (zero_add f.toLinearMap)
  add_zero f := toLinearMap_injective (add_zero f.toLinearMap)
  add_comm f g := toLinearMap_injective (add_comm f.toLinearMap g.toLinearMap)

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → TrivialExtensionDual R Λ)
    (x : Λ) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with | empty => simp | cons a s ha ih => simp [ih]

/-- Left `Λ`-module structure on `TrivialExtensionDual R Λ`. -/
instance instModule : Module Λ (TrivialExtensionDual R Λ) :=
  { one_smul := fun f ↦ by ext x; simp, mul_smul := fun a₁ a₂ f ↦ by ext x; simp [mul_assoc]
    smul_zero := fun a ↦ by ext x; simp, smul_add := fun a f g ↦ by ext x; simp
    add_smul := fun a₁ a₂ f ↦ by ext x; simp [mul_add], zero_smul := fun f ↦ by ext x; simp }

/-- Right `Λ`-module (`Λᵐᵒᵖ`-module) structure on `TrivialExtensionDual R Λ`. -/
instance instModuleOp : Module Λᵐᵒᵖ (TrivialExtensionDual R Λ) :=
  { one_smul := fun f ↦ by ext x; simp, mul_smul := fun b₁ b₂ f ↦ by ext x; simp [mul_assoc]
    smul_zero := fun b ↦ by ext x; simp, smul_add := fun b f g ↦ by ext x; simp
    add_smul := fun b₁ b₂ f ↦ by ext x; simp [add_mul], zero_smul := fun b ↦ by ext x; simp }

/-- Base-ring `R`-module structure on `TrivialExtensionDual R Λ`. -/
instance instModuleScalar : Module R (TrivialExtensionDual R Λ) :=
  { one_smul := fun f ↦ by ext x; simp [scalar_smul_apply]
    mul_smul := fun r s f ↦ by ext x; simp [scalar_smul_apply, mul_assoc]
    smul_zero := fun r ↦ by ext x; simp [scalar_smul_apply]
    smul_add := fun r f g ↦ by ext x; simp [scalar_smul_apply, mul_add]
    add_smul := fun r s f ↦ by ext x; simp [scalar_smul_apply, add_mul]
    zero_smul := fun f ↦ by ext x; simp [scalar_smul_apply] }

/-- Commutativity of the left `Λ`- and right `Λᵐᵒᵖ`-actions on `TrivialExtensionDual R Λ`. -/
instance instSMulCommClass : SMulCommClass Λ Λᵐᵒᵖ (TrivialExtensionDual R Λ) :=
  ⟨fun a b f ↦ by ext x; simp [mul_assoc]⟩

/-- Scalar tower compatibility between `R` and `Λ` on `TrivialExtensionDual R Λ`. -/
instance instIsScalarTower : IsScalarTower R Λ (TrivialExtensionDual R Λ) :=
  ⟨fun r a f ↦ by
    ext x; simp only [smul_apply, scalar_smul_apply]
    rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def,
      ← coe_toLinearMap, f.toLinearMap.map_smul, smul_eq_mul]⟩

/-- Scalar tower compatibility between `R` and `Λᵐᵒᵖ` on `TrivialExtensionDual R Λ`. -/
instance instIsScalarTowerOp : IsScalarTower R Λᵐᵒᵖ (TrivialExtensionDual R Λ) :=
  ⟨fun r b f ↦ by
    ext x; simp only [op_smul_apply, MulOpposite.unop_smul, scalar_smul_apply]
    rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def, ← coe_toLinearMap,
      f.toLinearMap.map_smul, smul_eq_mul]⟩

variable (R Λ) in
/-- `R`-linear isomorphism identifying `TrivialExtensionDual R Λ` with `Module.Dual R Λ`. -/
@[expose] def linearEquivDual : TrivialExtensionDual R Λ ≃ₗ[R] Module.Dual R Λ where
  toFun := toLinearMap; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' r f := by ext x; simp [scalar_smul_apply]

@[simp] theorem linearEquivDual_apply (f : TrivialExtensionDual R Λ) :
    linearEquivDual R Λ f = f.toLinearMap := rfl

@[simp] theorem linearEquivDual_symm_apply (f : Module.Dual R Λ) :
    (linearEquivDual R Λ).symm f = mk f := rfl

/-- When `Λ` is finitely generated and projective over `R`, its dual bimodule
`TrivialExtensionDual R Λ` is a finitely generated `R`-module. -/
instance instModuleFinite [Module.Finite R Λ] [Module.Projective R Λ] :
    Module.Finite R (TrivialExtensionDual R Λ) :=
  Module.Finite.equiv (linearEquivDual R Λ).symm

end Semiring

section CommRing

variable {R Λ : Type*} [CommRing R] [Semiring Λ] [Algebra R Λ]

/-- Pointwise negation of dual functionals. -/
instance : Neg (TrivialExtensionDual R Λ) := ⟨fun f ↦ ⟨-f.toLinearMap⟩⟩

/-- Pointwise subtraction of dual functionals. -/
instance : Sub (TrivialExtensionDual R Λ) := ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap⟩⟩

@[simp] theorem neg_apply (f : TrivialExtensionDual R Λ) (x : Λ) : (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : TrivialExtensionDual R Λ) (x : Λ) :
    (f - g) x = f x - g x := rfl

/-- Additive commutative group structure on `TrivialExtensionDual R Λ`. -/
instance instAddCommGroup : AddCommGroup (TrivialExtensionDual R Λ) where
  neg := Neg.neg; sub := Sub.sub; zsmul n f := (n : R) • f
  zsmul_zero' f := by ext x; change (((0 : ℤ) : R) • f) x = (0 : TrivialExtensionDual R Λ) x
                      rw [scalar_smul_apply, Int.cast_zero, zero_mul, zero_apply]
  zsmul_succ' n f := by ext x; change (((n.succ : ℤ) : R) • f) x = (((n : ℤ) : R) • f) x + f x
                        rw [scalar_smul_apply, scalar_smul_apply, Int.cast_natCast, Nat.cast_succ,
                          Int.cast_natCast, add_mul, one_mul]
  zsmul_neg' n f := by ext x; change ((Int.negSucc n : R) • f) x = -(((n.succ : ℤ) : R) • f) x
                       rw [scalar_smul_apply, scalar_smul_apply, Int.cast_negSucc, Int.cast_natCast,
                         Nat.cast_succ, neg_mul]
  sub_eq_add_neg f g := toLinearMap_injective (sub_eq_add_neg f.toLinearMap g.toLinearMap)
  neg_add_cancel f := toLinearMap_injective (neg_add_cancel f.toLinearMap)

@[simp] theorem zsmul_apply (k : ℤ) (f : TrivialExtensionDual R Λ) (x : Λ) :
    (k • f) x = k • f x := by
  change ((k : R) • f) x = k • f x; rw [scalar_smul_apply, zsmul_eq_mul]

end CommRing

end TrivialExtensionDual

end DualBimodule

section TrivialExtensionDef

/-- The **trivial extension** `T(Λ) = Λ ⋉ D(Λ)` of an associative unital `R`-algebra `Λ` by its
`R`-linear dual bimodule `TrivialExtensionDual R Λ`. -/
abbrev TrivialExtension (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ] :=
  TrivSqZeroExt Λ (TrivialExtensionDual R Λ)

namespace TrivialExtension

section Basic

variable {R Λ : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]

/-- When `Λ` is finitely generated and projective over `R`, `TrivialExtension R Λ` is a finitely
generated `R`-module. -/
instance instModuleFinite [Module.Finite R Λ] [Module.Projective R Λ] :
    Module.Finite R (TrivialExtension R Λ) :=
  inferInstanceAs (Module.Finite R (Λ × TrivialExtensionDual R Λ))

variable (R Λ) in
/-- The canonical `R`-algebra projection `TrivialExtension R Λ →ₐ[R] Λ`. -/
@[expose] def fstHom : TrivialExtension R Λ →ₐ[R] Λ :=
  TrivSqZeroExt.fstHom R Λ (TrivialExtensionDual R Λ)

/-- Definitional unfolding of `TrivialExtension.fstHom`. -/
theorem fstHom_def : fstHom R Λ = TrivSqZeroExt.fstHom R Λ (TrivialExtensionDual R Λ) := rfl

@[simp] theorem fstHom_apply (x : TrivialExtension R Λ) : fstHom R Λ x = x.fst := rfl

variable (R Λ) in
/-- The canonical `R`-algebra inclusion `Λ →ₐ[R] TrivialExtension R Λ`. -/
@[expose] def inlAlgHom : Λ →ₐ[R] TrivialExtension R Λ :=
  TrivSqZeroExt.inlAlgHom R Λ (TrivialExtensionDual R Λ)

/-- Definitional unfolding of `TrivialExtension.inlAlgHom`. -/
theorem inlAlgHom_def :
    inlAlgHom R Λ = TrivSqZeroExt.inlAlgHom R Λ (TrivialExtensionDual R Λ) := rfl

@[simp] theorem inlAlgHom_apply (a : Λ) : inlAlgHom R Λ a = TrivSqZeroExt.inl a := rfl

variable (R Λ) in
/-- The projection `fstHom` and inclusion `inlAlgHom` satisfy `fstHom ∘ inlAlgHom = id`. -/
theorem fstHom_comp_inlAlgHom : (fstHom R Λ).comp (inlAlgHom R Λ) = AlgHom.id R Λ := by ext a; simp

end Basic

section Frobenius

variable (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ]

/-- The canonical trace functional `x ↦ x.snd 1` on `TrivialExtension R Λ`. -/
@[expose] def frobeniusFunctional : TrivialExtension R Λ →ₗ[R] R where
  toFun x := x.snd 1; map_add' x y := by simp
  map_smul' r x := by simp [TrivialExtensionDual.scalar_smul_apply]

variable {R Λ}

/-- Definitional unfolding of `TrivialExtension.frobeniusFunctional`. -/
theorem frobeniusFunctional_def : frobeniusFunctional R Λ =
    { toFun := fun x ↦ x.snd 1, map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp [TrivialExtensionDual.scalar_smul_apply] } := rfl

@[simp] theorem frobeniusFunctional_apply (x : TrivialExtension R Λ) :
    frobeniusFunctional R Λ x = x.snd 1 := rfl

/-- On products in `TrivialExtension R Λ`, `frobeniusFunctional` gives the symmetric bilinear
pairing `x.snd y.fst + y.snd x.fst`. -/
theorem frobeniusFunctional_mul (x y : TrivialExtension R Λ) :
    frobeniusFunctional R Λ (x * y) = x.snd y.fst + y.snd x.fst := by simp [add_comm]

/-- `frobeniusFunctional` is symmetric in the factors of a product. -/
theorem frobeniusFunctional_mul_comm (x y : TrivialExtension R Λ) :
    frobeniusFunctional R Λ (x * y) = frobeniusFunctional R Λ (y * x) := by
  rw [frobeniusFunctional_mul, frobeniusFunctional_mul, add_comm]

end Frobenius

section FieldFrobenius

variable (K Λ : Type*) [Field K] [Ring Λ] [Algebra K Λ]

/-- Over any field `K` and any `K`-algebra `Λ`, `frobeniusFunctional K Λ` is a Frobenius
functional. -/
theorem isFrobeniusFunctional_frobeniusFunctional :
    (frobeniusFunctional K Λ).IsFrobeniusFunctional := by
  rw [LinearMap.isFrobeniusFunctional_iff]
  have hleft : ∀ x : TrivialExtension K Λ,
      (∀ y : TrivialExtension K Λ, frobeniusFunctional K Λ (x * y) = 0) → x = 0 := by
    intro x hx; have hsnd : x.snd = 0 := by
      ext b; simpa [frobeniusFunctional_mul] using hx (TrivSqZeroExt.inl b)
    have hfst : x.fst = 0 := (Module.forall_dual_apply_eq_zero_iff K x.fst).mp fun g ↦ by
      simpa [frobeniusFunctional_mul] using hx (TrivSqZeroExt.inr (TrivialExtensionDual.mk g))
    exact TrivSqZeroExt.ext hfst hsnd
  refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩; rw [frobeniusFunctional_mul_comm]; exact hy x

/-- Over any field `K` and any `K`-algebra `Λ`, `frobeniusFunctional K Λ` is a symmetric Frobenius
functional. -/
theorem isSymmetricFrobeniusFunctional_frobeniusFunctional :
    (frobeniusFunctional K Λ).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := isFrobeniusFunctional_frobeniusFunctional K Λ
  apply_mul_comm := frobeniusFunctional_mul_comm

variable [FiniteDimensional K Λ]

/-- **Every finite-dimensional trivial extension over a field is quasi-Frobenius.** -/
theorem isQuasiFrobenius_trivialExtension : Ring.IsQuasiFrobenius (TrivialExtension K Λ) :=
  (isSymmetricFrobeniusFunctional_frobeniusFunctional K Λ).isFrobeniusFunctional.isQuasiFrobenius

/-- **Every finite-dimensional trivial extension over a field is two-sided self-injective.** -/
theorem isSelfInjective_trivialExtension : Ring.IsSelfInjective (TrivialExtension K Λ) :=
  (isQuasiFrobenius_trivialExtension K Λ).toIsSelfInjective

end FieldFrobenius

end TrivialExtension

end TrivialExtensionDef

end RingTheory
