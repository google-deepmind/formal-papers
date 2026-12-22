module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Interval
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.Derivation.Bimodule
public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.Splitting

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivations of Incidence Algebras: Matrix Decomposition, Additive Systems, and Splitting

This module develops the structure and direct-sum decompositions of the derivation Lie algebra
`Der(I(X, R))` (`TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)`) of the incidence algebra
of a locally finite partially ordered set `X` over a commutative ring `R` (specializing immediately
to any field `F`), following Spiegel–O'Donnell (1997) and Krylov–Tuganbaev (2023):

1. **Matrix decomposition with respect to `A = L₁ ⊕ M₁`**:
   For every `d ∈ Der_R(I(X, R))`, we construct its four block operators `derAlpha d : L₁ →ₗ[R] L₁`,
   `derBeta d : M₁ →ₗ[R] M₁`, `derGamma d : M₁ →ₗ[R] L₁`, and `derDelta d : L₁ →ₗ[R] M₁`.
   We prove `derGamma d = 0` (and `derAlpha d = 0` for `R`-linear derivations), show that
   `derAlpha d` is a derivation of `L₁`, `derBeta d` is a derivation of `M₁` (as a non-unital
   algebra), `derDelta d` is a bimodule derivation `TauCeti.BimoduleDerivation R L₁ M₁`, and prove
   the bimodule Leibniz compatibility of `derBeta d` and `derAlpha d` whenever `derDelta d = 0`.
2. **Inner derivations (`In(Der A) = In₀(Der A) ⊕ In₁(Der A)`)**:
   We define `innerDer R X` (`c ↦ (a ↦ a * c - c * a)`, equal to `-TauCeti.innerDerivation R`),
   `innerDerSubmodule` (`In(Der A)`), `innerZeroDerSubmodule` (`In₀(Der A)`), and
   `innerOneDerSubmodule` (`In₁(Der A)`), and prove the internal direct-sum decomposition
   `IsCompl` inside `innerDerSubmodule R X`.
3. **Additive systems and additive derivations (`Der A = In₁(Der A) ⊕ Add A`)**:
   We define `AdditiveCocycle` (`{c_{xy} ∈ R | x < y}` with `c_{xz} + c_{zy} = c_{xy}`),
   `addDerSubmodule` (`Add A`), the `R`-linear isomorphism
   `AdditiveCocycle.toAddDerLinearEquiv : AdditiveCocycle R X ≃ₗ[R] addDerSubmodule R X`,
   and the full direct-sum decomposition `IsCompl (innerOneDerSubmodule R X) (addDerSubmodule R X)`
   (with explicit `R`-linear isomorphism `innerOneAddDerEquiv`), together with a concrete
   non-vacuity witness on `Finset (Fin 2)` over `ℚ`.

## Main declarations

- `IncidenceAlgebra.derAlpha`, `IncidenceAlgebra.derBeta`, `IncidenceAlgebra.derGamma`,
  `IncidenceAlgebra.derDelta`, `IncidenceAlgebra.derGamma_eq_zero`,
  `IncidenceAlgebra.der_eq_matrix_blocks`, `IncidenceAlgebra.derBeta_mem_derivationLieAlgebra`,
  `IncidenceAlgebra.derDeltaBimoduleDerivation`,
  `IncidenceAlgebra.derBeta_smul_left_of_derDelta_eq_zero`,
  `IncidenceAlgebra.derBeta_smul_right_of_derDelta_eq_zero`.
- `IncidenceAlgebra.innerDer`, `IncidenceAlgebra.innerDerSubmodule`,
  `IncidenceAlgebra.innerZeroDerSubmodule`, `IncidenceAlgebra.innerOneDerSubmodule`,
  `IncidenceAlgebra.isCompl_innerZero_innerOne_der`.
- `IncidenceAlgebra.AdditiveCocycle`, `IncidenceAlgebra.addDerSubmodule`,
  `IncidenceAlgebra.AdditiveCocycle.toAddDerLinearEquiv`,
  `IncidenceAlgebra.isCompl_innerOne_addDer`, `IncidenceAlgebra.innerOneAddDerEquiv`.

## References

* Piotr Krylov, Askar Tuganbaev, *Incidence Coalgebras: Automorphisms and Derivations*,
  arXiv:2312.05504 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MulOpposite

namespace IncidenceAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Block Matrix Decomposition of `Der_R(I(X, R))` along `A = L₁ ⊕ M₁` -/

section MatrixBlocks

variable (R X : Type*) [CommRing R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Linear projection `I(X, R) →ₗ[R] diagSubalgebra R X` onto `L₁`. -/
def diagPartLinearMap : IncidenceAlgebra R X →ₗ[R] diagSubalgebra R X where
  toFun f := ⟨diagPart f, diagPart_mem_diagSubalgebra R X f⟩
  map_add' f g := by ext a b _; by_cases h : a = b <;> simp [h]
  map_smul' r f := by ext a b _; by_cases h : a = b <;> simp [h]

@[simp]
theorem coe_diagPartLinearMap (f : IncidenceAlgebra R X) :
    (diagPartLinearMap R X f : IncidenceAlgebra R X) = diagPart f := rfl

/-- Linear projection `I(X, R) →ₗ[R] strictNonUnitalSubalgebra R X` onto `M₁`. -/
def strictPartLinearMap : IncidenceAlgebra R X →ₗ[R] strictNonUnitalSubalgebra R X where
  toFun f := ⟨strictPart f, strictPart_mem_strictNonUnitalSubalgebra f⟩
  map_add' f g := by ext a b _; by_cases h : a = b <;> simp [h]
  map_smul' r f := by ext a b _; by_cases h : a = b <;> simp [h]

@[simp]
theorem coe_strictPartLinearMap (f : IncidenceAlgebra R X) :
    (strictPartLinearMap R X f : IncidenceAlgebra R X) = strictPart f := rfl

/-- Left `L₁`-module structure on `M₁ = strictNonUnitalSubalgebra R X` by left multiplication. -/
instance instLeftModuleStrict :
    Module (diagSubalgebra R X) (strictNonUnitalSubalgebra R X) where
  smul a m := ⟨a.val * m.val, mul_mem_strictNonUnitalSubalgebra_left R X a.val m.property⟩
  one_smul m := Subtype.ext (one_mul m.val)
  mul_smul a b m := Subtype.ext (mul_assoc a.val b.val m.val)
  smul_zero a := Subtype.ext (mul_zero a.val)
  smul_add a m₁ m₂ := Subtype.ext (mul_add a.val m₁.val m₂.val)
  add_smul a₁ a₂ m := Subtype.ext (add_mul a₁.val a₂.val m.val)
  zero_smul m := Subtype.ext (zero_mul m.val)

@[simp]
theorem coe_leftSmul_strict (a : diagSubalgebra R X) (m : strictNonUnitalSubalgebra R X) :
    ((a • m : strictNonUnitalSubalgebra R X) : IncidenceAlgebra R X) = a.val * m.val := rfl

/-- Right `L₁`-module structure on `M₁` (expressed via `(diagSubalgebra R X)ᵐᵒᵖ`) by right
multiplication. -/
instance instRightModuleStrict :
    Module (diagSubalgebra R X)ᵐᵒᵖ (strictNonUnitalSubalgebra R X) where
  smul b m :=
    ⟨m.val * (unop b).val, mul_mem_strictNonUnitalSubalgebra_right R X m.property (unop b).val⟩
  one_smul m := Subtype.ext (mul_one m.val)
  mul_smul b₁ b₂ m := Subtype.ext (mul_assoc m.val (unop b₂).val (unop b₁).val).symm
  smul_zero b := Subtype.ext (zero_mul (unop b).val)
  smul_add b m₁ m₂ := Subtype.ext (add_mul m₁.val m₂.val (unop b).val)
  add_smul b₁ b₂ m := Subtype.ext (mul_add m.val (unop b₁).val (unop b₂).val)
  zero_smul m := Subtype.ext (mul_zero m.val)

@[simp]
theorem coe_rightSmul_strict (b : (diagSubalgebra R X)ᵐᵒᵖ) (m : strictNonUnitalSubalgebra R X) :
    ((b • m : strictNonUnitalSubalgebra R X) : IncidenceAlgebra R X) = m.val * (unop b).val := rfl

/-- Upper-left `(L₁ → L₁)` matrix block `α` of a derivation `d ∈ Der_R(I(X, R))`. -/
def derAlpha (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    diagSubalgebra R X →ₗ[R] diagSubalgebra R X :=
  (diagPartLinearMap R X).comp ((d : Module.End R (IncidenceAlgebra R X)).comp
    (diagSubalgebra R X).toSubmodule.subtype)

/-- Lower-right `(M₁ → M₁)` matrix block `β` of a derivation `d ∈ Der_R(I(X, R))`. -/
def derBeta (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    strictNonUnitalSubalgebra R X →ₗ[R] strictNonUnitalSubalgebra R X :=
  (strictPartLinearMap R X).comp ((d : Module.End R (IncidenceAlgebra R X)).comp
    (strictNonUnitalSubalgebra R X).toSubmodule.subtype)

/-- Upper-right `(M₁ → L₁)` matrix block `γ` of a derivation `d ∈ Der_R(I(X, R))`. -/
def derGamma (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    strictNonUnitalSubalgebra R X →ₗ[R] diagSubalgebra R X :=
  (diagPartLinearMap R X).comp ((d : Module.End R (IncidenceAlgebra R X)).comp
    (strictNonUnitalSubalgebra R X).toSubmodule.subtype)

/-- Lower-left `(L₁ → M₁)` matrix block `δ` of a derivation `d ∈ Der_R(I(X, R))`. -/
def derDelta (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    diagSubalgebra R X →ₗ[R] strictNonUnitalSubalgebra R X :=
  (strictPartLinearMap R X).comp ((d : Module.End R (IncidenceAlgebra R X)).comp
    (diagSubalgebra R X).toSubmodule.subtype)

@[simp]
theorem coe_derAlpha_apply (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X))
    (a : diagSubalgebra R X) :
    (derAlpha R X d a : IncidenceAlgebra R X) =
      diagPart ((d : Module.End R (IncidenceAlgebra R X)) a.val) := rfl

@[simp]
theorem coe_derBeta_apply (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X))
    (m : strictNonUnitalSubalgebra R X) :
    (derBeta R X d m : IncidenceAlgebra R X) =
      strictPart ((d : Module.End R (IncidenceAlgebra R X)) m.val) := rfl

@[simp]
theorem coe_derGamma_apply (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X))
    (m : strictNonUnitalSubalgebra R X) :
    (derGamma R X d m : IncidenceAlgebra R X) =
      diagPart ((d : Module.End R (IncidenceAlgebra R X)) m.val) := rfl

@[simp]
theorem coe_derDelta_apply (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X))
    (a : diagSubalgebra R X) :
    (derDelta R X d a : IncidenceAlgebra R X) =
      strictPart ((d : Module.End R (IncidenceAlgebra R X)) a.val) := rfl

private lemma strictPart_eq_self_of_mem {f : IncidenceAlgebra R X}
    (hf : f ∈ strictNonUnitalSubalgebra R X) : strictPart f = f := by
  ext x y _
  rw [strictPart_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [hf x]
  · simp [hxy]

/-- Every derivation `d ∈ Der_R(I(X, R))` sends each diagonal idempotent `e_z` into `M₁`. -/
theorem der_diagUnit_mem_strictNonUnitalSubalgebra
    (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) (z : X) :
    (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) ∈
      strictNonUnitalSubalgebra R X := by
  intro x
  by_cases hxz : x = z
  · subst hxz
    have hidem : diagUnit R x * diagUnit R x = diagUnit R x := by simp
    have hleib := TauCeti.derivationLieAlgebra.leibniz d (diagUnit R x) (diagUnit R x)
    rw [hidem] at hleib
    have hx := congrArg (fun g : IncidenceAlgebra R X ↦ g x x) hleib
    rw [add_apply, mul_diagUnit_apply, diagUnit_mul_apply] at hx
    simp only [↓reduceIte] at hx
    exact left_eq_add.mp hx
  · have north : diagUnit R x * diagUnit R z = 0 := by simp [hxz]
    have hleib := TauCeti.derivationLieAlgebra.leibniz d (diagUnit R x) (diagUnit R z)
    rw [north, map_zero] at hleib
    have hx := congrArg (fun g : IncidenceAlgebra R X ↦ g x x) hleib
    rw [zero_apply, add_apply, mul_diagUnit_apply, diagUnit_mul_apply] at hx
    simp only [hxz, ↓reduceIte, zero_add] at hx
    exact hx.symm

/-- For `x < y` and `z ∈ X` with `z ≠ x` and `z ≠ y`, `(d e_z)(x, y) = 0`. -/
theorem der_diagUnit_apply_eq_zero_of_ne
    (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X))
    {x y z : X} (hzx : z ≠ x) (hzy : z ≠ y) :
    (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) x y = 0 := by
  have h1 : diagUnit R x * diagUnit R z = 0 := by simp [hzx.symm]
  have hl1 := TauCeti.derivationLieAlgebra.leibniz d (diagUnit R x) (diagUnit R z)
  rw [h1, map_zero] at hl1
  have hmul : (diagUnit R x * (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R z)) *
      diagUnit R y = 0 := by
    have heq : diagUnit R x * (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) =
        -((d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) * diagUnit R z) :=
      eq_neg_of_add_eq_zero_right hl1.symm
    rw [heq, neg_mul, mul_assoc]
    have h2 : diagUnit R z * diagUnit R y = 0 := by simp [hzy]
    rw [h2, mul_zero, neg_zero]
  have heval := congrArg (fun g : IncidenceAlgebra R X ↦ g x y) hmul
  rw [diagUnit_mul_apply_mul_diagUnit, zero_apply] at heval
  simpa using heval

/-- For `x ≠ y`, `(d e_x)(x, y) + (d e_y)(x, y) = 0`. -/
theorem der_diagUnit_add_der_diagUnit_apply
    (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) {x y : X} (hxy : x ≠ y) :
    (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) x y +
      (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R y) x y = 0 := by
  have north : diagUnit R x * diagUnit R y = 0 := by simp [hxy]
  have hl := TauCeti.derivationLieAlgebra.leibniz d (diagUnit R x) (diagUnit R y)
  rw [north, map_zero] at hl
  have heval := congrArg (fun g : IncidenceAlgebra R X ↦ g x y) hl.symm
  rw [add_apply, mul_diagUnit_apply, diagUnit_mul_apply, zero_apply] at heval
  simpa using heval

/-- Every `R`-linear derivation of `I(X, R)` maps every element into `M₁`. -/
theorem der_apply_mem_strictNonUnitalSubalgebra
    (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) (f : IncidenceAlgebra R X) :
    (d : Module.End R (IncidenceAlgebra R X)) f ∈ strictNonUnitalSubalgebra R X := by
  intro x
  have hsandwich : diagUnit R x * f * diagUnit R x = f x x • diagUnit R x := by
    ext a b _
    rw [diagUnit_mul_apply_mul_diagUnit, constSMul_apply, diagUnit_apply, smul_eq_mul]
    split_ifs <;> simp
  have hlhs : ((d : Module.End R (IncidenceAlgebra R X))
      (diagUnit R x * f * diagUnit R x)) x x = 0 := by
    rw [hsandwich, LinearMap.map_smul, constSMul_apply, smul_eq_mul,
      der_diagUnit_mem_strictNonUnitalSubalgebra R X d x x, mul_zero]
  have hrhs := congrArg (fun g : IncidenceAlgebra R X ↦ g x x)
    (by calc
      (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x * f * diagUnit R x)
          = (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x * f) * diagUnit R x +
              (diagUnit R x * f) * (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) :=
            TauCeti.derivationLieAlgebra.leibniz d (diagUnit R x * f) (diagUnit R x)
      _ = ((d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) * f +
            diagUnit R x * (d : Module.End R (IncidenceAlgebra R X)) f) * diagUnit R x +
            (diagUnit R x * f) * (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) := by
            rw [TauCeti.derivationLieAlgebra.leibniz d (diagUnit R x) f])
  rw [hlhs, add_apply, add_mul, add_apply, mul_diagUnit_apply,
    diagUnit_mul_apply_mul_diagUnit] at hrhs
  have hdx := der_diagUnit_mem_strictNonUnitalSubalgebra R X d x x
  have ht1 : ((d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) * f) x x = 0 := by
    simp [mul_apply, hdx]
  have ht3 : ((diagUnit R x * f) *
      (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x)) x x = 0 := by
    simp [mul_apply, hdx]
  simp only [↓reduceIte, and_self, ht1, ht3, zero_add, add_zero] at hrhs
  exact hrhs.symm

/-- Vanishing of the upper-right block: `derGamma d = 0` for every `d ∈ Der_R(I(X, R))`, i.e.,
`M₁` is invariant under every derivation of `I(X, R)`. -/
@[simp]
theorem derGamma_eq_zero (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    derGamma R X d = 0 := by
  ext m a b _
  rw [coe_derGamma_apply, LinearMap.zero_apply, Subalgebra.coe_zero, zero_apply, diagPart_apply]
  by_cases hab : a = b
  · subst hab
    simp [der_apply_mem_strictNonUnitalSubalgebra R X d m.val a]
  · simp [hab]

/-- For `R`-linear derivations of `I(X, R)`, the upper-left block `derAlpha d` also vanishes. -/
@[simp]
theorem derAlpha_eq_zero (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    derAlpha R X d = 0 := by
  ext a x y _
  rw [coe_derAlpha_apply, LinearMap.zero_apply, Subalgebra.coe_zero, zero_apply, diagPart_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [der_apply_mem_strictNonUnitalSubalgebra R X d a.val x]
  · simp [hxy]

theorem der_mem_strictDerivations (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    d ∈ TauCeti.stableDerivations R (strictNonUnitalSubalgebra R X).toSubmodule := by
  rw [TauCeti.mem_stableDerivations]
  intro m _
  exact der_apply_mem_strictNonUnitalSubalgebra R X d m

/-- Lower-triangular block matrix reconstruction: every `d ∈ Der_R(I(X, R))` decomposes as
`f = l + m ↦ α(l) + (δ(l) + β(m))` with `γ = 0`. -/
theorem der_eq_matrix_blocks (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X))
    (f : IncidenceAlgebra R X) :
    (d : Module.End R (IncidenceAlgebra R X)) f =
      (derAlpha R X d (diagPartLinearMap R X f)).val +
        ((derDelta R X d (diagPartLinearMap R X f)).val +
          (derBeta R X d (strictPartLinearMap R X f)).val) := by
  have hf : f = (diagPartLinearMap R X f).val + (strictPartLinearMap R X f).val :=
    (diagPart_add_strictPart f).symm
  conv_lhs => rw [hf, map_add]
  have hd1 := (diagPart_add_strictPart
    ((d : Module.End R (IncidenceAlgebra R X)) (diagPartLinearMap R X f).val)).symm
  have hd2 := (diagPart_add_strictPart
    ((d : Module.End R (IncidenceAlgebra R X)) (strictPartLinearMap R X f).val)).symm
  have hg0 : diagPart
      ((d : Module.End R (IncidenceAlgebra R X)) (strictPartLinearMap R X f).val) = 0 := by
    have := congrArg Subtype.val (LinearMap.congr_fun (derGamma_eq_zero R X d)
      (strictPartLinearMap R X f))
    exact this
  rw [hd1, hd2, hg0, zero_add]
  simp only [coe_derAlpha_apply, coe_derDelta_apply, coe_derBeta_apply, add_assoc]

/-- `derAlpha d` is a derivation of `L₁ = diagSubalgebra R X`. -/
theorem derAlpha_mem_derivationLieAlgebra
    (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    derAlpha R X d ∈ TauCeti.derivationLieAlgebra R (diagSubalgebra R X) := by
  rw [derAlpha_eq_zero]
  exact (TauCeti.derivationLieAlgebra R (diagSubalgebra R X)).zero_mem

/-- `derBeta d` is a derivation of the non-unital algebra `M₁ = strictNonUnitalSubalgebra R X`. -/
theorem derBeta_mem_derivationLieAlgebra
    (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    derBeta R X d ∈ TauCeti.derivationLieAlgebra R (strictNonUnitalSubalgebra R X) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro m₁ m₂
  apply Subtype.ext
  rw [coe_derBeta_apply, NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_mul,
    NonUnitalSubalgebra.coe_mul, NonUnitalSubalgebra.coe_mul, coe_derBeta_apply, coe_derBeta_apply,
    strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
    strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
    strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _)]
  exact TauCeti.derivationLieAlgebra.leibniz d m₁.val m₂.val

/-- `derDelta d` bundled as a `TauCeti.BimoduleDerivation` of `L₁` with values in the
`L₁`-`L₁`-bimodule `M₁`. -/
def derDeltaBimoduleDerivation
    (d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :
    TauCeti.BimoduleDerivation R (diagSubalgebra R X) (strictNonUnitalSubalgebra R X) where
  toLinearMap := derDelta R X d
  map_one_eq_zero' := by
    apply Subtype.ext
    rw [coe_derDelta_apply, Subalgebra.coe_one, NonUnitalSubalgebra.coe_zero,
      TauCeti.derivationLieAlgebra.apply_one_eq_zero]
    ext a b _
    simp
  leibniz' a b := by
    apply Subtype.ext
    rw [coe_derDelta_apply, Subalgebra.coe_mul, NonUnitalSubalgebra.coe_add,
      coe_leftSmul_strict, coe_rightSmul_strict, unop_op, coe_derDelta_apply, coe_derDelta_apply,
      strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
      strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
      strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
      TauCeti.derivationLieAlgebra.leibniz d a.val b.val, add_comm]

/-- Left bimodule Leibniz law: if `derDelta d = 0`, then `β(a • m) = α(a) • m + a • β(m)` for all
`a ∈ L₁` and `m ∈ M₁`. -/
theorem derBeta_smul_left_of_derDelta_eq_zero
    {d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)} (hδ : derDelta R X d = 0)
    (a : diagSubalgebra R X) (m : strictNonUnitalSubalgebra R X) :
    derBeta R X d (a • m) = derAlpha R X d a • m + a • derBeta R X d m := by
  apply Subtype.ext
  have hda : (d : Module.End R (IncidenceAlgebra R X)) a.val =
      (derAlpha R X d a).val := by
    have h := der_eq_matrix_blocks R X d a.val
    have hsp : strictPartLinearMap R X a.val = 0 := by
      apply Subtype.ext; ext x y _
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, a.property x y hxy]
    have hdp : diagPartLinearMap R X a.val = a := by
      apply Subtype.ext; ext x y _
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, a.property x y hxy]
    rw [hdp, hsp, map_zero, hδ, LinearMap.zero_apply] at h
    simpa using h
  rw [coe_derBeta_apply, coe_leftSmul_strict, NonUnitalSubalgebra.coe_add,
    coe_leftSmul_strict, coe_leftSmul_strict, coe_derBeta_apply,
    strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
    strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
    TauCeti.derivationLieAlgebra.leibniz d a.val m.val, hda]

/-- Right bimodule Leibniz law: if `derDelta d = 0`, then `β(m * b) = β(m) * b + m * α(b)` for all
`b ∈ L₁` and `m ∈ M₁`. -/
theorem derBeta_smul_right_of_derDelta_eq_zero
    {d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)} (hδ : derDelta R X d = 0)
    (b : diagSubalgebra R X) (m : strictNonUnitalSubalgebra R X) :
    derBeta R X d (op b • m) = op b • derBeta R X d m + op (derAlpha R X d b) • m := by
  apply Subtype.ext
  have hdb : (d : Module.End R (IncidenceAlgebra R X)) b.val =
      (derAlpha R X d b).val := by
    have h := der_eq_matrix_blocks R X d b.val
    have hsp : strictPartLinearMap R X b.val = 0 := by
      apply Subtype.ext; ext x y _
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, b.property x y hxy]
    have hdp : diagPartLinearMap R X b.val = b := by
      apply Subtype.ext; ext x y _
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, b.property x y hxy]
    rw [hdp, hsp, map_zero, hδ, LinearMap.zero_apply] at h
    simpa using h
  rw [coe_derBeta_apply, coe_rightSmul_strict, unop_op, NonUnitalSubalgebra.coe_add,
    coe_rightSmul_strict, coe_rightSmul_strict, unop_op, unop_op, coe_derBeta_apply,
    strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
    strictPart_eq_self_of_mem R X (der_apply_mem_strictNonUnitalSubalgebra R X d _),
    TauCeti.derivationLieAlgebra.leibniz d m.val b.val, hdb]

end MatrixBlocks

/-! ### 2. Inner Derivations and `In(Der A) = In₀(Der A) ⊕ In₁(Der A)` -/

section InnerDer

variable (R X : Type*) [CommRing R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The inner derivation `d_c(a) = a * c - c * a` of `I(X, R)` determined by `c ∈ I(X, R)`.
Note that `innerDer R X c = -TauCeti.innerDerivation R c = TauCeti.innerDerivation R (-c)`. -/
def innerDer : IncidenceAlgebra R X →ₗ[R]
    TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X) :=
  -(TauCeti.innerDerivation R).toLinearMap

@[simp, grind =]
theorem innerDer_apply (c a : IncidenceAlgebra R X) :
    (innerDer R X c : Module.End R (IncidenceAlgebra R X)) a = a * c - c * a := by
  have hneg : innerDer R X c = -TauCeti.innerDerivation R c := rfl
  rw [hneg]
  simp [TauCeti.coe_innerDerivation, Ring.lie_def, neg_sub]

theorem innerDer_eq_neg_innerDerivation (c : IncidenceAlgebra R X) :
    innerDer R X c = -TauCeti.innerDerivation R c := rfl

/-- The `R`-submodule `In(Der A)` of all inner derivations of `I(X, R)`. -/
def innerDerSubmodule : Submodule R (TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :=
  LinearMap.range (innerDer R X)

/-- The `R`-submodule `In₀(Der A)` of inner derivations determined by elements of `L₁`. -/
def innerZeroDerSubmodule :
    Submodule R (TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :=
  Submodule.map (innerDer R X) (diagSubalgebra R X).toSubmodule

/-- The `R`-submodule `In₁(Der A)` of inner derivations determined by elements of `M₁`. -/
def innerOneDerSubmodule :
    Submodule R (TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) :=
  Submodule.map (innerDer R X) (strictNonUnitalSubalgebra R X).toSubmodule

@[simp, grind =]
theorem mem_innerDerSubmodule
    {d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)} :
    d ∈ innerDerSubmodule R X ↔ ∃ c : IncidenceAlgebra R X, innerDer R X c = d :=
  Iff.rfl

@[simp, grind =]
theorem mem_innerZeroDerSubmodule
    {d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)} :
    d ∈ innerZeroDerSubmodule R X ↔
      ∃ c ∈ diagSubalgebra R X, innerDer R X c = d :=
  Submodule.mem_map

@[simp, grind =]
theorem mem_innerOneDerSubmodule
    {d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)} :
    d ∈ innerOneDerSubmodule R X ↔
      ∃ c ∈ strictNonUnitalSubalgebra R X, innerDer R X c = d :=
  Submodule.mem_map

theorem innerZeroDerSubmodule_le_innerDerSubmodule :
    innerZeroDerSubmodule R X ≤ innerDerSubmodule R X := by
  rintro _ ⟨c, _, rfl⟩
  exact ⟨c, rfl⟩

theorem innerOneDerSubmodule_le_innerDerSubmodule :
    innerOneDerSubmodule R X ≤ innerDerSubmodule R X := by
  rintro _ ⟨c, _, rfl⟩
  exact ⟨c, rfl⟩

/-- An inner derivation determined by `g ∈ M₁` vanishes on all `diagUnit R z` iff `g = 0`. -/
theorem eq_zero_of_mem_strict_of_innerDer_diagUnit_eq_zero
    {g : IncidenceAlgebra R X} (hg : g ∈ strictNonUnitalSubalgebra R X)
    (h : ∀ z : X, (innerDer R X g : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) = 0) :
    g = 0 := by
  ext x y _
  rw [zero_apply]
  by_cases hxy : x = y
  · subst hxy
    exact hg x
  · have hx := congrArg (fun u : IncidenceAlgebra R X ↦ u x y) (h x)
    rw [innerDer_apply, sub_apply, diagUnit_mul_apply, mul_diagUnit_apply, zero_apply] at hx
    simp only [↓reduceIte, Ne.symm hxy, sub_zero] at hx
    exact hx

/-- The submodules `In₀(Der A)` and `In₁(Der A)` have trivial intersection. -/
theorem disjoint_innerZero_innerOne_der :
    Disjoint (innerZeroDerSubmodule R X) (innerOneDerSubmodule R X) := by
  rw [Submodule.disjoint_def]
  rintro d ⟨c₀, hc₀, rfl⟩ ⟨c₁, hc₁, heq⟩
  have hkill : ∀ z : X,
      (innerDer R X c₁ : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) = 0 := by
    intro z
    rw [heq]
    ext a b _
    rw [innerDer_apply, sub_apply, diagUnit_mul_apply, mul_diagUnit_apply, zero_apply]
    by_cases haz : a = z
    · subst haz
      by_cases hab : a = b
      · subst hab; simp
      · simp [Ne.symm hab, hc₀ a b hab]
    · by_cases hbz : b = z
      · subst hbz
        simp [haz, hc₀ a b haz]
      · simp [haz, hbz]
  have hc₁0 : c₁ = 0 := eq_zero_of_mem_strict_of_innerDer_diagUnit_eq_zero R X hc₁ hkill
  rw [← heq, hc₁0, map_zero]

theorem innerZero_sup_innerOne_eq_innerDer :
    innerZeroDerSubmodule R X ⊔ innerOneDerSubmodule R X = innerDerSubmodule R X := by
  apply le_antisymm
  · exact sup_le (innerZeroDerSubmodule_le_innerDerSubmodule R X)
      (innerOneDerSubmodule_le_innerDerSubmodule R X)
  · rintro _ ⟨c, rfl⟩
    have hc : c = diagPart c + strictPart c := (diagPart_add_strictPart c).symm
    rw [hc, map_add]
    exact Submodule.add_mem_sup
      ⟨diagPart c, diagPart_mem_diagSubalgebra R X c, rfl⟩
      ⟨strictPart c, strictPart_mem_strictNonUnitalSubalgebra c, rfl⟩

theorem isCompl_innerZero_innerOne_der :
    IsCompl
      ((innerZeroDerSubmodule R X).comap (innerDerSubmodule R X).subtype)
      ((innerOneDerSubmodule R X).comap (innerDerSubmodule R X).subtype) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro ⟨d, hd⟩ h0 h1
    apply Subtype.ext
    exact Submodule.disjoint_def.mp (disjoint_innerZero_innerOne_der R X) d h0 h1
  · rw [codisjoint_iff_le_sup]
    rintro ⟨d, hd⟩ _
    rw [← innerZero_sup_innerOne_eq_innerDer, Submodule.mem_sup] at hd
    rcases hd with ⟨d₀, hd₀, d₁, hd₁, rfl⟩
    have h0mem := innerZeroDerSubmodule_le_innerDerSubmodule R X hd₀
    have h1mem := innerOneDerSubmodule_le_innerDerSubmodule R X hd₁
    change (⟨d₀, h0mem⟩ : innerDerSubmodule R X) + ⟨d₁, h1mem⟩ ∈ _
    exact Submodule.add_mem_sup hd₀ hd₁

end InnerDer

/-! ### 3. Additive Systems, `Add A`, and `Der A = In₁(Der A) ⊕ Add A` -/

section AdditiveDer

/-- An additive system (1-cocycle) `{c_{xy} ∈ M | x < y}` with values in an additive commutative
group `M`, satisfying `c_{xz} + c_{zy} = c_{xy}` for `x < z < y`. -/
@[ext]
structure AdditiveCocycle (M X : Type*) [AddCommGroup M] [PartialOrder X] where
  /-- Element associated to a strict interval `x < y`. -/
  val : ∀ ⦃x y : X⦄, x < y → M
  /-- Cocycle additivity `c_{xz} + c_{zy} = c_{xy}` for `x < z < y`. -/
  add_lt : ∀ ⦃x z y : X⦄ (hxz : x < z) (hzy : z < y), val hxz + val hzy = val (hxz.trans hzy)

namespace AdditiveCocycle

instance instZero (M X : Type*) [AddCommGroup M] [PartialOrder X] :
    Zero (AdditiveCocycle M X) where
  zero := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ add_zero 0⟩

instance instAdd (M X : Type*) [AddCommGroup M] [PartialOrder X] :
    Add (AdditiveCocycle M X) where
  add c d := ⟨fun _ _ h ↦ c.val h + d.val h, fun _ _ _ h1 h2 ↦ by
    rw [add_add_add_comm, c.add_lt, d.add_lt]⟩

instance instNeg (M X : Type*) [AddCommGroup M] [PartialOrder X] :
    Neg (AdditiveCocycle M X) where
  neg c := ⟨fun _ _ h ↦ -c.val h, fun _ _ _ h1 h2 ↦ by
    rw [← neg_add, c.add_lt]⟩

@[simp]
theorem zero_val {M X : Type*} [AddCommGroup M] [PartialOrder X] {x y : X} (h : x < y) :
    (0 : AdditiveCocycle M X).val h = 0 := rfl

@[simp]
theorem add_val {M X : Type*} [AddCommGroup M] [PartialOrder X] (c d : AdditiveCocycle M X)
    {x y : X} (h : x < y) : (c + d).val h = c.val h + d.val h := rfl

@[simp]
theorem neg_val {M X : Type*} [AddCommGroup M] [PartialOrder X] (c : AdditiveCocycle M X)
    {x y : X} (h : x < y) : (-c).val h = -c.val h := rfl

instance instAddCommGroup (M X : Type*) [AddCommGroup M] [PartialOrder X] :
    AddCommGroup (AdditiveCocycle M X) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule (R M X : Type*) [Semiring R] [AddCommGroup M] [Module R M] [PartialOrder X] :
    Module R (AdditiveCocycle M X) where
  smul r c := ⟨fun _ _ h ↦ r • c.val h, fun _ _ _ h1 h2 ↦ by
    rw [← smul_add, c.add_lt]⟩
  one_smul _ := by ext; exact one_smul _ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul _ _

@[simp]
theorem smul_val {R M X : Type*} [Semiring R] [AddCommGroup M] [Module R M] [PartialOrder X]
    (r : R) (c : AdditiveCocycle M X) {x y : X} (h : x < y) :
    (r • c).val h = r • c.val h := rfl

section EvalLE

variable {M X : Type*} [AddCommGroup M] [PartialOrder X] [DecidableEq X]

/-- Extension of an additive system to all `x ≤ y` by setting `c_{xx} = 0`. -/
def evalLE (c : AdditiveCocycle M X) {x y : X} (h : x ≤ y) : M :=
  if heq : x = y then 0 else c.val (lt_of_le_of_ne h heq)

@[simp]
theorem evalLE_self (c : AdditiveCocycle M X) (x : X) :
    c.evalLE (le_refl x) = 0 := by simp [evalLE]

theorem evalLE_of_lt (c : AdditiveCocycle M X) {x y : X} (h : x < y) :
    c.evalLE h.le = c.val h := by simp [evalLE, h.ne]

theorem evalLE_add (c : AdditiveCocycle M X) {x z y : X} (hxz : x ≤ z) (hzy : z ≤ y) :
    c.evalLE hxz + c.evalLE hzy = c.evalLE (hxz.trans hzy) := by
  rcases eq_or_lt_of_le hxz with rfl | h1 <;> rcases eq_or_lt_of_le hzy with rfl | h2
  · simp
  · simp [evalLE_of_lt, h2]
  · simp [evalLE_of_lt, h1]
  · simp [evalLE_of_lt, h1, h2, h1.trans h2, c.add_lt h1 h2]

@[simp]
theorem evalLE_zero {x y : X} (h : x ≤ y) :
    (0 : AdditiveCocycle M X).evalLE h = 0 := by
  unfold evalLE
  split_ifs <;> rfl

theorem evalLE_add_system (c d : AdditiveCocycle M X) {x y : X} (h : x ≤ y) :
    (c + d).evalLE h = c.evalLE h + d.evalLE h := by
  unfold evalLE
  split_ifs <;> simp

theorem evalLE_smul {R : Type*} [Semiring R] [Module R M] (r : R) (c : AdditiveCocycle M X)
    {x y : X} (h : x ≤ y) :
    (r • c).evalLE h = r • c.evalLE h := by
  unfold evalLE
  split_ifs <;> simp

end EvalLE

end AdditiveCocycle

variable (R X : Type*) [CommRing R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The `R`-submodule `Add A` of additive derivations of `I(X, R)`, i.e., derivations of matrix
form `((0, 0), (0, β))` vanishing on `L₁` and mapping `M₁` into `M₁`. -/
def addDerSubmodule :
    Submodule R (TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)) where
  carrier := {d | (∀ f ∈ diagSubalgebra R X,
      (d : Module.End R (IncidenceAlgebra R X)) f = 0) ∧
    (∀ g ∈ strictNonUnitalSubalgebra R X,
      (d : Module.End R (IncidenceAlgebra R X)) g ∈ strictNonUnitalSubalgebra R X)}
  add_mem' hd₁ hd₂ := ⟨fun f hf ↦ by simp [hd₁.1 f hf, hd₂.1 f hf],
    fun g hg ↦ (strictNonUnitalSubalgebra R X).add_mem (hd₁.2 g hg) (hd₂.2 g hg)⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  smul_mem' r d hd := ⟨fun f hf ↦ by simp [hd.1 f hf],
    fun g hg ↦ (strictNonUnitalSubalgebra R X).toSubmodule.smul_mem r (hd.2 g hg)⟩

@[simp, grind =]
theorem mem_addDerSubmodule
    {d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)} :
    d ∈ addDerSubmodule R X ↔
      (∀ f ∈ diagSubalgebra R X, (d : Module.End R (IncidenceAlgebra R X)) f = 0) ∧
      (∀ g ∈ strictNonUnitalSubalgebra R X,
        (d : Module.End R (IncidenceAlgebra R X)) g ∈ strictNonUnitalSubalgebra R X) :=
  Iff.rfl

/-- Characterization of `Add A`: `d ∈ addDerSubmodule R X` iff `d(e_x) = 0` for all `x ∈ X`. -/
theorem mem_addDerSubmodule_iff_forall_diagUnit
    {d : TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X)} :
    d ∈ addDerSubmodule R X ↔
      ∀ x : X, (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) = 0 := by
  constructor
  · intro hd x
    exact hd.1 (diagUnit R x) (diagUnit_mem_diagSubalgebra R X x)
  · intro hd
    refine ⟨fun f hf ↦ ?_, fun g _ ↦ der_apply_mem_strictNonUnitalSubalgebra R X d g⟩
    ext a b _
    have heq := congrArg (fun u : IncidenceAlgebra R X ↦ u a b)
      (by calc
        diagUnit R a * (d : Module.End R (IncidenceAlgebra R X)) f * diagUnit R b
            = (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R a * f) * diagUnit R b := by
              rw [TauCeti.derivationLieAlgebra.leibniz d (diagUnit R a) f, hd a, zero_mul,
                zero_add]
        _ = (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R a * f * diagUnit R b) := by
              rw [TauCeti.derivationLieAlgebra.leibniz d (diagUnit R a * f) (diagUnit R b),
                hd b, mul_zero, add_zero])
    rw [diagUnit_mul_apply_mul_diagUnit] at heq
    simp only [and_self, ↓reduceIte] at heq
    rw [heq, zero_apply]
    by_cases hab : a = b
    · subst hab
      have hmul : diagUnit R a * f * diagUnit R a = f a a • diagUnit R a := by
        ext s t _
        rw [diagUnit_mul_apply_mul_diagUnit, constSMul_apply, diagUnit_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hmul, LinearMap.map_smul, hd a, smul_zero, zero_apply]
    · have hmul : diagUnit R a * f * diagUnit R b = 0 := by
        ext s t _
        rw [diagUnit_mul_apply_mul_diagUnit]
        simp [hf a b hab]
      rw [hmul, map_zero, zero_apply]

/-- Every inner derivation from `In₀(Der A)` kills `L₁` and hence lies in `Add A`. -/
theorem innerZeroDerSubmodule_le_addDerSubmodule :
    innerZeroDerSubmodule R X ≤ addDerSubmodule R X := by
  rintro _ ⟨c, hc, rfl⟩
  rw [mem_addDerSubmodule_iff_forall_diagUnit]
  intro x
  ext a b _
  rw [innerDer_apply, sub_apply, diagUnit_mul_apply, mul_diagUnit_apply, zero_apply]
  by_cases hax : a = x
  · subst hax
    by_cases hab : a = b
    · subst hab; simp
    · simp [Ne.symm hab, hc a b hab]
  · by_cases hbx : b = x
    · subst hbx
      simp [hax, hc a b hax]
    · simp [hax, hbx]

section AddCocycleEquiv

variable {R X}

omit [LocallyFiniteOrder X] in
/-- Underlying function of the additive derivation associated to an additive system `c`. -/
noncomputable def AdditiveCocycle.derFun (c : AdditiveCocycle R X)
    (f : IncidenceAlgebra R X) : IncidenceAlgebra R X where
  toFun a b := @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) (fun hab ↦ c.evalLE hab * f a b)
    (fun _ ↦ 0)
  eq_zero_of_not_le' _ _ h := dite_eq_right_of_eq_false (eq_false h)

omit [LocallyFiniteOrder X] in
theorem AdditiveCocycle.derFun_apply (c : AdditiveCocycle R X)
    (f : IncidenceAlgebra R X) {a b : X} (hab : a ≤ b) :
    c.derFun f a b = c.evalLE hab * f a b := by
  change @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) _ _ = c.evalLE hab * f a b
  exact dite_eq_left_of_eq_true (eq_true hab)

/-- Underlying `R`-linear endomorphism of `I(X, R)` associated to an additive system `c`. -/
noncomputable def AdditiveCocycle.derLinearMap (c : AdditiveCocycle R X) :
    Module.End R (IncidenceAlgebra R X) where
  toFun := c.derFun
  map_add' f g := by
    ext a b hab
    rw [c.derFun_apply _ hab, add_apply, add_apply, c.derFun_apply _ hab, c.derFun_apply _ hab,
      mul_add]
  map_smul' r f := by
    ext a b hab
    rw [c.derFun_apply _ hab, constSMul_apply, RingHom.id_apply, constSMul_apply,
      c.derFun_apply _ hab, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem AdditiveCocycle.derLinearMap_mem_derivationLieAlgebra (c : AdditiveCocycle R X) :
    c.derLinearMap ∈ TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro f g
  ext a b hab
  change c.derFun (f * g) a b = (c.derFun f * g + f * c.derFun g) a b
  rw [c.derFun_apply _ hab, mul_apply, add_apply, mul_apply, mul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨haz, hzb⟩ := mem_Icc.mp hz
  rw [c.derFun_apply _ haz, c.derFun_apply _ hzb, ← c.evalLE_add haz hzb]
  ring

/-- Construct a derivation of `I(X, R)` from an additive system `c`. -/
noncomputable def AdditiveCocycle.toDerivation (c : AdditiveCocycle R X) :
    TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X) :=
  ⟨c.derLinearMap, c.derLinearMap_mem_derivationLieAlgebra⟩

@[simp, grind =]
theorem AdditiveCocycle.toDerivation_apply (c : AdditiveCocycle R X)
    (f : IncidenceAlgebra R X) {a b : X} (hab : a ≤ b) :
    (c.toDerivation : Module.End R (IncidenceAlgebra R X)) f a b = c.evalLE hab * f a b :=
  c.derFun_apply f hab

end AddCocycleEquiv

theorem AdditiveCocycle.toDerivation_mem_addDerSubmodule (c : AdditiveCocycle R X) :
    c.toDerivation ∈ addDerSubmodule R X := by
  rw [mem_addDerSubmodule_iff_forall_diagUnit]
  intro x
  ext a b hab
  rw [c.toDerivation_apply _ hab, zero_apply, diagUnit_apply]
  by_cases h : a = x ∧ b = x
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

/-- Extract the additive system `{d(e_{xy})(x, y) | x < y}` from `d ∈ addDerSubmodule R X`. -/
noncomputable def addDerToSystem (d : addDerSubmodule R X) : AdditiveCocycle R X where
  val x y _ :=
    ((d.val : Module.End R (IncidenceAlgebra R X))
      (@matrixUnit R X _ _ _ _ (Classical.decRel _) x y)) x y
  add_lt x z y hxz hzy := by
    let : DecidableLE X := Classical.decRel _
    have hmul : matrixUnit R x z * matrixUnit R z y = matrixUnit R x y :=
      matrixUnit_mul_matrixUnit_of_le hxz.le hzy.le
    have hleib := TauCeti.derivationLieAlgebra.leibniz d.val (matrixUnit R x z) (matrixUnit R z y)
    rw [hmul] at hleib
    have heval := congrArg (fun u : IncidenceAlgebra R X ↦ u x y) hleib.symm
    rw [add_apply, mul_apply, mul_apply] at heval
    have hsum1 : ∑ w ∈ Icc x y,
        ((d.val : Module.End R (IncidenceAlgebra R X)) (matrixUnit R x z)) x w *
          matrixUnit R z y w y =
        ((d.val : Module.End R (IncidenceAlgebra R X)) (matrixUnit R x z)) x z := by
      rw [Finset.sum_eq_single z]
      · simp [hzy.le]
      · intro w _ hwz
        simp [hwz]
      · intro hnot
        exact (hnot (mem_Icc.mpr ⟨hxz.le, hzy.le⟩)).elim
    have hsum2 : ∑ w ∈ Icc x y,
        matrixUnit R x z x w *
          ((d.val : Module.End R (IncidenceAlgebra R X)) (matrixUnit R z y)) w y =
        ((d.val : Module.End R (IncidenceAlgebra R X)) (matrixUnit R z y)) z y := by
      rw [Finset.sum_eq_single z]
      · simp [hxz.le]
      · intro w _ hwz
        simp [hwz]
      · intro hnot
        exact (hnot (mem_Icc.mpr ⟨hxz.le, hzy.le⟩)).elim
    rw [hsum1, hsum2] at heval
    exact heval

private lemma addDerToSystem_val (d : addDerSubmodule R X) {x y : X} (hxy : x < y) :
    (addDerToSystem R X d).val hxy =
      ((d.val : Module.End R (IncidenceAlgebra R X))
        (@matrixUnit R X _ _ _ _ (Classical.decRel _) x y)) x y := rfl

/-- `R`-linear isomorphism between `AdditiveCocycle R X` and `Add A`. -/
noncomputable def AdditiveCocycle.toAddDerLinearEquiv :
    AdditiveCocycle R X ≃ₗ[R] addDerSubmodule R X where
  toFun c := ⟨c.toDerivation, c.toDerivation_mem_addDerSubmodule R X⟩
  invFun d := addDerToSystem R X d
  left_inv c := by
    let : DecidableLE X := Classical.decRel _
    ext x y hxy
    rw [addDerToSystem_val, c.toDerivation_apply _ hxy.le, c.evalLE_of_lt hxy, matrixUnit_apply]
    simp [hxy.le]
  right_inv d := by
    let : DecidableLE X := Classical.decRel _
    apply Subtype.ext
    ext f a b hab
    change ((addDerToSystem R X d).toDerivation :
      Module.End R (IncidenceAlgebra R X)) f a b =
      (d.val : Module.End R (IncidenceAlgebra R X)) f a b
    rw [(addDerToSystem R X d).toDerivation_apply f hab]
    have hd_unit := (mem_addDerSubmodule_iff_forall_diagUnit R X).mp d.property
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp only [AdditiveCocycle.evalLE_self, zero_mul]
      exact (der_apply_mem_strictNonUnitalSubalgebra R X d.val f a).symm
    · rw [(addDerToSystem R X d).evalLE_of_lt hlt, addDerToSystem_val]
      have hd := congrArg (fun u : IncidenceAlgebra R X ↦ u a b)
        (by calc
          diagUnit R a * (d.val : Module.End R (IncidenceAlgebra R X)) f * diagUnit R b
              = (d.val : Module.End R (IncidenceAlgebra R X)) (diagUnit R a * f) * diagUnit R b :=
                by rw [TauCeti.derivationLieAlgebra.leibniz d.val (diagUnit R a) f, hd_unit a,
                  zero_mul, zero_add]
          _ = (d.val : Module.End R (IncidenceAlgebra R X)) (diagUnit R a * f * diagUnit R b) := by
                rw [TauCeti.derivationLieAlgebra.leibniz d.val (diagUnit R a * f) (diagUnit R b),
                  hd_unit b, mul_zero, add_zero])
      rw [diagUnit_mul_apply_mul_diagUnit] at hd
      simp only [and_self, ↓reduceIte] at hd
      rw [hd, diagUnit_mul_eq_smul_matrixUnit, LinearMap.map_smul, constSMul_apply, smul_eq_mul]
      exact mul_comm _ _
  map_add' c₁ c₂ := by
    apply Subtype.ext
    ext f a b hab
    change ((c₁ + c₂).toDerivation : Module.End R (IncidenceAlgebra R X)) f a b =
      (c₁.toDerivation : Module.End R (IncidenceAlgebra R X)) f a b +
        (c₂.toDerivation : Module.End R (IncidenceAlgebra R X)) f a b
    rw [(c₁ + c₂).toDerivation_apply f hab, c₁.toDerivation_apply f hab,
      c₂.toDerivation_apply f hab, AdditiveCocycle.evalLE_add_system, add_mul]
  map_smul' r c := by
    apply Subtype.ext
    ext f a b hab
    change ((r • c).toDerivation : Module.End R (IncidenceAlgebra R X)) f a b =
      r • (c.toDerivation : Module.End R (IncidenceAlgebra R X)) f a b
    rw [(r • c).toDerivation_apply f hab, c.toDerivation_apply f hab,
      AdditiveCocycle.evalLE_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Direct-sum decomposition `Der A = In₁(Der A) ⊕ Add A`. -/
theorem isCompl_innerOne_addDer :
    IsCompl (innerOneDerSubmodule R X) (addDerSubmodule R X) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro d ⟨g, hg, rfl⟩ hadd
    have hkill := (mem_addDerSubmodule_iff_forall_diagUnit R X).mp hadd
    have hg0 : g = 0 := eq_zero_of_mem_strict_of_innerDer_diagUnit_eq_zero R X hg hkill
    rw [hg0, map_zero]
  · rw [codisjoint_iff_le_sup]
    intro d _
    let g : IncidenceAlgebra R X :=
      ⟨fun x y ↦ if x = y then 0 else
        (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) x y,
       fun x y hnot ↦ by
         split_ifs
         · rfl
         · exact apply_eq_zero_of_not_le hnot _⟩
    have hg_apply (x y : X) : g x y = if x = y then 0 else
        (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R x) x y := rfl
    have hg_mem : g ∈ strictNonUnitalSubalgebra R X := fun x ↦ by simp [hg_apply]
    have hdg_unit : ∀ z : X,
        (innerDer R X g : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) =
          (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) := by
      intro z
      ext x y _
      rw [innerDer_apply, sub_apply, diagUnit_mul_apply, mul_diagUnit_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [der_diagUnit_mem_strictNonUnitalSubalgebra R X d z x]
        by_cases hxz : x = z
        · subst hxz; simp [hg_apply]
        · simp [hxz]
      · by_cases hxz : x = z
        · subst hxz
          have hyz : y ≠ x := Ne.symm hxy
          simp [hg_apply, hxy, hyz]
        · by_cases hyz : y = z
          · subst hyz
            simp only [hxz, ↓reduceIte, zero_sub, hg_apply]
            have hsum := der_diagUnit_add_der_diagUnit_apply R X d hxy
            exact neg_eq_of_add_eq_zero_right hsum
          · simp only [hxz, hyz, ↓reduceIte, sub_self]
            exact (der_diagUnit_apply_eq_zero_of_ne R X d (Ne.symm hxz) (Ne.symm hyz)).symm
    have hdiff : d - innerDer R X g ∈ addDerSubmodule R X := by
      rw [mem_addDerSubmodule_iff_forall_diagUnit]
      intro z
      change (d : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) -
        (innerDer R X g : Module.End R (IncidenceAlgebra R X)) (diagUnit R z) = 0
      rw [hdg_unit z, sub_self]
    have hsum : innerDer R X g + (d - innerDer R X g) = d := add_sub_cancel _ _
    rw [← hsum]
    exact Submodule.add_mem_sup ⟨g, hg_mem, rfl⟩ hdiff

/-- Explicit `R`-linear isomorphism `(In₁(Der A) × Add A) ≃ₗ[R] Der(I(X, R))`. -/
noncomputable def innerOneAddDerEquiv :
    (innerOneDerSubmodule R X × addDerSubmodule R X) ≃ₗ[R]
      TauCeti.derivationLieAlgebra R (IncidenceAlgebra R X) :=
  Submodule.prodEquivOfIsCompl (innerOneDerSubmodule R X) (addDerSubmodule R X)
    (isCompl_innerOne_addDer R X)

end AdditiveDer

/-! ### 4. Concrete Non-Vacuity Witness on `Finset (Fin 2)` over `ℚ` -/

section Witness

/-- Non-vacuity witness on the 4-element Boolean diamond `Finset (Fin 2)` over `ℚ`:
both `innerOneDerSubmodule` and `addDerSubmodule` are nontrivial, and their sum is direct. -/
theorem fin2_derivation_witness :
    Nontrivial (innerOneDerSubmodule ℚ (Finset (Fin 2))) ∧
    Nontrivial (addDerSubmodule ℚ (Finset (Fin 2))) := by
  refine ⟨?_, ?_⟩
  · let g : IncidenceAlgebra ℚ (Finset (Fin 2)) := matrixUnit ℚ ∅ {0}
    have hg : g ∈ strictNonUnitalSubalgebra ℚ (Finset (Fin 2)) := by
      intro x
      simp only [g, matrixUnit_apply]
      split_ifs with h
      · exfalso
        exact absurd (h.1.symm.trans h.2.1) (by decide)
      · rfl
    refine ⟨0, ⟨innerDer ℚ (Finset (Fin 2)) g, ⟨g, hg, rfl⟩⟩, ?_⟩
    intro heq
    have hval := congrArg (fun d : innerOneDerSubmodule ℚ (Finset (Fin 2)) ↦
      (d.val : Module.End ℚ (IncidenceAlgebra ℚ (Finset (Fin 2))))
        (diagUnit ℚ ∅) ∅ {0}) heq
    change (0 : ℚ) =
      (innerDer ℚ (Finset (Fin 2)) g :
        Module.End ℚ (IncidenceAlgebra ℚ (Finset (Fin 2)))) (diagUnit ℚ ∅) ∅ {0} at hval
    rw [innerDer_apply, sub_apply, diagUnit_mul_apply, mul_diagUnit_apply] at hval
    have hne : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    simp [hne, g, matrixUnit_apply] at hval
  · let c : AdditiveCocycle ℚ (Finset (Fin 2)) :=
      { val := fun s t _ ↦ (#t : ℚ) - (#s : ℚ)
        add_lt := fun s z t _ _ ↦ by ring }
    refine ⟨0, AdditiveCocycle.toAddDerLinearEquiv ℚ (Finset (Fin 2)) c, ?_⟩
    intro heq
    have hc : (0 : AdditiveCocycle ℚ (Finset (Fin 2))) = c :=
      (AdditiveCocycle.toAddDerLinearEquiv ℚ (Finset (Fin 2))).injective
        ((map_zero (AdditiveCocycle.toAddDerLinearEquiv ℚ (Finset (Fin 2)))).trans heq)
    have hlt : (∅ : Finset (Fin 2)) < {0} := by decide
    have hv := congrArg (fun d : AdditiveCocycle ℚ (Finset (Fin 2)) ↦ d.val hlt) hc
    change (0 : ℚ) = (#({0} : Finset (Fin 2)) : ℚ) - (#(∅ : Finset (Fin 2)) : ℚ) at hv
    norm_num at hv

end Witness

end IncidenceAlgebra
