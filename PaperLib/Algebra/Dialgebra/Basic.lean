module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dialgebras: Basic Definitions and Constructions

This file introduces the basic algebraic framework for (non-associative) dialgebras over a
commutative ring `R`: additive groups equipped with two bilinear operations `dashv` (`⊣`) and
`vdash` (`⊢`), morphisms, equivalences, derivations, subalgebras, ideals, quotients, the
annihilator ideal, the lower power filtration, nilpotency, and standard examples (`NullDialgebra`,
`LeftUnitVdash`).

## References
* J.-L. Loday, *Dialgebras*, in *Dialgebras and Related Operads*, Lecture Notes in Mathematics 1763,
  Springer (2001).
-/

@[expose] public section

universe u v w w₁

/-- An additive commutative group equipped with two biadditive operations `dashv` and `vdash`. -/
@[ext] class DialgebraRing (A : Type*) extends AddCommGroup A where
  /-- The left-pointing product `x ⊣ y`. -/
  dashv : A → A → A
  /-- The right-pointing product `x ⊢ y`. -/
  vdash : A → A → A
  /-- Left distributivity of `dashv` over addition. -/
  add_dashv : ∀ x y z : A, dashv (x + y) z = dashv x z + dashv y z
  /-- Right distributivity of `dashv` over addition. -/
  dashv_add : ∀ x y z : A, dashv x (y + z) = dashv x y + dashv x z
  /-- Left distributivity of `vdash` over addition. -/
  add_vdash : ∀ x y z : A, vdash (x + y) z = vdash x z + vdash y z
  /-- Right distributivity of `vdash` over addition. -/
  vdash_add : ∀ x y z : A, vdash x (y + z) = vdash x y + vdash x z

namespace DialgebraRing

variable {A : Type*} [DialgebraRing A]

@[simp, grind =] theorem zero_dashv (x : A) : dashv (0 : A) x = 0 := by
  have h : dashv (0 : A) x + dashv (0 : A) x = dashv (0 : A) x + 0 := by
    rw [← add_dashv, zero_add, add_zero]
  exact add_left_cancel h

@[simp, grind =] theorem dashv_zero (x : A) : dashv x (0 : A) = 0 := by
  have h : dashv x (0 : A) + dashv x (0 : A) = dashv x (0 : A) + 0 := by
    rw [← dashv_add, zero_add, add_zero]
  exact add_left_cancel h

@[simp, grind =] theorem zero_vdash (x : A) : vdash (0 : A) x = 0 := by
  have h : vdash (0 : A) x + vdash (0 : A) x = vdash (0 : A) x + 0 := by
    rw [← add_vdash, zero_add, add_zero]
  exact add_left_cancel h

@[simp, grind =] theorem vdash_zero (x : A) : vdash x (0 : A) = 0 := by
  have h : vdash x (0 : A) + vdash x (0 : A) = vdash x (0 : A) + 0 := by
    rw [← vdash_add, zero_add, add_zero]
  exact add_left_cancel h

@[simp, grind =] theorem neg_dashv (x y : A) : dashv (-x) y = -dashv x y := by
  apply add_right_cancel (b := dashv x y)
  rw [← add_dashv, neg_add_cancel, zero_dashv, neg_add_cancel]

@[simp, grind =] theorem dashv_neg (x y : A) : dashv x (-y) = -dashv x y := by
  apply add_right_cancel (b := dashv x y)
  rw [← dashv_add, neg_add_cancel, dashv_zero, neg_add_cancel]

@[simp, grind =] theorem neg_vdash (x y : A) : vdash (-x) y = -vdash x y := by
  apply add_right_cancel (b := vdash x y)
  rw [← add_vdash, neg_add_cancel, zero_vdash, neg_add_cancel]

@[simp, grind =] theorem vdash_neg (x y : A) : vdash x (-y) = -vdash x y := by
  apply add_right_cancel (b := vdash x y)
  rw [← vdash_add, neg_add_cancel, vdash_zero, neg_add_cancel]

end DialgebraRing

instance Prod.instDialgebraRing {A B : Type*} [DialgebraRing A] [DialgebraRing B] :
    DialgebraRing (A × B) where
  dashv x y := (DialgebraRing.dashv x.1 y.1, DialgebraRing.dashv x.2 y.2)
  vdash x y := (DialgebraRing.vdash x.1 y.1, DialgebraRing.vdash x.2 y.2)
  add_dashv _ _ _ := Prod.ext (DialgebraRing.add_dashv _ _ _) (DialgebraRing.add_dashv _ _ _)
  dashv_add _ _ _ := Prod.ext (DialgebraRing.dashv_add _ _ _) (DialgebraRing.dashv_add _ _ _)
  add_vdash _ _ _ := Prod.ext (DialgebraRing.add_vdash _ _ _) (DialgebraRing.add_vdash _ _ _)
  vdash_add _ _ _ := Prod.ext (DialgebraRing.vdash_add _ _ _) (DialgebraRing.vdash_add _ _ _)

/-- A module structure over a commutative ring `R` compatible with `dashv` and `vdash`. -/
@[ext] class DialgebraModule (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A]
    extends Module R A where
  /-- Left scalar compatibility for `dashv`. -/
  smul_dashv : ∀ (r : R) (x y : A),
    DialgebraRing.dashv (r • x) y = r • DialgebraRing.dashv x y
  /-- Right scalar compatibility for `dashv`. -/
  dashv_smul : ∀ (r : R) (x y : A),
    DialgebraRing.dashv x (r • y) = r • DialgebraRing.dashv x y
  /-- Left scalar compatibility for `vdash`. -/
  smul_vdash : ∀ (r : R) (x y : A),
    DialgebraRing.vdash (r • x) y = r • DialgebraRing.vdash x y
  /-- Right scalar compatibility for `vdash`. -/
  vdash_smul : ∀ (r : R) (x y : A),
    DialgebraRing.vdash x (r • y) = r • DialgebraRing.vdash x y

attribute [simp] DialgebraModule.smul_dashv DialgebraModule.dashv_smul
  DialgebraModule.smul_vdash DialgebraModule.vdash_smul

namespace DialgebraModule

variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- The `R`-bilinear map corresponding to `DialgebraRing.dashv`. -/
def dashvMap : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R DialgebraRing.dashv DialgebraRing.add_dashv DialgebraModule.smul_dashv
    DialgebraRing.dashv_add DialgebraModule.dashv_smul

/-- The `R`-bilinear map corresponding to `DialgebraRing.vdash`. -/
def vdashMap : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R DialgebraRing.vdash DialgebraRing.add_vdash DialgebraModule.smul_vdash
    DialgebraRing.vdash_add DialgebraModule.vdash_smul

end DialgebraModule

open DialgebraModule in
instance Prod.instDialgebraModule {R A B : Type*} [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B] : DialgebraModule R (A × B) where
  smul_dashv r x y := Prod.ext (smul_dashv r x.1 y.1) (smul_dashv r x.2 y.2)
  dashv_smul r x y := Prod.ext (dashv_smul r x.1 y.1) (dashv_smul r x.2 y.2)
  smul_vdash r x y := Prod.ext (smul_vdash r x.1 y.1) (smul_vdash r x.2 y.2)
  vdash_smul r x y := Prod.ext (vdash_smul r x.1 y.1) (vdash_smul r x.2 y.2)

/-- Type synonym equipping an additive group or module with trivial `dashv` and `vdash`
operations. -/
def NullDialgebra (A : Type v) : Type v := A

namespace NullDialgebra

/-- Wraps an element of `A` as an element of `NullDialgebra A`. -/
def of {A : Type v} (x : A) : NullDialgebra A := x

/-- Unwraps an element of `NullDialgebra A` back into `A`. -/
def toInner {A : Type v} (x : NullDialgebra A) : A := x

@[simp] theorem toInner_of {A : Type v} (x : A) : toInner (of x) = x := rfl

@[simp] theorem of_toInner {A : Type v} (x : NullDialgebra A) : of (toInner x) = x := rfl

instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (NullDialgebra A) :=
  ‹Nontrivial A›

instance instDialgebraRing {A : Type v} [AddCommGroup A] : DialgebraRing (NullDialgebra A) where
  toAddCommGroup := ‹AddCommGroup A›
  dashv _ _ := (0 : A)
  vdash _ _ := (0 : A)
  add_dashv _ _ _ := (add_zero (0 : A)).symm
  dashv_add _ _ _ := (add_zero (0 : A)).symm
  add_vdash _ _ _ := (add_zero (0 : A)).symm
  vdash_add _ _ _ := (add_zero (0 : A)).symm

@[simp] theorem dashv_eq_zero {A : Type v} [AddCommGroup A] (x y : NullDialgebra A) :
    DialgebraRing.dashv x y = 0 := rfl

@[simp] theorem vdash_eq_zero {A : Type v} [AddCommGroup A] (x y : NullDialgebra A) :
    DialgebraRing.vdash x y = 0 := rfl

instance instDialgebraModule {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A]
    [Module R A] : DialgebraModule R (NullDialgebra A) where
  toModule := ‹Module R A›
  smul_dashv r _ _ := show (0 : A) = r • (0 : A) from (smul_zero r).symm
  dashv_smul r _ _ := show (0 : A) = r • (0 : A) from (smul_zero r).symm
  smul_vdash r _ _ := show (0 : A) = r • (0 : A) from (smul_zero r).symm
  vdash_smul r _ _ := show (0 : A) = r • (0 : A) from (smul_zero r).symm

end NullDialgebra

/-- An `R`-linear map between dialgebras preserving both `dashv` and `vdash`. -/
structure DialgebraHom (R : Type u) (A : Type v) (B : Type w) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B] extends A →ₗ[R] B where
  /-- Preservation of `dashv`. -/
  map_dashv' : ∀ x y : A,
    toFun (DialgebraRing.dashv x y) = DialgebraRing.dashv (toFun x) (toFun y)
  /-- Preservation of `vdash`. -/
  map_vdash' : ∀ x y : A,
    toFun (DialgebraRing.vdash x y) = DialgebraRing.vdash (toFun x) (toFun y)

namespace DialgebraHom

variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
variable [DialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
variable [DialgebraRing C] [DialgebraModule R C]

attribute [coe] DialgebraHom.toLinearMap

instance instCoeToLinearMap : CoeOut (DialgebraHom R A B) (A →ₗ[R] B) :=
  ⟨DialgebraHom.toLinearMap⟩

instance instFunLike : FunLike (DialgebraHom R A B) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (DialgebraHom R A B) R A B where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp, norm_cast] theorem coe_toLinearMap (f : DialgebraHom R A B) :
    ⇑(f : A →ₗ[R] B) = f := rfl

@[simp, grind =] theorem map_dashv (f : DialgebraHom R A B) (x y : A) :
    f (DialgebraRing.dashv x y) = DialgebraRing.dashv (f x) (f y) :=
  f.map_dashv' x y

@[simp, grind =] theorem map_vdash (f : DialgebraHom R A B) (x y : A) :
    f (DialgebraRing.vdash x y) = DialgebraRing.vdash (f x) (f y) :=
  f.map_vdash' x y

@[ext] theorem ext {f g : DialgebraHom R A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Composition of dialgebra homomorphisms. -/
def comp (f : DialgebraHom R B C) (g : DialgebraHom R A B) : DialgebraHom R A C :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

end DialgebraHom

/-- An `R`-linear equivalence between dialgebras preserving both `dashv` and `vdash`. -/
structure DialgebraEquiv (R : Type u) (A : Type v) (B : Type w) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B] extends A ≃ₗ[R] B where
  /-- Preservation of `dashv`. -/
  map_dashv' : ∀ x y : A,
    toFun (DialgebraRing.dashv x y) = DialgebraRing.dashv (toFun x) (toFun y)
  /-- Preservation of `vdash`. -/
  map_vdash' : ∀ x y : A,
    toFun (DialgebraRing.vdash x y) = DialgebraRing.vdash (toFun x) (toFun y)

namespace DialgebraEquiv

variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
variable [DialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
variable [DialgebraRing C] [DialgebraModule R C]

attribute [coe] DialgebraEquiv.toLinearEquiv

instance instCoeToLinearEquiv : CoeOut (DialgebraEquiv R A B) (A ≃ₗ[R] B) :=
  ⟨DialgebraEquiv.toLinearEquiv⟩

instance instEquivLike : EquivLike (DialgebraEquiv R A B) A B where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂
    congr
    exact DFunLike.coe_injective h₁

instance instLinearEquivClass : LinearEquivClass (DialgebraEquiv R A B) R A B where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp, norm_cast] theorem coe_toLinearEquiv (e : DialgebraEquiv R A B) :
    ⇑(e : A ≃ₗ[R] B) = e := rfl

@[simp, grind =] theorem map_dashv (e : DialgebraEquiv R A B) (x y : A) :
    e (DialgebraRing.dashv x y) = DialgebraRing.dashv (e x) (e y) :=
  e.map_dashv' x y

@[simp, grind =] theorem map_vdash (e : DialgebraEquiv R A B) (x y : A) :
    e (DialgebraRing.vdash x y) = DialgebraRing.vdash (e x) (e y) :=
  e.map_vdash' x y

@[ext] theorem ext {e₁ e₂ : DialgebraEquiv R A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The inverse of a dialgebra equivalence. -/
@[symm] def symm (e : DialgebraEquiv R A B) : DialgebraEquiv R B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_dashv' x y := e.toLinearEquiv.injective <| by
    have ha (z : B) : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    change e (e.toLinearEquiv.symm (DialgebraRing.dashv x y)) =
      e (DialgebraRing.dashv (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [ha, map_dashv, ha, ha]
  map_vdash' x y := e.toLinearEquiv.injective <| by
    have ha (z : B) : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    change e (e.toLinearEquiv.symm (DialgebraRing.vdash x y)) =
      e (DialgebraRing.vdash (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [ha, map_vdash, ha, ha]

@[simp] theorem symm_apply_apply (e : DialgebraEquiv R A B) (x : A) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : DialgebraEquiv R A B) (x : B) : e (e.symm x) = x :=
  e.toLinearEquiv.apply_symm_apply x

/-- Composition of dialgebra equivalences. -/
@[trans] def trans (e₁ : DialgebraEquiv R A B) (e₂ : DialgebraEquiv R B C) :
    DialgebraEquiv R A C :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp] theorem trans_apply (e₁ : DialgebraEquiv R A B) (e₂ : DialgebraEquiv R B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end DialgebraEquiv

/-- The automorphism group of a dialgebra `A` over `R`. -/
abbrev DialgebraAut (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] := DialgebraEquiv R A A

namespace DialgebraAut

variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]

instance instGroup : Group (DialgebraAut R A) where
  mul φ ψ := ψ.trans φ
  one := ⟨LinearEquiv.refl R A, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  inv φ := φ.symm
  mul_assoc _ _ _ := DialgebraEquiv.ext fun _ ↦ rfl
  one_mul _ := DialgebraEquiv.ext fun _ ↦ rfl
  mul_one _ := DialgebraEquiv.ext fun _ ↦ rfl
  inv_mul_cancel φ := DialgebraEquiv.ext fun x ↦ φ.symm_apply_apply x

@[simp, grind =] theorem mul_apply (φ ψ : DialgebraEquiv R A A) (x : A) :
    (φ * ψ) x = φ (ψ x) := rfl

end DialgebraAut

/-- An `R`-linear derivation of a dialgebra `A`, satisfying the Leibniz rule for both `dashv`
and `vdash`. -/
structure DialgebraDerivation (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] extends A →ₗ[R] A where
  /-- Leibniz rule for `dashv`. -/
  map_dashv' : ∀ x y : A,
    toFun (DialgebraRing.dashv x y) =
      DialgebraRing.dashv (toFun x) y + DialgebraRing.dashv x (toFun y)
  /-- Leibniz rule for `vdash`. -/
  map_vdash' : ∀ x y : A,
    toFun (DialgebraRing.vdash x y) =
      DialgebraRing.vdash (toFun x) y + DialgebraRing.vdash x (toFun y)

namespace DialgebraDerivation

variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]

attribute [coe] DialgebraDerivation.toLinearMap

instance instCoeToLinearMap : CoeOut (DialgebraDerivation R A) (A →ₗ[R] A) :=
  ⟨DialgebraDerivation.toLinearMap⟩

instance instFunLike : FunLike (DialgebraDerivation R A) A A where
  coe d := d.toLinearMap
  coe_injective d₁ d₂ h := by
    cases d₁; cases d₂
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (DialgebraDerivation R A) R A A where
  map_add d x y := d.toLinearMap.map_add x y
  map_smulₛₗ d r x := d.toLinearMap.map_smul r x

@[simp, norm_cast] theorem coe_toLinearMap (d : DialgebraDerivation R A) :
    ⇑(d : A →ₗ[R] A) = d := rfl

@[simp, grind =] theorem map_dashv (d : DialgebraDerivation R A) (x y : A) :
    d (DialgebraRing.dashv x y) = DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y) :=
  d.map_dashv' x y

@[simp, grind =] theorem map_vdash (d : DialgebraDerivation R A) (x y : A) :
    d (DialgebraRing.vdash x y) = DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y) :=
  d.map_vdash' x y

@[ext] theorem ext {d₁ d₂ : DialgebraDerivation R A} (h : ∀ x, d₁ x = d₂ x) :
    d₁ = d₂ :=
  DFunLike.ext d₁ d₂ h

theorem toLinearMap_injective : Function.Injective (toLinearMap : DialgebraDerivation R A → _) :=
  fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl

private theorem nsmul_dashv (n : ℕ) (x y : A) :
    DialgebraRing.dashv (n • x) y = n • DialgebraRing.dashv x y := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, DialgebraRing.zero_dashv]
  | succ _ ih => rw [succ_nsmul, succ_nsmul, DialgebraRing.add_dashv, ih]

private theorem dashv_nsmul (n : ℕ) (x y : A) :
    DialgebraRing.dashv x (n • y) = n • DialgebraRing.dashv x y := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, DialgebraRing.dashv_zero]
  | succ _ ih => rw [succ_nsmul, succ_nsmul, DialgebraRing.dashv_add, ih]

private theorem nsmul_vdash (n : ℕ) (x y : A) :
    DialgebraRing.vdash (n • x) y = n • DialgebraRing.vdash x y := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, DialgebraRing.zero_vdash]
  | succ _ ih => rw [succ_nsmul, succ_nsmul, DialgebraRing.add_vdash, ih]

private theorem vdash_nsmul (n : ℕ) (x y : A) :
    DialgebraRing.vdash x (n • y) = n • DialgebraRing.vdash x y := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, DialgebraRing.vdash_zero]
  | succ _ ih => rw [succ_nsmul, succ_nsmul, DialgebraRing.vdash_add, ih]

private theorem zsmul_dashv (z : ℤ) (x y : A) :
    DialgebraRing.dashv (z • x) y = z • DialgebraRing.dashv x y := by
  induction z using Int.induction_on with
  | zero => rw [zero_zsmul, zero_zsmul, DialgebraRing.zero_dashv]
  | succ _ ih => rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, DialgebraRing.add_dashv, ih]
  | pred _ ih =>
      rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul,
        DialgebraRing.add_dashv, DialgebraRing.neg_dashv, ih]

private theorem dashv_zsmul (z : ℤ) (x y : A) :
    DialgebraRing.dashv x (z • y) = z • DialgebraRing.dashv x y := by
  induction z using Int.induction_on with
  | zero => rw [zero_zsmul, zero_zsmul, DialgebraRing.dashv_zero]
  | succ _ ih => rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, DialgebraRing.dashv_add, ih]
  | pred _ ih =>
      rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul,
        DialgebraRing.dashv_add, DialgebraRing.dashv_neg, ih]

private theorem zsmul_vdash (z : ℤ) (x y : A) :
    DialgebraRing.vdash (z • x) y = z • DialgebraRing.vdash x y := by
  induction z using Int.induction_on with
  | zero => rw [zero_zsmul, zero_zsmul, DialgebraRing.zero_vdash]
  | succ _ ih => rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, DialgebraRing.add_vdash, ih]
  | pred _ ih =>
      rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul,
        DialgebraRing.add_vdash, DialgebraRing.neg_vdash, ih]

private theorem vdash_zsmul (z : ℤ) (x y : A) :
    DialgebraRing.vdash x (z • y) = z • DialgebraRing.vdash x y := by
  induction z using Int.induction_on with
  | zero => rw [zero_zsmul, zero_zsmul, DialgebraRing.vdash_zero]
  | succ _ ih => rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, DialgebraRing.vdash_add, ih]
  | pred _ ih =>
      rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul,
        DialgebraRing.vdash_add, DialgebraRing.vdash_neg, ih]

instance instZero : Zero (DialgebraDerivation R A) where
  zero := ⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

instance instAdd : Add (DialgebraDerivation R A) where
  add d₁ d₂ :=
    { toLinearMap := d₁.toLinearMap + d₂.toLinearMap
      map_dashv' := fun x y ↦ by
        change d₁ (DialgebraRing.dashv x y) + d₂ (DialgebraRing.dashv x y) =
          DialgebraRing.dashv (d₁ x + d₂ x) y + DialgebraRing.dashv x (d₁ y + d₂ y)
        rw [d₁.map_dashv, d₂.map_dashv, DialgebraRing.add_dashv, DialgebraRing.dashv_add,
          add_add_add_comm]
      map_vdash' := fun x y ↦ by
        change d₁ (DialgebraRing.vdash x y) + d₂ (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (d₁ x + d₂ x) y + DialgebraRing.vdash x (d₁ y + d₂ y)
        rw [d₁.map_vdash, d₂.map_vdash, DialgebraRing.add_vdash, DialgebraRing.vdash_add,
          add_add_add_comm] }

instance instNeg : Neg (DialgebraDerivation R A) where
  neg d :=
    { toLinearMap := -d.toLinearMap
      map_dashv' := fun x y ↦ by
        change -(d (DialgebraRing.dashv x y)) =
          DialgebraRing.dashv (-(d x)) y + DialgebraRing.dashv x (-(d y))
        rw [d.map_dashv, DialgebraRing.neg_dashv, DialgebraRing.dashv_neg, neg_add]
      map_vdash' := fun x y ↦ by
        change -(d (DialgebraRing.vdash x y)) =
          DialgebraRing.vdash (-(d x)) y + DialgebraRing.vdash x (-(d y))
        rw [d.map_vdash, DialgebraRing.neg_vdash, DialgebraRing.vdash_neg, neg_add] }

instance instSub : Sub (DialgebraDerivation R A) where
  sub d₁ d₂ :=
    { toLinearMap := d₁.toLinearMap - d₂.toLinearMap
      map_dashv' := fun x y ↦ by
        change d₁ (DialgebraRing.dashv x y) - d₂ (DialgebraRing.dashv x y) =
          DialgebraRing.dashv (d₁ x - d₂ x) y + DialgebraRing.dashv x (d₁ y - d₂ y)
        rw [d₁.map_dashv, d₂.map_dashv, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          DialgebraRing.add_dashv, DialgebraRing.dashv_add, DialgebraRing.neg_dashv,
          DialgebraRing.dashv_neg, neg_add, add_add_add_comm]
      map_vdash' := fun x y ↦ by
        change d₁ (DialgebraRing.vdash x y) - d₂ (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (d₁ x - d₂ x) y + DialgebraRing.vdash x (d₁ y - d₂ y)
        rw [d₁.map_vdash, d₂.map_vdash, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          DialgebraRing.add_vdash, DialgebraRing.vdash_add, DialgebraRing.neg_vdash,
          DialgebraRing.vdash_neg, neg_add, add_add_add_comm] }

instance instSMulNat : SMul ℕ (DialgebraDerivation R A) where
  smul n d :=
    { toLinearMap := n • d.toLinearMap
      map_dashv' := fun x y ↦ by
        change n • d (DialgebraRing.dashv x y) =
          DialgebraRing.dashv (n • d x) y + DialgebraRing.dashv x (n • d y)
        rw [d.map_dashv, nsmul_add, nsmul_dashv, dashv_nsmul]
      map_vdash' := fun x y ↦ by
        change n • d (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (n • d x) y + DialgebraRing.vdash x (n • d y)
        rw [d.map_vdash, nsmul_add, nsmul_vdash, vdash_nsmul] }

instance instSMulInt : SMul ℤ (DialgebraDerivation R A) where
  smul z d :=
    { toLinearMap := z • d.toLinearMap
      map_dashv' := fun x y ↦ by
        change z • d (DialgebraRing.dashv x y) =
          DialgebraRing.dashv (z • d x) y + DialgebraRing.dashv x (z • d y)
        rw [d.map_dashv, zsmul_add, zsmul_dashv, dashv_zsmul]
      map_vdash' := fun x y ↦ by
        change z • d (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (z • d x) y + DialgebraRing.vdash x (z • d y)
        rw [d.map_vdash, zsmul_add, zsmul_vdash, vdash_zsmul] }

instance instAddCommGroup : AddCommGroup (DialgebraDerivation R A) where
  add_assoc _ _ _ := toLinearMap_injective (add_assoc _ _ _)
  zero_add _ := toLinearMap_injective (zero_add _)
  add_zero _ := toLinearMap_injective (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := toLinearMap_injective (AddMonoid.nsmul_zero _)
  nsmul_succ _ _ := toLinearMap_injective (AddMonoid.nsmul_succ _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := toLinearMap_injective (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := toLinearMap_injective (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := toLinearMap_injective (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := toLinearMap_injective (neg_add_cancel _)
  sub_eq_add_neg _ _ := toLinearMap_injective (sub_eq_add_neg _ _)
  add_comm _ _ := toLinearMap_injective (add_comm _ _)

instance instSMul : SMul R (DialgebraDerivation R A) where
  smul r d :=
    { toLinearMap := r • d.toLinearMap
      map_dashv' := fun x y ↦ by
        change r • d (DialgebraRing.dashv x y) =
          DialgebraRing.dashv (r • d x) y + DialgebraRing.dashv x (r • d y)
        rw [d.map_dashv, smul_add, DialgebraModule.smul_dashv, DialgebraModule.dashv_smul]
      map_vdash' := fun x y ↦ by
        change r • d (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (r • d x) y + DialgebraRing.vdash x (r • d y)
        rw [d.map_vdash, smul_add, DialgebraModule.smul_vdash, DialgebraModule.vdash_smul] }

instance instModule : Module R (DialgebraDerivation R A) where
  one_smul _ := toLinearMap_injective (one_smul _ _)
  mul_smul _ _ _ := toLinearMap_injective (mul_smul _ _ _)
  smul_zero _ := toLinearMap_injective (smul_zero _)
  smul_add _ _ _ := toLinearMap_injective (smul_add _ _ _)
  add_smul _ _ _ := toLinearMap_injective (add_smul _ _ _)
  zero_smul _ := toLinearMap_injective (zero_smul _ _)

@[simp] theorem add_apply (d₁ d₂ : DialgebraDerivation R A) (x : A) :
    (d₁ + d₂) x = d₁ x + d₂ x := rfl

@[simp] theorem smul_apply (r : R) (d : DialgebraDerivation R A) (x : A) :
    (r • d) x = r • d x := rfl

/-- The canonical `R`-linear embedding of dialgebra derivations into `R`-linear endomorphisms. -/
def toLinearMapHom : DialgebraDerivation R A →ₗ[R] Module.End R A where
  toFun := toLinearMap; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toLinearMapHom_apply (d : DialgebraDerivation R A) :
    toLinearMapHom d = (d : A →ₗ[R] A) := rfl

end DialgebraDerivation

namespace Submodule

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [DialgebraRing A]
  [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]

/-- A submodule closed under `dashv` and `vdash`. -/
class IsDialgebraSubalgebra (S : Submodule R A) : Prop where
  /-- Closure under `dashv`. -/
  dashv_mem' : ∀ {x y : A}, x ∈ S → y ∈ S → DialgebraRing.dashv x y ∈ S
  /-- Closure under `vdash`. -/
  vdash_mem' : ∀ {x y : A}, x ∈ S → y ∈ S → DialgebraRing.vdash x y ∈ S

theorem IsDialgebraSubalgebra.dashv_mem {S : Submodule R A} [S.IsDialgebraSubalgebra]
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) : DialgebraRing.dashv x y ∈ S :=
  IsDialgebraSubalgebra.dashv_mem' hx hy

theorem IsDialgebraSubalgebra.vdash_mem {S : Submodule R A} [S.IsDialgebraSubalgebra]
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) : DialgebraRing.vdash x y ∈ S :=
  IsDialgebraSubalgebra.vdash_mem' hx hy

/-- A two-sided dialgebra ideal: a submodule absorbing left and right multiplication for both
`dashv` and `vdash`. -/
class IsDialgebraIdeal (I : Submodule R A) : Prop where
  /-- Absorption under left multiplication for `dashv`. -/
  dashv_mem_left' : ∀ {x y : A}, x ∈ I → DialgebraRing.dashv x y ∈ I
  /-- Absorption under right multiplication for `dashv`. -/
  dashv_mem_right' : ∀ {x y : A}, y ∈ I → DialgebraRing.dashv x y ∈ I
  /-- Absorption under left multiplication for `vdash`. -/
  vdash_mem_left' : ∀ {x y : A}, x ∈ I → DialgebraRing.vdash x y ∈ I
  /-- Absorption under right multiplication for `vdash`. -/
  vdash_mem_right' : ∀ {x y : A}, y ∈ I → DialgebraRing.vdash x y ∈ I

theorem IsDialgebraIdeal.dashv_mem_left {I : Submodule R A} [I.IsDialgebraIdeal]
    {x : A} (y : A) (hx : x ∈ I) : DialgebraRing.dashv x y ∈ I :=
  IsDialgebraIdeal.dashv_mem_left' hx

theorem IsDialgebraIdeal.dashv_mem_right {I : Submodule R A} [I.IsDialgebraIdeal]
    (x : A) {y : A} (hy : y ∈ I) : DialgebraRing.dashv x y ∈ I :=
  IsDialgebraIdeal.dashv_mem_right' hy

theorem IsDialgebraIdeal.vdash_mem_left {I : Submodule R A} [I.IsDialgebraIdeal]
    {x : A} (y : A) (hx : x ∈ I) : DialgebraRing.vdash x y ∈ I :=
  IsDialgebraIdeal.vdash_mem_left' hx

theorem IsDialgebraIdeal.vdash_mem_right {I : Submodule R A} [I.IsDialgebraIdeal]
    (x : A) {y : A} (hy : y ∈ I) : DialgebraRing.vdash x y ∈ I :=
  IsDialgebraIdeal.vdash_mem_right' hy

instance (priority := 100) IsDialgebraIdeal.toIsDialgebraSubalgebra (I : Submodule R A)
    [I.IsDialgebraIdeal] : I.IsDialgebraSubalgebra where
  dashv_mem' hx _ := IsDialgebraIdeal.dashv_mem_left _ hx
  vdash_mem' hx _ := IsDialgebraIdeal.vdash_mem_left _ hx

instance top_isDialgebraIdeal : (⊤ : Submodule R A).IsDialgebraIdeal where
  dashv_mem_left' _ := Submodule.mem_top
  dashv_mem_right' _ := Submodule.mem_top
  vdash_mem_left' _ := Submodule.mem_top
  vdash_mem_right' _ := Submodule.mem_top

theorem IsDialgebraIdeal.map_equiv {I : Submodule R A} [I.IsDialgebraIdeal]
    (e : DialgebraEquiv R A B) : (I.map (e : A →ₗ[R] B)).IsDialgebraIdeal where
  dashv_mem_left' {x y} hx := by
    rcases Submodule.mem_map.mp hx with ⟨a, ha, rfl⟩
    refine Submodule.mem_map.mpr ⟨DialgebraRing.dashv a (e.symm y),
      IsDialgebraIdeal.dashv_mem_left _ ha, ?_⟩
    change e (DialgebraRing.dashv a (e.symm y)) = DialgebraRing.dashv (e a) y
    rw [DialgebraEquiv.map_dashv, DialgebraEquiv.apply_symm_apply]
  dashv_mem_right' {x y} hy := by
    rcases Submodule.mem_map.mp hy with ⟨b, hb, rfl⟩
    refine Submodule.mem_map.mpr ⟨DialgebraRing.dashv (e.symm x) b,
      IsDialgebraIdeal.dashv_mem_right _ hb, ?_⟩
    change e (DialgebraRing.dashv (e.symm x) b) = DialgebraRing.dashv x (e b)
    rw [DialgebraEquiv.map_dashv, DialgebraEquiv.apply_symm_apply]
  vdash_mem_left' {x y} hx := by
    rcases Submodule.mem_map.mp hx with ⟨a, ha, rfl⟩
    refine Submodule.mem_map.mpr ⟨DialgebraRing.vdash a (e.symm y),
      IsDialgebraIdeal.vdash_mem_left _ ha, ?_⟩
    change e (DialgebraRing.vdash a (e.symm y)) = DialgebraRing.vdash (e a) y
    rw [DialgebraEquiv.map_vdash, DialgebraEquiv.apply_symm_apply]
  vdash_mem_right' {x y} hy := by
    rcases Submodule.mem_map.mp hy with ⟨b, hb, rfl⟩
    refine Submodule.mem_map.mpr ⟨DialgebraRing.vdash (e.symm x) b,
      IsDialgebraIdeal.vdash_mem_right _ hb, ?_⟩
    change e (DialgebraRing.vdash (e.symm x) b) = DialgebraRing.vdash x (e b)
    rw [DialgebraEquiv.map_vdash, DialgebraEquiv.apply_symm_apply]

variable (I : Submodule R A)

/-- Descends an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A` to the quotient module `A ⧸ I` when `I`
absorbs it on both sides. -/
def Quotient.liftBilin (f : A →ₗ[R] A →ₗ[R] A) (hfL : ∀ x y, x ∈ I → f x y ∈ I)
    (hfR : ∀ x y, y ∈ I → f x y ∈ I) : (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  I.liftQ
    { toFun := fun x ↦ I.liftQ (I.mkQ.comp (f x)) fun y hy ↦ by
        simp [Submodule.Quotient.mk_eq_zero, hfR x y hy]
      map_add' _ _ := LinearMap.ext fun q ↦ by obtain ⟨_, rfl⟩ := I.mkQ_surjective q; simp
      map_smul' _ _ := LinearMap.ext fun q ↦ by obtain ⟨_, rfl⟩ := I.mkQ_surjective q; simp }
    fun x hx ↦ LinearMap.ext fun q ↦ by
      obtain ⟨y, rfl⟩ := I.mkQ_surjective q
      exact (Submodule.Quotient.mk_eq_zero I).mpr (hfL x y hx)

variable [I.IsDialgebraIdeal]

instance Quotient.instDialgebraRing : DialgebraRing (A ⧸ I) where
  dashv x y := Quotient.liftBilin I (DialgebraModule.dashvMap R A)
    (fun _ _ hx ↦ IsDialgebraIdeal.dashv_mem_left _ hx)
    (fun _ _ hy ↦ IsDialgebraIdeal.dashv_mem_right _ hy) x y
  vdash x y := Quotient.liftBilin I (DialgebraModule.vdashMap R A)
    (fun _ _ hx ↦ IsDialgebraIdeal.vdash_mem_left _ hx)
    (fun _ _ hy ↦ IsDialgebraIdeal.vdash_mem_right _ hy) x y
  add_dashv _ _ _ := by rw [LinearMap.map_add, LinearMap.add_apply]
  dashv_add _ _ _ := by rw [LinearMap.map_add]
  add_vdash _ _ _ := by rw [LinearMap.map_add, LinearMap.add_apply]
  vdash_add _ _ _ := by rw [LinearMap.map_add]

instance Quotient.instDialgebraModule : DialgebraModule R (A ⧸ I) where
  smul_dashv r x y := by
    change Quotient.liftBilin I (DialgebraModule.dashvMap R A) _ _ (r • x) y =
      r • Quotient.liftBilin I (DialgebraModule.dashvMap R A) _ _ x y
    rw [LinearMap.map_smul, LinearMap.smul_apply]
  dashv_smul r x y := by
    change Quotient.liftBilin I (DialgebraModule.dashvMap R A) _ _ x (r • y) =
      r • Quotient.liftBilin I (DialgebraModule.dashvMap R A) _ _ x y
    rw [LinearMap.map_smul]
  smul_vdash r x y := by
    change Quotient.liftBilin I (DialgebraModule.vdashMap R A) _ _ (r • x) y =
      r • Quotient.liftBilin I (DialgebraModule.vdashMap R A) _ _ x y
    rw [LinearMap.map_smul, LinearMap.smul_apply]
  vdash_smul r x y := by
    change Quotient.liftBilin I (DialgebraModule.vdashMap R A) _ _ x (r • y) =
      r • Quotient.liftBilin I (DialgebraModule.vdashMap R A) _ _ x y
    rw [LinearMap.map_smul]

@[grind =] theorem Quotient.mk_dashv (x y : A) :
    DialgebraRing.dashv (I.mkQ x) (I.mkQ y) = I.mkQ (DialgebraRing.dashv x y) := rfl

@[grind =] theorem Quotient.mk_vdash (x y : A) :
    DialgebraRing.vdash (I.mkQ x) (I.mkQ y) = I.mkQ (DialgebraRing.vdash x y) := rfl

end Submodule

namespace DialgebraModule

section Annihilator

variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- The annihilator ideal of a dialgebra `A`, consisting of elements multiplying to zero on both
sides for both `dashv` and `vdash`. -/
def annihilator : Submodule R A where
  carrier := {x : A | ∀ y : A, DialgebraRing.dashv x y = 0 ∧ DialgebraRing.dashv y x = 0 ∧
    DialgebraRing.vdash x y = 0 ∧ DialgebraRing.vdash y x = 0}
  add_mem' {a b} ha hb y := ⟨by rw [DialgebraRing.add_dashv, (ha y).1, (hb y).1, add_zero],
    by rw [DialgebraRing.dashv_add, (ha y).2.1, (hb y).2.1, add_zero],
    by rw [DialgebraRing.add_vdash, (ha y).2.2.1, (hb y).2.2.1, add_zero],
    by rw [DialgebraRing.vdash_add, (ha y).2.2.2, (hb y).2.2.2, add_zero]⟩
  zero_mem' y := ⟨DialgebraRing.zero_dashv y, DialgebraRing.dashv_zero y,
    DialgebraRing.zero_vdash y, DialgebraRing.vdash_zero y⟩
  smul_mem' r {x} hx y := ⟨by rw [smul_dashv, (hx y).1, smul_zero],
    by rw [dashv_smul, (hx y).2.1, smul_zero], by rw [smul_vdash, (hx y).2.2.1, smul_zero],
    by rw [vdash_smul, (hx y).2.2.2, smul_zero]⟩

variable {R A}

instance annihilator_isDialgebraIdeal : (annihilator R A).IsDialgebraIdeal where
  dashv_mem_left' {x y} hx _ := by
    rw [(hx y).1, DialgebraRing.zero_dashv, DialgebraRing.dashv_zero,
      DialgebraRing.zero_vdash, DialgebraRing.vdash_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩
  dashv_mem_right' {x y} hy _ := by
    rw [(hy x).2.1, DialgebraRing.zero_dashv, DialgebraRing.dashv_zero,
      DialgebraRing.zero_vdash, DialgebraRing.vdash_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩
  vdash_mem_left' {x y} hx _ := by
    rw [(hx y).2.2.1, DialgebraRing.zero_dashv, DialgebraRing.dashv_zero,
      DialgebraRing.zero_vdash, DialgebraRing.vdash_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩
  vdash_mem_right' {x y} hy _ := by
    rw [(hy x).2.2.2, DialgebraRing.zero_dashv, DialgebraRing.dashv_zero,
      DialgebraRing.zero_vdash, DialgebraRing.vdash_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩

end Annihilator

section SubmoduleMul

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [DialgebraRing A]
  [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]

/-- The `R`-submodule spanned by products `u ⊣ v` with `u ∈ U` and `v ∈ V`. -/
def submoduleMulDashv (U V : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ u ∈ U, ∃ v ∈ V, z = DialgebraRing.dashv u v}

/-- The `R`-submodule spanned by products `u ⊢ v` with `u ∈ U` and `v ∈ V`. -/
def submoduleMulVdash (U V : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ u ∈ U, ∃ v ∈ V, z = DialgebraRing.vdash u v}

end SubmoduleMul

section LowerPower

variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- The lower power filtration `A^n` of a dialgebra `A`, where `A^0 = A^1 = A` and `A^{k+2}` is
spanned by all products `A^i ⊣ A^{k+2-i}` and `A^i ⊢ A^{k+2-i}` for `1 ≤ i ≤ k + 1`. -/
def power : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => ⨆ i ∈ Finset.Icc 1 (k + 1),
      submoduleMulDashv (power i) (power (k + 2 - i)) ⊔
        submoduleMulVdash (power i) (power (k + 2 - i))
termination_by n => n
decreasing_by
  all_goals simp only [Finset.mem_Icc] at *; omega

@[simp, grind =] theorem power_one : power R A 1 = ⊤ := by rw [power]

variable {R A} in
theorem dashv_mem_power {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {x y : A} (hx : x ∈ power R A i)
    (hy : y ∈ power R A j) : DialgebraRing.dashv x y ∈ power R A (i + j) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hi_mem : a + 1 ∈ Finset.Icc 1 (a + b + 1) :=
    Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 a, by omega⟩
  have hsub : a + b + 2 - (a + 1) = b + 1 := by omega
  have hmem : DialgebraRing.dashv x y ∈
      submoduleMulDashv (power R A (a + 1)) (power R A (a + b + 2 - (a + 1))) := by
    rw [hsub]
    exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  have hle : submoduleMulDashv (power R A (a + 1)) (power R A (a + b + 2 - (a + 1))) ≤
      power R A (a + b + 2) := by
    rw [power.eq_3]
    exact le_iSup_of_le (a + 1) (le_iSup_of_le hi_mem le_sup_left)
  rw [show a + 1 + (b + 1) = a + b + 2 from by omega]
  exact hle hmem

variable {R A} in
theorem vdash_mem_power {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {x y : A} (hx : x ∈ power R A i)
    (hy : y ∈ power R A j) : DialgebraRing.vdash x y ∈ power R A (i + j) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hi_mem : a + 1 ∈ Finset.Icc 1 (a + b + 1) :=
    Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 a, by omega⟩
  have hsub : a + b + 2 - (a + 1) = b + 1 := by omega
  have hmem : DialgebraRing.vdash x y ∈
      submoduleMulVdash (power R A (a + 1)) (power R A (a + b + 2 - (a + 1))) := by
    rw [hsub]
    exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  have hle : submoduleMulVdash (power R A (a + 1)) (power R A (a + b + 2 - (a + 1))) ≤
      power R A (a + b + 2) := by
    rw [power.eq_3]
    exact le_iSup_of_le (a + 1) (le_iSup_of_le hi_mem le_sup_right)
  rw [show a + 1 + (b + 1) = a + b + 2 from by omega]
  exact hle hmem

private theorem submoduleMulDashv_mono {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] {U₁ U₂ V₁ V₂ : Submodule R A} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    submoduleMulDashv U₁ V₁ ≤ submoduleMulDashv U₂ V₂ :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, hz⟩ ↦ ⟨u, hU hu, v, hV hv, hz⟩

private theorem submoduleMulVdash_mono {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] {U₁ U₂ V₁ V₂ : Submodule R A} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    submoduleMulVdash U₁ V₁ ≤ submoduleMulVdash U₂ V₂ :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, hz⟩ ↦ ⟨u, hU hu, v, hV hv, hz⟩

private theorem power_succ_le (n : ℕ) : power R A (n + 1) ≤ power R A n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [power.eq_1]; exact le_top
    · rw [power_one]; exact le_top
    · rw [power.eq_3]
      refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rcases hi with ⟨_, hik⟩
      by_cases h1 : i = 1
      · subst h1
        have hih := ih (k + 1) (Nat.lt_succ_self (k + 1))
        have hle : submoduleMulDashv (power R A 1) (power R A (k + 2 - 1)) ⊔
            submoduleMulVdash (power R A 1) (power R A (k + 2 - 1)) ≤ power R A (k + 2) := by
          rw [power.eq_3]
          exact le_iSup_of_le 1
            (le_iSup_of_le (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 k⟩) le_rfl)
        have hsub1 : k + 1 + 2 - 1 = k + 1 + 1 := by omega
        have hsub2 : k + 2 - 1 = k + 1 := by omega
        refine le_trans (sup_le_sup (submoduleMulDashv_mono le_rfl ?_)
          (submoduleMulVdash_mono le_rfl ?_)) hle
        · rw [hsub1, hsub2]; exact hih
        · rw [hsub1, hsub2]; exact hih
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj1 : 1 ≤ j := by omega
        have hjk : j ≤ k + 1 := by omega
        have hih := ih j (by omega)
        have hsub : k + 1 + 2 - (j + 1) = k + 2 - j := by omega
        have hle : submoduleMulDashv (power R A j) (power R A (k + 2 - j)) ⊔
            submoduleMulVdash (power R A j) (power R A (k + 2 - j)) ≤ power R A (k + 2) := by
          rw [power.eq_3]
          exact le_iSup_of_le j (le_iSup_of_le (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) le_rfl)
        refine le_trans (sup_le_sup (submoduleMulDashv_mono hih ?_)
          (submoduleMulVdash_mono hih ?_)) hle
        · rw [hsub]
        · rw [hsub]

instance power_isDialgebraIdeal (n : ℕ) : (power R A n).IsDialgebraIdeal := by
  rcases n with _ | n
  · rw [power.eq_1]; exact Submodule.top_isDialgebraIdeal
  · refine ⟨fun hx ↦ ?_, ?_, fun hx ↦ ?_, ?_⟩
    · exact power_succ_le R A (n + 1)
        (dashv_mem_power (Nat.le_add_left 1 n) le_rfl hx
          (by rw [power_one]; exact Submodule.mem_top))
    · intro x y hy
      have h : DialgebraRing.dashv x y ∈ power R A (1 + (n + 1)) :=
        dashv_mem_power le_rfl (Nat.le_add_left 1 n) (by rw [power_one]; exact Submodule.mem_top) hy
      rw [Nat.add_comm 1 (n + 1)] at h
      exact power_succ_le R A (n + 1) h
    · exact power_succ_le R A (n + 1)
        (vdash_mem_power (Nat.le_add_left 1 n) le_rfl hx
          (by rw [power_one]; exact Submodule.mem_top))
    · intro x y hy
      have h : DialgebraRing.vdash x y ∈ power R A (1 + (n + 1)) :=
        vdash_mem_power le_rfl (Nat.le_add_left 1 n) (by rw [power_one]; exact Submodule.mem_top) hy
      rw [Nat.add_comm 1 (n + 1)] at h
      exact power_succ_le R A (n + 1) h

end LowerPower

section LowerPowerMap

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
  [DialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]

end LowerPowerMap

section NilpotencyAndSplit

variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- A dialgebra `A` over `R` is nilpotent if `power R A t = ⊥` for some `t ≥ 1`. -/
def IsNilpotent : Prop := ∃ t : ℕ, 1 ≤ t ∧ power R A t = ⊥

end NilpotencyAndSplit

end DialgebraModule

/-- The 2-dimensional dialgebra over `K` with `dashv x y = fun i ↦ x i * y 0` and
`vdash x y = fun i ↦ x 0 * y i`, in which the first basis vector is a bar-unit. -/
def LeftUnitVdash (K : Type u) : Type u := Fin 2 → K

namespace LeftUnitVdash

/-- Wraps a pair `Fin 2 → K` as an element of `LeftUnitVdash K`. -/
def of {K : Type u} (x : Fin 2 → K) : LeftUnitVdash K := x

/-- Unwraps an element of `LeftUnitVdash K` to `Fin 2 → K`. -/
def toInner {K : Type u} (x : LeftUnitVdash K) : Fin 2 → K := x

@[simp] theorem toInner_of {K : Type u} (x : Fin 2 → K) : toInner (of x) = x := rfl

@[simp] theorem of_toInner {K : Type u} (x : LeftUnitVdash K) : of (toInner x) = x := rfl

instance instNontrivial {K : Type u} [Nontrivial K] : Nontrivial (LeftUnitVdash K) :=
  inferInstanceAs (Nontrivial (Fin 2 → K))

instance instDialgebraRing {K : Type u} [CommRing K] : DialgebraRing (LeftUnitVdash K) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (Fin 2 → K))
  dashv _ _ := (0 : Fin 2 → K)
  vdash x y := of fun i ↦ toInner x 0 * toInner y i
  add_dashv _ _ _ := funext fun _ ↦ (add_zero (0 : K)).symm
  dashv_add _ _ _ := funext fun _ ↦ (add_zero (0 : K)).symm
  add_vdash _ _ _ := funext fun _ ↦ add_mul _ _ _
  vdash_add _ _ _ := funext fun _ ↦ mul_add _ _ _

@[simp, grind =] theorem vdash_apply {K : Type u} [CommRing K] (x y : LeftUnitVdash K)
    (i : Fin 2) : toInner (DialgebraRing.vdash x y) i = toInner x 0 * toInner y i := rfl

@[simp] theorem toInner_zero {K : Type u} [CommRing K] : toInner (0 : LeftUnitVdash K) = 0 := rfl

instance instDialgebraModule {K : Type u} [CommRing K] : DialgebraModule K (LeftUnitVdash K) where
  toModule :=
    { smul := fun r x i ↦ r * toInner x i
      one_smul := fun x ↦ funext fun i ↦ one_mul (toInner x i)
      mul_smul := fun r s x ↦ funext fun i ↦ mul_assoc r s (toInner x i)
      smul_zero := fun r ↦ funext fun _ ↦ mul_zero r
      smul_add := fun r x y ↦ funext fun i ↦ mul_add r (toInner x i) (toInner y i)
      add_smul := fun r s x ↦ funext fun i ↦ add_mul r s (toInner x i)
      zero_smul := fun x ↦ funext fun i ↦ zero_mul (toInner x i) }
  smul_dashv r _ _ := funext fun _ ↦ (mul_zero r).symm
  dashv_smul r _ _ := funext fun _ ↦ (mul_zero r).symm
  smul_vdash r x y := funext fun i ↦ mul_assoc r (toInner x 0) (toInner y i)
  vdash_smul r x y := funext fun i ↦ mul_left_comm (toInner x 0) r (toInner y i)

@[simp] theorem dashv_eq_zero {R : Type u} [CommRing R] (x y : LeftUnitVdash R) :
    DialgebraRing.dashv x y = 0 := rfl

end LeftUnitVdash

namespace DialgebraModule

end DialgebraModule

end
