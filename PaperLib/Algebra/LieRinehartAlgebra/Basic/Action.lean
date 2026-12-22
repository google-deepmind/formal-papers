module

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Ideal
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Trivial-Anchor and Transformation Lie–Rinehart Algebras

Building on `PaperLib.Algebra.LieRinehartAlgebra.Basic.Ideal`, this module constructs the two
canonical families of Lie–Rinehart algebras over arbitrary commutative rings `R` and `A` together
with `[Nontrivial R]` separation witnesses:

1. **Trivial-anchor Lie–Rinehart algebras**: `LieRinehartAlgebra.Trivial R g` equipping any Lie
   `R`-algebra `g` with zero anchor on `R` and equivalence `Trivial.lieEquiv`.
2. **Semidirect transformation algebras**: `LieRinehartAlgebra.Action A α` (`A ⋊_α g`) on
   `A ⊗[R] g` for any Lie `R`-algebra action `α : g →ₗ⁅R⁆ Derivation R A A`, with universal
   property `Action.liftHomEquiv` and comparison `Action.zeroEquivTrivial`.
3. **Non-vacuity and separation witnesses**: `derivationLineLieHom`,
   `polynomialDerivativeAction`, non-abelianness `lie_polynomialDerivativeAction_ne_zero`, and
   positive/negative isotropy witnesses over `[Nontrivial R]`.

## Main declarations

- `LieRinehartAlgebra.Trivial`, `LieRinehartAlgebra.Trivial.lieEquiv`,
  `LieRinehartAlgebra.Action`, `LieRinehartAlgebra.Action.tmul`,
  `LieRinehartAlgebra.Action.inlLie`, `LieRinehartAlgebra.Action.liftHomEquiv`,
  `LieRinehartAlgebra.Action.zeroEquivTrivial`
- `LieRinehartAlgebra.derivationLineLieHom`, `LieRinehartAlgebra.polynomialDerivativeAction`,
  `LieRinehartAlgebra.lie_polynomialDerivativeAction_ne_zero`,
  `LieRinehartAlgebra.notMem_isotropy_polynomialDerivativeAction`,
  `LieRinehartAlgebra.exists_ne_zero_mem_isotropy_trivial`
-/

@[expose] public section

open scoped TensorProduct LieRinehartAlgebra

namespace LieRinehartAlgebra

/-! ### Trivial-anchor and transformation (`Action`) Lie–Rinehart algebras -/

section Trivial

/-- Trivial-anchor Lie–Rinehart carrier `(R, R, g₀)` equipping a Lie `R`-algebra `g` with zero
anchor action `⁅x, r⁆ = 0` on `R`. -/
@[ext] structure Trivial (R g : Type*) where
  /-- Underlying element of `g`. -/
  ofLie : g

namespace Trivial

/-- Underlying element of `g` extracted from `Trivial R g`. -/
def toLie {R g : Type*} (u : Trivial R g) : g := u.ofLie

/-- Definitional unfolding of `Trivial.toLie` as the underlying field `ofLie`. -/
theorem toLie_def {R g : Type*} (u : Trivial R g) : u.toLie = u.ofLie := rfl

@[simp, grind =] theorem toLie_mk {R g : Type*} (x : g) : (⟨x⟩ : Trivial R g).toLie = x := rfl

@[simp, grind =] theorem mk_toLie {R g : Type*} (u : Trivial R g) :
    (⟨u.toLie⟩ : Trivial R g) = u := rfl

section Instances
variable {R g : Type*} [CommRing R] [LieRing g]

/-- Plain equivalence `Trivial R g ≃ g`. -/
def toLieEquivPlain : Trivial R g ≃ g := ⟨toLie, Trivial.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `Trivial R g` inherited from `g`. -/
instance instAddCommGroup : AddCommGroup (Trivial R g) := toLieEquivPlain.addCommGroup

/-- Lie ring structure on `Trivial R g` inherited from `g`. -/
instance instLieRing : LieRing (Trivial R g) where
  bracket u v := ⟨⁅u.ofLie, v.ofLie⁆⟩
  add_lie u v w := Trivial.ext (add_lie u.ofLie v.ofLie w.ofLie)
  lie_add u v w := Trivial.ext (lie_add u.ofLie v.ofLie w.ofLie)
  lie_self u := Trivial.ext (lie_self u.ofLie)
  leibniz_lie u v w := Trivial.ext (leibniz_lie u.ofLie v.ofLie w.ofLie)

/-- Zero Lie ring module action `⁅x, r⁆ = 0` of `Trivial R g` on `R`. -/
instance instLieRingModule : LieRingModule (Trivial R g) R where
  bracket _ _ := 0; add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm; leibniz_lie _ _ _ := (add_zero 0).symm

@[simp, grind =] theorem lie_apply_eq_zero (u : Trivial R g) (r : R) : ⁅u, r⁆ = 0 := rfl

variable [LieAlgebra R g]

/-- `R`-module structure on `Trivial R g` inherited from `g`. -/
instance instModule : Module R (Trivial R g) :=
  AddEquiv.module R ⟨toLieEquivPlain, fun _ _ ↦ rfl⟩

/-- Lie `R`-algebra structure on `Trivial R g` inherited from `g`. -/
instance instLieAlgebra : LieAlgebra R (Trivial R g) where
  lie_smul r u v := Trivial.ext (lie_smul r u.ofLie v.ofLie)

/-- Trivial `R`-linear Lie module compatibility of `Trivial R g` acting on `R`. -/
instance instLieModule : LieModule R (Trivial R g) R where
  smul_lie _ _ _ := (smul_zero _).symm; lie_smul _ _ _ := (smul_zero _).symm

/-- `LieRinehartRing R (Trivial R g)` instance with zero anchor. -/
instance instLieRinehartRing : LieRinehartRing R (Trivial R g) where
  lie_smul_eq_mul' a _ _ := (mul_zero a).symm
  leibniz_mul_right' _ _ _ := by simp
  leibniz_smul_right' x y a := Trivial.ext <| by
    change ⁅x.ofLie, a • y.ofLie⁆ = a • ⁅x.ofLie, y.ofLie⁆ + 0 • y.ofLie; simp

/-- `LieRinehartAlgebra R R (Trivial R g)` instance on any Lie `R`-algebra `g`. -/
instance instLieRinehartAlgebra : LieRinehartAlgebra R R (Trivial R g) where

/-- Canonical Lie `R`-algebra equivalence `g ≃ₗ⁅R⁆ Trivial R g`. -/
def lieEquiv : g ≃ₗ⁅R⁆ Trivial R g where
  toFun := Trivial.mk; invFun := toLie; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_lie' := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Applying `Trivial.toLie` after `Trivial.lieEquiv` recovers the input element of `g`. -/
theorem lieEquiv_def (x : g) : (lieEquiv (R := R) x).toLie = x := rfl

@[simp, grind =] theorem lieEquiv_apply (x : g) : lieEquiv (R := R) x = ⟨x⟩ := rfl

@[simp, grind =] theorem lieEquiv_symm_apply (u : Trivial R g) :
    (lieEquiv (R := R)).symm u = u.toLie := rfl
end Instances
end Trivial

@[simp, grind =] theorem anchor_trivial_eq_zero {R g : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] (u : Trivial R g) : anchor R R (Trivial R g) u = 0 := by ext r; rfl
end Trivial

section Action

/-- Semidirect transformation (or action) Lie–Rinehart algebra `A ⋊_α g` associated to a Lie
`R`-algebra action `α : g →ₗ⁅R⁆ Derivation R A A` on a commutative `R`-algebra `A`, carried by
`A ⊗[R] g`. -/
@[ext] structure Action (A : Type*) {R g : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing g] [LieAlgebra R g] (α : g →ₗ⁅R⁆ Derivation R A A) where
  /-- Underlying tensor in `A ⊗[R] g`. -/
  toTensor : A ⊗[R] g

namespace Action
section Structure
variable {R A g : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing g] [LieAlgebra R g] {α : g →ₗ⁅R⁆ Derivation R A A}

/-- Plain equivalence `Action A α ≃ (A ⊗[R] g)`. -/
def toTensorEquivPlain : Action A α ≃ (A ⊗[R] g) :=
  ⟨toTensor, Action.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `Action A α`. -/
instance instAddCommGroup : AddCommGroup (Action A α) := toTensorEquivPlain.addCommGroup

/-- Module structure on `Action A α` over any commutative ring `S` acting compatibly through `A`
(covering both `S = R` and `S = A` without diamonds when `R = A`). -/
instance instModule {S : Type*} [CommRing S] [Algebra S A] [SMulCommClass R S A] :
    Module S (Action A α) :=
  AddEquiv.module S ⟨toTensorEquivPlain, fun _ _ ↦ rfl⟩

/-- Scalar tower `IsScalarTower R A (Action A α)`. -/
instance instIsScalarTower : IsScalarTower R A (Action A α) :=
  ⟨fun r a u ↦ Action.ext (smul_assoc r a u.toTensor)⟩

@[simp] private lemma toTensor_add (u v : Action A α) :
    (u + v).toTensor = u.toTensor + v.toTensor := rfl

@[simp] private lemma toTensor_sub (u v : Action A α) :
    (u - v).toTensor = u.toTensor - v.toTensor := rfl

/-- `R`-linear equivalence `A ⊗[R] g ≃ₗ[R] Action A α`. -/
def ofTensorLinearEquiv : (A ⊗[R] g) ≃ₗ[R] Action A α where
  toFun t := ⟨t⟩; invFun u := u.toTensor; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem toTensor_ofTensorLinearEquiv (t : A ⊗[R] g) :
    (ofTensorLinearEquiv (α := α) t).toTensor = t := rfl

@[simp, grind =] theorem ofTensorLinearEquiv_symm_apply (u : Action A α) :
    (ofTensorLinearEquiv (α := α)).symm u = u.toTensor := rfl

/-- `R`-bilinear pure-tensor constructor `a ↦ x ↦ a ⊗ x` into `Action A α`. -/
def tmul : A →ₗ[R] g →ₗ[R] Action A α where
  toFun a :=
    { toFun := fun x ↦ ⟨a ⊗ₜ[R] x⟩
      map_add' := fun x y ↦ Action.ext (TensorProduct.tmul_add a x y)
      map_smul' := fun r x ↦ Action.ext (TensorProduct.tmul_smul r a x) }
  map_add' a b := LinearMap.ext fun x ↦ Action.ext (TensorProduct.add_tmul a b x)
  map_smul' r a := LinearMap.ext fun x ↦ Action.ext (TensorProduct.smul_tmul' r a x)

@[simp, grind =] theorem toTensor_tmul (a : A) (x : g) :
    (tmul (α := α) a x).toTensor = a ⊗ₜ[R] x := rfl

@[simp, grind =] theorem smul_tmul (a b : A) (x : g) :
    a • tmul (α := α) b x = tmul (α := α) (a * b) x :=
  Action.ext <| by
    change a • (b ⊗ₜ[R] x) = (a * b) ⊗ₜ[R] x; rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- Induction principle for `Action A α` from pure tensors and addition. -/
@[elab_as_elim] theorem induction_on {motive : Action A α → Prop} (u : Action A α)
    (tmul_mem : ∀ (a : A) (x : g), motive (tmul (α := α) a x))
    (add : ∀ u v : Action A α, motive u → motive v → motive (u + v)) : motive u := by
  rcases u with ⟨t⟩
  exact TensorProduct.inductionOn t tmul_mem (fun s₁ s₂ h₁ h₂ ↦ add ⟨s₁⟩ ⟨s₂⟩ h₁ h₂)

/-- `R`-linear anchor map on `A ⊗[R] g` sending `a ⊗ x ↦ a • α x`. -/
def anchorTensor (α : g →ₗ⁅R⁆ Derivation R A A) : (A ⊗[R] g) →ₗ[R] Derivation R A A :=
  TensorProduct.lift
    { toFun := fun a ↦ (LinearMap.lsmul A (Derivation R A A) a).restrictScalars R ∘ₗ α.toLinearMap
      map_add' := fun a b ↦ by ext x c; exact add_mul a b (α x c)
      map_smul' := fun r a ↦ by
        ext x c; change (r • a) * α x c = r • (a * α x c); exact smul_mul_assoc r a (α x c) }

@[simp, grind =] theorem anchorTensor_tmul (a c : A) (x : g) :
    anchorTensor α (a ⊗ₜ[R] x) c = a * α x c := rfl

/-- Right-curried `R`-bilinear semidirect bracket on `A ⊗[R] g` for fixed `(a, x)`. -/
def bracketRightTensor (α : g →ₗ⁅R⁆ Derivation R A A) (a : A) (x : g) :
    A →ₗ[R] g →ₗ[R] A ⊗[R] g where
  toFun b :=
    { toFun := fun y ↦ (a * b) ⊗ₜ[R] ⁅x, y⁆ + (a * α x b) ⊗ₜ[R] y - (b * α y a) ⊗ₜ[R] x
      map_add' := fun _ _ ↦ by
        simp only [lie_add, TensorProduct.tmul_add, map_add, add_apply, mul_add,
          TensorProduct.add_tmul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [lie_smul, TensorProduct.tmul_smul, map_smul, smul_apply, mul_smul_comm,
          TensorProduct.smul_tmul', RingHom.id_apply, smul_sub, smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_add, add_mul, map_add,
      TensorProduct.add_tmul]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_smul_comm, smul_mul_assoc,
      Derivation.map_smul, TensorProduct.smul_tmul', RingHom.id_apply, smul_sub, smul_add]

@[simp, grind =] theorem bracketRightTensor_apply (a b : A) (x y : g) :
    bracketRightTensor α a x b y =
      (a * b) ⊗ₜ[R] ⁅x, y⁆ + (a * α x b) ⊗ₜ[R] y - (b * α y a) ⊗ₜ[R] x := rfl

/-- `R`-bilinear transformation Lie bracket on `A ⊗[R] g`. -/
def bracketTensor (α : g →ₗ⁅R⁆ Derivation R A A) : (A ⊗[R] g) →ₗ[R] (A ⊗[R] g) →ₗ[R] A ⊗[R] g :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun x ↦ TensorProduct.lift (bracketRightTensor α a x)
          map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
            simp only [TensorProduct.lift.tmul, LinearMap.add_apply, bracketRightTensor_apply,
              add_lie, TensorProduct.tmul_add, map_add, add_apply, mul_add, TensorProduct.add_tmul]
            abel
          map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
            simp only [TensorProduct.lift.tmul, LinearMap.smul_apply, RingHom.id_apply,
              bracketRightTensor_apply, smul_lie, TensorProduct.tmul_smul, map_smul, smul_apply,
              mul_smul_comm, TensorProduct.smul_tmul', smul_sub, smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
          bracketRightTensor_apply, add_mul, map_add, mul_add, TensorProduct.add_tmul]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.lift.tmul, bracketRightTensor_apply, smul_mul_assoc, Derivation.map_smul,
          mul_smul_comm, TensorProduct.smul_tmul', smul_sub, smul_add] }

@[simp, grind =] theorem bracketTensor_tmul (a b : A) (x y : g) :
    bracketTensor α (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) =
      (a * b) ⊗ₜ[R] ⁅x, y⁆ + (a * α x b) ⊗ₜ[R] y - (b * α y a) ⊗ₜ[R] x := rfl

private lemma bracketTensor_symm_add_eq_zero (t₁ t₂ : A ⊗[R] g) :
    bracketTensor α t₁ t₂ + bracketTensor α t₂ t₁ = 0 := by
  refine TensorProduct.inductionOn t₁ (fun a x ↦ ?_) (fun u₁ u₂ ih₁ ih₂ ↦ ?_)
  · refine TensorProduct.inductionOn t₂ (fun b y ↦ ?_) (fun v₁ v₂ ih₁ ih₂ ↦ ?_)
    · rw [bracketTensor_tmul, bracketTensor_tmul, mul_comm b a, ← lie_skew y x,
        TensorProduct.tmul_neg]; abel
    · simp only [map_add, LinearMap.add_apply]
      calc (bracketTensor α (a ⊗ₜ x) v₁ + bracketTensor α (a ⊗ₜ x) v₂) +
            (bracketTensor α v₁ (a ⊗ₜ x) + bracketTensor α v₂ (a ⊗ₜ x))
          = (bracketTensor α (a ⊗ₜ x) v₁ + bracketTensor α v₁ (a ⊗ₜ x)) +
              (bracketTensor α (a ⊗ₜ x) v₂ + bracketTensor α v₂ (a ⊗ₜ x)) := by abel
        _ = 0 := by rw [ih₁, ih₂, add_zero]
  · simp only [map_add, LinearMap.add_apply]
    calc (bracketTensor α u₁ t₂ + bracketTensor α u₂ t₂) +
          (bracketTensor α t₂ u₁ + bracketTensor α t₂ u₂)
        = (bracketTensor α u₁ t₂ + bracketTensor α t₂ u₁) +
            (bracketTensor α u₂ t₂ + bracketTensor α t₂ u₂) := by abel
      _ = 0 := by rw [ih₁, ih₂, add_zero]

private lemma bracketTensor_self (t : A ⊗[R] g) : bracketTensor α t t = 0 := by
  refine TensorProduct.inductionOn t (fun a x ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · rw [bracketTensor_tmul, lie_self, TensorProduct.tmul_zero, zero_add, sub_self]
  · simp only [map_add, LinearMap.add_apply]
    calc (bracketTensor α u u + bracketTensor α v u) + (bracketTensor α u v + bracketTensor α v v)
        = bracketTensor α u u + bracketTensor α v v +
            (bracketTensor α u v + bracketTensor α v u) := by abel
      _ = 0 := by rw [ihu, ihv, bracketTensor_symm_add_eq_zero, add_zero, add_zero]

private lemma jacobi_combine {M : Type*} [AddCommGroup M]
    (t1_l t1_r t2_l t2_r yz_l yz_r1 yz_r2 xz_l xz_r1 xz_r2 xy_l xy_r1 xy_r2 xy_r3
     z_l1 z_r1 z_r2 z_r3 z_r4 y_l1 y_r1 y_r2 y_r3 y_r4 x_l1 x_l2 x_l3 x_r1 x_r2 : M)
    (h1 : t1_l = t1_r) (h2 : t2_l = t2_r) (hyz : yz_l = yz_r1 + yz_r2)
    (hxz : xz_l = xz_r2 - xz_r1) (hxy1 : xy_r1 = xy_l + xy_r3) (hxy2 : xy_r2 = -xy_r3)
    (hz : z_l1 = z_r1 + z_r2 - z_r3 + z_r4) (hy : y_l1 = y_r1 + y_r2 + y_r3 - y_r4)
    (hx : x_r1 - x_r2 = x_l3 - x_l1 - x_l2) :
    ((t1_l + t2_l) + yz_l - x_l1) + (xz_l + z_l1 - x_l2) - (xy_l + y_l1 - x_l3) =
      ((t1_r + z_r1 - xy_r1) + (yz_r1 + z_r2 - y_r1) - (xz_r1 + z_r3 - x_r1)) +
        ((t2_r + xz_r2 - y_r2) + (yz_r2 + z_r4 - y_r3) - (xy_r2 + x_r2 - y_r4)) := by
  have hx' : x_l3 = x_r1 - x_r2 + x_l1 + x_l2 := by
    calc x_l3 = (x_l3 - x_l1 - x_l2) + x_l1 + x_l2 := by abel
      _ = x_r1 - x_r2 + x_l1 + x_l2 := by rw [← hx]
  rw [h1, h2, hyz, hxz, hxy1, hxy2, hz, hy, hx']; abel

private lemma tmul_tensor_congr_left (v : g) {a b : A} (h : a = b) : a ⊗ₜ[R] v = b ⊗ₜ[R] v :=
  congrArg (fun d ↦ d ⊗ₜ[R] v) h

private lemma bracketTensor_jacobi_tmul (a b c : A) (x y z : g) :
    bracketTensor α (a ⊗ₜ[R] x) (bracketTensor α (b ⊗ₜ[R] y) (c ⊗ₜ[R] z)) =
      bracketTensor α (bracketTensor α (a ⊗ₜ[R] x) (b ⊗ₜ[R] y)) (c ⊗ₜ[R] z) +
        bracketTensor α (b ⊗ₜ[R] y) (bracketTensor α (a ⊗ₜ[R] x) (c ⊗ₜ[R] z)) := by
  simp only [bracketTensor_tmul, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  rw [leibniz_lie x y z, TensorProduct.tmul_add]
  refine jacobi_combine _ _ _ _ _ _ _ _ _ _ _ _ _ ((b * (c * α z a)) ⊗ₜ[R] ⁅x, y⁆)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tmul_tensor_congr_left _ (by ring))
    (tmul_tensor_congr_left _ (by ring)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← TensorProduct.add_tmul]
    exact tmul_tensor_congr_left _ (by simp only [Derivation.leibniz, smul_eq_mul]; ring)
  · rw [← TensorProduct.sub_tmul]
    exact tmul_tensor_congr_left _ (by simp only [Derivation.leibniz, smul_eq_mul]; ring)
  · rw [← TensorProduct.add_tmul]
    exact tmul_tensor_congr_left _ (by simp only [Derivation.leibniz, smul_eq_mul]; ring)
  · rw [← lie_skew y x, TensorProduct.tmul_neg]
  · simp only [← TensorProduct.add_tmul, ← TensorProduct.sub_tmul]
    exact tmul_tensor_congr_left _ (by
      simp only [Derivation.leibniz, smul_eq_mul, α.map_lie, Derivation.commutator_apply]; ring)
  · simp only [← TensorProduct.add_tmul, ← TensorProduct.sub_tmul]
    exact tmul_tensor_congr_left _ (by
      simp only [Derivation.leibniz, smul_eq_mul, α.map_lie, Derivation.commutator_apply]; ring)
  · simp only [← TensorProduct.sub_tmul]
    exact tmul_tensor_congr_left _ (by
      simp only [Derivation.leibniz, smul_eq_mul, α.map_lie, Derivation.commutator_apply]; ring)

private lemma bracketTensor_leibniz (t₁ t₂ t₃ : A ⊗[R] g) :
    bracketTensor α t₁ (bracketTensor α t₂ t₃) =
      bracketTensor α (bracketTensor α t₁ t₂) t₃ + bracketTensor α t₂ (bracketTensor α t₁ t₃) := by
  refine TensorProduct.inductionOn t₁ (fun a x ↦ ?_) (fun u₁ u₂ ih₁ ih₂ ↦ ?_)
  · refine TensorProduct.inductionOn t₂ (fun b y ↦ ?_) (fun v₁ v₂ ih₁ ih₂ ↦ ?_)
    · refine TensorProduct.inductionOn t₃ (fun c z ↦ bracketTensor_jacobi_tmul a b c x y z)
        (fun w₁ w₂ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂]; abel)
    · simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; abel
  · simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; abel

/-- Characteristic-free Lie ring structure on the transformation algebra `Action A α`. -/
instance instLieRing : LieRing (Action A α) where
  bracket u v := ⟨bracketTensor α u.toTensor v.toTensor⟩
  add_lie u v w :=
      Action.ext <| by change bracketTensor α (u.toTensor + v.toTensor) w.toTensor = _; simp
  lie_add u v w := Action.ext <| map_add (bracketTensor α u.toTensor) v.toTensor w.toTensor
  lie_self u := by exact Action.ext (bracketTensor_self u.toTensor)
  leibniz_lie u v w := by exact Action.ext (bracketTensor_leibniz u.toTensor v.toTensor w.toTensor)

/-- Lie `R`-algebra structure on `Action A α`. -/
instance instLieAlgebra : LieAlgebra R (Action A α) where
  lie_smul r u v := Action.ext <| map_smul (bracketTensor α u.toTensor) r v.toTensor

@[simp, grind =] theorem lie_tmul (a b : A) (x y : g) :
    ⁅tmul (α := α) a x, tmul (α := α) b y⁆ =
      tmul (α := α) (a * b) ⁅x, y⁆ + tmul (α := α) (a * α x b) y -
        tmul (α := α) (b * α y a) x := rfl

private lemma anchorTensor_bracketTensor (t₁ t₂ : A ⊗[R] g) (d : A) :
    anchorTensor α (bracketTensor α t₁ t₂) d =
      anchorTensor α t₁ (anchorTensor α t₂ d) - anchorTensor α t₂ (anchorTensor α t₁ d) := by
  refine TensorProduct.inductionOn t₁ (fun a x ↦ ?_) (fun u₁ u₂ ih₁ ih₂ ↦ ?_)
  · refine TensorProduct.inductionOn t₂ (fun b y ↦ ?_) (fun v₁ v₂ ih₁ ih₂ ↦ ?_)
    · simp only [bracketTensor_tmul, map_sub, map_add, sub_apply, add_apply, anchorTensor_tmul,
        Derivation.leibniz, smul_eq_mul, α.map_lie, Derivation.commutator_apply]; ring
    · simp only [map_add, add_apply, ih₁, ih₂]; abel
  · simp only [map_add, LinearMap.add_apply, add_apply, ih₁, ih₂]; abel

/-- Lie ring module action of `Action A α` on `A` defined by `⁅tmul a x, c⁆ = a * α x c`. -/
instance instLieRingModule : LieRingModule (Action A α) A where
  bracket u c := anchorTensor α u.toTensor c
  add_lie u v c := by change anchorTensor α (u.toTensor + v.toTensor) c = _; rw [map_add, add_apply]
  lie_add u c d := map_add (anchorTensor α u.toTensor) c d
  leibniz_lie u v c := by
    change anchorTensor α u.toTensor (anchorTensor α v.toTensor c) =
      anchorTensor α (bracketTensor α u.toTensor v.toTensor) c +
          anchorTensor α v.toTensor (anchorTensor α u.toTensor c)
    rw [anchorTensor_bracketTensor]; abel

@[simp, grind =] theorem lie_apply_tmul (a c : A) (x : g) :
    ⁅tmul (α := α) a x, c⁆ = a * α x c := rfl

/-- `R`-linear Lie module compatibility of `Action A α` acting on `A`. -/
instance instLieModule : LieModule R (Action A α) A where
  smul_lie r u c := by
    change anchorTensor α (r • u.toTensor) c =
        r • anchorTensor α u.toTensor c; rw [map_smul, smul_apply]
  lie_smul r u c := Derivation.map_smul (anchorTensor α u.toTensor) r c

private lemma anchorTensor_smul (a c : A) (t : A ⊗[R] g) :
    anchorTensor α (a • t) c = a * anchorTensor α t c := by
  refine TensorProduct.inductionOn t (fun b x ↦ ?_) (fun u₁ u₂ ih₁ ih₂ ↦ ?_)
  · rw [TensorProduct.smul_tmul', smul_eq_mul, anchorTensor_tmul, anchorTensor_tmul, mul_assoc]
  · rw [smul_add, map_add, add_apply, map_add, add_apply, ih₁, ih₂, mul_add]

/-- `LieRinehartRing A (Action A α)` instance on the transformation algebra `A ⋊_α g`. -/
instance instLieRinehartRing : LieRinehartRing A (Action A α) where
  lie_smul_eq_mul' a b u := anchorTensor_smul a b u.toTensor
  leibniz_mul_right' u a b := by
    change anchorTensor α u.toTensor (a * b) =
        a • anchorTensor α u.toTensor b + anchorTensor α u.toTensor a * b
    rw [(anchorTensor α u.toTensor).leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
  leibniz_smul_right' u v c := by
    induction u using induction_on with
    | add u₁ u₂ ih₁ ih₂ => simp only [add_lie, smul_add, add_smul, ih₁, ih₂]; abel
    | tmul_mem a x =>
      induction v using induction_on with
      | add v₁ v₂ ih₁ ih₂ => simp only [smul_add, lie_add, ih₁, ih₂]; abel
      | tmul_mem b y =>
        simp only [smul_tmul, lie_tmul, smul_sub, smul_add, lie_apply_tmul]
        apply Action.ext; simp only [toTensor_add, toTensor_sub, toTensor_tmul]
        have h1 : (a * (c * b)) ⊗ₜ[R] ⁅x, y⁆ = (c * (a * b)) ⊗ₜ[R] ⁅x, y⁆ :=
          tmul_tensor_congr_left _ (by ring)
        have h2 : (a * α x (c * b)) ⊗ₜ[R] y =
            (c * (a * α x b)) ⊗ₜ[R] y + ((a * α x c) * b) ⊗ₜ[R] y := by
          rw [← TensorProduct.add_tmul]
          exact tmul_tensor_congr_left _ (by simp only [Derivation.leibniz, smul_eq_mul]; ring)
        have h3 : ((c * b) * α y a) ⊗ₜ[R] x = (c * (b * α y a)) ⊗ₜ[R] x :=
          tmul_tensor_congr_left _ (by ring)
        rw [h1, h2, h3]; abel

/-- `LieRinehartAlgebra R A (Action A α)` instance on the transformation algebra `A ⋊_α g`. -/
instance instLieRinehartAlgebra : LieRinehartAlgebra R A (Action A α) where

/-- Canonical Lie `R`-algebra inclusion `x ↦ 1 ⊗ x` of `g` into `Action A α`. -/
def inlLie : g →ₗ⁅R⁆ Action A α where
  toLinearMap := tmul (α := α) 1
  map_lie' {x y} := by
    change tmul (α := α) 1 ⁅x, y⁆ = ⁅tmul (α := α) 1 x, tmul (α := α) 1 y⁆
    simp only [lie_tmul, one_mul, Derivation.map_one_eq_zero, mul_zero, map_zero,
      LinearMap.zero_apply, add_zero, sub_zero]

@[simp, grind =] theorem inlLie_apply (x : g) : inlLie (α := α) x = tmul (α := α) 1 x := rfl

/-- Scaling `inlLie x` by `a : A` produces the pure tensor `tmul a x`. -/
@[grind =] theorem smul_inlLie (a : A) (x : g) :
    a • inlLie (α := α) x = tmul (α := α) a x := by rw [inlLie_apply, smul_tmul, mul_one]

/-- The anchor action of `inlLie x` on `c : A` agrees with `α x c`. -/
@[grind =] theorem lie_apply_inlLie (x : g) (c : A) : ⁅inlLie (α := α) x, c⁆ = α x c := by
  rw [inlLie_apply, lie_apply_tmul, one_mul]
end Structure

section UniversalProperty
variable {R A g L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing g] [LieAlgebra R g] {α : g →ₗ⁅R⁆ Derivation R A A}
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- `R`-linear extension `A ⊗[R] g →ₗ[R] L` sending `a ⊗ x ↦ a • φ x`. -/
def liftLinear (α : g →ₗ⁅R⁆ Derivation R A A) (φ : g →ₗ⁅R⁆ L) : Action A α →ₗ[R] L :=
  (TensorProduct.lift
    { toFun := fun a ↦ (LinearMap.lsmul A L a).restrictScalars R ∘ₗ φ.toLinearMap
      map_add' := fun a b ↦ by ext x; exact add_smul a b (φ x)
      map_smul' := fun r a ↦ by ext x; exact smul_assoc r a (φ x) }).comp
    (ofTensorLinearEquiv (α := α)).symm.toLinearMap

@[simp, grind =] theorem liftLinear_tmul (φ : g →ₗ⁅R⁆ L) (a : A) (x : g) :
    liftLinear α φ (tmul a x) = a • φ x := rfl

/-- Universal lift of `φ : g →ₗ⁅R⁆ L` satisfying `∀ x a, ⁅φ x, a⁆ = α x a` to a base-preserving
Lie–Rinehart morphism `Action A α →ₗ⁅AlgHom.id R A⁆ L`. -/
def liftHom (φ : g →ₗ⁅R⁆ L) (hφ : ∀ (x : g) (a : A), ⁅φ x, a⁆ = α x a) :
    Action A α →ₗ⁅AlgHom.id R A⁆ L where
  toLinearMap := liftLinear α φ
  map_lie' {u v} := by
    change liftLinear α φ ⁅u, v⁆ = ⁅liftLinear α φ u, liftLinear α φ v⁆
    induction u using induction_on with
    | add u₁ u₂ ih₁ ih₂ => simp only [add_lie, map_add, ih₁, ih₂]
    | tmul_mem a x =>
      induction v using induction_on with
      | add v₁ v₂ ih₁ ih₂ => simp only [lie_add, map_add, ih₁, ih₂]
      | tmul_mem b y =>
        simp only [lie_tmul, map_sub, map_add, liftLinear_tmul]
        rw [LieRinehartRing.smul_lie_left, LieRinehartRing.leibniz_smul_right,
          LieRinehartRing.lie_smul_eq_mul, hφ x b, hφ y a, ← φ.map_lie, smul_add, mul_smul,
          mul_smul, mul_smul]
  map_smul_apply' a u := by
    change liftLinear α φ (a • u) = a • liftLinear α φ u
    induction u using induction_on with
    | tmul_mem b x => simp only [smul_tmul, liftLinear_tmul, mul_smul]
    | add u₁ u₂ ih₁ ih₂ => simp only [smul_add, map_add, ih₁, ih₂]
  apply_lie' c u := by
    change ⁅u, c⁆ = ⁅liftLinear α φ u, c⁆
    induction u using induction_on with
    | tmul_mem a x =>
      simp only [lie_apply_tmul, liftLinear_tmul, LieRinehartRing.lie_smul_eq_mul, hφ x c]
    | add u₁ u₂ ih₁ ih₂ => simp only [add_lie, map_add, ih₁, ih₂]

@[simp, grind =] theorem liftHom_tmul (φ : g →ₗ⁅R⁆ L) (hφ : ∀ (x : g) (a : A), ⁅φ x, a⁆ = α x a)
    (a : A) (x : g) : liftHom (α := α) φ hφ (tmul a x) = a • φ x := rfl

/-- Evaluating `liftHom φ hφ` on `inlLie x` recovers `φ x`. -/
@[grind =] theorem liftHom_inlLie (φ : g →ₗ⁅R⁆ L) (hφ : ∀ (x : g) (a : A), ⁅φ x, a⁆ = α x a)
    (x : g) : liftHom (α := α) φ hφ (inlLie x) = φ x := by rw [inlLie_apply, liftHom_tmul, one_smul]

/-- **Universal property of transformation Lie–Rinehart algebras**: precomposition with `inlLie`
identifies `Action A α →ₗ⁅AlgHom.id R A⁆ L` with anchor-compatible Lie morphisms `g →ₗ⁅R⁆ L`. -/
def liftHomEquiv :
    (Action A α →ₗ⁅AlgHom.id R A⁆ L) ≃ {φ : g →ₗ⁅R⁆ L // ∀ (x : g) (a : A), ⁅φ x, a⁆ = α x a} where
  toFun F := ⟨F.toLieHom.comp (inlLie (α := α)), fun x a ↦ by
    change ⁅F (inlLie x), a⁆ = α x a; rw [F.apply_lie_id, lie_apply_inlLie]⟩
  invFun φ := liftHom (α := α) φ.val φ.property
  left_inv F := by
    ext u; induction u using induction_on with
    | tmul_mem a x => rw [liftHom_tmul, ← smul_inlLie, F.map_smul_id]; rfl
    | add u₁ u₂ ih₁ ih₂ => simp only [Hom.map_add, ih₁, ih₂]
  right_inv φ := by ext x; exact liftHom_inlLie φ.val φ.property x

/-- The underlying Lie morphism of `Action.liftHomEquiv F` is `F.toLieHom.comp inlLie`. -/
theorem liftHomEquiv_def (F : Action A α →ₗ⁅AlgHom.id R A⁆ L) :
    (liftHomEquiv F).val = F.toLieHom.comp (inlLie (α := α)) := rfl

@[simp, grind =] theorem liftHomEquiv_apply (F : Action A α →ₗ⁅AlgHom.id R A⁆ L) (x : g) :
    (liftHomEquiv F).val x = F (inlLie x) := rfl

@[simp, grind =] theorem liftHomEquiv_symm_apply
    (φ : {φ : g →ₗ⁅R⁆ L // ∀ (x : g) (a : A), ⁅φ x, a⁆ = α x a}) :
    (liftHomEquiv (α := α)).symm φ = liftHom φ.val φ.property := rfl
end UniversalProperty

section ZeroTrivial
variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]

/-- `R`-linear contraction map `Action R 0 →ₗ[R] Trivial R g` sending `r ⊗ x ↦ r • x`. -/
def zeroToTrivialLinear : Action R (0 : g →ₗ⁅R⁆ Derivation R R R) →ₗ[R] Trivial R g :=
  ((Trivial.lieEquiv (R := R) (g := g)).toLinearEquiv.toLinearMap.comp
    (TensorProduct.lid R g).toLinearMap).comp
    (ofTensorLinearEquiv (α := (0 : g →ₗ⁅R⁆ Derivation R R R))).symm.toLinearMap

@[simp, grind =] theorem zeroToTrivialLinear_tmul (r : R) (x : g) :
    zeroToTrivialLinear (tmul (α := (0 : g →ₗ⁅R⁆ Derivation R R R)) r x) = ⟨r • x⟩ :=
  rfl

/-- Canonical base-preserving Lie–Rinehart equivalence `R ⋊_0 g ≃ Trivial R g` over `AlgEquiv.refl`
sending `r ⊗ x ↦ r • x`. -/
def zeroEquivTrivial :
    Action R (0 : g →ₗ⁅R⁆ Derivation R R R) ≃ₗ⁅(AlgEquiv.refl : R ≃ₐ[R] R)⁆ Trivial R g where
  toLieEquiv :=
    { toLinearMap := zeroToTrivialLinear
      invFun := fun u ↦ inlLie u.toLie
      left_inv := fun u ↦ by
        induction u using induction_on with
        | tmul_mem r x =>
          change inlLie (r • x) = tmul r x; rw [map_smul, inlLie_apply, smul_tmul, mul_one]
        | add u₁ u₂ ih₁ ih₂ =>
          have ih₁' : inlLie (zeroToTrivialLinear u₁).toLie = u₁ := ih₁
          have ih₂' : inlLie (zeroToTrivialLinear u₂).toLie = u₂ := ih₂
          change inlLie ((zeroToTrivialLinear (u₁ + u₂)).toLie) = u₁ + u₂; rw [map_add]
          change inlLie ((zeroToTrivialLinear u₁).toLie + (zeroToTrivialLinear u₂).toLie) = u₁ + u₂
          rw [map_add, ih₁', ih₂']
      right_inv := fun u ↦ Trivial.ext (one_smul R u.toLie)
      map_lie' := fun {u v} ↦ by
        change zeroToTrivialLinear ⁅u, v⁆ = ⁅zeroToTrivialLinear u, zeroToTrivialLinear v⁆
        induction u using induction_on with
        | add u₁ u₂ ih₁ ih₂ => simp only [add_lie, map_add, ih₁, ih₂]
        | tmul_mem r x =>
          induction v using induction_on with
          | add v₁ v₂ ih₁ ih₂ => simp only [lie_add, map_add, ih₁, ih₂]
          | tmul_mem s y =>
            simp only [lie_tmul, map_sub, map_add, zeroToTrivialLinear_tmul, zero_apply,
              mul_zero, zero_smul]
            apply Trivial.ext; change (r * s) • ⁅x, y⁆ + 0 - 0 = ⁅r • x, s • y⁆
            rw [add_zero, sub_zero, smul_lie, lie_smul, mul_smul] }
  map_smul_apply' r u := map_smul zeroToTrivialLinear r u
  apply_lie' c u := by
    change ⁅u, c⁆ = 0; induction u using induction_on with
    | tmul_mem r _ => simp only [lie_apply_tmul, zero_apply, mul_zero]
    | add u₁ u₂ ih₁ ih₂ => rw [add_lie, ih₁, ih₂, add_zero]

@[simp, grind =] theorem zeroEquivTrivial_tmul (r : R) (x : g) :
    zeroEquivTrivial (tmul (α := (0 : g →ₗ⁅R⁆ Derivation R R R)) r x) =
      ⟨r • x⟩ := rfl

@[simp, grind =] theorem zeroEquivTrivial_symm_mk (x : g) :
    zeroEquivTrivial.symm (⟨x⟩ : Trivial R g) =
      inlLie (α := (0 : g →ₗ⁅R⁆ Derivation R R R)) x := rfl
end ZeroTrivial
end Action
end Action

/-! ### `[Nontrivial R]` non-vacuity and separation witnesses -/

section Witnesses
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie `R`-algebra homomorphism `R →ₗ⁅R⁆ Derivation R A A` sending `r ↦ r • D` (where `R` has the
commutator Lie bracket `⁅r, s⁆ = r * s - s * r = 0`). -/
def derivationLineLieHom {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : R →ₗ⁅R⁆ Derivation R A A where
  toLinearMap := LinearMap.toSpanSingleton R (Derivation R A A) D
  map_lie' {r s} := by
    have hrs : ⁅r, s⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
    ext a
    simp only [hrs, LinearMap.toFun_eq_coe, map_zero, zero_apply,
      LinearMap.toSpanSingleton_apply, Derivation.commutator_apply, smul_apply,
      Derivation.map_smul, smul_smul, mul_comm r s, sub_self]

/-- `derivationLineLieHom D` sends `r : R` to the scaled derivation `r • D`. -/
theorem derivationLineLieHom_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (r : R) : derivationLineLieHom D r = r • D := rfl

@[simp, grind =] theorem derivationLineLieHom_apply {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (r : R) (a : A) :
    derivationLineLieHom D r a = r • D a := rfl

/-- Lie `R`-algebra action `R →ₗ⁅R⁆ Derivation R R[X] R[X]` sending `r ↦ r • d/dX` (where `R` has
the commutator Lie bracket `⁅r, s⁆ = r * s - s * r = 0`). -/
noncomputable def polynomialDerivativeAction (R : Type*) [CommRing R] :
    R →ₗ⁅R⁆ Derivation R (Polynomial R) (Polynomial R) :=
  derivationLineLieHom (Polynomial.derivative' (R := R))

/-- `polynomialDerivativeAction R` sends `r : R` to `r • Polynomial.derivative'`. -/
theorem polynomialDerivativeAction_def (R : Type*) [CommRing R] (r : R) :
    polynomialDerivativeAction R r = r • Polynomial.derivative' := rfl

@[simp, grind =] theorem polynomialDerivativeAction_apply (R : Type*) [CommRing R] (r : R)
    (p : Polynomial R) : polynomialDerivativeAction R r p = r • Polynomial.derivative p := rfl

/-- In `Action (Polynomial R) (polynomialDerivativeAction R)`, `⁅1 ⊗ 1, X ⊗ 1⁆ = 1 ⊗ 1`. -/
@[grind =] theorem lie_polynomialDerivativeAction_one_X (R : Type*) [CommRing R] :
    ⁅Action.tmul (α := polynomialDerivativeAction R) 1 (1 : R),
      Action.tmul (α := polynomialDerivativeAction R) Polynomial.X (1 : R)⁆ =
      Action.tmul (α := polynomialDerivativeAction R) 1 (1 : R) := by
  have h11 : ⁅(1 : R), (1 : R)⁆ = 0 := lie_self 1
  simp only [Action.lie_tmul, h11, map_zero, zero_add, polynomialDerivativeAction_apply, one_smul,
    Polynomial.derivative_X, Polynomial.derivative_one, mul_one, mul_zero, LinearMap.zero_apply,
    sub_zero]

/-- Over `[Nontrivial R]`, `Action (Polynomial R) (polynomialDerivativeAction R)` is non-abelian:
`⁅1 ⊗ 1, X ⊗ 1⁆ = 1 ⊗ 1 ≠ 0`. -/
theorem lie_polynomialDerivativeAction_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ⁅Action.tmul (α := polynomialDerivativeAction R) 1 (1 : R),
      Action.tmul (α := polynomialDerivativeAction R) Polynomial.X (1 : R)⁆ ≠ 0 := by
  rw [lie_polynomialDerivativeAction_one_X]; intro h0
  have happ : ⁅Action.tmul (α := polynomialDerivativeAction R) 1 (1 : R),
      (Polynomial.X : Polynomial R)⁆ = 0 := by
    rw [h0]; exact zero_lie (Polynomial.X : Polynomial R)
  simp only [Action.lie_apply_tmul, one_mul, polynomialDerivativeAction_apply, one_smul,
    Polynomial.derivative_X] at happ
  exact one_ne_zero happ

/-- Over `[Nontrivial R]`, `1 ⊗ 1` does not belong to the isotropy ideal of
`Action (Polynomial R) (polynomialDerivativeAction R)` (negative isotropy witness). -/
theorem notMem_isotropy_polynomialDerivativeAction (R : Type*) [CommRing R] [Nontrivial R] :
    Action.tmul (α := polynomialDerivativeAction R) 1 (1 : R) ∉
      isotropy (Polynomial R) (Action (Polynomial R) (polynomialDerivativeAction R)) := by
  rw [mem_isotropy_iff]; intro h; have hX := h Polynomial.X
  simp only [Action.lie_apply_tmul, one_mul, polynomialDerivativeAction_apply, one_smul,
    Polynomial.derivative_X] at hX
  exact one_ne_zero hX

/-- Over `[Nontrivial R]`, `Trivial R R` contains a nonzero isotropy element (positive witness). -/
theorem exists_ne_zero_mem_isotropy_trivial (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ u : Trivial R R, u ≠ 0 ∧ u ∈ isotropy R (Trivial R R) :=
  ⟨⟨(1 : R)⟩, fun h ↦ one_ne_zero (congrArg Trivial.toLie h),
   mem_isotropy_iff.mpr fun _ ↦ rfl⟩

end Witnesses
end LieRinehartAlgebra
