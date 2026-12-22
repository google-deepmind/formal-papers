module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Jacobi–Jordan Algebras, Representations, and Semidirect Products

This module develops the foundational algebraic theory of Jacobi–Jordan algebras (also known as
mock-Lie algebras) over commutative rings:

1. **Jacobi–Jordan rings and algebras**: commutative nonassociative rings satisfying the cyclic
   Jacobi identity `(x * y) * z + (y * z) * x + (z * x) * y = 0`, Burde–Fialowski cubic
   nilpotency `3 • ((x * x) * x) = 0`, and closure under products and subalgebras.
2. **Representations and constructions**: representations `ρ : A →ₗ[R] Module.End R V` obeying
   `ρ (x * y) = -ρ x * ρ y - ρ y * ρ x`, the adjoint representation, the dual representation on
   `Module.Dual R V`, the right-composition endomorphism representation on `Module.End R V`,
   direct sums of representations, and the semidirect product Jacobi–Jordan algebra `A × V`.
3. **Concrete finite-dimensional models**: the 2-dimensional and 3-dimensional nilpotent
   Jacobi–Jordan algebras over any commutative ring `R`, proving non-vacuity and non-abelianity.

## Main declarations

- `IsJacobiJordan`, `isJacobiJordan_def`, `isJacobiJordan_iff`,
  `IsJacobiJordan.three_smul_self_mul_self_mul`, `IsJacobiJordan.two_smul_mul_mul_self_add`
- `JacobiJordanHom`, `JacobiJordanEquiv`, `IsJacobiJordanSubalgebra`
- `JacobiJordan.IsRep`, `JacobiJordan.isRep_def`, `JacobiJordan.isRep_iff`
- `JacobiJordan.adjointRep`, `JacobiJordan.isRep_adjointRep`, `JacobiJordan.dualRep`,
  `JacobiJordan.isRep_dualRep`, `JacobiJordan.endRep`, `JacobiJordan.isRep_endRep`
- `JacobiJordan.SemidirectProd`, `JacobiJordan.SemidirectProd.isJacobiJordan_of_isRep`
- `JacobiJordan.NilpotentTwoDim`, `JacobiJordan.HeisenbergThreeDim`

## References

* Jules Anitchéou, Sylvain Attan, *Representations of weighted Rota-Baxter Jacobi-Jordan
  algebras*, arXiv:2508.09394 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

universe u v w

/-! ### 1. Jacobi–Jordan rings, morphisms, and subalgebras -/

section Definitions

/-- A commutative nonassociative ring `A` is a *Jacobi–Jordan ring* (or *mock-Lie ring*) if it
satisfies the cyclic Jacobi identity `(x * y) * z + (y * z) * x + (z * x) * y = 0`. -/
class IsJacobiJordan (A : Type*) [NonUnitalNonAssocCommRing A] : Prop where
  /-- The cyclic Jacobi identity `(x * y) * z + (y * z) * x + (z * x) * y = 0`. -/
  jacobi (x y z : A) : (x * y) * z + (y * z) * x + (z * x) * y = 0

/-- Characterizing equivalence for `IsJacobiJordan`. -/
theorem isJacobiJordan_def (A : Type*) [NonUnitalNonAssocCommRing A] :
    IsJacobiJordan A ↔ ∀ x y z : A, (x * y) * z + (y * z) * x + (z * x) * y = 0 :=
  ⟨fun h ↦ h.jacobi, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `IsJacobiJordan A`. -/
@[simp, grind =]
theorem isJacobiJordan_iff {A : Type*} [NonUnitalNonAssocCommRing A] :
    IsJacobiJordan A ↔ ∀ x y z : A, (x * y) * z + (y * z) * x + (z * x) * y = 0 :=
  isJacobiJordan_def A

end Definitions

namespace IsJacobiJordan

section Identities

variable {A : Type*} [NonUnitalNonAssocCommRing A] [IsJacobiJordan A]

/-- Burde–Fialowski cubic identity: `3 • ((x * x) * x) = 0` in every Jacobi–Jordan ring. -/
theorem three_smul_self_mul_self_mul (x : A) : (3 : ℕ) • ((x * x) * x) = 0 := by
  have h := IsJacobiJordan.jacobi x x x
  simpa [three_nsmul, add_assoc] using h

/-- Linearized two-variable identity `2 • ((x * y) * x) + (x * x) * y = 0` in every Jacobi–Jordan
ring. -/
theorem two_smul_mul_mul_self_add (x y : A) : (2 : ℕ) • ((x * y) * x) + (x * x) * y = 0 := by
  have h := IsJacobiJordan.jacobi x y x
  have hyx : y * x = x * y := mul_comm y x
  rw [hyx] at h
  calc (2 : ℕ) • ((x * y) * x) + (x * x) * y
      = (x * y) * x + (x * y) * x + (x * x) * y := by rw [two_nsmul]
    _ = 0 := h

end Identities

end IsJacobiJordan

/-- A bundled `R`-linear homomorphism of Jacobi–Jordan `R`-algebras. -/
structure JacobiJordanHom (R A B : Type*) [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] [NonUnitalNonAssocCommRing B] [Module R B] extends A →ₗ[R] B where
  /-- Multiplicativity `f (x * y) = f x * f y`. -/
  map_mul' (x y : A) : toFun (x * y) = toFun x * toFun y

namespace JacobiJordanHom

section Basic

variable {R A B C : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing B] [Module R B] [NonUnitalNonAssocCommRing C] [Module R C]

instance instFunLike : FunLike (JacobiJordanHom R A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (JacobiJordanHom R A B) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

instance instMulHomClass : MulHomClass (JacobiJordanHom R A B) A B where
  map_mul f := f.map_mul'

/-- Extensionality for `JacobiJordanHom`. -/
@[ext]
theorem ext {f g : JacobiJordanHom R A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `toLinearMap` on `JacobiJordanHom`. -/
@[simp, grind =]
theorem toLinearMap_apply (f : JacobiJordanHom R A B) (x : A) : f.toLinearMap x = f x :=
  rfl

section Id

variable (R A)

/-- Identity homomorphism of a Jacobi–Jordan algebra. -/
@[expose] def id : JacobiJordanHom R A A where
  toLinearMap := LinearMap.id
  map_mul' _ _ := rfl

end Id

@[simp, grind =]
theorem id_apply (x : A) : id R A x = x :=
  rfl

/-- Composition of Jacobi–Jordan algebra homomorphisms. -/
@[expose] def comp (g : JacobiJordanHom R B C) (f : JacobiJordanHom R A B) :
    JacobiJordanHom R A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_mul' x y := by simp [map_mul]

@[simp, grind =]
theorem comp_apply (g : JacobiJordanHom R B C) (f : JacobiJordanHom R A B) (x : A) :
    g.comp f x = g (f x) :=
  rfl

end Basic

end JacobiJordanHom

/-- A bundled `R`-linear isomorphism of Jacobi–Jordan `R`-algebras. -/
structure JacobiJordanEquiv (R A B : Type*) [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] [NonUnitalNonAssocCommRing B] [Module R B] extends A ≃ₗ[R] B where
  /-- Multiplicativity `e (x * y) = e x * e y`. -/
  map_mul' (x y : A) : toFun (x * y) = toFun x * toFun y

namespace JacobiJordanEquiv

section Basic

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing B] [Module R B]

instance instEquivLike : EquivLike (JacobiJordanEquiv R A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv'
  right_inv e := e.right_inv'
  coe_injective' f g h₁ h₂ := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h₁

instance instLinearEquivClass : LinearEquivClass (JacobiJordanEquiv R A B) R A B where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

instance instMulHomClass : MulHomClass (JacobiJordanEquiv R A B) A B where
  map_mul e := e.map_mul'

/-- Extensionality for `JacobiJordanEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : JacobiJordanEquiv R A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Inverse isomorphism of a `JacobiJordanEquiv`. -/
@[expose] def symm (e : JacobiJordanEquiv R A B) : JacobiJordanEquiv R B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mul' x y := e.toLinearEquiv.injective <| by
    have h1 : e.toLinearEquiv (e.toLinearEquiv.symm (x * y)) = x * y :=
      e.toLinearEquiv.apply_symm_apply (x * y)
    have h2 : e (e.toLinearEquiv.symm x * e.toLinearEquiv.symm y) =
        e (e.toLinearEquiv.symm x) * e (e.toLinearEquiv.symm y) :=
      e.map_mul' _ _
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    change e.toLinearEquiv (e.toLinearEquiv.symm (x * y)) =
      e (e.toLinearEquiv.symm x * e.toLinearEquiv.symm y)
    rw [h1, h2, hx, hy]

@[simp, grind =]
theorem symm_apply_apply (e : JacobiJordanEquiv R A B) (x : A) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : JacobiJordanEquiv R A B) (y : B) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

end Basic

end JacobiJordanEquiv

/-- Predicate that an `R`-submodule `S` of `A` is closed under multiplication, hence forms a
Jacobi–Jordan subalgebra when `A` is Jacobi–Jordan. -/
@[expose] def IsJacobiJordanSubalgebra {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] (S : Submodule R A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S

/-- Simplification characterization of `IsJacobiJordanSubalgebra`. -/
@[simp, grind =]
theorem isJacobiJordanSubalgebra_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] (S : Submodule R A) :
    IsJacobiJordanSubalgebra S ↔ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S :=
  Iff.rfl

/-! ### 2. Representations and semidirect products -/

namespace JacobiJordan

section Representations

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- An `R`-linear map `ρ : A →ₗ[R] Module.End R V` is a *representation* of the Jacobi–Jordan
algebra `A` if `ρ (x * y) = -ρ x * ρ y - ρ y * ρ x` for all `x, y ∈ A`. -/
@[expose] def IsRep (ρ : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : A, ρ (x * y) = -ρ x * ρ y - ρ y * ρ x

/-- Characterizing equivalence for `JacobiJordan.IsRep`. -/
theorem isRep_def (ρ : A →ₗ[R] Module.End R V) :
    IsRep ρ ↔ ∀ x y : A, ρ (x * y) = -ρ x * ρ y - ρ y * ρ x :=
  Iff.rfl

/-- Pointwise evaluation characterization of `JacobiJordan.IsRep`. -/
@[simp, grind =]
theorem isRep_iff (ρ : A →ₗ[R] Module.End R V) :
    IsRep ρ ↔ ∀ (x y : A) (v : V), ρ (x * y) v = -ρ x (ρ y v) - ρ y (ρ x v) := by
  refine ⟨fun h x y v ↦ ?_, fun h x y ↦ LinearMap.ext fun v ↦ h x y v⟩
  have hxy := LinearMap.congr_fun (h x y) v
  simpa [LinearMap.sub_apply, mul_apply_eq_comp, neg_sub_left] using hxy

section AdjointRep

variable (R A)

/-- The adjoint (regular) action `x ↦ (y ↦ x * y)` of `A` on itself. -/
@[expose] def adjointRep [SMulCommClass R A A] [IsScalarTower R A A] :
    A →ₗ[R] Module.End R A where
  toFun := LinearMap.mulLeft R
  map_add' x y := by ext z; simp [add_mul]
  map_smul' r x := by ext z; simp [smul_mul_assoc]

end AdjointRep

@[simp, grind =]
theorem adjointRep_apply [SMulCommClass R A A] [IsScalarTower R A A] (x y : A) :
    adjointRep R A x y = x * y :=
  rfl

/-- Every Jacobi–Jordan `R`-algebra is a representation of itself under `adjointRep`. -/
theorem isRep_adjointRep [IsJacobiJordan A] [SMulCommClass R A A] [IsScalarTower R A A] :
    IsRep (adjointRep R A) := by
  rw [isRep_iff]
  intro x y z
  simp only [adjointRep_apply]
  have hjac := IsJacobiJordan.jacobi x y z
  have hyz : (y * z) * x = x * (y * z) := mul_comm _ _
  have hzx : (z * x) * y = y * (x * z) := by rw [mul_comm z x, mul_comm _ y]
  rw [hyz, hzx] at hjac
  calc (x * y) * z
      = (x * y) * z + x * (y * z) + y * (x * z) - x * (y * z) - y * (x * z) := by abel
    _ = -(x * (y * z)) - y * (x * z) := by rw [hjac]; abel

/-- Dual action `(dualRep ρ x θ) v = θ (ρ x v)` of `A` on `Module.Dual R V`. -/
@[expose] def dualRep (ρ : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x :=
    { toFun := fun θ ↦ θ.comp (ρ x)
      map_add' := fun θ₁ θ₂ ↦ by ext v; simp
      map_smul' := fun r θ ↦ by ext v; simp }
  map_add' x y := by ext θ v; simp
  map_smul' r x := by ext θ v; simp

@[simp, grind =]
theorem dualRep_apply (ρ : A →ₗ[R] Module.End R V) (x : A) (θ : Module.Dual R V) (v : V) :
    dualRep ρ x θ v = θ (ρ x v) :=
  rfl

/-- If `(V, ρ)` is a representation of `A`, then `(Module.Dual R V, dualRep ρ)` is a
representation of `A`. -/
theorem isRep_dualRep {ρ : A →ₗ[R] Module.End R V} (hρ : IsRep ρ) : IsRep (dualRep ρ) := by
  rw [isRep_iff] at hρ ⊢
  intro x y θ
  ext v
  simp only [dualRep_apply, LinearMap.sub_apply, LinearMap.neg_apply, hρ x y v, map_sub, map_neg]
  abel

/-- Right-composition action `(endRep ρ x f) v = f (ρ x v)` of `A` on `Module.End R V`. -/
@[expose] def endRep (ρ : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.End R V) where
  toFun x :=
    { toFun := fun f ↦ f.comp (ρ x)
      map_add' := fun f g ↦ by ext v; simp
      map_smul' := fun r f ↦ by ext v; simp }
  map_add' x y := by ext f v; simp
  map_smul' r x := by ext f v; simp

@[simp, grind =]
theorem endRep_apply (ρ : A →ₗ[R] Module.End R V) (x : A) (f : Module.End R V) (v : V) :
    endRep ρ x f v = f (ρ x v) :=
  rfl

/-- If `(V, ρ)` is a representation of `A`, then `(Module.End R V, endRep ρ)` is a
representation of `A`. -/
theorem isRep_endRep {ρ : A →ₗ[R] Module.End R V} (hρ : IsRep ρ) : IsRep (endRep ρ) := by
  rw [isRep_iff] at hρ ⊢
  intro x y f
  ext v
  simp only [endRep_apply, LinearMap.sub_apply, LinearMap.neg_apply, hρ x y v, map_sub, map_neg]
  abel

/-- Direct sum action of `A` on `⨁ i, W i` induced by a family of actions `ρᵢ`. -/
@[expose] noncomputable def directSumRep {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (ρ : ∀ i, A →ₗ[R] Module.End R (W i)) : A →ₗ[R] Module.End R (⨁ i, W i) where
  toFun x := DirectSum.lmap (fun i ↦ ρ i x)
  map_add' x y := by
    ext i u
    simp
  map_smul' r x := by
    ext i u
    simp

@[simp, grind =]
theorem directSumRep_lof {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (ρ : ∀ i, A →ₗ[R] Module.End R (W i)) (x : A) (i : ι) (u : W i) :
    directSumRep ρ x (DirectSum.lof R ι W i u) = DirectSum.lof R ι W i (ρ i x u) :=
  DirectSum.lmap_lof (fun j ↦ ρ j x) i u

/-- A direct sum of representations of a Jacobi–Jordan algebra is a representation. -/
theorem isRep_directSumRep {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {ρ : ∀ i, A →ₗ[R] Module.End R (W i)} (hρ : ∀ i, IsRep (ρ i)) :
    IsRep (directSumRep ρ) := by
  rw [isRep_iff]
  intro x y u
  induction u using DirectSum.induction_on with
  | zero => simp only [map_zero, sub_zero, neg_zero]
  | of i w =>
    have hi := (isRep_iff (ρ i)).mp (hρ i) x y w
    rw [← DirectSum.lof_eq_of R, directSumRep_lof, directSumRep_lof, directSumRep_lof,
      directSumRep_lof, directSumRep_lof, hi, map_sub, map_neg]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
    abel

end Representations

/-! ### 3. Semidirect product Jacobi–Jordan algebra -/

/-- Type synonym equipping `A × V` with the semidirect product `(x, u) * (y, v) =
(x * y, ρ x v + ρ y u)`. -/
@[expose] def SemidirectProd {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] [AddCommGroup V] [Module R V] (_ρ : A →ₗ[R] Module.End R V) : Type _ :=
  A × V

namespace SemidirectProd

section Basic

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V] {ρ : A →ₗ[R] Module.End R V}

/-- Canonical equivalence between `A × V` and `SemidirectProd ρ`. -/
@[expose] def ofProd (ρ : A →ₗ[R] Module.End R V) : A × V ≃ SemidirectProd ρ :=
  Equiv.refl (A × V)

instance instAddCommGroup : AddCommGroup (SemidirectProd ρ) :=
  inferInstanceAs (AddCommGroup (A × V))

instance instModule : Module R (SemidirectProd ρ) :=
  inferInstanceAs (Module R (A × V))

instance instMul : Mul (SemidirectProd ρ) where
  mul p q :=
    let a := (ofProd ρ).symm p
    let b := (ofProd ρ).symm q
    ofProd ρ (a.1 * b.1, ρ a.1 b.2 + ρ b.1 a.2)

@[simp, grind =]
theorem symm_zero : (ofProd ρ).symm 0 = 0 :=
  rfl

@[simp, grind =]
theorem symm_add (p q : SemidirectProd ρ) :
    (ofProd ρ).symm (p + q) = (ofProd ρ).symm p + (ofProd ρ).symm q :=
  rfl

@[simp, grind =]
theorem symm_smul (r : R) (p : SemidirectProd ρ) :
    (ofProd ρ).symm (r • p) = r • (ofProd ρ).symm p :=
  rfl

@[simp, grind =]
theorem symm_mul (p q : SemidirectProd ρ) :
    (ofProd ρ).symm (p * q) =
      (((ofProd ρ).symm p).1 * ((ofProd ρ).symm q).1,
        ρ ((ofProd ρ).symm p).1 ((ofProd ρ).symm q).2 +
          ρ ((ofProd ρ).symm q).1 ((ofProd ρ).symm p).2) :=
  rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (SemidirectProd ρ) where
  left_distrib p q r := (ofProd ρ).symm.injective <| by
    ext
    · simp [mul_add]
    · simp [map_add]; abel
  right_distrib p q r := (ofProd ρ).symm.injective <| by
    ext
    · simp [add_mul]
    · simp [map_add]; abel
  zero_mul p := (ofProd ρ).symm.injective <| by
    ext <;> simp
  mul_zero p := (ofProd ρ).symm.injective <| by
    ext <;> simp
  mul_comm p q := (ofProd ρ).symm.injective <| by
    ext
    · exact mul_comm _ _
    · exact add_comm _ _

instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (SemidirectProd ρ) (SemidirectProd ρ) where
  smul_assoc r p q := (ofProd ρ).symm.injective <| by
    ext <;> simp [smul_mul_assoc, map_smul, smul_add]

instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (SemidirectProd ρ) (SemidirectProd ρ) where
  smul_comm r p q := (ofProd ρ).symm.injective <| by
    ext <;> simp [mul_smul_comm, map_smul, smul_add]

/-- The semidirect product `A ⋉_ρ V` is a Jacobi–Jordan ring if and only if `A` is a
Jacobi–Jordan ring and `(V, ρ)` is a representation of `A`. -/
theorem isJacobiJordan_iff :
    IsJacobiJordan (SemidirectProd ρ) ↔ IsJacobiJordan A ∧ IsRep ρ := by
  rw [_root_.isJacobiJordan_iff, _root_.isJacobiJordan_iff, isRep_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_, fun x y u ↦ ?_⟩, fun ⟨hA, hρ⟩ p q r ↦ ?_⟩
  · have h0 := congrArg (fun s ↦ ((ofProd ρ).symm s).1)
      (h (ofProd ρ (x, 0)) (ofProd ρ (y, 0)) (ofProd ρ (z, 0)))
    simpa using h0
  · have h0 := congrArg (fun s ↦ ((ofProd ρ).symm s).2)
      (h (ofProd ρ (x, 0)) (ofProd ρ (y, 0)) (ofProd ρ (0, u)))
    simp only [symm_add, symm_mul, symm_zero, Equiv.symm_apply_apply, map_zero, add_zero, zero_add,
      Prod.snd_add, Prod.snd_zero] at h0
    calc ρ (x * y) u
        = ρ (x * y) u + ρ x (ρ y u) + ρ y (ρ x u) - ρ x (ρ y u) - ρ y (ρ x u) := by abel
      _ = -ρ x (ρ y u) - ρ y (ρ x u) := by rw [h0]; abel
  · apply (ofProd ρ).symm.injective
    let a := (ofProd ρ).symm p
    let b := (ofProd ρ).symm q
    let c := (ofProd ρ).symm r
    ext
    · exact hA a.1 b.1 c.1
    · simp only [symm_add, symm_mul, symm_zero, Prod.snd_add, Prod.snd_zero, map_add]
      have hc := hρ a.1 b.1 c.2
      have ha := hρ b.1 c.1 a.2
      have hb := hρ c.1 a.1 b.2
      have h1 : ρ (a.1 * b.1) c.2 + ρ a.1 (ρ b.1 c.2) + ρ b.1 (ρ a.1 c.2) = 0 := by
        rw [hc]; abel
      have h2 : ρ (b.1 * c.1) a.2 + ρ b.1 (ρ c.1 a.2) + ρ c.1 (ρ b.1 a.2) = 0 := by
        rw [ha]; abel
      have h3 : ρ (c.1 * a.1) b.2 + ρ c.1 (ρ a.1 b.2) + ρ a.1 (ρ c.1 b.2) = 0 := by
        rw [hb]; abel
      have htot :
          (ρ (a.1 * b.1) c.2 + ρ a.1 (ρ b.1 c.2) + ρ b.1 (ρ a.1 c.2)) +
          (ρ (b.1 * c.1) a.2 + ρ b.1 (ρ c.1 a.2) + ρ c.1 (ρ b.1 a.2)) +
          (ρ (c.1 * a.1) b.2 + ρ c.1 (ρ a.1 b.2) + ρ a.1 (ρ c.1 b.2)) = 0 := by
        rw [h1, h2, h3, add_zero, add_zero]
      rw [← htot]
      abel

/-- Construct `IsJacobiJordan (SemidirectProd ρ)` when `IsJacobiJordan A` and `IsRep ρ`. -/
theorem isJacobiJordan_of_isRep [hA : IsJacobiJordan A] (hρ : IsRep ρ) :
    IsJacobiJordan (SemidirectProd ρ) :=
  isJacobiJordan_iff.mpr ⟨hA, hρ⟩

end Basic

end SemidirectProd

/-! ### 4. Non-vacuity and separation witnesses -/

/-- The 2-dimensional Jacobi–Jordan algebra `R × R` with basis `{e₁, e₂}` and unique nonzero
product `e₁ * e₁ = e₂`. -/
@[expose] def NilpotentTwoDim (R : Type*) : Type _ :=
  R × R

namespace NilpotentTwoDim

section Basic

variable {R : Type*} [CommRing R]

/-- Canonical equivalence between `R × R` and `NilpotentTwoDim R`. -/
@[expose] def ofProd (R : Type*) : R × R ≃ NilpotentTwoDim R :=
  Equiv.refl (R × R)

instance instAddCommGroup : AddCommGroup (NilpotentTwoDim R) :=
  inferInstanceAs (AddCommGroup (R × R))

instance instModule : Module R (NilpotentTwoDim R) :=
  inferInstanceAs (Module R (R × R))

instance instMul : Mul (NilpotentTwoDim R) where
  mul x y := ofProd R (0, ((ofProd R).symm x).1 * ((ofProd R).symm y).1)

@[simp, grind =]
theorem symm_zero : (ofProd R).symm 0 = 0 :=
  rfl

@[simp, grind =]
theorem symm_add (x y : NilpotentTwoDim R) :
    (ofProd R).symm (x + y) = (ofProd R).symm x + (ofProd R).symm y :=
  rfl

@[simp, grind =]
theorem symm_smul (r : R) (x : NilpotentTwoDim R) :
    (ofProd R).symm (r • x) = r • (ofProd R).symm x :=
  rfl

@[simp, grind =]
theorem symm_mul (x y : NilpotentTwoDim R) :
    (ofProd R).symm (x * y) = (0, ((ofProd R).symm x).1 * ((ofProd R).symm y).1) :=
  rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (NilpotentTwoDim R) where
  left_distrib x y z := (ofProd R).symm.injective <| by ext <;> simp [mul_add]
  right_distrib x y z := (ofProd R).symm.injective <| by ext <;> simp [add_mul]
  zero_mul x := (ofProd R).symm.injective <| by ext <;> simp
  mul_zero x := (ofProd R).symm.injective <| by ext <;> simp
  mul_comm x y := (ofProd R).symm.injective <| by ext <;> simp [mul_comm]

instance instIsScalarTower : IsScalarTower R (NilpotentTwoDim R) (NilpotentTwoDim R) where
  smul_assoc r x y := (ofProd R).symm.injective <| by
    ext
    · simp
    · simp; ring

instance instSMulCommClass : SMulCommClass R (NilpotentTwoDim R) (NilpotentTwoDim R) where
  smul_comm r x y := (ofProd R).symm.injective <| by
    ext
    · simp
    · simp; ring

instance instIsJacobiJordan : IsJacobiJordan (NilpotentTwoDim R) where
  jacobi x y z := (ofProd R).symm.injective <| by ext <;> simp

/-- Over any nontrivial commutative ring `R`, `NilpotentTwoDim R` is non-abelian. -/
theorem mul_ne_zero_witness [Nontrivial R] :
    (ofProd R (1, 0)) * (ofProd R (1, 0)) ≠ 0 := by
  intro h
  have h2 := congrArg (fun p ↦ ((ofProd R).symm p).2) h
  simp at h2

end Basic

end NilpotentTwoDim

/-- The 3-dimensional Jacobi–Jordan algebra `R × R × R` with basis `{e₁, e₂, e₃}` and nonzero
products `e₁ * e₂ = e₂ * e₁ = e₃`. -/
@[expose] def HeisenbergThreeDim (R : Type*) : Type _ :=
  R × R × R

namespace HeisenbergThreeDim

section Basic

variable {R : Type*} [CommRing R]

/-- Canonical equivalence between `R × R × R` and `HeisenbergThreeDim R`. -/
@[expose] def ofProd (R : Type*) : R × R × R ≃ HeisenbergThreeDim R :=
  Equiv.refl (R × R × R)

instance instAddCommGroup : AddCommGroup (HeisenbergThreeDim R) :=
  inferInstanceAs (AddCommGroup (R × R × R))

instance instModule : Module R (HeisenbergThreeDim R) :=
  inferInstanceAs (Module R (R × R × R))

instance instMul : Mul (HeisenbergThreeDim R) where
  mul x y :=
    let a := (ofProd R).symm x
    let b := (ofProd R).symm y
    ofProd R (0, 0, a.1 * b.2.1 + a.2.1 * b.1)

@[simp, grind =]
theorem symm_zero : (ofProd R).symm 0 = 0 :=
  rfl

@[simp, grind =]
theorem symm_add (x y : HeisenbergThreeDim R) :
    (ofProd R).symm (x + y) = (ofProd R).symm x + (ofProd R).symm y :=
  rfl

@[simp, grind =]
theorem symm_smul (r : R) (x : HeisenbergThreeDim R) :
    (ofProd R).symm (r • x) = r • (ofProd R).symm x :=
  rfl

@[simp, grind =]
theorem symm_mul (x y : HeisenbergThreeDim R) :
    (ofProd R).symm (x * y) =
      (0, 0, ((ofProd R).symm x).1 * ((ofProd R).symm y).2.1 +
        ((ofProd R).symm x).2.1 * ((ofProd R).symm y).1) :=
  rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (HeisenbergThreeDim R) where
  left_distrib x y z := (ofProd R).symm.injective <| by
    ext
    · simp
    · simp
    · simp [mul_add]; ring
  right_distrib x y z := (ofProd R).symm.injective <| by
    ext
    · simp
    · simp
    · simp [add_mul]; ring
  zero_mul x := (ofProd R).symm.injective <| by ext <;> simp
  mul_zero x := (ofProd R).symm.injective <| by ext <;> simp
  mul_comm x y := (ofProd R).symm.injective <| by ext <;> simp [mul_comm, add_comm]

instance instIsScalarTower :
    IsScalarTower R (HeisenbergThreeDim R) (HeisenbergThreeDim R) where
  smul_assoc r x y := (ofProd R).symm.injective <| by
    ext
    · simp
    · simp
    · simp; ring

instance instSMulCommClass :
    SMulCommClass R (HeisenbergThreeDim R) (HeisenbergThreeDim R) where
  smul_comm r x y := (ofProd R).symm.injective <| by
    ext
    · simp
    · simp
    · simp; ring

instance instIsJacobiJordan : IsJacobiJordan (HeisenbergThreeDim R) where
  jacobi x y z := (ofProd R).symm.injective <| by ext <;> simp

/-- Over any nontrivial commutative ring `R`, `HeisenbergThreeDim R` is non-abelian. -/
theorem mul_ne_zero_witness [Nontrivial R] :
    (ofProd R (1, 0, 0)) * (ofProd R (0, 1, 0)) ≠ 0 := by
  intro h
  have h3 := congrArg (fun p ↦ ((ofProd R).symm p).2.2) h
  simp at h3

end Basic

end HeisenbergThreeDim

end JacobiJordan
