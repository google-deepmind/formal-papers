module

public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Module
public import Mathlib.Algebra.Torsor.Defs
public import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# `(A, L)`-Connections, Affine Torsors, Tensorial Curvature, and Flat Modules

Building on `PaperLib.Algebra.LieRinehartAlgebra.Connection.Module`, this module develops
first-order `(A, L)`-connections, their affine space structure, tensorial curvature `2`-forms, and
the dictionary between flat connections and Lie–Rinehart representations:

1. **`(A, L)`-connections and affine torsor structure**: `LieRinehartAlgebra.Connection R A L M`,
   canonical connections `Connection.ofLieRinehartModule`, `Connection.self`, and
   `Connection.finsupp`, and the `AddTorsor` structure over `L →ₗ[A] Module.End A M`.
2. **Curvature operator and flat module dictionary**: `Connection.curvatureEnd`,
   `Connection.IsFlat`, induced module instances `IsFlat.toLieRingModule`, `IsFlat.toLieModule`,
   `IsFlat.toLieRinehartModule`, and `Connection.flatEquivLieRep`.
3. **Alternating curvature `2`-form and canonical flatness**: `Connection.curvatureBilinear`,
   `Connection.curvature` in `L [⋀^Fin 2]→ₗ[A] Module.End A M`, `isFlat_iff_curvature_eq_zero`,
   `isFlat_self`, and `isFlat_finsupp`.

## Main declarations

- `LieRinehartAlgebra.Connection`, `LieRinehartAlgebra.Connection.ofLieRinehartModule`,
  `LieRinehartAlgebra.Connection.self`, `LieRinehartAlgebra.Connection.finsupp`,
  `LieRinehartAlgebra.Connection.vsub`, `LieRinehartAlgebra.Connection.vadd`,
  `LieRinehartAlgebra.Connection.instAddTorsor`
- `LieRinehartAlgebra.Connection.curvatureEnd`, `LieRinehartAlgebra.Connection.curvatureBilinear`,
  `LieRinehartAlgebra.Connection.curvature`, `LieRinehartAlgebra.Connection.IsFlat`,
  `LieRinehartAlgebra.Connection.flatEquivLieRep`
-/

@[expose] public section

open scoped LieRinehartAlgebra

/-! ### `(A, L)`-connections and affine torsor structure -/

namespace LieRinehartAlgebra

/-- An `(A, L)`-connection on an `(R, A)`-module `M` is an `R`-linear operator assignment
`conn : L →ₗ[R] Module.End R M` satisfying left `A`-linearity (`conn (a • x) m = a • conn x m`)
and the anchor Leibniz rule (`conn x (a • m) = ⁅x, a⁆ • m + a • conn x m`). -/
structure Connection (R A L M : Type*) [CommRing R] [CommRing A] [LieRing L] [Module R L]
    [Module A L] [LieRingModule L A] [AddCommGroup M] [Module R M] [Module A M]
    extends L →ₗ[R] Module.End R M where
  /-- Left `A`-linearity in the `L`-slot: `conn (a • x) m = a • conn x m`. -/
  map_smul_left' (a : A) (x : L) (m : M) : toLinearMap (a • x) m = a • toLinearMap x m
  /-- Anchor Leibniz rule in the `M`-slot: `conn x (a • m) = ⁅x, a⁆ • m + a • conn x m`. -/
  leibniz' (x : L) (a : A) (m : M) : toLinearMap x (a • m) = ⁅x, a⁆ • m + a • toLinearMap x m

namespace Connection
section Basic
variable {R A L M : Type*} [CommRing R] [CommRing A] [LieRing L] [Module R L]
  [Module A L] [LieRingModule L A] [AddCommGroup M] [Module R M] [Module A M]

/-- Function-like coercion from `Connection R A L M` to `L → Module.End R M`. -/
instance instFunLike : FunLike (Connection R A L M) L (Module.End R M) where
  coe conn := conn.toLinearMap
  coe_injective conn₁ conn₂ h := by cases conn₁; cases conn₂; congr; exact DFunLike.coe_injective h

/-- `R`-linear map class instance on `Connection R A L M`. -/
instance instLinearMapClass : LinearMapClass (Connection R A L M) R L (Module.End R M) where
  map_add conn := conn.toLinearMap.map_add'
  map_smulₛₗ conn := conn.toLinearMap.map_smul'

/-- Two `(A, L)`-connections on `M` are equal if they agree pointwise on `L × M`. -/
@[ext] theorem ext {conn₁ conn₂ : Connection R A L M}
    (h : ∀ (x : L) (m : M), conn₁ x m = conn₂ x m) : conn₁ = conn₂ :=
  DFunLike.ext conn₁ conn₂ fun x ↦ LinearMap.ext (h x)

@[simp, grind =] theorem coe_mk (f : L →ₗ[R] Module.End R M) (h₁ h₂) :
    ⇑(⟨f, h₁, h₂⟩ : Connection R A L M) = f := rfl

@[simp, grind =] theorem toLinearMap_eq_coe (conn : Connection R A L M) :
    conn.toLinearMap = (conn : L →ₗ[R] Module.End R M) := rfl

@[simp, grind =] theorem map_smul_left (conn : Connection R A L M) (a : A) (x : L) (m : M) :
    conn (a • x) m = a • conn x m := conn.map_smul_left' a x m

@[simp, grind =] theorem leibniz (conn : Connection R A L M) (x : L) (a : A) (m : M) :
    conn x (a • m) = ⁅x, a⁆ • m + a • conn x m := conn.leibniz' x a m

/-- An `(A, L)`-connection vanishes on `0 : L`. -/
@[grind =] theorem apply_zero (conn : Connection R A L M) (m : M) : conn 0 m = 0 := by
  rw [map_zero, LinearMap.zero_apply]

@[simp, grind =] theorem zero_apply (conn : Connection R A L M) (x : L) : conn x 0 = 0 :=
  (conn x).map_zero

/-- Additivity of an `(A, L)`-connection in the `L`-slot applied to `m : M`. -/
@[grind =] theorem add_apply (conn : Connection R A L M) (x y : L) (m : M) :
    conn (x + y) m = conn x m + conn y m := by rw [map_add, LinearMap.add_apply]

/-- Subtraction compatibility of an `(A, L)`-connection in the `L`-slot applied to `m : M`. -/
@[grind =] theorem sub_apply (conn : Connection R A L M) (x y : L) (m : M) :
    conn (x - y) m = conn x m - conn y m := by rw [map_sub, LinearMap.sub_apply]

/-- Negation compatibility of an `(A, L)`-connection in the `L`-slot applied to `m : M`. -/
@[grind =] theorem neg_apply (conn : Connection R A L M) (x : L) (m : M) :
    conn (-x) m = -conn x m := by rw [map_neg, LinearMap.neg_apply]

/-- `R`-scalar compatibility of an `(A, L)`-connection in the `L`-slot applied to `m : M`. -/
@[grind =] theorem smul_apply (conn : Connection R A L M) (r : R) (x : L) (m : M) :
    conn (r • x) m = r • conn x m := by rw [map_smul, LinearMap.smul_apply]

/-- Viewing `conn` as an `A`-linear map `L →ₗ[A] Module.End R M` when `M` is a scalar tower
over `(R, A)`. -/
def toALinearMap [Algebra R A] [IsScalarTower R A M]
    (conn : Connection R A L M) : L →ₗ[A] Module.End R M where
  toFun x := conn x
  map_add' x y := map_add conn x y
  map_smul' a x := LinearMap.ext fun m ↦ conn.map_smul_left a x m

/-- `conn.toALinearMap` agrees pointwise with `conn`. -/
theorem toALinearMap_def [Algebra R A] [IsScalarTower R A M]
    (conn : Connection R A L M) (x : L) : conn.toALinearMap x = conn x := rfl

@[simp, grind =] theorem toALinearMap_apply [Algebra R A] [IsScalarTower R A M]
    (conn : Connection R A L M) (x : L) (m : M) :
    conn.toALinearMap x m = conn x m := rfl
end Basic

section CanonicalConnections
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Canonical `(A, L)`-connection `conn x m = ⁅x, m⁆` associated to a Lie–Rinehart module `M`
equipped with a compatible `LieModule R L M` structure. -/
def ofLieRinehartModule {R A L M : Type*} [CommRing R] [CommRing A] [LieRing L] [LieAlgebra R L]
    [Module A L] [LieRingModule L A] [AddCommGroup M] [Module R M] [Module A M]
    [LieRingModule L M] [LieModule R L M] [LieRinehartModule A L M] : Connection R A L M where
  toLinearMap := (LieModule.toEnd R L M).toLinearMap
  map_smul_left' a x m := LieRinehartModule.smul_lie a x m
  leibniz' x a m := LieRinehartModule.leibniz_smul x a m

@[simp, grind =] theorem ofLieRinehartModule_apply {R A L M : Type*} [CommRing R] [CommRing A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] [AddCommGroup M] [Module R M]
    [Module A M] [LieRingModule L M] [LieModule R L M] [LieRinehartModule A L M] (x : L) (m : M) :
    ofLieRinehartModule (R := R) (A := A) (L := L) (M := M) x m = ⁅x, m⁆ := rfl

/-- Canonical anchor connection `∇^A_x(a) = ⁅x, a⁆` on the base algebra `A` of `(R, A, L)`. -/
def self {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L] :
    Connection R A L A := ofLieRinehartModule

@[simp, grind =] theorem self_apply {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieRinehartAlgebra R A L] (x : L) (a : A) :
    (self (R := R) (A := A) (L := L)) x a = ⁅x, a⁆ := rfl

/-- Coordinatewise canonical connection `(∇^{(ι)}_x s) i = ⁅x, s i⁆` on `ι →₀ A`. -/
noncomputable def finsupp {R A L : Type*} (ι : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] : Connection R A L (ι →₀ A) where
  toFun x := Finsupp.mapRange.linearMap (LieModule.toEnd R L A x)
  map_add' _ _ := by ext i a; simp
  map_smul' _ _ := by ext i a; simp
  map_smul_left' _ _ _ := by ext i; simp [LieRinehartRing.lie_smul_eq_mul]
  leibniz' x a s := by
    ext i; change ⁅x, a * s i⁆ = ⁅x, a⁆ * s i + a * ⁅x, s i⁆
    rw [LieRinehartRing.leibniz_mul_right, smul_eq_mul, add_comm]

@[simp, grind =] theorem finsupp_apply {R A L ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] (x : L) (s : ι →₀ A) (i : ι) :
    (finsupp (R := R) (A := A) (L := L) ι x s) i = ⁅x, s i⁆ := rfl
end CanonicalConnections

section VSub
variable {R A L M : Type*} [CommRing R] [CommRing A] [LieRing L] [Module R L]
  [Module A L] [LieRingModule L A] [AddCommGroup M] [Module R M] [Module A M]

/-- Pointwise difference `conn₁ - conn₂` of two `(A, L)`-connections, valued in
`L →ₗ[A] Module.End A M`. -/
def vsub (conn₁ conn₂ : Connection R A L M) : L →ₗ[A] Module.End A M where
  toFun x :=
    { toFun := fun m ↦ conn₁ x m - conn₂ x m
      map_add' := fun _ _ ↦ by simp only [map_add]; abel
      map_smul' := fun _ _ ↦ by simp only [leibniz, RingHom.id_apply, smul_sub]; abel }
  map_add' x y := LinearMap.ext fun m ↦ by
    change conn₁ (x + y) m - conn₂ (x + y) m = (conn₁ x m - conn₂ x m) + (conn₁ y m - conn₂ y m)
    simp only [add_apply]; abel
  map_smul' a x := LinearMap.ext fun m ↦ by
    change conn₁ (a • x) m - conn₂ (a • x) m = a • (conn₁ x m - conn₂ x m)
    simp only [map_smul_left, smul_sub]

/-- Evaluation formula `vsub conn₁ conn₂ x m = conn₁ x m - conn₂ x m`. -/
theorem vsub_def (conn₁ conn₂ : Connection R A L M) (x : L) (m : M) :
    vsub conn₁ conn₂ x m = conn₁ x m - conn₂ x m := rfl

/-- Subtraction `conn₁ -ᵥ conn₂` of `(A, L)`-connections valued in `L →ₗ[A] Module.End A M`. -/
instance instVSub : VSub (L →ₗ[A] Module.End A M) (Connection R A L M) := ⟨vsub⟩

@[simp, grind =] theorem vsub_apply (conn₁ conn₂ : Connection R A L M) (x : L) (m : M) :
    (conn₁ -ᵥ conn₂) x m = conn₁ x m - conn₂ x m := rfl

@[simp, grind =] protected theorem vsub_self (conn : Connection R A L M) :
    conn -ᵥ conn = (0 : L →ₗ[A] Module.End A M) := by ext x m; simp
end VSub

section AffineTorsor
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module R L] [Module A L] [IsScalarTower R A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Translation `Φ +ᵥ conn` of an `(A, L)`-connection `conn` by `Φ : L →ₗ[A] Module.End A M`. -/
def vadd (Φ : L →ₗ[A] Module.End A M) (conn : Connection R A L M) : Connection R A L M where
  toFun x := (Φ x).restrictScalars R + conn x
  map_add' x y := LinearMap.ext fun m ↦ by
    change Φ (x + y) m + conn (x + y) m = (Φ x m + conn x m) + (Φ y m + conn y m)
    rw [map_add, LinearMap.add_apply, add_apply]; abel
  map_smul' r x := LinearMap.ext fun m ↦ by
    change Φ (r • x) m + conn (r • x) m = r • (Φ x m + conn x m)
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_apply, smul_add]
  map_smul_left' a x m := by
    change Φ (a • x) m + conn (a • x) m = a • (Φ x m + conn x m)
    simp only [map_smul, LinearMap.smul_apply, map_smul_left, smul_add]
  leibniz' x a m := by
    change Φ x (a • m) + conn x (a • m) = ⁅x, a⁆ • m + a • (Φ x m + conn x m)
    simp only [map_smul, leibniz, smul_add]; abel

/-- Evaluation formula `vadd Φ conn x m = Φ x m + conn x m`. -/
theorem vadd_def (Φ : L →ₗ[A] Module.End A M) (conn : Connection R A L M) (x : L) (m : M) :
    vadd Φ conn x m = Φ x m + conn x m := rfl

/-- Translation `Φ +ᵥ conn` of an `(A, L)`-connection by `Φ : L →ₗ[A] Module.End A M`. -/
instance instVAdd : VAdd (L →ₗ[A] Module.End A M) (Connection R A L M) := ⟨vadd⟩

@[simp, grind =] theorem vadd_apply (Φ : L →ₗ[A] Module.End A M) (conn : Connection R A L M)
    (x : L) (m : M) : (Φ +ᵥ conn) x m = Φ x m + conn x m := rfl

@[simp, grind =] protected theorem vsub_vadd (conn₁ conn₂ : Connection R A L M) :
    (conn₁ -ᵥ conn₂) +ᵥ conn₂ = conn₁ := by ext x m; simp [sub_add_cancel]

@[simp, grind =] protected theorem vadd_vsub (Φ : L →ₗ[A] Module.End A M)
    (conn : Connection R A L M) : (Φ +ᵥ conn) -ᵥ conn = Φ := by ext x m; simp

/-- Translating an `(A, L)`-connection by the zero `1`-form leaves it unchanged. -/
@[grind =] protected theorem zero_vadd (conn : Connection R A L M) :
    (0 : L →ₗ[A] Module.End A M) +ᵥ conn = conn := by ext x m; simp

@[simp, grind =] protected theorem add_vadd (Φ Ψ : L →ₗ[A] Module.End A M)
    (conn : Connection R A L M) : (Φ + Ψ) +ᵥ conn = Φ +ᵥ (Ψ +ᵥ conn) := by ext x m; simp [add_assoc]

/-- Additive action of `L →ₗ[A] Module.End A M` on `Connection R A L M` by translation. -/
instance instAddAction : AddAction (L →ₗ[A] Module.End A M) (Connection R A L M) where
  zero_vadd := Connection.zero_vadd
  add_vadd := Connection.add_vadd

/-- Whenever nonempty, `Connection R A L M` is an affine torsor over `L →ₗ[A] Module.End A M`. -/
instance instAddTorsor [Nonempty (Connection R A L M)] :
    AddTorsor (L →ₗ[A] Module.End A M) (Connection R A L M) where
  vsub_vadd' := Connection.vsub_vadd
  vadd_vsub' := Connection.vadd_vsub
end AffineTorsor

/-! ### Tensorial curvature `2`-form, gauge shift formula, and flat module dictionary -/

section CurvatureEndAndFlat
variable {R A L M : Type*} [CommRing R] [CommRing A] [LieRing L] [Module R L]
  [Module A L] [LieRingModule L A] [AddCommGroup M] [Module R M] [Module A M]

/-- Curvature operator `R_∇(x, y) ∈ Module.End A M` of `conn`, defined by
`R_∇(x, y) m = conn x (conn y m) - conn y (conn x m) - conn ⁅x, y⁆ m`. -/
def curvatureEnd (conn : Connection R A L M) (x y : L) : Module.End A M where
  toFun m := conn x (conn y m) - conn y (conn x m) - conn ⁅x, y⁆ m
  map_add' _ _ := by simp only [map_add]; abel
  map_smul' a m := by
    simp only [leibniz, map_add, RingHom.id_apply, smul_sub]
    rw [leibniz_lie x y a]; simp only [add_smul, sub_eq_add_neg]; abel

@[simp, grind =] theorem curvatureEnd_apply (conn : Connection R A L M) (x y : L) (m : M) :
    conn.curvatureEnd x y m = conn x (conn y m) - conn y (conn x m) - conn ⁅x, y⁆ m := rfl

@[simp, grind =] theorem curvatureEnd_self (conn : Connection R A L M) (x : L) :
    conn.curvatureEnd x x = 0 := by ext m; simp

/-- Skew-symmetry `R_∇(y, x) = -R_∇(x, y)` of the curvature operator in all characteristics. -/
theorem curvatureEnd_skew (conn : Connection R A L M) (x y : L) :
    conn.curvatureEnd y x = -conn.curvatureEnd x y := by
  ext m; simp only [curvatureEnd_apply, LinearMap.neg_apply]; rw [← lie_skew x y, neg_apply]; abel

/-- An `(A, L)`-connection `conn` is flat if its curvature vanishes on all pairs `x, y : L`. -/
def IsFlat (conn : Connection R A L M) : Prop := ∀ x y : L, conn.curvatureEnd x y = 0

/-- Definitional unfolding of `Connection.IsFlat` as vanishing of `curvatureEnd`. -/
theorem isFlat_def (conn : Connection R A L M) :
    conn.IsFlat = (∀ x y : L, conn.curvatureEnd x y = 0) := rfl

@[simp, grind =] theorem isFlat_iff (conn : Connection R A L M) :
    conn.IsFlat ↔ ∀ x y : L, conn.curvatureEnd x y = 0 := Iff.rfl

/-- Flatness is equivalent to `conn ⁅x, y⁆ m = conn x (conn y m) - conn y (conn x m)`. -/
theorem isFlat_iff_map_lie (conn : Connection R A L M) :
    conn.IsFlat ↔ ∀ (x y : L) (m : M), conn ⁅x, y⁆ m = conn x (conn y m) - conn y (conn x m) := by
  simp only [isFlat_iff, LinearMap.ext_iff, curvatureEnd_apply, LinearMap.zero_apply, sub_eq_zero]
  exact ⟨fun h x y m ↦ (h x y m).symm, fun h x y m ↦ (h x y m).symm⟩

/-- `LieRingModule L M` structure induced by a flat `(A, L)`-connection `conn` via
`⁅x, m⁆ = conn x m`. -/
@[reducible] def IsFlat.toLieRingModule {conn : Connection R A L M} (hconn : conn.IsFlat) :
    LieRingModule L M where
  bracket x m := conn x m
  add_lie x y m := conn.add_apply x y m
  lie_add x m₁ m₂ := (conn x).map_add m₁ m₂
  leibniz_lie x y m := by rw [(conn.isFlat_iff_map_lie.mp hconn) x y m, sub_add_cancel]

/-- `LieRinehartModule A L M` structure induced by a flat `(A, L)`-connection `conn`. -/
theorem IsFlat.toLieRinehartModule {conn : Connection R A L M} (hconn : conn.IsFlat) :
    let _ : LieRingModule L M := hconn.toLieRingModule
    LieRinehartModule A L M := by
  let _ : LieRingModule L M := hconn.toLieRingModule
  exact { smul_lie_eq_smul' := conn.map_smul_left, leibniz_smul' := conn.leibniz }
end CurvatureEndAndFlat

section FlatDictionary
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A L M : Type*} [CommRing R] [CommRing A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M]

/-- `LieModule R L M` structure induced by a flat `(A, L)`-connection `conn`. -/
theorem IsFlat.toLieModule {conn : Connection R A L M} (hconn : conn.IsFlat) :
    let _ : LieRingModule L M := hconn.toLieRingModule
    LieModule R L M := by
  let _ : LieRingModule L M := hconn.toLieRingModule
  exact
    { smul_lie := fun r x m ↦ by change conn (r • x) m = r • conn x m; exact conn.smul_apply r x m
      lie_smul := fun r x m ↦ (conn x).map_smul r m }

/-- A flat `(A, L)`-connection viewed as a Lie `R`-algebra homomorphism `L →ₗ⁅R⁆ Module.End R M`. -/
def IsFlat.toLieHom {conn : Connection R A L M} (hconn : conn.IsFlat) :
    L →ₗ⁅R⁆ Module.End R M where
  toFun x := conn x
  map_add' x y := map_add conn x y
  map_smul' r x := map_smul conn r x
  map_lie' {x y} := LinearMap.ext fun m ↦ (conn.isFlat_iff_map_lie.mp hconn) x y m

@[simp, grind =] theorem IsFlat.toLieHom_apply {conn : Connection R A L M} (hconn : conn.IsFlat)
    (x : L) (m : M) : hconn.toLieHom x m = conn x m := rfl

/-- Canonical dictionary identifying flat `(A, L)`-connections on `M` with Lie `R`-algebra
representations `ρ : L →ₗ⁅R⁆ Module.End R M` satisfying left `A`-linearity and the anchor
Leibniz rule. -/
def flatEquivLieRep :
    {conn : Connection R A L M // conn.IsFlat} ≃
      {ρ : L →ₗ⁅R⁆ Module.End R M //
        (∀ (a : A) (x : L) (m : M), ρ (a • x) m = a • ρ x m) ∧
          (∀ (x : L) (a : A) (m : M), ρ x (a • m) = ⁅x, a⁆ • m + a • ρ x m)} where
  toFun conn := ⟨conn.property.toLieHom, ⟨conn.val.map_smul_left, conn.val.leibniz⟩⟩
  invFun ρ :=
    ⟨{ toFun := fun x ↦ ρ.val x, map_add' := fun x y ↦ ρ.val.map_add x y
       map_smul' := fun r x ↦ ρ.val.map_smul r x, map_smul_left' := ρ.property.1, leibniz' :=
           ρ.property.2 },
     (isFlat_iff_map_lie _).mpr fun x y m ↦ LinearMap.congr_fun (ρ.val.map_lie (x := x) (y := y)) m⟩
  left_inv _ := by ext x m; rfl
  right_inv _ := by ext x m; rfl

@[simp, grind =] theorem flatEquivLieRep_apply
    (conn : {conn : Connection R A L M // conn.IsFlat}) (x : L) (m : M) :
    (flatEquivLieRep conn).val x m = conn.val x m := rfl

@[simp, grind =] theorem flatEquivLieRep_symm_apply
    (ρ : {ρ : L →ₗ⁅R⁆ Module.End R M //
      (∀ (a : A) (x : L) (m : M), ρ (a • x) m = a • ρ x m) ∧
        (∀ (x : L) (a : A) (m : M), ρ x (a • m) = ⁅x, a⁆ • m + a • ρ x m)})
    (x : L) (m : M) : (flatEquivLieRep.symm ρ).val x m = ρ.val x m := rfl

/-- Every connection coming from an `(R, A, L)`-module is flat. -/
theorem isFlat_ofLieRinehartModule [LieRingModule L M] [LieModule R L M]
    [LieRinehartModule A L M] :
    (ofLieRinehartModule (R := R) (A := A) (L := L) (M := M)).IsFlat := by
  rw [isFlat_iff_map_lie]; intro x y m; simp only [ofLieRinehartModule_apply, lie_lie]
end FlatDictionary

section CurvatureForm
variable {R A L M : Type*} [CommRing R] [CommRing A]
  [LieRing L] [Module R L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [AddCommGroup M] [Module R M] [Module A M]

/-- Curvature packaged as an `A`-bilinear map `L →ₗ[A] L →ₗ[A] Module.End A M`. -/
def curvatureBilinear (conn : Connection R A L M) : L →ₗ[A] L →ₗ[A] Module.End A M where
  toFun x :=
    { toFun := fun y ↦ conn.curvatureEnd x y
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [curvatureEnd_apply, map_add, lie_add, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [curvatureEnd_apply, map_smul_left, leibniz,
          LieRinehartRing.leibniz_smul_right, add_apply, RingHom.id_apply,
          LinearMap.smul_apply, smul_sub]; abel }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun m ↦ by
    change conn.curvatureEnd (x₁ + x₂) y m = conn.curvatureEnd x₁ y m + conn.curvatureEnd x₂ y m
    simp only [curvatureEnd_apply]; rw [add_apply, add_apply, map_add, add_lie, add_apply]; abel
  map_smul' a x := LinearMap.ext fun y ↦ LinearMap.ext fun m ↦ by
    change conn.curvatureEnd (a • x) y m = a • conn.curvatureEnd x y m
    simp only [curvatureEnd_apply]
    rw [← lie_skew (a • x) y, LieRinehartRing.leibniz_smul_right, neg_add,
      ← smul_neg, ← lie_skew x y]
    simp only [map_smul_left, leibniz, add_apply, neg_apply, smul_sub]; abel

@[simp, grind =] theorem curvatureBilinear_apply (conn : Connection R A L M) (x y : L) :
    conn.curvatureBilinear x y = conn.curvatureEnd x y := rfl

/-- Tensorial alternating `A`-bilinear curvature `2`-form
`R_∇ ∈ L [⋀^Fin 2]→ₗ[A] Module.End A M` of `conn`. -/
def curvature (conn : Connection R A L M) : L [⋀^Fin 2]→ₗ[A] Module.End A M :=
  AlternatingMap.uncurryLeft (n := 0)
    ({ toFun := fun x ↦ AlternatingMap.ofSubsingleton A L (Module.End A M) (0 : Fin 1)
         (conn.curvatureBilinear x)
       map_add' := fun x₁ x₂ ↦ by
         ext v m
         change conn.curvatureBilinear (x₁ + x₂) (v 0) m =
           conn.curvatureBilinear x₁ (v 0) m + conn.curvatureBilinear x₂ (v 0) m
         rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
       map_smul' := fun a x ↦ by
         ext v m
         change conn.curvatureBilinear (a • x) (v 0) m =
           a • conn.curvatureBilinear x (v 0) m
         rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply] })
    fun x ↦ by ext v m; exact LinearMap.congr_fun (conn.curvatureEnd_self x) m

/-- Evaluation of the curvature `2`-form `conn.curvature` on `v : Fin 2 → L`. -/
theorem curvature_def (conn : Connection R A L M) (v : Fin 2 → L) :
    conn.curvature v = conn.curvatureEnd (v 0) (v 1) := by
  rw [curvature, AlternatingMap.uncurryLeft_apply]; rfl

@[simp, grind =] theorem curvature_apply (conn : Connection R A L M) (x y : L) :
    conn.curvature ![x, y] = conn.curvatureEnd x y := conn.curvature_def ![x, y]

/-- Flatness is equivalent to vanishing of the alternating curvature `2`-form `conn.curvature`. -/
theorem isFlat_iff_curvature_eq_zero (conn : Connection R A L M) :
    conn.IsFlat ↔ conn.curvature = 0 := by
  refine ⟨fun h ↦ ?_, fun h x y ↦ ?_⟩
  · ext v m; rw [conn.curvature_def, h]; rfl
  · rw [← curvature_apply, h]; rfl
end CurvatureForm

section CanonicalFlatness
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- The canonical anchor connection `Connection.self` on the base algebra `A` is flat. -/
theorem isFlat_self : (self (R := R) (A := A) (L := L)).IsFlat :=
  isFlat_ofLieRinehartModule (R := R) (A := A) (L := L) (M := A)

/-- The coordinatewise canonical connection `Connection.finsupp ι` on `ι →₀ A` is flat. -/
theorem isFlat_finsupp (ι : Type*) : (finsupp (R := R) (A := A) (L := L) ι).IsFlat := by
  rw [isFlat_iff_map_lie]; intro x y s; ext i; simp [lie_lie]
end CanonicalFlatness
end Connection
end LieRinehartAlgebra
