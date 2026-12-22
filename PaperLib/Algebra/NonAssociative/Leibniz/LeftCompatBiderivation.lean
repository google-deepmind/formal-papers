module

public import PaperLib.Algebra.NonAssociative.Leibniz.Biderivation
public import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Right-Slot Antiderivations, Left-Compatible Biderivations, and Two-Sided Ideals

Submodule and `LieDerivation` bridges for `RightLeibnizDerivation`, right-slot antiderivations
(`D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆`) with their Lie-algebra bridges, left-multiplication-compatible
biderivations (`⁅d x, y⁆ = ⁅D x, y⁆`) with their non-Lie right Leibniz algebra structure and
Lie-algebra bridge to Loday biderivations, isomorphism functoriality, and indecomposability under
two-sided ideal direct sums with 1-dimensional derived center.

## Main declarations

- `RightLeibnizDerivation.derivationSubmodule`, `RightLeibnizDerivation.equivSubmodule`,
  `RightLeibnizDerivation.equivLieDerivation`, `RightLeibnizEquiv.derivLieEquiv`.
- `RightLeibnizRightSlotAntiDerivation`,
  `RightLeibnizRightSlotAntiDerivation.antiDerivationSubmodule`,
  `RightLeibnizRightSlotAntiDerivation.equivSubmodule`,
  `RightLeibnizRightSlotAntiDerivation.equivLieDerivation`,
  `RightLeibnizRightSlotAntiDerivation.equivDerivationOfLie`,
  `RightLeibnizRightSlotAntiDerivation.equivAntiDerivationOfLie`,
  `RightLeibnizEquiv.rightSlotAntiDerivLinearEquiv`.
- `RightLeibnizLeftCompatBiderivation`,
  `RightLeibnizLeftCompatBiderivation.toLinearPair`,
  `RightLeibnizLeftCompatBiderivation.biderivationSubmodule`,
  `RightLeibnizLeftCompatBiderivation.equivSubmodule`,
  `RightLeibnizLeftCompatBiderivation.instRightLeibnizRing`,
  `RightLeibnizLeftCompatBiderivation.instRightLeibnizAlgebra`,
  `RightLeibnizLeftCompatBiderivation.witness_exists_lie_self_ne_zero`,
  `RightLeibnizLeftCompatBiderivation.equivBiderivationOfLie`,
  `RightLeibnizEquiv.leftCompatBiderivEquiv`,
  `RightLeibnizEquiv.leftCompatBiderivLeibnizEquiv`.
- `RightLeibnizAlgebra.IsTwoSidedIdeal`,
  `RightLeibnizAlgebra.eq_bot_or_eq_top_of_ideal_decomp_of_finrank_center`.

## References

* Ahmed Zahari Abdou, Bouzid Mosbahi, *Computational Methods for Biderivations of 4-dimensional
  nilpotent complex leibniz algebras*, arXiv:2501.10887 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

universe u v w

/-! ### Submodule and Lie-derivation bridges on `RightLeibnizDerivation` -/

namespace RightLeibnizDerivation

section LieAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

variable (R A) in
/-- The `R`-submodule of `A →ₗ[R] A` consisting of right Leibniz derivations. -/
def derivationSubmodule : Submodule R (A →ₗ[R] A) where
  carrier := {f : A →ₗ[R] A | ∀ a b : A, f ⁅a, b⁆ = ⁅f a, b⁆ + ⁅a, f b⁆}
  zero_mem' _ _ := by simp
  add_mem' hf hg a b := by
    simp only [LinearMap.add_apply, hf a b, hg a b, RightLeibnizRing.add_lie,
      RightLeibnizRing.lie_add]
    abel
  smul_mem' _ _ hf a b := by simp [hf a b, smul_add]

@[simp, grind =] theorem mem_derivationSubmodule_iff {f : A →ₗ[R] A} :
    f ∈ derivationSubmodule R A ↔ ∀ a b : A, f ⁅a, b⁆ = ⁅f a, b⁆ + ⁅a, f b⁆ := Iff.rfl

variable (R A) in
/-- Canonical `R`-linear equivalence between `RightLeibnizDerivation R A` and
`derivationSubmodule R A`. -/
def equivSubmodule : RightLeibnizDerivation R A ≃ₗ[R] derivationSubmodule R A where
  toFun D := ⟨D, D.leibniz'⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem equivSubmodule_apply_coe (D : RightLeibnizDerivation R A) :
    ((equivSubmodule R A D : derivationSubmodule R A) : A →ₗ[R] A) = D := rfl

@[simp] theorem toLinearMap_equivSubmodule_symm (f : derivationSubmodule R A) :
    (((equivSubmodule R A).symm f : RightLeibnizDerivation R A) : A →ₗ[R] A) = f.val := rfl

@[simp] theorem equivSubmodule_symm_apply (f : derivationSubmodule R A) (x : A) :
    (equivSubmodule R A).symm f x = f.val x := rfl

/-- Over a Lie algebra `L`, `RightLeibnizDerivation R L` is Lie-isomorphic to Mathlib's
`LieDerivation R L L`. -/
def equivLieDerivation {L : Type v} [LieRing L] [LieAlgebra R L] :
    RightLeibnizDerivation R L ≃ₗ⁅R⁆ LieDerivation R L L where
  toFun D := ⟨D, fun a b ↦ by
    change D ⁅a, b⁆ = _
    rw [D.map_lie, ← lie_skew (D a) b, add_comm, ← sub_eq_add_neg]
    rfl⟩
  invFun D := ⟨D, fun a b ↦ by
    change D ⁅a, b⁆ = _
    rw [D.apply_lie_eq_add, add_comm]
    rfl⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := LieDerivation.ext fun _ ↦ rfl
  map_add' _ _ := LieDerivation.ext fun _ ↦ rfl
  map_smul' _ _ := LieDerivation.ext fun _ ↦ rfl
  map_lie' {D₁ D₂} := LieDerivation.ext fun x ↦ by
    change D₁ (D₂ x) - D₂ (D₁ x) = _
    rw [LieDerivation.lie_apply]
    rfl

@[simp] theorem equivLieDerivation_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (D : RightLeibnizDerivation R L) (x : L) : equivLieDerivation D x = D x := rfl

@[simp] theorem equivLieDerivation_symm_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (D : LieDerivation R L L) (x : L) : equivLieDerivation.symm D x = D x := rfl

end LieAlgebra

end RightLeibnizDerivation

/-! ### Right-slot antiderivations of right Leibniz algebras -/

/-- An `R`-linear right-slot antiderivation of a right Leibniz `R`-algebra `A`, satisfying
`D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆`. -/
structure RightLeibnizRightSlotAntiDerivation (R : Type u) (A : Type v) [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] extends A →ₗ[R] A where
  /-- The right-slot antiderivation identity for the bracket. -/
  antideriv' : ∀ a b : A, toLinearMap ⁅a, b⁆ = ⁅a, toLinearMap b⁆ - ⁅b, toLinearMap a⁆

namespace RightLeibnizRightSlotAntiDerivation

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

attribute [coe] RightLeibnizRightSlotAntiDerivation.toLinearMap

/-- Coercion from a right-slot antiderivation to its underlying `R`-linear endomorphism. -/
instance instCoeToLinearMap :
    CoeOut (RightLeibnizRightSlotAntiDerivation R A) (A →ₗ[R] A) :=
  ⟨RightLeibnizRightSlotAntiDerivation.toLinearMap⟩

/-- `FunLike` instance on `RightLeibnizRightSlotAntiDerivation`. -/
instance instFunLike : FunLike (RightLeibnizRightSlotAntiDerivation R A) A A where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `RightLeibnizRightSlotAntiDerivation`. -/
instance instLinearMapClass :
    LinearMapClass (RightLeibnizRightSlotAntiDerivation R A) R A A where
  map_add D x y := D.toLinearMap.map_add x y
  map_smulₛₗ D r x := D.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (D : RightLeibnizRightSlotAntiDerivation R A) :
    D.toFun = ⇑D := rfl

@[simp, norm_cast] theorem coe_toLinearMap (D : RightLeibnizRightSlotAntiDerivation R A) :
    ⇑(D : A →ₗ[R] A) = D := rfl

@[simp] theorem mk_apply (f : A →ₗ[R] A) (h) (x : A) :
    (⟨f, h⟩ : RightLeibnizRightSlotAntiDerivation R A) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : A →ₗ[R] A) (h) :
    ((⟨f, h⟩ : RightLeibnizRightSlotAntiDerivation R A) : A →ₗ[R] A) = f := rfl

@[simp, grind =] theorem map_lie (D : RightLeibnizRightSlotAntiDerivation R A) (a b : A) :
    D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆ := D.antideriv' a b

@[ext] theorem ext {D₁ D₂ : RightLeibnizRightSlotAntiDerivation R A} (h : ∀ x, D₁ x = D₂ x) :
    D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

/-- The zero right-slot antiderivation of a right Leibniz algebra. -/
instance instZero : Zero (RightLeibnizRightSlotAntiDerivation R A) :=
  ⟨⟨0, fun _ _ ↦ by simp⟩⟩

/-- Pointwise sum of two right-slot antiderivations. -/
instance instAdd : Add (RightLeibnizRightSlotAntiDerivation R A) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap + D₂.toLinearMap, fun a b ↦ by
    simp only [LinearMap.add_apply, coe_toLinearMap, map_lie, RightLeibnizRing.lie_add]
    abel⟩⟩

/-- Pointwise negation of a right-slot antiderivation. -/
instance instNeg : Neg (RightLeibnizRightSlotAntiDerivation R A) :=
  ⟨fun D ↦ ⟨-D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.neg_apply, coe_toLinearMap, map_lie, RightLeibnizRing.lie_neg]
    abel⟩⟩

/-- Pointwise difference of two right-slot antiderivations. -/
instance instSub : Sub (RightLeibnizRightSlotAntiDerivation R A) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap - D₂.toLinearMap, fun a b ↦ by
    simp only [LinearMap.sub_apply, coe_toLinearMap, map_lie, RightLeibnizRing.lie_sub]
    abel⟩⟩

/-- `R`-scalar multiplication on right-slot antiderivations. -/
instance instSMul : SMul R (RightLeibnizRightSlotAntiDerivation R A) :=
  ⟨fun r D ↦ ⟨r • D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.smul_apply, coe_toLinearMap, map_lie, smul_sub,
      RightLeibnizAlgebra.lie_smul]⟩⟩

/-- `AddCommGroup` structure on `RightLeibnizRightSlotAntiDerivation R A`. -/
instance instAddCommGroup : AddCommGroup (RightLeibnizRightSlotAntiDerivation R A) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Module R` structure on `RightLeibnizRightSlotAntiDerivation R A`. -/
instance instModule : Module R (RightLeibnizRightSlotAntiDerivation R A) where
  one_smul _ := ext fun _ ↦ one_smul R _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul R _

@[simp] theorem zero_apply (x : A) :
    (0 : RightLeibnizRightSlotAntiDerivation R A) x = 0 := rfl

@[simp] theorem add_apply (D₁ D₂ : RightLeibnizRightSlotAntiDerivation R A) (x : A) :
    (D₁ + D₂) x = D₁ x + D₂ x := rfl

@[simp] theorem neg_apply (D : RightLeibnizRightSlotAntiDerivation R A) (x : A) :
    (-D) x = -D x := rfl

@[simp] theorem sub_apply (D₁ D₂ : RightLeibnizRightSlotAntiDerivation R A) (x : A) :
    (D₁ - D₂) x = D₁ x - D₂ x := rfl

@[simp] theorem smul_apply (r : R) (D : RightLeibnizRightSlotAntiDerivation R A) (x : A) :
    (r • D) x = r • D x := rfl

@[simp] theorem toLinearMap_zero :
    ((0 : RightLeibnizRightSlotAntiDerivation R A) : A →ₗ[R] A) = 0 := rfl

@[simp] theorem toLinearMap_add (D₁ D₂ : RightLeibnizRightSlotAntiDerivation R A) :
    ((D₁ + D₂ : _) : A →ₗ[R] A) = (D₁ : A →ₗ[R] A) + D₂ := rfl

@[simp] theorem toLinearMap_neg (D : RightLeibnizRightSlotAntiDerivation R A) :
    ((-D : _) : A →ₗ[R] A) = -(D : A →ₗ[R] A) := rfl

@[simp] theorem toLinearMap_sub (D₁ D₂ : RightLeibnizRightSlotAntiDerivation R A) :
    ((D₁ - D₂ : _) : A →ₗ[R] A) = (D₁ : A →ₗ[R] A) - D₂ := rfl

@[simp] theorem toLinearMap_smul (r : R) (D : RightLeibnizRightSlotAntiDerivation R A) :
    ((r • D : _) : A →ₗ[R] A) = r • (D : A →ₗ[R] A) := rfl

variable (R A) in
/-- The `R`-submodule of `A →ₗ[R] A` consisting of right-slot antiderivations. -/
def antiDerivationSubmodule : Submodule R (A →ₗ[R] A) where
  carrier := {f : A →ₗ[R] A | ∀ a b : A, f ⁅a, b⁆ = ⁅a, f b⁆ - ⁅b, f a⁆}
  zero_mem' _ _ := by simp
  add_mem' hf hg a b := by
    simp only [LinearMap.add_apply, hf a b, hg a b, RightLeibnizRing.lie_add]
    abel
  smul_mem' _ _ hf a b := by simp [hf a b, smul_sub]

@[simp, grind =] theorem mem_antiDerivationSubmodule_iff {f : A →ₗ[R] A} :
    f ∈ antiDerivationSubmodule R A ↔ ∀ a b : A, f ⁅a, b⁆ = ⁅a, f b⁆ - ⁅b, f a⁆ := Iff.rfl

variable (R A) in
/-- Canonical `R`-linear equivalence between `RightLeibnizRightSlotAntiDerivation R A` and
`antiDerivationSubmodule R A`. -/
def equivSubmodule :
    RightLeibnizRightSlotAntiDerivation R A ≃ₗ[R] antiDerivationSubmodule R A where
  toFun D := ⟨D, D.antideriv'⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem equivSubmodule_apply_coe (D : RightLeibnizRightSlotAntiDerivation R A) :
    ((equivSubmodule R A D : antiDerivationSubmodule R A) : A →ₗ[R] A) = D := rfl

@[simp] theorem toLinearMap_equivSubmodule_symm (f : antiDerivationSubmodule R A) :
    (((equivSubmodule R A).symm f : RightLeibnizRightSlotAntiDerivation R A) : A →ₗ[R] A) =
      f.val := rfl

@[simp] theorem equivSubmodule_symm_apply (f : antiDerivationSubmodule R A) (x : A) :
    (equivSubmodule R A).symm f x = f.val x := rfl

/-- Over a Lie algebra `L`, `RightLeibnizRightSlotAntiDerivation R L` is linearly equivalent to
Mathlib's `LieDerivation R L L`. -/
def equivLieDerivation {L : Type v} [LieRing L] [LieAlgebra R L] :
    RightLeibnizRightSlotAntiDerivation R L ≃ₗ[R] LieDerivation R L L where
  toFun D := ⟨D, D.antideriv'⟩
  invFun D := ⟨D, fun a b ↦ by
    simp only [LieDerivation.coeFn_coe, D.apply_lie_eq_sub]⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := LieDerivation.ext fun _ ↦ rfl
  map_add' _ _ := LieDerivation.ext fun _ ↦ rfl
  map_smul' _ _ := LieDerivation.ext fun _ ↦ rfl

@[simp] theorem equivLieDerivation_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (D : RightLeibnizRightSlotAntiDerivation R L) (x : L) :
    equivLieDerivation D x = D x := rfl

@[simp] theorem equivLieDerivation_symm_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (D : LieDerivation R L L) (x : L) : equivLieDerivation.symm D x = D x := rfl

/-- Over a Lie algebra `L`, right-slot antiderivations coincide linearly with derivations. -/
def equivDerivationOfLie {L : Type v} [LieRing L] [LieAlgebra R L] :
    RightLeibnizRightSlotAntiDerivation R L ≃ₗ[R] RightLeibnizDerivation R L :=
  equivLieDerivation.trans RightLeibnizDerivation.equivLieDerivation.toLinearEquiv.symm

@[simp] theorem equivDerivationOfLie_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (D : RightLeibnizRightSlotAntiDerivation R L) (x : L) :
    equivDerivationOfLie D x = D x := by
  change RightLeibnizDerivation.equivLieDerivation.symm (equivLieDerivation D) x = D x
  simp

@[simp] theorem equivDerivationOfLie_symm_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (D : RightLeibnizDerivation R L) (x : L) : equivDerivationOfLie.symm D x = D x := by
  change equivLieDerivation.symm (RightLeibnizDerivation.equivLieDerivation D) x = D x
  simp

/-- Over a Lie algebra `L`, right-slot antiderivations coincide linearly with Loday's left-slot
antiderivations `RightLeibnizAntiDerivation R L`. -/
def equivAntiDerivationOfLie {L : Type v} [LieRing L] [LieAlgebra R L] :
    RightLeibnizRightSlotAntiDerivation R L ≃ₗ[R] RightLeibnizAntiDerivation R L where
  toFun D := ⟨D, fun a b ↦ by
    change D ⁅a, b⁆ = ⁅D a, b⁆ - ⁅D b, a⁆
    rw [D.map_lie, ← lie_skew a (D b), ← lie_skew b (D a), neg_sub_neg]⟩
  invFun D := ⟨D, fun a b ↦ by
    change D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆
    rw [D.map_lie, ← lie_skew (D a) b, ← lie_skew (D b) a, neg_sub_neg]⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := RightLeibnizAntiDerivation.ext fun _ ↦ rfl
  map_add' _ _ := RightLeibnizAntiDerivation.ext fun _ ↦ rfl
  map_smul' _ _ := RightLeibnizAntiDerivation.ext fun _ ↦ rfl

@[simp] theorem equivAntiDerivationOfLie_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (D : RightLeibnizRightSlotAntiDerivation R L) (x : L) :
    equivAntiDerivationOfLie D x = D x := rfl

@[simp] theorem equivAntiDerivationOfLie_symm_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (D : RightLeibnizAntiDerivation R L) (x : L) :
    equivAntiDerivationOfLie.symm D x = D x := rfl

end RightLeibnizRightSlotAntiDerivation

/-! ### Left-compatible biderivations and their non-Lie Leibniz bracket -/

/-- A left-multiplication-compatible biderivation of a right Leibniz `R`-algebra `A`: a pair
`(toDeriv, toAntiDeriv)` consisting of a derivation and a right-slot antiderivation satisfying
`⁅toDeriv x, y⁆ = ⁅toAntiDeriv x, y⁆` for all `x, y ∈ A`. -/
@[ext]
structure RightLeibnizLeftCompatBiderivation (R : Type u) (A : Type v) [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] where
  /-- The derivation component. -/
  toDeriv : RightLeibnizDerivation R A
  /-- The right-slot antiderivation component. -/
  toAntiDeriv : RightLeibnizRightSlotAntiDerivation R A
  /-- Left-multiplication compatibility `⁅toDeriv x, y⁆ = ⁅toAntiDeriv x, y⁆`. -/
  compat' : ∀ x y : A, ⁅toDeriv x, y⁆ = ⁅toAntiDeriv x, y⁆

namespace RightLeibnizLeftCompatBiderivation

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Left-multiplication compatibility `⁅b.toDeriv x, y⁆ = ⁅b.toAntiDeriv x, y⁆`. -/
theorem compat (b : RightLeibnizLeftCompatBiderivation R A) (x y : A) :
    ⁅b.toDeriv x, y⁆ = ⁅b.toAntiDeriv x, y⁆ := b.compat' x y

/-- The zero left-compatible biderivation. -/
instance instZero : Zero (RightLeibnizLeftCompatBiderivation R A) :=
  ⟨⟨0, 0, fun _ _ ↦ rfl⟩⟩

/-- Inhabited instance for `RightLeibnizLeftCompatBiderivation R A`. -/
instance instInhabited : Inhabited (RightLeibnizLeftCompatBiderivation R A) := ⟨0⟩

/-- Componentwise sum of two left-compatible biderivations. -/
instance instAdd : Add (RightLeibnizLeftCompatBiderivation R A) :=
  ⟨fun b₁ b₂ ↦ ⟨b₁.toDeriv + b₂.toDeriv, b₁.toAntiDeriv + b₂.toAntiDeriv, fun x y ↦ by
    simp only [RightLeibnizDerivation.add_apply,
      RightLeibnizRightSlotAntiDerivation.add_apply, RightLeibnizRing.add_lie, b₁.compat,
      b₂.compat]⟩⟩

/-- Componentwise negation of a left-compatible biderivation. -/
instance instNeg : Neg (RightLeibnizLeftCompatBiderivation R A) :=
  ⟨fun b ↦ ⟨-b.toDeriv, -b.toAntiDeriv, fun x y ↦ by
    simp only [RightLeibnizDerivation.neg_apply,
      RightLeibnizRightSlotAntiDerivation.neg_apply, RightLeibnizRing.neg_lie, b.compat]⟩⟩

/-- Componentwise difference of two left-compatible biderivations. -/
instance instSub : Sub (RightLeibnizLeftCompatBiderivation R A) :=
  ⟨fun b₁ b₂ ↦ ⟨b₁.toDeriv - b₂.toDeriv, b₁.toAntiDeriv - b₂.toAntiDeriv, fun x y ↦ by
    simp only [RightLeibnizDerivation.sub_apply,
      RightLeibnizRightSlotAntiDerivation.sub_apply, RightLeibnizRing.sub_lie, b₁.compat,
      b₂.compat]⟩⟩

/-- `R`-scalar multiplication on left-compatible biderivations. -/
instance instSMul : SMul R (RightLeibnizLeftCompatBiderivation R A) :=
  ⟨fun r b ↦ ⟨r • b.toDeriv, r • b.toAntiDeriv, fun x y ↦ by
    simp only [RightLeibnizDerivation.smul_apply,
      RightLeibnizRightSlotAntiDerivation.smul_apply, RightLeibnizAlgebra.smul_lie, b.compat]⟩⟩

@[simp] theorem toDeriv_zero : (0 : RightLeibnizLeftCompatBiderivation R A).toDeriv = 0 := rfl

@[simp] theorem toAntiDeriv_zero :
    (0 : RightLeibnizLeftCompatBiderivation R A).toAntiDeriv = 0 := rfl

@[simp] theorem toDeriv_add (b₁ b₂ : RightLeibnizLeftCompatBiderivation R A) :
    (b₁ + b₂).toDeriv = b₁.toDeriv + b₂.toDeriv := rfl

@[simp] theorem toAntiDeriv_add (b₁ b₂ : RightLeibnizLeftCompatBiderivation R A) :
    (b₁ + b₂).toAntiDeriv = b₁.toAntiDeriv + b₂.toAntiDeriv := rfl

@[simp] theorem toDeriv_neg (b : RightLeibnizLeftCompatBiderivation R A) :
    (-b).toDeriv = -b.toDeriv := rfl

@[simp] theorem toAntiDeriv_neg (b : RightLeibnizLeftCompatBiderivation R A) :
    (-b).toAntiDeriv = -b.toAntiDeriv := rfl

@[simp] theorem toDeriv_sub (b₁ b₂ : RightLeibnizLeftCompatBiderivation R A) :
    (b₁ - b₂).toDeriv = b₁.toDeriv - b₂.toDeriv := rfl

@[simp] theorem toAntiDeriv_sub (b₁ b₂ : RightLeibnizLeftCompatBiderivation R A) :
    (b₁ - b₂).toAntiDeriv = b₁.toAntiDeriv - b₂.toAntiDeriv := rfl

@[simp] theorem toDeriv_smul (r : R) (b : RightLeibnizLeftCompatBiderivation R A) :
    (r • b).toDeriv = r • b.toDeriv := rfl

@[simp] theorem toAntiDeriv_smul (r : R) (b : RightLeibnizLeftCompatBiderivation R A) :
    (r • b).toAntiDeriv = r • b.toAntiDeriv := rfl

/-- `AddCommGroup` structure on `RightLeibnizLeftCompatBiderivation R A`. -/
instance instAddCommGroup : AddCommGroup (RightLeibnizLeftCompatBiderivation R A) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Module R` structure on `RightLeibnizLeftCompatBiderivation R A`. -/
instance instModule : Module R (RightLeibnizLeftCompatBiderivation R A) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- Right Leibniz bracket `⟦(d, D), (d', D')⟧ = (d ∘ d' - d' ∘ d, D ∘ d' - d' ∘ D)` on
`RightLeibnizLeftCompatBiderivation R A`. -/
instance instBracket :
    Bracket (RightLeibnizLeftCompatBiderivation R A)
      (RightLeibnizLeftCompatBiderivation R A) where
  bracket b₁ b₂ :=
    ⟨⁅b₁.toDeriv, b₂.toDeriv⁆,
      ⟨(b₁.toAntiDeriv : A →ₗ[R] A).comp (b₂.toDeriv : A →ₗ[R] A) -
          (b₂.toDeriv : A →ₗ[R] A).comp (b₁.toAntiDeriv : A →ₗ[R] A),
        fun a b ↦ by
          simp only [LinearMap.sub_apply, LinearMap.comp_apply,
            RightLeibnizDerivation.coe_toLinearMap,
            RightLeibnizRightSlotAntiDerivation.coe_toLinearMap,
            RightLeibnizDerivation.map_lie, RightLeibnizRightSlotAntiDerivation.map_lie,
            map_add, map_sub, RightLeibnizRing.lie_sub]
          abel⟩,
      fun x y ↦ by
        have h1 : ⁅b₁.toDeriv (b₂.toDeriv x), y⁆ = ⁅b₁.toAntiDeriv (b₂.toDeriv x), y⁆ :=
          b₁.compat (b₂.toDeriv x) y
        have h2a := b₂.toDeriv.map_lie (b₁.toDeriv x) y
        have h2b := b₂.toDeriv.map_lie (b₁.toAntiDeriv x) y
        rw [b₁.compat x y, b₁.compat x (b₂.toDeriv y), h2b] at h2a
        have h2 : ⁅b₂.toDeriv (b₁.toDeriv x), y⁆ = ⁅b₂.toDeriv (b₁.toAntiDeriv x), y⁆ :=
          add_right_cancel h2a.symm
        rw [RightLeibnizDerivation.bracket_apply, RightLeibnizRing.sub_lie, h1, h2]
        exact (RightLeibnizRing.sub_lie _ _ y).symm⟩

@[simp] theorem toDeriv_lie (b₁ b₂ : RightLeibnizLeftCompatBiderivation R A) :
    ⁅b₁, b₂⁆.toDeriv = ⁅b₁.toDeriv, b₂.toDeriv⁆ := rfl

@[simp] theorem toAntiDeriv_lie_apply (b₁ b₂ : RightLeibnizLeftCompatBiderivation R A) (x : A) :
    ⁅b₁, b₂⁆.toAntiDeriv x = b₁.toAntiDeriv (b₂.toDeriv x) - b₂.toDeriv (b₁.toAntiDeriv x) := rfl

/-- `RightLeibnizRing` structure on `RightLeibnizLeftCompatBiderivation R A`. -/
instance instRightLeibnizRing : RightLeibnizRing (RightLeibnizLeftCompatBiderivation R A) where
  add_lie b₁ b₂ b₃ := by
    ext x
    · rw [toDeriv_lie, toDeriv_add, add_lie]
      rfl
    · simp only [toAntiDeriv_lie_apply, toAntiDeriv_add,
        RightLeibnizRightSlotAntiDerivation.add_apply, map_add]
      abel
  lie_add b₁ b₂ b₃ := by
    ext x
    · rw [toDeriv_lie, toDeriv_add, lie_add]
      rfl
    · simp only [toAntiDeriv_lie_apply, toDeriv_add, toAntiDeriv_add,
        RightLeibnizDerivation.add_apply, RightLeibnizRightSlotAntiDerivation.add_apply, map_add]
      abel
  lie_leibniz b₁ b₂ b₃ := by
    ext x
    · rw [toDeriv_lie, toDeriv_lie, toDeriv_sub,
        LieRing.toRightLeibnizRing.lie_leibniz b₁.toDeriv b₂.toDeriv b₃.toDeriv]
      rfl
    · simp only [toAntiDeriv_sub, RightLeibnizRightSlotAntiDerivation.sub_apply,
        toAntiDeriv_lie_apply, toDeriv_lie, RightLeibnizDerivation.bracket_apply, map_sub]
      abel

/-- `RightLeibnizAlgebra R` structure on `RightLeibnizLeftCompatBiderivation R A`. -/
instance instRightLeibnizAlgebra :
    RightLeibnizAlgebra R (RightLeibnizLeftCompatBiderivation R A) where
  smul_lie r b₁ b₂ := by
    ext x
    · rw [toDeriv_lie, toDeriv_smul, smul_lie]
      rfl
    · simp [smul_sub]
  lie_smul r b₁ b₂ := by
    ext x
    · rw [toDeriv_lie, toDeriv_smul, lie_smul]
      rfl
    · simp [smul_sub]

variable (R A) in
/-- Canonical `R`-linear embedding
`RightLeibnizLeftCompatBiderivation R A →ₗ[R] (A →ₗ[R] A) × (A →ₗ[R] A)`. -/
def toLinearPair :
    RightLeibnizLeftCompatBiderivation R A →ₗ[R] (A →ₗ[R] A) × (A →ₗ[R] A) where
  toFun b := ((b.toDeriv : A →ₗ[R] A), (b.toAntiDeriv : A →ₗ[R] A))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toLinearPair_apply (b : RightLeibnizLeftCompatBiderivation R A) :
    toLinearPair R A b = ((b.toDeriv : A →ₗ[R] A), (b.toAntiDeriv : A →ₗ[R] A)) := rfl

/-- `toLinearPair R A` is injective. -/
theorem toLinearPair_injective : Function.Injective (toLinearPair R A) := fun _ _ h ↦ by
  ext x
  · exact DFunLike.congr_fun (congrArg Prod.fst h) x
  · exact DFunLike.congr_fun (congrArg Prod.snd h) x

variable (R A) in
/-- The `R`-submodule of `(A →ₗ[R] A) × (A →ₗ[R] A)` consisting of left-compatible
biderivations. -/
def biderivationSubmodule : Submodule R ((A →ₗ[R] A) × (A →ₗ[R] A)) where
  carrier := {p | p.1 ∈ RightLeibnizDerivation.derivationSubmodule R A ∧
    p.2 ∈ RightLeibnizRightSlotAntiDerivation.antiDerivationSubmodule R A ∧
    ∀ x y : A, ⁅p.1 x, y⁆ = ⁅p.2 x, y⁆}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' ha hb :=
    ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2.1 hb.2.1, fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, RightLeibnizRing.add_lie,
        ha.2.2 x y, hb.2.2 x y]⟩
  smul_mem' r _ ha :=
    ⟨Submodule.smul_mem _ r ha.1, Submodule.smul_mem _ r ha.2.1, fun x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply,
        RightLeibnizAlgebra.smul_lie, ha.2.2 x y]⟩

@[simp, grind =] theorem mem_biderivationSubmodule_iff {p : (A →ₗ[R] A) × (A →ₗ[R] A)} :
    p ∈ biderivationSubmodule R A ↔
      p.1 ∈ RightLeibnizDerivation.derivationSubmodule R A ∧
        p.2 ∈ RightLeibnizRightSlotAntiDerivation.antiDerivationSubmodule R A ∧
        ∀ x y : A, ⁅p.1 x, y⁆ = ⁅p.2 x, y⁆ := Iff.rfl

variable (R A) in
/-- Canonical `R`-linear equivalence between `RightLeibnizLeftCompatBiderivation R A` and
`biderivationSubmodule R A`. -/
def equivSubmodule :
    RightLeibnizLeftCompatBiderivation R A ≃ₗ[R] biderivationSubmodule R A where
  toFun b := ⟨toLinearPair R A b, b.toDeriv.leibniz', b.toAntiDeriv.antideriv', b.compat⟩
  invFun p := ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2.1⟩, p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem equivSubmodule_apply_coe (b : RightLeibnizLeftCompatBiderivation R A) :
    ((equivSubmodule R A b : biderivationSubmodule R A) : (A →ₗ[R] A) × (A →ₗ[R] A)) =
      ((b.toDeriv : A →ₗ[R] A), (b.toAntiDeriv : A →ₗ[R] A)) := rfl

@[simp] theorem coe_toDeriv_equivSubmodule_symm (p : biderivationSubmodule R A) :
    (((equivSubmodule R A).symm p).toDeriv : A →ₗ[R] A) = p.val.1 := rfl

@[simp] theorem coe_toAntiDeriv_equivSubmodule_symm (p : biderivationSubmodule R A) :
    (((equivSubmodule R A).symm p).toAntiDeriv : A →ₗ[R] A) = p.val.2 := rfl

@[simp] theorem equivSubmodule_symm_toDeriv (p : biderivationSubmodule R A) (x : A) :
    ((equivSubmodule R A).symm p).toDeriv x = p.val.1 x := rfl

@[simp] theorem equivSubmodule_symm_toAntiDeriv (p : biderivationSubmodule R A) (x : A) :
    ((equivSubmodule R A).symm p).toAntiDeriv x = p.val.2 x := rfl

/-- Over any nontrivial commutative ring `R`, the left-compatible biderivation right Leibniz
algebra of `RightLeibnizWitness R` is non-Lie (`∃ b, ⁅b, b⁆ ≠ 0`). -/
theorem witness_exists_lie_self_ne_zero [Nontrivial R] :
    ∃ b : RightLeibnizLeftCompatBiderivation R (RightLeibnizWitness R), ⁅b, b⁆ ≠ 0 := by
  let dFun : RightLeibnizWitness R →ₗ[R] RightLeibnizWitness R :=
    ⟨⟨fun x ↦ ⟨x.fst, x.fst + 2 * x.snd⟩,
      fun _ _ ↦ by ext <;> simp; ring⟩,
      fun _ _ ↦ by ext <;> simp; ring⟩
  let dAntiFun : RightLeibnizWitness R →ₗ[R] RightLeibnizWitness R :=
    ⟨⟨fun x ↦ ⟨x.fst, 0⟩, fun _ _ ↦ by ext <;> simp⟩,
      fun _ _ ↦ by ext <;> simp⟩
  let d : RightLeibnizDerivation R (RightLeibnizWitness R) :=
    ⟨dFun, fun _ _ ↦ by ext <;> simp [dFun]; ring⟩
  let dAnti : RightLeibnizRightSlotAntiDerivation R (RightLeibnizWitness R) :=
    ⟨dAntiFun, fun _ _ ↦ by ext <;> simp [dAntiFun, mul_comm]⟩
  refine ⟨⟨d, dAnti, fun _ _ ↦ by ext <;> simp [d, dAnti, dFun, dAntiFun]⟩, fun h ↦ ?_⟩
  have hval := congrArg (fun z : RightLeibnizLeftCompatBiderivation R (RightLeibnizWitness R) ↦
    (z.toAntiDeriv ⟨1, 0⟩).snd) h
  simp only [toAntiDeriv_lie_apply, toAntiDeriv_zero,
    RightLeibnizRightSlotAntiDerivation.zero_apply, RightLeibnizWitness.zero_snd] at hval
  have hcomp1 : dAnti (d ⟨1, 0⟩) = ⟨1, 0⟩ := by ext <;> simp [d, dAnti, dFun, dAntiFun]
  have hcomp2 : d (dAnti ⟨1, 0⟩) = ⟨1, 1⟩ := by ext <;> simp [d, dAnti, dFun, dAntiFun]
  change ((dAnti (d ⟨1, 0⟩) - d (dAnti ⟨1, 0⟩) : RightLeibnizWitness R)).snd = 0 at hval
  rw [hcomp1, hcomp2] at hval
  simp only [RightLeibnizWitness.sub_snd, zero_sub, neg_eq_zero] at hval
  exact one_ne_zero hval

/-- Over a Lie algebra `L`, left-compatible biderivations are isomorphic as a right Leibniz
algebra to Loday's right-compatible biderivations `RightLeibnizBiderivation R L`. -/
def equivBiderivationOfLie {L : Type v} [LieRing L] [LieAlgebra R L] :
    RightLeibnizEquiv R (RightLeibnizLeftCompatBiderivation R L)
      (RightLeibnizBiderivation R L) where
  toFun b :=
    ⟨b.toDeriv, RightLeibnizRightSlotAntiDerivation.equivAntiDerivationOfLie b.toAntiDeriv,
      fun x y ↦ by
        rw [RightLeibnizRightSlotAntiDerivation.equivAntiDerivationOfLie_apply,
          ← lie_skew x (b.toDeriv y), ← lie_skew x (b.toAntiDeriv y), b.compat y x]⟩
  invFun b :=
    ⟨b.der, RightLeibnizRightSlotAntiDerivation.equivAntiDerivationOfLie.symm b.antiDer,
      fun x y ↦ by
        rw [RightLeibnizRightSlotAntiDerivation.equivAntiDerivationOfLie_symm_apply,
          ← lie_skew (b.der x) y, ← lie_skew (b.antiDer x) y, b.compat y x]⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  map_lie' b₁ b₂ := by
    apply RightLeibnizBiderivation.ext
    · rfl
    · ext x
      simp only [RightLeibnizBiderivation.bracket_antiDer,
        RightLeibnizAntiDerivation.lieDeriv_apply,
        RightLeibnizRightSlotAntiDerivation.equivAntiDerivationOfLie_apply,
        toAntiDeriv_lie_apply]

@[simp] theorem equivBiderivationOfLie_toDeriv {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : RightLeibnizLeftCompatBiderivation R L) :
    (equivBiderivationOfLie b).der = b.toDeriv := rfl

@[simp] theorem equivBiderivationOfLie_toAntiDeriv {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : RightLeibnizLeftCompatBiderivation R L) :
    (equivBiderivationOfLie b).antiDer =
      RightLeibnizRightSlotAntiDerivation.equivAntiDerivationOfLie b.toAntiDeriv := rfl

@[simp] theorem equivBiderivationOfLie_symm_toDeriv {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : RightLeibnizBiderivation R L) :
    (equivBiderivationOfLie.symm b).toDeriv = b.der := rfl

@[simp] theorem equivBiderivationOfLie_symm_toAntiDeriv {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : RightLeibnizBiderivation R L) :
    (equivBiderivationOfLie.symm b).toAntiDeriv =
      RightLeibnizRightSlotAntiDerivation.equivAntiDerivationOfLie.symm b.antiDer := rfl

end RightLeibnizLeftCompatBiderivation

/-! ### Functoriality under right Leibniz isomorphisms -/

namespace RightLeibnizEquiv

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
variable [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
variable [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]

private lemma map_lie_symm (e : RightLeibnizEquiv R A₁ A₂) (x y : A₂) :
    e.symm ⁅x, y⁆ = ⁅e.symm x, e.symm y⁆ :=
  (RightLeibnizEquiv.symm e).map_lie x y

private lemma map_conj_toFun (e : RightLeibnizEquiv R A₁ A₂) (f : A₁ →ₗ[R] A₁) (x : A₂) :
    e.toLinearEquiv.conj f x = e (f (e.symm x)) := by
  rw [LinearEquiv.conj_apply_apply]; rfl

private lemma map_conj_invFun (e : RightLeibnizEquiv R A₁ A₂) (f : A₂ →ₗ[R] A₂) (x : A₁) :
    e.toLinearEquiv.symm.conj f x = e.symm (f (e x)) := by
  rw [LinearEquiv.conj_apply_apply]; rfl

/-- Conjugation by a right Leibniz isomorphism induces a Lie algebra isomorphism of derivation
algebras. -/
def derivLieEquiv (e : RightLeibnizEquiv R A₁ A₂) :
    RightLeibnizDerivation R A₁ ≃ₗ⁅R⁆ RightLeibnizDerivation R A₂ where
  toFun D := ⟨e.toLinearEquiv.conj D, fun a b ↦ by
    rw [map_conj_toFun, map_conj_toFun, map_conj_toFun, map_lie_symm]
    change e (D ⁅e.symm a, e.symm b⁆) = _
    rw [D.map_lie, map_add, e.map_lie, e.map_lie, apply_symm_apply, apply_symm_apply]
    rfl⟩
  invFun D := ⟨e.toLinearEquiv.symm.conj D, fun a b ↦ by
    rw [map_conj_invFun, map_conj_invFun, map_conj_invFun, e.map_lie]
    change e.symm (D ⁅e a, e b⁆) = _
    rw [D.map_lie, map_add, map_lie_symm, map_lie_symm, symm_apply_apply, symm_apply_apply]
    rfl⟩
  left_inv D := RightLeibnizDerivation.ext fun x ↦ by
    change e.symm (e (D (e.symm (e x)))) = D x
    simp
  right_inv D := RightLeibnizDerivation.ext fun x ↦ by
    change e (e.symm (D (e (e.symm x)))) = D x
    simp
  map_add' _ _ := RightLeibnizDerivation.ext fun _ ↦ by simp [LinearEquiv.conj_apply_apply]
  map_smul' _ _ := RightLeibnizDerivation.ext fun _ ↦ by simp [LinearEquiv.conj_apply_apply]
  map_lie' {D₁ D₂} := RightLeibnizDerivation.ext fun x ↦ by
    change e (D₁ (D₂ (e.symm x)) - D₂ (D₁ (e.symm x))) =
      e (D₁ (e.symm (e (D₂ (e.symm x))))) - e (D₂ (e.symm (e (D₁ (e.symm x)))))
    simp [map_sub]

@[simp] theorem derivLieEquiv_apply (e : RightLeibnizEquiv R A₁ A₂)
    (D : RightLeibnizDerivation R A₁) (x : A₂) :
    e.derivLieEquiv D x = e (D (e.symm x)) := by
  change e.toLinearEquiv.conj (D : A₁ →ₗ[R] A₁) x = _
  exact map_conj_toFun e (D : A₁ →ₗ[R] A₁) x

@[simp] theorem derivLieEquiv_symm_apply (e : RightLeibnizEquiv R A₁ A₂)
    (D : RightLeibnizDerivation R A₂) (x : A₁) :
    e.derivLieEquiv.symm D x = e.symm (D (e x)) := by
  change e.toLinearEquiv.symm.conj (D : A₂ →ₗ[R] A₂) x = _
  exact map_conj_invFun e (D : A₂ →ₗ[R] A₂) x

/-- Conjugation by a right Leibniz isomorphism induces a linear equivalence of right-slot
antiderivation modules. -/
def rightSlotAntiDerivLinearEquiv (e : RightLeibnizEquiv R A₁ A₂) :
    RightLeibnizRightSlotAntiDerivation R A₁ ≃ₗ[R]
      RightLeibnizRightSlotAntiDerivation R A₂ where
  toFun D := ⟨e.toLinearEquiv.conj D, fun a b ↦ by
    rw [map_conj_toFun, map_conj_toFun, map_conj_toFun, map_lie_symm]
    change e (D ⁅e.symm a, e.symm b⁆) = _
    rw [D.map_lie, map_sub, e.map_lie, e.map_lie, apply_symm_apply, apply_symm_apply]
    rfl⟩
  invFun D := ⟨e.toLinearEquiv.symm.conj D, fun a b ↦ by
    rw [map_conj_invFun, map_conj_invFun, map_conj_invFun, e.map_lie]
    change e.symm (D ⁅e a, e b⁆) = _
    rw [D.map_lie, map_sub, map_lie_symm, map_lie_symm, symm_apply_apply, symm_apply_apply]
    rfl⟩
  left_inv D := RightLeibnizRightSlotAntiDerivation.ext fun x ↦ by
    change e.symm (e (D (e.symm (e x)))) = D x
    simp
  right_inv D := RightLeibnizRightSlotAntiDerivation.ext fun x ↦ by
    change e (e.symm (D (e (e.symm x)))) = D x
    simp
  map_add' _ _ := RightLeibnizRightSlotAntiDerivation.ext fun _ ↦ by
    simp [LinearEquiv.conj_apply_apply]
  map_smul' _ _ := RightLeibnizRightSlotAntiDerivation.ext fun _ ↦ by
    simp [LinearEquiv.conj_apply_apply]

@[simp] theorem rightSlotAntiDerivLinearEquiv_apply (e : RightLeibnizEquiv R A₁ A₂)
    (D : RightLeibnizRightSlotAntiDerivation R A₁) (x : A₂) :
    e.rightSlotAntiDerivLinearEquiv D x = e (D (e.symm x)) := by
  change e.toLinearEquiv.conj (D : A₁ →ₗ[R] A₁) x = _
  exact map_conj_toFun e (D : A₁ →ₗ[R] A₁) x

@[simp] theorem rightSlotAntiDerivLinearEquiv_symm_apply (e : RightLeibnizEquiv R A₁ A₂)
    (D : RightLeibnizRightSlotAntiDerivation R A₂) (x : A₁) :
    e.rightSlotAntiDerivLinearEquiv.symm D x = e.symm (D (e x)) := by
  change e.toLinearEquiv.symm.conj (D : A₂ →ₗ[R] A₂) x = _
  exact map_conj_invFun e (D : A₂ →ₗ[R] A₂) x

/-- Conjugation by a right Leibniz isomorphism induces a linear equivalence of left-compatible
biderivation modules. -/
def leftCompatBiderivEquiv (e : RightLeibnizEquiv R A₁ A₂) :
    RightLeibnizLeftCompatBiderivation R A₁ ≃ₗ[R]
      RightLeibnizLeftCompatBiderivation R A₂ where
  toFun b :=
    ⟨e.derivLieEquiv b.toDeriv, e.rightSlotAntiDerivLinearEquiv b.toAntiDeriv, fun x y ↦ by
      simp only [derivLieEquiv_apply, rightSlotAntiDerivLinearEquiv_apply]
      rw [← e.apply_symm_apply y, ← e.map_lie, ← e.map_lie, b.compat (e.symm x) (e.symm y)]⟩
  invFun b :=
    ⟨e.derivLieEquiv.symm b.toDeriv, e.rightSlotAntiDerivLinearEquiv.symm b.toAntiDeriv,
      fun x y ↦ by
        simp only [derivLieEquiv_symm_apply, rightSlotAntiDerivLinearEquiv_symm_apply]
        rw [← e.symm_apply_apply y, ← e.map_lie_symm, ← e.map_lie_symm, b.compat (e x) (e y)]⟩
  left_inv _ := by ext x <;> simp
  right_inv _ := by ext x <;> simp
  map_add' _ _ := by ext x <;> simp
  map_smul' _ _ := by ext x <;> simp

@[simp] theorem leftCompatBiderivEquiv_toDeriv (e : RightLeibnizEquiv R A₁ A₂)
    (b : RightLeibnizLeftCompatBiderivation R A₁) :
    (e.leftCompatBiderivEquiv b).toDeriv = e.derivLieEquiv b.toDeriv := rfl

@[simp] theorem leftCompatBiderivEquiv_toAntiDeriv (e : RightLeibnizEquiv R A₁ A₂)
    (b : RightLeibnizLeftCompatBiderivation R A₁) :
    (e.leftCompatBiderivEquiv b).toAntiDeriv = e.rightSlotAntiDerivLinearEquiv b.toAntiDeriv := rfl

@[simp] theorem leftCompatBiderivEquiv_symm_toDeriv (e : RightLeibnizEquiv R A₁ A₂)
    (b : RightLeibnizLeftCompatBiderivation R A₂) :
    (e.leftCompatBiderivEquiv.symm b).toDeriv = e.derivLieEquiv.symm b.toDeriv := rfl

@[simp] theorem leftCompatBiderivEquiv_symm_toAntiDeriv (e : RightLeibnizEquiv R A₁ A₂)
    (b : RightLeibnizLeftCompatBiderivation R A₂) :
    (e.leftCompatBiderivEquiv.symm b).toAntiDeriv =
      e.rightSlotAntiDerivLinearEquiv.symm b.toAntiDeriv := rfl

/-- Conjugation by `e` promotes `e.leftCompatBiderivEquiv` to a `RightLeibnizEquiv` of
left-compatible biderivation algebras. -/
def leftCompatBiderivLeibnizEquiv (e : RightLeibnizEquiv R A₁ A₂) :
    RightLeibnizEquiv R (RightLeibnizLeftCompatBiderivation R A₁)
      (RightLeibnizLeftCompatBiderivation R A₂) where
  toLinearEquiv := e.leftCompatBiderivEquiv
  map_lie' b₁ b₂ := by
    ext x
    · rw [RightLeibnizLeftCompatBiderivation.toDeriv_lie]
      change (e.leftCompatBiderivEquiv ⁅b₁, b₂⁆).toDeriv x =
        ⁅e.leftCompatBiderivEquiv b₁, e.leftCompatBiderivEquiv b₂⁆.toDeriv x
      simp [e.derivLieEquiv.map_lie]
    · change (e.leftCompatBiderivEquiv ⁅b₁, b₂⁆).toAntiDeriv x =
        ⁅e.leftCompatBiderivEquiv b₁, e.leftCompatBiderivEquiv b₂⁆.toAntiDeriv x
      simp [map_sub]

@[simp] theorem leftCompatBiderivLeibnizEquiv_apply (e : RightLeibnizEquiv R A₁ A₂)
    (b : RightLeibnizLeftCompatBiderivation R A₁) :
    e.leftCompatBiderivLeibnizEquiv b = e.leftCompatBiderivEquiv b := rfl

end RightLeibnizEquiv

/-! ### Two-sided ideals and indecomposability under 1-dimensional derived center -/

namespace RightLeibnizAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

variable (R A) in
/-- A submodule `I` of a right Leibniz algebra `A` is a two-sided ideal when it is stable under
left and right bracket multiplication by arbitrary elements of `A`. -/
def IsTwoSidedIdeal (I : Submodule R A) : Prop :=
  (∀ u ∈ I, ∀ x : A, ⁅u, x⁆ ∈ I) ∧ (∀ x : A, ∀ u ∈ I, ⁅x, u⁆ ∈ I)

@[simp, grind =] theorem isTwoSidedIdeal_iff {I : Submodule R A} :
    IsTwoSidedIdeal R A I ↔
      (∀ u ∈ I, ∀ x : A, ⁅u, x⁆ ∈ I) ∧ (∀ x : A, ∀ u ∈ I, ⁅x, u⁆ ∈ I) := Iff.rfl

private theorem eq_zero_of_disjoint_ideals {I J : Submodule R A}
    (hI : IsTwoSidedIdeal R A I) (hJ : IsTwoSidedIdeal R A J) (hIJ : I ⊓ J = ⊥)
    {u v : A} (hu : u ∈ I) (hv : v ∈ J) : ⁅u, v⁆ = 0 := by
  rw [← Submodule.mem_bot R, ← hIJ]
  exact ⟨hI.1 u hu v, hJ.2 u v hv⟩

private lemma sub_eq_bot_or_top_of_finrank_one {K : Type u} {B : Type v}
    [Field K] [RightLeibnizRing B] [RightLeibnizAlgebra K B]
    (hdim : Module.finrank K (lowerCentralSeries K B 1) = 1)
    {S : Submodule K B} (hS : S ≤ lowerCentralSeries K B 1) :
    S = ⊥ ∨ S = lowerCentralSeries K B 1 := by
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    have hpos_dim : 0 < Module.finrank K (lowerCentralSeries K B 1) := by
      rw [hdim]
      exact Nat.zero_lt_one
    have hfin : Module.Finite K (lowerCentralSeries K B 1) :=
      Module.finite_of_finrank_pos hpos_dim
    have hne : ∃ v ∈ S, v ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hbot (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr (hnone x hx))
    obtain ⟨v, hvS, hv0⟩ := hne
    have hv_lcs : v ∈ lowerCentralSeries K B 1 := hS hvS
    have hspan_le : Submodule.span K ({⟨v, hv_lcs⟩} : Set (lowerCentralSeries K B 1)) ≤
        S.comap (lowerCentralSeries K B 1).subtype :=
      Submodule.span_le.mpr fun _ hmem ↦ by
        rcases Set.mem_singleton_iff.mp hmem with rfl
        exact hvS
    have h1_le : 1 ≤ Module.finrank K (S.comap (lowerCentralSeries K B 1).subtype) := by
      have hpos : Module.finrank K
          (Submodule.span K ({⟨v, hv_lcs⟩} : Set (lowerCentralSeries K B 1))) = 1 :=
        finrank_span_singleton fun h0 ↦ hv0 (congrArg Subtype.val h0)
      calc
        1 = Module.finrank K
            (Submodule.span K ({⟨v, hv_lcs⟩} : Set (lowerCentralSeries K B 1))) := hpos.symm
        _ ≤ Module.finrank K (S.comap (lowerCentralSeries K B 1).subtype) :=
          Submodule.finrank_mono hspan_le
    have hle_1 : Module.finrank K (S.comap (lowerCentralSeries K B 1).subtype) ≤ 1 := by
      have hle := Submodule.finrank_le (S.comap (lowerCentralSeries K B 1).subtype)
      rw [hdim] at hle
      exact hle
    have htop := Submodule.eq_top_of_finrank_eq ((le_antisymm hle_1 h1_le).trans hdim.symm)
    refine le_antisymm hS fun x hx ↦ ?_
    have hmem : (⟨x, hx⟩ : lowerCentralSeries K B 1) ∈
        S.comap (lowerCentralSeries K B 1).subtype := htop ▸ Submodule.mem_top
    exact hmem

private lemma le_center_of_bracketSubmodule_eq_bot {K : Type u} {B : Type v}
    [Field K] [RightLeibnizRing B] [RightLeibnizAlgebra K B]
    {U V : Submodule K B}
    (hUV : ∀ u, u ∈ U → ∀ v, v ∈ V → ⁅u, v⁆ = 0)
    (hVU : ∀ u, u ∈ U → ∀ v, v ∈ V → ⁅v, u⁆ = 0)
    (hUVtop : U ⊔ V = ⊤) (hUU0 : bracketSubmodule K B U U = ⊥) :
    U ≤ center K B := fun u hu ↦ by
  have hUU : ∀ u' ∈ U, ⁅u, u'⁆ = 0 ∧ ⁅u', u⁆ = 0 := fun u' hu' ↦
    ⟨(Submodule.mem_bot K).mp (hUU0 ▸ lie_mem_bracketSubmodule hu hu'),
      (Submodule.mem_bot K).mp (hUU0 ▸ lie_mem_bracketSubmodule hu' hu)⟩
  rw [mem_center_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp (hUVtop ▸ Submodule.mem_top (x := x))
  · rw [RightLeibnizRing.lie_add, (hUU u' hu').1, hUV u hu v' hv', add_zero]
  · rw [RightLeibnizRing.add_lie, (hUU u' hu').2, hVU u hu v' hv', zero_add]

/-- If `A = I ⊕ J` is a direct-sum decomposition into two-sided ideals over a field `K` and
`lowerCentralSeries K A 1` is 1-dimensional and contains `center K A`, then the decomposition is
trivial (`I = ⊥ ∨ I = ⊤`). -/
theorem eq_bot_or_eq_top_of_ideal_decomp_of_finrank_center {K : Type u} {B : Type v}
    [Field K] [RightLeibnizRing B] [RightLeibnizAlgebra K B]
    {I J : Submodule K B} (hI : IsTwoSidedIdeal K B I) (hJ : IsTwoSidedIdeal K B J)
    (hsup : I ⊔ J = ⊤) (hinf : I ⊓ J = ⊥)
    (hdim : Module.finrank K (lowerCentralSeries K B 1) = 1)
    (hcz : center K B ≤ lowerCentralSeries K B 1) :
    I = ⊥ ∨ I = ⊤ := by
  have hdisj : ∀ u, u ∈ I → ∀ v, v ∈ J → ⁅u, v⁆ = 0 := fun _ hu _ hv ↦
    eq_zero_of_disjoint_ideals hI hJ hinf hu hv
  have hdisjR : ∀ u, u ∈ I → ∀ v, v ∈ J → ⁅v, u⁆ = 0 := fun _ hu _ hv ↦
    eq_zero_of_disjoint_ideals hJ hI (inf_comm I J ▸ hinf) hv hu
  have hlcs_eq :
      lowerCentralSeries K B 1 = bracketSubmodule K B I I ⊔ bracketSubmodule K B J J := by
    rw [lowerCentralSeries_succ, lowerCentralSeries_zero, ← hsup, bracketSubmodule_sup_left,
      bracketSubmodule_sup_right, bracketSubmodule_sup_right]
    have hIJ0 : bracketSubmodule K B I J = ⊥ :=
      eq_bot_iff.mpr (bracketSubmodule_le_iff.mpr fun u hu v hv ↦ by
        rw [hdisj u hu v hv]; exact Submodule.zero_mem _)
    have hJI0 : bracketSubmodule K B J I = ⊥ :=
      eq_bot_iff.mpr (bracketSubmodule_le_iff.mpr fun v hv u hu ↦ by
        rw [hdisjR u hu v hv]; exact Submodule.zero_mem _)
    rw [hIJ0, hJI0, sup_bot_eq, bot_sup_eq]
  have hII_le : bracketSubmodule K B I I ≤ I :=
    bracketSubmodule_le_iff.mpr fun u hu v _ ↦ hI.1 u hu v
  have hJJ_le : bracketSubmodule K B J J ≤ J :=
    bracketSubmodule_le_iff.mpr fun u hu v _ ↦ hJ.1 u hu v
  rcases sub_eq_bot_or_top_of_finrank_one hdim
      (hlcs_eq ▸ le_sup_left : bracketSubmodule K B I I ≤ lowerCentralSeries K B 1) with
      hII0 | hII_top <;>
    rcases sub_eq_bot_or_top_of_finrank_one hdim
        (hlcs_eq ▸ le_sup_right : bracketSubmodule K B J J ≤ lowerCentralSeries K B 1) with
        hJJ0 | hJJ_top
  · exfalso
    have hlcs0 : lowerCentralSeries K B 1 = ⊥ := by rw [hlcs_eq, hII0, hJJ0, bot_sup_eq]
    rw [hlcs0, finrank_bot] at hdim
    omega
  · left
    have hI_le_c := le_center_of_bracketSubmodule_eq_bot hdisj hdisjR hsup hII0
    have hlcs_le_J : lowerCentralSeries K B 1 ≤ J := hJJ_top ▸ hJJ_le
    exact eq_bot_iff.mpr fun u hu ↦
      (Submodule.mem_bot K).mp <| hinf ▸ ⟨hu, hlcs_le_J (hcz (hI_le_c hu))⟩
  · right
    have hJ_le_c := le_center_of_bracketSubmodule_eq_bot
      (fun v hv u hu ↦ hdisjR u hu v hv) (fun v hv u hu ↦ hdisj u hu v hv)
      (sup_comm I J ▸ hsup) hJJ0
    have hlcs_le_I : lowerCentralSeries K B 1 ≤ I := hII_top ▸ hII_le
    have hJ_bot : J = ⊥ := eq_bot_iff.mpr fun v hv ↦
      (Submodule.mem_bot K).mp <| hinf ▸ ⟨hlcs_le_I (hcz (hJ_le_c hv)), hv⟩
    simpa [hJ_bot] using hsup
  · exfalso
    have hlcs_le_I : lowerCentralSeries K B 1 ≤ I := hII_top ▸ hII_le
    have hlcs_le_J : lowerCentralSeries K B 1 ≤ J := hJJ_top ▸ hJJ_le
    have hlcs0 : lowerCentralSeries K B 1 = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mp <| hinf ▸ ⟨hlcs_le_I hx, hlcs_le_J hx⟩
    rw [hlcs0, finrank_bot] at hdim
    omega

end RightLeibnizAlgebra
