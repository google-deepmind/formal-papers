module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-!
# Zinbiel Rings, Algebras, Symmetrized Products, Ideals, and Left-Power Filtrations

Foundational theory of Zinbiel (dual Leibniz) magmas, rings, and algebras over arbitrary
commutative semirings and commutative rings, including the bilinear bridge to `ZinbielAlgebra`,
closure under substructures, products, and homomorphisms, right-commutativity, the symmetrized
commutative associative ring, characteristic-free idempotent-freeness, ideal calculus, quotient
Zinbiel algebras, and the left-power filtration collapse onto the two-sided lower central and
lower-power series.

## Main declarations

- **Zinbiel magmas, rings, and `ZinbielAlgebra` bridges**: `IsZinbiel`, `Zinbiel.mul_zinbiel`,
  `ZinbielRing`, `ZinbielRing.ofIsZinbiel`, `Zinbiel.mulLinearMap`,
  `Zinbiel.isZinbielOp_mulLinearMap`, `Zinbiel.toZinbielAlgebra`, `ZinbielAlgebra.Alg`,
  `ZinbielAlgebra.toAlg`, `ZinbielAlgebra.ofAlg`, `ZinbielHom.equivNonUnitalAlgHom`.
- **Closure under substructures, products, and morphisms**: `Function.Surjective.isZinbiel`,
  `Function.Injective.isZinbiel`, `NonUnitalAlgEquiv.isZinbiel_iff`, and `IsZinbiel` /
  `ZinbielRing` instances on `Subsingleton`, `PUnit`, `Z × W`, `NonUnitalSubsemiring`,
  `NonUnitalSubring`, and `NonUnitalSubalgebra`.
- **Right-commutativity, symmetrized ring, and idempotent-freeness**: `Zinbiel.symmMul`,
  `Zinbiel.mul_symmMul`, `Zinbiel.mul_right_comm`, `Zinbiel.mulRight`,
  `Zinbiel.mulRight_comp_mulRight`, `Zinbiel.mulRight_commute`, `Zinbiel.symmMul_assoc`,
  `Zinbiel.Symmetrized`, `Zinbiel.toSymmetrized`, `Zinbiel.ofSymmetrized`, `Zinbiel.symmPow`,
  `Zinbiel.foldl_mul_eq_mul_foldl_symmMul`, `Zinbiel.eq_zero_of_symmMul_self`,
  `Zinbiel.eq_zero_of_mul_self`, `Zinbiel.not_exists_twoSidedIdentity`.
- **Ideals, submodule calculus, and quotients**: lattice closure of
  `NonAssocAlgebra.IsLeftIdealSubmodule`, `NonAssocAlgebra.IsRightIdealSubmodule`, and
  `NonAssocAlgebra.IsTwoSidedIdealSubmodule`, bundled `ZinbielRightIdeal` and `ZinbielIdeal`
  complete lattices, `Zinbiel.mulSubmodule_assoc_le`, `Zinbiel.mulSubmodule_right_comm`,
  `ZinbielRightIdeal.leftMulTop`, `ZinbielRightIdeal.mulIdeal`, `ZinbielIdeal.Quotient`,
  `ZinbielIdeal.mkQ`, `ZinbielIdeal.liftQ`, `ZinbielIdeal.subalgebraOrderIso`,
  `ZinbielIdeal.idealOrderIso`.
- **Left-power filtration and lower-power collapse**: `Zinbiel.leftPower`,
  `Zinbiel.rightPowerSeries`, `Zinbiel.lowerCentral`, `Zinbiel.mulSubmodule_leftPower_le`,
  `Zinbiel.mulSubmodule_leftPower_top_le`, `Zinbiel.leftPower_antitone`,
  `Zinbiel.leftPowerIdeal`, `Zinbiel.leftPower_eq_lowerCentral`, `Zinbiel.leftPower_eq_lowerPower`,
  `Zinbiel.isNilpotent_iff_exists_leftPower_eq_bot`, `Zinbiel.leftPower_map_surjective`.

## References

* David A. Towers, *Zinbiel algebras are nilpotent*, arXiv:2202.12026 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
/-! ### 1. Zinbiel magmas, rings, and `ZinbielAlgebra` bridges -/

/-- An additive magma `(Z, +, *)` is Zinbiel if it satisfies the Zinbiel identity
`(x * y) * z = x * (y * z) + x * (z * y)` for all `x, y, z : Z`. -/
class IsZinbiel (Z : Type*) [Add Z] [Mul Z] : Prop where
  /-- The Zinbiel identity `(x * y) * z = x * (y * z) + x * (z * y)`. -/
  mul_zinbiel (x y z : Z) : (x * y) * z = x * (y * z) + x * (z * y)

theorem isZinbiel_def (Z : Type*) [Add Z] [Mul Z] :
    IsZinbiel Z ↔ ∀ x y z : Z, (x * y) * z = x * (y * z) + x * (z * y) :=
  ⟨fun h ↦ h.mul_zinbiel, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem isZinbiel_iff {Z : Type*} [Add Z] [Mul Z] :
    IsZinbiel Z ↔ ∀ x y z : Z, (x * y) * z = x * (y * z) + x * (z * y) :=
  isZinbiel_def Z

/-- A Zinbiel ring is a non-unital non-associative ring satisfying the Zinbiel identity. -/
@[ext]
class ZinbielRing (Z : Type*) extends NonUnitalNonAssocRing Z, IsZinbiel Z

/-- Constructs a `ZinbielRing` instance from `NonUnitalNonAssocRing` and `IsZinbiel`. -/
@[instance_reducible]
def ZinbielRing.ofIsZinbiel {Z : Type*} [NonUnitalNonAssocRing Z] [IsZinbiel Z] :
    ZinbielRing Z where

namespace Zinbiel

/-- The Zinbiel identity `(x * y) * z = x * (y * z) + x * (z * y)` in any `IsZinbiel` magma. -/
theorem mul_zinbiel {Z : Type*} [Add Z] [Mul Z] [IsZinbiel Z] (x y z : Z) :
    (x * y) * z = x * (y * z) + x * (z * y) :=
  IsZinbiel.mul_zinbiel x y z

section BilinearBridge
variable (R Z : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]
  [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- Multiplication on a non-unital non-associative `R`-algebra as an `R`-bilinear map. -/
def mulLinearMap : Z →ₗ[R] Z →ₗ[R] Z := LinearMap.mul R Z
theorem mulLinearMap_def : mulLinearMap R Z = LinearMap.mul R Z := rfl
@[simp, grind =] theorem mulLinearMap_apply (x y : Z) : mulLinearMap R Z x y = x * y := rfl

/-- When `Z` is a Zinbiel `R`-algebra, `Zinbiel.mulLinearMap R Z` satisfies `IsZinbielOp`. -/
theorem isZinbielOp_mulLinearMap [IsZinbiel Z] : IsZinbielOp (mulLinearMap R Z) := by
  rw [isZinbielOp_iff]
  intro x y z
  rw [mulLinearMap_apply, mulLinearMap_apply, mulLinearMap_apply, mulLinearMap_apply,
    mulLinearMap_apply, IsZinbiel.mul_zinbiel, mul_add]

/-- The canonical `ZinbielAlgebra R Z` structure associated to a Zinbiel `R`-algebra `Z`. -/
def toZinbielAlgebra [IsZinbiel Z] : ZinbielAlgebra R Z :=
  ZinbielAlgebra.ofIsZinbielOp (mulLinearMap R Z) (isZinbielOp_mulLinearMap R Z)

theorem toZinbielAlgebra_def [IsZinbiel Z] :
    toZinbielAlgebra R Z =
      ZinbielAlgebra.ofIsZinbielOp (mulLinearMap R Z) (isZinbielOp_mulLinearMap R Z) := rfl
@[simp, grind =] theorem toZinbielAlgebra_prec [IsZinbiel Z] :
    (toZinbielAlgebra R Z).prec = mulLinearMap R Z := rfl
@[grind =] theorem toZinbielAlgebra_prec_apply [IsZinbiel Z] (x y : Z) :
    (toZinbielAlgebra R Z).prec x y = x * y := rfl
end BilinearBridge
end Zinbiel

namespace ZinbielAlgebra
section AlgWrapper
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Type wrapper equipping the carrier `A` of a `ZinbielAlgebra R A` with a `ZinbielRing`
instance whose multiplication is `Z.prec`. -/
def Alg (_Z : ZinbielAlgebra R A) : Type _ := A

namespace Alg
/-- Additive commutative group structure on `Z.Alg`. -/
instance instAddCommGroup (Z : ZinbielAlgebra R A) : AddCommGroup Z.Alg :=
  inferInstanceAs (AddCommGroup A)
/-- `R`-module structure on `Z.Alg`. -/
instance instModule (Z : ZinbielAlgebra R A) : Module R Z.Alg :=
  inferInstanceAs (Module R A)
/-- `Z.Alg` is inhabited by `0`. -/
instance instInhabited (Z : ZinbielAlgebra R A) : Inhabited Z.Alg := ⟨0⟩
end Alg

/-- Canonical `R`-linear equivalence `A ≃ₗ[R] Z.Alg` wrapping elements of `A` in `Z.Alg`. -/
def toAlg (_Z : ZinbielAlgebra R A) : A ≃ₗ[R] _Z.Alg := LinearEquiv.refl R A
/-- Canonical `R`-linear equivalence `Z.Alg ≃ₗ[R] A` extracting elements of `A`. -/
def ofAlg (_Z : ZinbielAlgebra R A) : _Z.Alg ≃ₗ[R] A := LinearEquiv.refl R A
@[simp, grind =] theorem toAlg_symm (Z : ZinbielAlgebra R A) : Z.toAlg.symm = Z.ofAlg := rfl
@[simp, grind =] theorem ofAlg_symm (Z : ZinbielAlgebra R A) : Z.ofAlg.symm = Z.toAlg := rfl
@[simp, grind =] theorem toAlg_ofAlg (Z : ZinbielAlgebra R A) (x : Z.Alg) :
    Z.toAlg (Z.ofAlg x) = x := rfl
@[simp, grind =] theorem ofAlg_toAlg (Z : ZinbielAlgebra R A) (x : A) :
    Z.ofAlg (Z.toAlg x) = x := rfl

namespace Alg
/-- Non-unital non-associative ring instance on `Z.Alg` with multiplication `Z.prec`. -/
instance instNonUnitalNonAssocRing (Z : ZinbielAlgebra R A) : NonUnitalNonAssocRing Z.Alg where
  __ := instAddCommGroup Z
  mul x y := Z.toAlg (Z.prec (Z.ofAlg x) (Z.ofAlg y))
  left_distrib x y z := by
    change Z.toAlg (Z.prec (Z.ofAlg x) (Z.ofAlg y + Z.ofAlg z)) =
      Z.toAlg (Z.prec (Z.ofAlg x) (Z.ofAlg y)) + Z.toAlg (Z.prec (Z.ofAlg x) (Z.ofAlg z))
    rw [map_add, map_add]
  right_distrib x y z := by
    change Z.toAlg (Z.prec (Z.ofAlg x + Z.ofAlg y) (Z.ofAlg z)) =
      Z.toAlg (Z.prec (Z.ofAlg x) (Z.ofAlg z)) + Z.toAlg (Z.prec (Z.ofAlg y) (Z.ofAlg z))
    rw [map_add, LinearMap.add_apply, map_add]
  zero_mul x := by
    change Z.toAlg (Z.prec 0 (Z.ofAlg x)) = 0; rw [map_zero, LinearMap.zero_apply, map_zero]
  mul_zero x := by change Z.toAlg (Z.prec (Z.ofAlg x) 0) = 0; rw [map_zero, map_zero]

/-- `IsZinbiel` instance on `Z.Alg`. -/
instance instIsZinbiel (Z : ZinbielAlgebra R A) : IsZinbiel Z.Alg where
  mul_zinbiel x y z := by
    change Z.toAlg (Z.prec (Z.prec (Z.ofAlg x) (Z.ofAlg y)) (Z.ofAlg z)) =
      Z.toAlg (Z.prec (Z.ofAlg x) (Z.prec (Z.ofAlg y) (Z.ofAlg z))) +
        Z.toAlg (Z.prec (Z.ofAlg x) (Z.prec (Z.ofAlg z) (Z.ofAlg y)))
    rw [Z.prec_prec (Z.ofAlg x) (Z.ofAlg y) (Z.ofAlg z), map_add, map_add]

/-- `ZinbielRing` instance on `Z.Alg`. -/
instance instZinbielRing (Z : ZinbielAlgebra R A) : ZinbielRing Z.Alg := ZinbielRing.ofIsZinbiel

/-- Left `R`-scalar compatibility for multiplication on `Z.Alg`. -/
instance instIsScalarTower (Z : ZinbielAlgebra R A) : IsScalarTower R Z.Alg Z.Alg where
  smul_assoc r x y := by
    change Z.toAlg (Z.prec (r • Z.ofAlg x) (Z.ofAlg y)) =
      r • Z.toAlg (Z.prec (Z.ofAlg x) (Z.ofAlg y))
    rw [map_smul, LinearMap.smul_apply, map_smul]

/-- Right `R`-scalar compatibility for multiplication on `Z.Alg`. -/
instance instSMulCommClass (Z : ZinbielAlgebra R A) : SMulCommClass R Z.Alg Z.Alg where
  smul_comm r x y := by
    change r • Z.toAlg (Z.prec (Z.ofAlg x) (Z.ofAlg y)) =
      Z.toAlg (Z.prec (Z.ofAlg x) (r • Z.ofAlg y))
    rw [map_smul, map_smul]
end Alg

@[simp, grind =] theorem ofAlg_mul (Z : ZinbielAlgebra R A) (x y : Z.Alg) :
    Z.ofAlg (x * y) = Z.prec (Z.ofAlg x) (Z.ofAlg y) := rfl
@[grind =] theorem toAlg_mul (Z : ZinbielAlgebra R A) (x y : A) :
    Z.toAlg (Z.prec x y) = Z.toAlg x * Z.toAlg y := rfl
end AlgWrapper
end ZinbielAlgebra

namespace ZinbielHom
section EquivNonUnitalAlgHom
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}

/-- Canonical bijection between `ZinbielHom Z₁ Z₂` and non-unital `R`-algebra homomorphisms
`Z₁.Alg →ₙₐ[R] Z₂.Alg`. -/
def equivNonUnitalAlgHom : ZinbielHom Z₁ Z₂ ≃ (Z₁.Alg →ₙₐ[R] Z₂.Alg) where
  toFun f :=
    { toFun := fun x ↦ Z₂.toAlg (f (Z₁.ofAlg x))
      map_zero' := by rw [map_zero, map_zero, map_zero]
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r x ↦ by rw [map_smul, map_smul, map_smul]; rfl
      map_mul' := fun x y ↦ by rw [ZinbielAlgebra.ofAlg_mul, f.map_prec, ZinbielAlgebra.toAlg_mul] }
  invFun g :=
    ofIsZinbielHom
      { toFun := fun x ↦ Z₂.ofAlg (g (Z₁.toAlg x))
        map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
        map_smul' := fun r x ↦ by rw [map_smul, map_smul, map_smul]; rfl }
      (isZinbielHom_iff.mpr fun x y ↦ by
        change Z₂.ofAlg (g (Z₁.toAlg (Z₁.prec x y))) =
          Z₂.prec (Z₂.ofAlg (g (Z₁.toAlg x))) (Z₂.ofAlg (g (Z₁.toAlg y)))
        rw [ZinbielAlgebra.toAlg_mul, map_mul, ZinbielAlgebra.ofAlg_mul])
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivNonUnitalAlgHom_apply (f : ZinbielHom Z₁ Z₂) (x : Z₁.Alg) :
    equivNonUnitalAlgHom f x = Z₂.toAlg (f (Z₁.ofAlg x)) := rfl
@[simp, grind =] theorem equivNonUnitalAlgHom_symm_apply
    (g : Z₁.Alg →ₙₐ[R] Z₂.Alg) (x : A) :
    (equivNonUnitalAlgHom (Z₁ := Z₁) (Z₂ := Z₂)).symm g x = Z₂.ofAlg (g (Z₁.toAlg x)) := rfl
@[simp, grind =] theorem equivNonUnitalAlgHom_id :
    equivNonUnitalAlgHom (ZinbielHom.id Z₁) = NonUnitalAlgHom.id R Z₁.Alg := by
  ext x; simp
@[simp, grind =] theorem equivNonUnitalAlgHom_comp {C : Type*} [AddCommGroup C] [Module R C]
    {Z₃ : ZinbielAlgebra R C} (g : ZinbielHom Z₂ Z₃) (f : ZinbielHom Z₁ Z₂) :
    equivNonUnitalAlgHom (g.comp f) =
      (equivNonUnitalAlgHom g).comp (equivNonUnitalAlgHom f) := by
  ext x; simp
end EquivNonUnitalAlgHom
end ZinbielHom

/-! ### 2. Closure under substructures, products, and homomorphisms -/

section SubstructuresAndProd

/-- Surjective additive-multiplicative transfer of `IsZinbiel`. -/
theorem Function.Surjective.isZinbiel {Z W : Type*} [Add Z] [Mul Z] [IsZinbiel Z]
    [Add W] [Mul W] (f : Z → W) (hf : Function.Surjective f)
    (hadd : ∀ x y : Z, f (x + y) = f x + f y) (hmul : ∀ x y : Z, f (x * y) = f x * f y) :
    IsZinbiel W where
  mul_zinbiel u v w := by
    obtain ⟨x, rfl⟩ := hf u; obtain ⟨y, rfl⟩ := hf v; obtain ⟨z, rfl⟩ := hf w
    rw [← hmul, ← hmul, IsZinbiel.mul_zinbiel x y z, hadd, hmul, hmul, hmul, hmul]

/-- Injective additive-multiplicative pullback of `IsZinbiel`. -/
theorem Function.Injective.isZinbiel {V Z : Type*} [Add V] [Mul V]
    [Add Z] [Mul Z] [IsZinbiel Z] (g : V → Z) (hg : Function.Injective g)
    (hadd : ∀ x y : V, g (x + y) = g x + g y) (hmul : ∀ x y : V, g (x * y) = g x * g y) :
    IsZinbiel V where
  mul_zinbiel x y z := hg <| by
    rw [hmul, hmul, IsZinbiel.mul_zinbiel (g x) (g y) (g z), ← hmul y z, ← hmul z y,
      ← hmul x (y * z), ← hmul x (z * y), ← hadd]

/-- `IsZinbiel` is invariant under non-unital algebra equivalence. -/
theorem NonUnitalAlgEquiv.isZinbiel_iff {R Z W : Type*} [Add Z] [Mul Z] [SMul R Z]
    [Add W] [Mul W] [SMul R W] (e : Z ≃ₙₐ[R] W) : IsZinbiel Z ↔ IsZinbiel W :=
  ⟨fun _ ↦ e.surjective.isZinbiel e (map_add e) (map_mul e),
    fun _ ↦ e.injective.isZinbiel e (map_add e) (map_mul e)⟩

/-- Every subsingleton additive magma is trivially Zinbiel. -/
instance instIsZinbielOfSubsingleton (Z : Type*) [Add Z] [Mul Z] [Subsingleton Z] :
    IsZinbiel Z where
  mul_zinbiel _ _ _ := Subsingleton.elim _ _

/-- `PUnit` is a Zinbiel ring. -/
instance PUnit.instZinbielRing : ZinbielRing PUnit := ZinbielRing.ofIsZinbiel

/-- Direct product of Zinbiel additive magmas is Zinbiel. -/
instance Prod.instIsZinbiel (Z W : Type*) [Add Z] [Mul Z] [IsZinbiel Z]
    [Add W] [Mul W] [IsZinbiel W] : IsZinbiel (Z × W) where
  mul_zinbiel x y z :=
    Prod.ext (IsZinbiel.mul_zinbiel x.1 y.1 z.1) (IsZinbiel.mul_zinbiel x.2 y.2 z.2)

/-- Direct product of Zinbiel rings is a Zinbiel ring. -/
instance Prod.instZinbielRing (Z W : Type*) [NonUnitalNonAssocRing Z] [IsZinbiel Z]
    [NonUnitalNonAssocRing W] [IsZinbiel W] : ZinbielRing (Z × W) :=
  ZinbielRing.ofIsZinbiel

/-- Every non-unital subsemiring of a Zinbiel semiring is Zinbiel. -/
instance NonUnitalSubsemiring.instIsZinbiel {Z : Type*} [NonUnitalNonAssocSemiring Z]
    [IsZinbiel Z] (S : NonUnitalSubsemiring Z) : IsZinbiel S :=
  Subtype.val_injective.isZinbiel Subtype.val (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Every non-unital subring of a Zinbiel ring is Zinbiel. -/
instance NonUnitalSubring.instIsZinbiel {Z : Type*} [NonUnitalNonAssocRing Z] [IsZinbiel Z]
    (S : NonUnitalSubring Z) : IsZinbiel S :=
  Subtype.val_injective.isZinbiel Subtype.val (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Every non-unital subring of a Zinbiel ring is a Zinbiel ring. -/
instance NonUnitalSubring.instZinbielRing {Z : Type*} [NonUnitalNonAssocRing Z] [IsZinbiel Z]
    (S : NonUnitalSubring Z) : ZinbielRing S :=
  ZinbielRing.ofIsZinbiel

/-- Every non-unital `R`-subalgebra of a Zinbiel `R`-semialgebra is Zinbiel. -/
instance NonUnitalSubalgebra.instIsZinbiel {R Z : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring Z] [Module R Z] [IsZinbiel Z] (S : NonUnitalSubalgebra R Z) :
    IsZinbiel S :=
  Subtype.val_injective.isZinbiel Subtype.val (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Every non-unital `R`-subalgebra of a Zinbiel `R`-algebra is a Zinbiel ring. -/
instance NonUnitalSubalgebra.instZinbielRing {R Z : Type*} [CommRing R]
    [NonUnitalNonAssocRing Z] [Module R Z] [IsZinbiel Z] (S : NonUnitalSubalgebra R Z) :
    ZinbielRing S :=
  ZinbielRing.ofIsZinbiel

end SubstructuresAndProd

/-! ### 3. Right-commutativity, symmetrized commutative ring, and idempotent-freeness -/

namespace Zinbiel

section SymmMul
variable {Z : Type*}

/-- The symmetrized product `x ∘ y = x * y + y * x` in an additive magma. -/
def symmMul [Add Z] [Mul Z] (x y : Z) : Z := x * y + y * x
theorem symmMul_def [Add Z] [Mul Z] (x y : Z) : symmMul x y = x * y + y * x := rfl
/-- Symmetry of `symmMul` in any commutative additive magma. -/
theorem symmMul_comm [AddCommMagma Z] [Mul Z] (x y : Z) : symmMul x y = symmMul y x :=
  add_comm (x * y) (y * x)

section Semiring
variable [NonUnitalNonAssocSemiring Z]
@[simp, grind =] theorem symmMul_zero (x : Z) : symmMul x 0 = 0 := by simp [symmMul_def]
@[simp, grind =] theorem zero_symmMul (x : Z) : symmMul 0 x = 0 := by simp [symmMul_def]
@[simp, grind =] theorem add_symmMul (x y z : Z) :
    symmMul (x + y) z = symmMul x z + symmMul y z := by
  simp only [symmMul_def, add_mul, mul_add]; abel
@[simp, grind =] theorem symmMul_add (x y z : Z) :
    symmMul x (y + z) = symmMul x y + symmMul x z := by
  simp only [symmMul_def, add_mul, mul_add]; abel
end Semiring

section Ring
variable [NonUnitalNonAssocRing Z]
@[simp, grind =] theorem neg_symmMul (x y : Z) : symmMul (-x) y = -symmMul x y := by
  simp only [symmMul_def, neg_mul, mul_neg]; abel
@[simp, grind =] theorem symmMul_neg (x y : Z) : symmMul x (-y) = -symmMul x y := by
  simp only [symmMul_def, neg_mul, mul_neg]; abel
end Ring

section SMul
variable {R : Type*} [AddCommMonoid Z] [Mul Z] [Monoid R] [DistribMulAction R Z]
  [IsScalarTower R Z Z] [SMulCommClass R Z Z]
@[simp, grind =] theorem smul_symmMul (r : R) (x y : Z) :
    symmMul (r • x) y = r • symmMul x y := by
  simp only [symmMul_def, smul_mul_assoc, mul_smul_comm, smul_add]
@[simp, grind =] theorem symmMul_smul (r : R) (x y : Z) :
    symmMul x (r • y) = r • symmMul x y := by
  simp only [symmMul_def, smul_mul_assoc, mul_smul_comm, smul_add]
end SMul
end SymmMul

section RightComm
variable {Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]

/-- In a Zinbiel ring or semiring, `(x * y) * z = x * symmMul y z`. -/
theorem mul_symmMul (x y z : Z) : (x * y) * z = x * symmMul y z := by
  rw [symmMul_def, mul_add, IsZinbiel.mul_zinbiel]

/-- Right-commutativity in a Zinbiel ring or semiring: `(x * y) * z = (x * z) * y`. -/
theorem mul_right_comm (x y z : Z) : (x * y) * z = (x * z) * y := by
  rw [mul_symmMul, symmMul_comm, ← mul_symmMul]

/-- Associativity of the symmetrized product `symmMul`. -/
theorem symmMul_assoc (x y z : Z) : symmMul (symmMul x y) z = symmMul x (symmMul y z) := by
  have hcyc : ∀ a b c : Z,
      symmMul (symmMul a b) c = a * symmMul b c + b * symmMul c a + c * symmMul a b := by
    intro a b c
    rw [symmMul_def (symmMul a b) c, symmMul_def a b, add_mul, mul_symmMul, mul_symmMul,
      symmMul_comm c a, ← symmMul_def a b, symmMul_comm a b]
  rw [hcyc x y z, symmMul_comm x (symmMul y z), hcyc y z x]; abel
end RightComm

section MulRight
variable (R : Type*) {Z : Type*} [Semiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]
  [IsScalarTower R Z Z]

/-- Right multiplication `x ↦ x * y` as an `R`-linear endomorphism of `Z`. -/
def mulRight (y : Z) : Z →ₗ[R] Z := LinearMap.mulRight R y
theorem mulRight_def (y : Z) : mulRight R y = LinearMap.mulRight R y := rfl
@[simp, grind =] theorem mulRight_apply (y x : Z) : mulRight R y x = x * y := rfl

/-- Composition law `mulRight R z ∘ mulRight R y = mulRight R (symmMul y z)` in a Zinbiel
algebra. -/
theorem mulRight_comp_mulRight [IsZinbiel Z] (y z : Z) :
    (mulRight R z).comp (mulRight R y) = mulRight R (symmMul y z) := by
  ext x; exact mul_symmMul x y z

/-- Pairwise commutativity of right multiplication operators in a Zinbiel algebra. -/
theorem mulRight_commute [IsZinbiel Z] (y z : Z) : Commute (mulRight R y) (mulRight R z) := by
  ext x; exact mul_right_comm x z y
end MulRight

/-- Type wrapper equipping `Z` with the symmetrized commutative associative product `symmMul`. -/
def Symmetrized (Z : Type*) : Type _ := Z
/-- Canonical bijection `Z ≃ Zinbiel.Symmetrized Z`. -/
def toSymmetrized {Z : Type*} : Z ≃ Symmetrized Z := Equiv.refl Z
/-- Canonical bijection `Zinbiel.Symmetrized Z ≃ Z`. -/
def ofSymmetrized {Z : Type*} : Symmetrized Z ≃ Z := Equiv.refl Z

@[simp, grind =] theorem toSymmetrized_symm {Z : Type*} :
    (toSymmetrized : Z ≃ Symmetrized Z).symm = ofSymmetrized := rfl
@[simp, grind =] theorem ofSymmetrized_symm {Z : Type*} :
    (ofSymmetrized : Symmetrized Z ≃ Z).symm = toSymmetrized := rfl
@[simp, grind =] theorem toSymmetrized_ofSymmetrized {Z : Type*} (x : Symmetrized Z) :
    toSymmetrized (ofSymmetrized x) = x := rfl
@[simp, grind =] theorem ofSymmetrized_toSymmetrized {Z : Type*} (x : Z) :
    ofSymmetrized (toSymmetrized x) = x := rfl

namespace Symmetrized
/-- Zero element of `Symmetrized Z`. -/
instance instZero {Z : Type*} [Zero Z] : Zero (Symmetrized Z) := inferInstanceAs (Zero Z)
/-- Addition on `Symmetrized Z` inherited from `Z`. -/
instance instAdd {Z : Type*} [Add Z] : Add (Symmetrized Z) := inferInstanceAs (Add Z)
/-- Negation on `Symmetrized Z` inherited from `Z`. -/
instance instNeg {Z : Type*} [Neg Z] : Neg (Symmetrized Z) := inferInstanceAs (Neg Z)
/-- Scalar action on `Symmetrized Z` inherited from `Z`. -/
instance instSMul {R Z : Type*} [SMul R Z] : SMul R (Symmetrized Z) := inferInstanceAs (SMul R Z)
/-- Inhabited instance on `Symmetrized Z` inherited from `Z`. -/
instance instInhabited {Z : Type*} [Inhabited Z] : Inhabited (Symmetrized Z) :=
  inferInstanceAs (Inhabited Z)
/-- Nontriviality of `Symmetrized Z` inherited from `Z`. -/
instance instNontrivial {Z : Type*} [Nontrivial Z] : Nontrivial (Symmetrized Z) :=
  inferInstanceAs (Nontrivial Z)
/-- Additive commutative monoid structure on `Symmetrized Z`. -/
instance instAddCommMonoid {Z : Type*} [AddCommMonoid Z] : AddCommMonoid (Symmetrized Z) :=
  inferInstanceAs (AddCommMonoid Z)
/-- Additive commutative group structure on `Symmetrized Z`. -/
instance instAddCommGroup {Z : Type*} [AddCommGroup Z] : AddCommGroup (Symmetrized Z) :=
  inferInstanceAs (AddCommGroup Z)
/-- `R`-module structure on `Symmetrized Z` inherited from `Z`. -/
instance instModule {R Z : Type*} [Semiring R] [AddCommMonoid Z] [Module R Z] :
    Module R (Symmetrized Z) := inferInstanceAs (Module R Z)

/-- Non-unital commutative semiring structure on `Symmetrized Z` with product `symmMul`. -/
instance instNonUnitalCommSemiring {Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z] :
    NonUnitalCommSemiring (Symmetrized Z) where
  __ := instAddCommMonoid
  mul x y := toSymmetrized (symmMul (ofSymmetrized x) (ofSymmetrized y))
  left_distrib _ _ _ := congrArg toSymmetrized (symmMul_add _ _ _)
  right_distrib _ _ _ := congrArg toSymmetrized (add_symmMul _ _ _)
  zero_mul x := congrArg toSymmetrized (zero_symmMul (ofSymmetrized x))
  mul_zero x := congrArg toSymmetrized (symmMul_zero (ofSymmetrized x))
  mul_assoc _ _ _ := congrArg toSymmetrized (symmMul_assoc _ _ _)
  mul_comm _ _ := congrArg toSymmetrized (symmMul_comm _ _)

/-- Non-unital commutative ring structure on `Symmetrized Z` with product `symmMul`. -/
instance instNonUnitalCommRing {Z : Type*} [NonUnitalNonAssocRing Z] [IsZinbiel Z] :
    NonUnitalCommRing (Symmetrized Z) where
  __ := instNonUnitalCommSemiring
  __ := instAddCommGroup

/-- Left `R`-scalar compatibility for `symmMul` on `Symmetrized Z`. -/
instance instIsScalarTower {R Z : Type*} [Monoid R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
    [DistribMulAction R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z] :
    IsScalarTower R (Symmetrized Z) (Symmetrized Z) where
  smul_assoc r x y := congrArg toSymmetrized (smul_symmMul r (ofSymmetrized x) (ofSymmetrized y))

/-- Right `R`-scalar compatibility for `symmMul` on `Symmetrized Z`. -/
instance instSMulCommClass {R Z : Type*} [Monoid R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
    [DistribMulAction R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z] :
    SMulCommClass R (Symmetrized Z) (Symmetrized Z) where
  smul_comm r x y :=
    (congrArg toSymmetrized (symmMul_smul r (ofSymmetrized x) (ofSymmetrized y))).symm
end Symmetrized

@[simp, grind =] theorem toSymmetrized_zero {Z : Type*} [Zero Z] :
    toSymmetrized (0 : Z) = 0 := rfl
@[simp, grind =] theorem toSymmetrized_add {Z : Type*} [Add Z] (x y : Z) :
    toSymmetrized (x + y) = toSymmetrized x + toSymmetrized y := rfl
@[simp, grind =] theorem toSymmetrized_neg {Z : Type*} [Neg Z] (x : Z) :
    toSymmetrized (-x) = -toSymmetrized x := rfl
@[simp, grind =] theorem toSymmetrized_smul {R Z : Type*} [SMul R Z] (r : R) (x : Z) :
    toSymmetrized (r • x) = r • toSymmetrized x := rfl
@[simp, grind =] theorem ofSymmetrized_mul {Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
    (x y : Symmetrized Z) :
    ofSymmetrized (x * y) = symmMul (ofSymmetrized x) (ofSymmetrized y) := rfl
@[grind =] theorem toSymmetrized_symmMul {Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
    (x y : Z) : toSymmetrized (symmMul x y) = toSymmetrized x * toSymmetrized y := rfl

/-- `R`-linear equivalence `Z ≃ₗ[R] Zinbiel.Symmetrized Z`. -/
def toSymmetrizedLinearEquiv (R : Type*) {Z : Type*} [Semiring R] [AddCommMonoid Z]
    [Module R Z] : Z ≃ₗ[R] Symmetrized Z := LinearEquiv.refl R Z

section SymmPowAndIdempotentFree

/-- One-indexed positive symmetrized powers `a^{∘ k}` (`symmPow a 0 = 0`, `symmPow a 1 = a`,
`symmPow a (k + 2) = symmMul a (symmPow a (k + 1))`). -/
def symmPow {Z : Type*} [Zero Z] [Add Z] [Mul Z] (a : Z) : ℕ → Z
  | 0 => 0
  | 1 => a
  | k + 2 => symmMul a (symmPow a (k + 1))

@[simp, grind =] theorem symmPow_zero {Z : Type*} [Zero Z] [Add Z] [Mul Z] (a : Z) :
    symmPow a 0 = 0 := rfl
@[simp, grind =] theorem symmPow_one {Z : Type*} [Zero Z] [Add Z] [Mul Z] (a : Z) :
    symmPow a 1 = a := rfl
/-- Recurrence `symmPow a (k + 1) = symmMul a (symmPow a k)` for `1 ≤ k`. -/
theorem symmPow_succ {Z : Type*} [Zero Z] [Add Z] [Mul Z] (a : Z) {k : ℕ} (hk : 1 ≤ k) :
    symmPow a (k + 1) = symmMul a (symmPow a k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Multiplicative law `a^{∘ p} ∘ a^{∘ q} = a^{∘ (p + q)}` for `p, q ≥ 1`. -/
theorem symmPow_add {Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z] (a : Z)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    symmMul (symmPow a p) (symmPow a q) = symmPow a (p + q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp; clear hp
  induction m with
  | zero => rw [zero_add, symmPow_one, Nat.add_comm 1 q, symmPow_succ a hq]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, symmPow_succ a (by omega), symmMul_assoc,
      ih, ← symmPow_succ a (by omega), show m + 1 + q + 1 = m + 1 + 1 + q by omega]

/-- Iterated right multiplication reduces to multiplication by an iterated symmetrized product. -/
theorem foldl_mul_eq_mul_foldl_symmMul {Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
    (x a : Z) (bs : List Z) : bs.foldl (· * ·) (x * a) = x * bs.foldl symmMul a := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons]; rw [mul_symmMul]; exact ih (symmMul a b)

/-- Every idempotent of the symmetrized product in a Zinbiel ring is `0` (characteristic-free). -/
theorem eq_zero_of_symmMul_self {Z : Type*} [NonUnitalNonAssocRing Z] [IsZinbiel Z]
    {e : Z} (he : symmMul e e = e) : e = 0 := by
  have h1 : (e * e) * e = e * e := by rw [mul_symmMul, he]
  have h2 : e * e = e := by
    calc e * e = symmMul e e * e := by rw [he]
      _ = (e * e) * e + (e * e) * e := add_mul _ _ _
      _ = e * e + e * e := by rw [h1]
      _ = e := he
  exact add_eq_left.mp (by simpa only [symmMul_def, h2] using he)

/-- Every multiplicative idempotent in a Zinbiel ring is `0` (characteristic-free). -/
theorem eq_zero_of_mul_self {Z : Type*} [NonUnitalNonAssocRing Z] [IsZinbiel Z]
    {e : Z} (he : e * e = e) : e = 0 := by
  have h : (e * e) * e = e * (e * e) + e * (e * e) := IsZinbiel.mul_zinbiel e e e
  rw [he, he] at h; exact add_eq_left.mp h.symm

/-- A nontrivial Zinbiel ring admits no two-sided multiplicative identity element. -/
theorem not_exists_twoSidedIdentity (Z : Type*) [NonUnitalNonAssocRing Z] [IsZinbiel Z]
    [Nontrivial Z] : ¬ ∃ e : Z, ∀ x : Z, e * x = x ∧ x * e = x := by
  rintro ⟨e, he⟩; have hzero : e = 0 := eq_zero_of_mul_self (he e).1
  obtain ⟨x, hx⟩ := exists_ne (0 : Z)
  exact hx (by calc x = e * x := (he x).1.symm
    _ = 0 * x := by rw [hzero]
    _ = 0 := zero_mul x)

end SymmPowAndIdempotentFree
end Zinbiel

/-! ### 4. Ideals, submodule product calculus, and quotients -/

section IdealSubmoduleClosure
variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

private theorem isLeftIdealSubmodule_sup {I J : Submodule R A}
    (hI : NonAssocAlgebra.IsLeftIdealSubmodule R I)
    (hJ : NonAssocAlgebra.IsLeftIdealSubmodule R J) :
    NonAssocAlgebra.IsLeftIdealSubmodule R (I ⊔ J) := by
  rw [NonAssocAlgebra.isLeftIdealSubmodule_iff]; intro a z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]; exact Submodule.add_mem_sup (hI a x hx) (hJ a y hy)

private theorem isRightIdealSubmodule_sup {I J : Submodule R A}
    (hI : NonAssocAlgebra.IsRightIdealSubmodule R I)
    (hJ : NonAssocAlgebra.IsRightIdealSubmodule R J) :
    NonAssocAlgebra.IsRightIdealSubmodule R (I ⊔ J) := by
  rw [NonAssocAlgebra.isRightIdealSubmodule_iff]; intro z hz a
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [add_mul]; exact Submodule.add_mem_sup (hI x hx a) (hJ y hy a)

private theorem isTwoSidedIdealSubmodule_sup {I J : Submodule R A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule R I)
    (hJ : NonAssocAlgebra.IsTwoSidedIdealSubmodule R J) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (I ⊔ J) :=
  ⟨isLeftIdealSubmodule_sup hI.1 hJ.1, isRightIdealSubmodule_sup hI.2 hJ.2⟩

private theorem isLeftIdealSubmodule_inf {I J : Submodule R A}
    (hI : NonAssocAlgebra.IsLeftIdealSubmodule R I)
    (hJ : NonAssocAlgebra.IsLeftIdealSubmodule R J) :
    NonAssocAlgebra.IsLeftIdealSubmodule R (I ⊓ J) := fun a _ hx ↦ ⟨hI a _ hx.1, hJ a _ hx.2⟩

private theorem isRightIdealSubmodule_inf {I J : Submodule R A}
    (hI : NonAssocAlgebra.IsRightIdealSubmodule R I)
    (hJ : NonAssocAlgebra.IsRightIdealSubmodule R J) :
    NonAssocAlgebra.IsRightIdealSubmodule R (I ⊓ J) := fun _ hx a ↦ ⟨hI _ hx.1 a, hJ _ hx.2 a⟩

private theorem isTwoSidedIdealSubmodule_inf {I J : Submodule R A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule R I)
    (hJ : NonAssocAlgebra.IsTwoSidedIdealSubmodule R J) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (I ⊓ J) :=
  ⟨isLeftIdealSubmodule_inf hI.1 hJ.1, isRightIdealSubmodule_inf hI.2 hJ.2⟩

private theorem isLeftIdealSubmodule_sInf {S : Set (Submodule R A)}
    (hS : ∀ I ∈ S, NonAssocAlgebra.IsLeftIdealSubmodule R I) :
    NonAssocAlgebra.IsLeftIdealSubmodule R (InfSet.sInf S) := by
  rw [NonAssocAlgebra.isLeftIdealSubmodule_iff]; intro a x hx; rw [Submodule.mem_sInf] at hx ⊢
  exact fun I hI ↦ hS I hI a x (hx I hI)

private theorem isRightIdealSubmodule_sInf {S : Set (Submodule R A)}
    (hS : ∀ I ∈ S, NonAssocAlgebra.IsRightIdealSubmodule R I) :
    NonAssocAlgebra.IsRightIdealSubmodule R (InfSet.sInf S) := by
  rw [NonAssocAlgebra.isRightIdealSubmodule_iff]; intro x hx a; rw [Submodule.mem_sInf] at hx ⊢
  exact fun I hI ↦ hS I hI x (hx I hI) a

private theorem isTwoSidedIdealSubmodule_sInf {S : Set (Submodule R A)}
    (hS : ∀ I ∈ S, NonAssocAlgebra.IsTwoSidedIdealSubmodule R I) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (InfSet.sInf S) :=
  ⟨isLeftIdealSubmodule_sInf fun I hI ↦ (hS I hI).1,
    isRightIdealSubmodule_sInf fun I hI ↦ (hS I hI).2⟩

private theorem isLeftIdealSubmodule_sSup {S : Set (Submodule R A)}
    (hS : ∀ I ∈ S, NonAssocAlgebra.IsLeftIdealSubmodule R I) :
    NonAssocAlgebra.IsLeftIdealSubmodule R (SupSet.sSup S) := by
  rw [NonAssocAlgebra.isLeftIdealSubmodule_iff]; intro a x hx
  have hx' : x ∈ (SupSet.sSup S).toAddSubmonoid := hx; clear hx
  rw [Submodule.toAddSubmonoid_sSup, sSup_eq_iSup'] at hx'
  induction hx' using AddSubmonoid.iSup_induction' with
  | mem p y hy => rcases p with ⟨_, I, hI, rfl⟩; exact Submodule.mem_sSup_of_mem hI (hS I hI a y hy)
  | zero => rw [mul_zero]; exact (SupSet.sSup S).zero_mem
  | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact (SupSet.sSup S).add_mem ih₁ ih₂

private theorem isRightIdealSubmodule_sSup {S : Set (Submodule R A)}
    (hS : ∀ I ∈ S, NonAssocAlgebra.IsRightIdealSubmodule R I) :
    NonAssocAlgebra.IsRightIdealSubmodule R (SupSet.sSup S) := by
  rw [NonAssocAlgebra.isRightIdealSubmodule_iff]; intro x hx a
  have hx' : x ∈ (SupSet.sSup S).toAddSubmonoid := hx; clear hx
  rw [Submodule.toAddSubmonoid_sSup, sSup_eq_iSup'] at hx'
  induction hx' using AddSubmonoid.iSup_induction' with
  | mem p y hy => rcases p with ⟨_, I, hI, rfl⟩; exact Submodule.mem_sSup_of_mem hI (hS I hI y hy a)
  | zero => rw [zero_mul]; exact (SupSet.sSup S).zero_mem
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact (SupSet.sSup S).add_mem ih₁ ih₂

private theorem isTwoSidedIdealSubmodule_sSup {S : Set (Submodule R A)}
    (hS : ∀ I ∈ S, NonAssocAlgebra.IsTwoSidedIdealSubmodule R I) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (SupSet.sSup S) :=
  ⟨isLeftIdealSubmodule_sSup fun I hI ↦ (hS I hI).1,
    isRightIdealSubmodule_sSup fun I hI ↦ (hS I hI).2⟩
end IdealSubmoduleClosure

namespace NonAssocAlgebra

section IdealToNonUnitalSubalgebra
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- Converts a left ideal submodule into a non-unital `R`-subalgebra. -/
def IsLeftIdealSubmodule.toNonUnitalSubalgebra {I : Submodule R A}
    (hI : IsLeftIdealSubmodule R I) : NonUnitalSubalgebra R A :=
  I.toNonUnitalSubalgebra fun x y _ hy ↦ hI x y hy

/-- Converts a right ideal submodule into a non-unital `R`-subalgebra. -/
def IsRightIdealSubmodule.toNonUnitalSubalgebra {I : Submodule R A}
    (hI : IsRightIdealSubmodule R I) : NonUnitalSubalgebra R A :=
  I.toNonUnitalSubalgebra fun x y hx _ ↦ hI x hx y

/-- Converts a two-sided ideal submodule into a non-unital `R`-subalgebra. -/
def IsTwoSidedIdealSubmodule.toNonUnitalSubalgebra {I : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) : NonUnitalSubalgebra R A :=
  I.toNonUnitalSubalgebra fun x y hx _ ↦ hI.2 x hx y

/-- Functoriality of `mulSubmodule` under a non-unital `R`-algebra homomorphism. -/
theorem mulSubmodule_map_hom {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    (f : A →ₙₐ[R] B) (I J : Submodule R A) :
    (mulSubmodule R I J).map (f : A →ₗ[R] B) =
      mulSubmodule R (I.map (f : A →ₗ[R] B)) (J.map (f : A →ₗ[R] B)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
    intro x hx y hy
    change f (x * y) ∈ mulSubmodule R (I.map (f : A →ₗ[R] B)) (J.map (f : A →ₗ[R] B))
    rw [map_mul]
    exact mul_mem_mulSubmodule (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [mulSubmodule_le_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change f x * f y ∈ (mulSubmodule R I J).map (f : A →ₗ[R] B)
    rw [← map_mul f x y]; exact Submodule.mem_map_of_mem (mul_mem_mulSubmodule hx hy)
end IdealToNonUnitalSubalgebra
end NonAssocAlgebra

/-- A bundled right ideal of a non-unital non-associative `R`-algebra `Z`. -/
structure ZinbielRightIdeal (R Z : Type*) [Semiring R] [NonUnitalNonAssocSemiring Z]
    [Module R Z] extends Submodule R Z where
  /-- Closure under right multiplication by arbitrary elements of `Z`. -/
  mul_mem_right' : ∀ {x : Z}, x ∈ carrier → ∀ a : Z, x * a ∈ carrier

namespace ZinbielRightIdeal
section Basic
variable {R Z : Type*} [Semiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]

/-- The forgetful map `ZinbielRightIdeal.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : ZinbielRightIdeal R Z → Submodule R Z) := by
  rintro ⟨B₁, _⟩ ⟨B₂, _⟩ h; cases h; rfl

@[simp] theorem toSubmodule_inj {B₁ B₂ : ZinbielRightIdeal R Z} :
    B₁.toSubmodule = B₂.toSubmodule ↔ B₁ = B₂ := toSubmodule_injective.eq_iff

/-- `SetLike` membership on `ZinbielRightIdeal R Z`. -/
instance instSetLike : SetLike (ZinbielRightIdeal R Z) Z where
  coe B := B.carrier
  coe_injective := SetLike.coe_injective.comp toSubmodule_injective

@[ext] theorem ext {B₁ B₂ : ZinbielRightIdeal R Z} (h : ∀ x : Z, x ∈ B₁ ↔ x ∈ B₂) :
    B₁ = B₂ := SetLike.ext h

/-- Right-ideal closure in `B : ZinbielRightIdeal R Z`. -/
theorem mul_mem_right (B : ZinbielRightIdeal R Z) {x : Z} (hx : x ∈ B) (a : Z) :
    x * a ∈ B := B.mul_mem_right' hx a

/-- The underlying submodule of `B` satisfies `NonAssocAlgebra.IsRightIdealSubmodule`. -/
theorem isRightIdealSubmodule (B : ZinbielRightIdeal R Z) :
    NonAssocAlgebra.IsRightIdealSubmodule R B.toSubmodule := fun _ hx a ↦ B.mul_mem_right hx a

/-- Bundles a `Submodule R Z` satisfying `IsRightIdealSubmodule` as a `ZinbielRightIdeal`. -/
def ofIsRightIdealSubmodule {B : Submodule R Z}
    (hB : NonAssocAlgebra.IsRightIdealSubmodule R B) : ZinbielRightIdeal R Z where
  toSubmodule := B
  mul_mem_right' hx a := hB _ hx a

@[simp, grind =] theorem mem_ofIsRightIdealSubmodule {B : Submodule R Z}
    (hB : NonAssocAlgebra.IsRightIdealSubmodule R B) {x : Z} :
    x ∈ ofIsRightIdealSubmodule hB ↔ x ∈ B := Iff.rfl
@[simp, grind =] theorem toSubmodule_ofIsRightIdealSubmodule {B : Submodule R Z}
    (hB : NonAssocAlgebra.IsRightIdealSubmodule R B) :
    (ofIsRightIdealSubmodule hB).toSubmodule = B := rfl

/-- Inclusion partial order on `ZinbielRightIdeal R Z`. -/
instance instPartialOrder : PartialOrder (ZinbielRightIdeal R Z) :=
  .ofSetLike (ZinbielRightIdeal R Z)

/-- Forgetful order embedding from `ZinbielRightIdeal R Z` to `Submodule R Z`. -/
def toSubmoduleOrderEmbedding : ZinbielRightIdeal R Z ↪o Submodule R Z where
  toFun := toSubmodule; inj' := toSubmodule_injective; map_rel_iff' := Iff.rfl

/-- Complete lattice structure on `ZinbielRightIdeal R Z`. -/
instance instCompleteLattice : CompleteLattice (ZinbielRightIdeal R Z) where
  __ := instPartialOrder
  sup B₁ B₂ := ofIsRightIdealSubmodule
    (by exact isRightIdealSubmodule_sup B₁.isRightIdealSubmodule B₂.isRightIdealSubmodule)
  le_sup_left _ _ := le_sup_left (α := Submodule R Z)
  le_sup_right _ _ := le_sup_right (α := Submodule R Z)
  sup_le _ _ _ h₁ h₂ := sup_le (α := Submodule R Z) h₁ h₂
  inf B₁ B₂ := ofIsRightIdealSubmodule
    (by exact isRightIdealSubmodule_inf B₁.isRightIdealSubmodule B₂.isRightIdealSubmodule)
  inf_le_left _ _ := inf_le_left (α := Submodule R Z)
  inf_le_right _ _ := inf_le_right (α := Submodule R Z)
  le_inf _ _ _ h₁ h₂ := le_inf (α := Submodule R Z) h₁ h₂
  top := ofIsRightIdealSubmodule (NonAssocAlgebra.isRightIdealSubmodule_top R)
  le_top _ := le_top (α := Submodule R Z)
  bot := ofIsRightIdealSubmodule (NonAssocAlgebra.isRightIdealSubmodule_bot R)
  bot_le _ := bot_le (α := Submodule R Z)
  sSup S := ofIsRightIdealSubmodule <| by
    exact isRightIdealSubmodule_sSup (S := toSubmodule '' S)
      fun _ ⟨B, _, hB⟩ ↦ hB ▸ B.isRightIdealSubmodule
  isLUB_sSup S :=
    ⟨fun B hB ↦ le_sSup (s := toSubmodule '' S) ⟨B, hB, rfl⟩,
      fun _ hU ↦ sSup_le (s := toSubmodule '' S) fun _ ⟨_B, hB, hEq⟩ ↦ hEq ▸ hU hB⟩
  sInf S := ofIsRightIdealSubmodule <| by
    exact isRightIdealSubmodule_sInf (S := toSubmodule '' S)
      fun _ ⟨B, _, hB⟩ ↦ hB ▸ B.isRightIdealSubmodule
  isGLB_sInf S :=
    ⟨fun B hB ↦ sInf_le (s := toSubmodule '' S) ⟨B, hB, rfl⟩,
      fun _ hL ↦ le_sInf (s := toSubmodule '' S) fun _ ⟨_B, hB, hEq⟩ ↦ hEq ▸ hL hB⟩

@[simp] theorem toSubmodule_bot : (⊥ : ZinbielRightIdeal R Z).toSubmodule = ⊥ := rfl
@[simp] theorem toSubmodule_top : (⊤ : ZinbielRightIdeal R Z).toSubmodule = ⊤ := rfl
@[simp] theorem toSubmodule_sup (B₁ B₂ : ZinbielRightIdeal R Z) :
    (B₁ ⊔ B₂).toSubmodule = B₁.toSubmodule ⊔ B₂.toSubmodule := rfl
@[simp] theorem toSubmodule_inf (B₁ B₂ : ZinbielRightIdeal R Z) :
    (B₁ ⊓ B₂).toSubmodule = B₁.toSubmodule ⊓ B₂.toSubmodule := rfl
@[simp] theorem toSubmodule_sSup (S : Set (ZinbielRightIdeal R Z)) :
    (sSup S).toSubmodule = sSup (toSubmodule '' S) := rfl
@[simp] theorem toSubmodule_sInf (S : Set (ZinbielRightIdeal R Z)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl
@[simp] theorem toSubmodule_le_toSubmodule {B₁ B₂ : ZinbielRightIdeal R Z} :
    B₁.toSubmodule ≤ B₂.toSubmodule ↔ B₁ ≤ B₂ := Iff.rfl
@[simp] theorem toSubmodule_lt_toSubmodule {B₁ B₂ : ZinbielRightIdeal R Z} :
    B₁.toSubmodule < B₂.toSubmodule ↔ B₁ < B₂ := Iff.rfl
@[simp] theorem isAtom_iff_toSubmodule {B : ZinbielRightIdeal R Z} :
    IsAtom B ↔ B.toSubmodule ≠ ⊥ ∧
      ∀ C : ZinbielRightIdeal R Z, C.toSubmodule < B.toSubmodule → C.toSubmodule = ⊥ :=
  ⟨fun h ↦ ⟨fun hBot ↦ h.1 (toSubmodule_inj.mp hBot), fun C hC ↦ toSubmodule_inj.mpr (h.2 C hC)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun hBot ↦ h₁ (toSubmodule_inj.mpr hBot),
      fun C hC ↦ toSubmodule_inj.mp (h₂ C hC)⟩⟩
end Basic

/-- Converts a `ZinbielRightIdeal R Z` into a non-unital `R`-subalgebra. -/
def toNonUnitalSubalgebra {R Z : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z]
    [Module R Z] (B : ZinbielRightIdeal R Z) : NonUnitalSubalgebra R Z :=
  B.isRightIdealSubmodule.toNonUnitalSubalgebra
end ZinbielRightIdeal

/-- A bundled two-sided ideal of a non-unital non-associative `R`-algebra `Z`. -/
structure ZinbielIdeal (R Z : Type*) [Semiring R] [NonUnitalNonAssocSemiring Z]
    [Module R Z] extends Submodule R Z where
  /-- Closure under left multiplication by arbitrary elements of `Z`. -/
  mul_mem_left' : ∀ (a : Z) {x : Z}, x ∈ carrier → a * x ∈ carrier
  /-- Closure under right multiplication by arbitrary elements of `Z`. -/
  mul_mem_right' : ∀ {x : Z}, x ∈ carrier → ∀ a : Z, x * a ∈ carrier

namespace ZinbielIdeal
section Basic
variable {R Z : Type*} [Semiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]

/-- The forgetful map `ZinbielIdeal.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : ZinbielIdeal R Z → Submodule R Z) := by
  rintro ⟨I₁, _, _⟩ ⟨I₂, _, _⟩ h; cases h; rfl

@[simp] theorem toSubmodule_inj {I₁ I₂ : ZinbielIdeal R Z} :
    I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ := toSubmodule_injective.eq_iff

/-- `SetLike` membership on `ZinbielIdeal R Z`. -/
instance instSetLike : SetLike (ZinbielIdeal R Z) Z where
  coe I := I.carrier
  coe_injective := SetLike.coe_injective.comp toSubmodule_injective

@[ext] theorem ext {I₁ I₂ : ZinbielIdeal R Z} (h : ∀ x : Z, x ∈ I₁ ↔ x ∈ I₂) :
    I₁ = I₂ := SetLike.ext h

/-- Left-ideal closure in `I : ZinbielIdeal R Z`. -/
theorem mul_mem_left (I : ZinbielIdeal R Z) (a : Z) {x : Z} (hx : x ∈ I) : a * x ∈ I :=
  I.mul_mem_left' a hx

/-- Right-ideal closure in `I : ZinbielIdeal R Z`. -/
theorem mul_mem_right (I : ZinbielIdeal R Z) {x : Z} (hx : x ∈ I) (a : Z) : x * a ∈ I :=
  I.mul_mem_right' hx a

/-- The underlying submodule of `I` satisfies `NonAssocAlgebra.IsTwoSidedIdealSubmodule`. -/
theorem isTwoSidedIdealSubmodule (I : ZinbielIdeal R Z) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R I.toSubmodule :=
  ⟨fun a _ hx ↦ I.mul_mem_left a hx, fun _ hx a ↦ I.mul_mem_right hx a⟩

/-- Bundles a `Submodule R Z` satisfying `IsTwoSidedIdealSubmodule` as a `ZinbielIdeal`. -/
def ofIsTwoSidedIdealSubmodule {I : Submodule R Z}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule R I) : ZinbielIdeal R Z where
  toSubmodule := I
  mul_mem_left' a _ hx := hI.1 a _ hx
  mul_mem_right' hx a := hI.2 _ hx a

@[simp, grind =] theorem mem_ofIsTwoSidedIdealSubmodule {I : Submodule R Z}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule R I) {x : Z} :
    x ∈ ofIsTwoSidedIdealSubmodule hI ↔ x ∈ I := Iff.rfl
@[simp, grind =] theorem toSubmodule_ofIsTwoSidedIdealSubmodule {I : Submodule R Z}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule R I) :
    (ofIsTwoSidedIdealSubmodule hI).toSubmodule = I := rfl

/-- Forgets left-ideal closure to view a two-sided `ZinbielIdeal` as a `ZinbielRightIdeal`. -/
def toRightIdeal (I : ZinbielIdeal R Z) : ZinbielRightIdeal R Z where
  toSubmodule := I.toSubmodule
  mul_mem_right' hx a := I.mul_mem_right hx a

@[simp, grind =] theorem mem_toRightIdeal {I : ZinbielIdeal R Z} {x : Z} :
    x ∈ I.toRightIdeal ↔ x ∈ I := Iff.rfl
@[simp] theorem toRightIdeal_toSubmodule (I : ZinbielIdeal R Z) :
    I.toRightIdeal.toSubmodule = I.toSubmodule := rfl

/-- Inclusion partial order on `ZinbielIdeal R Z`. -/
instance instPartialOrder : PartialOrder (ZinbielIdeal R Z) := .ofSetLike (ZinbielIdeal R Z)

/-- Forgetful order embedding from `ZinbielIdeal R Z` to `Submodule R Z`. -/
def toSubmoduleOrderEmbedding : ZinbielIdeal R Z ↪o Submodule R Z where
  toFun := toSubmodule; inj' := toSubmodule_injective; map_rel_iff' := Iff.rfl

/-- Complete lattice structure on `ZinbielIdeal R Z`. -/
instance instCompleteLattice : CompleteLattice (ZinbielIdeal R Z) where
  __ := instPartialOrder
  sup I₁ I₂ := ofIsTwoSidedIdealSubmodule
    (by exact isTwoSidedIdealSubmodule_sup I₁.isTwoSidedIdealSubmodule I₂.isTwoSidedIdealSubmodule)
  le_sup_left _ _ := le_sup_left (α := Submodule R Z)
  le_sup_right _ _ := le_sup_right (α := Submodule R Z)
  sup_le _ _ _ h₁ h₂ := sup_le (α := Submodule R Z) h₁ h₂
  inf I₁ I₂ := ofIsTwoSidedIdealSubmodule
    (by exact isTwoSidedIdealSubmodule_inf I₁.isTwoSidedIdealSubmodule I₂.isTwoSidedIdealSubmodule)
  inf_le_left _ _ := inf_le_left (α := Submodule R Z)
  inf_le_right _ _ := inf_le_right (α := Submodule R Z)
  le_inf _ _ _ h₁ h₂ := le_inf (α := Submodule R Z) h₁ h₂
  top := ofIsTwoSidedIdealSubmodule (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R)
  le_top _ := le_top (α := Submodule R Z)
  bot := ofIsTwoSidedIdealSubmodule (NonAssocAlgebra.isTwoSidedIdealSubmodule_bot R)
  bot_le _ := bot_le (α := Submodule R Z)
  sSup S := ofIsTwoSidedIdealSubmodule <| by
    exact isTwoSidedIdealSubmodule_sSup (S := toSubmodule '' S)
      fun _ ⟨I, _, hI⟩ ↦ hI ▸ I.isTwoSidedIdealSubmodule
  isLUB_sSup S :=
    ⟨fun I hI ↦ le_sSup (s := toSubmodule '' S) ⟨I, hI, rfl⟩,
      fun _ hU ↦ sSup_le (s := toSubmodule '' S) fun _ ⟨_I, hI, hEq⟩ ↦ hEq ▸ hU hI⟩
  sInf S := ofIsTwoSidedIdealSubmodule <| by
    exact isTwoSidedIdealSubmodule_sInf (S := toSubmodule '' S)
      fun _ ⟨I, _, hI⟩ ↦ hI ▸ I.isTwoSidedIdealSubmodule
  isGLB_sInf S :=
    ⟨fun I hI ↦ sInf_le (s := toSubmodule '' S) ⟨I, hI, rfl⟩,
      fun _ hL ↦ le_sInf (s := toSubmodule '' S) fun _ ⟨_I, hI, hEq⟩ ↦ hEq ▸ hL hI⟩

@[simp] theorem toSubmodule_bot : (⊥ : ZinbielIdeal R Z).toSubmodule = ⊥ := rfl
@[simp] theorem toSubmodule_top : (⊤ : ZinbielIdeal R Z).toSubmodule = ⊤ := rfl
@[simp] theorem toSubmodule_sup (I₁ I₂ : ZinbielIdeal R Z) :
    (I₁ ⊔ I₂).toSubmodule = I₁.toSubmodule ⊔ I₂.toSubmodule := rfl
@[simp] theorem toSubmodule_inf (I₁ I₂ : ZinbielIdeal R Z) :
    (I₁ ⊓ I₂).toSubmodule = I₁.toSubmodule ⊓ I₂.toSubmodule := rfl
@[simp] theorem toSubmodule_sSup (S : Set (ZinbielIdeal R Z)) :
    (sSup S).toSubmodule = sSup (toSubmodule '' S) := rfl
@[simp] theorem toSubmodule_sInf (S : Set (ZinbielIdeal R Z)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl
@[simp] theorem toSubmodule_le_toSubmodule {I₁ I₂ : ZinbielIdeal R Z} :
    I₁.toSubmodule ≤ I₂.toSubmodule ↔ I₁ ≤ I₂ := Iff.rfl
@[simp] theorem toSubmodule_lt_toSubmodule {I₁ I₂ : ZinbielIdeal R Z} :
    I₁.toSubmodule < I₂.toSubmodule ↔ I₁ < I₂ := Iff.rfl
@[simp] theorem isAtom_iff_toSubmodule {I : ZinbielIdeal R Z} :
    IsAtom I ↔ I.toSubmodule ≠ ⊥ ∧
      ∀ J : ZinbielIdeal R Z, J.toSubmodule < I.toSubmodule → J.toSubmodule = ⊥ :=
  ⟨fun h ↦ ⟨fun hBot ↦ h.1 (toSubmodule_inj.mp hBot), fun J hJ ↦ toSubmodule_inj.mpr (h.2 J hJ)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun hBot ↦ h₁ (toSubmodule_inj.mpr hBot),
      fun J hJ ↦ toSubmodule_inj.mp (h₂ J hJ)⟩⟩
end Basic

/-- Converts a `ZinbielIdeal R Z` into a non-unital `R`-subalgebra. -/
def toNonUnitalSubalgebra {R Z : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z]
    [Module R Z] (I : ZinbielIdeal R Z) : NonUnitalSubalgebra R Z :=
  I.isTwoSidedIdealSubmodule.toNonUnitalSubalgebra

section MapComap
variable {R Z W : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]
  [NonUnitalNonAssocSemiring W] [Module R W]

/-- Preimage of a two-sided `ZinbielIdeal` along a non-unital `R`-algebra homomorphism. -/
def comap (f : Z →ₙₐ[R] W) (J : ZinbielIdeal R W) : ZinbielIdeal R Z where
  toSubmodule := J.toSubmodule.comap (f : Z →ₗ[R] W)
  mul_mem_left' a _ hx := by change f (a * _) ∈ J; rw [map_mul]; exact J.mul_mem_left (f a) hx
  mul_mem_right' hx a := by change f (_ * a) ∈ J; rw [map_mul]; exact J.mul_mem_right hx (f a)

@[simp, grind =] theorem mem_comap (f : Z →ₙₐ[R] W) (J : ZinbielIdeal R W) (x : Z) :
    x ∈ J.comap f ↔ f x ∈ J := Iff.rfl

/-- Image of a two-sided `ZinbielIdeal` along a surjective non-unital `R`-algebra hom. -/
def map (f : Z →ₙₐ[R] W) (hf : Function.Surjective f) (I : ZinbielIdeal R Z) :
    ZinbielIdeal R W where
  toSubmodule := I.toSubmodule.map (f : Z →ₗ[R] W)
  mul_mem_left' b _ hy := by
    obtain ⟨a, rfl⟩ := hf b; obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    change f a * f x ∈ I.toSubmodule.map (f : Z →ₗ[R] W)
    rw [← map_mul f a x]; exact Submodule.mem_map_of_mem (I.mul_mem_left a hx)
  mul_mem_right' hy b := by
    obtain ⟨a, rfl⟩ := hf b; obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    change f x * f a ∈ I.toSubmodule.map (f : Z →ₗ[R] W)
    rw [← map_mul f x a]; exact Submodule.mem_map_of_mem (I.mul_mem_right hx a)

@[simp, grind =] theorem mem_map (f : Z →ₙₐ[R] W) (hf : Function.Surjective f)
    (I : ZinbielIdeal R Z) (y : W) : y ∈ I.map f hf ↔ ∃ x ∈ I, f x = y := Submodule.mem_map
end MapComap
end ZinbielIdeal

namespace Zinbiel
section SubmoduleCalculus
variable {R Z : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z]

/-- Zinbiel submodule associativity expansion: `(I * J) * K ≤ I * (J * K ⊔ K * J)`. -/
theorem mulSubmodule_assoc_le (I J K : Submodule R Z) :
    NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R I J) K ≤
      NonAssocAlgebra.mulSubmodule R I
        (NonAssocAlgebra.mulSubmodule R J K ⊔ NonAssocAlgebra.mulSubmodule R K J) := by
  rw [NonAssocAlgebra.mulSubmodule_le_iff]
  intro u hu z hz
  have hle : NonAssocAlgebra.mulSubmodule R I J ≤
      (NonAssocAlgebra.mulSubmodule R I
        (NonAssocAlgebra.mulSubmodule R J K ⊔ NonAssocAlgebra.mulSubmodule R K J)).comap
        (LinearMap.mulRight R z) := by
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    change LinearMap.mulRight R z (x * y) ∈ NonAssocAlgebra.mulSubmodule R I
      (NonAssocAlgebra.mulSubmodule R J K ⊔ NonAssocAlgebra.mulSubmodule R K J)
    rw [LinearMap.mulRight_apply, IsZinbiel.mul_zinbiel x y z, ← mul_add]
    exact NonAssocAlgebra.mul_mem_mulSubmodule hx <|
      Submodule.add_mem_sup (NonAssocAlgebra.mul_mem_mulSubmodule hy hz)
        (NonAssocAlgebra.mul_mem_mulSubmodule hz hy)
  exact hle hu

/-- Zinbiel submodule right-commutativity: `(I * J) * K = (I * K) * J`. -/
theorem mulSubmodule_right_comm (I J K : Submodule R Z) :
    NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R I J) K =
      NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R I K) J := by
  have hsub : ∀ A B C : Submodule R Z,
      NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R A B) C ≤
        NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R A C) B := by
    intro A B C
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu c hc
    have hle : NonAssocAlgebra.mulSubmodule R A B ≤
        (NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R A C) B).comap
          (LinearMap.mulRight R c) := by
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro a ha b hb
      change LinearMap.mulRight R c (a * b) ∈
        NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R A C) B
      rw [LinearMap.mulRight_apply, mul_right_comm a b c]
      exact NonAssocAlgebra.mul_mem_mulSubmodule (NonAssocAlgebra.mul_mem_mulSubmodule ha hc) hb
    exact hle hu
  exact le_antisymm (hsub I J K) (hsub I K J)

/-- In a Zinbiel `R`-algebra, for any submodule `B` and two-sided ideal `I`, `B * I` is a
right ideal. -/
theorem isRightIdealSubmodule_mulSubmodule_of_twoSided {B I : Submodule R Z}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule R I) :
    NonAssocAlgebra.IsRightIdealSubmodule R (NonAssocAlgebra.mulSubmodule R B I) := by
  rw [NonAssocAlgebra.isRightIdealSubmodule_iff]
  intro u hu a
  have hle : NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R B I) ⊤ ≤
      NonAssocAlgebra.mulSubmodule R B I := by
    refine le_trans (mulSubmodule_assoc_le B I ⊤) (NonAssocAlgebra.mulSubmodule_mono le_rfl ?_)
    refine sup_le ?_ ?_ <;> rw [NonAssocAlgebra.mulSubmodule_le_iff]
    · exact fun x hx y _ ↦ hI.2 x hx y
    · exact fun x _ y hy ↦ hI.1 x y hy
  exact hle (NonAssocAlgebra.mul_mem_mulSubmodule hu Submodule.mem_top)
end SubmoduleCalculus

section RightIdealGenRing
variable {R Z : Type*} [CommRing R] [NonUnitalNonAssocRing Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- For every right ideal `B` of a Zinbiel `R`-algebra `Z`, `Z * B` is a two-sided ideal. -/
theorem isTwoSidedIdealSubmodule_mulSubmodule_top_of_rightIdeal {B : Submodule R Z}
    (hB : NonAssocAlgebra.IsRightIdealSubmodule R B) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (NonAssocAlgebra.mulSubmodule R ⊤ B) := by
  refine ⟨?_, ?_⟩
  · rw [NonAssocAlgebra.isLeftIdealSubmodule_iff]
    intro x v hv
    have hle : NonAssocAlgebra.mulSubmodule R ⊤ B ≤
        (NonAssocAlgebra.mulSubmodule R ⊤ B).comap (LinearMap.mulLeft R x) := by
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro y _ b hb
      change x * (y * b) ∈ NonAssocAlgebra.mulSubmodule R ⊤ B
      rw [eq_sub_of_add_eq (IsZinbiel.mul_zinbiel x y b).symm]
      exact (NonAssocAlgebra.mulSubmodule R ⊤ B).sub_mem
        (NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top hb)
        (NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top (hB b hb y))
    exact hle hv
  · rw [NonAssocAlgebra.isRightIdealSubmodule_iff]
    intro v hv a
    have hle : NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R ⊤ B) ⊤ ≤
        NonAssocAlgebra.mulSubmodule R ⊤ B := by
      rw [mulSubmodule_right_comm]
      exact NonAssocAlgebra.mulSubmodule_mono le_top le_rfl
    exact hle (NonAssocAlgebra.mul_mem_mulSubmodule hv Submodule.mem_top)
end RightIdealGenRing
end Zinbiel

namespace ZinbielRightIdeal
section LeftMulTop
variable {R Z : Type*} [CommRing R] [NonUnitalNonAssocRing Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- The two-sided ideal `Z * B` generated on the left by a right ideal `B`. -/
def leftMulTop (B : ZinbielRightIdeal R Z) : ZinbielIdeal R Z :=
  ZinbielIdeal.ofIsTwoSidedIdealSubmodule
    (Zinbiel.isTwoSidedIdealSubmodule_mulSubmodule_top_of_rightIdeal B.isRightIdealSubmodule)

@[simp, grind =] theorem toSubmodule_leftMulTop (B : ZinbielRightIdeal R Z) :
    B.leftMulTop.toSubmodule = NonAssocAlgebra.mulSubmodule R ⊤ B.toSubmodule := rfl
end LeftMulTop

section MulIdeal
variable {R Z : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z]

/-- The right ideal `B * I` formed from a right ideal `B` and a two-sided ideal `I`. -/
def mulIdeal (B : ZinbielRightIdeal R Z) (I : ZinbielIdeal R Z) : ZinbielRightIdeal R Z :=
  ofIsRightIdealSubmodule
    (Zinbiel.isRightIdealSubmodule_mulSubmodule_of_twoSided
      (B := B.toSubmodule) I.isTwoSidedIdealSubmodule)

@[simp, grind =] theorem toSubmodule_mulIdeal (B : ZinbielRightIdeal R Z)
    (I : ZinbielIdeal R Z) :
    (B.mulIdeal I).toSubmodule = NonAssocAlgebra.mulSubmodule R B.toSubmodule I.toSubmodule := rfl

/-- For a right ideal `B` and two-sided ideal `I`, `B * I ≤ B ⊓ I`. -/
theorem mulIdeal_le_inf (B : ZinbielRightIdeal R Z) (I : ZinbielIdeal R Z) :
    (B.mulIdeal I).toSubmodule ≤ B.toSubmodule ⊓ I.toSubmodule := by
  rw [toSubmodule_mulIdeal, NonAssocAlgebra.mulSubmodule_le_iff]
  exact fun x hx y hy ↦ ⟨B.mul_mem_right hx y, I.mul_mem_left x hy⟩

/-- The product right ideal `B.mulIdeal I` is contained in `B`. -/
theorem mulIdeal_le_left (B : ZinbielRightIdeal R Z) (I : ZinbielIdeal R Z) :
    B.mulIdeal I ≤ B :=
  show (B.mulIdeal I).toSubmodule ≤ B.toSubmodule from le_trans (B.mulIdeal_le_inf I) inf_le_left

/-- The product right ideal `B.mulIdeal I` is contained in `I.toRightIdeal`. -/
theorem mulIdeal_le_right (B : ZinbielRightIdeal R Z) (I : ZinbielIdeal R Z) :
    B.mulIdeal I ≤ I.toRightIdeal :=
  show (B.mulIdeal I).toSubmodule ≤ I.toSubmodule from le_trans (B.mulIdeal_le_inf I) inf_le_right
end MulIdeal
end ZinbielRightIdeal

namespace ZinbielIdeal
section Quotient
variable {R Z : Type*} [CommRing R] [NonUnitalNonAssocRing Z] [Module R Z]
  [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- Quotient Zinbiel algebra carrier `Z / I` for a two-sided ideal `I : ZinbielIdeal R Z`. -/
def Quotient (I : ZinbielIdeal R Z) : Type _ := Z ⧸ I.toSubmodule

namespace Quotient
/-- Induced `R`-bilinear multiplication on the quotient `Z ⧸ I.toSubmodule`. -/
def mulBilin (I : ZinbielIdeal R Z) :
    (Z ⧸ I.toSubmodule) →ₗ[R] (Z ⧸ I.toSubmodule) →ₗ[R] (Z ⧸ I.toSubmodule) :=
  let mulMap : Z →ₗ[R] Z →ₗ[R] (Z ⧸ I.toSubmodule) :=
    LinearMap.mk₂ R (fun x y ↦ I.toSubmodule.mkQ (x * y))
      (fun _ _ _ ↦ by rw [add_mul, map_add]) (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul])
      (fun _ _ _ ↦ by rw [mul_add, map_add]) (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul])
  I.toSubmodule.liftQ
    (LinearMap.flip (I.toSubmodule.liftQ mulMap.flip (fun y hy ↦ LinearMap.ext fun x ↦ by
      change I.toSubmodule.mkQ (x * y) = 0
      exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr (I.mul_mem_left x hy))))
    (fun x hx ↦ LinearMap.ext fun q ↦ by
      obtain ⟨y, rfl⟩ := I.toSubmodule.mkQ_surjective q
      change I.toSubmodule.mkQ (x * y) = 0
      exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr (I.mul_mem_right hx y))

/-- `I.Quotient` is inhabited by `0`. -/
instance instInhabited (I : ZinbielIdeal R Z) : Inhabited I.Quotient :=
  inferInstanceAs (Inhabited (Z ⧸ I.toSubmodule))

/-- Induced non-unital non-associative ring structure on `I.Quotient`. -/
instance instNonUnitalNonAssocRing (I : ZinbielIdeal R Z) : NonUnitalNonAssocRing I.Quotient where
  __ := (inferInstanceAs (AddCommGroup (Z ⧸ I.toSubmodule)) : AddCommGroup I.Quotient)
  mul a b := mulBilin I a b
  left_distrib a b c := map_add (mulBilin I a) b c
  right_distrib a b c := congrArg (fun f ↦ f c) ((mulBilin I).map_add a b)
  zero_mul a := congrArg (fun f ↦ f a) (mulBilin I).map_zero
  mul_zero a := map_zero (mulBilin I a)

/-- Induced `R`-module structure on `I.Quotient`. -/
instance instModule (I : ZinbielIdeal R Z) : Module R I.Quotient :=
  inferInstanceAs (Module R (Z ⧸ I.toSubmodule))
end Quotient

/-- Canonical quotient homomorphism `Z →ₙₐ[R] I.Quotient`. -/
def mkQ (I : ZinbielIdeal R Z) : Z →ₙₐ[R] I.Quotient where
  toFun := I.toSubmodule.mkQ
  map_zero' := map_zero I.toSubmodule.mkQ
  map_add' := map_add I.toSubmodule.mkQ
  map_smul' := map_smul I.toSubmodule.mkQ
  map_mul' _ _ := rfl

/-- The canonical quotient map `I.mkQ` is surjective. -/
theorem mkQ_surjective (I : ZinbielIdeal R Z) : Function.Surjective I.mkQ :=
  I.toSubmodule.mkQ_surjective

/-- Canonical quotient homomorphism `Z →ₗ[R] I.Quotient` as an `R`-linear map. -/
def mkQLinear (I : ZinbielIdeal R Z) : Z →ₗ[R] I.Quotient := I.toSubmodule.mkQ
@[simp, grind =] theorem mkQLinear_apply (I : ZinbielIdeal R Z) (x : Z) :
    I.mkQLinear x = I.mkQ x := rfl
/-- The `R`-linear quotient map `I.mkQLinear` is surjective. -/
theorem mkQLinear_surjective (I : ZinbielIdeal R Z) : Function.Surjective I.mkQLinear :=
  I.toSubmodule.mkQ_surjective

/-- Canonical `R`-linear equivalence `I.Quotient ≃ₗ[R] (Z ⧸ I.toSubmodule)`. -/
def quotientLinearEquiv (I : ZinbielIdeal R Z) : I.Quotient ≃ₗ[R] (Z ⧸ I.toSubmodule) :=
  LinearEquiv.refl R (Z ⧸ I.toSubmodule)
@[simp, grind =] theorem quotientLinearEquiv_mkQ (I : ZinbielIdeal R Z) (x : Z) :
    I.quotientLinearEquiv (I.mkQ x) = Submodule.Quotient.mk x := rfl
@[simp, grind =] theorem quotientLinearEquiv_symm_mkQ (I : ZinbielIdeal R Z) (x : Z) :
    I.quotientLinearEquiv.symm (Submodule.Quotient.mk x) = I.mkQ x := rfl
/-- The kernel of `I.mkQLinear` equals `I.toSubmodule`. -/
theorem ker_mkQLinear (I : ZinbielIdeal R Z) : LinearMap.ker I.mkQLinear = I.toSubmodule :=
  I.toSubmodule.ker_mkQ
@[simp, grind =] theorem mkQ_eq_zero_iff (I : ZinbielIdeal R Z) {x : Z} :
    I.mkQ x = 0 ↔ x ∈ I := Submodule.Quotient.mk_eq_zero I.toSubmodule

namespace Quotient
/-- Left `R`-scalar compatibility for multiplication on `I.Quotient`. -/
instance instIsScalarTower (I : ZinbielIdeal R Z) : IsScalarTower R I.Quotient I.Quotient where
  smul_assoc r a b := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective a; obtain ⟨y, rfl⟩ := I.mkQ_surjective b
    change I.mkQ (r • x) * I.mkQ y = r • (I.mkQ x * I.mkQ y)
    rw [← map_mul, ← map_mul, smul_mul_assoc, map_smul]

/-- Right `R`-scalar compatibility for multiplication on `I.Quotient`. -/
instance instSMulCommClass (I : ZinbielIdeal R Z) : SMulCommClass R I.Quotient I.Quotient where
  smul_comm r a b := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective a; obtain ⟨y, rfl⟩ := I.mkQ_surjective b
    change r • (I.mkQ x * I.mkQ y) = I.mkQ x * I.mkQ (r • y)
    rw [← map_mul, ← map_mul, mul_smul_comm, map_smul]

/-- Every quotient of a Zinbiel `R`-algebra by a two-sided ideal satisfies `IsZinbiel`. -/
instance instIsZinbiel [IsZinbiel Z] (I : ZinbielIdeal R Z) : IsZinbiel I.Quotient :=
  I.mkQ_surjective.isZinbiel I.mkQ (map_add I.mkQ) (map_mul I.mkQ)

/-- Every quotient of a Zinbiel `R`-algebra by a two-sided ideal is a `ZinbielRing`. -/
instance instZinbielRing [IsZinbiel Z] (I : ZinbielIdeal R Z) : ZinbielRing I.Quotient :=
  ZinbielRing.ofIsZinbiel

/-- Quotients of finitely generated `R`-modules remain finitely generated. -/
instance instModuleFinite [Module.Finite R Z] (I : ZinbielIdeal R Z) : Module.Finite R I.Quotient :=
  Module.Finite.of_surjective I.mkQLinear I.mkQLinear_surjective
end Quotient

/-- Universal lift of a non-unital `R`-algebra homomorphism vanishing on `I` to `I.Quotient`. -/
def liftQ (I : ZinbielIdeal R Z) {W : Type*} [NonUnitalNonAssocRing W] [Module R W]
    (f : Z →ₙₐ[R] W) (hf : ∀ x ∈ I, f x = 0) : I.Quotient →ₙₐ[R] W :=
  let hker : I.toSubmodule ≤ LinearMap.ker (f : Z →ₗ[R] W) := fun z hz ↦ hf z hz
  { toFun := I.toSubmodule.liftQ (f : Z →ₗ[R] W) hker
    map_zero' := map_zero (I.toSubmodule.liftQ (f : Z →ₗ[R] W) hker)
    map_add' := map_add (I.toSubmodule.liftQ (f : Z →ₗ[R] W) hker)
    map_smul' := map_smul (I.toSubmodule.liftQ (f : Z →ₗ[R] W) hker)
    map_mul' := fun a b ↦ by
      obtain ⟨x, rfl⟩ := I.mkQ_surjective a; obtain ⟨y, rfl⟩ := I.mkQ_surjective b
      exact map_mul f x y }

@[simp, grind =] theorem liftQ_mkQ (I : ZinbielIdeal R Z) {W : Type*}
    [NonUnitalNonAssocRing W] [Module R W] (f : Z →ₙₐ[R] W) (hf : ∀ x ∈ I, f x = 0) (x : Z) :
    I.liftQ f hf (I.mkQ x) = f x := rfl
@[simp] theorem liftQ_comp_mkQ (I : ZinbielIdeal R Z) {W : Type*}
    [NonUnitalNonAssocRing W] [Module R W] (f : Z →ₙₐ[R] W) (hf : ∀ x ∈ I, f x = 0) :
    (I.liftQ f hf).comp I.mkQ = f := by ext x; exact I.liftQ_mkQ f hf x

/-- Uniqueness of the universal quotient homomorphism `I.liftQ f hf`. -/
theorem liftQ_unique (I : ZinbielIdeal R Z) {W : Type*} [NonUnitalNonAssocRing W] [Module R W]
    (f : Z →ₙₐ[R] W) (hf : ∀ x ∈ I, f x = 0) (g : I.Quotient →ₙₐ[R] W)
    (hg : g.comp I.mkQ = f) : g = I.liftQ f hf := by
  ext a; obtain ⟨x, rfl⟩ := I.mkQ_surjective a; rw [I.liftQ_mkQ, ← hg]; rfl

/-- Lattice correspondence between non-unital `R`-subalgebras of `I.Quotient` and non-unital
`R`-subalgebras of `Z` containing `I`. -/
def subalgebraOrderIso (I : ZinbielIdeal R Z) :
    NonUnitalSubalgebra R I.Quotient ≃o
      {S : NonUnitalSubalgebra R Z // I.toSubmodule ≤ S.toSubmodule} where
  toFun S' := ⟨S'.comap I.mkQ, fun x hx ↦ by
    change I.mkQ x ∈ S'; rw [I.mkQ_eq_zero_iff.mpr hx]; exact S'.zero_mem⟩
  invFun S := S.val.map I.mkQ
  left_inv S' := by
    ext y; simp only [NonUnitalSubalgebra.mem_map, NonUnitalSubalgebra.mem_comap]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y; exact ⟨x, hy, rfl⟩
  right_inv S := by
    ext x; simp only [NonUnitalSubalgebra.mem_comap, NonUnitalSubalgebra.mem_map]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hsub : x - a ∈ I := by rw [← I.mkQ_eq_zero_iff, map_sub, hax, sub_self]
    rw [← add_sub_cancel a x]; exact S.val.add_mem ha (S.property hsub)
  map_rel_iff' := ⟨fun h y hy ↦ by obtain ⟨x, rfl⟩ := I.mkQ_surjective y; exact h hy,
    fun h _ hx ↦ h hx⟩

@[simp, grind =] theorem subalgebraOrderIso_apply (I : ZinbielIdeal R Z)
    (S' : NonUnitalSubalgebra R I.Quotient) :
    (I.subalgebraOrderIso S').val = S'.comap I.mkQ := rfl
@[simp, grind =] theorem subalgebraOrderIso_symm_apply (I : ZinbielIdeal R Z)
    (S : {S : NonUnitalSubalgebra R Z // I.toSubmodule ≤ S.toSubmodule}) :
    I.subalgebraOrderIso.symm S = S.val.map I.mkQ := rfl

/-- Lattice correspondence between two-sided ideals of `I.Quotient` and two-sided ideals of
`Z` containing `I`. -/
def idealOrderIso (I : ZinbielIdeal R Z) :
    ZinbielIdeal R I.Quotient ≃o {J : ZinbielIdeal R Z // I ≤ J} where
  toFun J' := ⟨J'.comap I.mkQ, fun x hx ↦ by
    change I.mkQ x ∈ J'; rw [I.mkQ_eq_zero_iff.mpr hx]; exact J'.zero_mem⟩
  invFun J := J.val.map I.mkQ I.mkQ_surjective
  left_inv J' := by
    ext y; simp only [mem_map, mem_comap]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y; exact ⟨x, hy, rfl⟩
  right_inv J := by
    ext x; simp only [mem_comap, mem_map]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hsub : x - a ∈ I := by rw [← I.mkQ_eq_zero_iff, map_sub, hax, sub_self]
    rw [← add_sub_cancel a x]; exact J.val.add_mem ha (J.property hsub)
  map_rel_iff' := ⟨fun h y hy ↦ by obtain ⟨x, rfl⟩ := I.mkQ_surjective y; exact h hy,
    fun h _ hx ↦ h hx⟩

@[simp, grind =] theorem idealOrderIso_apply (I : ZinbielIdeal R Z)
    (J' : ZinbielIdeal R I.Quotient) :
    (I.idealOrderIso J').val = J'.comap I.mkQ := rfl
@[simp, grind =] theorem idealOrderIso_symm_apply (I : ZinbielIdeal R Z)
    (J : {J : ZinbielIdeal R Z // I ≤ J}) :
    I.idealOrderIso.symm J = J.val.map I.mkQ I.mkQ_surjective := rfl
end Quotient
end ZinbielIdeal

/-! ### 5. Left-power filtration and lower-power collapse -/

namespace Zinbiel
section Filtrations
variable (R Z : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]

/-- Left-power filtration `γ₀(Z) = ⊤`, `γ_{k+1}(Z) = ⊤ * γ_k(Z)`. -/
def leftPower : ℕ → Submodule R Z
  | 0 => ⊤
  | k + 1 => NonAssocAlgebra.mulSubmodule R ⊤ (leftPower k)

theorem leftPower_def :
    leftPower R Z = fun k ↦ Nat.rec ⊤ (fun _ ih ↦ NonAssocAlgebra.mulSubmodule R ⊤ ih) k := by
  ext1 k; induction k with | zero => rfl | succ k ih => simp [leftPower, ih]
@[simp, grind =] theorem leftPower_zero : leftPower R Z 0 = ⊤ := rfl
@[simp, grind =] theorem leftPower_succ (k : ℕ) :
    leftPower R Z (k + 1) = NonAssocAlgebra.mulSubmodule R ⊤ (leftPower R Z k) := rfl

/-- The left-power filtration is antitone (`γ_{k+1}(Z) ≤ γ_k(Z)`). -/
theorem leftPower_antitone : Antitone (leftPower R Z) :=
  antitone_nat_of_succ_le fun k ↦ by
    induction k with
    | zero => exact le_top
    | succ k ih => exact NonAssocAlgebra.mulSubmodule_mono le_rfl ih

/-- Right-power filtration `ρ₀(Z) = ⊤`, `ρ_{k+1}(Z) = ρ_k(Z) * ⊤`. -/
def rightPowerSeries : ℕ → Submodule R Z
  | 0 => ⊤
  | k + 1 => NonAssocAlgebra.mulSubmodule R (rightPowerSeries k) ⊤

theorem rightPowerSeries_def :
    rightPowerSeries R Z =
      fun k ↦ Nat.rec ⊤ (fun _ ih ↦ NonAssocAlgebra.mulSubmodule R ih ⊤) k := by
  ext1 k; induction k with | zero => rfl | succ k ih => simp [rightPowerSeries, ih]
@[simp, grind =] theorem rightPowerSeries_zero : rightPowerSeries R Z 0 = ⊤ := rfl
@[simp, grind =] theorem rightPowerSeries_succ (k : ℕ) :
    rightPowerSeries R Z (k + 1) = NonAssocAlgebra.mulSubmodule R (rightPowerSeries R Z k) ⊤ :=
  rfl

/-- Two-sided lower central filtration `L₀(Z) = ⊤`, `L_{k+1}(Z) = L_k(Z) * ⊤ ⊔ ⊤ * L_k(Z)`. -/
def lowerCentral : ℕ → Submodule R Z
  | 0 => ⊤
  | k + 1 =>
    NonAssocAlgebra.mulSubmodule R (lowerCentral k) ⊤ ⊔
      NonAssocAlgebra.mulSubmodule R ⊤ (lowerCentral k)

theorem lowerCentral_def :
    lowerCentral R Z =
      fun k ↦ Nat.rec ⊤ (fun _ ih ↦
        NonAssocAlgebra.mulSubmodule R ih ⊤ ⊔ NonAssocAlgebra.mulSubmodule R ⊤ ih) k := by
  ext1 k; induction k with | zero => rfl | succ k ih => simp [lowerCentral, ih]
@[simp, grind =] theorem lowerCentral_zero : lowerCentral R Z 0 = ⊤ := rfl
@[simp, grind =] theorem lowerCentral_succ (k : ℕ) :
    lowerCentral R Z (k + 1) =
      NonAssocAlgebra.mulSubmodule R (lowerCentral R Z k) ⊤ ⊔
        NonAssocAlgebra.mulSubmodule R ⊤ (lowerCentral R Z k) := rfl
end Filtrations

section PowerFiltration
variable (R Z : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z]

/-- Multiplicativity of the left-power filtration: `γ_i(Z) * γ_j(Z) ≤ γ_{i+j+1}(Z)`. -/
theorem mulSubmodule_leftPower_le (i j : ℕ) :
    NonAssocAlgebra.mulSubmodule R (leftPower R Z i) (leftPower R Z j) ≤
      leftPower R Z (i + j + 1) := by
  suffices h : ∀ s : ℕ, ∀ i j : ℕ, i + j = s →
      NonAssocAlgebra.mulSubmodule R (leftPower R Z i) (leftPower R Z j) ≤
        leftPower R Z (i + j + 1) from h (i + j) i j rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rintro (_ | i') j hij
    · rw [leftPower_zero, zero_add, ← leftPower_succ]
    · have hij' : i' + j < s := by omega
      have h1 := ih (i' + j) hij' i' j rfl
      have h2 := ih (j + i') (by omega) j i' rfl
      rw [show j + i' + 1 = i' + j + 1 by omega] at h2
      calc NonAssocAlgebra.mulSubmodule R (leftPower R Z (i' + 1)) (leftPower R Z j)
          = NonAssocAlgebra.mulSubmodule R
              (NonAssocAlgebra.mulSubmodule R ⊤ (leftPower R Z i')) (leftPower R Z j) := rfl
        _ ≤ NonAssocAlgebra.mulSubmodule R ⊤
              (NonAssocAlgebra.mulSubmodule R (leftPower R Z i') (leftPower R Z j) ⊔
                NonAssocAlgebra.mulSubmodule R (leftPower R Z j) (leftPower R Z i')) :=
            mulSubmodule_assoc_le ⊤ (leftPower R Z i') (leftPower R Z j)
        _ ≤ NonAssocAlgebra.mulSubmodule R ⊤ (leftPower R Z (i' + j + 1)) :=
            NonAssocAlgebra.mulSubmodule_mono le_rfl (sup_le h1 h2)
        _ = leftPower R Z ((i' + 1) + j + 1) := by
            rw [← leftPower_succ, show i' + j + 1 + 1 = i' + 1 + j + 1 by omega]

/-- Right multiplication absorption in the left-power filtration: `γ_k(Z) * ⊤ ≤ γ_{k+1}(Z)`. -/
theorem mulSubmodule_leftPower_top_le (k : ℕ) :
    NonAssocAlgebra.mulSubmodule R (leftPower R Z k) ⊤ ≤ leftPower R Z (k + 1) := by
  simpa only [leftPower_zero, add_zero] using mulSubmodule_leftPower_le R Z k 0

/-- Every `leftPower R Z k` is a two-sided ideal submodule of `Z`. -/
theorem isTwoSidedIdealSubmodule_leftPower (k : ℕ) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (leftPower R Z k) := by
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · exact leftPower_antitone R Z (Nat.le_succ k)
      (NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top hx)
  · exact leftPower_antitone R Z (Nat.le_succ k)
      (mulSubmodule_leftPower_top_le R Z k
        (NonAssocAlgebra.mul_mem_mulSubmodule hx Submodule.mem_top))

/-- Bundles `leftPower R Z k` as a two-sided `ZinbielIdeal R Z`. -/
def leftPowerIdeal (k : ℕ) : ZinbielIdeal R Z :=
  ZinbielIdeal.ofIsTwoSidedIdealSubmodule (isTwoSidedIdealSubmodule_leftPower R Z k)

@[simp, grind =] theorem toSubmodule_leftPowerIdeal (k : ℕ) :
    (leftPowerIdeal R Z k).toSubmodule = leftPower R Z k := rfl

/-- Collapse of the two-sided lower central series onto the left-power filtration:
`γ_k(Z) = L_k(Z)`. -/
theorem leftPower_eq_lowerCentral (k : ℕ) : leftPower R Z k = lowerCentral R Z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lowerCentral_succ, ← ih, leftPower_succ]
    exact (sup_eq_right.mpr (mulSubmodule_leftPower_top_le R Z k)).symm

/-- Collapse of `NonAssocAlgebra.lowerPower` onto the shifted left-power filtration:
`γ_k(Z) = lowerPower R Z (k + 1)`. -/
theorem leftPower_eq_lowerPower (k : ℕ) :
    leftPower R Z k = NonAssocAlgebra.lowerPower R Z (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · rw [leftPower_zero, zero_add, NonAssocAlgebra.lowerPower_one]
    · rw [NonAssocAlgebra.lowerPower_eq_iSup R Z (by omega)]
      refine le_antisymm ?_ (iSup₂_le fun i hi ↦ ?_)
      · rw [leftPower_succ, ih m (Nat.lt_succ_self m),
          ← NonAssocAlgebra.lowerPower_one (R := R) (A := Z)]
        have hmem : 1 ∈ Finset.Ico 1 (m + 2) := by simp
        refine le_trans ?_ (le_iSup₂ (f := fun j _ ↦
          NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.lowerPower R Z j)
            (NonAssocAlgebra.lowerPower R Z (m + 2 - j))) 1 hmem)
        rw [show m + 2 - 1 = m + 1 by omega]
      · simp only [Finset.mem_Ico] at hi
        obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' hi.1
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m + 2 - i by omega)
        rw [show m + 1 + 1 - i = q + 1 by omega, show i = p + 1 by omega,
          ← ih p (by omega), ← ih q (by omega)]
        refine le_trans (mulSubmodule_leftPower_le R Z p q) ?_
        rw [show p + q + 1 = m + 1 by omega]

/-- A Zinbiel `R`-algebra is nilpotent if and only if `leftPower R Z n = ⊥` for some `n : ℕ`. -/
theorem isNilpotent_iff_exists_leftPower_eq_bot :
    NonAssocAlgebra.IsNilpotent R Z ↔ ∃ n : ℕ, leftPower R Z n = ⊥ := by
  rw [NonAssocAlgebra.isNilpotent_iff]
  refine ⟨fun ⟨k, hk, hbot⟩ ↦ ?_, fun ⟨n, hbot⟩ ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨n, by rwa [leftPower_eq_lowerPower]⟩
  · exact ⟨n + 1, by omega, by rwa [← leftPower_eq_lowerPower]⟩

end PowerFiltration

/-- Functoriality of `leftPower` under surjective non-unital `R`-algebra homomorphisms. -/
theorem leftPower_map_surjective {R Z W : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z]
    [Module R Z] [NonUnitalNonAssocSemiring W] [Module R W]
    (f : Z →ₙₐ[R] W) (hf : Function.Surjective f) (k : ℕ) :
    (leftPower R Z k).map (f : Z →ₗ[R] W) = leftPower R W k := by
  induction k with
  | zero => rw [leftPower_zero, leftPower_zero, Submodule.map_top, LinearMap.range_eq_top]; exact hf
  | succ k ih =>
    rw [leftPower_succ, leftPower_succ, NonAssocAlgebra.mulSubmodule_map_hom, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf, ih]

end Zinbiel
