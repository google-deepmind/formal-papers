module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Category.BoolRing
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.CategoryTheory.Monad.Limits

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Tactic.LinearCombination

/-!
# Category of Boolean Rings, Stone Epimorphism Surjectivity, and Booleanization Adjunctions

Develops Stone's surjectivity of epimorphisms and balancedness of `BoolRing` (contrasted with
`CommRingCat`), completeness, reflective cocompleteness via Booleanization, non-existence of a
right adjoint to `forget₂ BoolRing CommRingCat`, and the idempotent functor with its right
adjointness over `CommAlgCat (ZMod 2)`.

## Main declarations

- `CommRingCat.booleanIdeal`, `CommRingCat.Booleanization`, `CommRingCat.IdemCarrier`,
  `CommRingCat.idemFunctor`: Boolean ideal/quotient and idempotent Boolean ring functor.
- `BooleanRing.toZModTwoAlgebra`, `BoolRing.toCommAlgF2`, `CommAlgCat.idemSubalgebraF2`,
  `CommAlgCat.idemF2Functor`: `𝔽₂`-algebra inclusion and idempotent subalgebra functor.
- `BoolRing.mono_iff_injective`, `BoolRing.surjective_of_epi`, `BoolRing.epi_tfae`,
  `BoolRing.instBalanced`, `CommRingCat.not_balanced`: Stone surjectivity and balancedness.
- `BoolRing.booleanize`, `BoolRing.booleanizeAdj`, `BoolRing.instHasLimits`,
  `BoolRing.instHasColimits`, `BoolRing.isTerminalPUnit`, `BoolRing.isInitialZModTwo`,
  `BoolRing.not_isLeftAdjoint_forget₂`, `BoolRing.forget₂CompIdemIso`, `BoolRing.toCommAlgF2Adj`:
  Booleanization adjunction, completeness/cocompleteness, and `𝔽₂`-algebra right adjoint.

## References

* Pelle Brooke Borgeke, *SAT Solving by Multiplication in and Addition out of Clauses*,
  arXiv:2610.30523 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe w v u
open CategoryTheory CategoryTheory.Limits

/-! ### Auxiliary `BooleanRing` instances on `ZMod 2`, `ULift`, and `Subring` -/

namespace ZMod
/-- The two-element ring `ZMod 2` is a Boolean ring. -/
instance instBooleanRingTwo : BooleanRing (ZMod 2) where
  isIdempotentElem | 0 => IsIdempotentElem.zero | 1 => IsIdempotentElem.one
end ZMod

namespace ULift
/-- Universe lifting preserves `BooleanRing` structure. -/
instance instBooleanRing {R : Type u} [BooleanRing R] : BooleanRing (ULift.{v} R) where
  isIdempotentElem x := ULift.ext (BooleanRing.isIdempotentElem x.down)
end ULift

namespace Subring
/-- Any subring of a Boolean ring is a Boolean ring. -/
instance instBooleanRing {R : Type u} [BooleanRing R] (S : Subring R) : BooleanRing S where
  toRing := S.toRing
  isIdempotentElem x := Subtype.ext (BooleanRing.isIdempotentElem (x : R))
end Subring

/-! ### Booleanization ideal, quotient, and universal property -/
namespace CommRingCat
section Booleanization
variable (R : Type u) [CommRing R]
/-- The Boolean ideal `I_Bool(R) = ⟨r^2 - r | r ∈ R⟩` of a commutative ring `R`. -/
def booleanIdeal : Ideal R := Ideal.span {x : R | ∃ r : R, r ^ 2 - r = x}

/-- Definitional unfolding of `booleanIdeal R`. -/
theorem booleanIdeal_def : booleanIdeal R = Ideal.span {x : R | ∃ r : R, r ^ 2 - r = x} := rfl

/-- Every generator `r ^ 2 - r` belongs to `booleanIdeal R`. -/
theorem sq_sub_self_mem_booleanIdeal (r : R) : r ^ 2 - r ∈ booleanIdeal R :=
  Ideal.subset_span ⟨r, rfl⟩

/-- An ideal `I` contains `booleanIdeal R` iff it contains every `r ^ 2 - r`. -/
@[grind =]
theorem booleanIdeal_le_iff (I : Ideal R) : booleanIdeal R ≤ I ↔ ∀ r : R, r ^ 2 - r ∈ I := by
  rw [booleanIdeal, Ideal.span_le]
  refine ⟨fun h r ↦ h (show r ^ 2 - r ∈ {x : R | ∃ s : R, s ^ 2 - s = x} from ⟨r, rfl⟩), ?_⟩
  rintro h x ⟨r, rfl⟩
  exact h r

/-- The Booleanization quotient ring `R_Bool = R ⧸ booleanIdeal R` of a commutative ring `R`. -/
abbrev Booleanization : Type u := R ⧸ booleanIdeal R
namespace Booleanization
/-- The Booleanization `R ⧸ booleanIdeal R` of any commutative ring `R` is a Boolean ring. -/
instance instBooleanRing : BooleanRing (Booleanization R) where
  toRing := Ideal.Quotient.ring (booleanIdeal R)
  isIdempotentElem := by
    rintro ⟨r⟩
    change Ideal.Quotient.mk (booleanIdeal R) r * Ideal.Quotient.mk (booleanIdeal R) r =
      Ideal.Quotient.mk (booleanIdeal R) r
    rw [← map_mul, ← sq, Ideal.Quotient.eq]
    exact sq_sub_self_mem_booleanIdeal R r

/-- The canonical quotient ring homomorphism `η_R : R →+* Booleanization R`. -/
def mk : R →+* Booleanization R := Ideal.Quotient.mk (booleanIdeal R)

/-- Definitional unfolding of `Booleanization.mk R`. -/
theorem mk_def : mk R = Ideal.Quotient.mk (booleanIdeal R) := rfl

/-- The canonical quotient map `mk R : R →+* Booleanization R` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R) := Ideal.Quotient.mk_surjective
variable {R}
/-- Ring homomorphisms out of `Booleanization R` are determined by precomposition with `mk R`. -/
@[ext] theorem ringHom_ext {S : Type v} [Semiring S] {f g : Booleanization R →+* S}
    (h : f.comp (mk R) = g.comp (mk R)) : f = g := Ideal.Quotient.ringHom_ext h

/-- Universal property of `Booleanization R`: any ring homomorphism `f : R →+* B` into a Boolean
ring `B` descends uniquely to `Booleanization R →+* B`. -/
def lift {B : Type v} [BooleanRing B] (f : R →+* B) : Booleanization R →+* B :=
  Ideal.Quotient.lift (booleanIdeal R) f fun _ hx ↦
    ((booleanIdeal_le_iff R (RingHom.ker f)).2 fun r ↦ by
      rw [RingHom.mem_ker, map_sub, map_pow, sq, BooleanRing.mul_self, sub_self]) hx

/-- Evaluating `Booleanization.lift f` on a quotient class `mk R r` yields `f r`. -/
@[simp, grind =] theorem lift_mk {B : Type v} [BooleanRing B] (f : R →+* B) (r : R) :
    lift f (mk R r) = f r := rfl

/-- Precomposing `Booleanization.lift f` with `mk R` recovers `f`. -/
@[simp, grind =] theorem lift_comp_mk {B : Type v} [BooleanRing B] (f : R →+* B) :
    (lift f).comp (mk R) = f := RingHom.ext (lift_mk f)

/-- Uniqueness of the descended ring homomorphism `Booleanization.lift f`. -/
theorem lift_unique {B : Type v} [BooleanRing B] {f : R →+* B} {g : Booleanization R →+* B}
    (hg : g.comp (mk R) = f) : g = lift f := ringHom_ext (hg.trans (lift_comp_mk f).symm)

/-- Functorial action of `Booleanization` on a ring homomorphism `f : R →+* S`. -/
def map {S : Type v} [CommRing S] (f : R →+* S) : Booleanization R →+* Booleanization S :=
  lift (B := Booleanization S) ((mk S).comp f)

/-- Definitional unfolding of `Booleanization.map f`. -/
theorem map_def {S : Type v} [CommRing S] (f : R →+* S) :
    map f = lift (B := Booleanization S) ((mk S).comp f) := rfl

/-- Action of `Booleanization.map f` on a quotient class `mk R r`. -/
@[simp, grind =] theorem map_mk {S : Type v} [CommRing S] (f : R →+* S) (r : R) :
    map f (mk R r) = mk S (f r) := rfl

/-- `Booleanization.map` sends the identity ring homomorphism to the identity. -/
@[simp, grind =] theorem map_id : map (RingHom.id R) = RingHom.id (Booleanization R) :=
  ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- `Booleanization.map` preserves composition of ring homomorphisms. -/
@[simp, grind =] theorem map_comp {S : Type v} {T : Type w} [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) :=
  ringHom_ext (RingHom.ext fun _ ↦ rfl)
end Booleanization
end Booleanization

/-! ### Idempotent Boolean ring functor on commutative rings -/
section IdemCarrier
/-- The set `{e : R // IsIdempotentElem e}` of idempotent elements of a commutative ring `R`,
equipped below with its Boolean ring structure under symmetric difference `e + f - 2 * e * f`. -/
def IdemCarrier (R : Type u) [CommRing R] : Type u := {e : R // IsIdempotentElem e}

/-- Definitional unfolding of `IdemCarrier R`. -/
theorem IdemCarrier_def (R : Type u) [CommRing R] :
    IdemCarrier R = {e : R // IsIdempotentElem e} := rfl
namespace IdemCarrier
variable {R : Type u} [CommRing R]
/-- Coercion from `IdemCarrier R` to the ambient commutative ring `R`. -/
instance instCoeOut : CoeOut (IdemCarrier R) R := ⟨Subtype.val⟩

/-- Two elements of `IdemCarrier R` are equal iff their underlying elements in `R` are equal. -/
@[ext] theorem ext {e f : IdemCarrier R} (h : (e : R) = (f : R)) : e = f := Subtype.ext h

/-- An element `e : IdemCarrier R` is idempotent in `R`. -/
theorem prop (e : IdemCarrier R) : IsIdempotentElem (e : R) := e.property

/-- Multiplying the coercion of `e : IdemCarrier R` by itself yields `(e : R)`. -/
@[simp, grind =] theorem mul_self_coe (e : IdemCarrier R) : (e : R) * (e : R) = (e : R) :=
  e.property

/-- The zero idempotent `0` in `IdemCarrier R`. -/
instance instZero : Zero (IdemCarrier R) := ⟨⟨0, IsIdempotentElem.zero⟩⟩

/-- The unit idempotent `1` in `IdemCarrier R`. -/
instance instOne : One (IdemCarrier R) := ⟨⟨1, IsIdempotentElem.one⟩⟩

/-- Symmetric difference addition `e ⊕ f = e + f - 2 * e * f` of idempotents. -/
instance instAdd : Add (IdemCarrier R) where
  add e f := ⟨(e : R) + f - 2 * e * f, by
    rw [IsIdempotentElem]
    linear_combination (1 - 4 * (f : R) + 4 * f * f) * e.property.eq + f.property.eq⟩

/-- Negation on `IdemCarrier R` is the identity map, since `e ⊕ e = 0`. -/
instance instNeg : Neg (IdemCarrier R) where neg e := e

/-- Subtraction on `IdemCarrier R` coincides with symmetric difference addition. -/
instance instSub : Sub (IdemCarrier R) where sub e f := e + f

/-- Multiplication on `IdemCarrier R` inherited from ambient multiplication in `R`. -/
instance instMul : Mul (IdemCarrier R) where
  mul e f := ⟨(e : R) * f, e.property.mul_of_commute (Commute.all (e : R) f) f.property⟩

/-- Coercion of `0 : IdemCarrier R` to `R`. -/
@[simp, grind =] theorem coe_zero : ((0 : IdemCarrier R) : R) = 0 := rfl

/-- Coercion of `1 : IdemCarrier R` to `R`. -/
@[simp, grind =] theorem coe_one : ((1 : IdemCarrier R) : R) = 1 := rfl

/-- Coercion of symmetric difference addition in `IdemCarrier R` to `R`. -/
@[simp, grind =] theorem coe_add (e f : IdemCarrier R) :
    ((e + f : IdemCarrier R) : R) = (e : R) + f - 2 * e * f := rfl

/-- Coercion of negation in `IdemCarrier R` to `R`. -/
@[simp, grind =] theorem coe_neg (e : IdemCarrier R) : ((-e : IdemCarrier R) : R) = (e : R) := rfl

/-- Coercion of subtraction in `IdemCarrier R` to `R`. -/
@[simp, grind =] theorem coe_sub (e f : IdemCarrier R) :
    ((e - f : IdemCarrier R) : R) = (e : R) + f - 2 * e * f := rfl

/-- Coercion of multiplication in `IdemCarrier R` to `R`. -/
@[simp, grind =] theorem coe_mul (e f : IdemCarrier R) :
    ((e * f : IdemCarrier R) : R) = (e : R) * f := rfl

/-- The idempotents `IdemCarrier R` of any commutative ring `R` form a Boolean ring under
symmetric difference addition `e + f - 2 * e * f` and ambient multiplication. -/
instance instBooleanRing : BooleanRing (IdemCarrier R) where
  add_assoc a b c := ext (by
    simp only [coe_add]
    ring)
  zero_add a := ext (by simp)
  add_zero a := ext (by simp)
  add_comm a b := ext (by
    simp only [coe_add]
    ring)
  neg_add_cancel a := ext (by
    simp only [coe_add, coe_neg, coe_zero]
    linear_combination -2 * a.property.eq)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := ext (mul_assoc (a : R) b c)
  one_mul a := ext (one_mul (a : R))
  mul_one a := ext (mul_one (a : R))
  zero_mul a := ext (zero_mul (a : R))
  mul_zero a := ext (mul_zero (a : R))
  left_distrib a b c := ext (by
    simp only [coe_mul, coe_add]
    linear_combination 2 * (b : R) * c * a.property.eq)
  right_distrib a b c := ext (by
    simp only [coe_mul, coe_add]
    linear_combination 2 * (a : R) * b * c.property.eq)
  isIdempotentElem a := ext a.property

/-- Restriction of a ring homomorphism `φ : R →+* S` to Boolean rings of idempotents. -/
def map {S : Type v} [CommRing S] (φ : R →+* S) : IdemCarrier R →+* IdemCarrier S where
  toFun e := ⟨φ (e : R), e.property.map φ⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' e f := Subtype.ext (map_mul φ (e : R) f)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' e f := Subtype.ext (by
    change φ ((e : R) + f - 2 * e * f) = φ e + φ f - 2 * φ e * φ f
    simp [map_sub, map_add, map_mul, map_ofNat])

/-- Definitional unfolding of `IdemCarrier.map φ`. -/
theorem map_def {S : Type v} [CommRing S] (φ : R →+* S) :
    (map φ : IdemCarrier R → IdemCarrier S) = fun e ↦ ⟨φ (e : R), e.property.map φ⟩ := rfl

/-- Coercion of `IdemCarrier.map φ e` to `S`. -/
@[simp, grind =] theorem coe_map_apply {S : Type v} [CommRing S] (φ : R →+* S)
    (e : IdemCarrier R) : (map φ e : S) = φ (e : R) := rfl

/-- `IdemCarrier.map` sends the identity ring homomorphism to the identity. -/
@[simp, grind =] theorem map_id : map (RingHom.id R) = RingHom.id (IdemCarrier R) :=
  RingHom.ext fun _ ↦ rfl

/-- `IdemCarrier.map` preserves composition of ring homomorphisms. -/
@[simp, grind =] theorem map_comp {S : Type v} {T : Type w} [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) : map (ψ.comp φ) = (map ψ).comp (map φ) := RingHom.ext fun _ ↦ rfl
end IdemCarrier
/-- The idempotent functor `Idem : CommRingCat ⥤ BoolRing` sending each commutative ring `R` to
its Boolean ring `IdemCarrier R` of idempotents. -/
def idemFunctor : CommRingCat.{u} ⥤ BoolRing.{u} where
  obj R := BoolRing.of (IdemCarrier R)
  map φ := BoolRing.ofHom (IdemCarrier.map φ.hom)
  map_id _ := BoolRing.hom_ext IdemCarrier.map_id
  map_comp φ ψ := BoolRing.hom_ext (IdemCarrier.map_comp φ.hom ψ.hom)

/-- Object action of `idemFunctor`. -/
@[grind =] theorem idemFunctor_obj (R : CommRingCat.{u}) :
    idemFunctor.obj R = BoolRing.of (IdemCarrier R) := rfl

/-- Morphism action of `idemFunctor`. -/
@[simp, grind =] theorem idemFunctor_map {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (idemFunctor.map φ).hom = IdemCarrier.map φ.hom := rfl
end IdemCarrier
end CommRingCat

/-! ### `𝔽₂`-algebra structure on Boolean rings and idempotent `𝔽₂`-subalgebra functor -/
namespace BooleanRing
/-- Every element of a Boolean ring is `2`-torsion under natural scalar multiplication. -/
@[grind =] theorem two_nsmul_eq_zero {B : Type u} [BooleanRing B] (b : B) : 2 • b = 0 := by
  rw [two_nsmul, BooleanRing.add_self]

/-- Every Boolean ring `B` carries a canonical `ZMod 2`-module structure because `2 • b = 0`. -/
@[instance_reducible] def toZModTwoModule (B : Type u) [BooleanRing B] : Module (ZMod 2) B :=
  AddCommGroup.zmodModule two_nsmul_eq_zero

/-- Definitional unfolding of `BooleanRing.toZModTwoModule B`. -/
theorem toZModTwoModule_def (B : Type u) [BooleanRing B] :
    toZModTwoModule B = AddCommGroup.zmodModule two_nsmul_eq_zero := rfl

/-- Every Boolean ring `B` carries a unique `ZMod 2`-algebra structure. Kept as an explicit
`@[instance_reducible] def` rather than a global `instance` to avoid an `Algebra (ZMod 2) (ZMod 2)`
diamond with `Algebra.id (ZMod 2)`. -/
@[instance_reducible] def toZModTwoAlgebra (B : Type u) [BooleanRing B] : Algebra (ZMod 2) B :=
  let _ : Module (ZMod 2) B := toZModTwoModule B
  ZMod.algebraOfModule 2 B

/-- Definitional unfolding of `BooleanRing.toZModTwoAlgebra B`. -/
theorem toZModTwoAlgebra_def (B : Type u) [BooleanRing B] :
    toZModTwoAlgebra B =
      (let _ : Module (ZMod 2) B := toZModTwoModule B
       ZMod.algebraOfModule 2 B) := rfl

/-- Any ring homomorphism out of a `ZMod 2`-algebra commutes with the `ZMod 2`-algebra maps. -/
@[grind =] theorem zmodTwo_commutes {B : Type u} {A : Type v} [CommRing B] [Algebra (ZMod 2) B]
    [CommRing A] [Algebra (ZMod 2) A] (φ : B →+* A) (r : ZMod 2) :
    φ (algebraMap (ZMod 2) B r) = algebraMap (ZMod 2) A r := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
  rw [map_intCast, map_intCast, map_intCast]
end BooleanRing
namespace CommAlgCat
/-- In a commutative `𝔽₂`-algebra `A`, `2 = 0`, so idempotents are closed under ambient addition
and form an `𝔽₂`-subalgebra `idemSubalgebraF2 A : Subalgebra (ZMod 2) A`. -/
def idemSubalgebraF2 (A : Type u) [CommRing A] [Algebra (ZMod 2) A] : Subalgebra (ZMod 2) A where
  carrier := {e : A | IsIdempotentElem e}
  mul_mem' {a b} ha hb := ha.mul_of_commute (Commute.all a b) hb
  one_mem' := IsIdempotentElem.one
  add_mem' {a b} ha hb := by
    have h2 : (2 : A) = 0 := by
      have hc : (algebraMap (ZMod 2) A) (1 + 1) = 0 := by
        rw [show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
      rwa [map_add, map_one, one_add_one_eq_two] at hc
    change (a + b) * (a + b) = a + b
    linear_combination ha.eq + hb.eq + a * b * h2
  zero_mem' := IsIdempotentElem.zero
  algebraMap_mem'
    | 0 => by simpa using IsIdempotentElem.zero
    | 1 => by simpa using IsIdempotentElem.one

/-- Carrier set of `idemSubalgebraF2 A`. -/
theorem idemSubalgebraF2_def (A : Type u) [CommRing A] [Algebra (ZMod 2) A] :
    (idemSubalgebraF2 A : Set A) = {e : A | IsIdempotentElem e} := rfl

/-- Membership in `idemSubalgebraF2 A` is equivalent to idempotence in `A`. -/
@[simp, grind =] theorem mem_idemSubalgebraF2 {A : Type u} [CommRing A] [Algebra (ZMod 2) A]
    {a : A} : a ∈ idemSubalgebraF2 A ↔ IsIdempotentElem a := Iff.rfl

/-- The idempotent subalgebra `idemSubalgebraF2 A` of a commutative `𝔽₂`-algebra `A` is a Boolean
ring under the ambient ring operations of `A`. -/
instance instBooleanRingIdemSubalgebraF2 (A : Type u) [CommRing A] [Algebra (ZMod 2) A] :
    BooleanRing (idemSubalgebraF2 A) where
  toRing := (idemSubalgebraF2 A).toRing
  isIdempotentElem x := Subtype.ext x.property

/-- The idempotent subalgebra functor `Idem_{𝔽₂} : CommAlgCat (ZMod 2) ⥤ BoolRing`. -/
def idemF2Functor : CommAlgCat.{u} (ZMod 2) ⥤ BoolRing.{u} where
  obj A := BoolRing.of (idemSubalgebraF2 A)
  map {A B} f := BoolRing.ofHom (R := idemSubalgebraF2 A) (S := idemSubalgebraF2 B)
    { toFun x := ⟨f.hom x.val, x.property.map f.hom.toRingHom⟩
      map_one' := Subtype.ext (map_one f.hom)
      map_mul' x y := Subtype.ext (map_mul f.hom x.val y.val)
      map_zero' := Subtype.ext (map_zero f.hom)
      map_add' x y := Subtype.ext (map_add f.hom x.val y.val) }
  map_id _ := BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl)
  map_comp _ _ := BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl)

/-- Object action of `idemF2Functor`. -/
@[grind =] theorem idemF2Functor_obj (A : CommAlgCat.{u} (ZMod 2)) :
    idemF2Functor.obj A = BoolRing.of (idemSubalgebraF2 A) := rfl

/-- Pointwise coercion of `idemF2Functor.map f`. -/
@[simp, grind =] theorem coe_idemF2Functor_map_apply {A B : CommAlgCat.{u} (ZMod 2)} (f : A ⟶ B)
    (x : idemSubalgebraF2 A) : Subtype.val ((idemF2Functor.map f).hom x) = f x.val := rfl
end CommAlgCat
namespace BoolRing
/-! ### Full/faithful forgetful functor, isomorphism reflection, and monomorphisms -/

/-- The forgetful functor `forget₂ BoolRing CommRingCat` is fully faithful. -/
def fullyFaithfulForget₂CommRing : (forget₂ BoolRing.{u} CommRingCat.{u}).FullyFaithful where
  preimage {A B} f := ofHom (R := A) (S := B) f.hom

/-- Explicit preimage formula for `fullyFaithfulForget₂CommRing`. -/
@[simp, grind =] theorem fullyFaithfulForget₂CommRing_preimage {A B : BoolRing.{u}}
    (f : (forget₂ BoolRing.{u} CommRingCat.{u}).obj A ⟶
      (forget₂ BoolRing.{u} CommRingCat.{u}).obj B) :
    (fullyFaithfulForget₂CommRing.preimage f).hom = f.hom := rfl

/-- `forget₂ BoolRing CommRingCat` is full. -/
instance instFullForget₂CommRing : (forget₂ BoolRing.{u} CommRingCat.{u}).Full :=
  fullyFaithfulForget₂CommRing.full

/-- `forget₂ BoolRing CommRingCat` is faithful. -/
instance instFaithfulForget₂CommRing : (forget₂ BoolRing.{u} CommRingCat.{u}).Faithful :=
  fullyFaithfulForget₂CommRing.faithful

/-- `forget₂ BoolRing CommRingCat` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget₂CommRing :
    (forget₂ BoolRing.{u} CommRingCat.{u}).ReflectsIsomorphisms :=
  fullyFaithfulForget₂CommRing.reflectsIsomorphisms

/-- The forgetful functor `forget BoolRing : BoolRing ⥤ Type u` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget BoolRing.{u}).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    rw [CategoryTheory.isIso_iff_bijective] at hf
    exact ⟨(Iso.mk (RingEquiv.ofBijective f.hom hf)).inv,
      hom_ext (RingHom.ext fun x ↦ (RingEquiv.ofBijective f.hom hf).symm_apply_apply x),
      hom_ext (RingHom.ext fun y ↦ (RingEquiv.ofBijective f.hom hf).apply_symm_apply y)⟩

/-- A morphism `f : A ⟶ B` in `BoolRing` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {A B : BoolRing.{u}} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f.hom :=
  ConcreteCategory.isIso_iff_bijective f

/-- A morphism `f : A ⟶ B` in `BoolRing` is a monomorphism iff its underlying map is injective. -/
theorem mono_iff_injective {A B : BoolRing.{u}} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf x y hxy ↦ ?_, ConcreteCategory.mono_of_injective f⟩
  let P : Type u := A × A
  let _ : BooleanRing P :=
    { toRing := Prod.instRing
      isIdempotentElem p :=
        Prod.ext (BooleanRing.isIdempotentElem p.1) (BooleanRing.isIdempotentElem p.2) }
  let K : Subring P := (f.hom.comp (RingHom.fst A A)).eqLocus (f.hom.comp (RingHom.snd A A))
  let p₁ : of K ⟶ A := ofHom (R := K) (S := A) ((RingHom.fst A A).comp K.subtype)
  let p₂ : of K ⟶ A := ofHom (R := K) (S := A) ((RingHom.snd A A).comp K.subtype)
  have hp : p₁ ≫ f = p₂ ≫ f := hom_ext (RingHom.ext fun z ↦ z.property)
  exact congrArg (fun g : of K ⟶ A ↦ g.hom ⟨(x, y), hxy⟩) ((cancel_mono f).mp hp)

/-! ### Stone surjectivity of epimorphisms and balancedness of `BoolRing` -/
section StoneEpi
private theorem mem_span_singleton_iff {B : Type u} [BooleanRing B] (c y : B) :
    y ∈ Ideal.span ({c} : Set B) ↔ y * (1 - c) = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨y, by linear_combination h⟩⟩
  rw [hz]
  linear_combination -z * BooleanRing.mul_self c

/-- Characterization of the extension `Ideal.map S.subtype 𝔪` from a Boolean subring `S ≤ B`. -/
private theorem mem_map_subtype_iff_exists_mul {B : Type u} [BooleanRing B] (S : Subring B)
    (𝔪 : Ideal S) (y : B) : y ∈ Ideal.map S.subtype 𝔪 ↔ ∃ m ∈ 𝔪, y = (m : B) * y := by
  let J : Ideal B :=
    { carrier := {z : B | ∃ m ∈ 𝔪, z = (m : B) * z}
      add_mem' := by
        rintro y₁ y₂ ⟨m₁, hm₁, hy₁⟩ ⟨m₂, hm₂, hy₂⟩
        let m : S := m₁ + m₂ + m₁ * m₂
        have hjoin : ∀ u v : B, u * (u + v + u * v) = u := fun u v ↦ by
          linear_combination (1 + v) * BooleanRing.mul_self u + BooleanRing.add_self (u * v)
        have hm₁m : (m₁ : B) * (m : B) = m₁ := hjoin m₁ m₂
        have hm₂m : (m₂ : B) * (m : B) = m₂ := by simpa [m, add_comm, mul_comm] using hjoin m₂ m₁
        refine ⟨m, 𝔪.add_mem (𝔪.add_mem hm₁ hm₂) (𝔪.mul_mem_left m₁ hm₂), ?_⟩
        linear_combination (1 - (m : B)) * (hy₁ + hy₂) - y₁ * hm₁m - y₂ * hm₂m
      zero_mem' := ⟨0, 𝔪.zero_mem, by simp⟩
      smul_mem' := fun c z ⟨m, hm, hz⟩ ↦ ⟨m, hm, by
        rw [smul_eq_mul]
        linear_combination c * hz⟩ }
  have hIJ : Ideal.map S.subtype 𝔪 = J := le_antisymm
    (Ideal.map_le_iff_le_comap.2 fun m hm ↦ ⟨m, hm, (BooleanRing.mul_self (m : B)).symm⟩)
    (fun z ⟨m, hm, hz⟩ ↦ hz ▸
      (Ideal.map S.subtype 𝔪).mul_mem_right z (Ideal.mem_map_of_mem S.subtype hm))
  rw [hIJ]
  rfl

private theorem sup_map_span_ne_top {B : Type u} [BooleanRing B] {S : Subring B} {𝔪 : Ideal S}
    (h𝔪 : 𝔪.IsMaximal) {c : B} (hc : (Ideal.span ({c} : Set B)).comap S.subtype ≤ 𝔪) :
    Ideal.map S.subtype 𝔪 ⊔ Ideal.span ({c} : Set B) ≠ ⊤ := by
  intro htop
  rcases Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop) with ⟨u, hu, v, hv, huv⟩
  rcases (mem_map_subtype_iff_exists_mul S 𝔪 u).1 hu with ⟨m, hm, hmu⟩
  rcases Ideal.mem_span_singleton.1 hv with ⟨z, rfl⟩
  have hmul : (1 - (m : B)) * (1 - c) = 0 := by
    linear_combination -(1 - (m : B)) * (1 - c) * huv + (1 - (m : B)) * (1 - c) * hmu -
      (1 - c) * u * BooleanRing.mul_self (m : B) - (1 - (m : B)) * z * BooleanRing.mul_self c
  have h1m_mem : (1 - m : S) ∈ (Ideal.span ({c} : Set B)).comap S.subtype := by
    rwa [Ideal.mem_comap, mem_span_singleton_iff]
  exact h𝔪.ne_top ((Ideal.eq_top_iff_one 𝔪).2 (by simpa using 𝔪.add_mem hm (hc h1m_mem)))

private noncomputable def maximalCharZModHom {B : Type u} [BooleanRing B] (𝔫 : Ideal B)
    [hmax : 𝔫.IsMaximal] : B →+* ULift.{u} (ZMod 2) := by
  classical
  have hp : 𝔫.IsPrime := hmax.isPrime
  have hor : ∀ x : B, x ∈ 𝔫 ∨ 1 - x ∈ 𝔫 := fun x ↦ hp.mem_or_mem (by
    rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
    exact 𝔫.zero_mem)
  exact
    { toFun x := if x ∈ 𝔫 then 0 else 1
      map_one' := by simp [show (1 : B) ∉ 𝔫 from fun h1 ↦ hmax.ne_top (𝔫.eq_top_iff_one.2 h1)]
      map_zero' := by simp [𝔫.zero_mem]
      map_mul' x y := by
        by_cases hx : x ∈ 𝔫
        · simp [hx, 𝔫.mul_mem_right y hx]
        · by_cases hy : y ∈ 𝔫
          · simp [hx, hy, 𝔫.mul_mem_left x hy]
          · have hxy : x * y ∉ 𝔫 := fun hxy ↦ (hp.mem_or_mem hxy).elim hx hy
            simp [hx, hy, hxy]
      map_add' x y := by
        by_cases hx : x ∈ 𝔫
        · by_cases hy : y ∈ 𝔫
          · simp [hx, hy, 𝔫.add_mem hx hy]
          · simp [hx, hy, show x + y ∉ 𝔫 from fun hxy ↦ hy (by
              have hm := 𝔫.add_mem hx hxy
              rwa [← add_assoc, BooleanRing.add_self, zero_add] at hm)]
        · by_cases hy : y ∈ 𝔫
          · simp [hx, hy, show x + y ∉ 𝔫 from fun hxy ↦ hx (by
              have hm := 𝔫.add_mem hxy hy
              rwa [add_assoc, BooleanRing.add_self, add_zero] at hm)]
          · have hxy : x + y ∈ 𝔫 := by
              have hm := 𝔫.add_mem ((hor x).resolve_left hx) ((hor y).resolve_left hy)
              have heq : (1 - x) + (1 - y) = x + y := by
                linear_combination BooleanRing.add_self (1 : B) - BooleanRing.add_self x -
                  BooleanRing.add_self y
              rwa [heq] at hm
            simp [hx, hy, hxy, BooleanRing.add_self] }

private theorem maximalCharZModHom_eq_zero_of_mem {B : Type u} [BooleanRing B] (𝔫 : Ideal B)
    [𝔫.IsMaximal] {x : B} (hx : x ∈ 𝔫) : maximalCharZModHom 𝔫 x = 0 := by
  classical
  change (if x ∈ 𝔫 then (0 : ULift.{u} (ZMod 2)) else 1) = 0
  simp [hx]

private theorem maximalCharZModHom_eq_one_of_notMem {B : Type u} [BooleanRing B] (𝔫 : Ideal B)
    [𝔫.IsMaximal] {x : B} (hx : x ∉ 𝔫) : maximalCharZModHom 𝔫 x = 1 := by
  classical
  change (if x ∈ 𝔫 then (0 : ULift.{u} (ZMod 2)) else 1) = 1
  simp [hx]

/-- **Stone's epimorphism surjectivity theorem**: every epimorphism in `BoolRing` has surjective
underlying function. -/
theorem surjective_of_epi {A B : BoolRing.{u}} (f : A ⟶ B) [hf : Epi f] :
    Function.Surjective f.hom := by
  intro b
  by_contra hb_not_mem
  let S : Subring B := f.hom.range
  let K₁ : Ideal S := (Ideal.span ({1 - b} : Set B)).comap S.subtype
  let K₂ : Ideal S := (Ideal.span ({b} : Set B)).comap S.subtype
  have hK_ne_top : K₁ ⊔ K₂ ≠ ⊤ := fun htop ↦ by
    rcases Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop) with ⟨s₁, hs₁, s₂, hs₂, hs12⟩
    have hs₁_mul : (s₁ : B) * (1 - (1 - b)) = 0 := (mem_span_singleton_iff _ _).1 hs₁
    have hs₂_mul : (s₂ : B) * (1 - b) = 0 := (mem_span_singleton_iff _ _).1 hs₂
    have hsum : (s₁ : B) + (s₂ : B) = 1 := congrArg Subtype.val hs12
    have hb_eq : b = (s₂ : B) := by
      linear_combination -b * hsum + hs₁_mul - hs₂_mul
    exact hb_not_mem (hb_eq ▸ s₂.property)
  obtain ⟨𝔪, h𝔪_max, hK_le_𝔪⟩ := Ideal.exists_le_maximal (K₁ ⊔ K₂) hK_ne_top
  obtain ⟨𝔫₁, h𝔫₁_max, hI₁_le⟩ :=
    Ideal.exists_le_maximal _ (sup_map_span_ne_top h𝔪_max (le_sup_left.trans hK_le_𝔪))
  obtain ⟨𝔫₂, h𝔫₂_max, hI₂_le⟩ :=
    Ideal.exists_le_maximal _ (sup_map_span_ne_top h𝔪_max (le_sup_right.trans hK_le_𝔪))
  let q₁ : B ⟶ of (ULift.{u} (ZMod 2)) :=
    ofHom (R := B) (S := ULift.{u} (ZMod 2)) (@maximalCharZModHom B _ 𝔫₁ h𝔫₁_max)
  let q₂ : B ⟶ of (ULift.{u} (ZMod 2)) :=
    ofHom (R := B) (S := ULift.{u} (ZMod 2)) (@maximalCharZModHom B _ 𝔫₂ h𝔫₂_max)
  have h𝔪_le_𝔫₁ : Ideal.map S.subtype 𝔪 ≤ 𝔫₁ := le_sup_left.trans hI₁_le
  have h𝔪_le_𝔫₂ : Ideal.map S.subtype 𝔪 ≤ 𝔫₂ := le_sup_left.trans hI₂_le
  have hq_comp : f ≫ q₁ = f ≫ q₂ := hom_ext (RingHom.ext fun a ↦ by
    let s : S := ⟨f.hom a, a, rfl⟩
    by_cases hs : s ∈ 𝔪
    · exact (@maximalCharZModHom_eq_zero_of_mem B _ 𝔫₁ h𝔫₁_max (s : B)
        (h𝔪_le_𝔫₁ (Ideal.mem_map_of_mem S.subtype hs))).trans
        (@maximalCharZModHom_eq_zero_of_mem B _ 𝔫₂ h𝔫₂_max (s : B)
          (h𝔪_le_𝔫₂ (Ideal.mem_map_of_mem S.subtype hs))).symm
    · have h1s : 1 - s ∈ 𝔪 := (h𝔪_max.isPrime.mem_or_mem (by
        rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
        exact 𝔪.zero_mem)).resolve_left hs
      have hs_not_𝔫₁ : (s : B) ∉ 𝔫₁ := fun hs₁ ↦ h𝔫₁_max.ne_top ((Ideal.eq_top_iff_one 𝔫₁).2
        (by simpa using 𝔫₁.add_mem hs₁ (h𝔪_le_𝔫₁ (Ideal.mem_map_of_mem S.subtype h1s))))
      have hs_not_𝔫₂ : (s : B) ∉ 𝔫₂ := fun hs₂ ↦ h𝔫₂_max.ne_top ((Ideal.eq_top_iff_one 𝔫₂).2
        (by simpa using 𝔫₂.add_mem hs₂ (h𝔪_le_𝔫₂ (Ideal.mem_map_of_mem S.subtype h1s))))
      exact (@maximalCharZModHom_eq_one_of_notMem B _ 𝔫₁ h𝔫₁_max (s : B) hs_not_𝔫₁).trans
        (@maximalCharZModHom_eq_one_of_notMem B _ 𝔫₂ h𝔫₂_max (s : B) hs_not_𝔫₂).symm)
  have hq_eq : q₁ = q₂ := (cancel_epi f).mp hq_comp
  have hb_not_𝔫₁ : b ∉ 𝔫₁ := fun hb₁ ↦ h𝔫₁_max.ne_top ((Ideal.eq_top_iff_one 𝔫₁).2
    (by simpa using 𝔫₁.add_mem hb₁ ((le_sup_right.trans hI₁_le) (Ideal.subset_span rfl))))
  have hb_𝔫₂ : b ∈ 𝔫₂ := (le_sup_right.trans hI₂_le) (Ideal.subset_span rfl)
  have hq₁_b : q₁.hom b = 1 := @maximalCharZModHom_eq_one_of_notMem B _ 𝔫₁ h𝔫₁_max b hb_not_𝔫₁
  have hq₂_b : q₂.hom b = 0 := @maximalCharZModHom_eq_zero_of_mem B _ 𝔫₂ h𝔫₂_max b hb_𝔫₂
  have h10 : (1 : ULift.{u} (ZMod 2)) = 0 := by rw [← hq₁_b, hq_eq, hq₂_b]
  have h10_down : (1 : ZMod 2) = 0 := congrArg ULift.down h10
  revert h10_down
  decide

/-- A morphism `f : A ⟶ B` in `BoolRing` is an epimorphism iff its underlying map is surjective. -/
theorem epi_iff_surjective {A B : BoolRing.{u}} (f : A ⟶ B) :
    Epi f ↔ Function.Surjective f.hom :=
  ⟨fun hf ↦ @surjective_of_epi A B f hf, fun h ↦ ConcreteCategory.epi_of_surjective f h⟩

/-- `f` is epic in `BoolRing` iff `forget₂.map f` is epic in `CommRingCat`. -/
theorem epi_iff_epi_forget₂ {A B : BoolRing.{u}} (f : A ⟶ B) :
    Epi f ↔ Epi ((forget₂ BoolRing.{u} CommRingCat.{u}).map f) :=
  ⟨fun hf ↦ ConcreteCategory.epi_of_surjective _ ((epi_iff_surjective f).mp hf),
    fun hf ↦ (forget₂ BoolRing.{u} CommRingCat.{u}).epi_of_epi_map hf⟩

/-- Equivalence of epimorphism in `BoolRing`, epimorphism in `CommRingCat`, and surjectivity. -/
theorem epi_tfae {A B : BoolRing.{u}} (f : A ⟶ B) :
    [Epi f, Epi ((forget₂ BoolRing.{u} CommRingCat.{u}).map f),
      Function.Surjective f.hom].TFAE := by
  tfae_have 1 ↔ 2 := epi_iff_epi_forget₂ f
  tfae_have 1 ↔ 3 := epi_iff_surjective f
  tfae_finish

/-- The category `BoolRing` is balanced: every monic epimorphism is an isomorphism. -/
instance instBalanced : Balanced BoolRing.{u} where
  isIso_of_mono_of_epi f hmono hepi :=
    (isIso_iff_bijective f).2 ⟨(mono_iff_injective f).mp hmono, (epi_iff_surjective f).mp hepi⟩

/-- Non-vacuity witness: the diagonal embedding `ZMod 2 ⟶ ZMod 2 × ZMod 2` in `BoolRing` is a
nontrivial monomorphism that is not an epimorphism (and hence not an isomorphism). -/
theorem exists_nontrivial_mono_not_epi :
    ∃ (A B : BoolRing.{u}) (f : A ⟶ B),
      Nontrivial A ∧ Nontrivial B ∧ Mono f ∧ ¬ Epi f := by
  let P : Type u := ULift.{u} (ZMod 2) × ULift.{u} (ZMod 2)
  let _ : BooleanRing P :=
    { toRing := Prod.instRing
      isIdempotentElem p :=
        Prod.ext (BooleanRing.isIdempotentElem p.1) (BooleanRing.isIdempotentElem p.2) }
  let diag : ULift.{u} (ZMod 2) →+* P :=
    RingHom.prod (RingHom.id (ULift.{u} (ZMod 2))) (RingHom.id (ULift.{u} (ZMod 2)))
  let f : of (ULift.{u} (ZMod 2)) ⟶ of P := ofHom (R := ULift.{u} (ZMod 2)) (S := P) diag
  refine ⟨of (ULift.{u} (ZMod 2)), of P, f, inferInstance, inferInstance,
    (mono_iff_injective f).2 fun _ _ hxy ↦ congrArg Prod.fst hxy, ?_⟩
  rw [epi_iff_surjective]
  rintro hsurj
  rcases hsurj (0, 1) with ⟨x, hx⟩
  have h01 : (0 : ZMod 2) = 1 :=
    congrArg ULift.down ((congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx))
  revert h01
  decide
end StoneEpi
end BoolRing
namespace CommRingCat
/-- Unlike `BoolRing`, the category `CommRingCat` is not balanced: the canonical inclusion
`ULift ℤ ⟶ ULift ℚ` is both a monomorphism and an epimorphism in `CommRingCat`, yet it is not an
isomorphism. -/
theorem not_balanced : ¬ Balanced CommRingCat.{u} := by
  intro hbal
  let Z : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)
  let Q : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℚ)
  let eZ : ℤ ≃+* ULift.{u} ℤ := ULift.ringEquiv.symm
  let eQ : ℚ ≃+* ULift.{u} ℚ := ULift.ringEquiv.symm
  let ι : Z ⟶ Q :=
    CommRingCat.ofHom ((eQ.toRingHom.comp (Int.castRingHom ℚ)).comp eZ.symm.toRingHom)
  have hmono : Mono ι := ConcreteCategory.mono_of_injective ι
    (eQ.injective.comp (Int.cast_injective.comp eZ.symm.injective))
  have hepi : Epi ι := ⟨fun {R} g h hgh ↦ by
    ext ⟨q⟩
    have hagree_int : ∀ n : ℤ, g.hom (eQ (n : ℚ)) = h.hom (eQ (n : ℚ)) := fun n ↦
      congrArg (fun k : Z ⟶ R ↦ k.hom (eZ n)) hgh
    have hden_ne : (q.den : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr q.den_pos)
    have hunit_den : eQ (q.den : ℚ) * eQ (q.den : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hden_ne, map_one]
    have hg_inv : g.hom (eQ (q.den : ℚ)) * g.hom (eQ (q.den : ℚ)⁻¹) = 1 := by
      rw [← map_mul, hunit_den, map_one]
    have hagree_den : g.hom (eQ (q.den : ℚ)) = h.hom (eQ (q.den : ℚ)) := mod_cast hagree_int q.den
    have hh_inv : g.hom (eQ (q.den : ℚ)) * h.hom (eQ (q.den : ℚ)⁻¹) = 1 := by
      rw [hagree_den, ← map_mul, hunit_den, map_one]
    have hinv_eq : g.hom (eQ (q.den : ℚ)⁻¹) = h.hom (eQ (q.den : ℚ)⁻¹) := by
      linear_combination -g.hom (eQ (q.den : ℚ)⁻¹) * hh_inv + h.hom (eQ (q.den : ℚ)⁻¹) * hg_inv
    have hq_decomp : (⟨q⟩ : ULift.{u} ℚ) = eQ (q.num : ℚ) * eQ (q.den : ℚ)⁻¹ := by
      change eQ q = eQ (q.num : ℚ) * eQ (q.den : ℚ)⁻¹
      rw [← map_mul, ← Rat.mul_den_eq_num q, mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
    rw [hq_decomp, map_mul, map_mul, hagree_int q.num, hinv_eq]⟩
  have hiso : IsIso ι := hbal.isIso_of_mono_of_epi ι
  rcases ((CategoryTheory.isIso_iff_bijective ((forget CommRingCat.{u}).map ι)).mp inferInstance).2
      ⟨(2 : ℚ)⁻¹⟩ with ⟨⟨n⟩, hn⟩
  have hn_eq : (n : ℚ) = (2 : ℚ)⁻¹ := congrArg ULift.down hn
  have h2n : 2 * n = 1 := by
    exact_mod_cast (show (2 : ℚ) * (n : ℚ) = 1 by
      rw [hn_eq]
      norm_num)
  omega
end CommRingCat
namespace BoolRing
/-! ### Booleanization adjunction, reflectivity, small limits, and small colimits -/

/-- The Booleanization functor `(-)Bool : CommRingCat ⥤ BoolRing` sending each commutative ring
`R` to its Boolean quotient `R ⧸ booleanIdeal R`. -/
def booleanize : CommRingCat.{u} ⥤ BoolRing.{u} where
  obj R := of (CommRingCat.Booleanization R)
  map {R S} f := ofHom (R := CommRingCat.Booleanization R) (S := CommRingCat.Booleanization S)
    (CommRingCat.Booleanization.map f.hom)
  map_id R := hom_ext (CommRingCat.Booleanization.map_id (R := R))
  map_comp f g := hom_ext (CommRingCat.Booleanization.map_comp f.hom g.hom)

/-- Object action of `booleanize`. -/
@[grind =] theorem booleanize_obj (R : CommRingCat.{u}) :
    booleanize.obj R = of (CommRingCat.Booleanization R) := rfl

/-- Action of `booleanize.map f` on a quotient class `Booleanization.mk R r`. -/
@[simp, grind =] theorem booleanize_map_mk {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (booleanize.map f).hom (CommRingCat.Booleanization.mk R r) =
      CommRingCat.Booleanization.mk S (f r) := rfl

/-- `booleanize` is left adjoint to the forgetful functor `forget₂ BoolRing CommRingCat`. -/
def booleanizeAdj : booleanize.{u} ⊣ forget₂ BoolRing.{u} CommRingCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv R B :=
        { toFun g := CommRingCat.ofHom (g.hom.comp (CommRingCat.Booleanization.mk R))
          invFun h := ofHom (R := CommRingCat.Booleanization R) (S := B)
            (CommRingCat.Booleanization.lift (B := B) h.hom)
          left_inv _ := hom_ext (CommRingCat.Booleanization.ringHom_ext (RingHom.ext fun _ ↦ rfl))
          right_inv _ := CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl) }
      homEquiv_naturality_left_symm _ _ :=
        hom_ext (CommRingCat.Booleanization.ringHom_ext (RingHom.ext fun _ ↦ rfl))
      homEquiv_naturality_right _ _ := CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl) }

/-- Forward hom-set bijection of `booleanizeAdj` evaluated on `r : R`. -/
@[simp, grind =] theorem booleanizeAdj_homEquiv_apply {R : CommRingCat.{u}} {B : BoolRing.{u}}
    (g : booleanize.obj R ⟶ B) (r : R) :
    booleanizeAdj.homEquiv R B g r = g (CommRingCat.Booleanization.mk R r) := rfl

/-- Inverse hom-set bijection of `booleanizeAdj` evaluated on `Booleanization.mk R r`. -/
@[simp, grind =] theorem booleanizeAdj_homEquiv_symm_apply {R : CommRingCat.{u}}
    {B : BoolRing.{u}} (h : R ⟶ (forget₂ BoolRing.{u} CommRingCat.{u}).obj B) (r : R) :
    ((booleanizeAdj.homEquiv R B).symm h).hom (CommRingCat.Booleanization.mk R r) = h r := by
  change CommRingCat.Booleanization.lift (B := B) h.hom (CommRingCat.Booleanization.mk R r) = h r
  rfl

/-- Unit component of `booleanizeAdj` at `R`, sending `r` to `Booleanization.mk R r`. -/
@[simp, grind =] theorem booleanizeAdj_unit_app (R : CommRingCat.{u}) (r : R) :
    dsimp% booleanizeAdj.unit.app R r = CommRingCat.Booleanization.mk R r := by
  rw [← booleanizeAdj.homEquiv_id]
  rfl

/-- Counit component of `booleanizeAdj` at `B`, evaluated on `Booleanization.mk B b`. -/
@[simp, grind =] theorem booleanizeAdj_counit_app_mk (B : BoolRing.{u}) (b : B) :
    dsimp% (booleanizeAdj.counit.app B).hom (CommRingCat.Booleanization.mk B b) = b := by
  rw [← booleanizeAdj.homEquiv_symm_id]
  exact booleanizeAdj_homEquiv_symm_apply (𝟙 ((forget₂ BoolRing.{u} CommRingCat.{u}).obj B)) b

/-- `BoolRing` is a reflective full subcategory of `CommRingCat`. -/
instance instReflectiveForget₂CommRing : Reflective (forget₂ BoolRing.{u} CommRingCat.{u}) where
  L := booleanize.{u}
  adj := booleanizeAdj.{u}

/-- The reflective inclusion `forget₂ BoolRing CommRingCat` creates all limits. -/
noncomputable instance instCreatesLimitsOfSizeForget₂CommRing :
    CreatesLimitsOfSize.{w, v} (forget₂ BoolRing.{u} CommRingCat.{u}) :=
  monadicCreatesLimits _

/-- `BoolRing` has limits of any size compatible with universe bounds. -/
noncomputable instance instHasLimitsOfSize [UnivLE.{v, u}] : HasLimitsOfSize.{w, v} BoolRing.{u} :=
  hasLimits_of_reflective (forget₂ BoolRing.{u} CommRingCat.{u})

/-- `BoolRing` has all small limits. -/
noncomputable instance instHasLimits : HasLimits BoolRing.{u} := instHasLimitsOfSize.{u, u, u}

/-- `forget₂ BoolRing CommRingCat` preserves all limits. -/
noncomputable instance instPreservesLimitsOfSizeForget₂CommRing :
    PreservesLimitsOfSize.{w, v} (forget₂ BoolRing.{u} CommRingCat.{u}) :=
  booleanizeAdj.rightAdjoint_preservesLimits

/-- `forget₂ BoolRing CommRingCat` preserves small limits. -/
noncomputable instance instPreservesLimitsForget₂CommRing :
    PreservesLimits (forget₂ BoolRing.{u} CommRingCat.{u}) :=
  instPreservesLimitsOfSizeForget₂CommRing.{u, u, u}

/-- `forget₂ BoolRing CommRingCat` reflects limits of any size compatible with `u`. -/
noncomputable instance instReflectsLimitsOfSizeForget₂CommRing [UnivLE.{v, u}] :
    ReflectsLimitsOfSize.{w, v} (forget₂ BoolRing.{u} CommRingCat.{u}) :=
  reflectsLimits_of_reflectsIsomorphisms

/-- `forget₂ BoolRing CommRingCat` reflects small limits. -/
noncomputable instance instReflectsLimitsForget₂CommRing :
    ReflectsLimits (forget₂ BoolRing.{u} CommRingCat.{u}) :=
  instReflectsLimitsOfSizeForget₂CommRing.{u, u, u}

/-- `forget BoolRing : BoolRing ⥤ Type u` preserves limits of any size compatible with `u`. -/
noncomputable instance instPreservesLimitsOfSizeForget [UnivLE.{v, u}] :
    PreservesLimitsOfSize.{w, v} (forget BoolRing.{u}) :=
  Limits.comp_preservesLimits.{w, v} (forget₂ BoolRing.{u} CommRingCat.{u}) (forget CommRingCat.{u})

/-- `forget BoolRing : BoolRing ⥤ Type u` preserves small limits. -/
noncomputable instance instPreservesLimitsForget : PreservesLimits (forget BoolRing.{u}) :=
  instPreservesLimitsOfSizeForget.{u, u, u}

/-- `forget BoolRing : BoolRing ⥤ Type u` reflects limits of any size compatible with `u`. -/
noncomputable instance instReflectsLimitsOfSizeForget [UnivLE.{v, u}] :
    ReflectsLimitsOfSize.{w, v} (forget BoolRing.{u}) := reflectsLimits_of_reflectsIsomorphisms

/-- `forget BoolRing : BoolRing ⥤ Type u` reflects small limits. -/
noncomputable instance instReflectsLimitsForget : ReflectsLimits (forget BoolRing.{u}) :=
  instReflectsLimitsOfSizeForget.{u, u, u}

/-- `BoolRing` has all small colimits, constructed via reflectivity in `CommRingCat`. -/
noncomputable instance instHasColimits : HasColimits BoolRing.{u} :=
  hasColimits_of_reflective (forget₂ BoolRing.{u} CommRingCat.{u})

/-! ### Terminal and initial objects, and non-existence of a right adjoint to `forget₂` -/

/-- The one-element zero ring `PUnit` is terminal in `BoolRing`. -/
def isTerminalPUnit : IsTerminal (of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun B ↦ ofHom (R := B) (S := PUnit.{u + 1})
    { toFun _ := PUnit.unit, map_one' := rfl, map_mul' _ _ := rfl,
      map_zero' := rfl, map_add' _ _ := rfl })
    (fun _ _ ↦ hom_ext (RingHom.ext fun _ ↦ Subsingleton.elim _ _))

/-- Pointwise evaluation of the unique morphism `isTerminalPUnit.from B`. -/
theorem isTerminalPUnit_def (B : BoolRing.{u}) (b : B) :
    isTerminalPUnit.from B b = PUnit.unit := rfl

/-- The two-element Boolean ring `ULift (ZMod 2)` is initial in `BoolRing`. -/
def isInitialZModTwo : IsInitial (of (ULift.{u} (ZMod 2))) :=
  IsInitial.ofUniqueHom
    (fun B ↦
      let _ : Algebra (ZMod 2) B := BooleanRing.toZModTwoAlgebra B
      ofHom (R := ULift.{u} (ZMod 2)) (S := B)
        ((algebraMap (ZMod 2) B).comp ULift.ringEquiv.toRingHom))
    (fun B m ↦ hom_ext (RingHom.ext fun ⟨y⟩ ↦ by
      let _ : Algebra (ZMod 2) B := BooleanRing.toZModTwoAlgebra B
      let g : ULift.{u} (ZMod 2) →+* B := (algebraMap (ZMod 2) B).comp ULift.ringEquiv.toRingHom
      change m.hom ⟨y⟩ = g ⟨y⟩
      match y with
      | 0 => exact (map_zero m.hom).trans (map_zero g).symm
      | 1 => exact (map_one m.hom).trans (map_one g).symm))

/-- Values of the unique morphism `isInitialZModTwo.to B` on `0` and `1`. -/
theorem isInitialZModTwo_def (B : BoolRing.{u}) :
    (isInitialZModTwo.to B).hom 0 = 0 ∧ (isInitialZModTwo.to B).hom 1 = 1 :=
  ⟨map_zero (isInitialZModTwo.to B).hom, map_one (isInitialZModTwo.to B).hom⟩

/-- The forgetful functor `forget₂ BoolRing CommRingCat` does not admit a right adjoint (it is not
a left adjoint), because `ULift (ZMod 2)` is initial in `BoolRing` while there is no unital ring
homomorphism `ULift (ZMod 2) →+* ULift ℤ`. -/
theorem not_isLeftAdjoint_forget₂ :
    ¬ (forget₂ BoolRing.{u} CommRingCat.{u}).IsLeftAdjoint := by
  intro hleft
  let φ : (forget₂ BoolRing.{u} CommRingCat.{u}).obj (of (ULift.{u} (ZMod 2))) ⟶
      CommRingCat.of (ULift.{u} ℤ) :=
    (isInitialZModTwo.isInitialObj (forget₂ BoolRing.{u} CommRingCat.{u})).to
      (CommRingCat.of (ULift.{u} ℤ))
  have h11 : (1 + 1 : ULift.{u} (ZMod 2)) = 0 := BooleanRing.add_self (1 : ULift.{u} (ZMod 2))
  have hzero : φ.hom (1 + 1 : ULift.{u} (ZMod 2)) = 0 := by rw [h11, map_zero]
  have htwo : φ.hom (1 + 1 : ULift.{u} (ZMod 2)) = ⟨2⟩ := by
    rw [map_add, map_one]
    rfl
  have h02 : (0 : ℤ) = 2 := congrArg ULift.down (hzero.symm.trans htwo)
  omega

/-! ### Natural isomorphism `Idem ∘ J ≅ id` and adjunction `J_{𝔽₂} ⊣ Idem_{𝔽₂}` -/

/-- For any Boolean ring `B`, the Boolean ring `CommRingCat.IdemCarrier B` of idempotents is
canonically isomorphic to `B` via `e ↦ e`. -/
def idemCarrierEquiv (B : Type u) [BooleanRing B] : CommRingCat.IdemCarrier B ≃+* B where
  toFun e := (e : B)
  invFun b := ⟨b, BooleanRing.isIdempotentElem b⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' e f := by
    rw [CommRingCat.IdemCarrier.coe_add, ← one_add_one_eq_two, BooleanRing.add_self,
      zero_mul, zero_mul, sub_zero]

/-- Underlying function of `idemCarrierEquiv B`. -/
theorem idemCarrierEquiv_def (B : Type u) [BooleanRing B] :
    (idemCarrierEquiv B : CommRingCat.IdemCarrier B → B) = Subtype.val := rfl

/-- Evaluating `idemCarrierEquiv B` on an idempotent returns its underlying element. -/
@[simp, grind =] theorem idemCarrierEquiv_apply {B : Type u} [BooleanRing B]
    (e : CommRingCat.IdemCarrier B) : idemCarrierEquiv B e = (e : B) := rfl

/-- Coercion of `(idemCarrierEquiv B).symm b` to `B`. -/
@[simp, grind =] theorem coe_idemCarrierEquiv_symm_apply {B : Type u} [BooleanRing B] (b : B) :
    ((idemCarrierEquiv B).symm b : B) = b := rfl

/-- The composite `forget₂ BoolRing CommRingCat ⋙ CommRingCat.idemFunctor` is naturally isomorphic
to the identity functor `𝟭 BoolRing`. -/
def forget₂CompIdemIso :
    forget₂ BoolRing.{u} CommRingCat.{u} ⋙ CommRingCat.idemFunctor.{u} ≅ 𝟭 BoolRing.{u} :=
  NatIso.ofComponents (fun B ↦ Iso.mk (idemCarrierEquiv B))
    (fun _ ↦ hom_ext (RingHom.ext fun _ ↦ rfl))

/-- Component of `forget₂CompIdemIso` at a Boolean ring `B`. -/
theorem forget₂CompIdemIso_def (B : BoolRing.{u}) :
    forget₂CompIdemIso.app B = Iso.mk (idemCarrierEquiv B) := rfl

/-- Forward component of `forget₂CompIdemIso` evaluated on `e : CommRingCat.IdemCarrier B`. -/
@[simp, grind =] theorem forget₂CompIdemIso_hom_app (B : BoolRing.{u})
    (e : CommRingCat.IdemCarrier B) :
    dsimp% (forget₂CompIdemIso.hom.app B).hom e = (e : B) := rfl

/-- Inverse component of `forget₂CompIdemIso` coerced to `B`. -/
@[simp, grind =] theorem coe_forget₂CompIdemIso_inv_app (B : BoolRing.{u}) (b : B) :
    dsimp% Subtype.val ((forget₂CompIdemIso.inv.app B).hom b) = b := rfl

/-- Naturality of `forget₂CompIdemIso` on morphisms in `BoolRing`. -/
theorem forget₂CompIdemIso_naturality {A B : BoolRing.{u}} (f : A ⟶ B) :
    (forget₂ BoolRing.{u} CommRingCat.{u} ⋙ CommRingCat.idemFunctor.{u}).map f ≫
      forget₂CompIdemIso.hom.app B = forget₂CompIdemIso.hom.app A ≫ f :=
  forget₂CompIdemIso.hom.naturality f

/-- Full and faithful inclusion functor `J_{𝔽₂} : BoolRing ⥤ CommAlgCat (ZMod 2)` equipping every
Boolean ring with its unique `𝔽₂`-algebra structure. -/
def toCommAlgF2 : BoolRing.{u} ⥤ CommAlgCat.{u} (ZMod 2) where
  obj B :=
    let _ : Algebra (ZMod 2) B := BooleanRing.toZModTwoAlgebra B
    CommAlgCat.of (ZMod 2) B
  map {B C} f :=
    let _ : Algebra (ZMod 2) B := BooleanRing.toZModTwoAlgebra B
    let _ : Algebra (ZMod 2) C := BooleanRing.toZModTwoAlgebra C
    CommAlgCat.ofHom (R := ZMod 2) (X := B) (Y := C)
      { f.hom with commutes' := BooleanRing.zmodTwo_commutes f.hom }
  map_id B :=
    let algB : Algebra (ZMod 2) B := BooleanRing.toZModTwoAlgebra B
    @CommAlgCat.hom_ext (ZMod 2) _ (@CommAlgCat.of (ZMod 2) _ B _ algB)
      (@CommAlgCat.of (ZMod 2) _ B _ algB) _ _ (AlgHom.ext fun _ ↦ rfl)
  map_comp {B _ D} _ _ :=
    let algB : Algebra (ZMod 2) B := BooleanRing.toZModTwoAlgebra B
    let algD : Algebra (ZMod 2) D := BooleanRing.toZModTwoAlgebra D
    @CommAlgCat.hom_ext (ZMod 2) _ (@CommAlgCat.of (ZMod 2) _ B _ algB)
      (@CommAlgCat.of (ZMod 2) _ D _ algD) _ _ (AlgHom.ext fun _ ↦ rfl)

/-- Underlying carrier type of `toCommAlgF2.obj B`. -/
@[grind =] theorem coe_toCommAlgF2_obj (B : BoolRing.{u}) :
    (toCommAlgF2.obj B : Type u) = B := rfl

/-- Pointwise action of `toCommAlgF2.map f`. -/
@[simp, grind =] theorem toCommAlgF2_map_apply {B C : BoolRing.{u}} (f : B ⟶ C) (b : B) :
    (toCommAlgF2.map f).hom b = f b := rfl

/-- The inclusion `toCommAlgF2 : BoolRing ⥤ CommAlgCat (ZMod 2)` is fully faithful. -/
def fullyFaithfulToCommAlgF2 : toCommAlgF2.{u}.FullyFaithful where
  preimage {B C} f := ofHom (R := B) (S := C) f.hom.toRingHom
  map_preimage _ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
  preimage_map _ := hom_ext (RingHom.ext fun _ ↦ rfl)

/-- Underlying ring homomorphism of `fullyFaithfulToCommAlgF2.preimage f`. -/
theorem fullyFaithfulToCommAlgF2_def {B C : BoolRing.{u}}
    (f : toCommAlgF2.obj B ⟶ toCommAlgF2.obj C) :
    (fullyFaithfulToCommAlgF2.preimage f).hom = f.hom.toRingHom := rfl

/-- `toCommAlgF2` is full. -/
instance instFullToCommAlgF2 : toCommAlgF2.{u}.Full := fullyFaithfulToCommAlgF2.full

/-- `toCommAlgF2` is faithful. -/
instance instFaithfulToCommAlgF2 : toCommAlgF2.{u}.Faithful := fullyFaithfulToCommAlgF2.faithful

/-- Over commutative `𝔽₂`-algebras, the idempotent subalgebra functor
`CommAlgCat.idemF2Functor : CommAlgCat (ZMod 2) ⥤ BoolRing` is right adjoint to the inclusion
`toCommAlgF2 : BoolRing ⥤ CommAlgCat (ZMod 2)`. -/
def toCommAlgF2Adj : toCommAlgF2.{u} ⊣ CommAlgCat.idemF2Functor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv B A :=
        { toFun f := ofHom (R := B) (S := CommAlgCat.idemSubalgebraF2 A)
            { toFun b := ⟨f.hom b, (BooleanRing.isIdempotentElem b).map f.hom.toRingHom⟩,
              map_one' := Subtype.ext (map_one f.hom), map_zero' := Subtype.ext (map_zero f.hom),
              map_mul' x y := Subtype.ext (map_mul f.hom x y),
              map_add' x y := Subtype.ext (map_add f.hom x y) }
          invFun g :=
            let φ : toCommAlgF2.obj B →+* A :=
              (CommAlgCat.idemSubalgebraF2 A).val.toRingHom.comp g.hom
            CommAlgCat.ofHom (X := toCommAlgF2.obj B) (Y := A)
              { φ with commutes' := BooleanRing.zmodTwo_commutes φ }
          left_inv _ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
          right_inv _ := hom_ext (RingHom.ext fun _ ↦ Subtype.ext rfl) }
      homEquiv_naturality_left_symm _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
      homEquiv_naturality_right _ _ := hom_ext (RingHom.ext fun _ ↦ Subtype.ext rfl) }

/-- Forward hom-set bijection of `toCommAlgF2Adj` coerced to `A`. -/
@[simp, grind =] theorem coe_toCommAlgF2Adj_homEquiv_apply {B : BoolRing.{u}}
    {A : CommAlgCat.{u} (ZMod 2)} (f : toCommAlgF2.obj B ⟶ A) (b : B) :
    Subtype.val ((toCommAlgF2Adj.homEquiv B A f).hom b) = f.hom b := rfl

/-- Inverse hom-set bijection of `toCommAlgF2Adj` evaluated at `b : B`. -/
@[simp, grind =] theorem toCommAlgF2Adj_homEquiv_symm_apply {B : BoolRing.{u}}
    {A : CommAlgCat.{u} (ZMod 2)} (g : B ⟶ CommAlgCat.idemF2Functor.obj A) (b : B) :
    ((toCommAlgF2Adj.homEquiv B A).symm g).hom b = Subtype.val (g.hom b) := rfl

/-- Unit component of `toCommAlgF2Adj` coerced to `B`. -/
@[simp, grind =] theorem coe_toCommAlgF2Adj_unit_app (B : BoolRing.{u}) (b : B) :
    dsimp% Subtype.val ((toCommAlgF2Adj.unit.app B).hom b) = b := by
  rw [← toCommAlgF2Adj.homEquiv_id]
  rfl

/-- Counit component of `toCommAlgF2Adj` evaluated on an idempotent `e`. -/
@[simp, grind =] theorem toCommAlgF2Adj_counit_app (A : CommAlgCat.{u} (ZMod 2))
    (e : CommAlgCat.idemSubalgebraF2 A) :
    dsimp% (toCommAlgF2Adj.counit.app A).hom e = (e : A) := by
  rw [← toCommAlgF2Adj.homEquiv_symm_id]
  rfl
end BoolRing
