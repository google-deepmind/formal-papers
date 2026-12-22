module

public import PaperLib.Algebra.Nearring.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.RingTheory.Congruence.Defs

/-!
# Nearring Homomorphisms, Subnearrings, Unital Nearrings, and Congruence Quotients

Structure-preserving morphisms, equivalences, bundled subnearrings, unital right nearrings, and
congruence quotients for (right) nearrings:

1. The Laxton–Lockheart associativity criterion on additive groups equipped with a
   right-distributive multiplication (`RightDistribClass.zero_mul`, `RightDistribClass.neg_mul`,
   `Nearring.leftAssocAddSubgroup`, `Nearring.ofMulAssocOnAddGenerators`), reducing global
   associativity to left-associativity on an additive generating set without assuming `Semigroup`.
2. Bundled nearring homomorphisms `M →ₙᵣ N` (`NearringHom`, `NearringHomClass`), including the
   additive-cancellation constructor `NearringHom.mk'`, identity and composition laws, the zero
   nearring homomorphism `0 : M →ₙᵣ N` (`NearringHom.instZero`), and nearring equivalences
   `M ≃ₙᵣ N` (`NearringEquiv`, `NearringEquiv.ofBijective`).
3. Bundled subnearrings `Subnearring N`, induced nearring structure (`Subnearring.instNearring`),
   inclusion homomorphism (`Subnearring.subtype`), homomorphic image subnearring
   (`NearringHom.range`, `NearringHom.rangeRestrict`), and injective range equivalence
   (`NearringEquiv.ofInjective`).
4. Unital right nearrings (`UnitalNearring`), canonical instances on associative rings and direct
   products (`Ring.toUnitalNearring`, `Prod.instUnitalNearring`, `Pi.instUnitalNearring`), unital
   nearring homomorphisms `M →ₙᵣ₁ N` (`UnitalNearringHom`, `UnitalNearringHomClass`) and
   equivalences `M ≃ₙᵣ₁ N` (`UnitalNearringEquiv`), and initiality of `ℤ` via `k ↦ k • (1 : N)`
   (`UnitalNearring.intCastHom`, `UnitalNearring.eq_intCastHom`).
5. Congruence quotients on right-distributive carriers, nearrings, and unital nearrings via
   `RingCon` (`RingCon.instRightDistribClass`, `RingCon.instNearring`, `RingCon.instUnitalNearring`,
   `RingCon.nearringQuotientMk`, `RingCon.nearringLift`, `RingCon.unitalNearringQuotientMk`,
   `RingCon.unitalNearringLift`), together with kernel congruences and the first isomorphism
   equivalence (`NearringHom.ker`, `NearringHom.quotientKerEquivRange`).
6. Concrete benchmarks: the non-unital subnearring `Nearring.evenIntSubnearring` (`2ℤ ⊆ ℤ`) having
   no left multiplicative identity (`Nearring.not_exists_mul_one_evenIntSubnearring`), and the
   nontrivial non-identity doubling homomorphism `Nearring.leftConstDoubleHom` on
   `Nearring.LeftConst ℤ` witnessing `f 0 = 0` alongside `f ⟨1⟩ * 0 ≠ 0`.

## Main declarations
- `RightDistribClass.zero_mul`, `RightDistribClass.neg_mul`, `Nearring.leftAssocAddSubgroup`,
  `Nearring.ofMulAssocOnAddGenerators`: Laxton–Lockheart associativity criterion on additive
  generators of a right-distributive additive group.
- `NearringHomClass`, `NearringHom` (`→ₙᵣ`), `NearringHom.mk'`, `NearringHom.id`,
  `NearringHom.comp`, `NearringHom.instZero`: bundled nearring homomorphisms and zero morphism.
- `NearringEquiv` (`≃ₙᵣ`), `NearringEquiv.refl`, `NearringEquiv.symm`, `NearringEquiv.trans`,
  `NearringEquiv.toNearringHom`, `NearringEquiv.ofBijective`: bundled nearring equivalences.
- `Subnearring`, `Subnearring.instNearring`, `Subnearring.subtype`, `NearringHom.range`,
  `NearringHom.rangeRestrict`, `NearringEquiv.ofInjective`: bundled subnearrings and range
  factorization.
- `UnitalNearring`, `Ring.toUnitalNearring`, `Prod.instUnitalNearring`, `Pi.instUnitalNearring`,
  `UnitalNearringHomClass`, `UnitalNearringHom` (`→ₙᵣ₁`), `UnitalNearring.intCastHom`,
  `UnitalNearring.eq_intCastHom`, `UnitalNearringEquiv` (`≃ₙᵣ₁`): unital right nearrings,
  morphisms, equivalences, and initiality of `ℤ`.
- `RingCon.instRightDistribClass`, `RingCon.instNearring`, `RingCon.instUnitalNearring`,
  `RingCon.nearringQuotientMk`, `RingCon.nearringLift`, `RingCon.unitalNearringQuotientMk`,
  `RingCon.unitalNearringLift`, `NearringHom.ker`, `NearringHom.quotientKerEquivRange`: congruence
  quotients and universal lifting for nearrings and unital nearrings.
- `Nearring.evenIntSubnearring`, `Nearring.not_exists_mul_one_evenIntSubnearring`,
  `Nearring.leftConstDoubleHom`, `Nearring.leftConstDoubleHom_one_mul_zero_ne_zero`: concrete
  non-unital and non-zero-symmetric benchmarks.

## References

* Stefan Veldsman, *Free nearrings*, arXiv:2608.08992 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Nearring

/-! ### 1. Right-distributive group associativity criterion (Laxton–Lockheart) -/

section AssocCriterion

namespace RightDistribClass

variable {G : Type*} [AddGroup G] [Mul G] [RightDistribClass G]

/-- In any additive group `G` equipped with a right-distributive multiplication (without assuming
multiplicative associativity), left multiplication by `0` annihilates every element: `0 * a = 0`. -/
theorem zero_mul (a : G) : (0 : G) * a = 0 :=
  add_left_cancel (a := (0 : G) * a) <| by rw [← right_distrib, add_zero, add_zero]

/-- In any additive group `G` equipped with a right-distributive multiplication (without assuming
multiplicative associativity), negation extracts from the left factor: `(-a) * b = -(a * b)`. -/
theorem neg_mul (a b : G) : (-a) * b = -(a * b) :=
  eq_neg_of_add_eq_zero_left <| by rw [← right_distrib, neg_add_cancel, RightDistribClass.zero_mul]

end RightDistribClass

namespace Nearring

/-- In an additive group `G` equipped with a right-distributive multiplication, the left-associating
locus `{a : G | ∀ b c : G, a * (b * c) = (a * b) * c}` forms an additive subgroup of `G`. -/
def leftAssocAddSubgroup (G : Type*) [AddGroup G] [Mul G] [RightDistribClass G] :
    AddSubgroup G where
  carrier := {a : G | ∀ b c : G, a * (b * c) = (a * b) * c}
  zero_mem' b c := by
    rw [RightDistribClass.zero_mul, RightDistribClass.zero_mul, RightDistribClass.zero_mul]
  add_mem' h₁ h₂ b c := by rw [right_distrib, h₁, h₂, ← right_distrib, ← right_distrib]
  neg_mem' ha b c := by
    rw [RightDistribClass.neg_mul, ha, ← RightDistribClass.neg_mul, ← RightDistribClass.neg_mul]

/-- Explicit carrier definition of `Nearring.leftAssocAddSubgroup`. -/
theorem leftAssocAddSubgroup_def (G : Type*) [AddGroup G] [Mul G] [RightDistribClass G] :
    (leftAssocAddSubgroup G : Set G) = {a : G | ∀ b c : G, a * (b * c) = (a * b) * c} := rfl

/-- Membership in `Nearring.leftAssocAddSubgroup G` holds iff `a * (b * c) = (a * b) * c` for all
`b, c : G`. -/
@[simp, grind =]
theorem mem_leftAssocAddSubgroup_iff {G : Type*} [AddGroup G] [Mul G] [RightDistribClass G]
    {a : G} : a ∈ leftAssocAddSubgroup G ↔ ∀ b c : G, a * (b * c) = (a * b) * c := Iff.rfl

/-- Coercing `Nearring.leftAssocAddSubgroup G` to `Set G` gives
`{a : G | ∀ b c : G, a * (b * c) = (a * b) * c}`. -/
@[simp, grind =]
theorem coe_leftAssocAddSubgroup (G : Type*) [AddGroup G] [Mul G] [RightDistribClass G] :
    (leftAssocAddSubgroup G : Set G) = {a : G | ∀ b c : G, a * (b * c) = (a * b) * c} := rfl

/-- Laxton–Lockheart associativity criterion: if `G` is an additive group with a right-distributive
multiplication and `S ⊆ G` generates `G` additively (`AddSubgroup.closure S = ⊤`), then verifying
`a * (b * c) = (a * b) * c` for all `a ∈ S` and `b, c : G` promotes `G` to a `Nearring` with the
same `AddGroup G` and `Mul G` structures definitionally. -/
@[instance_reducible]
def ofMulAssocOnAddGenerators {G : Type*} [AddGroup G] [Mul G] [RightDistribClass G] {S : Set G}
    (hgen : AddSubgroup.closure S = ⊤)
    (hassoc : ∀ a ∈ S, ∀ b c : G, a * (b * c) = (a * b) * c) : Nearring G where
  mul_assoc a b c := by
    have hle : (⊤ : AddSubgroup G) ≤ leftAssocAddSubgroup G :=
      hgen ▸ (AddSubgroup.closure_le _).mpr hassoc
    exact (hle (AddSubgroup.mem_top a) b c).symm
  right_distrib := RightDistribClass.right_distrib

/-- `Nearring.ofMulAssocOnAddGenerators` preserves the given `AddGroup G` and `Mul G` structures
definitionally. -/
theorem ofMulAssocOnAddGenerators_def {G : Type*} [AddGroup G] [Mul G] [RightDistribClass G]
    {S : Set G} (hgen : AddSubgroup.closure S = ⊤)
    (hassoc : ∀ a ∈ S, ∀ b c : G, a * (b * c) = (a * b) * c) :
    (ofMulAssocOnAddGenerators hgen hassoc).toAddGroup = ‹AddGroup G› ∧
      (ofMulAssocOnAddGenerators hgen hassoc).toMul = ‹Mul G› := ⟨rfl, rfl⟩

end Nearring

end AssocCriterion

/-! ### 2. Bundled nearring homomorphisms and equivalences -/

section NearringHomAndEquiv

/-- Bundled homomorphisms `M →ₙᵣ N` between right nearrings `M` and `N`, preserving multiplication,
zero, and addition. -/
structure NearringHom (M N : Type*) [Nearring M] [Nearring N] extends M →ₙ* N, M →+ N

/-- `M →ₙᵣ N` denotes the type of bundled nearring homomorphisms from `M` to `N`. -/
scoped[Nearring] infixr:25 " →ₙᵣ " => NearringHom

/-- Reinterpret a nearring homomorphism `f : M →ₙᵣ N` as a multiplicative homomorphism `M →ₙ* N`. -/
add_decl_doc NearringHom.toMulHom

/-- Reinterpret a nearring homomorphism `f : M →ₙᵣ N` as an additive monoid homomorphism
`M →+ N`. -/
add_decl_doc NearringHom.toAddMonoidHom

/-- `NearringHomClass F M N` states that `F` is a type of bundled right-nearring homomorphisms from
`M` to `N`, preserving multiplication, zero, and addition. -/
class NearringHomClass (F : Type*) (M N : outParam Type*) [Nearring M] [Nearring N]
    [FunLike F M N] : Prop extends MulHomClass F M N, AddMonoidHomClass F M N

namespace NearringHomClass

variable {F M N : Type*} [Nearring M] [Nearring N] [FunLike F M N] [NearringHomClass F M N]

/-- Turn an element of a type `F` satisfying `NearringHomClass F M N` into an actual
`NearringHom`. -/
@[coe]
def toNearringHom (f : F) : M →ₙᵣ N := { (f : M →ₙ* N), (f : M →+ N) with }

/-- Coercion from any `NearringHomClass F M N` into `M →ₙᵣ N`. -/
instance instCoeTC : CoeTC F (M →ₙᵣ N) := ⟨toNearringHom⟩

end NearringHomClass

namespace NearringHom

variable {L M N P : Type*} [Nearring L] [Nearring M] [Nearring N] [Nearring P]

/-- Underlying function coercion for bundled nearring homomorphisms. -/
instance instFunLike : FunLike (M →ₙᵣ N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Bundled nearring homomorphisms satisfy `NearringHomClass`. -/
instance instNearringHomClass : NearringHomClass (M →ₙᵣ N) M N where
  map_mul f := f.map_mul'
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- Two nearring homomorphisms are equal if they agree pointwise on all elements. -/
@[ext]
theorem ext {f g : M →ₙᵣ N} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Pointwise congruence for equal nearring homomorphisms. -/
protected theorem congr_fun {f g : M →ₙᵣ N} (h : f = g) (x : M) : f x = g x :=
  DFunLike.congr_fun h x

/-- Construct a `NearringHom` from a map `f : M → N` preserving addition and multiplication;
preservation of `0` follows automatically from additive cancellation in `N`. -/
def mk' (f : M → N) (map_add : ∀ x y, f (x + y) = f x + f y)
    (map_mul : ∀ x y, f (x * y) = f x * f y) : M →ₙᵣ N where
  toFun := f
  map_mul' := map_mul
  map_zero' := add_left_cancel (a := f 0) <| by rw [← map_add, zero_add, add_zero]
  map_add' := map_add

/-- Explicit definition of `NearringHom.mk'`. -/
theorem mk'_def (f : M → N) (map_add : ∀ x y, f (x + y) = f x + f y)
    (map_mul : ∀ x y, f (x * y) = f x * f y) : (mk' f map_add map_mul : M → N) = f := rfl

/-- Evaluating `NearringHom.mk' f map_add map_mul` at `x` yields `f x`. -/
@[simp, grind =]
theorem mk'_apply (f : M → N) (map_add : ∀ x y, f (x + y) = f x + f y)
    (map_mul : ∀ x y, f (x * y) = f x * f y) (x : M) : mk' f map_add map_mul x = f x := rfl

variable (M) in
/-- The identity nearring homomorphism on a right nearring `M`. -/
protected def id : M →ₙᵣ M where
  toFun x := x
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (M) in
/-- Explicit definition of `NearringHom.id`. -/
theorem id_def : (NearringHom.id M : M → M) = _root_.id := rfl

/-- Evaluating `NearringHom.id M` at `x` returns `x`. -/
@[simp, grind =]
theorem id_apply (x : M) : NearringHom.id M x = x := rfl

/-- Composition of nearring homomorphisms `g : M →ₙᵣ N` and `f : L →ₙᵣ M`. -/
def comp (g : M →ₙᵣ N) (f : L →ₙᵣ M) : L →ₙᵣ N :=
  { g.toMulHom.comp f.toMulHom, g.toAddMonoidHom.comp f.toAddMonoidHom with }

/-- Explicit definition of `NearringHom.comp` on underlying functions. -/
theorem comp_def (g : M →ₙᵣ N) (f : L →ₙᵣ M) : (g.comp f : L → N) = g ∘ f := rfl

/-- Evaluating `g.comp f` at `x` returns `g (f x)`. -/
@[simp, grind =]
theorem comp_apply (g : M →ₙᵣ N) (f : L →ₙᵣ M) (x : L) : g.comp f x = g (f x) := rfl

/-- Right identity law for composition of nearring homomorphisms. -/
@[simp, grind =]
theorem comp_id (f : M →ₙᵣ N) : f.comp (NearringHom.id M) = f := ext fun _ ↦ rfl

/-- Left identity law for composition of nearring homomorphisms. -/
@[simp, grind =]
theorem id_comp (f : M →ₙᵣ N) : (NearringHom.id N).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition for nearring homomorphisms. -/
@[simp, grind =]
theorem comp_assoc (h : N →ₙᵣ P) (g : M →ₙᵣ N) (f : L →ₙᵣ M) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- The constant zero map `x ↦ 0` is a nearring homomorphism `M →ₙᵣ N` because `0 * 0 = 0` holds in
every right nearring by `Nearring.zero_mul`. -/
instance instZero : Zero (M →ₙᵣ N) where
  zero :=
    { toFun := fun _ ↦ 0
      map_mul' := fun _ _ ↦ (Nearring.zero_mul (0 : N)).symm
      map_zero' := rfl
      map_add' := fun _ _ ↦ (add_zero (0 : N)).symm }

/-- `M →ₙᵣ N` is inhabited by the zero nearring homomorphism. -/
instance instInhabited : Inhabited (M →ₙᵣ N) := ⟨0⟩

/-- Evaluating `0 : M →ₙᵣ N` at any `x : M` returns `0`. -/
@[simp, grind =]
theorem zero_apply (x : M) : (0 : M →ₙᵣ N) x = 0 := rfl

/-- Left absorption of composition by the zero nearring homomorphism. -/
@[simp, grind =]
theorem zero_comp (f : L →ₙᵣ M) : (0 : M →ₙᵣ N).comp f = 0 := rfl

/-- Right absorption of composition by the zero nearring homomorphism. -/
@[simp, grind =]
theorem comp_zero (g : M →ₙᵣ N) : g.comp (0 : L →ₙᵣ M) = 0 := ext fun _ ↦ map_zero g

end NearringHom

/-- Bundled isomorphisms `M ≃ₙᵣ N` between right nearrings `M` and `N`, preserving multiplication
and addition in both directions. -/
structure NearringEquiv (M N : Type*) [Nearring M] [Nearring N] extends M ≃* N, M ≃+ N

/-- `M ≃ₙᵣ N` denotes the type of bundled nearring equivalences between `M` and `N`. -/
scoped[Nearring] infixl:25 " ≃ₙᵣ " => NearringEquiv

/-- The underlying multiplicative equivalence `M ≃* N` of a `NearringEquiv`. -/
add_decl_doc NearringEquiv.toMulEquiv

/-- The underlying additive equivalence `M ≃+ N` of a `NearringEquiv`. -/
add_decl_doc NearringEquiv.toAddEquiv

namespace NearringEquiv

variable {L M N P : Type*} [Nearring L] [Nearring M] [Nearring N] [Nearring P]

/-- `EquivLike` (and hence `FunLike`) instance for bundled nearring equivalences. -/
instance instEquivLike : EquivLike (M ≃ₙᵣ N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- Every nearring equivalence satisfies `NearringHomClass`. -/
instance instNearringHomClass : NearringHomClass (M ≃ₙᵣ N) M N where
  map_mul e := e.map_mul'
  map_add e := e.map_add'
  map_zero e := map_zero e.toAddEquiv

/-- Two nearring equivalences are equal if they agree pointwise on all elements. -/
@[ext]
theorem ext {e₁ e₂ : M ≃ₙᵣ N} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

variable (N) in
/-- The identity nearring equivalence on a right nearring `N`. -/
@[refl]
def refl : N ≃ₙᵣ N := { MulEquiv.refl N, AddEquiv.refl N with }

variable (N) in
/-- Explicit definition of `NearringEquiv.refl`. -/
theorem refl_def : (refl N : N → N) = _root_.id := rfl

/-- `N ≃ₙᵣ N` is inhabited by `NearringEquiv.refl N`. -/
instance instInhabited : Inhabited (N ≃ₙᵣ N) := ⟨refl N⟩

/-- Evaluating `NearringEquiv.refl N` at `x` returns `x`. -/
@[simp, grind =]
theorem refl_apply (x : N) : refl N x = x := rfl

/-- Inverse of a nearring equivalence `e : M ≃ₙᵣ N`. -/
@[symm]
def symm (e : M ≃ₙᵣ N) : N ≃ₙᵣ M := { e.toMulEquiv.symm, e.toAddEquiv.symm with }

/-- Explicit definition of `NearringEquiv.symm`. -/
theorem symm_def (e : M ≃ₙᵣ N) : (e.symm : N → M) = e.toEquiv.symm := rfl

/-- Double inverse of a nearring equivalence is the original equivalence. -/
@[simp, grind =]
theorem symm_symm (e : M ≃ₙᵣ N) : e.symm.symm = e := rfl

/-- The inverse of `NearringEquiv.refl N` is `NearringEquiv.refl N`. -/
@[simp, grind =]
theorem symm_refl : (refl N).symm = refl N := rfl

/-- Applying `e` after `e.symm` is the identity on `N`. -/
@[simp, grind =]
theorem apply_symm_apply (e : M ≃ₙᵣ N) (y : N) : e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Applying `e.symm` after `e` is the identity on `M`. -/
@[simp, grind =]
theorem symm_apply_apply (e : M ≃ₙᵣ N) (x : M) : e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Rewriting `e.symm y = x` as `y = e x`. -/
theorem symm_apply_eq (e : M ≃ₙᵣ N) {y : N} {x : M} : e.symm y = x ↔ y = e x :=
  e.toEquiv.symm_apply_eq

/-- Rewriting `x = e.symm y` as `e x = y`. -/
theorem eq_symm_apply (e : M ≃ₙᵣ N) {y : N} {x : M} : x = e.symm y ↔ e x = y :=
  e.toEquiv.eq_symm_apply

/-- Composition (transitivity) of nearring equivalences `e₁ : L ≃ₙᵣ M` and `e₂ : M ≃ₙᵣ N`. -/
@[trans]
def trans (e₁ : L ≃ₙᵣ M) (e₂ : M ≃ₙᵣ N) : L ≃ₙᵣ N :=
  { e₁.toMulEquiv.trans e₂.toMulEquiv, e₁.toAddEquiv.trans e₂.toAddEquiv with }

/-- Explicit definition of `NearringEquiv.trans` on underlying functions. -/
theorem trans_def (e₁ : L ≃ₙᵣ M) (e₂ : M ≃ₙᵣ N) : (e₁.trans e₂ : L → N) = e₂ ∘ e₁ := rfl

/-- Evaluating `e₁.trans e₂` at `x` returns `e₂ (e₁ x)`. -/
@[simp, grind =]
theorem trans_apply (e₁ : L ≃ₙᵣ M) (e₂ : M ≃ₙᵣ N) (x : L) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Evaluating `(e₁.trans e₂).symm` at `z` returns `e₁.symm (e₂.symm z)`. -/
@[simp, grind =]
theorem symm_trans_apply (e₁ : L ≃ₙᵣ M) (e₂ : M ≃ₙᵣ N) (z : N) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Inverse of a composite nearring equivalence. -/
theorem symm_trans (e₁ : L ≃ₙᵣ M) (e₂ : M ≃ₙᵣ N) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

/-- Left unit law for `NearringEquiv.trans`. -/
@[simp, grind =]
theorem refl_trans (e : M ≃ₙᵣ N) : (refl M).trans e = e := ext fun _ ↦ rfl

/-- Right unit law for `NearringEquiv.trans`. -/
@[simp, grind =]
theorem trans_refl (e : M ≃ₙᵣ N) : e.trans (refl N) = e := ext fun _ ↦ rfl

/-- Associativity of `NearringEquiv.trans`. -/
theorem trans_assoc (e₁ : L ≃ₙᵣ M) (e₂ : M ≃ₙᵣ N) (e₃ : N ≃ₙᵣ P) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- View a nearring equivalence `e : M ≃ₙᵣ N` as a bundled nearring homomorphism `M →ₙᵣ N`. -/
def toNearringHom (e : M ≃ₙᵣ N) : M →ₙᵣ N where
  toFun := e
  map_mul' := e.map_mul'
  map_zero' := map_zero e
  map_add' := e.map_add'

/-- Explicit definition of `NearringEquiv.toNearringHom`. -/
theorem toNearringHom_def (e : M ≃ₙᵣ N) : (e.toNearringHom : M → N) = e := rfl

/-- Applying `e.toNearringHom` agrees with applying `e`. -/
@[simp, grind =]
theorem toNearringHom_apply (e : M ≃ₙᵣ N) (x : M) : e.toNearringHom x = e x := rfl

/-- `toNearringHom` sends `refl` to `NearringHom.id`. -/
@[simp, grind =]
theorem toNearringHom_refl : (refl N).toNearringHom = NearringHom.id N := rfl

/-- `toNearringHom` sends `e₁.trans e₂` to `e₂.toNearringHom.comp e₁.toNearringHom`. -/
theorem toNearringHom_trans (e₁ : L ≃ₙᵣ M) (e₂ : M ≃ₙᵣ N) :
    (e₁.trans e₂).toNearringHom = e₂.toNearringHom.comp e₁.toNearringHom := rfl

/-- Promote a bijective nearring homomorphism `f : M →ₙᵣ N` to a nearring equivalence `M ≃ₙᵣ N`. -/
noncomputable def ofBijective (f : M →ₙᵣ N) (hf : Function.Bijective f) : M ≃ₙᵣ N :=
  { Equiv.ofBijective f hf with map_mul' := map_mul f, map_add' := map_add f }

/-- Explicit underlying function of `NearringEquiv.ofBijective`. -/
theorem ofBijective_def (f : M →ₙᵣ N) (hf : Function.Bijective f) :
    (ofBijective f hf : M → N) = f := rfl

/-- Evaluating `NearringEquiv.ofBijective f hf` at `x` returns `f x`. -/
@[simp, grind =]
theorem ofBijective_apply (f : M →ₙᵣ N) (hf : Function.Bijective f) (x : M) :
    ofBijective f hf x = f x := rfl

/-- Forgetting the inverse of `NearringEquiv.ofBijective f hf` recovers `f`. -/
@[simp, grind =]
theorem toNearringHom_ofBijective (f : M →ₙᵣ N) (hf : Function.Bijective f) :
    (ofBijective f hf).toNearringHom = f := NearringHom.ext fun _ ↦ rfl

end NearringEquiv

end NearringHomAndEquiv

/-! ### 3. Bundled subnearrings -/

section Subnearrings

/-- A bundled subnearring of a right nearring `N` is a subset closed under the additive group
operations (`0`, `+`, `-`) and multiplication (`*`). -/
structure Subnearring (N : Type*) [Nearring N] extends AddSubgroup N, Subsemigroup N

/-- Reinterpret a `Subnearring` as an `AddSubgroup`. -/
add_decl_doc Subnearring.toAddSubgroup

/-- Reinterpret a `Subnearring` as a `Subsemigroup`. -/
add_decl_doc Subnearring.toSubsemigroup

namespace Subnearring

variable {N : Type*} [Nearring N]

/-- Membership and carrier-set coercion for bundled subnearrings. -/
instance instSetLike : SetLike (Subnearring N) N where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `Subnearring N`. -/
instance instPartialOrder : PartialOrder (Subnearring N) := PartialOrder.ofSetLike (Subnearring N)

/-- `AddSubgroupClass` structure on `Subnearring N`. -/
instance instAddSubgroupClass : AddSubgroupClass (Subnearring N) N where
  zero_mem S := S.zero_mem'
  add_mem {S} := S.add_mem'
  neg_mem {S} := S.neg_mem'

/-- `MulMemClass` structure on `Subnearring N`. -/
instance instMulMemClass : MulMemClass (Subnearring N) N where
  mul_mem {S} := S.mul_mem'

/-- Two subnearrings are equal if and only if they contain the same elements. -/
@[ext]
theorem ext {S T : Subnearring N} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

/-- Every subnearring contains `0`. -/
protected theorem zero_mem (S : Subnearring N) : (0 : N) ∈ S := S.zero_mem'

/-- A subnearring is closed under addition. -/
protected theorem add_mem (S : Subnearring N) {a b : N} (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  S.add_mem' ha hb

/-- A subnearring is closed under negation. -/
protected theorem neg_mem (S : Subnearring N) {a : N} (ha : a ∈ S) : -a ∈ S := S.neg_mem' ha

/-- A subnearring is closed under subtraction. -/
protected theorem sub_mem (S : Subnearring N) {a b : N} (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S :=
  _root_.sub_mem ha hb

/-- A subnearring is closed under multiplication. -/
protected theorem mul_mem (S : Subnearring N) {a b : N} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S :=
  S.mul_mem' ha hb

/-- Canonical right nearring structure on a bundled subnearring `S : Subnearring N` under the
restricted operations of `N`. -/
instance instNearring (S : Subnearring N) : Nearring S where
  right_distrib a b c := Subtype.ext (right_distrib a.val b.val c.val)

/-- The canonical inclusion nearring homomorphism `S →ₙᵣ N` of a subnearring `S : Subnearring N`. -/
def subtype (S : Subnearring N) : S →ₙᵣ N where
  toFun := Subtype.val
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit definition of `Subnearring.subtype` on underlying functions. -/
theorem subtype_def (S : Subnearring N) : (S.subtype : S → N) = Subtype.val := rfl

/-- Evaluating `S.subtype` at `x : S` returns `(x : N)`. -/
@[simp, grind =]
theorem subtype_apply (S : Subnearring N) (x : S) : S.subtype x = x := rfl

/-- The subnearring inclusion `S.subtype : S →ₙᵣ N` is injective. -/
theorem subtype_injective (S : Subnearring N) : Function.Injective S.subtype :=
  Subtype.coe_injective

end Subnearring

namespace NearringHom

variable {M N : Type*} [Nearring M] [Nearring N]

/-- The image (range) of a nearring homomorphism `f : M →ₙᵣ N` bundled as a `Subnearring N`. -/
def range (f : M →ₙᵣ N) : Subnearring N where
  carrier := Set.range f
  zero_mem' := ⟨0, map_zero f⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add f x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, map_neg f x⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul f x y⟩

/-- Explicit carrier formula for `NearringHom.range`. -/
theorem range_def (f : M →ₙᵣ N) : (f.range : Set N) = Set.range f := rfl

/-- Coercing `f.range` to `Set N` gives `Set.range f`. -/
@[simp, grind =]
theorem coe_range (f : M →ₙᵣ N) : (f.range : Set N) = Set.range f := rfl

/-- Membership in `f.range` holds iff `y` is in the image of `f`. -/
@[simp, grind =]
theorem mem_range {f : M →ₙᵣ N} {y : N} : y ∈ f.range ↔ ∃ x : M, f x = y := Iff.rfl

/-- Corestriction of a nearring homomorphism `f : M →ₙᵣ N` onto its image subnearring `f.range`. -/
def rangeRestrict (f : M →ₙᵣ N) : M →ₙᵣ f.range where
  toFun x := ⟨f x, ⟨x, rfl⟩⟩
  map_mul' x y := Subtype.ext (map_mul f x y)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x y)

/-- Explicit formula for `NearringHom.rangeRestrict`. -/
theorem rangeRestrict_def (f : M →ₙᵣ N) (x : M) : f.rangeRestrict x = ⟨f x, ⟨x, rfl⟩⟩ := rfl

/-- Coercing `f.rangeRestrict x` to `N` recovers `f x`. -/
@[simp, grind =]
theorem coe_rangeRestrict_apply (f : M →ₙᵣ N) (x : M) : (f.rangeRestrict x : N) = f x := rfl

/-- Composing `f.rangeRestrict` with `f.range.subtype` recovers `f`. -/
@[simp, grind =]
theorem subtype_comp_rangeRestrict (f : M →ₙᵣ N) : f.range.subtype.comp f.rangeRestrict = f := rfl

/-- `f.rangeRestrict : M →ₙᵣ f.range` is always surjective. -/
theorem rangeRestrict_surjective (f : M →ₙᵣ N) : Function.Surjective f.rangeRestrict :=
  fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

end NearringHom

namespace NearringEquiv

variable {M N : Type*} [Nearring M] [Nearring N]

/-- An injective nearring homomorphism `f : M →ₙᵣ N` induces a nearring equivalence `M ≃ₙᵣ f.range`
between `M` and its image subnearring. -/
noncomputable def ofInjective {f : M →ₙᵣ N} (hf : Function.Injective f) : M ≃ₙᵣ f.range :=
  ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩

/-- Explicit definition of `NearringEquiv.ofInjective`. -/
theorem ofInjective_def {f : M →ₙᵣ N} (hf : Function.Injective f) :
    ofInjective hf =
      ofBijective f.rangeRestrict
        ⟨fun _ _ h ↦ hf (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩ := rfl

/-- Evaluating `NearringEquiv.ofInjective hf` at `x` agrees with `f.rangeRestrict x`. -/
theorem ofInjective_apply {f : M →ₙᵣ N} (hf : Function.Injective f) (x : M) :
    ofInjective hf x = f.rangeRestrict x := rfl

/-- Coercing `NearringEquiv.ofInjective hf x` into `N` yields `f x`. -/
@[simp, grind =]
theorem coe_ofInjective_apply {f : M →ₙᵣ N} (hf : Function.Injective f) (x : M) :
    (ofInjective hf x : N) = f x := rfl

end NearringEquiv

end Subnearrings

/-! ### 4. Unital nearrings, homomorphisms, and equivalences -/

section UnitalNearrings

/-- A unital (right) nearring is a right nearring `N` equipped with a two-sided multiplicative
identity `1` making `(N, 1, *)` a monoid. -/
class UnitalNearring (N : Type*) extends Nearring N, Monoid N

namespace Ring

/-- Every unital associative ring is canonically a unital right nearring by forgetting additive
commutativity and left distributivity. -/
instance toUnitalNearring {R : Type*} [Ring R] : UnitalNearring R where
  toNearring := NonUnitalRing.toNearring
  __ := (inferInstance : Monoid R)

end Ring

namespace Prod

/-- The binary direct product `M × N` of two unital right nearrings is canonically a unital right
nearring under componentwise operations. -/
instance instUnitalNearring {M N : Type*} [UnitalNearring M] [UnitalNearring N] :
    UnitalNearring (M × N) where
  toNearring := Prod.instNearring
  __ := (inferInstance : Monoid (M × N))

end Prod

namespace Pi

/-- The indexed direct product `∀ i, N i` of a family of unital right nearrings is canonically a
unital right nearring under coordinatewise operations. -/
instance instUnitalNearring {ι : Type*} {N : ι → Type*} [∀ i, UnitalNearring (N i)] :
    UnitalNearring (∀ i, N i) where
  toNearring := Pi.instNearring
  __ := (inferInstance : Monoid (∀ i, N i))

end Pi

/-- Bundled homomorphisms `M →ₙᵣ₁ N` between unital right nearrings `M` and `N`, preserving `1`,
multiplication, `0`, and addition. -/
structure UnitalNearringHom (M N : Type*) [UnitalNearring M] [UnitalNearring N]
    extends NearringHom M N, M →* N

/-- `M →ₙᵣ₁ N` denotes the type of bundled unital nearring homomorphisms from `M` to `N`. -/
scoped[Nearring] infixr:25 " →ₙᵣ₁ " => UnitalNearringHom

/-- Reinterpret a `UnitalNearringHom` as a `NearringHom`. -/
add_decl_doc UnitalNearringHom.toNearringHom

/-- Reinterpret a `UnitalNearringHom` as a multiplicative monoid homomorphism `M →* N`. -/
add_decl_doc UnitalNearringHom.toMonoidHom

/-- `UnitalNearringHomClass F M N` states that `F` is a type of bundled unital nearring
homomorphisms from `M` to `N`, preserving `1`, multiplication, `0`, and addition. -/
class UnitalNearringHomClass (F : Type*) (M N : outParam Type*) [UnitalNearring M]
    [UnitalNearring N] [FunLike F M N] : Prop
    extends NearringHomClass F M N, MonoidHomClass F M N

namespace UnitalNearringHomClass

variable {F M N : Type*} [UnitalNearring M] [UnitalNearring N] [FunLike F M N]
  [UnitalNearringHomClass F M N]

/-- Turn an element of a type `F` satisfying `UnitalNearringHomClass F M N` into an actual
`UnitalNearringHom`. -/
@[coe]
def toUnitalNearringHom (f : F) : M →ₙᵣ₁ N := { (f : M →ₙᵣ N), (f : M →* N) with }

/-- Coercion from any `UnitalNearringHomClass F M N` into `M →ₙᵣ₁ N`. -/
instance instCoeTC : CoeTC F (M →ₙᵣ₁ N) := ⟨toUnitalNearringHom⟩

end UnitalNearringHomClass

namespace UnitalNearringHom

variable {L M N P : Type*} [UnitalNearring L] [UnitalNearring M] [UnitalNearring N]
  [UnitalNearring P]

/-- Underlying function coercion for bundled unital nearring homomorphisms. -/
instance instFunLike : FunLike (M →ₙᵣ₁ N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Bundled unital nearring homomorphisms satisfy `UnitalNearringHomClass`. -/
instance instUnitalNearringHomClass : UnitalNearringHomClass (M →ₙᵣ₁ N) M N where
  map_mul f := f.map_mul'
  map_one f := f.map_one'
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- Two unital nearring homomorphisms are equal if they agree pointwise on all elements. -/
@[ext]
theorem ext {f g : M →ₙᵣ₁ N} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Pointwise congruence for equal unital nearring homomorphisms. -/
protected theorem congr_fun {f g : M →ₙᵣ₁ N} (h : f = g) (x : M) : f x = g x :=
  DFunLike.congr_fun h x

/-- Evaluating `f.toNearringHom` agrees with evaluating `f`. -/
@[simp, grind =]
theorem toNearringHom_apply (f : M →ₙᵣ₁ N) (x : M) : f.toNearringHom x = f x := rfl

/-- Construct a `UnitalNearringHom` from a map `f : M → N` preserving `1`, addition, and
multiplication; preservation of `0` follows automatically from additive cancellation in `N`. -/
def mk' (f : M → N) (map_one : f 1 = 1) (map_add : ∀ x y, f (x + y) = f x + f y)
    (map_mul : ∀ x y, f (x * y) = f x * f y) : M →ₙᵣ₁ N :=
  { NearringHom.mk' f map_add map_mul with map_one' := map_one }

/-- Explicit underlying function of `UnitalNearringHom.mk'`. -/
theorem mk'_def (f : M → N) (map_one : f 1 = 1) (map_add : ∀ x y, f (x + y) = f x + f y)
    (map_mul : ∀ x y, f (x * y) = f x * f y) :
    (mk' f map_one map_add map_mul : M → N) = f := rfl

/-- Evaluating `UnitalNearringHom.mk' f map_one map_add map_mul` at `x` yields `f x`. -/
@[simp, grind =]
theorem mk'_apply (f : M → N) (map_one : f 1 = 1) (map_add : ∀ x y, f (x + y) = f x + f y)
    (map_mul : ∀ x y, f (x * y) = f x * f y) (x : M) :
    mk' f map_one map_add map_mul x = f x := rfl

variable (M) in
/-- The identity unital nearring homomorphism on `M`. -/
protected def id : M →ₙᵣ₁ M where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (M) in
/-- Explicit definition of `UnitalNearringHom.id`. -/
theorem id_def : (UnitalNearringHom.id M : M → M) = _root_.id := rfl

/-- Evaluating `UnitalNearringHom.id M` at `x` returns `x`. -/
@[simp, grind =]
theorem id_apply (x : M) : UnitalNearringHom.id M x = x := rfl

/-- Composition of unital nearring homomorphisms `g : M →ₙᵣ₁ N` and `f : L →ₙᵣ₁ M`. -/
def comp (g : M →ₙᵣ₁ N) (f : L →ₙᵣ₁ M) : L →ₙᵣ₁ N :=
  { g.toNearringHom.comp f.toNearringHom, g.toMonoidHom.comp f.toMonoidHom with }

/-- Explicit definition of `UnitalNearringHom.comp` on underlying functions. -/
theorem comp_def (g : M →ₙᵣ₁ N) (f : L →ₙᵣ₁ M) : (g.comp f : L → N) = g ∘ f := rfl

/-- Evaluating `g.comp f` at `x` gives `g (f x)`. -/
@[simp, grind =]
theorem comp_apply (g : M →ₙᵣ₁ N) (f : L →ₙᵣ₁ M) (x : L) : g.comp f x = g (f x) := rfl

/-- Right identity law for composition of unital nearring homomorphisms. -/
@[simp, grind =]
theorem comp_id (f : M →ₙᵣ₁ N) : f.comp (UnitalNearringHom.id M) = f := ext fun _ ↦ rfl

/-- Left identity law for composition of unital nearring homomorphisms. -/
@[simp, grind =]
theorem id_comp (f : M →ₙᵣ₁ N) : (UnitalNearringHom.id N).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition for unital nearring homomorphisms. -/
@[simp, grind =]
theorem comp_assoc (h : N →ₙᵣ₁ P) (g : M →ₙᵣ₁ N) (f : L →ₙᵣ₁ M) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end UnitalNearringHom

namespace UnitalNearring

/-- The canonical unital nearring homomorphism `ℤ →ₙᵣ₁ N` sending `k ↦ k • (1 : N)`, witnessing
that `ℤ` is initial in the category of unital right nearrings even without additive commutativity or
left distributivity. -/
def intCastHom (N : Type*) [UnitalNearring N] : ℤ →ₙᵣ₁ N :=
  UnitalNearringHom.mk' (fun k ↦ k • (1 : N)) (one_zsmul (1 : N)) (fun k l ↦ add_zsmul (1 : N) k l)
    fun k l ↦ by rw [Nearring.zsmul_mul, one_mul, mul_zsmul]

/-- Explicit formula for `UnitalNearring.intCastHom`. -/
theorem intCastHom_def (N : Type*) [UnitalNearring N] :
    (intCastHom N : ℤ → N) = fun k ↦ k • (1 : N) := rfl

/-- Evaluating `UnitalNearring.intCastHom N` at `k : ℤ` yields `k • (1 : N)`. -/
@[simp, grind =]
theorem intCastHom_apply (N : Type*) [UnitalNearring N] (k : ℤ) :
    intCastHom N k = k • (1 : N) := rfl

/-- Every unital nearring homomorphism `f : ℤ →ₙᵣ₁ N` into a unital right nearring `N` coincides
with `UnitalNearring.intCastHom N`. -/
theorem eq_intCastHom {N : Type*} [UnitalNearring N] (f : ℤ →ₙᵣ₁ N) : f = intCastHom N := by
  ext k
  calc
    f k = f (k • (1 : ℤ)) := by rw [Int.zsmul_eq_mul, mul_one]
    _ = k • f 1 := map_zsmul f k (1 : ℤ)
    _ = k • (1 : N) := by rw [map_one f]

/-- There is at most one unital nearring homomorphism `ℤ →ₙᵣ₁ N` into any unital right nearring
`N`. -/
instance instSubsingletonIntUnitalNearringHom (N : Type*) [UnitalNearring N] :
    Subsingleton (ℤ →ₙᵣ₁ N) where
  allEq f g := (eq_intCastHom f).trans (eq_intCastHom g).symm

/-- `ℤ →ₙᵣ₁ N` is canonically inhabited by `UnitalNearring.intCastHom N`. -/
instance instInhabitedIntUnitalNearringHom (N : Type*) [UnitalNearring N] :
    Inhabited (ℤ →ₙᵣ₁ N) := ⟨intCastHom N⟩

end UnitalNearring

/-- Bundled isomorphisms `M ≃ₙᵣ₁ N` between unital right nearrings `M` and `N`. -/
structure UnitalNearringEquiv (M N : Type*) [UnitalNearring M] [UnitalNearring N]
    extends M ≃* N, M ≃+ N

/-- `M ≃ₙᵣ₁ N` denotes the type of bundled unital nearring equivalences between `M` and `N`. -/
scoped[Nearring] infixl:25 " ≃ₙᵣ₁ " => UnitalNearringEquiv

/-- The underlying multiplicative equivalence `M ≃* N` of a `UnitalNearringEquiv`. -/
add_decl_doc UnitalNearringEquiv.toMulEquiv

/-- The underlying additive equivalence `M ≃+ N` of a `UnitalNearringEquiv`. -/
add_decl_doc UnitalNearringEquiv.toAddEquiv

namespace UnitalNearringEquiv

variable {L M N : Type*} [UnitalNearring L] [UnitalNearring M] [UnitalNearring N]

/-- `EquivLike` (and hence `FunLike`) instance for bundled unital nearring equivalences. -/
instance instEquivLike : EquivLike (M ≃ₙᵣ₁ N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- Every unital nearring equivalence satisfies `UnitalNearringHomClass`. -/
instance instUnitalNearringHomClass : UnitalNearringHomClass (M ≃ₙᵣ₁ N) M N where
  map_mul e := e.map_mul'
  map_one e := map_one e.toMulEquiv
  map_add e := e.map_add'
  map_zero e := map_zero e.toAddEquiv

/-- Two unital nearring equivalences are equal if they agree pointwise on all elements. -/
@[ext]
theorem ext {e₁ e₂ : M ≃ₙᵣ₁ N} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

variable (N) in
/-- The identity unital nearring equivalence on `N`. -/
@[refl]
def refl : N ≃ₙᵣ₁ N := { MulEquiv.refl N, AddEquiv.refl N with }

variable (N) in
/-- Explicit definition of `UnitalNearringEquiv.refl`. -/
theorem refl_def : (refl N : N → N) = _root_.id := rfl

/-- `N ≃ₙᵣ₁ N` is inhabited by `UnitalNearringEquiv.refl N`. -/
instance instInhabited : Inhabited (N ≃ₙᵣ₁ N) := ⟨refl N⟩

/-- Evaluating `UnitalNearringEquiv.refl N` at `x` returns `x`. -/
@[simp, grind =]
theorem refl_apply (x : N) : refl N x = x := rfl

/-- Inverse of a unital nearring equivalence `e : M ≃ₙᵣ₁ N`. -/
@[symm]
def symm (e : M ≃ₙᵣ₁ N) : N ≃ₙᵣ₁ M := { e.toMulEquiv.symm, e.toAddEquiv.symm with }

/-- Explicit definition of `UnitalNearringEquiv.symm`. -/
theorem symm_def (e : M ≃ₙᵣ₁ N) : (e.symm : N → M) = e.toEquiv.symm := rfl

/-- Double inverse of a unital nearring equivalence is the original equivalence. -/
@[simp, grind =]
theorem symm_symm (e : M ≃ₙᵣ₁ N) : e.symm.symm = e := rfl

/-- The inverse of `UnitalNearringEquiv.refl N` is `UnitalNearringEquiv.refl N`. -/
@[simp, grind =]
theorem symm_refl : (refl N).symm = refl N := rfl

/-- Applying `e` after `e.symm` is the identity on `N`. -/
@[simp, grind =]
theorem apply_symm_apply (e : M ≃ₙᵣ₁ N) (y : N) : e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Applying `e.symm` after `e` is the identity on `M`. -/
@[simp, grind =]
theorem symm_apply_apply (e : M ≃ₙᵣ₁ N) (x : M) : e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Composition (transitivity) of unital nearring equivalences `e₁ : L ≃ₙᵣ₁ M` and
`e₂ : M ≃ₙᵣ₁ N`. -/
@[trans]
def trans (e₁ : L ≃ₙᵣ₁ M) (e₂ : M ≃ₙᵣ₁ N) : L ≃ₙᵣ₁ N :=
  { e₁.toMulEquiv.trans e₂.toMulEquiv, e₁.toAddEquiv.trans e₂.toAddEquiv with }

/-- Explicit definition of `UnitalNearringEquiv.trans`. -/
theorem trans_def (e₁ : L ≃ₙᵣ₁ M) (e₂ : M ≃ₙᵣ₁ N) : (e₁.trans e₂ : L → N) = e₂ ∘ e₁ := rfl

/-- Evaluating `e₁.trans e₂` at `x` returns `e₂ (e₁ x)`. -/
@[simp, grind =]
theorem trans_apply (e₁ : L ≃ₙᵣ₁ M) (e₂ : M ≃ₙᵣ₁ N) (x : L) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Evaluating `(e₁.trans e₂).symm` at `z` returns `e₁.symm (e₂.symm z)`. -/
@[simp, grind =]
theorem symm_trans_apply (e₁ : L ≃ₙᵣ₁ M) (e₂ : M ≃ₙᵣ₁ N) (z : N) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- View a unital nearring equivalence `e : M ≃ₙᵣ₁ N` as a bundled `UnitalNearringHom`. -/
def toUnitalNearringHom (e : M ≃ₙᵣ₁ N) : M →ₙᵣ₁ N where
  toFun := e
  map_one' := map_one e
  map_mul' := e.map_mul'
  map_zero' := map_zero e
  map_add' := e.map_add'

/-- Explicit definition of `UnitalNearringEquiv.toUnitalNearringHom`. -/
theorem toUnitalNearringHom_def (e : M ≃ₙᵣ₁ N) : (e.toUnitalNearringHom : M → N) = e := rfl

/-- Applying `e.toUnitalNearringHom` agrees with applying `e`. -/
@[simp, grind =]
theorem toUnitalNearringHom_apply (e : M ≃ₙᵣ₁ N) (x : M) : e.toUnitalNearringHom x = e x := rfl

/-- View a unital nearring equivalence `e : M ≃ₙᵣ₁ N` as a `NearringEquiv`. -/
def toNearringEquiv (e : M ≃ₙᵣ₁ N) : M ≃ₙᵣ N := { e.toMulEquiv, e.toAddEquiv with }

/-- Explicit definition of `UnitalNearringEquiv.toNearringEquiv`. -/
theorem toNearringEquiv_def (e : M ≃ₙᵣ₁ N) : (e.toNearringEquiv : M → N) = e := rfl

/-- Applying `e.toNearringEquiv` agrees with applying `e`. -/
@[simp, grind =]
theorem toNearringEquiv_apply (e : M ≃ₙᵣ₁ N) (x : M) : e.toNearringEquiv x = e x := rfl

/-- Promote a bijective unital nearring homomorphism `f : M →ₙᵣ₁ N` to `M ≃ₙᵣ₁ N`. -/
noncomputable def ofBijective (f : M →ₙᵣ₁ N) (hf : Function.Bijective f) : M ≃ₙᵣ₁ N :=
  { Equiv.ofBijective f hf with map_mul' := map_mul f, map_add' := map_add f }

/-- Explicit underlying function of `UnitalNearringEquiv.ofBijective`. -/
theorem ofBijective_def (f : M →ₙᵣ₁ N) (hf : Function.Bijective f) :
    (ofBijective f hf : M → N) = f := rfl

/-- Evaluating `UnitalNearringEquiv.ofBijective f hf` at `x` returns `f x`. -/
@[simp, grind =]
theorem ofBijective_apply (f : M →ₙᵣ₁ N) (hf : Function.Bijective f) (x : M) :
    ofBijective f hf x = f x := rfl

end UnitalNearringEquiv

end UnitalNearrings

/-! ### 5. Congruence quotients (`RingCon`) -/

section CongruenceQuotients

namespace RingCon

/-- Quotienting an additive/multiplicative carrier `R` satisfying `RightDistribClass` by a
congruence `c : RingCon R` preserves right distributivity. -/
instance instRightDistribClass {R : Type*} [Add R] [Mul R] [RightDistribClass R]
    (c : RingCon R) : RightDistribClass c.Quotient :=
  Function.Surjective.rightDistribClass c.toQuotient Quotient.mk''_surjective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The quotient `c.Quotient` of a right nearring `N` by a congruence relation `c : RingCon N` is
canonically a right nearring. -/
instance instNearring {N : Type*} [Nearring N] (c : RingCon N) : Nearring c.Quotient where
  right_distrib := RightDistribClass.right_distrib

/-- The quotient `c.Quotient` of a unital right nearring `N` by a congruence relation
`c : RingCon N` is canonically a unital right nearring. -/
instance instUnitalNearring {N : Type*} [UnitalNearring N] (c : RingCon N) :
    UnitalNearring c.Quotient where
  toNearring := c.instNearring
  __ := (inferInstance : Monoid c.Quotient)

/-- The canonical surjective nearring homomorphism `N →ₙᵣ c.Quotient` sending each element to its
congruence class modulo `c`. -/
def nearringQuotientMk {N : Type*} [Nearring N] (c : RingCon N) : N →ₙᵣ c.Quotient where
  toFun := c.toQuotient
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit formula for `RingCon.nearringQuotientMk`. -/
theorem nearringQuotientMk_def {N : Type*} [Nearring N] (c : RingCon N) :
    (c.nearringQuotientMk : N → c.Quotient) = c.toQuotient := rfl

/-- Evaluating `c.nearringQuotientMk` at `x : N` returns `(x : c.Quotient)`. -/
@[simp, grind =]
theorem nearringQuotientMk_apply {N : Type*} [Nearring N] (c : RingCon N) (x : N) :
    c.nearringQuotientMk x = (x : c.Quotient) := rfl

/-- The canonical quotient projection `c.nearringQuotientMk : N →ₙᵣ c.Quotient` is surjective. -/
theorem nearringQuotientMk_surjective {N : Type*} [Nearring N] (c : RingCon N) :
    Function.Surjective c.nearringQuotientMk := Quotient.mk''_surjective

/-- Universal quotient lift of a nearring homomorphism `f : M →ₙᵣ N` constant on congruence classes
of `c : RingCon M`. -/
def nearringLift {M N : Type*} [Nearring M] [Nearring N] (c : RingCon M) (f : M →ₙᵣ N)
    (hf : ∀ x y, c x y → f x = f y) : c.Quotient →ₙᵣ N where
  toFun := Quotient.lift (s := c.toSetoid) f hf
  map_mul' := Quotient.ind₂ fun x y ↦ map_mul f x y
  map_zero' := map_zero f
  map_add' := Quotient.ind₂ fun x y ↦ map_add f x y

/-- Explicit formula for `RingCon.nearringLift`. -/
theorem nearringLift_def {M N : Type*} [Nearring M] [Nearring N] (c : RingCon M) (f : M →ₙᵣ N)
    (hf : ∀ x y, c x y → f x = f y) :
    (c.nearringLift f hf : c.Quotient → N) = Quotient.lift (s := c.toSetoid) f hf := rfl

/-- Evaluating `c.nearringLift f hf` on `(x : c.Quotient)` recovers `f x`. -/
@[simp, grind =]
theorem nearringLift_coe {M N : Type*} [Nearring M] [Nearring N] (c : RingCon M) (f : M →ₙᵣ N)
    (hf : ∀ x y, c x y → f x = f y) (x : M) : c.nearringLift f hf x = f x := rfl

/-- Universal factorization `(c.nearringLift f hf).comp c.nearringQuotientMk = f`. -/
@[simp, grind =]
theorem nearringLift_comp_nearringQuotientMk {M N : Type*} [Nearring M] [Nearring N]
    (c : RingCon M) (f : M →ₙᵣ N) (hf : ∀ x y, c x y → f x = f y) :
    (c.nearringLift f hf).comp c.nearringQuotientMk = f := rfl

/-- Two nearring homomorphisms out of `c.Quotient` are equal if their precompositions with
`c.nearringQuotientMk` agree. -/
@[ext high]
theorem nearringQuotient_hom_ext {M N : Type*} [Nearring M] [Nearring N] {c : RingCon M}
    {f g : c.Quotient →ₙᵣ N}
    (h : f.comp c.nearringQuotientMk = g.comp c.nearringQuotientMk) : f = g :=
  NearringHom.ext fun q ↦ Quotient.inductionOn q fun x ↦ NearringHom.congr_fun h x

/-- The canonical surjective unital nearring homomorphism `N →ₙᵣ₁ c.Quotient` sending each element
to its congruence class modulo `c`. -/
def unitalNearringQuotientMk {N : Type*} [UnitalNearring N] (c : RingCon N) :
    N →ₙᵣ₁ c.Quotient where
  toNearringHom := c.nearringQuotientMk
  map_one' := rfl

/-- Explicit formula for `RingCon.unitalNearringQuotientMk`. -/
theorem unitalNearringQuotientMk_def {N : Type*} [UnitalNearring N] (c : RingCon N) :
    (c.unitalNearringQuotientMk : N → c.Quotient) = c.toQuotient := rfl

/-- Evaluating `c.unitalNearringQuotientMk` at `x : N` returns `(x : c.Quotient)`. -/
@[simp, grind =]
theorem unitalNearringQuotientMk_apply {N : Type*} [UnitalNearring N] (c : RingCon N) (x : N) :
    c.unitalNearringQuotientMk x = (x : c.Quotient) := rfl

/-- The canonical unital quotient projection `c.unitalNearringQuotientMk` is surjective. -/
theorem unitalNearringQuotientMk_surjective {N : Type*} [UnitalNearring N] (c : RingCon N) :
    Function.Surjective c.unitalNearringQuotientMk := Quotient.mk''_surjective

/-- Universal quotient lift of a unital nearring homomorphism `f : M →ₙᵣ₁ N` constant on congruence
classes of `c : RingCon M`. -/
def unitalNearringLift {M N : Type*} [UnitalNearring M] [UnitalNearring N] (c : RingCon M)
    (f : M →ₙᵣ₁ N) (hf : ∀ x y, c x y → f x = f y) : c.Quotient →ₙᵣ₁ N where
  toNearringHom := c.nearringLift f.toNearringHom hf
  map_one' := map_one f

/-- Explicit formula for `RingCon.unitalNearringLift`. -/
theorem unitalNearringLift_def {M N : Type*} [UnitalNearring M] [UnitalNearring N] (c : RingCon M)
    (f : M →ₙᵣ₁ N) (hf : ∀ x y, c x y → f x = f y) :
    (c.unitalNearringLift f hf : c.Quotient → N) = Quotient.lift (s := c.toSetoid) f hf := rfl

/-- Evaluating `c.unitalNearringLift f hf` on `(x : c.Quotient)` recovers `f x`. -/
@[simp, grind =]
theorem unitalNearringLift_coe {M N : Type*} [UnitalNearring M] [UnitalNearring N] (c : RingCon M)
    (f : M →ₙᵣ₁ N) (hf : ∀ x y, c x y → f x = f y) (x : M) :
    c.unitalNearringLift f hf x = f x := rfl

/-- Universal factorization
`(c.unitalNearringLift f hf).comp c.unitalNearringQuotientMk = f`. -/
@[simp, grind =]
theorem unitalNearringLift_comp_unitalNearringQuotientMk {M N : Type*} [UnitalNearring M]
    [UnitalNearring N] (c : RingCon M) (f : M →ₙᵣ₁ N) (hf : ∀ x y, c x y → f x = f y) :
    (c.unitalNearringLift f hf).comp c.unitalNearringQuotientMk = f := rfl

/-- Two unital nearring homomorphisms out of `c.Quotient` are equal if their precompositions with
`c.unitalNearringQuotientMk` agree. -/
@[ext high]
theorem unitalNearringQuotient_hom_ext {M N : Type*} [UnitalNearring M] [UnitalNearring N]
    {c : RingCon M} {f g : c.Quotient →ₙᵣ₁ N}
    (h : f.comp c.unitalNearringQuotientMk = g.comp c.unitalNearringQuotientMk) : f = g :=
  UnitalNearringHom.ext fun q ↦ Quotient.inductionOn q fun x ↦ UnitalNearringHom.congr_fun h x

end RingCon

namespace NearringHom

variable {M N : Type*} [Nearring M] [Nearring N]

/-- The kernel congruence `{(x, y) | f x = f y}` of a nearring homomorphism `f : M →ₙᵣ N`. -/
def ker (f : M →ₙᵣ N) : RingCon M where
  r x y := f x = f y
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  add' h₁ h₂ := by rw [map_add, map_add, h₁, h₂]
  mul' h₁ h₂ := by rw [map_mul, map_mul, h₁, h₂]

/-- Explicit formula for `NearringHom.ker`. -/
theorem ker_def (f : M →ₙᵣ N) : (f.ker : M → M → Prop) = fun x y ↦ f x = f y := rfl

/-- Two elements `x, y : M` are related by `f.ker` if and only if `f x = f y`. -/
@[simp, grind =]
theorem ker_apply (f : M →ₙᵣ N) {x y : M} : f.ker x y ↔ f x = f y := Iff.rfl

/-- First isomorphism theorem for right nearrings: `M` modulo the kernel congruence `f.ker` is
canonically isomorphic as a right nearring to the image subnearring `f.range`. -/
noncomputable def quotientKerEquivRange (f : M →ₙᵣ N) : f.ker.Quotient ≃ₙᵣ f.range :=
  NearringEquiv.ofBijective
    (f.ker.nearringLift f.rangeRestrict fun _ _ h ↦ Subtype.ext h)
    ⟨Quotient.ind₂ fun _ _ h ↦ Quotient.sound' (congr_arg Subtype.val h),
      fun y ↦ let ⟨x, hx⟩ := f.rangeRestrict_surjective y; ⟨x, hx⟩⟩

/-- Explicit definition of `NearringHom.quotientKerEquivRange`. -/
theorem quotientKerEquivRange_def (f : M →ₙᵣ N) (x : M) :
    f.quotientKerEquivRange x = f.rangeRestrict x := rfl

/-- Evaluating `f.quotientKerEquivRange` on `(x : f.ker.Quotient)` and coercing to `N` yields
`f x`. -/
@[simp, grind =]
theorem coe_quotientKerEquivRange_coe (f : M →ₙᵣ N) (x : M) :
    (f.quotientKerEquivRange x : N) = f x := rfl

end NearringHom

end CongruenceQuotients

/-! ### 6. Domain-authentic benchmarks -/

section Benchmarks

namespace Nearring

/-- The singleton `{⟨1⟩}` generates the additive group of `LeftConst ℤ`. -/
theorem closure_singleton_one_leftConst_int :
    AddSubgroup.closure ({(⟨1⟩ : LeftConst ℤ)} : Set (LeftConst ℤ)) = ⊤ := by
  ext ⟨k⟩
  simp only [AddSubgroup.mem_top, iff_true]
  have hk : k • (⟨1⟩ : LeftConst ℤ) = ⟨k⟩ := LeftConst.ext (by simp)
  exact hk ▸ zsmul_mem (AddSubgroup.subset_closure rfl) k

/-- Applying the Laxton–Lockheart generator criterion `ofMulAssocOnAddGenerators` to `{⟨1⟩}` on
`LeftConst ℤ` recovers its canonical right nearring structure. -/
theorem ofMulAssocOnAddGenerators_leftConst_int :
    ofMulAssocOnAddGenerators closure_singleton_one_leftConst_int
      (fun _ _ _ _ ↦ rfl) = LeftConst.instNearring := rfl

/-- The subnearring `2ℤ = {k : ℤ | 2 ∣ k}` of even integers inside `ℤ`. -/
def evenIntSubnearring : Subnearring ℤ where
  carrier := {k : ℤ | 2 ∣ k}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, (mul_add 2 x y).symm⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, by omega⟩
  mul_mem' := by rintro _ b ⟨x, rfl⟩ _; exact ⟨x * b, mul_assoc 2 x b⟩

/-- Explicit carrier definition of `Nearring.evenIntSubnearring`. -/
theorem evenIntSubnearring_def : (evenIntSubnearring : Set ℤ) = {k : ℤ | 2 ∣ k} := rfl

/-- An integer `k : ℤ` belongs to `evenIntSubnearring` if and only if `2 ∣ k`. -/
@[simp, grind =]
theorem mem_evenIntSubnearring_iff {k : ℤ} : k ∈ evenIntSubnearring ↔ 2 ∣ k := Iff.rfl

/-- Coercing `evenIntSubnearring` to `Set ℤ` yields `{k : ℤ | 2 ∣ k}`. -/
@[simp, grind =]
theorem coe_evenIntSubnearring : (evenIntSubnearring : Set ℤ) = {k : ℤ | 2 ∣ k} := rfl

/-- The subnearring `evenIntSubnearring` (`2ℤ`) is nontrivial (`0 ≠ 2`). -/
instance instNontrivialEvenIntSubnearring : Nontrivial evenIntSubnearring where
  exists_pair_ne := ⟨⟨0, ⟨0, rfl⟩⟩, ⟨2, ⟨1, by omega⟩⟩, by decide⟩

/-- The nontrivial subnearring `evenIntSubnearring` (`2ℤ`) of the unital nearring `ℤ` admits no
left multiplicative identity element `e`. -/
theorem not_exists_mul_one_evenIntSubnearring :
    ¬ ∃ e : evenIntSubnearring, ∀ a : evenIntSubnearring, e * a = a := by
  rintro ⟨⟨_, k, rfl⟩, he⟩
  have h2 := congr_arg Subtype.val (he ⟨2, ⟨1, by omega⟩⟩)
  change 2 * k * 2 = 2 at h2
  omega

/-- The doubling endomorphism `⟨k⟩ ↦ ⟨2 * k⟩` on the left-constant nearring `LeftConst ℤ`. -/
def leftConstDoubleHom : LeftConst ℤ →ₙᵣ LeftConst ℤ :=
  NearringHom.mk' (fun a ↦ ⟨2 * a.val⟩)
    (fun a b ↦ LeftConst.ext (mul_add 2 a.val b.val)) (fun _ _ ↦ rfl)

/-- Explicit formula for `Nearring.leftConstDoubleHom`. -/
theorem leftConstDoubleHom_def :
    (leftConstDoubleHom : LeftConst ℤ → LeftConst ℤ) = fun a ↦ ⟨2 * a.val⟩ := rfl

/-- Evaluating `leftConstDoubleHom` at `a : LeftConst ℤ` returns `⟨2 * a.val⟩`. -/
@[simp, grind =]
theorem leftConstDoubleHom_apply (a : LeftConst ℤ) : leftConstDoubleHom a = ⟨2 * a.val⟩ := rfl

/-- `leftConstDoubleHom` is nonzero (`leftConstDoubleHom ⟨1⟩ = ⟨2⟩ ≠ 0`). -/
theorem leftConstDoubleHom_ne_zero : leftConstDoubleHom ≠ 0 := fun h ↦ by
  have h1 := congr_arg LeftConst.val (NearringHom.congr_fun h ⟨1⟩)
  simp at h1

/-- `leftConstDoubleHom` is distinct from the identity homomorphism on `LeftConst ℤ`. -/
theorem leftConstDoubleHom_ne_id : leftConstDoubleHom ≠ NearringHom.id (LeftConst ℤ) := fun h ↦ by
  have h1 := congr_arg LeftConst.val (NearringHom.congr_fun h ⟨1⟩)
  simp at h1

/-- Like every nearring homomorphism, `leftConstDoubleHom` preserves `0`. -/
theorem leftConstDoubleHom_zero : leftConstDoubleHom 0 = 0 := map_zero leftConstDoubleHom

/-- Witness of non-zero-symmetric homomorphism behavior on `LeftConst ℤ`: although
`leftConstDoubleHom 0 = 0`, right-multiplying `leftConstDoubleHom ⟨1⟩` by `0` gives
`⟨2⟩ * 0 = ⟨2⟩ ≠ 0`. -/
theorem leftConstDoubleHom_one_mul_zero_ne_zero : leftConstDoubleHom ⟨1⟩ * 0 ≠ 0 := by
  intro h
  have hval := congr_arg LeftConst.val h
  simp at hval

/-- There exists a nontrivial right nearring `N`, a nonzero non-identity homomorphism
`f : N →ₙᵣ N`, and an element `a : N` such that `f 0 = 0` whereas `f a * 0 ≠ 0`. -/
theorem exists_ne_zero_mul_zero_of_nearringHom :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (f : N →ₙᵣ N) (a : N),
      f ≠ 0 ∧ f ≠ NearringHom.id N ∧ f 0 = 0 ∧ f a * 0 ≠ 0 :=
  ⟨LeftConst ℤ, inferInstance, inferInstance, leftConstDoubleHom, ⟨1⟩,
    leftConstDoubleHom_ne_zero, leftConstDoubleHom_ne_id, leftConstDoubleHom_zero,
    leftConstDoubleHom_one_mul_zero_ne_zero⟩

end Nearring

end Benchmarks
