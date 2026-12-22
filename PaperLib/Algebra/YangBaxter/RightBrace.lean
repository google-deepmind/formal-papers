module

public import PaperLib.Algebra.LeftBrace.Basic

import Mathlib.Algebra.Group.Ext
import Mathlib.Tactic.Abel

/-!
# Right Braces, Opposite Correspondence, Two-Sided Braces, and Ring Multiplication

This module develops **right braces** (`YangBaxter.RightBrace`), trivial right braces
(`YangBaxter.TrivialRightBrace`), the right $\lambda$-action homomorphism
(`YangBaxter.RightBrace.lambdaOp : Aᵐᵒᵖ →* Multiplicative (AddAut A)`), bundled morphisms
(`YangBaxter.RightBraceHom`, `YangBaxter.RightBraceEquiv`), opposite duality with `LeftBrace` via
`MulOpposite`, **two-sided braces** (`YangBaxter.TwoSidedBrace`), and ring-multiplication
characterizations of left and right braces (`LeftBrace.isLeftBrace_circle_iff`,
`YangBaxter.RightBrace.isRightBrace_circle_iff`). All results are proved under standard Lean
axioms.

## Main declarations

- `YangBaxter.RightBrace`, `YangBaxter.RightBrace.zero_mul`, `YangBaxter.RightBrace.one_eq_zero`,
  `YangBaxter.RightBrace.mul_zero`, `YangBaxter.RightBrace.add_mul`,
  `YangBaxter.RightBrace.neg_mul`, `YangBaxter.RightBrace.sub_mul_sub`,
  `YangBaxter.RightBrace.IsTrivial`: right brace typeclass, core identities, and trivial right
  brace predicate.
- `YangBaxter.RightBrace.lambdaOpFun`, `YangBaxter.RightBrace.lambdaOpAddEquiv`,
  `YangBaxter.RightBrace.lambdaOp`, `YangBaxter.RightBrace.lambdaOpFun_mul_apply`,
  `YangBaxter.RightBrace.mul_eq_lambdaOp_add`, `YangBaxter.RightBrace.add_eq_lambdaOp_inv_mul`,
  `YangBaxter.RightBrace.inv_eq_neg_lambdaOp_inv`,
  `YangBaxter.RightBrace.isTrivial_iff_lambdaOp_eq_one`: right $\lambda$-action and identities.
- `YangBaxter.TrivialRightBrace`, `YangBaxter.RightBraceHom`, `YangBaxter.RightBraceEquiv`:
  trivial right braces and morphisms.
- `LeftBrace.toRightBraceMulOpposite`, `YangBaxter.RightBrace.toLeftBraceMulOpposite`,
  `LeftBrace.equivRightBraceMulOpposite`, `YangBaxter.RightBrace.equivLeftBraceMulOpposite`,
  `LeftBrace.mul_add_add_self_iff_mulOpposite`: opposite duality between left and right braces.
- `YangBaxter.TwoSidedBrace`, `YangBaxter.TwoSidedBrace.toRightBrace`,
  `YangBaxter.TwoSidedBrace.ofLeftBraceOfCommGroup`,
  `YangBaxter.TwoSidedBrace.ofRightBraceOfCommGroup`, `TrivialLeftBrace.instTwoSidedBrace`:
  two-sided braces.
- `LeftBrace.ringMul`, `YangBaxter.RightBrace.ringMul`,
  `YangBaxter.RightBrace.IsRightBraceCircle`, `YangBaxter.RightBrace.isRightBrace_circle_iff`,
  `LeftBrace.IsLeftBraceCircle`, `LeftBrace.isLeftBrace_circle_iff`: ring multiplication and
  characterizations.
- `YangBaxter.instTwoSidedBraceZMod4LeftBrace`, `YangBaxter.Dihedral6LeftBrace`,
  `YangBaxter.Dihedral6LeftBrace.not_rightBrace_law`,
  `YangBaxter.Dihedral6LeftBrace.not_isRightBraceCircle_ringMul`: nontrivial two-sided and
  non-two-sided witnesses.

## References

* Pravin Bhandari, Miguel Córdoba, Jamie Henderson, Scott Warrander, *On the extraordinary
  construction of cycle sets by Wolfgang Rump*, arXiv:2106.05149 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace YangBaxter

section RightBraceDefs

/-- A **right brace** is a type $A$ equipped with an abelian group structure $(A, +)$ and a group
structure $(A, \cdot)$ satisfying $(a + b) \cdot c + c = a \cdot c + b \cdot c$ for all
$a, b, c \in A$. -/
class RightBrace (A : Type*) extends AddCommGroup A, Group A where
  /-- The right brace compatibility law $(a + b) \cdot c + c = a \cdot c + b \cdot c$. -/
  add_mul_add_self : ∀ a b c : A, (a + b) * c + c = a * c + b * c

namespace RightBrace

variable {A : Type*} [RightBrace A]

/-- In any right brace $A$, $0 \cdot a = a$ for all $a \in A$. -/
@[simp, grind =] theorem zero_mul (a : A) : 0 * a = a := by
  have h := add_mul_add_self (0 : A) 0 a
  rw [add_zero] at h
  exact (add_right_inj (0 * a)).mp h.symm

/-- In any right brace $A$, the multiplicative identity $1$ equals the additive identity $0$. -/
@[simp, grind =] theorem one_eq_zero : (1 : A) = 0 := by
  have h := zero_mul (1 : A); rw [mul_one] at h; exact h.symm

/-- In any right brace $A$, $a \cdot 0 = a$ for all $a \in A$. -/
@[simp, grind =] theorem mul_zero (a : A) : a * 0 = a := by rw [← one_eq_zero, mul_one]

/-- In any right brace $A$, $(a + b) \cdot c = a \cdot c + b \cdot c - c$. -/
theorem add_mul (a b c : A) : (a + b) * c = a * c + b * c - c :=
  eq_sub_of_add_eq (add_mul_add_self a b c)

/-- In any right brace $A$, $(-a) \cdot b = 2 \cdot b - a \cdot b$. -/
theorem neg_mul (a b : A) : (-a) * b = 2 • b - a * b := by
  have h := add_mul_add_self a (-a) b
  rw [add_neg_cancel, zero_mul] at h
  rw [two_smul]
  exact eq_sub_of_add_eq' h.symm

/-- In any right brace $A$, $(a - b) \cdot c - c = a \cdot c - b \cdot c$. -/
theorem sub_mul_sub (a b c : A) : (a - b) * c - c = a * c - b * c := by
  have h := add_mul_add_self (a - b) b c
  rw [sub_add_cancel] at h
  calc (a - b) * c - c = (a - b) * c + b * c - b * c - c := by abel
    _ = a * c + c - b * c - c := by rw [← h]
    _ = a * c - b * c := by abel

variable (A) in
/-- A right brace $A$ is **trivial** if $a \cdot b = a + b$ for all $a, b \in A$. -/
def IsTrivial : Prop := ∀ a b : A, a * b = a + b

variable (A) in
theorem isTrivial_def : IsTrivial A = (∀ a b : A, a * b = a + b) := rfl

@[simp, grind =] theorem isTrivial_iff : IsTrivial A ↔ ∀ a b : A, a * b = a + b := Iff.rfl

end RightBrace

/-- Type wrapper equipping an additive commutative group $G$ with the **trivial right**
brace structure in which $a \cdot b = a + b$ and $1 = 0$. -/
structure TrivialRightBrace (G : Type*) where
  /-- Wrap an element of $G$ into `TrivialRightBrace` $G$. -/
  ofAdd ::
  /-- Extract the underlying element of $G$ from `TrivialRightBrace` $G$. -/
  toAdd : G

namespace TrivialRightBrace

variable {G : Type*}

@[ext] theorem ext {x y : TrivialRightBrace G} (h : x.toAdd = y.toAdd) : x = y := by
  cases x; cases y; cases h; rfl

variable (G) in
/-- Equivalence between `TrivialRightBrace` $G$ and $G$. -/
def equiv : TrivialRightBrace G ≃ G := ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
theorem equiv_def : equiv G = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : TrivialRightBrace G) : equiv G x = x.toAdd := rfl

@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofAdd g := rfl

/-- Additive commutative group structure on `TrivialRightBrace` $G$ inherited from $G$. -/
instance instAddCommGroup [AddCommGroup G] : AddCommGroup (TrivialRightBrace G) :=
  (equiv G).addCommGroup

/-- Multiplicative group structure on `TrivialRightBrace` $G$ given by addition on $G$. -/
instance instGroup [AddCommGroup G] : Group (TrivialRightBrace G) where
  one := ofAdd 0; mul x y := ofAdd (x.toAdd + y.toAdd); inv x := ofAdd (-x.toAdd)
  mul_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  one_mul x := ext (zero_add x.toAdd); mul_one x := ext (add_zero x.toAdd)
  inv_mul_cancel x := ext (neg_add_cancel x.toAdd)

@[simp, grind =] theorem toAdd_zero [AddCommGroup G] : (0 : TrivialRightBrace G).toAdd = 0 := rfl

@[grind =] theorem toAdd_one [AddCommGroup G] : (1 : TrivialRightBrace G).toAdd = 0 := rfl

@[simp, grind =] theorem toAdd_add [AddCommGroup G] (x y : TrivialRightBrace G) :
    (x + y).toAdd = x.toAdd + y.toAdd := rfl

@[simp, grind =] theorem toAdd_neg [AddCommGroup G] (x : TrivialRightBrace G) :
    (-x).toAdd = -x.toAdd := rfl

@[simp, grind =] theorem toAdd_sub [AddCommGroup G] (x y : TrivialRightBrace G) :
    (x - y).toAdd = x.toAdd - y.toAdd := rfl

@[simp, grind =] theorem toAdd_mul [AddCommGroup G] (x y : TrivialRightBrace G) :
    (x * y).toAdd = x.toAdd + y.toAdd := rfl

@[simp, grind =] theorem toAdd_inv [AddCommGroup G] (x : TrivialRightBrace G) :
    x⁻¹.toAdd = -x.toAdd := rfl

/-- Any additive commutative group $G$ becomes a trivial right brace under $a \cdot b = a + b$. -/
instance instRightBrace [AddCommGroup G] : RightBrace (TrivialRightBrace G) where
  add_mul_add_self x y z := ext (by
    rw [toAdd_add, toAdd_mul, toAdd_add, toAdd_add, toAdd_mul, toAdd_mul]; abel)

/-- `TrivialRightBrace` $G$ satisfies `RightBrace.IsTrivial`. -/
theorem isTrivial [AddCommGroup G] : RightBrace.IsTrivial (TrivialRightBrace G) :=
  fun x y ↦ ext (by rw [toAdd_mul, toAdd_add])

/-- `TrivialRightBrace` $G$ is nontrivial whenever $G$ is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (TrivialRightBrace G) :=
  (equiv G).symm.injective.nontrivial

/-- `Fintype` instance for `TrivialRightBrace` $G$ induced by `TrivialRightBrace.equiv` $G$. -/
instance instFintype [Fintype G] : Fintype (TrivialRightBrace G) := Fintype.ofEquiv G (equiv G).symm

/-- `Finite` instance for `TrivialRightBrace` $G$ induced by `TrivialRightBrace.equiv` $G$. -/
instance instFinite [Finite G] : Finite (TrivialRightBrace G) := Finite.of_equiv G (equiv G).symm
end TrivialRightBrace

end RightBraceDefs

section LambdaOpAction

namespace RightBrace

open scoped LeftBrace

variable {A : Type*} [RightBrace A]

/-- For a right brace $A$ and $a \in A$, `RightBrace.lambdaOpFun` $a$ is $b \mapsto b \cdot a - a$.
-/
def lambdaOpFun (a b : A) : A := b * a - a

theorem lambdaOpFun_def (a : A) : lambdaOpFun a = fun b ↦ b * a - a := rfl

@[grind =] theorem lambdaOpFun_apply (a b : A) : lambdaOpFun a b = b * a - a := rfl

/-- In any right brace $A$, $a \cdot b = \lambda^{\mathrm{op}}_b(a) + b$. -/
theorem mul_eq_lambdaOpFun_add (a b : A) : a * b = lambdaOpFun b a + b :=
  (sub_add_cancel (a * b) b).symm

/-- For each $a \in A$, `RightBrace.lambdaOpFun` $a$ is additive. -/
@[simp, grind =] theorem lambdaOpFun_add (a b c : A) :
    lambdaOpFun a (b + c) = lambdaOpFun a b + lambdaOpFun a c := by
  rw [lambdaOpFun_apply, add_mul, lambdaOpFun_apply, lambdaOpFun_apply]; abel

@[simp, grind =] theorem lambdaOpFun_zero_left (b : A) : lambdaOpFun 0 b = b := by
  rw [lambdaOpFun_apply, mul_zero, sub_zero]

/-- In any right brace $A$, $\lambda^{\mathrm{op}}_1(b) = b$. -/
@[grind =] theorem lambdaOpFun_one (b : A) : lambdaOpFun 1 b = b := by
  rw [one_eq_zero, lambdaOpFun_zero_left]

@[simp, grind =] theorem lambdaOpFun_zero_right (a : A) : lambdaOpFun a 0 = 0 := by
  rw [lambdaOpFun_apply, zero_mul, sub_self]

/-- Anti-composition law: $\lambda^{\mathrm{op}}_{a \cdot b}(c) =
\lambda^{\mathrm{op}}_b(\lambda^{\mathrm{op}}_a(c))$. -/
@[simp, grind =] theorem lambdaOpFun_mul_apply (a b c : A) :
    lambdaOpFun (a * b) c = lambdaOpFun b (lambdaOpFun a c) := by
  have h1 : (c * a) * b = lambdaOpFun b (lambdaOpFun a c) + a * b := by
    calc (c * a) * b = (lambdaOpFun a c + a) * b := by rw [← mul_eq_lambdaOpFun_add]
      _ = lambdaOpFun a c * b + a * b - b := add_mul (lambdaOpFun a c) a b
      _ = (lambdaOpFun a c * b - b) + a * b := by abel
      _ = lambdaOpFun b (lambdaOpFun a c) + a * b := rfl
  rw [lambdaOpFun_apply, ← mul_assoc, h1, add_sub_cancel_right]

/-- For every $a \in A$, `RightBrace.lambdaOpAddEquiv` $a$ is the additive automorphism
$b \mapsto b \cdot a - a$ of $(A, +)$. -/
def lambdaOpAddEquiv (a : A) : A ≃+ A where
  toFun := lambdaOpFun a; invFun := lambdaOpFun a⁻¹
  left_inv b := by rw [← lambdaOpFun_mul_apply, mul_inv_cancel, lambdaOpFun_one]
  right_inv b := by rw [← lambdaOpFun_mul_apply, inv_mul_cancel, lambdaOpFun_one]
  map_add' := lambdaOpFun_add a

theorem lambdaOpAddEquiv_def (a : A) :
    lambdaOpAddEquiv a =
      ⟨⟨lambdaOpFun a, lambdaOpFun a⁻¹,
        fun b ↦ by rw [← lambdaOpFun_mul_apply, mul_inv_cancel, lambdaOpFun_one],
        fun b ↦ by rw [← lambdaOpFun_mul_apply, inv_mul_cancel, lambdaOpFun_one]⟩,
        lambdaOpFun_add a⟩ := rfl

@[simp, grind =] theorem lambdaOpAddEquiv_apply (a b : A) :
    lambdaOpAddEquiv a b = lambdaOpFun a b := rfl

@[simp, grind =] theorem lambdaOpAddEquiv_symm_apply (a b : A) :
    (lambdaOpAddEquiv a).symm b = lambdaOpFun a⁻¹ b := rfl

/-- The group homomorphism `RightBrace.lambdaOp` sending $x \in A^{\mathrm{op}}$ to
`RightBrace.lambdaOpAddEquiv` $x.\mathrm{unop}$ in `Multiplicative (AddAut A)`. -/
def lambdaOp : Aᵐᵒᵖ →* Multiplicative (AddAut A) where
  toFun x := Multiplicative.ofAdd (lambdaOpAddEquiv x.unop)
  map_one' := by ext b; exact lambdaOpFun_one b
  map_mul' x y := by ext c; exact lambdaOpFun_mul_apply y.unop x.unop c

theorem lambdaOp_def (x : Aᵐᵒᵖ) :
    lambdaOp x = Multiplicative.ofAdd (lambdaOpAddEquiv x.unop) := rfl

@[grind =] theorem toAdd_lambdaOp (x : Aᵐᵒᵖ) : (lambdaOp x).toAdd = lambdaOpAddEquiv x.unop := rfl

@[grind =] theorem lambdaOp_apply (x : Aᵐᵒᵖ) (b : A) : lambdaOp x b = b * x.unop - x.unop := rfl

@[simp, grind =] theorem lambdaOp_op_apply (a b : A) :
    lambdaOp (MulOpposite.op a) b = b * a - a := rfl

@[grind =] theorem lambdaOp_mul_apply (x y : Aᵐᵒᵖ) (b : A) :
    lambdaOp (x * y) b = lambdaOp x (lambdaOp y b) := lambdaOpFun_mul_apply y.unop x.unop b

@[grind =] theorem lambdaOp_one_apply (b : A) : lambdaOp (1 : Aᵐᵒᵖ) b = b :=
  lambdaOpFun_one b

@[grind =] theorem lambdaOp_zero_apply (b : A) :
    lambdaOp (MulOpposite.op (0 : A)) b = b := lambdaOpFun_zero_left b

@[grind =] theorem lambdaOp_inv_self_apply (x : Aᵐᵒᵖ) (b : A) :
    lambdaOp x⁻¹ (lambdaOp x b) = b := by
  rw [← lambdaOp_mul_apply, inv_mul_cancel, lambdaOp_one_apply]

@[grind =] theorem apply_lambdaOp_inv_self (x : Aᵐᵒᵖ) (b : A) :
    lambdaOp x (lambdaOp x⁻¹ b) = b := by
  rw [← lambdaOp_mul_apply, mul_inv_cancel, lambdaOp_one_apply]

/-- In any right brace $A$, $a \cdot b = \lambda^{\mathrm{op}}_{\mathrm{op}(b)}(a) + b$. -/
theorem mul_eq_lambdaOp_add (a b : A) : a * b = lambdaOp (MulOpposite.op b) a + b :=
  mul_eq_lambdaOpFun_add a b

/-- In any right brace $A$, $a + b = \lambda^{\mathrm{op}}_{\mathrm{op}(b^{-1})}(a) \cdot b$. -/
theorem add_eq_lambdaOp_inv_mul (a b : A) : a + b = lambdaOp (MulOpposite.op b⁻¹) a * b := by
  rw [mul_eq_lambdaOp_add, MulOpposite.op_inv, apply_lambdaOp_inv_self]

/-- In any right brace $A$, $a^{-1} = -\lambda^{\mathrm{op}}_{\mathrm{op}(a^{-1})}(a)$. -/
theorem inv_eq_neg_lambdaOp_inv (a : A) : a⁻¹ = -lambdaOp (MulOpposite.op a⁻¹) a := by
  apply eq_neg_of_add_eq_zero_right; rw [← mul_eq_lambdaOp_add, mul_inv_cancel, one_eq_zero]

/-- In any right brace $A$, $\lambda^{\mathrm{op}}_{\mathrm{op}(a)}(a^{-1}) = -a$. -/
@[grind =] theorem lambdaOp_apply_inv_self (a : A) :
    lambdaOp (MulOpposite.op a) a⁻¹ = -a := by
  rw [lambdaOp_op_apply, inv_mul_cancel, one_eq_zero, zero_sub]

/-- In a trivial right brace $A$, $\lambda^{\mathrm{op}}_x(b) = b$. -/
theorem IsTrivial.lambdaOp_apply (h : IsTrivial A) (x : Aᵐᵒᵖ) (b : A) : lambdaOp x b = b := by
  rw [RightBrace.lambdaOp_apply, h b x.unop, add_sub_cancel_right]

/-- A right brace $A$ is trivial iff $\lambda^{\mathrm{op}}_x(b) = b$ for all $x, b$. -/
theorem isTrivial_iff_lambdaOp_eq_one : IsTrivial A ↔ ∀ x : Aᵐᵒᵖ, ∀ b : A, lambdaOp x b = b :=
  ⟨IsTrivial.lambdaOp_apply, fun h a b ↦ by rw [mul_eq_lambdaOp_add, h (MulOpposite.op b) a]⟩

end RightBrace

end LambdaOpAction

section RightBraceMorphisms

/-- A bundled **right brace homomorphism** between right braces $A$ and $B$. -/
@[ext]
structure RightBraceHom (A B : Type*) [RightBrace A] [RightBrace B] extends A →+ B, A →* B

/-- Reinterpret a `RightBraceHom` as an `AddMonoidHom`. -/
add_decl_doc RightBraceHom.toAddMonoidHom
/-- Reinterpret a `RightBraceHom` as a `MonoidHom`. -/
add_decl_doc RightBraceHom.toMonoidHom
namespace RightBraceHom
open scoped LeftBrace
variable {A B C D : Type*} [RightBrace A] [RightBrace B] [RightBrace C] [RightBrace D]
/-- `FunLike` instance coercing a `RightBraceHom` to a function `A → B`. -/
instance instFunLike : FunLike (RightBraceHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `RightBraceHom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (RightBraceHom A B) A B where
  map_add f := f.map_add'; map_zero f := f.map_zero'

/-- `MonoidHomClass` instance for `RightBraceHom`. -/
instance instMonoidHomClass : MonoidHomClass (RightBraceHom A B) A B where
  map_mul f := f.map_mul'; map_one f := f.map_one'

@[simp, grind =] theorem toAddMonoidHom_apply (f : RightBraceHom A B) (x : A) :
    f.toAddMonoidHom x = f x := rfl

@[simp, grind =] theorem toMonoidHom_apply (f : RightBraceHom A B) (x : A) :
    f.toMonoidHom x = f x := rfl

/-- Every right brace homomorphism $f : A \to B$ intertwines `RightBrace.lambdaOp`. -/
@[grind =] theorem map_lambdaOp (f : RightBraceHom A B) (a b : A) :
    f (RightBrace.lambdaOp (MulOpposite.op a) b) =
      RightBrace.lambdaOp (MulOpposite.op (f a)) (f b) := by
  rw [RightBrace.lambdaOp_op_apply, RightBrace.lambdaOp_op_apply, map_sub, map_mul]

variable (A) in
/-- The identity homomorphism of a right brace $A$. -/
def id : RightBraceHom A A := ⟨AddMonoidHom.id A, rfl, fun _ _ ↦ rfl⟩

variable (A) in
theorem id_def : RightBraceHom.id A = ⟨AddMonoidHom.id A, rfl, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem id_apply (a : A) : RightBraceHom.id A a = a := rfl

/-- Composition of right brace homomorphisms $g : B \to C$ and $f : A \to B$. -/
def comp (g : RightBraceHom B C) (f : RightBraceHom A B) : RightBraceHom A C where
  toFun a := g (f a); map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  map_one' := by rw [map_one, map_one]
  map_mul' a b := by rw [map_mul, map_mul]

theorem comp_def (g : RightBraceHom B C) (f : RightBraceHom A B) :
    g.comp f = ⟨g.toAddMonoidHom.comp f.toAddMonoidHom,
      by change g (f 1) = 1; rw [map_one, map_one],
      fun a b ↦ by change g (f (a * b)) = g (f a) * g (f b); rw [map_mul, map_mul]⟩ := rfl

@[simp, grind =] theorem comp_apply (g : RightBraceHom B C) (f : RightBraceHom A B) (a : A) :
    (g.comp f) a = g (f a) := rfl

@[simp, grind =] theorem comp_id (f : RightBraceHom A B) :
    f.comp (RightBraceHom.id A) = f := DFunLike.ext _ _ fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : RightBraceHom A B) :
    (RightBraceHom.id B).comp f = f := DFunLike.ext _ _ fun _ ↦ rfl

/-- Composition of right brace homomorphisms is associative. -/
theorem comp_assoc (h : RightBraceHom C D) (g : RightBraceHom B C) (f : RightBraceHom A B) :
    h.comp (g.comp f) = (h.comp g).comp f := DFunLike.ext _ _ fun _ ↦ rfl
end RightBraceHom
/-- A bundled **right brace isomorphism** between right braces $A$ and $B$. -/
structure RightBraceEquiv (A B : Type*) [RightBrace A] [RightBrace B] extends A ≃+ B, A ≃* B
/-- Reinterpret a `RightBraceEquiv` as an `AddEquiv`. -/
add_decl_doc RightBraceEquiv.toAddEquiv
/-- Reinterpret a `RightBraceEquiv` as a `MulEquiv`. -/
add_decl_doc RightBraceEquiv.toMulEquiv
namespace RightBraceEquiv
open scoped LeftBrace
variable {A B C : Type*} [RightBrace A] [RightBrace B] [RightBrace C]
/-- `EquivLike` instance for `RightBraceEquiv`. -/
instance instEquivLike : EquivLike (RightBraceEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact AddEquiv.ext (congr_fun h₁)

/-- `AddEquivClass` instance for `RightBraceEquiv`. -/
instance instAddEquivClass : AddEquivClass (RightBraceEquiv A B) A B where map_add e := e.map_add'

/-- `MulEquivClass` instance for `RightBraceEquiv`. -/
instance instMulEquivClass : MulEquivClass (RightBraceEquiv A B) A B where map_mul e := e.map_mul'

@[ext] theorem ext {e₁ e₂ : RightBraceEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toAddEquiv_apply (e : RightBraceEquiv A B) (a : A) :
    e.toAddEquiv a = e a := rfl

@[simp, grind =] theorem toMulEquiv_apply (e : RightBraceEquiv A B) (a : A) :
    e.toMulEquiv a = e a := rfl

/-- Underlying `RightBraceHom` of a right brace isomorphism. -/
def toRightBraceHom (e : RightBraceEquiv A B) : RightBraceHom A B where
  toFun := e; map_zero' := map_zero e; map_add' := map_add e
  map_one' := map_one e; map_mul' := map_mul e

theorem toRightBraceHom_def (e : RightBraceEquiv A B) :
    e.toRightBraceHom = ⟨e.toAddMonoidHom, map_one e, map_mul e⟩ := rfl

@[simp, grind =] theorem toRightBraceHom_apply (e : RightBraceEquiv A B) (a : A) :
    e.toRightBraceHom a = e a := rfl

/-- Every right brace isomorphism intertwines `RightBrace.lambdaOp`. -/
@[grind =] theorem map_lambdaOp (e : RightBraceEquiv A B) (a b : A) :
    e (RightBrace.lambdaOp (MulOpposite.op a) b) =
      RightBrace.lambdaOp (MulOpposite.op (e a)) (e b) :=
  e.toRightBraceHom.map_lambdaOp a b

variable (A) in
/-- Identity right brace isomorphism on $A$. -/
def refl : RightBraceEquiv A A := ⟨AddEquiv.refl A, fun _ _ ↦ rfl⟩

variable (A) in
theorem refl_def : RightBraceEquiv.refl A = ⟨AddEquiv.refl A, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem refl_apply (a : A) : RightBraceEquiv.refl A a = a := rfl

/-- Inverse of a right brace isomorphism $e : A \simeq B$. -/
def symm (e : RightBraceEquiv A B) : RightBraceEquiv B A :=
  ⟨e.toAddEquiv.symm, e.toMulEquiv.symm.map_mul'⟩

theorem symm_def (e : RightBraceEquiv A B) :
    e.symm = ⟨e.toAddEquiv.symm, e.toMulEquiv.symm.map_mul'⟩ := rfl

@[simp, grind =] theorem toAddEquiv_symm_apply (e : RightBraceEquiv A B) (b : B) :
    e.toAddEquiv.symm b = e.symm b := rfl

@[grind =] theorem toMulEquiv_symm_apply (e : RightBraceEquiv A B) (b : B) :
    e.toMulEquiv.symm b = e.symm b := rfl

@[simp, grind =] theorem apply_symm_apply (e : RightBraceEquiv A B) (b : B) :
    e (e.symm b) = b := e.toAddEquiv.apply_symm_apply b

@[simp, grind =] theorem symm_apply_apply (e : RightBraceEquiv A B) (a : A) :
    e.symm (e a) = a := e.toAddEquiv.symm_apply_apply a

@[simp, grind =] theorem symm_symm (e : RightBraceEquiv A B) :
    e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of right brace isomorphisms $e_1 : A \simeq B$ and $e_2 : B \simeq C$. -/
def trans (e₁ : RightBraceEquiv A B) (e₂ : RightBraceEquiv B C) : RightBraceEquiv A C :=
  ⟨e₁.toAddEquiv.trans e₂.toAddEquiv, (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'⟩

theorem trans_def (e₁ : RightBraceEquiv A B) (e₂ : RightBraceEquiv B C) :
    e₁.trans e₂ = ⟨e₁.toAddEquiv.trans e₂.toAddEquiv,
      (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'⟩ := rfl

@[simp, grind =] theorem trans_apply (e₁ : RightBraceEquiv A B) (e₂ : RightBraceEquiv B C)
    (a : A) : (e₁.trans e₂) a = e₂ (e₁ a) := rfl

@[simp, grind =] theorem trans_symm_apply (e₁ : RightBraceEquiv A B) (e₂ : RightBraceEquiv B C)
    (c : C) : (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl
end RightBraceEquiv

end RightBraceMorphisms

end YangBaxter

section OppositeCorrespondence

/-- Extensionality for `LeftBrace` structures on $A$. -/
@[ext] theorem LeftBrace.ext {A : Type*} ⦃L₁ L₂ : LeftBrace A⦄
    (hadd : (fun a b : A ↦ @HAdd.hAdd A A A (@instHAdd A L₁.toAdd) a b) =
      (fun a b : A ↦ @HAdd.hAdd A A A (@instHAdd A L₂.toAdd) a b))
    (hmul : (fun a b : A ↦ @HMul.hMul A A A (@instHMul A L₁.toMul) a b) =
      (fun a b : A ↦ @HMul.hMul A A A (@instHMul A L₂.toMul) a b)) : L₁ = L₂ := by
  have h1 := AddCommGroup.ext hadd; have h2 := Group.ext hmul; cases L₁; cases L₂; congr

/-- Extensionality for `YangBaxter.RightBrace` structures on $A$. -/
@[ext] theorem YangBaxter.RightBrace.ext {A : Type*} ⦃R₁ R₂ : YangBaxter.RightBrace A⦄
    (hadd : (fun a b : A ↦ @HAdd.hAdd A A A (@instHAdd A R₁.toAdd) a b) =
      (fun a b : A ↦ @HAdd.hAdd A A A (@instHAdd A R₂.toAdd) a b))
    (hmul : (fun a b : A ↦ @HMul.hMul A A A (@instHMul A R₁.toMul) a b) =
      (fun a b : A ↦ @HMul.hMul A A A (@instHMul A R₂.toMul) a b)) : R₁ = R₂ := by
  have h1 := AddCommGroup.ext hadd; have h2 := Group.ext hmul; cases R₁; cases R₂; congr

/-- The multiplicative opposite $A^{\mathrm{op}}$ of a left brace $A$ carries a canonical right
brace structure. -/
@[instance_reducible]
def LeftBrace.toRightBraceMulOpposite {A : Type*} (h : LeftBrace A) : YangBaxter.RightBrace Aᵐᵒᵖ
    where
  toAddCommGroup := @MulOpposite.instAddCommGroup A h.toAddCommGroup
  toGroup := @MulOpposite.instGroup A h.toGroup
  add_mul_add_self a b c := MulOpposite.unop_injective (h.mul_add_add_self c.unop a.unop b.unop)

/-- The multiplicative opposite $A^{\mathrm{op}}$ of a right brace $A$ carries a canonical left
brace structure. -/
@[instance_reducible]
def YangBaxter.RightBrace.toLeftBraceMulOpposite {A : Type*} (h : YangBaxter.RightBrace A) :
    LeftBrace Aᵐᵒᵖ where
  toAddCommGroup := @MulOpposite.instAddCommGroup A h.toAddCommGroup
  toGroup := @MulOpposite.instGroup A h.toGroup
  mul_add_add_self a b c := MulOpposite.unop_injective (h.add_mul_add_self b.unop c.unop a.unop)

/-- Pull back a `Group` structure from $A^{\mathrm{op}}$ to $A$ with reversed multiplication. -/
@[instance_reducible]
def MulOpposite.groupPullback {A : Type*} (G : Group Aᵐᵒᵖ) : Group A where
  one := (1 : Aᵐᵒᵖ).unop; mul a b := (MulOpposite.op b * MulOpposite.op a).unop
  inv a := (MulOpposite.op a)⁻¹.unop
  mul_assoc a b c := congrArg MulOpposite.unop
    (mul_assoc (MulOpposite.op c) (MulOpposite.op b) (MulOpposite.op a)).symm
  one_mul a := by
    change (MulOpposite.op a * MulOpposite.op (1 : Aᵐᵒᵖ).unop).unop = a
    rw [MulOpposite.op_unop, mul_one, MulOpposite.unop_op]
  mul_one a := by
    change (MulOpposite.op (1 : Aᵐᵒᵖ).unop * MulOpposite.op a).unop = a
    rw [MulOpposite.op_unop, one_mul, MulOpposite.unop_op]
  inv_mul_cancel a := by
    change (MulOpposite.op a * MulOpposite.op (MulOpposite.op a)⁻¹.unop).unop = (1 : Aᵐᵒᵖ).unop
    rw [MulOpposite.op_unop, mul_inv_cancel]

/-- Canonical bijection between left brace structures on $A$ and right brace structures on
$A^{\mathrm{op}}$. -/
def LeftBrace.equivRightBraceMulOpposite (A : Type*) :
    LeftBrace A ≃ YangBaxter.RightBrace Aᵐᵒᵖ where
  toFun := toRightBraceMulOpposite
  invFun R :=
    { toAddCommGroup := @Equiv.addCommGroup A Aᵐᵒᵖ MulOpposite.opEquiv R.toAddCommGroup
      toGroup := MulOpposite.groupPullback R.toGroup
      mul_add_add_self := fun a b c ↦ congrArg MulOpposite.unop
        (R.add_mul_add_self (MulOpposite.op b) (MulOpposite.op c) (MulOpposite.op a)) }
  left_inv _ := LeftBrace.ext rfl rfl; right_inv _ := YangBaxter.RightBrace.ext rfl rfl

@[simp, grind =] theorem LeftBrace.equivRightBraceMulOpposite_apply {A : Type*} (L : LeftBrace A) :
    LeftBrace.equivRightBraceMulOpposite A L = LeftBrace.toRightBraceMulOpposite L := rfl

/-- Fixed-group opposite characterization: for $(A, +)$ and $(A, \cdot)$,
the left brace law on $A$ holds iff the right brace law holds on $A^{\mathrm{op}}$. -/
theorem LeftBrace.mul_add_add_self_iff_mulOpposite (A : Type*) [AddCommGroup A] [Group A] :
    (∀ a b c : A, a * (b + c) + a = a * b + a * c) ↔
      (∀ a b c : Aᵐᵒᵖ, (a + b) * c + c = a * c + b * c) :=
  ⟨fun h a b c ↦ MulOpposite.unop_injective (h c.unop a.unop b.unop),
    fun h a b c ↦ congrArg MulOpposite.unop
      (h (MulOpposite.op b) (MulOpposite.op c) (MulOpposite.op a))⟩

/-- Canonical bijection between right brace structures on $A$ and left brace structures on
$A^{\mathrm{op}}$. -/
def YangBaxter.RightBrace.equivLeftBraceMulOpposite (A : Type*) :
    YangBaxter.RightBrace A ≃ LeftBrace Aᵐᵒᵖ where
  toFun := toLeftBraceMulOpposite
  invFun L :=
    { toAddCommGroup := @Equiv.addCommGroup A Aᵐᵒᵖ MulOpposite.opEquiv L.toAddCommGroup
      toGroup := MulOpposite.groupPullback L.toGroup
      add_mul_add_self := fun a b c ↦ congrArg MulOpposite.unop
        (L.mul_add_add_self (MulOpposite.op c) (MulOpposite.op a) (MulOpposite.op b)) }
  left_inv _ := YangBaxter.RightBrace.ext rfl rfl; right_inv _ := LeftBrace.ext rfl rfl

@[simp, grind =] theorem YangBaxter.RightBrace.equivLeftBraceMulOpposite_apply {A : Type*}
    (R : YangBaxter.RightBrace A) :
    YangBaxter.RightBrace.equivLeftBraceMulOpposite A R =
      YangBaxter.RightBrace.toLeftBraceMulOpposite R := rfl
end OppositeCorrespondence

section TwoSidedBraces
namespace YangBaxter
/-- A **two-sided brace** is a left brace $A$ additionally satisfying
$(a + b) \cdot c + c = a \cdot c + b \cdot c$ for all $a, b, c \in A$. -/
class TwoSidedBrace (A : Type*) extends LeftBrace A where
  /-- The right brace compatibility law $(a + b) \cdot c + c = a \cdot c + b \cdot c$. -/
  add_mul_add_self : ∀ a b c : A, (a + b) * c + c = a * c + b * c
namespace TwoSidedBrace
/-- Every two-sided brace inherits a canonical `YangBaxter.RightBrace` structure. -/
instance (priority := 100) toRightBrace {A : Type*} [h : TwoSidedBrace A] : RightBrace A where
  toAddCommGroup := h.toAddCommGroup; toGroup := h.toGroup; add_mul_add_self := h.add_mul_add_self

/-- Any left brace whose multiplicative group is commutative is a two-sided brace. -/
@[instance_reducible]
def ofLeftBraceOfCommGroup {A : Type*} [LeftBrace A] [IsMulCommutative A] : TwoSidedBrace A where
  add_mul_add_self a b c := by
    rw [mul_comm' (a + b) c, mul_comm' a c, mul_comm' b c]; exact LeftBrace.mul_add_add_self c a b

/-- Any left brace satisfying `∀ a b : A, a * b = b * a` is a two-sided brace. -/
@[instance_reducible]
def ofLeftBraceOfMulComm {A : Type*} [LeftBrace A] (hcomm : ∀ a b : A, a * b = b * a) :
    TwoSidedBrace A where
  add_mul_add_self a b c := by
    rw [hcomm (a + b) c, hcomm a c, hcomm b c]; exact LeftBrace.mul_add_add_self c a b

/-- Any right brace whose multiplicative group is commutative is a two-sided brace. -/
@[instance_reducible]
def ofRightBraceOfCommGroup {A : Type*} [RightBrace A] [IsMulCommutative A] : TwoSidedBrace A where
  mul_add_add_self a b c := by
    rw [mul_comm' a (b + c), mul_comm' a b, mul_comm' a c]; exact RightBrace.add_mul_add_self b c a
  add_mul_add_self := RightBrace.add_mul_add_self

/-- Any right brace satisfying `∀ a b : A, a * b = b * a` is a two-sided brace. -/
@[instance_reducible]
def ofRightBraceOfMulComm {A : Type*} [RightBrace A] (hcomm : ∀ a b : A, a * b = b * a) :
    TwoSidedBrace A where
  mul_add_add_self a b c := by
    rw [hcomm a (b + c), hcomm a b, hcomm a c]; exact RightBrace.add_mul_add_self b c a
  add_mul_add_self := RightBrace.add_mul_add_self
end TwoSidedBrace
end YangBaxter
/-- Every trivial left brace `TrivialLeftBrace` $G$ is a two-sided brace. -/
instance TrivialLeftBrace.instTwoSidedBrace {G : Type*} [AddCommGroup G] :
    YangBaxter.TwoSidedBrace (TrivialLeftBrace G) :=
  YangBaxter.TwoSidedBrace.ofLeftBraceOfMulComm fun a b ↦ ext (add_comm a.toAdd b.toAdd)
end TwoSidedBraces

section RingMultiplication

private theorem ring_sub_eq_of_eq {B : Type*} (g1 : AddCommGroup B) [g0 : AddCommGroup B]
    (m1 : Mul B) (ring : B → B → B) (hadd : g1 = g0)
    (hmul : ∀ a b : B, @HMul.hMul B B B (@instHMul B m1) a b = a + b + ring a b) (a b : B) :
    @Sub.sub B g1.toSub (@Sub.sub B g1.toSub
      (@HMul.hMul B B B (@instHMul B m1) a b) a) b = ring a b := by
  have hsub : ∀ x y : B, @Sub.sub B g1.toSub x y = x - y := fun x y ↦
    congrFun (congrFun (congrArg (fun g : AddCommGroup B ↦ @Sub.sub B g.toSub) hadd) x) y
  rw [hsub, hsub, hmul]; abel

namespace LeftBrace

variable {A : Type*} [LeftBrace A]

/-- The **ring multiplication** $a * b := a \cdot b - a - b$ associated to a left brace $A$. -/
def ringMul (a b : A) : A := a * b - a - b

theorem ringMul_def (a b : A) : ringMul a b = a * b - a - b := rfl

@[simp, grind =] theorem ringMul_apply (a b : A) : ringMul a b = a * b - a - b := rfl

/-- In any left brace $A$, $a \cdot b = a + b + a * b$. -/
theorem mul_eq_add_add_ringMul (a b : A) : a * b = a + b + ringMul a b := by
  rw [ringMul_apply]; abel

/-- In any left brace $A$, $a * (b + c) = a * b + a * c$. -/
theorem ringMul_add_right (a b c : A) : ringMul a (b + c) = ringMul a b + ringMul a c := by
  rw [ringMul_apply, mul_add, ringMul_apply, ringMul_apply]; abel

/-- Circle-associativity identity $(a + b + a * b) * c = a * c + b * c + a * (b * c)$ for
`LeftBrace.ringMul`. -/
theorem ringMul_circle_left (a b c : A) :
    ringMul (a + b + ringMul a b) c = ringMul a c + ringMul b c + ringMul a (ringMul b c) := by
  have h1 : a + b + ringMul a b = a * b := (mul_eq_add_add_ringMul a b).symm
  have h2 : a * (b * c) = (a * b) * c := (mul_assoc a b c).symm
  have h3 : a * (b * c) = a * (b + c + ringMul b c) := by rw [mul_eq_add_add_ringMul b c]
  rw [h1, ringMul_apply, ← h2, h3, mul_add, mul_add]; simp only [ringMul_apply]; abel

/-- For every $a$ in a left brace $A$, the map $x \mapsto a * x + x$ is bijective. -/
theorem bijective_ringMul_add (a : A) : Function.Bijective (fun x : A ↦ ringMul a x + x) := by
  have hfun : (fun x : A ↦ ringMul a x + x) = fun x ↦ lambda a x := by
    ext x; rw [ringMul_apply, lambda_apply]; abel
  rw [hfun]; exact (lambdaAddEquiv a).bijective

variable {B : Type*} [AddCommGroup B]

/-- Predicate that `ring : B → B → B` on $(B, +)$ yields a `LeftBrace` with circle
multiplication $a \circ b = a + b + \mathrm{ring}(a, b)$. -/
def IsLeftBraceCircle (ring : B → B → B) : Prop :=
  ∃ inst : LeftBrace B,
    inst.toAddCommGroup = ‹AddCommGroup B› ∧
      ∀ a b : B, @HMul.hMul B B B (@instHMul B inst.toMul) a b = a + b + ring a b

theorem isLeftBraceCircle_def (ring : B → B → B) :
    IsLeftBraceCircle ring =
      (∃ inst : LeftBrace B,
        inst.toAddCommGroup = ‹AddCommGroup B› ∧
          ∀ a b : B, @HMul.hMul B B B (@instHMul B inst.toMul) a b = a + b + ring a b) := rfl

@[simp, grind =] theorem isLeftBraceCircle_iff (ring : B → B → B) :
    IsLeftBraceCircle ring ↔
      ∃ inst : LeftBrace B,
        inst.toAddCommGroup = ‹AddCommGroup B› ∧
          ∀ a b : B, @HMul.hMul B B B (@instHMul B inst.toMul) a b = a + b + ring a b := Iff.rfl

/-- Construct a `LeftBrace` structure on $(B, +)$ with circle multiplication
$a \circ b = a + b + \mathrm{ring}(a, b)$ from the three ring-multiplication axioms. -/
@[instance_reducible]
noncomputable def ofCircle (ring : B → B → B)
    (hbij : ∀ a : B, Function.Bijective (fun x : B ↦ ring a x + x))
    (hadd : ∀ a b c : B, ring a (b + c) = ring a b + ring a c)
    (hassoc : ∀ a b c : B,
      ring (a + b + ring a b) c = ring a c + ring b c + ring a (ring b c)) : LeftBrace B :=
  have hzR : ∀ a : B, ring a 0 = 0 := fun a ↦
    (add_right_inj (ring a 0)).mp (by have h := hadd a 0 0; rw [add_zero] at h ⊢; exact h.symm)
  have hzL : ∀ c : B, ring 0 c = 0 := fun c ↦ by
    have h := hassoc 0 0 c; rw [add_zero, hzR 0, add_zero] at h
    have hs : ring 0 (ring 0 c) + ring 0 c = 0 := (add_right_inj (ring 0 c)).mp (by
      calc ring 0 c + (ring 0 (ring 0 c) + ring 0 c) =
            ring 0 c + ring 0 c + ring 0 (ring 0 c) := by abel
        _ = ring 0 c + 0 := by rw [← h, add_zero])
    exact (hbij 0).1 (by dsimp only; rw [hs, hzR 0, add_zero])
  let e : ∀ a : B, B ≃ B := fun a ↦ Equiv.ofBijective (fun x ↦ ring a x + x) (hbij a)
  let rinv : B → B := fun a ↦ (e a).symm (-a)
  have hmul_rinv : ∀ a : B, a + rinv a + ring a (rinv a) = 0 := fun a ↦ by
    have he : ring a (rinv a) + rinv a = -a := (e a).apply_symm_apply (-a)
    calc a + rinv a + ring a (rinv a) = a + (ring a (rinv a) + rinv a) := by abel
      _ = 0 := by rw [he, add_neg_cancel]
  have hmul_assoc : ∀ a b c : B,
      (a + b + ring a b) + c + ring (a + b + ring a b) c =
        a + (b + c + ring b c) + ring a (b + c + ring b c) := fun a b c ↦ by
    rw [hassoc, hadd, hadd]; abel
  { toAddCommGroup := ‹AddCommGroup B›, one := 0, mul := fun a b ↦ a + b + ring a b, inv := rinv
    mul_assoc := hmul_assoc
    one_mul := fun a ↦ by change 0 + a + ring 0 a = a; rw [hzL, zero_add, add_zero]
    mul_one := fun a ↦ by change a + 0 + ring a 0 = a; rw [hzR, add_zero, add_zero]
    inv_mul_cancel := fun a ↦ by
      have h1 := hmul_rinv a; have h2 := hmul_rinv (rinv a)
      have ha : a = rinv (rinv a) := calc
        a = a + 0 + ring a 0 := by rw [hzR, add_zero, add_zero]
        _ = a + (rinv a + rinv (rinv a) + ring (rinv a) (rinv (rinv a))) +
              ring a (rinv a + rinv (rinv a) + ring (rinv a) (rinv (rinv a))) := by rw [h2]
        _ = (a + rinv a + ring a (rinv a)) + rinv (rinv a) +
              ring (a + rinv a + ring a (rinv a)) (rinv (rinv a)) := (hmul_assoc a _ _).symm
        _ = rinv (rinv a) := by rw [h1, zero_add, hzL, add_zero]
      change rinv a + a + ring (rinv a) a = 0
      conv_lhs => rhs; rhs; rw [ha]
      conv_lhs => lhs; rhs; rw [ha]
      exact h2
    mul_add_add_self := fun a b c ↦ by
      change a + (b + c) + ring a (b + c) + a = (a + b + ring a b) + (a + c + ring a c)
      rw [hadd]; abel }

/-- Characterization of left braces via ring multiplication. -/
theorem isLeftBrace_circle_iff (ring : B → B → B) :
    IsLeftBraceCircle ring ↔
      (∀ a : B, Function.Bijective (fun x : B ↦ ring a x + x)) ∧
      (∀ a b c : B, ring a (b + c) = ring a b + ring a c) ∧
      (∀ a b c : B, ring (a + b + ring a b) c = ring a c + ring b c + ring a (ring b c)) := by
  constructor
  · rintro ⟨inst, hadd_inst, hmul⟩
    have h1 : ∀ a b : B, @HAdd.hAdd B B B (@instHAdd B inst.toAdd) a b = a + b := fun a b ↦
      congrFun (congrFun (congrArg (fun g : AddCommGroup B ↦
        @HAdd.hAdd B B B (@instHAdd B g.toAdd)) hadd_inst) a) b
    have hring : ∀ a b : B, @ringMul B inst a b = ring a b :=
      ring_sub_eq_of_eq inst.toAddCommGroup inst.toMul ring hadd_inst hmul
    refine ⟨fun a ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · have hb := @bijective_ringMul_add B inst a
      convert hb using 1; ext x; rw [h1, hring]
    · simpa only [h1, hring] using @ringMul_add_right B inst a b c
    · simpa only [h1, hring] using @ringMul_circle_left B inst a b c
  · rintro ⟨hbij, hadd, hassoc⟩
    exact ⟨ofCircle ring hbij hadd hassoc, rfl, fun _ _ ↦ rfl⟩
end LeftBrace

namespace YangBaxter.RightBrace
variable {A : Type*} [RightBrace A]
/-- The **ring multiplication** $a * b := a \cdot b - a - b$ associated to a right brace $A$. -/
def ringMul (a b : A) : A := a * b - a - b

theorem ringMul_def (a b : A) : ringMul a b = a * b - a - b := rfl

@[simp, grind =] theorem ringMul_apply (a b : A) : ringMul a b = a * b - a - b := rfl

/-- In any right brace $A$, $a \cdot b = a + b + a * b$. -/
theorem mul_eq_add_add_ringMul (a b : A) : a * b = a + b + ringMul a b := by
  rw [ringMul_apply]; abel

/-- In any right brace $A$, $(a + b) * c = a * c + b * c$. -/
theorem ringMul_add_left (a b c : A) : ringMul (a + b) c = ringMul a c + ringMul b c := by
  rw [ringMul_apply, add_mul, ringMul_apply, ringMul_apply]; abel

/-- Circle-associativity identity $a * (b + c + b * c) = a * b + a * c + (a * b) * c$ for
`RightBrace.ringMul`. -/
theorem ringMul_circle_right (a b c : A) :
    ringMul a (b + c + ringMul b c) = ringMul a b + ringMul a c + ringMul (ringMul a b) c := by
  have h1 : b + c + ringMul b c = b * c := (mul_eq_add_add_ringMul b c).symm
  have h2 : (a * b) * c = a * (b * c) := mul_assoc a b c
  have h3 : (a * b) * c = (a + b + ringMul a b) * c := by rw [mul_eq_add_add_ringMul a b]
  rw [h1, ringMul_apply, ← h2, h3, add_mul, add_mul]; simp only [ringMul_apply]; abel

/-- For every $a$ in a right brace $A$, the map $x \mapsto x * a + x$ is bijective. -/
theorem bijective_ringMul_add (a : A) : Function.Bijective (fun x : A ↦ ringMul x a + x) := by
  have hfun : (fun x : A ↦ ringMul x a + x) = fun x ↦ lambdaOpFun a x := by
    ext x; rw [ringMul_apply, lambdaOpFun_apply]; abel
  rw [hfun]; exact (lambdaOpAddEquiv a).bijective
variable {B : Type*} [AddCommGroup B]
/-- Predicate that `ring : B → B → B` on $(B, +)$ yields a `YangBaxter.RightBrace` with circle
multiplication $a \circ b = a + b + \mathrm{ring}(a, b)$. -/
def IsRightBraceCircle (ring : B → B → B) : Prop :=
  ∃ inst : RightBrace B,
    inst.toAddCommGroup = ‹AddCommGroup B› ∧
      ∀ a b : B, @HMul.hMul B B B (@instHMul B inst.toMul) a b = a + b + ring a b

theorem isRightBraceCircle_def (ring : B → B → B) :
    IsRightBraceCircle ring =
      (∃ inst : RightBrace B,
        inst.toAddCommGroup = ‹AddCommGroup B› ∧
          ∀ a b : B, @HMul.hMul B B B (@instHMul B inst.toMul) a b = a + b + ring a b) := rfl

@[simp, grind =] theorem isRightBraceCircle_iff (ring : B → B → B) :
    IsRightBraceCircle ring ↔
      ∃ inst : RightBrace B,
        inst.toAddCommGroup = ‹AddCommGroup B› ∧
          ∀ a b : B, @HMul.hMul B B B (@instHMul B inst.toMul) a b = a + b + ring a b := Iff.rfl

/-- Construct a `YangBaxter.RightBrace` structure on $(B, +)$ with circle multiplication
$a \circ b = a + b + \mathrm{ring}(a, b)$ from the three ring-multiplication axioms. -/
@[instance_reducible]
noncomputable def ofCircle (ring : B → B → B)
    (hbij : ∀ a : B, Function.Bijective (fun x : B ↦ ring x a + x))
    (hadd : ∀ a b c : B, ring (a + b) c = ring a c + ring b c)
    (hassoc : ∀ a b c : B,
      ring a (b + c + ring b c) = ring a b + ring a c + ring (ring a b) c) : RightBrace B :=
  have hzL : ∀ c : B, ring 0 c = 0 := fun c ↦
    (add_right_inj (ring 0 c)).mp (by have h := hadd 0 0 c; rw [add_zero] at h ⊢; exact h.symm)
  have hzR : ∀ a : B, ring a 0 = 0 := fun a ↦ by
    have h := hassoc a 0 0; rw [add_zero, hzL 0, add_zero] at h
    have hs : ring (ring a 0) 0 + ring a 0 = 0 := (add_right_inj (ring a 0)).mp (by
      calc ring a 0 + (ring (ring a 0) 0 + ring a 0) =
            ring a 0 + ring a 0 + ring (ring a 0) 0 := by abel
        _ = ring a 0 + 0 := by rw [← h, add_zero])
    exact (hbij 0).1 (by dsimp only; rw [hs, hzL 0, add_zero])
  let e : ∀ a : B, B ≃ B := fun a ↦ Equiv.ofBijective (fun x ↦ ring x a + x) (hbij a)
  { toAddCommGroup := ‹AddCommGroup B›, one := 0, mul := fun a b ↦ a + b + ring a b
    inv := fun a ↦ (e a).symm (-a)
    mul_assoc := fun a b c ↦ by
      change (a + b + ring a b) + c + ring (a + b + ring a b) c =
        a + (b + c + ring b c) + ring a (b + c + ring b c)
      rw [hassoc, hadd, hadd]; abel
    one_mul := fun a ↦ by change 0 + a + ring 0 a = a; rw [hzL, zero_add, add_zero]
    mul_one := fun a ↦ by change a + 0 + ring a 0 = a; rw [hzR, add_zero, add_zero]
    inv_mul_cancel := fun a ↦ by
      have he : ring ((e a).symm (-a)) a + (e a).symm (-a) = -a := (e a).apply_symm_apply (-a)
      change (e a).symm (-a) + a + ring ((e a).symm (-a)) a = 0
      calc (e a).symm (-a) + a + ring ((e a).symm (-a)) a =
            (ring ((e a).symm (-a)) a + (e a).symm (-a)) + a := by abel
        _ = 0 := by rw [he, neg_add_cancel]
    add_mul_add_self := fun a b c ↦ by
      change (a + b) + c + ring (a + b) c + c = (a + c + ring a c) + (b + c + ring b c)
      rw [hadd]; abel }

/-- Characterization of right braces via ring multiplication. -/
theorem isRightBrace_circle_iff (ring : B → B → B) :
    IsRightBraceCircle ring ↔
      (∀ a : B, Function.Bijective (fun x : B ↦ ring x a + x)) ∧
      (∀ a b c : B, ring (a + b) c = ring a c + ring b c) ∧
      (∀ a b c : B, ring a (b + c + ring b c) = ring a b + ring a c + ring (ring a b) c) := by
  constructor
  · rintro ⟨inst, hadd_inst, hmul⟩
    have h1 : ∀ a b : B, @HAdd.hAdd B B B (@instHAdd B inst.toAdd) a b = a + b := fun a b ↦
      congrFun (congrFun (congrArg (fun g : AddCommGroup B ↦
        @HAdd.hAdd B B B (@instHAdd B g.toAdd)) hadd_inst) a) b
    have hring : ∀ a b : B, @ringMul B inst a b = ring a b :=
      ring_sub_eq_of_eq inst.toAddCommGroup inst.toMul ring hadd_inst hmul
    refine ⟨fun a ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · have hb := @bijective_ringMul_add B inst a
      convert hb using 1; ext x; rw [h1, hring]
    · simpa only [h1, hring] using @ringMul_add_left B inst a b c
    · simpa only [h1, hring] using @ringMul_circle_right B inst a b c
  · rintro ⟨hbij, hadd, hassoc⟩
    exact ⟨ofCircle ring hbij hadd hassoc, rfl, fun _ _ ↦ rfl⟩
end YangBaxter.RightBrace

end RingMultiplication

section Witnesses

namespace YangBaxter

/-- `ZMod4LeftBrace` is a nontrivial two-sided brace. -/
instance instTwoSidedBraceZMod4LeftBrace : TwoSidedBrace ZMod4LeftBrace :=
  TwoSidedBrace.ofLeftBraceOfMulComm (by decide)

/-- Carrier type for the non-two-sided dihedral left brace of order $6$ on
$(\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ with circle multiplication
$(a, \varepsilon) \cdot (b, \delta) =
(a + (\text{if } \varepsilon = 0 \text{ then } b \text{ else } -b),\, \varepsilon + \delta)$. -/
structure Dihedral6LeftBrace where
  /-- Construct an element of `Dihedral6LeftBrace` from coordinates in `ZMod 3` and `ZMod 2`. -/
  mk ::
  /-- First coordinate in `ZMod 3`. -/
  fst : ZMod 3
  /-- Second coordinate in `ZMod 2`. -/
  snd : ZMod 2
  deriving DecidableEq

namespace Dihedral6LeftBrace
@[ext] theorem ext {x y : Dihedral6LeftBrace} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := by cases x; cases y; cases h1; cases h2; rfl

/-- Equivalence between `Dihedral6LeftBrace` and `ZMod 3 × ZMod 2`. -/
def equiv : Dihedral6LeftBrace ≃ ZMod 3 × ZMod 2 :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ mk p.1 p.2, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem equiv_def :
    equiv = ⟨fun x ↦ (x.fst, x.snd), fun p ↦ mk p.1 p.2, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : Dihedral6LeftBrace) : equiv x = (x.fst, x.snd) := rfl

@[simp, grind =] theorem equiv_symm_apply (p : ZMod 3 × ZMod 2) :
    equiv.symm p = mk p.1 p.2 := rfl

/-- `Fintype` instance for `Dihedral6LeftBrace` induced by `Dihedral6LeftBrace.equiv`. -/
instance instFintype : Fintype Dihedral6LeftBrace := Fintype.ofEquiv (ZMod 3 × ZMod 2) equiv.symm

/-- `Nontrivial` instance for `Dihedral6LeftBrace`. -/
instance instNontrivial : Nontrivial Dihedral6LeftBrace := ⟨⟨mk 0 0, mk 0 1, by decide⟩⟩

/-- Sign action of `ZMod 2` on `ZMod 3` used in `Dihedral6LeftBrace`. -/
def signAct (ε : ZMod 2) (b : ZMod 3) : ZMod 3 := if ε = 0 then b else -b

private theorem signAct_add (ε : ZMod 2) (b c : ZMod 3) :
    signAct ε (b + c) = signAct ε b + signAct ε c := by revert ε b c; decide

private theorem signAct_comp (ε δ : ZMod 2) (c : ZMod 3) :
    signAct ε (signAct δ c) = signAct (ε + δ) c := by revert ε δ c; decide

private theorem signAct_zero_arg (ε : ZMod 2) : signAct ε 0 = 0 := by revert ε; decide

/-- Componentwise additive commutative group structure on `Dihedral6LeftBrace`. -/
instance instAddCommGroup : AddCommGroup Dihedral6LeftBrace where
  zero := mk 0 0; add x y := mk (x.fst + y.fst) (x.snd + y.snd); neg x := mk (-x.fst) (-x.snd)
  sub x y := mk (x.fst - y.fst) (x.snd - y.snd)
  nsmul n x := mk (n • x.fst) (n • x.snd); zsmul n x := mk (n • x.fst) (n • x.snd)
  add_assoc x y z := ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := ext (add_zero x.fst) (add_zero x.snd)
  neg_add_cancel x := ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd)
  nsmul_zero x := ext (zero_nsmul x.fst) (zero_nsmul x.snd)
  nsmul_succ n x := ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  zsmul_zero' x := ext (zero_zsmul x.fst) (zero_zsmul x.snd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  add_comm x y := ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

/-- Multiplicative dihedral group structure of order $6$ on `Dihedral6LeftBrace`. -/
instance instGroup : Group Dihedral6LeftBrace where
  one := mk 0 0; mul x y := mk (x.fst + signAct x.snd y.fst) (x.snd + y.snd)
  inv x := mk (-signAct x.snd x.fst) (-x.snd)
  mul_assoc x y z := ext (by
    change (x.fst + signAct x.snd y.fst) + signAct (x.snd + y.snd) z.fst =
      x.fst + signAct x.snd (y.fst + signAct y.snd z.fst)
    rw [signAct_add, signAct_comp, add_assoc]) (add_assoc x.snd y.snd z.snd)
  one_mul x := ext (by change 0 + signAct 0 x.fst = x.fst; simp [signAct]) (zero_add x.snd)
  mul_one x := ext (by
    change x.fst + signAct x.snd 0 = x.fst; rw [signAct_zero_arg, add_zero]) (add_zero x.snd)
  inv_mul_cancel x := ext (by
    change -signAct x.snd x.fst + signAct (-x.snd) x.fst = 0
    have h2 : ∀ ε : ZMod 2, -ε = ε := by decide
    rw [h2 x.snd, neg_add_cancel]) (neg_add_cancel x.snd)

/-- `Dihedral6LeftBrace` is a genuine left brace of order $6$. -/
instance instLeftBrace : LeftBrace Dihedral6LeftBrace where
  mul_add_add_self x y z := ext (by
    change (x.fst + signAct x.snd (y.fst + z.fst)) + x.fst =
      (x.fst + signAct x.snd y.fst) + (x.fst + signAct x.snd z.fst)
    rw [signAct_add]; abel) (by
    change (x.snd + (y.snd + z.snd)) + x.snd = (x.snd + y.snd) + (x.snd + z.snd); abel)

@[simp, grind =] theorem fst_zero : (0 : Dihedral6LeftBrace).fst = 0 := rfl

@[simp, grind =] theorem snd_zero : (0 : Dihedral6LeftBrace).snd = 0 := rfl

@[simp, grind =] theorem fst_add (x y : Dihedral6LeftBrace) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem snd_add (x y : Dihedral6LeftBrace) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem fst_neg (x : Dihedral6LeftBrace) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem snd_neg (x : Dihedral6LeftBrace) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem fst_sub (x y : Dihedral6LeftBrace) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem snd_sub (x y : Dihedral6LeftBrace) : (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem fst_mul (x y : Dihedral6LeftBrace) :
    (x * y).fst = x.fst + (if x.snd = 0 then y.fst else -y.fst) := rfl

@[simp, grind =] theorem snd_mul (x y : Dihedral6LeftBrace) : (x * y).snd = x.snd + y.snd := rfl

/-- `Dihedral6LeftBrace` fails the right brace distributivity law. -/
theorem not_rightBrace_law :
    ¬ ∀ a b c : Dihedral6LeftBrace, (a + b) * c + c = a * c + b * c := by
  intro h; have h0 := congrArg fst (h (mk 0 1) (mk 0 1) (mk 1 0)); revert h0; decide

/-- No `TwoSidedBrace` structure on `Dihedral6LeftBrace` extends `instLeftBrace`. -/
theorem not_twoSidedBrace_of_leftBrace :
    ∀ inst : TwoSidedBrace Dihedral6LeftBrace, inst.toLeftBrace ≠ instLeftBrace := by
  intro inst heq; apply not_rightBrace_law; intro a b c
  have h1 : ∀ x y : Dihedral6LeftBrace,
      @HAdd.hAdd Dihedral6LeftBrace Dihedral6LeftBrace Dihedral6LeftBrace
        (@instHAdd Dihedral6LeftBrace inst.toAdd) x y = x + y := fun x y ↦ by rw [heq]
  have h2 : ∀ x y : Dihedral6LeftBrace,
      @HMul.hMul Dihedral6LeftBrace Dihedral6LeftBrace Dihedral6LeftBrace
        (@instHMul Dihedral6LeftBrace inst.toMul) x y = x * y := fun x y ↦ by rw [heq]
  simpa only [h1, h2] using inst.add_mul_add_self a b c

/-- The swapped first-argument additivity formula for `LeftBrace.ringMul` fails on
`Dihedral6LeftBrace`. -/
theorem not_ringMul_add_left :
    ¬ ∀ a b c : Dihedral6LeftBrace,
      LeftBrace.ringMul (a + b) c = LeftBrace.ringMul a c + LeftBrace.ringMul b c := by
  intro h; have h0 := congrArg fst (h (mk 0 1) (mk 0 1) (mk 1 0)); revert h0; decide

/-- The swapped right-brace circle-associativity formula for `LeftBrace.ringMul` fails on
`Dihedral6LeftBrace`. -/
theorem not_ringMul_circle_right :
    ¬ ∀ a b c : Dihedral6LeftBrace,
      LeftBrace.ringMul a (b + c + LeftBrace.ringMul b c) =
        LeftBrace.ringMul a b + LeftBrace.ringMul a c +
          LeftBrace.ringMul (LeftBrace.ringMul a b) c := by
  intro h; have h0 := congrArg fst (h (mk 0 1) (mk 0 1) (mk 1 0)); revert h0; decide

/-- `LeftBrace.ringMul` on `Dihedral6LeftBrace` fails `RightBrace.IsRightBraceCircle`. -/
theorem not_isRightBraceCircle_ringMul :
    ¬ RightBrace.IsRightBraceCircle (LeftBrace.ringMul (A := Dihedral6LeftBrace)) := by
  rw [RightBrace.isRightBrace_circle_iff]; intro h; exact not_ringMul_add_left h.2.1
end Dihedral6LeftBrace

end YangBaxter

end Witnesses
