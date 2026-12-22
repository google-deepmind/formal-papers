module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel

/-!
# Left Braces, the $\lambda$-Action, and Left Brace Morphisms

This module develops Rump's left braces (in the multiplicative formulation of Cedó, Jespers, and
Okniński), trivial left braces on arbitrary additive commutative groups, the concrete nontrivial
left brace of order $4$ on $\mathbb{Z}/4\mathbb{Z}$, the $\lambda$-automorphism action
$\lambda : A \to \mathrm{Aut}(A, +)$ valued in `Multiplicative (AddAut A)`, and bundled left brace
homomorphisms (`LeftBraceHom`) and isomorphisms (`LeftBraceEquiv`).

## Main declarations

- `LeftBrace`, `LeftBrace.mul_zero`, `LeftBrace.one_eq_zero`, `LeftBrace.zero_mul`,
  `LeftBrace.mul_add`, `LeftBrace.IsTrivial`: left brace typeclass, basic identities, and trivial
  left brace predicate.
- `TrivialLeftBrace`, `TrivialLeftBrace.instLeftBrace`, `TrivialLeftBrace.isTrivial`: canonical
  trivial left brace structure on any additive commutative group $G$.
- `ZMod4LeftBrace`, `ZMod4LeftBrace.instLeftBrace`, `ZMod4LeftBrace.not_isTrivial`,
  `ZMod4LeftBrace.lambda_apply_val`: concrete nontrivial left brace of order $4$ with
  $a \cdot b = a + (1 + 2a)b$.
- `LeftBrace.lambdaFun`, `LeftBrace.lambdaAddEquiv`, `LeftBrace.lambda`,
  `LeftBrace.mul_eq_add_lambda`, `LeftBrace.add_eq_mul_lambda_inv`,
  `LeftBrace.inv_eq_neg_lambda_inv`, `LeftBrace.inv_mul_eq_lambda_inv_neg_add`,
  `LeftBrace.isTrivial_iff_lambda_eq_one`: the $\lambda$-action homomorphism into
  `Multiplicative (AddAut A)` and fundamental brace identities.
- `LeftBrace.exists_nontrivial_isTrivial`, `LeftBrace.exists_nontrivial_not_isTrivial`,
  `LeftBrace.exists_nontrivial_leftBrace_lambda_ne`: nontrivial positive and negative separation
  witnesses.
- `LeftBraceHom`, `LeftBraceHom.id`, `LeftBraceHom.comp`, `LeftBraceHom.map_lambda`,
  `LeftBraceEquiv`, `LeftBraceEquiv.refl`, `LeftBraceEquiv.symm`, `LeftBraceEquiv.trans`,
  `LeftBraceEquiv.map_lambda`: bundled homomorphisms and isomorphisms of left braces.

## References

* Nishant, Manoj K. Yadav, *Cohomology, Extensions and Automorphisms of Skew Braces*,
  arXiv:2102.12235 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section LeftBraceDefs

/-- A **left brace** is a type $A$ equipped with an abelian group structure $(A, +)$ and a group
structure $(A, \cdot)$ satisfying the left brace compatibility identity
$a \cdot (b + c) + a = a \cdot b + a \cdot c$ for all $a, b, c \in A$. -/
class LeftBrace (A : Type*) extends AddCommGroup A, Group A where
  /-- The left brace compatibility law $a \cdot (b + c) + a = a \cdot b + a \cdot c$. -/
  mul_add_add_self : ∀ a b c : A, a * (b + c) + a = a * b + a * c

namespace LeftBrace

variable {A : Type*} [LeftBrace A]

/-- In any left brace $A$, $a \cdot 0 = a$ for all $a \in A$. -/
@[simp, grind =]
theorem mul_zero (a : A) : a * 0 = a := by
  have h := mul_add_add_self a 0 0
  rw [add_zero] at h
  exact (add_right_inj (a * 0)).mp h.symm

/-- In any left brace $A$, the multiplicative identity $1$ equals the additive identity $0$. -/
@[simp, grind =]
theorem one_eq_zero : (1 : A) = 0 := by
  have h := mul_zero (1 : A)
  rw [one_mul] at h
  exact h.symm

/-- In any left brace $A$, $0 \cdot a = a$ for all $a \in A$. -/
@[simp, grind =]
theorem zero_mul (a : A) : 0 * a = a := by
  rw [← one_eq_zero, one_mul]

/-- In any left brace $A$, $a \cdot (b + c) = a \cdot b + a \cdot c - a$ for all $a, b, c \in A$. -/
theorem mul_add (a b c : A) : a * (b + c) = a * b + a * c - a :=
  eq_sub_of_add_eq (mul_add_add_self a b c)

variable (A) in
/-- A left brace $A$ is **trivial** if its multiplicative and additive operations coincide, i.e.,
$a \cdot b = a + b$ for all $a, b \in A$. -/
def IsTrivial : Prop := ∀ a b : A, a * b = a + b

variable (A) in
/-- Definitional equality for `LeftBrace.IsTrivial`. -/
theorem isTrivial_def : IsTrivial A = (∀ a b : A, a * b = a + b) := rfl

/-- Unfolding characterization of `LeftBrace.IsTrivial`. -/
@[simp, grind =]
theorem isTrivial_iff : IsTrivial A ↔ ∀ a b : A, a * b = a + b := Iff.rfl

end LeftBrace

/-- Type wrapper equipping an additive commutative group $G$ with the **trivial left**
brace structure in which $a \cdot b = a + b$ and $1 = 0$. -/
structure TrivialLeftBrace (G : Type*) where
  /-- Wrap an element of $G$ into `TrivialLeftBrace` $G$. -/
  ofAdd ::
  /-- Extract the underlying element of $G$ from `TrivialLeftBrace` $G$. -/
  toAdd : G

namespace TrivialLeftBrace

variable {G : Type*}

/-- Extensionality for `TrivialLeftBrace` $G$. -/
@[ext]
theorem ext {x y : TrivialLeftBrace G} (h : x.toAdd = y.toAdd) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable (G) in
/-- Equivalence between `TrivialLeftBrace` $G$ and the underlying type $G$. -/
def equiv : TrivialLeftBrace G ≃ G := ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
/-- Definitional equality for `TrivialLeftBrace.equiv`. -/
theorem equiv_def : equiv G = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `TrivialLeftBrace.equiv` on an element of `TrivialLeftBrace` $G$. -/
@[simp, grind =]
theorem equiv_apply (x : TrivialLeftBrace G) : equiv G x = x.toAdd := rfl

/-- Evaluation of the inverse of `TrivialLeftBrace.equiv` on an element of $G$. -/
@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofAdd g := rfl

/-- Additive commutative group structure on `TrivialLeftBrace` $G$ inherited from $G$. -/
instance instAddCommGroup [AddCommGroup G] : AddCommGroup (TrivialLeftBrace G) where
  zero := ofAdd 0
  add x y := ofAdd (x.toAdd + y.toAdd)
  neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd)
  nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd)
  add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd)
  add_zero x := ext (add_zero x.toAdd)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  nsmul_zero x := ext (zero_nsmul x.toAdd)
  nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)
  add_comm x y := ext (add_comm x.toAdd y.toAdd)

/-- Multiplicative group structure on `TrivialLeftBrace` $G$ where $x \cdot y = x + y$. -/
instance instGroup [AddCommGroup G] : Group (TrivialLeftBrace G) where
  one := ofAdd 0
  mul x y := ofAdd (x.toAdd + y.toAdd)
  inv x := ofAdd (-x.toAdd)
  mul_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  one_mul x := ext (zero_add x.toAdd)
  mul_one x := ext (add_zero x.toAdd)
  inv_mul_cancel x := ext (neg_add_cancel x.toAdd)

/-- Underlying additive value of $0$ in `TrivialLeftBrace` $G$. -/
@[simp, grind =]
theorem toAdd_zero [AddCommGroup G] : (0 : TrivialLeftBrace G).toAdd = 0 := rfl

/-- Underlying additive value of $1$ in `TrivialLeftBrace` $G$. -/
@[grind =]
theorem toAdd_one [AddCommGroup G] : (1 : TrivialLeftBrace G).toAdd = 0 := rfl

/-- Underlying additive value of a sum in `TrivialLeftBrace` $G$. -/
@[simp, grind =]
theorem toAdd_add [AddCommGroup G] (x y : TrivialLeftBrace G) :
    (x + y).toAdd = x.toAdd + y.toAdd := rfl

/-- Underlying additive value of an additive inverse in `TrivialLeftBrace` $G$. -/
@[simp, grind =]
theorem toAdd_neg [AddCommGroup G] (x : TrivialLeftBrace G) : (-x).toAdd = -x.toAdd := rfl

/-- Underlying additive value of a difference in `TrivialLeftBrace` $G$. -/
@[simp, grind =]
theorem toAdd_sub [AddCommGroup G] (x y : TrivialLeftBrace G) :
    (x - y).toAdd = x.toAdd - y.toAdd := rfl

/-- Underlying additive value of a product in `TrivialLeftBrace` $G$. -/
@[simp, grind =]
theorem toAdd_mul [AddCommGroup G] (x y : TrivialLeftBrace G) :
    (x * y).toAdd = x.toAdd + y.toAdd := rfl

/-- Underlying additive value of a multiplicative inverse in `TrivialLeftBrace` $G$. -/
@[simp, grind =]
theorem toAdd_inv [AddCommGroup G] (x : TrivialLeftBrace G) : x⁻¹.toAdd = -x.toAdd := rfl

/-- Any additive commutative group $G$ becomes a trivial left brace under $a \cdot b = a + b$. -/
instance instLeftBrace [AddCommGroup G] : LeftBrace (TrivialLeftBrace G) where
  mul_add_add_self x y z := ext (by
    rw [toAdd_add, toAdd_mul, toAdd_add, toAdd_add, toAdd_mul, toAdd_mul]
    abel)

/-- For any additive commutative group $G$, `TrivialLeftBrace` $G$ satisfies
`LeftBrace.IsTrivial`. -/
theorem isTrivial [AddCommGroup G] : LeftBrace.IsTrivial (TrivialLeftBrace G) :=
  fun x y ↦ ext (by rw [toAdd_mul, toAdd_add])

/-- If $G$ is nontrivial, then `TrivialLeftBrace` $G$ is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (TrivialLeftBrace G) :=
  (equiv G).symm.injective.nontrivial

/-- If $G$ carries a `Fintype` structure, then so does `TrivialLeftBrace` $G$. -/
instance instFintype [Fintype G] : Fintype (TrivialLeftBrace G) :=
  Fintype.ofEquiv G (equiv G).symm

/-- If $G$ is finite, then `TrivialLeftBrace` $G$ is finite. -/
instance instFinite [Finite G] : Finite (TrivialLeftBrace G) :=
  Finite.of_equiv G (equiv G).symm

end TrivialLeftBrace

/-- Carrier type for the concrete nontrivial left brace of order $4$ on `ZMod 4` with circle
operation $a \cdot b = a + (1 + 2a)b$. -/
structure ZMod4LeftBrace where
  /-- Construct an element of `ZMod4LeftBrace` from `ZMod 4`. -/
  mk ::
  /-- Underlying residue in `ZMod 4`. -/
  val : ZMod 4
  deriving DecidableEq

namespace ZMod4LeftBrace

/-- Extensionality for `ZMod4LeftBrace`. -/
@[ext]
theorem ext {x y : ZMod4LeftBrace} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Equivalence between `ZMod4LeftBrace` and `ZMod 4`. -/
def equiv : ZMod4LeftBrace ≃ ZMod 4 := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional equality for `ZMod4LeftBrace.equiv`. -/
theorem equiv_def : equiv = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `ZMod4LeftBrace.equiv`. -/
@[simp, grind =]
theorem equiv_apply (x : ZMod4LeftBrace) : equiv x = x.val := rfl

/-- Evaluation of the inverse of `ZMod4LeftBrace.equiv`. -/
@[simp, grind =]
theorem equiv_symm_apply (z : ZMod 4) : equiv.symm z = mk z := rfl

/-- `ZMod4LeftBrace` is a finite type of cardinality $4$. -/
instance instFintype : Fintype ZMod4LeftBrace := Fintype.ofEquiv (ZMod 4) equiv.symm

/-- `ZMod4LeftBrace` has at least two distinct elements. -/
instance instNontrivial : Nontrivial ZMod4LeftBrace := ⟨⟨mk 0, mk 1, by decide⟩⟩

/-- Additive commutative group structure on `ZMod4LeftBrace` (addition modulo $4$). -/
instance instAddCommGroup : AddCommGroup ZMod4LeftBrace where
  zero := mk 0
  add x y := mk (x.val + y.val)
  neg x := mk (-x.val)
  sub x y := mk (x.val - y.val)
  nsmul n x := mk (n • x.val)
  zsmul n x := mk (n • x.val)
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm := by decide

/-- Multiplicative group structure on `ZMod4LeftBrace` with $a \cdot b = a + (1 + 2a)b$ and
$a^{-1} = -a(1 + 2a)$. -/
instance instGroup : Group ZMod4LeftBrace where
  one := mk 0
  mul x y := mk (x.val + (1 + 2 * x.val) * y.val)
  inv x := mk (-x.val * (1 + 2 * x.val))
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- The nontrivial left brace structure of order $4$ on `ZMod4LeftBrace`, with addition modulo $4$
and circle multiplication $a \cdot b = a + (1 + 2a)b$. -/
instance instLeftBrace : LeftBrace ZMod4LeftBrace where
  mul_add_add_self := by decide

/-- Residue of $0$ in `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem val_zero : (0 : ZMod4LeftBrace).val = 0 := rfl

/-- Residue of $1$ in `ZMod4LeftBrace`. -/
@[grind =]
theorem val_one : (1 : ZMod4LeftBrace).val = 0 := rfl

/-- Residue of a sum in `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem val_add (a b : ZMod4LeftBrace) : (a + b).val = a.val + b.val := rfl

/-- Residue of an additive inverse in `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem val_neg (a : ZMod4LeftBrace) : (-a).val = -a.val := rfl

/-- Residue of a difference in `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem val_sub (a b : ZMod4LeftBrace) : (a - b).val = a.val - b.val := rfl

/-- Residue of a natural-number multiple in `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem val_nsmul (n : ℕ) (a : ZMod4LeftBrace) : (n • a).val = n • a.val := rfl

/-- Residue of an integer multiple in `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem val_zsmul (n : ℤ) (a : ZMod4LeftBrace) : (n • a).val = n • a.val := rfl

/-- Residue of a product $a \cdot b = a + (1 + 2a)b$ in `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem val_mul (a b : ZMod4LeftBrace) : (a * b).val = a.val + (1 + 2 * a.val) * b.val := rfl

/-- Residue of a multiplicative inverse $a^{-1} = -a(1 + 2a)$ in `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem val_inv (a : ZMod4LeftBrace) : a⁻¹.val = -a.val * (1 + 2 * a.val) := rfl

/-- `ZMod4LeftBrace` is a nontrivial left brace that does not satisfy `LeftBrace.IsTrivial`
($1 \cdot 1 \ne 1 + 1$). -/
theorem not_isTrivial : ¬ LeftBrace.IsTrivial ZMod4LeftBrace := by
  intro h
  have h1 := h (mk 1) (mk 1)
  revert h1
  decide

end ZMod4LeftBrace

end LeftBraceDefs

section LambdaAction

namespace LeftBrace

variable {A : Type*} [LeftBrace A]

/-- For a left brace $A$ and $a \in A$, `LeftBrace.lambdaFun` $a$ is the map
$b \mapsto -a + a \cdot b$. -/
def lambdaFun (a b : A) : A := -a + a * b

/-- Definitional equality for `LeftBrace.lambdaFun`. -/
theorem lambdaFun_def (a : A) : lambdaFun a = fun b ↦ -a + a * b := rfl

/-- Evaluation of `LeftBrace.lambdaFun`. -/
@[grind =]
theorem lambdaFun_apply (a b : A) : lambdaFun a b = -a + a * b := rfl

/-- In any left brace $A$, $a \cdot b = a + \lambda_a(b)$. -/
theorem mul_eq_add_lambdaFun (a b : A) : a * b = a + lambdaFun a b :=
  (add_neg_cancel_left a (a * b)).symm

/-- For each $a \in A$, `LeftBrace.lambdaFun` $a$ is additive:
$\lambda_a(b + c) = \lambda_a(b) + \lambda_a(c)$. -/
@[simp, grind =]
theorem lambdaFun_add (a b c : A) : lambdaFun a (b + c) = lambdaFun a b + lambdaFun a c := by
  calc
    lambdaFun a (b + c) = -a + (a * (b + c) + a - a) := by
      rw [lambdaFun_apply]
      abel
    _ = -a + (a * b + a * c - a) := by rw [mul_add_add_self]
    _ = (-a + a * b) + (-a + a * c) := by abel
    _ = lambdaFun a b + lambdaFun a c := rfl

/-- At $0 \in A$, `LeftBrace.lambdaFun` $0$ is the identity map. -/
@[simp, grind =]
theorem lambdaFun_zero_left (b : A) : lambdaFun 0 b = b := by
  rw [lambdaFun_apply, neg_zero, zero_mul, zero_add]

/-- At $1 \in A$, `LeftBrace.lambdaFun` $1$ is the identity map. -/
@[grind =]
theorem lambdaFun_one (b : A) : lambdaFun 1 b = b := by
  rw [one_eq_zero, lambdaFun_zero_left]

/-- Composition law for `LeftBrace.lambdaFun`:
$\lambda_{a \cdot b}(c) = \lambda_a(\lambda_b(c))$. -/
@[simp, grind =]
theorem lambdaFun_mul (a b c : A) : lambdaFun (a * b) c = lambdaFun a (lambdaFun b c) := by
  have h1 : a * (b * c) = a * b + lambdaFun a (lambdaFun b c) := by
    calc
      a * (b * c) = a * (b + lambdaFun b c) := by rw [← mul_eq_add_lambdaFun b c]
      _ = a * b + a * lambdaFun b c - a := mul_add a b (lambdaFun b c)
      _ = a * b + (-a + a * lambdaFun b c) := by abel
      _ = a * b + lambdaFun a (lambdaFun b c) := rfl
  calc
    lambdaFun (a * b) c = -(a * b) + a * b * c := rfl
    _ = -(a * b) + a * (b * c) := by rw [mul_assoc]
    _ = -(a * b) + (a * b + lambdaFun a (lambdaFun b c)) := by rw [h1]
    _ = lambdaFun a (lambdaFun b c) := neg_add_cancel_left (a * b) _

/-- For every element $a$ of a left brace $A$, `LeftBrace.lambdaAddEquiv` $a$ is the additive group
automorphism $b \mapsto -a + a \cdot b$ of $(A, +)$. -/
def lambdaAddEquiv (a : A) : A ≃+ A where
  toFun := lambdaFun a
  invFun := lambdaFun a⁻¹
  left_inv b := by rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
  right_inv b := by rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]
  map_add' := lambdaFun_add a

/-- Definitional equality for `LeftBrace.lambdaAddEquiv`. -/
theorem lambdaAddEquiv_def (a : A) :
    lambdaAddEquiv a =
      { toFun := lambdaFun a
        invFun := lambdaFun a⁻¹
        left_inv := fun b ↦ by rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
        right_inv := fun b ↦ by rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]
        map_add' := lambdaFun_add a } :=
  rfl

/-- Evaluation of `LeftBrace.lambdaAddEquiv` on an element. -/
@[simp, grind =]
theorem lambdaAddEquiv_apply (a b : A) : lambdaAddEquiv a b = lambdaFun a b := rfl

/-- Evaluation of the inverse of `LeftBrace.lambdaAddEquiv` on an element. -/
@[simp, grind =]
theorem lambdaAddEquiv_symm_apply (a b : A) : (lambdaAddEquiv a).symm b = lambdaFun a⁻¹ b := rfl

/-- Equivalence-like structure on `Multiplicative (M ≃+ N)` inherited from $M \simeq_+ N$. -/
scoped instance instEquivLikeMultiplicativeAddEquiv {M N : Type*} [Add M] [Add N] :
    EquivLike (Multiplicative (M ≃+ N)) M N where
  coe f := f.toAdd
  inv f := f.toAdd.symm
  left_inv f := f.toAdd.left_inv
  right_inv f := f.toAdd.right_inv
  coe_injective' _ _ h _ := Multiplicative.toAdd.injective (DFunLike.coe_injective h)

/-- Additive isomorphism class on `Multiplicative (M ≃+ N)` inherited from $M \simeq_+ N$. -/
scoped instance instAddEquivClassMultiplicativeAddEquiv {M N : Type*} [Add M] [Add N] :
    AddEquivClass (Multiplicative (M ≃+ N)) M N where
  map_add f := map_add f.toAdd

/-- The group homomorphism `LeftBrace.lambda` sending each $a \in A$ in a left brace $(A, \cdot)$
to the additive automorphism `LeftBrace.lambdaAddEquiv` $a$ in `Multiplicative (AddAut A)`. -/
def lambda : A →* Multiplicative (AddAut A) where
  toFun a := Multiplicative.ofAdd (lambdaAddEquiv a)
  map_one' := by
    ext b
    exact lambdaFun_one b
  map_mul' a b := by
    ext c
    exact lambdaFun_mul a b c

/-- Definitional equality for `LeftBrace.lambda` applied to $a \in A$. -/
theorem lambda_def (a : A) : lambda a = Multiplicative.ofAdd (lambdaAddEquiv a) := rfl

/-- Extracting the underlying `AddAut` of `LeftBrace.lambda` $a$ yields
`LeftBrace.lambdaAddEquiv` $a$. -/
@[grind =]
theorem toAdd_lambda (a : A) : (lambda a).toAdd = lambdaAddEquiv a := rfl

/-- Evaluation of `LeftBrace.lambda`: $\lambda_a(b) = -a + a \cdot b$. -/
@[grind =]
theorem lambda_apply (a b : A) : lambda a b = -a + a * b := rfl

/-- Multiplicativity of `LeftBrace.lambda` applied to an element:
$\lambda_{a \cdot b}(c) = \lambda_a(\lambda_b(c))$. -/
@[grind =]
theorem lambda_mul_apply (a b c : A) : lambda (a * b) c = lambda a (lambda b c) :=
  lambdaFun_mul a b c

/-- Evaluation of `LeftBrace.lambda` $1$: $\lambda_1(b) = b$. -/
@[grind =]
theorem lambda_one_apply (b : A) : lambda (1 : A) b = b := lambdaFun_one b

/-- Evaluation of `LeftBrace.lambda` $0$: $\lambda_0(b) = b$. -/
@[simp, grind =]
theorem lambda_zero_apply (b : A) : lambda (0 : A) b = b := lambdaFun_zero_left b

/-- Left inverse cancellation for `LeftBrace.lambda`: $\lambda_{a^{-1}}(\lambda_a(b)) = b$. -/
@[grind =]
theorem lambda_inv_self_apply (a b : A) : lambda a⁻¹ (lambda a b) = b := by
  rw [← lambda_mul_apply, inv_mul_cancel, lambda_one_apply]

/-- Right inverse cancellation for `LeftBrace.lambda`: $\lambda_a(\lambda_{a^{-1}}(b)) = b$. -/
@[grind =]
theorem apply_lambda_inv_self (a b : A) : lambda a (lambda a⁻¹ b) = b := by
  rw [← lambda_mul_apply, mul_inv_cancel, lambda_one_apply]

/-- Left inverse cancellation for `(LeftBrace.lambda a)⁻¹`: $(\lambda_a)^{-1}(\lambda_a(b)) = b$. -/
@[grind =]
theorem inv_lambda_self_apply (a b : A) : (lambda a)⁻¹ (lambda a b) = b := by
  rw [← map_inv, lambda_inv_self_apply]

/-- Right inverse cancellation for `(LeftBrace.lambda a)⁻¹`:
$\lambda_a((\lambda_a)^{-1}(b)) = b$. -/
@[grind =]
theorem apply_inv_lambda_self (a b : A) : lambda a ((lambda a)⁻¹ b) = b := by
  rw [← map_inv, apply_lambda_inv_self]

/-- In any left brace $A$, $a \cdot b = a + \lambda_a(b)$. -/
theorem mul_eq_add_lambda (a b : A) : a * b = a + lambda a b := mul_eq_add_lambdaFun a b

/-- In any left brace $A$, $a + b = a \cdot \lambda_{a^{-1}}(b)$. -/
theorem add_eq_mul_lambda_inv (a b : A) : a + b = a * lambda a⁻¹ b := by
  rw [mul_eq_add_lambda, apply_lambda_inv_self]

/-- In any left brace $A$, $a^{-1} = -\lambda_{a^{-1}}(a)$. -/
theorem inv_eq_neg_lambda_inv (a : A) : a⁻¹ = -lambda a⁻¹ a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mul_eq_add_lambda, inv_mul_cancel, one_eq_zero]

/-- In any left brace $A$, $\lambda_a(a^{-1}) = -a$. -/
@[simp, grind =]
theorem lambda_apply_inv_self (a : A) : lambda a a⁻¹ = -a := by
  rw [lambda_apply, mul_inv_cancel, one_eq_zero, add_zero]

/-- In any left brace $A$, $-a = \lambda_a(a^{-1})$. -/
theorem neg_eq_lambda_inv_self (a : A) : -a = lambda a a⁻¹ :=
  (lambda_apply_inv_self a).symm

/-- In any left brace $A$, $a^{-1} \cdot b = \lambda_{a^{-1}}(-a + b)$. -/
theorem inv_mul_eq_lambda_inv_neg_add (a b : A) : a⁻¹ * b = lambda a⁻¹ (-a + b) := by
  rw [map_add, map_neg, ← inv_eq_neg_lambda_inv a, ← mul_eq_add_lambda]

/-- In a trivial left brace $A$, $\lambda_a(b) = b$ for all $a, b \in A$. -/
theorem IsTrivial.lambda_apply (h : IsTrivial A) (a b : A) : lambda a b = b := by
  rw [LeftBrace.lambda_apply, h a b, neg_add_cancel_left]

/-- A left brace $A$ is trivial if and only if $\lambda_a(b) = b$ for all $a, b \in A$. -/
theorem isTrivial_iff_lambda_eq_one : IsTrivial A ↔ ∀ a b : A, lambda a b = b :=
  ⟨IsTrivial.lambda_apply, fun h a b ↦ by rw [mul_eq_add_lambda, h a b]⟩

end LeftBrace

namespace ZMod4LeftBrace

open scoped LeftBrace

/-- Explicit residue formula $\lambda_a(b) = (1 + 2a)b \pmod{4}$ on `ZMod4LeftBrace`. -/
@[simp, grind =]
theorem lambda_apply_val (a b : ZMod4LeftBrace) :
    (LeftBrace.lambda a b).val = (1 + 2 * a.val) * b.val := by
  rw [LeftBrace.lambda_apply, val_add, val_neg, val_mul]
  exact neg_add_cancel_left a.val ((1 + 2 * a.val) * b.val)

/-- On `ZMod4LeftBrace`, $\lambda_1(1) = 3$. -/
theorem lambda_mk1_mk1 : LeftBrace.lambda (mk 1) (mk 1) = mk 3 :=
  ext (by rw [lambda_apply_val]; rfl)

/-- On `ZMod4LeftBrace`, $\lambda_1(1) \ne 1$. -/
theorem lambda_mk1_mk1_ne : LeftBrace.lambda (mk 1) (mk 1) ≠ mk 1 := by
  rw [lambda_mk1_mk1]
  intro h
  have hv : (3 : ZMod 4) = 1 := congrArg val h
  revert hv
  decide

end ZMod4LeftBrace

namespace LeftBrace

/-- Positive non-vacuity witness: there exists a nontrivial left brace satisfying
`LeftBrace.IsTrivial`. -/
theorem exists_nontrivial_isTrivial :
    ∃ (A : Type) (inst : LeftBrace A), Nontrivial A ∧ @IsTrivial A inst :=
  ⟨TrivialLeftBrace ℤ, inferInstance, inferInstance, TrivialLeftBrace.isTrivial⟩

/-- Negative separation witness: there exists a nontrivial left brace not satisfying
`LeftBrace.IsTrivial`. -/
theorem exists_nontrivial_not_isTrivial :
    ∃ (A : Type) (inst : LeftBrace A), Nontrivial A ∧ ¬ @IsTrivial A inst :=
  ⟨ZMod4LeftBrace, inferInstance, inferInstance, ZMod4LeftBrace.not_isTrivial⟩

/-- Concrete witness of a nontrivial left brace with non-identity $\lambda$-action
($\exists a, b \in A,\; \lambda_a(b) \ne b$). -/
theorem exists_nontrivial_leftBrace_lambda_ne :
    ∃ (A : Type) (inst : LeftBrace A) (a b : A), Nontrivial A ∧ @lambda A inst a b ≠ b :=
  ⟨ZMod4LeftBrace, inferInstance, ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1, inferInstance,
    ZMod4LeftBrace.lambda_mk1_mk1_ne⟩

end LeftBrace

end LambdaAction

section LeftBraceMorphisms

/-- A bundled **left brace homomorphism** between left braces $A$ and $B$ is a map that is
simultaneously an additive monoid homomorphism $(A, +) \to (B, +)$ and a multiplicative monoid
homomorphism $(A, \cdot) \to (B, \cdot)$. -/
@[ext]
structure LeftBraceHom (A B : Type*) [LeftBrace A] [LeftBrace B] extends A →+ B, A →* B

/-- Reinterpret a `LeftBraceHom` as an `AddMonoidHom`. -/
add_decl_doc LeftBraceHom.toAddMonoidHom

/-- Reinterpret a `LeftBraceHom` as a `MonoidHom`. -/
add_decl_doc LeftBraceHom.toMonoidHom

namespace LeftBraceHom

open scoped LeftBrace

variable {A B C D : Type*} [LeftBrace A] [LeftBrace B] [LeftBrace C] [LeftBrace D]

/-- `LeftBraceHom` $A$ $B$ is a bundled function type from $A$ to $B$. -/
instance instFunLike : FunLike (LeftBraceHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Every `LeftBraceHom` $A$ $B$ is an additive monoid homomorphism. -/
instance instAddMonoidHomClass : AddMonoidHomClass (LeftBraceHom A B) A B where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- Every `LeftBraceHom` $A$ $B$ is a multiplicative monoid homomorphism. -/
instance instMonoidHomClass : MonoidHomClass (LeftBraceHom A B) A B where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

/-- Coercing a `LeftBraceHom` to `AddMonoidHom` and applying agrees with direct application. -/
@[simp, grind =]
theorem toAddMonoidHom_apply (f : LeftBraceHom A B) (x : A) : f.toAddMonoidHom x = f x := rfl

/-- Coercing a `LeftBraceHom` to `MonoidHom` and applying agrees with direct application. -/
@[simp, grind =]
theorem toMonoidHom_apply (f : LeftBraceHom A B) (x : A) : f.toMonoidHom x = f x := rfl

/-- Every left brace homomorphism $f : A \to B$ intertwines the $\lambda$-actions:
$f(\lambda_a(b)) = \lambda_{f(a)}(f(b))$. -/
@[simp, grind =]
theorem map_lambda (f : LeftBraceHom A B) (a b : A) :
    f (LeftBrace.lambda a b) = LeftBrace.lambda (f a) (f b) := by
  rw [LeftBrace.lambda_apply, LeftBrace.lambda_apply, map_add, map_neg, map_mul]

variable (A) in
/-- The identity homomorphism of a left brace $A$. -/
def id : LeftBraceHom A A where
  toFun a := a
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

variable (A) in
/-- Definitional equality for `LeftBraceHom.id`. -/
theorem id_def :
    LeftBraceHom.id A =
      { toFun := fun a ↦ a
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } :=
  rfl

/-- Applying `LeftBraceHom.id` returns its argument unchanged. -/
@[simp, grind =]
theorem id_apply (a : A) : LeftBraceHom.id A a = a := rfl

/-- Composition of left brace homomorphisms $g : B \to C$ and $f : A \to B$. -/
def comp (g : LeftBraceHom B C) (f : LeftBraceHom A B) : LeftBraceHom A C where
  toFun a := g (f a)
  map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  map_one' := by rw [map_one, map_one]
  map_mul' a b := by rw [map_mul, map_mul]

/-- Definitional equality for `LeftBraceHom.comp`. -/
theorem comp_def (g : LeftBraceHom B C) (f : LeftBraceHom A B) :
    g.comp f =
      { toFun := fun a ↦ g (f a)
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun a b ↦ by rw [map_add, map_add]
        map_one' := by rw [map_one, map_one]
        map_mul' := fun a b ↦ by rw [map_mul, map_mul] } :=
  rfl

/-- Evaluation of a composite left brace homomorphism. -/
@[simp, grind =]
theorem comp_apply (g : LeftBraceHom B C) (f : LeftBraceHom A B) (a : A) :
    (g.comp f) a = g (f a) := rfl

/-- Right identity law for composition of left brace homomorphisms. -/
@[simp, grind =]
theorem comp_id (f : LeftBraceHom A B) : f.comp (LeftBraceHom.id A) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Left identity law for composition of left brace homomorphisms. -/
@[simp, grind =]
theorem id_comp (f : LeftBraceHom A B) : (LeftBraceHom.id B).comp f = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Associativity of composition of left brace homomorphisms. -/
theorem comp_assoc (h : LeftBraceHom C D) (g : LeftBraceHom B C) (f : LeftBraceHom A B) :
    h.comp (g.comp f) = (h.comp g).comp f :=
  DFunLike.ext _ _ fun _ ↦ rfl

end LeftBraceHom

/-- A bundled **left brace isomorphism** between left braces $A$ and $B$ is a bijection that is
simultaneously an additive group isomorphism $(A, +) \simeq_+ (B, +)$ and a multiplicative group
isomorphism $(A, \cdot) \simeq_* (B, \cdot)$. -/
structure LeftBraceEquiv (A B : Type*) [LeftBrace A] [LeftBrace B] extends A ≃+ B, A ≃* B

/-- Reinterpret a `LeftBraceEquiv` as an `AddEquiv`. -/
add_decl_doc LeftBraceEquiv.toAddEquiv

/-- Reinterpret a `LeftBraceEquiv` as a `MulEquiv`. -/
add_decl_doc LeftBraceEquiv.toMulEquiv

namespace LeftBraceEquiv

open scoped LeftBrace

variable {A B C : Type*} [LeftBrace A] [LeftBrace B] [LeftBrace C]

/-- `EquivLike` instance for left brace isomorphisms. -/
instance instEquivLike : EquivLike (LeftBraceEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact AddEquiv.ext (congr_fun h₁)

/-- Every `LeftBraceEquiv` is an additive equivalence. -/
instance instAddEquivClass : AddEquivClass (LeftBraceEquiv A B) A B where
  map_add e := e.map_add'

/-- Every `LeftBraceEquiv` is a multiplicative equivalence. -/
instance instMulEquivClass : MulEquivClass (LeftBraceEquiv A B) A B where
  map_mul e := e.map_mul'

/-- Extensionality for left brace isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : LeftBraceEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing a `LeftBraceEquiv` to `AddEquiv` and applying agrees with direct application. -/
@[simp, grind =]
theorem toAddEquiv_apply (e : LeftBraceEquiv A B) (a : A) : e.toAddEquiv a = e a := rfl

/-- Coercing a `LeftBraceEquiv` to `MulEquiv` and applying agrees with direct application. -/
@[simp, grind =]
theorem toMulEquiv_apply (e : LeftBraceEquiv A B) (a : A) : e.toMulEquiv a = e a := rfl

/-- Underlying `LeftBraceHom` of a left brace isomorphism. -/
def toLeftBraceHom (e : LeftBraceEquiv A B) : LeftBraceHom A B where
  toFun := e
  map_zero' := map_zero e
  map_add' := map_add e
  map_one' := map_one e
  map_mul' := map_mul e

/-- Definitional equality for `LeftBraceEquiv.toLeftBraceHom`. -/
theorem toLeftBraceHom_def (e : LeftBraceEquiv A B) :
    e.toLeftBraceHom =
      { toFun := e
        map_zero' := map_zero e
        map_add' := map_add e
        map_one' := map_one e
        map_mul' := map_mul e } :=
  rfl

/-- Applying `LeftBraceEquiv.toLeftBraceHom` agrees with direct application. -/
@[simp, grind =]
theorem toLeftBraceHom_apply (e : LeftBraceEquiv A B) (a : A) : e.toLeftBraceHom a = e a := rfl

/-- Every left brace isomorphism intertwines the $\lambda$-actions. -/
@[simp, grind =]
theorem map_lambda (e : LeftBraceEquiv A B) (a b : A) :
    e (LeftBrace.lambda a b) = LeftBrace.lambda (e a) (e b) :=
  e.toLeftBraceHom.map_lambda a b

variable (A) in
/-- Identity left brace isomorphism on $A$. -/
def refl : LeftBraceEquiv A A where
  toAddEquiv := AddEquiv.refl A
  map_mul' _ _ := rfl

variable (A) in
/-- Definitional equality for `LeftBraceEquiv.refl`. -/
theorem refl_def :
    LeftBraceEquiv.refl A =
      { toAddEquiv := AddEquiv.refl A
        map_mul' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `LeftBraceEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (a : A) : LeftBraceEquiv.refl A a = a := rfl

/-- Inverse of a left brace isomorphism $e : A \simeq B$. -/
def symm (e : LeftBraceEquiv A B) : LeftBraceEquiv B A where
  toAddEquiv := e.toAddEquiv.symm
  map_mul' := e.toMulEquiv.symm.map_mul'

/-- Definitional equality for `LeftBraceEquiv.symm`. -/
theorem symm_def (e : LeftBraceEquiv A B) :
    e.symm =
      { toAddEquiv := e.toAddEquiv.symm
        map_mul' := e.toMulEquiv.symm.map_mul' } :=
  rfl

/-- Applying the inverse of `e.toAddEquiv` agrees with `e.symm`. -/
@[simp, grind =]
theorem toAddEquiv_symm_apply (e : LeftBraceEquiv A B) (b : B) :
    e.toAddEquiv.symm b = e.symm b := rfl

/-- Applying the inverse of `e.toMulEquiv` agrees with `e.symm`. -/
@[grind =]
theorem toMulEquiv_symm_apply (e : LeftBraceEquiv A B) (b : B) :
    e.toMulEquiv.symm b = e.symm b := rfl

/-- Applying a `LeftBraceEquiv` after its inverse yields the identity. -/
@[simp, grind =]
theorem apply_symm_apply (e : LeftBraceEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toAddEquiv.apply_symm_apply b

/-- Applying the inverse of a `LeftBraceEquiv` after the equivalence yields the identity. -/
@[simp, grind =]
theorem symm_apply_apply (e : LeftBraceEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toAddEquiv.symm_apply_apply a

/-- Double inverse of a `LeftBraceEquiv` recovers the original isomorphism. -/
@[simp, grind =]
theorem symm_symm (e : LeftBraceEquiv A B) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of left brace isomorphisms $e_1 : A \simeq B$ and $e_2 : B \simeq C$. -/
def trans (e₁ : LeftBraceEquiv A B) (e₂ : LeftBraceEquiv B C) : LeftBraceEquiv A C where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'

/-- Definitional equality for `LeftBraceEquiv.trans`. -/
theorem trans_def (e₁ : LeftBraceEquiv A B) (e₂ : LeftBraceEquiv B C) :
    e₁.trans e₂ =
      { toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
        map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul' } :=
  rfl

/-- Evaluation of a composite left brace isomorphism. -/
@[simp, grind =]
theorem trans_apply (e₁ : LeftBraceEquiv A B) (e₂ : LeftBraceEquiv B C) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Evaluation of the inverse of a composite left brace isomorphism. -/
@[simp, grind =]
theorem trans_symm_apply (e₁ : LeftBraceEquiv A B) (e₂ : LeftBraceEquiv B C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

end LeftBraceEquiv

end LeftBraceMorphisms
