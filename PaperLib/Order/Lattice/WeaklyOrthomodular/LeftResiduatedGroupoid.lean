module

public import PaperLib.Order.Lattice.ResiduatedLattice
public import Mathlib.Order.BooleanAlgebra.Basic

import Mathlib.Order.GaloisConnection.Basic

/-!
# Left Residuated l-Groupoids

This module develops the order-algebraic theory of left residuated l-groupoids
$\langle L; \sqcup, \sqcap, \odot, \to, \bot, \top \rangle$: bounded lattices equipped with a
not-necessarily-associative binary multiplication $\odot$ having two-sided unit $\top$ and a right
residual implication $\to$ satisfying the adjointness law
$x \odot y \le z \iff x \le y \to z$.

Unlike associative residuated lattices, left residuated l-groupoids assume only left residuation
with respect to fixed right multipliers $x \mapsto x \odot y$; consequently, $\odot$ is monotone
and join-preserving in its left argument and $\to$ is monotone and meet-preserving in its right
argument, whereas $\odot$ need neither be associative nor monotone in its right argument and $\to$
need not be antitone in its left argument. We establish the Galois-connection calculus, canonical
bridges from `HeytingAlgebra` and integral bounded `ResiduatedLattice` structures, and concrete
four-element positive, non-associative, and sharpness witnesses.

## Main declarations

- `PaperLib.LeftResiduatedLGroupoidOps`, `PaperLib.LeftResiduatedLGroupoid`: typeclasses for the
  primitive operations and equational/order axioms of a left residuated l-groupoid.
- `PaperLib.LeftResiduatedLGroupoid.IsLeftResiduated`,
  `PaperLib.LeftResiduatedLGroupoid.ofIsLeftResiduated`: characteristic predicate on
  `PaperLib.LeftResiduatedLGroupoidOps` and instance constructor.
- `PaperLib.LeftResiduatedLGroupoid.galoisConnection`, `PaperLib.LeftResiduatedLGroupoid.sup_mul`,
  `PaperLib.LeftResiduatedLGroupoid.imp_inf`,
  `PaperLib.LeftResiduatedLGroupoid.top_le_imp_iff`,
  `PaperLib.LeftResiduatedLGroupoid.imp_eq_top_iff`,
  `PaperLib.LeftResiduatedLGroupoid.top_imp`, `PaperLib.LeftResiduatedLGroupoid.bot_imp`,
  `PaperLib.LeftResiduatedLGroupoid.bot_mul`, `PaperLib.LeftResiduatedLGroupoid.mul_bot`:
  Galois-connection residuation calculus and boundary identities.
- `PaperLib.HeytingAlgebra.toLeftResiduatedLGroupoid`,
  `PaperLib.ResiduatedLattice.toLeftResiduatedLGroupoid`: canonical left residuated l-groupoid
  structures induced by Heyting algebras and integral bounded residuated lattices.
- `PaperLib.LeftResiduatedLGroupoid.NonAssocLGroupoidFour`,
  `PaperLib.LeftResiduatedLGroupoid.NonAssocLGroupoidFour.exists_mul_assoc_ne`,
  `PaperLib.LeftResiduatedLGroupoid.exists_isLeftResiduated`,
  `PaperLib.LeftResiduatedLGroupoid.exists_not_isLeftResiduated`: concrete four-element positive,
  non-associative, and sharpness witnesses.

## References

- I. Chajda and H. Länger, *Orthomodular lattices can be converted into left residuated
  l-groupoids*, Miskolc Math. Notes (2017), `doi:10.18514/mmn.2017.1730`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel (2011),
  `doi:10.1007/978-3-0348-0018-1`.
* Ivan Chajda, Helmut Länger, *Implication in weakly and dually weakly orthomodular lattices*,
  arXiv:2208.03759 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section LeftResiduatedLGroupoidDefs

/-- Primitive operations of a left residuated l-groupoid
$\langle L; \sqcup, \sqcap, \odot, \to, \bot, \top \rangle$, extending a bounded lattice with a
binary multiplication $\mathrm{mul}\;x\;y = x \odot y$ and a binary residual implication
$\mathrm{imp}\;x\;y = x \to y$. -/
@[ext]
class LeftResiduatedLGroupoidOps (L : Type*) where
  /-- Underlying `Lattice` structure. -/
  toLattice : Lattice L := by infer_instance
  /-- Underlying `BoundedOrder` structure. -/
  toBoundedOrder : @BoundedOrder L toLattice.toPartialOrder.toLE := by infer_instance
  /-- Groupoid multiplication $x \odot y$ in a left residuated l-groupoid. -/
  mul : L → L → L
  /-- Residual implication $x \to y$ in a left residuated l-groupoid. -/
  imp : L → L → L

/-- Underlying `Lattice` of a `LeftResiduatedLGroupoidOps` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instLatticeOfLeftResiduatedLGroupoidOps
    {L : Type*} [h : LeftResiduatedLGroupoidOps L] : Lattice L :=
  h.toLattice

/-- Underlying `BoundedOrder` of a `LeftResiduatedLGroupoidOps` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instBoundedOrderOfLeftResiduatedLGroupoidOps
    {L : Type*} [h : LeftResiduatedLGroupoidOps L] : BoundedOrder L :=
  h.toBoundedOrder

/-- A left residuated l-groupoid is an algebra
$\langle L; \sqcup, \sqcap, \odot, \to, \bot, \top \rangle$ such that
$\langle L; \sqcup, \sqcap, \bot, \top \rangle$ is a bounded lattice, $\top$ is a two-sided unit for
$\odot$ ($x \odot \top = x$ and $\top \odot x = x$), and left residuation
$x \odot y \le z \iff x \le y \to z$ holds for all $x, y, z \in L$. -/
@[ext]
class LeftResiduatedLGroupoid (L : Type*) extends LeftResiduatedLGroupoidOps L where
  /-- Right unit law for groupoid multiplication: $x \odot \top = x$. -/
  mul_top : ∀ x : L, mul x (@Top.top L toBoundedOrder.toTop) = x
  /-- Left unit law for groupoid multiplication: $\top \odot x = x$. -/
  top_mul : ∀ x : L, mul (@Top.top L toBoundedOrder.toTop) x = x
  /-- Left residuation (adjointness) law: $x \odot y \le z \iff x \le y \to z$. -/
  mul_le_iff_le_imp : ∀ x y z : L,
    @LE.le L toLattice.toPartialOrder.toLE (mul x y) z ↔
      @LE.le L toLattice.toPartialOrder.toLE x (imp y z)

attribute [simp, grind =] LeftResiduatedLGroupoid.mul_top LeftResiduatedLGroupoid.top_mul

namespace LeftResiduatedLGroupoid

export LeftResiduatedLGroupoidOps (mul imp)

/-- Characteristic predicate for a left residuated l-groupoid: an algebra equipped with
`LeftResiduatedLGroupoidOps` has two-sided multiplicative unit $\top$ and satisfies the left
residuation equivalence $x \odot y \le z \iff x \le y \to z$ for all $x, y, z \in L$. -/
@[expose]
def IsLeftResiduated (L : Type*) [LeftResiduatedLGroupoidOps L] : Prop :=
  (∀ x : L, LeftResiduatedLGroupoidOps.mul x ⊤ = x) ∧
    (∀ x : L, LeftResiduatedLGroupoidOps.mul ⊤ x = x) ∧
    (∀ x y z : L, LeftResiduatedLGroupoidOps.mul x y ≤ z ↔ x ≤ LeftResiduatedLGroupoidOps.imp y z)

/-- Definitional expansion of `LeftResiduatedLGroupoid.IsLeftResiduated`. -/
lemma isLeftResiduated_def (L : Type*) [LeftResiduatedLGroupoidOps L] :
    IsLeftResiduated L =
      ((∀ x : L, LeftResiduatedLGroupoidOps.mul x ⊤ = x) ∧
        (∀ x : L, LeftResiduatedLGroupoidOps.mul ⊤ x = x) ∧
        (∀ x y z : L,
          LeftResiduatedLGroupoidOps.mul x y ≤ z ↔ x ≤ LeftResiduatedLGroupoidOps.imp y z)) :=
  rfl

/-- Logical unfolding equivalence for `LeftResiduatedLGroupoid.IsLeftResiduated`. -/
@[grind =]
lemma isLeftResiduated_iff {L : Type*} [LeftResiduatedLGroupoidOps L] :
    IsLeftResiduated L ↔
      (∀ x : L, LeftResiduatedLGroupoidOps.mul x ⊤ = x) ∧
        (∀ x : L, LeftResiduatedLGroupoidOps.mul ⊤ x = x) ∧
        (∀ x y z : L,
          LeftResiduatedLGroupoidOps.mul x y ≤ z ↔ x ≤ LeftResiduatedLGroupoidOps.imp y z) :=
  Iff.rfl

/-- Constructs a `LeftResiduatedLGroupoid` structure on `L` from `LeftResiduatedLGroupoidOps L` and
a proof of `LeftResiduatedLGroupoid.IsLeftResiduated L`. -/
@[expose, instance_reducible]
def ofIsLeftResiduated {L : Type*} [LeftResiduatedLGroupoidOps L] (h : IsLeftResiduated L) :
    LeftResiduatedLGroupoid L where
  mul_top := h.1
  top_mul := h.2.1
  mul_le_iff_le_imp := h.2.2

end LeftResiduatedLGroupoid

end LeftResiduatedLGroupoidDefs

section LeftResiduatedLGroupoidCalculus

namespace LeftResiduatedLGroupoid

variable {L : Type*} [LeftResiduatedLGroupoid L]

/-- Every `LeftResiduatedLGroupoid` satisfies `LeftResiduatedLGroupoid.IsLeftResiduated`. -/
theorem isLeftResiduated : IsLeftResiduated L :=
  ⟨mul_top, top_mul, mul_le_iff_le_imp⟩

/-- Left residuation equivalence oriented with implication on the right-hand side:
$x \le y \to z \iff x \odot y \le z$. -/
theorem le_imp_iff {x y z : L} : x ≤ imp y z ↔ mul x y ≤ z :=
  (mul_le_iff_le_imp x y z).symm

/-- Right multiplication by $y$ and residual implication from $y$ form a Galois connection:
$x \odot y \le z \iff x \le y \to z$. -/
theorem galoisConnection (y : L) : GaloisConnection (fun x ↦ mul x y) (imp y) :=
  fun x z ↦ mul_le_iff_le_imp x y z

/-- Groupoid multiplication is monotone in its left argument:
$x \le y \implies x \odot z \le y \odot z$. -/
theorem mul_mono_left {x y : L} (h : x ≤ y) (z : L) : mul x z ≤ mul y z :=
  (galoisConnection z).monotone_l h

/-- Residual implication is monotone in its right (consequent) argument:
$x \le z \implies y \to x \le y \to z$. -/
theorem imp_mono_right (y : L) {x z : L} (h : x ≤ z) : imp y x ≤ imp y z :=
  (galoisConnection y).monotone_u h

/-- Counit (modus ponens inequality) of left residuation: $(y \to z) \odot y \le z$. -/
@[simp]
theorem mul_imp_le (y z : L) : mul (imp y z) y ≤ z :=
  (galoisConnection y).l_u_le z

/-- Unit inequality of left residuation: $x \le y \to (x \odot y)$. -/
theorem le_imp_mul (x y : L) : x ≤ imp y (mul x y) :=
  (galoisConnection y).le_u_l x

/-- Groupoid multiplication distributes over binary joins in its left argument:
$(x \sqcup y) \odot z = (x \odot z) \sqcup (y \odot z)$. -/
@[simp, grind =]
theorem sup_mul (x y z : L) : mul (x ⊔ y) z = mul x z ⊔ mul y z :=
  (galoisConnection z).l_sup

/-- Residual implication distributes over binary meets in its right argument:
$x \to (y \sqcap z) = (x \to y) \sqcap (x \to z)$. -/
@[simp, grind =]
theorem imp_inf (x y z : L) : imp x (y ⊓ z) = imp x y ⊓ imp x z :=
  (galoisConnection x).u_inf

/-- Order characterization via residual implication: $\top \le x \to y \iff x \le y$. -/
@[grind =]
theorem top_le_imp_iff {x y : L} : ⊤ ≤ imp x y ↔ x ≤ y := by
  rw [le_imp_iff, top_mul]

/-- Equational order characterization via residual implication: $x \to y = \top \iff x \le y$. -/
@[simp, grind =]
theorem imp_eq_top_iff {x y : L} : imp x y = ⊤ ↔ x ≤ y := by
  rw [← top_le_iff, top_le_imp_iff]

/-- Reflexivity of residual implication: $x \to x = \top$. -/
@[simp, grind =]
theorem imp_self_eq_top (x : L) : imp x x = ⊤ :=
  imp_eq_top_iff.mpr le_rfl

/-- Top consequent law for residual implication: $x \to \top = \top$. -/
@[simp, grind =]
theorem imp_top (x : L) : imp x ⊤ = ⊤ :=
  (galoisConnection x).u_top

/-- Left annihilation of $\bot$ under groupoid multiplication: $\bot \odot x = \bot$. -/
@[simp, grind =]
theorem bot_mul (x : L) : mul ⊥ x = ⊥ :=
  (galoisConnection x).l_bot

/-- Right annihilation of $\bot$ under groupoid multiplication: $x \odot \bot = \bot$. -/
@[simp, grind =]
theorem mul_bot (x : L) : mul x ⊥ = ⊥ :=
  le_bot_iff.mp ((mul_le_iff_le_imp x ⊥ ⊥).mpr (by rw [imp_self_eq_top]; exact le_top))

/-- Left unit law for residual implication: $\top \to x = x$. -/
@[simp, grind =]
theorem top_imp (x : L) : imp ⊤ x = x :=
  le_antisymm (by simpa using mul_imp_le ⊤ x) (le_imp_iff.mpr (by rw [mul_top]))

/-- Ex falso law for residual implication: $\bot \to x = \top$. -/
@[simp, grind =]
theorem bot_imp (x : L) : imp ⊥ x = ⊤ :=
  imp_eq_top_iff.mpr bot_le

/-- Uniqueness of residual implication: any element $q \in L$ satisfying
$\forall x,\; x \odot y \le z \iff x \le q$ equals $y \to z$. -/
theorem imp_eq_of_forall_le_iff {y z q : L} (h : ∀ x : L, mul x y ≤ z ↔ x ≤ q) :
    imp y z = q :=
  le_antisymm ((h (imp y z)).mp (mul_imp_le y z)) (le_imp_iff.mpr ((h q).mpr le_rfl))

end LeftResiduatedLGroupoid

end LeftResiduatedLGroupoidCalculus

section CanonicalBridges

namespace HeytingAlgebra

/-- Every Heyting algebra forms a left residuated l-groupoid with binary meet `⊓` as multiplication
and Heyting implication `⇨` as residual implication. -/
instance (priority := 100) toLeftResiduatedLGroupoid {L : Type*} [_root_.HeytingAlgebra L] :
    LeftResiduatedLGroupoid L where
  mul := (· ⊓ ·)
  imp := (· ⇨ ·)
  mul_top := inf_top_eq
  top_mul := top_inf_eq
  mul_le_iff_le_imp _ _ _ := le_himp_iff.symm

/-- In a Heyting algebra viewed as a left residuated l-groupoid, groupoid multiplication coincides
with binary meet `⊓`. -/
@[simp, grind =]
theorem leftResiduatedLGroupoid_mul_eq_inf {L : Type*} [_root_.HeytingAlgebra L] (x y : L) :
    LeftResiduatedLGroupoidOps.mul x y = x ⊓ y :=
  rfl

/-- In a Heyting algebra viewed as a left residuated l-groupoid, residual implication coincides
with Heyting implication `⇨`. -/
@[simp, grind =]
theorem leftResiduatedLGroupoid_imp_eq_himp {L : Type*} [_root_.HeytingAlgebra L] (x y : L) :
    LeftResiduatedLGroupoidOps.imp x y = x ⇨ y :=
  rfl

end HeytingAlgebra

namespace ResiduatedLattice

/-- Every bounded residuated lattice whose monoidal unit equals `⊤` (i.e., an integral bounded
residuated lattice) forms a left residuated l-groupoid with monoidal multiplication `*` and
residual implication $y \to z = z / y = \mathrm{rdiv}\;z\;y$. -/
@[expose, instance_reducible]
def toLeftResiduatedLGroupoid {L : Type*} [_root_.ResiduatedLattice L] [BoundedOrder L]
    (h1 : (1 : L) = ⊤) : LeftResiduatedLGroupoid L where
  mul := (· * ·)
  imp y z := rdiv z y
  mul_top x := by rw [← h1, mul_one]
  top_mul x := by rw [← h1, one_mul]
  mul_le_iff_le_imp := _root_.ResiduatedLattice.mul_le_iff_le_rdiv

/-- Multiplication in `PaperLib.ResiduatedLattice.toLeftResiduatedLGroupoid` coincides with the
monoidal product `*`. -/
@[simp, grind =]
theorem toLeftResiduatedLGroupoid_mul {L : Type*} [_root_.ResiduatedLattice L] [BoundedOrder L]
    (h1 : (1 : L) = ⊤) (x y : L) :
    (toLeftResiduatedLGroupoid h1).mul x y = x * y :=
  rfl

/-- Residual implication in `PaperLib.ResiduatedLattice.toLeftResiduatedLGroupoid` sends `(y, z)`
to the right division `rdiv z y`. -/
@[simp, grind =]
theorem toLeftResiduatedLGroupoid_imp {L : Type*} [_root_.ResiduatedLattice L] [BoundedOrder L]
    (h1 : (1 : L) = ⊤) (y z : L) :
    (toLeftResiduatedLGroupoid h1).imp y z = rdiv z y :=
  rfl

/-- In an integral residuated lattice with a top element, the monoidal unit `1` equals `⊤`. -/
theorem IsIntegral.one_eq_top {L : Type*} [_root_.ResiduatedLatticeOps L] [OrderTop L]
    (h : _root_.ResiduatedLattice.IsIntegral L) : (1 : L) = ⊤ :=
  top_unique (h ⊤)

/-- Constructs a `LeftResiduatedLGroupoid` directly from an integral bounded
`ResiduatedLattice`. -/
@[expose, instance_reducible]
def IsIntegral.toLeftResiduatedLGroupoid {L : Type*}
    [_root_.ResiduatedLattice L] [BoundedOrder L]
    (h : _root_.ResiduatedLattice.IsIntegral L) : LeftResiduatedLGroupoid L :=
  ResiduatedLattice.toLeftResiduatedLGroupoid (IsIntegral.one_eq_top h)

end ResiduatedLattice

end CanonicalBridges

section WitnessesAndSharpness

namespace LeftResiduatedLGroupoid

/-- The four-element Boolean product `Bool × Bool` satisfies
`LeftResiduatedLGroupoid.IsLeftResiduated` via its Heyting algebra structure. -/
theorem boolProd_isLeftResiduated : IsLeftResiduated (Bool × Bool) :=
  isLeftResiduated

/-- Positive non-vacuity witness: `Bool × Bool` is a nontrivial `LeftResiduatedLGroupoid`. -/
theorem exists_isLeftResiduated :
    ∃ (L : Type) (instOps : LeftResiduatedLGroupoidOps L),
      Nontrivial L ∧ @IsLeftResiduated L instOps :=
  ⟨Bool × Bool, inferInstance, ⟨(false, false), (true, true), by decide⟩,
    boolProd_isLeftResiduated⟩

/-- Four-element wrapper around `Bool × Bool` carrying a concrete non-associative
`LeftResiduatedLGroupoid` structure whose multiplication fails right-monotonicity and whose
implication fails left-antitonicity. -/
structure NonAssocLGroupoidFour where
  /-- Underlying pair of Booleans in the four-element lattice $\mathbf{2} \times \mathbf{2}$. -/
  val : Bool × Bool

namespace NonAssocLGroupoidFour

/-- Two elements of `NonAssocLGroupoidFour` are equal iff their underlying `Bool × Bool` pairs
coincide. -/
@[ext]
lemma ext {x y : NonAssocLGroupoidFour} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Decidable equality on `NonAssocLGroupoidFour` induced by `Bool × Bool`. -/
instance instDecidableEq : DecidableEq NonAssocLGroupoidFour :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨ext, congrArg val⟩

/-- `NonAssocLGroupoidFour` is nontrivial, witnessed by `(false, false) ≠ (true, true)`. -/
instance instNontrivial : Nontrivial NonAssocLGroupoidFour :=
  ⟨⟨(false, false)⟩, ⟨(true, true)⟩, fun h ↦ absurd (congrArg val h) (by decide)⟩

/-- Product lattice structure on `NonAssocLGroupoidFour`. -/
instance instLattice : Lattice NonAssocLGroupoidFour where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
  le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left x y := inf_le_left (a := x.val) (b := y.val)
  inf_le_right x y := inf_le_right (a := x.val) (b := y.val)
  le_inf _ _ _ := le_inf

/-- Product bounded-order structure on `NonAssocLGroupoidFour`. -/
instance instBoundedOrder : BoundedOrder NonAssocLGroupoidFour where
  top := ⟨(true, true)⟩
  le_top x := ⟨Bool.le_true x.val.1, Bool.le_true x.val.2⟩
  bot := ⟨(false, false)⟩
  bot_le x := ⟨Bool.false_le x.val.1, Bool.false_le x.val.2⟩

/-- Concrete non-associative left residuated l-groupoid structure on the four-element lattice
`NonAssocLGroupoidFour`, with product order and operations
$(x_1, x_2) \odot (y_1, y_2) = (y_1 \land (x_1 \lor (x_2 \land \lnot y_2)),\, x_2 \land y_2)$ and
$(y_1, y_2) \to (z_1, z_2) = (\lnot y_1 \lor z_1,\,
(\lnot y_1 \lor y_2 \lor z_1) \land (\lnot y_2 \lor z_2))$. -/
instance instLeftResiduatedLGroupoid : LeftResiduatedLGroupoid NonAssocLGroupoidFour where
  mul x y := ⟨(y.val.1 && (x.val.1 || (x.val.2 && !y.val.2)), x.val.2 && y.val.2)⟩
  imp y z :=
    ⟨(!y.val.1 || z.val.1, (!y.val.1 || y.val.2 || z.val.1) && (!y.val.2 || z.val.2))⟩
  mul_top := by
    rintro ⟨⟨x₁, x₂⟩⟩
    apply ext
    cases x₁ <;> cases x₂ <;> rfl
  top_mul := by
    rintro ⟨⟨y₁, y₂⟩⟩
    apply ext
    cases y₁ <;> cases y₂ <;> rfl
  mul_le_iff_le_imp := by
    rintro ⟨⟨x₁, x₂⟩⟩ ⟨⟨y₁, y₂⟩⟩ ⟨⟨z₁, z₂⟩⟩
    change ((y₁ && (x₁ || (x₂ && !y₂)), x₂ && y₂) : Bool × Bool) ≤ (z₁, z₂) ↔
      ((x₁, x₂) : Bool × Bool) ≤ (!y₁ || z₁, (!y₁ || y₂ || z₁) && (!y₂ || z₂))
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> cases z₁ <;> cases z₂ <;> decide

/-- Order comparison on `NonAssocLGroupoidFour` agrees with the product order on `Bool × Bool`. -/
@[simp, grind =]
lemma mk_le_mk {u v : Bool × Bool} : (⟨u⟩ : NonAssocLGroupoidFour) ≤ ⟨v⟩ ↔ u ≤ v :=
  Iff.rfl

/-- Underlying `Bool × Bool` pair of a join in `NonAssocLGroupoidFour`. -/
@[simp, grind =]
lemma val_sup (x y : NonAssocLGroupoidFour) : (x ⊔ y).val = x.val ⊔ y.val :=
  rfl

/-- Underlying `Bool × Bool` pair of a meet in `NonAssocLGroupoidFour`. -/
@[simp, grind =]
lemma val_inf (x y : NonAssocLGroupoidFour) : (x ⊓ y).val = x.val ⊓ y.val :=
  rfl

/-- Underlying `Bool × Bool` pair of `⊤` in `NonAssocLGroupoidFour`. -/
@[simp, grind =]
lemma val_top : (⊤ : NonAssocLGroupoidFour).val = (true, true) :=
  rfl

/-- Underlying `Bool × Bool` pair of `⊥` in `NonAssocLGroupoidFour`. -/
@[simp, grind =]
lemma val_bot : (⊥ : NonAssocLGroupoidFour).val = (false, false) :=
  rfl

/-- Underlying `Bool × Bool` pair of groupoid multiplication in `NonAssocLGroupoidFour`. -/
@[simp, grind =]
lemma val_mul (x y : NonAssocLGroupoidFour) :
    (mul x y).val = (y.val.1 && (x.val.1 || (x.val.2 && !y.val.2)), x.val.2 && y.val.2) :=
  rfl

/-- Underlying `Bool × Bool` pair of residual implication in `NonAssocLGroupoidFour`. -/
@[simp, grind =]
lemma val_imp (y z : NonAssocLGroupoidFour) :
    (imp y z).val =
      (!y.val.1 || z.val.1, (!y.val.1 || y.val.2 || z.val.1) && (!y.val.2 || z.val.2)) :=
  rfl

/-- Concrete non-associativity witness: groupoid multiplication on `NonAssocLGroupoidFour` is not
associative, witnessed by $x = (\mathrm{true}, \mathrm{false})$,
$y = (\mathrm{false}, \mathrm{true})$, and $z = (\mathrm{true}, \mathrm{false})$. -/
theorem exists_mul_assoc_ne :
    ∃ x y z : NonAssocLGroupoidFour, mul (mul x y) z ≠ mul x (mul y z) :=
  ⟨⟨(true, false)⟩, ⟨(false, true)⟩, ⟨(true, false)⟩, fun h ↦
    absurd (congrArg val h) (by decide)⟩

/-- Sharpness witness: groupoid multiplication in a `LeftResiduatedLGroupoid` need not be monotone
in its right argument. -/
theorem exists_not_mul_mono_right :
    ∃ x y₁ y₂ : NonAssocLGroupoidFour, y₁ ≤ y₂ ∧ ¬ mul x y₁ ≤ mul x y₂ :=
  ⟨⟨(false, true)⟩, ⟨(true, false)⟩, ⟨(true, true)⟩,
    ⟨⟨Bool.le_true true, Bool.false_le true⟩,
      fun h : ((true, false) : Bool × Bool) ≤ (false, true) ↦ absurd h.1 (by decide)⟩⟩

/-- Sharpness witness: residual implication in a `LeftResiduatedLGroupoid` need not be antitone in
its left argument. -/
theorem exists_not_imp_anti_left :
    ∃ x₁ x₂ y : NonAssocLGroupoidFour, x₁ ≤ x₂ ∧ ¬ imp x₂ y ≤ imp x₁ y :=
  ⟨⟨(true, false)⟩, ⟨(true, true)⟩, ⟨(false, true)⟩,
    ⟨⟨Bool.le_true true, Bool.false_le true⟩,
      fun h : ((false, true) : Bool × Bool) ≤ (false, false) ↦ absurd h.2 (by decide)⟩⟩

end NonAssocLGroupoidFour

private structure BadBoolProdOps where
  val : Bool × Bool

private instance instLatticeBadBoolProdOps : Lattice BadBoolProdOps where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm x y h₁ h₂ := by cases x; cases y; congr; exact le_antisymm h₁ h₂
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
  le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left x y := inf_le_left (a := x.val) (b := y.val)
  inf_le_right x y := inf_le_right (a := x.val) (b := y.val)
  le_inf _ _ _ := le_inf

private instance instBoundedOrderBadBoolProdOps : BoundedOrder BadBoolProdOps where
  top := ⟨(true, true)⟩
  le_top x := ⟨Bool.le_true x.val.1, Bool.le_true x.val.2⟩
  bot := ⟨(false, false)⟩
  bot_le x := ⟨Bool.false_le x.val.1, Bool.false_le x.val.2⟩

private instance instLeftResiduatedLGroupoidOpsBadBoolProdOps :
    LeftResiduatedLGroupoidOps BadBoolProdOps where
  mul x y := ⟨x.val ⊓ y.val⟩
  imp _ _ := ⟨(false, false)⟩

private instance instNontrivialBadBoolProdOps : Nontrivial BadBoolProdOps :=
  ⟨⟨(false, false)⟩, ⟨(true, true)⟩, fun h ↦ absurd (congrArg BadBoolProdOps.val h) (by decide)⟩

/-- Negative sharpness witness: there exists a nontrivial `LeftResiduatedLGroupoidOps` algebra
failing `LeftResiduatedLGroupoid.IsLeftResiduated`. -/
theorem exists_not_isLeftResiduated :
    ∃ (L : Type) (instOps : LeftResiduatedLGroupoidOps L),
      Nontrivial L ∧ ¬ @IsLeftResiduated L instOps := by
  refine ⟨BadBoolProdOps, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hmul : mul (⊤ : BadBoolProdOps) ⊥ ≤ ⊥ := le_rfl
  have himp : (⊤ : BadBoolProdOps) ≤ imp ⊥ ⊥ := (h.2.2 ⊤ ⊥ ⊥).mp hmul
  exact absurd himp.1 (by decide)

end LeftResiduatedLGroupoid

end WitnessesAndSharpness

end PaperLib
