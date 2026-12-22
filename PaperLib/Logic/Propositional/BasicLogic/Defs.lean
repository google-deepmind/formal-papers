module

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Basic Logic Algebras, Fundamental Identities, Direct Products, and Homomorphisms

This module develops the foundational algebraic structures of Hájek's Basic Logic (`BLAlgebra`):
bounded commutative residuated lattices satisfying divisibility `a ⊓ b = a * (a ↠ b)` and
prelinearity `(a ↠ b) ⊔ (b ↠ a) = 1`. We establish the fundamental arithmetic, residuation,
distributivity, and residual negation laws, bridge `BLAlgebra` to `DistribLattice` and
`CommResiduatedLattice`, provide canonical instances on `PUnit`, `Bool`, binary products `L × M`,
indexed products `∀ i, L i`, universe lifts `ULift L`, prelinear `HeytingAlgebra`s, and
`BooleanAlgebra`s, and define bundled homomorphisms (`BLHom`) and isomorphisms (`BLEquiv`).

## Main declarations

- `PaperLib.BLAlgebra`: typeclass of Basic Logic algebras `(L, ⊓, ⊔, *, ↠, 0, 1)` extending
  `Lattice`, `BoundedOrder`, `CommMonoid`, and `Zero`.
- `PaperLib.BLAlgebra.neg`, `PaperLib.BLAlgebra.galoisConnection_mul_resid`,
  `PaperLib.BLAlgebra.inf_sup_left'`, `PaperLib.BLAlgebra.toDistribLattice`,
  `PaperLib.BLAlgebra.toCommResiduatedLattice`: residual negation, Galois adjunction, lattice
  distributivity, and residuated-lattice bridge.
- `PaperLib.BLAlgebra.instBLAlgebraPUnit`, `PaperLib.BLAlgebra.instBLAlgebraBool`,
  `PaperLib.Prod.instBLAlgebra`, `PaperLib.Pi.instBLAlgebra`, `PaperLib.ULift.instBLAlgebra`,
  `PaperLib.HeytingAlgebra.toBLAlgebra`, `PaperLib.BooleanAlgebra.toBLAlgebra`: canonical
  constructors and product/lift instances.
- `PaperLib.BLHom`, `PaperLib.BLHom.id`, `PaperLib.BLHom.comp`, `PaperLib.BLHom.fst`,
  `PaperLib.BLHom.snd`, `PaperLib.BLHom.prod`, `PaperLib.BLHom.proj`, `PaperLib.BLHom.pi`:
  bundled BL-algebra homomorphisms and binary and indexed product universal morphisms.
- `PaperLib.BLEquiv`, `PaperLib.BLEquiv.refl`, `PaperLib.BLEquiv.symm`, `PaperLib.BLEquiv.trans`,
  `PaperLib.BLEquiv.toOrderIso`, `PaperLib.ULift.blEquiv`: bundled BL-algebra isomorphisms and
  order-isomorphism bridge.

## References

* Willem J. Blok and Don Pigozzi (1989), Algebraizable Logics (Memoirs of the AMS 396),
  referenced only in prose without citation details.
* Morgan Ward and R. P. Dilworth (1939), Residuated lattices, Transactions of the AMS 45(3),
  335-354, missing classical origin citation for residuated lattices.
-/

public section

namespace PaperLib

section CoreBLAlgebra

/-- A Basic Logic algebra (BL-algebra) `(L, ⊓, ⊔, *, ↠, 0, 1)` is a bounded lattice and
commutative monoid equipped with a residuation operation `resid` (`↠`) satisfying the Galois
adjunction, divisibility, and prelinearity. -/
class BLAlgebra (L : Type*) extends Lattice L, BoundedOrder L, CommMonoid L, Zero L where
  /-- The constant `0` is the least element `⊥` of the lattice. -/
  zero_eq_bot : (0 : L) = ⊥
  /-- The multiplicative identity `1` is the greatest element `⊤` of the lattice. -/
  one_eq_top : (1 : L) = ⊤
  /-- The residuation operation `↠` on `L`. -/
  resid : L → L → L
  /-- Adjointness of multiplication and residuation: `c ≤ a ↠ b ↔ c * a ≤ b`. -/
  le_resid_iff : ∀ a b c : L, c ≤ resid a b ↔ c * a ≤ b
  /-- Divisibility: `a ⊓ b = a * (a ↠ b)` for all `a, b ∈ L`. -/
  inf_eq_mul_resid : ∀ a b : L, a ⊓ b = a * resid a b
  /-- Prelinearity: `(a ↠ b) ⊔ (b ↠ a) = 1` for all `a, b ∈ L`. -/
  resid_sup_resid : ∀ a b : L, resid a b ⊔ resid b a = 1

namespace BLAlgebra

/-- Scoped infix notation `↠` for `BLAlgebra.resid`. -/
scoped infixr:60 " ↠ " => BLAlgebra.resid

section Identities

variable {L : Type*} [BLAlgebra L]

/-- The residual negation (pseudocomplement) `neg a = a ↠ 0` in a BL-algebra. -/
@[expose]
def neg (a : L) : L := a ↠ 0

/-- Definitional unfolding of residual negation `neg a = a ↠ 0`. -/
@[grind =]
lemma neg_def (a : L) : neg a = a ↠ 0 := rfl

/-- In a BL-algebra, `0` is the least element: `0 ≤ a` for all `a ∈ L`. -/
@[simp]
lemma zero_le (a : L) : 0 ≤ a := by rw [zero_eq_bot]; exact bot_le

/-- In a BL-algebra, `1` is the greatest element: `a ≤ 1` for all `a ∈ L`. -/
@[simp]
lemma le_one (a : L) : a ≤ 1 := by rw [one_eq_top]; exact le_top

/-- In a BL-algebra, `a ≤ 0` if and only if `a = 0`. -/
@[simp, grind =]
lemma le_zero_iff {a : L} : a ≤ 0 ↔ a = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le a), fun h ↦ h ▸ le_rfl⟩

/-- In a BL-algebra, `1 ≤ a` if and only if `a = 1`. -/
@[simp, grind =]
lemma one_le_iff {a : L} : 1 ≤ a ↔ a = 1 :=
  ⟨fun h ↦ le_antisymm (le_one a) h, fun h ↦ h ▸ le_rfl⟩

/-- For every `a ∈ L`, right multiplication `(· * a)` and residuation `(a ↠ ·)` form a monotone
Galois connection on `L`. -/
theorem galoisConnection_mul_resid (a : L) : GaloisConnection (· * a) (a ↠ ·) :=
  fun c b ↦ (le_resid_iff a b c).symm

/-- Evaluation inequality `a * (a ↠ b) ≤ b` for residuation in a BL-algebra. -/
lemma mul_resid_le (a b : L) : a * (a ↠ b) ≤ b := by rw [mul_comm, ← le_resid_iff]

/-- Adjoint evaluation inequality `(a ↠ b) * a ≤ b` in a BL-algebra. -/
lemma resid_mul_le (a b : L) : (a ↠ b) * a ≤ b := (le_resid_iff a b (a ↠ b)).mp le_rfl

/-- Unit inequality `a ≤ b ↠ (a * b)` of residuation in a BL-algebra. -/
lemma le_resid_mul (a b : L) : a ≤ b ↠ (a * b) := (le_resid_iff b (a * b) a).mpr le_rfl

/-- Commuted unit inequality `a ≤ b ↠ (b * a)` of residuation in a BL-algebra. -/
lemma le_resid_mul' (a b : L) : a ≤ b ↠ (b * a) := by rw [mul_comm]; exact le_resid_mul a b

/-- In a BL-algebra, `a ≤ b` if and only if `a ↠ b = 1`. -/
lemma le_iff_resid_eq_one {a b : L} : a ≤ b ↔ a ↠ b = 1 := by
  rw [← one_le_iff, le_resid_iff, one_mul]

/-- Characterization of `a ↠ b = 1` as `a ≤ b` in a BL-algebra. -/
lemma resid_eq_one_iff {a b : L} : a ↠ b = 1 ↔ a ≤ b := le_iff_resid_eq_one.symm

/-- Multiplication is monotone in the first argument: `a ≤ b → a * c ≤ b * c`. -/
lemma mul_le_mul_right {a b : L} (h : a ≤ b) (c : L) : a * c ≤ b * c :=
  (le_resid_iff c (b * c) a).mp (le_trans h (le_resid_mul b c))

/-- Multiplication is monotone in the second argument: `a ≤ b → c * a ≤ c * b`. -/
lemma mul_le_mul_left {a b : L} (h : a ≤ b) (c : L) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_right h c

/-- Multiplication is monotone in both arguments: `a ≤ b → c ≤ d → a * c ≤ b * d`. -/
lemma mul_le_mul {a b c d : L} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  le_trans (mul_le_mul_right hab c) (mul_le_mul_left hcd b)

/-- Residuation is monotone in its second argument: `a ≤ b → c ↠ a ≤ c ↠ b`. -/
lemma resid_le_resid_right {a b : L} (h : a ≤ b) (c : L) : c ↠ a ≤ c ↠ b :=
  (le_resid_iff c b (c ↠ a)).mpr (le_trans (resid_mul_le c a) h)

/-- Residuation is antitone in its first argument: `a ≤ b → b ↠ c ≤ a ↠ c`. -/
lemma resid_le_resid_left {a b : L} (h : a ≤ b) (c : L) : b ↠ c ≤ a ↠ c :=
  (le_resid_iff a c (b ↠ c)).mpr (le_trans (mul_le_mul_left h (b ↠ c)) (resid_mul_le b c))

/-- Multiplication in a BL-algebra is bounded above by the first factor: `a * b ≤ a`. -/
lemma mul_le_left (a b : L) : a * b ≤ a := (mul_le_mul_left (le_one b) a).trans_eq (mul_one a)

/-- Multiplication in a BL-algebra is bounded above by the second factor: `a * b ≤ b`. -/
lemma mul_le_right (a b : L) : a * b ≤ b := (mul_le_mul_right (le_one a) b).trans_eq (one_mul b)

/-- Multiplication in a BL-algebra is bounded above by the lattice meet: `a * b ≤ a ⊓ b`. -/
lemma mul_le_inf (a b : L) : a * b ≤ a ⊓ b := le_inf (mul_le_left a b) (mul_le_right a b)

/-- In a BL-algebra, `a * b = 1` if and only if `a = 1` and `b = 1`. -/
@[simp, grind =]
lemma mul_eq_one_iff {a b : L} : a * b = 1 ↔ a = 1 ∧ b = 1 :=
  ⟨fun h ↦ ⟨one_le_iff.mp (h ▸ mul_le_left a b), one_le_iff.mp (h ▸ mul_le_right a b)⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb, one_mul]⟩

/-- Every element in a BL-algebra satisfies `a ≤ b ↠ a` for all `b ∈ L`. -/
lemma le_resid (a b : L) : a ≤ b ↠ a := (le_resid_iff b a a).mpr (mul_le_left a b)

/-- Zero is a right absorbing element for multiplication in a BL-algebra: `a * 0 = 0`. -/
@[simp, grind =]
lemma mul_zero (a : L) : a * 0 = 0 := le_zero_iff.mp (mul_le_right a 0)

/-- Zero is a left absorbing element for multiplication in a BL-algebra: `0 * a = 0`. -/
@[simp, grind =]
lemma zero_mul (a : L) : 0 * a = 0 := le_zero_iff.mp (mul_le_left 0 a)

/-- Multiplication distributes over lattice join on the right: `(a ⊔ b) * c = (a * c) ⊔ (b * c)`. -/
lemma sup_mul (a b c : L) : (a ⊔ b) * c = (a * c) ⊔ (b * c) :=
  (galoisConnection_mul_resid c).l_sup

/-- Multiplication distributes over lattice join on the left: `a * (b ⊔ c) = (a * b) ⊔ (a * c)`. -/
lemma mul_sup (a b c : L) : a * (b ⊔ c) = (a * b) ⊔ (a * c) := by
  rw [mul_comm a (b ⊔ c), sup_mul, mul_comm b a, mul_comm c a]

/-- The underlying lattice of any BL-algebra is distributive:
`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem inf_sup_left' (a b c : L) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  apply le_antisymm _ le_inf_sup
  have hstep : ∀ x y : L, (a ⊓ (x ⊔ y)) * (x ↠ y) ≤ a ⊓ y := fun x y ↦ by
    refine le_inf ((mul_le_left _ _).trans inf_le_left) ?_
    calc
      (a ⊓ (x ⊔ y)) * (x ↠ y) ≤ (x ⊔ y) * (x ↠ y) := mul_le_mul_right inf_le_right (x ↠ y)
      _ = x * (x ↠ y) ⊔ y * (x ↠ y) := sup_mul x y (x ↠ y)
      _ ≤ y := sup_le (mul_resid_le x y) (mul_le_left y (x ↠ y))
  calc
    a ⊓ (b ⊔ c) = (a ⊓ (b ⊔ c)) * ((b ↠ c) ⊔ (c ↠ b)) := by rw [resid_sup_resid, mul_one]
    _ = (a ⊓ (b ⊔ c)) * (b ↠ c) ⊔ (a ⊓ (c ⊔ b)) * (c ↠ b) := by
      rw [mul_sup, sup_comm b c]
    _ ≤ (a ⊓ c) ⊔ (a ⊓ b) := sup_le_sup (hstep b c) (hstep c b)
    _ = (a ⊓ b) ⊔ (a ⊓ c) := sup_comm (a ⊓ c) (a ⊓ b)

variable (L) in
/-- Every BL-algebra has a distributive underlying lattice, sharing its `Lattice` structure
definitionally. -/
@[expose, instance_reducible]
def toDistribLattice : DistribLattice L :=
  DistribLattice.ofInfSupLe fun a b c ↦ (inf_sup_left' a b c).le

variable (L) in
/-- Every BL-algebra is a commutative residuated lattice with `a ⇨ b = a ↠ b`, sharing its
`Lattice` and `CommMonoid` structures definitionally. -/
@[expose, instance_reducible]
def toCommResiduatedLattice : CommResiduatedLattice L where
  himp := resid
  mul_le_iff_le_himp {a b c} := by rw [mul_comm, ← le_resid_iff]

/-- Heyting implication in `BLAlgebra.toCommResiduatedLattice L` agrees with `BLAlgebra.resid`. -/
@[simp, grind =]
lemma himp_toCommResiduatedLattice (a b : L) :
    @HImp.himp L (toCommResiduatedLattice L).toHImp a b = (a ↠ b) := rfl

/-- The lattice join in a BL-algebra is expressible in terms of residuation and meet as
`a ⊔ b = ((a ↠ b) ↠ b) ⊓ ((b ↠ a) ↠ a)`. -/
lemma sup_eq_resid_resid_inf (a b : L) : a ⊔ b = ((a ↠ b) ↠ b) ⊓ ((b ↠ a) ↠ a) := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · rw [le_resid_iff, sup_mul]
      exact sup_le (mul_resid_le a b) (mul_le_left b (a ↠ b))
    · rw [le_resid_iff, sup_mul]
      exact sup_le (mul_le_left a (b ↠ a)) (mul_resid_le b a)
  · set A := ((a ↠ b) ↠ b) ⊓ ((b ↠ a) ↠ a)
    calc
      A = A * 1 := (mul_one A).symm
      _ = A * ((a ↠ b) ⊔ (b ↠ a)) := by rw [resid_sup_resid a b]
      _ = A * (a ↠ b) ⊔ A * (b ↠ a) := mul_sup A (a ↠ b) (b ↠ a)
      _ ≤ a ⊔ b :=
        sup_le ((mul_le_mul_right inf_le_left (a ↠ b)).trans ((resid_mul_le (a ↠ b) b).trans
          le_sup_right))
          ((mul_le_mul_right inf_le_right (b ↠ a)).trans ((resid_mul_le (b ↠ a) a).trans
            le_sup_left))

/-- Internal syllogism inequality in a BL-algebra: `a ↠ b ≤ (b ↠ c) ↠ (a ↠ c)`. -/
lemma resid_le_resid_resid (a b c : L) : a ↠ b ≤ (b ↠ c) ↠ (a ↠ c) := by
  rw [le_resid_iff, le_resid_iff]
  calc
    (a ↠ b) * (b ↠ c) * a = (b ↠ c) * ((a ↠ b) * a) := by
      rw [mul_comm (a ↠ b) (b ↠ c), mul_assoc]
    _ ≤ (b ↠ c) * b := mul_le_mul_left (resid_mul_le a b) (b ↠ c)
    _ ≤ c := resid_mul_le b c

/-- Internal transitivity of residuation in a BL-algebra: `(a ↠ b) * (b ↠ c) ≤ a ↠ c`. -/
lemma resid_mul_resid_le (a b c : L) : (a ↠ b) * (b ↠ c) ≤ a ↠ c :=
  (le_resid_iff (b ↠ c) (a ↠ c) (a ↠ b)).mp (resid_le_resid_resid a b c)

/-- Currying and uncurrying identity for residuation: `a ↠ (b ↠ c) = (a * b) ↠ c`. -/
lemma resid_resid_eq_mul_resid (a b c : L) : a ↠ (b ↠ c) = (a * b) ↠ c :=
  le_antisymm (by rw [le_resid_iff, ← mul_assoc, ← le_resid_iff, ← le_resid_iff])
    (by rw [le_resid_iff, le_resid_iff, mul_assoc, ← le_resid_iff])

/-- Exchange of antecedents in nested residuation: `a ↠ (b ↠ c) = b ↠ (a ↠ c)`. -/
lemma resid_comm (a b c : L) : a ↠ (b ↠ c) = b ↠ (a ↠ c) := by
  rw [resid_resid_eq_mul_resid, mul_comm a b, ← resid_resid_eq_mul_resid]

/-- Self-residuation in a BL-algebra equals `1`: `a ↠ a = 1`. -/
@[simp, grind =]
lemma resid_self (a : L) : a ↠ a = 1 := resid_eq_one_iff.mpr le_rfl

/-- Residuum with `1` as first argument: `1 ↠ a = a`. -/
@[simp, grind =]
lemma one_resid (a : L) : 1 ↠ a = a :=
  le_antisymm (by simpa only [one_mul] using mul_resid_le 1 a) (le_resid a 1)

/-- Residuum with `1` as second argument: `a ↠ 1 = 1`. -/
@[simp, grind =]
lemma resid_one (a : L) : a ↠ 1 = 1 := resid_eq_one_iff.mpr (le_one a)

/-- Residuum with `0` as first argument: `0 ↠ a = 1`. -/
@[simp, grind =]
lemma zero_resid (a : L) : 0 ↠ a = 1 := resid_eq_one_iff.mpr (zero_le a)

/-- Compatibility of residuation with right multiplication: `a ↠ b ≤ (a * c) ↠ (b * c)`. -/
lemma resid_le_mul_resid_mul (a b c : L) : a ↠ b ≤ (a * c) ↠ (b * c) := by
  rw [le_resid_iff, ← mul_assoc]; exact mul_le_mul_right (resid_mul_le a b) c

/-- Compatibility of residuation with products: `(a ↠ b) * (c ↠ d) ≤ (a * c) ↠ (b * d)`. -/
lemma resid_mul_resid_le_mul_resid_mul (a b c d : L) :
    (a ↠ b) * (c ↠ d) ≤ (a * c) ↠ (b * d) := by
  rw [le_resid_iff]
  have hrearrange : (a ↠ b) * (c ↠ d) * (a * c) = ((a ↠ b) * a) * ((c ↠ d) * c) := by
    calc
      (a ↠ b) * (c ↠ d) * (a * c) = (a ↠ b) * ((c ↠ d) * (a * c)) := mul_assoc _ _ _
      _ = (a ↠ b) * (a * ((c ↠ d) * c)) := by
        rw [← mul_assoc (c ↠ d) a c, mul_comm (c ↠ d) a, mul_assoc a (c ↠ d) c]
      _ = ((a ↠ b) * a) * ((c ↠ d) * c) := (mul_assoc _ _ _).symm
  rw [hrearrange]; exact mul_le_mul (resid_mul_le a b) (resid_mul_le c d)

/-- Residuation preserves meets in its second argument: `a ↠ (b ⊓ c) = (a ↠ b) ⊓ (a ↠ c)`. -/
lemma resid_inf (a b c : L) : a ↠ (b ⊓ c) = (a ↠ b) ⊓ (a ↠ c) :=
  (galoisConnection_mul_resid a).u_inf

/-- Residuation turns joins in its first argument into meets:
`(a ⊔ b) ↠ c = (a ↠ c) ⊓ (b ↠ c)`. -/
lemma sup_resid (a b c : L) : (a ⊔ b) ↠ c = (a ↠ c) ⊓ (b ↠ c) :=
  le_antisymm (le_inf (resid_le_resid_left le_sup_left c) (resid_le_resid_left le_sup_right c)) <|
    (le_resid_iff _ _ _).mpr <| (mul_sup _ a b).trans_le <|
      sup_le ((le_resid_iff a c _).mp inf_le_left) ((le_resid_iff b c _).mp inf_le_right)

/-- In a BL-algebra, if `m ≤ b`, then `(b ↠ m) * b = m`. -/
lemma resid_mul_eq_of_le {b m : L} (h : m ≤ b) : (b ↠ m) * b = m := by
  rw [mul_comm, ← inf_eq_mul_resid, inf_eq_right.mpr h]

/-- Residual negation of `0` is `1`: `neg 0 = 1`. -/
@[simp, grind =]
lemma neg_zero : neg (0 : L) = 1 := zero_resid 0

/-- Residual negation of `1` is `0`: `neg 1 = 0`. -/
@[simp, grind =]
lemma neg_one : neg (1 : L) = 0 := one_resid 0

/-- Non-contradiction law in a BL-algebra: `a * neg a = 0`. -/
@[simp, grind =]
lemma mul_neg_self (a : L) : a * neg a = 0 := le_zero_iff.mp (mul_resid_le a 0)

/-- Commuted non-contradiction law in a BL-algebra: `neg a * a = 0`. -/
@[simp, grind =]
lemma neg_mul_self (a : L) : neg a * a = 0 := le_zero_iff.mp (resid_mul_le a 0)

/-- Galois adjunction characterization of residual negation: `a ≤ neg b ↔ a * b = 0`. -/
lemma le_neg_iff {a b : L} : a ≤ neg b ↔ a * b = 0 := by rw [neg_def, le_resid_iff, le_zero_iff]

/-- Universal characterization of residual negation:
`c = neg a ↔ ∀ z : L, z ≤ c ↔ z * a = 0`. -/
lemma eq_neg_iff {a c : L} : c = neg a ↔ ∀ z : L, z ≤ c ↔ z * a = 0 :=
  ⟨fun h _ ↦ h ▸ le_neg_iff, fun h ↦
    le_antisymm (le_neg_iff.mpr ((h c).mp le_rfl)) ((h (neg a)).mpr (neg_mul_self a))⟩

/-- Every element in a BL-algebra satisfies `a ≤ neg (neg a)`. -/
lemma le_neg_neg (a : L) : a ≤ neg (neg a) := le_neg_iff.mpr (mul_neg_self a)

/-- Residual negation in a BL-algebra is antitone: `a ≤ b → neg b ≤ neg a`. -/
lemma neg_anti {a b : L} (h : a ≤ b) : neg b ≤ neg a := resid_le_resid_left h 0

/-- Triple residual negation reduces to single residual negation: `neg (neg (neg a)) = neg a`. -/
@[simp, grind =]
lemma neg_neg_neg (a : L) : neg (neg (neg a)) = neg a :=
  le_antisymm (neg_anti (le_neg_neg a)) (le_neg_neg (neg a))

/-- De Morgan law for lattice join in a BL-algebra: `neg (a ⊔ b) = neg a ⊓ neg b`. -/
lemma neg_sup (a b : L) : neg (a ⊔ b) = neg a ⊓ neg b := sup_resid a b 0

/-- In any nontrivial BL-algebra, `0 ≠ 1`. -/
theorem zero_ne_one_of_nontrivial [Nontrivial L] : (0 : L) ≠ 1 := fun h01 ↦
  let ⟨a, b, hab⟩ := exists_pair_ne L
  hab ((le_antisymm (h01 ▸ le_one a) (zero_le a)).trans
    (le_antisymm (h01 ▸ le_one b) (zero_le b)).symm)

end Identities

section BaseInstances

/-- Canonical one-element BL-algebra structure on `PUnit`, inheriting Mathlib's `Lattice`,
`BoundedOrder`, `CommMonoid`, and `Zero` instances. -/
instance instBLAlgebraPUnit : BLAlgebra _root_.PUnit where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid _ _ := _root_.PUnit.unit
  le_resid_iff _ _ _ := by simp
  inf_eq_mul_resid _ _ := rfl
  resid_sup_resid _ _ := rfl

/-- Canonical two-element Boolean BL-algebra structure on `Bool`, inheriting Mathlib's `Lattice`,
`BoundedOrder`, `CommMonoid` (`* = &&`), and `Zero` (`0 = false`) instances. -/
instance instBLAlgebraBool : BLAlgebra _root_.Bool where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid a b := !a || b
  le_resid_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  inf_eq_mul_resid a b := by cases a <;> cases b <;> rfl
  resid_sup_resid a b := by cases a <;> cases b <;> rfl

/-- Residuation in the Boolean BL-algebra `Bool` is material implication `!a || b`. -/
@[simp, grind =]
lemma bool_resid (a b : _root_.Bool) : (a ↠ b) = (!a || b) := rfl

/-- Residual negation in the Boolean BL-algebra `Bool` is Boolean negation `!a`. -/
@[simp, grind =]
lemma bool_neg (a : _root_.Bool) : neg a = !a := by cases a <;> rfl

end BaseInstances

end BLAlgebra

end CoreBLAlgebra

section ConstructorsAndProducts

open BLAlgebra

namespace Prod

/-- Componentwise BL-algebra structure on binary Cartesian products `L × M`. -/
instance instBLAlgebra {L M : Type*} [BLAlgebra L] [BLAlgebra M] : BLAlgebra (L × M) where
  zero_eq_bot := _root_.Prod.ext zero_eq_bot zero_eq_bot
  one_eq_top := _root_.Prod.ext one_eq_top one_eq_top
  resid x y := (x.1 ↠ y.1, x.2 ↠ y.2)
  le_resid_iff x y z :=
    (and_congr (le_resid_iff x.1 y.1 z.1) (le_resid_iff x.2 y.2 z.2))
  inf_eq_mul_resid x y := _root_.Prod.ext (inf_eq_mul_resid x.1 y.1) (inf_eq_mul_resid x.2 y.2)
  resid_sup_resid x y := _root_.Prod.ext (resid_sup_resid x.1 y.1) (resid_sup_resid x.2 y.2)

variable {L M : Type*} [BLAlgebra L] [BLAlgebra M]

/-- First coordinate of residuation in a binary product `L × M` of BL-algebras. -/
@[simp, grind =]
lemma fst_resid (x y : L × M) : (x ↠ y).1 = (x.1 ↠ y.1) := rfl

/-- Second coordinate of residuation in a binary product `L × M` of BL-algebras. -/
@[simp, grind =]
lemma snd_resid (x y : L × M) : (x ↠ y).2 = (x.2 ↠ y.2) := rfl

/-- Residuation of pairs in a binary product `L × M` of BL-algebras is computed componentwise. -/
@[simp, grind =]
lemma mk_resid_mk (a₁ a₂ : L) (b₁ b₂ : M) :
    ((a₁, b₁) ↠ (a₂, b₂)) = (a₁ ↠ a₂, b₁ ↠ b₂) := rfl

/-- First coordinate of residual negation in a binary product `L × M` of BL-algebras. -/
@[simp, grind =]
lemma fst_blNeg (x : L × M) : (BLAlgebra.neg x).1 = BLAlgebra.neg x.1 := rfl

/-- Second coordinate of residual negation in a binary product `L × M` of BL-algebras. -/
@[simp, grind =]
lemma snd_blNeg (x : L × M) : (BLAlgebra.neg x).2 = BLAlgebra.neg x.2 := rfl

end Prod

namespace Pi

/-- Pointwise BL-algebra structure on indexed direct products `∀ i, L i`. -/
instance instBLAlgebra {ι : Type*} {L : ι → Type*} [∀ i, BLAlgebra (L i)] :
    BLAlgebra (∀ i, L i) where
  zero_eq_bot := funext fun _ ↦ zero_eq_bot
  one_eq_top := funext fun _ ↦ one_eq_top
  resid f g i := f i ↠ g i
  le_resid_iff f g h := forall_congr' fun i ↦ le_resid_iff (f i) (g i) (h i)
  inf_eq_mul_resid f g := funext fun i ↦ inf_eq_mul_resid (f i) (g i)
  resid_sup_resid f g := funext fun i ↦ resid_sup_resid (f i) (g i)

variable {ι : Type*} {L : ι → Type*} [∀ i, BLAlgebra (L i)]

/-- Evaluation of residuation in an indexed product `∀ i, L i` of BL-algebras at index `i`. -/
@[simp, grind =]
lemma pi_resid_apply (f g : ∀ i, L i) (i : ι) : (f ↠ g) i = (f i ↠ g i) := rfl

/-- Evaluation of residual negation in an indexed product `∀ i, L i` of BL-algebras at index `i`. -/
@[simp, grind =]
lemma pi_blNeg_apply (f : ∀ i, L i) (i : ι) : BLAlgebra.neg f i = BLAlgebra.neg (f i) := rfl

end Pi

namespace ULift

/-- Canonical BL-algebra structure on the universe lift `ULift L` of any `BLAlgebra`. -/
instance instBLAlgebra.{w, u} {L : Type u} [BLAlgebra L] :
    BLAlgebra (_root_.ULift.{w, u} L) where
  zero_eq_bot := _root_.ULift.ext zero_eq_bot
  one_eq_top := _root_.ULift.ext one_eq_top
  resid a b := _root_.ULift.up (a.down ↠ b.down)
  le_resid_iff a b c := le_resid_iff a.down b.down c.down
  inf_eq_mul_resid a b := _root_.ULift.ext (inf_eq_mul_resid a.down b.down)
  resid_sup_resid a b := _root_.ULift.ext (resid_sup_resid a.down b.down)

universe w u

variable {L : Type u} [BLAlgebra L]

/-- Lowering `ULift.down` commutes with residuation in `ULift L`. -/
@[simp, grind =]
lemma down_resid (a b : _root_.ULift.{w, u} L) : (a ↠ b).down = (a.down ↠ b.down) := rfl

/-- Lifting `ULift.up` commutes with residuation in `ULift L`. -/
@[simp, grind =]
lemma up_resid (a b : L) :
    _root_.ULift.up.{w} (a ↠ b) = (_root_.ULift.up.{w} a ↠ _root_.ULift.up.{w} b) := rfl

/-- Lowering `ULift.down` commutes with residual negation in `ULift L`. -/
@[simp, grind =]
lemma down_blNeg (a : _root_.ULift.{w, u} L) :
    (BLAlgebra.neg a).down = BLAlgebra.neg a.down := rfl

/-- Lifting `ULift.up` commutes with residual negation in `ULift L`. -/
@[simp, grind =]
lemma up_blNeg (a : L) :
    _root_.ULift.up.{w} (BLAlgebra.neg a) = BLAlgebra.neg (_root_.ULift.up.{w} a) := rfl

end ULift

/-- Every prelinear Heyting algebra `(H, ⊓, ⊔, ⇨, ⊥, ⊤)` satisfying `(a ⇨ b) ⊔ (b ⇨ a) = ⊤`
carries a canonical BL-algebra structure with `a * b = a ⊓ b`, `a ↠ b = a ⇨ b`, `0 = ⊥`, and
`1 = ⊤`. -/
@[expose, instance_reducible]
def HeytingAlgebra.toBLAlgebra {H : Type*} [_root_.HeytingAlgebra H]
    (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) : BLAlgebra H where
  zero := ⊥
  one := ⊤
  mul := (· ⊓ ·)
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid := (· ⇨ ·)
  le_resid_iff _ _ _ := le_himp_iff
  inf_eq_mul_resid a b := (inf_himp_self a b).symm
  resid_sup_resid := hpre

/-- Every Boolean algebra `(B, ⊓, ⊔, ᶜ, ⊥, ⊤)` carries a canonical BL-algebra structure with
`a * b = a ⊓ b`, `a ↠ b = aᶜ ⊔ b`, `0 = ⊥`, and `1 = ⊤`. -/
@[expose, instance_reducible]
def BooleanAlgebra.toBLAlgebra (B : Type*) [_root_.BooleanAlgebra B] : BLAlgebra B :=
  HeytingAlgebra.toBLAlgebra fun a b ↦ by
    rw [himp_eq, himp_eq]
    calc
      (b ⊔ aᶜ) ⊔ (a ⊔ bᶜ) = (a ⊔ aᶜ) ⊔ (b ⊔ bᶜ) := by ac_rfl
      _ = ⊤ := by simp

end ConstructorsAndProducts

section Morphisms

open BLAlgebra

/-- Bundled homomorphism `f : L → M` between `BLAlgebra`s preserving `0`, `*`, and `↠`. -/
structure BLHom (L M : Type*) [BLAlgebra L] [BLAlgebra M] where
  /-- Underlying function of a BL-algebra homomorphism. -/
  toFun : L → M
  /-- Preservation of the zero element: `f 0 = 0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of monoid multiplication: `f (a * b) = f a * f b`. -/
  map_mul' : ∀ a b : L, toFun (a * b) = toFun a * toFun b
  /-- Preservation of residuation: `f (a ↠ b) = (f a ↠ f b)`. -/
  map_resid' : ∀ a b : L, toFun (a ↠ b) = (toFun a ↠ toFun b)

namespace BLHom

/-- Function coercion for bundled BL-algebra homomorphisms `BLHom`. -/
instance instFunLike {L M : Type*} [BLAlgebra L] [BLAlgebra M] : FunLike (BLHom L M) L M where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

section BasicAndProd

variable {L M N : Type*} [BLAlgebra L] [BLAlgebra M] [BLAlgebra N]

/-- Extensionality for BL-algebra homomorphisms: two homomorphisms are equal if they agree
pointwise. -/
@[ext]
lemma ext {f g : BLHom L M} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Coercion of a `BLHom` agrees with its underlying function `toFun`. -/
@[simp, grind =]
lemma toFun_eq_coe (f : BLHom L M) : f.toFun = ⇑f := rfl

/-- Evaluation of a `BLHom` constructed via `BLHom.mk`. -/
@[simp, grind =]
lemma mk_apply (f : L → M) (h0 : f 0 = 0) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hresid : ∀ a b, f (a ↠ b) = (f a ↠ f b)) (a : L) :
    (mk f h0 hmul hresid) a = f a := rfl

/-- Every BL-algebra homomorphism preserves `0`. -/
@[simp, grind =]
lemma map_zero (f : BLHom L M) : f 0 = 0 := f.map_zero'

/-- Every BL-algebra homomorphism preserves monoid multiplication `*`. -/
@[simp, grind =]
lemma map_mul (f : BLHom L M) (a b : L) : f (a * b) = f a * f b := f.map_mul' a b

/-- Every BL-algebra homomorphism preserves residuation `↠`. -/
@[simp, grind =]
lemma map_resid (f : BLHom L M) (a b : L) : f (a ↠ b) = (f a ↠ f b) := f.map_resid' a b

/-- Every BL-algebra homomorphism preserves the top/unit element `1`. -/
@[simp, grind =]
theorem map_one (f : BLHom L M) : f 1 = 1 := by
  have h1 : (1 : L) = (0 ↠ 0) := (zero_resid 0).symm
  rw [h1, f.map_resid, f.map_zero, resid_self]

/-- Every BL-algebra homomorphism preserves the lattice bottom `⊥`. -/
@[simp, grind =]
theorem map_bot (f : BLHom L M) : f ⊥ = ⊥ := by
  rw [← zero_eq_bot, f.map_zero, zero_eq_bot]

/-- Every BL-algebra homomorphism preserves the lattice top `⊤`. -/
@[simp, grind =]
theorem map_top (f : BLHom L M) : f ⊤ = ⊤ := by
  rw [← one_eq_top, f.map_one, one_eq_top]

/-- Every BL-algebra homomorphism preserves residual negation `neg a = a ↠ 0`. -/
@[simp, grind =]
theorem map_neg (f : BLHom L M) (a : L) : f (neg a) = neg (f a) := by
  rw [neg_def, f.map_resid, f.map_zero, neg_def]

/-- Every BL-algebra homomorphism preserves lattice meet `⊓`. -/
@[simp, grind =]
theorem map_inf (f : BLHom L M) (a b : L) : f (a ⊓ b) = f a ⊓ f b := by
  rw [inf_eq_mul_resid, f.map_mul, f.map_resid, ← inf_eq_mul_resid]

/-- Every BL-algebra homomorphism preserves lattice join `⊔`. -/
@[simp, grind =]
theorem map_sup (f : BLHom L M) (a b : L) : f (a ⊔ b) = f a ⊔ f b := by
  rw [sup_eq_resid_resid_inf, f.map_inf, f.map_resid, f.map_resid, f.map_resid, f.map_resid,
    ← sup_eq_resid_resid_inf]

/-- Every BL-algebra homomorphism is monotone with respect to the lattice order. -/
theorem monotone (f : BLHom L M) : Monotone f := fun a b hab ↦ by
  rw [le_iff_resid_eq_one, ← f.map_resid, le_iff_resid_eq_one.mp hab, f.map_one]

variable (L) in
/-- Identity BL-algebra homomorphism on `L`. -/
@[expose]
def id : BLHom L L where
  toFun a := a
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

/-- Definitional unfolding of the identity BL-algebra homomorphism `BLHom.id L`. -/
lemma id_def : BLHom.id L = ⟨_root_.id, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of the identity BL-algebra homomorphism `BLHom.id L`. -/
@[simp, grind =]
lemma id_apply (a : L) : BLHom.id L a = a := rfl

/-- Composition of BL-algebra homomorphisms `g.comp f`. -/
@[expose]
def comp (g : BLHom M N) (f : BLHom L M) : BLHom L N where
  toFun a := g (f a)
  map_zero' := by rw [f.map_zero, g.map_zero]
  map_mul' a b := by rw [f.map_mul, g.map_mul]
  map_resid' a b := by rw [f.map_resid, g.map_resid]

/-- Definitional unfolding of BL-algebra homomorphism composition `g.comp f`. -/
lemma comp_def (g : BLHom M N) (f : BLHom L M) :
    g.comp f = ⟨g ∘ f, by simp, fun a b ↦ by simp, fun a b ↦ by simp⟩ := rfl

/-- Evaluation of composite BL-algebra homomorphism `g.comp f`. -/
@[simp, grind =]
lemma comp_apply (g : BLHom M N) (f : BLHom L M) (a : L) : g.comp f a = g (f a) := rfl

/-- Left identity law for BL-algebra homomorphism composition. -/
@[simp, grind =]
lemma id_comp (f : BLHom L M) : (BLHom.id M).comp f = f := by ext; rfl

/-- Right identity law for BL-algebra homomorphism composition. -/
@[simp, grind =]
lemma comp_id (f : BLHom L M) : f.comp (BLHom.id L) = f := by ext; rfl

/-- Associativity of BL-algebra homomorphism composition. -/
lemma comp_assoc {P : Type*} [BLAlgebra P] (h : BLHom N P) (g : BLHom M N) (f : BLHom L M) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

variable (L M) in
/-- First projection `L × M → L` as a bundled BL-algebra homomorphism. -/
@[expose]
def fst : BLHom (L × M) L where
  toFun := _root_.Prod.fst
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

/-- Definitional unfolding of the first product projection `BLHom.fst L M`. -/
lemma fst_def : BLHom.fst L M = ⟨_root_.Prod.fst, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of the first product projection `BLHom.fst L M`. -/
@[simp, grind =]
lemma fst_apply (x : L × M) : BLHom.fst L M x = x.1 := rfl

variable (L M) in
/-- Second projection `L × M → M` as a bundled BL-algebra homomorphism. -/
@[expose]
def snd : BLHom (L × M) M where
  toFun := _root_.Prod.snd
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

/-- Definitional unfolding of the second product projection `BLHom.snd L M`. -/
lemma snd_def : BLHom.snd L M = ⟨_root_.Prod.snd, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of the second product projection `BLHom.snd L M`. -/
@[simp, grind =]
lemma snd_apply (x : L × M) : BLHom.snd L M x = x.2 := rfl

/-- Universal pairing homomorphism `N → L × M` of two BL-algebra homomorphisms. -/
@[expose]
def prod (f : BLHom N L) (g : BLHom N M) : BLHom N (L × M) where
  toFun a := (f a, g a)
  map_zero' := _root_.Prod.ext f.map_zero g.map_zero
  map_mul' a b := _root_.Prod.ext (f.map_mul a b) (g.map_mul a b)
  map_resid' a b := _root_.Prod.ext (f.map_resid a b) (g.map_resid a b)

/-- Definitional unfolding of the binary pairing homomorphism `f.prod g`. -/
lemma prod_def (f : BLHom N L) (g : BLHom N M) :
    f.prod g = ⟨fun a ↦ (f a, g a), _root_.Prod.ext f.map_zero g.map_zero,
      fun a b ↦ _root_.Prod.ext (f.map_mul a b) (g.map_mul a b),
      fun a b ↦ _root_.Prod.ext (f.map_resid a b) (g.map_resid a b)⟩ := rfl

/-- Evaluation of the binary pairing homomorphism `f.prod g`. -/
@[simp, grind =]
lemma prod_apply (f : BLHom N L) (g : BLHom N M) (a : N) : f.prod g a = (f a, g a) := rfl

/-- Composing `BLHom.fst` with `f.prod g` recovers `f`. -/
@[simp, grind =]
lemma fst_comp_prod (f : BLHom N L) (g : BLHom N M) : (BLHom.fst L M).comp (f.prod g) = f := by
  ext; rfl

/-- Composing `BLHom.snd` with `f.prod g` recovers `g`. -/
@[simp, grind =]
lemma snd_comp_prod (f : BLHom N L) (g : BLHom N M) : (BLHom.snd L M).comp (f.prod g) = g := by
  ext; rfl

end BasicAndProd

/-- Coordinate projection `(∀ j, L j) → L i` of an indexed direct product of BL-algebras as a
bundled BL-algebra homomorphism. -/
@[expose]
def proj {ι : Type*} (L : ι → Type*) [∀ j, BLAlgebra (L j)] (i : ι) : BLHom (∀ j, L j) (L i) where
  toFun f := f i
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

/-- Definitional unfolding of the indexed product projection `BLHom.proj L i`. -/
lemma proj_def {ι : Type*} (L : ι → Type*) [∀ j, BLAlgebra (L j)] (i : ι) :
    BLHom.proj L i = ⟨fun f ↦ f i, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of the indexed product projection `BLHom.proj L i`. -/
@[simp, grind =]
lemma proj_apply {ι : Type*} {L : ι → Type*} [∀ j, BLAlgebra (L j)] (i : ι) (f : ∀ j, L j) :
    BLHom.proj L i f = f i := rfl

/-- Universal indexed pairing homomorphism `N → ∀ i, L i` induced by a family of BL-algebra
homomorphisms `f : ∀ i, BLHom N (L i)`. -/
@[expose]
def pi {ι : Type*} {L : ι → Type*} [∀ j, BLAlgebra (L j)] {N : Type*} [BLAlgebra N]
    (f : ∀ i, BLHom N (L i)) : BLHom N (∀ i, L i) where
  toFun a i := f i a
  map_zero' := funext fun i ↦ (f i).map_zero
  map_mul' a b := funext fun i ↦ (f i).map_mul a b
  map_resid' a b := funext fun i ↦ (f i).map_resid a b

/-- Definitional unfolding of the universal indexed pairing homomorphism `BLHom.pi f`. -/
lemma pi_def {ι : Type*} {L : ι → Type*} [∀ j, BLAlgebra (L j)] {N : Type*} [BLAlgebra N]
    (f : ∀ i, BLHom N (L i)) :
    BLHom.pi f = ⟨fun a i ↦ f i a, funext fun i ↦ (f i).map_zero,
      fun a b ↦ funext fun i ↦ (f i).map_mul a b,
      fun a b ↦ funext fun i ↦ (f i).map_resid a b⟩ := rfl

/-- Evaluation of the universal indexed pairing homomorphism `BLHom.pi f` at `a` and index `i`. -/
@[simp, grind =]
lemma pi_apply {ι : Type*} {L : ι → Type*} [∀ j, BLAlgebra (L j)] {N : Type*} [BLAlgebra N]
    (f : ∀ i, BLHom N (L i)) (a : N) (i : ι) : BLHom.pi f a i = f i a := rfl

/-- Composing coordinate projection `BLHom.proj L i` with `BLHom.pi f` recovers `f i`. -/
@[simp, grind =]
lemma proj_comp_pi {ι : Type*} {L : ι → Type*} [∀ j, BLAlgebra (L j)] {N : Type*} [BLAlgebra N]
    (f : ∀ i, BLHom N (L i)) (i : ι) : (BLHom.proj L i).comp (BLHom.pi f) = f i := by
  ext; rfl

end BLHom

/-- Bundled isomorphism `e : L ≃ M` between `BLAlgebra`s preserving `0`, `*`, and `↠`. -/
structure BLEquiv (L M : Type*) [BLAlgebra L] [BLAlgebra M] extends L ≃ M, BLHom L M

/-- Underlying equivalence of a `BLEquiv`. -/
add_decl_doc BLEquiv.toEquiv

/-- Underlying `BLHom` of a `BLEquiv`. -/
add_decl_doc BLEquiv.toBLHom

namespace BLEquiv

/-- Equivalence-like coercion for bundled BL-algebra isomorphisms `BLEquiv`. -/
instance instEquivLike {L M : Type*} [BLAlgebra L] [BLAlgebra M] :
    EquivLike (BLEquiv L M) L M where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective'
    | ⟨⟨_, _, _, _⟩, _, _, _⟩, ⟨⟨_, _, _, _⟩, _, _, _⟩, rfl, rfl => rfl

variable {L M N : Type*} [BLAlgebra L] [BLAlgebra M] [BLAlgebra N]

/-- Extensionality for BL-algebra isomorphisms: two isomorphisms are equal if they agree
pointwise. -/
@[ext]
lemma ext {e₁ e₂ : BLEquiv L M} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Coercion of `e.toEquiv` agrees with the coercion of `e`. -/
@[simp, grind =]
lemma coe_toEquiv (e : BLEquiv L M) : ⇑e.toEquiv = ⇑e := rfl

/-- Coercion of `e.toBLHom` agrees with the coercion of `e`. -/
@[simp, grind =]
lemma coe_toBLHom (e : BLEquiv L M) : ⇑e.toBLHom = ⇑e := rfl

/-- Unfolding `e.toBLHom` in terms of the coerced function and preservation proofs of `e`. -/
lemma toBLHom_eq_coe (e : BLEquiv L M) :
    e.toBLHom = ⟨⇑e, e.map_zero', e.map_mul', e.map_resid'⟩ := rfl

/-- Every BL-algebra isomorphism preserves the zero element `0`. -/
@[simp, grind =]
lemma map_zero (e : BLEquiv L M) : e 0 = 0 := e.toBLHom.map_zero

/-- Every BL-algebra isomorphism preserves the unit element `1`. -/
@[simp, grind =]
lemma map_one (e : BLEquiv L M) : e 1 = 1 := e.toBLHom.map_one

/-- Every BL-algebra isomorphism preserves the lattice bottom `⊥`. -/
@[simp, grind =]
lemma map_bot (e : BLEquiv L M) : e ⊥ = ⊥ := e.toBLHom.map_bot

/-- Every BL-algebra isomorphism preserves the lattice top `⊤`. -/
@[simp, grind =]
lemma map_top (e : BLEquiv L M) : e ⊤ = ⊤ := e.toBLHom.map_top

/-- Every BL-algebra isomorphism preserves monoid multiplication `*`. -/
@[simp, grind =]
lemma map_mul (e : BLEquiv L M) (a b : L) : e (a * b) = e a * e b := e.toBLHom.map_mul a b

/-- Every BL-algebra isomorphism preserves residuation `↠`. -/
@[simp, grind =]
lemma map_resid (e : BLEquiv L M) (a b : L) : e (a ↠ b) = (e a ↠ e b) := e.toBLHom.map_resid a b

/-- Every BL-algebra isomorphism preserves lattice meet `⊓`. -/
@[simp, grind =]
lemma map_inf (e : BLEquiv L M) (a b : L) : e (a ⊓ b) = e a ⊓ e b := e.toBLHom.map_inf a b

/-- Every BL-algebra isomorphism preserves lattice join `⊔`. -/
@[simp, grind =]
lemma map_sup (e : BLEquiv L M) (a b : L) : e (a ⊔ b) = e a ⊔ e b := e.toBLHom.map_sup a b

/-- Every BL-algebra isomorphism preserves residual negation `neg a = a ↠ 0`. -/
@[simp, grind =]
lemma map_neg (e : BLEquiv L M) (a : L) : e (neg a) = neg (e a) := e.toBLHom.map_neg a

/-- Every BL-algebra isomorphism reflects and preserves the lattice order. -/
@[simp, grind =]
theorem map_le_map_iff (e : BLEquiv L M) {a b : L} : e a ≤ e b ↔ a ≤ b := by
  rw [le_iff_resid_eq_one, le_iff_resid_eq_one, ← e.map_resid, ← e.map_one]
  exact (EquivLike.injective e).eq_iff

/-- Underlying order isomorphism `L ≃o M` of a `BLEquiv`. -/
@[expose]
def toOrderIso (e : BLEquiv L M) : L ≃o M where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_le_map_iff

/-- Definitional unfolding of the order isomorphism `e.toOrderIso`. -/
lemma toOrderIso_def (e : BLEquiv L M) : e.toOrderIso = ⟨e.toEquiv, e.map_le_map_iff⟩ := rfl

/-- Evaluation of the underlying order isomorphism `e.toOrderIso`. -/
@[simp, grind =]
lemma toOrderIso_apply (e : BLEquiv L M) (a : L) : e.toOrderIso a = e a := rfl

variable (L) in
/-- Identity BL-algebra isomorphism on `L`. -/
@[expose]
def refl : BLEquiv L L where
  toEquiv := Equiv.refl L
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

/-- Definitional unfolding of the identity BL-algebra isomorphism `BLEquiv.refl L`. -/
lemma refl_def : BLEquiv.refl L = ⟨Equiv.refl L, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of the identity BL-algebra isomorphism `BLEquiv.refl L`. -/
@[simp, grind =]
lemma refl_apply (a : L) : BLEquiv.refl L a = a := rfl

/-- Inverse of a BL-algebra isomorphism `e : BLEquiv L M`; the set-theoretic inverse of a bijective
BL-homomorphism automatically preserves `0`, `*`, and `↠`. -/
@[expose]
def symm (e : BLEquiv L M) : BLEquiv M L where
  toEquiv := e.toEquiv.symm
  map_zero' := (EquivLike.injective e) ((e.right_inv 0).trans e.map_zero.symm)
  map_mul' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a * b)) = e (e.toEquiv.symm a * e.toEquiv.symm b)
    rw [e.map_mul]
    exact (e.right_inv (a * b)).trans (congrArg₂ (· * ·) (e.right_inv a) (e.right_inv b)).symm
  map_resid' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a ↠ b)) = e (e.toEquiv.symm a ↠ e.toEquiv.symm b)
    rw [e.map_resid]
    exact (e.right_inv (a ↠ b)).trans (congrArg₂ (· ↠ ·) (e.right_inv a) (e.right_inv b)).symm

/-- Inversion of BL-algebra isomorphisms is involutive: `e.symm.symm = e`. -/
@[simp, grind =]
lemma symm_symm (e : BLEquiv L M) : e.symm.symm = e := by ext; rfl

/-- Left inverse identity `e.symm (e a) = a` for a BL-algebra isomorphism. -/
@[simp, grind =]
lemma symm_apply_apply (e : BLEquiv L M) (a : L) : e.symm (e a) = a := e.left_inv a

/-- Right inverse identity `e (e.symm b) = b` for a BL-algebra isomorphism. -/
@[simp, grind =]
lemma apply_symm_apply (e : BLEquiv L M) (b : M) : e (e.symm b) = b := e.right_inv b

/-- Evaluation of the inverse of `e.toOrderIso` agrees with `e.symm`. -/
@[simp, grind =]
lemma toOrderIso_symm_apply (e : BLEquiv L M) (b : M) : e.toOrderIso.symm b = e.symm b := rfl

/-- Composition of BL-algebra isomorphisms `e₁.trans e₂`. -/
@[expose]
def trans (e₁ : BLEquiv L M) (e₂ : BLEquiv M N) : BLEquiv L N where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  __ := e₂.toBLHom.comp e₁.toBLHom

/-- Evaluation of the composite BL-algebra isomorphism `e₁.trans e₂`. -/
@[simp, grind =]
lemma trans_apply (e₁ : BLEquiv L M) (e₂ : BLEquiv M N) (a : L) : e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- The underlying homomorphism of `BLEquiv.refl L` is `BLHom.id L`. -/
@[simp, grind =]
lemma toBLHom_refl : (BLEquiv.refl L).toBLHom = BLHom.id L := rfl

/-- The underlying homomorphism of `e₁.trans e₂` is `e₂.toBLHom.comp e₁.toBLHom`. -/
@[simp, grind =]
lemma toBLHom_trans (e₁ : BLEquiv L M) (e₂ : BLEquiv M N) :
    (e₁.trans e₂).toBLHom = e₂.toBLHom.comp e₁.toBLHom := rfl

/-- Composing `e.symm.toBLHom` with `e.toBLHom` gives `BLHom.id L`. -/
@[simp, grind =]
lemma symm_comp_toBLHom (e : BLEquiv L M) : e.symm.toBLHom.comp e.toBLHom = BLHom.id L := by
  ext a; exact e.symm_apply_apply a

/-- Composing `e.toBLHom` with `e.symm.toBLHom` gives `BLHom.id M`. -/
@[simp, grind =]
lemma toBLHom_comp_symm (e : BLEquiv L M) : e.toBLHom.comp e.symm.toBLHom = BLHom.id M := by
  ext b; exact e.apply_symm_apply b

end BLEquiv

/-- Universe-lifting BL-algebra homomorphism `L → ULift L`. -/
@[expose]
def ULift.upBLHom.{w, u} (L : Type u) [BLAlgebra L] : BLHom L (_root_.ULift.{w, u} L) where
  toFun := _root_.ULift.up
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

/-- Definitional unfolding of the universe-lifting homomorphism `ULift.upBLHom L`. -/
lemma ULift.upBLHom_def.{w, u} (L : Type u) [BLAlgebra L] :
    ULift.upBLHom.{w, u} L = ⟨_root_.ULift.up, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of the universe-lifting homomorphism `ULift.upBLHom L`. -/
@[simp, grind =]
lemma ULift.upBLHom_apply.{w, u} {L : Type u} [BLAlgebra L] (a : L) :
    ULift.upBLHom.{w, u} L a = _root_.ULift.up a := rfl

/-- Universe-lowering BL-algebra homomorphism `ULift L → L`. -/
@[expose]
def ULift.downBLHom.{w, u} (L : Type u) [BLAlgebra L] : BLHom (_root_.ULift.{w, u} L) L where
  toFun := _root_.ULift.down
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

/-- Definitional unfolding of the universe-lowering homomorphism `ULift.downBLHom L`. -/
lemma ULift.downBLHom_def.{w, u} (L : Type u) [BLAlgebra L] :
    ULift.downBLHom.{w, u} L = ⟨_root_.ULift.down, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of the universe-lowering homomorphism `ULift.downBLHom L`. -/
@[simp, grind =]
lemma ULift.downBLHom_apply.{w, u} {L : Type u} [BLAlgebra L] (a : _root_.ULift.{w, u} L) :
    ULift.downBLHom.{w, u} L a = a.down := rfl

/-- `ULift.downBLHom` is a left inverse to `ULift.upBLHom`. -/
@[simp, grind =]
theorem ULift.downBLHom_comp_upBLHom.{w, u} (L : Type u) [BLAlgebra L] :
    (ULift.downBLHom.{w, u} L).comp (ULift.upBLHom.{w, u} L) = BLHom.id L := rfl

/-- `ULift.upBLHom` is a right inverse to `ULift.downBLHom`. -/
@[simp, grind =]
theorem ULift.upBLHom_comp_downBLHom.{w, u} (L : Type u) [BLAlgebra L] :
    (ULift.upBLHom.{w, u} L).comp (ULift.downBLHom.{w, u} L) =
      BLHom.id (_root_.ULift.{w, u} L) := rfl

/-- Canonical BL-algebra isomorphism `L ≃ ULift L` lifting a `BLAlgebra` across universes. -/
@[expose]
def ULift.blEquiv.{w, u} (L : Type u) [BLAlgebra L] : BLEquiv L (_root_.ULift.{w, u} L) where
  toEquiv := Equiv.ulift.symm
  __ := ULift.upBLHom.{w, u} L

/-- Evaluation of the universe-lifting BL-algebra isomorphism `ULift.blEquiv L`. -/
@[simp, grind =]
lemma ULift.blEquiv_apply.{w, u} {L : Type u} [BLAlgebra L] (a : L) :
    ULift.blEquiv.{w, u} L a = _root_.ULift.up a := rfl

/-- Evaluation of the inverse of the universe-lifting isomorphism `ULift.blEquiv L`. -/
@[simp, grind =]
lemma ULift.blEquiv_symm_apply.{w, u} {L : Type u} [BLAlgebra L] (a : _root_.ULift.{w, u} L) :
    (ULift.blEquiv.{w, u} L).symm a = a.down := rfl

namespace BLHom

/-- Non-vacuity witness: `BLHom (Bool × Bool) Bool` is nontrivial (projections `fst` and `snd` are
distinct BL-algebra homomorphisms on a `[Nontrivial]` carrier). -/
scoped instance instNontrivialProdBool :
    Nontrivial (BLHom (_root_.Bool × _root_.Bool) _root_.Bool) where
  exists_pair_ne :=
    ⟨BLHom.fst _root_.Bool _root_.Bool, BLHom.snd _root_.Bool _root_.Bool, fun h ↦ by
      have hval := DFunLike.congr_fun h (true, false)
      cases hval⟩

end BLHom

namespace BLEquiv

/-- Non-vacuity witness: `BLEquiv (Bool × Bool) (Bool × Bool)` is nontrivial (the identity and
coordinate swap are distinct BL-algebra automorphisms on a `[Nontrivial]` carrier). -/
scoped instance instNontrivialProdBool :
    Nontrivial (BLEquiv (_root_.Bool × _root_.Bool) (_root_.Bool × _root_.Bool)) where
  exists_pair_ne :=
    ⟨BLEquiv.refl (_root_.Bool × _root_.Bool),
      { toEquiv := Equiv.prodComm _root_.Bool _root_.Bool
        map_zero' := rfl
        map_mul' _ _ := rfl
        map_resid' _ _ := rfl },
      fun h ↦ by
        have hval := congrArg _root_.Prod.fst (DFunLike.congr_fun h (true, false))
        cases hval⟩

end BLEquiv

end Morphisms

end PaperLib
