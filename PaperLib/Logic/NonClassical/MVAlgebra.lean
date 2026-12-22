module

public import PaperLib.Algebra.Order.LatticeGroup.Basic
public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# MV-Algebras, Riesz Refinement, and Mundici's Unit-Interval Functor

This module develops Chang's MV-algebras for infinite-valued Łukasiewicz logic, their canonical
bounded distributive commutative residuated lattice structure, the matrix Riesz refinement property
in abelian lattice-ordered groups, and Mundici's full and faithful unit-interval functor `Γ`.

## Main declarations

- `MVAlgebra`, `MVAlgebra.mvOne`, `MVAlgebra.mvMul`, `MVAlgebra.mvSub`, `MVAlgebra.mvImp`,
  `MVAlgebra.mvLe`, `MVAlgebra.mvSup`, `MVAlgebra.mvInf`, `MVHom`, `MVAlgebra.AsResiduatedLattice`.
- `exists_riesz_two_by_two`, `exists_riesz_matrix`.
- `MVAlgebra.instMVAlgebraIcc`, `UnitalLGroupHom`, `mundiciGammaHom`, `mundiciGammaHom_injective`,
  `mundiciGammaHom_surjective`, `mundiciGammaHom_bijective`, `mundiciGammaEquiv` (reusing
  `Order.IsStrongOrderUnit` from `PaperLib.Algebra.Order.LatticeGroup`).
-/

@[expose] public section

/-! ### Section 1: MV-Algebras, Derived Łukasiewicz Connectives, and MV-Homomorphisms -/

/-- Chang's equational axiomatization of an MV-algebra `(A, ⊕, ¬, 0)`. -/
class MVAlgebra (A : Type*) where
  /-- Truncated Łukasiewicz disjunction `x ⊕ y`. -/
  mvAdd : A → A → A
  /-- Involutive Łukasiewicz negation `¬x`. -/
  mvNeg : A → A
  /-- Least element and additive identity `0`. -/
  mvZero : A
  /-- Associativity of `mvAdd`. -/
  mvAdd_assoc (x y z : A) : mvAdd (mvAdd x y) z = mvAdd x (mvAdd y z)
  /-- Commutativity of `mvAdd`. -/
  mvAdd_comm (x y : A) : mvAdd x y = mvAdd y x
  /-- Right additive identity law `x ⊕ 0 = x`. -/
  mvAdd_zero (x : A) : mvAdd x mvZero = x
  /-- Double negation involution `¬¬x = x`. -/
  mvNeg_neg (x : A) : mvNeg (mvNeg x) = x
  /-- Absorbing top law `x ⊕ ¬0 = ¬0`. -/
  mvAdd_neg_zero (x : A) : mvAdd x (mvNeg mvZero) = mvNeg mvZero
  /-- Łukasiewicz commutativity of the derived join `¬(¬x ⊕ y) ⊕ y = ¬(¬y ⊕ x) ⊕ x`. -/
  lukasiewicz (x y : A) : mvAdd (mvNeg (mvAdd (mvNeg x) y)) y = mvAdd (mvNeg (mvAdd (mvNeg y) x)) x

attribute [simp, grind =] MVAlgebra.mvAdd_zero MVAlgebra.mvNeg_neg

namespace MVAlgebra

section Connectives
variable {A : Type*} [MVAlgebra A]
/-- Greatest truth value `1 := ¬0` of an MV-algebra. -/
def mvOne : A := mvNeg mvZero

/-- Definitional unfolding of `mvOne` as `mvNeg mvZero`. -/
theorem mvOne_def : (mvOne : A) = mvNeg mvZero := rfl

/-- Łukasiewicz strong conjunction `x ⊙ y := ¬(¬x ⊕ ¬y)`. -/
def mvMul (x y : A) : A := mvNeg (mvAdd (mvNeg x) (mvNeg y))

/-- Definitional unfolding of `mvMul`. -/
theorem mvMul_def (x y : A) : mvMul x y = mvNeg (mvAdd (mvNeg x) (mvNeg y)) := rfl

/-- Truncated difference `x ⊖ y := x ⊙ ¬y`. -/
def mvSub (x y : A) : A := mvMul x (mvNeg y)

/-- Definitional unfolding of `mvSub`. -/
theorem mvSub_def (x y : A) : mvSub x y = mvMul x (mvNeg y) := rfl

/-- Wajsberg implication `x →_W y := ¬x ⊕ y`. -/
def mvImp (x y : A) : A := mvAdd (mvNeg x) y

/-- Definitional unfolding of `mvImp`. -/
theorem mvImp_def (x y : A) : mvImp x y = mvAdd (mvNeg x) y := rfl

/-- Natural MV-order `x ≤ y ↔ ¬x ⊕ y = 1`. -/
def mvLe (x y : A) : Prop := mvAdd (mvNeg x) y = mvOne

/-- Definitional unfolding of `mvLe`. -/
theorem mvLe_def (x y : A) : mvLe x y ↔ mvAdd (mvNeg x) y = mvOne := Iff.rfl

/-- Equivalence between the natural MV-order `mvLe x y` and `mvImp x y = mvOne`. -/
theorem mvLe_iff_mvImp_eq_one {x y : A} : mvLe x y ↔ mvImp x y = mvOne := Iff.rfl

/-- Derived lattice join `x ∨ y := ¬(¬x ⊕ y) ⊕ y`. -/
def mvSup (x y : A) : A := mvAdd (mvNeg (mvAdd (mvNeg x) y)) y

/-- Definitional unfolding of `mvSup`. -/
theorem mvSup_def (x y : A) : mvSup x y = mvAdd (mvNeg (mvAdd (mvNeg x) y)) y := rfl

/-- Derived lattice meet `x ∧ y := ¬(¬x ∨ ¬y)`. -/
def mvInf (x y : A) : A := mvNeg (mvSup (mvNeg x) (mvNeg y))

/-- Definitional unfolding of `mvInf`. -/
theorem mvInf_def (x y : A) : mvInf x y = mvNeg (mvSup (mvNeg x) (mvNeg y)) := rfl

/-- Left additive identity law `0 ⊕ x = x`. -/
@[simp, grind =] theorem zero_mvAdd (x : A) : mvAdd mvZero x = x := by rw [mvAdd_comm, mvAdd_zero]

/-- Negation of `mvOne` equals `mvZero`. -/
@[simp, grind =] theorem mvNeg_one : mvNeg (mvOne : A) = mvZero := by rw [mvOne_def, mvNeg_neg]

/-- Right absorbing law `x ⊕ 1 = 1`. -/
@[simp, grind =] theorem mvAdd_one (x : A) : mvAdd x mvOne = mvOne := mvAdd_neg_zero x

/-- Left absorbing law `1 ⊕ x = 1`. -/
@[simp, grind =] theorem mvOne_mvAdd (x : A) : mvAdd mvOne x = mvOne :=
  (mvAdd_comm mvOne x).trans (mvAdd_one x)

/-- Law of excluded middle `¬x ⊕ x = 1`. -/
@[simp, grind =] theorem mvNeg_mvAdd_self (x : A) : mvAdd (mvNeg x) x = mvOne := by
  have h := lukasiewicz x mvOne; rw [mvAdd_one, mvNeg_one, zero_mvAdd] at h; exact h.symm

/-- Commuted law of excluded middle `x ⊕ ¬x = 1`. -/
@[simp, grind =] theorem mvAdd_mvNeg_self (x : A) : mvAdd x (mvNeg x) = mvOne :=
  (mvAdd_comm x (mvNeg x)).trans (mvNeg_mvAdd_self x)

/-- Associativity of Łukasiewicz conjunction `mvMul`. -/
theorem mvMul_assoc (x y z : A) : mvMul (mvMul x y) z = mvMul x (mvMul y z) := by
  simp only [mvMul_def, mvNeg_neg, mvAdd_assoc]

/-- Commutativity of Łukasiewicz conjunction `mvMul`. -/
theorem mvMul_comm (x y : A) : mvMul x y = mvMul y x := by simp only [mvMul_def, mvAdd_comm]

/-- Right multiplicative identity law `x ⊙ 1 = x`. -/
@[simp, grind =] theorem mvMul_one (x : A) : mvMul x mvOne = x := by simp [mvMul_def]

/-- Left multiplicative identity law `1 ⊙ x = x`. -/
@[simp, grind =] theorem one_mvMul (x : A) : mvMul mvOne x = x := by rw [mvMul_comm, mvMul_one]

/-- Right zero annihilation law `x ⊙ 0 = 0`. -/
@[simp, grind =] theorem mvMul_zero (x : A) : mvMul x mvZero = mvZero := by
  rw [mvMul_def, ← mvOne_def, mvAdd_one, mvNeg_one]

/-- Left zero annihilation law `0 ⊙ x = 0`. -/
@[simp, grind =] theorem zero_mvMul (x : A) : mvMul mvZero x = mvZero :=
  (mvMul_comm mvZero x).trans (mvMul_zero x)

/-- Subtracting `0` leaves an element unchanged: `x ⊖ 0 = x`. -/
@[simp, grind =] theorem mvSub_zero (x : A) : mvSub x mvZero = x := mvMul_one x

/-- Subtracting any element from `0` yields `0`: `0 ⊖ x = 0`. -/
@[simp, grind =] theorem zero_mvSub (x : A) : mvSub mvZero x = mvZero := zero_mvMul (mvNeg x)

/-- Truncated difference of an element with itself is `0`: `x ⊖ x = 0`. -/
@[simp, grind =] theorem mvSub_self (x : A) : mvSub x x = mvZero := by
  rw [mvSub_def, mvMul_def, mvNeg_neg, mvNeg_mvAdd_self, mvNeg_one]

/-- Wajsberg implication into `1` is `1`. -/
@[simp, grind =] theorem mvImp_one (x : A) : mvImp x mvOne = mvOne := mvAdd_one (mvNeg x)

/-- Wajsberg implication from `1` is the identity. -/
@[simp, grind =] theorem one_mvImp (x : A) : mvImp mvOne x = x := by simp [mvImp_def]

/-- Wajsberg implication from `0` is `1`. -/
@[simp, grind =] theorem zero_mvImp (x : A) : mvImp mvZero x = mvOne := mvOne_mvAdd x

/-- Wajsberg implication into `0` is negation `¬x`. -/
@[simp, grind =] theorem mvImp_zero (x : A) : mvImp x mvZero = mvNeg x := mvAdd_zero (mvNeg x)

/-- Reflexivity of Wajsberg implication: `x →_W x = 1`. -/
@[simp, grind =] theorem mvImp_self (x : A) : mvImp x x = mvOne := mvNeg_mvAdd_self x

/-- Commutativity of the derived MV-join `mvSup`. -/
theorem mvSup_comm (x y : A) : mvSup x y = mvSup y x := lukasiewicz x y

/-- Equivalent expression for the derived MV-meet: `x ∧ y = x ⊙ (x →_W y)`. -/
theorem mvInf_eq_mvMul_mvImp (x y : A) : mvInf x y = mvMul x (mvImp x y) := by
  rw [mvInf_def, mvSup_comm, mvSup_def, mvNeg_neg, mvAdd_comm y (mvNeg x),
    mvAdd_comm _ (mvNeg x), mvMul_def, mvImp_def]

/-- Idempotence of the derived MV-join `mvSup`. -/
@[simp, grind =] theorem mvSup_self (x : A) : mvSup x x = x := by simp [mvSup_def]

/-- Idempotence of the derived MV-meet `mvInf`. -/
@[simp, grind =] theorem mvInf_self (x : A) : mvInf x x = x := by simp [mvInf_def]

end Connectives

/-! ### Section 2: Bounded Distributive Lattice and Residuated Structure of MV-Algebras -/

section LatticeAndResiduation
variable {A : Type*} [MVAlgebra A]
/-- Reflexivity of the natural MV-order `mvLe`. -/
theorem mvLe_refl (x : A) : mvLe x x := mvNeg_mvAdd_self x

/-- Characterization of `mvLe x y` via `mvSup x y = y` (forward direction). -/
theorem mvSup_eq_right_of_mvLe {x y : A} (h : mvLe x y) : mvSup x y = y := by
  rw [mvSup_def, h, mvNeg_one, zero_mvAdd]

/-- Antisymmetry of the natural MV-order `mvLe`. -/
theorem mvLe_antisymm {x y : A} (hxy : mvLe x y) (hyx : mvLe y x) : x = y := by
  rw [← mvSup_eq_right_of_mvLe hyx, mvSup_comm, mvSup_eq_right_of_mvLe hxy]

/-- `mvZero` is the least element with respect to `mvLe`. -/
@[simp] theorem zero_mvLe (x : A) : mvLe mvZero x := by rw [mvLe_def, ← mvOne_def, mvOne_mvAdd]

/-- `mvOne` is the greatest element with respect to `mvLe`. -/
@[simp] theorem mvLe_one (x : A) : mvLe x mvOne := mvAdd_one (mvNeg x)

private lemma mvAdd_mvLe_mvAdd_right {x y : A} (h : mvLe x y) (z : A) :
    mvLe (mvAdd x z) (mvAdd y z) := by
  have hy : y = mvAdd x (mvNeg (mvAdd (mvNeg y) x)) :=
    (mvSup_eq_right_of_mvLe h).symm.trans ((mvSup_comm x y).trans (mvAdd_comm _ x))
  rw [mvLe_def, hy, mvAdd_comm (mvAdd x _) z, ← mvAdd_assoc z x _, mvAdd_comm z x,
    ← mvAdd_assoc, mvNeg_mvAdd_self, mvOne_mvAdd]

/-- Transitivity of the natural MV-order `mvLe`. -/
theorem mvLe_trans {x y z : A} (hxy : mvLe x y) (hyz : mvLe y z) : mvLe x z := by
  have h1 := mvAdd_mvLe_mvAdd_right hyz (mvNeg x)
  rw [mvAdd_comm y _, hxy, mvAdd_comm z _] at h1
  exact mvLe_antisymm (mvLe_one _) h1

/-- Monotonicity of `mvAdd` in both arguments with respect to `mvLe`. -/
theorem mvAdd_mono {w x y z : A} (hwx : mvLe w x) (hyz : mvLe y z) :
    mvLe (mvAdd w y) (mvAdd x z) := by
  refine mvLe_trans (mvAdd_mvLe_mvAdd_right hwx y) ?_
  rw [mvAdd_comm x y, mvAdd_comm x z]; exact mvAdd_mvLe_mvAdd_right hyz x

/-- Negation `mvNeg` is an order-reversing involution with respect to `mvLe`. -/
@[simp, grind =] theorem mvNeg_mvLe_mvNeg_iff {x y : A} :
    mvLe (mvNeg x) (mvNeg y) ↔ mvLe y x := by rw [mvLe_def, mvNeg_neg, mvAdd_comm, mvLe_def]

/-- Monotonicity of Łukasiewicz conjunction `mvMul` in both arguments. -/
theorem mvMul_mono {w x y z : A} (hwx : mvLe w x) (hyz : mvLe y z) :
    mvLe (mvMul w y) (mvMul x z) := by
  rw [mvMul_def, mvMul_def, mvNeg_mvLe_mvNeg_iff]
  exact mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr hwx) (mvNeg_mvLe_mvNeg_iff.mpr hyz)

/-- Left upper-bound law `x ≤ x ∨ y` for `mvSup`. -/
theorem mvLe_mvSup_left (x y : A) : mvLe x (mvSup x y) := by
  rw [mvLe_def, mvSup_def, mvAdd_comm (mvNeg (mvAdd (mvNeg x) y)) y, ← mvAdd_assoc,
    mvAdd_mvNeg_self]

/-- Right upper-bound law `y ≤ x ∨ y` for `mvSup`. -/
theorem mvLe_mvSup_right (x y : A) : mvLe y (mvSup x y) := mvSup_comm y x ▸ mvLe_mvSup_left y x

/-- Least-upper-bound property of `mvSup`. -/
theorem mvSup_le {x y z : A} (hxz : mvLe x z) (hyz : mvLe y z) : mvLe (mvSup x y) z := by
  have h1 := mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr hxz) (mvLe_refl y)
  have h2 : mvLe (mvSup x y) (mvSup z y) := mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr h1) (mvLe_refl y)
  rwa [mvSup_comm z y, mvSup_eq_right_of_mvLe hyz] at h2

/-- Universal property of `mvSup`: `x ∨ y ≤ z` iff `x ≤ z` and `y ≤ z`. -/
@[simp, grind =] theorem mvSup_le_iff {x y z : A} : mvLe (mvSup x y) z ↔ mvLe x z ∧ mvLe y z :=
  ⟨fun h ↦ ⟨mvLe_trans (mvLe_mvSup_left x y) h, mvLe_trans (mvLe_mvSup_right x y) h⟩,
    fun ⟨hx, hy⟩ ↦ mvSup_le hx hy⟩

/-- Commutativity of the derived MV-meet `mvInf`. -/
theorem mvInf_comm (x y : A) : mvInf x y = mvInf y x := by rw [mvInf_def, mvSup_comm, ← mvInf_def]

/-- Left lower-bound law `x ∧ y ≤ x` for `mvInf`. -/
theorem mvInf_le_left (x y : A) : mvLe (mvInf x y) x := by
  have h := mvLe_mvSup_left (mvNeg x) (mvNeg y)
  rwa [← mvNeg_mvLe_mvNeg_iff, mvNeg_neg, ← mvInf_def] at h

/-- Right lower-bound law `x ∧ y ≤ y` for `mvInf`. -/
theorem mvInf_le_right (x y : A) : mvLe (mvInf x y) y := mvInf_comm y x ▸ mvInf_le_left y x

/-- Greatest-lower-bound property of `mvInf`. -/
theorem le_mvInf {x y z : A} (hzx : mvLe z x) (hzy : mvLe z y) : mvLe z (mvInf x y) := by
  have h := mvSup_le (mvNeg_mvLe_mvNeg_iff.mpr hzx) (mvNeg_mvLe_mvNeg_iff.mpr hzy)
  rwa [← mvNeg_mvLe_mvNeg_iff, mvNeg_neg, ← mvInf_def] at h

/-- Universal property of `mvInf`: `z ≤ x ∧ y` iff `z ≤ x` and `z ≤ y`. -/
@[simp, grind =] theorem le_mvInf_iff {x y z : A} : mvLe z (mvInf x y) ↔ mvLe z x ∧ mvLe z y :=
  ⟨fun h ↦ ⟨mvLe_trans h (mvInf_le_left x y), mvLe_trans h (mvInf_le_right x y)⟩,
    fun ⟨hx, hy⟩ ↦ le_mvInf hx hy⟩

/-- Residuation equivalence `x ⊙ y ≤ z ↔ y ≤ (x →_W z)` in an MV-algebra. -/
theorem mvLe_mvMul_iff_mvLe_mvImp {x y z : A} : mvLe (mvMul x y) z ↔ mvLe y (mvImp x z) := by
  rw [mvLe_def, mvMul_def, mvNeg_neg, mvAdd_comm (mvAdd (mvNeg x) (mvNeg y)) z,
    ← mvAdd_assoc, mvAdd_comm z (mvNeg x), ← mvImp_def, mvAdd_comm, ← mvLe_def]

/-- Left distributivity of Łukasiewicz conjunction `mvMul` over `mvSup`. -/
theorem mvMul_mvSup (x y z : A) : mvMul x (mvSup y z) = mvSup (mvMul x y) (mvMul x z) := by
  refine mvLe_antisymm ?_ (mvSup_le (mvMul_mono (mvLe_refl x) (mvLe_mvSup_left y z))
    (mvMul_mono (mvLe_refl x) (mvLe_mvSup_right y z)))
  rw [mvLe_mvMul_iff_mvLe_mvImp]
  exact mvSup_le (mvLe_mvMul_iff_mvLe_mvImp.mp (mvLe_mvSup_left _ _))
    (mvLe_mvMul_iff_mvLe_mvImp.mp (mvLe_mvSup_right _ _))

/-- Right distributivity of Łukasiewicz conjunction `mvMul` over `mvSup`. -/
theorem mvSup_mvMul (x y z : A) : mvMul (mvSup x y) z = mvSup (mvMul x z) (mvMul y z) := by
  rw [mvMul_comm, mvMul_mvSup, mvMul_comm z x, mvMul_comm z y]

/-- Distributivity of `mvInf` over `mvSup`: `x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z)`. -/
theorem mvInf_mvSup_left (x y z : A) : mvInf x (mvSup y z) = mvSup (mvInf x y) (mvInf x z) := by
  let w := mvInf x (mvSup y z)
  have hwx : mvLe w x := mvInf_le_left x (mvSup y z)
  refine mvLe_antisymm ?_ (mvSup_le
    (le_mvInf (mvInf_le_left x y) (mvLe_trans (mvInf_le_right x y) (mvLe_mvSup_left y z)))
    (le_mvInf (mvInf_le_left x z) (mvLe_trans (mvInf_le_right x z) (mvLe_mvSup_right y z))))
  have hw_eq : w = mvInf (mvSup y z) w :=
    mvLe_antisymm (le_mvInf (mvInf_le_right x (mvSup y z)) (mvLe_refl w)) (mvInf_le_right _ _)
  have hstep {t : A} (ht : mvLe t (mvSup y z)) :
      mvLe (mvMul t (mvImp (mvSup y z) w)) (mvInf x t) := by
    have hmul : mvLe (mvMul t (mvImp (mvSup y z) w)) (mvInf t w) := by
      rw [mvInf_eq_mvMul_mvImp]
      exact mvMul_mono (mvLe_refl t) (mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr ht) (mvLe_refl w))
    refine mvLe_trans hmul ?_; rw [mvInf_comm t w]
    exact le_mvInf (mvLe_trans (mvInf_le_left w t) hwx) (mvInf_le_right w t)
  change mvLe w (mvSup (mvInf x y) (mvInf x z))
  rw [hw_eq, mvInf_eq_mvMul_mvImp, mvSup_mvMul]
  exact mvSup_le (mvLe_trans (hstep (mvLe_mvSup_left y z)) (mvLe_mvSup_left _ _))
    (mvLe_trans (hstep (mvLe_mvSup_right y z)) (mvLe_mvSup_right _ _))

/-- Distributivity of `mvSup` over `mvInf`: `x ∨ (y ∧ z) = (x ∨ y) ∧ (x ∨ z)`. -/
theorem mvSup_mvInf_left (x y z : A) : mvSup x (mvInf y z) = mvInf (mvSup x y) (mvSup x z) := by
  simpa [mvInf_def] using congrArg mvNeg (mvInf_mvSup_left (mvNeg x) (mvNeg y) (mvNeg z))

end LatticeAndResiduation

section AsResiduatedLattice

/-- Type synonym equipping an MV-algebra `A` with its canonical residuated lattice instances. -/
def AsResiduatedLattice (A : Type*) : Type _ := A

/-- Canonical equivalence from an MV-algebra `A` to `AsResiduatedLattice A`. -/
def toAsResiduatedLattice {A : Type*} : A ≃ AsResiduatedLattice A := Equiv.refl A

/-- Canonical equivalence from `AsResiduatedLattice A` back to `A`. -/
def ofAsResiduatedLattice {A : Type*} : AsResiduatedLattice A ≃ A := Equiv.refl A

/-- Inverse of `toAsResiduatedLattice` is `ofAsResiduatedLattice`. -/
@[simp] theorem toAsResiduatedLattice_symm (A : Type*) :
    (toAsResiduatedLattice (A := A)).symm = ofAsResiduatedLattice := rfl

/-- Inverse of `ofAsResiduatedLattice` is `toAsResiduatedLattice`. -/
@[simp] theorem ofAsResiduatedLattice_symm (A : Type*) :
    (ofAsResiduatedLattice (A := A)).symm = toAsResiduatedLattice := rfl

/-- Round-trip cancellation `toAsResiduatedLattice (ofAsResiduatedLattice x) = x`. -/
@[simp, grind =] theorem toAsResiduatedLattice_ofAsResiduatedLattice {A : Type*}
    (x : AsResiduatedLattice A) : toAsResiduatedLattice (ofAsResiduatedLattice x) = x := rfl

/-- Round-trip cancellation `ofAsResiduatedLattice (toAsResiduatedLattice x) = x`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_toAsResiduatedLattice {A : Type*} (x : A) :
    ofAsResiduatedLattice (toAsResiduatedLattice x) = x := rfl

/-- `AsResiduatedLattice A` inherits nontriviality from `A`. -/
instance instNontrivialAsResiduatedLattice {A : Type*} [Nontrivial A] :
    Nontrivial (AsResiduatedLattice A) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne A
  ⟨toAsResiduatedLattice x, toAsResiduatedLattice y, toAsResiduatedLattice.injective.ne hxy⟩

section Instances
variable {A : Type*} [MVAlgebra A]
/-- `AsResiduatedLattice A` is inhabited by `0`. -/
instance instInhabitedAsResiduatedLattice : Inhabited (AsResiduatedLattice A) :=
  ⟨toAsResiduatedLattice mvZero⟩

/-- Canonical distributive lattice structure on `AsResiduatedLattice A`. -/
instance instDistribLatticeAsResiduatedLattice : DistribLattice (AsResiduatedLattice A) where
  le x y := mvLe (ofAsResiduatedLattice x) (ofAsResiduatedLattice y)
  sup x y := toAsResiduatedLattice (mvSup (ofAsResiduatedLattice x) (ofAsResiduatedLattice y))
  inf x y := toAsResiduatedLattice (mvInf (ofAsResiduatedLattice x) (ofAsResiduatedLattice y))
  le_refl x := mvLe_refl (ofAsResiduatedLattice x)
  le_trans _ _ _ := mvLe_trans
  le_antisymm _ _ hxy hyx := ofAsResiduatedLattice.injective (mvLe_antisymm hxy hyx)
  le_sup_left x y := mvLe_mvSup_left (ofAsResiduatedLattice x) (ofAsResiduatedLattice y)
  le_sup_right x y := mvLe_mvSup_right (ofAsResiduatedLattice x) (ofAsResiduatedLattice y)
  sup_le _ _ _ := mvSup_le
  inf_le_left x y := mvInf_le_left (ofAsResiduatedLattice x) (ofAsResiduatedLattice y)
  inf_le_right x y := mvInf_le_right (ofAsResiduatedLattice x) (ofAsResiduatedLattice y)
  le_inf _ _ _ := le_mvInf
  le_sup_inf _ _ _ := by
    change mvLe (mvInf (mvSup _ _) (mvSup _ _)) (mvSup _ (mvInf _ _))
    rw [← mvSup_mvInf_left]; exact mvLe_refl _

/-- Canonical bounded order structure `(0, 1)` on `AsResiduatedLattice A`. -/
instance instBoundedOrderAsResiduatedLattice : BoundedOrder (AsResiduatedLattice A) :=
  { top := toAsResiduatedLattice mvOne, le_top := fun x ↦ mvLe_one (ofAsResiduatedLattice x)
    bot := toAsResiduatedLattice mvZero, bot_le := fun x ↦ zero_mvLe (ofAsResiduatedLattice x) }

/-- Canonical commutative residuated lattice structure `(⊙, →_W, 1)` on `AsResiduatedLattice A`. -/
instance instCommResiduatedLatticeAsResiduatedLattice :
    CommResiduatedLattice (AsResiduatedLattice A) where
  mul x y := toAsResiduatedLattice (mvMul (ofAsResiduatedLattice x) (ofAsResiduatedLattice y))
  one := toAsResiduatedLattice mvOne
  himp x y := toAsResiduatedLattice (mvImp (ofAsResiduatedLattice x) (ofAsResiduatedLattice y))
  mul_assoc _ _ _ := congrArg toAsResiduatedLattice (mvMul_assoc _ _ _)
  one_mul _ := congrArg toAsResiduatedLattice (one_mvMul _)
  mul_one _ := congrArg toAsResiduatedLattice (mvMul_one _)
  mul_comm _ _ := congrArg toAsResiduatedLattice (mvMul_comm _ _)
  mul_le_iff_le_himp := mvLe_mvMul_iff_mvLe_mvImp

/-- Order on `AsResiduatedLattice A` agrees with `mvLe` under `toAsResiduatedLattice`. -/
@[simp, grind =] theorem toAsResiduatedLattice_le_iff {x y : A} :
    toAsResiduatedLattice x ≤ toAsResiduatedLattice y ↔ mvLe x y := Iff.rfl

/-- `mvLe` on unwrapped elements agrees with the order on `AsResiduatedLattice A`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_le_iff {x y : AsResiduatedLattice A} :
    mvLe (ofAsResiduatedLattice x) (ofAsResiduatedLattice y) ↔ x ≤ y := Iff.rfl

/-- Unwrapping `⊥` in `AsResiduatedLattice A` gives `mvZero`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_bot :
    ofAsResiduatedLattice (⊥ : AsResiduatedLattice A) = mvZero := rfl

/-- Unwrapping `⊤` in `AsResiduatedLattice A` gives `mvOne`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_top :
    ofAsResiduatedLattice (⊤ : AsResiduatedLattice A) = mvOne := rfl

/-- Unwrapping `1` in `AsResiduatedLattice A` gives `mvOne`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_one :
    ofAsResiduatedLattice (1 : AsResiduatedLattice A) = mvOne := rfl

/-- Wrapping `mvZero` gives `⊥` in `AsResiduatedLattice A`. -/
@[simp, grind =] theorem toAsResiduatedLattice_mvZero :
    toAsResiduatedLattice (mvZero : A) = ⊥ := rfl

/-- Wrapping `mvOne` gives `1` in `AsResiduatedLattice A`. -/
@[simp, grind =] theorem toAsResiduatedLattice_mvOne : toAsResiduatedLattice (mvOne : A) = 1 := rfl

/-- Wrapping `mvSup` gives `⊔` in `AsResiduatedLattice A`. -/
@[simp, grind =] theorem toAsResiduatedLattice_mvSup (x y : A) :
    toAsResiduatedLattice (mvSup x y) = toAsResiduatedLattice x ⊔ toAsResiduatedLattice y := rfl

/-- Wrapping `mvInf` gives `⊓` in `AsResiduatedLattice A`. -/
@[simp, grind =] theorem toAsResiduatedLattice_mvInf (x y : A) :
    toAsResiduatedLattice (mvInf x y) = toAsResiduatedLattice x ⊓ toAsResiduatedLattice y := rfl

/-- Wrapping `mvMul` gives `*` in `AsResiduatedLattice A`. -/
@[simp, grind =] theorem toAsResiduatedLattice_mvMul (x y : A) :
    toAsResiduatedLattice (mvMul x y) = toAsResiduatedLattice x * toAsResiduatedLattice y := rfl

/-- Wrapping `mvImp` gives `⇨` in `AsResiduatedLattice A`. -/
@[simp, grind =] theorem toAsResiduatedLattice_mvImp (x y : A) :
    toAsResiduatedLattice (mvImp x y) = toAsResiduatedLattice x ⇨ toAsResiduatedLattice y := rfl

/-- Unwrapping `⊔` in `AsResiduatedLattice A` gives `mvSup`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_sup (x y : AsResiduatedLattice A) :
    ofAsResiduatedLattice (x ⊔ y) = mvSup (ofAsResiduatedLattice x) (ofAsResiduatedLattice y) := rfl

/-- Unwrapping `⊓` in `AsResiduatedLattice A` gives `mvInf`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_inf (x y : AsResiduatedLattice A) :
    ofAsResiduatedLattice (x ⊓ y) = mvInf (ofAsResiduatedLattice x) (ofAsResiduatedLattice y) := rfl

/-- Unwrapping `*` in `AsResiduatedLattice A` gives `mvMul`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_mul (x y : AsResiduatedLattice A) :
    ofAsResiduatedLattice (x * y) = mvMul (ofAsResiduatedLattice x) (ofAsResiduatedLattice y) := rfl

/-- Unwrapping `⇨` in `AsResiduatedLattice A` gives `mvImp`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_himp (x y : AsResiduatedLattice A) :
    ofAsResiduatedLattice (x ⇨ y) = mvImp (ofAsResiduatedLattice x) (ofAsResiduatedLattice y) := rfl

end Instances
end AsResiduatedLattice

end MVAlgebra
/-- Bundled MV-algebra homomorphisms `f : A → B` preserving `mvZero`, `mvNeg`, and `mvAdd`. -/
structure MVHom (A B : Type*) [MVAlgebra A] [MVAlgebra B] where
  /-- Underlying function of an MV-homomorphism. -/
  toFun : A → B
  /-- Preservation of `mvZero`. -/
  map_mvZero' : toFun MVAlgebra.mvZero = MVAlgebra.mvZero
  /-- Preservation of `mvNeg`. -/
  map_mvNeg' (x : A) : toFun (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (toFun x)
  /-- Preservation of `mvAdd`. -/
  map_mvAdd' (x y : A) : toFun (MVAlgebra.mvAdd x y) = MVAlgebra.mvAdd (toFun x) (toFun y)

namespace MVHom
section Basic
variable {A B C D : Type*} [MVAlgebra A] [MVAlgebra B] [MVAlgebra C] [MVAlgebra D]
/-- Function coercion for bundled MV-homomorphisms. -/
instance instFunLike : FunLike (MVHom A B) A B :=
  ⟨MVHom.toFun, fun | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl⟩

/-- The `toFun` field of an MV-homomorphism agrees with its function coercion. -/
@[simp] theorem toFun_eq_coe (f : MVHom A B) : f.toFun = f := rfl

/-- Coercion of a constructed `MVHom` recovers its underlying function. -/
@[simp] theorem coe_mk (f : A → B) (h₀ h₁ h₂) : ⇑(⟨f, h₀, h₁, h₂⟩ : MVHom A B) = f := rfl

/-- Two MV-homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : MVHom A B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- MV-homomorphisms preserve `mvZero`. -/
@[simp, grind =] theorem map_mvZero (f : MVHom A B) :
    f MVAlgebra.mvZero = MVAlgebra.mvZero := f.map_mvZero'

/-- MV-homomorphisms preserve `mvNeg`. -/
@[simp, grind =] theorem map_mvNeg (f : MVHom A B) (x : A) :
    f (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (f x) := f.map_mvNeg' x

/-- MV-homomorphisms preserve `mvAdd`. -/
@[simp, grind =] theorem map_mvAdd (f : MVHom A B) (x y : A) :
    f (MVAlgebra.mvAdd x y) = MVAlgebra.mvAdd (f x) (f y) := f.map_mvAdd' x y

/-- MV-homomorphisms preserve `mvOne`. -/
@[simp, grind =] theorem map_mvOne (f : MVHom A B) : f MVAlgebra.mvOne = MVAlgebra.mvOne := by
  rw [MVAlgebra.mvOne_def, map_mvNeg, map_mvZero, ← MVAlgebra.mvOne_def]

/-- MV-homomorphisms preserve Łukasiewicz conjunction `mvMul`. -/
@[simp, grind =] theorem map_mvMul (f : MVHom A B) (x y : A) :
    f (MVAlgebra.mvMul x y) = MVAlgebra.mvMul (f x) (f y) := by simp [MVAlgebra.mvMul_def]

/-- MV-homomorphisms preserve truncated difference `mvSub`. -/
@[simp, grind =] theorem map_mvSub (f : MVHom A B) (x y : A) :
    f (MVAlgebra.mvSub x y) = MVAlgebra.mvSub (f x) (f y) := by simp [MVAlgebra.mvSub_def]

/-- MV-homomorphisms preserve Wajsberg implication `mvImp`. -/
@[simp, grind =] theorem map_mvImp (f : MVHom A B) (x y : A) :
    f (MVAlgebra.mvImp x y) = MVAlgebra.mvImp (f x) (f y) := by simp [MVAlgebra.mvImp_def]

/-- MV-homomorphisms preserve the derived join `mvSup`. -/
@[simp, grind =] theorem map_mvSup (f : MVHom A B) (x y : A) :
    f (MVAlgebra.mvSup x y) = MVAlgebra.mvSup (f x) (f y) := by simp [MVAlgebra.mvSup_def]

/-- MV-homomorphisms preserve the derived meet `mvInf`. -/
@[simp, grind =] theorem map_mvInf (f : MVHom A B) (x y : A) :
    f (MVAlgebra.mvInf x y) = MVAlgebra.mvInf (f x) (f y) := by simp [MVAlgebra.mvInf_def]

/-- Every MV-homomorphism is monotone with respect to `MVAlgebra.mvLe`. -/
theorem map_mvLe (f : MVHom A B) {x y : A} (h : MVAlgebra.mvLe x y) :
    MVAlgebra.mvLe (f x) (f y) := by
  rw [MVAlgebra.mvLe_def] at h ⊢; rw [← map_mvNeg, ← map_mvAdd, h, map_mvOne]

variable (A) in
/-- Identity MV-homomorphism on `A`. -/
protected def id : MVHom A A := ⟨_root_.id, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `MVHom A A` is inhabited by `MVHom.id A`. -/
instance instInhabited : Inhabited (MVHom A A) := ⟨MVHom.id A⟩

/-- Coercion of `MVHom.id A` is the identity function. -/
@[simp, grind =] theorem coe_id : ⇑(MVHom.id A) = _root_.id := rfl

/-- Evaluation of `MVHom.id A` at an element `x`. -/
@[simp, grind =] theorem id_apply (x : A) : MVHom.id A x = x := rfl

/-- Composition of MV-homomorphisms. -/
def comp (g : MVHom B C) (f : MVHom A B) : MVHom A C :=
  ⟨fun x ↦ g (f x), by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Coercion of a composition `g.comp f` is function composition `g ∘ f`. -/
@[simp, grind =] theorem coe_comp (g : MVHom B C) (f : MVHom A B) : ⇑(g.comp f) = g ∘ f := rfl

/-- Evaluation of a composition `g.comp f` at an element `x`. -/
@[simp, grind =] theorem comp_apply (g : MVHom B C) (f : MVHom A B) (x : A) :
    (g.comp f) x = g (f x) := rfl

/-- Composition of MV-homomorphisms is associative. -/
@[simp, grind =] theorem comp_assoc (h : MVHom C D) (g : MVHom B C) (f : MVHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for composition of MV-homomorphisms. -/
@[simp, grind =] theorem comp_id (f : MVHom A B) : f.comp (MVHom.id A) = f := rfl

/-- Left identity law for composition of MV-homomorphisms. -/
@[simp, grind =] theorem id_comp (f : MVHom A B) : (MVHom.id B).comp f = f := rfl

end Basic
end MVHom

/-! ### Section 3: Riesz Refinement in Abelian Lattice-Ordered Groups -/

section RieszRefinement
variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
/-- The `2 × 2` Riesz refinement property in an abelian lattice-ordered group. -/
theorem exists_riesz_two_by_two {x₁ x₂ y₁ y₂ : G}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hsum : x₁ + x₂ = y₁ + y₂) :
    ∃ z₁₁ z₁₂ z₂₁ z₂₂ : G, 0 ≤ z₁₁ ∧ 0 ≤ z₁₂ ∧ 0 ≤ z₂₁ ∧ 0 ≤ z₂₂ ∧
      z₁₁ + z₁₂ = x₁ ∧ z₂₁ + z₂₂ = x₂ ∧ z₁₁ + z₂₁ = y₁ ∧ z₁₂ + z₂₂ = y₂ := by
  let z₁₁ := x₁ ⊓ y₁
  have hxy : x₂ - y₁ + x₁ = y₂ := by
    rw [show x₂ - y₁ + x₁ = x₁ + x₂ - y₁ by abel, hsum]; abel
  have hz₂₂_eq : x₂ - (y₁ - z₁₁) = y₂ ⊓ x₂ := by
    rw [show x₂ - (y₁ - z₁₁) = x₂ - y₁ + (x₁ ⊓ y₁) by dsimp [z₁₁]; abel,
      add_inf, hxy, sub_add_cancel]
  refine ⟨z₁₁, x₁ - z₁₁, y₁ - z₁₁, x₂ - (y₁ - z₁₁), le_inf hx₁ hy₁,
    sub_nonneg.mpr inf_le_left, sub_nonneg.mpr inf_le_right, hz₂₂_eq ▸ le_inf hy₂ hx₂,
    by abel, by abel, by abel, ?_⟩
  rw [show x₁ - z₁₁ + (x₂ - (y₁ - z₁₁)) = x₁ + x₂ - y₁ by abel, hsum]; abel

private lemma exists_riesz_two_by_fin :
    ∀ {s : ℕ} {a b : G} {y : Fin s → G}, 0 ≤ a → 0 ≤ b → (∀ j, 0 ≤ y j) → a + b = ∑ j, y j →
      ∃ z₁ z₂ : Fin s → G, (∀ j, 0 ≤ z₁ j) ∧ (∀ j, 0 ≤ z₂ j) ∧
        ∑ j, z₁ j = a ∧ ∑ j, z₂ j = b ∧ ∀ j, z₁ j + z₂ j = y j
  | 0, a, b, _, ha, hb, _, hsum => by
    rw [Fin.sum_univ_zero] at hsum
    exact ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      by simp [le_antisymm ((le_add_of_nonneg_right hb).trans_eq hsum) ha],
      by simp [le_antisymm ((le_add_of_nonneg_left ha).trans_eq hsum) hb], fun j ↦ j.elim0⟩
  | s + 1, a, b, y, ha, hb, hy, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    obtain ⟨c₁, u₁, c₂, u₂, hc₁, hu₁, hc₂, hu₂, h_a, h_b, h_y0, h_Y⟩ :=
      exists_riesz_two_by_two ha hb (hy 0) (Finset.sum_nonneg fun j _ ↦ hy j.succ) hsum
    obtain ⟨w₁, w₂, hw₁, hw₂, h_u₁, h_u₂, h_wy⟩ :=
      exists_riesz_two_by_fin hu₁ hu₂ (fun j ↦ hy j.succ) h_Y
    exact ⟨Fin.cons c₁ w₁, Fin.cons c₂ w₂, Fin.cases hc₁ hw₁, Fin.cases hc₂ hw₂,
      by rw [Fin.sum_univ_succ, Fin.cons_zero]; simpa [h_u₁] using h_a,
      by rw [Fin.sum_univ_succ, Fin.cons_zero]; simpa [h_u₂] using h_b, Fin.cases h_y0 h_wy⟩

/-- Matrix Riesz refinement for non-negative finite sums in an abelian lattice-ordered group. -/
theorem exists_riesz_matrix {r s : ℕ} {x : Fin r → G} {y : Fin s → G}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hsum : ∑ i, x i = ∑ j, y j) :
    ∃ z : Fin r → Fin s → G,
      (∀ i j, 0 ≤ z i j) ∧ (∀ i, ∑ j, z i j = x i) ∧ (∀ j, ∑ i, z i j = y j) := by
  induction r generalizing y with
  | zero =>
    rw [Fin.sum_univ_zero] at hsum
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ by
      simp [le_antisymm ((Finset.single_le_sum (fun k _ ↦ hy k)
        (Finset.mem_univ j)).trans_eq hsum.symm) (hy j)]⟩
  | succ r ih =>
    rw [Fin.sum_univ_succ] at hsum
    obtain ⟨z₀, w, hz₀, hw, hz₀_sum, hw_sum, hzw⟩ :=
      exists_riesz_two_by_fin (hx 0) (Finset.sum_nonneg fun i _ ↦ hx i.succ) hy hsum
    obtain ⟨z', hz', hz'_row, hz'_col⟩ := ih (fun i ↦ hx i.succ) hw hw_sum.symm
    refine ⟨Fin.cons z₀ z', Fin.cases hz₀ hz', Fin.cases hz₀_sum hz'_row, fun j ↦ ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simpa [hz'_col j] using hzw j

end RieszRefinement

/-! ### Section 4: Mundici's Unit-Interval Functor `Γ` -/

section MundiciUnitInterval
variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

namespace MVAlgebra
/-- Every element `u : {g : G // 0 ≤ g}` of the positive cone carries `Fact (0 ≤ u.1)`. -/
instance instFactNonnegSubtype (u : {g : G // 0 ≤ g}) : Fact (0 ≤ u.val) := ⟨u.property⟩

/-- Mundici's unit-interval MV-algebra `Γ(G, u)` on `Set.Icc (0 : G) u`. -/
instance instMVAlgebraIcc (u : G) [Fact (0 ≤ u)] : MVAlgebra (Set.Icc (0 : G) u) where
  mvAdd x y := ⟨((x : G) +
      y) ⊓ u, le_inf (add_nonneg x.property.1 y.property.1) Fact.out, inf_le_right⟩
  mvNeg x := ⟨u - x, sub_nonneg.mpr x.property.2, sub_le_self u x.property.1⟩
  mvZero := ⟨0, le_rfl, Fact.out⟩
  mvAdd_assoc x y z := Subtype.ext <| by
    dsimp only
    rw [inf_add, inf_assoc, inf_eq_right.mpr (le_add_of_nonneg_right z.property.1),
      add_inf, inf_assoc, inf_eq_right.mpr (le_add_of_nonneg_left x.property.1), add_assoc]
  mvAdd_comm x y := Subtype.ext (by dsimp only; rw [add_comm])
  mvAdd_zero x := Subtype.ext (by dsimp only; rw [add_zero]; exact inf_eq_left.mpr x.property.2)
  mvNeg_neg x := Subtype.ext (sub_sub_cancel u x)
  mvAdd_neg_zero x := Subtype.ext <| by
    dsimp only; rw [sub_zero]; exact inf_eq_right.mpr (le_add_of_nonneg_left x.property.1)
  lukasiewicz x y := by
    have hjoin (a b : Set.Icc (0 : G) u) :
        (u - ((u - (a : G) + b) ⊓ u) + b) ⊓ u = (a : G) ⊔ b := by
      have h1 : u - ((u - (a : G) + b) ⊓ u) = ((a : G) - b) ⊔ 0 := by
        rw [sub_inf, sub_self]; congr 1; abel
      rw [h1, sup_add, sub_add_cancel, zero_add]; exact inf_eq_left.mpr
          (sup_le a.property.2 b.property.2)
    ext; dsimp only; rw [hjoin x y, hjoin y x, sup_comm]
end MVAlgebra

section IccLemmas
variable {u : G} [Fact (0 ≤ u)]
/-- Coercion of `mvZero` in `Set.Icc (0 : G) u` is `0`. -/
@[simp] theorem coe_mvZero_icc : ((MVAlgebra.mvZero : Set.Icc (0 : G) u) : G) = 0 := rfl

/-- Coercion of `mvOne` in `Set.Icc (0 : G) u` is `u`. -/
@[simp] theorem coe_mvOne_icc : ((MVAlgebra.mvOne : Set.Icc (0 : G) u) : G) = u := sub_zero u

/-- Coercion of `mvAdd x y` in `Set.Icc (0 : G) u` is `((x : G) + y) ⊓ u`. -/
@[simp, grind =] theorem coe_mvAdd_icc (x y : Set.Icc (0 : G) u) :
    ((MVAlgebra.mvAdd x y : Set.Icc (0 : G) u) : G) = ((x : G) + y) ⊓ u := rfl

/-- Coercion of `mvNeg x` in `Set.Icc (0 : G) u` is `u - x`. -/
@[simp, grind =] theorem coe_mvNeg_icc (x : Set.Icc (0 : G) u) :
    ((MVAlgebra.mvNeg x : Set.Icc (0 : G) u) : G) = u - x := rfl

/-- On `Set.Icc (0 : G) u`, the natural MV-order coincides with the ambient order of `G`. -/
@[simp, grind =] theorem mvLe_icc_iff {x y : Set.Icc (0 : G) u} : MVAlgebra.mvLe x y ↔ x ≤ y := by
  rw [MVAlgebra.mvLe_def, Subtype.ext_iff, coe_mvAdd_icc, coe_mvNeg_icc, coe_mvOne_icc,
    inf_eq_right, Subtype.mk_le_mk]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := add_le_add_right h (x : G)
    rw [show (x : G) + (u - x + y) = y + u by abel] at h'; exact le_of_add_le_add_right h'
  · exact (by abel : u = (x : G) + u - x).trans_le
      ((sub_le_sub_right (add_le_add_left h u) x).trans_eq (by abel))

/-- On `Set.Icc (0 : G) u`, the derived MV-join coincides with `(x : G) ⊔ y`. -/
@[simp, grind =] theorem coe_mvSup_icc (x y : Set.Icc (0 : G) u) :
    ((MVAlgebra.mvSup x y : Set.Icc (0 : G) u) : G) = (x : G) ⊔ y := by
  rw [MVAlgebra.mvSup_def, coe_mvAdd_icc, coe_mvNeg_icc, coe_mvAdd_icc, coe_mvNeg_icc,
    sub_inf, sub_self]
  have hsub : u - (u - (x : G) + y) = (x : G) - y := by abel
  rw [hsub, sup_add, sub_add_cancel, zero_add]; exact inf_eq_left.mpr
      (sup_le x.property.2 y.property.2)

/-- On `Set.Icc (0 : G) u`, the derived MV-meet coincides with `(x : G) ⊓ y`. -/
@[simp, grind =] theorem coe_mvInf_icc (x y : Set.Icc (0 : G) u) :
    ((MVAlgebra.mvInf x y : Set.Icc (0 : G) u) : G) = (x : G) ⊓ y := by
  rw [MVAlgebra.mvInf_def, coe_mvNeg_icc, coe_mvSup_icc, coe_mvNeg_icc, coe_mvNeg_icc,
    sub_sup, sub_sub_cancel, sub_sub_cancel]

/-- On `Set.Icc (0 : G) u`, Łukasiewicz conjunction is `((x : G) + y - u) ⊔ 0`. -/
@[simp, grind =] theorem coe_mvMul_icc (x y : Set.Icc (0 : G) u) :
    ((MVAlgebra.mvMul x y : Set.Icc (0 : G) u) : G) = ((x : G) + y - u) ⊔ 0 := by
  rw [MVAlgebra.mvMul_def, coe_mvNeg_icc, coe_mvAdd_icc, coe_mvNeg_icc, coe_mvNeg_icc,
    sub_inf, sub_self]; congr 1; abel

end IccLemmas
end MundiciUnitInterval

/-! ### Section 5: Strong Order Units, Unital `ℓ`-Group Homomorphisms, and Equivalence -/

/-- Bundled unital lattice-ordered group homomorphisms `(G, u) → (H, v)` preserving `u ↦ v`. -/
structure UnitalLGroupHom (G H : Type*) [AddCommGroup G] [Lattice G] [AddCommGroup H] [Lattice H]
    (u : G) (v : H) extends G →+ H, LatticeHom G H where
  /-- Preservation of the distinguished unit `φ u = v`. -/
  map_unit' : toFun u = v
/-- Reinterpret a unital lattice-ordered group homomorphism as a lattice homomorphism. -/
add_decl_doc UnitalLGroupHom.toLatticeHom

namespace UnitalLGroupHom
section Basic
variable {G H K L : Type*} [AddCommGroup G] [Lattice G] [AddCommGroup H] [Lattice H]
  [AddCommGroup K] [Lattice K] [AddCommGroup L] [Lattice L] {u : G} {v : H} {w : K} {t : L}
/-- Function coercion for unital lattice-ordered group homomorphisms. -/
instance instFunLike : FunLike (UnitalLGroupHom G H u v) G H where
  coe φ := φ.toFun
  coe_injective | ⟨⟨⟨_, _⟩, _⟩, _, _, _⟩, ⟨⟨⟨_, _⟩, _⟩, _, _, _⟩, rfl => rfl

/-- Unital lattice-ordered group homomorphisms form an `AddMonoidHomClass`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (UnitalLGroupHom G H u v) G H :=
  { map_add := fun φ ↦ φ.map_add', map_zero := fun φ ↦ φ.map_zero' }

/-- Unital lattice-ordered group homomorphisms form a `LatticeHomClass`. -/
instance instLatticeHomClass : LatticeHomClass (UnitalLGroupHom G H u v) G H :=
  { map_sup := fun φ ↦ φ.map_sup', map_inf := fun φ ↦ φ.map_inf' }

/-- The `toFun` field of a unital lattice-ordered group homomorphism agrees with its coercion. -/
@[simp] theorem toFun_eq_coe (φ : UnitalLGroupHom G H u v) : φ.toFun = φ := rfl

/-- Coercion of `φ.toAddMonoidHom` agrees with coercion of `φ`. -/
@[simp] theorem coe_toAddMonoidHom (φ : UnitalLGroupHom G H u v) : ⇑φ.toAddMonoidHom = φ := rfl

/-- Coercion of `φ.toLatticeHom` agrees with coercion of `φ`. -/
@[simp] theorem coe_toLatticeHom (φ : UnitalLGroupHom G H u v) : ⇑φ.toLatticeHom = φ := rfl

/-- Two unital lattice-ordered group homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {φ ψ : UnitalLGroupHom G H u v} (h : ∀ g, φ g = ψ g) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Unital lattice-ordered group homomorphisms map the distinguished unit `u` to `v`. -/
@[simp, grind =] theorem map_unit (φ : UnitalLGroupHom G H u v) : φ u = v := φ.map_unit'

/-- Unital lattice-ordered group homomorphisms preserve `0`. -/
@[simp, grind =] theorem map_zero (φ : UnitalLGroupHom G H u v) : φ 0 = 0 := φ.map_zero'

/-- Unital lattice-ordered group homomorphisms preserve addition. -/
@[simp, grind =] theorem map_add (φ : UnitalLGroupHom G H u v) (a b : G) : φ (a + b) = φ a + φ b :=
  φ.map_add' a b

/-- Unital lattice-ordered group homomorphisms preserve additive negation. -/
@[simp, grind =] theorem map_neg (φ : UnitalLGroupHom G H u v) (a : G) : φ (-a) = -φ a :=
  φ.toAddMonoidHom.map_neg a

/-- Unital lattice-ordered group homomorphisms preserve subtraction. -/
@[simp, grind =] theorem map_sub (φ : UnitalLGroupHom G H u v) (a b : G) : φ (a - b) = φ a - φ b :=
  φ.toAddMonoidHom.map_sub a b

/-- Unital lattice-ordered group homomorphisms preserve binary joins. -/
@[grind =] protected theorem map_sup (φ : UnitalLGroupHom G H u v) (a b : G) :
    φ (a ⊔ b) = φ a ⊔ φ b := φ.map_sup' a b

/-- Unital lattice-ordered group homomorphisms preserve binary meets. -/
@[grind =] protected theorem map_inf (φ : UnitalLGroupHom G H u v) (a b : G) :
    φ (a ⊓ b) = φ a ⊓ φ b := φ.map_inf' a b

variable (G u) in
/-- Identity unital lattice-ordered group homomorphism on `(G, u)`. -/
protected def id : UnitalLGroupHom G G u u := ⟨⟨⟨_root_.id, rfl⟩, fun _ _ ↦ rfl⟩,
  fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- `UnitalLGroupHom G G u u` is inhabited by `UnitalLGroupHom.id G u`. -/
instance instInhabited : Inhabited (UnitalLGroupHom G G u u) := ⟨UnitalLGroupHom.id G u⟩

/-- Coercion of `UnitalLGroupHom.id G u` is the identity function. -/
@[simp, grind =] theorem coe_id : ⇑(UnitalLGroupHom.id G u) = _root_.id := rfl

/-- Evaluation of `UnitalLGroupHom.id G u` at an element `g`. -/
@[simp, grind =] theorem id_apply (g : G) : UnitalLGroupHom.id G u g = g := rfl

/-- Composition of unital lattice-ordered group homomorphisms. -/
def comp (ψ : UnitalLGroupHom H K v w) (φ : UnitalLGroupHom G H u v) : UnitalLGroupHom G K u w :=
  ⟨⟨⟨fun g ↦ ψ (φ g), by simp⟩, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp, fun _ _ ↦ by simp, by simp⟩

/-- Coercion of a composition `ψ.comp φ` is function composition `ψ ∘ φ`. -/
@[simp, grind =] theorem coe_comp (ψ : UnitalLGroupHom H K v w) (φ : UnitalLGroupHom G H u v) :
    ⇑(ψ.comp φ) = ψ ∘ φ := rfl

/-- Evaluation of a composition `ψ.comp φ` at an element `g`. -/
@[simp, grind =] theorem comp_apply (ψ : UnitalLGroupHom H K v w) (φ : UnitalLGroupHom G H u v)
    (g : G) : (ψ.comp φ) g = ψ (φ g) := rfl

/-- Composition of unital lattice-ordered group homomorphisms is associative. -/
@[simp, grind =] theorem comp_assoc (χ : UnitalLGroupHom K L w t) (ψ : UnitalLGroupHom H K v w)
    (φ : UnitalLGroupHom G H u v) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

/-- Right identity law for composition of unital lattice-ordered group homomorphisms. -/
@[simp, grind =] theorem comp_id (φ : UnitalLGroupHom G H u v) :
    φ.comp (UnitalLGroupHom.id G u) = φ := rfl

/-- Left identity law for composition of unital lattice-ordered group homomorphisms. -/
@[simp, grind =] theorem id_comp (φ : UnitalLGroupHom G H u v) :
    (UnitalLGroupHom.id H v).comp φ = φ := rfl

end Basic
end UnitalLGroupHom

section MundiciFunctor
variable {G H : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
  [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
/-- Mundici's restriction `Γ(φ)` from `UnitalLGroupHom G H u.1 v.1` to unit-interval MV-homs. -/
def mundiciGammaHom (u : {g : G // 0 ≤ g}) (v : {h : H // 0 ≤ h})
    (φ : UnitalLGroupHom G H u.val v.val) : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val) :=
  ⟨fun x ↦ ⟨φ x.val, by simpa using OrderHomClass.mono φ x.property.1,
    by simpa using OrderHomClass.mono φ x.property.2⟩,
    by ext; simp, fun _ ↦ by ext; simp, fun _ _ ↦ by ext; simp⟩

/-- Pointwise definition of `mundiciGammaHom u v φ`. -/
theorem mundiciGammaHom_def (u : {g : G // 0 ≤ g}) (v : {h : H // 0 ≤ h})
    (φ : UnitalLGroupHom G H u.val v.val) (x : Set.Icc (0 : G) u.val) :
    mundiciGammaHom u v φ x =
      ⟨φ x.val, by simpa using OrderHomClass.mono φ x.property.1,
        by simpa using OrderHomClass.mono φ x.property.2⟩ := rfl

/-- Underlying value of `mundiciGammaHom u v φ x` in `H` is `φ x.1`. -/
@[simp, grind =] theorem coe_mundiciGammaHom_apply (u : {g : G // 0 ≤ g}) (v : {h : H // 0 ≤ h})
    (φ : UnitalLGroupHom G H u.val v.val) (x : Set.Icc (0 : G) u.val) :
    ((mundiciGammaHom u v φ x : Set.Icc (0 : H) v.val) : H) = φ x.val := rfl

/-- `mundiciGammaHom` sends the identity homomorphism to the identity MV-homomorphism. -/
@[simp, grind =] theorem mundiciGammaHom_id (u : {g : G // 0 ≤ g}) :
    mundiciGammaHom u u (UnitalLGroupHom.id G u.val) = MVHom.id (Set.Icc (0 : G) u.val) := rfl

/-- `mundiciGammaHom` preserves composition of homomorphisms. -/
@[simp, grind =] theorem mundiciGammaHom_comp {K : Type*} [AddCommGroup K] [Lattice K]
    [IsOrderedAddMonoid K] (u : {g : G // 0 ≤ g}) (v : {h : H // 0 ≤ h}) (w : {k : K // 0 ≤ k})
    (ψ : UnitalLGroupHom H K v.val w.val) (φ : UnitalLGroupHom G H u.val v.val) :
    mundiciGammaHom u w (ψ.comp φ) = (mundiciGammaHom v w ψ).comp (mundiciGammaHom u v φ) := rfl

private def mundiciSlice (u : {g : G // 0 ≤ g}) (g : G) (k : ℕ) : Set.Icc (0 : G) u.val :=
  ⟨((g - k • u.val) ⊔ 0) ⊓ u.val, le_inf le_sup_right u.property, inf_le_right⟩

private lemma mundiciSlice_step (u : {g : G // 0 ≤ g}) (g : G) (k : ℕ) :
    ((g - k • u.val) ⊔ 0) - (mundiciSlice u g k : G) = (g - (k + 1) • u.val) ⊔ 0 := by
  dsimp [mundiciSlice]
  rw [sub_inf, sub_self, sup_sub, zero_sub, sup_comm 0 _, sup_assoc,
    sup_eq_right.mpr (neg_nonpos.mpr u.property), succ_nsmul]; congr 1; abel

private lemma sum_mundiciSlice {u : {g : G // 0 ≤ g}} {g : G} (hg : 0 ≤ g) {n : ℕ}
    (hgn : g ≤ n • u.val) : ∑ k : Fin n, (mundiciSlice u g k : G) = g := by
  have htele (m : ℕ) : ∑ k ∈ Finset.range m, (mundiciSlice u g k : G) =
      ((g - (0 : ℕ) • u.val) ⊔ 0) - ((g - m • u.val) ⊔ 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show (mundiciSlice u g m : G) =
        ((g - m • u.val) ⊔ 0) - ((g - (m + 1) • u.val) ⊔ 0) by rw [← mundiciSlice_step]; abel]; abel
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (mundiciSlice u g k : G)), htele n, zero_nsmul, sub_zero,
    sup_eq_left.mpr hg, sup_eq_right.mpr (sub_nonpos.mpr hgn), sub_zero]

private lemma pos_sub_neg_part (g : G) : (g ⊔ 0) - ((-g) ⊔ 0) = g := by
  rw [sub_eq_add_neg, neg_sup, neg_neg, neg_zero, add_comm, inf_add_sup, add_zero]

/-- Faithfulness of Mundici's `Γ` when `u` is a strong order unit of `G`. -/
theorem mundiciGammaHom_injective (u : {g : G // 0 ≤ g}) (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val)
    (v : {h : H // 0 ≤ h}) : Function.Injective (mundiciGammaHom u v) := by
  intro φ ψ hEq
  have hpos : ∀ g : G, 0 ≤ g → φ g = ψ g := fun g hg ↦ by
    obtain ⟨n, hn⟩ := hu g
    rw [← sum_mundiciSlice (u := u) hg hn, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      congrArg Subtype.val (DFunLike.congr_fun hEq (mundiciSlice u g k))
  ext g
  rw [← pos_sub_neg_part g, map_sub, map_sub, hpos (g ⊔ 0) le_sup_right,
    hpos ((-g) ⊔ 0) le_sup_right]

private lemma mvHom_icc_map_add {u : {g : G // 0 ≤ g}} {v : {h : H // 0 ≤ h}}
    (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) {a b : G}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ u.val) :
    (f ⟨a + b, add_nonneg ha hb, hab⟩ : H) =
      (f ⟨a, ha, (le_add_of_nonneg_right hb).trans hab⟩ : H) +
        (f ⟨b, hb, (le_add_of_nonneg_left ha).trans hab⟩ : H) := by
  let xa : Set.Icc (0 : G) u.val := ⟨a, ha, (le_add_of_nonneg_right hb).trans hab⟩
  let xb : Set.Icc (0 : G) u.val := ⟨b, hb, (le_add_of_nonneg_left ha).trans hab⟩
  have hmul : MVAlgebra.mvMul xa xb = MVAlgebra.mvZero := by
    ext; rw [coe_mvMul_icc, coe_mvZero_icc]; exact sup_eq_right.mpr (sub_nonpos.mpr hab)
  have hadd : MVAlgebra.mvAdd xa xb = ⟨a + b, add_nonneg ha hb, hab⟩ :=
    Subtype.ext (inf_eq_left.mpr hab)
  have hfmul : ((f (MVAlgebra.mvMul xa xb) : Set.Icc (0 : H) v.val) : H) = 0 := by
    rw [hmul, f.map_mvZero, coe_mvZero_icc]
  rw [f.map_mvMul, coe_mvMul_icc] at hfmul
  have hfadd := congrArg Subtype.val (f.map_mvAdd xa xb)
  rwa [hadd, coe_mvAdd_icc, inf_eq_left.mpr (sub_nonpos.mp (sup_eq_right.mp hfmul))] at hfadd

private lemma mvHom_icc_map_sum {u : {g : G // 0 ≤ g}} {v : {h : H // 0 ≤ h}}
    (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) :
    ∀ {m : ℕ} (w : Fin m → G) (hw : ∀ t, 0 ≤ w t) (hsum : ∑ t, w t ≤ u.val),
      (f ⟨∑ t, w t, Finset.sum_nonneg fun t _ ↦ hw t, hsum⟩ : H) =
        ∑ t, (f ⟨w t, hw t,
          (Finset.single_le_sum (fun k _ ↦ hw k) (Finset.mem_univ t)).trans hsum⟩ : H)
  | 0, _, _, _ => by simp only [Fin.sum_univ_zero]; exact congrArg Subtype.val f.map_mvZero
  | m + 1, w, hw, hsum => by
    have hsum' : w 0 + ∑ t : Fin m, w t.succ ≤ u.val := by simpa only [Fin.sum_univ_succ] using hsum
    have hW : 0 ≤ ∑ t : Fin m, w t.succ := Finset.sum_nonneg fun t _ ↦ hw t.succ
    rw [show (⟨∑ t, w t, Finset.sum_nonneg fun t _ ↦ hw t, hsum⟩ : Set.Icc (0 : G) u.val) =
        ⟨w 0 + ∑ t : Fin m, w t.succ, add_nonneg (hw 0) hW, hsum'⟩ from
        Subtype.ext (Fin.sum_univ_succ w),
      mvHom_icc_map_add f (hw 0) hW hsum', mvHom_icc_map_sum f (fun t ↦ w t.succ)
        (fun t ↦ hw t.succ) ((le_add_of_nonneg_left (hw 0)).trans hsum'), Fin.sum_univ_succ]

private lemma mvHom_icc_sum_congr {u : {g : G // 0 ≤ g}} {v : {h : H // 0 ≤ h}}
    (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val))
    {r s : ℕ} {x : Fin r → Set.Icc (0 : G) u.val} {y : Fin s → Set.Icc (0 : G) u.val}
    (hsum : ∑ i, (x i : G) = ∑ j, (y j : G)) : ∑ i, (f (x i) : H) = ∑ j, (f (y j) : H) := by
  obtain ⟨z, hz0, hzx, hzy⟩ :=
      exists_riesz_matrix (fun i ↦ (x i).property.1) (fun j ↦ (y j).property.1) hsum
  have hzu : ∀ i j, z i j ≤ u.val := fun i j ↦
    ((Finset.single_le_sum (fun k _ ↦ hz0 i k) (Finset.mem_univ j)).trans_eq (hzx i)).trans
      (x i).property.2
  have hrow (i : Fin r) : (f (x i) : H) = ∑ j, (f ⟨z i j, hz0 i j, hzu i j⟩ : H) := by
    conv_lhs => rw [show x i = ⟨∑ j, z i j, Finset.sum_nonneg fun j _ ↦ hz0 i j,
      (hzx i).symm ▸ (x i).property.2⟩ from Subtype.ext (hzx i).symm]
    exact mvHom_icc_map_sum f (fun j ↦ z i j) (fun j ↦ hz0 i j) ((hzx i).symm ▸ (x i).property.2)
  have hcol (j : Fin s) : (f (y j) : H) = ∑ i, (f ⟨z i j, hz0 i j, hzu i j⟩ : H) := by
    conv_lhs => rw [show y j = ⟨∑ i, z i j, Finset.sum_nonneg fun i _ ↦ hz0 i j,
      (hzy j).symm ▸ (y j).property.2⟩ from Subtype.ext (hzy j).symm]
    exact mvHom_icc_map_sum f (fun i ↦ z i j) (fun i ↦ hz0 i j) ((hzy j).symm ▸ (y j).property.2)
  simp_rw [hrow, hcol]; exact Finset.sum_comm

private noncomputable def mundiciLiftPos (u : {g : G // 0 ≤ g}) (hu : ∀ g : G, ∃ n : ℕ, g ≤
    n • u.val)
    (v : {h : H // 0 ≤
        h}) (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) (g : G) : H :=
  ∑ k : Fin (hu g).choose, (f (mundiciSlice u g k) : H)

private lemma mundiciLiftPos_eq_sum {u : {g : G // 0 ≤ g}} {hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val}
    {v : {h : H // 0 ≤ h}} (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val))
    {g : G} (hg : 0 ≤ g) {r : ℕ} (x : Fin r → Set.Icc (0 : G) u.val) (hx : ∑ i, (x i : G) = g) :
    mundiciLiftPos u hu v f g = ∑ i, (f (x i) : H) :=
  mvHom_icc_sum_congr f ((sum_mundiciSlice (u := u) hg (hu g).choose_spec).trans hx.symm)

private lemma mundiciLiftPos_icc {u : {g : G // 0 ≤ g}} {hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val}
    {v : {h : H // 0 ≤ h}} (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val))
    (x : Set.Icc (0 : G) u.val) : mundiciLiftPos u hu v f x.val = (f x : H) := by
  simpa [one_nsmul] using
    mundiciLiftPos_eq_sum (hu := hu) f x.property.1 (fun _ : Fin 1 ↦ x) (Fin.sum_univ_one _)

private lemma mundiciLiftPos_add {u : {g : G // 0 ≤ g}} {hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val}
    {v : {h : H // 0 ≤ h}} (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val))
    {g₁ g₂ : G} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    mundiciLiftPos u hu v f (g₁ + g₂) =
      mundiciLiftPos u hu v f g₁ + mundiciLiftPos u hu v f g₂ := by
  let s : Fin ((hu g₁).choose + (hu g₂).choose) → Set.Icc (0 : G) u.val :=
    Fin.append (fun k ↦ mundiciSlice u g₁ k) (fun k ↦ mundiciSlice u g₂ k)
  have hs : ∑ k, (s k : G) = g₁ + g₂ := by
    rw [Fin.sum_univ_add]; simp only [s, Fin.append_left, Fin.append_right]
    rw [sum_mundiciSlice hg₁ (hu g₁).choose_spec, sum_mundiciSlice hg₂ (hu g₂).choose_spec]
  rw [mundiciLiftPos_eq_sum f (add_nonneg hg₁ hg₂) s hs, Fin.sum_univ_add]
  simp only [s, Fin.append_left, Fin.append_right]; rfl

private lemma sum_inf_le_sum {K : Type*} [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K]
    {c : K} (hc : 0 ≤ c) :
    ∀ {r : ℕ} {x : Fin r → K}, (∀ i, 0 ≤ x i) → (∑ i, x i) ⊓ c ≤ ∑ i, (x i ⊓ c)
  | 0, _, _ => by simp [inf_eq_left.mpr hc]
  | r + 1, x, hx => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact (inf_add_le_add_inf (hx 0) (Finset.sum_nonneg fun i _ ↦ hx i.succ) hc).trans
      (add_le_add_right (sum_inf_le_sum hc (fun i ↦ hx i.succ)) _)

private lemma sum_inf_sum_eq_zero {K : Type*} [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K]
    {r s : ℕ} {x : Fin r → K} {y : Fin s → K}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hxy : ∀ i j, x i ⊓ y j = 0) :
    (∑ i, x i) ⊓ (∑ j, y j) = 0 := by
  have hS : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ ↦ hy j
  have h2 : ∀ i, x i ⊓ ∑ j, y j = 0 := fun i ↦ by
    refine le_antisymm ?_ (le_inf (hx i) hS)
    rw [inf_comm]; simpa [inf_comm, hxy i] using sum_inf_le_sum (hx i) hy
  exact le_antisymm ((sum_inf_le_sum hS hx).trans_eq (by simp [h2]))
    (le_inf (Finset.sum_nonneg fun i _ ↦ hx i) hS)

private lemma mundiciLiftPos_disjoint {u : {g : G // 0 ≤ g}} {hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val}
    {v : {h : H // 0 ≤ h}} (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val))
    {g₁ g₂ : G} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hdisj : g₁ ⊓ g₂ = 0) :
    mundiciLiftPos u hu v f g₁ ⊓ mundiciLiftPos u hu v f g₂ = 0 := by
  let x : Fin (hu g₁).choose → Set.Icc (0 : G) u.val := fun k ↦ mundiciSlice u g₁ k
  let y : Fin (hu g₂).choose → Set.Icc (0 : G) u.val := fun k ↦ mundiciSlice u g₂ k
  refine sum_inf_sum_eq_zero (fun i ↦ (f (x i)).property.1) (fun j ↦ (f
      (y j)).property.1) fun i j ↦ ?_
  have hxi : (x i : G) ≤ g₁ := (Finset.single_le_sum (fun k _ ↦ (x k).property.1)
    (Finset.mem_univ i)).trans_eq (sum_mundiciSlice hg₁ (hu g₁).choose_spec)
  have hyj : (y j : G) ≤ g₂ := (Finset.single_le_sum (fun k _ ↦ (y k).property.1)
    (Finset.mem_univ j)).trans_eq (sum_mundiciSlice hg₂ (hu g₂).choose_spec)
  have hxy0 : MVAlgebra.mvInf (x i) (y j) = MVAlgebra.mvZero := Subtype.ext <| by
    rw [coe_mvInf_icc, coe_mvZero_icc]
    exact le_antisymm ((inf_le_inf hxi hyj).trans_eq hdisj) (le_inf (x i).property.1
        (y j).property.1)
  have hfxy := congrArg Subtype.val (f.map_mvInf (x i) (y j))
  rw [hxy0, f.map_mvZero, coe_mvZero_icc, coe_mvInf_icc] at hfxy; exact hfxy.symm

private lemma sup_eq_add_sub_inf {K : Type*} [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K]
    (x y : K) : x ⊔ y = x + y - (x ⊓ y) := by
  calc x ⊔ y = (x ⊓ y) + (x ⊔ y) - (x ⊓ y) := by abel
    _ = x + y - (x ⊓ y) := by rw [inf_add_sup]

private noncomputable def mundiciLiftFun (u : {g : G // 0 ≤ g}) (hu : ∀ g : G, ∃ n : ℕ, g ≤
    n • u.val)
    (v : {h : H // 0 ≤
        h}) (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) (g : G) : H :=
  mundiciLiftPos u hu v f (g ⊔ 0) - mundiciLiftPos u hu v f ((-g) ⊔ 0)

private lemma mundiciLiftFun_sub {u : {g : G // 0 ≤ g}} {hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val}
    {v : {h : H // 0 ≤ h}} (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val))
    {g₁ g₂ : G} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    mundiciLiftFun u hu v f (g₁ - g₂) =
      mundiciLiftPos u hu v f g₁ - mundiciLiftPos u hu v f g₂ := by
  have hbal : g₁ + ((-(g₁ - g₂)) ⊔ 0) = g₂ + ((g₁ - g₂) ⊔ 0) := by
    rw [show g₁ + ((-(g₁ - g₂)) ⊔ 0) = g₂ + ((g₁ - g₂) + ((-(g₁ - g₂)) ⊔ 0)) by abel]
    congr 1; nth_rw 1 [← pos_sub_neg_part (g₁ - g₂)]; exact sub_add_cancel _ _
  have hadd := congrArg (mundiciLiftPos u hu v f) hbal
  rw [mundiciLiftPos_add f hg₁ le_sup_right, mundiciLiftPos_add f hg₂ le_sup_right] at hadd
  dsimp [mundiciLiftFun]
  have hsub : mundiciLiftPos u hu v f g₂ + mundiciLiftPos u hu v f ((g₁ - g₂) ⊔ 0) -
      (mundiciLiftPos u hu v f g₂ + mundiciLiftPos u hu v f (-(g₁ - g₂) ⊔ 0)) =
      mundiciLiftPos u hu v f g₁ + mundiciLiftPos u hu v f (-(g₁ - g₂) ⊔ 0) -
      (mundiciLiftPos u hu v f g₂ + mundiciLiftPos u hu v f (-(g₁ - g₂) ⊔ 0)) :=
    congrArg (· - _) hadd.symm
  exact (by abel : _ = mundiciLiftPos u hu v f g₂ + mundiciLiftPos u hu v f ((g₁ - g₂) ⊔ 0) -
    (mundiciLiftPos u hu v f g₂ + mundiciLiftPos u hu v f (-(g₁ - g₂) ⊔ 0))).trans
    (hsub.trans (by abel))

private lemma mundiciLiftFun_pos {u : {g : G // 0 ≤ g}} {hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val}
    {v : {h : H // 0 ≤ h}} (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val))
    {g : G} (hg : 0 ≤ g) : mundiciLiftFun u hu v f g = mundiciLiftPos u hu v f g := by
  have h0 : mundiciLiftPos u hu v f 0 = 0 := by
    simpa using mundiciLiftPos_icc (hu := hu) f MVAlgebra.mvZero
  simpa [h0] using mundiciLiftFun_sub (hu := hu) f hg (le_rfl : (0 : G) ≤ 0)

private lemma exists_mundiciLiftHom (u : {g : G // 0 ≤ g}) (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val)
    (v : {h : H // 0 ≤ h}) (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) :
    ∃ φ : UnitalLGroupHom G H u.val v.val, mundiciGammaHom u v φ = f := by
  let F : G → H := mundiciLiftFun u hu v f
  have hF_add : ∀ a b : G, F (a + b) = F a + F b := fun a b ↦ by
    have hab : a + b = ((a ⊔ 0) + (b ⊔ 0)) - (((-a) ⊔ 0) + ((-b) ⊔ 0)) := by
      nth_rw 1 [← pos_sub_neg_part a, ← pos_sub_neg_part b]; abel
    rw [show F (a + b) = mundiciLiftFun u hu v f (a + b) from rfl, hab,
      mundiciLiftFun_sub (hu := hu) f (add_nonneg le_sup_right le_sup_right)
        (add_nonneg le_sup_right le_sup_right),
      mundiciLiftPos_add f le_sup_right le_sup_right,
      mundiciLiftPos_add f le_sup_right le_sup_right]
    dsimp [F, mundiciLiftFun]; abel
  have hF_sub_all (a b : G) : F (a - b) = F a - F b := by
    have h := hF_add (a - b) b; rw [sub_add_cancel] at h; rw [h]; abel
  have hF_inf (a b : G) : F (a ⊓ b) = F a ⊓ F b := by
    have h0 := mundiciLiftPos_disjoint (hu := hu) f (sub_nonneg.mpr (inf_le_left (a := a) (b := b)))
      (sub_nonneg.mpr inf_le_right) (by rw [← inf_sub, sub_self])
    rw [← mundiciLiftFun_pos (hu := hu) f (sub_nonneg.mpr inf_le_left),
      ← mundiciLiftFun_pos (hu := hu) f (sub_nonneg.mpr inf_le_right)] at h0
    change F (a - (a ⊓ b)) ⊓ F (b - (a ⊓ b)) = 0 at h0
    rw [hF_sub_all, hF_sub_all, ← inf_sub, sub_eq_zero] at h0; exact h0.symm
  have hF_sup : ∀ a b : G, F (a ⊔ b) = F a ⊔ F b := fun a b ↦ by
    rw [sup_eq_add_sub_inf a b, hF_sub_all, hF_add, hF_inf, ← sup_eq_add_sub_inf (F a) (F b)]
  have hF_unit : F u.val = v.val := by
    change mundiciLiftFun u hu v f u.val = v.val
    rw [mundiciLiftFun_pos (hu := hu) f u.property, (coe_mvOne_icc (u := u.val)).symm,
      mundiciLiftPos_icc (hu := hu) f MVAlgebra.mvOne, f.map_mvOne, coe_mvOne_icc]
  refine ⟨⟨⟨⟨F, by simp [F, mundiciLiftFun]⟩, hF_add⟩, hF_sup, hF_inf, hF_unit⟩, ?_⟩
  ext x; change mundiciLiftFun u hu v f x.val = (f x : H)
  rw [mundiciLiftFun_pos (hu := hu) f x.property.1, mundiciLiftPos_icc (hu := hu) f x]

/-- Fullness of Mundici's `Γ` when `u` is a strong order unit of `G`. -/
theorem mundiciGammaHom_surjective (u : {g : G // 0 ≤ g}) (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val)
    (v : {h : H // 0 ≤ h}) : Function.Surjective (mundiciGammaHom u v) :=
  exists_mundiciLiftHom u hu v

/-- Lifting of an MV-homomorphism `Γ(G, u) → Γ(H, v)` to `UnitalLGroupHom G H u.1 v.1`. -/
noncomputable def mundiciLiftHom (u : {g : G // 0 ≤ g}) (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val)
    (v : {h : H // 0 ≤ h}) (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) :
    UnitalLGroupHom G H u.val v.val := (mundiciGammaHom_surjective u hu v f).choose

/-- Restricting a lifted homomorphism `mundiciLiftHom u hu v f` recovers `f`. -/
@[simp, grind =] theorem mundiciGammaHom_mundiciLiftHom (u : {g : G // 0 ≤ g})
    (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val) (v : {h : H // 0 ≤ h})
    (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) :
    mundiciGammaHom u v (mundiciLiftHom u hu v f) = f :=
  (mundiciGammaHom_surjective u hu v f).choose_spec

/-- Lifting the restriction `mundiciGammaHom u v φ` recovers `φ`. -/
@[simp, grind =] theorem mundiciLiftHom_mundiciGammaHom (u : {g : G // 0 ≤ g})
    (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val) (v : {h : H // 0 ≤ h})
    (φ : UnitalLGroupHom G H u.val v.val) : mundiciLiftHom u hu v (mundiciGammaHom u v φ) = φ :=
  mundiciGammaHom_injective u hu v (mundiciGammaHom_mundiciLiftHom u hu v _)

/-- Mundici's full and faithful `Γ`-equivalence on hom-sets when `u` is a strong order unit. -/
noncomputable def mundiciGammaEquiv (u : {g : G // 0 ≤ g}) (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val)
    (v : {h : H // 0 ≤ h}) :
    UnitalLGroupHom G H u.val v.val ≃ MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val) :=
  ⟨mundiciGammaHom u v, mundiciLiftHom u hu v,
    mundiciLiftHom_mundiciGammaHom u hu v, mundiciGammaHom_mundiciLiftHom u hu v⟩

/-- Forward application of `mundiciGammaEquiv` is `mundiciGammaHom`. -/
@[simp, grind =] theorem mundiciGammaEquiv_apply (u : {g : G // 0 ≤ g})
    (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val) (v : {h : H // 0 ≤ h})
    (φ : UnitalLGroupHom G H u.val v.val) : mundiciGammaEquiv u hu v φ =
        mundiciGammaHom u v φ := rfl

/-- Inverse application of `mundiciGammaEquiv` is `mundiciLiftHom`. -/
@[simp, grind =] theorem mundiciGammaEquiv_symm_apply (u : {g : G // 0 ≤ g})
    (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val) (v : {h : H // 0 ≤ h})
    (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) :
    (mundiciGammaEquiv u hu v).symm f = mundiciLiftHom u hu v f := rfl

/-- Fullness and faithfulness of Mundici's `Γ` stated directly for a canonical strong order
unit `Order.IsStrongOrderUnit u.1` (from `PaperLib.Algebra.Order.LatticeGroup`). -/
theorem mundiciGammaHom_bijective (u : {g : G // 0 ≤ g})
    (hu : Order.IsStrongOrderUnit u.val) (v : {h : H // 0 ≤ h}) :
    Function.Bijective (mundiciGammaHom u v) :=
  let hu' := (Order.isStrongOrderUnit_iff_exists_le.mp hu).2
  ⟨mundiciGammaHom_injective u hu' v, mundiciGammaHom_surjective u hu' v⟩

end MundiciFunctor

/-! ### Section 6: Non-Vacuity and Separation Witnesses on `ℤ` -/

section Witnesses

namespace MVAlgebra
/-- Non-negativity witness `0 ≤ (1 : ℤ)` for `Set.Icc (0 : ℤ) 1`. -/
scoped instance instFactNonnegOneInt : Fact ((0 : ℤ) ≤ 1) := ⟨by decide⟩

/-- Non-negativity witness `0 ≤ (2 : ℤ)` for `Set.Icc (0 : ℤ) 2`. -/
scoped instance instFactNonnegTwoInt : Fact ((0 : ℤ) ≤ 2) := ⟨by decide⟩

/-- The 3-element Łukasiewicz MV-algebra `Set.Icc (0 : ℤ) 2` (`Γ(ℤ, 2)`) is nontrivial. -/
scoped instance instNontrivialIccTwoInt :
    Nontrivial (Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val) :=
  ⟨⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, by decide⟩

/-- The 2-element Boolean MV-algebra `Set.Icc (0 : ℤ) 1` (`Γ(ℤ, 1)`) is nontrivial. -/
scoped instance instNontrivialIccOneInt : Nontrivial (Set.Icc (0 : ℤ) 1) :=
  ⟨⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, by decide⟩
end MVAlgebra

open scoped MVAlgebra

/-- In `Set.Icc (0 : ℤ) 2`, `mvAdd` is not idempotent (`1 ⊕ 1 = 2 ≠ 1`). -/
theorem mvAdd_self_ne_icc_two_int :
    ∃ x : Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val, MVAlgebra.mvAdd x x ≠ x :=
  ⟨⟨1, by decide, by decide⟩, fun h ↦ by
    have h' : ((1 : ℤ) + 1) ⊓ 2 = 1 := congrArg Subtype.val h; omega⟩

/-- In `Set.Icc (0 : ℤ) 2`, Boolean non-contradiction `x ∧ ¬x = 0` fails at `x = 1`. -/
theorem mvInf_mvNeg_ne_mvZero_icc_two_int :
    ∃ x : Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val,
      MVAlgebra.mvInf x (MVAlgebra.mvNeg x) ≠ MVAlgebra.mvZero :=
  ⟨⟨1, by decide, by decide⟩, fun h ↦ by
    have h' : ((1 : ℤ) ⊓ (2 - 1)) = 0 := congrArg Subtype.val h; omega⟩

/-- In the Boolean MV-algebra `Set.Icc (0 : ℤ) 1`, `mvAdd` is idempotent (`x ⊕ x = x`). -/
theorem mvAdd_idem_icc_one_int (x : Set.Icc (0 : ℤ) 1) : MVAlgebra.mvAdd x x = x := by
  ext; rw [coe_mvAdd_icc]; have hx0 := x.property.1; have hx1 := x.property.2; omega

end Witnesses
