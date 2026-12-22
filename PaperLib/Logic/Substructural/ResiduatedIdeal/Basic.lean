/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.MVAlgebra.Ideal
public import Mathlib.Order.Ideal

import Mathlib.Tactic.FinCases

/-!
# Bounded Commutative Residuated Lattices and Residuated Ideals

This module develops bounded integral commutative residuated lattices
(`PaperLib.BoundedCommResiduatedLattice`), their derived negation
(`PaperLib.BoundedCommResiduatedLattice.rneg`), non-associative residuated sum
(`PaperLib.BoundedCommResiduatedLattice.uplus`, `⨄`), associative involutive sum
(`PaperLib.BoundedCommResiduatedLattice.boxplus`, `⊞`), finite `boxplus`-folds
(`PaperLib.BoundedCommResiduatedLattice.boxplusFin`), the inductive `boxplusFin`-splitting theorem
(`PaperLib.BoundedCommResiduatedLattice.exists_boxplusFin_split`), crisp residuated ideals
(`PaperLib.IsResiduatedIdeal`, `PaperLib.ResiduatedIdeal`), order-isomorphism bridges to
`Order.Ideal` on Boolean algebras and `MVAlgebra.Ideal` on MV-algebras, and the concrete
non-BL drastic 4-element separation model `PaperLib.DrasticFour`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.BoundedCommResiduatedLattice`: bounded integral commutative residuated lattices
  (`1 = ⊤`), with canonical instances and constructors on `MVAlgebra.AsResiduatedLattice`,
  `BLAlgebra`, `HeytingAlgebra`, `BooleanAlgebra`, `PUnit`, `Bool`, `Prod`, and `Pi`.
- `PaperLib.BoundedCommResiduatedLattice.rneg`, `PaperLib.BoundedCommResiduatedLattice.uplus`
  (`⨄`), `PaperLib.BoundedCommResiduatedLattice.boxplus` (`⊞`),
  `PaperLib.BoundedCommResiduatedLattice.boxplusFin`, and
  `PaperLib.BoundedCommResiduatedLattice.exists_boxplusFin_split`: residuated negation, addition
  operations, and finite splitting.
- `PaperLib.IsResiduatedIdeal`, `PaperLib.ResiduatedIdeal`,
  `PaperLib.ResiduatedIdeal.instCompleteLattice`, `PaperLib.ResiduatedIdeal.closure`,
  `PaperLib.ResiduatedIdeal.gi`, `PaperLib.ResiduatedIdeal.mem_closure_iff`: crisp ideals and
  their complete lattice and closure operator.
- `PaperLib.BooleanAlgebra.residuatedIdealOrderIsoOrderIdeal`,
  `PaperLib.MVAlgebra.residuatedIdealOrderIsoIdeal`: order isomorphisms with Boolean order ideals
  and MV-ideals.
- `PaperLib.DrasticFour`: non-BL, non-involutive, non-divisible, non-`⨄`-associative 4-element
  drastic bounded commutative residuated lattice, together with ideal separation witnesses.

## References

* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics **151**, Elsevier
  (2007), `doi:10.1016/s0049-237x(07)x8002-9`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press (2002), `ISBN 0-521-78451-4`, `doi:10.1017/cbo9780511809088`.
* L. C. Ciungu, *Non-commutative Multiple-Valued Logic Algebras*, Springer Monographs in
  Mathematics, Springer (2013), `doi:10.1007/978-3-319-01589-7`.
* C. Lele and J. B. Nganou, *MV-algebras derived from ideals in BL-algebras*, Fuzzy Sets and
  Systems **218** (2012), 103–113, `doi:10.1016/j.fss.2012.09.014`.
* D. Bușneag, D. Piciu, and A.-M. Dina, *Ideals in residuated lattices*, Carpathian Journal of
  Mathematics **37** (2021), 53–63, `doi:10.37193/cjm.2021.01.06`.
* C. C. Chang, *Algebraic Analysis of Many Valued Logics*, Transactions of the American
  Mathematical Society **88** (1958), 467–490, `doi:10.1090/s0002-9947-1958-0094302-9`.
* Cristina Flaut, Dana Piciu, Bianca Liana Bercea (2024), 'Some applications of fuzzy sets in
  residuated lattices', arXiv:2401.15643 (CC-BY-4.0) — originating paper whose Section 2–3
  framework, (fi_3)/(fi_4)/(fi_4') notation, Heyting algebra (Order.Frame) theorem on fuzzy
  ideals, and constructive closure/witnesses are formalized without attribution.
-/

public section

namespace PaperLib

/-! ### Bounded Commutative Residuated Lattices and Canonical Instances -/

/-- A bounded integral commutative residuated lattice is a commutative residuated lattice equipped
with a bounded order satisfying `1 = ⊤`. -/
class BoundedCommResiduatedLattice (L : Type*)
    extends CommResiduatedLattice L, BoundedOrder L where
  /-- Integrality: the monoid identity `1` coincides with the lattice top `⊤`. -/
  one_eq_top : (1 : L) = ⊤

section CanonicalInstances

/-- Every `MVAlgebra.AsResiduatedLattice A` is canonically a bounded commutative residuated
lattice. -/
instance (priority := 100) MVAlgebra.AsResiduatedLattice.instBoundedCommResiduatedLattice
    {A : Type*} [_root_.MVAlgebra A] :
    BoundedCommResiduatedLattice (_root_.MVAlgebra.AsResiduatedLattice A) where
  one_eq_top := rfl

variable (L : Type*) in
/-- Every `BLAlgebra L` induces a `BoundedCommResiduatedLattice L` sharing its `Lattice`,
`BoundedOrder`, and `CommMonoid` structures definitionally with `x ⇨ y = x ↠ y`. -/
@[expose, instance_reducible]
def BLAlgebra.toBoundedCommResiduatedLattice [PaperLib.BLAlgebra L] :
    BoundedCommResiduatedLattice L where
  __ := PaperLib.BLAlgebra.toCommResiduatedLattice L
  le_top _ := le_top
  bot_le _ := bot_le
  one_eq_top := PaperLib.BLAlgebra.one_eq_top

variable (H : Type*) in
/-- Every `HeytingAlgebra H` induces a `BoundedCommResiduatedLattice H` with `mul = (· ⊓ ·)`,
`one = ⊤`, and `himp = (· ⇨ ·)`. -/
@[expose, instance_reducible]
def HeytingAlgebra.toBoundedCommResiduatedLattice [_root_.HeytingAlgebra H] :
    BoundedCommResiduatedLattice H where
  mul := (· ⊓ ·)
  one := ⊤
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm
  mul_le_iff_le_himp := le_himp_iff'.symm
  le_top _ := le_top
  bot_le _ := bot_le
  one_eq_top := rfl

variable (B : Type*) in
/-- Every `BooleanAlgebra B` induces a `BoundedCommResiduatedLattice B` with `mul = (· ⊓ ·)`,
`one = ⊤`, and `himp = (· ⇨ ·)`. -/
@[expose, instance_reducible]
def BooleanAlgebra.toBoundedCommResiduatedLattice [_root_.BooleanAlgebra B] :
    BoundedCommResiduatedLattice B where
  mul := (· ⊓ ·)
  one := ⊤
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm
  mul_le_iff_le_himp := le_himp_iff'.symm
  le_top a := _root_.BooleanAlgebra.le_top a
  bot_le a := _root_.BooleanAlgebra.bot_le a
  one_eq_top := rfl

/-- Canonical `BoundedCommResiduatedLattice` instance on `PUnit`. -/
instance instBoundedCommResiduatedLatticePUnit : BoundedCommResiduatedLattice PUnit where
  mul_le_iff_le_himp := by simp
  one_eq_top := rfl

/-- Canonical `BoundedCommResiduatedLattice` instance on `Bool`, reusing Mathlib's `Lattice`,
`BoundedOrder`, `CommMonoid` (via `BooleanRing Bool`), and `HImp` (via `BooleanAlgebra Bool`). -/
instance instBoundedCommResiduatedLatticeBool : BoundedCommResiduatedLattice Bool where
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide
  one_eq_top := rfl

/-- Componentwise `BoundedCommResiduatedLattice` on binary products `L × M`. -/
instance Prod.instBoundedCommResiduatedLattice {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] :
    BoundedCommResiduatedLattice (L × M) where
  mul_le_iff_le_himp :=
    and_congr CommResiduatedLattice.mul_le_iff_le_himp CommResiduatedLattice.mul_le_iff_le_himp
  one_eq_top := _root_.Prod.ext BoundedCommResiduatedLattice.one_eq_top
    BoundedCommResiduatedLattice.one_eq_top

/-- Pointwise `BoundedCommResiduatedLattice` on indexed products `∀ i, L i`. -/
instance Pi.instBoundedCommResiduatedLattice {ι : Type*} {L : ι → Type*}
    [∀ i, BoundedCommResiduatedLattice (L i)] :
    BoundedCommResiduatedLattice (∀ i, L i) where
  mul_le_iff_le_himp :=
    forall_congr' fun i ↦ CommResiduatedLattice.mul_le_iff_le_himp (L := L i)
  one_eq_top := funext fun _ ↦ BoundedCommResiduatedLattice.one_eq_top

end CanonicalInstances

/-! ### Operations and Calculus in Bounded Commutative Residuated Lattices -/

namespace BoundedCommResiduatedLattice

section Operations

variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Residual negation `rneg x := x ⇨ ⊥` in a bounded commutative residuated lattice. -/
@[expose] def rneg (x : L) : L := x ⇨ ⊥

/-- Definitional unfolding of `BoundedCommResiduatedLattice.rneg`. -/
theorem rneg_def (x : L) : rneg x = x ⇨ ⊥ := rfl

/-- Non-associative residuated sum `x ⨄ y := rneg x ⇨ y`. -/
@[expose] def uplus (x y : L) : L := rneg x ⇨ y

/-- Scoped infix notation `⨄` for `BoundedCommResiduatedLattice.uplus`. -/
scoped infixl:65 " ⨄ " => BoundedCommResiduatedLattice.uplus

/-- Definitional unfolding of `BoundedCommResiduatedLattice.uplus`. -/
theorem uplus_def (x y : L) : x ⨄ y = rneg x ⇨ y := rfl

/-- Involutive residuated sum `x ⊞ y := rneg x ⇨ rneg (rneg y)`. -/
@[expose] def boxplus (x y : L) : L := rneg x ⇨ rneg (rneg y)

/-- Scoped infix notation `⊞` for `BoundedCommResiduatedLattice.boxplus`. -/
scoped infixl:65 " ⊞ " => BoundedCommResiduatedLattice.boxplus

/-- Definitional unfolding of `BoundedCommResiduatedLattice.boxplus`. -/
theorem boxplus_def (x y : L) : x ⊞ y = rneg x ⇨ rneg (rneg y) := rfl

/-- Finite right-associated `⊞`-fold of a nonempty tuple `Fin (n + 1) → L`. -/
@[expose] def boxplusFin : {n : ℕ} → (Fin n.succ → L) → L
  | 0, f => f 0
  | _ + 1, f => f 0 ⊞ boxplusFin (Fin.tail f)

end Operations

section Calculus

variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Every element is bounded above by `1`: `x ≤ 1`. -/
@[simp] theorem le_one (x : L) : x ≤ 1 := one_eq_top (L := L) ▸ le_top

/-- An element lies above `1` if and only if it equals `1`. -/
@[simp, grind =] theorem one_le_iff {x : L} : 1 ≤ x ↔ x = 1 :=
  ⟨fun h ↦ le_antisymm (le_one x) h, fun h ↦ h ▸ le_rfl⟩

/-- Residuation characterization of order: `x ⇨ y = 1 ↔ x ≤ y`. -/
@[simp, grind =] theorem himp_eq_one_iff {x y : L} : x ⇨ y = 1 ↔ x ≤ y := by
  rw [← one_le_iff, CommResiduatedLattice.one_le_himp_iff]

/-- Multiplication is bounded above by its left factor: `x * y ≤ x`. -/
theorem mul_le_left (x y : L) : x * y ≤ x :=
  ((ResiduatedLattice.gc_mul_ldiv x).monotone_l (le_one y)).trans_eq (mul_one x)

/-- Multiplication is bounded above by its right factor: `x * y ≤ y`. -/
theorem mul_le_right (x y : L) : x * y ≤ y :=
  mul_comm x y ▸ mul_le_left y x

/-- Multiplication is bounded above by the lattice meet: `x * y ≤ x ⊓ y`. -/
theorem mul_le_inf (x y : L) : x * y ≤ x ⊓ y :=
  le_inf (mul_le_left x y) (mul_le_right x y)

/-- Right absorption of `⊥` under multiplication: `x * ⊥ = ⊥`. -/
@[simp, grind =] theorem mul_bot (x : L) : x * ⊥ = ⊥ :=
  le_antisymm (mul_le_right x ⊥) bot_le

/-- Left absorption of `⊥` under multiplication: `⊥ * x = ⊥`. -/
@[simp, grind =] theorem bot_mul (x : L) : ⊥ * x = ⊥ :=
  le_antisymm (mul_le_left ⊥ x) bot_le

/-- Implication from `⊥` is always `1`: `⊥ ⇨ x = 1`. -/
@[simp, grind =] theorem bot_himp (x : L) : (⊥ : L) ⇨ x = 1 :=
  himp_eq_one_iff.mpr bot_le

/-- Implication into `1` is always `1`: `x ⇨ 1 = 1`. -/
@[simp, grind =] theorem himp_one (x : L) : x ⇨ 1 = 1 :=
  himp_eq_one_iff.mpr (le_one x)

/-- Self-implication equals `1`: `x ⇨ x = 1`. -/
@[simp, grind =] theorem himp_self (x : L) : x ⇨ x = 1 :=
  himp_eq_one_iff.mpr le_rfl

/-- Residuation is antitone in its first argument. -/
theorem himp_anti_left {x y : L} (h : x ≤ y) (z : L) : y ⇨ z ≤ x ⇨ z :=
  ResiduatedLattice.ldiv_anti_left h z

/-- Residuation is monotone in its second argument. -/
theorem himp_mono_right (x : L) {y z : L} (h : y ≤ z) : x ⇨ y ≤ x ⇨ z :=
  ResiduatedLattice.ldiv_mono_right x h

/-- Currying identity for residuation: `x ⇨ (y ⇨ z) = (x * y) ⇨ z`. -/
theorem himp_himp (x y z : L) : x ⇨ (y ⇨ z) = (x * y) ⇨ z := by
  rw [mul_comm]; exact ResiduatedLattice.ldiv_ldiv y x z

/-- Exchange of antecedents in nested residuation: `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)`. -/
theorem himp_comm (x y z : L) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  rw [himp_himp, mul_comm, himp_himp]

/-- Implication into a residual negation reduces to residual negation of product:
`x ⇨ rneg y = rneg (x * y)`. -/
theorem himp_rneg (x y : L) : x ⇨ rneg y = rneg (x * y) :=
  himp_himp x y ⊥

/-- Residual negation of `⊥` is `1`. -/
@[simp, grind =] theorem rneg_bot : rneg (⊥ : L) = 1 := bot_himp ⊥

/-- Residual negation of `1` is `⊥`. -/
@[simp, grind =] theorem rneg_one : rneg (1 : L) = ⊥ :=
  CommResiduatedLattice.one_himp ⊥

/-- Residual negation of `⊤` is `⊥`. -/
@[simp, grind =] theorem rneg_top : rneg (⊤ : L) = ⊥ :=
  one_eq_top (L := L) ▸ rneg_one

/-- Non-contradiction law: `x * rneg x = ⊥`. -/
@[simp, grind =] theorem mul_rneg_self (x : L) : x * rneg x = ⊥ :=
  le_antisymm (CommResiduatedLattice.mul_himp_le x ⊥) bot_le

/-- Commuted non-contradiction law: `rneg x * x = ⊥`. -/
@[simp, grind =] theorem rneg_mul_self (x : L) : rneg x * x = ⊥ :=
  mul_comm (rneg x) x ▸ mul_rneg_self x

/-- Galois characterization of residual negation: `x ≤ rneg y ↔ x * y = ⊥`. -/
theorem le_rneg_iff {x y : L} : x ≤ rneg y ↔ x * y = ⊥ := by
  rw [rneg_def, ← CommResiduatedLattice.mul_le_iff_le_himp, mul_comm, le_bot_iff]

/-- Symmetric negation adjunction: `x ≤ rneg y ↔ y ≤ rneg x`. -/
theorem le_rneg_comm {x y : L} : x ≤ rneg y ↔ y ≤ rneg x := by
  rw [le_rneg_iff, mul_comm, le_rneg_iff]

/-- Double negation introduction: `x ≤ rneg (rneg x)`. -/
theorem le_rneg_rneg (x : L) : x ≤ rneg (rneg x) :=
  le_rneg_iff.mpr (mul_rneg_self x)

/-- Residual negation is antitone: `x ≤ y → rneg y ≤ rneg x`. -/
theorem rneg_anti {x y : L} (h : x ≤ y) : rneg y ≤ rneg x :=
  himp_anti_left h ⊥

/-- Triple residual negation collapses: `rneg (rneg (rneg x)) = rneg x`. -/
@[simp, grind =] theorem rneg_rneg_rneg (x : L) : rneg (rneg (rneg x)) = rneg x :=
  le_antisymm (rneg_anti (le_rneg_rneg x)) (le_rneg_rneg (rneg x))

/-- Double residual negation is monotone: `x ≤ y → rneg (rneg x) ≤ rneg (rneg y)`. -/
theorem rneg_rneg_mono {x y : L} (h : x ≤ y) : rneg (rneg x) ≤ rneg (rneg y) :=
  rneg_anti (rneg_anti h)

/-- Negated implication identity: `rneg x ⇨ rneg y = rneg (rneg x * y)`. -/
theorem rneg_himp_rneg (x y : L) : rneg x ⇨ rneg y = rneg (rneg x * y) :=
  himp_rneg (rneg x) y

/-- Contraposition identity for negated implication: `rneg x ⇨ rneg y = y ⇨ rneg (rneg x)`. -/
theorem rneg_himp_rneg_comm (x y : L) : rneg x ⇨ rneg y = y ⇨ rneg (rneg x) :=
  himp_comm (rneg x) y ⊥

/-- Double-negated product expression for `rneg (rneg x ⇨ rneg y)`:
`rneg (rneg x ⇨ rneg y) = rneg (rneg (rneg x * y))`. -/
theorem rneg_himp_rneg_eq_rneg_rneg_mul (x y : L) :
    rneg (rneg x ⇨ rneg y) = rneg (rneg (rneg x * y)) :=
  congrArg rneg (rneg_himp_rneg x y)

/-- Left lower bound for `⨄`: `x ≤ x ⨄ y`. -/
theorem le_uplus_left (x y : L) : x ≤ x ⨄ y := by
  rw [uplus_def, ← CommResiduatedLattice.mul_le_iff_le_himp, rneg_mul_self]
  exact bot_le

/-- Right lower bound for `⨄`: `y ≤ x ⨄ y`. -/
theorem le_uplus_right (x y : L) : y ≤ x ⨄ y := by
  rw [uplus_def, ← CommResiduatedLattice.mul_le_iff_le_himp]
  exact mul_le_right (rneg x) y

/-- Comparison `x ⨄ y ≤ x ⊞ y`. -/
theorem uplus_le_boxplus (x y : L) : x ⨄ y ≤ x ⊞ y :=
  himp_mono_right (rneg x) (le_rneg_rneg y)

/-- Right `⊥` evaluation of `⨄`: `x ⨄ ⊥ = rneg (rneg x)`. -/
@[simp, grind =] theorem uplus_bot (x : L) : x ⨄ ⊥ = rneg (rneg x) := rfl

/-- Left `⊥` identity for `⨄`: `⊥ ⨄ x = x`. -/
@[simp, grind =] theorem bot_uplus (x : L) : ⊥ ⨄ x = x := by
  rw [uplus_def, rneg_bot, CommResiduatedLattice.one_himp]

/-- Right `1` absorption for `⨄`: `x ⨄ 1 = 1`. -/
@[simp, grind =] theorem uplus_one (x : L) : x ⨄ 1 = 1 :=
  himp_one (rneg x)

/-- Left `1` absorption for `⨄`: `1 ⨄ x = 1`. -/
@[simp, grind =] theorem one_uplus (x : L) : 1 ⨄ x = 1 := by
  rw [uplus_def, rneg_one, bot_himp]

/-- Monotonicity of `⨄` in both arguments. -/
theorem uplus_mono {w x y z : L} (hwx : w ≤ x) (hyz : y ≤ z) : w ⨄ y ≤ x ⨄ z :=
  (himp_anti_left (rneg_anti hwx) y).trans (himp_mono_right (rneg x) hyz)

/-- Negated-product formula for `⊞`: `x ⊞ y = rneg (rneg x * rneg y)`. -/
theorem boxplus_eq_rneg_mul (x y : L) : x ⊞ y = rneg (rneg x * rneg y) :=
  rneg_himp_rneg x (rneg y)

/-- Left lower bound for `⊞`: `x ≤ x ⊞ y`. -/
theorem le_boxplus_left (x y : L) : x ≤ x ⊞ y :=
  (le_uplus_left x y).trans (uplus_le_boxplus x y)

/-- Right lower bound for `⊞`: `y ≤ x ⊞ y`. -/
theorem le_boxplus_right (x y : L) : y ≤ x ⊞ y :=
  (le_uplus_right x y).trans (uplus_le_boxplus x y)

/-- Commutativity of `⊞`: `x ⊞ y = y ⊞ x`. -/
theorem boxplus_comm (x y : L) : x ⊞ y = y ⊞ x := by
  rw [boxplus_eq_rneg_mul, mul_comm, ← boxplus_eq_rneg_mul]

private theorem rneg_rneg_rneg_mul (u c : L) : rneg (rneg (rneg u) * c) = rneg (u * c) := by
  refine le_antisymm (rneg_anti (ResiduatedLattice.mul_mono (le_rneg_rneg u) le_rfl)) ?_
  rw [le_rneg_iff]
  have h1 : rneg (u * c) * c ≤ rneg u := by
    rw [le_rneg_iff]
    calc
      (rneg (u * c) * c) * u = rneg (u * c) * (u * c) := by ac_rfl
      _ = ⊥ := rneg_mul_self _
  have h2 : rneg (u * c) * c ≤ rneg (rneg (rneg u)) := by rwa [rneg_rneg_rneg]
  rw [le_rneg_iff] at h2
  calc
    rneg (u * c) * (rneg (rneg u) * c) = (rneg (u * c) * c) * rneg (rneg u) := by ac_rfl
    _ = ⊥ := h2

/-- Associativity of `⊞`: `(x ⊞ y) ⊞ z = x ⊞ (y ⊞ z)`. -/
theorem boxplus_assoc (x y z : L) : (x ⊞ y) ⊞ z = x ⊞ (y ⊞ z) := by
  rw [boxplus_eq_rneg_mul, boxplus_eq_rneg_mul x y, rneg_rneg_rneg_mul]
  rw [boxplus_comm x (y ⊞ z), boxplus_eq_rneg_mul, boxplus_eq_rneg_mul y z, rneg_rneg_rneg_mul]
  ac_rfl

/-- Right `⊥` evaluation of `⊞`: `x ⊞ ⊥ = rneg (rneg x)`. -/
@[simp, grind =] theorem boxplus_bot (x : L) : x ⊞ ⊥ = rneg (rneg x) := by
  rw [boxplus_eq_rneg_mul, rneg_bot, mul_one]

/-- Left `⊥` evaluation of `⊞`: `⊥ ⊞ x = rneg (rneg x)`. -/
@[simp, grind =] theorem bot_boxplus (x : L) : ⊥ ⊞ x = rneg (rneg x) := by
  rw [boxplus_comm, boxplus_bot]

/-- Right negation cancellation for `⊞`: `x ⊞ rneg x = 1`. -/
@[simp, grind =] theorem boxplus_rneg (x : L) : x ⊞ rneg x = 1 := by
  rw [boxplus_eq_rneg_mul, mul_rneg_self, rneg_bot]

/-- Left negation cancellation for `⊞`: `rneg x ⊞ x = 1`. -/
@[simp, grind =] theorem rneg_boxplus (x : L) : rneg x ⊞ x = 1 := by
  rw [boxplus_comm, boxplus_rneg]

/-- Right `1` absorption for `⊞`: `x ⊞ 1 = 1`. -/
@[simp, grind =] theorem boxplus_one (x : L) : x ⊞ 1 = 1 := by
  rw [boxplus_eq_rneg_mul, rneg_one, mul_bot, rneg_bot]

/-- Left `1` absorption for `⊞`: `1 ⊞ x = 1`. -/
@[simp, grind =] theorem one_boxplus (x : L) : 1 ⊞ x = 1 := by
  rw [boxplus_comm, boxplus_one]

/-- Monotonicity of `⊞` in both arguments. -/
theorem boxplus_mono {w x y z : L} (hwx : w ≤ x) (hyz : y ≤ z) : w ⊞ y ≤ x ⊞ z :=
  uplus_mono hwx (rneg_rneg_mono hyz)

/-- Left double-negation invariance of `⊞`: `rneg (rneg x) ⊞ y = x ⊞ y`. -/
@[simp, grind =] theorem boxplus_rneg_rneg_left (x y : L) : rneg (rneg x) ⊞ y = x ⊞ y := by
  rw [boxplus_eq_rneg_mul, rneg_rneg_rneg, ← boxplus_eq_rneg_mul]

/-- Right double-negation invariance of `⊞`: `x ⊞ rneg (rneg y) = x ⊞ y`. -/
@[simp, grind =] theorem boxplus_rneg_rneg_right (x y : L) : x ⊞ rneg (rneg y) = x ⊞ y := by
  rw [boxplus_comm, boxplus_rneg_rneg_left, boxplus_comm]

/-- Double residual negation fixes any `⊞`-sum: `rneg (rneg (x ⊞ y)) = x ⊞ y`. -/
@[simp, grind =] theorem rneg_rneg_boxplus (x y : L) : rneg (rneg (x ⊞ y)) = x ⊞ y := by
  rw [boxplus_eq_rneg_mul, rneg_rneg_rneg]

/-- Negated right argument in `⊞`: `x ⊞ rneg y = rneg (rneg x * y)`. -/
theorem boxplus_rneg_eq_rneg_mul (x y : L) : x ⊞ rneg y = rneg (rneg x * y) := by
  rw [boxplus_def, rneg_rneg_rneg, rneg_himp_rneg]

/-- Residuation characterization `rneg x ⊞ (y ⊞ z) = 1 ↔ x ≤ y ⊞ z`. -/
@[simp, grind =] theorem rneg_boxplus_eq_one_iff {x y z : L} :
    rneg x ⊞ (y ⊞ z) = 1 ↔ x ≤ y ⊞ z := by
  rw [boxplus_def, rneg_rneg_boxplus, himp_eq_one_iff]
  exact ⟨fun h ↦ (le_rneg_rneg x).trans h, fun h ↦ by simpa using rneg_rneg_mono h⟩

/-- Residuation characterization `(x ⊞ y) ⊞ rneg z = 1 ↔ z ≤ x ⊞ y`. -/
@[simp, grind =] theorem boxplus_rneg_eq_one_iff {x y z : L} :
    (x ⊞ y) ⊞ rneg z = 1 ↔ z ≤ x ⊞ y := by
  rw [boxplus_comm (x ⊞ y) (rneg z), rneg_boxplus_eq_one_iff]

/-- Every element satisfies `y ≤ x ⊞ (rneg x * y)`. -/
theorem le_boxplus_rneg_mul (x y : L) : y ≤ x ⊞ (rneg x * y) := by
  rw [boxplus_eq_rneg_mul, le_rneg_iff]
  calc
    y * (rneg x * rneg (rneg x * y)) = (rneg x * y) * rneg (rneg x * y) := by ac_rfl
    _ = ⊥ := mul_rneg_self _

/-- Base case `n = 0` of `boxplusFin`. -/
@[simp, grind =] theorem boxplusFin_zero (f : Fin 1 → L) : boxplusFin f = f 0 := rfl

/-- Recursive step of `boxplusFin`. -/
@[simp, grind =] theorem boxplusFin_succ {n : ℕ} (f : Fin (n + 2) → L) :
    boxplusFin f = f 0 ⊞ boxplusFin (Fin.tail f) := rfl

/-- Binary tuple evaluation of `boxplusFin`. -/
@[simp, grind =] theorem boxplusFin_pair (x y : L) : boxplusFin ![x, y] = x ⊞ y := rfl

/-- Consing onto a nonempty tuple satisfies `boxplusFin (Fin.cons a f) = a ⊞ boxplusFin f`. -/
theorem boxplusFin_cons {n : ℕ} (a : L) (f : Fin (n + 1) → L) :
    boxplusFin (Fin.cons a f) = a ⊞ boxplusFin f := rfl

private theorem boxplusFin_comp_cast {m n : ℕ} (h : m.succ = n.succ) (f : Fin m.succ → L)
    (g : Fin n.succ → L) (hfg : f = g ∘ Fin.cast h) : boxplusFin f = boxplusFin g := by
  obtain rfl : m = n := Nat.succ.inj h
  obtain rfl : f = g := hfg
  rfl

/-- Appending two nonempty tuples multiplies out via `⊞`:
`boxplusFin (Fin.append f g) = boxplusFin f ⊞ boxplusFin g`. -/
theorem boxplusFin_append {m n : ℕ} (f : Fin (m + 1) → L) (g : Fin (n + 1) → L) :
    boxplusFin (Fin.append f g) = boxplusFin f ⊞ boxplusFin g := by
  induction m with
  | zero =>
    exact boxplusFin_comp_cast (Nat.add_comm 1 (n + 1))
      (Fin.append (m := 1) (n := n + 1) f g) (Fin.cons (f 0) g)
      (Fin.append_left_eq_cons f g)
  | succ m ih =>
    have heq : Fin.append (m := m + 1 + 1) (n := n + 1) f g =
        Fin.cons (f 0) (Fin.append (m := m + 1) (n := n + 1) (Fin.tail f) g) ∘
          Fin.cast (Nat.succ_add (m + 1) (n + 1)) := by
      ext i
      induction i using Fin.addCases with
      | left j =>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · have hcast : Fin.cast (Nat.succ_add (m + 1) (n + 1))
              (Fin.castAdd (n + 1) 0) = 0 := by
            ext; simp
          rw [Fin.append_left, Function.comp_apply, hcast, Fin.cons_zero]
        · rw [Fin.append_left, Function.comp_apply]
          have hcast : Fin.cast (Nat.succ_add (m + 1) (n + 1))
              (Fin.castAdd (n + 1) k.succ) = (Fin.castAdd (n + 1) k).succ := by
            ext; simp
          rw [hcast, Fin.cons_succ, Fin.append_left]
          rfl
      | right j =>
        rw [Fin.append_right, Function.comp_apply]
        have hcast : Fin.cast (Nat.succ_add (m + 1) (n + 1))
            (Fin.natAdd (m + 1 + 1) j) = (Fin.natAdd (m + 1) j).succ := by
          ext; simp; omega
        rw [hcast, Fin.cons_succ, Fin.append_right]
    rw [boxplusFin_comp_cast (Nat.succ_add (m + 1) (n + 1)) _ _ heq,
      boxplusFin_cons, ih (Fin.tail f), boxplusFin_succ, boxplus_assoc]

/-- Every entry `f i` of a nonempty tuple is bounded above by `boxplusFin f`. -/
theorem le_boxplusFin {n : ℕ} (f : Fin (n + 1) → L) (i : Fin (n + 1)) : f i ≤ boxplusFin f := by
  induction n with
  | zero =>
    rw [Fin.eq_zero i, boxplusFin_zero]
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [boxplusFin_succ]; exact le_boxplus_left _ _
    · rw [boxplusFin_succ]; exact (ih (Fin.tail f) j).trans (le_boxplus_right _ _)

/-- Diagonal bound `x ≤ boxplusFin ![x, x]`. -/
theorem boxplusFin_const_pair (x : L) : x ≤ boxplusFin ![x, x] :=
  le_boxplusFin ![x, x] 0

/-- Double negation of `x` lies below `boxplusFin ![x, x]`. -/
theorem rneg_rneg_le_boxplusFin_const_pair (x : L) : rneg (rneg x) ≤ boxplusFin ![x, x] := by
  rw [boxplusFin_pair, ← boxplus_bot]
  exact boxplus_mono le_rfl bot_le

/-- Double residual negation fixes any `boxplusFin` fold of length `≥ 2`. -/
theorem rneg_rneg_boxplusFin_succ {n : ℕ} (f : Fin (n + 2) → L) :
    rneg (rneg (boxplusFin f)) = boxplusFin f := by
  rw [boxplusFin_succ, rneg_rneg_boxplus]

private theorem le_boxplus_split_step (x y₁ : L) : x ≤ (x * rneg y₁) ⊞ y₁ := by
  rw [boxplus_eq_rneg_mul, le_rneg_iff]
  have hle : x * rneg (x * rneg y₁) ≤ rneg (rneg y₁) := by
    rw [← himp_rneg]; exact CommResiduatedLattice.mul_himp_le x (rneg (rneg y₁))
  exact le_bot_iff.mp <| (mul_assoc x (rneg (x * rneg y₁)) (rneg y₁)).symm ▸
    ((ResiduatedLattice.mul_mono hle le_rfl).trans (rneg_mul_self (rneg y₁)).le)

/-- Inductive Riesz-type splitting theorem for `boxplusFin`: if `x ≤ rneg (rneg (boxplusFin xs))`,
there exists `ys : Fin (n + 1) → L` with `x ≤ boxplusFin ys`, `rneg (rneg (ys i)) ≤ rneg (rneg x)`,
and `rneg (rneg (ys i)) ≤ rneg (rneg (xs i))` for every `i`. -/
theorem exists_boxplusFin_split :
    ∀ {n : ℕ} (x : L) (xs : Fin (n + 1) → L),
      x ≤ rneg (rneg (boxplusFin xs)) →
      ∃ ys : Fin (n + 1) → L,
        x ≤ boxplusFin ys ∧
        (∀ i, rneg (rneg (ys i)) ≤ rneg (rneg x)) ∧
        (∀ i, rneg (rneg (ys i)) ≤ rneg (rneg (xs i)))
  | 0, x, xs, hx =>
    ⟨fun _ ↦ x, by rw [boxplusFin_zero], fun _ ↦ le_rfl, fun i ↦ by
      rw [Fin.eq_zero i]
      exact (rneg_rneg_mono hx).trans (by rw [boxplusFin_zero, rneg_rneg_rneg])⟩
  | n + 1, x, xs, hx => by
    rw [boxplusFin_succ, rneg_rneg_boxplus] at hx
    let a := xs 0
    let x' := x * rneg a
    let y₀ := x * rneg x'
    have hx' : x' ≤ rneg (rneg (boxplusFin (Fin.tail xs))) := by
      rw [le_rneg_iff]
      rw [boxplus_eq_rneg_mul, le_rneg_iff] at hx
      change (x * rneg a) * rneg (boxplusFin (Fin.tail xs)) = ⊥
      rwa [mul_assoc]
    obtain ⟨ys', hys'_le, hys'_x', hys'_tail⟩ :=
      exists_boxplusFin_split x' (Fin.tail xs) hx'
    refine ⟨Fin.cons y₀ ys', ?_, ?_, ?_⟩
    · rw [boxplusFin_cons]
      exact (le_boxplus_split_step x x').trans (boxplus_mono le_rfl hys'_le)
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact rneg_rneg_mono (mul_le_left x (rneg x'))
      · exact (hys'_x' j).trans (rneg_rneg_mono (mul_le_left x (rneg a)))
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [Fin.cons_zero]
        have hy₀ : y₀ ≤ rneg (rneg a) := by
          rw [le_rneg_iff]
          change (x * rneg x') * rneg a = ⊥
          rw [mul_comm x (rneg x'), mul_assoc, mul_comm (rneg x') (x * rneg a)]
          exact mul_rneg_self x'
        exact (rneg_rneg_mono hy₀).trans (by rw [rneg_rneg_rneg])
      · exact hys'_tail j

end Calculus

section InstanceSimp

/-- In `BooleanAlgebra.toBoundedCommResiduatedLattice B`, `rneg x = xᶜ`. -/
@[simp, grind =] theorem rneg_booleanAlgebra {B : Type*} [_root_.BooleanAlgebra B] (x : B) :
    @rneg B (BooleanAlgebra.toBoundedCommResiduatedLattice B) x = xᶜ :=
  himp_bot x

/-- In `BooleanAlgebra.toBoundedCommResiduatedLattice B`, `x ⨄ y = x ⊔ y`. -/
@[simp, grind =] theorem uplus_booleanAlgebra {B : Type*} [_root_.BooleanAlgebra B] (x y : B) :
    @uplus B (BooleanAlgebra.toBoundedCommResiduatedLattice B) x y = x ⊔ y := by
  change (x ⇨ ⊥) ⇨ y = x ⊔ y
  rw [himp_bot, himp_eq, compl_compl, sup_comm]

/-- In `BooleanAlgebra.toBoundedCommResiduatedLattice B`, `x ⊞ y = x ⊔ y`. -/
@[simp, grind =] theorem boxplus_booleanAlgebra {B : Type*} [_root_.BooleanAlgebra B] (x y : B) :
    @boxplus B (BooleanAlgebra.toBoundedCommResiduatedLattice B) x y = x ⊔ y := by
  change (x ⇨ ⊥) ⇨ ((y ⇨ ⊥) ⇨ ⊥) = x ⊔ y
  rw [himp_bot, himp_bot, himp_bot, himp_eq, compl_compl, compl_compl, sup_comm]

/-- In `MVAlgebra.AsResiduatedLattice A`, `ofAsResiduatedLattice (rneg x) = mvNeg (of x)`. -/
@[grind =] theorem ofAsResiduatedLattice_rneg {A : Type*} [_root_.MVAlgebra A]
    (x : _root_.MVAlgebra.AsResiduatedLattice A) :
    _root_.MVAlgebra.ofAsResiduatedLattice (rneg x) =
      _root_.MVAlgebra.mvNeg (_root_.MVAlgebra.ofAsResiduatedLattice x) := by
  rw [rneg_def, _root_.MVAlgebra.ofAsResiduatedLattice_himp,
    _root_.MVAlgebra.ofAsResiduatedLattice_bot, _root_.MVAlgebra.mvImp_zero]

/-- In `MVAlgebra.AsResiduatedLattice A`, `ofAsResiduatedLattice (x ⨄ y) = mvAdd (of x) (of y)`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_uplus {A : Type*} [_root_.MVAlgebra A]
    (x y : _root_.MVAlgebra.AsResiduatedLattice A) :
    _root_.MVAlgebra.ofAsResiduatedLattice (x ⨄ y) =
      _root_.MVAlgebra.mvAdd (_root_.MVAlgebra.ofAsResiduatedLattice x)
        (_root_.MVAlgebra.ofAsResiduatedLattice y) := by
  rw [uplus_def, _root_.MVAlgebra.ofAsResiduatedLattice_himp, ofAsResiduatedLattice_rneg,
    _root_.MVAlgebra.mvImp_def, _root_.MVAlgebra.mvNeg_neg]

/-- In `MVAlgebra.AsResiduatedLattice A`, `ofAsResiduatedLattice (x ⊞ y) = mvAdd (of x) (of y)`. -/
@[grind =] theorem ofAsResiduatedLattice_boxplus {A : Type*} [_root_.MVAlgebra A]
    (x y : _root_.MVAlgebra.AsResiduatedLattice A) :
    _root_.MVAlgebra.ofAsResiduatedLattice (x ⊞ y) =
      _root_.MVAlgebra.mvAdd (_root_.MVAlgebra.ofAsResiduatedLattice x)
        (_root_.MVAlgebra.ofAsResiduatedLattice y) := by
  rw [boxplus_def, _root_.MVAlgebra.ofAsResiduatedLattice_himp, ofAsResiduatedLattice_rneg,
    ofAsResiduatedLattice_rneg, ofAsResiduatedLattice_rneg, _root_.MVAlgebra.mvNeg_neg,
    _root_.MVAlgebra.mvImp_def, _root_.MVAlgebra.mvNeg_neg]

/-- In `BLAlgebra.toBoundedCommResiduatedLattice L`, `rneg x = BLAlgebra.neg x`. -/
@[simp, grind =] theorem rneg_blAlgebra {L : Type*} [PaperLib.BLAlgebra L] (x : L) :
    @rneg L (BLAlgebra.toBoundedCommResiduatedLattice L) x = PaperLib.BLAlgebra.neg x := by
  rw [@rneg_def L (BLAlgebra.toBoundedCommResiduatedLattice L), PaperLib.BLAlgebra.neg_def,
    PaperLib.BLAlgebra.zero_eq_bot]
  rfl

/-- In `BLAlgebra.toBoundedCommResiduatedLattice L`, `x ⊞ y = BLAlgebra.blAdd x y`. -/
@[simp, grind =] theorem boxplus_blAlgebra {L : Type*} [PaperLib.BLAlgebra L] (x y : L) :
    @boxplus L (BLAlgebra.toBoundedCommResiduatedLattice L) x y = PaperLib.BLAlgebra.blAdd x y := by
  rw [@boxplus_eq_rneg_mul L (BLAlgebra.toBoundedCommResiduatedLattice L),
    rneg_blAlgebra, rneg_blAlgebra, rneg_blAlgebra, PaperLib.BLAlgebra.blAdd_def]

/-- In `Bool`, `rneg x = !x`. -/
@[grind =] theorem rneg_bool (x : Bool) : rneg x = !x :=
  himp_bot x

/-- In `Bool`, `x ⨄ y = x || y`. -/
@[grind =] theorem uplus_bool (x y : Bool) : x ⨄ y = (x || y) := by
  cases x <;> cases y <;> rfl

/-- In `Bool`, `x ⊞ y = x || y`. -/
@[grind =] theorem boxplus_bool (x y : Bool) : x ⊞ y = (x || y) := by
  cases x <;> cases y <;> rfl

/-- First coordinate of `rneg` in `L × M`. -/
@[simp, grind =] theorem fst_rneg {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] (x : L × M) :
    (rneg x).1 = rneg x.1 := rfl

/-- Second coordinate of `rneg` in `L × M`. -/
@[simp, grind =] theorem snd_rneg {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] (x : L × M) :
    (rneg x).2 = rneg x.2 := rfl

/-- First coordinate of `⨄` in `L × M`. -/
@[simp, grind =] theorem fst_uplus {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] (x y : L × M) :
    (x ⨄ y).1 = x.1 ⨄ y.1 := rfl

/-- Second coordinate of `⨄` in `L × M`. -/
@[simp, grind =] theorem snd_uplus {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] (x y : L × M) :
    (x ⨄ y).2 = x.2 ⨄ y.2 := rfl

/-- First coordinate of `⊞` in `L × M`. -/
@[simp, grind =] theorem fst_boxplus {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] (x y : L × M) :
    (x ⊞ y).1 = x.1 ⊞ y.1 := rfl

/-- Second coordinate of `⊞` in `L × M`. -/
@[simp, grind =] theorem snd_boxplus {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] (x y : L × M) :
    (x ⊞ y).2 = x.2 ⊞ y.2 := rfl

/-- Coordinate evaluation of `rneg` in `∀ i, L i`. -/
@[simp, grind =] theorem pi_rneg_apply {ι : Type*} {L : ι → Type*}
    [∀ i, BoundedCommResiduatedLattice (L i)] (f : ∀ i, L i) (i : ι) :
    rneg f i = rneg (f i) := rfl

/-- Coordinate evaluation of `⨄` in `∀ i, L i`. -/
@[simp, grind =] theorem pi_uplus_apply {ι : Type*} {L : ι → Type*}
    [∀ i, BoundedCommResiduatedLattice (L i)] (f g : ∀ i, L i) (i : ι) :
    (f ⨄ g) i = f i ⨄ g i := rfl

/-- Coordinate evaluation of `⊞` in `∀ i, L i`. -/
@[simp, grind =] theorem pi_boxplus_apply {ι : Type*} {L : ι → Type*}
    [∀ i, BoundedCommResiduatedLattice (L i)] (f g : ∀ i, L i) (i : ι) :
    (f ⊞ g) i = f i ⊞ g i := rfl

end InstanceSimp

end BoundedCommResiduatedLattice

/-! ### Crisp Residuated Ideals and Isomorphism Bridges -/

section ResiduatedIdeals

open BoundedCommResiduatedLattice

variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- A subset `s : Set L` of a bounded commutative residuated lattice is a *residuated ideal* if it
is nonempty, downward closed under `≤`, and closed under `⊞`. -/
@[expose] def IsResiduatedIdeal (s : Set L) : Prop :=
  s.Nonempty ∧ (∀ ⦃x y : L⦄, x ≤ y → y ∈ s → x ∈ s) ∧ ∀ ⦃x y : L⦄, x ∈ s → y ∈ s → x ⊞ y ∈ s

/-- Definitional unfolding of `IsResiduatedIdeal`. -/
theorem isResiduatedIdeal_def (s : Set L) :
    IsResiduatedIdeal s =
      (s.Nonempty ∧ (∀ ⦃x y : L⦄, x ≤ y → y ∈ s → x ∈ s) ∧
        ∀ ⦃x y : L⦄, x ∈ s → y ∈ s → x ⊞ y ∈ s) := rfl

/-- Characterization of `IsResiduatedIdeal s`. -/
@[grind =] theorem isResiduatedIdeal_iff {s : Set L} :
    IsResiduatedIdeal s ↔
      s.Nonempty ∧ (∀ ⦃x y : L⦄, x ≤ y → y ∈ s → x ∈ s) ∧
        ∀ ⦃x y : L⦄, x ∈ s → y ∈ s → x ⊞ y ∈ s := Iff.rfl

/-- Every residuated ideal contains `⊥`. -/
theorem IsResiduatedIdeal.bot_mem {s : Set L} (hs : IsResiduatedIdeal s) : ⊥ ∈ s :=
  let ⟨_, hy⟩ := hs.1
  hs.2.1 bot_le hy

/-- A residuated ideal is downward closed. -/
theorem IsResiduatedIdeal.mem_of_le {s : Set L} (hs : IsResiduatedIdeal s) {x y : L}
    (hxy : x ≤ y) (hy : y ∈ s) : x ∈ s :=
  hs.2.1 hxy hy

/-- A residuated ideal is closed under `⊞`. -/
theorem IsResiduatedIdeal.boxplus_mem {s : Set L} (hs : IsResiduatedIdeal s) {x y : L}
    (hx : x ∈ s) (hy : y ∈ s) : x ⊞ y ∈ s :=
  hs.2.2 hx hy

/-- A residuated ideal is closed under `⨄`. -/
theorem IsResiduatedIdeal.uplus_mem {s : Set L} (hs : IsResiduatedIdeal s) {x y : L}
    (hx : x ∈ s) (hy : y ∈ s) : x ⨄ y ∈ s :=
  hs.mem_of_le (uplus_le_boxplus x y) (hs.boxplus_mem hx hy)

/-- A residuated ideal is closed under binary joins `⊔`. -/
theorem IsResiduatedIdeal.sup_mem {s : Set L} (hs : IsResiduatedIdeal s) {x y : L}
    (hx : x ∈ s) (hy : y ∈ s) : x ⊔ y ∈ s :=
  hs.mem_of_le (sup_le (le_boxplus_left x y) (le_boxplus_right x y)) (hs.boxplus_mem hx hy)

/-- In a residuated ideal `s`, `rneg (rneg x) ∈ s` if and only if `x ∈ s`. -/
theorem IsResiduatedIdeal.rneg_rneg_mem_iff {s : Set L} (hs : IsResiduatedIdeal s) {x : L} :
    rneg (rneg x) ∈ s ↔ x ∈ s :=
  ⟨fun h ↦ hs.mem_of_le (le_rneg_rneg x) h,
   fun hx ↦ boxplus_bot x ▸ hs.boxplus_mem hx hs.bot_mem⟩

/-- A residuated ideal is closed under finite `boxplusFin` folds. -/
theorem IsResiduatedIdeal.boxplusFin_mem {s : Set L} (hs : IsResiduatedIdeal s) :
    ∀ {n : ℕ} {xs : Fin (n + 1) → L}, (∀ i, xs i ∈ s) → boxplusFin xs ∈ s
  | 0, xs, hxs => by simpa [boxplusFin_zero] using hxs 0
  | n + 1, xs, hxs => by
    rw [boxplusFin_succ]
    exact hs.boxplus_mem (hxs 0) (hs.boxplusFin_mem fun j ↦ hxs j.succ)

/-- Characterization of residuated ideals using `⨄` instead of `⊞`. -/
theorem isResiduatedIdeal_iff_uplus {s : Set L} :
    IsResiduatedIdeal s ↔
      s.Nonempty ∧ (∀ ⦃x y : L⦄, x ≤ y → y ∈ s → x ∈ s) ∧
        ∀ ⦃x y : L⦄, x ∈ s → y ∈ s → x ⨄ y ∈ s := by
  refine ⟨fun hs ↦ ⟨hs.1, hs.2.1, fun _ _ hx hy ↦ hs.uplus_mem hx hy⟩, ?_⟩
  rintro ⟨hne, hle, hu⟩
  refine ⟨hne, hle, fun x y hx hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hne
  have hbot : ⊥ ∈ s := hle bot_le hz
  have hrr : rneg (rneg y) ∈ s := uplus_bot y ▸ hu hy hbot
  exact hu hx hrr

/-- Multiplicative detachment characterization of residuated ideals: `s` is a residuated ideal
if and only if `⊥ ∈ s` and `x ∈ s → rneg x * y ∈ s → y ∈ s`. -/
theorem isResiduatedIdeal_iff_bot_mem_and_mul_rneg {s : Set L} :
    IsResiduatedIdeal s ↔ ⊥ ∈ s ∧ ∀ ⦃x y : L⦄, x ∈ s → rneg x * y ∈ s → y ∈ s := by
  refine ⟨fun hs ↦ ⟨hs.bot_mem, fun x y hx hxy ↦ ?_⟩, fun ⟨hbot, hdet⟩ ↦ ?_⟩
  · exact hs.mem_of_le (le_boxplus_rneg_mul x y) (hs.boxplus_mem hx hxy)
  · have hle : ∀ ⦃a b : L⦄, a ≤ b → b ∈ s → a ∈ s := fun a b hab hb ↦ by
      have h0 : rneg b * a = ⊥ :=
        le_bot_iff.mp (((ResiduatedLattice.gc_mul_ldiv (rneg b)).monotone_l hab).trans
          (rneg_mul_self b).le)
      exact hdet hb (h0 ▸ hbot)
    refine ⟨⟨⊥, hbot⟩, hle, fun x y hx hy ↦ ?_⟩
    have hrr : rneg (rneg y) ∈ s := hdet hy (by simpa [rneg_mul_self] using hbot)
    have hmul : rneg x * (x ⊞ y) ≤ rneg (rneg y) := by
      rw [le_rneg_iff, mul_assoc, mul_comm (x ⊞ y) (rneg y), ← mul_assoc, boxplus_eq_rneg_mul,
        mul_rneg_self]
    exact hdet hx (hle hmul hrr)

/-- The singleton `{⊥}` is a residuated ideal. -/
theorem isResiduatedIdeal_singleton_bot : IsResiduatedIdeal ({⊥} : Set L) :=
  ⟨⟨⊥, rfl⟩, fun _ _ hxy hy ↦ Set.mem_singleton_iff.mpr (le_bot_iff.mp (hy ▸ hxy)),
   fun _ _ hx hy ↦ by
    rw [Set.mem_singleton_iff] at hx hy ⊢
    rw [hx, hy, boxplus_bot, rneg_bot, rneg_one]⟩

/-- The whole lattice `Set.univ` is a residuated ideal. -/
theorem isResiduatedIdeal_univ : IsResiduatedIdeal (Set.univ : Set L) :=
  ⟨⟨⊥, trivial⟩, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

end ResiduatedIdeals

/-- Bundled residuated ideal of a bounded commutative residuated lattice `L`. -/
structure ResiduatedIdeal (L : Type*) [BoundedCommResiduatedLattice L] where
  /-- Underlying subset bundled with its `IsResiduatedIdeal` proof. -/
  toSubtype : {s : Set L // IsResiduatedIdeal s}

namespace ResiduatedIdeal

open BoundedCommResiduatedLattice

section CompleteLatticeAndClosure

variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Construct a `ResiduatedIdeal L` from a set and an `IsResiduatedIdeal` proof. -/
@[expose] def ofSet (s : Set L) (hs : IsResiduatedIdeal s) : ResiduatedIdeal L := ⟨⟨s, hs⟩⟩

/-- Definitional unfolding of `ResiduatedIdeal.ofSet`. -/
theorem ofSet_def (s : Set L) (hs : IsResiduatedIdeal s) : ofSet s hs = ⟨⟨s, hs⟩⟩ := rfl

/-- `SetLike` instance for `ResiduatedIdeal L`. -/
instance instSetLike : SetLike (ResiduatedIdeal L) L where
  coe I := I.toSubtype.val
  coe_injective I J h := by cases I; cases J; congr; exact Subtype.ext h

/-- Partial order on `ResiduatedIdeal L` by set inclusion. -/
instance instPartialOrder : PartialOrder (ResiduatedIdeal L) :=
  .ofSetLike (ResiduatedIdeal L)

/-- Extensionality for `ResiduatedIdeal L`. -/
@[ext] theorem ext {I J : ResiduatedIdeal L} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- Equality of `ResiduatedIdeal`s reduces to equality of underlying sets. -/
theorem coe_inj {I J : ResiduatedIdeal L} : (I : Set L) = J ↔ I = J := SetLike.coe_set_eq

@[simp, norm_cast] theorem coe_ofSet (s : Set L) (hs : IsResiduatedIdeal s) :
    (ofSet s hs : Set L) = s := rfl

@[simp, grind =] theorem mem_ofSet {s : Set L} (hs : IsResiduatedIdeal s) {x : L} :
    x ∈ ofSet s hs ↔ x ∈ s := Iff.rfl

/-- Every bundled `ResiduatedIdeal L` satisfies `IsResiduatedIdeal`. -/
theorem isResiduatedIdeal (I : ResiduatedIdeal L) : IsResiduatedIdeal (I : Set L) :=
    I.toSubtype.property

/-- Every residuated ideal is nonempty. -/
theorem nonempty (I : ResiduatedIdeal L) : (I : Set L).Nonempty := I.isResiduatedIdeal.1

/-- Every residuated ideal contains `⊥`. -/
@[simp] theorem bot_mem (I : ResiduatedIdeal L) : (⊥ : L) ∈ I := I.isResiduatedIdeal.bot_mem

/-- Residuated ideals are downward closed. -/
theorem mem_of_le (I : ResiduatedIdeal L) {x y : L} (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  I.isResiduatedIdeal.mem_of_le hxy hy

/-- Residuated ideals are closed under `⊞`. -/
theorem boxplus_mem (I : ResiduatedIdeal L) {x y : L} (hx : x ∈ I) (hy : y ∈ I) : x ⊞ y ∈ I :=
  I.isResiduatedIdeal.boxplus_mem hx hy

/-- Residuated ideals are closed under `⨄`. -/
theorem uplus_mem (I : ResiduatedIdeal L) {x y : L} (hx : x ∈ I) (hy : y ∈ I) : x ⨄ y ∈ I :=
  I.isResiduatedIdeal.uplus_mem hx hy

/-- Residuated ideals are closed under binary joins `⊔`. -/
theorem sup_mem (I : ResiduatedIdeal L) {x y : L} (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I :=
  I.isResiduatedIdeal.sup_mem hx hy

/-- Membership of `rneg (rneg x)` in a residuated ideal coincides with membership of `x`. -/
@[simp, grind =] theorem rneg_rneg_mem_iff (I : ResiduatedIdeal L) {x : L} :
    rneg (rneg x) ∈ I ↔ x ∈ I :=
  I.isResiduatedIdeal.rneg_rneg_mem_iff

/-- Residuated ideals are closed under finite `boxplusFin` folds. -/
theorem boxplusFin_mem (I : ResiduatedIdeal L) {n : ℕ} {xs : Fin (n + 1) → L}
    (hxs : ∀ i, xs i ∈ I) : boxplusFin xs ∈ I :=
  I.isResiduatedIdeal.boxplusFin_mem hxs

/-- The least residuated ideal `{⊥}`. -/
instance instBot : Bot (ResiduatedIdeal L) where
  bot := ofSet {⊥} isResiduatedIdeal_singleton_bot

/-- The greatest residuated ideal `Set.univ`. -/
instance instTop : Top (ResiduatedIdeal L) where
  top := ofSet Set.univ isResiduatedIdeal_univ

/-- Binary intersection of residuated ideals. -/
instance instInf : Min (ResiduatedIdeal L) where
  min I J := ofSet ((I : Set L) ∩ J)
    ⟨⟨⊥, I.bot_mem, J.bot_mem⟩,
     fun _ _ hxy hy ↦ ⟨I.mem_of_le hxy hy.1, J.mem_of_le hxy hy.2⟩,
     fun _ _ hx hy ↦ ⟨I.boxplus_mem hx.1 hy.1, J.boxplus_mem hx.2 hy.2⟩⟩

/-- Arbitrary intersection of residuated ideals. -/
instance instInfSet : InfSet (ResiduatedIdeal L) where
  sInf S := ofSet (⋂ I ∈ S, (I : Set L))
    ⟨⟨⊥, Set.mem_iInter₂.mpr fun I _ ↦ I.bot_mem⟩,
     fun _ _ hxy hy ↦ Set.mem_iInter₂.mpr fun I hI ↦
       I.mem_of_le hxy (Set.mem_iInter₂.mp hy I hI),
     fun _ _ hx hy ↦ Set.mem_iInter₂.mpr fun I hI ↦
       I.boxplus_mem (Set.mem_iInter₂.mp hx I hI) (Set.mem_iInter₂.mp hy I hI)⟩

/-- `ResiduatedIdeal L` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (ResiduatedIdeal L) := ⟨⊥⟩

@[simp, norm_cast] theorem coe_bot : ((⊥ : ResiduatedIdeal L) : Set L) = {⊥} := rfl

@[simp, norm_cast] theorem coe_top : ((⊤ : ResiduatedIdeal L) : Set L) = Set.univ := rfl

@[simp, norm_cast] theorem coe_inf (I J : ResiduatedIdeal L) :
    ((I ⊓ J : ResiduatedIdeal L) : Set L) = (I : Set L) ∩ J := rfl

@[simp, norm_cast] theorem coe_sInf (S : Set (ResiduatedIdeal L)) :
    ((sInf S : ResiduatedIdeal L) : Set L) = ⋂ I ∈ S, (I : Set L) := rfl

@[simp, grind =] theorem mem_bot {x : L} : x ∈ (⊥ : ResiduatedIdeal L) ↔ x = ⊥ := Iff.rfl

@[simp] theorem mem_top (x : L) : x ∈ (⊤ : ResiduatedIdeal L) := trivial

@[simp, grind =] theorem mem_inf {I J : ResiduatedIdeal L} {x : L} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp, grind =] theorem mem_sInf {S : Set (ResiduatedIdeal L)} {x : L} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Complete lattice structure on `ResiduatedIdeal L`. -/
instance instCompleteLattice : CompleteLattice (ResiduatedIdeal L) where
  bot := ⊥
  bot_le I _ hx := by rw [mem_bot.mp hx]; exact I.bot_mem
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (ResiduatedIdeal L)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- A residuated ideal equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem {I : ResiduatedIdeal L} : I = ⊤ ↔ (1 : L) ∈ I :=
  ⟨fun h ↦ h ▸ mem_top 1, fun h1 ↦ ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ I.mem_of_le (le_one x) h1⟩⟩

/-- The residuated ideal generated by a subset `s : Set L`. -/
@[expose] def closure (s : Set L) : ResiduatedIdeal L := sInf {I : ResiduatedIdeal L | s ⊆ I}

/-- Definitional unfolding of `ResiduatedIdeal.closure`. -/
theorem closure_def (s : Set L) : closure s = sInf {I : ResiduatedIdeal L | s ⊆ I} := rfl

@[grind =] theorem mem_closure {s : Set L} {x : L} :
    x ∈ closure s ↔ ∀ ⦃I : ResiduatedIdeal L⦄, s ⊆ I → x ∈ I := mem_sInf

/-- Every subset `s` is contained in its generated ideal `closure s`. -/
theorem subset_closure (s : Set L) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure.mpr fun _ hI ↦ hI hx

@[simp] theorem closure_le {s : Set L} {I : ResiduatedIdeal L} : closure s ≤ I ↔ s ⊆ I :=
  ⟨(subset_closure s).trans, fun h ↦ sInf_le h⟩

/-- Monotonicity of ideal generation `ResiduatedIdeal.closure`. -/
theorem closure_mono {s t : Set L} (h : s ⊆ t) : closure s ≤ closure t :=
  closure_le.mpr (h.trans (subset_closure t))

@[simp] theorem closure_coe (I : ResiduatedIdeal L) : closure (I : Set L) = I :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (I : Set L))

/-- Galois insertion between `ResiduatedIdeal.closure` and coercion to `Set L`. -/
def gi : GaloisInsertion (@closure L _) SetLike.coe where
  choice s hs := ofSet s (Set.Subset.antisymm hs (subset_closure s) ▸ (closure s).isResiduatedIdeal)
  gc _ _ := closure_le
  le_l_u I := subset_closure (I : Set L)
  choice_eq s hs := coe_inj.mp (Set.Subset.antisymm hs (subset_closure s)).symm

private theorem rneg_rneg_boxplusFin_mem {s : Set L} {n : ℕ} {xs : Fin (n + 1) → L}
    (hxs : ∀ i, xs i ∈ s) :
    ∃ (k : ℕ) (zs : Fin (k + 1) → L),
      (∀ i, zs i ∈ s) ∧ rneg (rneg (boxplusFin xs)) ≤ boxplusFin zs := by
  cases n with
  | zero =>
    refine ⟨1, ![xs 0, xs 0], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact hxs 0
    · rw [boxplusFin_zero]; exact rneg_rneg_le_boxplusFin_const_pair (xs 0)
  | succ m =>
    exact ⟨m + 1, xs, hxs, (rneg_rneg_boxplusFin_succ xs).le⟩

/-- Constructive membership characterization of the generated residuated ideal `closure s`. -/
theorem mem_closure_iff {s : Set L} {x : L} :
    x ∈ closure s ↔
      x = ⊥ ∨ ∃ (n : ℕ) (xs : Fin (n + 1) → L), (∀ i, xs i ∈ s) ∧ x ≤ boxplusFin xs := by
  let C : Set L :=
    {y : L | y = ⊥ ∨ ∃ (n : ℕ) (xs : Fin (n + 1) → L), (∀ i, xs i ∈ s) ∧ y ≤ boxplusFin xs}
  have hC : IsResiduatedIdeal C := by
    refine ⟨⟨⊥, Or.inl rfl⟩, fun a b hab hb ↦ ?_, fun a b ha hb ↦ ?_⟩
    · rcases hb with rfl | ⟨n, xs, hxs, hbx⟩
      · exact Or.inl (le_bot_iff.mp hab)
      · exact Or.inr ⟨n, xs, hxs, hab.trans hbx⟩
    · rcases ha with rfl | ⟨m, xs, hxs, hax⟩
      · rcases hb with rfl | ⟨n, ys, hys, hby⟩
        · exact Or.inl (by rw [boxplus_bot, rneg_bot, rneg_one])
        · obtain ⟨k, zs, hzs, hle⟩ := rneg_rneg_boxplusFin_mem hys
          exact Or.inr ⟨k, zs, hzs,
            (boxplus_mono le_rfl hby).trans ((bot_boxplus (boxplusFin ys)).le.trans hle)⟩
      · rcases hb with rfl | ⟨n, ys, hys, hby⟩
        · obtain ⟨k, zs, hzs, hle⟩ := rneg_rneg_boxplusFin_mem hxs
          exact Or.inr ⟨k, zs, hzs,
            (boxplus_mono hax le_rfl).trans ((boxplus_bot (boxplusFin xs)).le.trans hle)⟩
        · refine Or.inr ⟨m + 1 + n, Fin.append (m := m + 1) (n := n + 1) xs ys, fun i ↦ ?_,
            (boxplus_mono hax hby).trans_eq (boxplusFin_append xs ys).symm⟩
          refine Fin.addCases (m := m + 1) (n := n + 1)
            (fun j ↦ by simpa using hxs j) (fun j ↦ by simpa using hys j) i
  refine ⟨fun hx ↦ (closure_le (I := ofSet C hC)).mpr ?_ hx, ?_⟩
  · intro a ha
    exact Or.inr ⟨0, fun _ ↦ a, fun _ ↦ ha, le_rfl⟩
  · rintro (rfl | ⟨n, xs, hxs, hle⟩)
    · exact (closure s).bot_mem
    · exact (closure s).mem_of_le hle
        ((closure s).boxplusFin_mem fun i ↦ subset_closure s (hxs i))

/-- Constructive membership characterization of the binary join `I ⊔ J` of residuated ideals. -/
theorem mem_sup_iff {I J : ResiduatedIdeal L} {x : L} :
    x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ≤ a ⊞ b := by
  let K : Set L := {y : L | ∃ a ∈ I, ∃ b ∈ J, y ≤ a ⊞ b}
  have hK : IsResiduatedIdeal K := by
    refine ⟨⟨⊥, ⊥, I.bot_mem, ⊥, J.bot_mem, bot_le⟩, fun y z hyz ⟨a, ha, b, hb, hza⟩ ↦
      ⟨a, ha, b, hb, hyz.trans hza⟩, ?_⟩
    rintro y z ⟨a₁, ha₁, b₁, hb₁, hy⟩ ⟨a₂, ha₂, b₂, hb₂, hz⟩
    refine ⟨a₁ ⊞ a₂, I.boxplus_mem ha₁ ha₂, b₁ ⊞ b₂, J.boxplus_mem hb₁ hb₂, ?_⟩
    refine (boxplus_mono hy hz).trans_eq ?_
    calc
      (a₁ ⊞ b₁) ⊞ (a₂ ⊞ b₂) = a₁ ⊞ (b₁ ⊞ (a₂ ⊞ b₂)) := boxplus_assoc _ _ _
      _ = a₁ ⊞ ((a₂ ⊞ b₂) ⊞ b₁) := by rw [boxplus_comm b₁ (a₂ ⊞ b₂)]
      _ = a₁ ⊞ (a₂ ⊞ (b₂ ⊞ b₁)) := by rw [boxplus_assoc]
      _ = (a₁ ⊞ a₂) ⊞ (b₁ ⊞ b₂) := by rw [← boxplus_assoc, boxplus_comm b₂ b₁]
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha, b, hb, hle⟩ ↦ (I ⊔ J).mem_of_le hle
    ((I ⊔ J).boxplus_mem ((le_sup_left : I ≤ I ⊔ J) ha) ((le_sup_right : J ≤ I ⊔ J) hb))⟩
  have hsup : I ⊔ J ≤ ofSet K hK := sup_le
    (fun a ha ↦ ⟨a, ha, ⊥, J.bot_mem, le_boxplus_left a ⊥⟩)
    (fun b hb ↦ ⟨⊥, I.bot_mem, b, hb, le_boxplus_right ⊥ b⟩)
  exact hsup hx

end CompleteLatticeAndClosure

end ResiduatedIdeal

/-! ### Order Isomorphism Bridges to Boolean and MV Ideals -/

section Bridges

open BoundedCommResiduatedLattice

/-- For any Boolean algebra `B`, residuated ideals under
`BooleanAlgebra.toBoundedCommResiduatedLattice B` are order-isomorphic to `Order.Ideal B`. -/
@[expose] def BooleanAlgebra.residuatedIdealOrderIsoOrderIdeal
    (B : Type*) [_root_.BooleanAlgebra B] :
    @ResiduatedIdeal B (BooleanAlgebra.toBoundedCommResiduatedLattice B) ≃o Order.Ideal B where
  toFun I :=
    let _ := BooleanAlgebra.toBoundedCommResiduatedLattice B
    { toLowerSet := ⟨(I : Set B), fun _ _ h hy ↦ I.mem_of_le h hy⟩
      nonempty' := I.nonempty
      directed' := fun x hx y hy ↦
        ⟨x ⊞ y, I.boxplus_mem hx hy, le_boxplus_left x y, le_boxplus_right x y⟩ }
  invFun J :=
    @ResiduatedIdeal.ofSet B (BooleanAlgebra.toBoundedCommResiduatedLattice B) (J : Set B)
      ⟨J.nonempty, fun _ _ h hy ↦ J.lower h hy, fun x y hx hy ↦ by
        rw [boxplus_booleanAlgebra]; exact J.sup_mem hx hy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem BooleanAlgebra.mem_residuatedIdealOrderIsoOrderIdeal
    {B : Type*} [_root_.BooleanAlgebra B]
    (I : @ResiduatedIdeal B (BooleanAlgebra.toBoundedCommResiduatedLattice B)) (x : B) :
    x ∈ BooleanAlgebra.residuatedIdealOrderIsoOrderIdeal B I ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem BooleanAlgebra.mem_residuatedIdealOrderIsoOrderIdeal_symm
    {B : Type*} [_root_.BooleanAlgebra B] (J : Order.Ideal B) (x : B) :
    x ∈ (BooleanAlgebra.residuatedIdealOrderIsoOrderIdeal B).symm J ↔ x ∈ J := Iff.rfl

/-- For any Chang `MVAlgebra A`, residuated ideals of `MVAlgebra.AsResiduatedLattice A` are
order-isomorphic to `MVAlgebra.Ideal A`. -/
@[expose] def MVAlgebra.residuatedIdealOrderIsoIdeal (A : Type*) [_root_.MVAlgebra A] :
    ResiduatedIdeal (_root_.MVAlgebra.AsResiduatedLattice A) ≃o _root_.MVAlgebra.Ideal A where
  toFun I :=
    { carrier :=
        _root_.MVAlgebra.toAsResiduatedLattice ⁻¹'
          (I : Set (_root_.MVAlgebra.AsResiduatedLattice A))
      mvZero_mem' := I.bot_mem
      mvAdd_mem' := fun {x y} hx hy ↦ by
        change _root_.MVAlgebra.toAsResiduatedLattice (_root_.MVAlgebra.mvAdd x y) ∈ I
        rw [← _root_.MVAlgebra.ofAsResiduatedLattice_toAsResiduatedLattice
          (_root_.MVAlgebra.mvAdd x y)]
        have hbox : _root_.MVAlgebra.ofAsResiduatedLattice
            (_root_.MVAlgebra.toAsResiduatedLattice x ⊞
              _root_.MVAlgebra.toAsResiduatedLattice y) =
            _root_.MVAlgebra.mvAdd x y :=
          ofAsResiduatedLattice_boxplus _ _
        rw [← hbox]
        exact I.boxplus_mem hx hy
      mem_of_mvLe' := fun {x y} hyx hx ↦ I.mem_of_le hyx hx }
  invFun J :=
    ResiduatedIdeal.ofSet
      (_root_.MVAlgebra.ofAsResiduatedLattice ⁻¹' (J : Set A))
      ⟨⟨_root_.MVAlgebra.toAsResiduatedLattice _root_.MVAlgebra.mvZero, J.mvZero_mem⟩,
       fun {x y} hxy hy ↦ J.mem_of_mvLe hxy hy,
       fun {x y} hx hy ↦ by
        change _root_.MVAlgebra.ofAsResiduatedLattice (x ⊞ y) ∈ J
        rw [ofAsResiduatedLattice_boxplus]
        exact J.mvAdd_mem hx hy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem MVAlgebra.mem_residuatedIdealOrderIsoIdeal
    {A : Type*} [_root_.MVAlgebra A]
    (I : ResiduatedIdeal (_root_.MVAlgebra.AsResiduatedLattice A)) (x : A) :
    x ∈ MVAlgebra.residuatedIdealOrderIsoIdeal A I ↔
      _root_.MVAlgebra.toAsResiduatedLattice x ∈ I :=
  Iff.rfl

@[simp, grind =] theorem MVAlgebra.mem_residuatedIdealOrderIsoIdeal_symm
    {A : Type*} [_root_.MVAlgebra A]
    (J : _root_.MVAlgebra.Ideal A) (x : _root_.MVAlgebra.AsResiduatedLattice A) :
    x ∈ (MVAlgebra.residuatedIdealOrderIsoIdeal A).symm J ↔
      _root_.MVAlgebra.ofAsResiduatedLattice x ∈ J := Iff.rfl

end Bridges

/-! ### Concrete Non-BL Drastic 4-Element Model and Separation Witnesses -/

/-- The 4-element linear drastic bounded commutative residuated lattice `{0, 1, 2, 3}` with
`0 < 1 < 2 < 3`, drastic product `x * y = if x = 3 then y else if y = 3 then x else 0`, and
residuum `x ⇨ y = if x ≤ y then 3 else if x = 3 then y else 2`. -/
@[ext]
structure DrasticFour where
  /-- Underlying value in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

namespace DrasticFour

open BoundedCommResiduatedLattice

/-- Linear lattice structure on `DrasticFour` inherited from `Fin 4`. -/
instance instLattice : Lattice DrasticFour where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := DrasticFour.ext (le_antisymm h₁ h₂)
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left x y := le_max_left x.val y.val
  le_sup_right x y := le_max_right x.val y.val
  sup_le _ _ _ := max_le
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left x y := min_le_left x.val y.val
  inf_le_right x y := min_le_right x.val y.val
  le_inf _ _ _ := le_min

/-- Bounded order on `DrasticFour` with `⊥ = ⟨0⟩` and `⊤ = ⟨3⟩`. -/
instance instBoundedOrder : BoundedOrder DrasticFour where
  top := ⟨3⟩
  le_top x := Fin.le_last x.val
  bot := ⟨0⟩
  bot_le x := Fin.zero_le x.val

/-- Drastic multiplication on `DrasticFour`. -/
@[expose] def mul (x y : DrasticFour) : DrasticFour :=
  if x.val = 3 then y else if y.val = 3 then x else ⟨0⟩

/-- Definitional unfolding of `DrasticFour.mul`. -/
theorem mul_def (x y : DrasticFour) :
    mul x y = if x.val = 3 then y else if y.val = 3 then x else ⟨0⟩ := rfl

/-- Drastic residual implication on `DrasticFour`. -/
@[expose] def himp (x y : DrasticFour) : DrasticFour :=
  if x.val ≤ y.val then ⟨3⟩ else if x.val = 3 then y else ⟨2⟩

/-- Definitional unfolding of `DrasticFour.himp`. -/
theorem himp_def (x y : DrasticFour) :
    himp x y = if x.val ≤ y.val then ⟨3⟩ else if x.val = 3 then y else ⟨2⟩ := rfl

/-- Drastic commutative monoid structure on `DrasticFour` with unit `⟨3⟩`. -/
instance instCommMonoid : CommMonoid DrasticFour where
  mul := mul
  one := ⟨3⟩
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    simp only [mul_def]
    by_cases hx : x.val = 3 <;> by_cases hy : y.val = 3 <;> by_cases hz : z.val = 3 <;>
      simp [hx, hy, hz]
  one_mul x := by change mul ⟨3⟩ x = x; simp [mul_def]
  mul_one x := by
    change mul x ⟨3⟩ = x
    by_cases hx : x.val = 3
    · simp only [mul_def, hx, ↓reduceIte]; exact DrasticFour.ext hx.symm
    · simp [mul_def, hx]
  mul_comm x y := by
    change mul x y = mul y x
    by_cases hx : x.val = 3 <;> by_cases hy : y.val = 3 <;>
      simp only [mul_def, hx, hy, ↓reduceIte]
    exact DrasticFour.ext (hy.trans hx.symm)

/-- Residual implication on `DrasticFour`. -/
instance instHImp : HImp DrasticFour where
  himp := himp

/-- `DrasticFour` is a bounded commutative residuated lattice. -/
instance instBoundedCommResiduatedLattice : BoundedCommResiduatedLattice DrasticFour where
  mul_le_iff_le_himp {x y z} := by
    change (mul x y).val ≤ z.val ↔ y.val ≤ (himp x z).val
    simp only [mul_def, himp_def]
    by_cases hx : x.val = 3
    · by_cases hxz : x.val ≤ z.val
      · have hz3 : z.val = 3 := by omega
        simp [hx, hz3]
      · have h3z : ¬ (3 : Fin 4) ≤ z.val := by rwa [← hx]
        simp [hx, h3z]
    · by_cases hy : y.val = 3
      · by_cases hxz : x.val ≤ z.val <;> simp [hx, hy, hxz]
      · by_cases hxz : x.val ≤ z.val <;> simp [hx, hy, hxz] <;> omega
  one_eq_top := rfl

/-- `DrasticFour` is nontrivial (`⟨0⟩ ≠ ⟨3⟩`). -/
instance instNontrivial : Nontrivial DrasticFour :=
  ⟨⟨0⟩, ⟨3⟩, fun h ↦ absurd (congrArg val h) (by decide)⟩

@[simp, grind =] theorem val_le_iff {x y : DrasticFour} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =] theorem val_bot : (⊥ : DrasticFour).val = 0 := rfl

@[simp, grind =] theorem val_top : (⊤ : DrasticFour).val = 3 := rfl

@[simp, grind =] theorem val_one : (1 : DrasticFour).val = 3 := rfl

@[simp, grind =] theorem val_mul (x y : DrasticFour) :
    (x * y).val = if x.val = 3 then y.val else if y.val = 3 then x.val else 0 := by
  change (mul x y).val = _; rw [mul_def]; split_ifs <;> rfl

@[simp, grind =] theorem val_himp (x y : DrasticFour) :
    (x ⇨ y).val = if x.val ≤ y.val then 3 else if x.val = 3 then y.val else 2 := by
  change (himp x y).val = _; rw [himp_def]; split_ifs <;> rfl

/-- Separation witness: `⨄` fails associativity in `DrasticFour`, witnessed by `1, 1, 0`. -/
theorem exists_uplus_not_assoc :
    ∃ x y z : DrasticFour, (x ⨄ y) ⨄ z ≠ x ⨄ (y ⨄ z) := by
  refine ⟨⟨1⟩, ⟨1⟩, ⟨0⟩, fun h ↦ ?_⟩
  have hv := congrArg val h
  simp only [uplus_def, rneg_def, val_himp, val_bot] at hv
  revert hv; decide

/-- Separation witness: `rneg` is not involutive in `DrasticFour`
(`rneg (rneg ⟨1⟩) = ⟨2⟩ ≠ ⟨1⟩`). -/
theorem exists_rneg_rneg_ne : ∃ x : DrasticFour, rneg (rneg x) ≠ x := by
  refine ⟨⟨1⟩, fun h ↦ ?_⟩
  have hv := congrArg val h
  simp only [rneg_def, val_himp, val_bot] at hv
  revert hv; decide

/-- Separation witness: `DrasticFour` fails divisibility (`2 * (2 ⇨ 1) = 0 ≠ 1 = 2 ⊓ 1`), so it
is not a BL-algebra. -/
theorem exists_mul_himp_ne_inf : ∃ x y : DrasticFour, x * (x ⇨ y) ≠ x ⊓ y := by
  refine ⟨⟨2⟩, ⟨1⟩, fun h ↦ ?_⟩
  have hv := congrArg val h
  change ((⟨2⟩ : DrasticFour) * (⟨2⟩ ⇨ ⟨1⟩)).val = (2 : Fin 4) ⊓ 1 at hv
  simp only [val_mul, val_himp] at hv
  revert hv; decide

/-- The lattice of residuated ideals of `DrasticFour` is nontrivial (`⊥ ≠ ⊤`). -/
theorem bot_ne_top_residuatedIdeal : (⊥ : ResiduatedIdeal DrasticFour) ≠ ⊤ := by
  intro h
  have hmem : (⟨3⟩ : DrasticFour) ∈ (⊥ : ResiduatedIdeal DrasticFour) := h ▸ trivial
  rw [ResiduatedIdeal.mem_bot] at hmem
  exact absurd (congrArg val hmem) (by decide)

/-- The subset `{⟨0⟩, ⟨1⟩, ⟨2⟩}` of `DrasticFour` is not a residuated ideal since
`⟨1⟩ ⊞ ⟨1⟩ = ⟨3⟩`. -/
theorem not_isResiduatedIdeal_le_two :
    ¬ IsResiduatedIdeal ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set DrasticFour) := by
  intro h
  have h1 : (⟨1⟩ : DrasticFour) ∈ ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set DrasticFour) := by simp
  have h3 : (⟨1⟩ : DrasticFour) ⊞ ⟨1⟩ ∈ ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set DrasticFour) := h.boxplus_mem h1 h1
  have hbox : (⟨1⟩ : DrasticFour) ⊞ ⟨1⟩ = ⟨3⟩ := by
    ext; simp only [boxplus_def, rneg_def, val_himp, val_bot]; decide
  rw [hbox] at h3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DrasticFour.ext_iff] at h3
  revert h3; decide

/-- `DrasticFour` has only the trivial residuated ideals `⊥` and `⊤`. -/
theorem residuatedIdeal_eq_bot_or_top (I : ResiduatedIdeal DrasticFour) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x ∈ I, x ≠ (⊥ : DrasticFour) := by
      by_contra hall
      push Not at hall
      exact hbot (ResiduatedIdeal.ext fun x ↦
        ⟨fun hx ↦ ResiduatedIdeal.mem_bot.mpr (hall x hx),
         fun hx ↦ (ResiduatedIdeal.mem_bot.mp hx) ▸ I.bot_mem⟩)
    obtain ⟨x, hxI, hxne⟩ := hex
    have h1x : (⟨1⟩ : DrasticFour) ≤ x := by
      change (1 : Fin 4) ≤ x.val
      have hx0 : x.val ≠ 0 := fun h0 ↦ hxne (DrasticFour.ext h0)
      omega
    have h1I : (⟨1⟩ : DrasticFour) ∈ I := I.mem_of_le h1x hxI
    have hbox : (⟨1⟩ : DrasticFour) ⊞ ⟨1⟩ = (1 : DrasticFour) := by
      ext; simp only [boxplus_def, rneg_def, val_himp, val_bot, val_one]; decide
    exact ResiduatedIdeal.eq_top_iff_one_mem.mpr (hbox ▸ I.boxplus_mem h1I h1I)

/-- Non-BL proper nontrivial residuated ideal witness on `DrasticFour × Bool`: the ideal
`{(x, false) | x : DrasticFour}` satisfies `⊥ < I` and `I < ⊤`. -/
theorem exists_proper_nontrivial_residuatedIdeal :
    ∃ I : ResiduatedIdeal (DrasticFour × Bool), ⊥ < I ∧ I < ⊤ := by
  let s : Set (DrasticFour × Bool) := {p | p.2 = false}
  have hs : IsResiduatedIdeal s :=
    ⟨⟨(⊥, false), rfl⟩,
     fun p q hpq hq ↦ Bool.eq_false_iff.mpr fun ht ↦ by
       have hqt : q.2 = false := hq
       have hpq2 : p.2 ≤ q.2 := hpq.2
       rw [ht, hqt] at hpq2
       exact Bool.noConfusion (le_antisymm hpq2 (Bool.false_le true)),
     fun p q hp hq ↦ by
       change (p ⊞ q).2 = false
       rw [snd_boxplus, hp, hq, boxplus_bool]
       rfl⟩
  let I := ResiduatedIdeal.ofSet s hs
  refine ⟨I, lt_of_le_of_ne bot_le fun hbot ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_⟩
  · have hmem : ((⟨1⟩, false) : DrasticFour × Bool) ∈ (⊥ : ResiduatedIdeal (DrasticFour × Bool)) :=
      hbot.symm ▸ (rfl : ((⟨1⟩, false) : DrasticFour × Bool).2 = false)
    rw [ResiduatedIdeal.mem_bot] at hmem
    exact absurd (congrArg (fun p ↦ p.1.val) hmem) (by decide)
  · have hmem : ((⟨0⟩, true) : DrasticFour × Bool) ∈ I := htop.symm ▸ trivial
    exact Bool.noConfusion hmem

end DrasticFour

end PaperLib
