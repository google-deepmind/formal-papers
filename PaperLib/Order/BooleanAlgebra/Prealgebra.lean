/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Boolean Prealgebras, Morphisms, and Antisymmetrization

This module develops **Boolean prealgebras** (`Order.BooleanPrealgebra`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): preorders equipped with
distinguished bottom and top elements, binary meets and joins, and a complement operation such
that distributivity and complementation laws hold up to the antisymmetrization equivalence
`AntisymmRel (· ≤ ·)`.

To prevent typeclass diamonds with `BooleanAlgebra` and `PartialOrder`, the canonical conversions
`BooleanAlgebra.toBooleanPrealgebra`, `Order.IsBooleanPreorder.toBooleanPrealgebra`, and
`Order.BooleanPrealgebra.antisymmetrizationBooleanAlgebra` (as well as the witness
`Order.BooleanPrealgebra.boolProdFin2`) are registered as `@[expose, instance_reducible] def`s
rather than global `instance`s.

## Main definitions

* `Order.BooleanPrealgebra`: typeclass of Boolean prealgebras together with its induced
  `BoundedOrder` instance (`Order.BooleanPrealgebra.toBoundedOrder`).
* `Order.IsBooleanPreorder`, `Order.IsBooleanPreorder.toBooleanPrealgebra`: unbundled existential
  characterization of preorders admitting a compatible `Order.BooleanPrealgebra` structure and
  its choice-based reconstruction.
* `Order.BooleanPrealgebraHom`: bundled monotone homomorphisms preserving `⊥`, `⊤`, `⊓`, `⊔`, and
  `ᶜ` on the nose, with `FunLike`, `OrderHomClass`, `@[ext]`, `copy`, `id`, and `comp`.
* `BooleanAlgebra.toBooleanPrealgebra`: conversion from `BooleanAlgebra` to
  `Order.BooleanPrealgebra`.
* `Order.BooleanPrealgebra.antisymmetrizationBooleanAlgebra`: induced `BooleanAlgebra` structure
  on `Antisymmetrization α (· ≤ ·)` inheriting `PartialOrder` from `Antisymmetrization`.
* `Order.BooleanPrealgebra.boolProdFin2`: nontrivial, non-antisymmetric Boolean prealgebra on
  `Bool × Fin 2` whose preorder compares only the first coordinate.

## Main results

* `Order.BooleanPrealgebra.le_inf_iff`, `Order.BooleanPrealgebra.sup_le_iff`,
  `Order.BooleanPrealgebra.inf_sup_antisymm`, `Order.BooleanPrealgebra.sup_inf_antisymm`,
  `Order.BooleanPrealgebra.inf_le_iff_le_compl_sup`, `Order.BooleanPrealgebra.compl_anti`,
  `Order.BooleanPrealgebra.compl_compl_antisymm`, `Order.BooleanPrealgebra.compl_inf_antisymm`,
  `Order.BooleanPrealgebra.compl_sup_antisymm`: preorder Boolean calculus, residuation, and De
  Morgan laws up to `AntisymmRel (· ≤ ·)`.
* `Order.BooleanPrealgebra.isBooleanPreorder`,
  `Order.isBooleanPreorder_iff_exists_booleanPrealgebra`: characterization showing a preorder is a
  Boolean preorder if and only if it extends to a `BooleanPrealgebra` with the same `Preorder`.
* `Order.BooleanPrealgebra.toAntisymmetrization_le_iff`,
  `Order.BooleanPrealgebra.toAntisymmetrization_compl`,
  `Order.BooleanPrealgebraHom.antisymmetrization_map_compl`: preservation of Boolean operations
  by the antisymmetrization quotient map and functoriality for `Order.BooleanPrealgebraHom`.
* `Order.BooleanPrealgebra.boolProdFin2_exists_antisymm_ne`,
  `Order.BooleanPrealgebra.boolProdFin2_exists_not_le`,
  `Order.BooleanPrealgebra.not_isBooleanPreorder_fin3`: nontrivial non-antisymmetric witness on
  `Bool × Fin 2` and three-element linear-order obstruction on `Fin 3`.

## References

* R. Sikorski, *Boolean Algebras*, 3rd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete,
  vol. 25, Springer-Verlag, Berlin, 1969, `doi:10.1007/978-3-642-85820-8`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`,
  `MR1902334`.
* Jonas Frey, *Realizability Toposes from Specifications*, arXiv:1504.06565 (2015) (source
  licensed under CC BY 3.0).

## Tags

boolean prealgebra, boolean preorder, antisymmetrization, preorder, boolean algebra
-/

public section

namespace Order

/-! ### 1. Boolean prealgebras and their preorder calculus -/

/-- A **Boolean prealgebra** is a preorder equipped with a least element `⊥`, a greatest element
`⊤`, binary meets `⊓`, binary joins `⊔`, and a complement operation `ᶜ` satisfying the axioms of a
Boolean algebra up to order equivalence (without requiring antisymmetry). -/
class BooleanPrealgebra (α : Type*) extends
    Preorder α, Bot α, Top α, Min α, Max α, Compl α where
  /-- `⊥` is a least element. -/
  bot_le : ∀ x : α, ⊥ ≤ x
  /-- `⊤` is a greatest element. -/
  le_top : ∀ x : α, x ≤ ⊤
  /-- `x ⊓ y` lies below `x`. -/
  inf_le_left : ∀ x y : α, x ⊓ y ≤ x
  /-- `x ⊓ y` lies below `y`. -/
  inf_le_right : ∀ x y : α, x ⊓ y ≤ y
  /-- `x ⊓ y` is a greatest lower bound of `x` and `y`. -/
  le_inf : ∀ x y z : α, x ≤ y → x ≤ z → x ≤ y ⊓ z
  /-- `x` lies below `x ⊔ y`. -/
  le_sup_left : ∀ x y : α, x ≤ x ⊔ y
  /-- `y` lies below `x ⊔ y`. -/
  le_sup_right : ∀ x y : α, y ≤ x ⊔ y
  /-- `x ⊔ y` is a least upper bound of `x` and `y`. -/
  sup_le : ∀ x y z : α, x ≤ z → y ≤ z → x ⊔ y ≤ z
  /-- Left distributivity inequality of `⊓` over `⊔`. -/
  inf_sup_le : ∀ x y z : α, x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)
  /-- `x ⊓ xᶜ` lies below `⊥`. -/
  inf_compl_le_bot : ∀ x : α, x ⊓ xᶜ ≤ ⊥
  /-- `⊤` lies below `x ⊔ xᶜ`. -/
  top_le_sup_compl : ∀ x : α, ⊤ ≤ x ⊔ xᶜ

namespace BooleanPrealgebra

-- see Note [lower instance priority]
/-- Every `Order.BooleanPrealgebra` carries a canonical `BoundedOrder` structure. -/
instance (priority := 100) toBoundedOrder {α : Type*} [h : BooleanPrealgebra α] :
    BoundedOrder α :=
  { h with }

attribute [simp] inf_le_left inf_le_right le_sup_left le_sup_right

section Calculus

variable {α : Type*} [BooleanPrealgebra α]

/-- Characterization of `x ≤ y ⊓ z` in a Boolean prealgebra. -/
@[simp low, grind =]
theorem le_inf_iff {x y z : α} : x ≤ y ⊓ z ↔ x ≤ y ∧ x ≤ z :=
  ⟨fun h ↦ ⟨h.trans (inf_le_left y z), h.trans (inf_le_right y z)⟩,
   fun ⟨hxy, hxz⟩ ↦ le_inf x y z hxy hxz⟩

/-- Characterization of `x ⊔ y ≤ z` in a Boolean prealgebra. -/
@[simp low, grind =]
theorem sup_le_iff {x y z : α} : x ⊔ y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  ⟨fun h ↦ ⟨(le_sup_left x y).trans h, (le_sup_right x y).trans h⟩,
   fun ⟨hxz, hyz⟩ ↦ sup_le x y z hxz hyz⟩

/-- Monotonicity of binary meet `⊓` in both arguments. -/
@[gcongr]
theorem inf_le_inf {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) : a ⊓ c ≤ b ⊓ d :=
  le_inf _ _ _ ((inf_le_left a c).trans hab) ((inf_le_right a c).trans hcd)

/-- Left monotonicity of binary meet `⊓`. -/
@[gcongr]
theorem inf_le_inf_left (a : α) {b c : α} (hbc : b ≤ c) : a ⊓ b ≤ a ⊓ c :=
  inf_le_inf le_rfl hbc

/-- Right monotonicity of binary meet `⊓`. -/
@[gcongr]
theorem inf_le_inf_right {a b : α} (hab : a ≤ b) (c : α) : a ⊓ c ≤ b ⊓ c :=
  inf_le_inf hab le_rfl

/-- Monotonicity of binary join `⊔` in both arguments. -/
@[gcongr]
theorem sup_le_sup {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) : a ⊔ c ≤ b ⊔ d :=
  sup_le _ _ _ (hab.trans (le_sup_left b d)) (hcd.trans (le_sup_right b d))

/-- Left monotonicity of binary join `⊔`. -/
@[gcongr]
theorem sup_le_sup_left (a : α) {b c : α} (hbc : b ≤ c) : a ⊔ b ≤ a ⊔ c :=
  sup_le_sup le_rfl hbc

/-- Right monotonicity of binary join `⊔`. -/
@[gcongr]
theorem sup_le_sup_right {a b : α} (hab : a ≤ b) (c : α) : a ⊔ c ≤ b ⊔ c :=
  sup_le_sup hab le_rfl

/-- Every binary meet lies below the corresponding binary join. -/
theorem inf_le_sup (x y : α) : x ⊓ y ≤ x ⊔ y :=
  (inf_le_left x y).trans (le_sup_left x y)

/-- Commutativity inequality for binary meet in a Boolean prealgebra. -/
theorem inf_comm_le (x y : α) : x ⊓ y ≤ y ⊓ x :=
  le_inf _ _ _ (inf_le_right x y) (inf_le_left x y)

/-- Commutativity of binary meet up to `AntisymmRel (· ≤ ·)`. -/
theorem inf_antisymm_comm (x y : α) : AntisymmRel (· ≤ ·) (x ⊓ y) (y ⊓ x) :=
  ⟨inf_comm_le x y, inf_comm_le y x⟩

/-- Commutativity inequality for binary join in a Boolean prealgebra. -/
theorem sup_comm_le (x y : α) : x ⊔ y ≤ y ⊔ x :=
  sup_le _ _ _ (le_sup_right y x) (le_sup_left y x)

/-- Commutativity of binary join up to `AntisymmRel (· ≤ ·)`. -/
theorem sup_antisymm_comm (x y : α) : AntisymmRel (· ≤ ·) (x ⊔ y) (y ⊔ x) :=
  ⟨sup_comm_le x y, sup_comm_le y x⟩

/-- The automatic reverse distributivity inequality `(x ⊓ y) ⊔ (x ⊓ z) ≤ x ⊓ (y ⊔ z)`. -/
theorem sup_inf_le_inf_sup (x y z : α) : (x ⊓ y) ⊔ (x ⊓ z) ≤ x ⊓ (y ⊔ z) :=
  sup_le _ _ _
    (inf_le_inf_left x (le_sup_left y z))
    (inf_le_inf_left x (le_sup_right y z))

/-- Left distributivity of `⊓` over `⊔` up to `AntisymmRel (· ≤ ·)`. -/
theorem inf_sup_antisymm (x y z : α) :
    AntisymmRel (· ≤ ·) (x ⊓ (y ⊔ z)) ((x ⊓ y) ⊔ (x ⊓ z)) :=
  ⟨inf_sup_le x y z, sup_inf_le_inf_sup x y z⟩

/-- Right distributivity inequality `(x ⊔ y) ⊓ z ≤ (x ⊓ z) ⊔ (y ⊓ z)`. -/
theorem inf_sup_right_le (x y z : α) : (x ⊔ y) ⊓ z ≤ (x ⊓ z) ⊔ (y ⊓ z) :=
  calc
    (x ⊔ y) ⊓ z ≤ z ⊓ (x ⊔ y) := inf_comm_le _ _
    _ ≤ (z ⊓ x) ⊔ (z ⊓ y) := inf_sup_le z x y
    _ ≤ (x ⊓ z) ⊔ (y ⊓ z) := sup_le_sup (inf_comm_le z x) (inf_comm_le z y)

/-- Right distributivity of `⊓` over `⊔` up to `AntisymmRel (· ≤ ·)`. -/
theorem inf_sup_right_antisymm (x y z : α) :
    AntisymmRel (· ≤ ·) ((x ⊔ y) ⊓ z) ((x ⊓ z) ⊔ (y ⊓ z)) :=
  ⟨inf_sup_right_le x y z,
    sup_le _ _ _ (inf_le_inf_right (le_sup_left x y) z) (inf_le_inf_right (le_sup_right x y) z)⟩

/-- The automatic distributivity inequality `x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ (x ⊔ z)`. -/
theorem sup_inf_le (x y z : α) : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ (x ⊔ z) :=
  le_inf _ _ _
    (sup_le_sup_left x (inf_le_left y z))
    (sup_le_sup_left x (inf_le_right y z))

/-- Dual distributivity inequality `(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)`. -/
theorem le_sup_inf (x y z : α) : (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := by
  refine (inf_sup_le (x ⊔ y) x z).trans
    (sup_le _ _ _ ((inf_le_right (x ⊔ y) x).trans (le_sup_left x (y ⊓ z))) ?_)
  refine (inf_sup_right_le x y z).trans (sup_le _ _ _ ?_ (le_sup_right x (y ⊓ z)))
  exact (inf_le_left x z).trans (le_sup_left x (y ⊓ z))

/-- Left distributivity of `⊔` over `⊓` up to `AntisymmRel (· ≤ ·)`. -/
theorem sup_inf_antisymm (x y z : α) :
    AntisymmRel (· ≤ ·) (x ⊔ (y ⊓ z)) ((x ⊔ y) ⊓ (x ⊔ z)) :=
  ⟨sup_inf_le x y z, le_sup_inf x y z⟩

/-- Right distributivity of `⊔` over `⊓` up to `AntisymmRel (· ≤ ·)`. -/
theorem sup_inf_right_antisymm (x y z : α) :
    AntisymmRel (· ≤ ·) ((x ⊓ y) ⊔ z) ((x ⊔ z) ⊓ (y ⊔ z)) := by
  refine ⟨le_inf _ _ _ (sup_le_sup_right (inf_le_left x y) z)
    (sup_le_sup_right (inf_le_right x y) z), ?_⟩
  exact (inf_le_inf (sup_comm_le x z) (sup_comm_le y z)).trans
    ((le_sup_inf z x y).trans (sup_comm_le z (x ⊓ y)))

/-- `x ⊓ xᶜ` is order-equivalent to `⊥`. -/
theorem inf_compl_antisymm_bot (x : α) : AntisymmRel (· ≤ ·) (x ⊓ xᶜ) ⊥ :=
  ⟨inf_compl_le_bot x, bot_le _⟩

/-- Symmetrized complement meet bound `xᶜ ⊓ x ≤ ⊥`. -/
theorem compl_inf_le_bot (x : α) : xᶜ ⊓ x ≤ ⊥ :=
  (inf_comm_le xᶜ x).trans (inf_compl_le_bot x)

/-- `x ⊔ xᶜ` is order-equivalent to `⊤`. -/
theorem sup_compl_antisymm_top (x : α) : AntisymmRel (· ≤ ·) (x ⊔ xᶜ) ⊤ :=
  ⟨le_top _, top_le_sup_compl x⟩

/-- Symmetrized complement join bound `⊤ ≤ xᶜ ⊔ x`. -/
theorem top_le_compl_sup (x : α) : ⊤ ≤ xᶜ ⊔ x :=
  (top_le_sup_compl x).trans (sup_comm_le x xᶜ)

/-- Preorder Boolean implication / residuation law: `x ⊓ y ≤ z ↔ x ≤ yᶜ ⊔ z`. -/
theorem inf_le_iff_le_compl_sup {x y z : α} : x ⊓ y ≤ z ↔ x ≤ yᶜ ⊔ z where
  mp h :=
    calc
      x ≤ x ⊓ ⊤ := le_inf _ _ _ le_rfl (le_top x)
      _ ≤ x ⊓ (y ⊔ yᶜ) := inf_le_inf_left x (top_le_sup_compl y)
      _ ≤ (x ⊓ y) ⊔ (x ⊓ yᶜ) := inf_sup_le x y yᶜ
      _ ≤ z ⊔ yᶜ := sup_le_sup h (inf_le_right x yᶜ)
      _ ≤ yᶜ ⊔ z := sup_comm_le z yᶜ
  mpr h :=
    calc
      x ⊓ y ≤ (yᶜ ⊔ z) ⊓ y := inf_le_inf_right h y
      _ ≤ y ⊓ (yᶜ ⊔ z) := inf_comm_le _ _
      _ ≤ (y ⊓ yᶜ) ⊔ (y ⊓ z) := inf_sup_le y yᶜ z
      _ ≤ ⊥ ⊔ z := sup_le_sup (inf_compl_le_bot y) (inf_le_right y z)
      _ ≤ z := sup_le _ _ _ (bot_le z) le_rfl

/-- Right-implication variant `x ⊓ y ≤ z ↔ x ≤ z ⊔ yᶜ`. -/
theorem inf_le_iff_le_sup_compl {x y z : α} : x ⊓ y ≤ z ↔ x ≤ z ⊔ yᶜ :=
  inf_le_iff_le_compl_sup.trans ⟨fun h ↦ h.trans (sup_comm_le yᶜ z),
    fun h ↦ h.trans (sup_comm_le z yᶜ)⟩

/-- Antitonicity of complementation in a Boolean prealgebra. -/
@[gcongr]
theorem compl_anti {x y : α} (h : x ≤ y) : yᶜ ≤ xᶜ := by
  refine (inf_le_iff_le_compl_sup.mp ?_).trans (sup_le _ _ _ le_rfl (bot_le xᶜ))
  exact (inf_le_inf_left yᶜ h).trans (compl_inf_le_bot y)

/-- Double complement elimination inequality `xᶜᶜ ≤ x`. -/
theorem compl_compl_le (x : α) : xᶜᶜ ≤ x :=
  calc
    xᶜᶜ ≤ xᶜᶜ ⊓ ⊤ := le_inf _ _ _ le_rfl (le_top xᶜᶜ)
    _ ≤ xᶜᶜ ⊓ (x ⊔ xᶜ) := inf_le_inf_left xᶜᶜ (top_le_sup_compl x)
    _ ≤ (xᶜᶜ ⊓ x) ⊔ (xᶜᶜ ⊓ xᶜ) := inf_sup_le xᶜᶜ x xᶜ
    _ ≤ x ⊔ ⊥ := sup_le_sup (inf_le_right xᶜᶜ x) (compl_inf_le_bot xᶜ)
    _ ≤ x := sup_le _ _ _ le_rfl (bot_le x)

/-- Double complement introduction inequality `x ≤ xᶜᶜ`. -/
theorem le_compl_compl (x : α) : x ≤ xᶜᶜ :=
  (inf_le_iff_le_compl_sup.mp (inf_compl_le_bot x)).trans (sup_le _ _ _ le_rfl (bot_le _))

/-- Double negation equivalence `xᶜᶜ ≅ x` up to `AntisymmRel (· ≤ ·)`. -/
theorem compl_compl_antisymm (x : α) : AntisymmRel (· ≤ ·) xᶜᶜ x :=
  ⟨compl_compl_le x, le_compl_compl x⟩

/-- Contraposition on the right: `x ≤ yᶜ ↔ y ≤ xᶜ`. -/
theorem le_compl_iff_le_compl {x y : α} : x ≤ yᶜ ↔ y ≤ xᶜ :=
  ⟨fun h ↦ (le_compl_compl y).trans (compl_anti h),
   fun h ↦ (le_compl_compl x).trans (compl_anti h)⟩

/-- Contraposition on the left: `xᶜ ≤ y ↔ yᶜ ≤ x`. -/
theorem compl_le_iff_compl_le {x y : α} : xᶜ ≤ y ↔ yᶜ ≤ x :=
  ⟨fun h ↦ (compl_anti h).trans (compl_compl_le x),
   fun h ↦ (compl_anti h).trans (compl_compl_le y)⟩

/-- Complementation reverses order: `yᶜ ≤ xᶜ ↔ x ≤ y`. -/
@[simp, grind =]
theorem compl_le_compl_iff_le {x y : α} : yᶜ ≤ xᶜ ↔ x ≤ y :=
  ⟨fun h ↦ (le_compl_compl x).trans ((compl_anti h).trans (compl_compl_le y)), compl_anti⟩

/-- De Morgan law for meet up to `AntisymmRel (· ≤ ·)`. -/
theorem compl_inf_antisymm (x y : α) : AntisymmRel (· ≤ ·) (x ⊓ y)ᶜ (xᶜ ⊔ yᶜ) := by
  refine ⟨?_, sup_le _ _ _ (compl_anti (inf_le_left x y)) (compl_anti (inf_le_right x y))⟩
  refine inf_le_iff_le_compl_sup.mp ?_
  refine (inf_le_iff_le_compl_sup.mp ?_).trans (sup_le _ _ _ le_rfl (bot_le _))
  calc
    ((x ⊓ y)ᶜ ⊓ x) ⊓ y ≤ (x ⊓ y) ⊓ (x ⊓ y)ᶜ :=
      le_inf _ _ _
        (le_inf _ _ _ ((inf_le_left _ _).trans (inf_le_right _ _)) (inf_le_right _ _))
        ((inf_le_left _ _).trans (inf_le_left _ _))
    _ ≤ ⊥ := inf_compl_le_bot (x ⊓ y)

/-- De Morgan law for join up to `AntisymmRel (· ≤ ·)`. -/
theorem compl_sup_antisymm (x y : α) : AntisymmRel (· ≤ ·) (x ⊔ y)ᶜ (xᶜ ⊓ yᶜ) := by
  refine ⟨le_inf _ _ _ (compl_anti (le_sup_left x y)) (compl_anti (le_sup_right x y)), ?_⟩
  refine (inf_le_iff_le_compl_sup.mp ?_).trans (sup_le _ _ _ le_rfl (bot_le _))
  calc
    (xᶜ ⊓ yᶜ) ⊓ (x ⊔ y) ≤ ((xᶜ ⊓ yᶜ) ⊓ x) ⊔ ((xᶜ ⊓ yᶜ) ⊓ y) := inf_sup_le _ x y
    _ ≤ (x ⊓ xᶜ) ⊔ (y ⊓ yᶜ) :=
      sup_le_sup
        (le_inf _ _ _ (inf_le_right _ _) ((inf_le_left _ _).trans (inf_le_left _ _)))
        (le_inf _ _ _ (inf_le_right _ _) ((inf_le_left _ _).trans (inf_le_right _ _)))
    _ ≤ ⊥ ⊔ ⊥ := sup_le_sup (inf_compl_le_bot x) (inf_compl_le_bot y)
    _ ≤ ⊥ := sup_le _ _ _ le_rfl le_rfl

/-- Complement of `⊥` is order-equivalent to `⊤`. -/
theorem compl_bot_antisymm : AntisymmRel (· ≤ ·) (⊥ : α)ᶜ ⊤ :=
  ⟨le_top _, (le_compl_compl (⊤ : α)).trans (compl_anti (bot_le (⊤ : α)ᶜ))⟩

/-- Complement of `⊤` is order-equivalent to `⊥`. -/
theorem compl_top_antisymm : AntisymmRel (· ≤ ·) (⊤ : α)ᶜ ⊥ :=
  ⟨(compl_anti (le_top (⊥ : α)ᶜ)).trans (compl_compl_le (⊥ : α)), bot_le _⟩

end Calculus

end BooleanPrealgebra

/-! ### 2. Unbundled characterization of Boolean preorders -/

/-- An unbundled existential characterization of when a preorder `α` admits a compatible
`Order.BooleanPrealgebra` structure: `α` has least and greatest elements, binary meets and joins,
distributivity of meets over joins up to `AntisymmRel (· ≤ ·)`, and complements up to
`AntisymmRel (· ≤ ·)`. -/
@[expose] def IsBooleanPreorder (α : Type*) [Preorder α] : Prop :=
  (∃ b : α, IsBot b) ∧
  (∃ t : α, IsTop t) ∧
  (∀ x y : α, ∃ m : α, m ≤ x ∧ m ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ m) ∧
  (∀ x y : α, ∃ s : α, x ≤ s ∧ y ≤ s ∧ ∀ w : α, x ≤ w → y ≤ w → s ≤ w) ∧
  (∀ x y z yz xy xz lhs rhs : α,
    (y ≤ yz ∧ z ≤ yz ∧ ∀ w : α, y ≤ w → z ≤ w → yz ≤ w) →
    (xy ≤ x ∧ xy ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ xy) →
    (xz ≤ x ∧ xz ≤ z ∧ ∀ w : α, w ≤ x → w ≤ z → w ≤ xz) →
    (lhs ≤ x ∧ lhs ≤ yz ∧ ∀ w : α, w ≤ x → w ≤ yz → w ≤ lhs) →
    (xy ≤ rhs ∧ xz ≤ rhs ∧ ∀ w : α, xy ≤ w → xz ≤ w → rhs ≤ w) →
    AntisymmRel (· ≤ ·) lhs rhs) ∧
  (∀ x : α, ∃ y b t m s : α,
    IsBot b ∧
    IsTop t ∧
    (m ≤ x ∧ m ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ m) ∧
    (x ≤ s ∧ y ≤ s ∧ ∀ w : α, x ≤ w → y ≤ w → s ≤ w) ∧
    AntisymmRel (· ≤ ·) m b ∧
    AntisymmRel (· ≤ ·) s t)

/-- Definitional unfolding of `Order.IsBooleanPreorder`. -/
theorem isBooleanPreorder_def (α : Type*) [Preorder α] :
    IsBooleanPreorder α =
      ((∃ b : α, IsBot b) ∧
       (∃ t : α, IsTop t) ∧
       (∀ x y : α, ∃ m : α, m ≤ x ∧ m ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ m) ∧
       (∀ x y : α, ∃ s : α, x ≤ s ∧ y ≤ s ∧ ∀ w : α, x ≤ w → y ≤ w → s ≤ w) ∧
       (∀ x y z yz xy xz lhs rhs : α,
         (y ≤ yz ∧ z ≤ yz ∧ ∀ w : α, y ≤ w → z ≤ w → yz ≤ w) →
         (xy ≤ x ∧ xy ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ xy) →
         (xz ≤ x ∧ xz ≤ z ∧ ∀ w : α, w ≤ x → w ≤ z → w ≤ xz) →
         (lhs ≤ x ∧ lhs ≤ yz ∧ ∀ w : α, w ≤ x → w ≤ yz → w ≤ lhs) →
         (xy ≤ rhs ∧ xz ≤ rhs ∧ ∀ w : α, xy ≤ w → xz ≤ w → rhs ≤ w) →
         AntisymmRel (· ≤ ·) lhs rhs) ∧
       (∀ x : α, ∃ y b t m s : α,
         IsBot b ∧
         IsTop t ∧
         (m ≤ x ∧ m ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ m) ∧
         (x ≤ s ∧ y ≤ s ∧ ∀ w : α, x ≤ w → y ≤ w → s ≤ w) ∧
         AntisymmRel (· ≤ ·) m b ∧
         AntisymmRel (· ≤ ·) s t)) :=
  rfl

/-- Elementary inequality characterization of `Order.IsBooleanPreorder`. -/
@[grind =]
theorem isBooleanPreorder_iff (α : Type*) [Preorder α] :
    IsBooleanPreorder α ↔
      (∃ b : α, ∀ x : α, b ≤ x) ∧
      (∃ t : α, ∀ x : α, x ≤ t) ∧
      (∀ x y : α, ∃ m : α, m ≤ x ∧ m ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ m) ∧
      (∀ x y : α, ∃ s : α, x ≤ s ∧ y ≤ s ∧ ∀ w : α, x ≤ w → y ≤ w → s ≤ w) ∧
      (∀ x y z yz xy xz lhs rhs : α,
        (y ≤ yz ∧ z ≤ yz ∧ ∀ w : α, y ≤ w → z ≤ w → yz ≤ w) →
        (xy ≤ x ∧ xy ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ xy) →
        (xz ≤ x ∧ xz ≤ z ∧ ∀ w : α, w ≤ x → w ≤ z → w ≤ xz) →
        (lhs ≤ x ∧ lhs ≤ yz ∧ ∀ w : α, w ≤ x → w ≤ yz → w ≤ lhs) →
        (xy ≤ rhs ∧ xz ≤ rhs ∧ ∀ w : α, xy ≤ w → xz ≤ w → rhs ≤ w) →
        AntisymmRel (· ≤ ·) lhs rhs) ∧
      (∀ x : α, ∃ y b t m s : α,
        (∀ w : α, b ≤ w) ∧
        (∀ w : α, w ≤ t) ∧
        (m ≤ x ∧ m ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ m) ∧
        (x ≤ s ∧ y ≤ s ∧ ∀ w : α, x ≤ w → y ≤ w → s ≤ w) ∧
        AntisymmRel (· ≤ ·) m b ∧
        AntisymmRel (· ≤ ·) s t) :=
  Iff.rfl

private lemma antisymmRel_inf_of_isGLB {α : Type*} [BooleanPrealgebra α] {x y m : α}
    (hm : m ≤ x ∧ m ≤ y ∧ ∀ w : α, w ≤ x → w ≤ y → w ≤ m) :
    AntisymmRel (· ≤ ·) m (x ⊓ y) :=
  ⟨BooleanPrealgebra.le_inf m x y hm.1 hm.2.1,
    hm.2.2 (x ⊓ y) (BooleanPrealgebra.inf_le_left x y) (BooleanPrealgebra.inf_le_right x y)⟩

private lemma antisymmRel_sup_of_isLUB {α : Type*} [BooleanPrealgebra α] {x y s : α}
    (hs : x ≤ s ∧ y ≤ s ∧ ∀ w : α, x ≤ w → y ≤ w → s ≤ w) :
    AntisymmRel (· ≤ ·) s (x ⊔ y) :=
  ⟨hs.2.2 (x ⊔ y) (BooleanPrealgebra.le_sup_left x y) (BooleanPrealgebra.le_sup_right x y),
    BooleanPrealgebra.sup_le x y s hs.1 hs.2.1⟩

/-- Every `Order.BooleanPrealgebra` has an underlying `Order.IsBooleanPreorder`. -/
theorem BooleanPrealgebra.isBooleanPreorder (α : Type*) [BooleanPrealgebra α] :
    IsBooleanPreorder α := by
  rw [isBooleanPreorder_iff]
  refine ⟨⟨⊥, BooleanPrealgebra.bot_le⟩, ⟨⊤, BooleanPrealgebra.le_top⟩,
    fun x y ↦ ⟨x ⊓ y, inf_le_left x y, inf_le_right x y, fun w hwx hwy ↦ le_inf w x y hwx hwy⟩,
    fun x y ↦ ⟨x ⊔ y, le_sup_left x y, le_sup_right x y, fun w hxw hyw ↦ sup_le x y w hxw hyw⟩,
    ?_, ?_⟩
  · intro x y z yz xy xz lhs rhs hyz hxy hxz hlhs hrhs
    have hyz_rel : AntisymmRel (· ≤ ·) yz (y ⊔ z) := antisymmRel_sup_of_isLUB hyz
    have hxy_rel : AntisymmRel (· ≤ ·) xy (x ⊓ y) := antisymmRel_inf_of_isGLB hxy
    have hxz_rel : AntisymmRel (· ≤ ·) xz (x ⊓ z) := antisymmRel_inf_of_isGLB hxz
    have hlhs_rel : AntisymmRel (· ≤ ·) lhs (x ⊓ (y ⊔ z)) :=
      antisymmRel_inf_of_isGLB
        ⟨hlhs.1, hlhs.2.1.trans hyz_rel.1,
          fun w hwx hwyz ↦ hlhs.2.2 w hwx (hwyz.trans hyz_rel.2)⟩
    have hrhs_rel : AntisymmRel (· ≤ ·) ((x ⊓ y) ⊔ (x ⊓ z)) rhs :=
      (antisymmRel_sup_of_isLUB
        ⟨hxy_rel.2.trans hrhs.1, hxz_rel.2.trans hrhs.2.1,
          fun w hxyw hxzw ↦ hrhs.2.2 w (hxy_rel.1.trans hxyw) (hxz_rel.1.trans hxzw)⟩).symm
    exact hlhs_rel.trans ((BooleanPrealgebra.inf_sup_antisymm x y z).trans hrhs_rel)
  · intro x
    refine ⟨xᶜ, ⊥, ⊤, x ⊓ xᶜ, x ⊔ xᶜ, BooleanPrealgebra.bot_le, BooleanPrealgebra.le_top,
      ⟨inf_le_left x xᶜ, inf_le_right x xᶜ, fun w hwx hwy ↦ le_inf w x xᶜ hwx hwy⟩,
      ⟨le_sup_left x xᶜ, le_sup_right x xᶜ, fun w hxw hyw ↦ sup_le x xᶜ w hxw hyw⟩,
      BooleanPrealgebra.inf_compl_antisymm_bot x,
      BooleanPrealgebra.sup_compl_antisymm_top x⟩

/-- Choice-based `Order.BooleanPrealgebra` structure on any preorder satisfying
`Order.IsBooleanPreorder`, preserving the ambient `Preorder α` definitionally. Marked
`@[expose, instance_reducible]` rather than a global `instance` to avoid diamonds. -/
@[expose, instance_reducible]
noncomputable def IsBooleanPreorder.toBooleanPrealgebra {α : Type*} [hPre : Preorder α]
    (h : IsBooleanPreorder α) : BooleanPrealgebra α where
  toPreorder := hPre
  bot := Classical.choose h.1
  top := Classical.choose h.2.1
  min x y := Classical.choose (h.2.2.1 x y)
  max x y := Classical.choose (h.2.2.2.1 x y)
  compl x := Classical.choose (h.2.2.2.2.2 x)
  bot_le := Classical.choose_spec h.1
  le_top := Classical.choose_spec h.2.1
  inf_le_left x y := (Classical.choose_spec (h.2.2.1 x y)).1
  inf_le_right x y := (Classical.choose_spec (h.2.2.1 x y)).2.1
  le_inf x y z hxy hxz := (Classical.choose_spec (h.2.2.1 y z)).2.2 x hxy hxz
  le_sup_left x y := (Classical.choose_spec (h.2.2.2.1 x y)).1
  le_sup_right x y := (Classical.choose_spec (h.2.2.2.1 x y)).2.1
  sup_le x y z hxz hyz := (Classical.choose_spec (h.2.2.2.1 x y)).2.2 z hxz hyz
  inf_sup_le x y z :=
    (h.2.2.2.2.1 x y z
      (Classical.choose (h.2.2.2.1 y z))
      (Classical.choose (h.2.2.1 x y))
      (Classical.choose (h.2.2.1 x z))
      (Classical.choose (h.2.2.1 x (Classical.choose (h.2.2.2.1 y z))))
      (Classical.choose
        (h.2.2.2.1 (Classical.choose (h.2.2.1 x y)) (Classical.choose (h.2.2.1 x z))))
      (Classical.choose_spec (h.2.2.2.1 y z))
      (Classical.choose_spec (h.2.2.1 x y))
      (Classical.choose_spec (h.2.2.1 x z))
      (Classical.choose_spec (h.2.2.1 x (Classical.choose (h.2.2.2.1 y z))))
      (Classical.choose_spec
        (h.2.2.2.1 (Classical.choose (h.2.2.1 x y)) (Classical.choose (h.2.2.1 x z))))).1
  inf_compl_le_bot x :=
    let hc := Classical.choose_spec (h.2.2.2.2.2 x)
    let hb := Classical.choose_spec hc
    let ht := Classical.choose_spec hb
    let hm := Classical.choose_spec ht
    let hs := Classical.choose_spec hm
    let hmi := Classical.choose_spec (h.2.2.1 x (Classical.choose (h.2.2.2.2.2 x)))
    let hm_le : Classical.choose (h.2.2.1 x (Classical.choose (h.2.2.2.2.2 x))) ≤
        Classical.choose ht :=
      hs.2.2.1.2.2 _ hmi.1 hmi.2.1
    (hm_le.trans hs.2.2.2.2.1.1).trans (hs.1 (Classical.choose h.1))
  top_le_sup_compl x :=
    let hc := Classical.choose_spec (h.2.2.2.2.2 x)
    let hb := Classical.choose_spec hc
    let ht := Classical.choose_spec hb
    let hm := Classical.choose_spec ht
    let hs := Classical.choose_spec hm
    let hsu := Classical.choose_spec (h.2.2.2.1 x (Classical.choose (h.2.2.2.2.2 x)))
    let hs_le : Classical.choose hm ≤
        Classical.choose (h.2.2.2.1 x (Classical.choose (h.2.2.2.2.2 x))) :=
      hs.2.2.2.1.2.2 _ hsu.1 hsu.2.1
    (hs.2.1 (Classical.choose h.2.1)).trans (hs.2.2.2.2.2.2.trans hs_le)

/-- `Order.IsBooleanPreorder.toBooleanPrealgebra` agrees definitionally with the ambient
`Preorder α`. -/
theorem IsBooleanPreorder.toBooleanPrealgebra_toPreorder {α : Type*} [hPre : Preorder α]
    (h : IsBooleanPreorder α) : h.toBooleanPrealgebra.toPreorder = hPre :=
  rfl

/-- Every preorder satisfying `Order.IsBooleanPreorder` admits a `BooleanPrealgebra` structure. -/
theorem nonempty_booleanPrealgebra_of_isBooleanPreorder {α : Type*} [Preorder α]
    (h : IsBooleanPreorder α) : Nonempty (BooleanPrealgebra α) :=
  ⟨h.toBooleanPrealgebra⟩

/-- A preorder satisfies `Order.IsBooleanPreorder` if and only if it extends to a
`BooleanPrealgebra` with the same underlying `Preorder`. -/
theorem isBooleanPreorder_iff_exists_booleanPrealgebra (α : Type*) [hPre : Preorder α] :
    IsBooleanPreorder α ↔ ∃ B : BooleanPrealgebra α, B.toPreorder = hPre where
  mp h := ⟨h.toBooleanPrealgebra, rfl⟩
  mpr
  | ⟨B, hB⟩ => by
    subst hB
    exact @BooleanPrealgebra.isBooleanPreorder α B

/-! ### 3. Homomorphisms of Boolean prealgebras -/

/-- A homomorphism of Boolean prealgebras is a monotone map preserving `⊥`, `⊤`, `⊓`, `⊔`, and
`ᶜ` on the nose. -/
structure BooleanPrealgebraHom (α β : Type*) [BooleanPrealgebra α] [BooleanPrealgebra β]
    extends α →o β where
  /-- The map preserves `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- The map preserves `⊤`. -/
  map_top' : toFun ⊤ = ⊤
  /-- The map preserves `⊓`. -/
  map_inf' : ∀ a b : α, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- The map preserves `⊔`. -/
  map_sup' : ∀ a b : α, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- The map preserves `ᶜ`. -/
  map_compl' : ∀ a : α, toFun aᶜ = (toFun a)ᶜ

namespace BooleanPrealgebraHom

section Basic

variable {α β γ δ : Type*}
  [BooleanPrealgebra α] [BooleanPrealgebra β] [BooleanPrealgebra γ] [BooleanPrealgebra δ]

@[macro_inline]
instance instFunLike : FunLike (BooleanPrealgebraHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance instOrderHomClass : OrderHomClass (BooleanPrealgebraHom α β) α β where
  map_rel f _ _ h := f.monotone' h

/-- Pointwise extensionality for `BooleanPrealgebraHom`. -/
@[ext]
theorem ext {f g : BooleanPrealgebraHom α β} (h : ∀ x : α, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Injectivity of coercion to `OrderHom`. -/
theorem toOrderHom_injective :
    Function.Injective (toOrderHom : BooleanPrealgebraHom α β → α →o β) := by
  intro f g h
  cases f
  cases g
  cases h
  rfl

/-- Coercion to `OrderHom` agrees pointwise as a function. -/
@[simp, grind =]
theorem coe_toOrderHom (f : BooleanPrealgebraHom α β) : ⇑f.toOrderHom = f :=
  rfl

/-- Evaluation of `BooleanPrealgebraHom.mk` as a function. -/
@[simp]
theorem coe_mk (f : α →o β) (hbot : f ⊥ = ⊥) (htop : f ⊤ = ⊤)
    (hinf : ∀ a b : α, f (a ⊓ b) = f a ⊓ f b) (hsup : ∀ a b : α, f (a ⊔ b) = f a ⊔ f b)
    (hcompl : ∀ a : α, f aᶜ = (f a)ᶜ) :
    ⇑(mk f hbot htop hinf hsup hcompl) = f :=
  rfl

/-- A `BooleanPrealgebraHom` is monotone. -/
protected theorem monotone (f : BooleanPrealgebraHom α β) : Monotone f :=
  f.monotone'

/-- A `BooleanPrealgebraHom` preserves `≤`. -/
@[gcongr]
protected theorem mono (f : BooleanPrealgebraHom α β) {a b : α} (h : a ≤ b) : f a ≤ f b :=
  f.monotone' h

/-- A `BooleanPrealgebraHom` preserves `⊥`. -/
@[simp, grind =]
theorem map_bot (f : BooleanPrealgebraHom α β) : f ⊥ = ⊥ :=
  f.map_bot'

/-- A `BooleanPrealgebraHom` preserves `⊤`. -/
@[simp, grind =]
theorem map_top (f : BooleanPrealgebraHom α β) : f ⊤ = ⊤ :=
  f.map_top'

/-- A `BooleanPrealgebraHom` preserves binary meets `⊓`. -/
@[simp, grind =]
theorem map_inf (f : BooleanPrealgebraHom α β) (a b : α) : f (a ⊓ b) = f a ⊓ f b :=
  f.map_inf' a b

/-- A `BooleanPrealgebraHom` preserves binary joins `⊔`. -/
@[simp, grind =]
theorem map_sup (f : BooleanPrealgebraHom α β) (a b : α) : f (a ⊔ b) = f a ⊔ f b :=
  f.map_sup' a b

/-- A `BooleanPrealgebraHom` preserves complements `ᶜ`. -/
@[simp, grind =]
theorem map_compl (f : BooleanPrealgebraHom α β) (a : α) : f aᶜ = (f a)ᶜ :=
  f.map_compl' a

/-- Copy of a `BooleanPrealgebraHom` with a definitionally improved underlying function. -/
@[expose] protected def copy (f : BooleanPrealgebraHom α β) (f' : α → β) (h : f' = f) :
    BooleanPrealgebraHom α β where
  toFun := f'
  monotone' := h.symm ▸ f.monotone'
  map_bot' := h.symm ▸ f.map_bot'
  map_top' := h.symm ▸ f.map_top'
  map_inf' := h.symm ▸ f.map_inf'
  map_sup' := h.symm ▸ f.map_sup'
  map_compl' := h.symm ▸ f.map_compl'

/-- Function coercion of `BooleanPrealgebraHom.copy`. -/
@[simp]
theorem coe_copy (f : BooleanPrealgebraHom α β) (f' : α → β) (h : f' = f) :
    ⇑(f.copy f' h) = f' :=
  rfl

/-- `BooleanPrealgebraHom.copy` equals the original morphism. -/
theorem copy_eq (f : BooleanPrealgebraHom α β) (f' : α → β) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (α) in
/-- The identity homomorphism of a Boolean prealgebra. -/
@[expose] protected def id : BooleanPrealgebraHom α α where
  toFun := _root_.id
  monotone' := monotone_id
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_compl' _ := rfl

/-- Function coercion of `BooleanPrealgebraHom.id`. -/
@[simp]
theorem coe_id : ⇑(BooleanPrealgebraHom.id α) = _root_.id :=
  rfl

/-- Pointwise evaluation of `BooleanPrealgebraHom.id`. -/
@[simp, grind =]
theorem id_apply (a : α) : BooleanPrealgebraHom.id α a = a :=
  rfl

instance instInhabited : Inhabited (BooleanPrealgebraHom α α) :=
  ⟨BooleanPrealgebraHom.id α⟩

/-- Composition of `BooleanPrealgebraHom`s. -/
@[expose] def comp (f : BooleanPrealgebraHom β γ) (g : BooleanPrealgebraHom α β) :
    BooleanPrealgebraHom α γ where
  toFun := f ∘ g
  monotone' := f.monotone.comp g.monotone
  map_bot' := by simp
  map_top' := by simp
  map_inf' _ _ := by simp
  map_sup' _ _ := by simp
  map_compl' _ := by simp

/-- Function coercion of `BooleanPrealgebraHom.comp`. -/
@[simp]
theorem coe_comp (f : BooleanPrealgebraHom β γ) (g : BooleanPrealgebraHom α β) :
    ⇑(f.comp g) = f ∘ g :=
  rfl

/-- Pointwise evaluation of `BooleanPrealgebraHom.comp`. -/
@[simp, grind =]
theorem comp_apply (f : BooleanPrealgebraHom β γ) (g : BooleanPrealgebraHom α β) (a : α) :
    (f.comp g) a = f (g a) :=
  rfl

/-- Associativity of composition for `BooleanPrealgebraHom`. -/
@[simp]
theorem comp_assoc (f : BooleanPrealgebraHom γ δ) (g : BooleanPrealgebraHom β γ)
    (h : BooleanPrealgebraHom α β) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  rfl

/-- Left identity law for `BooleanPrealgebraHom.comp`. -/
@[simp]
theorem id_comp (f : BooleanPrealgebraHom α β) : (BooleanPrealgebraHom.id β).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity law for `BooleanPrealgebraHom.comp`. -/
@[simp]
theorem comp_id (f : BooleanPrealgebraHom α β) : f.comp (BooleanPrealgebraHom.id α) = f :=
  ext fun _ ↦ rfl

/-- Right cancellation for composition along a surjective `BooleanPrealgebraHom`. -/
theorem cancel_right {g₁ g₂ : BooleanPrealgebraHom β γ} {f : BooleanPrealgebraHom α β}
    (hf : Function.Surjective f) : g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h ↦ ext <| hf.forall.2 (DFunLike.ext_iff.1 h), fun h ↦ h ▸ rfl⟩

/-- Left cancellation for composition along an injective `BooleanPrealgebraHom`. -/
theorem cancel_left {g : BooleanPrealgebraHom β γ} {f₁ f₂ : BooleanPrealgebraHom α β}
    (hg : Function.Injective g) : g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h ↦ ext fun a ↦ hg (by rw [← comp_apply, h, comp_apply]), fun h ↦ h ▸ rfl⟩

end Basic

end BooleanPrealgebraHom

end Order

/-! ### 4. Conversion from `BooleanAlgebra` to `Order.BooleanPrealgebra` -/

namespace BooleanAlgebra

/-- Every `BooleanAlgebra` yields an `Order.BooleanPrealgebra` with the same preorder and
operations. Marked `@[expose, instance_reducible]` rather than a global `instance` to avoid
typeclass diamonds. -/
@[expose, instance_reducible]
def toBooleanPrealgebra (α : Type*) [BooleanAlgebra α] : Order.BooleanPrealgebra α where
  bot_le := BooleanAlgebra.bot_le
  le_top := BooleanAlgebra.le_top
  inf_le_left _ _ := _root_.inf_le_left
  inf_le_right _ _ := _root_.inf_le_right
  le_inf _ _ _ := _root_.le_inf
  le_sup_left _ _ := _root_.le_sup_left
  le_sup_right _ _ := _root_.le_sup_right
  sup_le _ _ _ := _root_.sup_le
  inf_sup_le _ _ _ := _root_.inf_sup_le
  inf_compl_le_bot := BooleanAlgebra.inf_compl_le_bot
  top_le_sup_compl := BooleanAlgebra.top_le_sup_compl

/-- `BooleanAlgebra.toBooleanPrealgebra` preserves the underlying `Preorder` definitionally. -/
theorem toBooleanPrealgebra_toPreorder (α : Type*) [hB : BooleanAlgebra α] :
    (toBooleanPrealgebra α).toPreorder = hB.toPreorder :=
  rfl

/-- Order characterization on `BooleanAlgebra.toBooleanPrealgebra`. -/
theorem toBooleanPrealgebra_le_iff {α : Type*} [BooleanAlgebra α] (x y : α) :
    @LE.le α (toBooleanPrealgebra α).toLE x y ↔ x ≤ y :=
  Iff.rfl

/-- Bottom element on `BooleanAlgebra.toBooleanPrealgebra`. -/
theorem toBooleanPrealgebra_bot {α : Type*} [BooleanAlgebra α] :
    @Bot.bot α (toBooleanPrealgebra α).toBot = ⊥ :=
  rfl

/-- Top element on `BooleanAlgebra.toBooleanPrealgebra`. -/
theorem toBooleanPrealgebra_top {α : Type*} [BooleanAlgebra α] :
    @Top.top α (toBooleanPrealgebra α).toTop = ⊤ :=
  rfl

/-- Binary meet on `BooleanAlgebra.toBooleanPrealgebra`. -/
theorem toBooleanPrealgebra_inf {α : Type*} [BooleanAlgebra α] (x y : α) :
    @Min.min α (toBooleanPrealgebra α).toMin x y = x ⊓ y :=
  rfl

/-- Binary join on `BooleanAlgebra.toBooleanPrealgebra`. -/
theorem toBooleanPrealgebra_sup {α : Type*} [BooleanAlgebra α] (x y : α) :
    @Max.max α (toBooleanPrealgebra α).toMax x y = x ⊔ y :=
  rfl

/-- Complement on `BooleanAlgebra.toBooleanPrealgebra`. -/
theorem toBooleanPrealgebra_compl {α : Type*} [BooleanAlgebra α] (x : α) :
    @Compl.compl α (toBooleanPrealgebra α).toCompl x = xᶜ :=
  rfl

/-- Every `BooleanAlgebra` satisfies `Order.IsBooleanPreorder`. -/
theorem isBooleanPreorder (α : Type*) [BooleanAlgebra α] : Order.IsBooleanPreorder α :=
  @Order.BooleanPrealgebra.isBooleanPreorder α (toBooleanPrealgebra α)

end BooleanAlgebra

/-! ### 5. Antisymmetrization quotient Boolean algebra -/

namespace Order.BooleanPrealgebra

section Antisymmetrization

/-- The canonical `BooleanAlgebra` structure on the antisymmetrization quotient
`Antisymmetrization α (· ≤ ·)` of a `BooleanPrealgebra α`, inheriting `PartialOrder` from
Mathlib's `Antisymmetrization`. Marked `@[expose, instance_reducible]` rather than a global
`instance` to avoid typeclass diamonds. -/
@[expose, instance_reducible]
noncomputable def antisymmetrizationBooleanAlgebra (α : Type*) [BooleanPrealgebra α] :
    BooleanAlgebra (Antisymmetrization α (· ≤ ·)) :=
  let qInf : Antisymmetrization α (· ≤ ·) → Antisymmetrization α (· ≤ ·) →
      Antisymmetrization α (· ≤ ·) :=
    Quotient.lift₂ (fun a b ↦ toAntisymmetrization (· ≤ ·) (a ⊓ b))
      fun _ _ _ _ ha hb ↦ (toAntisymmetrization_eq (· ≤ ·) _ _).mpr
        ⟨inf_le_inf ha.1 hb.1, inf_le_inf ha.2 hb.2⟩
  let qSup : Antisymmetrization α (· ≤ ·) → Antisymmetrization α (· ≤ ·) →
      Antisymmetrization α (· ≤ ·) :=
    Quotient.lift₂ (fun a b ↦ toAntisymmetrization (· ≤ ·) (a ⊔ b))
      fun _ _ _ _ ha hb ↦ (toAntisymmetrization_eq (· ≤ ·) _ _).mpr
        ⟨sup_le_sup ha.1 hb.1, sup_le_sup ha.2 hb.2⟩
  let qCompl : Antisymmetrization α (· ≤ ·) → Antisymmetrization α (· ≤ ·) :=
    Quotient.lift (fun a ↦ toAntisymmetrization (· ≤ ·) aᶜ)
      fun _ _ ha ↦ (toAntisymmetrization_eq (· ≤ ·) _ _).mpr
        ⟨compl_anti ha.2, compl_anti ha.1⟩
  let instSup : SemilatticeSup (Antisymmetrization α (· ≤ ·)) :=
    { __ := (inferInstance : PartialOrder (Antisymmetrization α (· ≤ ·)))
      sup := qSup
      le_sup_left := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ le_sup_left x y
      le_sup_right := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ le_sup_right x y
      sup_le := fun a b c ↦ Quotient.inductionOn₃ a b c fun x y z hxz hyz ↦ sup_le x y z hxz hyz }
  let instInf : SemilatticeInf (Antisymmetrization α (· ≤ ·)) :=
    { __ := (inferInstance : PartialOrder (Antisymmetrization α (· ≤ ·)))
      inf := qInf
      inf_le_left := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ inf_le_left x y
      inf_le_right := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ inf_le_right x y
      le_inf := fun a b c ↦ Quotient.inductionOn₃ a b c fun x y z hxy hxz ↦ le_inf x y z hxy hxz }
  let instLat : Lattice (Antisymmetrization α (· ≤ ·)) :=
    { __ := instSup, __ := instInf }
  let instDist : DistribLattice (Antisymmetrization α (· ≤ ·)) :=
    @DistribLattice.ofInfSupLe _ instLat fun a b c ↦
      Quotient.inductionOn₃ a b c fun x y z ↦ inf_sup_le x y z
  { __ := instDist
    compl := qCompl
    bot := toAntisymmetrization (· ≤ ·) (⊥ : α)
    top := toAntisymmetrization (· ≤ ·) (⊤ : α)
    sdiff := fun a b ↦ qInf a (qCompl b)
    himp := fun a b ↦ qSup b (qCompl a)
    bot_le := fun a ↦ Quotient.inductionOn a fun x ↦ bot_le x
    le_top := fun a ↦ Quotient.inductionOn a fun x ↦ le_top x
    inf_compl_le_bot := fun a ↦ Quotient.inductionOn a fun x ↦ inf_compl_le_bot x
    top_le_sup_compl := fun a ↦ Quotient.inductionOn a fun x ↦ top_le_sup_compl x
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun _ _ ↦ rfl }

/-- `antisymmetrizationBooleanAlgebra` inherits Mathlib's `PartialOrder` on `Antisymmetrization`
definitionally. -/
theorem antisymmetrizationBooleanAlgebra_toPartialOrder (α : Type*) [BooleanPrealgebra α] :
    (antisymmetrizationBooleanAlgebra α).toPartialOrder =
      (inferInstance : PartialOrder (Antisymmetrization α (· ≤ ·))) :=
  rfl

/-- `toAntisymmetrization` preserves and reflects `≤` with respect to
`antisymmetrizationBooleanAlgebra`. -/
@[grind =]
theorem toAntisymmetrization_le_iff {α : Type*} [BooleanPrealgebra α] (x y : α) :
    @LE.le _ (antisymmetrizationBooleanAlgebra α).toLE
      (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y) ↔ x ≤ y :=
  Iff.rfl

/-- `toAntisymmetrization` sends `⊥` to `⊥` of `antisymmetrizationBooleanAlgebra`. -/
@[simp, grind =]
theorem toAntisymmetrization_bot (α : Type*) [BooleanPrealgebra α] :
    toAntisymmetrization (· ≤ ·) (⊥ : α) =
      @Bot.bot _ (antisymmetrizationBooleanAlgebra α).toBot :=
  rfl

/-- `toAntisymmetrization` sends `⊤` to `⊤` of `antisymmetrizationBooleanAlgebra`. -/
@[simp, grind =]
theorem toAntisymmetrization_top (α : Type*) [BooleanPrealgebra α] :
    toAntisymmetrization (· ≤ ·) (⊤ : α) =
      @Top.top _ (antisymmetrizationBooleanAlgebra α).toTop :=
  rfl

/-- `toAntisymmetrization` preserves binary meets `⊓`. -/
@[simp, grind =]
theorem toAntisymmetrization_inf {α : Type*} [BooleanPrealgebra α] (x y : α) :
    toAntisymmetrization (· ≤ ·) (x ⊓ y) =
      @Min.min _ (antisymmetrizationBooleanAlgebra α).toMin
        (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y) :=
  rfl

/-- `toAntisymmetrization` preserves binary joins `⊔`. -/
@[simp, grind =]
theorem toAntisymmetrization_sup {α : Type*} [BooleanPrealgebra α] (x y : α) :
    toAntisymmetrization (· ≤ ·) (x ⊔ y) =
      @Max.max _ (antisymmetrizationBooleanAlgebra α).toMax
        (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y) :=
  rfl

/-- `toAntisymmetrization` preserves complements `ᶜ`. -/
@[simp, grind =]
theorem toAntisymmetrization_compl {α : Type*} [BooleanPrealgebra α] (x : α) :
    toAntisymmetrization (· ≤ ·) xᶜ =
      @Compl.compl _ (antisymmetrizationBooleanAlgebra α).toCompl
        (toAntisymmetrization (· ≤ ·) x) :=
  rfl

end Antisymmetrization

end Order.BooleanPrealgebra

namespace Order.BooleanPrealgebraHom

section Antisymmetrization

variable {α β : Type*} [BooleanPrealgebra α] [BooleanPrealgebra β]

/-- The induced map on antisymmetrization quotients preserves `⊥`. -/
@[simp, grind =]
theorem antisymmetrization_map_bot (f : BooleanPrealgebraHom α β) :
    f.toOrderHom.antisymmetrization
      (@Bot.bot _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra α).toBot) =
      @Bot.bot _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra β).toBot := by
  rw [← BooleanPrealgebra.toAntisymmetrization_bot, OrderHom.antisymmetrization_apply_mk,
    coe_toOrderHom, map_bot, BooleanPrealgebra.toAntisymmetrization_bot]

/-- The induced map on antisymmetrization quotients preserves `⊤`. -/
@[simp, grind =]
theorem antisymmetrization_map_top (f : BooleanPrealgebraHom α β) :
    f.toOrderHom.antisymmetrization
      (@Top.top _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra α).toTop) =
      @Top.top _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra β).toTop := by
  rw [← BooleanPrealgebra.toAntisymmetrization_top, OrderHom.antisymmetrization_apply_mk,
    coe_toOrderHom, map_top, BooleanPrealgebra.toAntisymmetrization_top]

/-- The induced map on antisymmetrization quotients preserves `⊓`. -/
@[simp, grind =]
theorem antisymmetrization_map_inf (f : BooleanPrealgebraHom α β)
    (a b : Antisymmetrization α (· ≤ ·)) :
    f.toOrderHom.antisymmetrization
      (@Min.min _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra α).toMin a b) =
      @Min.min _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra β).toMin
        (f.toOrderHom.antisymmetrization a) (f.toOrderHom.antisymmetrization b) := by
  induction a using Antisymmetrization.induction_on with
  | h x =>
    induction b using Antisymmetrization.induction_on with
    | h y =>
      rw [← BooleanPrealgebra.toAntisymmetrization_inf, OrderHom.antisymmetrization_apply_mk,
        OrderHom.antisymmetrization_apply_mk, OrderHom.antisymmetrization_apply_mk,
        coe_toOrderHom, map_inf, BooleanPrealgebra.toAntisymmetrization_inf]

/-- The induced map on antisymmetrization quotients preserves `⊔`. -/
@[simp, grind =]
theorem antisymmetrization_map_sup (f : BooleanPrealgebraHom α β)
    (a b : Antisymmetrization α (· ≤ ·)) :
    f.toOrderHom.antisymmetrization
      (@Max.max _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra α).toMax a b) =
      @Max.max _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra β).toMax
        (f.toOrderHom.antisymmetrization a) (f.toOrderHom.antisymmetrization b) := by
  induction a using Antisymmetrization.induction_on with
  | h x =>
    induction b using Antisymmetrization.induction_on with
    | h y =>
      rw [← BooleanPrealgebra.toAntisymmetrization_sup, OrderHom.antisymmetrization_apply_mk,
        OrderHom.antisymmetrization_apply_mk, OrderHom.antisymmetrization_apply_mk,
        coe_toOrderHom, map_sup, BooleanPrealgebra.toAntisymmetrization_sup]

/-- The induced map on antisymmetrization quotients preserves `ᶜ`. -/
@[simp, grind =]
theorem antisymmetrization_map_compl (f : BooleanPrealgebraHom α β)
    (a : Antisymmetrization α (· ≤ ·)) :
    f.toOrderHom.antisymmetrization
      (@Compl.compl _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra α).toCompl a) =
      @Compl.compl _ (BooleanPrealgebra.antisymmetrizationBooleanAlgebra β).toCompl
        (f.toOrderHom.antisymmetrization a) := by
  induction a using Antisymmetrization.induction_on with
  | h x =>
    rw [← BooleanPrealgebra.toAntisymmetrization_compl, OrderHom.antisymmetrization_apply_mk,
      OrderHom.antisymmetrization_apply_mk, coe_toOrderHom, map_compl,
      BooleanPrealgebra.toAntisymmetrization_compl]

end Antisymmetrization

end Order.BooleanPrealgebraHom

/-! ### 6. Positive and negative separating witnesses -/

namespace Order.BooleanPrealgebra

/-- Nontrivial, non-antisymmetric Boolean prealgebra on `Bool × Fin 2` whose preorder compares
only the first coordinate. Marked `@[expose, instance_reducible]` rather than a global `instance`
to avoid clashing with `Prod.preorder`. -/
@[expose, instance_reducible]
def boolProdFin2 : BooleanPrealgebra (Bool × Fin 2) where
  le x y := x.1 ≤ y.1
  lt x y := x.1 < y.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  bot := (false, 0)
  top := (true, 0)
  min x y := (x.1 ⊓ y.1, 0)
  max x y := (x.1 ⊔ y.1, 0)
  compl x := (!x.1, x.2)
  bot_le x := Bool.false_le x.1
  le_top x := Bool.le_true x.1
  inf_le_left _ _ := _root_.inf_le_left
  inf_le_right _ _ := _root_.inf_le_right
  le_inf _ _ _ := _root_.le_inf
  le_sup_left _ _ := _root_.le_sup_left
  le_sup_right _ _ := _root_.le_sup_right
  sup_le _ _ _ := _root_.sup_le
  inf_sup_le _ _ _ := _root_.inf_sup_le
  inf_compl_le_bot x := BooleanAlgebra.inf_compl_le_bot x.1
  top_le_sup_compl x := BooleanAlgebra.top_le_sup_compl x.1

/-- Order characterization for `boolProdFin2`. -/
theorem boolProdFin2_le_iff (x y : Bool × Fin 2) :
    @LE.le _ boolProdFin2.toLE x y ↔ x.1 ≤ y.1 :=
  Iff.rfl

/-- Bottom element of `boolProdFin2`. -/
theorem boolProdFin2_bot : @Bot.bot _ boolProdFin2.toBot = (false, 0) :=
  rfl

/-- Top element of `boolProdFin2`. -/
theorem boolProdFin2_top : @Top.top _ boolProdFin2.toTop = (true, 0) :=
  rfl

/-- Binary meet in `boolProdFin2`. -/
theorem boolProdFin2_inf (x y : Bool × Fin 2) :
    @Min.min _ boolProdFin2.toMin x y = (x.1 ⊓ y.1, 0) :=
  rfl

/-- Binary join in `boolProdFin2`. -/
theorem boolProdFin2_sup (x y : Bool × Fin 2) :
    @Max.max _ boolProdFin2.toMax x y = (x.1 ⊔ y.1, 0) :=
  rfl

/-- Complement in `boolProdFin2`. -/
theorem boolProdFin2_compl (x : Bool × Fin 2) :
    @Compl.compl _ boolProdFin2.toCompl x = (!x.1, x.2) :=
  rfl

/-- `boolProdFin2` fails antisymmetry: `(false, 0)` and `(false, 1)` are order-equivalent yet
distinct. -/
theorem boolProdFin2_exists_antisymm_ne :
    ∃ x y : Bool × Fin 2,
      @LE.le _ boolProdFin2.toLE x y ∧ @LE.le _ boolProdFin2.toLE y x ∧ x ≠ y :=
  ⟨(false, 0), (false, 1), by rw [boolProdFin2_le_iff], by rw [boolProdFin2_le_iff], by decide⟩

/-- `boolProdFin2` is nontrivial: `(true, 0) ≰ (false, 0)`. -/
theorem boolProdFin2_exists_not_le :
    ∃ x y : Bool × Fin 2, ¬ @LE.le _ boolProdFin2.toLE x y :=
  ⟨(true, 0), (false, 0), by rw [boolProdFin2_le_iff]; decide⟩

/-- The three-element linear order `Fin 3` admits no Boolean preorder structure. -/
theorem not_isBooleanPreorder_fin3 : ¬ IsBooleanPreorder (Fin 3) := by
  intro h
  rw [isBooleanPreorder_iff] at h
  obtain ⟨y, b, t, m, s, hb, ht, ⟨_, _, hm⟩, ⟨_, _, hs⟩, ⟨hmb, _⟩, ⟨_, hts⟩⟩ :=
    h.2.2.2.2.2 (1 : Fin 3)
  have hm0 : m ≤ 0 := hmb.trans (hb 0)
  have hy0 : y = 0 := by
    by_contra hyne
    have h1y : (1 : Fin 3) ≤ y := by omega
    exact absurd ((hm 1 le_rfl h1y).trans hm0) (by decide)
  have h2s : (2 : Fin 3) ≤ s := (ht 2).trans hts
  have hs1 : s ≤ 1 := hs 1 le_rfl (by simp [hy0])
  exact absurd (h2s.trans hs1) (by decide)

end Order.BooleanPrealgebra
