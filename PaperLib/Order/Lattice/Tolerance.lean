/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Lattice.Congruence

import Mathlib.Order.ULift

/-!
# Lattice Tolerances and Ordered Tolerances

This module develops the theory of tolerance relations on lattices and their bijective
correspondence with ordered tolerances on comparable pairs:

- `PaperLib.Order.Lattice.BinaryRel`, `PaperLib.Order.Lattice.BinaryRel.ext`: type of binary
  relations on a carrier type and its pointwise extensionality lemma.
- `Order.LatticeTolerance`: reflexive, symmetric binary relations on a lattice `L` compatible with
  both `⊔` and `⊓`, equipped with `CoeFun`, `@[ext]` extensionality, comparable-pair relations
  `Order.LatticeTolerance.tolLe` (`x ≤_ξ y`) and `Order.LatticeTolerance.tolGe` (`x ≥_ξ y`),
  embeddings from `LatticeCon L` (`LatticeCon.toLatticeTolerance`), and order-dual transport
  `Order.LatticeTolerance.dual`.
- Bandelt's lemma for lattice tolerances: interval convexity (`Order.LatticeTolerance.convex`), the
  join-meet characterization `Order.LatticeTolerance.rel_iff_sup_inf`, bounded join/meet closure
  (`Order.LatticeTolerance.rel_sup_of_le_inf`, `Order.LatticeTolerance.rel_inf_of_sup_le`), and
  full interval closure from endpoint relatedness (`Order.LatticeTolerance.rel_all_of_rel_sup`,
  `Order.LatticeTolerance.rel_all_of_rel_inf`).
- `Order.OrderedTolerance`: reflexive subrelations of `≤` compatible with `⊔` and `⊓`, together
  with interval convexity (`Order.OrderedTolerance.convex`) and unique extension to lattice
  tolerances (`Order.OrderedTolerance.toLatticeTolerance`,
  `Order.LatticeTolerance.orderedToleranceEquiv`).
- Concrete non-congruence tolerance `Order.finThreeChainTolerance` on `Fin 3` and
  universe-polymorphic `Order.exists_not_trans_latticeTolerance`.

## Main definitions

- `PaperLib.Order.Lattice.BinaryRel`: binary relation type on a carrier type `L`.
- `Order.LatticeTolerance`: tolerance relations on a lattice `L`.
- `Order.LatticeTolerance.tolLe`, `Order.LatticeTolerance.tolGe`: induced comparable-below and
  comparable-above relations.
- `LatticeCon.toLatticeTolerance`: canonical map sending a lattice congruence to its underlying
  lattice tolerance.
- `Order.LatticeTolerance.dual`: order-dual equivalence `LatticeTolerance L ≃ LatticeTolerance Lᵒᵈ`.
- `Order.OrderedTolerance`: reflexive subrelations of `≤` compatible with `⊔` and `⊓`.
- `Order.OrderedTolerance.toLatticeTolerance`, `Order.LatticeTolerance.toOrderedTolerance`,
  `Order.LatticeTolerance.orderedToleranceEquiv`: extension, restriction, and bijection between
  lattice tolerances and ordered tolerances.
- `Order.finThreeChainTolerance`: non-transitive lattice tolerance on `Fin 3`.

## Main results

- `PaperLib.Order.Lattice.BinaryRel.ext`: pointwise equivalence extensionality for `BinaryRel`.
- `LatticeCon.toLatticeTolerance_injective`: injectivity of `LatticeCon.toLatticeTolerance`.
- `Order.LatticeTolerance.convex`, `Order.LatticeTolerance.rel_iff_sup_inf`,
  `Order.LatticeTolerance.rel_sup_of_le_inf`, `Order.LatticeTolerance.rel_inf_of_sup_le`,
  `Order.LatticeTolerance.rel_all_of_rel_sup`, `Order.LatticeTolerance.rel_all_of_rel_inf`:
  Bandelt's lemma for lattice tolerances.
- `Order.OrderedTolerance.convex`, `Order.OrderedTolerance.toLatticeTolerance_unique`: interval
  convexity for ordered tolerances and uniqueness of the lattice-tolerance extension.
- `Order.not_trans_finThreeChainTolerance`,
  `Order.finThreeChainTolerance_not_mem_range_toLatticeCon`,
  `Order.exists_not_trans_latticeTolerance`: non-transitivity and non-congruence separation
  results at every universe level.

## References

- Hans-Jürgen Bandelt, *Tolerance relations on lattices*, Bull. Austral. Math. Soc. **23** (1981),
  367–381, `doi:10.1017/s0004972700007255`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`, `MR2768581`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, ISBN `0-521-78451-4`,
  `MR1902334`.
* Dale R. Worley, *On the structure of modular lattices -- Axioms for gluing*, arXiv:2504.05507
  (2025) (source licensed under CC BY 4.0).

## Tags

lattice tolerance, ordered tolerance, Bandelt's lemma, lattice congruence, interval convexity
-/

public section

universe u

namespace PaperLib.Order.Lattice

/-- Type of binary relations `L → L → Prop` on a carrier type `L`. -/
@[expose] def BinaryRel (L : Type u) : Type u := L → L → Prop

/-- Pointwise extensionality for `PaperLib.Order.Lattice.BinaryRel`. -/
@[ext]
theorem BinaryRel.ext {L : Type u} {r₁ r₂ : BinaryRel L}
    (h : ∀ x y : L, r₁ x y ↔ r₂ x y) : r₁ = r₂ := by
  funext x y
  exact propext (h x y)

end PaperLib.Order.Lattice

namespace Order

section LatticeTolerance

/-- A tolerance relation on a lattice `L`: a reflexive, symmetric binary relation compatible with
both join (`⊔`) and meet (`⊓`). -/
@[ext]
structure LatticeTolerance (L : Type*) [Lattice L] where
  /-- The underlying binary tolerance relation on `L`. -/
  rel : PaperLib.Order.Lattice.BinaryRel L
  /-- Reflexivity of the tolerance relation. -/
  refl' : ∀ x : L, rel x x
  /-- Symmetry of the tolerance relation. -/
  symm' : ∀ {x y : L}, rel x y → rel y x
  /-- Compatibility of the tolerance relation with lattice join `⊔`. -/
  sup_compat' : ∀ {w x y z : L}, rel w x → rel y z → rel (w ⊔ y) (x ⊔ z)
  /-- Compatibility of the tolerance relation with lattice meet `⊓`. -/
  inf_compat' : ∀ {w x y z : L}, rel w x → rel y z → rel (w ⊓ y) (x ⊓ z)

namespace LatticeTolerance

variable {L : Type*} [Lattice L]

/-- Coercion of a `LatticeTolerance` to its underlying binary relation `L → L → Prop`. -/
@[coe]
def coeFn (ξ : LatticeTolerance L) : L → L → Prop :=
  ξ.rel

instance instCoeFun : CoeFun (LatticeTolerance L) (fun _ ↦ L → L → Prop) :=
  ⟨LatticeTolerance.coeFn⟩

/-- Definitional unfolding of the underlying relation field `ξ.rel` to `ξ`. -/
theorem rel_def (ξ : LatticeTolerance L) (x y : L) : ξ.rel x y ↔ ξ x y := by
  rfl

/-- Pointwise evaluation of a `LatticeTolerance` constructed via `mk`. -/
@[simp, grind =]
theorem coe_mk (r : L → L → Prop) (hr : ∀ x, r x x) (hs : ∀ {x y}, r x y → r y x)
    (hsup : ∀ {w x y z}, r w x → r y z → r (w ⊔ y) (x ⊔ z))
    (hinf : ∀ {w x y z}, r w x → r y z → r (w ⊓ y) (x ⊓ z)) (x y : L) :
    (⟨r, hr, hs, hsup, hinf⟩ : LatticeTolerance L) x y ↔ r x y := by
  rfl

/-- Reflexivity of a lattice tolerance. -/
@[simp]
theorem refl (ξ : LatticeTolerance L) (x : L) : ξ x x :=
  ξ.refl' x

/-- Symmetry of a lattice tolerance. -/
theorem symm (ξ : LatticeTolerance L) {x y : L} (h : ξ x y) : ξ y x :=
  ξ.symm' h

/-- Symmetry equivalence for a lattice tolerance. -/
theorem symm_iff (ξ : LatticeTolerance L) (x y : L) : ξ x y ↔ ξ y x :=
  ⟨ξ.symm, ξ.symm⟩

/-- Compatibility of a lattice tolerance with join `⊔`. -/
theorem sup_compat (ξ : LatticeTolerance L) {w x y z : L}
    (h₁ : ξ w x) (h₂ : ξ y z) : ξ (w ⊔ y) (x ⊔ z) :=
  ξ.sup_compat' h₁ h₂

/-- Compatibility of a lattice tolerance with meet `⊓`. -/
theorem inf_compat (ξ : LatticeTolerance L) {w x y z : L}
    (h₁ : ξ w x) (h₂ : ξ y z) : ξ (w ⊓ y) (x ⊓ z) :=
  ξ.inf_compat' h₁ h₂

/-- Right-translation invariance of a lattice tolerance under join with a fixed element. -/
theorem sup_compat_left (ξ : LatticeTolerance L) {x y : L} (z : L) (h : ξ x y) :
    ξ (x ⊔ z) (y ⊔ z) :=
  ξ.sup_compat h (ξ.refl z)

/-- Left-translation invariance of a lattice tolerance under join with a fixed element. -/
theorem sup_compat_right (ξ : LatticeTolerance L) (z : L) {x y : L} (h : ξ x y) :
    ξ (z ⊔ x) (z ⊔ y) :=
  ξ.sup_compat (ξ.refl z) h

/-- Right-translation invariance of a lattice tolerance under meet with a fixed element. -/
theorem inf_compat_left (ξ : LatticeTolerance L) {x y : L} (z : L) (h : ξ x y) :
    ξ (x ⊓ z) (y ⊓ z) :=
  ξ.inf_compat h (ξ.refl z)

/-- Left-translation invariance of a lattice tolerance under meet with a fixed element. -/
theorem inf_compat_right (ξ : LatticeTolerance L) (z : L) {x y : L} (h : ξ x y) :
    ξ (z ⊓ x) (z ⊓ y) :=
  ξ.inf_compat (ξ.refl z) h

/-- The comparable-below relation `x ≤_ξ y` induced by a lattice tolerance `ξ`, holding when
`x ≤ y` and `ξ x y`. -/
@[expose]
def tolLe (ξ : LatticeTolerance L) (x y : L) : Prop :=
  x ≤ y ∧ ξ x y

/-- Characterization of the induced comparable-below relation `LatticeTolerance.tolLe`. -/
@[simp, grind =]
theorem tolLe_iff (ξ : LatticeTolerance L) (x y : L) :
    ξ.tolLe x y ↔ x ≤ y ∧ ξ x y :=
  Iff.rfl

/-- The comparable-above relation `x ≥_ξ y` induced by a lattice tolerance `ξ`, holding when
`y ≤ x` and `ξ x y`. -/
@[expose]
def tolGe (ξ : LatticeTolerance L) (x y : L) : Prop :=
  y ≤ x ∧ ξ x y

/-- Characterization of the induced comparable-above relation `LatticeTolerance.tolGe`. -/
@[simp, grind =]
theorem tolGe_iff (ξ : LatticeTolerance L) (x y : L) :
    ξ.tolGe x y ↔ y ≤ x ∧ ξ x y :=
  Iff.rfl

/-- Reflexivity of `LatticeTolerance.tolLe`. -/
theorem tolLe_refl (ξ : LatticeTolerance L) (x : L) : ξ.tolLe x x :=
  ⟨le_rfl, ξ.refl x⟩

/-- Reflexivity of `LatticeTolerance.tolGe`. -/
theorem tolGe_refl (ξ : LatticeTolerance L) (x : L) : ξ.tolGe x x :=
  ⟨le_rfl, ξ.refl x⟩

/-- Duality between `tolGe` and `tolLe`. -/
theorem tolGe_iff_tolLe (ξ : LatticeTolerance L) (x y : L) :
    ξ.tolGe x y ↔ ξ.tolLe y x := by
  simp [ξ.symm_iff]

/-- Compatibility of `tolLe` with join `⊔`. -/
theorem tolLe_sup_compat (ξ : LatticeTolerance L) {w x y z : L}
    (h₁ : ξ.tolLe w x) (h₂ : ξ.tolLe y z) : ξ.tolLe (w ⊔ y) (x ⊔ z) :=
  ⟨sup_le_sup h₁.1 h₂.1, ξ.sup_compat h₁.2 h₂.2⟩

/-- Compatibility of `tolLe` with meet `⊓`. -/
theorem tolLe_inf_compat (ξ : LatticeTolerance L) {w x y z : L}
    (h₁ : ξ.tolLe w x) (h₂ : ξ.tolLe y z) : ξ.tolLe (w ⊓ y) (x ⊓ z) :=
  ⟨inf_le_inf h₁.1 h₂.1, ξ.inf_compat h₁.2 h₂.2⟩

/-- Compatibility of `tolGe` with join `⊔`. -/
theorem tolGe_sup_compat (ξ : LatticeTolerance L) {w x y z : L}
    (h₁ : ξ.tolGe w x) (h₂ : ξ.tolGe y z) : ξ.tolGe (w ⊔ y) (x ⊔ z) :=
  ⟨sup_le_sup h₁.1 h₂.1, ξ.sup_compat h₁.2 h₂.2⟩

/-- Compatibility of `tolGe` with meet `⊓`. -/
theorem tolGe_inf_compat (ξ : LatticeTolerance L) {w x y z : L}
    (h₁ : ξ.tolGe w x) (h₂ : ξ.tolGe y z) : ξ.tolGe (w ⊓ y) (x ⊓ z) :=
  ⟨inf_le_inf h₁.1 h₂.1, ξ.inf_compat h₁.2 h₂.2⟩

end LatticeTolerance

end LatticeTolerance

end Order

namespace LatticeCon

variable {L : Type*} [Lattice L]

/-- Every lattice congruence `c : LatticeCon L` defines a lattice tolerance. -/
def toLatticeTolerance (c : LatticeCon L) : Order.LatticeTolerance L where
  rel := c.r
  refl' := c.refl
  symm' := c.symm
  sup_compat' := c.sup
  inf_compat' := c.inf

/-- Pointwise evaluation of `LatticeCon.toLatticeTolerance`. -/
@[simp, grind =]
theorem toLatticeTolerance_apply (c : LatticeCon L) (x y : L) :
    c.toLatticeTolerance x y ↔ c.r x y := by
  rfl

/-- `LatticeCon.toLatticeTolerance` embeds lattice congruences injectively into lattice
tolerances. -/
theorem toLatticeTolerance_injective :
    Function.Injective (LatticeCon.toLatticeTolerance (L := L)) := by
  intro c₁ c₂ h
  cases c₁
  cases c₂
  congr
  ext x y
  exact iff_of_eq (congrFun (congrFun (congrArg Order.LatticeTolerance.rel h) x) y)

end LatticeCon

namespace Order

section LatticeTolerance

namespace LatticeTolerance

variable {L : Type*} [Lattice L]

/-! ### Bandelt's Lemma for Lattice Tolerances -/

/-- Bandelt's lemma (1): lattice tolerances are convex on intervals; if `ξ x z` and `x ≤ y ≤ z`,
then `ξ x y` and `ξ y z`. -/
theorem convex (ξ : LatticeTolerance L) {x y z : L}
    (hxz : ξ x z) (hxy : x ≤ y) (hyz : y ≤ z) : ξ x y ∧ ξ y z := by
  have h₁ : ξ (x ⊓ y) (z ⊓ y) := ξ.inf_compat_left y hxz
  rw [inf_eq_left.mpr hxy, inf_eq_right.mpr hyz] at h₁
  have h₂ : ξ (x ⊔ y) (z ⊔ y) := ξ.sup_compat_left y hxz
  rw [sup_eq_right.mpr hxy, sup_eq_left.mpr hyz] at h₂
  exact ⟨h₁, h₂⟩

/-- Left endpoint convexity for a lattice tolerance: `ξ x z`, `x ≤ y`, and `y ≤ z` imply
`ξ x y`. -/
theorem convex_left (ξ : LatticeTolerance L) {x y z : L}
    (hxz : ξ x z) (hxy : x ≤ y) (hyz : y ≤ z) : ξ x y :=
  (ξ.convex hxz hxy hyz).1

/-- Right endpoint convexity for a lattice tolerance: `ξ x z`, `x ≤ y`, and `y ≤ z` imply
`ξ y z`. -/
theorem convex_right (ξ : LatticeTolerance L) {x y z : L}
    (hxz : ξ x z) (hxy : x ≤ y) (hyz : y ≤ z) : ξ y z :=
  (ξ.convex hxz hxy hyz).2

/-- Bandelt's lemma (2): two elements are tolerance-related if and only if their join and meet are
tolerance-related. -/
theorem rel_iff_sup_inf (ξ : LatticeTolerance L) (x y : L) :
    ξ x y ↔ ξ (x ⊔ y) (x ⊓ y) := by
  constructor
  · intro hxy
    have hx : ξ x (x ⊓ y) := by
      simpa [inf_idem] using ξ.inf_compat_right x hxy
    have hy : ξ y (x ⊓ y) := by
      simpa [inf_idem, inf_comm] using ξ.inf_compat_right y (ξ.symm hxy)
    simpa [sup_idem] using ξ.sup_compat hx hy
  · intro hsi
    have h₁ : ξ (x ⊔ y) y := by
      simpa [sup_idem, inf_sup_self] using ξ.sup_compat_left y hsi
    have h₂ : ξ x (x ⊔ y) := by
      simpa [sup_idem, inf_sup_self] using ξ.sup_compat_left x (ξ.symm hsi)
    simpa [sup_inf_self, inf_comm y (x ⊔ y)] using ξ.inf_compat h₁ h₂

/-- Meet-to-join form of Bandelt's lemma (2): `ξ x y ↔ ξ (x ⊓ y) (x ⊔ y)`. -/
theorem rel_iff_inf_sup (ξ : LatticeTolerance L) (x y : L) :
    ξ x y ↔ ξ (x ⊓ y) (x ⊔ y) :=
  (ξ.rel_iff_sup_inf x y).trans (ξ.symm_iff _ _)

/-- Comparable-below join-meet characterization: `ξ x y ↔ ξ.tolLe (x ⊓ y) (x ⊔ y)`. -/
theorem rel_iff_inf_tolLe_sup (ξ : LatticeTolerance L) (x y : L) :
    ξ x y ↔ ξ.tolLe (x ⊓ y) (x ⊔ y) := by
  simp [ξ.rel_iff_inf_sup x y]

/-- Comparable-above join-meet characterization: `ξ x y ↔ ξ.tolGe (x ⊔ y) (x ⊓ y)`. -/
theorem rel_iff_sup_tolGe_inf (ξ : LatticeTolerance L) (x y : L) :
    ξ x y ↔ ξ.tolGe (x ⊔ y) (x ⊓ y) := by
  simp [← ξ.rel_iff_sup_inf x y]

/-- Bandelt's lemma (3): if `t` is tolerance-related to both `x` and `y` and `t ≤ x ⊓ y`, then
`t` is tolerance-related to `x ⊔ y`. -/
theorem rel_sup_of_le_inf (ξ : LatticeTolerance L) {t x y : L}
    (htx : ξ t x) (hty : ξ t y) (hle : t ≤ x ⊓ y) : ξ t (x ⊔ y) := by
  have h : ξ (t ⊓ (x ⊓ y)) (x ⊔ y) := by
    rw [inf_eq_left.mpr hle]
    simpa [sup_idem] using ξ.sup_compat htx hty
  rwa [inf_eq_left.mpr hle] at h

/-- Bandelt's lemma (4): if `t` is tolerance-related to both `x` and `y` and `x ⊔ y ≤ t`, then
`t` is tolerance-related to `x ⊓ y`. -/
theorem rel_inf_of_sup_le (ξ : LatticeTolerance L) {t x y : L}
    (htx : ξ t x) (hty : ξ t y) (hle : x ⊔ y ≤ t) : ξ t (x ⊓ y) := by
  have h : ξ (t ⊔ (x ⊔ y)) (x ⊓ y) := by
    rw [sup_eq_left.mpr hle]
    simpa [inf_idem] using ξ.inf_compat htx hty
  rwa [sup_eq_left.mpr hle] at h

/-- Bandelt's lemma (5): if `x` and `y` are both tolerance-related to `x ⊔ y`, then
`ξ (x ⊔ y) (x ⊓ y)`, `ξ x y`, `ξ (x ⊓ y) x`, and `ξ (x ⊓ y) y`. -/
theorem rel_all_of_rel_sup (ξ : LatticeTolerance L) {x y : L}
    (hx : ξ x (x ⊔ y)) (hy : ξ y (x ⊔ y)) :
    ξ (x ⊔ y) (x ⊓ y) ∧ ξ x y ∧ ξ (x ⊓ y) x ∧ ξ (x ⊓ y) y := by
  have hsi : ξ (x ⊔ y) (x ⊓ y) := ξ.rel_inf_of_sup_le (ξ.symm hx) (ξ.symm hy) le_rfl
  have hxy : ξ x y := (ξ.rel_iff_sup_inf x y).mpr hsi
  have his : ξ (x ⊓ y) (x ⊔ y) := ξ.symm hsi
  exact ⟨hsi, hxy,
    ξ.convex_left his inf_le_left le_sup_left,
    ξ.convex_left his inf_le_right le_sup_right⟩

/-- Bandelt's lemma (6): if `x` and `y` are both tolerance-related to `x ⊓ y`, then
`ξ (x ⊓ y) (x ⊔ y)`, `ξ x y`, `ξ (x ⊔ y) x`, and `ξ (x ⊔ y) y`. -/
theorem rel_all_of_rel_inf (ξ : LatticeTolerance L) {x y : L}
    (hx : ξ x (x ⊓ y)) (hy : ξ y (x ⊓ y)) :
    ξ (x ⊓ y) (x ⊔ y) ∧ ξ x y ∧ ξ (x ⊔ y) x ∧ ξ (x ⊔ y) y := by
  have his : ξ (x ⊓ y) (x ⊔ y) := ξ.rel_sup_of_le_inf (ξ.symm hx) (ξ.symm hy) le_rfl
  have hxy : ξ x y := (ξ.rel_iff_inf_sup x y).mpr his
  exact ⟨his, hxy,
    ξ.symm (ξ.convex_right his inf_le_left le_sup_left),
    ξ.symm (ξ.convex_right his inf_le_right le_sup_right)⟩

/-! ### Order Duality for Lattice Tolerances -/

/-- Order-dual equivalence `LatticeTolerance L ≃ LatticeTolerance Lᵒᵈ`, transporting a lattice
tolerance on `L` to the opposite lattice `Lᵒᵈ` by exchanging join and meet compatibility. -/
def dual : LatticeTolerance L ≃ LatticeTolerance Lᵒᵈ where
  toFun ξ :=
    { rel := fun x y ↦ ξ (OrderDual.ofDual x) (OrderDual.ofDual y)
      refl' := fun x ↦ ξ.refl (OrderDual.ofDual x)
      symm' := fun h ↦ ξ.symm h
      sup_compat' := fun h₁ h₂ ↦ ξ.inf_compat h₁ h₂
      inf_compat' := fun h₁ h₂ ↦ ξ.sup_compat h₁ h₂ }
  invFun η :=
    { rel := fun x y ↦ η (OrderDual.toDual x) (OrderDual.toDual y)
      refl' := fun x ↦ η.refl (OrderDual.toDual x)
      symm' := fun h ↦ η.symm h
      sup_compat' := fun h₁ h₂ ↦ η.inf_compat h₁ h₂
      inf_compat' := fun h₁ h₂ ↦ η.sup_compat h₁ h₂ }
  left_inv ξ := by ext x y; rfl
  right_inv η := by ext x y; rfl

/-- Pointwise evaluation of `LatticeTolerance.dual`. -/
@[simp, grind =]
theorem dual_apply (ξ : LatticeTolerance L) (x y : Lᵒᵈ) :
    ξ.dual x y ↔ ξ (OrderDual.ofDual x) (OrderDual.ofDual y) := by
  rfl

/-- Pointwise evaluation of `LatticeTolerance.dual.symm`. -/
@[simp, grind =]
theorem dual_symm_apply (η : LatticeTolerance Lᵒᵈ) (x y : L) :
    (LatticeTolerance.dual.symm η) x y ↔ η (OrderDual.toDual x) (OrderDual.toDual y) := by
  rfl

/-- Evaluation of `LatticeTolerance.dual` on `OrderDual.toDual` images. -/
theorem dual_toDual (ξ : LatticeTolerance L) (x y : L) :
    ξ.dual (OrderDual.toDual x) (OrderDual.toDual y) ↔ ξ x y := by
  rfl

end LatticeTolerance

end LatticeTolerance

section OrderedTolerance

/-- An ordered tolerance on a lattice `L`: a reflexive subrelation of `≤` compatible with both
join (`⊔`) and meet (`⊓`). -/
@[ext]
structure OrderedTolerance (L : Type*) [Lattice L] where
  /-- The underlying binary relation on comparable pairs of `L`. -/
  rel : PaperLib.Order.Lattice.BinaryRel L
  /-- Every related pair satisfies `x ≤ y`. -/
  le_of_rel' : ∀ {x y : L}, rel x y → x ≤ y
  /-- Reflexivity of the ordered tolerance. -/
  refl' : ∀ x : L, rel x x
  /-- Compatibility of the ordered tolerance with lattice join `⊔`. -/
  sup_compat' : ∀ {w x y z : L}, rel w x → rel y z → rel (w ⊔ y) (x ⊔ z)
  /-- Compatibility of the ordered tolerance with lattice meet `⊓`. -/
  inf_compat' : ∀ {w x y z : L}, rel w x → rel y z → rel (w ⊓ y) (x ⊓ z)

namespace OrderedTolerance

variable {L : Type*} [Lattice L]

/-- Coercion of an `OrderedTolerance` to its underlying binary relation `L → L → Prop`. -/
@[coe]
def coeFn (ρ : OrderedTolerance L) : L → L → Prop :=
  ρ.rel

instance instCoeFun : CoeFun (OrderedTolerance L) (fun _ ↦ L → L → Prop) :=
  ⟨OrderedTolerance.coeFn⟩

/-- Definitional unfolding of the underlying relation field `ρ.rel` to `ρ`. -/
theorem rel_def (ρ : OrderedTolerance L) (x y : L) : ρ.rel x y ↔ ρ x y := by
  rfl

/-- Pointwise evaluation of an `OrderedTolerance` constructed via `mk`. -/
@[simp, grind =]
theorem coe_mk (r : L → L → Prop) (hle : ∀ {x y}, r x y → x ≤ y) (hr : ∀ x, r x x)
    (hsup : ∀ {w x y z}, r w x → r y z → r (w ⊔ y) (x ⊔ z))
    (hinf : ∀ {w x y z}, r w x → r y z → r (w ⊓ y) (x ⊓ z)) (x y : L) :
    (⟨r, hle, hr, hsup, hinf⟩ : OrderedTolerance L) x y ↔ r x y := by
  rfl

/-- Every pair related by an ordered tolerance satisfies `x ≤ y`. -/
theorem le_of_rel (ρ : OrderedTolerance L) {x y : L} (h : ρ x y) : x ≤ y :=
  ρ.le_of_rel' h

/-- Reflexivity of an ordered tolerance. -/
@[simp]
theorem refl (ρ : OrderedTolerance L) (x : L) : ρ x x :=
  ρ.refl' x

/-- Compatibility of an ordered tolerance with join `⊔`. -/
theorem sup_compat (ρ : OrderedTolerance L) {w x y z : L}
    (h₁ : ρ w x) (h₂ : ρ y z) : ρ (w ⊔ y) (x ⊔ z) :=
  ρ.sup_compat' h₁ h₂

/-- Compatibility of an ordered tolerance with meet `⊓`. -/
theorem inf_compat (ρ : OrderedTolerance L) {w x y z : L}
    (h₁ : ρ w x) (h₂ : ρ y z) : ρ (w ⊓ y) (x ⊓ z) :=
  ρ.inf_compat' h₁ h₂

/-- Antisymmetry of an ordered tolerance inherited from the ambient lattice order. -/
theorem antisymm (ρ : OrderedTolerance L) {x y : L} (h₁ : ρ x y) (h₂ : ρ y x) : x = y :=
  le_antisymm (ρ.le_of_rel h₁) (ρ.le_of_rel h₂)

/-- Convexity of ordered tolerances: if `ρ x z` and `x ≤ y ≤ z`, then `ρ x y` and `ρ y z`. -/
theorem convex (ρ : OrderedTolerance L) {x y z : L}
    (hxz : ρ x z) (hxy : x ≤ y) (hyz : y ≤ z) : ρ x y ∧ ρ y z := by
  have h₁ : ρ (x ⊓ y) (z ⊓ y) := ρ.inf_compat hxz (ρ.refl y)
  rw [inf_eq_left.mpr hxy, inf_eq_right.mpr hyz] at h₁
  have h₂ : ρ (x ⊔ y) (z ⊔ y) := ρ.sup_compat hxz (ρ.refl y)
  rw [sup_eq_right.mpr hxy, sup_eq_left.mpr hyz] at h₂
  exact ⟨h₁, h₂⟩

/-- Left endpoint convexity for an ordered tolerance. -/
theorem convex_left (ρ : OrderedTolerance L) {x y z : L}
    (hxz : ρ x z) (hxy : x ≤ y) (hyz : y ≤ z) : ρ x y :=
  (ρ.convex hxz hxy hyz).1

/-- Right endpoint convexity for an ordered tolerance. -/
theorem convex_right (ρ : OrderedTolerance L) {x y z : L}
    (hxz : ρ x z) (hxy : x ≤ y) (hyz : y ≤ z) : ρ y z :=
  (ρ.convex hxz hxy hyz).2

private lemma sup_inf_le_inf_sup_four (a b c d : L) :
    (a ⊓ b) ⊔ (c ⊓ d) ≤ (a ⊔ c) ⊓ (b ⊔ d) :=
  sup_le
    (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
    (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right))

/-- Unique extension of an ordered tolerance `ρ` to a lattice tolerance on `L`, relating `x` and
`y` whenever `ρ (x ⊓ y) (x ⊔ y)`. -/
def toLatticeTolerance (ρ : OrderedTolerance L) : LatticeTolerance L where
  rel x y := ρ (x ⊓ y) (x ⊔ y)
  refl' x := by simp
  symm' h := by simpa [inf_comm, sup_comm] using h
  sup_compat' {w x y z} h₁ h₂ := by
    have hsup : ρ ((w ⊓ x) ⊔ (y ⊓ z)) ((w ⊔ y) ⊔ (x ⊔ z)) := by
      simpa [sup_assoc, sup_left_comm] using ρ.sup_compat h₁ h₂
    exact ρ.convex_right hsup (sup_inf_le_inf_sup_four w x y z) inf_le_sup
  inf_compat' {w x y z} h₁ h₂ := by
    have hinf : ρ ((w ⊓ y) ⊓ (x ⊓ z)) ((w ⊔ x) ⊓ (y ⊔ z)) := by
      simpa [inf_assoc, inf_left_comm] using ρ.inf_compat h₁ h₂
    exact ρ.convex_left hinf inf_le_sup (sup_inf_le_inf_sup_four w y x z)

/-- Pointwise evaluation of `OrderedTolerance.toLatticeTolerance`. -/
@[simp, grind =]
theorem toLatticeTolerance_apply (ρ : OrderedTolerance L) (x y : L) :
    ρ.toLatticeTolerance x y ↔ ρ (x ⊓ y) (x ⊔ y) := by
  rfl

/-- On comparable pairs `x ≤ y`, `ρ.toLatticeTolerance` agrees with `ρ`. -/
theorem toLatticeTolerance_of_le (ρ : OrderedTolerance L) {x y : L} (hxy : x ≤ y) :
    ρ.toLatticeTolerance x y ↔ ρ x y := by
  simp [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]

end OrderedTolerance

namespace LatticeTolerance

variable {L : Type*} [Lattice L]

/-- Restriction of a lattice tolerance `ξ` to comparable pairs `x ≤ y`, yielding an
`OrderedTolerance L`. -/
def toOrderedTolerance (ξ : LatticeTolerance L) : OrderedTolerance L where
  rel x y := x ≤ y ∧ ξ x y
  le_of_rel' h := h.1
  refl' x := ⟨le_rfl, ξ.refl x⟩
  sup_compat' h₁ h₂ := ⟨sup_le_sup h₁.1 h₂.1, ξ.sup_compat h₁.2 h₂.2⟩
  inf_compat' h₁ h₂ := ⟨inf_le_inf h₁.1 h₂.1, ξ.inf_compat h₁.2 h₂.2⟩

/-- Pointwise evaluation of `LatticeTolerance.toOrderedTolerance`. -/
@[simp, grind =]
theorem toOrderedTolerance_apply (ξ : LatticeTolerance L) (x y : L) :
    ξ.toOrderedTolerance x y ↔ x ≤ y ∧ ξ x y := by
  rfl

/-- Agreement between `LatticeTolerance.toOrderedTolerance` and `LatticeTolerance.tolLe`. -/
theorem toOrderedTolerance_eq_tolLe (ξ : LatticeTolerance L) (x y : L) :
    ξ.toOrderedTolerance x y ↔ ξ.tolLe x y := by
  rfl

/-- Canonical bijection between lattice tolerances and ordered tolerances on a lattice `L`, given
by restriction to comparable pairs and unique extension via meet and join. -/
def orderedToleranceEquiv : LatticeTolerance L ≃ OrderedTolerance L where
  toFun := LatticeTolerance.toOrderedTolerance
  invFun := OrderedTolerance.toLatticeTolerance
  left_inv ξ := by
    ext x y
    simp only [rel_def, OrderedTolerance.toLatticeTolerance_apply, toOrderedTolerance_apply]
    simpa using (ξ.rel_iff_inf_sup x y).symm
  right_inv ρ := by
    ext x y
    simp only [OrderedTolerance.rel_def, toOrderedTolerance_apply,
      OrderedTolerance.toLatticeTolerance_apply]
    constructor
    · rintro ⟨hxy, h⟩
      rwa [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy] at h
    · intro h
      have hxy : x ≤ y := ρ.le_of_rel h
      refine ⟨hxy, ?_⟩
      simpa [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy] using h

/-- Forward evaluation of `LatticeTolerance.orderedToleranceEquiv`. -/
@[simp, grind =]
theorem orderedToleranceEquiv_apply (ξ : LatticeTolerance L) :
    ξ.orderedToleranceEquiv = ξ.toOrderedTolerance := by
  rfl

/-- Inverse evaluation of `LatticeTolerance.orderedToleranceEquiv`. -/
@[simp, grind =]
theorem orderedToleranceEquiv_symm_apply (ρ : OrderedTolerance L) :
    LatticeTolerance.orderedToleranceEquiv.symm ρ = ρ.toLatticeTolerance := by
  rfl

end LatticeTolerance

namespace OrderedTolerance

variable {L : Type*} [Lattice L]

/-- Uniqueness of the lattice tolerance extending an ordered tolerance `ρ`. -/
theorem toLatticeTolerance_unique (ρ : OrderedTolerance L) (ξ : LatticeTolerance L)
    (h : ∀ {x y : L}, x ≤ y → (ξ x y ↔ ρ x y)) : ξ = ρ.toLatticeTolerance := by
  have heq : ξ.toOrderedTolerance = ρ := by
    ext x y
    simp only [rel_def, LatticeTolerance.toOrderedTolerance_apply]
    constructor
    · rintro ⟨hxy, hrel⟩
      exact (h hxy).mp hrel
    · intro hrel
      have hxy : x ≤ y := ρ.le_of_rel hrel
      exact ⟨hxy, (h hxy).mpr hrel⟩
  calc
    ξ = ξ.toOrderedTolerance.toLatticeTolerance :=
      (LatticeTolerance.orderedToleranceEquiv.left_inv ξ).symm
    _ = ρ.toLatticeTolerance := by rw [heq]

end OrderedTolerance

end OrderedTolerance

section NonCongruenceWitness

/-- The tolerance relation on the three-element chain `Fin 3` relating `x` and `y` whenever
`|x - y| ≤ 1`, i.e., `x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1`. -/
def finThreeChainTolerance : LatticeTolerance (Fin 3) where
  rel x y := x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1
  refl' x := ⟨Nat.le_succ _, Nat.le_succ _⟩
  symm' h := ⟨h.2, h.1⟩
  sup_compat' {w x y z} h₁ h₂ := by
    change (max w y).val ≤ (max x z).val + 1 ∧ (max x z).val ≤ (max w y).val + 1
    rw [Fin.val_max, Fin.val_max]
    omega
  inf_compat' {w x y z} h₁ h₂ := by
    change (min w y).val ≤ (min x z).val + 1 ∧ (min x z).val ≤ (min w y).val + 1
    rw [Fin.val_min, Fin.val_min]
    omega

/-- Pointwise evaluation of `Order.finThreeChainTolerance`. -/
@[simp, grind =]
theorem finThreeChainTolerance_apply (x y : Fin 3) :
    finThreeChainTolerance x y ↔ x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1 := by
  rfl

/-- `Order.finThreeChainTolerance` is not transitive: `0` and `1` are related and `1` and `2`
are related, but `0` and `2` are not related. -/
theorem not_trans_finThreeChainTolerance :
    ¬ ∀ x y z : Fin 3,
      finThreeChainTolerance x y → finThreeChainTolerance y z → finThreeChainTolerance x z := by
  intro htrans
  have h01 : finThreeChainTolerance 0 1 := by simp
  have h12 : finThreeChainTolerance 1 2 := by simp
  have h02 : finThreeChainTolerance 0 2 := htrans 0 1 2 h01 h12
  simp at h02

/-- `Order.finThreeChainTolerance` does not arise from any `LatticeCon (Fin 3)`. -/
theorem finThreeChainTolerance_not_mem_range_toLatticeCon :
    ¬ ∃ c : LatticeCon (Fin 3), c.toLatticeTolerance = finThreeChainTolerance := by
  rintro ⟨c, hc⟩
  apply not_trans_finThreeChainTolerance
  intro x y z hxy hyz
  rw [← hc] at hxy hyz ⊢
  exact c.trans hxy hyz

/-- Existence of a concrete nontrivial lattice tolerance in universe `u` that is not transitive
(and hence not a lattice congruence). -/
theorem exists_not_trans_latticeTolerance :
    ∃ (L : Type u) (_ : Lattice L) (ξ : LatticeTolerance L),
      ¬ ∀ x y z : L, ξ x y → ξ y z → ξ x z := by
  let ξ : LatticeTolerance (ULift.{u} (Fin 3)) :=
    { rel := fun x y ↦ finThreeChainTolerance x.down y.down
      refl' := fun x ↦ finThreeChainTolerance.refl x.down
      symm' := fun h ↦ finThreeChainTolerance.symm h
      sup_compat' := fun h₁ h₂ ↦ finThreeChainTolerance.sup_compat h₁ h₂
      inf_compat' := fun h₁ h₂ ↦ finThreeChainTolerance.inf_compat h₁ h₂ }
  refine ⟨ULift.{u} (Fin 3), inferInstance, ξ, fun htrans ↦ ?_⟩
  apply not_trans_finThreeChainTolerance
  intro x y z hxy hyz
  exact htrans (ULift.up x) (ULift.up y) (ULift.up z) hxy hyz

end NonCongruenceWitness

end Order
