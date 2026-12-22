/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.Algebra.Quandle.EnvelopingGroup
public import PaperLib.Algebra.Quandle.Quotient

import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Injective Racks, Conjugation Images, Dual Quandles, and Alexander Injectivity

This module develops injective racks and quandles (those for which `Rack.toEnvelGroup R` is
injective), the canonical image subrack `Rack.envelRange R = (Rack.toEnvelGroup R).rackRange` inside
`Quandle.Conj (Rack.EnvelGroup R)` with its enveloping group isomorphism
`Rack.EnvelGroup.envelRangeEquiv`, the duality isomorphism
`Rack.EnvelGroup.oppositeEquiv : Rack.EnvelGroup R ≃* Rack.EnvelGroup Rᵐᵒᵖ`, semidirect-product
injectivity of `Rack.toEnvelGroup` for additive and module Alexander quandles, the dual Alexander
isomorphism `(Quandle.Alexander R M t)ᵐᵒᵖ ≃◃ Quandle.Alexander R M t⁻¹`, and the classification of
when two prime-modulus Alexander quandles over `ZMod p` are isomorphic. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Rack.IsInjective`: injectivity predicate `Function.Injective (Rack.toEnvelGroup R)`.
* `Rack.envelRange`, `Rack.toEnvelRange`: canonical conjugation-image subrack inside
  `Quandle.Conj (Rack.EnvelGroup R)` and surjective corestriction `R →◃ Rack.envelRange R`.
* `Rack.EnvelGroup.envelRangeEquiv`: canonical group isomorphism
  `EnvelGroup (envelRange R) ≃* EnvelGroup R`.
* `Rack.EnvelGroup.oppositeEquiv`: canonical group isomorphism `EnvelGroup R ≃* EnvelGroup Rᵐᵒᵖ`
  sending `toEnvelGroup R x` to `(toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹`.
* `Quandle.Alexander.oppositeEquiv`: canonical quandle isomorphism
  `(Alexander R M t)ᵐᵒᵖ ≃◃ Alexander R M t⁻¹`.

## Main results

* `Rack.isInjective_def`, `Rack.isInjective_iff`, `Rack.IsInjective.of_equiv`,
  `Rack.isInjective_congr`: characterization and equivalence invariance of `Rack.IsInjective`.
* `Rack.surjective_toEnvelRange`, `Rack.coe_envelRange_act`, `Rack.subtype_comp_toEnvelRange`,
  `Rack.EnvelGroup.envelRangeEquiv_toEnvelGroup`,
  `Rack.EnvelGroup.envelRangeEquiv_symm_toEnvelGroup`, `Rack.isInjective_envelRange`,
  `Rack.card_envelRange_lt_of_not_isInjective`,
  `Rack.not_nonempty_equiv_envelRange_of_not_isInjective`: enveloping-group reduction to the
  always-injective conjugation image and strict cardinality drop for non-injective finite racks.
* `Rack.EnvelGroup.oppositeEquiv_toEnvelGroup`,
  `Rack.EnvelGroup.oppositeEquiv_symm_toEnvelGroup`, `Rack.isInjective_opposite_iff`: generator
  action of `oppositeEquiv` and invariance of injectivity under duality.
* `Quandle.AddAlexander.toEnvelGroup_injective`, `Quandle.AddAlexander.isInjective`,
  `Quandle.Alexander.toEnvelGroup_injective`, `Quandle.Alexander.isInjective`: injectivity of
  additive and module Alexander quandles via semidirect products.
* `Quandle.Alexander.oppositeEquiv_apply`, `Quandle.Alexander.oppositeEquiv_symm_apply`,
  `Quandle.Alexander.zmod_prime_equiv_iff`: dual evaluation formulas and prime-modulus isomorphism
  classification `Alexander (ZMod p) (ZMod p) t ≃◃ Alexander (ZMod p) (ZMod p) s ↔ t = s`.

## References

* D. Joyce, *A classifying invariant of knots, the knot quandle*, J. Pure Appl. Algebra **23**
  (1982), no. 1, 37–65, `doi:10.1016/0022-4049(82)90077-9`.
* R. Fenn and C. Rourke, *Racks and links in codimension two*, J. Knot Theory Ramifications **1**
  (1992), no. 4, 343–406, `doi:10.1142/s0218216592000203`.
* N. Andruskiewitsch and M. Graña, *From racks to pointed Hopf algebras*, Adv. Math. **178**
  (2003), no. 2, 177–243, `doi:10.1016/s0001-8708(02)00071-3`.
* V. Bardakov, T. Nasybullov, and M. Singh, *Automorphism groups of quandles and related groups*,
  Monatsh. Math. **189** (2019), 1–21, `doi:10.1007/s00605-018-1202-y`.
* M. Elhamdadi and S. Nelson, *Quandles: An Introduction to the Algebra of Knots*, Student
  Mathematical Library **74**, American Mathematical Society, Providence, RI (2015),
  `doi:10.1090/stml/074`.
* Mohamad Maassarani, *Quandles with isomorphic representation categories*, arXiv:2610.17769
  (2026) (source licensed under CC BY 4.0).

## Tags

rack, quandle, injective quandle, enveloping group, dual quandle, Alexander quandle
-/

public section

open scoped Quandles

namespace Rack

/-! ### Injective Racks and Enveloping-Group Image Subracks -/

section Injectivity

variable {R R₁ R₂ : Type*} [Rack R] [Rack R₁] [Rack R₂]

variable (R) in
/-- A rack (or quandle) `R` is injective if its canonical map `Rack.toEnvelGroup R` into its
universal enveloping group is injective. -/
@[expose]
def IsInjective : Prop := Function.Injective (toEnvelGroup R)

variable (R) in
/-- Definitional unfolding of `Rack.IsInjective`. -/
theorem isInjective_def : IsInjective R = Function.Injective (toEnvelGroup R) := rfl

/-- Characterization of `Rack.IsInjective R` as injectivity of `Rack.toEnvelGroup R`. -/
@[simp, grind =]
theorem isInjective_iff : IsInjective R ↔ Function.Injective (toEnvelGroup R) := Iff.rfl

/-- Injectivity transfers along any rack equivalence `e : R₁ ≃◃ R₂`. -/
theorem IsInjective.of_equiv (h : IsInjective R₁) (e : R₁ ≃◃ R₂) : IsInjective R₂ := by
  intro x y hxy
  have heq : EnvelGroup.mapEquiv e (toEnvelGroup R₁ (e.symm x)) =
      EnvelGroup.mapEquiv e (toEnvelGroup R₁ (e.symm y)) := by
    simpa [EnvelGroup.mapEquiv_toEnvelGroup] using hxy
  exact e.symm.injective (h ((EnvelGroup.mapEquiv e).injective heq))

/-- Injectivity is invariant under rack equivalence `e : R₁ ≃◃ R₂`. -/
theorem isInjective_congr (e : R₁ ≃◃ R₂) : IsInjective R₁ ↔ IsInjective R₂ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

variable (R) in
/-- The image subrack `(Rack.toEnvelGroup R).rackRange` inside `Quandle.Conj (EnvelGroup R)`
(a subquandle when `R` is a quandle). -/
abbrev envelRange : Subrack (Quandle.Conj (EnvelGroup R)) :=
  (toEnvelGroup R).rackRange

variable (R) in
/-- Surjective corestriction `R →◃ Rack.envelRange R` onto the conjugation image inside
`EnvelGroup R`. -/
abbrev toEnvelRange : R →◃ envelRange R :=
  (toEnvelGroup R).rackRangeRestrict

variable (R) in
/-- Surjectivity of `Rack.toEnvelRange R : R →◃ Rack.envelRange R`. -/
theorem surjective_toEnvelRange :
    Function.Surjective (toEnvelRange R) :=
  (toEnvelGroup R).surjective_rackRangeRestrict

variable (R) in
/-- On `Rack.envelRange R` (`Quandle.Conj (EnvelGroup R)` subrack), left action coincides with
group conjugation in `EnvelGroup R`. -/
@[simp]
theorem coe_envelRange_act (x y : envelRange R) :
    ((x ◃ y : envelRange R) : EnvelGroup R) =
      (x : EnvelGroup R) * (y : EnvelGroup R) * (x : EnvelGroup R)⁻¹ :=
  rfl

variable (R) in
/-- Inclusion `Subrack.subtype (envelRange R)` intertwines `toEnvelRange R` with
`toEnvelGroup R`. -/
@[simp]
theorem subtype_comp_toEnvelRange :
    (envelRange R).subtype.comp (toEnvelRange R) = toEnvelGroup R := rfl

namespace EnvelGroup

variable (R) in
/-- Canonical group isomorphism `EnvelGroup (envelRange R) ≃* EnvelGroup R` showing that a rack
and its conjugation image inside `EnvelGroup R` share isomorphic enveloping groups. -/
@[expose]
def envelRangeEquiv : EnvelGroup (envelRange R) ≃* EnvelGroup R :=
  let fwd : EnvelGroup (envelRange R) →* EnvelGroup R :=
    toEnvelGroup.map (envelRange R).subtype
  let inv : EnvelGroup R →* EnvelGroup (envelRange R) :=
    mapHom (toEnvelRange R)
  { fwd with
    invFun := inv
    left_inv := fun w ↦ by
      have hcomp : inv.comp fwd = MonoidHom.id (EnvelGroup (envelRange R)) := by
        ext u
        obtain ⟨x, rfl⟩ := surjective_toEnvelRange R u
        change inv (fwd (toEnvelGroup (envelRange R) (toEnvelRange R x))) = _
        have hfwd : fwd (toEnvelGroup (envelRange R) (toEnvelRange R x)) = toEnvelGroup R x :=
          toEnvelGroup.map_toEnvelGroup (envelRange R).subtype (toEnvelRange R x)
        rw [hfwd]
        simp [inv, mapHom_toEnvelGroup]
      exact DFunLike.congr_fun hcomp w
    right_inv := fun w ↦ by
      have hcomp : fwd.comp inv = MonoidHom.id (EnvelGroup R) := by
        ext x
        change fwd (inv (toEnvelGroup R x)) = toEnvelGroup R x
        have hinv : inv (toEnvelGroup R x) = toEnvelGroup (envelRange R) (toEnvelRange R x) := by
          simp [inv, mapHom_toEnvelGroup]
        rw [hinv]
        exact toEnvelGroup.map_toEnvelGroup (envelRange R).subtype (toEnvelRange R x)
      exact DFunLike.congr_fun hcomp w }

/-- Evaluation of `Rack.EnvelGroup.envelRangeEquiv R` on a generator `toEnvelGroup _ u`. -/
@[simp, grind =]
theorem envelRangeEquiv_toEnvelGroup (u : envelRange R) :
    envelRangeEquiv R (toEnvelGroup (envelRange R) u) = (u : EnvelGroup R) :=
  toEnvelGroup.map_toEnvelGroup (envelRange R).subtype u

/-- Evaluation of `(Rack.EnvelGroup.envelRangeEquiv R).symm` on a generator `toEnvelGroup R x`. -/
@[simp, grind =]
theorem envelRangeEquiv_symm_toEnvelGroup (x : R) :
    (envelRangeEquiv R).symm (toEnvelGroup R x) = toEnvelGroup (envelRange R) (toEnvelRange R x) :=
  mapHom_toEnvelGroup (toEnvelRange R) x

end EnvelGroup

variable (R) in
/-- The conjugation image subrack `Rack.envelRange R` is always injective. -/
theorem isInjective_envelRange : IsInjective (envelRange R) := by
  intro u v huv
  apply Subtype.ext
  have h := congrArg (EnvelGroup.envelRangeEquiv R) huv
  simpa only [EnvelGroup.envelRangeEquiv_toEnvelGroup] using h

/-- If `R` is finite and not injective (`¬ Rack.IsInjective R`), then the canonical surjection
`Rack.toEnvelRange R : R →◃ Rack.envelRange R` strictly decreases cardinality. -/
theorem card_envelRange_lt_of_not_isInjective [Finite R] (h : ¬ IsInjective R) :
    Nat.card (envelRange R) < Nat.card R := by
  have : Fintype R := Fintype.ofFinite R
  have : Finite (envelRange R) := Finite.of_surjective _ (surjective_toEnvelRange R)
  have : Fintype (envelRange R) := Fintype.ofFinite (envelRange R)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : Fintype.card (envelRange R) ≤ Fintype.card R :=
    Fintype.card_le_of_surjective (toEnvelRange R) (surjective_toEnvelRange R)
  refine lt_of_le_of_ne hle fun heq ↦ h ?_
  have hbij : Function.Bijective (toEnvelRange R) :=
    (Fintype.bijective_iff_surjective_and_card (toEnvelRange R)).mpr
      ⟨surjective_toEnvelRange R, heq.symm⟩
  intro x y hxy
  exact hbij.1 (Subtype.ext hxy)

/-- Hence a finite non-injective rack `R` is not isomorphic to `Rack.envelRange R`. -/
theorem not_nonempty_equiv_envelRange_of_not_isInjective [Finite R] (h : ¬ IsInjective R) :
    IsEmpty (R ≃◃ envelRange R) :=
  ⟨fun e ↦ (card_envelRange_lt_of_not_isInjective h).ne (Nat.card_congr e.toEquiv).symm⟩

/-! ### Duality (`Rᵐᵒᵖ`) and Enveloping Group Isomorphism -/

namespace EnvelGroup

variable (R) in
/-- Canonical group isomorphism `EnvelGroup R ≃* EnvelGroup Rᵐᵒᵖ` between the enveloping group
of a rack `R` and that of its dual/opposite rack `Rᵐᵒᵖ`, mapping `toEnvelGroup R x` to
`(toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹`. -/
@[expose]
def oppositeEquiv : EnvelGroup R ≃* EnvelGroup Rᵐᵒᵖ :=
  let fwdHom : R →◃ Quandle.Conj (EnvelGroup Rᵐᵒᵖ) :=
    { toFun := fun x ↦ (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹
      map_act' := fun {x y} ↦ by
        have hrel : toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x) *
            toEnvelGroup Rᵐᵒᵖ (MulOpposite.op (x ◃ y)) *
            (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹ =
            toEnvelGroup Rᵐᵒᵖ (MulOpposite.op y) := by
          have h := toEnvelGroup_act (MulOpposite.op x) (MulOpposite.op (x ◃ y))
          simpa only [Rack.op_act_op_eq, Rack.invAct_act_eq] using h.symm
        have hxy : toEnvelGroup Rᵐᵒᵖ (MulOpposite.op (x ◃ y)) =
            (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹ * toEnvelGroup Rᵐᵒᵖ (MulOpposite.op y) *
              toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x) := by
          rw [← hrel]
          group
        change (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op (x ◃ y)))⁻¹ =
          (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹ * (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op y))⁻¹ *
            ((toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹)⁻¹
        rw [hxy]
        group }
  let bwdHom : Rᵐᵒᵖ →◃ Quandle.Conj (EnvelGroup R) :=
    { toFun := fun x ↦ (toEnvelGroup R (MulOpposite.unop x))⁻¹
      map_act' := fun {x y} ↦ by
        induction x using MulOpposite.rec' with | h x =>
        induction y using MulOpposite.rec' with | h y =>
        have hrel : toEnvelGroup R (x ◃⁻¹ y) =
            (toEnvelGroup R x)⁻¹ * toEnvelGroup R y * toEnvelGroup R x :=
          toEnvelGroup_invAct x y
        change (toEnvelGroup R (x ◃⁻¹ y))⁻¹ =
          (toEnvelGroup R x)⁻¹ * (toEnvelGroup R y)⁻¹ * ((toEnvelGroup R x)⁻¹)⁻¹
        rw [hrel]
        group }
  let fwd : EnvelGroup R →* EnvelGroup Rᵐᵒᵖ := toEnvelGroup.map fwdHom
  let inv : EnvelGroup Rᵐᵒᵖ →* EnvelGroup R := toEnvelGroup.map bwdHom
  { fwd with
    invFun := inv
    left_inv := fun w ↦ by
      have hcomp : inv.comp fwd = MonoidHom.id (EnvelGroup R) := by
        ext x
        change inv (fwd (toEnvelGroup R x)) = toEnvelGroup R x
        have hfwd : fwd (toEnvelGroup R x) = (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹ :=
          toEnvelGroup.map_toEnvelGroup fwdHom x
        have hinv : inv (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x)) = (toEnvelGroup R x)⁻¹ :=
          toEnvelGroup.map_toEnvelGroup bwdHom (MulOpposite.op x)
        rw [hfwd, map_inv, hinv, inv_inv]
      exact DFunLike.congr_fun hcomp w
    right_inv := fun w ↦ by
      have hcomp : fwd.comp inv = MonoidHom.id (EnvelGroup Rᵐᵒᵖ) := by
        ext u
        induction u using MulOpposite.rec' with | h x =>
        change fwd (inv (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))) =
          toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x)
        have hinv : inv (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x)) = (toEnvelGroup R x)⁻¹ :=
          toEnvelGroup.map_toEnvelGroup bwdHom (MulOpposite.op x)
        have hfwd : fwd (toEnvelGroup R x) = (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹ :=
          toEnvelGroup.map_toEnvelGroup fwdHom x
        rw [hinv, map_inv, hfwd, inv_inv]
      exact DFunLike.congr_fun hcomp w }

/-- Action of `Rack.EnvelGroup.oppositeEquiv R` on a generator `toEnvelGroup R x`. -/
@[simp, grind =]
theorem oppositeEquiv_toEnvelGroup (x : R) :
    oppositeEquiv R (toEnvelGroup R x) = (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x))⁻¹ := by
  dsimp [oppositeEquiv]
  exact toEnvelGroup.map_toEnvelGroup _ x

/-- Action of `(Rack.EnvelGroup.oppositeEquiv R).symm` on a generator `toEnvelGroup Rᵐᵒᵖ x`. -/
@[simp, grind =]
theorem oppositeEquiv_symm_toEnvelGroup (x : Rᵐᵒᵖ) :
    (oppositeEquiv R).symm (toEnvelGroup Rᵐᵒᵖ x) = (toEnvelGroup R (MulOpposite.unop x))⁻¹ := by
  dsimp [oppositeEquiv]
  exact toEnvelGroup.map_toEnvelGroup _ x

end EnvelGroup

variable (R) in
/-- A rack `R` is injective (`Rack.IsInjective R`) if and only if its dual/opposite rack `Rᵐᵒᵖ`
is injective. -/
theorem isInjective_opposite_iff : IsInjective R ↔ IsInjective Rᵐᵒᵖ := by
  refine ⟨fun h u v huv ↦ ?_, fun h x y hxy ↦ ?_⟩
  · induction u using MulOpposite.rec' with | h x =>
    induction v using MulOpposite.rec' with | h y =>
    have hinv : (EnvelGroup.oppositeEquiv R).symm (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op x)) =
        (EnvelGroup.oppositeEquiv R).symm (toEnvelGroup Rᵐᵒᵖ (MulOpposite.op y)) :=
      congrArg (EnvelGroup.oppositeEquiv R).symm huv
    simp only [EnvelGroup.oppositeEquiv_symm_toEnvelGroup, MulOpposite.unop_op, inv_inj] at hinv
    exact congrArg MulOpposite.op (h hinv)
  · have hinv : EnvelGroup.oppositeEquiv R (toEnvelGroup R x) =
        EnvelGroup.oppositeEquiv R (toEnvelGroup R y) :=
      congrArg (EnvelGroup.oppositeEquiv R) hxy
    simp only [EnvelGroup.oppositeEquiv_toEnvelGroup, inv_inj] at hinv
    exact MulOpposite.op_injective (h hinv)

end Injectivity

end Rack

/-! ### Injectivity of Additive and Module Alexander Quandles and Opposite Isomorphism -/

namespace Quandle

namespace AddAlexander

section SemidirectInjectivity

variable {M : Type*} [AddCommGroup M]

private def addAutEquivMulAut (φ : AddAut M) : MulAut (Multiplicative M) where
  toFun m := Multiplicative.ofAdd (φ m.toAdd)
  invFun m := Multiplicative.ofAdd (φ.symm m.toAdd)
  left_inv m := by simp
  right_inv m := by simp
  map_mul' m₁ m₂ := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul, map_add]

private def addAutZPowHom (φ : AddAut M) : Multiplicative ℤ →* MulAut (Multiplicative M) where
  toFun k := addAutEquivMulAut φ ^ k.toAdd
  map_one' := by
    ext m
    change ((addAutEquivMulAut φ ^ (0 : ℤ)) m).toAdd = m.toAdd
    rw [zpow_zero]
    rfl
  map_mul' k₁ k₂ := by
    ext m
    change ((addAutEquivMulAut φ ^ (k₁.toAdd + k₂.toAdd)) m).toAdd =
      (((addAutEquivMulAut φ ^ k₁.toAdd) * (addAutEquivMulAut φ ^ k₂.toAdd)) m).toAdd
    rw [zpow_add]

private lemma addAutZPowHom_one (φ : AddAut M) (m : Multiplicative M) :
    addAutZPowHom φ (Multiplicative.ofAdd 1) m = Multiplicative.ofAdd (φ m.toAdd) := by
  change (addAutEquivMulAut φ ^ (1 : ℤ)) m = Multiplicative.ofAdd (φ m.toAdd)
  rw [zpow_one]
  rfl

/-- Every additive Alexander quandle `Quandle.AddAlexander M φ` embeds injectively into its
universal enveloping group `Rack.EnvelGroup (AddAlexander M φ)`. -/
theorem toEnvelGroup_injective (φ : AddAut M) :
    Function.Injective (Rack.toEnvelGroup (AddAlexander M φ)) := by
  let ψ : AddAlexander M φ →◃
      Quandle.Conj (Multiplicative M ⋊[addAutZPowHom φ] Multiplicative ℤ) :=
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd x.val, Multiplicative.ofAdd 1⟩
      map_act' := fun {x y} ↦ by
        ext
        · dsimp [Quandle.Conj]
          rw [map_mul, MulAut.mul_apply, map_inv, addAutZPowHom_one, addAutZPowHom_one,
            map_inv, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
            toAdd_ofAdd, toAdd_ofAdd, toAdd_inv, toAdd_ofAdd, map_neg]
          abel
        · simp only [Quandle.conj_act_eq_conj, SemidirectProduct.mul_right,
            SemidirectProduct.inv_right, mul_inv_cancel_right] }
  intro x y hxy
  have hψ := congrArg (fun g ↦ (Rack.toEnvelGroup.map ψ g).left) hxy
  simp only [Rack.toEnvelGroup.map_toEnvelGroup] at hψ
  exact AddAlexander.ext (Multiplicative.ofAdd.injective hψ)

/-- `Rack.IsInjective (Quandle.AddAlexander M φ)` holds for every additive group
automorphism `φ`. -/
theorem isInjective (φ : AddAut M) : Rack.IsInjective (AddAlexander M φ) :=
  toEnvelGroup_injective φ

end SemidirectInjectivity

end AddAlexander

namespace Alexander

section SemidirectAndDual

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every module Alexander quandle `Quandle.Alexander R M t` is injective: `Rack.toEnvelGroup`
is injective. -/
theorem toEnvelGroup_injective (t : Rˣ) :
    Function.Injective (Rack.toEnvelGroup (Alexander R M t)) :=
  (Rack.isInjective_congr (AddAlexander.equivAlexander R M t)).mp
    (AddAlexander.isInjective (DistribMulAction.toAddEquiv M t))

/-- `Rack.IsInjective (Quandle.Alexander R M t)` holds unconditionally over any unital ring `R`. -/
theorem isInjective (t : Rˣ) : Rack.IsInjective (Alexander R M t) :=
  toEnvelGroup_injective t

variable (R M) in
/-- Canonical quandle isomorphism `(Alexander R M t)ᵐᵒᵖ ≃◃ Alexander R M t⁻¹` identifying the
dual (opposite) quandle of an Alexander quandle with the Alexander quandle at `t⁻¹`. -/
@[expose]
def oppositeEquiv (t : Rˣ) : (Alexander R M t)ᵐᵒᵖ ≃◃ Alexander R M t⁻¹ where
  toFun x := ofVal (t := t⁻¹) (MulOpposite.unop x).val
  invFun y := MulOpposite.op (ofVal (t := t) y.val)
  left_inv x := by
    induction x using MulOpposite.rec' with | h x =>
    cases x
    rfl
  right_inv y := by
    cases y
    rfl
  map_act' {x y} := by
    induction x using MulOpposite.rec' with | h x =>
    induction y using MulOpposite.rec' with | h y =>
    ext
    simp only [Rack.op_act_op_eq, MulOpposite.unop_op, invAct_eq, act_eq, val_ofVal]

/-- Evaluation of `Quandle.Alexander.oppositeEquiv R M t`. -/
@[simp, grind =]
theorem oppositeEquiv_apply (t : Rˣ) (x : (Alexander R M t)ᵐᵒᵖ) :
    oppositeEquiv R M t x = ofVal (t := t⁻¹) (MulOpposite.unop x).val := rfl

/-- Evaluation of `(Quandle.Alexander.oppositeEquiv R M t).symm`. -/
@[simp, grind =]
theorem oppositeEquiv_symm_apply (t : Rˣ) (y : Alexander R M t⁻¹) :
    (oppositeEquiv R M t).symm y = MulOpposite.op (ofVal (t := t) y.val) := rfl

end SemidirectAndDual

section ZModPrimeClassification

/-- For a prime `p`, two Alexander quandles `Alexander (ZMod p) (ZMod p) t` and
`Alexander (ZMod p) (ZMod p) s` are isomorphic if and only if `t = s`. -/
theorem zmod_prime_equiv_iff {p : ℕ} [hp : Fact p.Prime] (t s : (ZMod p)ˣ) :
    Nonempty (Alexander (ZMod p) (ZMod p) t ≃◃ Alexander (ZMod p) (ZMod p) s) ↔ t = s := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨ShelfEquiv.refl _⟩⟩
  by_cases ht : t = 1
  · subst ht
    have htriv : Shelf.IsTrivial (Alexander (ZMod p) (ZMod p) 1) := fun x y ↦ by
      ext
      simp
    have htriv_s : Shelf.IsTrivial (Alexander (ZMod p) (ZMod p) s) :=
      (Shelf.isTrivial_congr e).mp htriv
    have h01 := congrArg Alexander.val (htriv_s (.ofVal 0) (.ofVal 1))
    simp only [act_eq, val_ofVal, smul_eq_mul, mul_one, mul_zero, add_zero] at h01
    exact (Units.ext h01).symm
  · -- Step 1: Center `e` at `0` to obtain an injective map `g : ZMod p → ZMod p` with `g 0 = 0`.
    let g : ZMod p → ZMod p := fun x ↦ (e (.ofVal x)).val - (e (.ofVal 0)).val
    have hg0 : g 0 = 0 := sub_self _
    have hg_inj : Function.Injective g := fun x₁ x₂ hx ↦ by
      have heq : e (.ofVal x₁) = e (.ofVal x₂) := Alexander.ext (sub_left_inj.mp hx)
      exact congrArg Alexander.val (e.injective heq)
    have hact (x y : ZMod p) :
        e (.ofVal ((t : ZMod p) * y + (1 - (t : ZMod p)) * x)) =
          .ofVal ((s : ZMod p) * (e (.ofVal y)).val + (1 - (s : ZMod p)) * (e (.ofVal x)).val) := by
      simpa [act_eq, smul_eq_mul] using e.map_act (.ofVal x) (.ofVal y)
    -- Step 2: Specialize `e (x ◃ y) = e x ◃ e y` at `y = 0` and `x = 0` to scale `g`.
    have hleft (x : ZMod p) : g ((1 - (t : ZMod p)) * x) = (1 - (s : ZMod p)) * g x := by
      have h := congrArg Alexander.val (hact x 0)
      dsimp only [val_ofVal] at h
      simp only [mul_zero, zero_add] at h
      dsimp only [g]
      rw [h]
      ring
    have hright (y : ZMod p) : g ((t : ZMod p) * y) = (s : ZMod p) * g y := by
      have h := congrArg Alexander.val (hact 0 y)
      dsimp only [val_ofVal] at h
      simp only [mul_zero, add_zero] at h
      dsimp only [g]
      rw [h]
      ring
    have ht1 : (1 - (t : ZMod p)) ≠ 0 := by
      intro h0
      exact ht (Units.ext (sub_eq_zero.mp h0).symm)
    -- Step 3: Invert `t` and `1 - t` in the prime field `ZMod p` to show `g` is additive.
    have hadd_act (u v : ZMod p) :
        e (.ofVal (u + v)) = .ofVal ((s : ZMod p) * (e (.ofVal ((↑t⁻¹ : ZMod p) * v))).val +
          (1 - (s : ZMod p)) * (e (.ofVal ((1 - (t : ZMod p))⁻¹ * u))).val) := by
      have hu : (1 - (t : ZMod p)) * ((1 - (t : ZMod p))⁻¹ * u) = u := by
        rw [← mul_assoc, mul_inv_cancel₀ ht1, one_mul]
      have hv : (t : ZMod p) * ((↑t⁻¹ : ZMod p) * v) = v := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      have h := hact ((1 - (t : ZMod p))⁻¹ * u) ((↑t⁻¹ : ZMod p) * v)
      rw [hv, hu, add_comm v u] at h
      exact h
    have hg_add (u v : ZMod p) : g (u + v) = g u + g v := by
      have hu : (1 - (s : ZMod p)) * g ((1 - (t : ZMod p))⁻¹ * u) = g u := by
        rw [← hleft ((1 - (t : ZMod p))⁻¹ * u), ← mul_assoc, mul_inv_cancel₀ ht1, one_mul]
      have hv : (s : ZMod p) * g ((↑t⁻¹ : ZMod p) * v) = g v := by
        rw [← hright ((↑t⁻¹ : ZMod p) * v), ← mul_assoc, Units.mul_inv, one_mul]
      have h := congrArg Alexander.val (hadd_act u v)
      dsimp only [val_ofVal] at h
      calc
        g (u + v) = (e (.ofVal (u + v))).val - (e (.ofVal 0)).val := rfl
        _ = (s : ZMod p) * (e (.ofVal ((↑t⁻¹ : ZMod p) * v))).val +
              (1 - (s : ZMod p)) * (e (.ofVal ((1 - (t : ZMod p))⁻¹ * u))).val -
              (e (.ofVal 0)).val := by rw [h]
        _ = (1 - (s : ZMod p)) * g ((1 - (t : ZMod p))⁻¹ * u) +
              (s : ZMod p) * g ((↑t⁻¹ : ZMod p) * v) := by
            dsimp only [g]
            ring
        _ = g u + g v := by rw [hu, hv]
    -- Step 4: An additive endomorphism of `ZMod p` is multiplication by `g 1 ≠ 0`, forcing `t = s`.
    let gAdd : ZMod p →+ ZMod p :=
      { toFun := g
        map_zero' := hg0
        map_add' := hg_add }
    have hg_mul (x : ZMod p) : g x = g 1 * x := by
      have hm := (gAdd.toZModLinearMap p).map_smul x 1
      change g (x * 1) = x • g 1 at hm
      rw [mul_one, smul_eq_mul, mul_comm] at hm
      exact hm
    have hg1_ne : g 1 ≠ 0 := by
      intro h0
      have h10 : g 1 = g 0 := h0.trans hg0.symm
      exact one_ne_zero (hg_inj h10)
    have hts := hright 1
    rw [mul_one, hg_mul (t : ZMod p), hg_mul 1, mul_one, mul_comm (s : ZMod p) (g 1)] at hts
    exact Units.ext (mul_left_cancel₀ hg1_ne hts)

end ZModPrimeClassification

end Alexander

end Quandle

end
