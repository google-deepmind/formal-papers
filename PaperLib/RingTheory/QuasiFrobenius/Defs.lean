module

public import PaperLib.RingTheory.Artinian.QuasiFrobenius
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.Basic
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.DualBasis
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.PerfectPairing
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.Segre
public import TauCeti.Algebra.Algebra.Frobenius.Matrix
public import TauCeti.Algebra.Module.ZMod.Injective
public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.RingTheory.TrivSqZeroExt

import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Self-Injective and Quasi-Frobenius Rings

A ring `R` is **left self-injective** (`Ring.IsLeftSelfInjective R`) when its regular left module
is injective (`Module.Injective R R`), **right self-injective** (`Ring.IsRightSelfInjective R`) when
its regular right module is injective (`Module.Injective Rᵐᵒᵖ R`), **two-sided self-injective**
(`Ring.IsSelfInjective R`) when both conditions hold, and **quasi-Frobenius**
(`Ring.IsQuasiFrobenius R`) when it is two-sided Artinian and two-sided self-injective.

This module develops the foundational typeclasses, closure properties, homological hierarchy, and
canonical examples of self-injective and quasi-Frobenius rings:

* **Core characterizations**: equivalence with `Module.Injective` and universe-free `Module.Baer`
  criteria on left and right ideals.
* **Symmetry, commutativity, and isomorphism invariance**: opposite-ring swaps on `Rᵐᵒᵖ`,
  collapse of one-sided and two-sided conditions over commutative rings (bridging to commutative
  `IsQuasiFrobeniusRing`), and invariance along ring equivalences `R ≃+* S`.
* **Direct products and homological hierarchy**: subsingleton rings, binary products `R × S`,
  arbitrary indexed products `∀ i, R i` via coordinatewise Baer extension (with zero universe
  smallness assumptions), finite indexed products for quasi-Frobenius rings, and the hierarchy
  semisimple $\Rightarrow$ quasi-Frobenius $\Rightarrow$ two-sided Noetherian, semiprimary,
  semiperfect, and Iwanaga--Gorenstein.
* **Classical examples and strict separation witnesses**: finite-dimensional Frobenius algebras
  (`LinearMap.IsFrobeniusFunctional`), matrix algebras `Matrix n n k`, monic polynomial quotients
  `AdjoinRoot g`, nonzero residue rings `ZMod n`, and concrete nontrivial rings strictly separating
  each implication (`ZMod 4`, `ℤ`, `ℕ → ℚ`, and `TrivSqZeroExt k (k × k)`).

## Main declarations

* `Ring.IsLeftSelfInjective`, `Ring.IsRightSelfInjective`, `Ring.IsSelfInjective`,
  `Ring.IsQuasiFrobenius`, `Ring.isLeftSelfInjective_iff`, `Ring.isLeftSelfInjective_iff_baer`,
  `Ring.isRightSelfInjective_iff`, `Ring.isRightSelfInjective_iff_baer`,
  `Ring.isSelfInjective_iff`, `Ring.isSelfInjective_iff_moduleInjective`,
  `Ring.isQuasiFrobenius_iff`, `Ring.isQuasiFrobenius_iff_moduleInjective`.
* `Ring.isLeftSelfInjective_mulOpposite_iff`, `Ring.isRightSelfInjective_mulOpposite_iff`,
  `Ring.isSelfInjective_mulOpposite_iff`, `Ring.isQuasiFrobenius_mulOpposite_iff`,
  `CommRing.isLeftSelfInjective_iff_isRightSelfInjective`,
  `CommRing.isSelfInjective_iff_isLeftSelfInjective`, `CommRing.isQuasiFrobenius_iff`,
  `CommRing.isQuasiFrobenius_iff_isQuasiFrobeniusRing`,
  `RingEquiv.isLeftSelfInjective_iff`, `RingEquiv.isRightSelfInjective_iff`,
  `RingEquiv.isSelfInjective_iff`, `RingEquiv.isQuasiFrobenius_iff`.
* `Ring.isLeftSelfInjective_prod_iff`, `Ring.isRightSelfInjective_prod_iff`,
  `Ring.isSelfInjective_prod_iff`, `Ring.isQuasiFrobenius_prod_iff`,
  `Ring.isLeftSelfInjective_pi_iff`, `Ring.isRightSelfInjective_pi_iff`,
  `Ring.isSelfInjective_pi_iff`, `Ring.isQuasiFrobenius_pi_iff`.
* `Ring.IsQuasiFrobenius.of_isSemisimpleRing`, `Ring.IsQuasiFrobenius.isNoetherianRing`,
  `Ring.IsQuasiFrobenius.isNoetherianRing_op`, `Ring.IsQuasiFrobenius.isSemiprimaryRing`,
  `Ring.IsQuasiFrobenius.isSemiprimaryRing_op`, `Ring.IsQuasiFrobenius.isSemiperfectRing`,
  `Ring.IsQuasiFrobenius.isSemiperfectRing_op`, `Ring.IsQuasiFrobenius.toIsIwanagaGorenstein`.
* `LinearMap.IsFrobeniusFunctional.isQuasiFrobenius`, `Matrix.isQuasiFrobenius`,
  `AdjoinRoot.isQuasiFrobenius`, `Ring.instIsQuasiFrobeniusZMod`,
  `Ring.isQuasiFrobenius_zmod_four_and_not_isSemisimpleRing`,
  `Ring.isNoetherianRing_int_and_not_isLeftSelfInjective`,
  `Ring.isSelfInjective_nat_arrow_rat_and_not_isQuasiFrobenius`,
  `Ring.isLocalRing_trivSqZeroExt_prod_and_not_isSelfInjective`,
  `Ring.isArtinianRing_trivSqZeroExt_rat_prod_and_not_isLeftSelfInjective`.

## References

* Yang Xu, Haibin Kan, Guangyue Han, *A Galois Connection Approach to Wei-Type Duality
  Theorems*, arXiv:2011.13599 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Ring

/-! ### Core mixin typeclasses and Baer characterizations -/

section Defs

variable (R : Type u) [Ring R]

/-- A ring `R` is **left self-injective** if its regular left module is injective
(`Module.Injective R R`). -/
class IsLeftSelfInjective : Prop where
  /-- The regular left `R`-module `R` is injective. -/
  moduleInjective_self : Module.Injective R R

attribute [instance] IsLeftSelfInjective.moduleInjective_self

/-- A ring `R` is **right self-injective** if its regular right module is injective, expressed as
left-module injectivity over the opposite ring (`Module.Injective Rᵐᵒᵖ R`). -/
class IsRightSelfInjective : Prop where
  /-- The regular right `R`-module `R` (viewed as a left `Rᵐᵒᵖ`-module) is injective. -/
  moduleInjective_op_self : Module.Injective Rᵐᵒᵖ R

attribute [instance] IsRightSelfInjective.moduleInjective_op_self

/-- A ring `R` is **two-sided self-injective** if it is both left and right self-injective. -/
class IsSelfInjective : Prop extends IsLeftSelfInjective R, IsRightSelfInjective R

/-- A ring `R` is **quasi-Frobenius** if it is left and right Artinian and left and right
self-injective. -/
class IsQuasiFrobenius : Prop extends IsSelfInjective R where
  /-- A quasi-Frobenius ring is left Artinian. -/
  isArtinianRing : IsArtinianRing R := by infer_instance
  /-- A quasi-Frobenius ring is right Artinian (`IsArtinianRing Rᵐᵒᵖ`). -/
  isArtinianRing_op : IsArtinianRing Rᵐᵒᵖ := by infer_instance

attribute [instance] IsQuasiFrobenius.isArtinianRing IsQuasiFrobenius.isArtinianRing_op

end Defs

section BasicAPI

variable {R : Type u} [Ring R]

/-- Construct `Ring.IsLeftSelfInjective R` from `Module.Injective R R`. -/
theorem IsLeftSelfInjective.of_injective (h : Module.Injective R R) : IsLeftSelfInjective R := ⟨h⟩

@[simp, grind =]
theorem isLeftSelfInjective_iff : IsLeftSelfInjective R ↔ Module.Injective R R :=
  ⟨fun h ↦ h.moduleInjective_self, IsLeftSelfInjective.of_injective⟩

/-- The regular left module of a left self-injective ring satisfies Baer's extension criterion. -/
theorem IsLeftSelfInjective.baer_self [h : IsLeftSelfInjective R] : Module.Baer R R :=
  Module.Baer.of_injective h.moduleInjective_self

/-- Construct `Ring.IsLeftSelfInjective R` from Baer's criterion `Module.Baer R R`. -/
theorem IsLeftSelfInjective.of_baer (h : Module.Baer R R) : IsLeftSelfInjective R := ⟨h.injective⟩

/-- A ring is left self-injective if and only if its regular left module satisfies Baer's
criterion. -/
theorem isLeftSelfInjective_iff_baer : IsLeftSelfInjective R ↔ Module.Baer R R :=
  ⟨fun h ↦ h.baer_self, IsLeftSelfInjective.of_baer⟩

/-- Construct `Ring.IsRightSelfInjective R` from `Module.Injective Rᵐᵒᵖ R`. -/
theorem IsRightSelfInjective.of_injective (h : Module.Injective Rᵐᵒᵖ R) :
    IsRightSelfInjective R := ⟨h⟩

@[simp, grind =]
theorem isRightSelfInjective_iff : IsRightSelfInjective R ↔ Module.Injective Rᵐᵒᵖ R :=
  ⟨fun h ↦ h.moduleInjective_op_self, IsRightSelfInjective.of_injective⟩

/-- The regular right module of a right self-injective ring satisfies Baer's extension criterion
over `Rᵐᵒᵖ`. -/
theorem IsRightSelfInjective.baer_op_self [h : IsRightSelfInjective R] : Module.Baer Rᵐᵒᵖ R :=
  Module.Baer.of_injective h.moduleInjective_op_self

/-- Construct `Ring.IsRightSelfInjective R` from Baer's criterion `Module.Baer Rᵐᵒᵖ R`. -/
theorem IsRightSelfInjective.of_baer (h : Module.Baer Rᵐᵒᵖ R) : IsRightSelfInjective R :=
  ⟨h.injective⟩

/-- A ring is right self-injective if and only if its regular right module satisfies Baer's
criterion over `Rᵐᵒᵖ`. -/
theorem isRightSelfInjective_iff_baer : IsRightSelfInjective R ↔ Module.Baer Rᵐᵒᵖ R :=
  ⟨fun h ↦ h.baer_op_self, IsRightSelfInjective.of_baer⟩

@[simp, grind =]
theorem isSelfInjective_iff :
    IsSelfInjective R ↔ IsLeftSelfInjective R ∧ IsRightSelfInjective R :=
  ⟨fun h ↦ ⟨h.toIsLeftSelfInjective, h.toIsRightSelfInjective⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsLeftSelfInjective := h₁, toIsRightSelfInjective := h₂ }⟩

/-- A ring is two-sided self-injective if and only if `R` is injective both as a left `R`-module
and as a left `Rᵐᵒᵖ`-module. -/
theorem isSelfInjective_iff_moduleInjective :
    IsSelfInjective R ↔ Module.Injective R R ∧ Module.Injective Rᵐᵒᵖ R := by
  rw [isSelfInjective_iff, isLeftSelfInjective_iff, isRightSelfInjective_iff]

@[simp, grind =]
theorem isQuasiFrobenius_iff :
    IsQuasiFrobenius R ↔
      IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ ∧
        IsLeftSelfInjective R ∧ IsRightSelfInjective R :=
  ⟨fun h ↦ ⟨h.isArtinianRing, h.isArtinianRing_op, h.toIsLeftSelfInjective,
      h.toIsRightSelfInjective⟩,
    fun ⟨hA, hAo, hL, hR⟩ ↦
      { toIsLeftSelfInjective := hL, toIsRightSelfInjective := hR,
        isArtinianRing := hA, isArtinianRing_op := hAo }⟩

/-- A ring is quasi-Frobenius if and only if it is left and right Artinian and injective as both a
left `R`-module and a left `Rᵐᵒᵖ`-module. -/
theorem isQuasiFrobenius_iff_moduleInjective :
    IsQuasiFrobenius R ↔
      IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ ∧
        Module.Injective R R ∧ Module.Injective Rᵐᵒᵖ R := by
  rw [isQuasiFrobenius_iff, isLeftSelfInjective_iff, isRightSelfInjective_iff]

end BasicAPI

/-! ### Opposite symmetry and transport along ring equivalences -/

/-- Transport `Module.Baer` on the regular left module along a ring isomorphism `R ≃+* S`, without
any universe-smallness or transparency assumptions. -/
private theorem moduleBaer_of_ringEquiv {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) (h : Module.Baer R R) : Module.Baer S S := by
  intro J g
  let I : Ideal R :=
    { carrier := {r | e r ∈ J}
      add_mem' := fun {a b} ha hb ↦ by change e (a + b) ∈ J; rw [map_add]; exact J.add_mem ha hb
      zero_mem' := by change e 0 ∈ J; rw [map_zero]; exact J.zero_mem
      smul_mem' := fun c {r} hr ↦ by
        change e (c • r) ∈ J; rw [smul_eq_mul, map_mul]; exact J.mul_mem_left (e c) hr }
  let f : I →ₗ[R] R :=
    { toFun := fun x ↦ e.symm (g ⟨e x.val, x.property⟩)
      map_add' := fun x y ↦ by
        have hxy : (⟨e (x + y).val, (x + y).property⟩ : J) =
            ⟨e x.val, x.property⟩ + ⟨e y.val, y.property⟩ :=
          Subtype.ext (e.map_add x.val y.val)
        rw [hxy, map_add, map_add]
      map_smul' := fun r x ↦ by
        have hrx : (⟨e (r • x).val, (r • x).property⟩ : J) = e r • ⟨e x.val, x.property⟩ :=
          Subtype.ext (e.map_mul r x.val)
        rw [RingHom.id_apply, hrx, map_smul, smul_eq_mul, map_mul, e.symm_apply_apply,
          smul_eq_mul] }
  obtain ⟨f', hf'⟩ := h I f
  refine ⟨
    { toFun := fun s ↦ e (f' (e.symm s))
      map_add' := fun s₁ s₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c s ↦ by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, ← smul_eq_mul, f'.map_smul,
          smul_eq_mul, map_mul, e.apply_symm_apply, smul_eq_mul] },
    fun s hs ↦ ?_⟩
  have hsI : e.symm s ∈ I := by change e (e.symm s) ∈ J; rwa [e.apply_symm_apply]
  change e (f' (e.symm s)) = g ⟨s, hs⟩
  rw [hf' (e.symm s) hsI]
  change e (e.symm (g ⟨e (e.symm s), hsI⟩)) = g ⟨s, hs⟩
  rw [e.apply_symm_apply]
  exact congrArg g (Subtype.ext (e.apply_symm_apply s))

section Opposite

variable {R : Type u} [Ring R]

/-- If `R` is right self-injective, then its opposite ring `Rᵐᵒᵖ` is left self-injective. -/
instance IsRightSelfInjective.mulOpposite [h : IsRightSelfInjective R] :
    IsLeftSelfInjective Rᵐᵒᵖ :=
  .of_baer ((h.baer_op_self).of_equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ (M := R)))

/-- If `R` is left self-injective, then its opposite ring `Rᵐᵒᵖ` is right self-injective. -/
instance IsLeftSelfInjective.mulOpposite [h : IsLeftSelfInjective R] :
    IsRightSelfInjective Rᵐᵒᵖ :=
  .of_baer <| (moduleBaer_of_ringEquiv (RingEquiv.opOp R) h.baer_self).of_equiv
    (MulOpposite.opLinearEquiv Rᵐᵒᵖᵐᵒᵖ (M := Rᵐᵒᵖ)).symm

/-- If `R` is two-sided self-injective, then `Rᵐᵒᵖ` is two-sided self-injective. -/
instance IsSelfInjective.mulOpposite [IsSelfInjective R] : IsSelfInjective Rᵐᵒᵖ where

/-- If `R` is quasi-Frobenius, then `Rᵐᵒᵖ` is quasi-Frobenius. -/
instance IsQuasiFrobenius.mulOpposite [IsQuasiFrobenius R] : IsQuasiFrobenius Rᵐᵒᵖ where
  isArtinianRing := inferInstance
  isArtinianRing_op := RingEquiv.isArtinianRing (RingEquiv.opOp R)

/-- The opposite ring `Rᵐᵒᵖ` is left self-injective if and only if `R` is right self-injective.
Tagged `@[simp high]` so `Rᵐᵒᵖ` simplifies before `isLeftSelfInjective_iff` unfolds the class. -/
@[simp high]
theorem isLeftSelfInjective_mulOpposite_iff :
    IsLeftSelfInjective Rᵐᵒᵖ ↔ IsRightSelfInjective R :=
  ⟨fun h ↦ .of_baer ((h.baer_self).of_equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ (M := R)).symm),
    fun _ ↦ inferInstance⟩

/-- The opposite ring `Rᵐᵒᵖ` is right self-injective if and only if `R` is left self-injective.
Tagged `@[simp high]` so `Rᵐᵒᵖ` simplifies before `isRightSelfInjective_iff` unfolds the class. -/
@[simp high]
theorem isRightSelfInjective_mulOpposite_iff :
    IsRightSelfInjective Rᵐᵒᵖ ↔ IsLeftSelfInjective R :=
  ⟨fun h ↦ .of_baer <| moduleBaer_of_ringEquiv (RingEquiv.opOp R).symm
      ((h.baer_op_self).of_equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖᵐᵒᵖ (M := Rᵐᵒᵖ))),
    fun _ ↦ inferInstance⟩

/-- The opposite ring `Rᵐᵒᵖ` is two-sided self-injective if and only if `R` is two-sided
self-injective. Tagged `@[simp high]` so `Rᵐᵒᵖ` simplifies before `isSelfInjective_iff` expands
the conjunction. -/
@[simp high]
theorem isSelfInjective_mulOpposite_iff : IsSelfInjective Rᵐᵒᵖ ↔ IsSelfInjective R := by
  rw [isSelfInjective_iff, isLeftSelfInjective_mulOpposite_iff,
    isRightSelfInjective_mulOpposite_iff, isSelfInjective_iff, and_comm]

/-- The opposite ring `Rᵐᵒᵖ` is quasi-Frobenius if and only if `R` is quasi-Frobenius.
Tagged `@[simp high]` so `Rᵐᵒᵖ` simplifies before `isQuasiFrobenius_iff` expands the conjunction. -/
@[simp high]
theorem isQuasiFrobenius_mulOpposite_iff : IsQuasiFrobenius Rᵐᵒᵖ ↔ IsQuasiFrobenius R :=
  ⟨fun h ↦
    { toIsSelfInjective := isSelfInjective_mulOpposite_iff.mp h.toIsSelfInjective
      isArtinianRing :=
        let _ := h.isArtinianRing_op
        RingEquiv.isArtinianRing (RingEquiv.opOp R).symm
      isArtinianRing_op := h.isArtinianRing },
    fun _ ↦ inferInstance⟩

end Opposite

end Ring

/-! ### Ring isomorphism invariance and commutative simplification -/

namespace RingEquiv

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- Transport `Ring.IsLeftSelfInjective` along a ring isomorphism `R ≃+* S`. -/
protected theorem isLeftSelfInjective (e : R ≃+* S) [h : Ring.IsLeftSelfInjective R] :
    Ring.IsLeftSelfInjective S :=
  .of_baer (Ring.moduleBaer_of_ringEquiv e h.baer_self)

/-- Left self-injectivity is invariant under ring isomorphism. -/
theorem isLeftSelfInjective_iff (e : R ≃+* S) :
    Ring.IsLeftSelfInjective R ↔ Ring.IsLeftSelfInjective S :=
  ⟨fun _ ↦ e.isLeftSelfInjective, fun _ ↦ e.symm.isLeftSelfInjective⟩

/-- Transport `Ring.IsRightSelfInjective` along a ring isomorphism `R ≃+* S`. -/
protected theorem isRightSelfInjective (e : R ≃+* S) [Ring.IsRightSelfInjective R] :
    Ring.IsRightSelfInjective S :=
  Ring.isLeftSelfInjective_mulOpposite_iff.mp (RingEquiv.op e).isLeftSelfInjective

/-- Right self-injectivity is invariant under ring isomorphism. -/
theorem isRightSelfInjective_iff (e : R ≃+* S) :
    Ring.IsRightSelfInjective R ↔ Ring.IsRightSelfInjective S :=
  ⟨fun _ ↦ e.isRightSelfInjective, fun _ ↦ e.symm.isRightSelfInjective⟩

/-- Transport `Ring.IsSelfInjective` along a ring isomorphism `R ≃+* S`. -/
protected theorem isSelfInjective (e : R ≃+* S) [Ring.IsSelfInjective R] :
    Ring.IsSelfInjective S :=
  { toIsLeftSelfInjective := e.isLeftSelfInjective
    toIsRightSelfInjective := e.isRightSelfInjective }

/-- Two-sided self-injectivity is invariant under ring isomorphism. -/
theorem isSelfInjective_iff (e : R ≃+* S) :
    Ring.IsSelfInjective R ↔ Ring.IsSelfInjective S :=
  ⟨fun _ ↦ e.isSelfInjective, fun _ ↦ e.symm.isSelfInjective⟩

/-- Transport `Ring.IsQuasiFrobenius` along a ring isomorphism `R ≃+* S`. -/
protected theorem isQuasiFrobenius (e : R ≃+* S) [Ring.IsQuasiFrobenius R] :
    Ring.IsQuasiFrobenius S where
  toIsSelfInjective := e.isSelfInjective
  isArtinianRing := e.isArtinianRing
  isArtinianRing_op := (RingEquiv.op e).isArtinianRing

/-- Being quasi-Frobenius is invariant under ring isomorphism. -/
theorem isQuasiFrobenius_iff (e : R ≃+* S) :
    Ring.IsQuasiFrobenius R ↔ Ring.IsQuasiFrobenius S :=
  ⟨fun _ ↦ e.isQuasiFrobenius, fun _ ↦ e.symm.isQuasiFrobenius⟩

end RingEquiv

namespace CommRing

variable {R : Type u} [CommRing R]

/-- Over a commutative ring, left and right self-injectivity are equivalent. -/
theorem isLeftSelfInjective_iff_isRightSelfInjective :
    Ring.IsLeftSelfInjective R ↔ Ring.IsRightSelfInjective R :=
  ((RingEquiv.toOpposite R).isLeftSelfInjective_iff).trans
    Ring.isLeftSelfInjective_mulOpposite_iff

/-- A left self-injective commutative ring is two-sided self-injective. -/
theorem isSelfInjective_of_isLeftSelfInjective [h : Ring.IsLeftSelfInjective R] :
    Ring.IsSelfInjective R :=
  { toIsLeftSelfInjective := h
    toIsRightSelfInjective := isLeftSelfInjective_iff_isRightSelfInjective.mp h }

/-- Over a commutative ring, two-sided self-injectivity is equivalent to left self-injectivity. -/
theorem isSelfInjective_iff_isLeftSelfInjective :
    Ring.IsSelfInjective R ↔ Ring.IsLeftSelfInjective R :=
  ⟨fun h ↦ h.toIsLeftSelfInjective, fun _ ↦ isSelfInjective_of_isLeftSelfInjective⟩

/-- Over a commutative ring, being quasi-Frobenius reduces to being Artinian and left
self-injective. -/
theorem isQuasiFrobenius_iff :
    Ring.IsQuasiFrobenius R ↔ IsArtinianRing R ∧ Ring.IsLeftSelfInjective R :=
  ⟨fun h ↦ ⟨h.isArtinianRing, h.toIsLeftSelfInjective⟩,
    fun ⟨hA, hI⟩ ↦
      have := hA
      have := hI
      { toIsSelfInjective := isSelfInjective_of_isLeftSelfInjective
        isArtinianRing := hA
        isArtinianRing_op := (RingEquiv.toOpposite R).isArtinianRing }⟩

/-- Construct `Ring.IsQuasiFrobenius R` for a commutative Artinian ring from
`Module.Injective R R`. -/
theorem isQuasiFrobenius_of_injective [IsArtinianRing R] (h : Module.Injective R R) :
    Ring.IsQuasiFrobenius R :=
  isQuasiFrobenius_iff.mpr ⟨inferInstance, .of_injective h⟩

/-- Over a commutative ring, the noncommutative `Ring.IsQuasiFrobenius R` typeclass coincides with
the commutative `IsQuasiFrobeniusRing R` typeclass. -/
theorem isQuasiFrobenius_iff_isQuasiFrobeniusRing :
    Ring.IsQuasiFrobenius R ↔ IsQuasiFrobeniusRing R := by
  rw [isQuasiFrobenius_iff, Ring.isLeftSelfInjective_iff, isQuasiFrobeniusRing_iff]

end CommRing

/-- Every commutative `IsQuasiFrobeniusRing` satisfies `Ring.IsQuasiFrobenius`. -/
theorem IsQuasiFrobeniusRing.isQuasiFrobenius {R : Type u} [CommRing R]
    [h : IsQuasiFrobeniusRing R] : Ring.IsQuasiFrobenius R :=
  CommRing.isQuasiFrobenius_iff_isQuasiFrobeniusRing.mpr h

/-- Every commutative `Ring.IsQuasiFrobenius` ring satisfies `IsQuasiFrobeniusRing`. -/
theorem Ring.IsQuasiFrobenius.isQuasiFrobeniusRing {R : Type u} [CommRing R]
    [h : Ring.IsQuasiFrobenius R] : IsQuasiFrobeniusRing R :=
  CommRing.isQuasiFrobenius_iff_isQuasiFrobeniusRing.mp h

/-! ### Subsingleton rings, direct products, and homological hierarchy -/

namespace Ring

/-- Every subsingleton ring is quasi-Frobenius. -/
instance instIsQuasiFrobeniusOfSubsingleton {R : Type u} [Ring R] [Subsingleton R] :
    IsQuasiFrobenius R where
  moduleInjective_self := Module.Baer.injective fun _ _ ↦ ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩
  moduleInjective_op_self := Module.Baer.injective fun _ _ ↦ ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩
  isArtinianRing := isArtinian_of_finite
  isArtinianRing_op := isArtinian_of_finite

section Pi

variable {ι : Type v} {R : ι → Type u} [∀ i, Ring (R i)]

/-- Coordinatewise Baer criterion for arbitrary indexed direct products of rings: the regular left
module of `∀ i, R i` satisfies `Module.Baer` if and only if each factor `R i` satisfies
`Module.Baer`, proved via the central orthogonal idempotents `Pi.single i 1` with zero universe
smallness assumptions. -/
private theorem moduleBaer_pi_iff :
    Module.Baer (∀ i, R i) (∀ i, R i) ↔ ∀ i, Module.Baer (R i) (R i) := by
  classical
  constructor
  · intro hB i I g
    let J : Ideal (∀ j, R j) :=
      { carrier := {f | f i ∈ I}
        add_mem' := fun ha hb ↦ I.add_mem ha hb
        zero_mem' := I.zero_mem
        smul_mem' := fun c _ hf ↦ I.smul_mem (c i) hf }
    let G : J →ₗ[∀ j, R j] ∀ j, R j :=
      { toFun := fun x ↦ Pi.single i (g ⟨x.val i, x.property⟩)
        map_add' := fun x y ↦ by
          have hxy : (⟨(x + y).val i, (x + y).property⟩ : I) =
              ⟨x.val i, x.property⟩ + ⟨y.val i, y.property⟩ := rfl
          rw [hxy, map_add, Pi.single_add]
        map_smul' := fun c x ↦ by
          have hcx : (⟨(c • x).val i, (c • x).property⟩ : I) = c i • ⟨x.val i, x.property⟩ := rfl
          rw [RingHom.id_apply, hcx, map_smul]
          ext j; obtain rfl | hij := eq_or_ne j i <;> simp [*] }
    obtain ⟨G', hG'⟩ := hB J G
    refine ⟨
      { toFun := fun r ↦ G' (Pi.single i r) i
        map_add' := fun r s ↦ by rw [Pi.single_add, map_add, Pi.add_apply]
        map_smul' := fun c r ↦ by
          have hcs : Pi.single i (c • r) = Pi.single i c • (Pi.single i r : ∀ j, R j) := by
            ext j; obtain rfl | hij := eq_or_ne j i <;> simp [*]
          rw [RingHom.id_apply, hcs, map_smul]; simp },
      fun x hx ↦ ?_⟩
    have hxJ : (Pi.single i x : ∀ j, R j) ∈ J := by
      change (Pi.single i x : ∀ j, R j) i ∈ I; simpa using hx
    change G' (Pi.single i x) i = g ⟨x, hx⟩
    rw [hG' (Pi.single i x) hxJ]; simp [G]
  · intro hB I g
    let Ic : ∀ i, Ideal (R i) := fun i ↦
      { carrier := {r | Pi.single i r ∈ I}
        add_mem' := fun {a b} ha hb ↦ by
          change Pi.single i (a + b) ∈ I; rw [Pi.single_add]; exact I.add_mem ha hb
        zero_mem' := by change Pi.single i 0 ∈ I; rw [Pi.single_zero]; exact I.zero_mem
        smul_mem' := fun c {r} hr ↦ by
          change Pi.single i (c • r) ∈ I
          have hcr : Pi.single i (c • r) = Pi.single i c • (Pi.single i r : ∀ j, R j) := by
            ext j; obtain rfl | hij := eq_or_ne j i <;> simp [*]
          rw [hcr]; exact I.smul_mem (Pi.single i c) hr }
    let gc : ∀ i, Ic i →ₗ[R i] R i := fun i ↦
      { toFun := fun x ↦ g ⟨Pi.single i x.val, x.property⟩ i
        map_add' := fun x y ↦ by
          have hxy : (⟨Pi.single i (x + y).val, (x + y).property⟩ : I) =
              ⟨Pi.single i x.val, x.property⟩ + ⟨Pi.single i y.val, y.property⟩ :=
            Subtype.ext (Pi.single_add i x.val y.val)
          rw [hxy, map_add, Pi.add_apply]
        map_smul' := fun c x ↦ by
          have hcx : (⟨Pi.single i (c • x).val, (c • x).property⟩ : I) =
              Pi.single i c • ⟨Pi.single i x.val, x.property⟩ := by
            refine Subtype.ext ?_; ext j; obtain rfl | hij := eq_or_ne j i <;> simp [*]
          rw [RingHom.id_apply, hcx, map_smul]; simp }
    choose h hh using fun i ↦ hB i (Ic i) (gc i)
    refine ⟨
      { toFun := fun f i ↦ h i (f i)
        map_add' := fun f₁ f₂ ↦ by ext i; exact (h i).map_add (f₁ i) (f₂ i)
        map_smul' := fun c f ↦ by ext i; exact (h i).map_smul (c i) (f i) },
      fun f hf ↦ ?_⟩
    ext i
    have hfi : f i ∈ Ic i := by
      change Pi.single i (f i) ∈ I
      have heq : Pi.single i (f i) = Pi.single i (1 : R i) • f := by
        ext j; obtain rfl | hij := eq_or_ne j i <;> simp [*]
      rw [heq]; exact I.smul_mem (Pi.single i 1) hf
    change h i (f i) = g ⟨f, hf⟩ i
    rw [hh i (f i) hfi]
    change g ⟨Pi.single i (f i), hfi⟩ i = g ⟨f, hf⟩ i
    have hmul : (⟨Pi.single i (f i), hfi⟩ : I) = Pi.single i (1 : R i) • ⟨f, hf⟩ := by
      refine Subtype.ext ?_; ext j; obtain rfl | hij := eq_or_ne j i <;> simp [*]
    rw [hmul, map_smul]; simp

/-- An arbitrary indexed product of rings `∀ i, R i` is left self-injective if and only if every
factor `R i` is left self-injective. -/
theorem isLeftSelfInjective_pi_iff :
    IsLeftSelfInjective (∀ i, R i) ↔ ∀ i, IsLeftSelfInjective (R i) := by
  simp_rw [isLeftSelfInjective_iff_baer]
  exact moduleBaer_pi_iff

/-- An arbitrary indexed product of left self-injective rings is left self-injective. -/
instance _root_.Pi.instIsLeftSelfInjective [∀ i, IsLeftSelfInjective (R i)] :
    IsLeftSelfInjective (∀ i, R i) :=
  isLeftSelfInjective_pi_iff.mpr inferInstance

/-- An arbitrary indexed product of rings `∀ i, R i` is right self-injective if and only if every
factor `R i` is right self-injective. -/
theorem isRightSelfInjective_pi_iff :
    IsRightSelfInjective (∀ i, R i) ↔ ∀ i, IsRightSelfInjective (R i) := by
  rw [← isLeftSelfInjective_mulOpposite_iff,
    (RingEquiv.piMulOpposite R).isLeftSelfInjective_iff, isLeftSelfInjective_pi_iff]
  simp_rw [isLeftSelfInjective_mulOpposite_iff]

/-- An arbitrary indexed product of right self-injective rings is right self-injective. -/
instance _root_.Pi.instIsRightSelfInjective [∀ i, IsRightSelfInjective (R i)] :
    IsRightSelfInjective (∀ i, R i) :=
  isRightSelfInjective_pi_iff.mpr inferInstance

/-- An arbitrary indexed product of rings `∀ i, R i` is two-sided self-injective if and only if
every factor `R i` is two-sided self-injective. -/
theorem isSelfInjective_pi_iff :
    IsSelfInjective (∀ i, R i) ↔ ∀ i, IsSelfInjective (R i) := by
  simp_rw [isSelfInjective_iff, isLeftSelfInjective_pi_iff, isRightSelfInjective_pi_iff,
    forall_and]

/-- An arbitrary indexed product of two-sided self-injective rings is two-sided self-injective. -/
instance _root_.Pi.instIsSelfInjective [∀ i, IsSelfInjective (R i)] :
    IsSelfInjective (∀ i, R i) :=
  isSelfInjective_pi_iff.mpr inferInstance

/-- A finite indexed product of rings `∀ i, R i` is quasi-Frobenius if and only if every factor
`R i` is quasi-Frobenius. -/
theorem isQuasiFrobenius_pi_iff [Finite ι] :
    IsQuasiFrobenius (∀ i, R i) ↔ ∀ i, IsQuasiFrobenius (R i) := by
  constructor
  · intro h i
    have hself := (isSelfInjective_pi_iff.mp h.toIsSelfInjective) i
    have hA : IsArtinianRing (R i) := (Pi.evalRingHom R i).surjective.isArtinianRing
    have hAop : IsArtinianRing (R i)ᵐᵒᵖ := by
      have : IsArtinianRing (∀ j, (R j)ᵐᵒᵖ) := (RingEquiv.piMulOpposite R).isArtinianRing
      exact (Pi.evalRingHom (fun j ↦ (R j)ᵐᵒᵖ) i).surjective.isArtinianRing
    exact { toIsSelfInjective := hself, isArtinianRing := hA, isArtinianRing_op := hAop }
  · intro h
    have : ∀ i, IsSelfInjective (R i) := fun i ↦ (h i).toIsSelfInjective
    have : ∀ i, IsArtinianRing (R i) := fun i ↦ (h i).isArtinianRing
    have : ∀ i, IsArtinianRing (R i)ᵐᵒᵖ := fun i ↦ (h i).isArtinianRing_op
    exact
      { toIsSelfInjective := inferInstance
        isArtinianRing := inferInstance
        isArtinianRing_op := (RingEquiv.piMulOpposite R).symm.isArtinianRing }

/-- A finite indexed product of quasi-Frobenius rings is quasi-Frobenius. -/
instance _root_.Pi.instIsQuasiFrobenius [Finite ι] [∀ i, IsQuasiFrobenius (R i)] :
    IsQuasiFrobenius (∀ i, R i) :=
  isQuasiFrobenius_pi_iff.mpr inferInstance

end Pi

section BinaryProd

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- Two-point family of rings encoding `S` at `false` and `R` at `true` in `Type (max u v)`. -/
private def prodBoolFamily (R : Type u) (S : Type v) : Bool → Type (max u v)
  | false => ULift.{u} S
  | true => ULift.{v} R

private instance instRingProdBoolFamily (b : Bool) : Ring (prodBoolFamily R S b) := by
  cases b <;> dsimp [prodBoolFamily] <;> infer_instance

/-- Canonical ring isomorphism between `R × S` and `∀ b : Bool, prodBoolFamily R S b`. -/
private def prodRingEquivPi : R × S ≃+* ∀ b : Bool, prodBoolFamily R S b where
  toFun p b := match b with | false => ⟨p.2⟩ | true => ⟨p.1⟩
  invFun f := ((f true).down, (f false).down)
  left_inv _ := rfl
  right_inv f := funext fun b ↦ by cases b <;> rfl
  map_mul' _ _ := funext fun b ↦ by cases b <;> rfl
  map_add' _ _ := funext fun b ↦ by cases b <;> rfl

/-- A binary product `R × S` is left self-injective if and only if both `R` and `S` are left
self-injective. -/
theorem isLeftSelfInjective_prod_iff :
    IsLeftSelfInjective (R × S) ↔ IsLeftSelfInjective R ∧ IsLeftSelfInjective S := by
  rw [(prodRingEquivPi (R := R) (S := S)).isLeftSelfInjective_iff, isLeftSelfInjective_pi_iff,
    Bool.forall_bool]
  dsimp [prodBoolFamily]
  rw [(ULift.ringEquiv (R := S)).isLeftSelfInjective_iff,
    (ULift.ringEquiv (R := R)).isLeftSelfInjective_iff, and_comm]

/-- A binary product of left self-injective rings is left self-injective. -/
instance instIsLeftSelfInjectiveProd [IsLeftSelfInjective R] [IsLeftSelfInjective S] :
    IsLeftSelfInjective (R × S) :=
  isLeftSelfInjective_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A binary product `R × S` is right self-injective if and only if both `R` and `S` are right
self-injective. -/
theorem isRightSelfInjective_prod_iff :
    IsRightSelfInjective (R × S) ↔ IsRightSelfInjective R ∧ IsRightSelfInjective S := by
  rw [(prodRingEquivPi (R := R) (S := S)).isRightSelfInjective_iff, isRightSelfInjective_pi_iff,
    Bool.forall_bool]
  dsimp [prodBoolFamily]
  rw [(ULift.ringEquiv (R := S)).isRightSelfInjective_iff,
    (ULift.ringEquiv (R := R)).isRightSelfInjective_iff, and_comm]

/-- A binary product of right self-injective rings is right self-injective. -/
instance instIsRightSelfInjectiveProd [IsRightSelfInjective R] [IsRightSelfInjective S] :
    IsRightSelfInjective (R × S) :=
  isRightSelfInjective_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A binary product `R × S` is two-sided self-injective if and only if both `R` and `S` are
two-sided self-injective. -/
theorem isSelfInjective_prod_iff :
    IsSelfInjective (R × S) ↔ IsSelfInjective R ∧ IsSelfInjective S := by
  rw [isSelfInjective_iff, isSelfInjective_iff, isSelfInjective_iff,
    isLeftSelfInjective_prod_iff, isRightSelfInjective_prod_iff]
  tauto

/-- A binary product of two-sided self-injective rings is two-sided self-injective. -/
instance instIsSelfInjectiveProd [IsSelfInjective R] [IsSelfInjective S] :
    IsSelfInjective (R × S) :=
  isSelfInjective_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A binary product `R × S` is quasi-Frobenius if and only if both `R` and `S` are
quasi-Frobenius. -/
theorem isQuasiFrobenius_prod_iff :
    IsQuasiFrobenius (R × S) ↔ IsQuasiFrobenius R ∧ IsQuasiFrobenius S := by
  rw [(prodRingEquivPi (R := R) (S := S)).isQuasiFrobenius_iff, isQuasiFrobenius_pi_iff,
    Bool.forall_bool]
  dsimp [prodBoolFamily]
  rw [(ULift.ringEquiv (R := S)).isQuasiFrobenius_iff,
    (ULift.ringEquiv (R := R)).isQuasiFrobenius_iff, and_comm]

/-- A binary product of quasi-Frobenius rings is quasi-Frobenius. -/
instance instIsQuasiFrobeniusProd [IsQuasiFrobenius R] [IsQuasiFrobenius S] :
    IsQuasiFrobenius (R × S) :=
  isQuasiFrobenius_prod_iff.mpr ⟨inferInstance, inferInstance⟩

end BinaryProd

/-! ### Homological and ring-theoretic hierarchy -/

section Hierarchy

variable (R : Type u) [Ring R]

/-- **Every semisimple ring is quasi-Frobenius**: a semisimple ring is two-sided Artinian and all
of its left and right modules are injective. -/
theorem IsQuasiFrobenius.of_isSemisimpleRing [IsSemisimpleRing R] : IsQuasiFrobenius R where
  moduleInjective_self := Module.injective_of_isSemisimpleRing R R
  moduleInjective_op_self := Module.injective_of_isSemisimpleRing Rᵐᵒᵖ R
  isArtinianRing := inferInstance
  isArtinianRing_op := inferInstance

/-- A quasi-Frobenius ring is left Noetherian (via the Hopkins--Levitzki theorem). -/
theorem IsQuasiFrobenius.isNoetherianRing [IsQuasiFrobenius R] : IsNoetherianRing R :=
  inferInstance

/-- A quasi-Frobenius ring is right Noetherian (`IsNoetherianRing Rᵐᵒᵖ`). -/
theorem IsQuasiFrobenius.isNoetherianRing_op [IsQuasiFrobenius R] : IsNoetherianRing Rᵐᵒᵖ :=
  inferInstance

/-- A quasi-Frobenius ring is left semiprimary (its Jacobson radical is nilpotent with semisimple
quotient). -/
theorem IsQuasiFrobenius.isSemiprimaryRing [IsQuasiFrobenius R] : IsSemiprimaryRing R :=
  inferInstance

/-- A quasi-Frobenius ring is right semiprimary (`IsSemiprimaryRing Rᵐᵒᵖ`). -/
theorem IsQuasiFrobenius.isSemiprimaryRing_op [IsQuasiFrobenius R] : IsSemiprimaryRing Rᵐᵒᵖ :=
  inferInstance

/-- A quasi-Frobenius ring is semiperfect (`TauCeti.IsSemiperfectRing R`). -/
theorem IsQuasiFrobenius.isSemiperfectRing [IsQuasiFrobenius R] : TauCeti.IsSemiperfectRing R :=
  inferInstance

/-- The opposite ring of a quasi-Frobenius ring is semiperfect
(`TauCeti.IsSemiperfectRing Rᵐᵒᵖ`). -/
theorem IsQuasiFrobenius.isSemiperfectRing_op [IsQuasiFrobenius R] :
    TauCeti.IsSemiperfectRing Rᵐᵒᵖ :=
  inferInstance

end Hierarchy

section HierarchyInstances

variable {R : Type u} [Ring R]

/-- Low-priority instance promoting any semisimple ring (and hence any division ring or field) to a
quasi-Frobenius ring. -/
instance (priority := 100) instIsQuasiFrobeniusOfIsSemisimpleRing [IsSemisimpleRing R] :
    IsQuasiFrobenius R :=
  IsQuasiFrobenius.of_isSemisimpleRing R

/-- Every division ring is quasi-Frobenius. -/
theorem IsQuasiFrobenius.of_divisionRing (D : Type u) [DivisionRing D] : IsQuasiFrobenius D :=
  inferInstance

/-- **Every quasi-Frobenius ring is Iwanaga--Gorenstein** (of self-injective dimension `0` on both
sides). -/
instance (priority := 100) IsQuasiFrobenius.toIsIwanagaGorenstein [IsQuasiFrobenius R] :
    TauCeti.IsIwanagaGorenstein R :=
  TauCeti.IsIwanagaGorenstein.of_injective R

end HierarchyInstances

end Ring

/-! ### Frobenius algebras, matrix algebras, polynomial quotients, and residue rings -/

section FrobeniusAndResidue

/-- **Every finite-dimensional Frobenius algebra over a field is quasi-Frobenius**: a Frobenius
functional induces left and right self-injectivity, while finite-dimensionality over `k` implies
left and right Artinianness. -/
theorem LinearMap.IsFrobeniusFunctional.isQuasiFrobenius
    {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) : Ring.IsQuasiFrobenius A where
  moduleInjective_self := hφ.moduleInjective_self
  moduleInjective_op_self := hφ.moduleInjective_op_self
  isArtinianRing := IsArtinianRing.of_finite k A
  isArtinianRing_op := IsArtinianRing.of_finite k Aᵐᵒᵖ

/-- **Every finite-dimensional matrix algebra `Matrix n n k` over a field `k` is quasi-Frobenius**,
via the trace symmetric Frobenius functional
`Matrix.isSymmetricFrobeniusFunctional_traceLinearMap`. -/
theorem Matrix.isQuasiFrobenius (n : Type v) (k : Type u) [Field k] [Fintype n] [DecidableEq n] :
    Ring.IsQuasiFrobenius (Matrix n n k) :=
  (Matrix.isSymmetricFrobeniusFunctional_traceLinearMap (k := k) n).isFrobeniusFunctional
    |>.isQuasiFrobenius

/-- **Every monic polynomial quotient `AdjoinRoot g = k[X]/(g)` over a field `k` is
quasi-Frobenius**, via the last-coordinate symmetric Frobenius functional
`AdjoinRoot.isSymmetricFrobeniusFunctional_lastCoeff`. -/
theorem AdjoinRoot.isQuasiFrobenius {k : Type u} [Field k] {g : Polynomial k} (hg : g.Monic) :
    Ring.IsQuasiFrobenius (AdjoinRoot g) := by
  have : FiniteDimensional k (AdjoinRoot g) := hg.finite_adjoinRoot
  exact (AdjoinRoot.isSymmetricFrobeniusFunctional_lastCoeff hg).isFrobeniusFunctional
    |>.isQuasiFrobenius

namespace Ring

/-- **Every nonzero residue ring `ZMod n` (`n ≠ 0`) is quasi-Frobenius**: `ZMod n` is finite (hence
Artinian) and satisfies Baer's self-injectivity criterion by `Module.Baer.zmod_self`. -/
instance instIsQuasiFrobeniusZMod (n : ℕ) [NeZero n] : IsQuasiFrobenius (ZMod n) :=
  have : IsArtinianRing (ZMod n) := isArtinian_of_finite
  CommRing.isQuasiFrobenius_of_injective (Module.Baer.zmod_self n).injective

/-! ### Concrete nontrivial separation witnesses -/

/-- **Separation witness 1 (`ZMod 4`)**: `ℤ/4ℤ` is a nontrivial commutative quasi-Frobenius ring
that is *not* semisimple, because the nonzero nilpotent ideal `(2)` is not generated by an
idempotent. -/
theorem isQuasiFrobenius_zmod_four_and_not_isSemisimpleRing :
    IsQuasiFrobenius (ZMod 4) ∧ ¬ IsSemisimpleRing (ZMod 4) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(2 : ZMod 4)})
  have he2 : e ∈ Ideal.span {(2 : ZMod 4)} := hspan ▸ Ideal.mem_span_singleton_self e
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp he2
  have he0 : k * 2 = 0 := by
    calc k * 2 = k * 2 * (k * 2) := he.eq.symm
      _ = k * k * (4 : ZMod 4) := by ring
      _ = 0 := by rw [(by decide : (4 : ZMod 4) = 0), mul_zero]
  rw [he0, Ideal.span_singleton_eq_bot.mpr rfl] at hspan
  have h20 : (2 : ZMod 4) = 0 :=
    (Submodule.mem_bot (ZMod 4)).mp (hspan ▸ Ideal.mem_span_singleton_self 2)
  exact absurd h20 (by decide)

/-- **Separation witness 2 (`ℤ`)**: the ring of integers `ℤ` is a nontrivial commutative Noetherian
ring that is neither left self-injective nor quasi-Frobenius, since `2ℤ → ℤ`, `2k ↦ k`, does not
extend to `ℤ`. -/
theorem isNoetherianRing_int_and_not_isLeftSelfInjective :
    IsNoetherianRing ℤ ∧ ¬ IsLeftSelfInjective ℤ ∧ ¬ IsQuasiFrobenius ℤ := by
  have hnot : ¬ IsLeftSelfInjective ℤ := by
    intro h
    let ι : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 2
    have hι : Function.Injective ι := fun a b hab ↦ by
      change 2 * a = 2 * b at hab; omega
    obtain ⟨g, hg⟩ := h.moduleInjective_self.out ι hι LinearMap.id
    have hg1 : g (2 * 1) = 1 := hg 1
    have hg1' : g ((2 : ℤ) • (1 : ℤ)) = 2 * g 1 := by rw [g.map_smul, smul_eq_mul]
    rw [smul_eq_mul, hg1] at hg1'; omega
  exact ⟨inferInstance, hnot, fun hQF ↦ hnot hQF.toIsLeftSelfInjective⟩

/-- **Separation witness 3 (`ℕ → ℚ`)**: the infinite direct product `ℕ → ℚ` is two-sided
self-injective (as an indexed product of copies of `ℚ`), yet is neither Noetherian, nor Artinian,
nor quasi-Frobenius. -/
theorem isSelfInjective_nat_arrow_rat_and_not_isQuasiFrobenius :
    IsSelfInjective (ℕ → ℚ) ∧ ¬ IsNoetherianRing (ℕ → ℚ) ∧
      ¬ IsArtinianRing (ℕ → ℚ) ∧ ¬ IsQuasiFrobenius (ℕ → ℚ) := by
  have hnotN : ¬ IsNoetherianRing (ℕ → ℚ) := by
    intro h
    let I : ℕ →o Ideal (ℕ → ℚ) :=
      { toFun := fun n ↦
          { carrier := {f | ∀ k ≥ n, f k = 0}
            add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
            zero_mem' := fun _ _ ↦ rfl
            smul_mem' := fun c f hf k hk ↦ by simp [hf k hk] }
        monotone' := fun m n hmn f hf k hk ↦ hf k (le_trans hmn hk) }
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition I
    have hmem : (Pi.single n 1 : ℕ → ℚ) ∈ I (n + 1) := fun k hk ↦
      Pi.single_eq_of_ne (by omega) 1
    rw [← hn (n + 1) (Nat.le_succ n)] at hmem
    have h0 := hmem n le_rfl
    simp at h0
  have hnotA : ¬ IsArtinianRing (ℕ → ℚ) := fun _ ↦ hnotN inferInstance
  exact ⟨inferInstance, hnotN, hnotA, fun hQF ↦ hnotA hQF.isArtinianRing⟩

/-- **Separation witness 4 (`TrivSqZeroExt k (k × k)`)**: for any field `k`, the `3`-dimensional
commutative local algebra `k ⋉ (k × k) ≅ k[X, Y]/(X², X Y, Y²)` is Noetherian and Artinian on both
sides, yet is neither left self-injective, right self-injective, two-sided self-injective, nor
quasi-Frobenius because the linear map `(0, (c, 0)) ↦ (0, (0, c))` between its two independent
minimal ideals cannot extend to an endomorphism of the regular module. -/
theorem isLocalRing_trivSqZeroExt_prod_and_not_isSelfInjective (k : Type u) [Field k] :
    IsLocalRing (TrivSqZeroExt k (k × k)) ∧
      IsNoetherianRing (TrivSqZeroExt k (k × k)) ∧
      IsNoetherianRing (TrivSqZeroExt k (k × k))ᵐᵒᵖ ∧
      IsArtinianRing (TrivSqZeroExt k (k × k)) ∧
      IsArtinianRing (TrivSqZeroExt k (k × k))ᵐᵒᵖ ∧
      ¬ IsLeftSelfInjective (TrivSqZeroExt k (k × k)) ∧
      ¬ IsRightSelfInjective (TrivSqZeroExt k (k × k)) ∧
      ¬ IsSelfInjective (TrivSqZeroExt k (k × k)) ∧
      ¬ IsQuasiFrobenius (TrivSqZeroExt k (k × k)) := by
  have : IsArtinianRing (TrivSqZeroExt k (k × k)) :=
    IsArtinianRing.of_finite k (TrivSqZeroExt k (k × k))
  have : IsArtinianRing (TrivSqZeroExt k (k × k))ᵐᵒᵖ :=
    (RingEquiv.toOpposite (TrivSqZeroExt k (k × k))).isArtinianRing
  have hnotL : ¬ IsLeftSelfInjective (TrivSqZeroExt k (k × k)) := by
    rw [isLeftSelfInjective_iff_baer]
    intro hB
    let e1 : TrivSqZeroExt k (k × k) := TrivSqZeroExt.inr (1, 0)
    let e2 : TrivSqZeroExt k (k × k) := TrivSqZeroExt.inr (0, 1)
    let I : Ideal (TrivSqZeroExt k (k × k)) := Ideal.span {e1}
    have hmem_iff : ∀ x : TrivSqZeroExt k (k × k),
        x ∈ I ↔ ∃ c : k, x = TrivSqZeroExt.inr (c, 0) := by
      intro x
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨y.fst, ?_⟩
        apply TrivSqZeroExt.ext; · simp [e1]
        ext <;> simp [e1, Prod.smul_mk]
      · rintro ⟨c, rfl⟩
        refine ⟨TrivSqZeroExt.inl c, ?_⟩
        apply TrivSqZeroExt.ext; · simp [e1]
        ext <;> simp [e1, Prod.smul_mk]
    let g : I →ₗ[TrivSqZeroExt k (k × k)] TrivSqZeroExt k (k × k) :=
      { toFun := fun x ↦ TrivSqZeroExt.inr (0, x.val.snd.1)
        map_add' := fun x y ↦ by
          apply TrivSqZeroExt.ext; · simp
          ext <;> simp
        map_smul' := fun r x ↦ by
          obtain ⟨c, hc⟩ := (hmem_iff x.val).mp x.property
          change TrivSqZeroExt.inr (0, (r * x.val).snd.1) = r * TrivSqZeroExt.inr (0, x.val.snd.1)
          rw [hc]
          apply TrivSqZeroExt.ext; · simp
          ext <;> simp [Prod.smul_mk] }
    obtain ⟨g', hg'⟩ := hB I g
    have he1 : e1 ∈ I := Ideal.mem_span_singleton_self e1
    have hge1 : g' e1 = e2 := by
      rw [hg' e1 he1]
      apply TrivSqZeroExt.ext; · simp [g, e2]
      ext <;> simp [g, e1, e2]
    have h1 : g' e1 = e1 * g' 1 := by simpa using g'.map_smul e1 1
    rw [hge1] at h1
    have h2 := congrArg (fun z : TrivSqZeroExt k (k × k) ↦ z.snd.2) h1
    simp [e1, e2, Prod.smul_mk] at h2
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hnotL,
    fun hR ↦ hnotL (CommRing.isLeftSelfInjective_iff_isRightSelfInjective.mpr hR),
    fun hS ↦ hnotL hS.toIsLeftSelfInjective, fun hQF ↦ hnotL hQF.toIsLeftSelfInjective⟩

/-- **Concrete separation witness (`TrivSqZeroExt ℚ (ℚ × ℚ)`)**: the `3`-dimensional commutative
local algebra `ℚ ⋉ (ℚ × ℚ) ≅ ℚ[X, Y]/(X², X Y, Y²)` is Artinian, yet is neither left self-injective
nor quasi-Frobenius. -/
theorem isArtinianRing_trivSqZeroExt_rat_prod_and_not_isLeftSelfInjective :
    IsArtinianRing (TrivSqZeroExt ℚ (ℚ × ℚ)) ∧
      ¬ IsLeftSelfInjective (TrivSqZeroExt ℚ (ℚ × ℚ)) ∧
      ¬ IsQuasiFrobenius (TrivSqZeroExt ℚ (ℚ × ℚ)) :=
  let ⟨_, _, _, hA, _, hL, _, _, hQ⟩ := isLocalRing_trivSqZeroExt_prod_and_not_isSelfInjective ℚ
  ⟨hA, hL, hQ⟩

end Ring

end FrobeniusAndResidue

end
