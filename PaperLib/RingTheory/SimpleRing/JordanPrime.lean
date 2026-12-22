module

public import PaperLib.Algebra.Field.JordanHom
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import PaperLib.RingTheory.SimpleRing.NonUnitalHerstein
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Tactic.NoncommRing

/-!
# Fixed-Product Preservers, Annihilator Rigidity, and Jordan–Prime Structure Theorems

Fixed-product, zero-product, and strong invertibility preservers; element annihilator submodules
and fixed-product unit extraction; the Herstein–Smiley theorem for surjective Jordan homomorphisms
onto `2`-torsion-free prime rings; Brešar's multiplicative factorization theorem on algebras with a
nonzero idempotent-spanned two-sided ideal; and standard Lean axioms positive and sharpness
witnesses.

## Main declarations

* `IsFixedProductPreserving`, `IsZeroProductPreserving`, `IsStrongInvertibilityPreserving`,
  `isZeroProductPreserving_iff_isFixedProductPreserving`,
  `isStrongInvertibilityPreserving_iff_ringInverse`,
  `isStrongInvertibilityPreserving_iff_isUnit_ringInverse`,
  `IsJordanRingHom.isStrongInvertibilityPreserving`.
* `Ring.leftAnnihilatorSubmodule`, `Ring.rightAnnihilatorSubmodule`,
  `Ring.leftAnnihilatorSubmodule_eq_bot_iff`, `Ring.rightAnnihilatorSubmodule_eq_bot_iff`,
  `Ring.isUnit_of_isLeftRegular`, `Ring.isUnit_of_isRightRegular`,
  `AddMonoidHom.isLeftRegular_of_isFixedProductPreserving_of_isLeftUnit`,
  `AddMonoidHom.isRightRegular_of_isFixedProductPreserving_of_isRightUnit`,
  `AddMonoidHom.isUnit_of_isFixedProductPreserving_of_isUnit`,
  `Ring.two_torsion_free_of_isUnit_two`, `IsJordanRingHom.of_map_sq`,
  `IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_mul_add_eq_zero`,
  `IsJordanRingHom.mul_or_mul_swap_of_surjective_of_isPrimeRing`,
  `LinearMap.algEquiv_or_mulOpposite_of_bijective_isJordanRingHom`,
  `LinearMap.algEquiv_or_mulOpposite_of_bijective_map_sq`,
  `LinearMap.map_one_mul_map_mul_of_isZeroProductPreserving`,
  `LinearMap.isUnit_map_one_and_mem_center_and_algEquiv_of_isZeroProductPreserving`.
* Witnesses: `Matrix.exists_bijective_isJordanRingHom_algEquiv_rat`,
  `Matrix.transpose_isJordanRingHom_and_not_map_mul_rat`,
  `Matrix.exists_bijective_isZeroProductPreserving_algEquiv_rat`,
  `RatFunc.algebraMap_isFixedProductPreserving_X_not_isUnit`,
  `Matrix.exists_bijective_isJordanRingHom_prod_neither_mul_nor_swap_rat`,
  `Polynomial.not_exists_idempotent_twoSidedIdeal_rat`,
  `Polynomial.exists_bijective_isZeroProductPreserving_not_algEquiv_rat`.

## References

* Hayden Julius, *Fixed product preserving mappings on Banach algebras*, arXiv:2201.12912 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Fixed-product, zero-product, and strong invertibility preservers -/

/-- A map `f : R → S` preserves fixed products at `(c, d)` if `a * b = c → f a * f b = d`. -/
def IsFixedProductPreserving {R S : Type*} [Mul R] [Mul S] (f : R → S) (c : R) (d : S) : Prop :=
  ∀ a b : R, a * b = c → f a * f b = d

/-- Definitional equality for `IsFixedProductPreserving`. -/
theorem isFixedProductPreserving_def {R S : Type*} [Mul R] [Mul S] (f : R → S) (c : R) (d : S) :
    IsFixedProductPreserving f c d = (∀ a b : R, a * b = c → f a * f b = d) := rfl

@[simp, grind =]
theorem isFixedProductPreserving_iff {R S : Type*} [Mul R] [Mul S] {f : R → S} {c : R} {d : S} :
    IsFixedProductPreserving f c d ↔ ∀ a b : R, a * b = c → f a * f b = d := Iff.rfl

namespace IsFixedProductPreserving

/-- Apply `IsFixedProductPreserving` to a factorization `a * b = c`. -/
theorem apply {R S : Type*} [Mul R] [Mul S] {f : R → S} {c : R} {d : S}
    (h : IsFixedProductPreserving f c d) {a b : R} (hab : a * b = c) : f a * f b = d := h a b hab

/-- The identity map preserves fixed products at `(c, c)`. -/
protected theorem id (R : Type*) [Mul R] (c : R) :
    IsFixedProductPreserving (_root_.id : R → R) c c := fun _ _ hab ↦ hab

/-- Composition of fixed-product preserving maps preserves fixed products. -/
theorem comp {R S T : Type*} [Mul R] [Mul S] [Mul T] {f : R → S} {g : S → T} {c : R} {d : S}
    {e : T} (hg : IsFixedProductPreserving g d e) (hf : IsFixedProductPreserving f c d) :
    IsFixedProductPreserving (g ∘ f) c e := fun a b hab ↦ hg (f a) (f b) (hf a b hab)

/-- Every multiplicative homomorphism preserves fixed products at `(c, f c)`. -/
theorem of_mulHomClass {R S F : Type*} [Mul R] [Mul S] [FunLike F R S] [MulHomClass F R S]
    (f : F) (c : R) : IsFixedProductPreserving f c (f c) := fun a b hab ↦ by rw [← map_mul, hab]

/-- Every bundled ring homomorphism preserves fixed products at `(c, f c)`. -/
theorem of_ringHom {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) (c : R) :
    IsFixedProductPreserving f c (f c) := of_mulHomClass f c

/-- Passing to multiplicative opposites preserves fixed products. -/
theorem mulOpposite {R S : Type*} [Mul R] [Mul S] {f : R → S} {c : R} {d : S}
    (h : IsFixedProductPreserving f c d) :
    IsFixedProductPreserving (fun x : Rᵐᵒᵖ ↦ MulOpposite.op (f x.unop))
      (MulOpposite.op c) (MulOpposite.op d) := fun a b hab ↦ by
  simpa [← MulOpposite.op_mul] using
    congrArg MulOpposite.op (h b.unop a.unop (by simpa using congrArg MulOpposite.unop hab))

/-- Equivalence between fixed-product preservation for `f` and its opposite-ring conjugate. -/
theorem of_mulOpposite_iff {R S : Type*} [Mul R] [Mul S] {f : R → S} {c : R} {d : S} :
    IsFixedProductPreserving (fun x : Rᵐᵒᵖ ↦ MulOpposite.op (f x.unop))
      (MulOpposite.op c) (MulOpposite.op d) ↔ IsFixedProductPreserving f c d := by
  refine ⟨fun h a b hab ↦ ?_, mulOpposite⟩
  simpa [← MulOpposite.op_mul] using congrArg MulOpposite.unop
    (h (MulOpposite.op b) (MulOpposite.op a) (by rw [← MulOpposite.op_mul, hab]))

end IsFixedProductPreserving

/-- A map `f : R → S` preserves zero products if `a * b = 0 → f a * f b = 0`. -/
def IsZeroProductPreserving {R S : Type*} [Mul R] [Zero R] [Mul S] [Zero S] (f : R → S) : Prop :=
  ∀ a b : R, a * b = 0 → f a * f b = 0

/-- Definitional equality for `IsZeroProductPreserving`. -/
theorem isZeroProductPreserving_def {R S : Type*} [Mul R] [Zero R] [Mul S] [Zero S] (f : R → S) :
    IsZeroProductPreserving f = (∀ a b : R, a * b = 0 → f a * f b = 0) := rfl

@[simp, grind =]
theorem isZeroProductPreserving_iff {R S : Type*} [Mul R] [Zero R] [Mul S] [Zero S] {f : R → S} :
    IsZeroProductPreserving f ↔ ∀ a b : R, a * b = 0 → f a * f b = 0 := Iff.rfl

/-- Zero-product preservation is equivalent to fixed-product preservation at `(0, 0)`. -/
theorem isZeroProductPreserving_iff_isFixedProductPreserving {R S : Type*} [Mul R] [Zero R]
    [Mul S] [Zero S] {f : R → S} : IsZeroProductPreserving f ↔ IsFixedProductPreserving f 0 0 :=
  Iff.rfl

namespace IsZeroProductPreserving

/-- Apply `IsZeroProductPreserving` to a zero product `a * b = 0`. -/
theorem apply {R S : Type*} [Mul R] [Zero R] [Mul S] [Zero S] {f : R → S}
    (h : IsZeroProductPreserving f) {a b : R} (hab : a * b = 0) : f a * f b = 0 := h a b hab

/-- The identity map preserves zero products. -/
protected theorem id (R : Type*) [Mul R] [Zero R] :
    IsZeroProductPreserving (_root_.id : R → R) := fun _ _ hab ↦ hab

/-- Composition of zero-product preserving maps preserves zero products. -/
theorem comp {R S T : Type*} [Mul R] [Zero R] [Mul S] [Zero S] [Mul T] [Zero T]
    {f : R → S} {g : S → T} (hg : IsZeroProductPreserving g) (hf : IsZeroProductPreserving f) :
    IsZeroProductPreserving (g ∘ f) := fun a b hab ↦ hg (f a) (f b) (hf a b hab)

/-- Every multiplicative homomorphism sending `0` to `0` preserves zero products. -/
theorem of_mulHomClass {R S F : Type*} [Mul R] [Zero R] [Mul S] [Zero S] [FunLike F R S]
    [MulHomClass F R S] (f : F) (hf0 : f 0 = 0) : IsZeroProductPreserving f :=
  fun a b hab ↦ by rw [← map_mul, hab, hf0]

/-- Every non-unital ring homomorphism preserves zero products. -/
theorem of_nonUnitalRingHom {R S F : Type*} [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocSemiring S] [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F) :
    IsZeroProductPreserving f := of_mulHomClass f (map_zero f)

/-- Passing to multiplicative opposites preserves zero-product preservation. -/
theorem mulOpposite {R S : Type*} [Mul R] [Zero R] [Mul S] [Zero S] {f : R → S}
    (h : IsZeroProductPreserving f) :
    IsZeroProductPreserving (fun x : Rᵐᵒᵖ ↦ MulOpposite.op (f x.unop)) :=
  IsFixedProductPreserving.mulOpposite h

/-- Every map `f : R → S` with `f 0 = 0` out of `NoZeroDivisors R` preserves zero products. -/
theorem of_noZeroDivisors {R S : Type*} [MulZeroClass R] [NoZeroDivisors R] [MulZeroClass S]
    {f : R → S} (hf0 : f 0 = 0) : IsZeroProductPreserving f := fun _ _ hab ↦ by
  rcases mul_eq_zero.mp hab with rfl | rfl <;> simp [hf0]

end IsZeroProductPreserving

/-- A map `f : R → S` between monoids *strongly preserves invertibility* if for every unit
`u : Rˣ`, `f u` and `f ↑u⁻¹` are two-sided multiplicative inverses in `S`. -/
def IsStrongInvertibilityPreserving {R S : Type*} [Monoid R] [Monoid S] (f : R → S) : Prop :=
  ∀ u : Rˣ, f (u : R) * f (↑u⁻¹ : R) = 1 ∧ f (↑u⁻¹ : R) * f (u : R) = 1

/-- Definitional equality for `IsStrongInvertibilityPreserving`. -/
theorem isStrongInvertibilityPreserving_def {R S : Type*} [Monoid R] [Monoid S] (f : R → S) :
    IsStrongInvertibilityPreserving f =
      (∀ u : Rˣ, f (u : R) * f (↑u⁻¹ : R) = 1 ∧ f (↑u⁻¹ : R) * f (u : R) = 1) := rfl

@[simp, grind =]
theorem isStrongInvertibilityPreserving_iff {R S : Type*} [Monoid R] [Monoid S] {f : R → S} :
    IsStrongInvertibilityPreserving f ↔
      ∀ u : Rˣ, f (u : R) * f (↑u⁻¹ : R) = 1 ∧ f (↑u⁻¹ : R) * f (u : R) = 1 := Iff.rfl

namespace IsStrongInvertibilityPreserving

/-- The identity map on a monoid strongly preserves invertibility. -/
protected theorem id (R : Type*) [Monoid R] :
    IsStrongInvertibilityPreserving (_root_.id : R → R) := fun u ↦ ⟨u.mul_inv, u.inv_mul⟩

section Monoid
variable {R S T : Type*} [Monoid R] [Monoid S] [Monoid T]

/-- Right-inverse product identity for a strong invertibility preserver on `u : Rˣ`. -/
theorem mul_map_units_inv {f : R → S} (hf : IsStrongInvertibilityPreserving f) (u : Rˣ) :
    f (u : R) * f (↑u⁻¹ : R) = 1 := (hf u).1

/-- Left-inverse product identity for a strong invertibility preserver on `u : Rˣ`. -/
theorem map_units_inv_mul {f : R → S} (hf : IsStrongInvertibilityPreserving f) (u : Rˣ) :
    f (↑u⁻¹ : R) * f (u : R) = 1 := (hf u).2

/-- A strong invertibility preserver maps every unit of `R` to a unit of `S`. -/
theorem isUnit_map {f : R → S} (hf : IsStrongInvertibilityPreserving f) {a : R} (ha : IsUnit a) :
    IsUnit (f a) := by
  obtain ⟨u, rfl⟩ := ha; exact ⟨⟨f u, f ↑u⁻¹, hf.mul_map_units_inv u, hf.map_units_inv_mul u⟩, rfl⟩

/-- Composition of strong invertibility preservers strongly preserves invertibility. -/
theorem comp {f : R → S} {g : S → T} (hg : IsStrongInvertibilityPreserving g)
    (hf : IsStrongInvertibilityPreserving f) : IsStrongInvertibilityPreserving (g ∘ f) := fun u ↦ by
  let v : Sˣ := ⟨f u, f ↑u⁻¹, hf.mul_map_units_inv u, hf.map_units_inv_mul u⟩
  exact ⟨hg.mul_map_units_inv v, hg.map_units_inv_mul v⟩

/-- Every unital multiplicative homomorphism strongly preserves invertibility. -/
theorem of_mulHomClass {F : Type*} [FunLike F R S] [MonoidHomClass F R S] (f : F) :
    IsStrongInvertibilityPreserving f :=
  fun u ↦ ⟨by rw [← map_mul, u.mul_inv, map_one], by rw [← map_mul, u.inv_mul, map_one]⟩

/-- Composing a strong invertibility preserver into `Sᵐᵒᵖ` with `MulOpposite.unop` strongly
preserves invertibility. -/
theorem of_mulOpposite {g : R → Sᵐᵒᵖ} (hg : IsStrongInvertibilityPreserving g) :
    IsStrongInvertibilityPreserving (fun x ↦ MulOpposite.unop (g x)) := fun u ↦ by
  simpa [MulOpposite.unop_mul] using
    And.intro (congrArg MulOpposite.unop (hg.map_units_inv_mul u))
      (congrArg MulOpposite.unop (hg.mul_map_units_inv u))

/-- Every monoid anti-homomorphism `R →* Sᵐᵒᵖ` induces a strong invertibility preserver. -/
theorem of_mulOpposite_hom (g : R →* Sᵐᵒᵖ) :
    IsStrongInvertibilityPreserving (fun x ↦ MulOpposite.unop (g x)) :=
  of_mulOpposite (of_mulHomClass g)

end Monoid

section MonoidWithZero
variable {R S : Type*} [MonoidWithZero R] [MonoidWithZero S]

/-- On `MonoidWithZero`, strong invertibility preservation is equivalent to
`f a * f (Ring.inverse a) = 1 ∧ f (Ring.inverse a) * f a = 1` for all units `a : R`. -/
theorem _root_.isStrongInvertibilityPreserving_iff_ringInverse {f : R → S} :
    IsStrongInvertibilityPreserving f ↔
      ∀ a : R, IsUnit a → f a * f (Ring.inverse a) = 1 ∧ f (Ring.inverse a) * f a = 1 :=
  ⟨fun hf _ ⟨u, hu⟩ ↦ hu ▸ by simpa [Ring.inverse_unit] using hf u,
    fun h u ↦ by simpa [Ring.inverse_unit] using h (u : R) u.isUnit⟩

/-- On `MonoidWithZero`, strong invertibility preservation is equivalent to preserving `IsUnit`
and commuting with `Ring.inverse` on units. -/
theorem _root_.isStrongInvertibilityPreserving_iff_isUnit_ringInverse {f : R → S} :
    IsStrongInvertibilityPreserving f ↔
      ∀ a : R, IsUnit a → IsUnit (f a) ∧ f (Ring.inverse a) = Ring.inverse (f a) := by
  refine ⟨fun hf a ⟨u, hu⟩ ↦ ?_, fun h u ↦ ?_⟩
  · subst hu; let v : Sˣ := ⟨f u, f ↑u⁻¹, hf.mul_map_units_inv u, hf.map_units_inv_mul u⟩
    exact ⟨⟨v, rfl⟩, by rw [Ring.inverse_unit u, Ring.inverse_unit v]; rfl⟩
  · obtain ⟨hu, hinv⟩ := h (u : R) u.isUnit
    rw [Ring.inverse_unit] at hinv; rw [hinv]
    exact ⟨Ring.mul_inverse_cancel (f u) hu, Ring.inverse_mul_cancel (f u) hu⟩

/-- A strong invertibility preserver commutes with `Ring.inverse` on every unit `a : R`. -/
theorem map_ringInverse {f : R → S} (hf : IsStrongInvertibilityPreserving f) {a : R}
    (ha : IsUnit a) : f (Ring.inverse a) = Ring.inverse (f a) :=
  (isStrongInvertibilityPreserving_iff_isUnit_ringInverse.mp hf a ha).2

end MonoidWithZero

end IsStrongInvertibilityPreserving

/-- Every Jordan ring homomorphism between semirings strongly preserves invertibility. -/
theorem IsJordanRingHom.isStrongInvertibilityPreserving {R S : Type*} [Semiring R] [Semiring S]
    {f : R → S} (hf : IsJordanRingHom f) : IsStrongInvertibilityPreserving f :=
  fun u ↦ (hf.map_units_inv u).symm

/-! ### 2. Annihilator submodules and fixed-product annihilator preservation -/

namespace Ring

section AnnihilatorSubmodules
variable (R : Type*) {S : Type*} [NonUnitalRing S] [Semiring R] [Module R S]

/-- The left annihilator `{x : S | x * c = 0}` of `c : S` as an `R`-submodule. -/
def leftAnnihilatorSubmodule [IsScalarTower R S S] (c : S) : Submodule R S :=
  LinearMap.ker (LinearMap.mulRight R c)

/-- Definitional equality for `Ring.leftAnnihilatorSubmodule`. -/
theorem leftAnnihilatorSubmodule_def [IsScalarTower R S S] (c : S) :
    leftAnnihilatorSubmodule R c = LinearMap.ker (LinearMap.mulRight R c) := rfl

@[simp, grind =] theorem mem_leftAnnihilatorSubmodule_iff [IsScalarTower R S S] {c x : S} :
    x ∈ leftAnnihilatorSubmodule R c ↔ x * c = 0 := Iff.rfl

/-- `leftAnnihilatorSubmodule R c = ⊥` if and only if `c` is right-regular. -/
theorem leftAnnihilatorSubmodule_eq_bot_iff [IsScalarTower R S S] {c : S} :
    leftAnnihilatorSubmodule R c = ⊥ ↔ IsRightRegular c := by
  rw [leftAnnihilatorSubmodule_def, Submodule.eq_bot_iff]
  exact ⟨fun h x₁ x₂ hx ↦ sub_eq_zero.mp (h _ (by
    dsimp only at hx; rw [LinearMap.mem_ker, LinearMap.mulRight_apply, sub_mul, hx, sub_self])),
    fun h x hx ↦ h (by simpa using hx)⟩

/-- The right annihilator `{x : S | c * x = 0}` of `c : S` as an `R`-submodule. -/
def rightAnnihilatorSubmodule [SMulCommClass R S S] (c : S) : Submodule R S :=
  LinearMap.ker (LinearMap.mulLeft R c)

/-- Definitional equality for `Ring.rightAnnihilatorSubmodule`. -/
theorem rightAnnihilatorSubmodule_def [SMulCommClass R S S] (c : S) :
    rightAnnihilatorSubmodule R c = LinearMap.ker (LinearMap.mulLeft R c) := rfl

@[simp, grind =] theorem mem_rightAnnihilatorSubmodule_iff [SMulCommClass R S S] {c x : S} :
    x ∈ rightAnnihilatorSubmodule R c ↔ c * x = 0 := Iff.rfl

/-- `rightAnnihilatorSubmodule R c = ⊥` if and only if `c` is left-regular. -/
theorem rightAnnihilatorSubmodule_eq_bot_iff [SMulCommClass R S S] {c : S} :
    rightAnnihilatorSubmodule R c = ⊥ ↔ IsLeftRegular c := by
  rw [rightAnnihilatorSubmodule_def, Submodule.eq_bot_iff]
  exact ⟨fun h x₁ x₂ hx ↦ sub_eq_zero.mp (h _ (by
    dsimp only at hx; rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_sub, hx, sub_self])),
    fun h x hx ↦ h (by simpa using hx)⟩

end AnnihilatorSubmodules

section BridgeInnerInverse
variable {S : Type*} [Ring S]

/-- Carrier-set bridge between `Ring.leftAnnihilatorSubmodule` and `Ring.elemLeftAnnihilator`. -/
theorem coe_leftAnnihilatorSubmodule_eq_elemLeftAnnihilator (R : Type*) [Semiring R] [Module R S]
    [IsScalarTower R S S] (c : S) :
    (leftAnnihilatorSubmodule R c : Set S) = (elemLeftAnnihilator c : Set S) := by ext x; simp

/-- Over `S` itself, `Ring.leftAnnihilatorSubmodule S c = Ring.elemLeftAnnihilator c`. -/
theorem leftAnnihilatorSubmodule_self_eq_elemLeftAnnihilator (c : S) :
    leftAnnihilatorSubmodule S c = elemLeftAnnihilator c :=
  SetLike.coe_injective (coe_leftAnnihilatorSubmodule_eq_elemLeftAnnihilator S c)

/-- Carrier-set bridge between `Ring.rightAnnihilatorSubmodule` and
`Ring.elemRightAnnihilator`. -/
theorem coe_rightAnnihilatorSubmodule_eq_elemRightAnnihilator (R : Type*) [Semiring R] [Module R S]
    [SMulCommClass R S S] (c : S) :
    (rightAnnihilatorSubmodule R c : Set S) = (elemRightAnnihilator c : Set S) := by ext x; simp

/-- Over `Sᵐᵒᵖ`, `Ring.rightAnnihilatorSubmodule Sᵐᵒᵖ c = Ring.elemRightAnnihilator c`. -/
theorem rightAnnihilatorSubmodule_op_eq_elemRightAnnihilator (c : S) :
    rightAnnihilatorSubmodule Sᵐᵒᵖ c = elemRightAnnihilator c :=
  SetLike.coe_injective (coe_rightAnnihilatorSubmodule_eq_elemRightAnnihilator Sᵐᵒᵖ c)

end BridgeInnerInverse

/-- In a finite-dimensional unital algebra over a field, every left-regular element is a unit. -/
theorem isUnit_of_isLeftRegular (𝕜 : Type*) {A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    [FiniteDimensional 𝕜 A] {c : A} (hc : IsLeftRegular c) : IsUnit c :=
  IsUnit.isUnit_iff_mulLeft_bijective.mpr ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_ker_eq_bot (LinearMap.mulLeft 𝕜 c)).mpr (LinearMap.ker_eq_bot.mpr hc)))

/-- In a finite-dimensional unital algebra over a field, every right-regular element is a unit. -/
theorem isUnit_of_isRightRegular (𝕜 : Type*) {A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    [FiniteDimensional 𝕜 A] {c : A} (hc : IsRightRegular c) : IsUnit c :=
  IsUnit.isUnit_iff_mulRight_bijective.mpr ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_ker_eq_bot (LinearMap.mulRight 𝕜 c)).mpr (LinearMap.ker_eq_bot.mpr hc)))

end Ring

namespace AddMonoidHom

section FixedProductAnnihilator
variable {A B : Type*} [Ring A] [Ring B]

/-- An additive fixed-product preserver `φ : A →+ B` at `(c, d)` satisfies
`x * c = 0 → φ x * d = 0`. -/
theorem mul_map_eq_zero_of_mul_eq_zero_of_isFixedProductPreserving (φ : A →+ B) {c : A} {d : B}
    (hφ : IsFixedProductPreserving φ c d) {x : A} (hx : x * c = 0) : φ x * d = 0 := by
  have h1xc : (φ 1 + φ x) * φ c = d := by
    rw [← map_add]; exact hφ (1 + x) c (by rw [add_mul, one_mul, hx, add_zero])
  rw [← hφ c 1 (mul_one c), ← mul_assoc,
    (by rw [add_mul, hφ 1 c (one_mul c), add_eq_left] at h1xc; exact h1xc : φ x * φ c = 0),
    zero_mul]

/-- An additive fixed-product preserver `φ : A →+ B` at `(c, d)` satisfies
`c * x = 0 → d * φ x = 0`. -/
theorem map_mul_eq_zero_of_mul_eq_zero_of_isFixedProductPreserving (φ : A →+ B) {c : A} {d : B}
    (hφ : IsFixedProductPreserving φ c d) {x : A} (hx : c * x = 0) : d * φ x = 0 := by
  have hc1x : φ c * (φ 1 + φ x) = d := by
    rw [← map_add]; exact hφ c (1 + x) (by rw [mul_add, mul_one, hx, add_zero])
  rw [← hφ 1 c (one_mul c), mul_assoc,
    (by rw [mul_add, hφ c 1 (mul_one c), add_eq_left] at hc1x; exact hc1x : φ c * φ x = 0),
    mul_zero]

/-- If `φ : A →+ B` is injective, preserves fixed products at `(c, d)`, and `d` has a left
inverse `y * d = 1`, then `c` is left-regular. -/
theorem isLeftRegular_of_isFixedProductPreserving_of_isLeftUnit (φ : A →+ B)
    (hinj : Function.Injective φ) {c : A} {d : B} (hφ : IsFixedProductPreserving φ c d)
    (hy : ∃ y : B, y * d = 1) : IsLeftRegular c := fun x₁ x₂ hx ↦ by
  dsimp only at hx; rw [← sub_eq_zero]
  have hd : d * φ (x₁ - x₂) = 0 :=
    φ.map_mul_eq_zero_of_mul_eq_zero_of_isFixedProductPreserving hφ (by rw [mul_sub, hx, sub_self])
  obtain ⟨y, hy⟩ := hy
  exact hinj (by rw [map_zero, ← one_mul (φ (x₁ - x₂)), ← hy, mul_assoc, hd, mul_zero])

/-- If `φ : A →+ B` is injective, preserves fixed products at `(c, d)`, and `d` has a right
inverse `d * y = 1`, then `c` is right-regular. -/
theorem isRightRegular_of_isFixedProductPreserving_of_isRightUnit (φ : A →+ B)
    (hinj : Function.Injective φ) {c : A} {d : B} (hφ : IsFixedProductPreserving φ c d)
    (hy : ∃ y : B, d * y = 1) : IsRightRegular c := fun x₁ x₂ hx ↦ by
  dsimp only at hx; rw [← sub_eq_zero]
  have hd : φ (x₁ - x₂) * d = 0 :=
    φ.mul_map_eq_zero_of_mul_eq_zero_of_isFixedProductPreserving hφ (by rw [sub_mul, hx, sub_self])
  obtain ⟨y, hy⟩ := hy
  exact hinj (by rw [map_zero, ← mul_one (φ (x₁ - x₂)), ← hy, ← mul_assoc, hd, zero_mul])

end FixedProductAnnihilator

/-- In a finite-dimensional algebra over a field, an injective additive fixed-product preserver
sending `(c, d)` to a left-invertible target `d` forces `c` to be a unit. -/
theorem isUnit_of_isFixedProductPreserving_of_isLeftUnit (𝕜 : Type*) {A B : Type*} [Field 𝕜]
    [Ring A] [Algebra 𝕜 A] [FiniteDimensional 𝕜 A] [Ring B] (φ : A →+ B)
    (hinj : Function.Injective φ) {c : A} {d : B} (hφ : IsFixedProductPreserving φ c d)
    (hy : ∃ y : B, y * d = 1) : IsUnit c :=
  Ring.isUnit_of_isLeftRegular 𝕜
    (φ.isLeftRegular_of_isFixedProductPreserving_of_isLeftUnit hinj hφ hy)

/-- In a finite-dimensional algebra over a field, an injective additive fixed-product preserver
sending `(c, d)` to a right-invertible target `d` forces `c` to be a unit. -/
theorem isUnit_of_isFixedProductPreserving_of_isRightUnit (𝕜 : Type*) {A B : Type*} [Field 𝕜]
    [Ring A] [Algebra 𝕜 A] [FiniteDimensional 𝕜 A] [Ring B] (φ : A →+ B)
    (hinj : Function.Injective φ) {c : A} {d : B} (hφ : IsFixedProductPreserving φ c d)
    (hy : ∃ y : B, d * y = 1) : IsUnit c :=
  Ring.isUnit_of_isRightRegular 𝕜
    (φ.isRightRegular_of_isFixedProductPreserving_of_isRightUnit hinj hφ hy)

/-- In a finite-dimensional algebra over a field, an injective additive fixed-product preserver
sending `(c, d)` to a unit `d` forces `c` to be a unit. -/
theorem isUnit_of_isFixedProductPreserving_of_isUnit (𝕜 : Type*) {A B : Type*} [Field 𝕜]
    [Ring A] [Algebra 𝕜 A] [FiniteDimensional 𝕜 A] [Ring B] (φ : A →+ B)
    (hinj : Function.Injective φ) {c : A} {d : B} (hφ : IsFixedProductPreserving φ c d)
    (hd : IsUnit d) : IsUnit c := by
  obtain ⟨u, rfl⟩ := hd
  exact φ.isUnit_of_isFixedProductPreserving_of_isLeftUnit 𝕜 hinj hφ ⟨(u⁻¹ : Bˣ), u.inv_mul⟩

end AddMonoidHom

namespace LinearMap

variable {R A B : Type*} [Semiring R] [Ring A] [Ring B] [Module R A] [Module R B]

/-- A linear fixed-product preserver `φ : A →ₗ[R] B` at `(c, d)` maps `leftAnnihilatorSubmodule`
of `c` into that of `d`. -/
theorem map_leftAnnihilatorSubmodule_le [IsScalarTower R A A] [IsScalarTower R B B]
    (φ : A →ₗ[R] B) {c : A} {d : B} (hφ : IsFixedProductPreserving φ c d) :
    (Ring.leftAnnihilatorSubmodule R c).map φ ≤ Ring.leftAnnihilatorSubmodule R d := by
  rintro _ ⟨x, hx, rfl⟩; simp only [SetLike.mem_coe, Ring.mem_leftAnnihilatorSubmodule_iff] at hx ⊢
  exact φ.toAddMonoidHom.mul_map_eq_zero_of_mul_eq_zero_of_isFixedProductPreserving hφ hx

/-- A linear fixed-product preserver `φ : A →ₗ[R] B` at `(c, d)` maps `rightAnnihilatorSubmodule`
of `c` into that of `d`. -/
theorem map_rightAnnihilatorSubmodule_le [SMulCommClass R A A] [SMulCommClass R B B]
    (φ : A →ₗ[R] B) {c : A} {d : B} (hφ : IsFixedProductPreserving φ c d) :
    (Ring.rightAnnihilatorSubmodule R c).map φ ≤ Ring.rightAnnihilatorSubmodule R d := by
  rintro _ ⟨x, hx, rfl⟩; simp only [SetLike.mem_coe, Ring.mem_rightAnnihilatorSubmodule_iff] at hx ⊢
  exact φ.toAddMonoidHom.map_mul_eq_zero_of_mul_eq_zero_of_isFixedProductPreserving hφ hx

end LinearMap

/-! ### 3. Herstein–Smiley theorem for Jordan homomorphisms onto `2`-torsion-free prime rings -/

namespace Ring

/-- An `R`-module over a semiring `R` with `IsUnit (2 : R)` is additively `2`-torsion-free. -/
theorem two_torsion_free_of_isUnit_two {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (h2 : IsUnit (2 : R)) : ∀ x : M, (2 : ℕ) • x = 0 → x = 0 := fun x hx ↦ by
  obtain ⟨u, hu⟩ := h2
  have h2x : ((↑u⁻¹ : R) * (u : R)) • x = 0 := by
    have hx' : (2 : R) • x = 0 := by simpa [two_smul, two_nsmul] using hx
    rw [hu, mul_smul, hx', smul_zero]
  rwa [Units.inv_mul, one_smul] at h2x

end Ring

namespace IsJordanRingHom

/-- An additive map between rings satisfying `f 1 = 1` and preserving squares `f (x ^ 2) = f x ^ 2`
into a `2`-torsion-free target ring `S` is a Jordan ring homomorphism. -/
theorem of_map_sq {R S : Type*} [Ring R] [Ring S] (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    {f : R → S} (h1 : f 1 = 1) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsq : ∀ x, f (x ^ 2) = f x ^ 2) : IsJordanRingHom f := by
  let φ : R →+ S := ⟨⟨f, add_left_cancel (by rw [← hadd 0 0, add_zero, add_zero])⟩, hadd⟩
  have hanti : ∀ a b : R, f (a * b + b * a) = f a * f b + f b * f a := fun a b ↦ by
    have hL : (a + b) ^ 2 = a ^ 2 + (a * b + b * a) + b ^ 2 := by
      simp only [sq, add_mul, mul_add]; abel
    have hR : (f a + f b) ^ 2 = f a ^ 2 + (f a * f b + f b * f a) + f b ^ 2 := by
      simp only [sq, add_mul, mul_add]; abel
    have hL' : f ((a + b) ^ 2) = f a ^ 2 + f (a * b + b * a) + f b ^ 2 := by
      rw [hL, hadd, hadd, hsq a, hsq b]
    exact add_left_cancel (add_right_cancel
      (hL'.symm.trans ((hsq (a + b)).trans (by rw [hadd, hR]))))
  refine of_isCancelAdd h1 hadd fun a b ↦ ?_
  have hidA : (2 : ℕ) • (a * b * a) =
      (a * (a * b + b * a) + (a * b + b * a) * a) - (a ^ 2 * b + b * a ^ 2) := by
    rw [two_nsmul, sq]; noncomm_ring
  have hidS : (2 : ℕ) • (f a * f b * f a) =
      (f a * (f a * f b + f b * f a) + (f a * f b + f b * f a) * f a) -
        (f a ^ 2 * f b + f b * f a ^ 2) := by rw [two_nsmul, sq]; noncomm_ring
  have h2eq : (2 : ℕ) • f (a * b * a) = (2 : ℕ) • (f a * f b * f a) := calc
    (2 : ℕ) • f (a * b * a) = φ ((2 : ℕ) • (a * b * a)) := (map_nsmul φ 2 (a * b * a)).symm
    _ = f (a * (a * b + b * a) + (a * b + b * a) * a) - f (a ^ 2 * b + b * a ^ 2) := by
      change f ((2 : ℕ) • (a * b * a)) = _; rw [hidA]; exact φ.map_sub _ _
    _ = (2 : ℕ) • (f a * f b * f a) := by
      rw [hanti a (a * b + b * a), hanti a b, hanti (a ^ 2) b, hsq a, ← hidS]
  exact sub_eq_zero.mp (h2 _ (by rwa [smul_sub, sub_eq_zero]))

end IsJordanRingHom

namespace IsPrimeRing

/-- **Smiley's symmetrized McCoy lemma**: in a `2`-torsion-free associative (possibly non-unital)
prime ring `S`, `(∀ r, u * r * v + v * r * u = 0) → u = 0 ∨ v = 0`. -/
theorem eq_zero_or_eq_zero_of_forall_mul_mul_add_eq_zero {S : Type*} [NonUnitalRing S]
    [IsPrimeRing S] (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0) {u v : S}
    (h : ∀ r : S, u * r * v + v * r * u = 0) : u = 0 ∨ v = 0 := by
  have huv : ∀ r : S, u * r * v = -(v * r * u) := fun r ↦ eq_neg_of_add_eq_zero_left (h r)
  have hvu : ∀ r : S, v * r * u = -(u * r * v) := fun r ↦ eq_neg_of_add_eq_zero_right (h r)
  have hprod : ∀ x y z : S, (u * x * v) * y * (u * z * v) = 0 := fun x y z ↦ by
    have heq : (u * x * v) * y * (u * z * v) = -((u * x * v) * y * (u * z * v)) := calc
      (u * x * v) * y * (u * z * v) = (-(v * x * u)) * y * (u * z * v) := by rw [huv x]
      _ = -((v * (x * u * y) * u) * (z * v)) := by simp only [neg_mul, mul_assoc]
      _ = -((-(u * (x * u * y) * v)) * (z * v)) := by rw [hvu (x * u * y)]
      _ = (u * x) * (u * y * v) * (z * v) := by simp only [neg_mul, neg_neg, mul_assoc]
      _ = (u * x) * (-(v * y * u)) * (z * v) := by rw [huv y]
      _ = -((u * x * v) * y * (u * z * v)) := by simp only [mul_neg, neg_mul, mul_assoc]
    exact h2 _ (by rw [two_nsmul, ← add_eq_zero_iff_eq_neg.mpr heq])
  exact NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero fun x ↦
    (NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero (hprod x · x)).elim id id

end IsPrimeRing

namespace IsJordanRingHom

private lemma forall_or_forall_of_sub_closed {G : Type*} [AddCommGroup G] {P Q : G → Prop}
    (hsubP : ∀ {x y}, P x → P y → P (x - y)) (hsubQ : ∀ {x y}, Q x → Q y → Q (x - y))
    (hor : ∀ x, P x ∨ Q x) : (∀ x, P x) ∨ (∀ x, Q x) := by
  by_contra! h; obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  rcases hor (x + y) with hPxy | hQxy
  · exact hx (by simpa [add_sub_cancel_right] using hsubP hPxy ((hor y).resolve_right hy))
  · exact hy (by simpa [add_sub_cancel_left] using hsubQ hQxy ((hor x).resolve_left hx))

/-- **Herstein–Smiley Theorem**: every surjective Jordan ring homomorphism `f : R → S` onto a
`2`-torsion-free associative prime ring `S` is either multiplicative or anti-multiplicative. -/
theorem mul_or_mul_swap_of_surjective_of_isPrimeRing {R S : Type*} [Ring R] [Ring S]
    [IsPrimeRing S] (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0) {f : R → S}
    (hf : IsJordanRingHom f) (hsurj : Function.Surjective f) :
    (∀ a b : R, f (a * b) = f a * f b) ∨ (∀ a b : R, f (a * b) = f b * f a) := by
  have hpt : ∀ a b : R, f (a * b) = f a * f b ∨ f (a * b) = f b * f a := fun a b ↦ by
    have hsymm : ∀ r : S, (f (a * b) - f a * f b) * r * (f (a * b) - f b * f a) +
        (f (a * b) - f b * f a) * r * (f (a * b) - f a * f b) = 0 := fun r ↦ by
      obtain ⟨c, rfl⟩ := hsurj r
      have hring : ((a * b) * c * (a * b) + (a * b) * c * (a * b)) +
          (a * (b * c * b) * a + b * (a * c * a) * b) =
          (a * b) * c * (a * b + b * a) + (a * b + b * a) * c * (a * b) := by noncomm_ring
      have hL : f (((a * b) * c * (a * b) + (a * b) * c * (a * b)) +
          (a * (b * c * b) * a + b * (a * c * a) * b)) =
          (f (a * b) * f c * f (a * b) + f (a * b) * f c * f (a * b)) +
            (f a * f b * f c * f b * f a + f b * f a * f c * f a * f b) := by
        rw [hf.map_add, hf.map_add, hf.map_add, hf.map_mul_self (a * b) c,
          hf.map_mul_self a (b * c * b), hf.map_mul_self b c,
          hf.map_mul_self b (a * c * a), hf.map_mul_self a c]; simp only [mul_assoc]
      have hR : f ((a * b) * c * (a * b + b * a) + (a * b + b * a) * c * (a * b)) =
          f (a * b) * f c * (f a * f b + f b * f a) +
            (f a * f b + f b * f a) * f c * f (a * b) := by
        rw [hf.map_mul_add_mul (a * b) c (a * b + b * a), hf.map_anticommutator a b]
      have heq := hL.symm.trans ((congrArg f hring).trans hR)
      calc
        (f (a * b) - f a * f b) * f c * (f (a * b) - f b * f a) +
            (f (a * b) - f b * f a) * f c * (f (a * b) - f a * f b)
            = ((f (a * b) * f c * f (a * b) + f (a * b) * f c * f (a * b)) +
                (f a * f b * f c * f b * f a + f b * f a * f c * f a * f b)) -
                (f (a * b) * f c * (f a * f b + f b * f a) +
                  (f a * f b + f b * f a) * f c * f (a * b)) := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr heq
    exact (IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_mul_add_eq_zero h2 hsymm).imp
      sub_eq_zero.mp sub_eq_zero.mp
  have hrow (a : R) : (∀ b, f (a * b) = f a * f b) ∨ (∀ b, f (a * b) = f b * f a) :=
    forall_or_forall_of_sub_closed (P := fun b ↦ f (a * b) = f a * f b)
      (Q := fun b ↦ f (a * b) = f b * f a)
      (fun hx hy ↦ by rw [mul_sub, hf.map_sub, hx, hy, ← mul_sub, ← hf.map_sub])
      (fun hx hy ↦ by rw [mul_sub, hf.map_sub, hx, hy, ← sub_mul, ← hf.map_sub]) (hpt a)
  refine forall_or_forall_of_sub_closed
    (P := fun a ↦ ∀ b, f (a * b) = f a * f b) (Q := fun a ↦ ∀ b, f (a * b) = f b * f a)
    (fun hx hy b ↦ by rw [sub_mul, hf.map_sub, hx b, hy b, ← sub_mul, ← hf.map_sub])
    (fun hx hy b ↦ by rw [sub_mul, hf.map_sub, hx b, hy b, ← mul_sub, ← hf.map_sub]) hrow

end IsJordanRingHom

namespace LinearMap

section HersteinSmileyAlgEquiv
variable {𝕜 A B : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A] [Ring B] [Algebra 𝕜 B] [IsPrimeRing B]

/-- **Herstein–Smiley classification for bijective linear Jordan homomorphisms**: a bijective
`𝕜`-linear Jordan ring homomorphism `f : A →ₗ[𝕜] B` into a `2`-torsion-free prime `𝕜`-algebra
`B` is either an algebra equivalence `A ≃ₐ[𝕜] B` or an algebra anti-equivalence `A ≃ₐ[𝕜] Bᵐᵒᵖ`. -/
theorem algEquiv_or_mulOpposite_of_bijective_isJordanRingHom
    (h2 : ∀ x : B, (2 : ℕ) • x = 0 → x = 0) (f : A →ₗ[𝕜] B) (hf : IsJordanRingHom f)
    (hbij : Function.Bijective f) :
    (∃ Φ : A ≃ₐ[𝕜] B, ∀ x : A, Φ x = f x) ∨
      (∃ Φ : A ≃ₐ[𝕜] Bᵐᵒᵖ, ∀ x : A, (Φ x).unop = f x) := by
  rcases hf.mul_or_mul_swap_of_surjective_of_isPrimeRing h2 hbij.surjective with hmul | hanti
  · let g : A →ₐ[𝕜] B :=
      { toFun := f, map_one' := hf.map_one, map_mul' := hmul, map_zero' := map_zero f
        map_add' := map_add f, commutes' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hf.map_one,
            Algebra.algebraMap_eq_smul_one] }
    exact Or.inl ⟨AlgEquiv.ofBijective g hbij, fun _ ↦ rfl⟩
  · let g : A →ₐ[𝕜] Bᵐᵒᵖ :=
      { toFun := fun x ↦ MulOpposite.op (f x), map_one' := by simp [hf.map_one]
        map_mul' := fun a b ↦ by simp [hanti a b], map_zero' := by simp, map_add' := by simp
        commutes' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hf.map_one,
            Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one] }
    exact Or.inr ⟨AlgEquiv.ofBijective g (MulOpposite.op_bijective.comp hbij), fun _ ↦ rfl⟩

/-- Convenience specialization of `LinearMap.algEquiv_or_mulOpposite_of_bijective_isJordanRingHom`
assuming `f 1 = 1` and `∀ x, f (x ^ 2) = f x ^ 2`. -/
theorem algEquiv_or_mulOpposite_of_bijective_map_sq
    (h2 : ∀ x : B, (2 : ℕ) • x = 0 → x = 0) (f : A →ₗ[𝕜] B) (h1 : f 1 = 1)
    (hsq : ∀ x : A, f (x ^ 2) = f x ^ 2) (hbij : Function.Bijective f) :
    (∃ Φ : A ≃ₐ[𝕜] B, ∀ x : A, Φ x = f x) ∨
      (∃ Φ : A ≃ₐ[𝕜] Bᵐᵒᵖ, ∀ x : A, (Φ x).unop = f x) :=
  algEquiv_or_mulOpposite_of_bijective_isJordanRingHom h2 f
    (IsJordanRingHom.of_map_sq h2 h1 (map_add f) hsq) hbij

end HersteinSmileyAlgEquiv

/-! ### 4. Brešar's idempotent-ideal theorem -/

section BresarHelpers
variable {𝕜 R A : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] [Ring A] [Algebra 𝕜 A]

private lemma map_mul_one_eq_mul_of_mem_span (φ : R →ₗ[𝕜] A) (hzero : IsZeroProductPreserving φ)
    {z : R} (hz : z ∈ Submodule.span 𝕜 {e : R | IsIdempotentElem e}) (x : R) :
    φ (x * z) * φ 1 = φ x * φ z := by
  refine Submodule.span_induction (fun e he ↦ ?_) (by simp) (fun u v _ _ hu hv ↦ ?_)
    (fun c w _ hw ↦ ?_) hz
  · have h1 : φ (x - x * e) * φ e = 0 := hzero _ _ (by rw [sub_mul, mul_assoc, he.eq, sub_self])
    have h2 : φ (x * e) * φ (1 - e) = 0 :=
      hzero _ _ (by rw [mul_sub, mul_one, mul_assoc, he.eq, sub_self])
    rw [map_sub, sub_mul, sub_eq_zero] at h1; rw [map_sub, mul_sub, sub_eq_zero] at h2
    exact h2.trans h1.symm
  · rw [mul_add, map_add, add_mul, hu, hv, map_add, mul_add]
  · rw [mul_smul_comm, map_smul, smul_mul_assoc, hw, map_smul, mul_smul_comm]

private lemma map_one_mul_map_eq_mul_of_mem_span (φ : R →ₗ[𝕜] A)
    (hzero : IsZeroProductPreserving φ) {z : R}
    (hz : z ∈ Submodule.span 𝕜 {e : R | IsIdempotentElem e}) (y : R) :
    φ 1 * φ (z * y) = φ z * φ y := by
  refine Submodule.span_induction (fun e he ↦ ?_) (by simp) (fun u v _ _ hu hv ↦ ?_)
    (fun c w _ hw ↦ ?_) hz
  · have h1 : φ e * φ (y - e * y) = 0 := hzero _ _ (by rw [mul_sub, ← mul_assoc, he.eq, sub_self])
    have h2 : φ (1 - e) * φ (e * y) = 0 :=
      hzero _ _ (by rw [sub_mul, one_mul, ← mul_assoc, he.eq, sub_self])
    rw [map_sub, mul_sub, sub_eq_zero] at h1; rw [map_sub, sub_mul, sub_eq_zero] at h2
    exact h2.trans h1.symm
  · rw [add_mul, map_add, mul_add, hu, hv, map_add, add_mul]
  · rw [smul_mul_assoc, map_smul, mul_smul_comm, hw, map_smul, smul_mul_assoc]

end BresarHelpers

section BresarIdempotent
variable {𝕜 R A : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] [Ring A] [Algebra 𝕜 A]
  [IsPrimeRing A]

private lemma map_one_comm_and_mul_of_ideal (I : TwoSidedIdeal R) (hI : I ≠ ⊥)
    (hI_idem : (I : Set R) ⊆ Submodule.span 𝕜 {e : R | IsIdempotentElem e})
    (φ : R →ₗ[𝕜] A) (hbij : Function.Bijective φ) (hzero : IsZeroProductPreserving φ) :
    φ 1 ∈ Set.center A ∧ ∀ x y : R, φ 1 * φ (x * y) = φ x * φ y := by
  have hcomm_mem : ∀ w ∈ I, φ 1 * φ w = φ w * φ 1 := fun w hw ↦ by
    simpa [mul_one] using map_one_mul_map_eq_mul_of_mem_span φ hzero (hI_idem hw) 1
  have hmul_ideal : ∀ x : R, ∀ w ∈ I, φ x * φ w = φ (x * w) * φ 1 := fun x w hw ↦
    (map_mul_one_eq_mul_of_mem_span φ hzero (hI_idem hw) x).symm
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ : ∃ z₀ ∈ I, z₀ ≠ 0 := by
    by_contra! hall; exact hI (le_bot_iff.mp fun z hz ↦ (TwoSidedIdeal.mem_bot R).mpr (hall z hz))
  have hφz₀ : φ z₀ ≠ 0 := fun h0 ↦ hz₀_ne (hbij.injective (h0.trans (map_zero φ).symm))
  have hkill : ∀ u : A, (∀ w ∈ I, u * φ w = 0) → u = 0 := fun u hu ↦ by
    refine (NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero fun b ↦ ?_).resolve_right
      hφz₀
    obtain ⟨r, rfl⟩ := hbij.surjective b
    rw [mul_assoc, hmul_ideal r z₀ hz₀_mem, ← mul_assoc, hu _ (I.mul_mem_left r z₀ hz₀_mem),
      zero_mul]
  have hcenter : φ 1 ∈ Set.center A := Semigroup.mem_center_iff.mpr fun a ↦ by
    obtain ⟨x, rfl⟩ := hbij.surjective a
    refine (sub_eq_zero.mp (hkill (φ 1 * φ x - φ x * φ 1) fun w hw ↦ ?_)).symm
    have h1 : (φ x * φ 1) * φ w = (φ 1 * φ x) * φ w := calc
      (φ x * φ 1) * φ w = φ x * (φ 1 * φ w) := mul_assoc _ _ _
      _ = φ x * (φ w * φ 1) := by rw [hcomm_mem w hw]
      _ = (φ (x * w) * φ 1) * φ 1 := by rw [← mul_assoc, hmul_ideal x w hw]
      _ = (φ 1 * φ (x * w)) * φ 1 := by rw [hcomm_mem (x * w) (I.mul_mem_left x w hw)]
      _ = (φ 1 * φ x) * φ w := by rw [mul_assoc, ← hmul_ideal x w hw, mul_assoc]
    rw [sub_mul, h1, sub_self]
  refine ⟨hcenter, fun x y ↦ sub_eq_zero.mp (hkill (φ 1 * φ (x * y) - φ x * φ y) fun w hw ↦ ?_)⟩
  have hxy_w : φ (x * y) * φ w = φ x * φ (y * w) := by
    rw [hmul_ideal (x * y) w hw, _root_.mul_assoc, ← hmul_ideal x (y * w) (I.mul_mem_left y w hw)]
  have h1 : (φ 1 * φ (x * y)) * φ w = (φ x * φ y) * φ w := calc
    (φ 1 * φ (x * y)) * φ w = φ 1 * (φ x * φ (y * w)) := by rw [mul_assoc, hxy_w]
    _ = φ x * (φ 1 * φ (y * w)) := by
      rw [← mul_assoc, (Semigroup.mem_center_iff.mp hcenter (φ x)).symm, mul_assoc]
    _ = (φ x * φ y) * φ w := by
      rw [hcomm_mem (y * w) (I.mul_mem_left y w hw), ← hmul_ideal y w hw, mul_assoc]
  rw [sub_mul, h1, sub_self]

/-- Multiplicative helper for Brešar's idempotent-ideal theorem:
`φ 1 * φ (x * y) = φ x * φ y` for all `x, y : R`. -/
theorem map_one_mul_map_mul_of_isZeroProductPreserving (I : TwoSidedIdeal R) (hI : I ≠ ⊥)
    (hI_idem : (I : Set R) ⊆ Submodule.span 𝕜 {e : R | IsIdempotentElem e})
    (φ : R →ₗ[𝕜] A) (hbij : Function.Bijective φ) (hzero : IsZeroProductPreserving φ)
    (x y : R) : φ 1 * φ (x * y) = φ x * φ y :=
  (map_one_comm_and_mul_of_ideal I hI hI_idem φ hbij hzero).2 x y

/-- **Brešar's idempotent-ideal theorem**: a bijective `𝕜`-linear zero-product preserver
`φ : R →ₗ[𝕜] A` from an algebra with a nonzero idempotent-spanned two-sided ideal `I` into a prime
`𝕜`-algebra `A` satisfies `IsUnit (φ 1)`, `φ 1 ∈ Set.center A`, and `φ x = φ 1 * Φ x` for an
algebra equivalence `Φ : R ≃ₐ[𝕜] A`. -/
theorem isUnit_map_one_and_mem_center_and_algEquiv_of_isZeroProductPreserving
    (I : TwoSidedIdeal R) (hI : I ≠ ⊥)
    (hI_idem : (I : Set R) ⊆ Submodule.span 𝕜 {e : R | IsIdempotentElem e})
    (φ : R →ₗ[𝕜] A) (hbij : Function.Bijective φ) (hzero : IsZeroProductPreserving φ) :
    IsUnit (φ 1) ∧ φ 1 ∈ Set.center A ∧ ∃ Φ : R ≃ₐ[𝕜] A, ∀ x : R, φ x = φ 1 * Φ x := by
  obtain ⟨hcenter, hmul⟩ := map_one_comm_and_mul_of_ideal I hI hI_idem φ hbij hzero
  obtain ⟨u, hu1⟩ := hbij.surjective 1
  have hl : φ 1 * φ (u * u) = 1 := by rw [hmul u u, hu1, mul_one]
  let α : Aˣ := ⟨φ 1, φ (u * u), hl, (Semigroup.mem_center_iff.mp hcenter (φ (u * u))).trans hl⟩
  have hα : (α : A) = φ 1 := rfl
  have hcancel : ∀ {x y : A}, (α : A) * x = (α : A) * y → x = y := fun {x y} h ↦ by
    simpa [← mul_assoc] using congrArg ((↑α⁻¹ : A) * ·) h
  let Φ₀ : R →ₐ[𝕜] A :=
    { toFun := fun x ↦ (↑α⁻¹ : A) * φ x, map_one' := by simp [hα], map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add]
      map_mul' := fun x y ↦ by
        have hαx : (α : A) * ((↑α⁻¹ : A) * φ x) = φ x := by rw [← mul_assoc, α.mul_inv, one_mul]
        have hαy : (α : A) * ((↑α⁻¹ : A) * φ y) = φ y := by rw [← mul_assoc, α.mul_inv, one_mul]
        apply hcancel; apply hcancel
        calc
          (α : A) * ((α : A) * ((↑α⁻¹ : A) * φ (x * y))) = φ x * φ y := by
            rw [← mul_assoc (α : A) (↑α⁻¹ : A), α.mul_inv, one_mul, hα, hmul x y]
          _ = ((α : A) * ((↑α⁻¹ : A) * φ x)) * ((α : A) * ((↑α⁻¹ : A) * φ y)) := by rw [hαx, hαy]
          _ = (α : A) * ((((↑α⁻¹ : A) * φ x) * (α : A)) * ((↑α⁻¹ : A) * φ y)) := by
            simp only [mul_assoc]
          _ = (α : A) * (((α : A) * ((↑α⁻¹ : A) * φ x)) * ((↑α⁻¹ : A) * φ y)) := by
            rw [Semigroup.mem_center_iff.mp hcenter ((↑α⁻¹ : A) * φ x)]
          _ = (α : A) * ((α : A) * ((↑α⁻¹ : A) * φ x * ((↑α⁻¹ : A) * φ y))) := by
            simp only [mul_assoc]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, ← hα, mul_smul_comm, α.inv_mul,
          Algebra.algebraMap_eq_smul_one] }
  have hΦbij : Function.Bijective Φ₀ :=
    ⟨fun x y hxy ↦ hbij.injective (by simpa [Φ₀, ← mul_assoc] using congrArg ((α : A) * ·) hxy),
      fun y ↦ by obtain ⟨x, hx⟩ := hbij.surjective ((α : A) * y)
                 exact ⟨x, by simp [Φ₀, hx, ← mul_assoc]⟩⟩
  exact ⟨⟨α, rfl⟩, hcenter, AlgEquiv.ofBijective Φ₀ hΦbij, fun x ↦ by
    change φ x = (α : A) * ((↑α⁻¹ : A) * φ x); rw [← mul_assoc, α.mul_inv, one_mul]⟩

end BresarIdempotent

end LinearMap

/-! ### 5. domain-authentic witnesses and sharpness counterexamples (under standard Lean axioms) -/

section Witnesses

private noncomputable def matrixConjUnit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := 1 + Matrix.single 0 1 1; inv := 1 - Matrix.single 0 1 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def matrixConjAlgEquiv :
    Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun X := (matrixConjUnit : Matrix (Fin 2) (Fin 2) ℚ) * X * (↑matrixConjUnit⁻¹)
  invFun X := (↑matrixConjUnit⁻¹) * X * (matrixConjUnit : Matrix (Fin 2) (Fin 2) ℚ)
  left_inv X := by simp [← mul_assoc]
  right_inv X := by simp [← mul_assoc]
  map_mul' X Y := by simp [mul_assoc]
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' r X := by simp

private lemma rat_two_torsion_free (X : Matrix (Fin 2) (Fin 2) ℚ) (h : (2 : ℕ) • X = 0) :
    X = 0 :=
  Ring.two_torsion_free_of_isUnit_two (R := ℚ) (isUnit_iff_ne_zero.mpr (by norm_num)) X h

/-- Positive multiplicative witness for Herstein–Smiley on `Matrix (Fin 2) (Fin 2) ℚ`: nontrivial
unit conjugation yields a bijective Jordan ring homomorphism realizing a non-identity algebra
equivalence `M₂(ℚ) ≃ₐ[ℚ] M₂(ℚ)`. -/
theorem Matrix.exists_bijective_isJordanRingHom_algEquiv_rat :
    ∃ f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      IsJordanRingHom f ∧ Function.Bijective f ∧
      ∃ Φ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
        Φ ≠ AlgEquiv.refl ∧ ∀ X, Φ X = f X := by
  have hne : matrixConjAlgEquiv ≠ AlgEquiv.refl := fun heq ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1)
      (congrArg (fun e : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _ ↦ e (Matrix.single 1 0 1)) heq)
    have hL : matrixConjAlgEquiv (Matrix.single 1 0 1) 0 1 = -1 := by
      simp [matrixConjAlgEquiv, matrixConjUnit, Matrix.mul_apply, Fin.sum_univ_two]
    have hR : ((AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _) (Matrix.single 1 0 1)) 0 1 = 0 :=
      by simp
    linarith
  exact ⟨matrixConjAlgEquiv.toLinearMap, IsJordanRingHom.of_ringHomClass matrixConjAlgEquiv,
    matrixConjAlgEquiv.bijective, matrixConjAlgEquiv, hne, fun _ ↦ rfl⟩

/-- Anti-homomorphism witness for Herstein–Smiley on `Matrix (Fin 2) (Fin 2) ℚ`: matrix transpose
is a bijective Jordan ring homomorphism that is not multiplicative, realizing
`M₂(ℚ) ≃ₐ[ℚ] M₂(ℚ)ᵐᵒᵖ`. -/
theorem Matrix.transpose_isJordanRingHom_and_not_map_mul_rat :
    let f := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap
    IsJordanRingHom f ∧ Function.Bijective f ∧ (¬ ∀ X Y, f (X * Y) = f X * f Y) ∧
      ∃ Φ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ,
        ∀ X, (Φ X).unop = f X := by
  let e := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ; let f := e.toLinearMap
  have hfJ : IsJordanRingHom f := IsJordanRingHom.of_map_sq rat_two_torsion_free
    Matrix.transpose_one (map_add f) fun X ↦ Matrix.transpose_pow X 2
  have hnm : ¬ ∀ X Y, f (X * Y) = f X * f Y := fun hm ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0)
      (hm (Matrix.single 0 0 1) (Matrix.single 0 1 1))
    simp [f, e, Matrix.mul_apply] at h0
  refine ⟨hfJ, e.bijective, hnm, ?_⟩
  rcases LinearMap.algEquiv_or_mulOpposite_of_bijective_isJordanRingHom
      rat_two_torsion_free f hfJ e.bijective with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ⟩
  · exact False.elim (hnm fun X Y ↦ by rw [← hΦ (X * Y), map_mul, hΦ X, hΦ Y])
  · exact ⟨Φ, hΦ⟩

/-- Positive Brešar witness on `Matrix (Fin 2) (Fin 2) ℚ`: `⊤` is spanned by idempotents, so
scaling conjugation by `3` factors via Brešar's idempotent-ideal theorem. -/
theorem Matrix.exists_bijective_isZeroProductPreserving_algEquiv_rat :
    ((⊤ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)) : Set (Matrix (Fin 2) (Fin 2) ℚ)) ⊆
      Submodule.span ℚ {E : Matrix (Fin 2) (Fin 2) ℚ | IsIdempotentElem E} ∧
    ∃ φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      Function.Bijective φ ∧ IsZeroProductPreserving φ ∧ φ 1 ≠ 1 ∧
      IsUnit (φ 1) ∧ φ 1 ∈ Set.center (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∃ Φ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ, ∀ X, φ X = φ 1 * Φ X := by
  let S := Submodule.span ℚ {E : Matrix (Fin 2) (Fin 2) ℚ | IsIdempotentElem E}
  let E00 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let E11 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 1 1
  let R0 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
  let C0 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of (fun _ j ↦ if j = 0 then 1 else 0)
  have hE00 : E00 ∈ S := Submodule.subset_span (show E00 * E00 = E00 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, Matrix.mul_apply, Fin.sum_univ_two])
  have hE11 : E11 ∈ S := Submodule.subset_span (show E11 * E11 = E11 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11, Matrix.mul_apply, Fin.sum_univ_two])
  have hR0 : R0 ∈ S := Submodule.subset_span (show R0 * R0 = R0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R0, Matrix.mul_apply])
  have hC0 : C0 ∈ S := Submodule.subset_span (show C0 * C0 = C0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C0, Matrix.mul_apply])
  have hspan : ((⊤ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)) :
      Set (Matrix (Fin 2) (Fin 2) ℚ)) ⊆ S := fun M _ ↦ by
    have hM : M = M 0 0 • E00 + M 1 1 • E11 + M 0 1 • (R0 - E00) + M 1 0 • (C0 - E00) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E11, R0, C0]
    rw [SetLike.mem_coe, hM]
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hE00) (S.smul_mem _ hE11))
      (S.smul_mem _ (S.sub_mem hR0 hE00))) (S.smul_mem _ (S.sub_mem hC0 hE00))
  let φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    (3 : ℚ) • matrixConjAlgEquiv.toLinearMap
  have hbij : Function.Bijective φ :=
    ⟨fun X Y h ↦ matrixConjAlgEquiv.injective (by
      simpa [φ, smul_smul] using congrArg ((3 : ℚ)⁻¹ • ·) h),
      fun Y ↦ by obtain ⟨X, hX⟩ := matrixConjAlgEquiv.surjective ((3 : ℚ)⁻¹ • Y)
                 exact ⟨X, by simp [φ, hX, smul_smul]⟩⟩
  have hzero : IsZeroProductPreserving φ := fun X Y hXY ↦ by
    have hmul : matrixConjAlgEquiv X * matrixConjAlgEquiv Y = 0 := by rw [← map_mul, hXY, map_zero]
    simp [φ, hmul]
  have hne1 : φ 1 ≠ 1 := fun h1 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h1; simp [φ] at h00
  obtain ⟨hu, hc, Φ, hΦ⟩ :=
    LinearMap.isUnit_map_one_and_mem_center_and_algEquiv_of_isZeroProductPreserving
      ⊤ top_ne_bot hspan φ hbij hzero
  exact ⟨hspan, φ, hbij, hzero, hne1, hu, hc, Φ, hΦ⟩

/-- Infinite-dimensional sharpness witness for Part 2: `algebraMap ℚ[X] (RatFunc ℚ)` is an
injective fixed-product preserver at `c = Polynomial.X` with unit image in `RatFunc ℚ`, making
`Polynomial.X` left- and right-regular, yet `¬ IsUnit (Polynomial.X : Polynomial ℚ)`. -/
theorem RatFunc.algebraMap_isFixedProductPreserving_X_not_isUnit :
    let φ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).toAddMonoidHom
    let d := algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X
    Function.Injective φ ∧ IsFixedProductPreserving φ Polynomial.X d ∧ IsUnit d ∧
      IsLeftRegular (Polynomial.X : Polynomial ℚ) ∧ IsRightRegular (Polynomial.X : Polynomial ℚ) ∧
      ¬ IsUnit (Polynomial.X : Polynomial ℚ) := by
  let φ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).toAddMonoidHom
  let d := algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X
  have hinj : Function.Injective φ := RatFunc.algebraMap_injective ℚ
  have hfp : IsFixedProductPreserving φ Polynomial.X d :=
    IsFixedProductPreserving.of_ringHom (algebraMap (Polynomial ℚ) (RatFunc ℚ)) Polynomial.X
  let u : (RatFunc ℚ)ˣ := Units.mk0 d fun h0 ↦
    Polynomial.X_ne_zero (hinj (h0.trans (map_zero φ).symm))
  exact ⟨hinj, hfp, ⟨u, rfl⟩,
    φ.isLeftRegular_of_isFixedProductPreserving_of_isLeftUnit hinj hfp ⟨↑u⁻¹, u.inv_mul⟩,
    φ.isRightRegular_of_isFixedProductPreserving_of_isRightUnit hinj hfp ⟨↑u⁻¹, u.mul_inv⟩,
    Polynomial.not_isUnit_X⟩

/-- Sharpness of primality in Herstein–Smiley: on `M₂(ℚ) × M₂(ℚ)`, `(A, B) ↦ (A, Bᵀ)` is a
bijective `ℚ`-linear Jordan ring homomorphism that is neither multiplicative nor
anti-multiplicative. -/
theorem Matrix.exists_bijective_isJordanRingHom_prod_neither_mul_nor_swap_rat :
    ¬ IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) ∧
    ∃ f : (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ]
        (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ),
      IsJordanRingHom f ∧ Function.Bijective f ∧
      (¬ ∀ x y, f (x * y) = f x * f y) ∧ (¬ ∀ x y, f (x * y) = f y * f x) := by
  have hnp : ¬ IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) := fun _ ↦ by
    rcases NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero
        (a := ((1 : Matrix (Fin 2) (Fin 2) ℚ), 0)) (b := (0, (1 : Matrix (Fin 2) (Fin 2) ℚ)))
        (fun r ↦ by ext <;> simp) with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)
  let t := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap
  let f : (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ]
      (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) := LinearMap.prodMap LinearMap.id t
  have h2 : ∀ x : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ,
      (2 : ℕ) • x = 0 → x = 0 :=
    Ring.two_torsion_free_of_isUnit_two (R := ℚ) (isUnit_iff_ne_zero.mpr (by norm_num))
  have hf1 : f 1 = 1 := by ext <;> simp [f, t]
  have hfsq : ∀ x, f (x ^ 2) = f x ^ 2 := fun x ↦ by ext <;> simp [f, t, sq, Matrix.transpose_mul]
  have hbij : Function.Bijective f := Function.Bijective.prodMap Function.bijective_id
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).bijective
  have hnm : ¬ ∀ x y, f (x * y) = f x * f y := fun hm ↦ by
    have h0 := congrArg (fun p ↦ p.2 1 0) (hm (0, Matrix.single 0 0 1) (0, Matrix.single 0 1 1))
    simp [f, t] at h0
  have hna : ¬ ∀ x y, f (x * y) = f y * f x := fun ha ↦ by
    have h0 := congrArg (fun p ↦ p.1 0 1) (ha (Matrix.single 0 0 1, 0) (Matrix.single 0 1 1, 0))
    simp [f, t] at h0
  exact ⟨hnp, f, IsJordanRingHom.of_map_sq h2 hf1 (map_add f) hfsq, hbij, hnm, hna⟩

/-- In `ℚ[X]`, `(⊥ : TwoSidedIdeal ℚ[X])` is prime, yet no nonzero two-sided ideal of `ℚ[X]`
is contained in the `ℚ`-span of idempotents. -/
theorem Polynomial.not_exists_idempotent_twoSidedIdeal_rat :
    IsPrimeRing (Polynomial ℚ) ∧
    ¬ ∃ I : TwoSidedIdeal (Polynomial ℚ), I ≠ ⊥ ∧
      (I : Set (Polynomial ℚ)) ⊆ Submodule.span ℚ {e : Polynomial ℚ | IsIdempotentElem e} := by
  refine ⟨isPrimeRing_iff_forall_mul_mul_eq_zero.mpr ⟨inferInstance, fun a b hab ↦
    mul_eq_zero.mp (by simpa using hab 1)⟩, ?_⟩
  rintro ⟨I, hI, hsub⟩
  obtain ⟨p, hpI, hp0⟩ : ∃ p ∈ I, p ≠ 0 := by
    by_contra! hall; exact hI (le_bot_iff.mp fun q hq ↦ (TwoSidedIdeal.mem_bot _).mpr (hall q hq))
  have hspan_const : Submodule.span ℚ {e : Polynomial ℚ | IsIdempotentElem e} ≤
      Submodule.span ℚ ({1} : Set (Polynomial ℚ)) :=
    Submodule.span_le.mpr fun e (he : e * e = e) ↦
      (mul_eq_zero.mp (by rw [mul_sub, mul_one, he, sub_self] : e * (e - 1) = 0)).elim
        (fun h0 ↦ h0 ▸ Submodule.zero_mem _)
        (fun h1 ↦ (sub_eq_zero.mp h1) ▸ Submodule.subset_span rfl)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan_const (hsub (I.mul_mem_right p Polynomial.X hpI)))
  have hdeg := congrArg Polynomial.natDegree hc
  rw [Polynomial.smul_eq_C_mul, mul_one, Polynomial.natDegree_C,
    Polynomial.natDegree_mul_X hp0] at hdeg
  omega

/-- Sharpness of the idempotent-ideal hypothesis in Brešar's theorem: swapping `X` and `X ^ 2`
gives a bijective `ℚ`-linear zero-product preserver on `ℚ[X]` with `φ 1 = 1` that is not of the
form `c * Φ x` for any `c` and `Φ : ℚ[X] ≃ₐ[ℚ] ℚ[X]`. -/
theorem Polynomial.exists_bijective_isZeroProductPreserving_not_algEquiv_rat :
    ∃ φ : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ,
      Function.Bijective φ ∧ IsZeroProductPreserving φ ∧ φ 1 = 1 ∧
      ¬ ∃ (c : Polynomial ℚ) (Φ : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ), ∀ x, φ x = c * Φ x := by
  let b := Polynomial.basisMonomials ℚ
  let e : Polynomial ℚ ≃ₗ[ℚ] Polynomial ℚ := b.equiv b (Equiv.swap 1 2)
  let φ : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ := e.toLinearMap
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = Polynomial.X := by
    rw [Polynomial.coe_basisMonomials]; simpa using (Polynomial.X_pow_eq_monomial (R := ℚ) 1).symm
  have hb2 : b 2 = Polynomial.X ^ 2 := by
    rw [Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]
  have h1 : φ 1 = 1 := by rw [← hb0]; change e (b 0) = b 0; simp [e, Equiv.swap_apply_of_ne_of_ne]
  have hX : φ Polynomial.X = Polynomial.X ^ 2 := by
    rw [← hb2, ← hb1]; change e (b 1) = b 2; simp [e, Equiv.swap_apply_left]
  have hX2 : φ (Polynomial.X ^ 2) = Polynomial.X := by
    rw [← hb2, ← hb1]; change e (b 2) = b 1; simp [e, Equiv.swap_apply_right]
  refine ⟨φ, e.bijective, IsZeroProductPreserving.of_noZeroDivisors (map_zero φ), h1, ?_⟩
  rintro ⟨c, Φ, hΦ⟩
  have hc : c = 1 := by have h := hΦ 1; rw [h1, map_one, mul_one] at h; exact h.symm
  have hmul : φ (Polynomial.X * Polynomial.X) = φ Polynomial.X * φ Polynomial.X := by
    rw [hΦ (Polynomial.X * Polynomial.X), hΦ Polynomial.X, hc, one_mul, one_mul, map_mul]
  rw [← sq, hX2, hX] at hmul
  have hdeg := congrArg Polynomial.natDegree hmul; simp at hdeg

end Witnesses

end
