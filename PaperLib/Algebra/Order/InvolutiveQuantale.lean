module

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Order.Frame.Subframe
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Algebra.Star.Pointwise
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Order.Hom.CompleteLattice
public import TauCeti.Algebra.Order.Quantale

import Mathlib.Algebra.Order.Star.Int

/-!
# Involutive Quantales, Residuation, Conditionally Stably Gelfand Quantales, and Partial Units

This file develops canonical right adjoints of sup-lattice homomorphisms via Galois connections,
left and right residuation in quantales, the Joyal–Tierney frame theorem for idempotent unital
quantales with `1 = ⊤`, involutive quantales (`IsInvolutiveQuantale`) and their bundled
homomorphisms, conditionally stably Gelfand quantales (`Quantale.IsCondStablyGelfand`, extending the
unconditional `IsStablyGelfandQuantale` from `PaperLib.Algebra.Group.InverseSemigroup`),
quantale projections, two-sided downsegments, the inverse semigroup of partial units, and powerset
quantales over semigroups and groups.

## Main declarations

- `sSupHom.rightAdjoint`, `GaloisConnection.tosSupHom`, `map_sSup_iff_exists_galoisConnection`,
  `existsUnique_galoisConnection_right`.
- `Quantale.mulLeftsSupHom`, `Quantale.mulRightsSupHom`,
  `Quantale.galoisConnection_mul_left_rightMulResiduation`,
  `Quantale.galoisConnection_mul_right_leftMulResiduation`,
  `Quantale.frameOfIdempotentUnitalQuantale`.
- `isInvolutiveQuantale_iff_monotone_star`, `IsInvolutiveQuantale.starOrderIso`, `Set.starMul`,
  `Set.isQuantale`, `Set.isInvolutiveQuantale`, `InvolutiveQuantaleHom`,
  `UnitalInvolutiveQuantaleHom`,
  `IsInvolutiveQuantale.exists_isQuantale_and_not_isInvolutiveQuantale`.
- `Quantale.IsCondStablyGelfand`, `Quantale.instIsCondStablyGelfandOfIsStablyGelfandQuantale`,
  `Quantale.IsQuantaleProjection`, `Quantale.IsTwoSidedBelow`, `Quantale.IsPartialUnitRel`,
  `Quantale.IsPartialUnit`, `Quantale.partialUnitsSubmonoid`,
  `Quantale.instInverseSemigroupPartialUnitsSubmonoid`,
  `Quantale.existsUnique_inverse_partialUnitsSubmonoid`,
  `Set.isStablyGelfandQuantale_of_star_eq_inv`, `Set.isCondStablyGelfand_of_star_eq_inv`,
  `Set.isPartialUnit_iff_eq_empty_or_singleton`, `Group.isStablyGelfandQuantale_set`,
  `Group.isCondStablyGelfand_set`, `Group.isPartialUnit_set_iff_eq_empty_or_singleton`.

## References

* Soichiro Fujii, *Enriched categories and tropical mathematics*, arXiv:1909.07620 (2019)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace sSupHom
variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]
/-- Every `sSupHom` between complete lattices forms a Galois connection with `rightAdjoint`. -/
theorem galoisConnection_rightAdjoint (f : sSupHom L M) :
    GaloisConnection f f.rightAdjoint := f.gc

/-- The right adjoint of a `sSupHom` between complete lattices is monotone. -/
theorem rightAdjoint_mono (f : sSupHom L M) : Monotone f.rightAdjoint :=
  f.galoisConnection_rightAdjoint.monotone_u

/-- The right adjoint of a `sSupHom` preserves arbitrary infima `sInf`. -/
theorem rightAdjoint_sInf (f : sSupHom L M) (T : Set M) :
    f.rightAdjoint (sInf T) = sInf (f.rightAdjoint '' T) :=
  f.galoisConnection_rightAdjoint.u_sInf_eq_sInf_image

/-- The right adjoint of a `sSupHom` preserves binary meets. -/
theorem rightAdjoint_inf (f : sSupHom L M) (y₁ y₂ : M) :
    f.rightAdjoint (y₁ ⊓ y₂) = f.rightAdjoint y₁ ⊓ f.rightAdjoint y₂ :=
  f.galoisConnection_rightAdjoint.u_inf

/-- The right adjoint of a `sSupHom` maps `⊤` to `⊤`. -/
theorem rightAdjoint_top (f : sSupHom L M) : f.rightAdjoint ⊤ = ⊤ :=
  f.galoisConnection_rightAdjoint.u_top

/-- Pointwise evaluation of `(sSupHom.id L).rightAdjoint`. -/
theorem rightAdjoint_id_apply (x : L) : (sSupHom.id L).rightAdjoint x = x := by
  rw [rightAdjoint_id]; rfl

/-- Pointwise evaluation of `(g.comp f).rightAdjoint`. -/
theorem rightAdjoint_comp_apply (g : sSupHom M N) (f : sSupHom L M) (z : N) :
    (g.comp f).rightAdjoint z = f.rightAdjoint (g.rightAdjoint z) := by
  rw [rightAdjoint_comp]; rfl
end sSupHom

namespace GaloisConnection
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M] {f : L → M} {g : M → L}
/-- Bundle the left adjoint `f` of a Galois connection between complete lattices as a `sSupHom`. -/
def tosSupHom (gc : GaloisConnection f g) : sSupHom L M := ⟨f, fun _ ↦ gc.l_sSup_eq_sSup_image⟩

/-- Definitional formula for `GaloisConnection.tosSupHom`. -/
theorem tosSupHom_def (gc : GaloisConnection f g) :
    gc.tosSupHom = ⟨f, fun _ ↦ gc.l_sSup_eq_sSup_image⟩ := rfl

/-- Underlying function of `GaloisConnection.tosSupHom`. -/
@[simp, grind =] theorem coe_tosSupHom (gc : GaloisConnection f g) : ⇑gc.tosSupHom = f := rfl

/-- Formula `g y = sSup {x : L | f x ≤ y}` for the right adjoint in a Galois connection between
complete lattices. -/
theorem u_eq_sSup (gc : GaloisConnection f g) (y : M) : g y = sSup {x : L | f x ≤ y} :=
  gc.u_unique gc.tosSupHom.galoisConnection_rightAdjoint fun _ ↦ rfl

/-- The right adjoint of `gc.tosSupHom` recovers the right adjoint `g`. -/
@[simp, grind =] theorem rightAdjoint_tosSupHom (gc : GaloisConnection f g) :
    ⇑gc.tosSupHom.rightAdjoint = g := funext fun y ↦ (gc.u_eq_sSup y).symm
end GaloisConnection

/-- A map between complete lattices preserves `sSup` if and only if it admits a right adjoint. -/
theorem map_sSup_iff_exists_galoisConnection {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    {f : L → M} :
    (∀ S : Set L, f (sSup S) = sSup (f '' S)) ↔ ∃ g : M → L, GaloisConnection f g :=
  ⟨fun hf ↦ ⟨(⟨f, hf⟩ : sSupHom L M).rightAdjoint,
      (⟨f, hf⟩ : sSupHom L M).galoisConnection_rightAdjoint⟩,
    fun ⟨_, gc⟩ _ ↦ gc.l_sSup_eq_sSup_image⟩

/-- Every `sSup`-preserving map between complete lattices admits a unique right adjoint. -/
theorem existsUnique_galoisConnection_right {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    {f : L → M} (hf : ∀ S : Set L, f (sSup S) = sSup (f '' S)) :
    ∃! g : M → L, GaloisConnection f g :=
  ⟨(⟨f, hf⟩ : sSupHom L M).rightAdjoint, (⟨f, hf⟩ : sSupHom L M).galoisConnection_rightAdjoint,
    fun _ gc ↦ funext gc.u_eq_sSup⟩

namespace Quantale
section SemigroupQuantale
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
/-- Left multiplication `x ↦ a * x` in a quantale bundled as a `sSupHom`. -/
def mulLeftsSupHom (a : Q) : sSupHom Q Q :=
  ⟨(a * ·), fun s ↦ (IsQuantale.mul_sSup_distrib a s).trans (sSup_image ..).symm⟩

/-- Definitional formula for `Quantale.mulLeftsSupHom`. -/
theorem mulLeftsSupHom_def (a : Q) : mulLeftsSupHom a =
    ⟨fun x ↦ a * x, fun s ↦ (IsQuantale.mul_sSup_distrib a s).trans (sSup_image ..).symm⟩ := rfl

/-- Evaluation formula for `Quantale.mulLeftsSupHom`. -/
@[simp, grind =] theorem mulLeftsSupHom_apply (a x : Q) : mulLeftsSupHom a x = a * x := rfl

/-- The right adjoint of `Quantale.mulLeftsSupHom a` is `Quantale.rightMulResiduation a`. -/
@[simp, grind =] theorem rightAdjoint_mulLeftsSupHom (a : Q) :
    ⇑(mulLeftsSupHom a).rightAdjoint = rightMulResiduation a := rfl

/-- Right multiplication `x ↦ x * a` in a quantale bundled as a `sSupHom`. -/
def mulRightsSupHom (a : Q) : sSupHom Q Q :=
  ⟨(· * a), fun s ↦ (IsQuantale.sSup_mul_distrib s a).trans (sSup_image ..).symm⟩

/-- Definitional formula for `Quantale.mulRightsSupHom`. -/
theorem mulRightsSupHom_def (a : Q) : mulRightsSupHom a =
    ⟨fun x ↦ x * a, fun s ↦ (IsQuantale.sSup_mul_distrib s a).trans (sSup_image ..).symm⟩ := rfl

/-- Evaluation formula for `Quantale.mulRightsSupHom`. -/
@[simp, grind =] theorem mulRightsSupHom_apply (a x : Q) : mulRightsSupHom a x = x * a := rfl

/-- The right adjoint of `Quantale.mulRightsSupHom a` is `Quantale.leftMulResiduation a`. -/
@[simp, grind =] theorem rightAdjoint_mulRightsSupHom (a : Q) :
    ⇑(mulRightsSupHom a).rightAdjoint = leftMulResiduation a := rfl

/-- Left multiplication `(a * ·)` is left adjoint to right residuation `(a ⇨ᵣ ·)`. -/
theorem galoisConnection_mul_left_rightMulResiduation (a : Q) :
    GaloisConnection (a * ·) (rightMulResiduation a) :=
  (mulLeftsSupHom a).galoisConnection_rightAdjoint

/-- Right multiplication `(· * a)` is left adjoint to left residuation `(a ⇨ₗ ·)`. -/
theorem galoisConnection_mul_right_leftMulResiduation (a : Q) :
    GaloisConnection (· * a) (leftMulResiduation a) :=
  (mulRightsSupHom a).galoisConnection_rightAdjoint

/-- Adjunction characterization `x ≤ a ⇨ᵣ b ↔ a * x ≤ b` for right residuation. -/
@[simp, grind =] theorem le_rightMulResiduation_iff {a b x : Q} : x ≤ a ⇨ᵣ b ↔ a * x ≤ b :=
  rightMulResiduation_le_iff_mul_le

/-- Adjunction characterization `x ≤ a ⇨ₗ b ↔ x * a ≤ b` for left residuation. -/
@[simp, grind =] theorem le_leftMulResiduation_iff {a b x : Q} : x ≤ a ⇨ₗ b ↔ x * a ≤ b :=
  leftMulResiduation_le_iff_mul_le

/-- Right residuation preserves arbitrary infima in its second argument. -/
theorem rightMulResiduation_sInf (a : Q) (T : Set Q) :
    a ⇨ᵣ sInf T = sInf (rightMulResiduation a '' T) :=
  (galoisConnection_mul_left_rightMulResiduation a).u_sInf_eq_sInf_image

/-- Left residuation preserves arbitrary infima in its second argument. -/
theorem leftMulResiduation_sInf (a : Q) (T : Set Q) :
    a ⇨ₗ sInf T = sInf (leftMulResiduation a '' T) :=
  (galoisConnection_mul_right_leftMulResiduation a).u_sInf_eq_sInf_image

/-- Right residuation preserves binary meets in its second argument. -/
@[simp, grind =] theorem rightMulResiduation_inf (a b c : Q) : a ⇨ᵣ (b ⊓ c) = (a ⇨ᵣ b) ⊓ (a ⇨ᵣ c) :=
  (galoisConnection_mul_left_rightMulResiduation a).u_inf

/-- Left residuation preserves binary meets in its second argument. -/
@[simp, grind =] theorem leftMulResiduation_inf (a b c : Q) : a ⇨ₗ (b ⊓ c) = (a ⇨ₗ b) ⊓ (a ⇨ₗ c) :=
  (galoisConnection_mul_right_leftMulResiduation a).u_inf

/-- Left residuation with `⊤` in the second argument equals `⊤`. -/
@[simp, grind =] theorem leftMulResiduation_top (a : Q) : a ⇨ₗ ⊤ = ⊤ :=
  (galoisConnection_mul_right_leftMulResiduation a).u_top

/-- Left residuation with `⊥` in the first argument equals `⊤`. -/
@[simp, grind =] theorem bot_leftMulResiduation (a : Q) : (⊥ : Q) ⇨ₗ a = ⊤ :=
  top_unique <| le_leftMulResiduation_iff.mpr (by rw [mul_bot]; exact bot_le)

/-- Currying law `a ⇨ᵣ (b ⇨ᵣ c) = (b * a) ⇨ᵣ c` for right residuation. -/
theorem rightMulResiduation_rightMulResiduation (a b c : Q) : a ⇨ᵣ (b ⇨ᵣ c) = (b * a) ⇨ᵣ c :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_rightMulResiduation_iff, mul_assoc]

/-- Currying law `a ⇨ₗ (b ⇨ₗ c) = (a * b) ⇨ₗ c` for left residuation. -/
theorem leftMulResiduation_leftMulResiduation (a b c : Q) : a ⇨ₗ (b ⇨ₗ c) = (a * b) ⇨ₗ c :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_leftMulResiduation_iff, mul_assoc]

/-- Mixed associativity `a ⇨ᵣ (b ⇨ₗ c) = b ⇨ₗ (a ⇨ᵣ c)` between right and left residuation. -/
theorem rightMulResiduation_leftMulResiduation (a b c : Q) : a ⇨ᵣ (b ⇨ₗ c) = b ⇨ₗ (a ⇨ᵣ c) :=
  eq_of_forall_le_iff fun _ ↦ by
    simp only [le_rightMulResiduation_iff, le_leftMulResiduation_iff, mul_assoc]
end SemigroupQuantale

section UnitalQuantale
variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
/-- Right residuation by `1` is the identity `1 ⇨ᵣ a = a`. -/
@[simp, grind =] theorem one_rightMulResiduation (a : Q) : (1 : Q) ⇨ᵣ a = a :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_rightMulResiduation_iff, one_mul]

/-- Left residuation by `1` is the identity `1 ⇨ₗ a = a`. -/
@[simp, grind =] theorem one_leftMulResiduation (a : Q) : (1 : Q) ⇨ₗ a = a :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_leftMulResiduation_iff, mul_one]

/-- **Joyal–Tierney Theorem** (meet identity). In an idempotent unital quantale with `(1 : Q) = ⊤`,
multiplication coincides with binary meet `⊓`. -/
theorem mul_eq_inf_of_idempotent_of_one_eq_top (hidem : ∀ a : Q, a * a = a) (hone : (1 : Q) = ⊤)
    (a b : Q) : a * b = a ⊓ b :=
  le_antisymm
    (le_inf ((mul_le_mul_right le_top a).trans_eq (by rw [← hone, mul_one]))
      ((mul_le_mul_left le_top b).trans_eq (by rw [← hone, one_mul])))
    ((hidem (a ⊓ b)).symm.trans_le (mul_le_mul' inf_le_left inf_le_right))

/-- In an idempotent unital quantale with `(1 : Q) = ⊤`, binary meet distributes over `sSup`. -/
theorem inf_sSup_of_idempotent_of_one_eq_top (hidem : ∀ a : Q, a * a = a) (hone : (1 : Q) = ⊤)
    (a : Q) (s : Set Q) : a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b := by
  rw [← mul_eq_inf_of_idempotent_of_one_eq_top hidem hone a (sSup s), mul_sSup_distrib]
  simp_rw [mul_eq_inf_of_idempotent_of_one_eq_top hidem hone a]

/-- **Joyal–Tierney Theorem** (frame structure). Any idempotent unital quantale with `(1 : Q) = ⊤`
is a frame (`Order.Frame`). -/
@[instance_reducible]
def frameOfIdempotentUnitalQuantale (hidem : ∀ a : Q, a * a = a) (hone : (1 : Q) = ⊤) :
    Order.Frame Q :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a s ↦ (inf_sSup_of_idempotent_of_one_eq_top hidem hone a s).le }

/-- Definitional formula for `Quantale.frameOfIdempotentUnitalQuantale`. -/
theorem frameOfIdempotentUnitalQuantale_def (hidem : ∀ a : Q, a * a = a) (hone : (1 : Q) = ⊤) :
    frameOfIdempotentUnitalQuantale hidem hone = Order.Frame.ofMinimalAxioms
      { inf_sSup_le_iSup_inf :=
          fun a s ↦ (inf_sSup_of_idempotent_of_one_eq_top hidem hone a s).le } := rfl
end UnitalQuantale
end Quantale

section InvolutiveQuantales
open scoped Quantale
namespace IsInvolutiveQuantale
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [StarMul Q] [IsInvolutiveQuantale Q]
/-- Involution commutes with `sSup`: `star (sSup s) = sSup (star '' s)`. -/
@[simp, grind =] theorem star_sSup (s : Set Q) : star (sSup s) = sSup (star '' s) := by
  rw [IsInvolutiveQuantale.star_sSup_distrib, sSup_image]

/-- Involution commutes with indexed suprema `iSup`. -/
@[simp, grind =] theorem star_iSup {ι : Sort*} (f : ι → Q) : star (⨆ i, f i) = ⨆ i, star (f i) := by
  rw [iSup, star_sSup, ← Set.range_comp]; rfl

/-- Involution distributes over binary joins `⊔`. -/
@[simp, grind =] theorem star_sup (a b : Q) : star (a ⊔ b) = star a ⊔ star b := by
  rw [← sSup_pair, star_sSup, Set.image_pair, sSup_pair]

/-- Involution fixes the bottom element `⊥`. -/
@[simp, grind =] theorem star_bot : star (⊥ : Q) = ⊥ := by
  rw [← sSup_empty, star_sSup, Set.image_empty, sSup_empty]

/-- Involution in an involutive quantale is monotone. -/
theorem star_mono : Monotone (star : Q → Q) := fun a b hab ↦ by
  rw [← sup_eq_right] at hab ⊢; rw [← star_sup, hab]

/-- Involution in an involutive quantale is an order embedding: `star a ≤ star b ↔ a ≤ b`. -/
@[simp, grind =] theorem star_le_star_iff {a b : Q} : star a ≤ star b ↔ a ≤ b :=
  ⟨fun h ↦ by simpa only [star_star] using star_mono h, fun h ↦ star_mono h⟩

/-- Moving `star` across an inequality from left to right: `star a ≤ b ↔ a ≤ star b`. -/
theorem star_le_iff {a b : Q} : star a ≤ b ↔ a ≤ star b := by rw [← star_le_star_iff, star_star]

/-- Moving `star` across an inequality from right to left: `a ≤ star b ↔ star a ≤ b`. -/
theorem le_star_iff {a b : Q} : a ≤ star b ↔ star a ≤ b := by rw [← star_le_star_iff, star_star]

variable (Q) in
/-- Involution in an involutive quantale bundled as a self-inverse order isomorphism `Q ≃o Q`. -/
def starOrderIso : Q ≃o Q := ⟨Equiv.Perm.star, star_le_star_iff⟩

variable (Q) in
/-- Definitional formula for `IsInvolutiveQuantale.starOrderIso`. -/
theorem starOrderIso_def :
    starOrderIso Q = { toEquiv := Equiv.Perm.star, map_rel_iff' := star_le_star_iff } := rfl

/-- Evaluation formula for `IsInvolutiveQuantale.starOrderIso`. -/
@[simp, grind =] theorem starOrderIso_apply (a : Q) : starOrderIso Q a = star a := rfl

/-- Evaluation formula for the inverse of `IsInvolutiveQuantale.starOrderIso`. -/
@[simp, grind =] theorem starOrderIso_symm_apply (a : Q) : (starOrderIso Q).symm a = star a := rfl

variable (Q) in
/-- `IsInvolutiveQuantale.starOrderIso Q` is self-inverse. -/
theorem starOrderIso_symm : (starOrderIso Q).symm = starOrderIso Q := rfl

/-- Involution commutes with arbitrary infima `sInf`. -/
@[simp, grind =] theorem star_sInf (s : Set Q) : star (sInf s) = sInf (star '' s) :=
  sInfHomClass.map_sInf (starOrderIso Q) s

/-- Involution commutes with indexed infima `iInf`. -/
@[simp, grind =] theorem star_iInf {ι : Sort*} (f : ι → Q) : star (⨅ i, f i) = ⨅ i, star (f i) :=
  (starOrderIso Q).map_iInf f

/-- Involution distributes over binary meets `⊓`. -/
@[simp, grind =] theorem star_inf (a b : Q) : star (a ⊓ b) = star a ⊓ star b :=
  (starOrderIso Q).map_inf a b

/-- Involution fixes the top element `⊤`. -/
@[simp, grind =] theorem star_top : star (⊤ : Q) = ⊤ := (starOrderIso Q).map_top

/-- Involution interchanges right and left residuation: `star (a ⇨ᵣ b) = star a ⇨ₗ star b`. -/
@[simp, grind =] theorem star_rightMulResiduation (a b : Q) : star (a ⇨ᵣ b) = star a ⇨ₗ star b :=
  eq_of_forall_le_iff fun _ ↦ by
    rw [le_star_iff, Quantale.le_rightMulResiduation_iff, ← star_le_star_iff, star_mul, star_star,
      Quantale.le_leftMulResiduation_iff]

/-- Involution interchanges left and right residuation: `star (a ⇨ₗ b) = star a ⇨ᵣ star b`. -/
@[simp, grind =] theorem star_leftMulResiduation (a b : Q) : star (a ⇨ₗ b) = star a ⇨ᵣ star b :=
  eq_of_forall_le_iff fun _ ↦ by
    rw [le_star_iff, Quantale.le_leftMulResiduation_iff, ← star_le_star_iff, star_mul, star_star,
      Quantale.le_rightMulResiduation_iff]
end IsInvolutiveQuantale

/-- A quantale with a `StarMul` involution is an involutive quantale if and only if `star` is
monotone. -/
theorem isInvolutiveQuantale_iff_monotone_star {Q : Type*} [Semigroup Q] [CompleteLattice Q]
    [StarMul Q] [IsQuantale Q] : IsInvolutiveQuantale Q ↔ Monotone (star : Q → Q) := by
  refine ⟨fun _ ↦ IsInvolutiveQuantale.star_mono, fun hmono ↦ ?_⟩
  let e : Q ≃o Q :=
    { toEquiv := Equiv.Perm.star
      map_rel_iff' := ⟨fun h ↦ by simpa only [Equiv.Perm.star_apply, star_star] using hmono h,
        fun h ↦ hmono h⟩ }
  exact { star_sSup_distrib := fun s ↦ (sSupHomClass.map_sSup e s).trans (sSup_image ..) }
end InvolutiveQuantales

namespace Set
open scoped Pointwise
/-- Pointwise `StarMul` structure on `Set α` for any `[Mul α] [StarMul α]`. -/
@[instance_reducible]
protected def starMul {α : Type*} [Mul α] [StarMul α] : StarMul (Set α) where
  star_mul := Set.star_mul
scoped[Pointwise] attribute [instance] Set.starMul

/-- Pointwise `IsQuantale` structure on `Set S` for any semigroup `S`. -/
protected theorem isQuantale {S : Type*} [Semigroup S] : IsQuantale (Set S) where
  mul_sSup_distrib A T := Set.ext fun _ ↦ by
    simp only [sSup_eq_sUnion, iSup_eq_iUnion, mem_mul, mem_sUnion, mem_iUnion, exists_prop]
    exact ⟨fun ⟨a, ha, b, ⟨B, hBT, hbB⟩, hab⟩ ↦ ⟨B, hBT, a, ha, b, hbB, hab⟩,
      fun ⟨B, hBT, a, ha, b, hbB, hab⟩ ↦ ⟨a, ha, b, ⟨B, hBT, hbB⟩, hab⟩⟩
  sSup_mul_distrib T A := Set.ext fun _ ↦ by
    simp only [sSup_eq_sUnion, iSup_eq_iUnion, mem_mul, mem_sUnion, mem_iUnion, exists_prop]
    exact ⟨fun ⟨a, ⟨B, hBT, haB⟩, b, hb, hab⟩ ↦ ⟨B, hBT, a, haB, b, hb, hab⟩,
      fun ⟨B, hBT, a, haB, b, hb, hab⟩ ↦ ⟨a, ⟨B, hBT, haB⟩, b, hb, hab⟩⟩
scoped[Pointwise] attribute [instance] Set.isQuantale

/-- Pointwise `IsInvolutiveQuantale` structure on `Set S` for any involutive semigroup `S`. -/
protected theorem isInvolutiveQuantale {S : Type*} [Semigroup S] [StarMul S] :
    IsInvolutiveQuantale (Set S) where
  star_sSup_distrib T := Set.ext fun _ ↦ by
    simp only [sSup_eq_sUnion, iSup_eq_iUnion, mem_star, mem_sUnion, mem_iUnion, exists_prop]
scoped[Pointwise] attribute [instance] Set.isInvolutiveQuantale
end Set

section InvolutiveQuantaleHoms
/-- Bundled homomorphism between types with arbitrary suprema, multiplication, and `star`,
preserving `sSup`, `*`, and `star`. -/
def InvolutiveQuantaleHom (Q R : Type*) [SupSet Q] [Mul Q] [Star Q]
    [SupSet R] [Mul R] [Star R] : Type _ :=
  {f : sSupHom Q R // (∀ a b : Q, f (a * b) = f a * f b) ∧ ∀ a : Q, f (star a) = star (f a)}

namespace InvolutiveQuantaleHom
variable {Q R S T : Type*} [SupSet Q] [Mul Q] [Star Q] [SupSet R] [Mul R] [Star R]
  [SupSet S] [Mul S] [Star S] [SupSet T] [Mul T] [Star T]
/-- Underlying `sSupHom` of an `InvolutiveQuantaleHom`. -/
def tosSupHom (f : InvolutiveQuantaleHom Q R) : sSupHom Q R := f.val

/-- Construct an `InvolutiveQuantaleHom` from a `sSupHom` preserving `*` and `star`. -/
def mk (f : sSupHom Q R) (hmul : ∀ a b : Q, f (a * b) = f a * f b)
    (hstar : ∀ a : Q, f (star a) = star (f a)) : InvolutiveQuantaleHom Q R := ⟨f, hmul, hstar⟩

/-- `FunLike` instance for `InvolutiveQuantaleHom`. -/
instance instFunLike : FunLike (InvolutiveQuantaleHom Q R) Q R where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `sSupHomClass` instance for `InvolutiveQuantaleHom`. -/
instance instsSupHomClass : sSupHomClass (InvolutiveQuantaleHom Q R) Q R := ⟨fun f ↦ map_sSup f.val⟩

/-- `MulHomClass` instance for `InvolutiveQuantaleHom`. -/
instance instMulHomClass : MulHomClass (InvolutiveQuantaleHom Q R) Q R := ⟨fun f ↦ f.property.1⟩

/-- `StarHomClass` instance for `InvolutiveQuantaleHom`. -/
instance instStarHomClass : StarHomClass (InvolutiveQuantaleHom Q R) Q R := ⟨fun f ↦ f.property.2⟩

/-- Coercion of `InvolutiveQuantaleHom.tosSupHom` to a function agrees with `f`. -/
@[simp, grind =] theorem coe_tosSupHom (f : InvolutiveQuantaleHom Q R) : ⇑f.tosSupHom = f := rfl

/-- Coercion of `InvolutiveQuantaleHom.mk` to a function recovers `f`. -/
@[simp, grind =] theorem coe_mk (f : sSupHom Q R) (hmul : ∀ a b : Q, f (a * b) = f a * f b)
    (hstar : ∀ a : Q, f (star a) = star (f a)) : ⇑(mk f hmul hstar) = f := rfl

/-- Reinterpret an `InvolutiveQuantaleHom` as a `MulHom`. -/
def toMulHom (f : InvolutiveQuantaleHom Q R) : Q →ₙ* R := ⟨f, map_mul f⟩

/-- Coercion of `InvolutiveQuantaleHom.toMulHom` to a function agrees with `f`. -/
@[simp, grind =] theorem coe_toMulHom (f : InvolutiveQuantaleHom Q R) : ⇑f.toMulHom = f := rfl

/-- Extensionality for `InvolutiveQuantaleHom`. -/
@[ext] theorem ext {f g : InvolutiveQuantaleHom Q R} (h : ∀ a : Q, f a = g a) : f = g :=
  DFunLike.ext f g h

variable (Q) in
/-- Identity `InvolutiveQuantaleHom` on `Q`. -/
def id : InvolutiveQuantaleHom Q Q := mk (sSupHom.id Q) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- `InvolutiveQuantaleHom Q Q` is inhabited by `id Q`. -/
instance instInhabited : Inhabited (InvolutiveQuantaleHom Q Q) := ⟨id Q⟩

/-- Evaluation of `InvolutiveQuantaleHom.id Q`. -/
@[simp, grind =] theorem id_apply (a : Q) : InvolutiveQuantaleHom.id Q a = a := rfl

/-- Composition of `InvolutiveQuantaleHom`s. -/
def comp (g : InvolutiveQuantaleHom R S) (f : InvolutiveQuantaleHom Q R) :
    InvolutiveQuantaleHom Q S :=
  mk (g.tosSupHom.comp f.tosSupHom)
    (fun a b ↦ (congrArg g (map_mul f a b)).trans (map_mul g (f a) (f b)))
    (fun a ↦ (congrArg g (map_star f a)).trans (map_star g (f a)))

/-- Evaluation formula for `InvolutiveQuantaleHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : InvolutiveQuantaleHom R S) (f : InvolutiveQuantaleHom Q R)
    (a : Q) : g.comp f a = g (f a) := rfl

/-- Associativity of `InvolutiveQuantaleHom.comp`. -/
@[simp, grind =] theorem comp_assoc (h : InvolutiveQuantaleHom S T) (g : InvolutiveQuantaleHom R S)
    (f : InvolutiveQuantaleHom Q R) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `InvolutiveQuantaleHom.comp`. -/
@[simp, grind =] theorem comp_id (f : InvolutiveQuantaleHom Q R) : f.comp (.id Q) = f := rfl

/-- Left identity law for `InvolutiveQuantaleHom.comp`. -/
@[simp, grind =] theorem id_comp (f : InvolutiveQuantaleHom Q R) : (id R).comp f = f := rfl
end InvolutiveQuantaleHom

/-- Bundled unital homomorphism between unital involutive quantales, preserving `sSup`, `*`,
`star`, and `1`. -/
def UnitalInvolutiveQuantaleHom (Q R : Type*) [SupSet Q] [MulOneClass Q] [Star Q]
    [SupSet R] [MulOneClass R] [Star R] : Type _ :=
  {f : InvolutiveQuantaleHom Q R // f 1 = 1}

namespace UnitalInvolutiveQuantaleHom
variable {Q R S T : Type*} [SupSet Q] [MulOneClass Q] [Star Q]
  [SupSet R] [MulOneClass R] [Star R] [SupSet S] [MulOneClass S] [Star S]
  [SupSet T] [MulOneClass T] [Star T]
/-- Underlying `InvolutiveQuantaleHom` of a `UnitalInvolutiveQuantaleHom`. -/
@[coe] def toInvolutiveQuantaleHom (f : UnitalInvolutiveQuantaleHom Q R) :
    InvolutiveQuantaleHom Q R := f.val

/-- Coercion from `UnitalInvolutiveQuantaleHom` to `InvolutiveQuantaleHom`. -/
instance instCoe : Coe (UnitalInvolutiveQuantaleHom Q R) (InvolutiveQuantaleHom Q R) :=
  ⟨toInvolutiveQuantaleHom⟩

/-- Construct a `UnitalInvolutiveQuantaleHom` from an `InvolutiveQuantaleHom` preserving `1`. -/
def mk (f : InvolutiveQuantaleHom Q R) (hone : f 1 = 1) : UnitalInvolutiveQuantaleHom Q R :=
  ⟨f, hone⟩

/-- `FunLike` instance for `UnitalInvolutiveQuantaleHom`. -/
instance instFunLike : FunLike (UnitalInvolutiveQuantaleHom Q R) Q R where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `sSupHomClass` instance for `UnitalInvolutiveQuantaleHom`. -/
instance instsSupHomClass : sSupHomClass (UnitalInvolutiveQuantaleHom Q R) Q R :=
  ⟨fun f ↦ map_sSup f.val⟩

/-- `MonoidHomClass` instance for `UnitalInvolutiveQuantaleHom`. -/
instance instMonoidHomClass : MonoidHomClass (UnitalInvolutiveQuantaleHom Q R) Q R where
  map_mul f := map_mul f.val
  map_one f := f.property

/-- `StarHomClass` instance for `UnitalInvolutiveQuantaleHom`. -/
instance instStarHomClass : StarHomClass (UnitalInvolutiveQuantaleHom Q R) Q R :=
  ⟨fun f ↦ map_star f.val⟩

/-- Coercion of `UnitalInvolutiveQuantaleHom` via `InvolutiveQuantaleHom` agrees with `f`. -/
@[simp, grind =] theorem coe_toInvolutiveQuantaleHom (f : UnitalInvolutiveQuantaleHom Q R) :
    ⇑(f : InvolutiveQuantaleHom Q R) = f := rfl

/-- Coercion of `UnitalInvolutiveQuantaleHom.mk` to a function recovers `f`. -/
@[simp, grind =] theorem coe_mk (f : InvolutiveQuantaleHom Q R) (hone : f 1 = 1) :
    ⇑(mk f hone) = f := rfl

/-- Reinterpret a `UnitalInvolutiveQuantaleHom` as a `MonoidHom`. -/
def toMonoidHom (f : UnitalInvolutiveQuantaleHom Q R) : Q →* R := ⟨⟨f, map_one f⟩, map_mul f⟩

/-- Coercion of `UnitalInvolutiveQuantaleHom.toMonoidHom` to a function agrees with `f`. -/
@[simp, grind =] theorem coe_toMonoidHom (f : UnitalInvolutiveQuantaleHom Q R) :
    ⇑f.toMonoidHom = f := rfl

/-- Extensionality for `UnitalInvolutiveQuantaleHom`. -/
@[ext] theorem ext {f g : UnitalInvolutiveQuantaleHom Q R} (h : ∀ a : Q, f a = g a) : f = g :=
  DFunLike.ext f g h

variable (Q) in
/-- Identity `UnitalInvolutiveQuantaleHom` on `Q`. -/
def id : UnitalInvolutiveQuantaleHom Q Q := mk (.id Q) rfl

/-- `UnitalInvolutiveQuantaleHom Q Q` is inhabited by `id Q`. -/
instance instInhabited : Inhabited (UnitalInvolutiveQuantaleHom Q Q) := ⟨id Q⟩

/-- Evaluation of `UnitalInvolutiveQuantaleHom.id Q`. -/
@[simp, grind =] theorem id_apply (a : Q) : UnitalInvolutiveQuantaleHom.id Q a = a := rfl

/-- Composition of `UnitalInvolutiveQuantaleHom`s. -/
def comp (g : UnitalInvolutiveQuantaleHom R S) (f : UnitalInvolutiveQuantaleHom Q R) :
    UnitalInvolutiveQuantaleHom Q S :=
  mk (g.val.comp f.val) ((congrArg g (map_one f)).trans (map_one g))

/-- Evaluation formula for `UnitalInvolutiveQuantaleHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : UnitalInvolutiveQuantaleHom R S)
    (f : UnitalInvolutiveQuantaleHom Q R) (a : Q) : g.comp f a = g (f a) := rfl

/-- Associativity of `UnitalInvolutiveQuantaleHom.comp`. -/
@[simp, grind =] theorem comp_assoc (h : UnitalInvolutiveQuantaleHom S T)
    (g : UnitalInvolutiveQuantaleHom R S) (f : UnitalInvolutiveQuantaleHom Q R) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `UnitalInvolutiveQuantaleHom.comp`. -/
@[simp, grind =] theorem comp_id (f : UnitalInvolutiveQuantaleHom Q R) : f.comp (.id Q) = f := rfl

/-- Left identity law for `UnitalInvolutiveQuantaleHom.comp`. -/
@[simp, grind =] theorem id_comp (f : UnitalInvolutiveQuantaleHom Q R) : (id R).comp f = f := rfl
end UnitalInvolutiveQuantaleHom
end InvolutiveQuantaleHoms

section NonInvolutiveWitness
@[ext]
private structure NonInvolutiveSetNat where
  val : Set ℕ

private instance instLENonInvolutiveSetNat : LE NonInvolutiveSetNat := ⟨fun a b ↦ a.val ≤ b.val⟩

private instance instLTNonInvolutiveSetNat : LT NonInvolutiveSetNat := ⟨fun a b ↦ a.val < b.val⟩

private instance instMaxNonInvolutiveSetNat : Max NonInvolutiveSetNat :=
  ⟨fun a b ↦ ⟨a.val ⊔ b.val⟩⟩

private instance instMinNonInvolutiveSetNat : Min NonInvolutiveSetNat :=
  ⟨fun a b ↦ ⟨a.val ⊓ b.val⟩⟩

private instance instSupSetNonInvolutiveSetNat : SupSet NonInvolutiveSetNat :=
  ⟨fun s ↦ ⟨⨆ a ∈ s, a.val⟩⟩

private instance instInfSetNonInvolutiveSetNat : InfSet NonInvolutiveSetNat :=
  ⟨fun s ↦ ⟨⨅ a ∈ s, a.val⟩⟩

private instance instTopNonInvolutiveSetNat : Top NonInvolutiveSetNat := ⟨⟨⊤⟩⟩

private instance instBotNonInvolutiveSetNat : Bot NonInvolutiveSetNat := ⟨⟨⊥⟩⟩

private instance instCompleteLatticeNonInvolutiveSetNat : CompleteLattice NonInvolutiveSetNat :=
  Function.Injective.completeLattice NonInvolutiveSetNat.val (fun _ _ ↦ NonInvolutiveSetNat.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

@[simp] private lemma NonInvolutiveSetNat.val_sSup (s : Set NonInvolutiveSetNat) :
    (sSup s).val = ⋃ a ∈ s, a.val := rfl

@[simp] private lemma NonInvolutiveSetNat.val_iSup {ι : Sort*} (f : ι → NonInvolutiveSetNat) :
    (⨆ i, f i).val = ⋃ i, (f i).val := by rw [iSup, val_sSup]; ext; simp

private instance instSemigroupNonInvolutiveSetNat : Semigroup NonInvolutiveSetNat where
  mul a b := ⟨{n : ℕ | n = 0 ∧ a.val.Nonempty ∧ b.val.Nonempty}⟩
  mul_assoc _ _ _ := NonInvolutiveSetNat.ext <| Set.ext fun _ ↦
    ⟨fun ⟨hn, ⟨_, _, ha, hb⟩, hc⟩ ↦ ⟨hn, ha, ⟨0, rfl, hb, hc⟩⟩,
      fun ⟨hn, ha, ⟨_, _, hb, hc⟩⟩ ↦ ⟨hn, ⟨0, rfl, ha, hb⟩, hc⟩⟩

@[simp] private lemma NonInvolutiveSetNat.mem_val_mul (a b : NonInvolutiveSetNat) (n : ℕ) :
    n ∈ (a * b).val ↔ n = 0 ∧ a.val.Nonempty ∧ b.val.Nonempty := Iff.rfl

private instance instIsQuantaleNonInvolutiveSetNat : IsQuantale NonInvolutiveSetNat where
  mul_sSup_distrib a s := NonInvolutiveSetNat.ext <| Set.ext fun _ ↦ by
    simp only [NonInvolutiveSetNat.mem_val_mul, NonInvolutiveSetNat.val_sSup,
      NonInvolutiveSetNat.val_iSup, Set.nonempty_iUnion, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨hn, ha, b, hbs, hb⟩ ↦ ⟨b, hbs, hn, ha, hb⟩,
      fun ⟨b, hbs, hn, ha, hb⟩ ↦ ⟨hn, ha, b, hbs, hb⟩⟩
  sSup_mul_distrib s a := NonInvolutiveSetNat.ext <| Set.ext fun _ ↦ by
    simp only [NonInvolutiveSetNat.mem_val_mul, NonInvolutiveSetNat.val_sSup,
      NonInvolutiveSetNat.val_iSup, Set.nonempty_iUnion, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨hn, ⟨b, hbs, hb⟩, ha⟩ ↦ ⟨b, hbs, hn, hb, ha⟩,
      fun ⟨b, hbs, hn, hb, ha⟩ ↦ ⟨hn, ⟨b, hbs, hb⟩, ha⟩⟩

private def starNatSet (A : Set ℕ) : Set ℕ :=
  {n : ℕ | (A = {1} ∧ (n = 1 ∨ n = 2)) ∨ (A = {1, 2} ∧ n = 1) ∨ (A ≠ {1} ∧ A ≠ {1, 2} ∧ n ∈ A)}

private lemma singleton_one_ne_pair : ({1} : Set ℕ) ≠ {1, 2} :=
  fun h ↦ by simpa using congrArg (2 ∈ ·) h

private lemma starNatSet_one : starNatSet {1} = {1, 2} := by
  ext; simp [starNatSet, singleton_one_ne_pair]

private lemma starNatSet_pair : starNatSet {1, 2} = {1} := by
  ext; simp [starNatSet, singleton_one_ne_pair.symm]

private lemma starNatSet_of_ne {A : Set ℕ} (h1 : A ≠ {1}) (h2 : A ≠ {1, 2}) : starNatSet A = A := by
  ext; simp [starNatSet, h1, h2]

private instance instStarNonInvolutiveSetNat : Star NonInvolutiveSetNat :=
  ⟨fun a ↦ ⟨starNatSet a.val⟩⟩

private instance instStarMulNonInvolutiveSetNat : StarMul NonInvolutiveSetNat where
  star_involutive a := NonInvolutiveSetNat.ext <| by
    change starNatSet (starNatSet a.val) = a.val
    by_cases h1 : a.val = {1}; · rw [h1, starNatSet_one, starNatSet_pair]
    by_cases h2 : a.val = {1, 2}; · rw [h2, starNatSet_pair, starNatSet_one]
    rw [starNatSet_of_ne h1 h2, starNatSet_of_ne h1 h2]
  star_mul a b := NonInvolutiveSetNat.ext <| by
    have hne (C : Set ℕ) : (starNatSet C).Nonempty ↔ C.Nonempty := by
      by_cases h1 : C = {1}; · rw [h1, starNatSet_one]; simp
      by_cases h2 : C = {1, 2}; · rw [h2, starNatSet_pair]; simp
      rw [starNatSet_of_ne h1 h2]
    have h0 {T : Set ℕ} (hT : 1 ∈ T) : (a * b).val ≠ T := fun h ↦
      one_ne_zero ((NonInvolutiveSetNat.mem_val_mul a b 1).mp (h ▸ hT)).1
    change starNatSet (a * b).val = (star b * star a).val
    rw [starNatSet_of_ne (h0 rfl) (h0 (Or.inl rfl))]; ext
    exact and_congr_right' ((and_congr (hne a.val) (hne b.val)).symm.trans and_comm)

/-- **Non-Involutive Quantale Witness.** There exists a nontrivial quantale equipped with a
`StarMul` involution that is not an involutive quantale. -/
theorem IsInvolutiveQuantale.exists_isQuantale_and_not_isInvolutiveQuantale :
    ∃ (Q : Type) (_ : Semigroup Q) (_ : CompleteLattice Q) (_ : StarMul Q) (_ : Nontrivial Q),
      IsQuantale Q ∧ ¬ IsInvolutiveQuantale Q := by
  have hnt : Nontrivial NonInvolutiveSetNat :=
    ⟨⟨⟨∅⟩, ⟨{0}⟩, fun h ↦ by simpa using congrArg (0 ∈ ·.val) h⟩⟩
  refine ⟨NonInvolutiveSetNat, inferInstance, inferInstance, inferInstance, hnt, inferInstance,
    fun hIQ ↦ ?_⟩
  have hle : (⟨{1}⟩ : NonInvolutiveSetNat) ≤ ⟨{1, 2}⟩ := fun _ hx ↦ Or.inl hx
  have hstar : starNatSet {1} ⊆ starNatSet {1, 2} := IsInvolutiveQuantale.star_mono hle
  rw [starNatSet_one, starNatSet_pair] at hstar
  exact (by decide : (2 : ℕ) ≠ 1) (Set.mem_singleton_iff.mp (hstar (Or.inr rfl)))
end NonInvolutiveWitness

namespace Quantale

/-- An involutive quantale `Q` is **conditionally stably Gelfand** if `a * star a * a ≤ a` implies
`a ≤ a * star a * a` for every `a : Q`. -/
class IsCondStablyGelfand (Q : Type*) [Semigroup Q] [CompleteLattice Q] [StarMul Q] : Prop
    extends IsInvolutiveQuantale Q where
  /-- Conditional stably Gelfand implication `a * star a * a ≤ a → a ≤ a * star a * a`. -/
  le_mul_star_mul : ∀ {a : Q}, a * star a * a ≤ a → a ≤ a * star a * a

/-- Every unconditionally stably Gelfand quantale (`IsStablyGelfandQuantale`) is conditionally
stably Gelfand (`Quantale.IsCondStablyGelfand`). -/
instance instIsCondStablyGelfandOfIsStablyGelfandQuantale {Q : Type*} [Semigroup Q]
    [CompleteLattice Q] [StarMul Q] [IsStablyGelfandQuantale Q] : IsCondStablyGelfand Q where
  le_mul_star_mul {_} _ := Quantale.le_mul_star_mul_self _

/-- In a conditionally stably Gelfand quantale, `a * star a * a ≤ a` implies
`a * star a * a = a`. -/
theorem IsCondStablyGelfand.mul_star_mul_self_eq_self_of_le {Q : Type*} [Semigroup Q]
    [CompleteLattice Q] [StarMul Q] [IsCondStablyGelfand Q] {a : Q} (h : a * star a * a ≤ a) :
    a * star a * a = a :=
  le_antisymm h (IsCondStablyGelfand.le_mul_star_mul h)

/-- In a conditionally stably Gelfand quantale, `a * star a * a = a` holds iff
`a * star a * a ≤ a`. -/
theorem IsCondStablyGelfand.mul_star_mul_self_eq_self_iff_le {Q : Type*} [Semigroup Q]
    [CompleteLattice Q] [StarMul Q] [IsCondStablyGelfand Q] (a : Q) :
    a * star a * a = a ↔ a * star a * a ≤ a :=
  ⟨le_of_eq, IsCondStablyGelfand.mul_star_mul_self_eq_self_of_le⟩

/-- An element `b` is a **quantale projection** if `star b = b` and `b * b = b`. -/
def IsQuantaleProjection {Q : Type*} [Mul Q] [Star Q] (b : Q) : Prop := star b = b ∧ b * b = b

/-- Definitional formula for `Quantale.IsQuantaleProjection`. -/
theorem isQuantaleProjection_def {Q : Type*} [Mul Q] [Star Q] (b : Q) :
    IsQuantaleProjection b = (star b = b ∧ b * b = b) := rfl

/-- Characterization of `Quantale.IsQuantaleProjection`. -/
@[simp, grind =] theorem isQuantaleProjection_iff {Q : Type*} [Mul Q] [Star Q] {b : Q} :
    IsQuantaleProjection b ↔ star b = b ∧ b * b = b := Iff.rfl

/-- `IsQuantaleProjection` coincides with Mathlib's `IsStarProjection`. -/
theorem isQuantaleProjection_iff_isStarProjection {Q : Type*} [Mul Q] [Star Q] {b : Q} :
    IsQuantaleProjection b ↔ IsStarProjection b := and_comm.trans (isStarProjection_iff b).symm

/-- In a conditionally stably Gelfand quantale, `b` is a projection iff `star b = b` and
`b * b ≤ b`. -/
theorem isQuantaleProjection_iff_star_eq_and_mul_self_le {Q : Type*} [Semigroup Q]
    [CompleteLattice Q] [StarMul Q] [IsCondStablyGelfand Q] (b : Q) :
    IsQuantaleProjection b ↔ star b = b ∧ b * b ≤ b := by
  rw [isQuantaleProjection_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, le_antisymm h2 ?_⟩⟩
  have h3 : b * star b * b ≤ b := by rw [h1]; exact (mul_le_mul' h2 le_rfl).trans h2
  exact (IsCondStablyGelfand.le_mul_star_mul h3).trans (by rw [h1]; exact mul_le_mul' h2 le_rfl)

/-- An element `a` is **two-sided below** `b` if `a ≤ b`, `a * b ≤ a`, and `b * a ≤ a`. -/
def IsTwoSidedBelow {Q : Type*} [Mul Q] [LE Q] (b a : Q) : Prop :=
  a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a

/-- Definitional formula for `Quantale.IsTwoSidedBelow`. -/
theorem isTwoSidedBelow_def {Q : Type*} [Mul Q] [LE Q] (b a : Q) :
    IsTwoSidedBelow b a = (a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a) := rfl

/-- Characterization of `Quantale.IsTwoSidedBelow`. -/
@[simp, grind =] theorem isTwoSidedBelow_iff {Q : Type*} [Mul Q] [LE Q] {b a : Q} :
    IsTwoSidedBelow b a ↔ a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a := Iff.rfl

/-- Equivalence between `IsTwoSidedBelow b a` and membership in `Quantale.twoSidedDownsegment b`. -/
theorem isTwoSidedBelow_iff_mem_twoSidedDownsegment {Q : Type*} [Mul Q] [LE Q] {b a : Q} :
    IsTwoSidedBelow b a ↔ a ∈ twoSidedDownsegment b := Iff.rfl

/-- An element `a` is a **partial unit relative to `b`** if `star a * a ≤ b`, `a * star a ≤ b`,
`a * b ≤ a`, and `b * a ≤ a`. -/
def IsPartialUnitRel {Q : Type*} [Mul Q] [LE Q] [Star Q] (b a : Q) : Prop :=
  star a * a ≤ b ∧ a * star a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a

/-- Definitional formula for `Quantale.IsPartialUnitRel`. -/
theorem isPartialUnitRel_def {Q : Type*} [Mul Q] [LE Q] [Star Q] (b a : Q) :
    IsPartialUnitRel b a = (star a * a ≤ b ∧ a * star a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a) := rfl

/-- Characterization of `Quantale.IsPartialUnitRel`. -/
@[simp, grind =] theorem isPartialUnitRel_iff {Q : Type*} [Mul Q] [LE Q] [Star Q] {b a : Q} :
    IsPartialUnitRel b a ↔ star a * a ≤ b ∧ a * star a ≤ b ∧ a * b ≤ a ∧ b * a ≤ a := Iff.rfl

/-- Equivalence between `IsPartialUnitRel b a` and membership in `Quantale.partialUnitsRel b`. -/
theorem isPartialUnitRel_iff_mem_partialUnitsRel {Q : Type*} [Mul Q] [LE Q] [Star Q] {b a : Q} :
    IsPartialUnitRel b a ↔ a ∈ partialUnitsRel b := by
  rw [isPartialUnitRel_iff, mem_partialUnitsRel_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3, h4⟩⟩

/-- An element `a` of a unital quantale `Q` is a **partial unit** if it is a partial unit relative
to `1`. -/
def IsPartialUnit {Q : Type*} [Monoid Q] [LE Q] [Star Q] (a : Q) : Prop :=
  IsPartialUnitRel (1 : Q) a

/-- Definitional formula for `Quantale.IsPartialUnit`. -/
theorem isPartialUnit_def {Q : Type*} [Monoid Q] [LE Q] [Star Q] (a : Q) :
    IsPartialUnit a = IsPartialUnitRel (1 : Q) a := rfl

/-- Characterization of `Quantale.IsPartialUnit`. -/
@[simp, grind =] theorem isPartialUnit_iff {Q : Type*} [Monoid Q] [Preorder Q] [Star Q] {a : Q} :
    IsPartialUnit a ↔ star a * a ≤ 1 ∧ a * star a ≤ 1 := by
  simp [IsPartialUnit, isPartialUnitRel_iff]

/-- Equivalence between `IsPartialUnit a` and membership in `Quantale.partialUnits Q`. -/
theorem isPartialUnit_iff_mem_partialUnits {Q : Type*} [Monoid Q] [LE Q] [Star Q] {a : Q} :
    IsPartialUnit a ↔ a ∈ partialUnits Q := by
  rw [isPartialUnit_def, partialUnits_def, isPartialUnitRel_iff_mem_partialUnitsRel]

section PartialUnitsStructure
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [StarMul Q]
namespace IsPartialUnitRel
variable {b a c : Q}
/-- `⊥` is a partial unit relative to every `b : Q`. -/
theorem bot [IsInvolutiveQuantale Q] (b : Q) : IsPartialUnitRel b (⊥ : Q) := by simp

/-- For self-adjoint `b`, `IsPartialUnitRel b` is closed under `star`. -/
theorem star [IsInvolutiveQuantale Q] (hb : Star.star b = b) (ha : IsPartialUnitRel b a) :
    IsPartialUnitRel b (Star.star a) :=
  isPartialUnitRel_iff_mem_partialUnitsRel.mpr
    (star_mem_partialUnitsRel hb (isPartialUnitRel_iff_mem_partialUnitsRel.mp ha))

/-- `IsPartialUnitRel b` is closed under multiplication. -/
theorem mul [IsInvolutiveQuantale Q] (ha : IsPartialUnitRel b a) (hc : IsPartialUnitRel b c) :
    IsPartialUnitRel b (a * c) :=
  isPartialUnitRel_iff_mem_partialUnitsRel.mpr
    (mul_mem_partialUnitsRel (isPartialUnitRel_iff_mem_partialUnitsRel.mp ha)
      (isPartialUnitRel_iff_mem_partialUnitsRel.mp hc))

/-- Order restriction of `IsPartialUnitRel b` when `c * b ≤ c` and `b * c ≤ c`. -/
theorem mono [IsInvolutiveQuantale Q] (hca : c ≤ a) (hcb : c * b ≤ c) (hbc : b * c ≤ c)
    (ha : IsPartialUnitRel b a) : IsPartialUnitRel b c :=
  ⟨(mul_le_mul' (IsInvolutiveQuantale.star_mono hca) hca).trans ha.1,
    (mul_le_mul' hca (IsInvolutiveQuantale.star_mono hca)).trans ha.2.1, hcb, hbc⟩

/-- In a conditionally stably Gelfand quantale, every `a ∈ partialUnitsRel b` satisfies
`a * star a * a = a`. -/
theorem mul_star_mul_self [IsCondStablyGelfand Q] (ha : IsPartialUnitRel b a) :
    a * Star.star a * a = a :=
  IsCondStablyGelfand.mul_star_mul_self_eq_self_of_le
    ((mul_assoc a (Star.star a) a).trans_le ((mul_le_mul' le_rfl ha.1).trans ha.2.2.1))

/-- In a conditionally stably Gelfand quantale, every `a ∈ partialUnitsRel b` satisfies
`star a * a * star a = star a`. -/
theorem star_mul_self_mul_star [IsCondStablyGelfand Q] (ha : IsPartialUnitRel b a) :
    Star.star a * a * Star.star a = Star.star a := by
  simpa only [star_mul, star_star, mul_assoc] using congrArg Star.star ha.mul_star_mul_self

/-- In a conditionally stably Gelfand quantale, every `a ∈ partialUnitsRel b` satisfies
`a * b = a`. -/
theorem mul_right_eq [IsCondStablyGelfand Q] (ha : IsPartialUnitRel b a) : a * b = a :=
  le_antisymm ha.2.2.1
    ((by rw [← mul_assoc, ha.mul_star_mul_self] : a = a * (Star.star a * a)).trans_le
      (mul_le_mul' le_rfl ha.1))

/-- In a conditionally stably Gelfand quantale, every `a ∈ partialUnitsRel b` satisfies
`b * a = a`. -/
theorem mul_left_eq [IsCondStablyGelfand Q] (ha : IsPartialUnitRel b a) : b * a = a :=
  le_antisymm ha.2.2.2 (ha.mul_star_mul_self.symm.trans_le (mul_le_mul' ha.2.1 le_rfl))
end IsPartialUnitRel

/-- For self-adjoint `b` in a conditionally stably Gelfand quantale, idempotents of
`partialUnitsRel b` coincide with `twoSidedDownsegment b`. -/
theorem IsCondStablyGelfand.mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment
    [IsCondStablyGelfand Q] {b e : Q} (hb : star b = b) :
    (e ∈ partialUnitsRel b ∧ e * e = e) ↔ e ∈ twoSidedDownsegment b := by
  rw [← isPartialUnitRel_iff_mem_partialUnitsRel, mem_twoSidedDownsegment_iff]
  refine ⟨fun ⟨he, hidem⟩ ↦ ?_, fun ⟨hle, hab, hba⟩ ↦ ?_⟩
  · have hstar_idem : star e * star e = star e := by simpa only [star_mul] using congrArg star hidem
    have h_se : star e * e ≤ star e :=
      (by rw [← mul_assoc, hstar_idem] : star e * e = star e * (star e * e)).trans_le
        ((mul_le_mul' le_rfl he.1).trans_eq (by rw [← hb, ← star_mul, he.mul_left_eq]))
    exact ⟨(by rw [← mul_assoc, he.mul_star_mul_self] : e = e * (star e * e)).trans_le
      ((mul_le_mul' le_rfl h_se).trans he.2.1), he.2.2.1, he.2.2.2⟩
  · have hstar_le : star e ≤ b := by simpa only [hb] using IsInvolutiveQuantale.star_mono hle
    have he : IsPartialUnitRel b e :=
      ⟨(mul_le_mul' hstar_le le_rfl).trans (hba.trans hle),
        (mul_le_mul' le_rfl hstar_le).trans (hab.trans hle), hab, hba⟩
    refine ⟨he, le_antisymm ((mul_le_mul' le_rfl hle).trans hab) ?_⟩
    calc
      e = e * (star e * e) := by rw [← mul_assoc, he.mul_star_mul_self]
      _ ≤ e * e := (mul_le_mul' le_rfl (mul_le_mul' hstar_le le_rfl)).trans (mul_le_mul' le_rfl hba)

/-- Every element of `twoSidedDownsegment b` for self-adjoint `b` in a conditionally stably Gelfand
quantale is self-adjoint. -/
theorem IsCondStablyGelfand.star_eq_self_of_mem_twoSidedDownsegment [IsCondStablyGelfand Q]
    {b e : Q} (hb : star b = b) (he : e ∈ twoSidedDownsegment b) : star e = e := by
  have hpu : IsPartialUnitRel b e := isPartialUnitRel_iff_mem_partialUnitsRel.mpr
    ((IsCondStablyGelfand.mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment hb).mpr
      he).1
  have hle : e ≤ star e := calc
    e = e * star e * e := hpu.mul_star_mul_self.symm
    _ ≤ b * star e * b := mul_le_mul' (mul_le_mul' he.1 le_rfl) he.1
    _ = star (b * e * b) := by rw [star_mul, star_mul, hb, mul_assoc]
    _ ≤ star e := IsInvolutiveQuantale.star_mono ((mul_le_mul' he.2.2 le_rfl).trans he.2.1)
  exact le_antisymm (by simpa only [star_star] using IsInvolutiveQuantale.star_mono hle) hle

/-- Set equality identifying idempotents of `partialUnitsRel b` with `twoSidedDownsegment b`. -/
theorem IsCondStablyGelfand.idempotents_partialUnitsRel_eq_twoSidedDownsegment
    [IsCondStablyGelfand Q] {b : Q} (hb : star b = b) :
    {e : Q | e ∈ partialUnitsRel b ∧ e * e = e} = twoSidedDownsegment b :=
  Set.ext fun _ ↦
    IsCondStablyGelfand.mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment hb

/-- On `twoSidedDownsegment b` for self-adjoint `b` in a conditionally stably Gelfand quantale,
multiplication coincides with binary meet. -/
theorem IsCondStablyGelfand.mul_eq_inf_of_mem_twoSidedDownsegment [IsCondStablyGelfand Q]
    {b e f : Q} (hb : star b = b) (he : e ∈ twoSidedDownsegment b)
    (hf : f ∈ twoSidedDownsegment b) : e * f = e ⊓ f := by
  have hinf_mem : e ⊓ f ∈ twoSidedDownsegment b :=
    ⟨inf_le_left.trans he.1,
      le_inf ((mul_le_mul' inf_le_left le_rfl).trans he.2.1)
        ((mul_le_mul' inf_le_right le_rfl).trans hf.2.1),
      le_inf ((mul_le_mul' le_rfl inf_le_left).trans he.2.2)
        ((mul_le_mul' le_rfl inf_le_right).trans hf.2.2)⟩
  have hinf_idem : (e ⊓ f) * (e ⊓ f) = e ⊓ f :=
    ((IsCondStablyGelfand.mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment hb).mpr
      hinf_mem).2
  exact le_antisymm
    (le_inf ((mul_le_mul' le_rfl hf.1).trans he.2.1) ((mul_le_mul' he.1 le_rfl).trans hf.2.2))
    (hinf_idem.symm.trans_le (mul_le_mul' inf_le_left inf_le_right))

/-- Elements of `twoSidedDownsegment b` for self-adjoint `b` in a conditionally stably Gelfand
quantale commute with each other. -/
theorem IsCondStablyGelfand.mul_comm_of_mem_twoSidedDownsegment [IsCondStablyGelfand Q] {b e f : Q}
    (hb : star b = b) (he : e ∈ twoSidedDownsegment b) (hf : f ∈ twoSidedDownsegment b) :
    e * f = f * e := by
  rw [IsCondStablyGelfand.mul_eq_inf_of_mem_twoSidedDownsegment hb he hf,
    IsCondStablyGelfand.mul_eq_inf_of_mem_twoSidedDownsegment hb hf he, inf_comm]
end PartialUnitsStructure

section UnitalPartialUnitsInverseSemigroup
namespace IsPartialUnit
variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [StarMul Q]
/-- The bottom element `⊥` is a partial unit in every unital involutive quantale. -/
theorem bot [IsInvolutiveQuantale Q] : IsPartialUnit (⊥ : Q) := IsPartialUnitRel.bot 1

/-- The unit element `1` is a partial unit. -/
theorem one : IsPartialUnit (1 : Q) := ⟨by simp, by simp, by simp, by simp⟩

/-- Partial units are closed under `star`. -/
theorem star [IsInvolutiveQuantale Q] {a : Q} (ha : IsPartialUnit a) :
    IsPartialUnit (Star.star a) := IsPartialUnitRel.star (star_one Q) ha

/-- Partial units are closed under multiplication. -/
theorem mul [IsInvolutiveQuantale Q] {a c : Q} (ha : IsPartialUnit a) (hc : IsPartialUnit c) :
    IsPartialUnit (a * c) := IsPartialUnitRel.mul ha hc

/-- `partialUnits Q` is downward closed (closed under order restriction `c ≤ a`). -/
theorem mono [IsInvolutiveQuantale Q] {a c : Q} (hca : c ≤ a) (ha : IsPartialUnit a) :
    IsPartialUnit c := IsPartialUnitRel.mono hca (by rw [mul_one]) (by rw [one_mul]) ha

/-- The meet `a ⊓ b` with a partial unit `a` on the left is a partial unit. -/
theorem inf_left [IsInvolutiveQuantale Q] {a : Q} (ha : IsPartialUnit a) (b : Q) :
    IsPartialUnit (a ⊓ b) := ha.mono inf_le_left

/-- The meet `a ⊓ b` with a partial unit `b` on the right is a partial unit. -/
theorem inf_right [IsInvolutiveQuantale Q] (a : Q) {b : Q} (hb : IsPartialUnit b) :
    IsPartialUnit (a ⊓ b) := hb.mono inf_le_right

/-- Left restriction of a partial unit `a` by a sub-unital element `e ≤ 1` is a partial unit. -/
theorem mul_of_le_one_left [IsInvolutiveQuantale Q] {e a : Q} (he : e ≤ 1)
    (ha : IsPartialUnit a) : IsPartialUnit (e * a) :=
  ha.mono ((mul_le_mul' he le_rfl).trans_eq (one_mul a))

/-- Right restriction of a partial unit `a` by a sub-unital element `e ≤ 1` is a partial unit. -/
theorem mul_of_le_one_right [IsInvolutiveQuantale Q] {a e : Q} (ha : IsPartialUnit a)
    (he : e ≤ 1) : IsPartialUnit (a * e) :=
  ha.mono ((mul_le_mul' le_rfl he).trans_eq (mul_one a))

/-- In a unital conditionally stably Gelfand quantale, every partial unit `a` satisfies
`a * star a * a = a`. -/
theorem mul_star_mul_self [IsCondStablyGelfand Q] {a : Q} (ha : IsPartialUnit a) :
    a * Star.star a * a = a := IsPartialUnitRel.mul_star_mul_self ha

/-- In a unital conditionally stably Gelfand quantale, every partial unit `a` satisfies
`star a * a * star a = star a`. -/
theorem star_mul_self_mul_star [IsCondStablyGelfand Q] {a : Q} (ha : IsPartialUnit a) :
    Star.star a * a * Star.star a = Star.star a := IsPartialUnitRel.star_mul_self_mul_star ha
end IsPartialUnit

/-- The partial units of a unital involutive quantale `Q` bundled as a `Submonoid Q`. -/
def partialUnitsSubmonoid (Q : Type*) [Monoid Q] [CompleteLattice Q] [StarMul Q]
    [IsInvolutiveQuantale Q] : Submonoid Q where
  carrier := partialUnits Q
  one_mem' := isPartialUnit_iff_mem_partialUnits.mp IsPartialUnit.one
  mul_mem' ha hb :=
    isPartialUnit_iff_mem_partialUnits.mp
      ((isPartialUnit_iff_mem_partialUnits.mpr ha).mul (isPartialUnit_iff_mem_partialUnits.mpr hb))

/-- `StarMul` structure on `partialUnitsSubmonoid Q` induced by `star`. -/
instance instStarMulPartialUnitsSubmonoid {Q : Type*} [Monoid Q] [CompleteLattice Q] [StarMul Q]
    [IsInvolutiveQuantale Q] : StarMul (partialUnitsSubmonoid Q) where
  star u := ⟨star u.val,
    isPartialUnit_iff_mem_partialUnits.mp (isPartialUnit_iff_mem_partialUnits.mpr u.property).star⟩
  star_involutive u := Subtype.ext (star_star u.val)
  star_mul u v := Subtype.ext (star_mul u.val v.val)

/-- `InverseSemigroup` structure on `partialUnitsSubmonoid Q` for any unital conditionally stably
Gelfand quantale `Q`. -/
instance instInverseSemigroupPartialUnitsSubmonoid {Q : Type*} [Monoid Q] [CompleteLattice Q]
    [StarMul Q] [IsCondStablyGelfand Q] : InverseSemigroup (partialUnitsSubmonoid Q) where
  mul_star_mul_self u := Subtype.ext
    (isPartialUnit_iff_mem_partialUnits.mpr u.property).mul_star_mul_self
  comm_of_idempotent {e f} he hf := Subtype.ext <|
    IsCondStablyGelfand.mul_comm_of_mem_twoSidedDownsegment (star_one Q)
      ((IsCondStablyGelfand.mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment
        (star_one Q)).mp ⟨e.property, congrArg Subtype.val he⟩)
      ((IsCondStablyGelfand.mem_partialUnitsRel_and_idempotent_iff_mem_twoSidedDownsegment
        (star_one Q)).mp ⟨f.property, congrArg Subtype.val hf⟩)

/-- In a unital conditionally stably Gelfand quantale `Q`, any generalized inverse `v` of `u` in
`partialUnitsSubmonoid Q` equals `star u`. -/
theorem eq_star_of_inverse_partialUnitsSubmonoid {Q : Type*} [Monoid Q] [CompleteLattice Q]
    [StarMul Q] [IsCondStablyGelfand Q] {u v : partialUnitsSubmonoid Q}
    (huv : u * v * u = u) (hvu : v * u * v = v) : v = star u :=
  (InverseSemigroup.isSemigroupInverse_iff_eq_star u v).mp ⟨huv, hvu⟩

/-- **Partial Units Form an Inverse Semigroup.** In a unital conditionally stably Gelfand quantale
`Q`, every partial unit `u : partialUnitsSubmonoid Q` admits a unique generalized inverse `v`
satisfying `u * v * u = u` and `v * u * v = v`, namely `v = star u`. -/
theorem existsUnique_inverse_partialUnitsSubmonoid {Q : Type*} [Monoid Q] [CompleteLattice Q]
    [StarMul Q] [IsCondStablyGelfand Q] (u : partialUnitsSubmonoid Q) :
    ∃! v : partialUnitsSubmonoid Q, u * v * u = u ∧ v * u * v = v :=
  InverseSemigroup.existsUnique_isSemigroupInverse u
end UnitalPartialUnitsInverseSemigroup

/-! ### Group powerset stably Gelfand quantales and separation witnesses -/

section IntPowersetQuantaleWitnesses
open scoped Pointwise
/-- `Set ℤ` under pointwise multiplication and trivial `star` is an involutive quantale. -/
theorem isInvolutiveQuantale_set_int : IsInvolutiveQuantale (Set ℤ) := inferInstance

/-- `Set ℤ` under pointwise multiplication and trivial `star` is not conditionally stably Gelfand.
-/
theorem not_isCondStablyGelfand_set_int : ¬ IsCondStablyGelfand (Set ℤ) := fun hSG ↦ by
  let A : Set ℤ := {x : ℤ | 2 ∣ x}
  have hle : A * star A * A ≤ A := by
    rintro _ ⟨_, ⟨a, ha, b, _, rfl⟩, c, _, rfl⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) c
  have h2mem : (2 : ℤ) ∈ A * star A * A := hSG.le_mul_star_mul hle ⟨1, rfl⟩
  rcases h2mem with ⟨_, ⟨_, ⟨k₁, rfl⟩, b, _, rfl⟩, _, ⟨k₃, rfl⟩, h⟩
  have h4 : (2 * 2) * (k₁ * b * k₃) = 2 := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  omega

/-- `Set ℤ` under pointwise multiplication and trivial `star` is not stably Gelfand. -/
theorem not_isStablyGelfandQuantale_set_int : ¬ IsStablyGelfandQuantale (Set ℤ) :=
  fun h ↦ not_isCondStablyGelfand_set_int (@instIsCondStablyGelfandOfIsStablyGelfandQuantale
    (Set ℤ) _ _ _ h)

/-- `{1}` is a quantale projection in `Set ℤ`. -/
theorem isQuantaleProjection_singleton_one_int : IsQuantaleProjection ({(1 : ℤ)} : Set ℤ) :=
  ⟨Set.star_singleton 1, by simp⟩

/-- `{2}` is not a quantale projection in `Set ℤ`. -/
theorem not_isQuantaleProjection_singleton_two_int : ¬ IsQuantaleProjection ({(2 : ℤ)} : Set ℤ) :=
  by simp

/-- `{1}` is a partial unit relative to `{1}` in `Set ℤ`. -/
theorem isPartialUnitRel_singleton_one_int :
    IsPartialUnitRel ({(1 : ℤ)} : Set ℤ) ({(1 : ℤ)} : Set ℤ) := by
  simp [isPartialUnitRel_iff]

/-- `{2}` is not a partial unit relative to `{1}` in `Set ℤ`. -/
theorem not_isPartialUnitRel_singleton_two_int :
    ¬ IsPartialUnitRel ({(1 : ℤ)} : Set ℤ) ({(2 : ℤ)} : Set ℤ) := by
  simp [isPartialUnitRel_iff]

/-- `{1}` is a partial unit in `Set ℤ`. -/
theorem isPartialUnit_singleton_one_int : IsPartialUnit ({(1 : ℤ)} : Set ℤ) := by
  simp [Set.singleton_one]

/-- `{2}` is not a partial unit in `Set ℤ`. -/
theorem not_isPartialUnit_singleton_two_int : ¬ IsPartialUnit ({(2 : ℤ)} : Set ℤ) := by
  simp [← Set.singleton_one]

/-- `{0}` lies in the two-sided downsegment below `{0, 1}` in `Set ℤ`. -/
theorem isTwoSidedBelow_singleton_zero_int :
    IsTwoSidedBelow ({(0 : ℤ), 1} : Set ℤ) ({(0 : ℤ)} : Set ℤ) :=
  ⟨by simp, fun _ ⟨a, ha, _, _, h⟩ ↦ h ▸ by simp [Set.mem_singleton_iff.mp ha],
    fun _ ⟨_, _, b, hb, h⟩ ↦ h ▸ by simp [Set.mem_singleton_iff.mp hb]⟩

/-- `{2}` does not lie in the two-sided downsegment below `{1}` in `Set ℤ`. -/
theorem not_isTwoSidedBelow_singleton_two_int :
    ¬ IsTwoSidedBelow ({(1 : ℤ)} : Set ℤ) ({(2 : ℤ)} : Set ℤ) := by simp
end IntPowersetQuantaleWitnesses
end Quantale

section GroupPowersetQuantales
open scoped Pointwise
/-- For any group `G` equipped with `StarMul G` where `star g = g⁻¹`, the powerset `Set G` is an
unconditionally stably Gelfand quantale. -/
theorem Set.isStablyGelfandQuantale_of_star_eq_inv {G : Type*} [Group G] [StarMul G]
    (hstar : ∀ g : G, star g = g⁻¹) : IsStablyGelfandQuantale (Set G) where
  le_mul_star_mul_self A x hx :=
    ⟨x * x⁻¹, ⟨x, hx, x⁻¹, by rw [Set.mem_star, hstar, inv_inv]; exact hx, rfl⟩,
      x, hx, inv_mul_cancel_right x x⟩

/-- For any group `G` equipped with `StarMul G` where `star g = g⁻¹`, the powerset `Set G` is a
conditionally stably Gelfand quantale. -/
theorem Set.isCondStablyGelfand_of_star_eq_inv {G : Type*} [Group G] [StarMul G]
    (hstar : ∀ g : G, star g = g⁻¹) : Quantale.IsCondStablyGelfand (Set G) :=
  have := Set.isStablyGelfandQuantale_of_star_eq_inv hstar
  inferInstance

/-- In `Set G` with `star g = g⁻¹`, a subset `A` is a partial unit iff `A.Subsingleton`. -/
theorem Set.isPartialUnit_iff_subsingleton {G : Type*} [Group G] [StarMul G]
    (hstar : ∀ g : G, star g = g⁻¹) {A : Set G} :
    Quantale.IsPartialUnit A ↔ A.Subsingleton := by
  rw [Quantale.isPartialUnit_iff]
  refine ⟨fun ⟨h1, _⟩ x hx y hy ↦ inv_mul_eq_one.mp <| Set.mem_singleton_iff.mp <| ?_, fun h ↦ ?_⟩
  · rw [Set.singleton_one]
    exact h1 ⟨x⁻¹, by rw [Set.mem_star, hstar, inv_inv]; exact hx, y, hy, rfl⟩
  · rcases h.eq_empty_or_singleton with rfl | ⟨g, rfl⟩
    · simp
    · rw [Set.star_singleton, hstar, Set.singleton_mul_singleton, Set.singleton_mul_singleton,
        inv_mul_cancel, mul_inv_cancel, Set.singleton_one]
      exact ⟨le_rfl, le_rfl⟩

/-- In `Set G` with `star g = g⁻¹`, the partial units are precisely `∅` and the singletons `{g}`. -/
theorem Set.isPartialUnit_iff_eq_empty_or_singleton {G : Type*} [Group G] [StarMul G]
    (hstar : ∀ g : G, star g = g⁻¹) {A : Set G} :
    Quantale.IsPartialUnit A ↔ A = ∅ ∨ ∃ g : G, A = {g} :=
  (Set.isPartialUnit_iff_subsingleton hstar).trans
    ⟨Set.Subsingleton.eq_empty_or_singleton,
      fun h ↦ h.elim (fun e ↦ e ▸ Set.subsingleton_empty)
        fun ⟨_, e⟩ ↦ e ▸ Set.subsingleton_singleton⟩

/-- Inverse anti-automorphism `g ↦ g⁻¹` as a `StarMul` structure on any group `G`. -/
@[instance_reducible]
def Group.starMulInv (G : Type*) [Group G] : StarMul G :=
  { star := Inv.inv, star_involutive := inv_inv, star_mul := mul_inv_rev }

section LocalGroupStarMulInv
attribute [local instance] Group.starMulInv

/-- Equipped with `Group.starMulInv` and `Pointwise`, `Set G` is an unconditionally stably Gelfand
quantale for every group `G`. -/
theorem Group.isStablyGelfandQuantale_set (G : Type*) [Group G] :
    IsStablyGelfandQuantale (Set G) :=
  @Set.isStablyGelfandQuantale_of_star_eq_inv G _ (Group.starMulInv G) fun _ ↦ rfl

/-- Equipped with `Group.starMulInv` and `Pointwise`, `Set G` is a conditionally stably Gelfand
quantale for every group `G`. -/
theorem Group.isCondStablyGelfand_set (G : Type*) [Group G] :
    Quantale.IsCondStablyGelfand (Set G) :=
  @Set.isCondStablyGelfand_of_star_eq_inv G _ (Group.starMulInv G) fun _ ↦ rfl

/-- Equipped with `Group.starMulInv` and `Pointwise`, the partial units of `Set G` are `∅` and the
singletons `{g}`. -/
theorem Group.isPartialUnit_set_iff_eq_empty_or_singleton {G : Type*} [Group G] {A : Set G} :
    Quantale.IsPartialUnit A ↔ A = ∅ ∨ ∃ g : G, A = {g} :=
  @Set.isPartialUnit_iff_eq_empty_or_singleton G _ (Group.starMulInv G) (fun _ ↦ rfl) A
end LocalGroupStarMulInv
end GroupPowersetQuantales
