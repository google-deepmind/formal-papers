module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NormNum.Inv

/-!
# Scalar Functoriality, Diagonal Invertibility, Convex Localization, and Unbounded Möbius Transforms

This module develops four pillars of Rota's incidence-algebra calculus and Möbius inversion on
locally finite partial orders, building on `Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`
and `TauCeti.Combinatorics.Enumerative.IncidenceAlgebra`:

- **Scalar functoriality and universal integer Möbius coefficients**: entrywise pushforward
  `IncidenceAlgebra.mapRingHom` along `φ : 𝕜 →+* 𝕝`, preserving `1`, `IncidenceAlgebra.zeta`, and
  `IncidenceAlgebra.mu`, yielding `(IncidenceAlgebra.mu ℤ a b : 𝕜) = IncidenceAlgebra.mu 𝕜 a b`
  via `TauCeti`'s `IncidenceAlgebra.map_mu`.
- **Diagonal-unit invertibility in `IncidenceAlgebra 𝕜 α`**: recursive two-sided inverse
  `IncidenceAlgebra.diagInv`, left and right interval recurrences, explicit unit constructors
  `IncidenceAlgebra.unitOfDiag` and `IncidenceAlgebra.zetaUnit`, and the invertibility criterion
  `IsUnit f ↔ ∀ a : α, IsUnit (f a a)` (`IncidenceAlgebra.isUnit_iff_forall_isUnit_diag`).
- **Convex subposet restriction**: bundled unital ring homomorphism
  `IncidenceAlgebra.restrictOrdConnectedRingHom` onto `U : Set α` (`U.OrdConnected`), preserving
  `1`, `IncidenceAlgebra.zeta`, and `IncidenceAlgebra.mu` (via `TauCeti`'s
  `IncidenceAlgebra.mu_subtype`).
- **Unbounded ray, closed-interval, linear-isomorphism, and multiplicative Möbius inversion**:
  mutually inverse ray transforms (`Order.zetaLowerTransform`, `Order.moebiusLowerTransform`,
  `Order.zetaUpperTransform`, `Order.moebiusUpperTransform`) without `OrderBot` or `OrderTop`,
  bundled additive and `R`-linear automorphisms (`Order.zetaLowerAddEquiv`,
  `Order.zetaLowerLinearEquiv`, `Order.zetaUpperAddEquiv`, `Order.zetaUpperLinearEquiv`), and
  additive and multiplicative ray and closed-interval Möbius inversion equivalences.

## Main declarations

- `IncidenceAlgebra.mapRingHom`, `IncidenceAlgebra.mapRingHom_mu`, `IncidenceAlgebra.intCast_mu`.
- `IncidenceAlgebra.evalDiagRingHom`, `IncidenceAlgebra.diagInv`,
  `IncidenceAlgebra.isUnit_iff_forall_isUnit_diag`, `IncidenceAlgebra.unitOfDiag`,
  `IncidenceAlgebra.zetaUnit`.
- `IncidenceAlgebra.restrictOrdConnectedRingHom`,
  `IncidenceAlgebra.restrictOrdConnectedRingHom_mu`.
- `Order.zetaLowerTransform`, `Order.moebiusLowerTransform`, `Order.zetaLowerAddEquiv`,
  `Order.zetaLowerLinearEquiv`, `Order.zetaUpperTransform`, `Order.moebiusUpperTransform`,
  `Order.zetaUpperAddEquiv`, `Order.zetaUpperLinearEquiv`.
- `IncidenceAlgebra.moebius_inversion_bot_iff`, `IncidenceAlgebra.prod_moebius_inversion_bot_iff`,
  `IncidenceAlgebra.moebius_inversion_top_iff`, `IncidenceAlgebra.prod_moebius_inversion_top_iff`,
  `IncidenceAlgebra.moebius_inversion_Icc_left_iff`,
  `IncidenceAlgebra.moebius_inversion_Icc_right_iff`.
-/

@[expose] public section

open Finset OrderDual

/-! ### 1. Scalar pushforward and universal integer Möbius coefficients -/

namespace IncidenceAlgebra

section ScalarSemiring
variable {α 𝕜 𝕝 𝕞 : Type*} [Preorder α] [LocallyFiniteOrder α] [DecidableEq α]
  [Semiring 𝕜] [Semiring 𝕝] [Semiring 𝕞]

/-- Entrywise pushforward of incidence-algebra elements along `φ : 𝕜 →+* 𝕝`. -/
def mapRingHom (φ : 𝕜 →+* 𝕝) : IncidenceAlgebra 𝕜 α →+* IncidenceAlgebra 𝕝 α where
  toFun f :=
    ⟨fun a b ↦ φ (f a b), fun a b hab ↦ by rw [apply_eq_zero_of_not_le hab, map_zero]⟩
  map_one' := by ext a b; simp only [coe_mk, one_apply]; split_ifs <;> simp
  map_mul' f g := by ext a b; simp [mul_apply, map_sum]
  map_zero' := by ext a b; simp
  map_add' f g := by ext a b; simp [add_apply]

/-- Function-level unfolding of `IncidenceAlgebra.mapRingHom`. -/
theorem mapRingHom_def (φ : 𝕜 →+* 𝕝) (f : IncidenceAlgebra 𝕜 α) :
    ⇑(mapRingHom φ f) = fun a b ↦ φ (f a b) := rfl

/-- Pointwise evaluation of `IncidenceAlgebra.mapRingHom`. -/
@[simp, grind =]
theorem mapRingHom_apply (φ : 𝕜 →+* 𝕝) (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    mapRingHom φ f a b = φ (f a b) := rfl

/-- Pushing forward along the identity ring homomorphism is the identity on
`IncidenceAlgebra 𝕜 α`. -/
@[simp]
theorem mapRingHom_id : mapRingHom (RingHom.id 𝕜) = RingHom.id (IncidenceAlgebra 𝕜 α) := by
  ext f a b; rfl

/-- Covariant composition law `(ψ.comp φ)_* = ψ_* ∘ φ_*` for `IncidenceAlgebra.mapRingHom`. -/
theorem mapRingHom_comp (ψ : 𝕝 →+* 𝕞) (φ : 𝕜 →+* 𝕝) :
    mapRingHom (ψ.comp φ) = (mapRingHom (α := α) ψ).comp (mapRingHom (α := α) φ) := by
  ext f a b; rfl

/-- Scalar pushforward preserves the identity element `1` of the incidence algebra. -/
@[simp]
theorem mapRingHom_one (φ : 𝕜 →+* 𝕝) : mapRingHom φ (1 : IncidenceAlgebra 𝕜 α) = 1 :=
  map_one (mapRingHom φ)

/-- Scalar pushforward preserves the zeta element `IncidenceAlgebra.zeta`. -/
@[simp]
theorem mapRingHom_zeta [DecidableLE α] (φ : 𝕜 →+* 𝕝) :
    mapRingHom φ (zeta 𝕜 : IncidenceAlgebra 𝕜 α) = zeta 𝕝 := by
  ext a b hab; simp [hab]

end ScalarSemiring

section ScalarRing
variable {α 𝕜 𝕝 : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Ring 𝕜] [Ring 𝕝]

/-- Scalar pushforward along any unital ring homomorphism preserves `IncidenceAlgebra.mu`. -/
@[simp]
theorem mapRingHom_mu (φ : 𝕜 →+* 𝕝) : mapRingHom φ (mu 𝕜 : IncidenceAlgebra 𝕜 α) = mu 𝕝 := by
  ext a b _
  exact map_mu φ (map_one φ) a b

/-- Every Möbius entry `mu 𝕜 a b` over an associative unital ring `𝕜` is the canonical integer cast
of the universal integer Möbius entry `mu ℤ a b`. -/
@[simp, norm_cast]
theorem intCast_mu (a b : α) : (mu ℤ a b : 𝕜) = mu 𝕜 a b :=
  map_mu (Int.castRingHom 𝕜) (map_one _) a b

end ScalarRing

/-! ### 2. Diagonal-unit invertibility in `IncidenceAlgebra 𝕜 α` -/

section DiagEval
variable {α 𝕜 : Type*} [PartialOrder α] [LocallyFiniteOrder α]

/-- On a locally finite partial order, evaluating an incidence-algebra convolution product on the
diagonal reduces to multiplying the diagonal entries. -/
theorem mul_apply_self [AddCommMonoid 𝕜] [Mul 𝕜] (f g : IncidenceAlgebra 𝕜 α) (a : α) :
    (f * g) a a = f a a * g a a := by
  rw [mul_apply, Icc_self, sum_singleton]

section Semiring
variable [DecidableEq α] [Semiring 𝕜]

/-- Diagonal evaluation `f ↦ f a a` at `a : α` as a unital ring homomorphism
`IncidenceAlgebra 𝕜 α →+* 𝕜`. -/
def evalDiagRingHom (a : α) : IncidenceAlgebra 𝕜 α →+* 𝕜 where
  toFun f := f a a
  map_one' := by simp
  map_mul' f g := mul_apply_self f g a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Function-level unfolding of `IncidenceAlgebra.evalDiagRingHom`. -/
theorem evalDiagRingHom_def (a : α) : ⇑(evalDiagRingHom (𝕜 := 𝕜) a) = fun f ↦ f a a := rfl

/-- Pointwise evaluation of `IncidenceAlgebra.evalDiagRingHom`. -/
@[simp, grind =]
theorem evalDiagRingHom_apply (a : α) (f : IncidenceAlgebra 𝕜 α) :
    evalDiagRingHom a f = f a a := rfl

/-- Right inverse equation on the diagonal for a unit of `IncidenceAlgebra 𝕜 α`. -/
@[simp]
theorem units_mul_inv_apply_self (u : (IncidenceAlgebra 𝕜 α)ˣ) (a : α) :
    (u : IncidenceAlgebra 𝕜 α) a a * (↑u⁻¹ : IncidenceAlgebra 𝕜 α) a a = 1 := by
  rw [← mul_apply_self, Units.mul_inv, one_apply, ite_eq_left rfl]

/-- Left inverse equation on the diagonal for a unit of `IncidenceAlgebra 𝕜 α`. -/
@[simp]
theorem units_inv_mul_apply_self (u : (IncidenceAlgebra 𝕜 α)ˣ) (a : α) :
    (↑u⁻¹ : IncidenceAlgebra 𝕜 α) a a * (u : IncidenceAlgebra 𝕜 α) a a = 1 := by
  rw [← mul_apply_self, Units.inv_mul, one_apply, ite_eq_left rfl]

/-- Every diagonal entry `f a a` of a two-sided unit `f` in `IncidenceAlgebra 𝕜 α` is a two-sided
unit in `𝕜`. -/
theorem isUnit_apply_self_of_isUnit {f : IncidenceAlgebra 𝕜 α} (hf : IsUnit f) (a : α) :
    IsUnit (f a a) :=
  hf.map (evalDiagRingHom a)

end Semiring
end DiagEval

section DiagInvPreorder
variable {α 𝕜 : Type*} [Preorder α] [LocallyFiniteOrder α] [DecidableEq α] [Ring 𝕜]

/-- Recursive convolution-inverse candidate for `f : IncidenceAlgebra 𝕜 α`, taking the value
`Ring.inverse (f a a)` on the diagonal and defined off the diagonal by the left interval recurrence
`-(∑ x ∈ Ico a b, diagInv f a x * f x b) * Ring.inverse (f b b)`. -/
noncomputable def diagInv (f : IncidenceAlgebra 𝕜 α) : IncidenceAlgebra 𝕜 α where
  toFun a :=
    WellFounded.fix (measure fun b : α ↦ #(Icc a b)).wf fun b rec ↦
      if a = b then Ring.inverse (f a a)
      else
        -(∑ x ∈ (Ico a b).attach,
            rec x.val (card_lt_card (Icc_ssubset_Icc_right
              ((mem_Ico.1 x.property).1.trans (mem_Ico.1 x.property).2.le) le_rfl
                (mem_Ico.1 x.property).2)) *
              f x.val b) *
          Ring.inverse (f b b)
  eq_zero_of_not_le' a b hab := by
    rw [WellFounded.fix_eq, ite_eq_right fun h : a = b ↦ hab h.le,
      sum_eq_zero fun x _ ↦ (hab ((mem_Ico.1 x.property).1.trans (mem_Ico.1 x.property).2.le)).elim,
      neg_zero, zero_mul]

/-- Recursive unfolding formula for `IncidenceAlgebra.diagInv`. -/
theorem diagInv_def (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    diagInv f a b =
      if a = b then Ring.inverse (f a a)
      else -(∑ x ∈ Ico a b, diagInv f a x * f x b) * Ring.inverse (f b b) := by
  dsimp only [diagInv, coe_mk]; rw [WellFounded.fix_eq]
  split_ifs
  · rfl
  · congr 2; exact sum_attach (Ico a b) fun x ↦ diagInv f a x * f x b

/-- Diagonal value of `IncidenceAlgebra.diagInv`: `diagInv f a a = Ring.inverse (f a a)`. -/
@[simp, grind =]
theorem diagInv_self (f : IncidenceAlgebra 𝕜 α) (a : α) :
    diagInv f a a = Ring.inverse (f a a) := by
  rw [diagInv_def, ite_eq_left rfl]

/-- When `f a a` is a unit in `𝕜`, `diagInv f a a` equals the inverse of that unit. -/
theorem diagInv_self_of_isUnit {f : IncidenceAlgebra 𝕜 α} {a : α} (ha : IsUnit (f a a)) :
    diagInv f a a = ↑ha.unit⁻¹ := by
  rw [diagInv_self, ← congrArg Ring.inverse ha.unit_spec, Ring.inverse_unit]

/-- Left off-diagonal recurrence for `IncidenceAlgebra.diagInv`. -/
theorem diagInv_eq_neg_sum_Ico_mul_of_ne (f : IncidenceAlgebra 𝕜 α) {a b : α} (hab : a ≠ b) :
    diagInv f a b = -(∑ x ∈ Ico a b, diagInv f a x * f x b) * Ring.inverse (f b b) := by
  rw [diagInv_def, ite_eq_right hab]

private noncomputable def diagInvRight (f : IncidenceAlgebra 𝕜 α) : IncidenceAlgebra 𝕜 α where
  toFun a b :=
    WellFounded.fix (measure fun y : α ↦ #(Icc y b)).wf (fun y rec ↦
      if y = b then Ring.inverse (f y y)
      else
        -(Ring.inverse (f y y) *
          ∑ x ∈ (Ioc y b).attach,
            f y x.val * rec x.val (card_lt_card (Icc_ssubset_Icc_left
              ((mem_Ioc.1 x.property).1.le.trans (mem_Ioc.1 x.property).2)
                (mem_Ioc.1 x.property).1 le_rfl)))) a
  eq_zero_of_not_le' a b hab := by
    rw [WellFounded.fix_eq, ite_eq_right fun h : a = b ↦ hab h.le,
      sum_eq_zero fun x _ ↦ (hab ((mem_Ioc.1 x.property).1.le.trans (mem_Ioc.1 x.property).2)).elim,
      mul_zero, neg_zero]

private theorem diagInvRight_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    diagInvRight f a b =
      if a = b then Ring.inverse (f a a)
      else -(Ring.inverse (f a a) * ∑ x ∈ Ioc a b, f a x * diagInvRight f x b) := by
  dsimp only [diagInvRight, coe_mk]; rw [WellFounded.fix_eq]
  split_ifs
  · rfl
  · congr 2; exact sum_attach (Ioc a b) fun x ↦ f a x * diagInvRight f x b

end DiagInvPreorder

section DiagInvPartialOrder
variable {α 𝕜 : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Ring 𝕜]

/-- Left inverse identity `diagInv f * f = 1` whenever every diagonal entry `f a a` is a unit. -/
theorem diagInv_mul {f : IncidenceAlgebra 𝕜 α} (hf : ∀ a : α, IsUnit (f a a)) :
    diagInv f * f = 1 := by
  ext a b hab
  obtain rfl | hne := eq_or_ne a b
  · rw [mul_apply_self, diagInv_self, Ring.inverse_mul_cancel _ (hf a), one_apply, ite_eq_left rfl]
  · rw [mul_apply, one_apply, ite_eq_right hne, Icc_eq_cons_Ico hab, sum_cons,
      diagInv_eq_neg_sum_Ico_mul_of_ne f hne, mul_assoc,
      Ring.inverse_mul_cancel _ (hf b), mul_one, neg_add_cancel]

private theorem mul_diagInvRight {f : IncidenceAlgebra 𝕜 α} (hf : ∀ a : α, IsUnit (f a a)) :
    f * diagInvRight f = 1 := by
  ext a b hab
  obtain rfl | hne := eq_or_ne a b
  · rw [mul_apply_self, diagInvRight_apply, ite_eq_left rfl,
      Ring.mul_inverse_cancel _ (hf a), one_apply, ite_eq_left rfl]
  · rw [mul_apply, one_apply, ite_eq_right hne, Icc_eq_cons_Ioc hab, sum_cons,
      diagInvRight_apply, ite_eq_right hne, mul_neg, ← mul_assoc,
      Ring.mul_inverse_cancel _ (hf a), one_mul, neg_add_cancel]

private theorem diagInv_eq_diagInvRight {f : IncidenceAlgebra 𝕜 α}
    (hf : ∀ a : α, IsUnit (f a a)) : diagInv f = diagInvRight f :=
  left_inv_eq_right_inv (diagInv_mul hf) (mul_diagInvRight hf)

/-- Right inverse identity `f * diagInv f = 1` whenever every diagonal entry `f a a` is a unit. -/
theorem mul_diagInv {f : IncidenceAlgebra 𝕜 α} (hf : ∀ a : α, IsUnit (f a a)) :
    f * diagInv f = 1 := by
  rw [diagInv_eq_diagInvRight hf]; exact mul_diagInvRight hf

/-- Right off-diagonal interval recurrence for `IncidenceAlgebra.diagInv` when every diagonal entry
`f a a` is a unit in `𝕜`. -/
theorem diagInv_eq_neg_mul_sum_Ioc_of_ne {f : IncidenceAlgebra 𝕜 α}
    (hf : ∀ a : α, IsUnit (f a a)) {a b : α} (hab : a ≠ b) :
    diagInv f a b = -(Ring.inverse (f a a) * ∑ x ∈ Ioc a b, f a x * diagInv f x b) := by
  have heq := diagInv_eq_diagInvRight hf
  simpa only [← heq] using (diagInvRight_apply f a b).trans (ite_eq_right hab)

/-- Explicit two-sided unit of `IncidenceAlgebra 𝕜 α` constructed from `f` and proofs that every
diagonal entry `f a a` is a unit in `𝕜`. -/
noncomputable def unitOfDiag {f : IncidenceAlgebra 𝕜 α} (hf : ∀ a : α, IsUnit (f a a)) :
    (IncidenceAlgebra 𝕜 α)ˣ where
  val := f
  inv := diagInv f
  val_inv := mul_diagInv hf
  inv_val := diagInv_mul hf

/-- Definitional unfolding of `IncidenceAlgebra.unitOfDiag`. -/
theorem unitOfDiag_def {f : IncidenceAlgebra 𝕜 α} (hf : ∀ a : α, IsUnit (f a a)) :
    unitOfDiag hf = ⟨f, diagInv f, mul_diagInv hf, diagInv_mul hf⟩ := rfl

/-- Underlying incidence-algebra element of `IncidenceAlgebra.unitOfDiag`. -/
@[simp, grind =]
theorem coe_unitOfDiag {f : IncidenceAlgebra 𝕜 α} (hf : ∀ a : α, IsUnit (f a a)) :
    (unitOfDiag hf : IncidenceAlgebra 𝕜 α) = f := rfl

/-- Inverse incidence-algebra element of `IncidenceAlgebra.unitOfDiag`. -/
@[simp, grind =]
theorem coe_unitOfDiag_inv {f : IncidenceAlgebra 𝕜 α} (hf : ∀ a : α, IsUnit (f a a)) :
    (↑(unitOfDiag hf)⁻¹ : IncidenceAlgebra 𝕜 α) = diagInv f := rfl

/-- **Diagonal-unit invertibility theorem**: an element `f : IncidenceAlgebra 𝕜 α` over a locally
finite partial order and associative unital ring is a two-sided unit if and only if every diagonal
entry `f a a` is a two-sided unit in `𝕜`. -/
theorem isUnit_iff_forall_isUnit_diag {f : IncidenceAlgebra 𝕜 α} :
    IsUnit f ↔ ∀ a : α, IsUnit (f a a) :=
  ⟨isUnit_apply_self_of_isUnit, fun hf ↦ (unitOfDiag hf).isUnit⟩

/-- The recursive inverse `diagInv` of `zeta 𝕜` coincides with the Möbius element `mu 𝕜`. -/
@[simp]
theorem diagInv_zeta [DecidableLE α] : diagInv (zeta 𝕜 : IncidenceAlgebra 𝕜 α) = mu 𝕜 := by
  have hz : ∀ a : α, IsUnit ((zeta 𝕜 : IncidenceAlgebra 𝕜 α) a a) := fun a ↦ by
    rw [zeta_of_le le_rfl]; exact isUnit_one
  exact left_inv_eq_right_inv (diagInv_mul hz) zeta_mul_mu

/-- The zeta function `zeta 𝕜` bundled as an explicit computable unit of `IncidenceAlgebra 𝕜 α`
with inverse `mu 𝕜`. -/
def zetaUnit [DecidableLE α] : (IncidenceAlgebra 𝕜 α)ˣ where
  val := zeta 𝕜
  inv := mu 𝕜
  val_inv := zeta_mul_mu
  inv_val := mu_mul_zeta 𝕜 α

/-- Definitional unfolding of `IncidenceAlgebra.zetaUnit`. -/
theorem zetaUnit_def [DecidableLE α] :
    (zetaUnit : (IncidenceAlgebra 𝕜 α)ˣ) = ⟨zeta 𝕜, mu 𝕜, zeta_mul_mu, mu_mul_zeta 𝕜 α⟩ := rfl

/-- Underlying incidence-algebra element of `IncidenceAlgebra.zetaUnit`. -/
@[simp, grind =]
theorem coe_zetaUnit [DecidableLE α] :
    ((zetaUnit : (IncidenceAlgebra 𝕜 α)ˣ) : IncidenceAlgebra 𝕜 α) = zeta 𝕜 := rfl

/-- Inverse incidence-algebra element of `IncidenceAlgebra.zetaUnit`. -/
@[simp, grind =]
theorem coe_zetaUnit_inv [DecidableLE α] :
    (↑(zetaUnit : (IncidenceAlgebra 𝕜 α)ˣ)⁻¹ : IncidenceAlgebra 𝕜 α) = mu 𝕜 := rfl

end DiagInvPartialOrder

/-! ### 3. Convex subposet (`Set.OrdConnected`) restriction and Möbius localization -/

section RestrictSemiring
variable {α 𝕜 : Type*} [Preorder α] [LocallyFiniteOrder α] [DecidableEq α] [Semiring 𝕜]
  {U : Set α} [DecidablePred (· ∈ U)]

/-- Restriction of incidence-algebra elements from a locally finite preorder `α` to an order-convex
subset `U : Set α` (`U.OrdConnected`) as a bundled unital ring homomorphism. -/
def restrictOrdConnectedRingHom (hU : U.OrdConnected) :
    IncidenceAlgebra 𝕜 α →+* IncidenceAlgebra 𝕜 U where
  toFun f :=
    ⟨fun x y ↦ f x.val y.val, fun x y hxy ↦ apply_eq_zero_of_not_le (a := x.val) (b := y.val) hxy f⟩
  map_one' := by ext x y; simp only [coe_mk, one_apply, Subtype.ext_iff]
  map_mul' f g := by
    ext x y; simp only [coe_mk, mul_apply]
    have hmap : (Icc x y).map (Function.Embedding.subtype (· ∈ U)) = Icc x.val y.val :=
      Finset.map_subtype_embedding_Icc (· ∈ U) x y fun _ _ _ haz hzb ha hb ↦
        hU.out ha hb ⟨haz, hzb⟩
    rw [← hmap, sum_map]; rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Function-level unfolding of `IncidenceAlgebra.restrictOrdConnectedRingHom`. -/
theorem restrictOrdConnectedRingHom_def (hU : U.OrdConnected) (f : IncidenceAlgebra 𝕜 α) :
    ⇑(restrictOrdConnectedRingHom hU f) = fun x y : U ↦ f x.val y.val := rfl

/-- Pointwise evaluation of `IncidenceAlgebra.restrictOrdConnectedRingHom`. -/
@[simp, grind =]
theorem restrictOrdConnectedRingHom_apply (hU : U.OrdConnected) (f : IncidenceAlgebra 𝕜 α)
    (x y : U) : restrictOrdConnectedRingHom hU f x y = f x.val y.val := rfl

/-- Restriction to an order-convex subset preserves the identity element `1`. -/
@[simp]
theorem restrictOrdConnectedRingHom_one (hU : U.OrdConnected) :
    restrictOrdConnectedRingHom hU (1 : IncidenceAlgebra 𝕜 α) = 1 :=
  map_one (restrictOrdConnectedRingHom hU)

/-- Restriction to an order-convex subset preserves `IncidenceAlgebra.zeta`. -/
@[simp]
theorem restrictOrdConnectedRingHom_zeta [DecidableLE α] (hU : U.OrdConnected) :
    restrictOrdConnectedRingHom hU (zeta 𝕜 : IncidenceAlgebra 𝕜 α) = zeta 𝕜 := by
  ext x y hxy; have hxy' : x.val ≤ y.val := hxy; simp [hxy, hxy']

end RestrictSemiring

/-- Restriction to an order-convex subset preserves the Möbius element `IncidenceAlgebra.mu`. -/
@[simp]
theorem restrictOrdConnectedRingHom_mu {α 𝕜 : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [Ring 𝕜] {U : Set α} [DecidablePred (· ∈ U)] (hU : U.OrdConnected) :
    restrictOrdConnectedRingHom hU (mu 𝕜 : IncidenceAlgebra 𝕜 α) = mu 𝕜 := by
  have := hU
  ext x y _
  rw [restrictOrdConnectedRingHom_apply, mu_subtype]

end IncidenceAlgebra

/-! ### 4. Unbounded ray, closed-interval, and multiplicative Möbius inversion -/

namespace Order

section LowerRayDefs

/-- The lower-ray zeta transform `(Z_≤ f)(x) = ∑ y ∈ Iic x, f y` on an order with locally finite
principal lower sets (`LocallyFiniteOrderBot α`), requiring no global bottom element. -/
def zetaLowerTransform {α M : Type*} [Preorder α] [LocallyFiniteOrderBot α] [AddCommMonoid M]
    (f : α → M) (x : α) : M :=
  ∑ y ∈ Iic x, f y

/-- Function-level unfolding of `Order.zetaLowerTransform`. -/
theorem zetaLowerTransform_def {α M : Type*} [Preorder α] [LocallyFiniteOrderBot α]
    [AddCommMonoid M] (f : α → M) : zetaLowerTransform f = fun x ↦ ∑ y ∈ Iic x, f y := rfl

/-- Pointwise evaluation of `Order.zetaLowerTransform`. -/
@[simp, grind =]
theorem zetaLowerTransform_apply {α M : Type*} [Preorder α] [LocallyFiniteOrderBot α]
    [AddCommMonoid M] (f : α → M) (x : α) : zetaLowerTransform f x = ∑ y ∈ Iic x, f y := rfl

/-- The lower-ray Möbius transform `(M_≤ g)(x) = ∑ y ∈ Iic x, mu ℤ y x • g y` valued in an
additive commutative group `M` on an order with locally finite principal lower sets. -/
def moebiusLowerTransform {α M : Type*} [Preorder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderBot α] [DecidableEq α] [AddCommGroup M] (g : α → M) (x : α) : M :=
  ∑ y ∈ Iic x, IncidenceAlgebra.mu ℤ y x • g y

/-- Function-level unfolding of `Order.moebiusLowerTransform`. -/
theorem moebiusLowerTransform_def {α M : Type*} [Preorder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderBot α] [DecidableEq α] [AddCommGroup M] (g : α → M) :
    moebiusLowerTransform g = fun x ↦ ∑ y ∈ Iic x, IncidenceAlgebra.mu ℤ y x • g y := rfl

/-- Pointwise evaluation of `Order.moebiusLowerTransform`. -/
@[simp, grind =]
theorem moebiusLowerTransform_apply {α M : Type*} [Preorder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderBot α] [DecidableEq α] [AddCommGroup M] (g : α → M) (x : α) :
    moebiusLowerTransform g x = ∑ y ∈ Iic x, IncidenceAlgebra.mu ℤ y x • g y := rfl

end LowerRayDefs

section LowerRayEquiv
variable {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α] [LocallyFiniteOrderBot α]
  [DecidableEq α] [AddCommGroup M]

/-- Applying `Order.moebiusLowerTransform` to `Order.zetaLowerTransform f` recovers `f`. -/
@[simp]
theorem moebiusLowerTransform_zetaLowerTransform (f : α → M) :
    moebiusLowerTransform (zetaLowerTransform f) = f := by
  ext x; simp only [moebiusLowerTransform_apply, zetaLowerTransform_apply, smul_sum]
  rw [sum_comm' (t' := Iic x) (s' := fun z ↦ Icc z x) fun y z ↦ by
    simp only [mem_Iic, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h ↦ ⟨h.1.2, h.1.1⟩⟩]
  simp [← sum_smul, IncidenceAlgebra.sum_Icc_mu_left]

/-- Applying `Order.zetaLowerTransform` to `Order.moebiusLowerTransform g` recovers `g`. -/
@[simp]
theorem zetaLowerTransform_moebiusLowerTransform (g : α → M) :
    zetaLowerTransform (moebiusLowerTransform g) = g := by
  ext x; simp only [zetaLowerTransform_apply, moebiusLowerTransform_apply]
  rw [sum_comm' (t' := Iic x) (s' := fun z ↦ Icc z x) fun y z ↦ by
    simp only [mem_Iic, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h ↦ ⟨h.1.2, h.1.1⟩⟩]
  simp [← sum_smul, IncidenceAlgebra.sum_Icc_mu_right]

/-- The lower-ray zeta and Möbius transforms bundled as an additive group automorphism of
`α → M`. -/
def zetaLowerAddEquiv : (α → M) ≃+ (α → M) where
  toFun := zetaLowerTransform
  invFun := moebiusLowerTransform
  left_inv := moebiusLowerTransform_zetaLowerTransform
  right_inv := zetaLowerTransform_moebiusLowerTransform
  map_add' f₁ f₂ := by ext x; simp [sum_add_distrib]

/-- Function-level unfolding of `Order.zetaLowerAddEquiv`. -/
theorem zetaLowerAddEquiv_def :
    ⇑(zetaLowerAddEquiv : (α → M) ≃+ (α → M)) = zetaLowerTransform := rfl

/-- Forward application of `Order.zetaLowerAddEquiv`. -/
@[simp, grind =]
theorem zetaLowerAddEquiv_apply (f : α → M) : zetaLowerAddEquiv f = zetaLowerTransform f := rfl

/-- Inverse application of `Order.zetaLowerAddEquiv`. -/
@[simp, grind =]
theorem zetaLowerAddEquiv_symm_apply (g : α → M) :
    zetaLowerAddEquiv.symm g = moebiusLowerTransform g := rfl

end LowerRayEquiv

section LowerRayLinearEquiv

/-- The lower-ray zeta and Möbius transforms bundled as an `R`-linear automorphism of `α → M`. -/
def zetaLowerLinearEquiv (R : Type*) {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderBot α] [DecidableEq α] [Semiring R] [AddCommGroup M] [Module R M] :
    (α → M) ≃ₗ[R] (α → M) where
  toFun := zetaLowerTransform
  invFun := moebiusLowerTransform
  left_inv := moebiusLowerTransform_zetaLowerTransform
  right_inv := zetaLowerTransform_moebiusLowerTransform
  map_add' f₁ f₂ := by ext x; simp [sum_add_distrib]
  map_smul' r f := by ext x; simp [smul_sum]

/-- Function-level unfolding of `Order.zetaLowerLinearEquiv`. -/
theorem zetaLowerLinearEquiv_def (R : Type*) {α M : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [DecidableEq α] [Semiring R]
    [AddCommGroup M] [Module R M] :
    ⇑(zetaLowerLinearEquiv R : (α → M) ≃ₗ[R] (α → M)) = zetaLowerTransform := rfl

/-- Forward application of `Order.zetaLowerLinearEquiv`. -/
@[simp, grind =]
theorem zetaLowerLinearEquiv_apply (R : Type*) {α M : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [DecidableEq α] [Semiring R]
    [AddCommGroup M] [Module R M] (f : α → M) :
    zetaLowerLinearEquiv R f = zetaLowerTransform f := rfl

/-- Inverse application of `Order.zetaLowerLinearEquiv`. -/
@[simp, grind =]
theorem zetaLowerLinearEquiv_symm_apply (R : Type*) {α M : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [DecidableEq α] [Semiring R]
    [AddCommGroup M] [Module R M] (g : α → M) :
    (zetaLowerLinearEquiv R).symm g = moebiusLowerTransform g := rfl

end LowerRayLinearEquiv

section UpperRayDefs

/-- The upper-ray zeta transform `(Z_≥ f)(x) = ∑ y ∈ Ici x, f y` on an order with locally finite
principal upper sets (`LocallyFiniteOrderTop α`), requiring no global top element. -/
def zetaUpperTransform {α M : Type*} [Preorder α] [LocallyFiniteOrderTop α] [AddCommMonoid M]
    (f : α → M) (x : α) : M :=
  ∑ y ∈ Ici x, f y

/-- Function-level unfolding of `Order.zetaUpperTransform`. -/
theorem zetaUpperTransform_def {α M : Type*} [Preorder α] [LocallyFiniteOrderTop α]
    [AddCommMonoid M] (f : α → M) : zetaUpperTransform f = fun x ↦ ∑ y ∈ Ici x, f y := rfl

/-- Pointwise evaluation of `Order.zetaUpperTransform`. -/
@[simp, grind =]
theorem zetaUpperTransform_apply {α M : Type*} [Preorder α] [LocallyFiniteOrderTop α]
    [AddCommMonoid M] (f : α → M) (x : α) : zetaUpperTransform f x = ∑ y ∈ Ici x, f y := rfl

private theorem zetaLower_dual_eq {α M : Type*} [Preorder α] [LocallyFiniteOrderTop α]
    [AddCommMonoid M] (f : α → M) (x : α) :
    zetaLowerTransform (fun y : αᵒᵈ ↦ f (ofDual y)) (toDual x) = zetaUpperTransform f x := by
  simp [zetaLowerTransform_apply, zetaUpperTransform_apply, Iic_toDual]

/-- The upper-ray Möbius transform `(M_≥ g)(x) = ∑ y ∈ Ici x, mu ℤ x y • g y` valued in an
additive commutative group `M` on an order with locally finite principal upper sets. -/
def moebiusUpperTransform {α M : Type*} [Preorder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderTop α] [DecidableEq α] [AddCommGroup M] (g : α → M) (x : α) : M :=
  ∑ y ∈ Ici x, IncidenceAlgebra.mu ℤ x y • g y

/-- Function-level unfolding of `Order.moebiusUpperTransform`. -/
theorem moebiusUpperTransform_def {α M : Type*} [Preorder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderTop α] [DecidableEq α] [AddCommGroup M] (g : α → M) :
    moebiusUpperTransform g = fun x ↦ ∑ y ∈ Ici x, IncidenceAlgebra.mu ℤ x y • g y := rfl

/-- Pointwise evaluation of `Order.moebiusUpperTransform`. -/
@[simp, grind =]
theorem moebiusUpperTransform_apply {α M : Type*} [Preorder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderTop α] [DecidableEq α] [AddCommGroup M] (g : α → M) (x : α) :
    moebiusUpperTransform g x = ∑ y ∈ Ici x, IncidenceAlgebra.mu ℤ x y • g y := rfl

end UpperRayDefs

section UpperRayEquiv
variable {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α] [LocallyFiniteOrderTop α]
  [DecidableEq α] [AddCommGroup M]

private theorem moebiusLower_dual_eq (g : α → M) (x : α) :
    moebiusLowerTransform (fun y : αᵒᵈ ↦ g (ofDual y)) (toDual x) = moebiusUpperTransform g x := by
  simp [moebiusLowerTransform_apply, moebiusUpperTransform_apply, Iic_toDual]

/-- Applying `Order.moebiusUpperTransform` to `Order.zetaUpperTransform f` recovers `f`. -/
@[simp]
theorem moebiusUpperTransform_zetaUpperTransform (f : α → M) :
    moebiusUpperTransform (zetaUpperTransform f) = f := by
  ext x
  have h := congr_fun (moebiusLowerTransform_zetaLowerTransform (fun y : αᵒᵈ ↦ f (ofDual y)))
    (toDual x)
  rwa [show (zetaLowerTransform fun y : αᵒᵈ ↦ f (ofDual y)) =
      fun y : αᵒᵈ ↦ zetaUpperTransform f (ofDual y) from
    funext fun y ↦ zetaLower_dual_eq f (ofDual y), moebiusLower_dual_eq] at h

/-- Applying `Order.zetaUpperTransform` to `Order.moebiusUpperTransform g` recovers `g`. -/
@[simp]
theorem zetaUpperTransform_moebiusUpperTransform (g : α → M) :
    zetaUpperTransform (moebiusUpperTransform g) = g := by
  ext x
  have h := congr_fun (zetaLowerTransform_moebiusLowerTransform (fun y : αᵒᵈ ↦ g (ofDual y)))
    (toDual x)
  rwa [show (moebiusLowerTransform fun y : αᵒᵈ ↦ g (ofDual y)) =
      fun y : αᵒᵈ ↦ moebiusUpperTransform g (ofDual y) from
    funext fun y ↦ moebiusLower_dual_eq g (ofDual y), zetaLower_dual_eq] at h

/-- The upper-ray zeta and Möbius transforms bundled as an additive group automorphism of
`α → M`. -/
def zetaUpperAddEquiv : (α → M) ≃+ (α → M) where
  toFun := zetaUpperTransform
  invFun := moebiusUpperTransform
  left_inv := moebiusUpperTransform_zetaUpperTransform
  right_inv := zetaUpperTransform_moebiusUpperTransform
  map_add' f₁ f₂ := by ext x; simp [sum_add_distrib]

/-- Function-level unfolding of `Order.zetaUpperAddEquiv`. -/
theorem zetaUpperAddEquiv_def :
    ⇑(zetaUpperAddEquiv : (α → M) ≃+ (α → M)) = zetaUpperTransform := rfl

/-- Forward application of `Order.zetaUpperAddEquiv`. -/
@[simp, grind =]
theorem zetaUpperAddEquiv_apply (f : α → M) : zetaUpperAddEquiv f = zetaUpperTransform f := rfl

/-- Inverse application of `Order.zetaUpperAddEquiv`. -/
@[simp, grind =]
theorem zetaUpperAddEquiv_symm_apply (g : α → M) :
    zetaUpperAddEquiv.symm g = moebiusUpperTransform g := rfl

end UpperRayEquiv

section UpperRayLinearEquiv

/-- The upper-ray zeta and Möbius transforms bundled as an `R`-linear automorphism of `α → M`. -/
def zetaUpperLinearEquiv (R : Type*) {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderTop α] [DecidableEq α] [Semiring R] [AddCommGroup M] [Module R M] :
    (α → M) ≃ₗ[R] (α → M) where
  toFun := zetaUpperTransform
  invFun := moebiusUpperTransform
  left_inv := moebiusUpperTransform_zetaUpperTransform
  right_inv := zetaUpperTransform_moebiusUpperTransform
  map_add' f₁ f₂ := by ext x; simp [sum_add_distrib]
  map_smul' r f := by ext x; simp [smul_sum]

/-- Function-level unfolding of `Order.zetaUpperLinearEquiv`. -/
theorem zetaUpperLinearEquiv_def (R : Type*) {α M : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderTop α] [DecidableEq α] [Semiring R]
    [AddCommGroup M] [Module R M] :
    ⇑(zetaUpperLinearEquiv R : (α → M) ≃ₗ[R] (α → M)) = zetaUpperTransform := rfl

/-- Forward application of `Order.zetaUpperLinearEquiv`. -/
@[simp, grind =]
theorem zetaUpperLinearEquiv_apply (R : Type*) {α M : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderTop α] [DecidableEq α] [Semiring R]
    [AddCommGroup M] [Module R M] (f : α → M) :
    zetaUpperLinearEquiv R f = zetaUpperTransform f := rfl

/-- Inverse application of `Order.zetaUpperLinearEquiv`. -/
@[simp, grind =]
theorem zetaUpperLinearEquiv_symm_apply (R : Type*) {α M : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderTop α] [DecidableEq α] [Semiring R]
    [AddCommGroup M] [Module R M] (g : α → M) :
    (zetaUpperLinearEquiv R).symm g = moebiusUpperTransform g := rfl

end UpperRayLinearEquiv

end Order

namespace IncidenceAlgebra

section UnboundedAndIntervalInversion
/-- **Unbounded lower-ray Möbius inversion**: on any locally finite partial order with locally
finite principal lower sets (`LocallyFiniteOrderBot α`, without requiring `OrderBot α`) and any
additive commutative group `M`, `g(x) = ∑ y ∈ Iic x, f(y)` holds for all `x` if and only if
`f(x) = ∑ y ∈ Iic x, mu ℤ y x • g(y)` holds for all `x`. -/
theorem moebius_inversion_bot_iff {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderBot α] [DecidableEq α] [AddCommGroup M] {f g : α → M} :
    (∀ x : α, g x = ∑ y ∈ Iic x, f y) ↔
      (∀ x : α, f x = ∑ y ∈ Iic x, mu ℤ y x • g y) := by
  change (∀ x, g x = Order.zetaLowerTransform f x) ↔ (∀ x, f x = Order.moebiusLowerTransform g x)
  simp only [← funext_iff]
  exact ⟨fun h ↦ by rw [h, Order.moebiusLowerTransform_zetaLowerTransform],
    fun h ↦ by rw [h, Order.zetaLowerTransform_moebiusLowerTransform]⟩

/-- **Multiplicative lower-ray Möbius inversion** over any commutative group `G`. -/
theorem prod_moebius_inversion_bot_iff {α G : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderBot α] [DecidableEq α] [CommGroup G] {f g : α → G} :
    (∀ x : α, g x = ∏ y ∈ Iic x, f y) ↔
      (∀ x : α, f x = ∏ y ∈ Iic x, g y ^ mu ℤ y x) := by
  have h := moebius_inversion_bot_iff (M := Additive G)
    (f := fun x ↦ Additive.ofMul (f x)) (g := fun x ↦ Additive.ofMul (g x))
  simpa only [← ofMul_zpow, ← ofMul_prod, Additive.ofMul.injective.eq_iff] using h

/-- **Unbounded upper-ray Möbius inversion**: on any locally finite partial order with locally
finite principal upper sets (`LocallyFiniteOrderTop α`, without requiring `OrderTop α`) and any
additive commutative group `M`, `g(x) = ∑ y ∈ Ici x, f(y)` holds for all `x` if and only if
`f(x) = ∑ y ∈ Ici x, mu ℤ x y • g(y)` holds for all `x`. -/
theorem moebius_inversion_top_iff {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderTop α] [DecidableEq α] [AddCommGroup M] {f g : α → M} :
    (∀ x : α, g x = ∑ y ∈ Ici x, f y) ↔
      (∀ x : α, f x = ∑ y ∈ Ici x, mu ℤ x y • g y) := by
  change (∀ x, g x = Order.zetaUpperTransform f x) ↔ (∀ x, f x = Order.moebiusUpperTransform g x)
  simp only [← funext_iff]
  exact ⟨fun h ↦ by rw [h, Order.moebiusUpperTransform_zetaUpperTransform],
    fun h ↦ by rw [h, Order.zetaUpperTransform_moebiusUpperTransform]⟩

/-- **Multiplicative upper-ray Möbius inversion** over any commutative group `G`. -/
theorem prod_moebius_inversion_top_iff {α G : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [LocallyFiniteOrderTop α] [DecidableEq α] [CommGroup G] {f g : α → G} :
    (∀ x : α, g x = ∏ y ∈ Ici x, f y) ↔
      (∀ x : α, f x = ∏ y ∈ Ici x, g y ^ mu ℤ x y) := by
  have h := moebius_inversion_top_iff (M := Additive G)
    (f := fun x ↦ Additive.ofMul (f x)) (g := fun x ↦ Additive.ofMul (g x))
  simpa only [← ofMul_zpow, ← ofMul_prod, Additive.ofMul.injective.eq_iff] using h

/-- **Closed-interval lower Möbius inversion**: in any locally finite partial order (without any
ray-finiteness hypothesis) and any additive commutative group `M`, for all `a, b : α`,
`g(x) = ∑ y ∈ Icc a x, f(y)` holds for every `x ∈ Icc a b` if and only if
`f(x) = ∑ y ∈ Icc a x, mu ℤ y x • g(y)` holds for every `x ∈ Icc a b`. -/
theorem moebius_inversion_Icc_left_iff {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [AddCommGroup M] {a b : α} {f g : α → M} :
    (∀ x ∈ Icc a b, g x = ∑ y ∈ Icc a x, f y) ↔
      (∀ x ∈ Icc a b, f x = ∑ y ∈ Icc a x, mu ℤ y x • g y) := by
  classical
  by_cases hab : a ≤ b
  · let U := Set.Icc a b
    let instBot : OrderBot U := { bot := ⟨a, le_rfl, hab⟩, bot_le := fun x ↦ x.property.1 }
    let instLFBot : LocallyFiniteOrderBot U := LocallyFiniteOrder.toLocallyFiniteOrderBot
    have hIic (x : U) : (Iic x).map (Function.Embedding.subtype (· ∈ U)) = Icc a x.val := by
      ext y
      simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists, mem_Iic,
        mem_Icc, U, Set.mem_Icc]
      exact ⟨fun ⟨z, ⟨haz, _⟩, hzx, hzy⟩ ↦ ⟨hzy ▸ haz, hzy ▸ hzx⟩,
        fun ⟨hay, hyx⟩ ↦ ⟨y, ⟨hay, hyx.trans x.property.2⟩, hyx, rfl⟩⟩
    have hsub := moebius_inversion_bot_iff (α := U) (M := M)
      (f := fun x : U ↦ f x.val) (g := fun x : U ↦ g x.val)
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · have hfU := hsub.mp (fun z ↦ by rw [h z.val (mem_Icc.2 z.property), ← hIic z, sum_map]; rfl)
        ⟨x, mem_Icc.1 hx⟩
      rw [← hIic ⟨x, mem_Icc.1 hx⟩, sum_map]
      refine hfU.trans (sum_congr rfl fun y _ ↦ ?_)
      rw [mu_subtype]; rfl
    · have hgU := hsub.mpr (fun z ↦ by
          rw [h z.val (mem_Icc.2 z.property), ← hIic z, sum_map]
          refine sum_congr rfl fun y _ ↦ ?_
          rw [mu_subtype]; rfl)
        ⟨x, mem_Icc.1 hx⟩
      rwa [← hIic ⟨x, mem_Icc.1 hx⟩, sum_map]
  · simp [Icc_eq_empty hab]

/-- **Closed-interval upper Möbius inversion**: in any locally finite partial order (without any
ray-finiteness hypothesis) and any additive commutative group `M`, for all `a, b : α`,
`g(x) = ∑ y ∈ Icc x b, f(y)` holds for every `x ∈ Icc a b` if and only if
`f(x) = ∑ y ∈ Icc x b, mu ℤ x y • g(y)` holds for every `x ∈ Icc a b`. -/
theorem moebius_inversion_Icc_right_iff {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [AddCommGroup M] {a b : α} {f g : α → M} :
    (∀ x ∈ Icc a b, g x = ∑ y ∈ Icc x b, f y) ↔
      (∀ x ∈ Icc a b, f x = ∑ y ∈ Icc x b, mu ℤ x y • g y) := by
  have hdual := moebius_inversion_Icc_left_iff (α := αᵒᵈ) (M := M) (a := toDual b) (b := toDual a)
    (f := fun x ↦ f (ofDual x)) (g := fun x ↦ g (ofDual x))
  have hsumL (x : α) : ∑ y ∈ Icc (toDual b) (toDual x), f (ofDual y) = ∑ y ∈ Icc x b, f y := by
    rw [Icc_toDual, sum_map]; rfl
  have hsumR (x : α) :
      ∑ y ∈ Icc (toDual b) (toDual x), mu ℤ y (toDual x) • g (ofDual y) =
        ∑ y ∈ Icc x b, mu ℤ x y • g y := by
    rw [Icc_toDual, sum_map]
    exact sum_congr rfl fun y _ ↦ by simp [mu_toDual]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have h' := hdual.mp (fun z hz ↦ by
      rw [show z = toDual (ofDual z) from rfl, hsumL]
      exact h (ofDual z) (by simpa [Icc_toDual] using hz))
      (toDual x) (by simpa [Icc_toDual] using hx)
    rwa [hsumR] at h'
  · have h' := hdual.mpr (fun z hz ↦ by
      rw [show z = toDual (ofDual z) from rfl, hsumR]
      exact h (ofDual z) (by simpa [Icc_toDual] using hz))
      (toDual x) (by simpa [Icc_toDual] using hx)
    rwa [hsumL] at h'

/-- **Multiplicative closed-interval lower Möbius inversion** over any commutative group `G`. -/
theorem prod_moebius_inversion_Icc_left_iff {α G : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [CommGroup G] {a b : α} {f g : α → G} :
    (∀ x ∈ Icc a b, g x = ∏ y ∈ Icc a x, f y) ↔
      (∀ x ∈ Icc a b, f x = ∏ y ∈ Icc a x, g y ^ mu ℤ y x) := by
  have h := moebius_inversion_Icc_left_iff (α := α) (M := Additive G) (a := a) (b := b)
    (f := fun x ↦ Additive.ofMul (f x)) (g := fun x ↦ Additive.ofMul (g x))
  simpa only [← ofMul_zpow, ← ofMul_prod, Additive.ofMul.injective.eq_iff] using h

/-- **Multiplicative closed-interval upper Möbius inversion** over any commutative group `G`. -/
theorem prod_moebius_inversion_Icc_right_iff {α G : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [CommGroup G] {a b : α} {f g : α → G} :
    (∀ x ∈ Icc a b, g x = ∏ y ∈ Icc x b, f y) ↔
      (∀ x ∈ Icc a b, f x = ∏ y ∈ Icc x b, g y ^ mu ℤ x y) := by
  have h := moebius_inversion_Icc_right_iff (α := α) (M := Additive G) (a := a) (b := b)
    (f := fun x ↦ Additive.ofMul (f x)) (g := fun x ↦ Additive.ofMul (g x))
  simpa only [← ofMul_zpow, ← ofMul_prod, Additive.ofMul.injective.eq_iff] using h

end UnboundedAndIntervalInversion

end IncidenceAlgebra

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses -/

namespace IncidenceAlgebra

/-- Concrete closed-interval Möbius inversion witness on `ℤ`, which is unbounded both below and
above (`¬ BddBelow univ ∧ ¬ BddAbove univ`), recovering `f(n) = 2n + 1` on `Icc (-1) 2` from its
interval partial sums `g(x) = ∑ y ∈ Icc (-1) x, f(y)`. -/
theorem int_Icc_moebius_inversion_witness :
    Nontrivial ℤ ∧
      ¬ BddBelow (Set.univ : Set ℤ) ∧
      ¬ BddAbove (Set.univ : Set ℤ) ∧
      ∃ f g : ℤ → ℤ,
        f 2 ≠ g 2 ∧
        (∀ x ∈ Icc (-1 : ℤ) 2, g x = ∑ y ∈ Icc (-1 : ℤ) x, f y) ∧
        (∀ x ∈ Icc (-1 : ℤ) 2, f x = ∑ y ∈ Icc (-1 : ℤ) x, mu ℤ y x • g y) := by
  refine ⟨inferInstance, ?_, ?_, fun n ↦ 2 * n + 1,
    fun x ↦ ∑ y ∈ Icc (-1 : ℤ) x, (2 * y + 1), by decide, fun _ _ ↦ rfl,
    moebius_inversion_Icc_left_iff.mp fun _ _ ↦ rfl⟩
  · rintro ⟨m, hm⟩; have hle := hm (Set.mem_univ (m - 1)); omega
  · rintro ⟨m, hm⟩; have hle := hm (Set.mem_univ (m + 1)); omega

/-- Diagonal-unit invertibility dichotomy on `[Nontrivial]` incidence algebras over `Fin 2`:
`(2 : ℤ) • zeta ℤ` is NOT a unit in `IncidenceAlgebra ℤ (Fin 2)` because `2` is not a unit in `ℤ`,
whereas `(2 : ℚ) • zeta ℚ` IS a unit in `IncidenceAlgebra ℚ (Fin 2)` with explicit off-diagonal
inverse entry `diagInv ((2 : ℚ) • zeta ℚ) 0 1 = -1 / 2`. -/
theorem fin2_diagUnit_dichotomy_witness :
    Nontrivial (IncidenceAlgebra ℤ (Fin 2)) ∧
      Nontrivial (IncidenceAlgebra ℚ (Fin 2)) ∧
      ¬ IsUnit ((2 : ℤ) • (zeta ℤ : IncidenceAlgebra ℤ (Fin 2))) ∧
      IsUnit ((2 : ℚ) • (zeta ℚ : IncidenceAlgebra ℚ (Fin 2))) ∧
      diagInv ((2 : ℚ) • (zeta ℚ : IncidenceAlgebra ℚ (Fin 2))) 0 1 = (-1 / 2 : ℚ) := by
  refine ⟨⟨0, 1, fun h ↦ by simpa using congr_fun (DFunLike.congr_fun h 0) 0⟩,
    ⟨0, 1, fun h ↦ by simpa using congr_fun (DFunLike.congr_fun h 0) 0⟩, ?_, ?_, ?_⟩
  · rw [isUnit_iff_forall_isUnit_diag]
    intro hall
    have h0 := hall 0
    rw [constSMul_apply, zeta_of_le le_rfl, smul_eq_mul, mul_one, Int.isUnit_iff] at h0
    omega
  · rw [isUnit_iff_forall_isUnit_diag]
    intro a
    rw [constSMul_apply, zeta_of_le le_rfl, smul_eq_mul, mul_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · have hne : (0 : Fin 2) ≠ 1 := by decide
    have hIco : (Ico (0 : Fin 2) 1 : Finset (Fin 2)) = {0} := by decide
    rw [diagInv_eq_neg_sum_Ico_mul_of_ne _ hne, hIco, sum_singleton, diagInv_self]
    simp only [constSMul_apply, zeta_apply, Fin.zero_le, le_refl, ↓reduceIte, smul_eq_mul,
      mul_one, Ring.inverse_eq_inv']
    norm_num

end IncidenceAlgebra

namespace Order

/-- Concrete unbounded lower-ray Möbius inversion witness on `ℕ` (`¬ BddAbove univ`, having
`LocallyFiniteOrderBot ℕ` without `OrderTop ℕ`), recovering `f(n) = n + 1` from its lower-ray
sums `g = zetaLowerTransform f`. -/
theorem nat_lowerRay_moebius_inversion_witness :
    Nontrivial ℕ ∧
      ¬ BddAbove (Set.univ : Set ℕ) ∧
      ∃ f g : ℕ → ℤ,
        f 3 = 4 ∧
        g 3 = 10 ∧
        g = zetaLowerTransform f ∧
        moebiusLowerTransform g = f ∧
        (∀ n : ℕ, f n = ∑ k ∈ Iic n, IncidenceAlgebra.mu ℤ k n • g k) := by
  refine ⟨inferInstance, ?_, fun n ↦ (n : ℤ) + 1, zetaLowerTransform (fun n : ℕ ↦ (n : ℤ) + 1),
    by norm_num, by rw [zetaLowerTransform_apply]; decide, rfl,
    moebiusLowerTransform_zetaLowerTransform _,
    IncidenceAlgebra.moebius_inversion_bot_iff.mp fun _ ↦ rfl⟩
  rintro ⟨m, hm⟩
  have hle := hm (Set.mem_univ (m + 1))
  omega

end Order
