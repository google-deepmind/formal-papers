module

public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Real
public import TauCeti.Algebra.Order.Ring.Ordering.Semireal
public import TauCeti.Algebra.Ring.Semireal

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.RealClosed.Map
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.FieldTheory.RealClosure.QuadraticExtension

/-!
# Intrinsic Order, Homomorphism Transport, and Artin–Schreier Theory of Real Closed Fields

This module extends `Mathlib.FieldTheory.IsRealClosed.Basic` and `TauCeti.FieldTheory.RealClosure`
with the intrinsic Pythagorean and order-uniqueness properties of real closed fields, square
reflection and ordered-ring isomorphism upgrades along ring homomorphisms and equivalences, and
both the ordered intermediate-value and order-free Artin–Schreier `List.TFAE` characterizations.

1. **Intrinsic Pythagorean square identity, canonical linear order, and order uniqueness**:
   every real closed field `R` excludes `-1` from its squares (`IsRealClosed.not_isSquare_neg_one`),
   is never algebraically closed (`IsRealClosed.not_isAlgClosed`), and is Pythagorean
   (`IsRealClosed.isSumSq_iff_isSquare`, `IsSquare.of_isSumSq`,
   `IsRealClosed.mem_sumSq_iff_isSquare`). Consequently `Subsemiring.sumSq R` is the unique ring
   preordering and the unique ring ordering on `R` (`IsRealClosed.isOrdering_sumSq`,
   `IsRealClosed.eq_sumSq_of_isPreordering`, `IsRealClosed.instUniqueSubtypeIsPreordering`,
   `IsRealClosed.instUniqueSubtypeIsOrdering`), inducing a canonical strict-ordered-ring linear
   order `IsRealClosed.linearOrder R` (`IsRealClosed.isStrictOrderedRing R`) with which every
   compatible `LinearOrder R` coincides (`IsRealClosed.le_iff_isSquare_sub`,
   `IsRealClosed.linearOrder_unique`, `IsRealClosed.instSubsingletonOrderedLinearOrder`).
2. **Homomorphism square reflection and ring-equivalence transport**:
   every ring homomorphism from a real closed field into a nontrivial formally real commutative
   ring reflects squares (`RingHom.isSquare_map_iff_of_isRealClosed`), `IsRealClosed` transports
   across ring equivalences (`RingEquiv.isRealClosed`, `RingEquiv.isRealClosed_iff`), and any ring
   equivalence from an ordered real closed field into an ordered field upgrades canonically to an
   ordered ring isomorphism (`RingEquiv.toOrderRingIsoOfIsRealClosed`).
3. **Equivalent characterizations (`List.TFAE`) of real closed fields**:
   over a strictly ordered field, `IsRealClosed R`, closure of nonnegatives under square roots plus
   odd-degree root existence, the closed-interval polynomial intermediate value property
   (`IsRealClosed.of_intermediate_value`), and the open-interval polynomial intermediate value
   property are equivalent (`IsRealClosed.ordered_tfae`). Over an arbitrary field `R : Type u`,
   real closedness is characterized equivalently by algebraic maximality among semireal extensions
   (`IsRealClosed.surjective_algebraMap_of_isAlgebraic_of_isSemireal`,
   `IsRealClosed.eq_bot_of_isSemireal`, `IsRealClosed.of_maximal_isSemireal`), existence of an
   algebraically closed quadratic extension in `Type u`, and existence of a compatible linear order
   satisfying the polynomial intermediate value property (`IsRealClosed.tfae`).
4. **Non-vacuity and separating witnesses**:
   concrete witnesses on `ℝ` (`IsRealClosed.real_isRealClosed_and_linearOrder_eq`), `ℚ`
   (`IsRealClosed.rat_isSemireal_and_not_isRealClosed`), and `ℂ`
   (`IsRealClosed.complex_odd_roots_and_not_isRealClosed`).

## Main declarations
- `IsRealClosed.not_isSquare_neg_one`
- `IsRealClosed.not_isAlgClosed`
- `IsSquare.of_isSumSq`
- `IsRealClosed.isSumSq_iff_isSquare`
- `IsRealClosed.mem_sumSq_iff_isSquare`
- `IsRealClosed.isOrdering_sumSq`
- `IsRealClosed.eq_sumSq_of_isPreordering`
- `IsRealClosed.eq_sumSq_of_isOrdering`
- `IsRealClosed.instUniqueSubtypeIsPreordering`
- `IsRealClosed.instUniqueSubtypeIsOrdering`
- `IsRealClosed.linearOrder`
- `IsRealClosed.isStrictOrderedRing`
- `IsRealClosed.le_iff_isSquare_sub`
- `IsRealClosed.linearOrder_unique`
- `IsRealClosed.instSubsingletonOrderedLinearOrder`
- `RingHom.isSquare_map_iff_of_isRealClosed`
- `RingEquiv.isRealClosed`
- `RingEquiv.isRealClosed_iff`
- `RingEquiv.toOrderRingIsoOfIsRealClosed`
- `IsRealClosed.of_intermediate_value`
- `IsRealClosed.ordered_tfae`
- `IsRealClosed.surjective_algebraMap_of_isAlgebraic_of_isSemireal`
- `IsRealClosed.eq_bot_of_isSemireal`
- `IsRealClosed.of_maximal_isSemireal`
- `IsRealClosed.tfae`
- `IsRealClosed.real_isRealClosed_and_linearOrder_eq`
- `IsRealClosed.rat_isSemireal_and_not_isRealClosed`
- `IsRealClosed.complex_odd_roots_and_not_isRealClosed`

## References

* Labib Haddad, *A propos des nombres de Conway: Lettre à un ami*, arXiv:2101.11790 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open Polynomial

/-! ### Intrinsic Pythagorean identity, canonical linear order, and order uniqueness -/

namespace IsRealClosed

section PythagoreanAndCone

variable {R : Type*} [Field R] [IsRealClosed R]

/-- In a real closed field, `-1` is not a square. -/
theorem not_isSquare_neg_one : ¬ IsSquare (-1 : R) :=
  fun h ↦ IsSemireal.not_isSumSq_neg_one R h.isSumSq

/-- A real closed field is never algebraically closed, since `X ^ 2 + 1` has no root. -/
theorem not_isAlgClosed : ¬ IsAlgClosed R := by
  intro h
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : R) two_pos
  exact not_isSquare_neg_one ⟨r, by simpa [sq] using hr.symm⟩

/-- Every sum of squares in a real closed field is a square (every real closed field is
Pythagorean). -/
theorem _root_.IsSquare.of_isSumSq {x : R} (hx : IsSumSq x) : IsSquare x := by
  induction hx using IsSumSq.rec' with
  | zero => exact .zero
  | sq_add ha _ ih =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := ih
    obtain ⟨w, hw⟩ := QuadraticAlgebra.isSquare (⟨a, b⟩ : QuadraticAlgebra R (-1) 0)
    have hnorm := congrArg QuadraticAlgebra.norm hw
    rw [map_mul] at hnorm
    exact ⟨QuadraticAlgebra.norm w, by simpa [QuadraticAlgebra.norm_def] using hnorm⟩

/-- In a real closed field, an element is a sum of squares if and only if it is a square. -/
@[simp, grind =]
theorem isSumSq_iff_isSquare {x : R} : IsSumSq x ↔ IsSquare x :=
  ⟨IsSquare.of_isSumSq, IsSquare.isSumSq⟩

/-- An element of a real closed field `R` belongs to `Subsemiring.sumSq R` if and only if it is a
square. -/
theorem mem_sumSq_iff_isSquare {x : R} : x ∈ Subsemiring.sumSq R ↔ IsSquare x :=
  Subsemiring.mem_sumSq.trans isSumSq_iff_isSquare

/-- The subsemiring of sums of squares on a real closed field is a total ring ordering. -/
theorem isOrdering_sumSq : (Subsemiring.sumSq R).IsOrdering := by
  refine (Subsemiring.IsPreordering.sumSq R).isOrdering_of_isSpanning ?_
  rw [Subsemiring.isSpanning_def]
  intro x
  simpa only [mem_sumSq_iff_isSquare] using isSquare_or_isSquare_neg x

/-- Every ring preordering on a real closed field `R` equals `Subsemiring.sumSq R`. -/
theorem eq_sumSq_of_isPreordering {P : Subsemiring R} (hP : P.IsPreordering) :
    P = Subsemiring.sumSq R := by
  refine le_antisymm (fun x hx ↦ ?_) hP.sumSq_le
  rw [mem_sumSq_iff_isSquare]
  by_contra hnx
  have hneg : -x ∈ P := hP.mem_of_isSquare (isSquare_neg_of_not_isSquare hnx)
  have hx0 : x = 0 := hP.isPointed.eq_zero_of_mem_of_neg_mem hx hneg
  exact hnx (hx0 ▸ IsSquare.zero)

/-- Every ring ordering on a real closed field `R` equals `Subsemiring.sumSq R`. -/
theorem eq_sumSq_of_isOrdering {P : Subsemiring R} (hP : P.IsOrdering) :
    P = Subsemiring.sumSq R :=
  eq_sumSq_of_isPreordering hP.isPreordering

/-- A real closed field `R` has a unique ring preordering, namely `Subsemiring.sumSq R`. -/
instance instUniqueSubtypeIsPreordering : Unique {P : Subsemiring R // P.IsPreordering} where
  default := ⟨Subsemiring.sumSq R, Subsemiring.IsPreordering.sumSq R⟩
  uniq P := Subtype.ext (eq_sumSq_of_isPreordering P.property)

/-- The unique ring preordering on a real closed field `R` has underlying subsemiring
`Subsemiring.sumSq R`. -/
@[simp]
theorem val_default_isPreordering :
    (default : {P : Subsemiring R // P.IsPreordering}).val = Subsemiring.sumSq R :=
  rfl

/-- A real closed field `R` has a unique ring ordering, namely `Subsemiring.sumSq R`. -/
instance instUniqueSubtypeIsOrdering : Unique {P : Subsemiring R // P.IsOrdering} where
  default := ⟨Subsemiring.sumSq R, isOrdering_sumSq⟩
  uniq P := Subtype.ext (eq_sumSq_of_isOrdering P.property)

/-- The unique ring ordering on a real closed field `R` has underlying subsemiring
`Subsemiring.sumSq R`. -/
@[simp]
theorem val_default_isOrdering :
    (default : {P : Subsemiring R // P.IsOrdering}).val = Subsemiring.sumSq R :=
  rfl

end PythagoreanAndCone

section CanonicalOrder

/-- The canonical linear order on a real closed field `R`, defined intrinsically by
`x ≤ y ↔ IsSquare (y - x)`. Declared as a `def` rather than a global `instance` so it never creates
an instance diamond on fields such as `ℝ` that already carry a canonical `LinearOrder`. -/
@[instance_reducible]
noncomputable def linearOrder (R : Type*) [Field R] [IsRealClosed R] : LinearOrder R where
  le x y := IsSquare (y - x)
  le_refl x := by simp
  le_trans x y z hxy hyz := by
    have hadd : IsSumSq ((z - y) + (y - x)) := hyz.isSumSq.add hxy.isSumSq
    rw [sub_add_sub_cancel] at hadd
    exact IsSquare.of_isSumSq hadd
  le_antisymm x y hxy hyx := by
    have hp := (Subsemiring.IsPreordering.sumSq R).isPointed
    have h0 : y - x = 0 := hp.eq_zero_of_mem_of_neg_mem
      (mem_sumSq_iff_isSquare.mpr hxy)
      (mem_sumSq_iff_isSquare.mpr (by simpa only [neg_sub] using hyx))
    exact (sub_eq_zero.mp h0).symm
  le_total x y := by
    rcases isSquare_or_isSquare_neg (y - x) with h | h
    · exact .inl h
    · exact .inr (by simpa only [neg_sub] using h)
  toDecidableLE := fun _ _ ↦ Classical.propDecidable _

section CanonicalOrderAPI

variable {R : Type*} [Field R] [IsRealClosed R]

/-- Definitional characterization of the inequality relation in `IsRealClosed.linearOrder R`. -/
theorem linearOrder_def (x y : R) : (linearOrder R).le x y = IsSquare (y - x) :=
  rfl

/-- In `IsRealClosed.linearOrder R`, `x ≤ y` holds if and only if `y - x` is a square. -/
@[simp, grind =]
theorem linearOrder_le_iff {x y : R} : (linearOrder R).le x y ↔ IsSquare (y - x) :=
  Iff.rfl

/-- In `IsRealClosed.linearOrder R`, `x < y` holds if and only if `y - x` is a square and
`x ≠ y`. -/
@[simp, grind =]
theorem linearOrder_lt_iff {x y : R} :
    (linearOrder R).lt x y ↔ IsSquare (y - x) ∧ x ≠ y := by
  let := linearOrder R
  change x < y ↔ IsSquare (y - x) ∧ x ≠ y
  rw [lt_iff_le_and_ne]
  rfl

end CanonicalOrderAPI

/-- Equipped with `IsRealClosed.linearOrder R`, any real closed field `R` is a strictly ordered
ring. -/
theorem isStrictOrderedRing (R : Type*) [Field R] [IsRealClosed R] :
    @IsStrictOrderedRing R _ (linearOrder R).toPartialOrder := by
  let := linearOrder R
  have hadd : IsOrderedAddMonoid R :=
    { add_le_add_left := fun x y hxy c ↦ by
        have hxy' : IsSquare (y - x) := hxy
        change IsSquare ((y + c) - (x + c))
        simpa only [add_sub_add_right_eq_sub] using hxy' }
  have h01 : ZeroLEOneClass R :=
    { zero_le_one := by
        change IsSquare ((1 : R) - 0)
        simp }
  have hord : IsOrderedRing R :=
    IsOrderedRing.of_mul_nonneg fun x y hx hy ↦ by
      have hx' : IsSquare x := by simpa only [sub_zero] using (show IsSquare (x - 0) from hx)
      have hy' : IsSquare y := by simpa only [sub_zero] using (show IsSquare (y - 0) from hy)
      change IsSquare (x * y - 0)
      simpa only [sub_zero] using hx'.mul hy'
  infer_instance

end CanonicalOrder

section OrderUniqueness

variable {R : Type*} [Field R] [IsRealClosed R]

/-- In any ordered ring structure on a real closed field `R`, `x ≤ y` holds if and only if `y - x`
is a square in `R`. -/
theorem le_iff_isSquare_sub [LinearOrder R] [IsOrderedRing R] {x y : R} :
    x ≤ y ↔ IsSquare (y - x) := by
  have : IsStrictOrderedRing R := inferInstance
  rw [← sub_nonneg, nonneg_iff_isSquare]

/-- Every `LinearOrder R` compatible with the ring operations on a real closed field `R` equals the
canonical algebraic linear order `IsRealClosed.linearOrder R`. -/
theorem linearOrder_unique (o : LinearOrder R) (ho : @IsOrderedRing R _ o.toPartialOrder) :
    o = linearOrder R := by
  apply LinearOrder.toPartialOrder_injective
  ext x y
  let := o
  exact le_iff_isSquare_sub

/-- A real closed field admits at most one ring-compatible `LinearOrder`. -/
instance instSubsingletonOrderedLinearOrder :
    Subsingleton {o : LinearOrder R // @IsOrderedRing R _ o.toPartialOrder} where
  allEq a b := Subtype.ext <|
    (linearOrder_unique a.val a.property).trans (linearOrder_unique b.val b.property).symm

end OrderUniqueness

end IsRealClosed

/-! ### Homomorphism square preservation and ring-equivalence transport -/

namespace RingHom

/-- A ring homomorphism from a real closed field into a nontrivial formally real commutative ring
reflects and preserves squares. -/
theorem isSquare_map_iff_of_isRealClosed {R S : Type*} [Field R] [IsRealClosed R]
    [CommRing S] [IsFormallyReal S] [Nontrivial S] (f : R →+* S) {x : R} :
    IsSquare (f x) ↔ IsSquare x := by
  refine ⟨fun hfx ↦ ?_, fun hx ↦ hx.map f⟩
  by_contra hnx
  obtain ⟨r, hr⟩ := IsRealClosed.isSquare_neg_of_not_isSquare hnx
  obtain ⟨s, hs⟩ := hfx
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hx0 : x = 0 := by linear_combination -hr
    exact hnx (hx0 ▸ IsSquare.zero)
  have hfr0 : f r ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors f f.injective (mem_nonZeroDivisors_of_ne_zero hr0)
  have hsum : s * s + f r * f r = 0 := by
    rw [← hs, ← map_mul, ← hr, map_neg, add_neg_cancel]
  have hzero : f r * f r = 0 :=
    IsFormallyReal.eq_zero_of_add_left (.mul_self s) (.mul_self (f r)) hsum
  exact hfr0 (IsReduced.eq_zero _ ⟨2, by simpa only [sq] using hzero⟩)

end RingHom

namespace RingEquiv

/-- Transport `IsRealClosed` along a ring isomorphism of fields. -/
theorem isRealClosed {R S : Type*} [Field R] [Field S] [IsRealClosed R] (e : R ≃+* S) :
    IsRealClosed S where
  toIsSemireal := IsSemireal.of_ringHom e.symm
  isSquare_or_isSquare_neg y := by
    rcases IsRealClosed.isSquare_or_isSquare_neg (e.symm y) with h | h
    · exact .inl (by simpa using h.map e)
    · exact .inr (by simpa using h.map e)
  exists_isRoot_of_odd_natDegree {f} hf := by
    have hdeg : (f.map e.symm.toRingHom).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective e.symm.injective f
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hdeg.symm ▸ hf)
    refine ⟨e r, ?_⟩
    rw [Polynomial.IsRoot.def] at hr ⊢
    calc
      f.eval (e r) = (f.map e.symm.toRingHom).eval₂ e (e r) := by
        simp [Polynomial.eval₂_map]
      _ = e ((f.map e.symm.toRingHom).eval r) := by
        simpa using (Polynomial.hom_eval₂ (f.map e.symm.toRingHom)
          (RingHom.id R) e.toRingHom r).symm
      _ = 0 := by rw [hr, map_zero]

/-- A ring isomorphism between two fields preserves and reflects `IsRealClosed`. -/
theorem isRealClosed_iff {R S : Type*} [Field R] [Field S] (e : R ≃+* S) :
    IsRealClosed R ↔ IsRealClosed S :=
  ⟨fun _ ↦ e.isRealClosed, fun _ ↦ e.symm.isRealClosed⟩

section OrderedUpgrade

variable {R S : Type*} [Field R] [LinearOrder R] [IsOrderedRing R] [IsRealClosed R]
  [Field S] [LinearOrder S] [IsOrderedRing S]

/-- Any ring isomorphism from an ordered real closed field into an ordered field is automatically
an ordered ring isomorphism (`R ≃+*o S`), since the unique ordering on `R` is determined by
squares. -/
def toOrderRingIsoOfIsRealClosed (e : R ≃+* S) : R ≃+*o S where
  __ := e
  map_le_map_iff' {a b} := by
    have : IsStrictOrderedRing R := inferInstance
    exact e.toRingHom.strictMono_of_isRealClosed.le_iff_le

/-- Definitional unfolding of `RingEquiv.toOrderRingIsoOfIsRealClosed` via its underlying
`RingEquiv`. -/
theorem toOrderRingIsoOfIsRealClosed_def (e : R ≃+* S) :
    e.toOrderRingIsoOfIsRealClosed.toRingEquiv = e :=
  rfl

/-- Coercing `e.toOrderRingIsoOfIsRealClosed` back to `R ≃+* S` recovers `e`. -/
@[simp]
theorem coe_toOrderRingIsoOfIsRealClosed (e : R ≃+* S) :
    (e.toOrderRingIsoOfIsRealClosed : R ≃+* S) = e :=
  rfl

/-- `e.toOrderRingIsoOfIsRealClosed` evaluates identically to `e`. -/
@[simp]
theorem toOrderRingIsoOfIsRealClosed_apply (e : R ≃+* S) (x : R) :
    e.toOrderRingIsoOfIsRealClosed x = e x :=
  rfl

/-- The inverse of `e.toOrderRingIsoOfIsRealClosed` evaluates identically to `e.symm`. -/
@[simp]
theorem toOrderRingIsoOfIsRealClosed_symm_apply (e : R ≃+* S) (y : S) :
    e.toOrderRingIsoOfIsRealClosed.symm y = e.symm y :=
  rfl

end OrderedUpgrade

end RingEquiv

/-! ### Equivalent characterizations (`List.TFAE`) of real closed fields -/

namespace IsRealClosed

section OrderedTFAE

/-- A strictly ordered field satisfying the closed-interval polynomial intermediate value property
for sign changes is real closed. -/
theorem of_intermediate_value {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hivt : ∀ (p : R[X]) {a b : R}, a ≤ b → p.eval a ≤ 0 → 0 ≤ p.eval b →
      ∃ x ∈ Set.Icc a b, p.eval x = 0) :
    IsRealClosed R := by
  refine of_linearOrderedField (fun {c} hc ↦ ?_) (fun {f} hf ↦ ?_)
  · obtain ⟨r, -, hr⟩ := hivt (X ^ 2 - C c) (by linarith : (0 : R) ≤ c + 1)
      (by simp [hc]) (by simp; nlinarith)
    have hsq : r ^ 2 = c := sub_eq_zero.mp (by simpa using hr)
    exact ⟨r, by simpa [sq] using hsq.symm⟩
  · have hlc : f.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf.pos)
    obtain ⟨B₁, hB₁⟩ := f.exists_sign_atBot
    obtain ⟨B₂, hB₂⟩ := f.exists_sign_atTop
    let a : R := min (B₁ - 1) 0
    let b : R := max (B₂ + 1) 1
    have hab : a ≤ b := (min_le_right _ _).trans ((zero_le_one' R).trans (le_max_right _ _))
    have haB : a < B₁ := lt_of_le_of_lt (min_le_left _ _) (sub_one_lt B₁)
    have hbB : B₂ < b := lt_of_lt_of_le (lt_add_one B₂) (le_max_left _ _)
    have hneg1 : (-1 : R) ^ f.natDegree = -1 := hf.neg_one_pow
    rcases hlc.lt_or_gt with hlt | hgt
    · have ha_pos : 0 < f.eval a := by
        have hs := hB₁ a haB
        rw [hneg1, mul_neg_one, sign_pos (neg_pos.mpr hlt)] at hs
        exact sign_eq_one_iff.mp hs
      have hb_neg : f.eval b < 0 := by
        have hs := hB₂ b hbB
        rw [sign_neg hlt] at hs
        exact sign_eq_neg_one_iff.mp hs
      obtain ⟨x, -, hx⟩ := hivt (-f) hab
        (by simpa using ha_pos.le) (by simpa using hb_neg.le)
      exact ⟨x, neg_eq_zero.mp (by simpa using hx)⟩
    · have ha_neg : f.eval a < 0 := by
        have hs := hB₁ a haB
        rw [hneg1, mul_neg_one, sign_neg (neg_lt_zero.mpr hgt)] at hs
        exact sign_eq_neg_one_iff.mp hs
      have hb_pos : 0 < f.eval b := by
        have hs := hB₂ b hbB
        rw [sign_pos hgt] at hs
        exact sign_eq_one_iff.mp hs
      obtain ⟨x, -, hx⟩ := hivt f hab ha_neg.le hb_pos.le
      exact ⟨x, hx⟩

/-- Equivalent characterizations of real closedness on a strictly ordered field `R`:
1. `IsRealClosed R`;
2. every nonnegative element of `R` is a square and every odd-degree polynomial over `R` has a
   root;
3. the closed-interval polynomial intermediate value property on `Set.Icc a b`;
4. the strict open-interval polynomial intermediate value property on `Set.Ioo a b`. -/
theorem ordered_tfae (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    [IsRealClosed R,
      (∀ x : R, 0 ≤ x → IsSquare x) ∧ ∀ f : R[X], Odd f.natDegree → ∃ x, f.IsRoot x,
      ∀ (p : R[X]) {a b : R}, a ≤ b → p.eval a ≤ 0 → 0 ≤ p.eval b →
        ∃ x ∈ Set.Icc a b, p.eval x = 0,
      ∀ (p : R[X]) {a b : R}, a < b → p.eval a < 0 → 0 < p.eval b →
        ∃ x ∈ Set.Ioo a b, p.eval x = 0].TFAE := by
  tfae_have 1 → 3 := fun _ p {a b} hab ha hb ↦ Polynomial.exists_root_Icc p hab ha hb
  tfae_have 3 → 4 := by
    intro hivt p a b hab ha hb
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := hivt p hab.le ha.le hb.le
    refine ⟨c, ⟨hac.lt_of_ne ?_, hcb.lt_of_ne ?_⟩, hc⟩
    · rintro rfl
      exact ha.ne hc
    · rintro rfl
      exact hb.ne' hc
  tfae_have 4 → 3 := by
    intro hivt p a b hab ha hb
    rcases ha.eq_or_lt with ha0 | ha_lt
    · exact ⟨a, ⟨le_rfl, hab⟩, ha0⟩
    · rcases hb.eq_or_lt with hb0 | hb_gt
      · exact ⟨b, ⟨hab, le_rfl⟩, hb0.symm⟩
      · have hab_lt : a < b := hab.lt_of_ne fun h ↦ by subst h; linarith
        obtain ⟨c, hc, hce⟩ := hivt p hab_lt ha_lt hb_gt
        exact ⟨c, Set.Ioo_subset_Icc_self hc, hce⟩
  tfae_have 3 → 1 := of_intermediate_value
  tfae_have 1 ↔ 2 := ⟨fun _ ↦ ⟨fun _ hx ↦ IsSquare.of_nonneg hx,
      fun _ hf ↦ exists_isRoot_of_odd_natDegree hf⟩,
    fun ⟨hsq, hodd⟩ ↦ of_linearOrderedField (fun hx ↦ hsq _ hx) (fun hf ↦ hodd _ hf)⟩
  tfae_finish

end OrderedTFAE

section ArtinSchreierMaximality

/-- **Artin–Schreier algebraic maximality**: a real closed field `R` admits no proper algebraic
semireal field extension, i.e., for every algebraic field extension `E / R` with `IsSemireal E`,
`algebraMap R E` is surjective. -/
theorem surjective_algebraMap_of_isAlgebraic_of_isSemireal {R E : Type*} [Field R] [IsRealClosed R]
    [Field E] [Algebra R E] [Algebra.IsAlgebraic R E] [IsSemireal E] :
    Function.Surjective (algebraMap R E) := by
  intro y
  have hint : IsIntegral R y := Algebra.IsIntegral.isIntegral y
  have hp0 : minpoly R y ≠ 0 := minpoly.ne_zero hint
  have hroot : ((minpoly R y).map (algebraMap R E)).IsRoot y := by
    rw [IsRoot.def, eval_map, ← aeval_def, minpoly.aeval]
  exact Polynomial.mem_range_of_isRoot_map_of_isRealClosed hp0 hroot

/-- Any semireal intermediate field `F` of an algebraic extension `E / R` over a real closed field
`R` coincides with the base field `⊥`. -/
theorem eq_bot_of_isSemireal {R E : Type*} [Field R] [IsRealClosed R] [Field E] [Algebra R E]
    (F : IntermediateField R E) [Algebra.IsAlgebraic R E] [IsSemireal F] :
    F = ⊥ := by
  have : Algebra.IsAlgebraic R F := Algebra.IsAlgebraic.tower_bot R F E
  have hsurj : Function.Surjective (algebraMap R F) :=
    surjective_algebraMap_of_isAlgebraic_of_isSemireal
  ext x
  rw [IntermediateField.mem_bot]
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ F.algebraMap_mem r⟩
  obtain ⟨r, hr⟩ := hsurj ⟨x, hx⟩
  exact ⟨r, congrArg Subtype.val hr⟩

/-- Converse of Artin–Schreier maximality: if `R` is semireal and admits no proper semireal
intermediate extension inside `AlgebraicClosure R`, then `R` is real closed. -/
theorem of_maximal_isSemireal {R : Type u} [Field R] [IsSemireal R]
    (hmax : ∀ F : IntermediateField R (AlgebraicClosure R), IsSemireal F → F = ⊥) :
    IsRealClosed R := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  let := o
  obtain ⟨F, -, -, hrcF, -⟩ :=
    TauCeti.RealClosure.exists_intermediateField_isRealClosed
      (K := R) (L := AlgebraicClosure R)
  have hF : F = ⊥ := hmax F hrcF.toIsSemireal
  exact (((IntermediateField.equivOfEq hF).trans
    (IntermediateField.botEquiv R (AlgebraicClosure R))).toRingEquiv).isRealClosed

/-- **Order-free Artin–Schreier equivalences** for a field `R : Type u`:
1. `IsRealClosed R`;
2. `R` is semireal and maximal among semireal intermediate fields of `AlgebraicClosure R`;
3. `R` admits a quadratic field extension `K : Type u` that is algebraically closed;
4. `R` admits a strict-ordered-ring `LinearOrder` satisfying the closed-interval polynomial
   intermediate value property. -/
theorem tfae (R : Type u) [Field R] :
    [IsRealClosed R,
      IsSemireal R ∧ ∀ F : IntermediateField R (AlgebraicClosure R), IsSemireal F → F = ⊥,
      ∃ (K : Type u) (hK : Field K) (hA : Algebra R K),
        let := hK; let := hA; Algebra.IsQuadraticExtension R K ∧ IsAlgClosed K,
      ∃ (o : LinearOrder R),
        let := o
        IsStrictOrderedRing R ∧
          ∀ (p : R[X]) {a b : R}, a ≤ b → p.eval a ≤ 0 → 0 ≤ p.eval b →
            ∃ x ∈ Set.Icc a b, p.eval x = 0].TFAE := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.toIsSemireal, fun F _ ↦ eq_bot_of_isSemireal F⟩
  tfae_have 2 → 1 := fun ⟨_, hmax⟩ ↦ of_maximal_isSemireal hmax
  tfae_have 1 → 3 := fun _ ↦
    ⟨QuadraticAlgebra R (-1) 0, inferInstance, inferInstance,
      { finrank_eq_two' := QuadraticAlgebra.finrank_eq_two _ _ },
      TauCeti.RealClosure.isAlgClosed_quadraticAlgebra⟩
  tfae_have 3 → 1 := by
    rintro ⟨K, hK, hA, hquad, halg⟩
    let := hK
    let := hA
    exact TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_isQuadraticExtension (K := K)
  tfae_have 1 → 4 := by
    intro _
    obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
    let := o
    exact ⟨o, ho, fun p {a b} hab ha hb ↦ Polynomial.exists_root_Icc p hab ha hb⟩
  tfae_have 4 → 1 := by
    rintro ⟨o, ho, hivt⟩
    let := o
    exact of_intermediate_value hivt
  tfae_finish

end ArtinSchreierMaximality

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: `ℝ` is real closed and its standard `LinearOrder` coincides with
`IsRealClosed.linearOrder ℝ`. -/
theorem real_isRealClosed_and_linearOrder_eq :
    IsRealClosed ℝ ∧ (inferInstance : LinearOrder ℝ) = linearOrder ℝ :=
  ⟨inferInstance, linearOrder_unique inferInstance inferInstance⟩

/-- Separating witness on `ℚ`: `ℚ` is semireal (and ordered), yet `¬ IsRealClosed ℚ` because `2`
is positive without a rational square root. -/
theorem rat_isSemireal_and_not_isRealClosed :
    IsSemireal ℚ ∧ ¬ IsRealClosed ℚ := by
  refine ⟨inferInstance, fun _ ↦ ?_⟩
  have hsq : IsSquare (2 : ℚ) := IsSquare.of_nonneg (by norm_num : (0 : ℚ) ≤ 2)
  have hnat : IsSquare (2 : ℕ) := (Rat.isSquare_natCast_iff (n := 2)).mp (by simpa using hsq)
  obtain ⟨k, hk⟩ := hnat
  rcases le_or_gt k 1 with hk1 | hk2
  · interval_cases k <;> omega
  · nlinarith

/-- Separating witness on `ℂ`: every odd-degree polynomial over `ℂ` has a root (and every element
of `ℂ` is a square), yet `¬ IsRealClosed ℂ` because `-1` is a square in `ℂ`. -/
theorem complex_odd_roots_and_not_isRealClosed :
    (∀ f : ℂ[X], Odd f.natDegree → ∃ z, f.IsRoot z) ∧ ¬ IsRealClosed ℂ := by
  refine ⟨fun f hf ↦ ?_, fun _ ↦ ?_⟩
  · exact IsAlgClosed.exists_root f (natDegree_pos_iff_degree_pos.mp hf.pos).ne'
  · exact not_isSquare_neg_one (R := ℂ) ⟨Complex.I, by simp⟩

end Witnesses

end IsRealClosed

end
