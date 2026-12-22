module

public import PaperLib.Algebra.Semiring.CentrallyEssential.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient

import Mathlib.Tactic.TFAE

/-!
# Commutativity Theorems, Group Semirings, and Witnesses for Centrally Essential Semirings

This module proves the core commutativity theorems for centrally essential rings and semirings,
builds the non-commutative group semiring family over zero-sum-free domains and nilpotent groups of
class at most `2`, and establishes separating witnesses across the Grothendieck ring of differences
and multiplicative cancellation hypotheses.

## Main declarations

* `Semiring.IsCentrallyEssential.isMulCommutative_of_forall_center_pow_eq_zero`,
  `Semiring.IsCentrallyEssential.isMulCommutative_of_isReduced_center`,
  `Semiring.IsCentrallyEssential.isMulCommutative_of_isReduced`,
  `Semiring.IsCentrallyEssential.isMulCommutative_of_isSemiprimeSemiring`,
  `Semiring.IsCentrallyEssential.isMulCommutative_of_isSemiprimeRing`: Markov--Tuganbaev
  commutativity of centrally essential rings whose center is reduced, with reduced and semiprime
  corollaries.
* `Semiring.IsCentrallyEssential.grothendieckAddGroup`,
  `Semiring.IsCentrallyEssential.semiprime_tfae`: transfer of central essentiality to the
  Grothendieck ring of differences for semisubtractive additively cancellative semirings, and the
  four-way `List.TFAE` equivalence between semiprimeness of `S`, semiprimeness of
  `Subsemiring.center S`, reducedness of `S`, and commutativity with reducedness.
* `Semiring.IsCentrallyEssential.isMulCommutative_of_noZeroDivisors_grothendieck`,
  `Algebra.GrothendieckAddGroup.isMulCommutative_iff_isCentrallyEssential`: commutativity criteria
  via absence of zero divisors and central essentiality in `Algebra.GrothendieckAddGroup S`.
* `MonoidAlgebra.augmentation_eq_zero_iff_of_isZeroSumFree`,
  `MonoidAlgebra.noZeroDivisors_of_isZeroSumFree`, `MonoidAlgebra.centerSum`,
  `MonoidAlgebra.centerSum_mem_center`, `MonoidAlgebra.mul_centerSum_mem_center`,
  `Group.isMulCommutative_quotient_center_iff`, `Group.upperCentralSeries_two_eq_top_iff`,
  `Group.isNilpotent_of_commQuotient_center`, `Group.nilpotencyClass_le_two_iff`,
  `MonoidAlgebra.isCentrallyEssential_of_commQuotient_center`,
  `MonoidAlgebra.isCentrallyEssential_of_isMulCommutative_quotient_center`,
  `MonoidAlgebra.isCentrallyEssential_of_nilpotencyClass_le_two`: absence of zero divisors in
  monoid algebras over zero-sum-free domains, and central essentiality of group semirings with
  finite center of nilpotency class at most `2` over commutative zero-sum-free domains.
* `Semiring.IsCentrallyEssential.isMulCommutative_of_isLeftCancelMulZero`,
  `Semiring.IsCentrallyEssential.isMulCommutative_of_isRightCancelMulZero`,
  `Semiring.IsCentrallyEssential.isMulCommutative_of_divisionSemiring`,
  `Semiring.IsCentrallyEssential.toSemifield`: commutativity of left or right multiplicatively
  cancellative centrally essential semirings and semifield upgrade for centrally essential division
  semirings.
* `Algebra.GrothendieckAddGroup.natEquivInt`, `Semiring.IsSemisubtractive.boolSemifield`,
  `BoolSemifield.not_isCancelAdd`, `BoolSemifield.subsingleton_grothendieck`,
  `QuaternionGroup.commQuotient_center_two`, `QuaternionGroup.isNilpotent_two`,
  `QuaternionGroup.nilpotencyClass_two`,
  `Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat`,
  `MonoidAlgebra.isCentrallyEssential_nnrat_quaternionGroupTwo`,
  `MonoidAlgebra.noZeroDivisors_nnrat_quaternionGroupTwo`,
  `MonoidAlgebra.not_isMulCommutative_nnrat_quaternionGroupTwo`,
  `MonoidAlgebra.not_isSemisubtractive_nnrat_quaternionGroupTwo`,
  `MonoidAlgebra.not_isLeftCancelMulZero_nnrat_quaternionGroupTwo`,
  `MonoidAlgebra.not_isRightCancelMulZero_nnrat_quaternionGroupTwo`,
  `MonoidAlgebra.ratQuaternionGroupTwoEquiv`,
  `MonoidAlgebra.isReduced_rat_quaternionGroupTwo`,
  `MonoidAlgebra.isChermnykhReduced_nnrat_quaternionGroupTwo`,
  `MonoidAlgebra.not_noZeroDivisors_rat_quaternionGroupTwo`,
  `MonoidAlgebra.not_isCentrallyEssential_rat_quaternionGroupTwo`,
  `Algebra.GrothendieckAddGroup.not_noZeroDivisors_nnrat_quaternionGroupTwo`,
  `Algebra.GrothendieckAddGroup.not_isCentrallyEssential_nnrat_quaternionGroupTwo`:
  separating witnesses (`ℕ`, `BoolSemifield`, `ℚ≥0[Q₈]`, and `ℚ[Q₈] ≃+* ℚ⁴ × ℍ[ℚ]`).
-/

public section

open Semiring
open scoped commutatorElement

/-! ### 1. Markov--Tuganbaev Ring Commutativity -/

namespace Semiring.IsCentrallyEssential

private lemma eq_zero_of_mul_eq_zero_center_mul {R : Type*} [Ring R] [IsCentrallyEssential R]
    (hc : ∀ c ∈ Subring.center R, ∀ n : ℕ, c ^ n = 0 → c = 0) (a : R) {x : R}
    (hx : ∀ c ∈ Subring.center R, a * c ∈ Subring.center R → x * c = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨y, hy, _, hkz, hk0⟩ := IsCentrallyEssential.exists_mul_mem_center hx0
  set k : R := x * y
  have hkC : k ∈ Subring.center R := Subring.mem_center_iff.mpr (Subsemiring.mem_center_iff.mp hkz)
  have hky : ∀ c ∈ Subring.center R, a * c ∈ Subring.center R → k * c = 0 := by
    intro c hc hac
    have hcy : c * y = y * c := Subsemiring.mem_center_iff.mp hy c
    calc
      k * c = x * (y * c) := mul_assoc x y c
      _ = x * (c * y) := by rw [hcy]
      _ = (x * c) * y := (mul_assoc x c y).symm
      _ = 0 * y := by rw [hx c hc hac]
      _ = 0 := zero_mul y
  by_cases hka : k * a = 0
  · have hak : a * k = 0 := by rw [Subring.mem_center_iff.mp hkC a, hka]
    have hakC : a * k ∈ Subring.center R := by rw [hak]; exact zero_mem _
    have hk2 : k ^ 2 = 0 := by rw [sq]; exact hky k hkC hakC
    exact hk0 (hc k hkC 2 hk2)
  · obtain ⟨y₁, hy₁, _, hz₁, hz₁0⟩ := IsCentrallyEssential.exists_mul_mem_center hka
    set z₁ : R := k * a * y₁
    have hz₁C : z₁ ∈ Subring.center R :=
      Subring.mem_center_iff.mpr (Subsemiring.mem_center_iff.mp hz₁)
    have hky₁C : k * y₁ ∈ Subring.center R :=
      mul_mem hkC (Subring.mem_center_iff.mpr (Subsemiring.mem_center_iff.mp hy₁))
    have haky₁ : a * (k * y₁) = z₁ := by
      rw [← mul_assoc, Subring.mem_center_iff.mp hkC a]
    have hkky₁ : k * (k * y₁) = 0 := hky (k * y₁) hky₁C (haky₁ ▸ hz₁C)
    have hkz₁ : k * z₁ = 0 := by
      calc
        k * z₁ = k * (a * (k * y₁)) := by rw [haky₁]
        _ = (k * a) * (k * y₁) := (mul_assoc k a (k * y₁)).symm
        _ = (a * k) * (k * y₁) := by rw [Subring.mem_center_iff.mp hkC a]
        _ = a * (k * (k * y₁)) := mul_assoc a k (k * y₁)
        _ = 0 := by rw [hkky₁, mul_zero]
    have hz₁2 : z₁ ^ 2 = 0 := by
      calc
        z₁ ^ 2 = z₁ * z₁ := sq z₁
        _ = (k * (a * y₁)) * z₁ := by rw [show z₁ = k * (a * y₁) from mul_assoc k a y₁]
        _ = k * ((a * y₁) * z₁) := mul_assoc k (a * y₁) z₁
        _ = k * (z₁ * (a * y₁)) := by rw [Subring.mem_center_iff.mp hz₁C (a * y₁)]
        _ = (k * z₁) * (a * y₁) := (mul_assoc k z₁ (a * y₁)).symm
        _ = 0 := by rw [hkz₁, zero_mul]
    exact hz₁0 (hc z₁ hz₁C 2 hz₁2)

/-- **Markov--Tuganbaev commutativity theorem**: a centrally essential unital ring whose center has
no nonzero nilpotent elements is commutative. -/
theorem isMulCommutative_of_forall_center_pow_eq_zero {R : Type*} [Ring R]
    [IsCentrallyEssential R] (hc : ∀ c ∈ Subring.center R, ∀ n : ℕ, c ^ n = 0 → c = 0) :
    IsMulCommutative R := by
  refine IsMulCommutative.of_comm fun a r ↦ ?_
  have hsub : a * r - r * a = 0 := by
    refine eq_zero_of_mul_eq_zero_center_mul hc a fun c hcC hacC ↦ ?_
    calc
      (a * r - r * a) * c = a * (r * c) - r * (a * c) := by rw [sub_mul, mul_assoc, mul_assoc]
      _ = a * (c * r) - (a * c) * r := by
        rw [Subring.mem_center_iff.mp hcC r, Subring.mem_center_iff.mp hacC r]
      _ = (a * c) * r - (a * c) * r := by rw [mul_assoc]
      _ = 0 := sub_self _
  exact sub_eq_zero.mp hsub

/-- **Markov--Tuganbaev commutativity theorem** (typeclass form): a centrally essential unital ring
whose center `Subring.center R` is reduced is commutative. -/
theorem isMulCommutative_of_isReduced_center {R : Type*} [Ring R] [IsCentrallyEssential R]
    [IsReduced (Subring.center R)] : IsMulCommutative R :=
  isMulCommutative_of_forall_center_pow_eq_zero fun c hc n hcn ↦
    Subtype.ext_iff.mp (IsReduced.eq_zero (⟨c, hc⟩ : Subring.center R) ⟨n, Subtype.ext hcn⟩)

/-- Every reduced centrally essential ring is commutative. -/
theorem isMulCommutative_of_isReduced {R : Type*} [Ring R] [IsCentrallyEssential R]
    [IsReduced R] : IsMulCommutative R :=
  isMulCommutative_of_forall_center_pow_eq_zero fun _ _ n hn ↦ IsReduced.eq_zero _ ⟨n, hn⟩

/-- Every semiprime (`IsSemiprimeSemiring`) centrally essential ring is commutative. -/
theorem isMulCommutative_of_isSemiprimeSemiring {R : Type*} [Ring R] [IsCentrallyEssential R]
    [IsSemiprimeSemiring R] : IsMulCommutative R := by
  have hcenter : IsSemiprimeSemiring (Subsemiring.center R) := IsSemiprimeSemiring.center
  have hred : IsReduced (Subsemiring.center R) :=
    IsSemiprimeSemiring.isReduced_of_isMulCommutative
  exact isMulCommutative_of_forall_center_pow_eq_zero fun c hc n hcn ↦ by
    have hc' : c ∈ Subsemiring.center R :=
      Subsemiring.mem_center_iff.mpr (Subring.mem_center_iff.mp hc)
    exact Subtype.ext_iff.mp
      (IsReduced.eq_zero (⟨c, hc'⟩ : Subsemiring.center R) ⟨n, Subtype.ext hcn⟩)

/-- Every semiprime (`IsSemiprimeRing`) centrally essential ring is commutative. -/
theorem isMulCommutative_of_isSemiprimeRing {R : Type*} [Ring R] [IsCentrallyEssential R]
    [IsSemiprimeRing R] : IsMulCommutative R := by
  have hsemi : IsSemiprimeSemiring R := isSemiprimeSemiring_iff_isSemiprimeRing.mpr inferInstance
  exact isMulCommutative_of_isSemiprimeSemiring

/-! ### 2. Semiprime Semisubtractive Centrally Essential Semirings -/

/-- The Grothendieck ring of differences `Algebra.GrothendieckAddGroup S` of an additively
cancellative, semisubtractive, centrally essential semiring `S` is centrally essential. -/
theorem grothendieckAddGroup {S : Type*} [Semiring S] [IsCancelAdd S] [IsSemisubtractive S]
    [IsCentrallyEssential S] : IsCentrallyEssential (Algebra.GrothendieckAddGroup S) := by
  refine isCentrallyEssential_iff.mpr fun x hx ↦ ?_
  have hinj : Function.Injective
      (Algebra.GrothendieckAddGroup.ofRingHom : S →+* Algebra.GrothendieckAddGroup S) :=
    (Algebra.GrothendieckAddGroup.ofRingHom_injective_iff_isCancelAdd S).mpr inferInstance
  obtain ⟨s, hs | hs⟩ := IsSemisubtractive.exists_grothendieck_eq_or_neg x
  · have hs0 : s ≠ 0 := by
      intro h0
      apply hx
      rw [hs, h0, map_zero]
    obtain ⟨y, hy, z, hz, hy0, hz0, hsyz⟩ :=
      IsCentrallyEssential.exists_mul_mem_center_ne_zero hs0
    have hyC : Algebra.GrothendieckAddGroup.ofRingHom y ∈
        Subsemiring.center (Algebra.GrothendieckAddGroup S) := by
      rw [← Subring.center_toSubsemiring]
      exact Algebra.GrothendieckAddGroup.ofRingHom_mem_center_of_mem_center hy
    have hzC : Algebra.GrothendieckAddGroup.ofRingHom z ∈
        Subsemiring.center (Algebra.GrothendieckAddGroup S) := by
      rw [← Subring.center_toSubsemiring]
      exact Algebra.GrothendieckAddGroup.ofRingHom_mem_center_of_mem_center hz
    refine ⟨Algebra.GrothendieckAddGroup.ofRingHom y, hyC,
      Algebra.GrothendieckAddGroup.ofRingHom z, hzC, ?_, ?_, ?_⟩
    · exact fun h ↦ hy0 (hinj (h.trans (map_zero Algebra.GrothendieckAddGroup.ofRingHom).symm))
    · exact fun h ↦ hz0 (hinj (h.trans (map_zero Algebra.GrothendieckAddGroup.ofRingHom).symm))
    · rw [hs, ← Algebra.GrothendieckAddGroup.ofRingHom_apply, ← map_mul, hsyz]
  · have hs0 : s ≠ 0 := by
      intro h0
      apply hx
      rw [hs, h0, map_zero, neg_zero]
    obtain ⟨y, hy, z, hz, hy0, hz0, hsyz⟩ :=
      IsCentrallyEssential.exists_mul_mem_center_ne_zero hs0
    have hyC : Algebra.GrothendieckAddGroup.ofRingHom y ∈
        Subsemiring.center (Algebra.GrothendieckAddGroup S) := by
      rw [← Subring.center_toSubsemiring]
      exact Algebra.GrothendieckAddGroup.ofRingHom_mem_center_of_mem_center hy
    have hzC : -Algebra.GrothendieckAddGroup.ofRingHom z ∈
        Subsemiring.center (Algebra.GrothendieckAddGroup S) := by
      rw [← Subring.center_toSubsemiring]
      exact Subring.neg_mem _ (Algebra.GrothendieckAddGroup.ofRingHom_mem_center_of_mem_center hz)
    refine ⟨Algebra.GrothendieckAddGroup.ofRingHom y, hyC,
      -Algebra.GrothendieckAddGroup.ofRingHom z, hzC, ?_, ?_, ?_⟩
    · exact fun h ↦ hy0 (hinj (h.trans (map_zero Algebra.GrothendieckAddGroup.ofRingHom).symm))
    · intro h
      have hz' : Algebra.GrothendieckAddGroup.ofRingHom z = 0 := neg_eq_zero.mp h
      exact hz0 (hinj (hz'.trans (map_zero Algebra.GrothendieckAddGroup.ofRingHom).symm))
    · rw [hs, ← Algebra.GrothendieckAddGroup.ofRingHom_apply, neg_mul, ← map_mul, hsyz]

/-- In an additively cancellative, semisubtractive, centrally essential semiring `S`, semiprimeness
of `S`, semiprimeness of `Subsemiring.center S`, reducedness of `S`, and commutativity together
with reducedness are all equivalent. -/
theorem semiprime_tfae {S : Type*} [Semiring S] [IsCancelAdd S] [IsSemisubtractive S]
    [IsCentrallyEssential S] :
    List.TFAE
      [ IsSemiprimeSemiring S,
        IsSemiprimeSemiring (Subsemiring.center S),
        IsReduced S,
        IsMulCommutative S ∧ IsReduced S ] := by
  tfae_have 1 → 2 := fun _ ↦ IsSemiprimeSemiring.center
  tfae_have 2 → 4 := fun hcenter ↦ by
    have hinj : Function.Injective
        (Algebra.GrothendieckAddGroup.ofRingHom : S →+* Algebra.GrothendieckAddGroup S) :=
      (Algebra.GrothendieckAddGroup.ofRingHom_injective_iff_isCancelAdd S).mpr inferInstance
    have hceD : IsCentrallyEssential (Algebra.GrothendieckAddGroup S) :=
      IsCentrallyEssential.grothendieckAddGroup
    have hredC : IsReduced (Subsemiring.center S) :=
      IsSemiprimeSemiring.isReduced_of_isMulCommutative
    have hcommD : IsMulCommutative (Algebra.GrothendieckAddGroup S) := by
      refine isMulCommutative_of_forall_center_pow_eq_zero fun w hwC n hwn ↦ ?_
      obtain ⟨c, hc | hc⟩ := IsSemisubtractive.exists_grothendieck_eq_or_neg w
      · have hofC : Algebra.GrothendieckAddGroup.ofRingHom c ∈
            Subring.center (Algebra.GrothendieckAddGroup S) := by
          rwa [Algebra.GrothendieckAddGroup.ofRingHom_apply, ← hc]
        have hcC : c ∈ Subsemiring.center S := by
          rw [Subsemiring.mem_center_iff]
          intro s
          apply hinj
          rw [map_mul, map_mul]
          exact Subring.mem_center_iff.mp hofC (Algebra.GrothendieckAddGroup.ofRingHom s)
        have hcn : c ^ n = 0 := by
          apply hinj
          rw [map_pow, map_zero, Algebra.GrothendieckAddGroup.ofRingHom_apply, ← hc, hwn]
        have hc0 : c = 0 :=
          Subtype.ext_iff.mp (IsReduced.eq_zero (⟨c, hcC⟩ : Subsemiring.center S)
            ⟨n, Subtype.ext hcn⟩)
        rw [hc, hc0, map_zero]
      · have hof_neg : Algebra.GrothendieckAddGroup.ofRingHom c = -w := by
          rw [Algebra.GrothendieckAddGroup.ofRingHom_apply, hc, neg_neg]
        have hofC : Algebra.GrothendieckAddGroup.ofRingHom c ∈
            Subring.center (Algebra.GrothendieckAddGroup S) := by
          rw [hof_neg]
          exact neg_mem hwC
        have hcC : c ∈ Subsemiring.center S := by
          rw [Subsemiring.mem_center_iff]
          intro s
          apply hinj
          rw [map_mul, map_mul]
          exact Subring.mem_center_iff.mp hofC (Algebra.GrothendieckAddGroup.ofRingHom s)
        have hcn : c ^ n = 0 := by
          apply hinj
          rw [map_pow, map_zero, hof_neg, neg_pow, hwn, mul_zero]
        have hc0 : c = 0 :=
          Subtype.ext_iff.mp (IsReduced.eq_zero (⟨c, hcC⟩ : Subsemiring.center S)
            ⟨n, Subtype.ext hcn⟩)
        rw [hc, hc0, map_zero, neg_zero]
    have hcommS : IsMulCommutative S :=
      IsMulCommutative.of_comm fun a b ↦
        hinj (by rw [map_mul, map_mul, mul_comm'])
    have hredS : IsReduced S := by
      refine ⟨fun x ⟨n, hx⟩ ↦ ?_⟩
      have hxC : x ∈ Subsemiring.center S :=
        Subsemiring.mem_center_iff.mpr fun g ↦ mul_comm' g x
      exact Subtype.ext_iff.mp
        (IsReduced.eq_zero (⟨x, hxC⟩ : Subsemiring.center S) ⟨n, Subtype.ext hx⟩)
    exact ⟨hcommS, hredS⟩
  tfae_have 4 → 3 := fun h ↦ h.2
  tfae_have 3 → 1 := fun _ ↦ IsSemiprimeSemiring.of_isReduced
  tfae_finish

/-! ### 3. Commutativity via the Ring of Differences -/

/-- An additively cancellative centrally essential semiring `S` is commutative whenever its
Grothendieck ring of differences `Algebra.GrothendieckAddGroup S` has no zero divisors. -/
theorem isMulCommutative_of_noZeroDivisors_grothendieck {S : Type*} [Semiring S] [IsCancelAdd S]
    [IsCentrallyEssential S] (hnz : NoZeroDivisors (Algebra.GrothendieckAddGroup S)) :
    IsMulCommutative S := by
  have hinj : Function.Injective
      (Algebra.GrothendieckAddGroup.ofRingHom : S →+* Algebra.GrothendieckAddGroup S) :=
    (Algebra.GrothendieckAddGroup.ofRingHom_injective_iff_isCancelAdd S).mpr inferInstance
  refine IsMulCommutative.of_comm fun a b ↦ ?_
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨y, hy, hy0, hay, _⟩ := IsCentrallyEssential.exists_mul_mem_center ha
    have hmul : a * b * y = b * a * y := by
      calc
        a * b * y = a * (b * y) := mul_assoc a b y
        _ = a * (y * b) := by rw [Subsemiring.mem_center_iff.mp hy b]
        _ = (a * y) * b := (mul_assoc a y b).symm
        _ = b * (a * y) := (Subsemiring.mem_center_iff.mp hay b).symm
        _ = b * a * y := (mul_assoc b a y).symm
    have hdiff :
        (Algebra.GrothendieckAddGroup.ofRingHom (a * b) -
            Algebra.GrothendieckAddGroup.ofRingHom (b * a)) *
          Algebra.GrothendieckAddGroup.ofRingHom y = 0 := by
      rw [sub_mul, ← map_mul, ← map_mul, hmul, sub_self]
    have hynz : Algebra.GrothendieckAddGroup.ofRingHom y ≠ 0 :=
      fun h ↦ hy0 (hinj (h.trans (map_zero Algebra.GrothendieckAddGroup.ofRingHom).symm))
    have hsub : Algebra.GrothendieckAddGroup.ofRingHom (a * b) -
        Algebra.GrothendieckAddGroup.ofRingHom (b * a) = 0 :=
      (hnz.eq_zero_or_eq_zero_of_mul_eq_zero hdiff).resolve_right hynz
    exact hinj (sub_eq_zero.mp hsub)

end Semiring.IsCentrallyEssential

/-- An additively cancellative Chermnykh-reduced semiring `S` is commutative if and only if its
Grothendieck ring of differences `Algebra.GrothendieckAddGroup S` is centrally essential. -/
theorem Algebra.GrothendieckAddGroup.isMulCommutative_iff_isCentrallyEssential {S : Type*}
    [Semiring S] [IsCancelAdd S] [IsChermnykhReduced S] :
    IsMulCommutative S ↔ IsCentrallyEssential (Algebra.GrothendieckAddGroup S) := by
  have hinj : Function.Injective
      (Algebra.GrothendieckAddGroup.ofRingHom : S →+* Algebra.GrothendieckAddGroup S) :=
    (Algebra.GrothendieckAddGroup.ofRingHom_injective_iff_isCancelAdd S).mpr inferInstance
  constructor
  · intro _
    have hcommD : IsMulCommutative (Algebra.GrothendieckAddGroup S) := by
      refine IsMulCommutative.of_comm fun x y ↦ ?_
      obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
      obtain ⟨c, d, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of y
      simp only [sub_mul, mul_sub, Algebra.GrothendieckAddGroup.of_mul_of]
      rw [mul_comm' a c, mul_comm' b c, mul_comm' a d, mul_comm' b d]
      abel
    exact IsCentrallyEssential.of_isMulCommutative
  · intro _
    have hredD : IsReduced (Algebra.GrothendieckAddGroup S) :=
      (isChermnykhReduced_iff_isReduced_grothendieck (S := S)).mp inferInstance
    have hcommD : IsMulCommutative (Algebra.GrothendieckAddGroup S) :=
      IsCentrallyEssential.isMulCommutative_of_isReduced
    exact IsMulCommutative.of_comm fun a b ↦
      hinj (by rw [map_mul, map_mul, mul_comm'])

/-! ### 4. Group Semirings over Nilpotent Groups of Class at Most Two -/

namespace Group

/-- A group `G` has commutative quotient `G ⧸ Subgroup.center G` if and only if
`g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G` for all `g, h : G`. -/
theorem isMulCommutative_quotient_center_iff {G : Type*} [Group G] :
    IsMulCommutative (G ⧸ Subgroup.center G) ↔
      ∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G := by
  rw [isMulCommutative_iff]
  constructor
  · intro hcomm g h
    have hmk : (g * h : G ⧸ Subgroup.center G) = (h * g : G ⧸ Subgroup.center G) :=
      hcomm (QuotientGroup.mk g) (QuotientGroup.mk h)
    have hmem : (h * g)⁻¹ * (g * h) ∈ Subgroup.center G :=
      QuotientGroup.eq.mp hmk.symm
    simpa [mul_assoc] using hmem
  · intro hcomm a b
    induction a using QuotientGroup.induction_on with | H g =>
    induction b using QuotientGroup.induction_on with | H h =>
    change (QuotientGroup.mk (g * h) : G ⧸ Subgroup.center G) = QuotientGroup.mk (h * g)
    symm
    apply QuotientGroup.eq.mpr
    simpa [mul_assoc] using hcomm g h

/-- The second upper central series term `Subgroup.upperCentralSeries G 2` equals `⊤` if and only
if `g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G` for all `g, h : G`. -/
theorem upperCentralSeries_two_eq_top_iff {G : Type*} [Group G] :
    Subgroup.upperCentralSeries G 2 = ⊤ ↔ ∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G := by
  rw [Subgroup.eq_top_iff']
  simp only [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  constructor
  · intro h g h'
    have hcomm := h g⁻¹ h'⁻¹
    simpa [commutatorElement_def, mul_assoc] using hcomm
  · intro h g h'
    have hcomm := h g⁻¹ h'⁻¹
    simpa [commutatorElement_def, mul_assoc] using hcomm

/-- If `g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G` for all `g, h : G`, then `G` is nilpotent. -/
theorem isNilpotent_of_commQuotient_center {G : Type*} [Group G]
    (hG : ∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G) : Group.IsNilpotent G :=
  ⟨2, upperCentralSeries_two_eq_top_iff.mpr hG⟩

/-- A nilpotent group `G` has `Group.nilpotencyClass G ≤ 2` if and only if
`g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G` for all `g, h : G`. -/
theorem nilpotencyClass_le_two_iff {G : Type*} [Group G] [Group.IsNilpotent G] :
    Group.nilpotencyClass G ≤ 2 ↔ ∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G := by
  rw [← Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le]
  exact upperCentralSeries_two_eq_top_iff

end Group

namespace MonoidAlgebra

/-- Over a zero-sum-free semiring `S`, the augmentation of `x : MonoidAlgebra S M` vanishes if and
only if `x = 0`. -/
theorem augmentation_eq_zero_iff_of_isZeroSumFree {S M : Type*} [Semiring S] [IsZeroSumFree S]
    [Monoid M] {x : MonoidAlgebra S M} :
    MonoidAlgebra.augmentation S M x = 0 ↔ x = 0 := by
  constructor
  · intro haug
    have hsum : ∑ m ∈ x.coeff.support, x.coeff m = 0 := by
      have hx := congrArg (MonoidAlgebra.augmentation S M) (sum_coeff_single x)
      rw [Finsupp.sum, map_sum] at hx
      simp only [MonoidAlgebra.augmentation_single] at hx
      exact hx.trans haug
    rw [Finset.sum_eq_zero_iff_of_isZeroSumFree] at hsum
    ext m
    by_cases hm : m ∈ x.coeff.support
    · exact hsum m hm
    · exact Finsupp.notMem_support_iff.mp hm
  · rintro rfl
    exact map_zero _

/-- A monoid algebra `MonoidAlgebra S M` over a zero-sum-free semiring `S` without zero divisors
has no zero divisors. -/
theorem noZeroDivisors_of_isZeroSumFree {S M : Type*} [Semiring S] [IsZeroSumFree S]
    [NoZeroDivisors S] [Monoid M] : NoZeroDivisors (MonoidAlgebra S M) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have haug :
        MonoidAlgebra.augmentation S M a *
          MonoidAlgebra.augmentation S M b = 0 := by
      rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp haug with ha | hb
    · exact Or.inl (augmentation_eq_zero_iff_of_isZeroSumFree.mp ha)
    · exact Or.inr (augmentation_eq_zero_iff_of_isZeroSumFree.mp hb)

/-- The canonical central sum `z₀ = ∑ c ∈ Subgroup.center G, single c 1` in `MonoidAlgebra S G`. -/
@[expose] noncomputable def centerSum (S G : Type*) [Semiring S] [Group G]
    [Fintype (Subgroup.center G)] : MonoidAlgebra S G :=
  ∑ c : Subgroup.center G, single (c : G) (1 : S)

/-- Equation lemma for `MonoidAlgebra.centerSum`. -/
theorem centerSum_def (S G : Type*) [Semiring S] [Group G] [Fintype (Subgroup.center G)] :
    centerSum S G = ∑ c : Subgroup.center G, single (c : G) (1 : S) :=
  rfl

@[simp]
theorem coeff_centerSum_of_mem {S G : Type*} [Semiring S] [Group G]
    [Fintype (Subgroup.center G)] {g : G} (hg : g ∈ Subgroup.center G) :
    (centerSum S G).coeff g = 1 := by
  classical
  rw [centerSum_def, coeff_sum]
  have hsum : (∑ c : Subgroup.center G, (single (c : G) (1 : S)).coeff) g =
      ∑ c : Subgroup.center G, (single (c : G) (1 : S)).coeff g := by
    simp
  rw [hsum]
  simp only [coeff_single, Finsupp.single_apply]
  refine (Finset.sum_eq_single (⟨g, hg⟩ : Subgroup.center G) ?_ ?_).trans (by simp)
  · intro c _ hc
    have hne : g ≠ (c : G) := fun h ↦ hc (Subtype.ext h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

@[simp]
theorem coeff_centerSum_of_notMem {S G : Type*} [Semiring S] [Group G]
    [Fintype (Subgroup.center G)] {g : G} (hg : g ∉ Subgroup.center G) :
    (centerSum S G).coeff g = 0 := by
  classical
  rw [centerSum_def, coeff_sum]
  have hsum : (∑ c : Subgroup.center G, (single (c : G) (1 : S)).coeff) g =
      ∑ c : Subgroup.center G, (single (c : G) (1 : S)).coeff g := by
    simp
  rw [hsum]
  simp only [coeff_single, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hne : g ≠ (c : G) := fun h ↦ hg (h.symm ▸ c.property)
  simp [hne]

@[simp]
theorem centerSum_ne_zero {S G : Type*} [Semiring S] [Nontrivial S] [Group G]
    [Fintype (Subgroup.center G)] : centerSum S G ≠ 0 := by
  intro h0
  have hc1 := congrArg (fun x : MonoidAlgebra S G ↦ x.coeff 1) h0
  rw [coeff_centerSum_of_mem (Subgroup.one_mem _), coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    at hc1
  exact one_ne_zero hc1

/-- The central sum `MonoidAlgebra.centerSum S G` lies in the center of `MonoidAlgebra S G`
whenever `S` is commutative. -/
theorem centerSum_mem_center {S G : Type*} [CommSemiring S] [Group G]
    [Fintype (Subgroup.center G)] :
    centerSum S G ∈ Subsemiring.center (MonoidAlgebra S G) := by
  rw [centerSum_def]
  refine Subsemiring.sum_mem _ fun c _ ↦ ?_
  rw [Subsemiring.mem_center_iff]
  intro x
  symm
  exact single_commute (fun g ↦ (Subgroup.mem_center_iff.mp c.property g).symm) (mul_comm 1) x

/-- When `G ⧸ Subgroup.center G` is abelian and `S` is commutative, right multiplication by
`MonoidAlgebra.centerSum S G` sends every element of `MonoidAlgebra S G` into the center. -/
theorem mul_centerSum_mem_center {S G : Type*} [CommSemiring S] [Group G]
    [Fintype (Subgroup.center G)] (hG : ∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G)
    (α : MonoidAlgebra S G) :
    α * centerSum S G ∈ Subsemiring.center (MonoidAlgebra S G) := by
  have hsingle : ∀ g h : G,
      Commute (single g (1 : S) * centerSum S G) (single h (1 : S)) := by
    intro g h
    rw [commute_iff_eq]
    set u : G := g⁻¹ * h⁻¹ * g * h
    have hu : u ∈ Subgroup.center G := hG g h
    have hgh : g * h = h * g * u := by simp only [u]; group
    calc
      single g (1 : S) * centerSum S G * single h (1 : S)
        = ∑ c : Subgroup.center G, single g (1 : S) * single (c : G) (1 : S) *
            single h (1 : S) := by
          rw [centerSum_def, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ c : Subgroup.center G, single (h * g * (u * (c : G))) (1 : S) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [single_mul_single, single_mul_single, mul_one, mul_one]
          have hch : (c : G) * h = h * (c : G) := (Subgroup.mem_center_iff.mp c.property h).symm
          rw [mul_assoc, hch, ← mul_assoc, hgh, mul_assoc (h * g)]
      _ = ∑ c : Subgroup.center G, single (h * (g * (c : G))) (1 : S) := by
          refine Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : Subgroup.center G)) _ _ fun c ↦ ?_
          simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_assoc]
      _ = single h (1 : S) * (single g (1 : S) * centerSum S G) := by
          rw [centerSum_def, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [single_mul_single, single_mul_single, mul_one, mul_one]
  rw [Subsemiring.mem_center_iff]
  intro β
  induction β using MonoidAlgebra.induction_linear with
  | zero => simp
  | add β₁ β₂ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | single h r =>
    induction α using MonoidAlgebra.induction_linear with
    | zero => simp
    | add α₁ α₂ h₁ h₂ => rw [add_mul, add_mul, mul_add, h₁, h₂]
    | single g s =>
      have hs : single g s = single (1 : G) s * single g (1 : S) := by
        rw [single_mul_single, one_mul, mul_one]
      have hr : single h r = single (1 : G) r * single h (1 : S) := by
        rw [single_mul_single, one_mul, mul_one]
      have hcomm1 : Commute (single h r) (single (1 : G) s) := by
        rw [commute_iff_eq, single_one_comm]
      have hcomm2 : Commute (single h r) (single g (1 : S) * centerSum S G) := by
        rw [hr]
        refine Commute.mul_left ?_ (hsingle g h).symm
        rw [commute_iff_eq, single_one_comm]
      rw [hs, mul_assoc]
      exact (hcomm1.mul_right hcomm2).eq

/-- If `S` is a commutative zero-sum-free semiring without zero divisors and `G` is a group with
finite center satisfying `∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G`, then
`MonoidAlgebra S G` is centrally essential. -/
theorem isCentrallyEssential_of_commQuotient_center {S G : Type*} [CommSemiring S]
    [IsZeroSumFree S] [NoZeroDivisors S] [Group G] [Finite (Subgroup.center G)]
    (hG : ∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G) :
    IsCentrallyEssential (MonoidAlgebra S G) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact IsCentrallyEssential.of_subsingleton
  · cases nonempty_fintype (Subgroup.center G)
    have hnz : NoZeroDivisors (MonoidAlgebra S G) := noZeroDivisors_of_isZeroSumFree
    refine isCentrallyEssential_iff.mpr fun α hα ↦ ?_
    refine ⟨centerSum S G, centerSum_mem_center, α * centerSum S G,
      mul_centerSum_mem_center hG α, centerSum_ne_zero,
      mul_ne_zero hα centerSum_ne_zero, rfl⟩

/-- If `S` is a commutative zero-sum-free semiring without zero divisors and `G` is a group with
finite center and abelian central quotient `G ⧸ Subgroup.center G`, then `MonoidAlgebra S G` is
centrally essential. -/
theorem isCentrallyEssential_of_isMulCommutative_quotient_center {S G : Type*} [CommSemiring S]
    [IsZeroSumFree S] [NoZeroDivisors S] [Group G] [Finite (Subgroup.center G)]
    (hG : IsMulCommutative (G ⧸ Subgroup.center G)) :
    IsCentrallyEssential (MonoidAlgebra S G) :=
  isCentrallyEssential_of_commQuotient_center
    (Group.isMulCommutative_quotient_center_iff.mp hG)

/-- If `S` is a commutative zero-sum-free semiring without zero divisors and `G` is a nilpotent
group with finite center and `Group.nilpotencyClass G ≤ 2`, then `MonoidAlgebra S G` is centrally
essential. -/
theorem isCentrallyEssential_of_nilpotencyClass_le_two {S G : Type*} [CommSemiring S]
    [IsZeroSumFree S] [NoZeroDivisors S] [Group G] [Group.IsNilpotent G]
    [Finite (Subgroup.center G)] (hG : Group.nilpotencyClass G ≤ 2) :
    IsCentrallyEssential (MonoidAlgebra S G) :=
  isCentrallyEssential_of_commQuotient_center (Group.nilpotencyClass_le_two_iff.mp hG)

end MonoidAlgebra

/-! ### 5. Multiplicatively Cancellative Centrally Essential Semirings -/

namespace Semiring.IsCentrallyEssential

/-- Every left multiplicatively cancellative centrally essential semiring is commutative. -/
theorem isMulCommutative_of_isLeftCancelMulZero {S : Type*} [Semiring S]
    [IsCentrallyEssential S] [IsLeftCancelMulZero S] : IsMulCommutative S := by
  refine IsMulCommutative.of_comm fun a b ↦ ?_
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨y, hy, hy0, hay, _⟩ := IsCentrallyEssential.exists_mul_mem_center ha
    have hmul : y * (a * b) = y * (b * a) := by
      calc
        y * (a * b) = a * b * y := (Subsemiring.mem_center_iff.mp hy (a * b)).symm
        _ = a * (b * y) := mul_assoc a b y
        _ = a * (y * b) := by rw [Subsemiring.mem_center_iff.mp hy b]
        _ = (a * y) * b := (mul_assoc a y b).symm
        _ = b * (a * y) := (Subsemiring.mem_center_iff.mp hay b).symm
        _ = b * a * y := (mul_assoc b a y).symm
        _ = y * (b * a) := Subsemiring.mem_center_iff.mp hy (b * a)
    exact mul_left_cancel₀ hy0 hmul

/-- Every right multiplicatively cancellative centrally essential semiring is commutative. -/
theorem isMulCommutative_of_isRightCancelMulZero {S : Type*} [Semiring S]
    [IsCentrallyEssential S] [IsRightCancelMulZero S] : IsMulCommutative S := by
  refine IsMulCommutative.of_comm fun a b ↦ ?_
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨y, hy, hy0, hay, _⟩ := IsCentrallyEssential.exists_mul_mem_center ha
    have hmul : a * b * y = b * a * y := by
      calc
        a * b * y = a * (b * y) := mul_assoc a b y
        _ = a * (y * b) := by rw [Subsemiring.mem_center_iff.mp hy b]
        _ = (a * y) * b := (mul_assoc a y b).symm
        _ = b * (a * y) := (Subsemiring.mem_center_iff.mp hay b).symm
        _ = b * a * y := (mul_assoc b a y).symm
    exact mul_right_cancel₀ hy0 hmul

/-- Every centrally essential division semiring is multiplicatively commutative. -/
theorem isMulCommutative_of_divisionSemiring {S : Type*} [DivisionSemiring S]
    [IsCentrallyEssential S] : IsMulCommutative S :=
  isMulCommutative_of_isLeftCancelMulZero

/-- Every centrally essential division semiring upgrades canonically to a commutative
`Semifield`. -/
@[expose, instance_reducible]
def toSemifield (S : Type*) [DivisionSemiring S] [IsCentrallyEssential S] :
    Semifield S where
  __ := (inferInstance : DivisionSemiring S)
  mul_comm :=
    let _ := isMulCommutative_of_divisionSemiring (S := S)
    mul_comm'

end Semiring.IsCentrallyEssential

/-! ### 6. Separating Witnesses -/

namespace Algebra.GrothendieckAddGroup

private lemma int_exists_nat_sub_nat (z : ℤ) :
    ∃ x y : ℕ, z = Nat.castRingHom ℤ x - Nat.castRingHom ℤ y := by
  rcases z with n | n
  · exact ⟨n, 0, by simp⟩
  · exact ⟨0, n + 1, by simp [Int.negSucc_eq]⟩

/-- Canonical ring isomorphism `Algebra.GrothendieckAddGroup ℕ ≃+* ℤ`. -/
noncomputable def natEquivInt : GrothendieckAddGroup ℕ ≃+* ℤ :=
  ringOfDifferencesEquiv (ι := Nat.castRingHom ℤ) Nat.cast_injective int_exists_nat_sub_nat

/-- `natEquivInt` sends `ofRingHom n` to `(n : ℤ)`. -/
theorem natEquivInt_ofRingHom (n : ℕ) : natEquivInt (ofRingHom n) = (n : ℤ) :=
  ringOfDifferencesEquiv_ofRingHom (ι := Nat.castRingHom ℤ) Nat.cast_injective
    int_exists_nat_sub_nat n

end Algebra.GrothendieckAddGroup

/-- `BoolSemifield` is semisubtractive. -/
instance Semiring.IsSemisubtractive.boolSemifield : IsSemisubtractive BoolSemifield where
  exists_add_eq_or_add_eq a b := by
    cases a with | mk a =>
    cases b with | mk b =>
    cases a <;> cases b
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨1, Or.inr rfl⟩
    · exact ⟨1, Or.inl rfl⟩

namespace BoolSemifield

/-- `BoolSemifield` is not additively cancellative (`1 + 1 = 0 + 1`). -/
theorem not_isCancelAdd : ¬ IsCancelAdd BoolSemifield := by
  intro h
  have hadd : (1 : BoolSemifield) + 1 = 0 + 1 := rfl
  exact one_ne_zero (add_right_cancel hadd)

/-- The Grothendieck ring of differences of `BoolSemifield` collapses to the trivial ring. -/
theorem subsingleton_grothendieck :
    Subsingleton (Algebra.GrothendieckAddGroup BoolSemifield) := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_
  have hof : ∀ x : BoolSemifield, Algebra.GrothendieckAddGroup.of x = 0 := by
    intro x
    have hsum :
        Algebra.GrothendieckAddGroup.of x + Algebra.GrothendieckAddGroup.of (1 : BoolSemifield) =
          0 + Algebra.GrothendieckAddGroup.of (1 : BoolSemifield) := by
      rw [← map_add, zero_add]
      cases x with | mk b =>
      cases b <;> rfl
    exact add_right_cancel hsum
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  rw [hof a, hof b, sub_self]

end BoolSemifield

namespace QuaternionGroup

private lemma a_inv_two (i : ZMod 4) : (a i : QuaternionGroup 2)⁻¹ = a (-i) := by
  apply inv_eq_of_mul_eq_one_left
  rw [a_mul_a, neg_add_cancel]
  rfl

private lemma xa_inv_two (i : ZMod 4) : (xa i : QuaternionGroup 2)⁻¹ = xa (2 + i) := by
  apply inv_eq_of_mul_eq_one_left
  rw [xa_mul_xa]
  have h4 : (2 : ZMod 4) + i - (2 + i) = 0 := by ring
  have h0 : (a 0 : QuaternionGroup 2) = 1 := rfl
  rw [show ((2 : ℕ) : ZMod 4) = 2 by rfl, h4, h0]

private lemma q8_not_isMulCommutative : ¬ IsMulCommutative (QuaternionGroup 2) := by
  intro h
  have hcomm : (a 1 : QuaternionGroup 2) * xa 0 = xa 0 * a 1 := mul_comm' _ _
  rw [a_mul_xa, xa_mul_a] at hcomm
  injection hcomm with hidx
  exact absurd hidx (by decide)

private lemma q8_mem_center_iff (g : QuaternionGroup 2) :
    g ∈ Subgroup.center (QuaternionGroup 2) ↔ g = a 0 ∨ g = a 2 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg
    rcases g with i | i
    · have h := hg (xa 0)
      rw [xa_mul_a, a_mul_xa] at h
      fin_cases i
      · exact Or.inl rfl
      · exfalso
        injection h with hidx
        exact absurd hidx (by decide)
      · exact Or.inr rfl
      · exfalso
        injection h with hidx
        exact absurd hidx (by decide)
    · exfalso
      have h := hg (a 1)
      rw [a_mul_xa, xa_mul_a] at h
      injection h with hidx
      fin_cases i <;> exact absurd hidx (by decide)
  · rintro (rfl | rfl) h
    · simp only [a_zero, mul_one, one_mul]
    · rcases h with j | j
      · rw [a_mul_a, a_mul_a, add_comm]
      · rw [xa_mul_a, a_mul_xa]
        congr 1
        fin_cases j <;> decide

/-- Every commutator `g⁻¹ * h⁻¹ * g * h` in `QuaternionGroup 2` is central, so `Q₈ / C(Q₈)` is
abelian. -/
theorem commQuotient_center_two (g h : QuaternionGroup 2) :
    g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center (QuaternionGroup 2) := by
  rw [q8_mem_center_iff]
  rcases g with i | i <;> rcases h with j | j
  · left
    rw [a_inv_two, a_inv_two, a_mul_a, a_mul_a, a_mul_a]
    congr 1
    ring
  · simp only [a_inv_two, xa_inv_two, a_mul_xa, xa_mul_a, xa_mul_xa]
    fin_cases i <;> fin_cases j <;> decide
  · simp only [xa_inv_two, a_inv_two, xa_mul_a, xa_mul_xa]
    fin_cases i <;> fin_cases j <;> decide
  · simp only [xa_inv_two, xa_mul_xa, a_mul_xa]
    fin_cases i <;> fin_cases j <;> decide

/-- `QuaternionGroup 2` is nilpotent. -/
theorem isNilpotent_two : Group.IsNilpotent (QuaternionGroup 2) :=
  Group.isNilpotent_of_commQuotient_center commQuotient_center_two

/-- `QuaternionGroup 2` has nilpotency class exactly `2`. -/
theorem nilpotencyClass_two : Group.nilpotencyClass (QuaternionGroup 2) = 2 := by
  let _ := isNilpotent_two
  have hle : Group.nilpotencyClass (QuaternionGroup 2) ≤ 2 :=
    Group.nilpotencyClass_le_two_iff.mpr commQuotient_center_two
  have hgt : ¬ Group.nilpotencyClass (QuaternionGroup 2) ≤ 1 := by
    rw [Group.IsNilpotent.nilpotencyClass_le_one_iff]
    exact q8_not_isMulCommutative
  omega

end QuaternionGroup

namespace Algebra.GrothendieckAddGroup

private lemma rat_toNNRat_sub_neg_toNNRat (q : ℚ) :
    ((q.toNNRat : ℚ) - ((-q).toNNRat : ℚ)) = q := by
  rcases le_total q 0 with hq | hq
  · have hnq : 0 ≤ -q := neg_nonneg.mpr hq
    rw [Rat.toNNRat_eq_zero.mpr hq, Rat.coe_toNNRat _ hnq, NNRat.coe_zero, zero_sub, neg_neg]
  · have hnq : -q ≤ 0 := neg_nonpos.mpr hq
    rw [Rat.coe_toNNRat _ hq, Rat.toNNRat_eq_zero.mpr hnq, NNRat.coe_zero, sub_zero]

private lemma monoidAlgebraNNRat_injective {M : Type*} [Monoid M] :
    Function.Injective (MonoidAlgebra.mapRingHom M NNRat.coeHom) := by
  intro x y hxy
  ext m
  have hm := congrArg (fun z : MonoidAlgebra ℚ M ↦ z.coeff m) hxy
  simp only [MonoidAlgebra.coeff_mapRingHom] at hm
  simpa using hm

private lemma monoidAlgebraNNRat_exists_sub {M : Type*} [Monoid M] (a : MonoidAlgebra ℚ M) :
    ∃ x y : MonoidAlgebra ℚ≥0 M,
      a = MonoidAlgebra.mapRingHom M NNRat.coeHom x -
        MonoidAlgebra.mapRingHom M NNRat.coeHom y := by
  refine ⟨MonoidAlgebra.ofCoeff (a.coeff.mapRange Rat.toNNRat Rat.toNNRat_zero),
    MonoidAlgebra.ofCoeff ((-a.coeff).mapRange Rat.toNNRat Rat.toNNRat_zero), ?_⟩
  ext m
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_mapRingHom,
    sub_apply, Finsupp.mapRange_apply, neg_apply]
  exact (rat_toNNRat_sub_neg_toNNRat (a.coeff m)).symm

/-- For any monoid `M`, the Grothendieck ring of differences of `MonoidAlgebra ℚ≥0 M` is
canonically isomorphic to `MonoidAlgebra ℚ M`. -/
noncomputable def monoidAlgebraNNRatEquivRat (M : Type*) [Monoid M] :
    GrothendieckAddGroup (MonoidAlgebra ℚ≥0 M) ≃+* MonoidAlgebra ℚ M :=
  ringOfDifferencesEquiv monoidAlgebraNNRat_injective monoidAlgebraNNRat_exists_sub

/-- `monoidAlgebraNNRatEquivRat M` sends `ofRingHom x` to
`MonoidAlgebra.mapRingHom M NNRat.coeHom x`. -/
theorem monoidAlgebraNNRatEquivRat_ofRingHom (M : Type*) [Monoid M]
    (x : MonoidAlgebra ℚ≥0 M) :
    monoidAlgebraNNRatEquivRat M (ofRingHom x) = MonoidAlgebra.mapRingHom M NNRat.coeHom x := by
  rw [monoidAlgebraNNRatEquivRat]
  exact ringOfDifferencesEquiv_ofRingHom monoidAlgebraNNRat_injective
    monoidAlgebraNNRat_exists_sub x

end Algebra.GrothendieckAddGroup

namespace MonoidAlgebra

/-- Separating witness: `ℚ≥0[Q₈]` is centrally essential. -/
theorem isCentrallyEssential_nnrat_quaternionGroupTwo :
    IsCentrallyEssential (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) :=
  let _ := QuaternionGroup.isNilpotent_two
  isCentrallyEssential_of_nilpotencyClass_le_two
    (le_of_eq QuaternionGroup.nilpotencyClass_two)

/-- Separating witness: `ℚ≥0[Q₈]` has no zero divisors. -/
theorem noZeroDivisors_nnrat_quaternionGroupTwo :
    NoZeroDivisors (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) :=
  noZeroDivisors_of_isZeroSumFree

/-- Separating witness: `ℚ≥0[Q₈]` is non-commutative. -/
theorem not_isMulCommutative_nnrat_quaternionGroupTwo :
    ¬ IsMulCommutative (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) := by
  intro h
  have hcomm : single (QuaternionGroup.a 1 : QuaternionGroup 2) (1 : ℚ≥0) *
      single (QuaternionGroup.xa 0) 1 =
      single (QuaternionGroup.xa 0) 1 * single (QuaternionGroup.a 1) 1 := mul_comm' _ _
  rw [single_mul_single, single_mul_single, mul_one, QuaternionGroup.a_mul_xa,
    QuaternionGroup.xa_mul_a] at hcomm
  have heq : (QuaternionGroup.xa (0 - 1) : QuaternionGroup 2) = QuaternionGroup.xa (0 + 1) :=
    (single_left_inj one_ne_zero).mp hcomm
  injection heq with hidx
  exact absurd hidx (by decide)

/-- Separating witness: `ℚ≥0[Q₈]` is not semisubtractive, showing semisubtractivity cannot be
omitted from `Semiring.IsCentrallyEssential.semiprime_tfae`. -/
theorem not_isSemisubtractive_nnrat_quaternionGroupTwo :
    ¬ IsSemisubtractive (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) := by
  intro h
  obtain ⟨x, hx | hx⟩ :=
    IsSemisubtractive.exists_add_eq_or_add_eq (1 : MonoidAlgebra ℚ≥0 (QuaternionGroup 2))
      (single (QuaternionGroup.xa 0) 1)
  · have hc := congrArg (fun z : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) ↦
        z.coeff (1 : QuaternionGroup 2)) hx
    rw [coeff_add, one_def, coeff_single, coeff_single] at hc
    have hne : (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) ≠ 1 := by decide
    simp [hne] at hc
  · have hc := congrArg (fun z : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) ↦
        z.coeff (QuaternionGroup.xa 0)) hx
    rw [coeff_add, one_def, coeff_single, coeff_single] at hc
    have hne : (1 : QuaternionGroup 2) ≠ QuaternionGroup.xa 0 := by decide
    simp [hne] at hc

/-- Separating witness: `ℚ≥0[Q₈]` fails left multiplicative cancellation even though it is
centrally essential without zero divisors (`z₀ * xa₀ = z₀ * xa₂` with `z₀ = 1 + a₂`). -/
theorem not_isLeftCancelMulZero_nnrat_quaternionGroupTwo :
    ¬ IsLeftCancelMulZero (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) := by
  intro h
  set z₀ : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) :=
    single (QuaternionGroup.a 0) 1 + single (QuaternionGroup.a 2) 1
  have hz₀ : z₀ ≠ 0 := by
    intro hz
    have hc := congrArg (fun x : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) ↦
      x.coeff (QuaternionGroup.a 0)) hz
    simp [z₀] at hc
  have hmul : z₀ * single (QuaternionGroup.xa 0) (1 : ℚ≥0) =
      z₀ * single (QuaternionGroup.xa 2) 1 := by
    simp only [z₀, add_mul, single_mul_single, mul_one, QuaternionGroup.a_mul_xa]
    have h02 : (0 - 0 : ZMod 4) = 0 := by decide
    have h22 : (0 - 2 : ZMod 4) = 2 := by decide
    have h02' : (2 - 0 : ZMod 4) = 2 := by decide
    have h22' : (2 - 2 : ZMod 4) = 0 := by decide
    rw [h02, h22, h02', h22', add_comm]
  have heq := mul_left_cancel₀ hz₀ hmul
  have hxa : (QuaternionGroup.xa 0 : QuaternionGroup 2) = QuaternionGroup.xa 2 :=
    (single_left_inj one_ne_zero).mp heq
  exact absurd hxa (by decide)

/-- Separating witness: `ℚ≥0[Q₈]` fails right multiplicative cancellation even though it is
centrally essential without zero divisors. -/
theorem not_isRightCancelMulZero_nnrat_quaternionGroupTwo :
    ¬ IsRightCancelMulZero (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) := by
  intro h
  set z₀ : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) :=
    single (QuaternionGroup.a 0) 1 + single (QuaternionGroup.a 2) 1
  have hz₀ : z₀ ≠ 0 := by
    intro hz
    have hc := congrArg (fun x : MonoidAlgebra ℚ≥0 (QuaternionGroup 2) ↦
      x.coeff (QuaternionGroup.a 0)) hz
    simp [z₀] at hc
  have hmul : single (QuaternionGroup.xa 0) (1 : ℚ≥0) * z₀ =
      single (QuaternionGroup.xa 2) 1 * z₀ := by
    simp only [z₀, mul_add, single_mul_single, mul_one, QuaternionGroup.xa_mul_a]
    have h02 : (0 + 2 : ZMod 4) = 2 := by decide
    have h22 : (2 + 2 : ZMod 4) = 0 := by decide
    rw [add_zero, add_zero, h02, h22, add_comm]
  have heq := mul_right_cancel₀ hz₀ hmul
  have hxa : (QuaternionGroup.xa 0 : QuaternionGroup 2) = QuaternionGroup.xa 2 :=
    (single_left_inj one_ne_zero).mp heq
  exact absurd hxa (by decide)

private def q8Sgn (i : ZMod 4) : ℤ :=
  if i.val % 2 = 0 then 1 else -1

private lemma q8Sgn_add (i j : ZMod 4) : q8Sgn (i + j) = q8Sgn i * q8Sgn j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma q8Sgn_sub (i j : ZMod 4) : q8Sgn (j - i) = q8Sgn i * q8Sgn j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma q8Sgn_two_add_sub (i j : ZMod 4) : q8Sgn (2 + j - i) = q8Sgn i * q8Sgn j := by
  fin_cases i <;> fin_cases j <;> decide

private def q8CharHom (b₁ b₂ : Bool) : QuaternionGroup 2 →* ℚ where
  toFun
    | .a i => if b₁ then (q8Sgn i : ℚ) else 1
    | .xa i => (if b₂ then (-1 : ℚ) else 1) * (if b₁ then (q8Sgn i : ℚ) else 1)
  map_one' := by
    change (if b₁ then (q8Sgn 0 : ℚ) else 1) = 1
    cases b₁ <;> simp [q8Sgn]
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · simp only [QuaternionGroup.a_mul_a]
      cases b₁ <;> simp [q8Sgn_add]
    · simp only [QuaternionGroup.a_mul_xa]
      cases b₁ <;> cases b₂ <;> simp [q8Sgn_sub]
    · simp only [QuaternionGroup.xa_mul_a]
      cases b₁ <;> cases b₂ <;> simp [q8Sgn_add]
    · simp only [QuaternionGroup.xa_mul_xa]
      have h2 : ((2 : ℕ) : ZMod 4) = 2 := rfl
      rw [h2]
      cases b₁ <;> cases b₂ <;> simp [q8Sgn_two_add_sub]

private lemma q8Sgn_zero : q8Sgn 0 = 1 := rfl

private lemma q8Sgn_one : q8Sgn 1 = -1 := rfl

private lemma q8Sgn_two : q8Sgn 2 = 1 := rfl

private lemma q8Sgn_three : q8Sgn 3 = -1 := rfl

private lemma q8CharHom_a (b₁ b₂ : Bool) (i : ZMod 4) :
    q8CharHom b₁ b₂ (.a i) = if b₁ then (q8Sgn i : ℚ) else 1 := rfl

private lemma q8CharHom_xa (b₁ b₂ : Bool) (i : ZMod 4) :
    q8CharHom b₁ b₂ (.xa i) = (if b₂ then (-1 : ℚ) else 1) * (if b₁ then (q8Sgn i : ℚ) else 1) :=
  rfl

private def q8QuatIntFun : QuaternionGroup 2 → Quaternion ℤ
  | .a i =>
    match i.val with
    | 0 => 1
    | 1 => ⟨0, 1, 0, 0⟩
    | 2 => -1
    | _ => ⟨0, -1, 0, 0⟩
  | .xa i =>
    match i.val with
    | 0 => ⟨0, 0, 1, 0⟩
    | 1 => ⟨0, 0, 0, -1⟩
    | 2 => ⟨0, 0, -1, 0⟩
    | _ => ⟨0, 0, 0, 1⟩

private def q8QuatIntHom : QuaternionGroup 2 →* Quaternion ℤ where
  toFun := q8QuatIntFun
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · rw [QuaternionGroup.a_mul_a]
      fin_cases i <;> fin_cases j <;> ext <;> decide
    · rw [QuaternionGroup.a_mul_xa]
      fin_cases i <;> fin_cases j <;> ext <;> decide
    · rw [QuaternionGroup.xa_mul_a]
      fin_cases i <;> fin_cases j <;> ext <;> decide
    · rw [QuaternionGroup.xa_mul_xa]
      have h2 : ((2 : ℕ) : ZMod 4) = 2 := rfl
      rw [h2]
      fin_cases i <;> fin_cases j <;> ext <;> decide

private def quatIntToRat : Quaternion ℤ →+* Quaternion ℚ where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring

private def q8QuatHom : QuaternionGroup 2 →* Quaternion ℚ :=
  quatIntToRat.toMonoidHom.comp q8QuatIntHom

private lemma q8QuatHom_a0 : q8QuatHom (.a 0) = 1 := rfl

private lemma q8QuatHom_a1 : q8QuatHom (.a 1) = ⟨0, 1, 0, 0⟩ := rfl

private lemma q8QuatHom_a2 : q8QuatHom (.a 2) = -1 := rfl

private lemma q8QuatHom_a3 : q8QuatHom (.a 3) = ⟨0, -1, 0, 0⟩ := rfl

private lemma q8QuatHom_xa0 : q8QuatHom (.xa 0) = ⟨0, 0, 1, 0⟩ := rfl

private lemma q8QuatHom_xa1 : q8QuatHom (.xa 1) = ⟨0, 0, 0, -1⟩ := rfl

private lemma q8QuatHom_xa2 : q8QuatHom (.xa 2) = ⟨0, 0, -1, 0⟩ := rfl

private lemma q8QuatHom_xa3 : q8QuatHom (.xa 3) = ⟨0, 0, 0, 1⟩ := rfl

private def ratQ8BaseHom : ℚ →+* (Bool × Bool → ℚ) × Quaternion ℚ where
  toFun q := (fun _ ↦ q, (q : Quaternion ℚ))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp

private def ratQ8GroupHom : QuaternionGroup 2 →* (Bool × Bool → ℚ) × Quaternion ℚ where
  toFun g := (fun p ↦ q8CharHom p.1 p.2 g, q8QuatHom g)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp

private lemma ratQ8_commute (q : ℚ) (g : QuaternionGroup 2) :
    Commute (ratQ8BaseHom q) (ratQ8GroupHom g) := by
  rw [commute_iff_eq]
  refine Prod.ext (funext fun p ↦ mul_comm _ _) ?_
  exact Quaternion.coe_commute q (q8QuatHom g)

private noncomputable def ratQuaternionGroupTwoToProd :
    MonoidAlgebra ℚ (QuaternionGroup 2) →+* (Bool × Bool → ℚ) × Quaternion ℚ :=
  liftNCRingHom ratQ8BaseHom ratQ8GroupHom ratQ8_commute

private lemma ratQuaternionGroupTwoToProd_single (g : QuaternionGroup 2) (q : ℚ) :
    ratQuaternionGroupTwoToProd (single g q) =
      (fun p ↦ q * q8CharHom p.1 p.2 g, (q : Quaternion ℚ) * q8QuatHom g) := by
  rw [ratQuaternionGroupTwoToProd, liftNCRingHom_single]
  rfl

private lemma ratQuaternionGroupTwoToProd_apply_eval (x : MonoidAlgebra ℚ (QuaternionGroup 2)) :
    ratQuaternionGroupTwoToProd x =
      (fun p ↦ ∑ g : QuaternionGroup 2, x.coeff g * q8CharHom p.1 p.2 g,
        ∑ g : QuaternionGroup 2, (x.coeff g : Quaternion ℚ) * q8QuatHom g) := by
  have hx : x = ∑ g : QuaternionGroup 2, single g (x.coeff g) := by
    ext g
    rw [coeff_sum]
    simp
  conv_lhs => rw [hx, map_sum]
  simp only [ratQuaternionGroupTwoToProd_single]
  refine Prod.ext (funext fun p ↦ ?_) ?_
  · rw [Prod.fst_sum, Finset.sum_apply]
  · rw [Prod.snd_sum]

private lemma sum_quaternionGroupTwo {α : Type*} [AddCommMonoid α] (f : QuaternionGroup 2 → α) :
    ∑ g : QuaternionGroup 2, f g =
      f (.a 0) + f (.a 1) + f (.a 2) + f (.a 3) +
        f (.xa 0) + f (.xa 1) + f (.xa 2) + f (.xa 3) := by
  have : (Finset.univ : Finset (QuaternionGroup 2)) =
      {.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [← add_assoc]

/-- Wedderburn--Artin decomposition `ℚ[Q₈] ≃+* ℚ⁴ × ℍ[ℚ]` of the rational group algebra of the
quaternion group `Q₈ = QuaternionGroup 2`. -/
noncomputable def ratQuaternionGroupTwoEquiv :
    MonoidAlgebra ℚ (QuaternionGroup 2) ≃+* (Bool × Bool → ℚ) × Quaternion ℚ := by
  refine RingEquiv.ofBijective ratQuaternionGroupTwoToProd ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero ratQuaternionGroupTwoToProd).mpr fun x hx ↦ ?_
    rw [ratQuaternionGroupTwoToProd_apply_eval] at hx
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    have hff : (∑ g : QuaternionGroup 2, x.coeff g * q8CharHom false false g) = 0 :=
      congrFun h1 (false, false)
    have htf : (∑ g : QuaternionGroup 2, x.coeff g * q8CharHom true false g) = 0 :=
      congrFun h1 (true, false)
    have hft : (∑ g : QuaternionGroup 2, x.coeff g * q8CharHom false true g) = 0 :=
      congrFun h1 (false, true)
    have htt : (∑ g : QuaternionGroup 2, x.coeff g * q8CharHom true true g) = 0 :=
      congrFun h1 (true, true)
    rw [sum_quaternionGroupTwo] at hff htf hft htt
    rw [sum_quaternionGroupTwo] at h2
    have hre := congrArg QuaternionAlgebra.re h2
    have himI := congrArg QuaternionAlgebra.imI h2
    have himJ := congrArg QuaternionAlgebra.imJ h2
    have himK := congrArg QuaternionAlgebra.imK h2
    simp [q8CharHom_a, q8CharHom_xa, q8Sgn_zero, q8Sgn_one, q8Sgn_two, q8Sgn_three,
      q8QuatHom_a1, q8QuatHom_a2, q8QuatHom_a3,
      q8QuatHom_xa0, q8QuatHom_xa1, q8QuatHom_xa2, q8QuatHom_xa3]
      at hff htf hft htt hre himI himJ himK
    have ha0 : x.coeff 1 = 0 := by linarith
    have ha1 : x.coeff (.a 1) = 0 := by linarith
    have ha2 : x.coeff (.a 2) = 0 := by linarith
    have ha3 : x.coeff (.a 3) = 0 := by linarith
    have hx0 : x.coeff (.xa 0) = 0 := by linarith
    have hx1 : x.coeff (.xa 1) = 0 := by linarith
    have hx2 : x.coeff (.xa 2) = 0 := by linarith
    have hx3 : x.coeff (.xa 3) = 0 := by linarith
    have hzmod4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i ↦ by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    ext g
    rw [coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    rcases g with i | i <;> rcases hzmod4 i with rfl | rfl | rfl | rfl
    · rw [QuaternionGroup.a_zero]; exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
  · rintro ⟨c, q⟩
    set c00 : ℚ := c (false, false)
    set c10 : ℚ := c (true, false)
    set c01 : ℚ := c (false, true)
    set c11 : ℚ := c (true, true)
    set sA02 : ℚ := (c00 + c10 + c01 + c11) / 4
    set sA13 : ℚ := (c00 - c10 + c01 - c11) / 4
    set sX02 : ℚ := (c00 + c10 - c01 - c11) / 4
    set sX13 : ℚ := (c00 - c10 - c01 + c11) / 4
    refine ⟨single (.a 0) ((sA02 + q.re) / 2) + single (.a 2) ((sA02 - q.re) / 2) +
      single (.a 1) ((sA13 + q.imI) / 2) + single (.a 3) ((sA13 - q.imI) / 2) +
      single (.xa 0) ((sX02 + q.imJ) / 2) + single (.xa 2) ((sX02 - q.imJ) / 2) +
      single (.xa 1) ((sX13 - q.imK) / 2) + single (.xa 3) ((sX13 + q.imK) / 2), ?_⟩
    simp only [map_add, ratQuaternionGroupTwoToProd_single]
    ext p
    · rcases p with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;>
        simp [q8CharHom_a, q8CharHom_xa, q8Sgn_zero, q8Sgn_one, q8Sgn_two, q8Sgn_three,
          -QuaternionGroup.a_zero, c00, c10, c01, c11, sA02, sA13, sX02, sX13] <;> ring
    · simp [q8QuatHom_a0, q8QuatHom_a1, q8QuatHom_a2, q8QuatHom_a3,
        q8QuatHom_xa0, q8QuatHom_xa1, q8QuatHom_xa2, q8QuatHom_xa3, -QuaternionGroup.a_zero]
      ring
    · simp [q8QuatHom_a0, q8QuatHom_a1, q8QuatHom_a2, q8QuatHom_a3,
        q8QuatHom_xa0, q8QuatHom_xa1, q8QuatHom_xa2, q8QuatHom_xa3, -QuaternionGroup.a_zero]
      ring
    · simp [q8QuatHom_a0, q8QuatHom_a1, q8QuatHom_a2, q8QuatHom_a3,
        q8QuatHom_xa0, q8QuatHom_xa1, q8QuatHom_xa2, q8QuatHom_xa3, -QuaternionGroup.a_zero]
      ring
    · simp [q8QuatHom_a0, q8QuatHom_a1, q8QuatHom_a2, q8QuatHom_a3,
        q8QuatHom_xa0, q8QuatHom_xa1, q8QuatHom_xa2, q8QuatHom_xa3, -QuaternionGroup.a_zero]
      ring

/-- Separating witness: `ℚ[Q₈]` is reduced (via `ℚ[Q₈] ≃+* ℚ⁴ × ℍ[ℚ]`). -/
theorem isReduced_rat_quaternionGroupTwo :
    IsReduced (MonoidAlgebra ℚ (QuaternionGroup 2)) :=
  isReduced_of_injective ratQuaternionGroupTwoEquiv ratQuaternionGroupTwoEquiv.injective

/-- Separating witness: `ℚ≥0[Q₈]` is Chermnykh-reduced. -/
theorem isChermnykhReduced_nnrat_quaternionGroupTwo :
    IsChermnykhReduced (MonoidAlgebra ℚ≥0 (QuaternionGroup 2)) := by
  rw [isChermnykhReduced_iff_isReduced_grothendieck]
  let _ : IsReduced (MonoidAlgebra ℚ (QuaternionGroup 2)) := isReduced_rat_quaternionGroupTwo
  exact isReduced_of_injective
    (Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat (QuaternionGroup 2))
    (Algebra.GrothendieckAddGroup.monoidAlgebraNNRatEquivRat (QuaternionGroup 2)).injective

/-- Separating witness: `ℚ[Q₈]` has nonzero zero divisors (`e₊ * e₋ = 0`). -/
theorem not_noZeroDivisors_rat_quaternionGroupTwo :
    ¬ NoZeroDivisors (MonoidAlgebra ℚ (QuaternionGroup 2)) := by
  intro h
  set ePlus : MonoidAlgebra ℚ (QuaternionGroup 2) :=
    single (.a 0) (1 / 2) + single (.a 2) (1 / 2)
  set eMinus : MonoidAlgebra ℚ (QuaternionGroup 2) :=
    single (.a 0) (1 / 2) - single (.a 2) (1 / 2)
  have hne : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ QuaternionGroup.a 0 := by decide
  have hp : ePlus ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : MonoidAlgebra ℚ (QuaternionGroup 2) ↦ z.coeff (.a 0)) h0
    simp [ePlus, hne, -QuaternionGroup.a_zero] at hc
  have hm : eMinus ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : MonoidAlgebra ℚ (QuaternionGroup 2) ↦ z.coeff (.a 0)) h0
    simp [eMinus, hne, -QuaternionGroup.a_zero] at hc
  have hmul : ePlus * eMinus = 0 := by
    simp only [ePlus, eMinus, add_mul, mul_sub, single_mul_single, QuaternionGroup.a_mul_a]
    have h00 : (0 + 0 : ZMod 4) = 0 := by decide
    have h20 : (2 + 0 : ZMod 4) = 2 := by decide
    have h02 : (0 + 2 : ZMod 4) = 2 := by decide
    have h22 : (2 + 2 : ZMod 4) = 0 := by decide
    rw [h00, h20, h02, h22]
    abel
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact hp h0
  · exact hm h0

/-- Separating witness: `ℚ[Q₈]` is reduced and non-commutative, hence not centrally essential. -/
theorem not_isCentrallyEssential_rat_quaternionGroupTwo :
    ¬ IsCentrallyEssential (MonoidAlgebra ℚ (QuaternionGroup 2)) := by
  intro hce
  have _ : IsReduced (MonoidAlgebra ℚ (QuaternionGroup 2)) := isReduced_rat_quaternionGroupTwo
  have hcomm : IsMulCommutative (MonoidAlgebra ℚ (QuaternionGroup 2)) :=
    IsCentrallyEssential.isMulCommutative_of_isReduced
  have hq : single (QuaternionGroup.a 1 : QuaternionGroup 2) (1 : ℚ) *
      single (QuaternionGroup.xa 0) 1 =
      single (QuaternionGroup.xa 0) 1 * single (QuaternionGroup.a 1) 1 := mul_comm' _ _
  rw [single_mul_single, single_mul_single, mul_one, QuaternionGroup.a_mul_xa,
    QuaternionGroup.xa_mul_a] at hq
  have heq : (QuaternionGroup.xa (0 - 1) : QuaternionGroup 2) = QuaternionGroup.xa (0 + 1) :=
    (single_left_inj one_ne_zero).mp hq
  injection heq with hidx
  exact absurd hidx (by decide)

end MonoidAlgebra

namespace Algebra.GrothendieckAddGroup

/-- Separating witness: `Algebra.GrothendieckAddGroup (MonoidAlgebra ℚ≥0 (QuaternionGroup 2))` has
nonzero zero divisors, showing that the `NoZeroDivisors (GrothendieckAddGroup S)` hypothesis cannot
be omitted from `Semiring.IsCentrallyEssential.isMulCommutative_of_noZeroDivisors_grothendieck`. -/
theorem not_noZeroDivisors_nnrat_quaternionGroupTwo :
    ¬ NoZeroDivisors (GrothendieckAddGroup (MonoidAlgebra ℚ≥0 (QuaternionGroup 2))) := by
  intro h
  apply MonoidAlgebra.not_noZeroDivisors_rat_quaternionGroupTwo
  exact (monoidAlgebraNNRatEquivRat (QuaternionGroup 2)).symm.injective.noZeroDivisors _
    (map_zero _) (map_mul _)

/-- Separating witness: `Algebra.GrothendieckAddGroup (MonoidAlgebra ℚ≥0 (QuaternionGroup 2))` is
not centrally essential. -/
theorem not_isCentrallyEssential_nnrat_quaternionGroupTwo :
    ¬ IsCentrallyEssential (GrothendieckAddGroup (MonoidAlgebra ℚ≥0 (QuaternionGroup 2))) := by
  intro hce
  exact MonoidAlgebra.not_isCentrallyEssential_rat_quaternionGroupTwo
    (IsCentrallyEssential.of_ringEquiv
      (monoidAlgebraNNRatEquivRat (QuaternionGroup 2)))

end Algebra.GrothendieckAddGroup
