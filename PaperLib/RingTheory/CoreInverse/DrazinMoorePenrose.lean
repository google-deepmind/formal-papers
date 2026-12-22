module

public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.Algebra.Star.PartialIsometry

import Mathlib.Tactic.NoncommRing

/-!
# Involution and Compound Identities for Group and Moore–Penrose Inverses

This module establishes basic projection/partial-isometry characterizations and involution and
composition formulas for group (`a#`) and Moore–Penrose (`a†`) inverses in involutive semigroups,
monoids, and `StarRing`s:

1. **Star projections and partial isometries**: `StarRing.isStarProjection_iff_eq_mul_star_self`,
   `StarRing.isStarProjection_iff_eq_star_mul_self`,
   `StarRing.isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq`, and Mosić's
   projection characterization
   `StarRing.IsMoorePenroseInvertible.isPartialIsometry_iff_isStarProjection_mul_star`.
2. **Involution and double-inverse identities**: involution symmetry of Moore–Penrose and
   Drazin/group inverses (`StarRing.moorePenroseInverse_star`,
   `StarRing.IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse`,
   `StarRing.drazinInverse_star`), together with the explicit formulas
   `(a#)† = a† * a ^ 3 * a†` (`StarRing.moorePenroseInverse_drazinInverse`) and
   `(a†)# = star (a * a#) * a * star (a * a#)` (`StarRing.drazinInverse_moorePenroseInverse`)
   whenever `a` is both group invertible and Moore–Penrose invertible.

## Main declarations

- `StarRing.isStarProjection_iff_eq_mul_star_self`,
  `StarRing.isStarProjection_iff_eq_star_mul_self`.
- `StarRing.isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq`,
  `StarRing.IsMoorePenroseInvertible.isPartialIsometry_iff_star_eq`,
  `StarRing.IsMoorePenroseInvertible.isPartialIsometry_iff_isStarProjection_mul_star`,
  `StarRing.IsMoorePenroseInvertible.isPartialIsometry_iff_isStarProjection_star_mul`.
- `StarRing.moorePenroseInverse_star`,
  `StarRing.IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse`,
  `StarRing.drazinInverse_star`.
- `StarRing.moorePenroseInverse_drazinInverse`,
  `StarRing.drazinInverse_mul_moorePenroseInverse_drazinInverse`,
  `StarRing.moorePenroseInverse_drazinInverse_mul_drazinInverse`,
  `StarRing.drazinInverse_moorePenroseInverse`.

## References

* Hua Yao, Junchao Wei, *One sided a_idempotent, one sided a_equivalent and SEP elements in a
  ring with involution*, arXiv:2309.13642 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace StarRing

section ProjectionsAndPartialIsometries

/-- In any `Mul` with `StarMul`, `e` is a star projection if and only if `e = e * star e`. -/
theorem isStarProjection_iff_eq_mul_star_self {R : Type*} [Mul R] [StarMul R] {e : R} :
    IsStarProjection e ↔ e = e * star e := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · rw [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]
  · have hsa : star e = e := by
      calc star e = star (e * star e) := by rw [← he]
        _ = star (star e) * star e := star_mul e (star e)
        _ = e * star e := by rw [star_star]
        _ = e := he.symm
    refine ⟨?_, hsa⟩
    calc e * e = e * star e := by rw [hsa]
      _ = e := he.symm

/-- In any `Mul` with `StarMul`, `e` is a star projection if and only if `e = star e * e`. -/
theorem isStarProjection_iff_eq_star_mul_self {R : Type*} [Mul R] [StarMul R] {e : R} :
    IsStarProjection e ↔ e = star e * e := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · rw [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]
  · have hsa : star e = e := by
      calc star e = star (star e * e) := by rw [← he]
        _ = star e * star (star e) := star_mul (star e) e
        _ = star e * e := by rw [star_star]
        _ = e := he.symm
    refine ⟨?_, hsa⟩
    calc e * e = star e * e := by rw [hsa]
      _ = e := he.symm

/-- An element `a` of a `StarMul` semigroup with zero is a partial isometry (`a * star a * a = a`)
if and only if `a` is Moore–Penrose invertible and `star a = moorePenroseInverse a`. -/
theorem isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq
    {R : Type*} [Semigroup R] [Zero R] [StarMul R] {a : R} :
    IsStarPartialIsometry a ↔ IsMoorePenroseInvertible a ∧ star a = moorePenroseInverse a := by
  refine ⟨fun ha ↦ ?_, fun ⟨ha, hst⟩ ↦ ?_⟩
  · have hmp : IsMoorePenroseInverse a (star a) := by
      rw [isMoorePenroseInverse_iff]
      refine ⟨ha.mul_star_mul_self, ?_, ?_, ?_⟩
      · simpa only [star_mul, star_star, mul_assoc] using congrArg star ha.mul_star_mul_self
      · rw [star_mul, star_star]
      · rw [star_mul, star_star]
    exact ⟨hmp.isMoorePenroseInvertible, hmp.eq_moorePenroseInverse⟩
  · rw [isStarPartialIsometry_iff, hst]
    exact (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse ha).1

/-- When `a` is Moore–Penrose invertible, `a` is a partial isometry if and only if
`star a = moorePenroseInverse a`. -/
theorem IsMoorePenroseInvertible.isPartialIsometry_iff_star_eq
    {R : Type*} [Semigroup R] [Zero R] [StarMul R] {a : R} (ha : IsMoorePenroseInvertible a) :
    IsStarPartialIsometry a ↔ star a = moorePenroseInverse a := by
  rw [isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ha, h⟩⟩

/-- When `a` is Moore–Penrose invertible in a `StarMul` semigroup, `a` is a partial isometry if
and only if `a * star a` is a star projection (Mosić, 2018). -/
theorem IsMoorePenroseInvertible.isPartialIsometry_iff_isStarProjection_mul_star
    {R : Type*} [Semigroup R] [Zero R] [StarMul R] {a : R} (ha : IsMoorePenroseInvertible a) :
    IsStarPartialIsometry a ↔ IsStarProjection (a * star a) := by
  refine ⟨fun hpi ↦ hpi.isStarProjection_mul_star_self, fun hproj ↦ ?_⟩
  rw [isStarPartialIsometry_iff]
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse ha
  rw [isMoorePenroseInverse_iff] at hmp
  have h1 : star a * star (moorePenroseInverse a) = moorePenroseInverse a * a := by
    rw [← star_mul, hmp.2.2.2]
  have h2 : a * moorePenroseInverse a * a = a := hmp.1
  calc a * star a * a
      = a * star a * (a * moorePenroseInverse a * a) := by rw [h2]
    _ = (a * star a) * (a * (star a * star (moorePenroseInverse a))) := by
        rw [h1]; simp only [mul_assoc]
    _ = ((a * star a) * (a * star a)) * star (moorePenroseInverse a) := by simp only [mul_assoc]
    _ = (a * star a) * star (moorePenroseInverse a) := by rw [hproj.isIdempotentElem.eq]
    _ = a * (star a * star (moorePenroseInverse a)) := mul_assoc _ _ _
    _ = a * (moorePenroseInverse a * a) := by rw [h1]
    _ = a := by rw [← mul_assoc, h2]

/-- When `a` is Moore–Penrose invertible in a `StarMul` semigroup, `a` is a partial isometry if
and only if `star a * a` is a star projection (Mosić, 2018). -/
theorem IsMoorePenroseInvertible.isPartialIsometry_iff_isStarProjection_star_mul
    {R : Type*} [Semigroup R] [Zero R] [StarMul R] {a : R} (ha : IsMoorePenroseInvertible a) :
    IsStarPartialIsometry a ↔ IsStarProjection (star a * a) := by
  refine ⟨fun hpi ↦ hpi.isStarProjection_star_mul_self, fun hproj ↦ ?_⟩
  rw [isStarPartialIsometry_iff]
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse ha
  rw [isMoorePenroseInverse_iff] at hmp
  have h1 : star (moorePenroseInverse a) * star a = a * moorePenroseInverse a := by
    rw [← star_mul, hmp.2.2.1]
  calc a * star a * a
      = (a * moorePenroseInverse a * a) * star a * a := by rw [hmp.1]
    _ = ((a * moorePenroseInverse a) * a) * (star a * a) := by simp only [mul_assoc]
    _ = ((star (moorePenroseInverse a) * star a) * a) * (star a * a) := by rw [h1]
    _ = star (moorePenroseInverse a) * ((star a * a) * (star a * a)) := by simp only [mul_assoc]
    _ = star (moorePenroseInverse a) * (star a * a) := by rw [hproj.isIdempotentElem.eq]
    _ = (star (moorePenroseInverse a) * star a) * a := (mul_assoc _ _ _).symm
    _ = a * moorePenroseInverse a * a := by rw [h1]
    _ = a := hmp.1

end ProjectionsAndPartialIsometries

section InvolutionAndDoubleInverses

/-- Involution symmetry for `IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_star_iff {R : Type*} [Semigroup R] [StarMul R] {a y : R} :
    IsMoorePenroseInverse (star a) (star y) ↔ IsMoorePenroseInverse a y := by
  rw [isMoorePenroseInverse_iff, isMoorePenroseInverse_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [mul_assoc]; simpa only [star_mul, star_star] using congrArg star h1
  · rw [mul_assoc]; simpa only [star_mul, star_star] using congrArg star h2
  · have h := congrArg star h4; simpa only [star_mul, star_star] using h
  · have h := congrArg star h3; simpa only [star_mul, star_star] using h
  · rw [mul_assoc]; simpa only [star_mul] using congrArg star h1
  · rw [mul_assoc]; simpa only [star_mul] using congrArg star h2
  · rw [← star_mul y a, star_star, h4]
  · rw [← star_mul a y, star_star, h3]

/-- Involution symmetry for `IsMoorePenroseInvertible`. -/
theorem isMoorePenroseInvertible_star_iff {R : Type*} [Semigroup R] [StarMul R] {a : R} :
    IsMoorePenroseInvertible (star a) ↔ IsMoorePenroseInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨star y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨star y, isMoorePenroseInverse_star_iff.mpr hy⟩⟩
  rwa [← isMoorePenroseInverse_star_iff, star_star]

/-- Involution formula `(a*)† = (a†)*` in any `StarMul` semigroup with `0` and `star 0 = 0`. -/
theorem moorePenroseInverse_star {R : Type*} [Semigroup R] [Zero R] [StarMul R]
    (h0 : star (0 : R) = 0) (a : R) :
    moorePenroseInverse (star a) = star (moorePenroseInverse a) := by
  by_cases ha : IsMoorePenroseInvertible a
  · have h := isMoorePenroseInverse_star_iff.mpr
      (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse ha)
    exact h.eq_moorePenroseInverse.symm
  · have hsa : ¬ IsMoorePenroseInvertible (star a) := by
      rwa [isMoorePenroseInvertible_star_iff]
    rw [moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible hsa,
      moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible ha, h0]

/-- Commutation symmetry of `IsMoorePenroseInverse`: `y` is a Moore–Penrose inverse of `a` if and
only if `a` is a Moore–Penrose inverse of `y`. -/
theorem isMoorePenroseInverse_symm {R : Type*} [Mul R] [Star R] {a y : R} :
    IsMoorePenroseInverse a y ↔ IsMoorePenroseInverse y a := by
  simp only [isMoorePenroseInverse_iff]
  tauto

/-- Involutive property `(a†)† = a` whenever `a` is Moore–Penrose invertible. -/
theorem IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse
    {R : Type*} [Semigroup R] [Zero R] [StarMul R] {a : R} (ha : IsMoorePenroseInvertible a) :
    StarRing.moorePenroseInverse (StarRing.moorePenroseInverse a) = a :=
  (isMoorePenroseInverse_symm.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse
      ha)).eq_moorePenroseInverse.symm

/-- Involution symmetry for `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_star_iff {R : Type*} [Monoid R] [StarMul R] {a x : R} {k : ℕ} :
    IsDrazinInverseOf (star a) (star x) k ↔ IsDrazinInverseOf a x k := by
  rw [isDrazinInverseOf_iff, isDrazinInverseOf_iff]
  refine ⟨fun ⟨hc, hx, hp⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hc, hx, hp⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · change a * x = x * a
    have h := congrArg star hc.eq
    simpa only [star_mul, star_star] using h.symm
  · simpa only [star_mul, star_star, mul_assoc] using congrArg star hx
  · have hc' : Commute a x := by
      change a * x = x * a
      have hh := congrArg star hc.eq
      simpa only [star_mul, star_star] using hh.symm
    have h := congrArg star hp
    rw [star_mul, star_mul, star_pow, star_star, star_star] at h
    calc a ^ k * x * a = a * (a ^ k * x) := by
          rw [mul_assoc, hc'.symm.eq, ← mul_assoc, ← pow_succ, pow_succ', mul_assoc]
      _ = a * (x * a ^ k) := by rw [(hc'.symm.pow_right k).eq]
      _ = a ^ k := h
  · change star a * star x = star x * star a
    rw [← star_mul x a, ← star_mul a x, hc.eq]
  · simpa only [star_mul, mul_assoc] using congrArg star hx
  · have hc' : Commute (star a) (star x) := by
      change star a * star x = star x * star a
      rw [← star_mul x a, ← star_mul a x, hc.eq]
    have h := congrArg star hp
    rw [star_mul, star_mul, star_pow] at h
    calc (star a) ^ k * star x * star a
        = star a * ((star a) ^ k * star x) := by
          rw [mul_assoc, hc'.symm.eq, ← mul_assoc, ← pow_succ, pow_succ', mul_assoc]
      _ = star a * (star x * (star a) ^ k) := by rw [(hc'.symm.pow_right k).eq]
      _ = (star a) ^ k := h

/-- Involution symmetry for `IsGroupInvertible`. -/
theorem isGroupInvertible_star_iff {R : Type*} [Monoid R] [StarMul R] {a : R} :
    IsGroupInvertible (star a) ↔ IsGroupInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨star y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨star y, isDrazinInverseOf_star_iff.mpr hy⟩⟩
  rwa [← isDrazinInverseOf_star_iff, star_star]

/-- Involution formula `(a^d)* = (a*)^d` in a `StarMul` monoid with zero and `star 0 = 0`. -/
theorem drazinInverse_star {R : Type*} [Monoid R] [Zero R] [StarMul R]
    (h0 : star (0 : R) = 0) (a : R) :
    drazinInverse (star a) = star (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · obtain ⟨x, k, hx⟩ := ha
    have hst : IsDrazinInverseOf (star a) (star x) k := isDrazinInverseOf_star_iff.mpr hx
    rw [← hx.eq_drazinInverse, ← hst.eq_drazinInverse]
  · have hsa : ¬ IsDrazinInvertible (star a) := by
      intro ⟨y, k, hy⟩
      exact ha ⟨star y, k, isDrazinInverseOf_star_iff.mp (by simpa only [star_star] using hy)⟩
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hsa,
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha, h0]

/-- When `a` is group invertible, `drazinInverse a` is an index-`1` Drazin inverse of `a`. -/
theorem IsGroupInvertible.isDrazinInverseOf_drazinInverse {R : Type*} [Monoid R] [Zero R]
    {a : R} (ha : IsGroupInvertible a) : IsDrazinInverseOf a (drazinInverse a) 1 := by
  obtain ⟨x, hx⟩ := isGroupInvertible_iff.mp ha
  rwa [hx.eq_drazinInverse] at hx

/-- Commutation `a * a# = a# * a`. -/
theorem IsGroupInvertible.mul_drazinInverse_eq {R : Type*} [Monoid R] [Zero R] {a : R}
    (ha : IsGroupInvertible a) : a * drazinInverse a = drazinInverse a * a :=
  (IsGroupInvertible.isDrazinInverseOf_drazinInverse ha).commute.eq

/-- Inner equation `a * a# * a = a` for a group-invertible element. -/
theorem IsGroupInvertible.mul_drazinInverse_mul {R : Type*} [Monoid R] [Zero R] {a : R}
    (ha : IsGroupInvertible a) : a * drazinInverse a * a = a := by
  have h := (IsGroupInvertible.isDrazinInverseOf_drazinInverse ha).pow_mul_self
  simpa only [pow_one] using h

/-- Outer equation `a# * a * a# = a#` for a group-invertible element. -/
theorem IsGroupInvertible.drazinInverse_mul_drazinInverse {R : Type*} [Monoid R] [Zero R]
    {a : R} (ha : IsGroupInvertible a) : drazinInverse a * a * drazinInverse a = drazinInverse a :=
  (IsGroupInvertible.isDrazinInverseOf_drazinInverse ha).mul_self

/-- Square-absorption `a# * a ^ 2 = a` for a group-invertible element. -/
theorem IsGroupInvertible.drazinInverse_mul_sq {R : Type*} [Monoid R] [Zero R] {a : R}
    (ha : IsGroupInvertible a) : drazinInverse a * a ^ 2 = a := by
  have h := (IsGroupInvertible.isDrazinInverseOf_drazinInverse ha).mul_pow_succ_eq_pow le_rfl
  simpa only [pow_one] using h

/-- Square-absorption `a ^ 2 * a# = a` for a group-invertible element. -/
theorem IsGroupInvertible.sq_mul_drazinInverse {R : Type*} [Monoid R] [Zero R] {a : R}
    (ha : IsGroupInvertible a) : a ^ 2 * drazinInverse a = a := by
  have h := (IsGroupInvertible.isDrazinInverseOf_drazinInverse ha).pow_succ_mul_eq_pow le_rfl
  simpa only [pow_one] using h

/-- `a# = (a#)^2 * a` for a group-invertible element. -/
theorem IsGroupInvertible.drazinInverse_eq_sq_mul {R : Type*} [Monoid R] [Zero R] {a : R}
    (ha : IsGroupInvertible a) : drazinInverse a = drazinInverse a ^ 2 * a := by
  calc drazinInverse a = drazinInverse a * (a * drazinInverse a) := by
        rw [← mul_assoc, IsGroupInvertible.drazinInverse_mul_drazinInverse ha]
    _ = drazinInverse a * (drazinInverse a * a) := by
        rw [IsGroupInvertible.mul_drazinInverse_eq ha]
    _ = drazinInverse a ^ 2 * a := by rw [sq, mul_assoc]

/-- `a# = a * (a#)^2` for a group-invertible element. -/
theorem IsGroupInvertible.drazinInverse_eq_mul_sq {R : Type*} [Monoid R] [Zero R] {a : R}
    (ha : IsGroupInvertible a) : drazinInverse a = a * drazinInverse a ^ 2 := by
  calc drazinInverse a = (drazinInverse a * a) * drazinInverse a :=
        (IsGroupInvertible.drazinInverse_mul_drazinInverse ha).symm
    _ = (a * drazinInverse a) * drazinInverse a := by
        rw [IsGroupInvertible.mul_drazinInverse_eq ha]
    _ = a * drazinInverse a ^ 2 := by rw [sq, mul_assoc]

/-- For `a ∈ R# ∩ R†`, `a# * (a† * a) = a#`. -/
theorem drazinInverse_mul_moorePenroseInverse_mul {R : Type*} [Monoid R] [Zero R] [Star R]
    {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    drazinInverse a * (moorePenroseInverse a * a) = drazinInverse a := by
  have hmp := (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm).1
  calc drazinInverse a * (moorePenroseInverse a * a)
      = (drazinInverse a ^ 2 * a) * (moorePenroseInverse a * a) := by
        rw [← IsGroupInvertible.drazinInverse_eq_sq_mul hg]
    _ = drazinInverse a ^ 2 * (a * moorePenroseInverse a * a) := by simp only [mul_assoc]
    _ = drazinInverse a ^ 2 * a := by rw [hmp]
    _ = drazinInverse a := (IsGroupInvertible.drazinInverse_eq_sq_mul hg).symm

/-- For `a ∈ R# ∩ R†`, `(a * a†) * a# = a#`. -/
theorem mul_moorePenroseInverse_mul_drazinInverse {R : Type*} [Monoid R] [Zero R] [Star R]
    {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    (a * moorePenroseInverse a) * drazinInverse a = drazinInverse a := by
  have hmp := (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm).1
  calc (a * moorePenroseInverse a) * drazinInverse a
      = (a * moorePenroseInverse a) * (a * drazinInverse a ^ 2) := by
        rw [← IsGroupInvertible.drazinInverse_eq_mul_sq hg]
    _ = (a * moorePenroseInverse a * a) * drazinInverse a ^ 2 := by simp only [mul_assoc]
    _ = a * drazinInverse a ^ 2 := by rw [hmp]
    _ = drazinInverse a := (IsGroupInvertible.drazinInverse_eq_mul_sq hg).symm

/-- For `a ∈ R# ∩ R†`, `(a† * a) * (a#)* = (a#)*`. -/
theorem moorePenroseInverse_mul_mul_star_drazinInverse {R : Type*} [Monoid R] [Zero R]
    [StarMul R] {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    (moorePenroseInverse a * a) * star (drazinInverse a) = star (drazinInverse a) := by
  have hsa : star (moorePenroseInverse a * a) = moorePenroseInverse a * a :=
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm).2.2.2
  calc (moorePenroseInverse a * a) * star (drazinInverse a)
      = star (moorePenroseInverse a * a) * star (drazinInverse a) := by rw [hsa]
    _ = star (drazinInverse a * (moorePenroseInverse a * a)) := (star_mul _ _).symm
    _ = star (drazinInverse a) := by rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]

/-- For `a ∈ R# ∩ R†`, `(a * a#)* * a† = a†`. -/
theorem star_mul_drazinInverse_mul_moorePenroseInverse {R : Type*} [Monoid R] [Zero R]
    [StarMul R] {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star (a * drazinInverse a) * moorePenroseInverse a = moorePenroseInverse a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have h4 : (moorePenroseInverse a * a) * (a * drazinInverse a) = moorePenroseInverse a * a := by
    rw [mul_assoc, ← mul_assoc a a, ← sq, IsGroupInvertible.sq_mul_drazinInverse hg]
  have hst := congrArg star h4
  rw [star_mul, hmp.2.2.2] at hst
  calc star (a * drazinInverse a) * moorePenroseInverse a
      = star (a * drazinInverse a) * (moorePenroseInverse a * a * moorePenroseInverse a) := by
        rw [hmp.2.1]
    _ = (star (a * drazinInverse a) * (moorePenroseInverse a * a)) * moorePenroseInverse a :=
        (mul_assoc _ _ _).symm
    _ = (moorePenroseInverse a * a) * moorePenroseInverse a := by rw [hst]
    _ = moorePenroseInverse a := hmp.2.1

/-- For `a ∈ R# ∩ R†`, `a† * (a * a#)* = a†`. -/
theorem moorePenroseInverse_mul_star_mul_drazinInverse {R : Type*} [Monoid R] [Zero R]
    [StarMul R] {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    moorePenroseInverse a * star (a * drazinInverse a) = moorePenroseInverse a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have h1 : (a * drazinInverse a) * (a * moorePenroseInverse a) = a * moorePenroseInverse a := by
    rw [← mul_assoc (a * drazinInverse a), IsGroupInvertible.mul_drazinInverse_mul hg]
  have h2 :
      (a * moorePenroseInverse a) * star (a * drazinInverse a) = a * moorePenroseInverse a := by
    have hst := congrArg star h1
    rwa [star_mul, hmp.2.2.1] at hst
  calc moorePenroseInverse a * star (a * drazinInverse a)
      = (moorePenroseInverse a * (a * moorePenroseInverse a)) * star (a * drazinInverse a) := by
        rw [← mul_assoc, hmp.2.1]
    _ = moorePenroseInverse a * ((a * moorePenroseInverse a) * star (a * drazinInverse a)) :=
        mul_assoc _ _ _
    _ = moorePenroseInverse a * (a * moorePenroseInverse a) := by rw [h2]
    _ = moorePenroseInverse a := by rw [← mul_assoc, hmp.2.1]

/-- Power identity `(a#)^k * a^k = a * a#` for `k ≥ 1` and group-invertible `a`. -/
theorem IsGroupInvertible.drazinInverse_pow_mul_pow {R : Type*} [Monoid R] [Zero R] {a : R}
    (ha : IsGroupInvertible a) {k : ℕ} (hk : 1 ≤ k) :
    drazinInverse a ^ k * a ^ k = a * drazinInverse a := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa only [pow_one] using (IsGroupInvertible.mul_drazinInverse_eq ha).symm
  | succ m _ ih =>
    have hcomm : drazinInverse a * a ^ m = a ^ m * drazinInverse a :=
      ((IsGroupInvertible.isDrazinInverseOf_drazinInverse ha).commute.symm.pow_right m).eq
    calc drazinInverse a ^ (m + 1) * a ^ (m + 1)
        = (drazinInverse a ^ m * drazinInverse a) * (a ^ m * a) := by rw [pow_succ, pow_succ]
      _ = drazinInverse a ^ m * (drazinInverse a * a ^ m) * a := by simp only [mul_assoc]
      _ = drazinInverse a ^ m * (a ^ m * drazinInverse a) * a := by rw [hcomm]
      _ = (drazinInverse a ^ m * a ^ m) * (drazinInverse a * a) := by simp only [mul_assoc]
      _ = (a * drazinInverse a) * (a * drazinInverse a) := by
          rw [ih, IsGroupInvertible.mul_drazinInverse_eq ha]
      _ = a * drazinInverse a := by
          rw [← mul_assoc (a * drazinInverse a), IsGroupInvertible.mul_drazinInverse_mul ha]

/-- Starred power identity `(star (a#))^k * (star a)^k = star (a * a#)` for `k ≥ 1`. -/
theorem IsGroupInvertible.star_drazinInverse_pow_mul_star_pow {R : Type*} [Monoid R] [Zero R]
    [StarMul R] {a : R} (ha : IsGroupInvertible a) {k : ℕ} (hk : 1 ≤ k) :
    star (drazinInverse a) ^ k * star a ^ k = star (a * drazinInverse a) := by
  have hcomm : a ^ k * drazinInverse a ^ k = drazinInverse a ^ k * a ^ k :=
    ((IsGroupInvertible.isDrazinInverseOf_drazinInverse ha).commute.pow_pow k k).eq
  rw [← star_pow, ← star_pow, ← star_mul, hcomm,
    IsGroupInvertible.drazinInverse_pow_mul_pow ha hk]

/-- When `a ∈ R# ∩ R†`, `a† * a ^ 3 * a†` is the Moore–Penrose inverse of `drazinInverse a`. -/
theorem isMoorePenroseInverse_drazinInverse {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsMoorePenroseInverse (drazinInverse a)
      (moorePenroseInverse a * a ^ 3 * moorePenroseInverse a) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have h13 : IsOneThreeInverse (drazinInverse a) (a ^ 2 * moorePenroseInverse a) := by
    rw [isOneThreeInverse_iff]
    have hprod : drazinInverse a * (a ^ 2 * moorePenroseInverse a) = a * moorePenroseInverse a := by
      rw [← mul_assoc, IsGroupInvertible.drazinInverse_mul_sq hg]
    refine ⟨?_, ?_⟩
    · rw [hprod, mul_moorePenroseInverse_mul_drazinInverse hg hm]
    · rw [hprod, hmp.2.2.1]
  have h14 : IsOneFourInverse (drazinInverse a) (moorePenroseInverse a * a ^ 2) := by
    rw [isOneFourInverse_iff]
    have hprod : (moorePenroseInverse a * a ^ 2) * drazinInverse a = moorePenroseInverse a * a := by
      rw [mul_assoc, IsGroupInvertible.sq_mul_drazinInverse hg]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc (drazinInverse a), hprod, drazinInverse_mul_moorePenroseInverse_mul hg hm]
    · rw [hprod, hmp.2.2.2]
  have hform :
      (moorePenroseInverse a * a ^ 2) * drazinInverse a * (a ^ 2 * moorePenroseInverse a) =
        moorePenroseInverse a * a ^ 3 * moorePenroseInverse a := by
    calc (moorePenroseInverse a * a ^ 2) * drazinInverse a * (a ^ 2 * moorePenroseInverse a)
        = (moorePenroseInverse a * (a ^ 2 * drazinInverse a)) *
            (a ^ 2 * moorePenroseInverse a) := by simp only [mul_assoc]
      _ = (moorePenroseInverse a * a) * (a ^ 2 * moorePenroseInverse a) := by
          rw [IsGroupInvertible.sq_mul_drazinInverse hg]
      _ = moorePenroseInverse a * (a * a ^ 2) * moorePenroseInverse a := by
          simp only [mul_assoc]
      _ = moorePenroseInverse a * a ^ 3 * moorePenroseInverse a := by
          rw [← pow_succ' a 2]
  rw [← hform]
  exact isMoorePenroseInverse_mul_of_oneFour_of_oneThree h13 h14

/-- When `a ∈ R# ∩ R†`, `drazinInverse a` is Moore–Penrose invertible. -/
theorem isMoorePenroseInvertible_drazinInverse {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsMoorePenroseInvertible (drazinInverse a) :=
  (isMoorePenroseInverse_drazinInverse hg hm).isMoorePenroseInvertible

/-- Explicit formula `(a#)† = a† * a ^ 3 * a†` when `a ∈ R# ∩ R†`. -/
theorem moorePenroseInverse_drazinInverse {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    moorePenroseInverse (drazinInverse a) =
      moorePenroseInverse a * a ^ 3 * moorePenroseInverse a :=
  (isMoorePenroseInverse_drazinInverse hg hm).eq_moorePenroseInverse.symm

/-- Projection identity `a# * (a#)† = a * a†` when `a ∈ R# ∩ R†`. -/
theorem drazinInverse_mul_moorePenroseInverse_drazinInverse {R : Type*} [Monoid R] [Zero R]
    [StarMul R] {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    drazinInverse a * moorePenroseInverse (drazinInverse a) = a * moorePenroseInverse a := by
  have h1 : IsOneThreeInverse (drazinInverse a) (moorePenroseInverse (drazinInverse a)) :=
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse
      (isMoorePenroseInvertible_drazinInverse hg hm)).isOneThreeInverse
  have h2 : IsOneThreeInverse (drazinInverse a) (a ^ 2 * moorePenroseInverse a) := by
    rw [isOneThreeInverse_iff]
    have hprod : drazinInverse a * (a ^ 2 * moorePenroseInverse a) = a * moorePenroseInverse a := by
      rw [← mul_assoc, IsGroupInvertible.drazinInverse_mul_sq hg]
    exact ⟨by rw [hprod, mul_moorePenroseInverse_mul_drazinInverse hg hm],
      by rw [hprod,
        (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm).2.2.1]⟩
  calc drazinInverse a * moorePenroseInverse (drazinInverse a)
      = drazinInverse a * (a ^ 2 * moorePenroseInverse a) := h1.mul_eq_mul h2
    _ = a * moorePenroseInverse a := by rw [← mul_assoc, IsGroupInvertible.drazinInverse_mul_sq hg]

/-- Projection identity `(a#)† * a# = a† * a` when `a ∈ R# ∩ R†`. -/
theorem moorePenroseInverse_drazinInverse_mul_drazinInverse {R : Type*} [Monoid R] [Zero R]
    [StarMul R] {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    moorePenroseInverse (drazinInverse a) * drazinInverse a = moorePenroseInverse a * a := by
  have h1 : IsOneFourInverse (drazinInverse a) (moorePenroseInverse (drazinInverse a)) :=
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse
      (isMoorePenroseInvertible_drazinInverse hg hm)).isOneFourInverse
  have h2 : IsOneFourInverse (drazinInverse a) (moorePenroseInverse a * a ^ 2) := by
    rw [isOneFourInverse_iff]
    have hprod :
        (moorePenroseInverse a * a ^ 2) * drazinInverse a = moorePenroseInverse a * a := by
      rw [mul_assoc, IsGroupInvertible.sq_mul_drazinInverse hg]
    exact ⟨by
        rw [mul_assoc (drazinInverse a), hprod, drazinInverse_mul_moorePenroseInverse_mul hg hm],
      by rw [hprod,
        (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm).2.2.2]⟩
  calc moorePenroseInverse (drazinInverse a) * drazinInverse a
      = (moorePenroseInverse a * a ^ 2) * drazinInverse a := h1.mul_eq_mul h2
    _ = moorePenroseInverse a * a := by rw [mul_assoc, IsGroupInvertible.sq_mul_drazinInverse hg]

/-- When `a ∈ R# ∩ R†`, `star (a * a#) * a * star (a * a#)` is the group inverse of `a†`. -/
theorem isDrazinInverseOf_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsDrazinInverseOf (moorePenroseInverse a)
      (star (a * drazinInverse a) * a * star (a * drazinInverse a)) 1 := by
  set p := star (a * drazinInverse a)
  have hp_idem : p * p = p := by
    have hidem : (a * drazinInverse a) * (a * drazinInverse a) = a * drazinInverse a := by
      rw [← mul_assoc (a * drazinInverse a), IsGroupInvertible.mul_drazinInverse_mul hg]
    simpa only [p, star_mul] using congrArg star hidem
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have hpd : p * moorePenroseInverse a = moorePenroseInverse a :=
    star_mul_drazinInverse_mul_moorePenroseInverse hg hm
  have hdp : moorePenroseInverse a * p = moorePenroseInverse a :=
    moorePenroseInverse_mul_star_mul_drazinInverse hg hm
  have hpa : p * (a * moorePenroseInverse a) = p := by
    have h1 : (a * moorePenroseInverse a) * (a * drazinInverse a) = a * drazinInverse a := by
      calc (a * moorePenroseInverse a) * (a * drazinInverse a)
          = ((a * moorePenroseInverse a) * a) * drazinInverse a := by simp only [mul_assoc]
        _ = a * drazinInverse a := by rw [hmp.1]
    have hst := congrArg star h1
    rw [star_mul, hmp.2.2.1] at hst
    exact hst
  have hdap : (moorePenroseInverse a * a) * p = p := by
    have h1 : (a * drazinInverse a) * (moorePenroseInverse a * a) = a * drazinInverse a := by
      calc (a * drazinInverse a) * (moorePenroseInverse a * a)
          = (drazinInverse a * a) * (moorePenroseInverse a * a) := by
            rw [IsGroupInvertible.mul_drazinInverse_eq hg]
        _ = drazinInverse a * (a * moorePenroseInverse a * a) := by simp only [mul_assoc]
        _ = drazinInverse a * a := by rw [hmp.1]
        _ = a * drazinInverse a := (IsGroupInvertible.mul_drazinInverse_eq hg).symm
    have hst := congrArg star h1
    rw [star_mul, hmp.2.2.2] at hst
    exact hst
  have hleft : moorePenroseInverse a * (p * a * p) = p := by
    calc moorePenroseInverse a * (p * a * p)
        = ((moorePenroseInverse a * p) * a) * p := by simp only [mul_assoc]
      _ = (moorePenroseInverse a * a) * p := by rw [hdp]
      _ = p := hdap
  have hright : (p * a * p) * moorePenroseInverse a = p := by
    calc (p * a * p) * moorePenroseInverse a
        = p * a * (p * moorePenroseInverse a) := mul_assoc _ _ _
      _ = p * (a * moorePenroseInverse a) := by rw [hpd, mul_assoc]
      _ = p := hpa
  refine ⟨hleft.trans hright.symm, ?_, ?_⟩
  · calc (p * a * p) * moorePenroseInverse a * (p * a * p)
        = (p * a * p) * (moorePenroseInverse a * (p * a * p)) := by simp only [mul_assoc]
      _ = (p * a * p) * p := by rw [hleft]
      _ = p * a * (p * p) := by simp only [mul_assoc]
      _ = p * a * p := by rw [hp_idem]
  · rw [pow_one]
    calc moorePenroseInverse a * (p * a * p) * moorePenroseInverse a
        = p * moorePenroseInverse a := by rw [hleft]
      _ = moorePenroseInverse a := hpd

/-- When `a ∈ R# ∩ R†`, `moorePenroseInverse a` is group invertible. -/
theorem isGroupInvertible_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsGroupInvertible (moorePenroseInverse a) :=
  ⟨_, isDrazinInverseOf_moorePenroseInverse hg hm⟩

/-- Explicit formula `(a†)# = (a * a#)* * a * (a * a#)*` when `a ∈ R# ∩ R†`. -/
theorem drazinInverse_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    drazinInverse (moorePenroseInverse a) =
      star (a * drazinInverse a) * a * star (a * drazinInverse a) :=
  (isDrazinInverseOf_moorePenroseInverse hg hm).eq_drazinInverse.symm

end InvolutionAndDoubleInverses

end StarRing
