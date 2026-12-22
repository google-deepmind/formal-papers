module

public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.TFAE

/-!
# Core and Dual Core Inverses in Monoids and Rings with Involution

This module develops Rakić–Dinčić–Djordjević core and dual core inverses across `StarMul` monoids,
`StarMul` monoids with zero, and unital `StarRing`s:

1. **Five-equation and three-equation characterizations**: `StarRing.IsCoreInverseOf`,
   `StarRing.IsCoreInvertible`, `StarRing.IsDualCoreInverseOf`, `StarRing.IsDualCoreInvertible`,
   the Xu–Chen–Zhang three-equation reductions (`isCoreInverseOf_iff_three_eqs`,
   `isDualCoreInverseOf_iff_three_eqs`), and involution duality
   (`isDualCoreInverseOf_iff_isCoreInverseOf_star`).
2. **Uniqueness and group-inverse plus Penrose decompositions**: every core inverse `x` of `a` is a
   `{1,3}`-inverse whose product `x ^ 2 * a` is the group inverse of `a`, yielding uniqueness,
   chosen witnesses `StarRing.coreInverse` and `StarRing.dualCoreInverse`, and the decomposition
   characterizations `a ∈ R^{#⃝} ↔ a ∈ R^# ∩ R^{1,3}` (`a^{#⃝} = a^# * a * a^{(1,3)}`) and
   `a ∈ R_{#⃝} ↔ a ∈ R^# ∩ R^{1,4}` (`a_{#⃝} = a^{(1,4)} * a * a^#`).
3. **Baksalary–Trenkler principal-ideal characterizations in `StarRing`s**: equivalence with
   `a * x * a = a ∧ x R = a R ∧ R x = R a*` (`isCoreInverseOf_iff_span`) and its dual
   (`isDualCoreInverseOf_iff_span`).

## Main declarations

- `StarRing.IsCoreInverseOf`, `StarRing.IsCoreInvertible`, `StarRing.coreInverse`,
  `StarRing.IsDualCoreInverseOf`, `StarRing.IsDualCoreInvertible`, `StarRing.dualCoreInverse`.
- `StarRing.isCoreInverseOf_iff_three_eqs`, `StarRing.isDualCoreInverseOf_iff_three_eqs`,
  `StarRing.isDualCoreInverseOf_iff_isCoreInverseOf_star`, `StarRing.IsCoreInverseOf.unique`,
  `StarRing.IsDualCoreInverseOf.unique`, `StarRing.dualCoreInverse_eq_star_coreInverse_star`.
- `StarRing.isCoreInverseOf_mul_of_isDrazinInverseOf_one`,
  `StarRing.isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible`,
  `StarRing.IsCoreInvertible.coreInverse_eq_drazinInverse_mul_of_isOneThreeInverse`,
  `StarRing.isCoreInvertible_group_tfae`,
  `StarRing.isDualCoreInvertible_iff_isGroupInvertible_and_isOneFourInvertible`.
- `StarRing.isCoreInverseOf_iff_span`, `StarRing.isDualCoreInverseOf_iff_span`.
-/

public section

namespace StarRing

section MonoidStar

variable {R : Type*} [Monoid R] [StarMul R]

/-- An element `x` is a core inverse of `a` if `a * x * a = a`, `x * a * x = x`,
`star (a * x) = a * x`, `x * a ^ 2 = a`, and `a * x ^ 2 = x`. -/
@[expose] def IsCoreInverseOf (a x : R) : Prop :=
  a * x * a = a ∧ x * a * x = x ∧ star (a * x) = a * x ∧ x * a ^ 2 = a ∧ a * x ^ 2 = x

/-- Definitional equality for `StarRing.IsCoreInverseOf`. -/
theorem isCoreInverseOf_def (a x : R) :
    IsCoreInverseOf a x =
      (a * x * a = a ∧ x * a * x = x ∧ star (a * x) = a * x ∧ x * a ^ 2 = a ∧ a * x ^ 2 = x) := rfl

@[simp, grind =]
theorem isCoreInverseOf_iff {a x : R} :
    IsCoreInverseOf a x ↔
      a * x * a = a ∧ x * a * x = x ∧ star (a * x) = a * x ∧ x * a ^ 2 = a ∧ a * x ^ 2 = x :=
  Iff.rfl

/-- An element `a` is core invertible if it admits a core inverse in `R`. -/
@[expose] def IsCoreInvertible (a : R) : Prop :=
  ∃ x : R, IsCoreInverseOf a x

/-- Definitional equality for `StarRing.IsCoreInvertible`. -/
theorem isCoreInvertible_def (a : R) :
    IsCoreInvertible a = ∃ x : R, IsCoreInverseOf a x := rfl

@[simp, grind =]
theorem isCoreInvertible_iff {a : R} :
    IsCoreInvertible a ↔ ∃ x : R, IsCoreInverseOf a x := Iff.rfl

/-- Any core inverse of `a` witnesses `IsCoreInvertible a`. -/
theorem IsCoreInverseOf.isCoreInvertible {a x : R} (hx : IsCoreInverseOf a x) :
    IsCoreInvertible a := ⟨x, hx⟩

/-- An element `x` is a dual core inverse of `a` if `a * x * a = a`, `x * a * x = x`,
`star (x * a) = x * a`, `a ^ 2 * x = a`, and `x ^ 2 * a = x`. -/
@[expose] def IsDualCoreInverseOf (a x : R) : Prop :=
  a * x * a = a ∧ x * a * x = x ∧ star (x * a) = x * a ∧ a ^ 2 * x = a ∧ x ^ 2 * a = x

/-- Definitional equality for `StarRing.IsDualCoreInverseOf`. -/
theorem isDualCoreInverseOf_def (a x : R) :
    IsDualCoreInverseOf a x =
      (a * x * a = a ∧ x * a * x = x ∧ star (x * a) = x * a ∧ a ^ 2 * x = a ∧ x ^ 2 * a = x) := rfl

@[simp, grind =]
theorem isDualCoreInverseOf_iff {a x : R} :
    IsDualCoreInverseOf a x ↔
      a * x * a = a ∧ x * a * x = x ∧ star (x * a) = x * a ∧ a ^ 2 * x = a ∧ x ^ 2 * a = x :=
  Iff.rfl

/-- An element `a` is dual core invertible if it admits a dual core inverse in `R`. -/
@[expose] def IsDualCoreInvertible (a : R) : Prop :=
  ∃ x : R, IsDualCoreInverseOf a x

/-- Definitional equality for `StarRing.IsDualCoreInvertible`. -/
theorem isDualCoreInvertible_def (a : R) :
    IsDualCoreInvertible a = ∃ x : R, IsDualCoreInverseOf a x := rfl

@[simp, grind =]
theorem isDualCoreInvertible_iff {a : R} :
    IsDualCoreInvertible a ↔ ∃ x : R, IsDualCoreInverseOf a x := Iff.rfl

/-- Any dual core inverse of `a` witnesses `IsDualCoreInvertible a`. -/
theorem IsDualCoreInverseOf.isDualCoreInvertible {a x : R} (hx : IsDualCoreInverseOf a x) :
    IsDualCoreInvertible a := ⟨x, hx⟩

/-- Involution duality between dual core inverses and core inverses: `x` is a dual core inverse of
`a` if and only if `star x` is a core inverse of `star a`. -/
theorem isDualCoreInverseOf_iff_isCoreInverseOf_star {a x : R} :
    IsDualCoreInverseOf a x ↔ IsCoreInverseOf (star a) (star x) := by
  rw [isDualCoreInverseOf_iff, isCoreInverseOf_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [star_mul, mul_assoc] using congrArg star h1
  · simpa only [star_mul, mul_assoc] using congrArg star h2
  · rw [← star_mul x a, star_star, h3]
  · simpa only [star_mul, star_pow, sq, mul_assoc] using congrArg star h4
  · simpa only [star_mul, star_pow, sq, mul_assoc] using congrArg star h5
  · simpa only [star_mul, star_star, mul_assoc] using congrArg star h1
  · simpa only [star_mul, star_star, mul_assoc] using congrArg star h2
  · have h := congrArg star h3
    simpa only [star_mul, star_star] using h
  · simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using congrArg star h4
  · simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using congrArg star h5

/-- Involution duality between dual core invertibility and core invertibility of `star a`. -/
theorem isDualCoreInvertible_iff_isCoreInvertible_star {a : R} :
    IsDualCoreInvertible a ↔ IsCoreInvertible (star a) :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨star x, isDualCoreInverseOf_iff_isCoreInverseOf_star.mp hx⟩,
    fun ⟨y, hy⟩ ↦
      ⟨star y, isDualCoreInverseOf_iff_isCoreInverseOf_star.mpr
        (by simpa only [star_star] using hy)⟩⟩

/-- Three-equation characterization of the core inverse: `x` is a core inverse of `a` if and only
if `star (a * x) = a * x`, `x * a ^ 2 = a`, and `a * x ^ 2 = x`. -/
theorem isCoreInverseOf_iff_three_eqs {a x : R} :
    IsCoreInverseOf a x ↔ star (a * x) = a * x ∧ x * a ^ 2 = a ∧ a * x ^ 2 = x := by
  rw [isCoreInverseOf_iff]
  refine ⟨fun ⟨_, _, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨hax_sa, hxa2, hax2⟩ ↦ ?_⟩
  have hxax : x * a * x = x := by
    calc x * a * x = x * a * (a * x ^ 2) := by rw [hax2]
      _ = (x * a ^ 2) * x ^ 2 := by simp only [sq, mul_assoc]
      _ = a * x ^ 2 := by rw [hxa2]
      _ = x := hax2
  have haxa : a * x * a = a := by
    calc a * x * a = a * x * (x * a ^ 2) := by rw [hxa2]
      _ = (a * x ^ 2) * a ^ 2 := by simp only [sq, mul_assoc]
      _ = x * a ^ 2 := by rw [hax2]
      _ = a := hxa2
  exact ⟨haxa, hxax, hax_sa, hxa2, hax2⟩

/-- Three-equation characterization of the dual core inverse: `x` is a dual core inverse of `a` if
and only if `star (x * a) = x * a`, `a ^ 2 * x = a`, and `x ^ 2 * a = x`. -/
theorem isDualCoreInverseOf_iff_three_eqs {a x : R} :
    IsDualCoreInverseOf a x ↔ star (x * a) = x * a ∧ a ^ 2 * x = a ∧ x ^ 2 * a = x := by
  rw [isDualCoreInverseOf_iff_isCoreInverseOf_star, isCoreInverseOf_iff_three_eqs]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · have h := congrArg star h1
    simpa only [star_mul, star_star] using h
  · simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using congrArg star h2
  · simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using congrArg star h3
  · rw [← star_mul x a, star_star, h1]
  · simpa only [star_mul, star_pow, sq, mul_assoc] using congrArg star h2
  · simpa only [star_mul, star_pow, sq, mul_assoc] using congrArg star h3

/-- Every core inverse of `a` is a `{1,3}`-inverse of `a`. -/
theorem IsCoreInverseOf.isOneThreeInverse {a x : R} (hx : IsCoreInverseOf a x) :
    IsOneThreeInverse a x :=
  isOneThreeInverse_iff.mpr ⟨hx.1, hx.2.2.1⟩

/-- Every dual core inverse of `a` is a `{1,4}`-inverse of `a`. -/
theorem IsDualCoreInverseOf.isOneFourInverse {a x : R} (hx : IsDualCoreInverseOf a x) :
    IsOneFourInverse a x :=
  isOneFourInverse_iff.mpr ⟨hx.1, hx.2.2.1⟩

/-- If `x` is a core inverse of `a`, then `x ^ 2 * a` is the index-`1` Drazin (group) inverse of
`a`. -/
theorem IsCoreInverseOf.isDrazinInverseOf_one_sq_mul {a x : R} (hx : IsCoreInverseOf a x) :
    IsDrazinInverseOf a (x ^ 2 * a) 1 := by
  rcases hx with ⟨haxa, _, _, hxa2, hax2⟩
  have had : a * (x ^ 2 * a) = x * a := by
    calc a * (x ^ 2 * a) = (a * x ^ 2) * a := (mul_assoc _ _ _).symm
      _ = x * a := by rw [hax2]
  have hda : (x ^ 2 * a) * a = x * a := by
    calc (x ^ 2 * a) * a = x * (x * a ^ 2) := by simp only [sq, mul_assoc]
      _ = x * a := by rw [hxa2]
  rw [isDrazinInverseOf_iff, pow_one]
  refine ⟨had.trans hda.symm, ?_, ?_⟩
  · calc (x ^ 2 * a) * a * (x ^ 2 * a) = (x * a) * (x ^ 2 * a) := by rw [hda]
      _ = x * (a * (x ^ 2 * a)) := mul_assoc _ _ _
      _ = x ^ 2 * a := by rw [had, sq, mul_assoc]
  · rw [had, mul_assoc, ← sq, hxa2]

/-- Uniqueness of the core inverse in any `StarMul` monoid. -/
theorem IsCoreInverseOf.unique {a x y : R} (hx : IsCoreInverseOf a x)
    (hy : IsCoreInverseOf a y) : x = y := by
  have hd : x ^ 2 * a = y ^ 2 * a :=
    hx.isDrazinInverseOf_one_sq_mul.unique hy.isDrazinInverseOf_one_sq_mul
  have h13 : a * x = a * y := hx.isOneThreeInverse.mul_eq_mul hy.isOneThreeInverse
  have hfac : ∀ z : R, IsCoreInverseOf a z → z = (z ^ 2 * a) * (a * z) := by
    rintro z ⟨_, hzaz, _, hza2, _⟩
    calc z = z * a * z := hzaz.symm
      _ = (z * (z * a ^ 2)) * z := by rw [hza2]
      _ = (z ^ 2 * a) * (a * z) := by simp only [sq, mul_assoc]
  rw [hfac x hx, hd, h13, ← hfac y hy]

/-- Uniqueness of the dual core inverse in any `StarMul` monoid. -/
theorem IsDualCoreInverseOf.unique {a x y : R} (hx : IsDualCoreInverseOf a x)
    (hy : IsDualCoreInverseOf a y) : x = y :=
  star_injective <|
    (isDualCoreInverseOf_iff_isCoreInverseOf_star.mp hx).unique
      (isDualCoreInverseOf_iff_isCoreInverseOf_star.mp hy)

/-- Every core-invertible element is group invertible. -/
theorem IsCoreInvertible.isGroupInvertible {a : R} (ha : IsCoreInvertible a) :
    IsGroupInvertible a :=
  let ⟨x, hx⟩ := ha; ⟨x ^ 2 * a, hx.isDrazinInverseOf_one_sq_mul⟩

/-- Every core-invertible element is `{1,3}`-invertible. -/
theorem IsCoreInvertible.isOneThreeInvertible {a : R} (ha : IsCoreInvertible a) :
    IsOneThreeInvertible a :=
  let ⟨x, hx⟩ := ha; ⟨x, hx.isOneThreeInverse⟩

/-- If `d` is an index-`1` Drazin (group) inverse of `a` and `y` is a `{1,3}`-inverse of `a`, then
`d * a * y` is the core inverse of `a`. -/
theorem isCoreInverseOf_mul_of_isDrazinInverseOf_one {a d y : R}
    (hd : IsDrazinInverseOf a d 1) (hy : IsOneThreeInverse a y) :
    IsCoreInverseOf a (d * a * y) := by
  rw [isDrazinInverseOf_iff, pow_one] at hd
  rcases hd with ⟨had_comm, hdad, hada⟩
  rw [isOneThreeInverse_iff] at hy
  rcases hy with ⟨haya, hay_sa⟩
  rw [isCoreInverseOf_iff_three_eqs]
  have hprod : a * (d * a * y) = a * y := by
    calc a * (d * a * y) = (a * d * a) * y := by simp only [mul_assoc]
      _ = a * y := by rw [hada]
  refine ⟨?_, ?_, ?_⟩
  · rw [hprod, hay_sa]
  · calc (d * a * y) * a ^ 2 = d * (a * y * a) * a := by simp only [sq, mul_assoc]
      _ = d * a * a := by rw [haya]
      _ = a * d * a := by rw [had_comm.symm.eq]
      _ = a := hada
  · calc a * (d * a * y) ^ 2 = (a * (d * a * y)) * (d * a * y) := by rw [sq, ← mul_assoc]
      _ = a * y * ((d * a) * y) := by rw [hprod, mul_assoc]
      _ = a * y * ((a * d) * y) := by rw [had_comm.symm.eq]
      _ = (a * y * a) * d * y := by simp only [mul_assoc]
      _ = (a * d) * y := by rw [haya]
      _ = (d * a) * y := by rw [had_comm.eq]

/-- Characterization of core invertibility: `a` is core invertible if and only if `a` is both group
invertible and `{1,3}`-invertible. -/
theorem isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible {a : R} :
    IsCoreInvertible a ↔ IsGroupInvertible a ∧ IsOneThreeInvertible a :=
  ⟨fun ha ↦ ⟨ha.isGroupInvertible, ha.isOneThreeInvertible⟩,
    fun ⟨⟨d, hd⟩, ⟨y, hy⟩⟩ ↦ ⟨d * a * y, isCoreInverseOf_mul_of_isDrazinInverseOf_one hd hy⟩⟩

/-- If `d` is an index-`1` Drazin (group) inverse of `a` and `y` is a `{1,4}`-inverse of `a`, then
`y * a * d` is the dual core inverse of `a`. -/
theorem isDualCoreInverseOf_mul_of_isDrazinInverseOf_one {a d y : R}
    (hd : IsDrazinInverseOf a d 1) (hy : IsOneFourInverse a y) :
    IsDualCoreInverseOf a (y * a * d) := by
  rw [isDrazinInverseOf_iff, pow_one] at hd
  rcases hd with ⟨had_comm, hdad, hada⟩
  rw [isOneFourInverse_iff] at hy
  rcases hy with ⟨haya, hya_sa⟩
  rw [isDualCoreInverseOf_iff_three_eqs]
  have hprod : (y * a * d) * a = y * a := by
    calc (y * a * d) * a = y * (a * d * a) := by simp only [mul_assoc]
      _ = y * a := by rw [hada]
  refine ⟨?_, ?_, ?_⟩
  · rw [hprod, hya_sa]
  · calc a ^ 2 * (y * a * d) = a * (a * y * a) * d := by simp only [sq, mul_assoc]
      _ = a * (a * d) := by rw [haya, mul_assoc]
      _ = a * (d * a) := by rw [had_comm.eq]
      _ = a * d * a := (mul_assoc a d a).symm
      _ = a := hada
  · calc (y * a * d) ^ 2 * a = (y * a * d) * ((y * a * d) * a) := by rw [sq, mul_assoc]
      _ = y * (a * d) * y * a := by rw [hprod]; simp only [mul_assoc]
      _ = y * (d * a) * y * a := by rw [had_comm.eq]
      _ = y * d * (a * y * a) := by simp only [mul_assoc]
      _ = y * (d * a) := by rw [haya, mul_assoc]
      _ = y * a * d := by rw [← had_comm.eq, ← mul_assoc]

/-- Characterization of dual core invertibility: `a` is dual core invertible if and only if `a` is
both group invertible and `{1,4}`-invertible. -/
theorem isDualCoreInvertible_iff_isGroupInvertible_and_isOneFourInvertible {a : R} :
    IsDualCoreInvertible a ↔ IsGroupInvertible a ∧ IsOneFourInvertible a := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨⟨d, hd⟩, ⟨y, hy⟩⟩ ↦
    ⟨y * a * d, isDualCoreInverseOf_mul_of_isDrazinInverseOf_one hd hy⟩⟩
  have hx' := isDualCoreInverseOf_iff_isCoreInverseOf_star.mp hx
  have hd_st := hx'.isDrazinInverseOf_one_sq_mul
  rw [isDrazinInverseOf_iff, pow_one] at hd_st
  rcases hd_st with ⟨hc, hm, hp⟩
  refine ⟨⟨a * x ^ 2, ?_⟩, ⟨x, hx.isOneFourInverse⟩⟩
  rw [isDrazinInverseOf_iff, pow_one]
  refine ⟨?_, ?_, ?_⟩
  · change a * (a * x ^ 2) = (a * x ^ 2) * a
    simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using (congrArg star hc.eq).symm
  · simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using congrArg star hm
  · simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using congrArg star hp

end MonoidStar

section MonoidZeroStar

variable {R : Type*} [Monoid R] [Zero R] [StarMul R]

/-- Chosen core inverse `a^{#⃝}` of `a` in `R`, returning `0` when `a` is not core invertible. -/
@[expose] noncomputable def coreInverse (a : R) : R := by
  classical exact if h : IsCoreInvertible a then h.choose else 0

/-- Definitional expansion of `StarRing.coreInverse`. -/
theorem coreInverse_def (a : R) :
    coreInverse a =
      @dite _ (IsCoreInvertible a) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- When `a` is core invertible, `coreInverse a` is a core inverse of `a`. -/
theorem IsCoreInvertible.isCoreInverseOf_coreInverse {a : R} (ha : IsCoreInvertible a) :
    IsCoreInverseOf a (coreInverse a) := by
  rw [coreInverse_def]; simp only [ha, ↓reduceDIte]; exact ha.choose_spec

/-- When `a` is not core invertible, `coreInverse a = 0`. -/
theorem coreInverse_eq_zero_of_not_isCoreInvertible {a : R} (ha : ¬ IsCoreInvertible a) :
    coreInverse a = 0 := by
  rw [coreInverse_def]; simp only [ha, ↓reduceDIte]

/-- Every core inverse of `a` equals `coreInverse a`. -/
theorem IsCoreInverseOf.eq_coreInverse {a x : R} (hx : IsCoreInverseOf a x) :
    x = coreInverse a :=
  hx.unique hx.isCoreInvertible.isCoreInverseOf_coreInverse

/-- Chosen dual core inverse `a_{#⃝}` of `a` in `R`, returning `0` when `a` is not dual core
invertible. -/
@[expose] noncomputable def dualCoreInverse (a : R) : R := by
  classical exact if h : IsDualCoreInvertible a then h.choose else 0

/-- Definitional expansion of `StarRing.dualCoreInverse`. -/
theorem dualCoreInverse_def (a : R) :
    dualCoreInverse a =
      @dite _ (IsDualCoreInvertible a) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- When `a` is dual core invertible, `dualCoreInverse a` is a dual core inverse of `a`. -/
theorem IsDualCoreInvertible.isDualCoreInverseOf_dualCoreInverse {a : R}
    (ha : IsDualCoreInvertible a) : IsDualCoreInverseOf a (dualCoreInverse a) := by
  rw [dualCoreInverse_def]; simp only [ha, ↓reduceDIte]; exact ha.choose_spec

/-- When `a` is not dual core invertible, `dualCoreInverse a = 0`. -/
theorem dualCoreInverse_eq_zero_of_not_isDualCoreInvertible {a : R}
    (ha : ¬ IsDualCoreInvertible a) : dualCoreInverse a = 0 := by
  rw [dualCoreInverse_def]; simp only [ha, ↓reduceDIte]

/-- Every dual core inverse of `a` equals `dualCoreInverse a`. -/
theorem IsDualCoreInverseOf.eq_dualCoreInverse {a x : R} (hx : IsDualCoreInverseOf a x) :
    x = dualCoreInverse a :=
  hx.unique hx.isDualCoreInvertible.isDualCoreInverseOf_dualCoreInverse

/-- Formula `a^# = (a^{#⃝}) ^ 2 * a` for any core-invertible element `a`. -/
theorem IsCoreInvertible.drazinInverse_eq_coreInverse_sq_mul {a : R} (ha : IsCoreInvertible a) :
    drazinInverse a = coreInverse a ^ 2 * a :=
  ha.isCoreInverseOf_coreInverse.isDrazinInverseOf_one_sq_mul.eq_drazinInverse.symm

/-- Five defining equations satisfied by `coreInverse a` whenever `a` is core invertible. -/
theorem IsCoreInvertible.coreInverse_eqs {a : R} (ha : IsCoreInvertible a) :
    a * coreInverse a * a = a ∧
      coreInverse a * a * coreInverse a = coreInverse a ∧
      star (a * coreInverse a) = a * coreInverse a ∧
      coreInverse a * a ^ 2 = a ∧
      a * coreInverse a ^ 2 = coreInverse a :=
  ha.isCoreInverseOf_coreInverse

/-- Dual counterpart: every dual core-invertible element `a` is group invertible with
`drazinInverse a = a * dualCoreInverse a ^ 2`. -/
theorem IsDualCoreInvertible.isGroupInvertible_and_drazinInverse_eq {a : R}
    (ha : IsDualCoreInvertible a) :
    IsGroupInvertible a ∧ drazinInverse a = a * dualCoreInverse a ^ 2 := by
  have hx := ha.isDualCoreInverseOf_dualCoreInverse
  have hx' := isDualCoreInverseOf_iff_isCoreInverseOf_star.mp hx
  have hd_st := hx'.isDrazinInverseOf_one_sq_mul
  rw [isDrazinInverseOf_iff, pow_one] at hd_st
  rcases hd_st with ⟨hc, hm, hp⟩
  have hd : IsDrazinInverseOf a (a * dualCoreInverse a ^ 2) 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨?_, ?_, ?_⟩
    · change a * (a * dualCoreInverse a ^ 2) = (a * dualCoreInverse a ^ 2) * a
      simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using (congrArg star hc.eq).symm
    · simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using congrArg star hm
    · simpa only [star_mul, star_pow, star_star, sq, mul_assoc] using congrArg star hp
  exact ⟨⟨_, hd⟩, hd.eq_drazinInverse.symm⟩

/-- If `a` is group invertible and `y` is any `{1,3}`-inverse of `a`, then
`drazinInverse a * a * y` is the core inverse of `a`. -/
theorem isCoreInverseOf_drazinInverse_mul_of_isOneThreeInverse {a y : R}
    (ha : IsGroupInvertible a) (hy : IsOneThreeInverse a y) :
    IsCoreInverseOf a (drazinInverse a * a * y) := by
  obtain ⟨g, hg⟩ := isGroupInvertible_iff.mp ha
  rw [← hg.eq_drazinInverse]
  exact isCoreInverseOf_mul_of_isDrazinInverseOf_one hg hy

/-- Formula `coreInverse a = drazinInverse a * a * y` for any `{1,3}`-inverse `y` of `a` when `a`
is core invertible. -/
theorem IsCoreInvertible.coreInverse_eq_drazinInverse_mul_of_isOneThreeInverse {a y : R}
    (ha : IsCoreInvertible a) (hy : IsOneThreeInverse a y) :
    coreInverse a = drazinInverse a * a * y :=
  (isCoreInverseOf_drazinInverse_mul_of_isOneThreeInverse
    ha.isGroupInvertible hy).eq_coreInverse.symm

/-- Formula `coreInverse a = drazinInverse a * a * oneThreeInverse a` when `a` is core
invertible. -/
theorem IsCoreInvertible.coreInverse_eq_drazinInverse_mul_oneThreeInverse {a : R}
    (ha : IsCoreInvertible a) :
    coreInverse a = drazinInverse a * a * oneThreeInverse a :=
  ha.coreInverse_eq_drazinInverse_mul_of_isOneThreeInverse
    ha.isOneThreeInvertible.isOneThreeInverse_oneThreeInverse

/-- Three-way `List.TFAE` characterization of core invertibility via group invertibility. -/
theorem isCoreInvertible_group_tfae (a : R) :
    List.TFAE
      [IsCoreInvertible a,
       IsGroupInvertible a ∧ IsOneThreeInvertible a,
       IsGroupInvertible a ∧ ∃ x : R, star (a * x) = a * x ∧ x * a = drazinInverse a * a] := by
  tfae_have 1 ↔ 2 := isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible
  tfae_have 1 → 3
  | ha => by
    have hg := ha.isGroupInvertible
    obtain ⟨g, hg_spec⟩ := isGroupInvertible_iff.mp hg
    have hgd : g = drazinInverse a := hg_spec.eq_drazinInverse
    obtain ⟨x, hx⟩ := ha
    rcases hx with ⟨_, _, hax_sa, hxa2, _⟩
    rw [isDrazinInverseOf_iff, pow_one] at hg_spec
    refine ⟨hg, x, hax_sa, ?_⟩
    rw [← hgd]
    calc x * a = x * (a * g * a) := by rw [hg_spec.2.2]
      _ = x * (a * (a * g)) := by rw [mul_assoc a g a, ← hg_spec.1.eq]
      _ = (x * a ^ 2) * g := by simp only [sq, mul_assoc]
      _ = a * g := by rw [hxa2]
      _ = g * a := hg_spec.1.eq
  tfae_have 3 → 1
  | ⟨hg, x, hax_sa, hxa⟩ => by
    obtain ⟨g, hg_spec⟩ := isGroupInvertible_iff.mp hg
    have hgd : g = drazinInverse a := hg_spec.eq_drazinInverse
    rw [isDrazinInverseOf_iff, pow_one] at hg_spec
    refine isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible.mpr ⟨hg, x, ?_⟩
    rw [isOneThreeInverse_iff]
    refine ⟨?_, hax_sa⟩
    calc a * x * a = a * (x * a) := mul_assoc a x a
      _ = a * (g * a) := by rw [hxa, ← hgd]
      _ = a * g * a := (mul_assoc a g a).symm
      _ = a := hg_spec.2.2
  tfae_finish

/-- If `a` is group invertible and `y` is any `{1,4}`-inverse of `a`, then
`y * a * drazinInverse a` is the dual core inverse of `a`. -/
theorem isDualCoreInverseOf_mul_drazinInverse_of_isOneFourInverse {a y : R}
    (ha : IsGroupInvertible a) (hy : IsOneFourInverse a y) :
    IsDualCoreInverseOf a (y * a * drazinInverse a) := by
  obtain ⟨g, hg⟩ := isGroupInvertible_iff.mp ha
  rw [← hg.eq_drazinInverse]
  exact isDualCoreInverseOf_mul_of_isDrazinInverseOf_one hg hy

/-- Formula `dualCoreInverse a = y * a * drazinInverse a` for any `{1,4}`-inverse `y` of `a` when
`a` is dual core invertible. -/
theorem IsDualCoreInvertible.dualCoreInverse_eq_mul_drazinInverse_of_isOneFourInverse {a y : R}
    (ha : IsDualCoreInvertible a) (hy : IsOneFourInverse a y) :
    dualCoreInverse a = y * a * drazinInverse a :=
  (isDualCoreInverseOf_mul_drazinInverse_of_isOneFourInverse
    ha.isGroupInvertible_and_drazinInverse_eq.1 hy).eq_dualCoreInverse.symm

/-- Formula `dualCoreInverse a = oneFourInverse a * a * drazinInverse a` when `a` is dual core
invertible. -/
theorem IsDualCoreInvertible.dualCoreInverse_eq_oneFourInverse_mul_drazinInverse {a : R}
    (ha : IsDualCoreInvertible a) :
    dualCoreInverse a = oneFourInverse a * a * drazinInverse a := by
  have h14 : IsOneFourInvertible a :=
    (isDualCoreInvertible_iff_isGroupInvertible_and_isOneFourInvertible.mp ha).2
  exact ha.dualCoreInverse_eq_mul_drazinInverse_of_isOneFourInverse
    h14.isOneFourInverse_oneFourInverse

end MonoidZeroStar

section MonoidWithZeroStar

variable {R : Type*} [MonoidWithZero R] [StarMul R]

private lemma star_zero_of_monoidWithZero : star (0 : R) = 0 := by
  calc star (0 : R) = star (0 * star 0) := by rw [zero_mul]
    _ = star (star 0) * star 0 := star_mul 0 (star 0)
    _ = 0 * star 0 := by rw [star_star]
    _ = 0 := zero_mul (star 0)

/-- Involution formula `dualCoreInverse a = star (coreInverse (star a))` in any `StarMul` monoid
with zero. -/
theorem dualCoreInverse_eq_star_coreInverse_star (a : R) :
    dualCoreInverse a = star (coreInverse (star a)) := by
  by_cases ha : IsDualCoreInvertible a
  · have hca : IsCoreInvertible (star a) := isDualCoreInvertible_iff_isCoreInvertible_star.mp ha
    have hc := hca.isCoreInverseOf_coreInverse
    have hdc : IsDualCoreInverseOf a (star (coreInverse (star a))) :=
      isDualCoreInverseOf_iff_isCoreInverseOf_star.mpr (by simpa only [star_star] using hc)
    exact hdc.eq_dualCoreInverse.symm
  · have hca : ¬ IsCoreInvertible (star a) :=
      fun h ↦ ha (isDualCoreInvertible_iff_isCoreInvertible_star.mpr h)
    rw [dualCoreInverse_eq_zero_of_not_isDualCoreInvertible ha,
      coreInverse_eq_zero_of_not_isCoreInvertible hca, star_zero_of_monoidWithZero]

end MonoidWithZeroStar

section StarRingSpan

open Ring

variable {R : Type*} [Ring R] [StarRing R]

private lemma span_right_eq_iff_span_left_star_eq {u v : R} :
    Submodule.span Rᵐᵒᵖ ({u} : Set R) = Submodule.span Rᵐᵒᵖ ({v} : Set R) ↔
      Submodule.span R ({star u} : Set R) = Submodule.span R ({star v} : Set R) := by
  simp only [le_antisymm_iff, span_singleton_right_le_iff, span_singleton_left_le_iff]
  refine ⟨fun ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ ↦ ⟨⟨star r, ?_⟩, ⟨star s, ?_⟩⟩,
    fun ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ ↦ ⟨⟨star r, ?_⟩, ⟨star s, ?_⟩⟩⟩
  · simpa using congrArg star hr
  · simpa using congrArg star hs
  · simpa using congrArg star hr
  · simpa using congrArg star hs

/-- Baksalary–Trenkler principal-ideal characterization of the core inverse in a `StarRing`: `x`
is a core inverse of `a` if and only if `a * x * a = a`, `x R = a R`, and `R x = R a*`. -/
theorem isCoreInverseOf_iff_span {a x : R} :
    IsCoreInverseOf a x ↔
      a * x * a = a ∧
        Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
        Submodule.span R ({x} : Set R) = Submodule.span R ({star a} : Set R) := by
  rw [isCoreInverseOf_iff]
  refine ⟨fun ⟨haxa, hxax, hax_sa, hxa2, hax2⟩ ↦ ⟨haxa, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩,
    fun ⟨haxa, hright, hleft⟩ ↦ ?_⟩
  · exact span_singleton_right_le_iff.mpr ⟨x ^ 2, hax2.symm⟩
  · exact span_singleton_right_le_iff.mpr ⟨a ^ 2, hxa2.symm⟩
  · refine span_singleton_left_le_iff.mpr ⟨x * star x, ?_⟩
    calc x = x * (a * x) := by rw [← mul_assoc, hxax]
      _ = x * star (a * x) := by conv_lhs => enter [2]; rw [← hax_sa]
      _ = (x * star x) * star a := by simp only [star_mul, mul_assoc]
  · refine span_singleton_left_le_iff.mpr ⟨star a * a, ?_⟩
    have h : a = star x * star a * a := by
      calc a = (a * x) * a := haxa.symm
        _ = star (a * x) * a := by rw [hax_sa]
        _ = star x * star a * a := by simp only [star_mul, mul_assoc]
    simpa only [star_mul, star_star, mul_assoc] using congrArg star h
  · obtain ⟨u, hxu⟩ := span_singleton_right_le_iff.mp hright.le
    obtain ⟨v, hav⟩ := span_singleton_right_le_iff.mp hright.ge
    obtain ⟨w, hxw⟩ := span_singleton_left_le_iff.mp hleft.le
    have hax2 : a * x ^ 2 = x := by
      calc a * x ^ 2 = (a * x) * x := by noncomm_ring
        _ = (a * x) * (a * u) := by conv_lhs => enter [2]; rw [hxu]
        _ = (a * x * a) * u := by noncomm_ring
        _ = a * u := by rw [haxa]
        _ = x := hxu.symm
    have hst_axa : star a * star (a * x) = star a := by
      have h := congrArg star haxa
      rwa [star_mul (a * x) a] at h
    have hx_st : x * star (a * x) = x := by
      calc x * star (a * x) = w * (star a * star (a * x)) := by rw [hxw, mul_assoc]
        _ = w * star a := by rw [hst_axa]
        _ = x := hxw.symm
    have hax_prod : (a * x) * star (a * x) = a * x := by rw [mul_assoc, hx_st]
    have hax_sa : star (a * x) = a * x := by
      calc star (a * x) = star ((a * x) * star (a * x)) := by rw [hax_prod]
        _ = (a * x) * star (a * x) := by rw [star_mul, star_star]
        _ = a * x := hax_prod
    have hxax : x * a * x = x := by
      rw [mul_assoc]; rwa [hax_sa] at hx_st
    have hxa2 : x * a ^ 2 = a := by
      calc x * a ^ 2 = x * a * (x * v) := by rw [sq, ← hav, mul_assoc]
        _ = (x * a * x) * v := by noncomm_ring
        _ = x * v := by rw [hxax]
        _ = a := hav.symm
    exact ⟨haxa, hxax, hax_sa, hxa2, hax2⟩

/-- Dual principal-ideal characterization of the dual core inverse in a `StarRing`: `x` is a dual
core inverse of `a` if and only if `a * x * a = a`, `x R = a* R`, and `R x = R a`. -/
theorem isDualCoreInverseOf_iff_span {a x : R} :
    IsDualCoreInverseOf a x ↔
      a * x * a = a ∧
        Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({star a} : Set R) ∧
        Submodule.span R ({x} : Set R) = Submodule.span R ({a} : Set R) := by
  rw [isDualCoreInverseOf_iff_isCoreInverseOf_star, isCoreInverseOf_iff_span, star_star]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [star_mul, star_star, mul_assoc] using congrArg star h1
  · exact (span_right_eq_iff_span_left_star_eq (u := x) (v := star a)).mpr
      (by simpa only [star_star] using h3)
  · simpa only [star_star] using
      (span_right_eq_iff_span_left_star_eq (u := star x) (v := star a)).mp h2
  · simpa only [star_mul, mul_assoc] using congrArg star h1
  · exact (span_right_eq_iff_span_left_star_eq (u := star x) (v := star a)).mpr
      (by simpa only [star_star] using h3)
  · simpa only [star_star] using span_right_eq_iff_span_left_star_eq.mp h2

end StarRingSpan

section Witnesses

/-- Positive `[Nontrivial]` witness on `ℤ`: `1` is both core and dual core invertible with inverse
`1`. -/
theorem isCoreInverseOf_int_one :
    IsCoreInverseOf (1 : ℤ) 1 ∧ IsDualCoreInverseOf (1 : ℤ) 1 ∧
      IsCoreInvertible (1 : ℤ) ∧ IsDualCoreInvertible (1 : ℤ) := by
  have hc : IsCoreInverseOf (1 : ℤ) 1 := by simp
  have hdc : IsDualCoreInverseOf (1 : ℤ) 1 := by simp
  exact ⟨hc, hdc, hc.isCoreInvertible, hdc.isDualCoreInvertible⟩

/-- Negative `[Nontrivial]` witness on `ℤ`: `2` is neither core invertible nor dual core
invertible. -/
theorem not_isCoreInvertible_int_two :
    ¬ IsCoreInvertible (2 : ℤ) ∧ ¬ IsDualCoreInvertible (2 : ℤ) :=
  ⟨fun h ↦ not_isOneThreeInvertible_int_two.1 h.isOneThreeInvertible,
   fun h ↦ not_isOneThreeInvertible_int_two.2.1
     (isDualCoreInvertible_iff_isGroupInvertible_and_isOneFourInvertible.mp h).2⟩

end Witnesses

end StarRing
