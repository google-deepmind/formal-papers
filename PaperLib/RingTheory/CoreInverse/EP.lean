module

public import PaperLib.RingTheory.CoreInverse.StarDMP
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.TFAE

/-!
# EP Element API and Projection Characterizations of Core Inverses

This module supplements `PaperLib.RingTheory.CoreInverse.StarDMP` with dot-notation API and
additional characterizations for EP elements (`StarRing.IsEP`) together with projection and
left-ideal characterizations of core invertibility in unital `StarRing`s:

1. **EP dot-notation API and three-equation criterion**: direct projection lemmas on `StarRing.IsEP`
   (`isMoorePenroseInvertible`, `drazinInverse_eq_moorePenroseInverse`, `isCoreInvertible`,
   `coreInverse_eq_drazinInverse`, `isDualCoreInvertible`, `dualCoreInverse_eq_drazinInverse`,
   spectral idempotent annihilation and projection lemmas, `isEP_zero`), the Xu–Chen–Benítez
   three-equation criterion (`∃ x, x * a ^ 2 = a ∧ a * x ^ 2 = x ∧ star (x * a) = x * a`), and the
   four-way equivalence `StarRing.isEP_tfae`.
2. **Projection and left-ideal characterizations of core invertibility**: in any unital `StarRing`,
   `a` is `{1,3}`-invertible iff `R a = R a^* a`, and `a` is core invertible iff there exists a star
   projection `p` with `p * a = 0` and `IsUnit (a + p)` (bundled in
   `StarRing.isCoreInvertible_five_tfae`).
3. **Concrete `2 × 2` witnesses**: over `ℚ`, `finTwoProjQ` (`diag(1, 0)`) is EP whereas
   `finTwoRowQ` is core invertible with core inverse `finTwoProjQ` yet not EP.

## Main declarations

- `StarRing.IsEP.isMoorePenroseInvertible`, `StarRing.IsEP.drazinInverse_eq_moorePenroseInverse`,
  `StarRing.IsEP.isMoorePenroseInverse_drazinInverse`,
  `StarRing.IsEP.isDrazinInverseOf_drazinInverse`,
  `StarRing.IsEP.isStarProjection_mul_drazinInverse`,
  `StarRing.IsEP.isStarProjection_drazinInverse_mul`, `StarRing.IsEP.isCoreInvertible`,
  `StarRing.IsEP.coreInverse_eq_drazinInverse`, `StarRing.IsEP.isDualCoreInvertible`,
  `StarRing.IsEP.dualCoreInverse_eq_drazinInverse`, `StarRing.IsEP.star`, `StarRing.isEP_zero`,
  `StarRing.isEP_one`.
- `StarRing.IsEP.isStarProjection_drazinSpectralIdempotent`,
  `StarRing.IsEP.isSelfAdjoint_drazinSpectralIdempotent`,
  `StarRing.IsEP.drazinSpectralIdempotent_mul_eq_zero`,
  `StarRing.IsEP.mul_drazinSpectralIdempotent`.
- `StarRing.isEP_iff_exists_three_eqs`, `StarRing.isEP_tfae`.
- `StarRing.isOneThreeInvertible_iff_span_left_eq_span_star_mul_self`,
  `StarRing.isCoreInvertible_iff_exists_isStarProjection_mul_eq_zero_isUnit_add`,
  `StarRing.isCoreInvertible_five_tfae`.
- `StarRing.finTwoProjQ`, `StarRing.finTwoRowQ`, `StarRing.finTwoProjQ_apply`,
  `StarRing.finTwoRowQ_apply`, `StarRing.isEP_finTwoProj`, `StarRing.isCoreInvertible_finTwoRow`,
  `StarRing.not_isEP_finTwoRow`.

## References

* Huanyin Chen, Marjan Sheibani Abdolyousefi, *The Sum of EP elements in a ring with
  involution*, arXiv:2306.09779 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace StarRing

section MonoidZeroStar

variable {R : Type*} [Monoid R] [Zero R] [StarMul R]

/-- Every EP element is Moore–Penrose invertible. -/
theorem IsEP.isMoorePenroseInvertible {a : R} (ha : IsEP a) : IsMoorePenroseInvertible a := ha.2.1

/-- For any EP element `a`, `drazinInverse a = moorePenroseInverse a`. -/
theorem IsEP.drazinInverse_eq_moorePenroseInverse {a : R} (ha : IsEP a) :
    drazinInverse a = moorePenroseInverse a := ha.2.2

/-- For any EP element `a`, `drazinInverse a` is a Moore–Penrose inverse of `a`. -/
theorem IsEP.isMoorePenroseInverse_drazinInverse {a : R} (ha : IsEP a) :
    IsMoorePenroseInverse a (drazinInverse a) := by
  rw [ha.drazinInverse_eq_moorePenroseInverse]
  exact ha.isMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse

/-- For any EP element `a`, `drazinInverse a` is an index-`1` Drazin inverse of `a`. -/
theorem IsEP.isDrazinInverseOf_drazinInverse {a : R} (ha : IsEP a) :
    IsDrazinInverseOf a (drazinInverse a) 1 := by
  obtain ⟨g, hg⟩ := isGroupInvertible_iff.mp ha.isGroupInvertible
  rwa [← hg.eq_drazinInverse]

/-- For any EP element `a`, `a * drazinInverse a` is a star projection. -/
theorem IsEP.isStarProjection_mul_drazinInverse {a : R} (ha : IsEP a) :
    IsStarProjection (a * drazinInverse a) :=
  ha.isMoorePenroseInverse_drazinInverse.isOneThreeInverse.isStarProjection_mul

/-- For any EP element `a`, `drazinInverse a * a` is a star projection. -/
theorem IsEP.isStarProjection_drazinInverse_mul {a : R} (ha : IsEP a) :
    IsStarProjection (drazinInverse a * a) :=
  ha.isMoorePenroseInverse_drazinInverse.isOneFourInverse.isStarProjection_mul

/-- Every EP element is core invertible. -/
theorem IsEP.isCoreInvertible {a : R} (ha : IsEP a) : IsCoreInvertible a :=
  (isEP_iff_isCoreInvertible_and_eq.mp ha).1

/-- For any EP element `a`, `coreInverse a = drazinInverse a`. -/
theorem IsEP.coreInverse_eq_drazinInverse {a : R} (ha : IsEP a) :
    coreInverse a = drazinInverse a :=
  (isEP_iff_isCoreInvertible_and_eq.mp ha).2

/-- Every EP element is dual core invertible. -/
theorem IsEP.isDualCoreInvertible {a : R} (ha : IsEP a) : IsDualCoreInvertible a :=
  isDualCoreInvertible_iff_isGroupInvertible_and_isOneFourInvertible.mpr
    ⟨ha.isGroupInvertible,
      ⟨drazinInverse a, ha.isMoorePenroseInverse_drazinInverse.isOneFourInverse⟩⟩

/-- For any EP element `a`, `dualCoreInverse a = drazinInverse a`. -/
theorem IsEP.dualCoreInverse_eq_drazinInverse {a : R} (ha : IsEP a) :
    dualCoreInverse a = drazinInverse a := by
  have hd := ha.isDrazinInverseOf_drazinInverse
  have h14 := ha.isMoorePenroseInverse_drazinInverse.isOneFourInverse
  have hdc : IsDualCoreInverseOf a (drazinInverse a * a * drazinInverse a) :=
    isDualCoreInverseOf_mul_of_isDrazinInverseOf_one hd h14
  rw [hd.mul_self] at hdc
  exact hdc.eq_dualCoreInverse.symm

/-- Xu–Chen–Benítez three-equation characterization of EP elements: `a` is EP iff there exists
`x : R` with `x * a ^ 2 = a`, `a * x ^ 2 = x`, and `star (x * a) = x * a`. -/
theorem isEP_iff_exists_three_eqs {a : R} :
    IsEP a ↔ ∃ x : R, x * a ^ 2 = a ∧ a * x ^ 2 = x ∧ star (x * a) = x * a := by
  refine ⟨fun ha ↦ ⟨drazinInverse a, ?_, ?_, ?_⟩, ?_⟩
  · have hd := ha.isDrazinInverseOf_drazinInverse
    have haxa : a * drazinInverse a * a = a := by simpa only [pow_one] using hd.pow_mul_self
    calc drazinInverse a * a ^ 2 = (drazinInverse a * a) * a := by simp only [sq, mul_assoc]
      _ = (a * drazinInverse a) * a := by rw [hd.commute.eq]
      _ = a := haxa
  · have hd := ha.isDrazinInverseOf_drazinInverse
    calc a * drazinInverse a ^ 2 = (a * drazinInverse a) * drazinInverse a := by
          simp only [sq, mul_assoc]
      _ = (drazinInverse a * a) * drazinInverse a := by rw [hd.commute.eq]
      _ = drazinInverse a := hd.mul_self
  · rw [← ha.isDrazinInverseOf_drazinInverse.commute.eq]
    exact ha.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq
  · rintro ⟨x, hxa2, hax2, hxsa⟩
    have had : a * (x ^ 2 * a) = x * a := by
      calc a * (x ^ 2 * a) = (a * x ^ 2) * a := (mul_assoc _ _ _).symm
        _ = x * a := by rw [hax2]
    have hda : (x ^ 2 * a) * a = x * a := by
      calc (x ^ 2 * a) * a = x * (x * a ^ 2) := by simp only [sq, mul_assoc]
        _ = x * a := by rw [hxa2]
    have hd : IsDrazinInverseOf a (x ^ 2 * a) 1 := by
      rw [isDrazinInverseOf_iff, pow_one]
      refine ⟨had.trans hda.symm, ?_, ?_⟩
      · calc (x ^ 2 * a) * a * (x ^ 2 * a) = (x * a) * (x ^ 2 * a) := by rw [hda]
          _ = x * (a * (x ^ 2 * a)) := mul_assoc _ _ _
          _ = x ^ 2 * a := by rw [had, sq, mul_assoc]
      · rw [had, mul_assoc, ← sq, hxa2]
    rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
    refine ⟨⟨x ^ 2 * a, hd⟩, ?_⟩
    rw [← hd.eq_drazinInverse, had]
    exact isSelfAdjoint_iff.mpr hxsa

/-- Four-way `List.TFAE` equivalence for EP elements in a `StarMul` monoid with zero. -/
theorem isEP_tfae (a : R) :
    List.TFAE
      [IsEP a,
       IsCoreInvertible a ∧ coreInverse a = drazinInverse a,
       IsGroupInvertible a ∧ IsSelfAdjoint (a * drazinInverse a),
       ∃ x : R, x * a ^ 2 = a ∧ a * x ^ 2 = x ∧ star (x * a) = x * a] := by
  tfae_have 1 ↔ 2 := isEP_iff_isCoreInvertible_and_eq
  tfae_have 1 ↔ 3 := isEP_iff_isGroupInvertible_and_isSelfAdjoint
  tfae_have 1 ↔ 4 := isEP_iff_exists_three_eqs
  tfae_finish

/-- The identity `1 : R` is EP. -/
theorem isEP_one : IsEP (1 : R) := isUnit_one.isEP

/-- Involution preserves EP elements. -/
theorem IsEP.star {a : R} (ha : IsEP a) : IsEP (star a) := by
  rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
  obtain ⟨g, hg⟩ := isGroupInvertible_iff.mp ha.isGroupInvertible
  have hgd : g = drazinInverse a := hg.eq_drazinInverse
  have hgst : IsDrazinInverseOf (Star.star a) (Star.star g) 1 := by
    rw [isDrazinInverseOf_iff, pow_one] at hg ⊢
    refine ⟨?_, ?_, ?_⟩
    · change Star.star a * Star.star g = Star.star g * Star.star a
      rw [← star_mul g a, ← star_mul a g, hg.1.eq]
    · simpa only [star_mul, mul_assoc] using congrArg Star.star hg.2.1
    · simpa only [star_mul, mul_assoc] using congrArg Star.star hg.2.2
  refine ⟨⟨Star.star g, hgst⟩, ?_⟩
  rw [← hgst.eq_drazinInverse, ← star_mul, ← hg.1.eq, hgd,
    ha.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq]
  exact ha.isStarProjection_mul_drazinInverse.isSelfAdjoint

end MonoidZeroStar

section MonoidWithZeroStar

variable {R : Type*} [MonoidWithZero R] [StarMul R]

private lemma star_zero_mwz : star (0 : R) = 0 := by
  calc star (0 : R) = star (0 * star 0) := by rw [zero_mul]
    _ = star (star 0) * star 0 := star_mul 0 (star 0)
    _ = 0 * star 0 := by rw [star_star]
    _ = 0 := zero_mul (star 0)

/-- The zero element `0 : R` is EP. -/
theorem isEP_zero : IsEP (0 : R) := by
  rw [isEP_iff_exists_three_eqs]
  refine ⟨0, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [zero_mul, star_zero_mwz]

end MonoidWithZeroStar

section RingStar

variable {R : Type*} [Ring R] [StarRing R]

/-- For an EP element `a` in a unital `StarRing`, `drazinSpectralIdempotent a = 1 - a * a^#` is
a star projection. -/
theorem IsEP.isStarProjection_drazinSpectralIdempotent {a : R} (ha : IsEP a) :
    IsStarProjection (drazinSpectralIdempotent a) :=
  (isEP_iff_isGroupInvertible_and_isStarProjection_drazinSpectralIdempotent.mp ha).2

/-- For an EP element `a` in a unital `StarRing`, `drazinSpectralIdempotent a` is self-adjoint. -/
theorem IsEP.isSelfAdjoint_drazinSpectralIdempotent {a : R} (ha : IsEP a) :
    IsSelfAdjoint (drazinSpectralIdempotent a) :=
  ha.isStarProjection_drazinSpectralIdempotent.isSelfAdjoint

/-- For an EP element `a` in a unital `StarRing`, `drazinSpectralIdempotent a * a = 0`. -/
theorem IsEP.drazinSpectralIdempotent_mul_eq_zero {a : R} (ha : IsEP a) :
    drazinSpectralIdempotent a * a = 0 :=
  ha.drazinSpectralIdempotent_mul_self.1

/-- For an EP element `a` in a unital `StarRing`, `a * drazinSpectralIdempotent a = 0`. -/
theorem IsEP.mul_drazinSpectralIdempotent {a : R} (ha : IsEP a) :
    a * drazinSpectralIdempotent a = 0 :=
  ha.drazinSpectralIdempotent_mul_self.2

end RingStar

section StarRingCore

open Ring

variable {R : Type*} [Ring R] [StarRing R]

/-- Left-ideal characterization of `{1,3}`-invertibility in a unital `StarRing`: `a` is
`{1,3}`-invertible iff `R a = R (star a * a)`. -/
theorem isOneThreeInvertible_iff_span_left_eq_span_star_mul_self {a : R} :
    IsOneThreeInvertible a ↔
      Submodule.span R ({a} : Set R) = Submodule.span R ({star a * a} : Set R) := by
  refine ⟨fun ⟨y, hy⟩ ↦ le_antisymm ?_ ?_, fun hspan ↦ ?_⟩
  · rw [span_singleton_left_le_iff]
    refine ⟨star y, ?_⟩
    rw [isOneThreeInverse_iff] at hy
    calc a = (a * y) * a := hy.1.symm
      _ = star (a * y) * a := by rw [hy.2]
      _ = (star y * star a) * a := by rw [star_mul]
      _ = star y * (star a * a) := mul_assoc _ _ _
  · rw [span_singleton_left_le_iff]
    exact ⟨star a, rfl⟩
  · obtain ⟨w, hw⟩ := span_singleton_left_le_iff.mp hspan.le
    refine ⟨star w, isOneThreeInverse_star_of_eq_mul_star_self ?_⟩
    simpa only [mul_assoc] using hw

/-- Projection-unit characterization of core invertibility in a unital `StarRing`: `a` is core
invertible iff there exists a star projection `p` such that `p * a = 0` and `IsUnit (a + p)`. -/
theorem isCoreInvertible_iff_exists_isStarProjection_mul_eq_zero_isUnit_add {a : R} :
    IsCoreInvertible a ↔ ∃ p : R, IsStarProjection p ∧ p * a = 0 ∧ IsUnit (a + p) := by
  refine ⟨fun ha ↦ ?_, fun ⟨p, hp, hpa, hu⟩ ↦ ?_⟩
  · set x := coreInverse a
    obtain ⟨haxa, _, _, _, hax2⟩ := ha.coreInverse_eqs
    set p : R := 1 - a * x
    have hp : IsStarProjection p :=
      ha.isCoreInverseOf_coreInverse.isOneThreeInverse.isStarProjection_mul.one_sub
    have hpa : p * a = 0 := by
      rw [sub_mul, one_mul, haxa, sub_self]
    have hpx : p * x = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← sq, hax2, sub_self]
    have hap_sq : (a * p) * (a * p) = 0 := by
      calc (a * p) * (a * p) = a * (p * a) * p := by simp only [mul_assoc]
        _ = 0 := by rw [hpa, mul_zero, zero_mul]
    have hap_comm_r : (a + p) * (x + p) = 1 + a * p := by
      calc (a + p) * (x + p) = a * x + a * p + p * x + p * p := by noncomm_ring
        _ = a * x + a * p + 0 + p := by rw [hpx, hp.isIdempotentElem.eq]
        _ = 1 + a * p := by simp only [p]; noncomm_ring
    have h1ap : (1 + a * p) * (1 - a * p) = 1 := by
      calc (1 + a * p) * (1 - a * p) = 1 - (a * p) * (a * p) := by noncomm_ring
        _ = 1 := by rw [hap_sq, sub_zero]
    have hpa_inv_left : ((x + p) * (1 - a * p)) * (a + p) = 1 := by
      have h1 : (1 - a * p) * (a + p) = a * (1 - p) + p := by
        calc (1 - a * p) * (a + p) = a + p - a * (p * a) - a * (p * p) := by noncomm_ring
          _ = a + p - a * 0 - a * p := by rw [hpa, hp.isIdempotentElem.eq]
          _ = a * (1 - p) + p := by noncomm_ring
      have hxp : x * p = 0 := by
        calc x * p = x * (1 - a * x) := rfl
          _ = x - x * a * x := by noncomm_ring
          _ = 0 := by rw [ha.coreInverse_eqs.2.1, sub_self]
      have h2 : (x + p) * (a * (1 - p) + p) = x * a * (1 - p) + p := by
        calc (x + p) * (a * (1 - p) + p)
            = x * a * (1 - p) + x * p + (p * a) * (1 - p) + p * p := by noncomm_ring
          _ = x * a * (1 - p) + 0 + 0 * (1 - p) + p := by
              rw [hxp, hpa, hp.isIdempotentElem.eq]
          _ = x * a * (1 - p) + p := by noncomm_ring
      have hxa1p : x * a * (1 - p) = 1 - p := by
        calc x * a * (1 - p) = x * a * (a * x) := by simp only [p, sub_sub_cancel]
          _ = (x * a ^ 2) * x := by simp only [sq, mul_assoc]
          _ = a * x := by rw [ha.coreInverse_eqs.2.2.2.1]
          _ = 1 - p := by simp only [p, sub_sub_cancel]
      rw [mul_assoc, h1, h2, hxa1p, sub_add_cancel]
    refine ⟨p, hp, hpa, ⟨⟨a + p, (x + p) * (1 - a * p), ?_, hpa_inv_left⟩, rfl⟩⟩
    rw [← mul_assoc, hap_comm_r, h1ap]
  · rcases hu with ⟨u, hu⟩
    let v : R := ↑u⁻¹
    let x : R := v * (1 - p)
    have hvu : v * (a + p) = 1 := by rw [← hu]; exact Units.inv_mul u
    have huv : (a + p) * v = 1 := by rw [← hu]; exact Units.mul_inv u
    have hpu : p * (a + p) = p := by
      rw [mul_add, hpa, zero_add, hp.isIdempotentElem.eq]
    have hpv : p * v = p := by
      calc p * v = (p * (a + p)) * v := by rw [hpu]
        _ = p * ((a + p) * v) := mul_assoc _ _ _
        _ = p := by rw [huv, mul_one]
    have hav : a * v = 1 - p := by
      have h : a * v + p * v = 1 := by simpa only [add_mul] using huv
      rw [hpv] at h
      exact eq_sub_of_add_eq h
    have hax : a * x = 1 - p := by
      calc a * x = (a * v) * (1 - p) := (mul_assoc a v (1 - p)).symm
        _ = (1 - p) * (1 - p) := by rw [hav]
        _ = 1 - p := hp.isIdempotentElem.one_sub.eq
    have hax_sa : star (a * x) = a * x := by
      rw [hax]
      exact hp.one_sub.isSelfAdjoint.star_eq
    have hxa2 : x * a ^ 2 = a := by
      have h1pa : (1 - p) * a = a := by rw [sub_mul, one_mul, hpa, sub_zero]
      have hvp_a : (v * p) * a = 0 := by rw [mul_assoc, hpa, mul_zero]
      have hva_a : v * a ^ 2 = a := by
        have h : (v * a + v * p) * a = a := by
          rw [← mul_add, hvu, one_mul]
        simpa only [add_mul, hvp_a, add_zero, sq, mul_assoc] using h
      calc x * a ^ 2 = v * ((1 - p) * a) * a := by simp only [x, sq, mul_assoc]
        _ = v * a ^ 2 := by simp only [sq, h1pa, mul_assoc]
        _ = a := hva_a
    have hax2 : a * x ^ 2 = x := by
      calc a * x ^ 2 = (a * x) * x := by simp only [sq, mul_assoc]
        _ = (1 - p) * (v * (1 - p)) := by rw [hax]
        _ = (v - p * v) * (1 - p) := by noncomm_ring
        _ = (v - p) * (1 - p) := by rw [hpv]
        _ = v * (1 - p) - p * (1 - p) := by noncomm_ring
        _ = x := by rw [hp.isIdempotentElem.mul_one_sub_self, sub_zero]
    exact ⟨x, isCoreInverseOf_iff_three_eqs.mpr ⟨hax_sa, hxa2, hax2⟩⟩

/-- Five-way `List.TFAE` characterization of core invertibility in a unital `StarRing`:
1. `IsCoreInvertible a`;
2. `∃ x : R, a * x * a = a ∧ x * a * x = x ∧ x * a ^ 2 = a ∧ a * x ^ 2 = x ∧ star (a * x) = a * x`;
3. `∃ p : R, IsStarProjection p ∧ p * a = 0 ∧ IsUnit (a + p)`;
4. `IsGroupInvertible a ∧ Submodule.span R ({a} : Set R) = Submodule.span R ({star a * a} : Set R)`;
5. `IsGroupInvertible a ∧ IsOneThreeInvertible a`. -/
theorem isCoreInvertible_five_tfae (a : R) :
    List.TFAE
      [IsCoreInvertible a,
       ∃ x : R, a * x * a = a ∧ x * a * x = x ∧
         x * a ^ 2 = a ∧ a * x ^ 2 = x ∧ star (a * x) = a * x,
       ∃ p : R, IsStarProjection p ∧ p * a = 0 ∧ IsUnit (a + p),
       IsGroupInvertible a ∧
         Submodule.span R ({a} : Set R) = Submodule.span R ({star a * a} : Set R),
       IsGroupInvertible a ∧ IsOneThreeInvertible a] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2, hx.2.2.1⟩,
      fun ⟨x, h1, h2, h3, h4, h5⟩ ↦ ⟨x, h1, h2, h5, h3, h4⟩⟩
  tfae_have 1 ↔ 3 := isCoreInvertible_iff_exists_isStarProjection_mul_eq_zero_isUnit_add
  tfae_have 4 ↔ 5 :=
    and_congr_right' isOneThreeInvertible_iff_span_left_eq_span_star_mul_self.symm
  tfae_have 1 ↔ 5 := isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible
  tfae_finish

end StarRingCore

section Witnesses

/-- Diagonal `2 × 2` projection `diag(1, 0)` over `ℚ`. -/
def finTwoProjQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Entry formula for `finTwoProjQ`. -/
@[simp]
theorem finTwoProjQ_apply (i j : Fin 2) :
    finTwoProjQ i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [finTwoProjQ, Matrix.of_apply]

/-- Rank-one idempotent `2 × 2` matrix over `ℚ` with first row `(1, 1)` and second row `(0, 0)`. -/
def finTwoRowQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Entry formula for `finTwoRowQ`. -/
@[simp]
theorem finTwoRowQ_apply (i j : Fin 2) :
    finTwoRowQ i j = if i = 0 then 1 else 0 := by
  rw [finTwoRowQ, Matrix.of_apply]

/-- Positive witness in `Matrix (Fin 2) (Fin 2) ℚ`: the diagonal projection `diag(1, 0)` is EP. -/
theorem isEP_finTwoProj : IsEP finTwoProjQ := by
  refine IsStarProjection.isEP ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Positive core-invertibility witness in `Matrix (Fin 2) (Fin 2) ℚ`: `finTwoRowQ` is core
invertible with core inverse `finTwoProjQ`. -/
theorem isCoreInvertible_finTwoRow :
    IsCoreInvertible finTwoRowQ ∧ coreInverse finTwoRowQ = finTwoProjQ := by
  have hc : IsCoreInverseOf finTwoRowQ finTwoProjQ := by
    rw [isCoreInverseOf_iff_three_eqs]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
      fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply]
  exact ⟨hc.isCoreInvertible, hc.eq_coreInverse.symm⟩

/-- Negative witness in `Matrix (Fin 2) (Fin 2) ℚ`: `finTwoRowQ` is core invertible and group
invertible yet not EP. -/
theorem not_isEP_finTwoRow : ¬ IsEP finTwoRowQ := by
  rw [isEP_iff_isCoreInvertible_and_eq]
  rintro ⟨_, hcd⟩
  have hidem : IsIdempotentElem finTwoRowQ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have heq : finTwoProjQ = finTwoRowQ := by
    rw [← isCoreInvertible_finTwoRow.2, hcd, hidem.drazinInverse_eq_self]
  have h01 := congrFun (congrFun heq 0) 1
  simp at h01

end Witnesses

end StarRing
