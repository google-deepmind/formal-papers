module

public import PaperLib.RingTheory.CoreInverse.PseudoCore
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.RingTheory.Nilpotent.Basic

/-!
# EP and `⋆`-DMP Elements in Rings with Involution

This module develops EP (range-Hermitian) and `⋆`-DMP elements across `StarMul` monoids with zero
and unital `StarRing`s, together with orthogonal and Zhuang–Chen commuting Drazin-sum formulas:

1. **Drazin helpers**: involution and power laws (`drazinInverse_star`,
   `drazinSpectralIdempotent_pow`), orthogonal sums (`IsDrazinInvertible.add_of_mul_eq_zero`,
   `drazinInverse_add_of_mul_eq_zero`), and Zhuang–Chen commuting perturbations
   (`isDrazinInvertible_add_iff_one_add_drazinInverse_mul`).
2. **EP elements (`StarRing.IsEP`)**: group/self-adjoint, spectral-projection, core-inverse, and
   `⋆`-DMP characterizations, involution/unitary invariance, and spectral annihilation.
3. **`⋆`-DMP elements (`StarRing.IsStarDMP`)**: five-way `List.TFAE` (`isStarDMP_tfae`),
   power/involution/unitary invariance, orthogonal sums, commuting products, Zhuang–Chen commuting
   sum reduction, and `2 × 2` integer matrix separation witnesses.

## Main declarations

- `drazinInverse_star`, `drazinSpectralIdempotent_pow`, `IsDrazinInvertible.add_of_mul_eq_zero`,
  `drazinInverse_add_of_mul_eq_zero`, `isDrazinInvertible_add_iff_one_add_drazinInverse_mul`,
  `drazinInverse_one_add_drazinInverse_mul_of_commute`, `drazinInverse_add_of_commute`,
  `drazinSpectralIdempotent_one_add_drazinInverse_mul_of_commute`,
  `drazinSpectralIdempotent_add_of_commute`.
- `StarRing.IsEP`, `StarRing.isEP_iff_isGroupInvertible_and_isSelfAdjoint`,
  `StarRing.isEP_iff_isGroupInvertible_and_isStarProjection_drazinSpectralIdempotent`,
  `StarRing.isEP_iff_isCoreInvertible_and_eq`, `StarRing.isEP_iff_isStarDMP_and_isGroupInvertible`,
  `IsStarProjection.isEP`, `IsUnit.isEP`, `StarRing.isEP_star_iff`,
  `StarRing.IsEP.drazinSpectralIdempotent_mul_self`.
- `StarRing.IsStarDMP`, `StarRing.isStarDMP_tfae`, `StarRing.isStarDMP_star_iff`,
  `StarRing.isStarDMP_pow_iff`, `StarRingEquiv.isStarDMP_iff`, `StarRingEquiv.isEP_iff`,
  `StarRing.isStarDMP_unitary_conj_iff`, `StarRing.isEP_unitary_conj_iff`,
  `StarRing.IsStarDMP.add_of_mul_eq_zero`, `StarRing.IsStarDMP.mul_of_commute`,
  `StarRing.isStarDMP_add_iff_one_add_drazinInverse_mul_of_commute`,
  `StarRing.isGroupInvertible_and_not_isStarDMP_int_matrix`,
  `StarRing.isStarDMP_and_not_isEP_int_matrix`, `StarRing.isEP_int_matrix`.

## References

* Ali Ghaffari, Fatemeh Zamiri, Marjan Sheibani, *New additive results of *-DMP elements on
  Banach algebras*, arXiv:2307.09849 (2023) (source licensed under CC BY 4.0).
-/

public section

section DrazinStarHelpers

private lemma isDrazinInverseOf_star_imp {R : Type*} [Monoid R] [StarMul R] {a x : R} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsDrazinInverseOf (star a) (star x) k := by
  have hc' : Commute (star a) (star x) := by
    change star a * star x = star x * star a; rw [← star_mul x a, ← star_mul a x, h.commute.eq]
  refine ⟨hc', by simpa only [star_mul, mul_assoc] using congrArg star h.mul_self, ?_⟩
  have hp := congrArg star h.pow_mul_self; rw [star_mul, star_mul, star_pow] at hp
  calc (star a) ^ k * star x * star a
      = (star x * star a) * (star a) ^ k := by
        rw [(hc'.pow_left k).eq, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc]
    _ = (star a) ^ k := by rw [hc'.symm.eq, mul_assoc, hp]

private lemma isDrazinInvertible_star_iff {R : Type*} [Monoid R] [StarMul R] {a : R} :
    IsDrazinInvertible (star a) ↔ IsDrazinInvertible a :=
  ⟨fun ⟨y, k, hy⟩ ↦ ⟨star y, k, by simpa only [star_star] using isDrazinInverseOf_star_imp hy⟩,
    fun ⟨x, k, hx⟩ ↦ ⟨star x, k, isDrazinInverseOf_star_imp hx⟩⟩

private lemma isGroupInvertible_star_iff {R : Type*} [Monoid R] [StarMul R] {a : R} :
    IsGroupInvertible (star a) ↔ IsGroupInvertible a :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨star y, by simpa only [star_star] using isDrazinInverseOf_star_imp hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨star x, isDrazinInverseOf_star_imp hx⟩⟩

private lemma star_zero_of_monoidWithZero {R : Type*} [MonoidWithZero R] [StarMul R] :
    star (0 : R) = 0 := by
  calc star (0 : R) = star (0 * star 0) := by rw [zero_mul]
    _ = 0 := by rw [star_mul 0 (star 0), star_star, zero_mul]

/-- Unconditional commutation of `drazinInverse` with `star` in any `StarMul` monoid with zero. -/
@[simp, grind =] theorem drazinInverse_star {R : Type*} [MonoidWithZero R] [StarMul R] (a : R) :
    drazinInverse (star a) = star (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · exact (isDrazinInverseOf_star_imp ha.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible (mt isDrazinInvertible_star_iff.mp ha),
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha, star_zero_of_monoidWithZero]

private lemma pow_mul_drazinInverse_pow {R : Type*} [MonoidWithZero R] {a : R} {k : ℕ}
    (hk : 1 ≤ k) : a ^ k * drazinInverse (a ^ k) = a * drazinInverse a := by
  rw [drazinInverse_pow]; exact pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse a)
    (drazinInverse_mul_self a) hk

/-- Power invariance `drazinSpectralIdempotent (a ^ k) = drazinSpectralIdempotent a` (`1 ≤ k`). -/
theorem drazinSpectralIdempotent_pow {R : Type*} [Ring R] {a : R} {k : ℕ} (hk : 1 ≤ k) :
    drazinSpectralIdempotent (a ^ k) = drazinSpectralIdempotent a := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, pow_mul_drazinInverse_pow hk]

end DrazinStarHelpers

section PureRingDrazinSums

variable {R : Type*} [Ring R]

private lemma drazinSpectralIdempotent_mul_self_of_isGroupInvertible {a : R}
    (ha : IsGroupInvertible a) :
    drazinSpectralIdempotent a * a = 0 ∧ a * drazinSpectralIdempotent a = 0 := by
  obtain ⟨x, hx⟩ := ha
  have hd : IsDrazinInverseOf a (drazinInverse a) 1 := hx.eq_drazinInverse ▸ hx
  have hada : a * drazinInverse a * a = a := by simpa only [pow_one] using hd.pow_mul_self
  have h1 : drazinSpectralIdempotent a * a = 0 := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, hada, sub_self]
  exact ⟨h1, (commute_drazinSpectralIdempotent a).eq.trans h1⟩

private lemma add_pow_eq_pow_add_pow_of_mul_eq_zero {a b : R} (hab : a * b = 0) (hba : b * a = 0) :
    ∀ {m : ℕ}, 1 ≤ m → (a + b) ^ m = a ^ m + b ^ m
  | 0, hm => absurd hm (by decide)
  | 1, _ => by simp only [pow_one]
  | m + 2, _ => by
    have ih := add_pow_eq_pow_add_pow_of_mul_eq_zero hab hba (Nat.succ_pos m)
    have hab' : a ^ (m + 1) * b = 0 := by rw [pow_succ, mul_assoc, hab, mul_zero]
    have hba' : b ^ (m + 1) * a = 0 := by rw [pow_succ, mul_assoc, hba, mul_zero]
    rw [pow_succ (a + b) (m + 1), ih, add_mul, mul_add, mul_add, ← pow_succ, ← pow_succ,
      hab', hba', add_zero, zero_add]

private lemma drazin_orth_zero {a x b : R} (hc : Commute a x) (hxax : x * a * x = x)
    (hab : a * b = 0) (hba : b * a = 0) : x * b = 0 ∧ b * x = 0 := by
  have hx1 : x = x ^ 2 * a := by
    simpa only [pow_one] using eq_pow_succ_mul_pow_of_commute_of_mul_self hc hxax 1
  have hx2 : x = a * x ^ 2 := by
    simpa only [pow_one] using eq_pow_mul_pow_succ_of_commute_of_mul_self hc hxax 1
  exact ⟨by rw [hx1, mul_assoc, hab, mul_zero], by rw [hx2, ← mul_assoc, hba, zero_mul]⟩

private lemma isDrazinInverseOf_add_of_mul_eq_zero {a b x y : R} {k₁ k₂ : ℕ}
    (hx : IsDrazinInverseOf a x k₁) (hy : IsDrazinInverseOf b y k₂)
    (hab : a * b = 0) (hba : b * a = 0) :
    IsDrazinInverseOf (a + b) (x + y) (max (max k₁ k₂) 1) := by
  obtain ⟨hxb, hbx⟩ := drazin_orth_zero hx.1 hx.2.1 hab hba
  obtain ⟨hya, hay⟩ := drazin_orth_zero hy.1 hy.2.1 hba hab
  have hab_xy : (a + b) * (x + y) = a * x + b * y := by
    rw [add_mul, mul_add, mul_add, hay, hbx, add_zero, zero_add]
  have hxy_ab : (x + y) * (a + b) = a * x + b * y := by
    rw [add_mul, mul_add, mul_add, hxb, hya, add_zero, zero_add, hx.1.eq, hy.1.eq]
  set m := max (max k₁ k₂) 1; have hm1 : 1 ≤ m := le_max_right _ 1
  have hxm := hx.mono (le_trans (le_max_left k₁ k₂) (le_max_left _ 1))
  have hym := hy.mono (le_trans (le_max_right k₁ k₂) (le_max_left _ 1))
  refine ⟨hab_xy.trans hxy_ab.symm, ?_, ?_⟩
  · rw [hxy_ab, add_mul, mul_add, mul_add, hx.1.eq, hy.1.eq, hx.2.1, hy.2.1, mul_assoc x a y,
      hay, mul_zero, add_zero, mul_assoc y b x, hbx, mul_zero, zero_add]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm1)
    have ham_b : a ^ m * (b * y) = 0 := by
      rw [hr, pow_succ, mul_assoc (a ^ r) a, ← mul_assoc a b y, hab, zero_mul, mul_zero]
    have hbm_a : b ^ m * (a * x) = 0 := by
      rw [hr, pow_succ, mul_assoc (b ^ r) b, ← mul_assoc b a x, hba, zero_mul, mul_zero]
    rw [add_pow_eq_pow_add_pow_of_mul_eq_zero hab hba hm1, mul_assoc, hxy_ab, add_mul, mul_add,
      mul_add, ham_b, hbm_a, add_zero, zero_add, hx.1.eq, hy.1.eq, ← mul_assoc, hxm.2.2,
      ← mul_assoc, hym.2.2]

/-- Orthogonal sum of Drazin-invertible elements when `a * b = 0` and `b * a = 0`. -/
theorem IsDrazinInvertible.add_of_mul_eq_zero {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hab : a * b = 0) (hba : b * a = 0) :
    IsDrazinInvertible (a + b) :=
  let ⟨x, _, hx⟩ := ha; let ⟨y, _, hy⟩ := hb
  ⟨x + y, _, isDrazinInverseOf_add_of_mul_eq_zero hx hy hab hba⟩

/-- Orthogonal Drazin-inverse additivity: `drazinInverse (a + b) = drazinInverse a +
drazinInverse b` when `a * b = 0` and `b * a = 0`. -/
theorem drazinInverse_add_of_mul_eq_zero {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hab : a * b = 0) (hba : b * a = 0) :
    drazinInverse (a + b) = drazinInverse a + drazinInverse b :=
  (isDrazinInverseOf_add_of_mul_eq_zero ha.isDrazinInverseOf_drazinInverse
    hb.isDrazinInverseOf_drazinInverse hab hba).eq_drazinInverse.symm

private lemma mul_drazinInverse_add_of_mul_eq_zero {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hab : a * b = 0) (hba : b * a = 0) :
    (a + b) * drazinInverse (a + b) = a * drazinInverse a + b * drazinInverse b := by
  have hbad := (drazin_orth_zero (commute_drazinInverse a) (drazinInverse_mul_self a) hab hba).2
  have habd := (drazin_orth_zero (commute_drazinInverse b) (drazinInverse_mul_self b) hba hab).2
  rw [drazinInverse_add_of_mul_eq_zero ha hb hab hba, add_mul, mul_add, mul_add, habd, hbad,
    add_zero, zero_add]

/-- Orthogonal sum formula for `drazinSpectralIdempotent` when `a * b = 0` and `b * a = 0`. -/
theorem drazinSpectralIdempotent_add_of_mul_eq_zero {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hab : a * b = 0) (hba : b * a = 0) :
    drazinSpectralIdempotent (a + b) =
      drazinSpectralIdempotent a * drazinSpectralIdempotent b := by
  have horth : (a * drazinInverse a) * (b * drazinInverse b) = 0 := by
    rw [(commute_drazinInverse a).eq, mul_assoc (drazinInverse a) a, ← mul_assoc a b, hab,
      zero_mul, mul_zero]
  rw [drazinSpectralIdempotent_def, mul_drazinInverse_add_of_mul_eq_zero ha hb hab hba,
    drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, sub_mul, one_mul, mul_sub,
    mul_one, horth]
  abel

private lemma isNilpotent_mul_left_of_commute {x y : R} (hc : Commute x y) (hx : IsNilpotent x) :
    IsNilpotent (x * y) := let ⟨k, hk⟩ := hx; ⟨k, by rw [hc.mul_pow, hk, zero_mul]⟩

private lemma isNilpotent_mul_right_of_commute {x y : R} (hc : Commute x y) (hy : IsNilpotent y) :
    IsNilpotent (x * y) := let ⟨k, hk⟩ := hy; ⟨k, by rw [hc.mul_pow, hk, mul_zero]⟩

private lemma mul_drazinInverse_mul_spectral (a : R) :
    (a * drazinInverse a) * drazinSpectralIdempotent a = 0 ∧
      drazinSpectralIdempotent a * (a * drazinInverse a) = 0 :=
  ⟨by rw [mul_assoc, drazinInverse_mul_drazinSpectralIdempotent, mul_zero],
   by rw [← mul_assoc, (commute_drazinSpectralIdempotent a).symm.eq, mul_assoc,
     drazinSpectralIdempotent_mul_drazinInverse, mul_zero]⟩

private lemma one_add_drazinInverse_mul_spectral {a b : R} (hcomm : Commute a b) :
    (1 + drazinInverse a * b) * drazinSpectralIdempotent a = drazinSpectralIdempotent a := by
  rw [add_mul, one_mul, mul_assoc (drazinInverse a) b,
    (commute_drazinSpectralIdempotent_of_commute hcomm).symm.eq, ← mul_assoc,
    drazinInverse_mul_drazinSpectralIdempotent, zero_mul, add_zero]

private lemma one_add_drazinInverse_mul_sq {a b : R} (ha : IsDrazinInvertible a)
    (hcomm : Commute a b) :
    (1 + drazinInverse a * b) * (a ^ 2 * drazinInverse a) = a * drazinInverse a * (a + b) := by
  have hc_da_b := ha.commute_drazinInverse_of_commute hcomm
  have h1 : a ^ 2 * drazinInverse a = a * drazinInverse a * a := by
    rw [sq, mul_assoc]; nth_rw 1 [(commute_drazinInverse a).eq]; rw [← mul_assoc]
  have h2 : drazinInverse a * b * (a ^ 2 * drazinInverse a) = a * drazinInverse a * b := by
    rw [mul_assoc (drazinInverse a) b, ((hcomm.symm.pow_right 2).mul_right hc_da_b.symm).eq,
      ← mul_assoc (drazinInverse a) _ b, ha.isDrazinInverseOf_drazinInverse.mul_sq_mul_self]
  rw [add_mul, one_mul, h2, h1, ← mul_add]

private lemma isDrazinInverseOf_one_add_drazinInverse_mul_aux {a b : R} (ha : IsDrazinInvertible a)
    (hab : IsDrazinInvertible (a + b)) (hcomm : Commute a b) :
    ∃ k : ℕ, IsDrazinInverseOf (1 + drazinInverse a * b)
      (drazinSpectralIdempotent a + a ^ 2 * drazinInverse a * drazinInverse (a + b)) k := by
  let da := drazinInverse a; let pa := drazinSpectralIdempotent a
  let s := a + b; let ds := drazinInverse s; let c := 1 + da * b; let x := pa + a ^ 2 * da * ds
  have hc_da_a : Commute da a := (commute_drazinInverse a).symm
  have hc_da_b : Commute da b := ha.commute_drazinInverse_of_commute hcomm
  have hc_s_a : Commute s a := (Commute.refl a).add_left hcomm.symm
  have hc_s_b : Commute s b := hcomm.add_left (Commute.refl b)
  have hc_s_da : Commute s da := hc_da_a.symm.add_left hc_da_b.symm
  have hc_ds_a : Commute ds a := hab.commute_drazinInverse_of_commute hc_s_a
  have hc_ds_b : Commute ds b := hab.commute_drazinInverse_of_commute hc_s_b
  have hc_ds_da : Commute ds da := hab.commute_drazinInverse_of_commute hc_s_da
  have hc_c_pa : Commute c pa := (Commute.one_left pa).add_left
    ((commute_drazinSpectralIdempotent_drazinInverse a).symm.mul_left
      (commute_drazinSpectralIdempotent_of_commute hcomm).symm)
  have hc_cx : Commute c x := hc_c_pa.add_right (((((Commute.one_left _).add_left
    ((hc_da_a.pow_right 2).mul_left (hcomm.symm.pow_right 2))).mul_right
      ((Commute.one_left da).add_left ((Commute.refl da).mul_left hc_da_b.symm))).mul_right
      ((Commute.one_left ds).add_left (hc_ds_da.symm.mul_left hc_ds_b.symm))))
  have hcx : c * x = pa + a * da * (s * ds) := by
    change (1 + da * b) * (pa + a ^ 2 * da * ds) = _; rw [mul_add,
      one_add_drazinInverse_mul_spectral hcomm, ← mul_assoc (1 + da * b) (a ^ 2 * da) ds,
      one_add_drazinInverse_mul_sq ha hcomm, mul_assoc]
  have h_x_cx : x * c * x = x := by
    rw [hc_cx.symm.eq, hcx]
    change (pa + a * da * (s * ds)) * (pa + a ^ 2 * da * ds) = pa + a ^ 2 * da * ds
    rw [add_mul, mul_add, mul_add, (isIdempotentElem_drazinSpectralIdempotent a).eq]
    have h2 : pa * (a ^ 2 * da * ds) = 0 := by
      rw [mul_assoc (a ^ 2) da ds, ← mul_assoc pa (a ^ 2),
        ((commute_drazinSpectralIdempotent a).symm.pow_right 2).eq, mul_assoc (a ^ 2) pa,
        ← mul_assoc pa da ds, drazinSpectralIdempotent_mul_drazinInverse, zero_mul, mul_zero]
    have h3 : a * da * (s * ds) * pa = 0 := by
      have hc_sds_pa : Commute (s * ds) pa :=
        (commute_drazinSpectralIdempotent_of_commute hc_s_a.symm).symm.mul_left
          (commute_drazinSpectralIdempotent_of_commute hc_ds_a.symm).symm
      rw [mul_assoc (a * da), hc_sds_pa.eq, ← mul_assoc (a * da) pa,
        (mul_drazinInverse_mul_spectral a).1, zero_mul]
    have h4 : a * da * (s * ds) * (a ^ 2 * da * ds) = a ^ 2 * da * ds := by
      have hc_sds_a2da : Commute (s * ds) (a ^ 2 * da) := ((hc_s_a.pow_right 2).mul_right
        hc_s_da).mul_left ((hc_ds_a.pow_right 2).mul_right hc_ds_da)
      have hada_a2da : (a * da) * (a ^ 2 * da) = a ^ 2 * da := by
        rw [mul_assoc a da, ha.isDrazinInverseOf_drazinInverse.mul_sq_mul_self, ← mul_assoc, ← sq]
      have hsds_ds : s * ds * ds = ds := by
        rw [(commute_drazinInverse s).eq, drazinInverse_mul_self]
      calc a * da * (s * ds) * (a ^ 2 * da * ds) = ((a * da) * (a ^ 2 * da)) * (s * ds * ds) := by
            rw [mul_assoc (a * da), ← mul_assoc (s * ds) (a ^ 2 * da) ds, hc_sds_a2da.eq]
            simp only [mul_assoc]
        _ = a ^ 2 * da * ds := by rw [hada_a2da, hsds_ds]
    rw [h2, h3, h4, add_zero, zero_add]
  have h1_sub_cx : 1 - c * x = a * da * drazinSpectralIdempotent s := by
    rw [hcx]; change 1 - ((1 - a * da) + a * da * (s * ds)) = a * da * (1 - s * ds)
    rw [mul_sub, mul_one]; abel
  have hc_ada : c * (a * da) = da * s := by
    have hada : da * (a * da) = da := by rw [← mul_assoc, drazinInverse_mul_self]
    calc (1 + da * b) * (a * da) = a * da + (da * (a * da)) * b := by
          rw [add_mul, one_mul, mul_assoc da b (a * da), (hcomm.symm.mul_right hc_da_b.symm).eq,
            ← mul_assoc da (a * da) b]
      _ = da * (a + b) := by rw [hada, hc_da_a.symm.eq, mul_add]
  have hdef : c - c ^ 2 * x = da * (s * drazinSpectralIdempotent s) := by
    calc c - c ^ 2 * x = c * (1 - c * x) := by rw [mul_sub, mul_one, sq, mul_assoc]
      _ = da * (s * drazinSpectralIdempotent s) := by
          rw [h1_sub_cx, ← mul_assoc c (a * da), hc_ada, mul_assoc]
  have hc_da_nil :=
    hc_s_da.symm.mul_right (commute_drazinSpectralIdempotent_of_commute hc_s_da).symm
  rcases isNilpotent_mul_right_of_commute hc_da_nil hab.isNilpotent_mul_drazinSpectralIdempotent
    with ⟨k, hk⟩
  exact ⟨k + 1, (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (Nat.succ_pos k)).mpr
    ⟨hc_cx, h_x_cx, by rw [hdef, pow_succ, hk, zero_mul]⟩⟩

/-- When `a` is Drazin invertible and `Commute a b`, `1 + a * drazinSpectralIdempotent a *
drazinInverse b` is unconditionally a unit in `R`. -/
theorem isUnit_one_add_mul_drazinSpectralIdempotent_mul_drazinInverse {a b : R}
    (ha : IsDrazinInvertible a) (hcomm : Commute a b) :
    IsUnit (1 + a * drazinSpectralIdempotent a * drazinInverse b) := by
  by_cases hb : IsDrazinInvertible b
  · have hc_bd_a := hb.commute_drazinInverse_of_commute hcomm.symm
    have hc_nil := hc_bd_a.symm.mul_left (commute_drazinSpectralIdempotent_of_commute hc_bd_a.symm)
    exact (isNilpotent_mul_left_of_commute hc_nil
      ha.isNilpotent_mul_drazinSpectralIdempotent).isUnit_one_add
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hb, mul_zero, add_zero]; exact isUnit_one

private lemma isDrazinInverseOf_defect_sum_aux {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hcomm : Commute a b) :
    let pa := drazinSpectralIdempotent a
    let z₂ := drazinInverse b *
      ↑(isUnit_one_add_mul_drazinSpectralIdempotent_mul_drazinInverse ha hcomm).unit⁻¹ * pa
    (∃ k : ℕ, IsDrazinInverseOf ((a + b) * pa) z₂ k) ∧
      ((a + b) * pa) * z₂ = b * drazinInverse b * pa := by
  let pa := drazinSpectralIdempotent a; let db := drazinInverse b
  let pb := drazinSpectralIdempotent b
  let hu := isUnit_one_add_mul_drazinSpectralIdempotent_mul_drazinInverse ha hcomm
  let v : R := ↑hu.unit⁻¹; let s₂ := (a + b) * pa; let z₂ := db * v * pa
  have hu_eq : (hu.unit : R) = 1 + a * pa * db := hu.unit_spec
  have hc_db_a : Commute db a := hb.commute_drazinInverse_of_commute hcomm.symm
  have hc_db_b : Commute db b := (commute_drazinInverse b).symm
  have hc_pa_a : Commute pa a := (commute_drazinSpectralIdempotent a).symm
  have hc_pa_b : Commute pa b := commute_drazinSpectralIdempotent_of_commute hcomm
  have hc_pa_db : Commute pa db := commute_drazinSpectralIdempotent_of_commute hc_db_a.symm
  have hc_pb_a : Commute pb a := commute_drazinSpectralIdempotent_of_commute hcomm.symm
  have hc_pb_pa : Commute pb pa := commute_drazinSpectralIdempotent_of_commute hc_pa_b.symm
  have hc_u_ab : Commute (hu.unit : R) (a + b) := by
    rw [hu_eq]
    exact ((Commute.one_left a).add_left (((Commute.refl a).mul_left hc_pa_a).mul_left
      hc_db_a)).add_right
      ((Commute.one_left b).add_left ((hcomm.mul_left hc_pa_b).mul_left hc_db_b))
  have hc_v_pa : Commute v pa := Commute.units_inv_left (by
    rw [hu_eq]; exact (Commute.one_left pa).add_left
      ((hc_pa_a.symm.mul_left (Commute.refl pa)).mul_left hc_pa_db.symm))
  have hc_s₂_z₂ : Commute s₂ z₂ :=
    (((hc_db_a.add_right hc_db_b).mul_right hc_pa_db.symm).symm.mul_right
      ((Commute.units_inv_left hc_u_ab).mul_right hc_v_pa).symm).mul_right
      ((hc_pa_a.add_right hc_pa_b).mul_right (Commute.refl pa)).symm
  have hbdb_u : (b * db) * (hu.unit : R) = a * pa * db + b * db := by
    have hc_bdb_apa := (hcomm.symm.mul_right hc_pa_b.symm).mul_left
      (hc_db_a.mul_right hc_pa_db.symm)
    rw [hu_eq, mul_add, mul_one, ← mul_assoc (b * db) (a * pa) db, hc_bdb_apa.eq,
      mul_assoc (a * pa) (b * db) db, hc_db_b.symm.eq, drazinInverse_mul_self, add_comm]
  have hs₂_z₂ : s₂ * z₂ = b * db * pa := by
    have hpa_idem : pa * pa = pa := (isIdempotentElem_drazinSpectralIdempotent a).eq
    have hs₂_db : s₂ * db = (a * pa * db + b * db) * pa := by
      change (a + b) * pa * db = _
      have h_apa : a * pa * db * pa = a * pa * db := by
        rw [mul_assoc (a * pa) db pa, ← hc_pa_db.eq, ← mul_assoc (a * pa) pa db,
          mul_assoc a pa pa, hpa_idem]
      rw [add_mul a b pa, add_mul (a * pa) (b * pa) db, mul_assoc b pa db, hc_pa_db.eq,
        ← mul_assoc b db pa, add_mul (a * pa * db) (b * db) pa, h_apa]
    calc s₂ * (db * v * pa) = ((s₂ * db) * v) * pa := by simp only [mul_assoc]
      _ = ((b * db * (hu.unit : R)) * v * pa) * pa := by
          rw [hs₂_db, ← hbdb_u, mul_assoc (b * db * (hu.unit : R)) pa v, hc_v_pa.symm.eq,
            ← mul_assoc (b * db * (hu.unit : R)) v pa]
      _ = b * db * pa := by
          rw [mul_assoc (b * db) (hu.unit : R) v, Units.mul_inv, mul_one, mul_assoc, hpa_idem]
  have hz₂_s₂_z₂ : z₂ * s₂ * z₂ = z₂ := by
    calc z₂ * s₂ * z₂ = (b * db * db) * v * (pa * pa) := by
          rw [hc_s₂_z₂.symm.eq, hs₂_z₂, mul_assoc (b * db) pa (db * v * pa),
            ← mul_assoc pa (db * v) pa, (hc_pa_db.mul_right hc_v_pa.symm).eq]; simp only [mul_assoc]
      _ = z₂ := by rw [hc_db_b.symm.eq, drazinInverse_mul_self,
          (isIdempotentElem_drazinSpectralIdempotent a).eq]
  have hs₂_def : s₂ - s₂ ^ 2 * z₂ = (a * pa) * pb + pa * (b * pb) := by
    have hpa_sub : pa * (1 - b * db * pa) = pa * pb := by
      change pa * (1 - b * db * pa) = pa * (1 - b * db)
      rw [mul_sub, mul_one, mul_sub, mul_one, ← mul_assoc pa (b * db) pa,
        (hc_pa_b.mul_right hc_pa_db).eq, mul_assoc (b * db) pa pa,
        (isIdempotentElem_drazinSpectralIdempotent a).eq, (hc_pa_b.mul_right hc_pa_db).symm.eq]
    calc s₂ - s₂ ^ 2 * z₂ = s₂ * (1 - s₂ * z₂) := by rw [mul_sub, mul_one, sq, mul_assoc]
      _ = (a + b) * (pa * pb) := by change (a + b) * pa * _ = _; rw [hs₂_z₂, mul_assoc, hpa_sub]
      _ = (a * pa) * pb + pa * (b * pb) := by
          rw [add_mul, ← mul_assoc a pa pb, ← mul_assoc b pa pb, hc_pa_b.symm.eq, mul_assoc pa b pb]
  have hs₂_nil : IsNilpotent (s₂ - s₂ ^ 2 * z₂) := by
    rw [hs₂_def]
    have hn₁ := isNilpotent_mul_left_of_commute (hc_pb_a.symm.mul_left hc_pb_pa.symm)
      ha.isNilpotent_mul_drazinSpectralIdempotent
    have hn₂ := isNilpotent_mul_right_of_commute (hc_pa_b.mul_right hc_pb_pa.symm)
      hb.isNilpotent_mul_drazinSpectralIdempotent
    have hc_pb_b : Commute b pb := commute_drazinSpectralIdempotent b
    exact (((hc_pa_a.symm.mul_left (Commute.refl pa)).mul_left hc_pb_pa).mul_right
      (((hcomm.mul_left hc_pa_b).mul_left hc_pb_b.symm).mul_right
        ((hc_pb_a.symm.mul_left hc_pb_pa.symm).mul_left (Commute.refl pb)))).isNilpotent_add hn₁ hn₂
  rcases hs₂_nil with ⟨k, hk⟩
  exact ⟨⟨k + 1, (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (Nat.succ_pos k)).mpr
    ⟨hc_s₂_z₂, hz₂_s₂_z₂, by rw [pow_succ, hk, zero_mul]⟩⟩, hs₂_z₂⟩

private lemma isDrazinInvertible_add_and_eq_of_one_add_aux {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hc : IsDrazinInvertible (1 + drazinInverse a * b))
    (hcomm : Commute a b) :
    IsDrazinInvertible (a + b) ∧
      drazinInverse (a + b) = drazinInverse (1 + drazinInverse a * b) * drazinInverse a +
        drazinInverse b *
          ↑(isUnit_one_add_mul_drazinSpectralIdempotent_mul_drazinInverse ha hcomm).unit⁻¹ *
          drazinSpectralIdempotent a ∧
      drazinSpectralIdempotent (a + b) =
        a * drazinInverse a * drazinSpectralIdempotent (1 + drazinInverse a * b) +
          drazinSpectralIdempotent a * drazinSpectralIdempotent b := by
  let da := drazinInverse a; let pa := drazinSpectralIdempotent a; let db := drazinInverse b
  let c := 1 + da * b; let dc := drazinInverse c; let s₁ := c * (a ^ 2 * da)
  let s₂ := (a + b) * pa
  have hc_da_a : Commute da a := (commute_drazinInverse a).symm
  have hc_da_b : Commute da b := ha.commute_drazinInverse_of_commute hcomm
  have hc_pa_a : Commute pa a := (commute_drazinSpectralIdempotent a).symm
  have hc_pa_b : Commute pa b := commute_drazinSpectralIdempotent_of_commute hcomm
  have hc_pa_db : Commute pa db := commute_drazinSpectralIdempotent_of_commute
    (hb.commute_drazinInverse_of_commute hcomm.symm).symm
  have hc_ab_pa : Commute (a + b) pa := hc_pa_a.symm.add_left hc_pa_b.symm
  have hc_ab_ada : Commute (a + b) (a * da) :=
    ((Commute.refl a).mul_right hc_da_a.symm).add_left (hcomm.symm.mul_right hc_da_b.symm)
  have hs₁_eq : s₁ = (a + b) * (a * da) := by
    change (1 + da * b) * (a ^ 2 * da) = _; rw [one_add_drazinInverse_mul_sq ha hcomm, hc_ab_ada.eq]
  have hsum : s₁ + s₂ = a + b := by
    change s₁ + (a + b) * (1 - a * da) = a + b; rw [hs₁_eq, ← mul_add, add_sub_cancel, mul_one]
  have hs₁₂ : s₁ * s₂ = 0 := by
    change s₁ * ((a + b) * pa) = 0
    rw [hs₁_eq, mul_assoc (a + b) (a * da), ← mul_assoc (a * da) (a + b) pa, hc_ab_ada.symm.eq,
      mul_assoc (a + b) (a * da) pa, (mul_drazinInverse_mul_spectral a).1, mul_zero, mul_zero]
  have hs₂₁ : s₂ * s₁ = 0 := by
    change (a + b) * pa * s₁ = 0
    rw [hs₁_eq, mul_assoc (a + b) pa, ← mul_assoc pa (a + b) (a * da), hc_ab_pa.symm.eq,
      mul_assoc (a + b) pa (a * da), (mul_drazinInverse_mul_spectral a).2, mul_zero, mul_zero]
  have hc_c_a2da : Commute c (a ^ 2 * da) := (Commute.one_left _).add_left
    (((hc_da_a.pow_right 2).mul_right (Commute.refl da)).mul_left
      ((hcomm.symm.pow_right 2).mul_right hc_da_b.symm))
  have hself := ha.isDrazinInverseOf_drazinInverse.drazinInverse_self
  have ha2da_inv : IsDrazinInverseOf (a ^ 2 * da) da 1 := ⟨hself.1.symm,
    by simpa only [pow_one] using hself.2.2, by simpa only [pow_one] using hself.2.1⟩
  have hs₁_draz : IsDrazinInvertible s₁ := hc.mul_of_commute ⟨da, 1, ha2da_inv⟩ hc_c_a2da
  have hs₁_inv : drazinInverse s₁ = dc * da := by
    rw [hc.drazinInverse_mul_of_commute ⟨da, 1, ha2da_inv⟩ hc_c_a2da,
      ha2da_inv.eq_drazinInverse.symm]
  have hs₁_prod : s₁ * drazinInverse s₁ = a * da * (c * dc) := by
    have hc_dc_a2da : Commute dc (a ^ 2 * da) := hc.commute_drazinInverse_of_commute hc_c_a2da
    have hc_c_ada : Commute c (a * da) := (Commute.one_left _).add_left
      ((hc_da_a.mul_right (Commute.refl da)).mul_left (hcomm.symm.mul_right hc_da_b.symm))
    calc s₁ * drazinInverse s₁ = (c * dc) * (a ^ 2 * da * da) := by
          change (c * (a ^ 2 * da)) * drazinInverse s₁ = _
          rw [hs₁_inv, mul_assoc c (a ^ 2 * da), ← mul_assoc (a ^ 2 * da) dc da, hc_dc_a2da.symm.eq]
          simp only [mul_assoc]
      _ = a * da * (c * dc) := by
          rw [ha.isDrazinInverseOf_drazinInverse.sq_mul_mul_self]
          exact (hc_c_ada.mul_left (hc.commute_drazinInverse_of_commute hc_c_ada)).eq
  obtain ⟨⟨k₂, hs₂_inv_of⟩, hs₂_z₂⟩ := isDrazinInverseOf_defect_sum_aux ha hb hcomm
  have hs₂_draz : IsDrazinInvertible s₂ := ⟨_, k₂, hs₂_inv_of⟩
  refine ⟨hsum ▸ hs₁_draz.add_of_mul_eq_zero hs₂_draz hs₁₂ hs₂₁, ?_, ?_⟩
  · rw [← hsum, drazinInverse_add_of_mul_eq_zero hs₁_draz hs₂_draz hs₁₂ hs₂₁, hs₁_inv,
      hs₂_inv_of.eq_drazinInverse.symm]
  · rw [drazinSpectralIdempotent_def (a + b), ← hsum,
      mul_drazinInverse_add_of_mul_eq_zero hs₁_draz hs₂_draz hs₁₂ hs₂₁,
      hs₁_prod, ← hs₂_inv_of.eq_drazinInverse, hs₂_z₂]
    change 1 - (a * da * (c * dc) + b * db * pa) = a * da * (1 - c * dc) + pa * (1 - b * db)
    rw [mul_sub (a * da), mul_one, mul_sub pa, mul_one, (hc_pa_b.mul_right hc_pa_db).eq]
    change 1 - (a * da * (c * dc) + b * db * pa) =
      a * da - a * da * (c * dc) + ((1 - a * da) - b * db * pa); abel

/-- **Zhuang–Chen commuting Drazin sum equivalence**: for Drazin-invertible commuting `a` and `b`,
`a + b` is Drazin invertible iff `1 + drazinInverse a * b` is Drazin invertible. -/
theorem isDrazinInvertible_add_iff_one_add_drazinInverse_mul {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hcomm : Commute a b) :
    IsDrazinInvertible (a + b) ↔ IsDrazinInvertible (1 + drazinInverse a * b) :=
  ⟨fun hab ↦ let ⟨k, hk⟩ := isDrazinInverseOf_one_add_drazinInverse_mul_aux ha hab hcomm
    ⟨_, k, hk⟩,
   fun hc ↦ (isDrazinInvertible_add_and_eq_of_one_add_aux ha hb hc hcomm).1⟩

/-- **Zhuang–Chen forward Drazin-inverse formula** for `1 + drazinInverse a * b`. -/
theorem drazinInverse_one_add_drazinInverse_mul_of_commute {a b : R} (ha : IsDrazinInvertible a)
    (hab : IsDrazinInvertible (a + b)) (hcomm : Commute a b) :
    drazinInverse (1 + drazinInverse a * b) =
      drazinSpectralIdempotent a + a ^ 2 * drazinInverse a * drazinInverse (a + b) :=
  let ⟨_, hk⟩ := isDrazinInverseOf_one_add_drazinInverse_mul_aux ha hab hcomm
  hk.eq_drazinInverse.symm

/-- **Zhuang–Chen forward spectral-idempotent formula** for `1 + drazinInverse a * b`. -/
theorem drazinSpectralIdempotent_one_add_drazinInverse_mul_of_commute {a b : R}
    (ha : IsDrazinInvertible a) (hab : IsDrazinInvertible (a + b)) (hcomm : Commute a b) :
    drazinSpectralIdempotent (1 + drazinInverse a * b) =
      a * drazinInverse a * drazinSpectralIdempotent (a + b) := by
  rw [drazinSpectralIdempotent_def,
    drazinInverse_one_add_drazinInverse_mul_of_commute ha hab hcomm, mul_add,
    one_add_drazinInverse_mul_spectral hcomm, ← mul_assoc _ (a ^ 2 * drazinInverse a),
    one_add_drazinInverse_mul_sq ha hcomm, mul_assoc (a * drazinInverse a),
    drazinSpectralIdempotent_def a, drazinSpectralIdempotent_def (a + b), mul_sub, mul_one]
  abel

/-- **Zhuang–Chen backward Drazin-inverse formula** for `a + b` when `Commute a b`. -/
theorem drazinInverse_add_of_commute {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hc : IsDrazinInvertible (1 + drazinInverse a * b))
    (hcomm : Commute a b) :
    drazinInverse (a + b) = drazinInverse (1 + drazinInverse a * b) * drazinInverse a +
      drazinInverse b *
        ↑(isUnit_one_add_mul_drazinSpectralIdempotent_mul_drazinInverse ha hcomm).unit⁻¹ *
        drazinSpectralIdempotent a :=
  (isDrazinInvertible_add_and_eq_of_one_add_aux ha hb hc hcomm).2.1

/-- **Zhuang–Chen backward spectral-idempotent formula** for `a + b` when `Commute a b`. -/
theorem drazinSpectralIdempotent_add_of_commute {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hc : IsDrazinInvertible (1 + drazinInverse a * b))
    (hcomm : Commute a b) :
    drazinSpectralIdempotent (a + b) =
      a * drazinInverse a * drazinSpectralIdempotent (1 + drazinInverse a * b) +
        drazinSpectralIdempotent a * drazinSpectralIdempotent b :=
  (isDrazinInvertible_add_and_eq_of_one_add_aux ha hb hc hcomm).2.2

end PureRingDrazinSums

namespace StarRing

section Defs

variable {R : Type*} [Monoid R] [Zero R] [Star R]

/-- An element `a : R` is *EP* (range-Hermitian) if `IsGroupInvertible a`,
`IsMoorePenroseInvertible a`, and `drazinInverse a = moorePenroseInverse a`. -/
@[expose] def IsEP (a : R) : Prop :=
  IsGroupInvertible a ∧ IsMoorePenroseInvertible a ∧ drazinInverse a = moorePenroseInverse a

/-- Definitional unfolding of `StarRing.IsEP`. -/
theorem isEP_def (a : R) : IsEP a = (IsGroupInvertible a ∧ IsMoorePenroseInvertible a ∧
    drazinInverse a = moorePenroseInverse a) := rfl

/-- Definitional equivalence for `StarRing.IsEP`. -/
@[grind =] theorem isEP_iff {a : R} : IsEP a ↔ IsGroupInvertible a ∧
    IsMoorePenroseInvertible a ∧ drazinInverse a = moorePenroseInverse a := Iff.rfl

/-- Every EP element is group invertible. -/
theorem IsEP.isGroupInvertible {a : R} (ha : IsEP a) : IsGroupInvertible a := ha.1

/-- An element `a : R` is *`⋆`-DMP* if `∃ n ≥ 1`, `a ^ n` is Moore–Penrose and group invertible
with `moorePenroseInverse (a ^ n) = drazinInverse (a ^ n)`. -/
@[expose] def IsStarDMP (a : R) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ IsMoorePenroseInvertible (a ^ n) ∧
    IsGroupInvertible (a ^ n) ∧ moorePenroseInverse (a ^ n) = drazinInverse (a ^ n)

/-- Definitional unfolding of `StarRing.IsStarDMP`. -/
theorem isStarDMP_def (a : R) : IsStarDMP a = ∃ n : ℕ, 1 ≤ n ∧ IsMoorePenroseInvertible (a ^ n) ∧
    IsGroupInvertible (a ^ n) ∧ moorePenroseInverse (a ^ n) = drazinInverse (a ^ n) := rfl

/-- Definitional equivalence for `StarRing.IsStarDMP`. -/
@[grind =] theorem isStarDMP_iff {a : R} : IsStarDMP a ↔ ∃ n : ℕ, 1 ≤ n ∧
    IsMoorePenroseInvertible (a ^ n) ∧ IsGroupInvertible (a ^ n) ∧
    moorePenroseInverse (a ^ n) = drazinInverse (a ^ n) := Iff.rfl

/-- Reformulation of `IsStarDMP a` as the existence of `n ≥ 1` such that `a ^ n` is EP. -/
theorem isStarDMP_iff_exists_isEP_pow {a : R} : IsStarDMP a ↔ ∃ n : ℕ, 1 ≤ n ∧ IsEP (a ^ n) := by
  simp only [isStarDMP_iff, isEP_iff]
  exact ⟨fun ⟨n, hn, hmp, hg, heq⟩ ↦ ⟨n, hn, hg, hmp, heq.symm⟩,
    fun ⟨n, hn, hg, hmp, heq⟩ ↦ ⟨n, hn, hmp, hg, heq.symm⟩⟩

/-- Every EP element is `⋆`-DMP (at exponent `n = 1`). -/
theorem IsEP.isStarDMP {a : R} (ha : IsEP a) : IsStarDMP a :=
  isStarDMP_iff_exists_isEP_pow.mpr ⟨1, le_rfl, by simpa only [pow_one] using ha⟩
end Defs

section MonoidZeroStar

variable {R : Type*} [Monoid R] [Zero R] [StarMul R]

/-- Group-inverse plus self-adjointness characterization of `IsEP`. -/
theorem isEP_iff_isGroupInvertible_and_isSelfAdjoint {a : R} :
    IsEP a ↔ IsGroupInvertible a ∧ IsSelfAdjoint (a * drazinInverse a) := by
  refine ⟨fun ⟨hg, hmp, heq⟩ ↦ ⟨hg, heq ▸ hmp.isMoorePenroseInverse_moorePenroseInverse.2.2.1⟩,
    fun ⟨⟨x, hx⟩, hsa⟩ ↦ ?_⟩
  have hd : IsDrazinInverseOf a (drazinInverse a) 1 := hx.eq_drazinInverse ▸ hx
  have hmp : IsMoorePenroseInverse a (drazinInverse a) := isMoorePenroseInverse_iff.mpr
    ⟨by simpa only [pow_one] using hd.pow_mul_self, hd.mul_self, hsa.star_eq,
      by rw [← hd.commute.eq, hsa.star_eq]⟩
  exact ⟨⟨_, hd⟩, hmp.isMoorePenroseInvertible, hmp.eq_moorePenroseInverse⟩

/-- Core-inverse characterization of `IsEP`: `IsEP a ↔ IsCoreInvertible a ∧
coreInverse a = drazinInverse a`. -/
theorem isEP_iff_isCoreInvertible_and_eq {a : R} :
    IsEP a ↔ IsCoreInvertible a ∧ coreInverse a = drazinInverse a := by
  rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
  refine ⟨fun ⟨⟨x, hx⟩, hsa⟩ ↦ ?_, fun ⟨hc, heq⟩ ↦ ⟨hc.isGroupInvertible, ?_⟩⟩
  · have hd : IsDrazinInverseOf a (drazinInverse a) 1 := hx.eq_drazinInverse ▸ hx
    have hcore : IsCoreInverseOf a (drazinInverse a) := isCoreInverseOf_iff_three_eqs.mpr
      ⟨hsa.star_eq, by simpa only [pow_one] using hd.mul_pow_succ_eq_pow le_rfl,
        by simpa only [pow_one] using
          (eq_pow_mul_pow_succ_of_commute_of_mul_self hd.1 hd.2.1 1).symm⟩
    exact ⟨hcore.isCoreInvertible, hcore.eq_coreInverse.symm⟩
  · rw [← heq]; exact isSelfAdjoint_iff.mpr hc.coreInverse_eqs.2.2.1

/-- Every star projection in a `StarMul` monoid with zero is EP. -/
theorem _root_.IsStarProjection.isEP {a : R} (ha : IsStarProjection a) : IsEP a :=
  isEP_iff_isGroupInvertible_and_isSelfAdjoint.mpr ⟨ha.isIdempotentElem.isGroupInvertible, by
    rw [ha.isIdempotentElem.drazinInverse_eq_self, ha.isIdempotentElem.eq]; exact ha.isSelfAdjoint⟩

/-- Every unit in a `StarMul` monoid with zero is EP. -/
theorem _root_.IsUnit.isEP {a : R} (ha : IsUnit a) : IsEP a := by
  rcases ha with ⟨u, rfl⟩
  refine isEP_iff_isGroupInvertible_and_isSelfAdjoint.mpr ⟨u.isUnit.isGroupInvertible, ?_⟩
  rw [drazinInverse_coe_unit, Units.mul_inv]; exact IsSelfAdjoint.one R

/-- Every star projection is `⋆`-DMP. -/
theorem _root_.IsStarProjection.isStarDMP {a : R} (ha : IsStarProjection a) : IsStarDMP a :=
  ha.isEP.isStarDMP

/-- Every unit is `⋆`-DMP. -/
theorem _root_.IsUnit.isStarDMP {a : R} (ha : IsUnit a) : IsStarDMP a := ha.isEP.isStarDMP

/-- The identity element `1` is `⋆`-DMP. -/
theorem IsStarDMP.one : IsStarDMP (1 : R) := isUnit_one.isStarDMP

/-- Characterization of `IsStarDMP` via Drazin invertibility and `IsSelfAdjoint (a * a^d)`. -/
theorem isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint {a : R} :
    IsStarDMP a ↔ IsDrazinInvertible a ∧ IsSelfAdjoint (a * drazinInverse a) := by
  rw [isStarDMP_iff_exists_isEP_pow]
  refine ⟨fun ⟨n, hn, hep⟩ ↦ ?_, fun ⟨ha, hsa⟩ ↦ ?_⟩
  · obtain ⟨hg, hsa_n⟩ := isEP_iff_isGroupInvertible_and_isSelfAdjoint.mp hep
    have ha : IsDrazinInvertible a := hg.isDrazinInvertible.of_pow hn
    have hd := ha.isDrazinInverseOf_drazinInverse
    have hpow_eq : a ^ n * drazinInverse (a ^ n) = a * drazinInverse a := by
      rw [← (hd.pow n).eq_drazinInverse]
      exact pow_mul_pow_eq_mul_of_commute_of_mul_self hd.1 hd.2.1 hn
    exact ⟨ha, hpow_eq ▸ hsa_n⟩
  · set n := posDrazinIndex a
    have hn : 1 ≤ n := ha.one_le_posDrazinIndex
    have hd := ha.isDrazinInverseOf_posDrazinIndex
    have hd_pow : IsDrazinInverseOf (a ^ n) (drazinInverse a ^ n) 1 :=
      ⟨hd.1.pow_pow n n, (hd.pow n).mul_self, by
        rw [pow_one, pow_mul_pow_eq_mul_of_commute_of_mul_self hd.1 hd.2.1 hn, hd.1.eq, mul_assoc,
          ← pow_succ', hd.mul_pow_succ_eq_pow le_rfl]⟩
    refine ⟨n, hn, isEP_iff_isGroupInvertible_and_isSelfAdjoint.mpr ⟨⟨_, hd_pow⟩, ?_⟩⟩
    rw [← hd_pow.eq_drazinInverse, pow_mul_pow_eq_mul_of_commute_of_mul_self hd.1 hd.2.1 hn]
    exact hsa

/-- Every `⋆`-DMP element is Drazin invertible. -/
theorem IsStarDMP.isDrazinInvertible {a : R} (ha : IsStarDMP a) : IsDrazinInvertible a :=
  (isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mp ha).1

/-- For any `⋆`-DMP element `a`, `a * drazinInverse a` is self-adjoint. -/
theorem IsStarDMP.isSelfAdjoint_mul_drazinInverse {a : R} (ha : IsStarDMP a) :
    IsSelfAdjoint (a * drazinInverse a) :=
  (isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mp ha).2

/-- For any `⋆`-DMP element `a`, `a * drazinInverse a` is a star projection. -/
theorem IsStarDMP.isStarProjection_mul_drazinInverse {a : R} (ha : IsStarDMP a) :
    IsStarProjection (a * drazinInverse a) :=
  ⟨isIdempotentElem_mul_of_mul_self ha.isDrazinInvertible.isDrazinInverseOf_drazinInverse.mul_self,
    ha.isSelfAdjoint_mul_drazinInverse⟩

/-- Pseudo-core characterization `IsPseudoCoreInvertible a ∧ pseudoCoreInverse a = a^d`. -/
theorem isStarDMP_iff_isPseudoCoreInvertible_and_eq {a : R} :
    IsStarDMP a ↔ IsPseudoCoreInvertible a ∧ pseudoCoreInverse a = drazinInverse a := by
  rw [isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint]
  refine ⟨fun ⟨ha, hsa⟩ ↦ ?_, fun ⟨hpc, heq⟩ ↦ ⟨hpc.isDrazinInvertible, ?_⟩⟩
  · have hd := ha.isDrazinInverseOf_posDrazinIndex
    have hpc : IsPseudoCoreInverseOf a (drazinInverse a) (posDrazinIndex a) :=
      ⟨ha.one_le_posDrazinIndex, hd.mul_pow_succ_eq_pow le_rfl, by simpa only [pow_one] using
        (eq_pow_mul_pow_succ_of_commute_of_mul_self hd.1 hd.2.1 1).symm, hsa.star_eq⟩
    exact ⟨⟨_, _, hpc⟩, hpc.eq_pseudoCoreInverse.symm⟩
  · rw [← heq]; exact isSelfAdjoint_iff.mpr hpc.isPseudoCoreInverseOf_pseudoCoreInverse.2.2.2

/-- Characterization of `IsEP` as `IsStarDMP` plus group invertibility. -/
theorem isEP_iff_isStarDMP_and_isGroupInvertible {a : R} :
    IsEP a ↔ IsStarDMP a ∧ IsGroupInvertible a := by
  rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint,
    isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint]
  exact ⟨fun ⟨hg, hsa⟩ ↦ ⟨⟨hg.isDrazinInvertible, hsa⟩, hg⟩, fun ⟨⟨_, hsa⟩, hg⟩ ↦ ⟨hg, hsa⟩⟩

/-- Commuting product closure: if `a, b` are `⋆`-DMP and `Commute a b`, `a * b` is `⋆`-DMP. -/
theorem IsStarDMP.mul_of_commute {a b : R} (ha : IsStarDMP a) (hb : IsStarDMP b)
    (hab : Commute a b) : IsStarDMP (a * b) := by
  obtain ⟨hda, hsa_a⟩ := isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mp ha
  obtain ⟨hdb, hsa_b⟩ := isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mp hb
  refine isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mpr ⟨hda.mul_of_commute hdb hab, ?_⟩
  have hc_da_b := hda.commute_drazinInverse_of_commute hab
  have hc_db_a := hdb.commute_drazinInverse_of_commute hab.symm
  have hc_da_db := (hdb.commute_drazinInverse_of_commute hc_da_b.symm).symm
  have hprod : (a * b) * drazinInverse (a * b) = (a * drazinInverse a) * (b * drazinInverse b) := by
    rw [hda.drazinInverse_mul_of_commute hdb hab, mul_assoc a b, ← mul_assoc b (drazinInverse a),
      hc_da_b.symm.eq]; simp only [mul_assoc]
  rw [hprod]; exact (IsSelfAdjoint.commute_iff hsa_a hsa_b).mp
    ((hab.mul_left hc_da_b).mul_right (hc_db_a.symm.mul_left hc_da_db))
end MonoidZeroStar

section MonoidWithZeroStar

variable {R : Type*} [MonoidWithZero R] [StarMul R]

/-- Every nilpotent element in a `StarMul` monoid with zero is `⋆`-DMP. -/
theorem _root_.IsNilpotent.isStarDMP {a : R} (ha : IsNilpotent a) : IsStarDMP a :=
  isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mpr ⟨ha.isDrazinInvertible, by
    rw [drazinInverse_of_isNilpotent ha, mul_zero]
    exact isSelfAdjoint_iff.mpr star_zero_of_monoidWithZero⟩

/-- The zero element `0` is `⋆`-DMP. -/
theorem IsStarDMP.zero : IsStarDMP (0 : R) := IsNilpotent.zero.isStarDMP

private lemma isSelfAdjoint_star_mul_drazinInverse_star {a : R}
    (hsa : IsSelfAdjoint (a * drazinInverse a)) :
    IsSelfAdjoint (star a * drazinInverse (star a)) := by
  have heq : star a * drazinInverse (star a) = a * drazinInverse a := by
    rw [drazinInverse_star, ← star_mul, (commute_drazinInverse a).symm.eq, hsa.star_eq]
  rwa [heq]

/-- Involution invariance of `IsEP`: `star a` is EP if and only if `a` is EP. -/
@[simp, grind =] theorem isEP_star_iff {a : R} : IsEP (star a) ↔ IsEP a := by
  rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint, isEP_iff_isGroupInvertible_and_isSelfAdjoint,
    isGroupInvertible_star_iff]
  exact ⟨fun ⟨hg, hsa⟩ ↦ ⟨hg, by
    simpa only [star_star] using isSelfAdjoint_star_mul_drazinInverse_star hsa⟩,
    fun ⟨hg, hsa⟩ ↦ ⟨hg, isSelfAdjoint_star_mul_drazinInverse_star hsa⟩⟩

/-- Involution invariance of `IsStarDMP`: `star a` is `⋆`-DMP if and only if `a` is `⋆`-DMP. -/
@[simp, grind =] theorem isStarDMP_star_iff {a : R} : IsStarDMP (star a) ↔ IsStarDMP a := by
  rw [isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint, isDrazinInvertible_star_iff]
  exact ⟨fun ⟨hd, hsa⟩ ↦ ⟨hd, by
    simpa only [star_star] using isSelfAdjoint_star_mul_drazinInverse_star hsa⟩,
    fun ⟨hd, hsa⟩ ↦ ⟨hd, isSelfAdjoint_star_mul_drazinInverse_star hsa⟩⟩

/-- Involution symmetry characterization of `IsStarDMP` via `pseudoCoreInverse`. -/
theorem isStarDMP_iff_isPseudoCoreInvertible_and_star_eq {a : R} :
    IsStarDMP a ↔ IsPseudoCoreInvertible a ∧ IsPseudoCoreInvertible (star a) ∧
      star (pseudoCoreInverse a) = pseudoCoreInverse (star a) := by
  refine ⟨fun ha ↦ ?_, fun ⟨hpc_a, hpc_sa, heq⟩ ↦ ?_⟩
  · obtain ⟨hpc_a, heq_a⟩ := isStarDMP_iff_isPseudoCoreInvertible_and_eq.mp ha
    obtain ⟨hpc_sa, heq_sa⟩ :=
      isStarDMP_iff_isPseudoCoreInvertible_and_eq.mp (isStarDMP_star_iff.mpr ha)
    exact ⟨hpc_a, hpc_sa, by rw [heq_a, heq_sa, drazinInverse_star]⟩
  · set x := pseudoCoreInverse a; set m := max (pseudoCoreIndex a) (pseudoCoreIndex (star a))
    have hx : IsPseudoCoreInverseOf a x m :=
      hpc_a.isPseudoCoreInverseOf_pseudoCoreInverse.mono (le_max_left _ _)
    have hsx : IsPseudoCoreInverseOf (star a) (star x) m :=
      heq ▸ hpc_sa.isPseudoCoreInverseOf_pseudoCoreInverse.mono (le_max_right _ _)
    have hdx : IsDualPseudoCoreInverseOf a x m := by
      simpa only [star_star] using isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star.mp hsx
    have hcomm : Commute a x := by
      change a * x = x * a; calc a * x = a * (x ^ 2 * a) := by rw [hdx.2.2.1]
        _ = x * a := by rw [← mul_assoc, hx.2.2.1]
    have hd : IsDrazinInverseOf a x m := isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨hcomm, mul_self_eq_of_pow_mul_and_mul_sq hx.2.1 hx.2.2.1, hdx.2.1⟩
    exact isStarDMP_iff_isPseudoCoreInvertible_and_eq.mpr ⟨hpc_a, hd.eq_drazinInverse⟩

/-- Power invariance of `IsStarDMP`: for every `k ≥ 1`, `a ^ k` is `⋆`-DMP iff `a` is `⋆`-DMP. -/
theorem isStarDMP_pow_iff {a : R} {k : ℕ} (hk : 1 ≤ k) : IsStarDMP (a ^ k) ↔ IsStarDMP a := by
  rw [isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    isDrazinInvertible_pow_iff hk, pow_mul_drazinInverse_pow hk]

end MonoidWithZeroStar

section SemiringStarEquiv

variable {R S : Type*} [Semiring R] [Semiring S] [StarMul R] [StarMul S]

private lemma starRingEquiv_isSelfAdjoint_mul_drazinInverse_iff (e : R ≃⋆+* S) (a : R) :
    IsSelfAdjoint (e a * drazinInverse (e a)) ↔ IsSelfAdjoint (a * drazinInverse a) := by
  have he_draz : e (drazinInverse a) = drazinInverse (e a) := e.toRingEquiv.map_drazinInverse a
  rw [isSelfAdjoint_iff, isSelfAdjoint_iff, ← he_draz, ← map_mul, ← map_star]
  exact e.injective.eq_iff

/-- Every `⋆`-ring isomorphism preserves and reflects `IsEP`. -/
@[simp, grind =] theorem _root_.StarRingEquiv.isEP_iff (e : R ≃⋆+* S) {a : R} :
    IsEP (e a) ↔ IsEP a := by
  rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint, isEP_iff_isGroupInvertible_and_isSelfAdjoint,
    starRingEquiv_isSelfAdjoint_mul_drazinInverse_iff e a]
  exact and_congr_left'
    ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa only [StarRingEquiv.symm_apply_apply] using hy.map e.symm⟩,
     fun ⟨x, hx⟩ ↦ ⟨e x, hx.map e⟩⟩

/-- Every `⋆`-ring isomorphism preserves and reflects `IsStarDMP`. -/
@[simp, grind =] theorem _root_.StarRingEquiv.isStarDMP_iff (e : R ≃⋆+* S) {a : R} :
    IsStarDMP (e a) ↔ IsStarDMP a := by
  have hd_iff : IsDrazinInvertible (e a) ↔ IsDrazinInvertible a :=
    e.toRingEquiv.isDrazinInvertible_iff
  rw [isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint, hd_iff,
    starRingEquiv_isSelfAdjoint_mul_drazinInverse_iff e a]

/-- Inner `⋆`-ring automorphism `x ↦ u * x * star u` when `u * star u = 1` and `star u * u = 1`. -/
@[expose]
def unitaryConjStarRingEquiv {u : R} (hu₁ : u * star u = 1) (hu₂ : star u * u = 1) : R ≃⋆+* R where
  toFun x := u * x * star u
  invFun y := star u * y * u
  left_inv x := by simp only [mul_assoc]; rw [← mul_assoc (star u) u, hu₂, one_mul, mul_one]
  right_inv y := by simp only [mul_assoc]; rw [← mul_assoc u (star u), hu₁, one_mul, mul_one]
  map_mul' x y := by
    calc u * (x * y) * star u = u * x * (star u * u) * y * star u := by
          rw [hu₂, mul_one]; simp only [mul_assoc]
      _ = (u * x * star u) * (u * y * star u) := by simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_star' x := by rw [star_mul, star_mul, star_star, mul_assoc]

@[simp, grind =] theorem unitaryConjStarRingEquiv_apply {u : R} (hu₁ : u * star u = 1)
    (hu₂ : star u * u = 1) (x : R) : unitaryConjStarRingEquiv hu₁ hu₂ x = u * x * star u := rfl

@[simp, grind =] theorem unitaryConjStarRingEquiv_symm_apply {u : R} (hu₁ : u * star u = 1)
    (hu₂ : star u * u = 1) (y : R) :
    (unitaryConjStarRingEquiv hu₁ hu₂).symm y = star u * y * u := rfl

/-- Unitary-conjugation invariance of `IsEP` when `u * star u = 1` and `star u * u = 1`. -/
theorem isEP_unitary_conj_iff {u a : R} (hu₁ : u * star u = 1) (hu₂ : star u * u = 1) :
    IsEP (u * a * star u) ↔ IsEP a := (unitaryConjStarRingEquiv hu₁ hu₂).isEP_iff

/-- Unitary-conjugation invariance of `IsStarDMP` when `u * star u = 1` and `star u * u = 1`. -/
theorem isStarDMP_unitary_conj_iff {u a : R} (hu₁ : u * star u = 1) (hu₂ : star u * u = 1) :
    IsStarDMP (u * a * star u) ↔ IsStarDMP a := (unitaryConjStarRingEquiv hu₁ hu₂).isStarDMP_iff
end SemiringStarEquiv

section UnitalStarRing

variable {R : Type*} [Ring R] [StarRing R]

/-- Equivalence `IsStarProjection (drazinSpectralIdempotent a) ↔ IsSelfAdjoint (a * a^d)`. -/
theorem isStarProjection_drazinSpectralIdempotent_iff_isSelfAdjoint {a : R} :
    IsStarProjection (drazinSpectralIdempotent a) ↔ IsSelfAdjoint (a * drazinInverse a) := by
  rw [isStarProjection_iff, and_iff_right (isIdempotentElem_drazinSpectralIdempotent a),
    drazinSpectralIdempotent_def]
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using (IsSelfAdjoint.one R).sub h,
    fun h ↦ (IsSelfAdjoint.one R).sub h⟩

/-- Spectral-projection characterization of `IsEP`. -/
theorem isEP_iff_isGroupInvertible_and_isStarProjection_drazinSpectralIdempotent {a : R} :
    IsEP a ↔ IsGroupInvertible a ∧ IsStarProjection (drazinSpectralIdempotent a) := by
  rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint,
    isStarProjection_drazinSpectralIdempotent_iff_isSelfAdjoint]

/-- For any EP element `a`, `drazinSpectralIdempotent a * a = 0` and
`a * drazinSpectralIdempotent a = 0`. -/
theorem IsEP.drazinSpectralIdempotent_mul_self {a : R} (ha : IsEP a) :
    drazinSpectralIdempotent a * a = 0 ∧ a * drazinSpectralIdempotent a = 0 :=
  drazinSpectralIdempotent_mul_self_of_isGroupInvertible ha.isGroupInvertible

/-- Spectral-projection characterization of `IsStarDMP`. -/
theorem isStarDMP_iff_isDrazinInvertible_and_isStarProjection_drazinSpectralIdempotent {a : R} :
    IsStarDMP a ↔ IsDrazinInvertible a ∧ IsStarProjection (drazinSpectralIdempotent a) := by
  rw [isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    isStarProjection_drazinSpectralIdempotent_iff_isSelfAdjoint]

/-- For any `⋆`-DMP element `a`, `drazinSpectralIdempotent a` is a star projection. -/
theorem IsStarDMP.isStarProjection_drazinSpectralIdempotent {a : R} (ha : IsStarDMP a) :
    IsStarProjection (drazinSpectralIdempotent a) :=
  (isStarDMP_iff_isDrazinInvertible_and_isStarProjection_drazinSpectralIdempotent.mp ha).2

/-- For any `⋆`-DMP `a`, `star (drazinSpectralIdempotent a) = drazinSpectralIdempotent a`. -/
theorem IsStarDMP.star_drazinSpectralIdempotent {a : R} (ha : IsStarDMP a) :
    star (drazinSpectralIdempotent a) = drazinSpectralIdempotent a :=
  ha.isStarProjection_drazinSpectralIdempotent.isSelfAdjoint.star_eq

/-- Commuting star-projection unit-nilpotent splitting characterization of `IsStarDMP`. -/
theorem isStarDMP_iff_exists_isStarProjection_isUnit_add {a : R} :
    IsStarDMP a ↔
      ∃ e : R, IsStarProjection e ∧ Commute a e ∧ IsUnit (a + e) ∧ IsNilpotent (a * e) := by
  rw [isStarDMP_iff_isDrazinInvertible_and_isStarProjection_drazinSpectralIdempotent]
  refine ⟨fun ⟨ha, hp⟩ ↦ ⟨drazinSpectralIdempotent a, hp, commute_drazinSpectralIdempotent a,
    ha.isUnit_add_drazinSpectralIdempotent, ha.isNilpotent_mul_drazinSpectralIdempotent⟩,
    fun ⟨e, he, hcomm, hunit, hnil⟩ ↦ ?_⟩
  exact ⟨isDrazinInvertible_of_isUnit_add he.isIdempotentElem hcomm hnil hunit,
    eq_drazinSpectralIdempotent_of_isUnit_add he.isIdempotentElem hcomm hnil hunit ▸ he⟩

/-- **Five-way `List.TFAE` equivalence for `⋆`-DMP elements** in a unital `StarRing`. -/
theorem isStarDMP_tfae (a : R) : List.TFAE
    [IsStarDMP a,
     IsDrazinInvertible a ∧ IsStarProjection (drazinSpectralIdempotent a),
     IsPseudoCoreInvertible a ∧ pseudoCoreInverse a = drazinInverse a,
     IsPseudoCoreInvertible a ∧ IsPseudoCoreInvertible (star a) ∧
       star (pseudoCoreInverse a) = pseudoCoreInverse (star a),
     ∃ e : R, IsStarProjection e ∧ Commute a e ∧ IsUnit (a + e) ∧ IsNilpotent (a * e)] := by
  tfae_have 1 ↔ 2 :=
    isStarDMP_iff_isDrazinInvertible_and_isStarProjection_drazinSpectralIdempotent
  tfae_have 1 ↔ 3 := isStarDMP_iff_isPseudoCoreInvertible_and_eq
  tfae_have 1 ↔ 4 := isStarDMP_iff_isPseudoCoreInvertible_and_star_eq
  tfae_have 1 ↔ 5 := isStarDMP_iff_exists_isStarProjection_isUnit_add
  tfae_finish

/-- Orthogonal sum closure for `IsStarDMP` when `a * b = 0` and `b * a = 0`. -/
theorem IsStarDMP.add_of_mul_eq_zero {a b : R} (ha : IsStarDMP a) (hb : IsStarDMP b)
    (hab : a * b = 0) (hba : b * a = 0) : IsStarDMP (a + b) := by
  refine isStarDMP_iff_isDrazinInvertible_and_isStarProjection_drazinSpectralIdempotent.mpr
    ⟨ha.isDrazinInvertible.add_of_mul_eq_zero hb.isDrazinInvertible hab hba, ?_⟩
  rw [drazinSpectralIdempotent_add_of_mul_eq_zero ha.isDrazinInvertible hb.isDrazinInvertible
    hab hba]
  exact ha.isStarProjection_drazinSpectralIdempotent.mul
    hb.isStarProjection_drazinSpectralIdempotent (commute_drazinSpectralIdempotent_of_commute
      (commute_drazinSpectralIdempotent_of_commute (hab.trans hba.symm)).symm).symm

/-- **Zhuang–Chen commuting perturbation equivalence for `IsStarDMP`**: if `a` and `b` are
`⋆`-DMP and `Commute a b`, then `IsStarDMP (a + b) ↔ IsStarDMP (1 + drazinInverse a * b)`. -/
theorem isStarDMP_add_iff_one_add_drazinInverse_mul_of_commute {a b : R}
    (ha : IsStarDMP a) (hb : IsStarDMP b) (hcomm : Commute a b) :
    IsStarDMP (a + b) ↔ IsStarDMP (1 + drazinInverse a * b) := by
  have hda := ha.isDrazinInvertible; have hdb := hb.isDrazinInvertible
  have hp_ada := ha.isStarProjection_mul_drazinInverse
  have hc_da_a := (commute_drazinInverse a).symm
  have hc_da_b := hda.commute_drazinInverse_of_commute hcomm
  rw [isStarDMP_iff_isDrazinInvertible_and_isStarProjection_drazinSpectralIdempotent,
    isStarDMP_iff_isDrazinInvertible_and_isStarProjection_drazinSpectralIdempotent]
  refine ⟨fun ⟨hab, hp_ab⟩ ↦ ?_, fun ⟨hc, hp_c⟩ ↦ ?_⟩
  · refine ⟨(isDrazinInvertible_add_iff_one_add_drazinInverse_mul hda hdb hcomm).mp hab, ?_⟩
    rw [drazinSpectralIdempotent_one_add_drazinInverse_mul_of_commute hda hab hcomm]
    have hc_ab_ada :=
      ((Commute.refl a).mul_right hc_da_a.symm).add_left (hcomm.symm.mul_right hc_da_b.symm)
    exact hp_ada.mul hp_ab (commute_drazinSpectralIdempotent_of_commute hc_ab_ada).symm
  · refine ⟨(isDrazinInvertible_add_iff_one_add_drazinInverse_mul hda hdb hcomm).mpr hc, ?_⟩
    rw [drazinSpectralIdempotent_add_of_commute hda hdb hc hcomm]
    have hc_c_ada : Commute (1 + drazinInverse a * b) (a * drazinInverse a) :=
      (Commute.one_left _).add_left
        ((hc_da_a.mul_right (Commute.refl _)).mul_left (hcomm.symm.mul_right hc_da_b.symm))
    have hc_c_pa : Commute (1 + drazinInverse a * b) (drazinSpectralIdempotent a) :=
      (Commute.one_left _).add_left
        ((commute_drazinSpectralIdempotent_drazinInverse a).symm.mul_left
          (commute_drazinSpectralIdempotent_of_commute hcomm).symm)
    have hc_pc_pa := commute_drazinSpectralIdempotent_of_commute hc_c_pa
    refine (hp_ada.mul hp_c (commute_drazinSpectralIdempotent_of_commute hc_c_ada).symm).add
      (ha.isStarProjection_drazinSpectralIdempotent.mul hb.isStarProjection_drazinSpectralIdempotent
        (commute_drazinSpectralIdempotent_of_commute
          (commute_drazinSpectralIdempotent_of_commute hcomm).symm).symm) ?_
    calc (a * drazinInverse a * drazinSpectralIdempotent (1 + drazinInverse a * b)) *
          (drazinSpectralIdempotent a * drazinSpectralIdempotent b)
        = (a * drazinInverse a * drazinSpectralIdempotent a) *
          (drazinSpectralIdempotent (1 + drazinInverse a * b) * drazinSpectralIdempotent b) := by
          rw [mul_assoc (a * drazinInverse a),
            ← mul_assoc (drazinSpectralIdempotent (1 + drazinInverse a * b))
              (drazinSpectralIdempotent a), hc_pc_pa.eq]; simp only [mul_assoc]
      _ = 0 := by rw [(mul_drazinInverse_mul_spectral a).1, zero_mul]
end UnitalStarRing

section MatrixWitnesses

/-- Witness `Matrix.of ![![(1 : ℤ), 1], ![0, 0]]`: group/Drazin invertible yet `¬ IsStarDMP` and
`¬ IsEP`. -/
theorem isGroupInvertible_and_not_isStarDMP_int_matrix :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(1 : ℤ), 1], ![0, 0]]
    IsGroupInvertible A ∧ IsDrazinInvertible A ∧ ¬ IsStarDMP A ∧ ¬ IsEP A := by
  intro A
  have hidem : IsIdempotentElem A := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hnot_sa : ¬ IsSelfAdjoint (A * drazinInverse A) := by
    rw [hidem.drazinInverse_eq_self, hidem.eq, isSelfAdjoint_iff]
    exact fun h ↦ absurd (congrFun (congrFun h 1) 0) (by decide)
  have hnot_dmp : ¬ IsStarDMP A := fun hdmp ↦ hnot_sa hdmp.isSelfAdjoint_mul_drazinInverse
  exact ⟨hidem.isGroupInvertible, hidem.isDrazinInvertible, hnot_dmp,
    fun hep ↦ hnot_dmp hep.isStarDMP⟩

/-- Witness `Matrix.of ![![(0 : ℤ), 1], ![0, 0]]`: `IsStarDMP` yet `¬ IsEP`. -/
theorem isStarDMP_and_not_isEP_int_matrix :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(0 : ℤ), 1], ![0, 0]]
    IsStarDMP A ∧ ¬ IsEP A := by
  intro A
  have hnil : IsNilpotent A := ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have hnot_ep : ¬ IsEP A := fun hep ↦ by
    have hinner : A * drazinInverse A * A = A :=
      isInnerInverse_iff.mp hep.isGroupInvertible.isInnerInverse_drazinInverse
    rw [drazinInverse_of_isNilpotent hnil, mul_zero, zero_mul] at hinner
    exact absurd (congrFun (congrFun hinner 0) 1) (by decide)
  exact ⟨hnil.isStarDMP, hnot_ep⟩

/-- Positive witness `Matrix.of ![![(1 : ℤ), 0], ![0, 0]]`: coordinate star projection, hence EP. -/
theorem isEP_int_matrix :
    IsEP (Matrix.of ![![(1 : ℤ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ) :=
  IsStarProjection.isEP ⟨by rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;> decide,
    by rw [isSelfAdjoint_iff]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
end MatrixWitnesses

end StarRing
