module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import PaperLib.NumberTheory.UnitEquation.ExceptionalUnit
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.Algebra.Polynomial.JoukowskyLift
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Algebraic Units, Salem Norms, and Salem Trace Polynomials

This module develops algebraic units in number fields, norm and resultant criteria for powers of
Salem numbers, and the bidirectional Joukowsky trace correspondence between Salem numbers and
real-split Salem trace polynomials.

## Main declarations

* `PaperLib.NumberTheory.IsAlgebraicUnit`: predicate
  `∃ hx : IsIntegral ℤ x, IsUnit (⟨x, hx⟩ : integralClosure ℤ K)` with
  `PaperLib.NumberTheory.isAlgebraicUnit_iff`, closure lemmas,
  `PaperLib.NumberTheory.IsAlgebraicUnit.pow_sub_one_of_dvd`, minimal polynomial / norm
  characterizations (`PaperLib.NumberTheory.isAlgebraicUnit_iff_isUnit_coeff_zero_minpoly`,
  `IsIntegral.norm_rat_adjoin_eq`, `PaperLib.NumberTheory.isAlgebraicUnit_iff_norm_rat_adjoin`,
  `IsIntegral.norm_rat_adjoin_sub_one_eq_eval_one`,
  `IsIntegral.norm_rat_adjoin_add_one_eq_eval_neg_one`),
  `Ring.isExceptionalUnit_integralClosure_iff`, and
  `PaperLib.NumberTheory.isAlgebraicUnit_salemBeta1` /
  `PaperLib.NumberTheory.not_isAlgebraicUnit_two_real`.
* `Real.IsSalem.isSelfReciprocal_minpoly_int`, `Real.IsSalem.even_natDegree_minpoly_int`,
  `Real.IsSalem.isAlgebraicUnit`, `Real.IsSalem.pow`, `Real.IsSalem.norm_pow_sub_one_neg`,
  `Real.IsSalem.norm_pow_add_one_pos`, `Real.IsSalem.isAlgebraicUnit_pow_sub_one_iff_norm`,
  `Real.IsSalem.isAlgebraicUnit_pow_add_one_iff_norm`, `Real.IsSalem.norm_pow_sub_one_eq_resultant`:
  self-reciprocity, even degree, unit closure under powers, and norm/resultant unit criteria.
* `Real.salemTracePoly`, `Real.IsSalemTrace`, `Real.IsSalem.isSalemTrace_add_inv`,
  `Real.IsSalemTrace.isSalem_quadRoot`, `Real.existsUnique_isSalem_of_tracePoly`,
  `Polynomial.splits_real_and_separable_of_card_roots`: trace polynomials and bidirectional
  Salem–trace correspondence.

## References

* Toufik Zaimi, *On Salem numbers which are exceptional units*, arXiv:2309.07723 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Polynomial IntermediateField

section AlgebraicUnits

section CharZeroNorms

variable {K : Type*} [Field K] [CharZero K]

private lemma isIntegral_int_coe_iff {L : IntermediateField ℚ K} {y : L} :
    IsIntegral ℤ y ↔ IsIntegral ℤ (y : K) := by
  have hcomp : L.val.toRingHom.comp (algebraMap ℤ L) = algebraMap ℤ K :=
    RingHom.ext_int _ _
  refine ⟨fun h ↦ h.map (L.val.restrictScalars ℤ), fun ⟨p, hm, hp⟩ ↦ ⟨p, hm, L.val.injective ?_⟩⟩
  have h1 : L.val.toRingHom (eval₂ (algebraMap ℤ L) y p) = eval₂ (algebraMap ℤ K) (y : K) p := by
    rw [Polynomial.hom_eval₂, hcomp]; rfl
  rw [map_zero, h1]; exact hp

private lemma isScalarTower_int_rat_intermediate (L : IntermediateField ℚ K) :
    IsScalarTower ℤ ℚ L :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)

/-- For an algebraic integer `x : K` (`CharZero K`), the norm down to `ℚ` of `x` in `ℚ⟮x⟯` equals
`(-1) ^ (minpoly ℤ x).natDegree * ((minpoly ℤ x).coeff 0 : ℚ)`. -/
theorem IsIntegral.norm_rat_adjoin_eq {x : K} (hx : IsIntegral ℤ x) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ x) =
      (-1) ^ (minpoly ℤ x).natDegree * ((minpoly ℤ x).coeff 0 : ℚ) := by
  have hxQ : IsIntegral ℚ x := hx.tower_top
  let pb := adjoin.powerBasis hxQ
  have hpb : Algebra.norm ℚ pb.gen = (-1) ^ pb.dim * (minpoly ℚ pb.gen).coeff 0 :=
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have hgen : pb.gen = AdjoinSimple.gen ℚ x := adjoin.powerBasis_gen hxQ
  have hdim : pb.dim = (minpoly ℤ x).natDegree := by
    rw [adjoin.powerBasis_dim, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,
      (minpoly.monic hx).natDegree_map]
  have hc0 : (minpoly ℚ pb.gen).coeff 0 = ((minpoly ℤ x).coeff 0 : ℚ) := by
    rw [hgen, minpoly_gen, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, coeff_map,
      eq_intCast]
  rw [hgen] at hc0
  rwa [hgen, hdim, hc0] at hpb

private lemma adjoin_simple_sub_one_eq (x : K) : ℚ⟮x - 1⟯ = ℚ⟮x⟯ := by
  simpa [sub_eq_add_neg] using adjoin_simple_add_algebraMap (F := ℚ) x (-1)

private lemma adjoin_simple_add_one_eq (x : K) : ℚ⟮x + 1⟯ = ℚ⟮x⟯ := by
  simpa using adjoin_simple_add_algebraMap (F := ℚ) x 1

/-- For an algebraic integer `x : K` (`CharZero K`) with `Even (minpoly ℤ x).natDegree`,
`Algebra.norm ℚ (AdjoinSimple.gen ℚ x - 1) = ((minpoly ℤ x).eval 1 : ℚ)`. -/
theorem IsIntegral.norm_rat_adjoin_sub_one_eq_eval_one {x : K} (hx : IsIntegral ℤ x)
    (heven : Even (minpoly ℤ x).natDegree) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ x - 1) = (((minpoly ℤ x).eval 1 : ℤ) : ℚ) := by
  let e : ℚ⟮x - 1⟯ ≃ₐ[ℚ] ℚ⟮x⟯ := IntermediateField.equivOfEq (adjoin_simple_sub_one_eq x)
  have he : e (AdjoinSimple.gen ℚ (x - 1)) = AdjoinSimple.gen ℚ x - 1 := Subtype.ext (by simp [e])
  rw [← he, Algebra.norm_eq_of_algEquiv e, (hx.sub isIntegral_one).norm_rat_adjoin_eq]
  have hmin : minpoly ℤ (x - 1) = (minpoly ℤ x).comp (X + 1) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    have hq := minpoly.sub_algebraMap (A := ℚ) x 1
    rw [map_one, C_1] at hq
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hx.sub isIntegral_one), hq,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, Polynomial.map_comp, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one]
  have hdeg : (minpoly ℤ (x - 1)).natDegree = (minpoly ℤ x).natDegree := by
    rw [hmin, natDegree_comp, show (X + 1 : ℤ[X]).natDegree = 1 from by
      rw [← C_1, natDegree_X_add_C], mul_one]
  have hc0 : (minpoly ℤ (x - 1)).coeff 0 = (minpoly ℤ x).eval 1 := by
    rw [hmin, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add]
  rw [hdeg, hc0, heven.neg_one_pow, one_mul]

/-- For an algebraic integer `x : K` (`CharZero K`) with `Even (minpoly ℤ x).natDegree`,
`Algebra.norm ℚ (AdjoinSimple.gen ℚ x + 1) = ((minpoly ℤ x).eval (-1) : ℚ)`. -/
theorem IsIntegral.norm_rat_adjoin_add_one_eq_eval_neg_one {x : K} (hx : IsIntegral ℤ x)
    (heven : Even (minpoly ℤ x).natDegree) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ x + 1) = (((minpoly ℤ x).eval (-1) : ℤ) : ℚ) := by
  let e : ℚ⟮x + 1⟯ ≃ₐ[ℚ] ℚ⟮x⟯ := IntermediateField.equivOfEq (adjoin_simple_add_one_eq x)
  have he : e (AdjoinSimple.gen ℚ (x + 1)) = AdjoinSimple.gen ℚ x + 1 := Subtype.ext (by simp [e])
  rw [← he, Algebra.norm_eq_of_algEquiv e, (hx.add isIntegral_one).norm_rat_adjoin_eq]
  have hmin : minpoly ℤ (x + 1) = (minpoly ℤ x).comp (X - 1) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    have hq := minpoly.add_algebraMap (A := ℚ) x 1
    rw [map_one, C_1] at hq
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hx.add isIntegral_one), hq,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, Polynomial.map_comp, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one]
  have hdeg : (minpoly ℤ (x + 1)).natDegree = (minpoly ℤ x).natDegree := by
    rw [hmin, natDegree_comp, show (X - 1 : ℤ[X]).natDegree = 1 from by
      rw [← C_1, natDegree_X_sub_C], mul_one]
  have hc0 : (minpoly ℤ (x + 1)).coeff 0 = (minpoly ℤ x).eval (-1) := by
    rw [hmin, coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_X, eval_one, zero_sub]
  rw [hdeg, hc0, heven.neg_one_pow, one_mul]

end CharZeroNorms

namespace PaperLib.NumberTheory

section GeneralField

variable {K : Type*} [Field K]

/-- An element `x : K` of a field is an *algebraic unit* if it is integral over `ℤ` and is a unit
in the ring of integers `integralClosure ℤ K`. -/
@[expose] def IsAlgebraicUnit (x : K) : Prop :=
  ∃ hx : IsIntegral ℤ x, IsUnit (⟨x, hx⟩ : integralClosure ℤ K)

/-- Definitional characterization of `PaperLib.NumberTheory.IsAlgebraicUnit`. -/
theorem isAlgebraicUnit_def (x : K) :
    IsAlgebraicUnit x ↔ ∃ hx : IsIntegral ℤ x, IsUnit (⟨x, hx⟩ : integralClosure ℤ K) := Iff.rfl

/-- An element `x : K` is an algebraic unit if and only if `x ≠ 0` and both `x` and `x⁻¹` are
integral over `ℤ`. -/
@[simp, grind =]
theorem isAlgebraicUnit_iff {x : K} :
    IsAlgebraicUnit x ↔ x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  constructor
  · rintro ⟨hx, ⟨u, hu⟩⟩
    have hmul : (u : integralClosure ℤ K) *
        ((u⁻¹ : (integralClosure ℤ K)ˣ) : integralClosure ℤ K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmulK : x * (((u⁻¹ : (integralClosure ℤ K)ˣ) : integralClosure ℤ K) : K) = 1 := by
      simpa [hu] using congrArg (fun z : integralClosure ℤ K ↦ (z : K)) hmul
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmulK; exact zero_ne_one hmulK
    have hinv_eq : (((u⁻¹ : (integralClosure ℤ K)ˣ) : integralClosure ℤ K) : K) = x⁻¹ :=
      (inv_eq_of_mul_eq_one_right hmulK).symm
    exact ⟨hx0, hx, hinv_eq ▸ ((u⁻¹ : (integralClosure ℤ K)ˣ) : integralClosure ℤ K).property⟩
  · rintro ⟨hx0, hx, hinv⟩
    exact ⟨hx, ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0),
      Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩⟩

/-- Every algebraic unit is nonzero. -/
theorem IsAlgebraicUnit.ne_zero {x : K} (h : IsAlgebraicUnit x) : x ≠ 0 :=
  (isAlgebraicUnit_iff.mp h).1

/-- Every algebraic unit is integral over `ℤ`. -/
theorem IsAlgebraicUnit.isIntegral {x : K} (h : IsAlgebraicUnit x) : IsIntegral ℤ x :=
  (isAlgebraicUnit_iff.mp h).2.1

/-- The inverse of an algebraic unit is integral over `ℤ`. -/
theorem IsAlgebraicUnit.isIntegral_inv {x : K} (h : IsAlgebraicUnit x) : IsIntegral ℤ x⁻¹ :=
  (isAlgebraicUnit_iff.mp h).2.2

/-- The inverse of an algebraic unit is an algebraic unit. -/
theorem IsAlgebraicUnit.inv {x : K} (h : IsAlgebraicUnit x) : IsAlgebraicUnit x⁻¹ :=
  isAlgebraicUnit_iff.mpr ⟨inv_ne_zero h.ne_zero, h.isIntegral_inv, by simpa using h.isIntegral⟩

/-- The product of two algebraic units is an algebraic unit. -/
theorem IsAlgebraicUnit.mul {x y : K} (hx : IsAlgebraicUnit x) (hy : IsAlgebraicUnit y) :
    IsAlgebraicUnit (x * y) :=
  isAlgebraicUnit_iff.mpr ⟨mul_ne_zero hx.ne_zero hy.ne_zero, hx.isIntegral.mul hy.isIntegral,
    mul_inv_rev x y ▸ hy.isIntegral_inv.mul hx.isIntegral_inv⟩

/-- Every natural power of an algebraic unit is an algebraic unit. -/
theorem IsAlgebraicUnit.pow {x : K} (hx : IsAlgebraicUnit x) (n : ℕ) :
    IsAlgebraicUnit (x ^ n) :=
  isAlgebraicUnit_iff.mpr ⟨pow_ne_zero n hx.ne_zero, hx.isIntegral.pow n,
    (inv_pow x n).symm ▸ hx.isIntegral_inv.pow n⟩

/-- Every integer power of an algebraic unit is an algebraic unit. -/
theorem IsAlgebraicUnit.zpow {x : K} (hx : IsAlgebraicUnit x) (n : ℤ) :
    IsAlgebraicUnit (x ^ n) := by
  cases n with
  | ofNat m => simpa using hx.pow m
  | negSucc m => rw [zpow_negSucc]; exact (hx.pow (m + 1)).inv

/-- `1 : K` is an algebraic unit. -/
theorem IsAlgebraicUnit.one : IsAlgebraicUnit (1 : K) :=
  isAlgebraicUnit_iff.mpr ⟨one_ne_zero, isIntegral_one, by simpa using isIntegral_one⟩

/-- `-1 : K` is an algebraic unit. -/
theorem IsAlgebraicUnit.neg_one : IsAlgebraicUnit (-1 : K) :=
  isAlgebraicUnit_iff.mpr
    ⟨neg_ne_zero.mpr one_ne_zero, isIntegral_one.neg, by simpa using isIntegral_one.neg⟩

/-- `0 : K` is never an algebraic unit. -/
theorem not_isAlgebraicUnit_zero : ¬ IsAlgebraicUnit (0 : K) := by simp

/-- If `x : K` is integral over `ℤ`, `m ∣ n`, and `x ^ n - 1` is an algebraic unit, then
`x ^ m - 1` is also an algebraic unit. -/
theorem IsAlgebraicUnit.pow_sub_one_of_dvd {x : K} {m n : ℕ}
    (h : IsAlgebraicUnit (x ^ n - 1)) (hx : IsIntegral ℤ x) (hdvd : m ∣ n) :
    IsAlgebraicUnit (x ^ m - 1) := by
  rcases hdvd with ⟨k, rfl⟩
  have hxm : IsIntegral ℤ (x ^ m - 1) := (hx.pow m).sub isIntegral_one
  have hxn : IsIntegral ℤ (x ^ (m * k) - 1) := (hx.pow (m * k)).sub isIntegral_one
  let a : integralClosure ℤ K := ⟨x, hx⟩
  have ha_m : (a ^ m - 1 : integralClosure ℤ K) = ⟨x ^ m - 1, hxm⟩ := Subtype.ext (by simp [a])
  have ha_n : (a ^ (m * k) - 1 : integralClosure ℤ K) = ⟨x ^ (m * k) - 1, hxn⟩ :=
    Subtype.ext (by simp [a])
  have hdvd_int : (a ^ m - 1 : integralClosure ℤ K) ∣ a ^ (m * k) - 1 := by
    rw [pow_mul]; simpa using sub_dvd_pow_sub_pow (a ^ m) 1 k
  obtain ⟨_, hu⟩ := h
  have hu' : IsUnit (⟨x ^ (m * k) - 1, hxn⟩ : integralClosure ℤ K) := hu
  rw [← ha_n] at hu'; exact ⟨hxm, ha_m ▸ isUnit_of_dvd_unit hdvd_int hu'⟩

end GeneralField

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, an integer cast `(n : K)` is an algebraic unit if and
only if `n = 1` or `n = -1`. -/
theorem isAlgebraicUnit_intCast_iff {n : ℤ} :
    IsAlgebraicUnit (n : K) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro hn
    have hq_inv : IsIntegral ℤ ((n : ℚ)⁻¹) :=
      (isIntegral_algebraMap_iff (A := ℚ) (B := K)).mp (by simpa using hn.isIntegral_inv)
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_inv
    have hm' : (m : ℚ) = (n : ℚ)⁻¹ := by simpa using hm
    have hmul : (n : ℚ) * (m : ℚ) = 1 := by
      rw [hm']; exact mul_inv_cancel₀ (Int.cast_ne_zero.mpr fun h0 ↦ by
        subst h0; exact hn.ne_zero (by simp))
    exact Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨m, Int.cast_injective (α := ℚ)
      (by simpa using hmul)⟩)
  · rintro (rfl | rfl)
    · simpa using IsAlgebraicUnit.one (K := K)
    · simpa using IsAlgebraicUnit.neg_one (K := K)

/-- Over a characteristic-zero field `K`, `(n : K)` is not an algebraic unit when `1 < |n|`. -/
theorem not_isAlgebraicUnit_intCast {n : ℤ} (hn : 1 < |n|) : ¬ IsAlgebraicUnit (n : K) := by
  rw [isAlgebraicUnit_intCast_iff]; rintro (rfl | rfl) <;> simp at hn

/-- An algebraic integer `x : K` (`CharZero K`) is an algebraic unit if and only if the constant
coefficient `(minpoly ℤ x).coeff 0` is a unit in `ℤ`. -/
theorem isAlgebraicUnit_iff_isUnit_coeff_zero_minpoly {x : K} (hx : IsIntegral ℤ x) :
    IsAlgebraicUnit x ↔ IsUnit ((minpoly ℤ x).coeff 0) := by
  let instTower : IsScalarTower ℤ ℚ ℚ⟮x⟯ := isScalarTower_int_rat_intermediate ℚ⟮x⟯
  constructor
  · intro hunit
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_norm ℚ ((isIntegral_int_coe_iff (y := AdjoinSimple.gen ℚ x)).mpr hx))
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_norm ℚ ((isIntegral_int_coe_iff (y := (AdjoinSimple.gen ℚ x)⁻¹)).mpr
        (by simpa using hunit.isIntegral_inv)))
    have hmul : (m : ℚ) * (n : ℚ) = 1 := by
      have hm' : (m : ℚ) = Algebra.norm ℚ (AdjoinSimple.gen ℚ x) := by simpa using hm
      have hn' : (n : ℚ) = Algebra.norm ℚ (AdjoinSimple.gen ℚ x)⁻¹ := by simpa using hn
      rw [hm', hn', ← map_mul, mul_inv_cancel₀ (fun h0 ↦ hunit.ne_zero (by
        simpa using congrArg (fun z : ℚ⟮x⟯ ↦ (z : K)) h0)), map_one]
    have hpm : Algebra.norm ℚ (AdjoinSimple.gen ℚ x) = 1 ∨
        Algebra.norm ℚ (AdjoinSimple.gen ℚ x) = -1 := by
      rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨n, Int.cast_injective (α := ℚ)
        (by simpa using hmul)⟩) with rfl | rfl
      · exact Or.inl (by simpa using hm.symm)
      · exact Or.inr (by simpa using hm.symm)
    rw [hx.norm_rat_adjoin_eq] at hpm
    have hc_int : (-1 : ℤ) ^ (minpoly ℤ x).natDegree * (minpoly ℤ x).coeff 0 = 1 ∨
        (-1 : ℤ) ^ (minpoly ℤ x).natDegree * (minpoly ℤ x).coeff 0 = -1 := by exact_mod_cast hpm
    rcases neg_one_pow_eq_or ℤ (minpoly ℤ x).natDegree with hpow | hpow <;>
      rcases hc_int with h2 | h2 <;> rw [hpow] at h2 <;>
      exact Int.isUnit_iff.mpr (by omega)
  · intro hc_unit
    have hc0 := Int.isUnit_iff.mp hc_unit
    have hx0 : x ≠ 0 := by
      rintro rfl
      have h0 := minpoly.aeval ℤ (0 : K)
      rw [aeval_def, eval₂_at_zero, eq_intCast, Int.cast_eq_zero] at h0
      rcases hc0 with h1 | h1 <;> omega
    let P := minpoly ℤ x
    have hev : aeval x P = 0 := minpoly.aeval ℤ x
    rw [aeval_def, eval₂_eq_sum_range, Finset.sum_range_succ'] at hev
    have hinv_eq : x⁻¹ = -(((P.coeff 0 : ℤ) : K) *
        ∑ i ∈ Finset.range P.natDegree, ((P.coeff (i + 1) : ℤ) : K) * x ^ i) := by
      have hc_sq : ((P.coeff 0 : ℤ) : K) ^ 2 = 1 := by
        rcases hc0 with h1 | h1 <;> rw [h1] <;> norm_num
      have hfactor :
          ∑ i ∈ Finset.range P.natDegree, (algebraMap ℤ K) (P.coeff (i + 1)) * x ^ (i + 1) =
            x * ∑ i ∈ Finset.range P.natDegree, ((P.coeff (i + 1) : ℤ) : K) * x ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [eq_intCast, pow_succ']; ring
      rw [pow_zero, mul_one, eq_intCast, hfactor] at hev
      apply inv_eq_of_mul_eq_one_right
      calc x * -(((P.coeff 0 : ℤ) : K) *
              ∑ i ∈ Finset.range P.natDegree, ((P.coeff (i + 1) : ℤ) : K) * x ^ i)
          = ((P.coeff 0 : ℤ) : K) * (-(x *
              ∑ i ∈ Finset.range P.natDegree, ((P.coeff (i + 1) : ℤ) : K) * x ^ i)) := by ring
        _ = ((P.coeff 0 : ℤ) : K) * ((P.coeff 0 : ℤ) : K) := by
            rw [neg_eq_of_add_eq_zero_right hev]
        _ = 1 := by simpa [sq] using hc_sq
    refine isAlgebraicUnit_iff.mpr ⟨hx0, hx, ?_⟩
    rw [hinv_eq]
    exact IsIntegral.neg (IsIntegral.mul (isIntegral_intCast (P.coeff 0))
      (IsIntegral.sum _ fun i _ ↦ IsIntegral.mul (isIntegral_intCast (P.coeff (i + 1))) (hx.pow i)))

/-- An algebraic integer `x : K` (`CharZero K`) is an algebraic unit if and only if
`Algebra.norm ℚ (AdjoinSimple.gen ℚ x) = ±1`. -/
theorem isAlgebraicUnit_iff_norm_rat_adjoin {x : K} (hx : IsIntegral ℤ x) :
    IsAlgebraicUnit x ↔
      Algebra.norm ℚ (AdjoinSimple.gen ℚ x) = 1 ∨
        Algebra.norm ℚ (AdjoinSimple.gen ℚ x) = -1 := by
  rw [isAlgebraicUnit_iff_isUnit_coeff_zero_minpoly hx, hx.norm_rat_adjoin_eq, Int.isUnit_iff]
  constructor
  · intro hc
    have hpow' : (-1 : ℚ) ^ (minpoly ℤ x).natDegree = 1 ∨
        (-1 : ℚ) ^ (minpoly ℤ x).natDegree = -1 := neg_one_pow_eq_or ℚ (minpoly ℤ x).natDegree
    rcases hpow' with hpow | hpow <;> rcases hc with hc | hc <;> rw [hpow, hc] <;> norm_num
  · intro hpm
    have hc_int : (-1 : ℤ) ^ (minpoly ℤ x).natDegree * (minpoly ℤ x).coeff 0 = 1 ∨
        (-1 : ℤ) ^ (minpoly ℤ x).natDegree * (minpoly ℤ x).coeff 0 = -1 := by exact_mod_cast hpm
    rcases neg_one_pow_eq_or ℤ (minpoly ℤ x).natDegree with hpow | hpow <;>
      rcases hc_int with h2 | h2 <;> rw [hpow] at h2 <;> omega

/-- An algebraic integer `x : K` (`CharZero K`) is an algebraic unit if and only if
`(minpoly ℤ x).coeff 0 = 1` or `(minpoly ℤ x).coeff 0 = -1`. -/
theorem isAlgebraicUnit_iff_coeff_zero_minpoly_eq_one_or_neg_one {x : K} (hx : IsIntegral ℤ x) :
    IsAlgebraicUnit x ↔ (minpoly ℤ x).coeff 0 = 1 ∨ (minpoly ℤ x).coeff 0 = -1 :=
  (isAlgebraicUnit_iff_isUnit_coeff_zero_minpoly hx).trans Int.isUnit_iff

/-- An algebraic integer `x : K` (`CharZero K`) is an algebraic unit if and only if
`|(minpoly ℤ x).eval 0| = 1`. -/
theorem isAlgebraicUnit_iff_abs_eval_zero_minpoly {x : K} (hx : IsIntegral ℤ x) :
    IsAlgebraicUnit x ↔ |(minpoly ℤ x).eval 0| = 1 := by
  rw [isAlgebraicUnit_iff_coeff_zero_minpoly_eq_one_or_neg_one hx, coeff_zero_eq_eval_zero,
    abs_eq (by decide : (0 : ℤ) ≤ 1)]

end CharZeroField

/-- The real number `2 : ℝ` is not an algebraic unit. -/
theorem not_isAlgebraicUnit_two_real : ¬ IsAlgebraicUnit (2 : ℝ) :=
  not_isAlgebraicUnit_intCast (K := ℝ) (n := 2) (by decide)

end PaperLib.NumberTheory

/-- Bridge between `Ring.IsExceptionalUnit` on `integralClosure ℤ K` and
`PaperLib.NumberTheory.IsAlgebraicUnit`. -/
theorem Ring.isExceptionalUnit_integralClosure_iff {K : Type*} [Field K] {x : K}
    (hx : IsIntegral ℤ x) :
    Ring.IsExceptionalUnit (⟨x, hx⟩ : integralClosure ℤ K) ↔
      PaperLib.NumberTheory.IsAlgebraicUnit x ∧ PaperLib.NumberTheory.IsAlgebraicUnit (x - 1) := by
  rw [Ring.isExceptionalUnit_iff]
  constructor
  · rintro ⟨hu, h1u⟩
    refine ⟨⟨hx, hu⟩, ⟨hx.sub isIntegral_one, ?_⟩⟩
    have hneg : (⟨x - 1, hx.sub isIntegral_one⟩ : integralClosure ℤ K) =
        -(1 - ⟨x, hx⟩) := Subtype.ext (by simp)
    rw [hneg]
    exact h1u.neg
  · rintro ⟨⟨_, hu⟩, ⟨hsub', hsubu⟩⟩
    have hu1 : IsUnit (⟨x, hx⟩ : integralClosure ℤ K) := hu
    have hneg : (1 - ⟨x, hx⟩ : integralClosure ℤ K) = -⟨x - 1, hsub'⟩ := Subtype.ext (by simp)
    exact ⟨hu1, hneg ▸ hsubu.neg⟩

end AlgebraicUnits

namespace Real

section SalemReciprocityAndPowers

variable {β : ℝ}

private lemma eval_map_intCast {R : Type*} [CommRing R] (p : ℤ[X]) (x : R) :
    (p.map (Int.castRingHom R)).eval x = aeval x p := by
  rw [eval_map, aeval_def, RingHom.ext_int (Int.castRingHom R) (algebraMap ℤ R)]

/-- The integer minimal polynomial `minpoly ℤ β` of a Salem number `β` is self-reciprocal. -/
theorem IsSalem.isSelfReciprocal_minpoly_int (hβ : β.IsSalem) :
    (minpoly ℤ β).IsSelfReciprocal := by
  set P := minpoly ℤ β; set Pq := minpoly ℚ β
  have hPq_eq : Pq = P.map (Int.castRingHom ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral
  have hPq_mon : Pq.Monic := minpoly.monic hβ.isIntegral.tower_top
  have hPq_ne : Pq ≠ 0 := hPq_mon.ne_zero
  have hPq_c0 : Pq.coeff 0 ≠ 0 := fun hc0 ↦ hβ.ne_zero_of_mem_rootSet_minpoly
    ((mem_rootSet_of_ne hPq_ne).mpr (by rw [aeval_def, eval₂_at_zero, hc0, map_zero])) rfl
  have hPq_trail : Pq.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hPq_c0)
  have hPq_rev_deg : Pq.reverse.natDegree = Pq.natDegree := by
    rw [reverse_natDegree, hPq_trail, Nat.sub_zero]
  obtain ⟨q, hq⟩ := hβ.minpoly_rat_dvd_reverse
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ mt reverse_eq_zero.mp hPq_ne)
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [hPq_rev_deg, natDegree_mul hPq_ne hq_ne] at hdeg; omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hq_deg
  have h_c0 : (1 : ℚ) = Pq.coeff 0 * c := by
    have hc := congrArg (·.coeff 0) hq
    rwa [coeff_zero_reverse, hPq_mon.leadingCoeff, mul_coeff_zero, coeff_C_zero] at hc
  have h_lc : Pq.coeff 0 = c := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rwa [reverse_leadingCoeff, trailingCoeff, hPq_trail, leadingCoeff_mul,
      hPq_mon.leadingCoeff, one_mul, leadingCoeff_C] at hlc
  have hc1 : c = 1 := (mul_self_eq_one_iff.mp (by
    rw [h_lc] at h_c0; exact h_c0.symm)).resolve_right fun hcm1 ↦ by
      rw [hcm1, map_neg, map_one, mul_neg_one] at hq
      have hev1 : Pq.reverse.eval 1 = Pq.eval 1 := by simp
      have hPq1 : Pq.eval 1 = 0 := by
        have h' := congrArg (eval (1 : ℚ)) hq; rw [hev1, eval_neg] at h'; linarith
      have h1_root : ((1 : ℚ) : ℂ) ∈ Pq.rootSet ℂ := by
        rw [mem_rootSet_of_ne hPq_ne, show ((1 : ℚ) : ℂ) = algebraMap ℚ ℂ 1 from rfl,
          aeval_algebraMap_apply]
        simpa using congrArg (algebraMap ℚ ℂ) hPq1
      exact hβ.ne_of_mem_rootSet_minpoly_of_le_one h1_root (q := 1) (by norm_num) (by simp)
  rw [hc1, map_one, mul_one] at hq
  have hPq_sr : Pq.IsSelfReciprocal := isSelfReciprocal_iff.mpr hq
  rw [isSelfReciprocal_iff_coeff]; intro k hk; apply Int.cast_injective (α := ℚ)
  have hk' : k ≤ Pq.natDegree := hβ.isIntegral.natDegree_minpoly_rat_eq ▸ hk
  have hcoeff_eq := hPq_sr.coeff_natDegree_sub hk'
  rw [hβ.isIntegral.natDegree_minpoly_rat_eq, hPq_eq, coeff_map, coeff_map, eq_intCast,
    eq_intCast] at hcoeff_eq
  exact hcoeff_eq

/-- The integer minimal polynomial `minpoly ℤ β` of a Salem number `β` has even degree. -/
theorem IsSalem.even_natDegree_minpoly_int (hβ : β.IsSalem) :
    Even (minpoly ℤ β).natDegree := by
  by_contra hnot
  have hev : (minpoly ℤ β).eval (-1) = 0 :=
    hβ.isSelfReciprocal_minpoly_int.eval_neg_one_eq_zero_of_odd (Nat.not_even_iff_odd.mp hnot)
  have hm1_root : ((-1 : ℚ) : ℂ) ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [hβ.isIntegral.rootSet_minpoly_rat_eq, mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral),
      show ((-1 : ℚ) : ℂ) = algebraMap ℤ ℂ (-1) by norm_num, aeval_algebraMap_apply, aeval_def,
      RingHom.ext_int (algebraMap ℤ ℤ) (RingHom.id ℤ), eval₂_id, hev, map_zero]
  exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hm1_root (q := -1) (by norm_num) (by simp)

/-- The rational minimal polynomial `minpoly ℚ β` of a Salem number `β` has even degree. -/
theorem IsSalem.even_natDegree_minpoly_rat (hβ : β.IsSalem) :
    Even (minpoly ℚ β).natDegree := by
  simpa [hβ.isIntegral.natDegree_minpoly_rat_eq] using hβ.even_natDegree_minpoly_int

/-- Every Salem number is an algebraic unit. -/
theorem IsSalem.isAlgebraicUnit (hβ : β.IsSalem) : PaperLib.NumberTheory.IsAlgebraicUnit β := by
  rw [PaperLib.NumberTheory.isAlgebraicUnit_iff_isUnit_coeff_zero_minpoly hβ.isIntegral,
    hβ.isSelfReciprocal_minpoly_int.coeff_zero_eq_leadingCoeff,
    (minpoly.monic hβ.isIntegral).leadingCoeff]
  exact isUnit_one

/-- For a Salem number `β`, every complex Galois conjugate `γ` other than `β` and `β⁻¹` lies on
the unit circle `‖γ‖ = 1`. -/
theorem IsSalem.rootSet_minpoly_norm_eq_one_of_ne (hβ : β.IsSalem) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) (hne : γ ≠ (β : ℂ)) (hne_inv : γ ≠ (β : ℂ)⁻¹) :
    ‖γ‖ = 1 :=
  le_antisymm (hβ.norm_le_one hγ hne) (hβ.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv hγ hne_inv)

/-- For every Salem number `β`, the trace `β + β⁻¹` satisfies `2 < β + β⁻¹`. -/
theorem IsSalem.two_lt_add_inv (hβ : β.IsSalem) : 2 < β + β⁻¹ := by
  have hsq : 0 < (β - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hβ.one_lt.ne')
  exact lt_of_mul_lt_mul_right (by rw [add_mul, inv_mul_cancel₀ hβ.pos.ne']; linarith) hβ.pos.le

/-- The *Salem trace polynomial* of `β : ℝ`, defined as the Joukowsky reciprocal trace
`Polynomial.reciprocalTrace ((minpoly ℤ β).natDegree / 2) (minpoly ℤ β)`. -/
@[expose] noncomputable def salemTracePoly (β : ℝ) : ℤ[X] :=
  Polynomial.reciprocalTrace ((minpoly ℤ β).natDegree / 2) (minpoly ℤ β)

/-- Definitional expansion of `Real.salemTracePoly`. -/
theorem salemTracePoly_def (β : ℝ) :
    salemTracePoly β =
      Polynomial.reciprocalTrace ((minpoly ℤ β).natDegree / 2) (minpoly ℤ β) := rfl

/-- Lifting `Real.salemTracePoly β` via `Polynomial.reciprocalLift` recovers `minpoly ℤ β`. -/
theorem IsSalem.reciprocalLift_salemTracePoly (hβ : β.IsSalem) :
    Polynomial.reciprocalLift ((minpoly ℤ β).natDegree / 2) (salemTracePoly β) =
      minpoly ℤ β := by
  obtain ⟨m, hm⟩ := hβ.even_natDegree_minpoly_int
  rw [salemTracePoly_def, show (minpoly ℤ β).natDegree / 2 = m by omega]
  exact Polynomial.reciprocalLift_reciprocalTrace hβ.isSelfReciprocal_minpoly_int (by omega)

/-- For every Salem number `β`, `Real.salemTracePoly β` is monic. -/
theorem IsSalem.monic_salemTracePoly (hβ : β.IsSalem) : (salemTracePoly β).Monic := by
  obtain ⟨m, hm⟩ := hβ.even_natDegree_minpoly_int
  rw [salemTracePoly_def, show (minpoly ℤ β).natDegree / 2 = m by omega]
  exact Polynomial.monic_reciprocalTrace (minpoly.monic hβ.isIntegral) (by omega)

/-- For every Salem number `β`,
`(Real.salemTracePoly β).natDegree = (minpoly ℤ β).natDegree / 2`. -/
theorem IsSalem.natDegree_salemTracePoly (hβ : β.IsSalem) :
    (salemTracePoly β).natDegree = (minpoly ℤ β).natDegree / 2 := by
  obtain ⟨m, hm⟩ := hβ.even_natDegree_minpoly_int
  rw [salemTracePoly_def, show (minpoly ℤ β).natDegree / 2 = m by omega]
  exact Polynomial.natDegree_reciprocalTrace (by omega)

/-- For every Salem number `β`, `2 ≤ (Real.salemTracePoly β).natDegree`. -/
theorem IsSalem.two_le_natDegree_salemTracePoly (hβ : β.IsSalem) :
    2 ≤ (salemTracePoly β).natDegree := by
  rw [hβ.natDegree_salemTracePoly]; have := hβ.four_le_natDegree_minpoly_int; omega

/-- For every Salem number `β`, `Real.salemTracePoly β` is irreducible in `ℤ[X]`. -/
theorem IsSalem.irreducible_salemTracePoly_int (hβ : β.IsSalem) :
    Irreducible (salemTracePoly β) := by
  set T := salemTracePoly β; set m := (minpoly ℤ β).natDegree / 2
  have hT_mon : T.Monic := hβ.monic_salemTracePoly
  have hT_deg : T.natDegree = m := hβ.natDegree_salemTracePoly
  have hm2 : 2 ≤ m := hT_deg ▸ hβ.two_le_natDegree_salemTracePoly
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun A B hTAB ↦ ?_⟩
  have hlc_prod : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hTAB, hT_mon.leadingCoeff]
  set s := A.leadingCoeff
  have hs2 : s * s = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, hlc_prod⟩) with hs | hs <;> simp [hs]
  set A' := Polynomial.C s * A; set B' := Polynomial.C s * B
  have hA'_mon : A'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hs2]
  have hB'_mon : B'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    simpa [s] using hlc_prod
  have hTAB' : T = A' * B' := by
    calc T = Polynomial.C (s * s) * (A * B) := by rw [hs2, map_one, one_mul, hTAB]
      _ = A' * B' := by simp only [A', B', map_mul]; ring
  have hdeg_sum : A'.natDegree + B'.natDegree = m := by
    rw [← hA'_mon.natDegree_mul hB'_mon, ← hTAB', hT_deg]
  have hP_fact : minpoly ℤ β =
      Polynomial.reciprocalLift A'.natDegree A' * Polynomial.reciprocalLift B'.natDegree B' := by
    rw [← hβ.reciprocalLift_salemTracePoly, show (minpoly ℤ β).natDegree / 2 = m from rfl,
      show salemTracePoly β = T from rfl, hTAB', ← hdeg_sum]
    exact Polynomial.reciprocalLift_mul le_rfl le_rfl
  rcases (minpoly.prime_of_isIntegrallyClosed hβ.isIntegral).irreducible.isUnit_or_isUnit
      hP_fact with hu | hu <;>
  · have h2 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_reciprocalLift rfl] at h2
    have h0 := (Nat.mul_eq_zero.mp h2).resolve_left two_ne_zero
    first
    | exact Or.inl (isUnit_iff_exists_inv'.mpr ⟨Polynomial.C s,
        Polynomial.eq_one_of_monic_natDegree_zero hA'_mon h0⟩)
    | exact Or.inr (isUnit_iff_exists_inv'.mpr ⟨Polynomial.C s,
        Polynomial.eq_one_of_monic_natDegree_zero hB'_mon h0⟩)

/-- For every Salem number `β`, the rational cast of `Real.salemTracePoly β` is irreducible in
`ℚ[X]`. -/
theorem IsSalem.irreducible_salemTracePoly_rat (hβ : β.IsSalem) :
    Irreducible ((salemTracePoly β).map (Int.castRingHom ℚ)) :=
  hβ.monic_salemTracePoly.irreducible_iff_irreducible_map_fraction_map.mp
    hβ.irreducible_salemTracePoly_int

/-- For every Salem number `β`, `β + β⁻¹` is a root of `Real.salemTracePoly β`. -/
theorem IsSalem.aeval_add_inv_salemTracePoly (hβ : β.IsSalem) :
    aeval (β + β⁻¹) (salemTracePoly β) = 0 := by
  have hmin : ((minpoly ℤ β).map (Int.castRingHom ℝ)).eval β = 0 := by
    simpa [aeval_def, eval_map] using minpoly.aeval ℤ β
  rw [← hβ.reciprocalLift_salemTracePoly, Polynomial.reciprocalLift_map,
    Polynomial.eval_reciprocalLift (natDegree_map_le.trans hβ.natDegree_salemTracePoly.le)
      hβ.pos.ne', mul_eq_zero] at hmin
  rcases hmin with hpow | hroot
  · exact absurd hpow (pow_ne_zero _ hβ.pos.ne')
  · simpa [aeval_def, eval_map] using hroot

/-- For every Salem number `β`, `Real.salemTracePoly β` equals `minpoly ℤ (β + β⁻¹)`. -/
theorem IsSalem.salemTracePoly_eq_minpoly_add_inv (hβ : β.IsSalem) :
    salemTracePoly β = minpoly ℤ (β + β⁻¹) :=
  (minpoly_int_eq_of_irreducible_rat hβ.monic_salemTracePoly hβ.irreducible_salemTracePoly_rat
    hβ.aeval_add_inv_salemTracePoly).symm

/-- Every complex root of `Real.salemTracePoly β` for a Salem number `β` is either `β + β⁻¹` or a
real number strictly inside `(-2, 2)`. -/
theorem IsSalem.salemTracePoly_rootSet_complex (hβ : β.IsSalem) {z : ℂ}
    (hz : z ∈ (salemTracePoly β).rootSet ℂ) :
    z = ((β + β⁻¹ : ℝ) : ℂ) ∨ (z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2) := by
  set T := salemTracePoly β
  set m := (minpoly ℤ β).natDegree / 2
  have hT_root : (T.map (Int.castRingHom ℂ)).IsRoot z := by
    rw [Polynomial.IsRoot.def, eval_map_intCast]
    exact aeval_eq_zero_of_mem_rootSet hz
  have hdeg_le : (T.map (Int.castRingHom ℂ)).natDegree ≤ m :=
    natDegree_map_le.trans hβ.natDegree_salemTracePoly.le
  obtain ⟨x, hx0, hquad, hx_lift⟩ :=
    (Polynomial.isRoot_iff_exists_isRoot_reciprocalLift hdeg_le z).mp hT_root
  have hx_min : x ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [hβ.isIntegral.rootSet_minpoly_rat_eq,
      mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral), ← eval_map_intCast]
    rw [← Polynomial.reciprocalLift_map, hβ.reciprocalLift_salemTracePoly] at hx_lift
    exact hx_lift
  have hz_eq : z = x + x⁻¹ := mul_right_cancel₀ hx0 (by
    rw [add_mul, inv_mul_cancel₀ hx0]; linear_combination -hquad)
  by_cases hβ_or : x = (β : ℂ) ∨ x = (β : ℂ)⁻¹
  · left; rcases hβ_or with rfl | rfl <;> simp [hz_eq, add_comm]
  · right; push Not at hβ_or
    have hx_norm : ‖x‖ = 1 := hβ.rootSet_minpoly_norm_eq_one_of_ne hx_min hβ_or.1 hβ_or.2
    have hconj_eq : starRingEnd ℂ x = x⁻¹ := mul_left_cancel₀ hx0 <| by
      rw [mul_inv_cancel₀ hx0, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx_norm]; norm_num
    have hz_real : z = ((2 * x.re : ℝ) : ℂ) := by
      rw [hz_eq, ← hconj_eq]; apply Complex.ext <;> simp [two_mul]
    have hns : x.re ^ 2 + x.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq, hx_norm] using Complex.normSq_eq_norm_sq x
    have hre_ne : ∀ s : ℤ, s = 1 ∨ s = -1 → x.re ≠ (s : ℝ) := fun s hs hsr ↦ by
      have him0 : x.im = 0 := by
        rcases hs with rfl | rfl <;>
        · norm_num at hsr; nlinarith [hns, hsr, sq_nonneg x.im]
      exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hx_min (q := s)
        (by rcases hs with rfl | rfl <;> norm_num)
        (Complex.ext (by simpa using hsr) (by simpa using him0))
    have hre_lt : x.re < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg x.im])
      (by simpa using hre_ne 1 (Or.inl rfl))
    have hre_gt : -1 < x.re := lt_of_le_of_ne (by nlinarith [sq_nonneg x.im])
      (by simpa using (hre_ne (-1) (Or.inr rfl)).symm)
    rw [hz_real, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by linarith, by linarith⟩

/-- For every Salem number `β`,
`(Real.salemTracePoly β).map (Int.castRingHom ℝ)` splits over `ℝ`. -/
theorem IsSalem.splits_salemTracePoly_real (hβ : β.IsSalem) :
    ((salemTracePoly β).map (Int.castRingHom ℝ)).Splits := by
  set Tr := (salemTracePoly β).map (Int.castRingHom ℝ)
  refine Splits.of_splits_algebraMap (IsAlgClosed.splits (Tr.map (algebraMap ℝ ℂ))) fun z hz ↦ ?_
  have hz_root : z ∈ (salemTracePoly β).rootSet ℂ := by
    rw [mem_rootSet_of_ne hβ.monic_salemTracePoly.ne_zero]
    have hz' : aeval z Tr = 0 := (mem_rootSet_of_ne (hβ.monic_salemTracePoly.map _).ne_zero).mp hz
    rw [aeval_def, eval₂_map] at hz'
    simpa [aeval_def, RingHom.ext_int ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ))
      (algebraMap ℤ ℂ)] using hz'
  rcases hβ.salemTracePoly_rootSet_complex hz_root with rfl | ⟨him, _⟩
  · exact ⟨β + β⁻¹, rfl⟩
  · exact ⟨z.re, Complex.ext rfl him.symm⟩

/-- For every Salem number `β`, `(Real.salemTracePoly β).map (Int.castRingHom ℝ)` has distinct
real roots (`roots.Nodup`). -/
theorem IsSalem.nodup_roots_salemTracePoly_real (hβ : β.IsSalem) :
    ((salemTracePoly β).map (Int.castRingHom ℝ)).roots.Nodup := by
  have hmap : (salemTracePoly β).map (Int.castRingHom ℝ) =
      ((salemTracePoly β).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ))
      (Int.castRingHom ℝ)]
  exact Polynomial.nodup_roots (hmap ▸ hβ.irreducible_salemTracePoly_rat.separable.map)

/-- For every Salem number `β`, the number of real roots of `Real.salemTracePoly β` equals
`(Real.salemTracePoly β).natDegree`. -/
theorem IsSalem.card_roots_salemTracePoly_real (hβ : β.IsSalem) :
    ((salemTracePoly β).map (Int.castRingHom ℝ)).roots.card = (salemTracePoly β).natDegree := by
  rw [hβ.splits_salemTracePoly_real.natDegree_eq_card_roots.symm,
    hβ.monic_salemTracePoly.natDegree_map]

/-- For every Salem number `β` and `1 ≤ n`, `ℚ⟮β ^ n⟯ = ℚ⟮β⟯`. -/
theorem IsSalem.adjoin_rat_pow_eq (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) :
    ℚ⟮β ^ n⟯ = ℚ⟮β⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.mpr (ℚ⟮β⟯.pow_mem (mem_adjoin_simple_self ℚ β) n))
    (adjoin_simple_le_iff.mpr ?_)
  set E : IntermediateField ℚ ℝ := ℚ⟮β ^ n⟯
  have hβ_int : IsIntegral ℚ β := hβ.isIntegral.tower_top
  have hβ_intE : IsIntegral E β := hβ_int.tower_top
  set q := minpoly E β
  have hq_mon : q.Monic := minpoly.monic hβ_intE
  have hq_dvd_min : q ∣ (minpoly ℚ β).map (algebraMap ℚ E) :=
    minpoly.dvd E β (by rw [aeval_map_algebraMap, minpoly.aeval])
  set yE : E := AdjoinSimple.gen ℚ (β ^ n)
  have hq_dvd_pow : q ∣ X ^ n - C yE := minpoly.dvd E β (by simp [yE, AdjoinSimple.coe_gen])
  let φ : E →+* ℂ := (algebraMap ℝ ℂ).comp E.val.toRingHom
  have hφ_inj : Function.Injective φ := (algebraMap ℝ ℂ).injective.comp E.val.injective
  have h_all_eq : ∀ γ ∈ (q.map φ).roots, γ = (β : ℂ) := fun γ hγ ↦ by
    have hγ_eval : (q.map φ).eval γ = 0 := (mem_roots (hq_mon.map φ).ne_zero).mp hγ
    have hγ_min : γ ∈ (minpoly ℚ β).rootSet ℂ := by
      rw [mem_rootSet_of_ne (minpoly.ne_zero hβ_int), aeval_def]
      have hdvd := map_dvd φ hq_dvd_min
      rw [Polynomial.map_map, RingHom.ext_rat (φ.comp (algebraMap ℚ E)) (algebraMap ℚ ℂ)] at hdvd
      rw [← eval_map]; exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hγ_eval
    have hγ_pow : γ ^ n = (β : ℂ) ^ n := by
      have hev := eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd φ hq_dvd_pow) hγ_eval
      have hyφ : φ yE = ((β ^ n : ℝ) : ℂ) := rfl
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hyφ, eval_sub, eval_pow,
        eval_X, eval_C, sub_eq_zero] at hev
      simpa [Complex.ofReal_pow] using hev
    have hγ_norm : 1 < ‖γ‖ := by
      by_contra! hle
      have hpow_le : ‖γ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg γ) hle
      have h1_lt : (1 : ℝ) < β ^ n := one_lt_pow₀ hβ.one_lt (by omega)
      have hnorm_eq : ‖γ‖ ^ n = β ^ n := by
        rw [← norm_pow, hγ_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos]
      linarith
    by_contra hne; exact (hβ.norm_le_one hγ_min hne).not_gt hγ_norm
  have hcard_le : (q.map φ).roots.card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup (nodup_roots ((minpoly.irreducible
      hβ_intE).separable.map (f := φ)))]
    exact Finset.card_le_one.mpr fun a ha b hb ↦ by
      rw [Multiset.mem_toFinset] at ha hb; rw [h_all_eq a ha, h_all_eq b hb]
  have hdeg_le : q.natDegree ≤ 1 := by
    rw [← natDegree_map_eq_of_injective hφ_inj,
      (IsAlgClosed.splits (q.map φ)).natDegree_eq_card_roots]; exact hcard_le
  obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp
    (le_antisymm hdeg_le (minpoly.natDegree_pos hβ_intE))
  exact ha ▸ a.property

/-- For every Salem number `β` and `1 ≤ n`,
`(minpoly ℤ (β ^ n)).natDegree = (minpoly ℤ β).natDegree`. -/
theorem IsSalem.natDegree_minpoly_int_pow (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) :
    (minpoly ℤ (β ^ n)).natDegree = (minpoly ℤ β).natDegree := by
  have hpow_int : IsIntegral ℤ (β ^ n) := hβ.isIntegral.pow n
  rw [← hpow_int.natDegree_minpoly_rat_eq, ← hβ.isIntegral.natDegree_minpoly_rat_eq,
    ← adjoin.finrank hpow_int.tower_top, ← adjoin.finrank hβ.isIntegral.tower_top,
    hβ.adjoin_rat_pow_eq hn]

/-- Every positive integer power `β ^ n` (`1 ≤ n`) of a Salem number `β` is a Salem number. -/
theorem IsSalem.pow (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) : (β ^ n).IsSalem := by
  have h1 : 1 < β ^ n := one_lt_pow₀ hβ.one_lt (by omega)
  have hpow_int : IsIntegral ℤ (β ^ n) := hβ.isIntegral.pow n
  have h_conj : ∀ w ∈ (minpoly ℚ (β ^ n)).rootSet ℂ,
      ∃ z ∈ (minpoly ℚ β).rootSet ℂ, z ^ n = w := fun w hw ↦ by
    have hw_ar : w ∈ (minpoly ℚ (β ^ n)).aroots ℂ := by
      rw [mem_aroots, and_iff_right (minpoly.ne_zero hpow_int.tower_top),
        ← mem_rootSet_of_ne (minpoly.ne_zero hpow_int.tower_top)]
      exact hw
    let τ := (algHomAdjoinIntegralEquiv ℚ hpow_int.tower_top).symm ⟨w, hw_ar⟩
    have hβ_mem : β ∈ ℚ⟮β ^ n⟯ := hβ.adjoin_rat_pow_eq hn ▸ mem_adjoin_simple_self ℚ β
    let b_in : ℚ⟮β ^ n⟯ := ⟨β, hβ_mem⟩
    have hmin_b : aeval b_in (minpoly ℚ β) = 0 := Subtype.ext
      ((aeval_algebraMap_apply ℝ b_in (minpoly ℚ β)).symm.trans (minpoly.aeval ℚ β))
    refine ⟨τ b_in, ?_, ?_⟩
    · rw [mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral.tower_top)]
      simpa [aeval_algHom] using congrArg τ hmin_b
    · rw [← map_pow, show b_in ^ n = AdjoinSimple.gen ℚ (β ^ n) from Subtype.ext rfl,
        algHomAdjoinIntegralEquiv_symm_apply_gen]
  refine ⟨h1, ⟨hpow_int, fun w hw hne ↦ ?_⟩, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h_conj w hw
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z)
      (hβ.norm_le_one hz fun hzb ↦ hne (by rw [hzb, Complex.ofReal_pow]))
  · obtain ⟨γ, hγ, hnorm⟩ := hβ.exists_norm_eq_one
    have hγ_ar : γ ∈ (minpoly ℚ β).aroots ℂ := by
      rw [mem_aroots, and_iff_right (minpoly.ne_zero hβ.isIntegral.tower_top),
        ← mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral.tower_top)]
      exact hγ
    let σ := (algHomAdjoinIntegralEquiv ℚ hβ.isIntegral.tower_top).symm ⟨γ, hγ_ar⟩
    have hσ_gen : σ (AdjoinSimple.gen ℚ β) = γ :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hβ.isIntegral.tower_top ⟨γ, hγ_ar⟩
    have hmin_pow : aeval ((AdjoinSimple.gen ℚ β) ^ n) (minpoly ℚ (β ^ n)) = 0 := by
      apply Subtype.ext
      have := aeval_algebraMap_apply ℝ ((AdjoinSimple.gen ℚ β) ^ n) (minpoly ℚ (β ^ n))
      simpa using this.symm.trans (minpoly.aeval ℚ (β ^ n))
    refine ⟨γ ^ n, ?_, by rw [norm_pow, hnorm, one_pow]⟩
    rw [mem_rootSet_of_ne (minpoly.ne_zero hpow_int.tower_top), ← hσ_gen, ← map_pow,
      Polynomial.aeval_algHom_apply, hmin_pow, map_zero]

private lemma neg_one_pow_mul_prod_neg_two_sub (s : Multiset ℝ) :
    (-1 : ℝ) ^ s.card * (s.map fun y ↦ -2 - y).prod = (s.map fun y ↦ 2 + y).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, pow_succ', mul_assoc, mul_left_comm ((-1 : ℝ) ^ s.card) (-2 - y),
      ← mul_assoc (-2 - y), ← ih]
    ring

private lemma salemTracePoly_roots_erase_Ioo {α : ℝ} (hα : α.IsSalem) :
    ∀ y ∈ ((salemTracePoly α).map (Int.castRingHom ℝ)).roots.erase (α + α⁻¹),
      y ∈ Set.Ioo (-2 : ℝ) 2 := by
  set Tr := (salemTracePoly α).map (Int.castRingHom ℝ)
  have hTr_mon : Tr.Monic := hα.monic_salemTracePoly.map _
  have hy₁_mem : α + α⁻¹ ∈ Tr.roots := by
    rw [mem_roots hTr_mon.ne_zero, IsRoot.def, eval_map_intCast]
    exact hα.aeval_add_inv_salemTracePoly
  have hy₁_not : α + α⁻¹ ∉ Tr.roots.erase (α + α⁻¹) := (Multiset.nodup_cons.mp
    ((Multiset.cons_erase hy₁_mem).symm ▸ hα.nodup_roots_salemTracePoly_real)).1
  intro y hy
  have hy_c : (y : ℂ) ∈ (salemTracePoly α).rootSet ℂ := by
    rw [mem_rootSet_of_ne hα.monic_salemTracePoly.ne_zero, ← eval_map_intCast]
    have hev := (mem_roots hTr_mon.ne_zero).mp (Multiset.mem_of_mem_erase hy)
    simpa [Tr, eval_map] using congrArg (algebraMap ℝ ℂ) hev
  rcases hα.salemTracePoly_rootSet_complex hy_c with heq | ⟨_, hIoo⟩
  · exact absurd (Complex.ofReal_injective heq) fun h ↦ hy₁_not (h ▸ hy)
  · simpa using hIoo

private lemma eval_minpoly_int_one_neg {α : ℝ} (hα : α.IsSalem) :
    (minpoly ℤ α).eval 1 < 0 := by
  set Tr := (salemTracePoly α).map (Int.castRingHom ℝ)
  have h1_eq : (((minpoly ℤ α).eval 1 : ℤ) : ℝ) = Tr.eval 2 := by
    have hdeg : Tr.natDegree ≤ (minpoly ℤ α).natDegree / 2 :=
      natDegree_map_le.trans hα.natDegree_salemTracePoly.le
    have hL := Polynomial.eval_reciprocalLift hdeg one_ne_zero
    rw [show Tr = (salemTracePoly α).map (Int.castRingHom ℝ) from rfl,
      ← Polynomial.reciprocalLift_map, hα.reciprocalLift_salemTracePoly,
      show (1 : ℝ) + (1 : ℝ)⁻¹ = 2 by norm_num, one_pow, one_mul] at hL
    simpa [Tr, eval_map] using hL
  suffices hTr : Tr.eval 2 < 0 by exact_mod_cast h1_eq ▸ hTr
  have hTr_mon : Tr.Monic := hα.monic_salemTracePoly.map _
  have hy₁_mem : α + α⁻¹ ∈ Tr.roots := by
    rw [mem_roots hTr_mon.ne_zero, IsRoot.def, eval_map_intCast]
    exact hα.aeval_add_inv_salemTracePoly
  rw [hα.splits_salemTracePoly_real.eval_eq_prod_roots_of_monic hTr_mon,
    ← Multiset.cons_erase hy₁_mem, Multiset.map_cons, Multiset.prod_cons]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hα.two_lt_add_inv) (Multiset.prod_pos fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
    linarith [(salemTracePoly_roots_erase_Ioo hα y hy).2])

private lemma eval_minpoly_int_neg_one_pos {α : ℝ} (hα : α.IsSalem) :
    0 < (minpoly ℤ α).eval (-1) := by
  set Tr := (salemTracePoly α).map (Int.castRingHom ℝ)
  set m := (minpoly ℤ α).natDegree / 2
  have hm1_eq : (((minpoly ℤ α).eval (-1) : ℤ) : ℝ) = (-1 : ℝ) ^ m * Tr.eval (-2) := by
    have hdeg : Tr.natDegree ≤ m := natDegree_map_le.trans hα.natDegree_salemTracePoly.le
    have hL := Polynomial.eval_reciprocalLift hdeg (by norm_num : (-1 : ℝ) ≠ 0)
    rw [show Tr = (salemTracePoly α).map (Int.castRingHom ℝ) from rfl,
      ← Polynomial.reciprocalLift_map, hα.reciprocalLift_salemTracePoly,
      show (-1 : ℝ) + (-1 : ℝ)⁻¹ = -2 by norm_num, eval_map_intCast] at hL
    have hcast : aeval (-1 : ℝ) (minpoly ℤ α) = (((minpoly ℤ α).eval (-1) : ℤ) : ℝ) := by
      rw [show (-1 : ℝ) = algebraMap ℤ ℝ (-1) by norm_num, aeval_algebraMap_apply, aeval_def,
        RingHom.ext_int (algebraMap ℤ ℤ) (RingHom.id ℤ), eval₂_id]; rfl
    rw [hcast] at hL; exact hL
  suffices hTr : 0 < (-1 : ℝ) ^ m * Tr.eval (-2) by exact_mod_cast hm1_eq ▸ hTr
  have hTr_mon : Tr.Monic := hα.monic_salemTracePoly.map _
  have hy₁_mem : α + α⁻¹ ∈ Tr.roots := by
    rw [mem_roots hTr_mon.ne_zero, IsRoot.def, eval_map_intCast]
    exact hα.aeval_add_inv_salemTracePoly
  have hm_eq : m = (Tr.roots.erase (α + α⁻¹)).card + 1 := by
    have hc := hα.card_roots_salemTracePoly_real
    rw [hα.natDegree_salemTracePoly] at hc
    dsimp [m]; rw [← hc]; conv_lhs => rw [← Multiset.cons_erase hy₁_mem, Multiset.card_cons]
  have hid : (-1 : ℝ) ^ ((Tr.roots.erase (α + α⁻¹)).card + 1) *
      ((-2 - (α + α⁻¹)) * ((Tr.roots.erase (α + α⁻¹)).map fun y ↦ -2 - y).prod) =
      (2 + (α + α⁻¹)) * ((-1 : ℝ) ^ (Tr.roots.erase (α + α⁻¹)).card *
        ((Tr.roots.erase (α + α⁻¹)).map fun y ↦ -2 - y).prod) := by rw [pow_succ']; ring
  rw [hα.splits_salemTracePoly_real.eval_eq_prod_roots_of_monic hTr_mon,
    ← Multiset.cons_erase hy₁_mem, Multiset.map_cons, Multiset.prod_cons, hm_eq, hid,
    neg_one_pow_mul_prod_neg_two_sub]
  exact mul_pos (by linarith [hα.two_lt_add_inv]) (Multiset.prod_pos fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
    linarith [(salemTracePoly_roots_erase_Ioo hα y hy).1])

/-- For a Salem number `β` and `1 ≤ n`, `Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n - 1) < 0`. -/
theorem IsSalem.norm_pow_sub_one_neg (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) :
    Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n - 1) < 0 := by
  have hα := hβ.pow hn
  let e : ℚ⟮β ^ n⟯ ≃ₐ[ℚ] ℚ⟮β⟯ := IntermediateField.equivOfEq (hβ.adjoin_rat_pow_eq hn)
  rw [← show e (AdjoinSimple.gen ℚ (β ^ n) - 1) = (AdjoinSimple.gen ℚ β) ^ n - 1 from
      Subtype.ext (by simp [e]), Algebra.norm_eq_of_algEquiv e,
    hα.isIntegral.norm_rat_adjoin_sub_one_eq_eval_one hα.even_natDegree_minpoly_int]
  exact_mod_cast eval_minpoly_int_one_neg hα

/-- For a Salem number `β` and `1 ≤ n`, `0 < Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n + 1)`. -/
theorem IsSalem.norm_pow_add_one_pos (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) :
    0 < Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n + 1) := by
  have hα := hβ.pow hn
  let e : ℚ⟮β ^ n⟯ ≃ₐ[ℚ] ℚ⟮β⟯ := IntermediateField.equivOfEq (hβ.adjoin_rat_pow_eq hn)
  rw [← show e (AdjoinSimple.gen ℚ (β ^ n) + 1) = (AdjoinSimple.gen ℚ β) ^ n + 1 from
      Subtype.ext (by simp [e]), Algebra.norm_eq_of_algEquiv e,
    hα.isIntegral.norm_rat_adjoin_add_one_eq_eval_neg_one hα.even_natDegree_minpoly_int]
  exact_mod_cast eval_minpoly_int_neg_one_pos hα

/-- For a Salem number `β` and `1 ≤ n`, `β ^ n - 1` is an algebraic unit if and only if
`Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n - 1) = -1`. -/
theorem IsSalem.isAlgebraicUnit_pow_sub_one_iff_norm (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.NumberTheory.IsAlgebraicUnit (β ^ n - 1) ↔
      Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n - 1) = -1 := by
  let e1 : ℚ⟮β ^ n - 1⟯ ≃ₐ[ℚ] ℚ⟮β ^ n⟯ :=
    IntermediateField.equivOfEq (adjoin_simple_sub_one_eq (β ^ n))
  let e2 : ℚ⟮β ^ n⟯ ≃ₐ[ℚ] ℚ⟮β⟯ := IntermediateField.equivOfEq (hβ.adjoin_rat_pow_eq hn)
  have hnorm_eq : Algebra.norm ℚ (AdjoinSimple.gen ℚ (β ^ n - 1)) =
      Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n - 1) := by
    rw [← show e2 (e1 (AdjoinSimple.gen ℚ (β ^ n - 1))) = (AdjoinSimple.gen ℚ β) ^ n - 1 from
      Subtype.ext (by simp [e1, e2]), Algebra.norm_eq_of_algEquiv e2,
      Algebra.norm_eq_of_algEquiv e1]
  rw [PaperLib.NumberTheory.isAlgebraicUnit_iff_norm_rat_adjoin
      ((hβ.isIntegral.pow n).sub isIntegral_one), hnorm_eq]
  exact ⟨fun hpm ↦ hpm.resolve_left fun h1 ↦ by linarith [h1, hβ.norm_pow_sub_one_neg hn], Or.inr⟩

/-- For a Salem number `β` and `1 ≤ n`, `β ^ n + 1` is an algebraic unit if and only if
`Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n + 1) = 1`. -/
theorem IsSalem.isAlgebraicUnit_pow_add_one_iff_norm (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.NumberTheory.IsAlgebraicUnit (β ^ n + 1) ↔
      Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n + 1) = 1 := by
  let e1 : ℚ⟮β ^ n + 1⟯ ≃ₐ[ℚ] ℚ⟮β ^ n⟯ :=
    IntermediateField.equivOfEq (adjoin_simple_add_one_eq (β ^ n))
  let e2 : ℚ⟮β ^ n⟯ ≃ₐ[ℚ] ℚ⟮β⟯ := IntermediateField.equivOfEq (hβ.adjoin_rat_pow_eq hn)
  have hnorm_eq : Algebra.norm ℚ (AdjoinSimple.gen ℚ (β ^ n + 1)) =
      Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n + 1) := by
    rw [← show e2 (e1 (AdjoinSimple.gen ℚ (β ^ n + 1))) = (AdjoinSimple.gen ℚ β) ^ n + 1 from
      Subtype.ext (by simp [e1, e2]), Algebra.norm_eq_of_algEquiv e2,
      Algebra.norm_eq_of_algEquiv e1]
  rw [PaperLib.NumberTheory.isAlgebraicUnit_iff_norm_rat_adjoin
      ((hβ.isIntegral.pow n).add isIntegral_one), hnorm_eq]
  exact ⟨fun hpm ↦ hpm.resolve_right fun hm1 ↦ by linarith [hm1, hβ.norm_pow_add_one_pos hn],
    Or.inl⟩

/-- Resultant formula for the norm of `β ^ n - 1`: for a Salem number `β` and `1 ≤ n`,
`Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n - 1) = ((minpoly ℤ β).resultant (X ^ n - 1) : ℚ)`. -/
theorem IsSalem.norm_pow_sub_one_eq_resultant (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) :
    Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n - 1) =
      ((minpoly ℤ β).resultant (X ^ n - 1) : ℚ) := by
  apply (algebraMap ℚ ℂ).injective
  have hβQ : IsIntegral ℚ β := hβ.isIntegral.tower_top
  have instFin : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional hβQ
  let pb := adjoin.powerBasis hβQ
  have hpb_gen : pb.gen = AdjoinSimple.gen ℚ β := adjoin.powerBasis_gen hβQ
  set P := minpoly ℤ β; set Q : ℤ[X] := X ^ n - 1
  have hP_mon : P.Monic := minpoly.monic hβ.isIntegral
  have hQ_mon : Q.Monic := by dsimp [Q]; rw [← C_1]; exact monic_X_pow_sub_C 1 (by omega)
  have hmap_min : (minpoly ℚ pb.gen).map (algebraMap ℚ ℂ) = P.map (Int.castRingHom ℂ) := by
    rw [hpb_gen, minpoly_gen, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral,
      Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))
        (Int.castRingHom ℂ)]
  have hnd : (P.map (Int.castRingHom ℂ)).roots.Nodup := by
    rw [← hmap_min]
    exact nodup_roots ((by rw [hpb_gen, minpoly_gen]; exact (minpoly.irreducible hβQ).separable :
      (minpoly ℚ pb.gen).Separable).map)
  have hlhs : algebraMap ℚ ℂ (Algebra.norm ℚ ((AdjoinSimple.gen ℚ β) ^ n - 1)) =
      ((P.map (Int.castRingHom ℂ)).roots.map fun z ↦ z ^ n - 1).prod := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, Fintype.prod_bijective pb.liftEquiv'
      pb.liftEquiv'.bijective (fun σ : ℚ⟮β⟯ →ₐ[ℚ] ℂ ↦ σ ((AdjoinSimple.gen ℚ β) ^ n - 1))
      (fun z ↦ z.val ^ n - 1) (fun σ ↦ by simp [PowerBasis.liftEquiv'_apply_coe, hpb_gen]),
      Finset.prod_mem_multiset _ _ (fun z ↦ z ^ n - 1) (fun _ ↦ rfl),
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, aroots_def, hmap_min,
      Multiset.dedup_eq_self.mpr hnd]
  have hrhs : algebraMap ℚ ℂ (P.resultant Q : ℚ) =
      ((P.map (Int.castRingHom ℂ)).roots.map fun z ↦ z ^ n - 1).prod := by
    rw [show algebraMap ℚ ℂ (P.resultant Q : ℚ) = (Int.castRingHom ℂ) (P.resultant Q) from rfl,
      ← Polynomial.resultant_map_map P Q P.natDegree Q.natDegree (Int.castRingHom ℂ),
      ← hP_mon.natDegree_map (Int.castRingHom ℂ), Polynomial.resultant_eq_prod_eval _ _
        Q.natDegree (hQ_mon.natDegree_map _).le (IsAlgClosed.splits _),
      (hP_mon.map _).leadingCoeff, one_pow, one_mul]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ ↦ by simp [Q])
  exact hlhs.trans hrhs.symm

/-- Over `ℂ`, `(minpoly ℤ β).resultant (X ^ n - 1)` for a Salem number `β` and `1 ≤ n` equals the
product of `(minpoly ℤ β)` evaluated at all `n`-th roots of unity. -/
theorem IsSalem.cast_resultant_X_pow_sub_one (hβ : β.IsSalem) {n : ℕ} (hn : 1 ≤ n) :
    ((minpoly ℤ β).resultant (X ^ n - 1) : ℂ) =
      ∏ ζ ∈ (X ^ n - 1 : ℂ[X]).roots.toFinset,
        ((minpoly ℤ β).map (Int.castRingHom ℂ)).eval ζ := by
  set P := minpoly ℤ β; set Q : ℤ[X] := X ^ n - 1
  have hP_mon : P.Monic := minpoly.monic hβ.isIntegral
  have hQ_mon : Q.Monic := by dsimp [Q]; rw [← C_1]; exact monic_X_pow_sub_C 1 (by omega)
  have hsep : (X ^ n - 1 : ℂ[X]).Separable := by
    rw [← C_1]
    exact Polynomial.separable_X_pow_sub_C (F := ℂ) (n := n) 1
      (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  rw [show ((P.resultant Q : ℤ) : ℂ) = (P.map (Int.castRingHom ℂ)).resultant
      (Q.map (Int.castRingHom ℂ)) P.natDegree Q.natDegree from
        (Polynomial.resultant_map_map P Q P.natDegree Q.natDegree (Int.castRingHom ℂ)).symm,
    Polynomial.resultant_comm, (hβ.even_natDegree_minpoly_int.mul_right Q.natDegree).neg_one_pow,
    one_mul, ← hQ_mon.natDegree_map (Int.castRingHom ℂ), ← hP_mon.natDegree_map (Int.castRingHom ℂ),
    Polynomial.resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (hQ_mon.map (Int.castRingHom ℂ)).leadingCoeff, one_pow, one_mul,
    show Q.map (Int.castRingHom ℂ) = (X ^ n - 1 : ℂ[X]) from by simp [Q],
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep)]

end SalemReciprocityAndPowers

end Real

namespace PaperLib.NumberTheory

/-- Concrete witness: the quartic Salem number `salemBeta1` is an algebraic unit. -/
theorem isAlgebraicUnit_salemBeta1 : IsAlgebraicUnit salemBeta1 :=
  Real.isSalem_salemBeta1.isAlgebraicUnit

end PaperLib.NumberTheory

namespace Real

section SalemTraceCorrespondence

/-- A real number `γ : ℝ` is a *Salem trace* if `2 < γ`, `γ` is integral over `ℤ`,
`2 ≤ (minpoly ℚ γ).natDegree`, and every other complex Galois conjugate `z ≠ γ` is real and lies
strictly inside `(-2, 2)`. -/
@[expose] def IsSalemTrace (γ : ℝ) : Prop :=
  2 < γ ∧ IsIntegral ℤ γ ∧ 2 ≤ (minpoly ℚ γ).natDegree ∧
    ∀ z ∈ (minpoly ℚ γ).rootSet ℂ, z ≠ (γ : ℂ) → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2

/-- Definitional characterization of `Real.IsSalemTrace`. -/
theorem isSalemTrace_def {γ : ℝ} : γ.IsSalemTrace ↔ 2 < γ ∧ IsIntegral ℤ γ ∧
    2 ≤ (minpoly ℚ γ).natDegree ∧
      ∀ z ∈ (minpoly ℚ γ).rootSet ℂ, z ≠ (γ : ℂ) → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2 :=
  Iff.rfl

/-- Unfolding `@[simp]` characterization of `Real.IsSalemTrace`. -/
@[simp, grind =]
theorem isSalemTrace_iff {γ : ℝ} : γ.IsSalemTrace ↔ 2 < γ ∧ IsIntegral ℤ γ ∧
    2 ≤ (minpoly ℚ γ).natDegree ∧
      ∀ z ∈ (minpoly ℚ γ).rootSet ℂ, z ≠ (γ : ℂ) → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2 :=
  Iff.rfl

/-- Every Salem trace satisfies `2 < γ`. -/
theorem IsSalemTrace.two_lt {γ : ℝ} (h : γ.IsSalemTrace) : 2 < γ := h.1

/-- Every Salem trace is integral over `ℤ`. -/
theorem IsSalemTrace.isIntegral {γ : ℝ} (h : γ.IsSalemTrace) : IsIntegral ℤ γ := h.2.1

/-- Every Salem trace has degree at least `2` over `ℚ`. -/
theorem IsSalemTrace.two_le_natDegree {γ : ℝ} (h : γ.IsSalemTrace) : 2 ≤ (minpoly ℚ γ).natDegree :=
  h.2.2.1

/-- For every Salem number `β`, `β + β⁻¹` is a Salem trace. -/
theorem IsSalem.isSalemTrace_add_inv {β : ℝ} (hβ : β.IsSalem) : (β + β⁻¹).IsSalemTrace := by
  have hint : IsIntegral ℤ (β + β⁻¹) := hβ.isIntegral.add hβ.isAlgebraicUnit.isIntegral_inv
  have hmin : minpoly ℤ (β + β⁻¹) = salemTracePoly β := hβ.salemTracePoly_eq_minpoly_add_inv.symm
  refine ⟨hβ.two_lt_add_inv, hint,
    by rw [hint.natDegree_minpoly_rat_eq, hmin]; exact hβ.two_le_natDegree_salemTracePoly,
    fun z hz hne ↦ by
      rw [hint.rootSet_minpoly_rat_eq, hmin] at hz
      exact (hβ.salemTracePoly_rootSet_complex hz).resolve_left hne⟩

/-- The quadratic root `(γ + Real.sqrt (γ ^ 2 - 4)) / 2` of a Salem trace `γ` exceeds `1`. -/
theorem IsSalemTrace.one_lt_quadRoot {γ : ℝ} (hγ : γ.IsSalemTrace) :
    1 < (γ + Real.sqrt (γ ^ 2 - 4)) / 2 := by
  linarith [hγ.two_lt, Real.sqrt_nonneg (γ ^ 2 - 4)]

/-- The quadratic root `β = (γ + Real.sqrt (γ ^ 2 - 4)) / 2` of a Salem trace `γ` satisfies
`β + β⁻¹ = γ`. -/
theorem IsSalemTrace.quadRoot_add_inv {γ : ℝ} (hγ : γ.IsSalemTrace) :
    (γ + Real.sqrt (γ ^ 2 - 4)) / 2 + ((γ + Real.sqrt (γ ^ 2 - 4)) / 2)⁻¹ = γ := by
  set β := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  have hpos : 0 < β := zero_lt_one.trans hγ.one_lt_quadRoot
  have hquad : β ^ 2 - γ * β + 1 = 0 := by
    have hsq := Real.sq_sqrt (by nlinarith [hγ.two_lt] : 0 ≤ γ ^ 2 - 4)
    dsimp [β]; linear_combination hsq / 4
  exact mul_right_cancel₀ hpos.ne' (by rw [add_mul, inv_mul_cancel₀ hpos.ne']; linarith)

private lemma IsSalemTrace.aeval_quadRoot_reciprocalLift {γ : ℝ} (hγ : γ.IsSalemTrace) :
    aeval ((γ + Real.sqrt (γ ^ 2 - 4)) / 2)
      (Polynomial.reciprocalLift (minpoly ℤ γ).natDegree (minpoly ℤ γ)) = 0 := by
  have hpos : 0 < (γ + Real.sqrt (γ ^ 2 - 4)) / 2 := zero_lt_one.trans hγ.one_lt_quadRoot
  have hdeg : ((minpoly ℤ γ).map (Int.castRingHom ℝ)).natDegree ≤ (minpoly ℤ γ).natDegree :=
    natDegree_map_le
  have hL := Polynomial.eval_reciprocalLift hdeg hpos.ne'
  rw [← Polynomial.reciprocalLift_map, hγ.quadRoot_add_inv] at hL
  have hQγ : ((minpoly ℤ γ).map (Int.castRingHom ℝ)).eval γ = 0 := by
    rw [eval_map_intCast]; exact minpoly.aeval ℤ γ
  rw [hQγ, mul_zero] at hL
  simpa [eval_map_intCast] using hL

private lemma IsSalemTrace.separable_map_complex_minpoly {γ : ℝ} (hγ : γ.IsSalemTrace) :
    ((minpoly ℤ γ).map (Int.castRingHom ℂ)).Separable := by
  have hQq : ((minpoly ℤ γ).map (Int.castRingHom ℚ)).Separable := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hγ.isIntegral]
    exact (minpoly.irreducible hγ.isIntegral.tower_top).separable
  have hcomp : (minpoly ℤ γ).map (Int.castRingHom ℂ) =
      ((minpoly ℤ γ).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
      (Int.castRingHom ℂ)]
  exact hcomp ▸ hQq.map

private lemma IsSalemTrace.separable_map_complex_reciprocalLift {γ : ℝ} (hγ : γ.IsSalemTrace) :
    ((Polynomial.reciprocalLift (minpoly ℤ γ).natDegree (minpoly ℤ γ)).map
      (Int.castRingHom ℂ)).Separable := by
  set Q := minpoly ℤ γ; set Qc := Q.map (Int.castRingHom ℂ)
  have hQc_deg : Qc.natDegree = Q.natDegree := (minpoly.monic hγ.isIntegral).natDegree_map _
  have hne : ∀ c : ℝ, c = 2 ∨ c = -2 → Qc.eval (c : ℂ) ≠ 0 := fun c hc_eq hc ↦ by
    have hmem : (c : ℂ) ∈ (minpoly ℚ γ).rootSet ℂ := by
      rw [hγ.isIntegral.rootSet_minpoly_rat_eq,
        mem_rootSet_of_ne (minpoly.ne_zero hγ.isIntegral), ← eval_map_intCast]; exact hc
    have hIoo := (hγ.2.2.2 _ hmem fun h ↦ by
      have h' := Complex.ofReal_injective h
      rcases hc_eq with rfl | rfl <;> linarith [hγ.two_lt]).2
    rcases hc_eq with rfl | rfl <;> simp at hIoo
  rw [Polynomial.reciprocalLift_map]
  exact (Polynomial.separable_reciprocalLift_iff hQc_deg).mpr
    ⟨hγ.separable_map_complex_minpoly, by simpa using hne 2 (Or.inl rfl),
      by simpa using hne (-2) (Or.inr rfl)⟩

private lemma IsSalemTrace.root_class_reciprocalLift {γ : ℝ} (hγ : γ.IsSalemTrace) {z : ℂ}
    (hz : (Polynomial.reciprocalLift (minpoly ℤ γ).natDegree
      ((minpoly ℤ γ).map (Int.castRingHom ℂ))).IsRoot z) :
    z = (((γ + Real.sqrt (γ ^ 2 - 4)) / 2 : ℝ) : ℂ) ∨
      z = (((γ + Real.sqrt (γ ^ 2 - 4)) / 2 : ℝ) : ℂ)⁻¹ ∨ ‖z‖ = 1 := by
  set β := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  have hpos : 0 < β := zero_lt_one.trans hγ.one_lt_quadRoot
  set Q := minpoly ℤ γ; set Qc := Q.map (Int.castRingHom ℂ)
  have hQ_mon : Q.Monic := minpoly.monic hγ.isIntegral
  have hQc_deg : Qc.natDegree = Q.natDegree := hQ_mon.natDegree_map _
  have hz_ne : z ≠ 0 := by
    rintro rfl; have h0 := hz
    rw [Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_reciprocalLift_eq_leadingCoeff hQc_deg,
      (hQ_mon.map (Int.castRingHom ℂ)).leadingCoeff] at h0
    exact one_ne_zero h0
  obtain ⟨u, hu_root, hquad⟩ :=
    (Polynomial.isRoot_reciprocalLift_iff_exists_root hQc_deg.le hz_ne).mp hz
  have hu_mem : u ∈ (minpoly ℚ γ).rootSet ℂ := by
    rw [hγ.isIntegral.rootSet_minpoly_rat_eq,
      mem_rootSet_of_ne (minpoly.ne_zero hγ.isIntegral), ← eval_map_intCast]; exact hu_root
  by_cases huγ : u = (γ : ℂ)
  · rw [huγ] at hquad
    have hfact : (z - (β : ℂ)) * (z - (β : ℂ)⁻¹) = 0 := by
      calc (z - (β : ℂ)) * (z - (β : ℂ)⁻¹)
          = z ^ 2 - ((β + β⁻¹ : ℝ) : ℂ) * z + (((β * β⁻¹ : ℝ) : ℂ)) := by push_cast; ring
        _ = z ^ 2 - (γ : ℂ) * z + 1 := by
            rw [hγ.quadRoot_add_inv, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
        _ = 0 := hquad
    rcases mul_eq_zero.mp hfact with hzb | hzbi
    · exact Or.inl (sub_eq_zero.mp hzb)
    · exact Or.inr (Or.inl (sub_eq_zero.mp hzbi))
  · right; right
    obtain ⟨hu_im, hu_re⟩ := hγ.2.2.2 u hu_mem huγ
    rw [← show (u.re : ℂ) = u from Complex.ext rfl hu_im.symm] at hquad
    have him_eq : z.im * (2 * z.re - u.re) = 0 := by
      have := congrArg Complex.im hquad
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_im, Complex.zero_im, sq] at this; linarith
    have hre_eq : z.re ^ 2 - z.im ^ 2 - u.re * z.re + 1 = 0 := by
      have := congrArg Complex.re hquad
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.zero_re, sq] at this; linarith
    have hzim : z.im ≠ 0 := fun hz0 ↦ by
      rw [hz0] at hre_eq
      have : (2 * z.re - u.re) ^ 2 + (4 - u.re ^ 2) = 0 := by linarith
      nlinarith [sq_nonneg (2 * z.re - u.re), hu_re.1, hu_re.2]
    have h2x : 2 * z.re - u.re = 0 := (mul_eq_zero.mp him_eq).resolve_left hzim
    have hns : Complex.normSq z = 1 := by
      rw [show u.re = 2 * z.re from by linarith] at hre_eq
      rw [Complex.normSq_apply, ← sq, ← sq]; linarith
    rw [← Real.sqrt_one, ← hns, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]

private lemma IsSalemTrace.factor_roots_mem_inv_or_norm_eq_one {γ : ℝ} (hγ : γ.IsSalemTrace)
    {G : ℤ[X]} (hG_mon : G.Monic)
    (hMG : minpoly ℤ ((γ + Real.sqrt (γ ^ 2 - 4)) / 2) * G =
      Polynomial.reciprocalLift (minpoly ℤ γ).natDegree (minpoly ℤ γ)) :
    (G.map (Int.castRingHom ℂ)).roots.Nodup ∧
      (∀ z ∈ (G.map (Int.castRingHom ℂ)).roots,
        z = (((γ + Real.sqrt (γ ^ 2 - 4)) / 2 : ℝ) : ℂ)⁻¹ ∨ ‖z‖ = 1) := by
  set β := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  set Q := minpoly ℤ γ; set P := Polynomial.reciprocalLift Q.natDegree Q
  have hP_mon : P.Monic := Polynomial.monic_reciprocalLift (minpoly.monic hγ.isIntegral) rfl
  have hβ_int : IsIntegral ℤ β := ⟨P, hP_mon, hγ.aeval_quadRoot_reciprocalLift⟩
  have hM_mon : (minpoly ℤ β).Monic := minpoly.monic hβ_int
  set Pc := P.map (Int.castRingHom ℂ); set Gc := G.map (Int.castRingHom ℂ)
  set Mc := (minpoly ℤ β).map (Int.castRingHom ℂ)
  have hPc_nd : Pc.roots.Nodup := Polynomial.nodup_roots hγ.separable_map_complex_reciprocalLift
  have hPc_roots : Pc.roots = Mc.roots + Gc.roots := by
    rw [show Pc = Mc * Gc by rw [← Polynomial.map_mul, hMG],
      Polynomial.roots_mul (mul_ne_zero (hM_mon.map _).ne_zero (hG_mon.map _).ne_zero)]
  have hβ_Mc : (β : ℂ) ∈ Mc.roots := by
    rw [mem_roots (hM_mon.map _).ne_zero, IsRoot.def, eval_map_intCast]
    exact (aeval_algebraMap_apply ℂ β (minpoly ℤ β)).trans (by rw [minpoly.aeval, map_zero])
  have hβ_not_Gc : (β : ℂ) ∉ Gc.roots := fun hmem ↦ by
    have hc : 2 ≤ Multiset.count (β : ℂ) Pc.roots := by
      rw [hPc_roots, Multiset.count_add]
      have h1' := Multiset.count_pos.mpr hβ_Mc; have h2' := Multiset.count_pos.mpr hmem; omega
    have hc1 := Multiset.nodup_iff_count_le_one.mp hPc_nd (β : ℂ); omega
  refine ⟨Multiset.nodup_of_le (Multiset.le_add_left _ _) (hPc_roots ▸ hPc_nd), fun z hz ↦ ?_⟩
  have hcls := hγ.root_class_reciprocalLift (by
    rw [← Polynomial.reciprocalLift_map]
    exact (mem_roots (hP_mon.map _).ne_zero).mp (hPc_roots ▸ Multiset.mem_add.mpr (Or.inr hz)))
  exact hcls.resolve_left fun h ↦ hβ_not_Gc (h ▸ hz)

private lemma norm_multiset_prod_eq_one {s : Multiset ℂ} (h : ∀ z ∈ s, ‖z‖ = 1) :
    ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s), one_mul]
    exact ih fun z hz ↦ h z (Multiset.mem_cons_of_mem hz)

/-- The integer minimal polynomial of `β = (γ + Real.sqrt (γ ^ 2 - 4)) / 2` for a Salem trace
`γ` equals `Polynomial.reciprocalLift (minpoly ℤ γ).natDegree (minpoly ℤ γ)`. -/
theorem IsSalemTrace.minpoly_int_quadRoot {γ : ℝ} (hγ : γ.IsSalemTrace) :
    minpoly ℤ ((γ + Real.sqrt (γ ^ 2 - 4)) / 2) =
      Polynomial.reciprocalLift (minpoly ℤ γ).natDegree (minpoly ℤ γ) := by
  set β := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  have h1 : 1 < β := hγ.one_lt_quadRoot; have hpos : 0 < β := zero_lt_one.trans h1
  set Q := minpoly ℤ γ; set P := Polynomial.reciprocalLift Q.natDegree Q
  have hQ_mon : Q.Monic := minpoly.monic hγ.isIntegral
  have hP_mon : P.Monic := Polynomial.monic_reciprocalLift hQ_mon rfl
  have hβ_aeval : aeval β P = 0 := hγ.aeval_quadRoot_reciprocalLift
  have hβ_int : IsIntegral ℤ β := ⟨P, hP_mon, hβ_aeval⟩
  obtain ⟨G, hMG⟩ := minpoly.isIntegrallyClosed_dvd hβ_int hβ_aeval
  have hG_mon : G.Monic := (minpoly.monic hβ_int).of_mul_monic_left (hMG ▸ hP_mon)
  have hG_eq_one : G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG_mon (by
    by_contra hG_deg
    have hG_pos : 1 ≤ G.natDegree := Nat.pos_of_ne_zero hG_deg
    obtain ⟨hGc_nd, hGc_cls⟩ := hγ.factor_roots_mem_inv_or_norm_eq_one hG_mon hMG.symm
    set Gc := G.map (Int.castRingHom ℂ); have hGc_ne : Gc ≠ 0 := (hG_mon.map _).ne_zero
    by_cases hinv_mem : (β : ℂ)⁻¹ ∈ Gc.roots
    · set s := Gc.roots.erase (β : ℂ)⁻¹
      have hGc_eq_roots : Gc.roots = (β : ℂ)⁻¹ ::ₘ s := (Multiset.cons_erase hinv_mem).symm
      have hinv_not_s : (β : ℂ)⁻¹ ∉ s := (Multiset.nodup_cons.mp (hGc_eq_roots ▸ hGc_nd)).1
      have hc0_prod : ((G.coeff 0 : ℤ) : ℂ) = (-1 : ℂ) ^ Gc.natDegree * Gc.roots.prod := by
        rw [← eq_intCast (Int.castRingHom ℂ), ← coeff_map (Int.castRingHom ℂ) 0]
        exact (IsAlgClosed.splits Gc).coeff_zero_eq_prod_roots_of_monic (hG_mon.map _)
      have hnorm_c0 : ‖((G.coeff 0 : ℤ) : ℂ)‖ = β⁻¹ := by
        rw [hc0_prod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hGc_eq_roots,
          Multiset.prod_cons, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, norm_multiset_prod_eq_one (fun z hz ↦ (hGc_cls z
            (Multiset.mem_of_mem_erase hz)).resolve_left fun h ↦ hinv_not_s (h ▸ hz)), mul_one]
      have hGc0_unit : IsUnit (G.coeff 0) := by
        have h0 := congrArg (·.coeff 0) hMG
        rw [Polynomial.coeff_zero_reciprocalLift_eq_leadingCoeff rfl, hQ_mon.leadingCoeff,
          mul_coeff_zero] at h0
        exact isUnit_iff_exists_inv'.mpr ⟨(minpoly ℤ β).coeff 0, h0.symm⟩
      rcases Int.isUnit_iff.mp hGc0_unit with hG1 | hG1 <;>
        · rw [hG1] at hnorm_c0; norm_num at hnorm_c0; linarith [h1]
    · have hGc_card : Gc.roots.card = G.natDegree := by
        rw [← (IsAlgClosed.splits Gc).natDegree_eq_card_roots, hG_mon.natDegree_map]
      obtain ⟨z₀, hz₀_Gc⟩ := Multiset.card_pos_iff_exists_mem.mp (hGc_card.symm ▸ hG_pos)
      have hz₀_int : IsIntegral ℤ z₀ := ⟨G, hG_mon, by
        rw [← aeval_def, ← eval_map_intCast]; exact (mem_roots hGc_ne).mp hz₀_Gc⟩
      have hz₀_ne_zero : z₀ ≠ 0 := by
        rintro rfl
        have h0 := congrArg (·.coeff 0) hMG
        rw [Polynomial.coeff_zero_reciprocalLift_eq_leadingCoeff rfl, hQ_mon.leadingCoeff,
          mul_coeff_zero] at h0
        have hev0 := (mem_roots hGc_ne).mp hz₀_Gc
        rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map, eq_intCast] at hev0
        rw [Int.cast_injective (α := ℂ) (hev0.trans Int.cast_zero.symm), mul_zero] at h0
        exact one_ne_zero h0
      have hz₀_fin : IsOfFinOrder z₀ := (hz₀_int.forall_mem_rootSet_minpoly_norm_le_one_iff.mp
        fun w hw ↦ by
          have hw_G : w ∈ Gc.roots := by
            rw [mem_roots hGc_ne, IsRoot.def, eval_map_intCast]
            rw [hz₀_int.rootSet_minpoly_rat_eq] at hw
            exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd hz₀_int
              (by rw [← eval_map_intCast]; exact (mem_roots hGc_ne).mp hz₀_Gc))
              (aeval_eq_zero_of_mem_rootSet hw)
          exact ((hGc_cls w hw_G).resolve_left fun h ↦ hinv_mem (h ▸ hw_G)).le).resolve_left
        hz₀_ne_zero
      obtain ⟨N, hN_pos, hz₀_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hz₀_fin
      have hD_eval_u0 : aeval (z₀ + z₀⁻¹) (Polynomial.dickson 1 (1 : ℤ) N - 2) = 0 := by
        have hdick := Polynomial.dickson_one_one_eval_add_inv z₀ z₀⁻¹
          (mul_inv_cancel₀ hz₀_ne_zero) N
        rw [hz₀_pow, inv_pow, hz₀_pow, inv_one, one_add_one_eq_two] at hdick
        rw [← eval_map_intCast, Polynomial.map_sub, Polynomial.map_dickson, map_one,
          Polynomial.map_ofNat, eval_sub, eval_ofNat, hdick, sub_self]
      have hu₀_min : aeval (z₀ + z₀⁻¹) (minpoly ℚ γ) = 0 := by
        have hz₀_lift : (Polynomial.reciprocalLift Q.natDegree
            (Q.map (Int.castRingHom ℂ))).IsRoot z₀ := by
          rw [← Polynomial.reciprocalLift_map, show Polynomial.reciprocalLift Q.natDegree Q = P
            from rfl, hMG, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul,
            (mem_roots hGc_ne).mp hz₀_Gc, mul_zero]
        rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hγ.isIntegral, aeval_def, eval₂_map,
          RingHom.ext_int ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℂ),
          ← eval_map]
        exact (Polynomial.isRoot_reciprocalLift_iff (hQ_mon.natDegree_map _).le
          hz₀_ne_zero).mp hz₀_lift
      have hdvd_D : minpoly ℚ γ ∣ (Polynomial.dickson 1 (1 : ℤ) N - 2).map (Int.castRingHom ℚ) := by
        rw [minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hγ.isIntegral.tower_top)
          hu₀_min (minpoly.monic hγ.isIntegral.tower_top)]
        exact minpoly.dvd ℚ (z₀ + z₀⁻¹) (by
          rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
          exact hD_eval_u0)
      have hD_gamma : aeval γ (Polynomial.dickson 1 (1 : ℤ) N - 2) = 0 := by
        have hq := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd_D (minpoly.aeval ℚ γ)
        rwa [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap] at hq
      have hβ_pow_eq : β ^ N + (β⁻¹) ^ N = 2 := by
        rw [← hγ.quadRoot_add_inv, ← eval_map_intCast, Polynomial.map_sub,
          Polynomial.map_dickson, map_one, Polynomial.map_ofNat, eval_sub, eval_ofNat,
          Polynomial.dickson_one_one_eval_add_inv β β⁻¹ (mul_inv_cancel₀ hpos.ne') N] at hD_gamma
        linarith
      have h1lt : 1 < β ^ N := one_lt_pow₀ h1 hN_pos.ne'
      have hpos_pow : 0 < β ^ N := zero_lt_one.trans h1lt
      have hsq_pos : 0 < (β ^ N - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1lt.ne')
      rw [inv_pow] at hβ_pow_eq
      linarith [lt_of_mul_lt_mul_right (by rw [add_mul, inv_mul_cancel₀ hpos_pow.ne']; linarith :
        2 * β ^ N < (β ^ N + (β ^ N)⁻¹) * β ^ N) hpos_pow.le])
  rw [hG_eq_one, mul_one] at hMG; exact hMG.symm

/-- For a Salem trace `γ`, the minimal polynomial of `β = (γ + Real.sqrt (γ ^ 2 - 4)) / 2` over `ℤ`
has degree `2 * (minpoly ℤ γ).natDegree`. -/
theorem IsSalemTrace.natDegree_minpoly_int_quadRoot {γ : ℝ} (hγ : γ.IsSalemTrace) :
    (minpoly ℤ ((γ + Real.sqrt (γ ^ 2 - 4)) / 2)).natDegree = 2 * (minpoly ℤ γ).natDegree := by
  rw [hγ.minpoly_int_quadRoot]; exact Polynomial.natDegree_reciprocalLift rfl

/-- For a Salem trace `γ`, `β = (γ + Real.sqrt (γ ^ 2 - 4)) / 2` is a Salem number. -/
theorem IsSalemTrace.isSalem_quadRoot {γ : ℝ} (hγ : γ.IsSalemTrace) :
    ((γ + Real.sqrt (γ ^ 2 - 4)) / 2).IsSalem := by
  set β := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  have h1 : 1 < β := hγ.one_lt_quadRoot; have hpos : 0 < β := zero_lt_one.trans h1
  set Q := minpoly ℤ γ; have hQ_mon : Q.Monic := minpoly.monic hγ.isIntegral
  have hmin_eq : minpoly ℤ β = Polynomial.reciprocalLift Q.natDegree Q := hγ.minpoly_int_quadRoot
  have hβ_int : IsIntegral ℤ β :=
    ⟨Polynomial.reciprocalLift Q.natDegree Q, Polynomial.monic_reciprocalLift hQ_mon rfl, by
      rw [← hmin_eq]; exact minpoly.aeval ℤ β⟩
  have h_root_eqv : ∀ z ∈ (minpoly ℚ β).rootSet ℂ, z = (β : ℂ) ∨ z = (β : ℂ)⁻¹ ∨ ‖z‖ = 1 :=
    fun z hz ↦ hγ.root_class_reciprocalLift (by
      rw [hβ_int.rootSet_minpoly_rat_eq, hmin_eq,
        mem_rootSet_of_ne (Polynomial.monic_reciprocalLift hQ_mon rfl).ne_zero, aeval_def,
        ← eval_map, Polynomial.reciprocalLift_map] at hz; exact hz)
  have h_exists_circle : ∃ γc ∈ (minpoly ℚ β).rootSet ℂ, ‖γc‖ = 1 := by
    set Qc := Q.map (Int.castRingHom ℂ)
    have hQc_nd : Qc.roots.Nodup := Polynomial.nodup_roots hγ.separable_map_complex_minpoly
    have hQc_card : Qc.roots.card = Q.natDegree := by
      rw [← (IsAlgClosed.splits Qc).natDegree_eq_card_roots, hQ_mon.natDegree_map]
    have hγc_mem : (γ : ℂ) ∈ Qc.roots := by
      rw [mem_roots (hQ_mon.map _).ne_zero, IsRoot.def, eval_map_intCast]
      exact (aeval_algebraMap_apply ℂ γ Q).trans (by rw [minpoly.aeval, map_zero])
    have hm2 : 2 ≤ Q.natDegree := by
      have h := hγ.two_le_natDegree; rwa [hγ.isIntegral.natDegree_minpoly_rat_eq] at h
    have hs_pos : 0 < (Qc.roots.erase (γ : ℂ)).card := by
      have hc := congrArg Multiset.card (Multiset.cons_erase hγc_mem)
      rw [Multiset.card_cons, hQc_card] at hc; omega
    obtain ⟨u, hu_s⟩ := Multiset.card_pos_iff_exists_mem.mp hs_pos
    have hu_ne : u ≠ (γ : ℂ) := fun h ↦
      (Multiset.nodup_cons.mp ((Multiset.cons_erase hγc_mem).symm ▸ hQc_nd)).1 (h ▸ hu_s)
    obtain ⟨z, hz_ne, hquad, hz_lift⟩ :=
      (Polynomial.isRoot_iff_exists_isRoot_reciprocalLift (hQ_mon.natDegree_map _).le u).mp
        ((mem_roots (hQ_mon.map _).ne_zero).mp (Multiset.mem_of_mem_erase hu_s))
    have hz_min : z ∈ (minpoly ℚ β).rootSet ℂ := by
      rw [hβ_int.rootSet_minpoly_rat_eq, hmin_eq,
        mem_rootSet_of_ne (Polynomial.monic_reciprocalLift hQ_mon rfl).ne_zero, aeval_def,
        ← eval_map, Polynomial.reciprocalLift_map]
      exact hz_lift
    have hz_add : z + z⁻¹ = u := mul_right_cancel₀ hz_ne (by
      rw [add_mul, inv_mul_cancel₀ hz_ne]; linear_combination hquad)
    have hsum_c : (β : ℂ) + (β : ℂ)⁻¹ = (γ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_add, hγ.quadRoot_add_inv]
    exact ⟨z, hz_min, ((h_root_eqv z hz_min).resolve_left (fun hzb ↦ hu_ne
      (by rw [← hz_add, hzb, hsum_c]))).resolve_left (fun hzbi ↦ hu_ne
        (by rw [← hz_add, hzbi, inv_inv, add_comm, hsum_c]))⟩
  refine ⟨h1, ⟨hβ_int, fun z hz hne ↦ ?_⟩, h_exists_circle⟩
  rcases h_root_eqv z hz with hzb | hzbi | hnorm1
  · exact (hne hzb).elim
  · rw [hzbi, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact (inv_lt_one_of_one_lt₀ h1).le
  · exact hnorm1.le

/-- For a Salem trace `γ`, `Real.salemTracePoly ((γ + Real.sqrt (γ ^ 2 - 4)) / 2) = minpoly ℤ γ`. -/
theorem IsSalemTrace.salemTracePoly_quadRoot {γ : ℝ} (hγ : γ.IsSalemTrace) :
    salemTracePoly ((γ + Real.sqrt (γ ^ 2 - 4)) / 2) = minpoly ℤ γ := by
  rw [salemTracePoly_def, hγ.natDegree_minpoly_int_quadRoot, hγ.minpoly_int_quadRoot,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact Polynomial.reciprocalTrace_reciprocalLift le_rfl

/-- Compatibility conclusions for any Salem number `β` whose trace polynomial equals `T`. -/
theorem IsSalem.spec_of_salemTracePoly_eq {β : ℝ} (hβ : β.IsSalem) {T : ℤ[X]}
    (hT : salemTracePoly β = T) :
    minpoly ℤ β = Polynomial.reciprocalLift T.natDegree T ∧ 2 < β + β⁻¹ ∧
      (minpoly ℤ β).natDegree = 2 * T.natDegree ∧ aeval (β + β⁻¹) T = 0 := by
  refine ⟨?_, hβ.two_lt_add_inv, ?_, ?_⟩
  · rw [← hT, hβ.natDegree_salemTracePoly]; exact hβ.reciprocalLift_salemTracePoly.symm
  · rw [← hT, hβ.natDegree_salemTracePoly]; obtain ⟨m, hm⟩ := hβ.even_natDegree_minpoly_int; omega
  · rw [← hT]; exact hβ.aeval_add_inv_salemTracePoly

/-- **Trace-polynomial criterion for Salem numbers**: a monic irreducible polynomial `T : ℤ[X]`
of degree `≥ 2` that splits over `ℝ` with one root `γ > 2` and all other roots in `(-2, 2)`
corresponds to a unique Salem number `β` with `Real.salemTracePoly β = T`. -/
theorem existsUnique_isSalem_of_tracePoly {T : ℤ[X]} (hmon : T.Monic) (hdeg : 2 ≤ T.natDegree)
    (hirr : Irreducible (T.map (Int.castRingHom ℚ)))
    (hsp : (T.map (Int.castRingHom ℝ)).Splits) {γ : ℝ} (hγ_gt : 2 < γ) (hγ_root : aeval γ T = 0)
    (hothers : ∀ w : ℝ, w ≠ γ → aeval w T = 0 → w ∈ Set.Ioo (-2 : ℝ) 2) :
    ∃! β : ℝ, β.IsSalem ∧ salemTracePoly β = T := by
  have hint_γ : IsIntegral ℤ γ := ⟨T, hmon, hγ_root⟩
  have hmin_γ : minpoly ℤ γ = T := minpoly_int_eq_of_irreducible_rat hmon hirr hγ_root
  have hγ_tr : γ.IsSalemTrace := by
    refine ⟨hγ_gt, hint_γ, by rwa [hint_γ.natDegree_minpoly_rat_eq, hmin_γ], fun z hz hne ↦ ?_⟩
    have hz_Tr : aeval z (T.map (Int.castRingHom ℝ)) = 0 := by
      rw [hint_γ.rootSet_minpoly_rat_eq, hmin_γ] at hz
      have hev := aeval_eq_zero_of_mem_rootSet hz
      rw [aeval_def, eval₂_map]
      simpa [aeval_def, RingHom.ext_int ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ))
        (algebraMap ℤ ℂ)] using hev
    have hz_mem_c : z ∈ ((T.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).roots := by
      rw [mem_roots ((hmon.map _).map _).ne_zero, IsRoot.def, eval_map_algebraMap]; exact hz_Tr
    rw [hsp.roots_map_of_injective (algebraMap ℝ ℂ).injective, Multiset.mem_map] at hz_mem_c
    obtain ⟨w, hw, rfl⟩ := hz_mem_c
    have hw_root : aeval w T = 0 := by
      simpa [aeval_def, eval_map] using (mem_roots (hmon.map _).ne_zero).mp hw
    simpa using hothers w (fun h ↦ hne (congrArg Complex.ofReal h)) hw_root
  set β := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  refine ⟨β, ⟨hγ_tr.isSalem_quadRoot, hγ_tr.salemTracePoly_quadRoot.trans hmin_γ⟩, ?_⟩
  rintro β' ⟨hβ', hT'⟩
  have hadd_root : aeval (β' + β'⁻¹) T = 0 := hT' ▸ hβ'.aeval_add_inv_salemTracePoly
  have hadd_eq : β' + β'⁻¹ = γ := by
    by_contra hne; linarith [hβ'.two_lt_add_inv, (hothers (β' + β'⁻¹) hne hadd_root).2]
  have hpos : 0 < β := zero_lt_one.trans hγ_tr.one_lt_quadRoot
  have hfact : (β' - β) * (β' - β⁻¹) = 0 := by
    have h1 : β' ^ 2 - γ * β' + 1 = 0 := by
      rw [← hadd_eq]
      calc β' ^ 2 - (β' + β'⁻¹) * β' + 1
          = β' ^ 2 - (β' ^ 2 + β'⁻¹ * β') + 1 := by rw [add_mul, sq]
        _ = 0 := by rw [inv_mul_cancel₀ hβ'.pos.ne']; ring
    calc (β' - β) * (β' - β⁻¹) = β' ^ 2 - (β + β⁻¹) * β' + β * β⁻¹ := by ring
      _ = β' ^ 2 - γ * β' + 1 := by rw [hγ_tr.quadRoot_add_inv, mul_inv_cancel₀ hpos.ne']
      _ = 0 := h1
  rcases mul_eq_zero.mp hfact with h_eq | h_inv
  · exact sub_eq_zero.mp h_eq
  · exfalso
    linarith [sub_eq_zero.mp h_inv, inv_lt_one_of_one_lt₀ hγ_tr.one_lt_quadRoot, hβ'.one_lt]

/-- Concrete positive witness: `salemY1 = 2 + Real.sqrt 2` is a Salem trace. -/
theorem isSalemTrace_salemY1 : salemY1.IsSalemTrace := by
  have hadd : salemBeta1 + salemBeta1⁻¹ = salemY1 := by
    rw [← salemBeta2_eq_inv, _root_.salemBeta1_def, _root_.salemBeta2_def]; ring
  exact hadd ▸ isSalem_salemBeta1.isSalemTrace_add_inv

/-- Concrete negative witness: `3 : ℝ` is not a Salem trace (its rational degree is `1 < 2`). -/
theorem not_isSalemTrace_three : ¬ (3 : ℝ).IsSalemTrace := fun h ↦ by
  have hdeg : (minpoly ℚ (3 : ℝ)).natDegree = 1 := by
    rw [show (3 : ℝ) = algebraMap ℚ ℝ 3 by norm_num, minpoly.eq_X_sub_C, natDegree_X_sub_C]
  have := h.two_le_natDegree; omega

/-- Concrete negative witness: `(1 + Real.sqrt 29) / 2` is a quadratic algebraic integer greater
than `2`, yet its conjugate `(1 - Real.sqrt 29) / 2 < -2`, so it is not a Salem trace. -/
theorem not_isSalemTrace_one_add_sqrt_29_div_two :
    ¬ ((1 + Real.sqrt 29) / 2).IsSalemTrace := by
  intro h
  set γ : ℝ := (1 + Real.sqrt 29) / 2; set γ' : ℝ := (1 - Real.sqrt 29) / 2
  set Q : ℤ[X] := X ^ 2 - X - 7
  have hQ_mon : Q.Monic := by dsimp [Q]; monicity!
  have hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)) := by
    rw [← hQ_mon.irreducible_int_iff_map_rat, hQ_mon.irreducible_quadratic_int_iff (by
      dsimp [Q]; compute_degree!)]
    intro r _ hev
    have hev' : r ^ 2 - r - 7 = 0 := by simpa [Q] using hev
    have hcases : r ≤ -3 ∨ r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r := by omega
    rcases hcases with hr | rfl | rfl | rfl | rfl | rfl | rfl | hr <;> nlinarith
  have hsq29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hγ_root : aeval γ Q = 0 := by
    simp only [Q, map_sub, map_pow, aeval_X, map_ofNat]; dsimp [γ]; linear_combination hsq29 / 4
  have hγ'_root : aeval γ' Q = 0 := by
    simp only [Q, map_sub, map_pow, aeval_X, map_ofNat]; dsimp [γ']; linear_combination hsq29 / 4
  have hγ'_mem : (γ' : ℂ) ∈ (minpoly ℚ γ).rootSet ℂ := by
    rw [h.isIntegral.rootSet_minpoly_rat_eq,
      minpoly_int_eq_of_irreducible_rat hQ_mon hQ_irr hγ_root, mem_rootSet_of_ne hQ_mon.ne_zero]
    exact (aeval_algebraMap_apply ℂ γ' Q).trans (by rw [hγ'_root, map_zero])
  have h5_lt : 5 < Real.sqrt 29 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hIoo := (h.2.2.2 (γ' : ℂ) hγ'_mem (fun heq ↦ by
    have := Complex.ofReal_injective heq; dsimp [γ, γ'] at this; linarith)).2
  rw [Complex.ofReal_re] at hIoo; dsimp [γ'] at hIoo; linarith [hIoo.1, h5_lt]

end SalemTraceCorrespondence

end Real

namespace Polynomial

/-- If a nonzero real polynomial `p : ℝ[X]` admits a finite set `s : Finset ℝ` of roots of
cardinality `p.natDegree`, then `p` splits over `ℝ`, `p` is separable, and every complex root of
`p` is the cast of an element of `s`. -/
theorem splits_real_and_separable_of_card_roots {p : ℝ[X]} (hp : p ≠ 0) {s : Finset ℝ}
    (hroots : ∀ x ∈ s, p.IsRoot x) (hcard : s.card = p.natDegree) :
    p.Splits ∧ p.Separable ∧ ∀ z : ℂ, aeval z p = 0 → z ∈ ((↑· : ℝ → ℂ) '' (s : Set ℝ)) := by
  have hsub : s ⊆ p.roots.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroots x hx))
  have hle1 : p.natDegree ≤ p.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hle3 : p.roots.card ≤ p.natDegree := card_roots' p
  have hsp : p.Splits := splits_iff_card_roots.mpr (le_antisymm hle3 (hle1.trans hle2))
  have hsep : p.Separable := (nodup_roots_iff_of_splits hp hsp).mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp (le_antisymm hle2 (hle3.trans hle1)))
  have hs_eq : s = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle2.trans hle3)
  refine ⟨hsp, hsep, fun z hz ↦ ?_⟩
  have hz_mem : z ∈ (p.map (algebraMap ℝ ℂ)).roots := by
    rwa [mem_roots ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hp),
      IsRoot.def, eval_map_algebraMap]
  rw [hsp.roots_map_of_injective (algebraMap ℝ ℂ).injective, Multiset.mem_map] at hz_mem
  obtain ⟨x, hx, rfl⟩ := hz_mem
  exact ⟨x, hs_eq ▸ Multiset.mem_toFinset.mpr hx, rfl⟩

end Polynomial
