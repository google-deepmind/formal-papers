module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import TauCeti.FieldTheory.Minpoly

import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.Minpoly.TorsionFree
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands

/-!
# Minimal Polynomials of Units, Inverses, Reciprocal Elements, and Affine Shifts

This module develops minimal-polynomial formulas for multiplicative inverses of units and nonzero
division-ring elements, reciprocal and self-reciprocal minimal polynomial characterizations,
odd-degree domain rigidity, and unconditional root-scaling and affine-shift formulas over fields.

## Main declarations

* `minpoly.isIntegral_inv_units_of_isUnit_coeff_zero`,
  `minpoly.natDegree_inv_units_of_isUnit_coeff_zero`: integrality and degree invariance of unit
  inverses over arbitrary commutative rings when `(minpoly R (u : A)).coeff 0` is a unit.
* `minpoly.inv_units_of_linearIndependent`, `minpoly.inv_units_of_isIntegrallyClosed`,
  `minpoly.inv_units`, `minpoly.inv_of_ne_zero`: explicit reversal formulas for minimal polynomials
  of unit and division-ring inverses across free power bases, torsion-free algebras over integrally
  closed domains, and arbitrary algebras over fields.
* `minpoly.inv_units_eq_self_iff`, `minpoly.isSelfReciprocal_units_iff`,
  `minpoly.eq_X_add_one_of_isSelfReciprocal_of_odd`,
  `minpoly.units_eq_neg_one_of_isSelfReciprocal_of_odd`: reciprocal and self-reciprocal minimal
  polynomial criteria and odd-degree domain rigidity.
* `minpoly.isIntegral_smul_iff`, `minpoly.smul`, `minpoly.smul_add_algebraMap`: unconditional
  root-scaling and affine-shift minimal polynomial formulas over fields.
* `minpoly.adjoinRoot_X_sq_add_one_selfReciprocal_rat`,
  `minpoly.adjoinRoot_X_sq_sub_two_not_selfReciprocal_rat`: concrete `ℚ`-algebra witnesses over
  `AdjoinRoot` separating self-reciprocal and non-self-reciprocal unit minimal polynomials.
-/

@[expose] public section

open Polynomial nonZeroDivisors

namespace minpoly

section UnitsCommRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma reverse_natDegree_of_isUnit_coeff_zero {p : R[X]} (hc : IsUnit (p.coeff 0)) :
    p.reverse.natDegree = p.natDegree := by
  nontriviality R
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hc.ne_zero), Nat.sub_zero]

private lemma reverse_leadingCoeff_of_isUnit_coeff_zero {p : R[X]} (hc : IsUnit (p.coeff 0)) :
    p.reverse.leadingCoeff = p.coeff 0 := by
  rw [leadingCoeff, reverse_natDegree_of_isUnit_coeff_zero hc, reverse, coeff_reflect_self]

/-- When `(minpoly R (u : A)).coeff 0` is a unit in `R`, normalizing `(minpoly R (u : A)).reverse`
by `C (Ring.inverse ((minpoly R (u : A)).coeff 0))` produces a monic polynomial. -/
theorem monic_C_ringInverse_mul_reverse {u : Aˣ}
    (hc : IsUnit ((minpoly R (u : A)).coeff 0)) :
    (C (Ring.inverse ((minpoly R (u : A)).coeff 0)) * (minpoly R (u : A)).reverse).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [reverse_leadingCoeff_of_isUnit_coeff_zero hc, Ring.inverse_mul_cancel _ hc])

/-- For every unit `u : Aˣ`, the reversal `(minpoly R (u : A)).reverse` vanishes at `(↑u⁻¹ : A)`. -/
theorem aeval_inv_units_reverse_eq_zero (u : Aˣ) :
    Polynomial.aeval (↑u⁻¹ : A) (minpoly R (u : A)).reverse = 0 := by
  let : Invertible (u : A) := u.invertible
  have hmul := (minpoly R (u : A)).eval₂_reverse_mul_pow' (algebraMap R A) (u : A)
  have hinv : (⅟(u : A) : A) = (↑u⁻¹ : A) := rfl
  rw [hinv, ← aeval_def, ← aeval_def, minpoly.aeval R (u : A)] at hmul
  exact (u.isUnit.pow (minpoly R (u : A)).natDegree).mul_left_eq_zero.mp hmul

/-- Over any commutative ring `R`, if `u : Aˣ` is a unit in an `R`-algebra `A` such that
`(minpoly R (u : A)).coeff 0` is a unit in `R`, then `(↑u⁻¹ : A)` is integral over `R`. -/
theorem isIntegral_inv_units_of_isUnit_coeff_zero {u : Aˣ}
    (hc : IsUnit ((minpoly R (u : A)).coeff 0)) :
    IsIntegral R (↑u⁻¹ : A) := by
  refine ⟨_, monic_C_ringInverse_mul_reverse hc, ?_⟩
  rw [← aeval_def, map_mul, aeval_inv_units_reverse_eq_zero, mul_zero]

/-- Over any commutative ring `R` and any (possibly noncommutative) `R`-algebra `A`, if `u : Aˣ`
is integral over `R` and `(minpoly R (u : A)).coeff 0` is a unit in `R`, then
`(minpoly R (↑u⁻¹ : A)).natDegree = (minpoly R (u : A)).natDegree`. -/
theorem natDegree_inv_units_of_isUnit_coeff_zero {u : Aˣ}
    (hu : IsIntegral R (u : A)) (hc : IsUnit ((minpoly R (u : A)).coeff 0)) :
    (minpoly R (↑u⁻¹ : A)).natDegree = (minpoly R (u : A)).natDegree := by
  nontriviality R
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [minpoly.subsingleton, minpoly.subsingleton]
  set f := minpoly R (u : A)
  set c₀ := f.coeff 0
  set g := C (Ring.inverse c₀) * f.reverse
  let : Invertible (↑u⁻¹ : A) := u⁻¹.invertible
  have hf_mon : f.Monic := minpoly.monic hu
  have hg_mon : g.Monic := monic_C_ringInverse_mul_reverse hc
  have hg_deg : g.natDegree = f.natDegree :=
    (natDegree_C_mul_of_isUnit hc.ringInverse _).trans (reverse_natDegree_of_isUnit_coeff_zero hc)
  have haeval_g : Polynomial.aeval (↑u⁻¹ : A) g = 0 := by
    rw [map_mul, aeval_inv_units_reverse_eq_zero, mul_zero]
  set q := minpoly R (↑u⁻¹ : A)
  have hq_mon : q.Monic := minpoly.monic (isIntegral_inv_units_of_isUnit_coeff_zero hc)
  have hq_nat_le : q.natDegree ≤ f.natDegree := by
    rw [← hg_deg]; exact natDegree_le_natDegree (minpoly.min R (↑u⁻¹ : A) hg_mon haeval_g)
  by_contra hne
  have hm_lt : q.natDegree < f.natDegree := lt_of_le_of_ne hq_nat_le hne
  set q_tilde := q.reflect q.natDegree
  have hqt_deg : q_tilde.natDegree ≤ q.natDegree := natDegree_reflect_le_of_natDegree_le le_rfl
  have hqt_zero : q_tilde.coeff 0 = 1 := by
    rw [coeff_reflect, revAt_zero, ← leadingCoeff, hq_mon.leadingCoeff]
  have hqt_eval : Polynomial.aeval (u : A) q_tilde = 0 := by
    have hmul := q.eval₂_reflect_mul_pow' (algebraMap R A) (↑u⁻¹ : A) le_rfl
    have hinv : (⅟(↑u⁻¹ : A) : A) = (u : A) := by rw [invOf_units, inv_inv]
    rw [hinv, ← aeval_def, ← aeval_def, minpoly.aeval R (↑u⁻¹ : A)] at hmul
    exact (u⁻¹.isUnit.pow q.natDegree).mul_left_eq_zero.mp hmul
  set w := f - C c₀ * q_tilde
  have hcqt_lt : (C c₀ * q_tilde).degree < f.degree := by
    rw [degree_eq_natDegree hf_mon.ne_zero]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((natDegree_C_mul_le c₀ q_tilde).trans_lt (hqt_deg.trans_lt hm_lt)))
  have hw_mon : w.Monic := hf_mon.sub_of_left hcqt_lt
  have hw_deg : w.degree = f.degree := degree_sub_eq_left_of_degree_lt hcqt_lt
  have hw_divX : divX w * X = w := by simpa [w, c₀, hqt_zero] using divX_mul_X_add w
  have hdivX_mon : (divX w).Monic := monic_X.of_mul_monic_right (by rwa [hw_divX])
  have hw_eval : Polynomial.aeval (u : A) w = 0 := by
    rw [map_sub, minpoly.aeval R (u : A), map_mul, hqt_eval, mul_zero, sub_zero]
  have hdivX_eval : Polynomial.aeval (u : A) (divX w) = 0 := by
    rw [← hw_divX, map_mul, aeval_X] at hw_eval
    exact u.isUnit.mul_left_eq_zero.mp hw_eval
  exact (hw_deg ▸ degree_divX_lt hw_mon.ne_zero).not_ge (minpoly.min R (u : A) hdivX_mon hdivX_eval)

/-- Over any commutative ring `R` and any (possibly noncommutative) `R`-algebra `A`, if `u : Aˣ`
has invertible constant minimal-polynomial term `(minpoly R (u : A)).coeff 0` and its powers below
`(minpoly R (u : A)).natDegree` are `R`-linearly independent, then
`minpoly R (↑u⁻¹ : A)` equals
`C (Ring.inverse ((minpoly R (u : A)).coeff 0)) * (minpoly R (u : A)).reverse`. -/
theorem inv_units_of_linearIndependent {u : Aˣ}
    (hc : IsUnit ((minpoly R (u : A)).coeff 0))
    (hind : LinearIndependent R (fun i : Fin (minpoly R (u : A)).natDegree ↦ (u : A) ^ (i : ℕ))) :
    minpoly R (↑u⁻¹ : A) =
      C (Ring.inverse ((minpoly R (u : A)).coeff 0)) * (minpoly R (u : A)).reverse := by
  nontriviality R
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [minpoly.subsingleton, minpoly.subsingleton, ← C_1, reverse_C, C_1,
      AddMonoidAlgebra.coeff_one_zero, Ring.inverse_one, C_1, mul_one]
  set f := minpoly R (u : A)
  set d := f.natDegree
  set g := C (Ring.inverse (f.coeff 0)) * f.reverse
  have hg_mon : g.Monic := monic_C_ringInverse_mul_reverse hc
  have hg_nat : g.natDegree = d :=
    (natDegree_C_mul_of_isUnit hc.ringInverse _).trans (reverse_natDegree_of_isUnit_coeff_zero hc)
  have hg_deg : g.degree = d := by rw [degree_eq_natDegree hg_mon.ne_zero, hg_nat]
  have hg_eval : g.aeval (↑u⁻¹ : A) = 0 := by
    rw [map_mul, aeval_inv_units_reverse_eq_zero, mul_zero]
  have hind_inv : LinearIndependent R (fun i : Fin d ↦ (↑u⁻¹ : A) ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro coeff hsum i
    have hmul : (∑ j : Fin d, coeff j • (↑u⁻¹ : A) ^ (j : ℕ)) * (u : A) ^ (d - 1) = 0 := by
      rw [hsum, zero_mul]
    rw [Finset.sum_mul] at hmul
    have hterm : ∀ j : Fin d,
        coeff j • (↑u⁻¹ : A) ^ (j : ℕ) * (u : A) ^ (d - 1) =
          coeff j • (u : A) ^ ((Fin.rev j : Fin d) : ℕ) := by
      intro j
      rw [smul_mul_assoc]
      congr 1
      have hsub : d - 1 = (j : ℕ) + (Fin.rev j : ℕ) := by rw [Fin.val_rev]; omega
      rw [hsub, pow_add, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, one_mul]
    simp_rw [hterm] at hmul
    have hrev_sum : ∑ k : Fin d, coeff (Fin.rev k) • (u : A) ^ (k : ℕ) = 0 := by
      rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin d ↦ coeff (Fin.rev k) • (u : A) ^ (k : ℕ))]
      simpa [Fin.revPerm_apply, Fin.rev_rev] using hmul
    simpa [Fin.rev_rev] using hind (fun k ↦ coeff (Fin.rev k)) hrev_sum (Fin.rev i)
  exact minpoly.eq_of_linearIndependent R (↑u⁻¹ : A) hg_mon hg_eval d hg_deg hind_inv

end UnitsCommRing

section UnitsIntegrallyClosed

/-- Over an integrally closed domain `R`, for any `R`-torsion-free commutative `R`-algebra `A`
(possibly having zero divisors or nilpotents) and any integral unit `u : Aˣ` whose minimal
polynomial has invertible constant term in `R`,
`minpoly R (↑u⁻¹ : A)` equals
`C (Ring.inverse ((minpoly R (u : A)).coeff 0)) * (minpoly R (u : A)).reverse`. -/
theorem inv_units_of_isIntegrallyClosed {R A : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing A] [Algebra R A] [Module.IsTorsionFree R A] {u : Aˣ}
    (hu : IsIntegral R (u : A)) (hc : IsUnit ((minpoly R (u : A)).coeff 0)) :
    minpoly R (↑u⁻¹ : A) =
      C (Ring.inverse ((minpoly R (u : A)).coeff 0)) * (minpoly R (u : A)).reverse := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [minpoly.subsingleton, minpoly.subsingleton, ← C_1, reverse_C, C_1,
      AddMonoidAlgebra.coeff_one_zero, Ring.inverse_one, C_1, mul_one]
  set f := minpoly R (u : A)
  set g := C (Ring.inverse (f.coeff 0)) * f.reverse
  have hg_mon : g.Monic := monic_C_ringInverse_mul_reverse hc
  have hg_nat : g.natDegree = f.natDegree :=
    (natDegree_C_mul_of_isUnit hc.ringInverse _).trans (reverse_natDegree_of_isUnit_coeff_zero hc)
  have hg_eval : Polynomial.aeval (↑u⁻¹ : A) g = 0 := by
    rw [map_mul, aeval_inv_units_reverse_eq_zero, mul_zero]
  have hu_inv : IsIntegral R (↑u⁻¹ : A) := isIntegral_inv_units_of_isUnit_coeff_zero hc
  have hdvd : minpoly R (↑u⁻¹ : A) ∣ g :=
    (TauCeti.minpoly.isIntegrallyClosed_dvd_iff_of_isTorsionFree hu_inv).mpr hg_eval
  have hdeg_eq : (minpoly R (↑u⁻¹ : A)).natDegree = f.natDegree :=
    natDegree_inv_units_of_isUnit_coeff_zero hu hc
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hu_inv) hg_mon hdvd
    (hg_nat.trans_le hdeg_eq.symm.le)).symm

end UnitsIntegrallyClosed

section UnitsField

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Over a field `K`, for any unit `u : Aˣ` in a (possibly noncommutative or subsingleton)
`K`-algebra `A` that is integral over `K`, `(minpoly K (u : A)).coeff 0` is a unit in `K`. -/
theorem isUnit_coeff_zero_units {u : Aˣ} (hu : IsIntegral K (u : A)) :
    IsUnit ((minpoly K (u : A)).coeff 0) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [minpoly.subsingleton, AddMonoidAlgebra.coeff_one_zero]; exact isUnit_one
  · exact (minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors hu u.isUnit.mem_nonZeroDivisors).isUnit

/-- Over a field `K`, the inverse of an integral unit `u : Aˣ` in any `K`-algebra `A` is integral
over `K`. -/
theorem isIntegral_inv_units {u : Aˣ} (hu : IsIntegral K (u : A)) :
    IsIntegral K (↑u⁻¹ : A) :=
  isIntegral_inv_units_of_isUnit_coeff_zero (isUnit_coeff_zero_units hu)

/-- Over a field `K`, for any integral unit `u : Aˣ` in a (possibly noncommutative) `K`-algebra
`A`, `minpoly K (↑u⁻¹ : A) = C ((minpoly K (u : A)).coeff 0)⁻¹ * (minpoly K (u : A)).reverse`. -/
theorem inv_units {u : Aˣ} (hu : IsIntegral K (u : A)) :
    minpoly K (↑u⁻¹ : A) =
      C ((minpoly K (u : A)).coeff 0)⁻¹ * (minpoly K (u : A)).reverse := by
  set f := minpoly K (u : A)
  have hc : IsUnit (f.coeff 0) := isUnit_coeff_zero_units hu
  have hg_mon : (C (f.coeff 0)⁻¹ * f.reverse).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one
      (by rw [reverse_leadingCoeff_of_isUnit_coeff_zero hc, inv_mul_cancel₀ hc.ne_zero])
  have hg_deg : (C (f.coeff 0)⁻¹ * f.reverse).natDegree = f.natDegree :=
    (natDegree_C_mul (inv_ne_zero hc.ne_zero)).trans (reverse_natDegree_of_isUnit_coeff_zero hc)
  have haeval_g : Polynomial.aeval (↑u⁻¹ : A) (C (f.coeff 0)⁻¹ * f.reverse) = 0 := by
    rw [map_mul, aeval_inv_units_reverse_eq_zero, mul_zero]
  have hdeg_eq : (minpoly K (↑u⁻¹ : A)).natDegree = f.natDegree :=
    natDegree_inv_units_of_isUnit_coeff_zero hu hc
  symm
  refine minpoly.unique_of_degree_le_degree_minpoly K (↑u⁻¹ : A) hg_mon haeval_g ?_
  exact degree_le_natDegree.trans
    (by rw [hg_deg, ← hdeg_eq, degree_eq_natDegree (minpoly.ne_zero (isIntegral_inv_units hu))])

/-- In any `K`-algebra `A` over a field `K`, the inverse of a unit `u : Aˣ` is integral over `K` if
and only if `u` is integral over `K`. -/
@[simp, grind =]
theorem isIntegral_inv_units_iff {u : Aˣ} :
    IsIntegral K (↑u⁻¹ : A) ↔ IsIntegral K (u : A) :=
  ⟨fun h ↦ by simpa using isIntegral_inv_units h, isIntegral_inv_units⟩

/-- Unconditional minimal-polynomial degree invariance under inversion for units `u : Aˣ` in any
`K`-algebra `A` over a field `K`. -/
@[simp, grind =]
theorem natDegree_inv_units (u : Aˣ) :
    (minpoly K (↑u⁻¹ : A)).natDegree = (minpoly K (u : A)).natDegree := by
  by_cases hu : IsIntegral K (u : A)
  · exact natDegree_inv_units_of_isUnit_coeff_zero hu (isUnit_coeff_zero_units hu)
  · rw [minpoly.eq_zero hu, minpoly.eq_zero (isIntegral_inv_units_iff.not.mpr hu)]

end UnitsField

section DivisionRing

variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]

/-- In a division `K`-algebra `D`, for every nonzero `x : D` integral over `K`,
`minpoly K x⁻¹ = C ((minpoly K x).coeff 0)⁻¹ * (minpoly K x).reverse`. -/
theorem inv_of_ne_zero {x : D} (hx : x ≠ 0) (hint : IsIntegral K x) :
    minpoly K x⁻¹ = C ((minpoly K x).coeff 0)⁻¹ * (minpoly K x).reverse := by
  simpa using inv_units (u := Units.mk0 x hx) hint

/-- In any division `K`-algebra `D` over a field `K`, `x⁻¹` is integral over `K` if and only if
`x` is integral over `K`. -/
@[simp, grind =]
theorem isIntegral_inv_iff {x : D} : IsIntegral K x⁻¹ ↔ IsIntegral K x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simpa using isIntegral_inv_units_iff (K := K) (u := Units.mk0 x hx)

/-- Unconditional minimal-polynomial degree invariance under inversion in any division `K`-algebra
`D` (extending `TauCeti.minpoly.natDegree_inv` from commutative fields to arbitrary division
algebras). -/
@[simp, grind =]
theorem natDegree_inv_divisionRing (x : D) :
    (minpoly K x⁻¹).natDegree = (minpoly K x).natDegree := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simpa using natDegree_inv_units (K := K) (Units.mk0 x hx)

end DivisionRing

section SelfReciprocal

/-- In any `K`-algebra `A` over a field `K`, an integral unit `u : Aˣ` shares the same minimal
polynomial as `u⁻¹` if and only if
`(minpoly K (u : A)).reverse = C ((minpoly K (u : A)).coeff 0) * minpoly K (u : A)`. -/
theorem inv_units_eq_self_iff {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {u : Aˣ} (hu : IsIntegral K (u : A)) :
    minpoly K (↑u⁻¹ : A) = minpoly K (u : A) ↔
      (minpoly K (u : A)).reverse = C ((minpoly K (u : A)).coeff 0) * minpoly K (u : A) := by
  have hc0 : (minpoly K (u : A)).coeff 0 ≠ 0 := (isUnit_coeff_zero_units hu).ne_zero
  rw [inv_units hu]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (minpoly K (u : A)).reverse
        = C ((minpoly K (u : A)).coeff 0) *
            (C ((minpoly K (u : A)).coeff 0)⁻¹ * (minpoly K (u : A)).reverse) := by
          rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
      _ = C ((minpoly K (u : A)).coeff 0) * minpoly K (u : A) := by rw [h]
  · rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]

/-- In any `K`-algebra `A` over a field `K`, the minimal polynomial of an integral unit `u : Aˣ`
satisfies `Polynomial.IsSelfReciprocal` if and only if `minpoly K (↑u⁻¹ : A) = minpoly K (u : A)`
and `(minpoly K (u : A)).coeff 0 = 1`. -/
theorem isSelfReciprocal_units_iff {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {u : Aˣ} (hu : IsIntegral K (u : A)) :
    (minpoly K (u : A)).IsSelfReciprocal ↔
      minpoly K (↑u⁻¹ : A) = minpoly K (u : A) ∧ (minpoly K (u : A)).coeff 0 = 1 := by
  rw [isSelfReciprocal_iff, inv_units_eq_self_iff hu]
  refine ⟨fun h ↦ ?_, fun ⟨hrev, hc⟩ ↦ by rw [hrev, hc, C_1, one_mul]⟩
  have hc : (minpoly K (u : A)).coeff 0 = 1 := by
    have h0 := (isSelfReciprocal_iff.mpr h).coeff_zero_eq_leadingCoeff
    rwa [(minpoly.monic hu).leadingCoeff] at h0
  exact ⟨by rw [h, hc, C_1, one_mul], hc⟩

/-- Odd-degree domain rigidity for self-reciprocal minimal polynomials: over a field `K` and a
domain `K`-algebra `A`, if an integral unit `u : Aˣ` has self-reciprocal minimal polynomial of odd
degree, then `minpoly K (u : A) = X + 1`. -/
theorem eq_X_add_one_of_isSelfReciprocal_of_odd {K A : Type*} [Field K] [Ring A] [IsDomain A]
    [Algebra K A] {u : Aˣ} (hu : IsIntegral K (u : A))
    (hsr : (minpoly K (u : A)).IsSelfReciprocal) (hodd : Odd (minpoly K (u : A)).natDegree) :
    minpoly K (u : A) = X + 1 := by
  have hdvd : X + 1 ∣ minpoly K (u : A) := hsr.X_add_one_dvd_of_odd hodd
  have hirr : Irreducible (minpoly K (u : A)) := minpoly.irreducible hu
  have hX1_eq : (X + 1 : K[X]) = X - C (-1) := by simp [sub_eq_add_neg]
  have hX1_mon : (X + 1 : K[X]).Monic := hX1_eq ▸ monic_X_sub_C (-1)
  have hX1_irr : Irreducible (X + 1 : K[X]) := hX1_eq ▸ irreducible_X_sub_C (-1)
  exact (eq_of_monic_of_associated hX1_mon (minpoly.monic hu)
    (associated_of_dvd_dvd hdvd (hX1_irr.dvd_symm hirr hdvd))).symm

/-- Odd-degree domain rigidity for reciprocal units: over a field `K` and a domain `K`-algebra `A`,
any integral unit `u : Aˣ` whose minimal polynomial is self-reciprocal of odd degree equals `-1`. -/
theorem units_eq_neg_one_of_isSelfReciprocal_of_odd {K A : Type*} [Field K] [Ring A] [IsDomain A]
    [Algebra K A] {u : Aˣ} (hu : IsIntegral K (u : A))
    (hsr : (minpoly K (u : A)).IsSelfReciprocal) (hodd : Odd (minpoly K (u : A)).natDegree) :
    (u : A) = -1 := by
  have hmin := eq_X_add_one_of_isSelfReciprocal_of_odd hu hsr hodd
  have haev := minpoly.aeval K (u : A)
  rw [hmin, map_add, aeval_X, map_one] at haev
  exact eq_neg_of_add_eq_zero_left haev

end SelfReciprocal

section SmulAndShift

/-- Over a field `K`, scaling `x : A` by a nonzero scalar `c : K` preserves and reflects
integrality over `K`. -/
theorem isIntegral_smul_iff {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {c : K} (hc : c ≠ 0) {x : A} :
    IsIntegral K (c • x) ↔ IsIntegral K x :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Unconditional minimal polynomial of a nonzero scalar multiple `c • x` in any (possibly
noncommutative) `K`-algebra `A` over a field `K`: `minpoly K (c • x) = (minpoly K x).scaleRoots c`
(both sides equal `0` when `x` is not integral over `K`). -/
theorem smul {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {c : K} (hc : c ≠ 0) (x : A) :
    minpoly K (c • x) = (minpoly K x).scaleRoots c := by
  by_cases hx : IsIntegral K x
  · exact TauCeti.minpoly.isIntegrallyClosed_smul_of_isTorsionFree hc hx
  · rw [minpoly.eq_zero hx, minpoly.eq_zero ((isIntegral_smul_iff hc).not.mpr hx), zero_scaleRoots]

/-- Unconditional minimal polynomial of an affine shift `c • x + algebraMap K A d` (`c ≠ 0`) in any
commutative `K`-algebra `A` over a field `K`. -/
theorem smul_add_algebraMap {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {c : K} (hc : c ≠ 0) (d : K) (x : A) :
    minpoly K (c • x + algebraMap K A d) = ((minpoly K x).scaleRoots c).comp (X - C d) := by
  rw [minpoly.add_algebraMap, minpoly.smul hc]

end SmulAndShift


section Witnesses

/-- Non-vacuity witness in `AdjoinRoot (X ^ 2 + 1 : ℚ[X])`: the adjoined root `i` is a unit of
degree `2` over `ℚ` whose minimal polynomial `X ^ 2 + 1` is self-reciprocal and coincides with the
minimal polynomial of `i⁻¹`. -/
theorem adjoinRoot_X_sq_add_one_selfReciprocal_rat :
    let p : ℚ[X] := X ^ 2 + 1
    ∃ u : (AdjoinRoot p)ˣ,
      (u : AdjoinRoot p) = AdjoinRoot.root p ∧
      IsIntegral ℚ (u : AdjoinRoot p) ∧
      (minpoly ℚ (u : AdjoinRoot p)).natDegree = 2 ∧
      (minpoly ℚ (u : AdjoinRoot p)).IsSelfReciprocal ∧
      minpoly ℚ (↑u⁻¹ : AdjoinRoot p) = minpoly ℚ (u : AdjoinRoot p) := by
  dsimp only
  let _ : Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) := ⟨Polynomial.irreducible_X_sq_add_one ℚ⟩
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by rw [← C_1]; exact monic_X_pow_add_C 1 two_ne_zero
  have hmin : minpoly ℚ (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) = X ^ 2 + 1 := by
    rw [AdjoinRoot.minpoly_root hmon.ne_zero, hmon.leadingCoeff, inv_one, C_1, mul_one]
  have hroot_sq :
      AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) * (-AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) = 1 := by
    have hev := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℚ[X])
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at hev
    have hsq_eq : AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hev
    rw [mul_neg, ← sq, hsq_eq, neg_neg]
  let u : (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))ˣ :=
    ⟨AdjoinRoot.root _, -AdjoinRoot.root _, hroot_sq, by rw [mul_comm]; exact hroot_sq⟩
  have hu_int : IsIntegral ℚ (u : AdjoinRoot (X ^ 2 + 1 : ℚ[X])) :=
    ⟨X ^ 2 + 1, hmon, AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℚ[X])⟩
  have hsr : (X ^ 2 + 1 : ℚ[X]).IsSelfReciprocal := by
    have hd : (X ^ 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow 2
    have hXrev : (X ^ 2 : ℚ[X]).reverse = 1 := by
      rw [← one_mul (X ^ 2), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
    rw [isSelfReciprocal_iff, ← C_1, reverse_add_C, hd, hXrev, C_1, one_mul, add_comm]
  have hu_sr : (minpoly ℚ (u : AdjoinRoot (X ^ 2 + 1 : ℚ[X]))).IsSelfReciprocal := by
    change (minpoly ℚ (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]))).IsSelfReciprocal
    rwa [hmin]
  refine ⟨u, rfl, hu_int, ?_, hu_sr, ((isSelfReciprocal_units_iff hu_int).mp hu_sr).1⟩
  change (minpoly ℚ (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]))).natDegree = 2
  rw [hmin, ← C_1, natDegree_X_pow_add_C]

/-- Non-tautology witness in `AdjoinRoot (X ^ 2 - C 2 : ℚ[X])`: the adjoined root `√2` is an
integral unit over `ℚ` whose minimal polynomial `X ^ 2 - 2` is NOT self-reciprocal (`(√2)⁻¹` has
minimal polynomial `X ^ 2 - 1 / 2 ≠ X ^ 2 - 2`). -/
theorem adjoinRoot_X_sq_sub_two_not_selfReciprocal_rat :
    let p : ℚ[X] := X ^ 2 - C 2
    ∃ u : (AdjoinRoot p)ˣ,
      (u : AdjoinRoot p) = AdjoinRoot.root p ∧
      IsIntegral ℚ (u : AdjoinRoot p) ∧
      ¬ (minpoly ℚ (u : AdjoinRoot p)).IsSelfReciprocal ∧
      minpoly ℚ (↑u⁻¹ : AdjoinRoot p) = X ^ 2 - C (2⁻¹ : ℚ) := by
  dsimp only
  have hp_mon : (X ^ 2 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 two_ne_zero
  let _ : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) :=
    ⟨by simpa using TauCeti.Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two⟩
  have hmin : minpoly ℚ (AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X])) = X ^ 2 - C 2 := by
    rw [AdjoinRoot.minpoly_root hp_mon.ne_zero, hp_mon.leadingCoeff, inv_one, C_1, mul_one]
  have hroot_ne : AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X]) ≠ 0 := by
    intro h0
    have hev := AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, h0, zero_pow two_ne_zero, zero_sub, neg_eq_zero,
      map_eq_zero] at hev
    norm_num at hev
  let u : (AdjoinRoot (X ^ 2 - C 2 : ℚ[X]))ˣ := Units.mk0 _ hroot_ne
  have hu_int : IsIntegral ℚ (u : AdjoinRoot (X ^ 2 - C 2 : ℚ[X])) :=
    ⟨X ^ 2 - C 2, hp_mon, AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])⟩
  have hc0 : (X ^ 2 - C 2 : ℚ[X]).coeff 0 = -2 := by simp
  have hnot_sr : ¬ (minpoly ℚ (u : AdjoinRoot (X ^ 2 - C 2 : ℚ[X]))).IsSelfReciprocal := by
    intro hsr
    have hc1 := ((isSelfReciprocal_units_iff hu_int).mp hsr).2
    change (minpoly ℚ (AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X]))).coeff 0 = 1 at hc1
    rw [hmin, hc0] at hc1
    norm_num at hc1
  have hinv_min : minpoly ℚ (↑u⁻¹ : AdjoinRoot (X ^ 2 - C 2 : ℚ[X])) = X ^ 2 - C (2⁻¹ : ℚ) := by
    rw [inv_units hu_int]
    change C ((minpoly ℚ (AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X]))).coeff 0)⁻¹ *
      (minpoly ℚ (AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X]))).reverse = X ^ 2 - C (2⁻¹ : ℚ)
    rw [hmin, hc0, reverse_X_pow_sub_C]
    ext k
    rcases k with _ | _ | _ | k <;> simp [sub_eq_add_neg, coeff_one]
  exact ⟨u, rfl, hu_int, hnot_sr, hinv_min⟩

end Witnesses

end minpoly
