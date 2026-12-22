module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Rational Generating Functions of Linear Recurrences

This module characterizes solutions of homogeneous constant-coefficient linear recurrences over an
arbitrary commutative ring `R` in terms of their formal power series generating functions in `R⟦X⟧`.

For a linear recurrence `E : LinearRecurrence R` of order `d` with recurrence relation
`u (n + d) = ∑ i : Fin d, E.coeffs i * u (n + i)`, the reciprocal characteristic polynomial
(denominator polynomial) is
`E.denomPoly = 1 - ∑ i : Fin d, Polynomial.monomial (d - i) (E.coeffs i)`.
Its constant coefficient is `1`, so `(E.denomPoly : R⟦X⟧)` is a unit in `R⟦X⟧`. Truncating the
product `(E.denomPoly : R⟦X⟧) * PowerSeries.mk u` below degree `d` yields `E.numeratorPoly u` of
degree strictly less than `d`, and `u` solves `E` if and only if
`(E.denomPoly : R⟦X⟧) * PowerSeries.mk u = (E.numeratorPoly u : R⟦X⟧)`.

Conversely, whenever `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` for polynomials `P, Q : R[X]`
with `IsUnit (Q.coeff 0)`, normalizing the constant term of `Q` to `1` and choosing an order bound
above both `Q.natDegree` and `P.degree` constructs an explicit `LinearRecurrence R` solved by `u`.

## Main declarations

* `LinearRecurrence.denomPoly`: the reciprocal characteristic polynomial
  `1 - ∑ i : Fin E.order, Polynomial.monomial (E.order - i) (E.coeffs i)`.
* `LinearRecurrence.denomPoly_eq_reflect`: `E.denomPoly = Polynomial.reflect E.order E.charPoly`.
* `LinearRecurrence.isUnit_coe_denomPoly`: `(E.denomPoly : R⟦X⟧)` is a unit in `R⟦X⟧`.
* `LinearRecurrence.numeratorPoly`: the degree-`< E.order` truncation of
  `(E.denomPoly : R⟦X⟧) * PowerSeries.mk u`.
* `LinearRecurrence.degree_numeratorPoly_lt`: `(E.numeratorPoly u).degree < E.order`.
* `LinearRecurrence.coeff_coe_denomPoly_mul_mk_add_order`: coefficient formula at index
  `n + E.order` for `(E.denomPoly : R⟦X⟧) * PowerSeries.mk u`.
* `LinearRecurrence.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly`: `u` solves `E` iff
  `(E.denomPoly : R⟦X⟧) * PowerSeries.mk u = (E.numeratorPoly u : R⟦X⟧)`.
* `LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq`: `u` solves `E` iff
  `(E.denomPoly : R⟦X⟧) * PowerSeries.mk u` is a polynomial of degree strictly less than `E.order`.
* `LinearRecurrence.eq_numeratorPoly_of_degree_lt`: uniqueness of `E.numeratorPoly u` among
  polynomials of degree strictly less than `E.order`.
* `LinearRecurrence.mk_eq_coe_numeratorPoly_mul_inv`: explicit rational generating function formula
  `PowerSeries.mk u = (E.numeratorPoly u : R⟦X⟧) * ↑(E.isUnit_coe_denomPoly.unit⁻¹)`.
* `LinearRecurrence.isSolution_of_coe_mul_mk_eq_coe`: explicit recurrence satisfied by `u` when
  `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` with `Q.coeff 0 = 1`, `Q.natDegree ≤ d`, and
  `P.degree < d`.
* `LinearRecurrence.exists_isSolution_of_coe_mul_mk_eq_coe`: existence of a linear recurrence
  solved by `u` from `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` with `IsUnit (Q.coeff 0)`.
* `LinearRecurrence.exists_isSolution_iff_exists_isUnit_coeff_zero_mul_mk_eq`: equivalence between
  satisfying a linear recurrence over `R` and having a rational generating function with unit
  constant denominator coefficient.
* `LinearRecurrence.exists_isSolution_iff_exists_coeff_zero_eq_one_mul_mk_eq`: normalized
  rationality equivalence with `Q.coeff 0 = 1`.

## Source correspondence

* `def:denom-numerator-poly`: `LinearRecurrence.denomPoly`, `LinearRecurrence.numeratorPoly`,
  `LinearRecurrence.isUnit_coe_denomPoly`, `LinearRecurrence.degree_numeratorPoly_lt`
* `thm:fixed-recurrence-generating-function`:
  `LinearRecurrence.coeff_coe_denomPoly_mul_mk_add_order`,
  `LinearRecurrence.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly`,
  `LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq`
* `thm:rational-power-series-c-finite`: `LinearRecurrence.isSolution_of_coe_mul_mk_eq_coe`,
  `LinearRecurrence.exists_isSolution_of_coe_mul_mk_eq_coe`,
  `LinearRecurrence.exists_isSolution_iff_exists_isUnit_coeff_zero_mul_mk_eq`

## References

* Joshua Cooper, Grant Fickes, *Recurrence Ranks and Moment Sequences*, arXiv:2101.00302 (2021)
  (source licensed under CC BY 4.0).
-/

open Polynomial
open scoped PowerSeries

namespace LinearRecurrence

public section

section DenomPoly

variable {R : Type*} [CommRing R]

/-- The denominator (reciprocal characteristic) polynomial of a linear recurrence `E`, defined as
`1 - ∑ i : Fin E.order, Polynomial.monomial (E.order - i) (E.coeffs i)`. -/
noncomputable def denomPoly (E : LinearRecurrence R) : R[X] :=
  1 - ∑ i : Fin E.order, Polynomial.monomial (E.order - i) (E.coeffs i)

/-- Explicit sum expansion of `LinearRecurrence.denomPoly`. -/
theorem denomPoly_def (E : LinearRecurrence R) :
    E.denomPoly = 1 - ∑ i : Fin E.order, Polynomial.monomial (E.order - i) (E.coeffs i) := by
  rfl

/-- The constant coefficient of `E.denomPoly` is `1`. -/
@[simp, grind =]
theorem denomPoly_coeff_zero (E : LinearRecurrence R) : E.denomPoly.coeff 0 = 1 := by
  rw [denomPoly_def, coeff_sub, AddMonoidAlgebra.coeff_one_zero, finsetSum_coeff]
  suffices ∑ i : Fin E.order, (Polynomial.monomial (E.order - i) (E.coeffs i)).coeff 0 = 0 by
    rw [this, sub_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
  exact (Nat.sub_ne_zero_of_lt i.isLt).symm

/-- For `0 < k ≤ E.order`, the degree-`k` coefficient of `E.denomPoly` is
`-E.coeffs ⟨E.order - k, _⟩`. -/
theorem denomPoly_coeff_of_pos (E : LinearRecurrence R) {k : ℕ} (hk0 : 0 < k)
    (hk : k ≤ E.order) : E.denomPoly.coeff k = -E.coeffs ⟨E.order - k, by omega⟩ := by
  rw [denomPoly_def, coeff_sub, coeff_one, ite_eq_right hk0.ne', zero_sub, neg_inj, finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨E.order - k, by omega⟩]
  · simp only [coeff_monomial, Nat.sub_sub_self hk, Finsupp.single_eq_same]
  · intro i _ hi
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
    intro hsub
    have hi_lt := i.isLt
    apply hi
    ext
    simp only
    omega
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Every coefficient of `E.denomPoly` strictly above `E.order` vanishes. -/
theorem denomPoly_coeff_of_gt (E : LinearRecurrence R) {k : ℕ} (hk : E.order < k) :
    E.denomPoly.coeff k = 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [denomPoly_def, coeff_sub, coeff_one, ite_eq_right hk0, zero_sub, neg_eq_zero, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
  omega

/-- The natural degree of `E.denomPoly` is at most `E.order`. -/
theorem denomPoly_natDegree_le (E : LinearRecurrence R) : E.denomPoly.natDegree ≤ E.order :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ E.denomPoly_coeff_of_gt hk

/-- The denominator polynomial `E.denomPoly` is the order-`E.order` polynomial reflection of the
characteristic polynomial `E.charPoly`. -/
theorem denomPoly_eq_reflect (E : LinearRecurrence R) :
    E.denomPoly = Polynomial.reflect E.order E.charPoly := by
  ext k
  rw [denomPoly_def, charPoly, coeff_reflect, coeff_sub, coeff_sub, coeff_one, coeff_monomial,
    Finsupp.single_apply, finsetSum_coeff, finsetSum_coeff]
  congr 1
  · have hiff : (k = 0) ↔ (revAt E.order k = E.order) := by
      constructor
      · rintro rfl
        exact revAt_zero E.order
      · intro h
        have h' := congrArg (revAt E.order) h
        simpa [revAt_le le_rfl] using h'
    simp only [hiff]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_monomial, coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : (k = E.order - (i : ℕ)) ↔ (revAt E.order k = (i : ℕ)) := by
      rw [← revAt_le i.isLt.le]
      exact ⟨fun h ↦ by rw [h, revAt_invol], fun h ↦ by rw [← h, revAt_invol]⟩
    simp only [hiff]

/-- Coerced to a formal power series, `E.denomPoly` has constant coefficient `1`. -/
theorem constantCoeff_coe_denomPoly (E : LinearRecurrence R) :
    PowerSeries.constantCoeff (E.denomPoly : R⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe, E.denomPoly_coeff_zero]

/-- Coerced to a formal power series in `R⟦X⟧`, `E.denomPoly` is a unit. -/
theorem isUnit_coe_denomPoly (E : LinearRecurrence R) : IsUnit (E.denomPoly : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, E.constantCoeff_coe_denomPoly]
  exact isUnit_one

end DenomPoly

section NumeratorPoly

variable {R : Type*} [CommRing R]

/-- The numerator polynomial associated with a linear recurrence `E` and sequence `u : ℕ → R`,
defined as the truncation of `(E.denomPoly : R⟦X⟧) * PowerSeries.mk u` below degree `E.order`. -/
noncomputable def numeratorPoly (E : LinearRecurrence R) (u : ℕ → R) : R[X] :=
  PowerSeries.trunc E.order ((E.denomPoly : R⟦X⟧) * PowerSeries.mk u)

/-- Unfolding identity expressing `E.numeratorPoly u` via `PowerSeries.trunc`. -/
theorem numeratorPoly_def (E : LinearRecurrence R) (u : ℕ → R) :
    E.numeratorPoly u = PowerSeries.trunc E.order ((E.denomPoly : R⟦X⟧) * PowerSeries.mk u) := by
  rfl

/-- Full coefficient formula for `E.numeratorPoly u` across all degrees `m : ℕ`. -/
theorem coeff_numeratorPoly (E : LinearRecurrence R) (u : ℕ → R) (m : ℕ) :
    (E.numeratorPoly u).coeff m =
      if m < E.order then PowerSeries.coeff m ((E.denomPoly : R⟦X⟧) * PowerSeries.mk u) else 0 :=
  PowerSeries.coeff_trunc m E.order _

/-- Below `E.order`, the `m`-th coefficient of `E.numeratorPoly u` agrees with that of
`(E.denomPoly : R⟦X⟧) * PowerSeries.mk u`. -/
@[simp, grind =]
theorem coeff_numeratorPoly_of_lt (E : LinearRecurrence R) (u : ℕ → R) {m : ℕ}
    (hm : m < E.order) :
    (E.numeratorPoly u).coeff m =
      PowerSeries.coeff m ((E.denomPoly : R⟦X⟧) * PowerSeries.mk u) := by
  rw [E.coeff_numeratorPoly u m, ite_eq_left hm]

/-- At or above `E.order`, the `m`-th coefficient of `E.numeratorPoly u` is `0`. -/
@[simp, grind =]
theorem coeff_numeratorPoly_of_le (E : LinearRecurrence R) (u : ℕ → R) {m : ℕ}
    (hm : E.order ≤ m) : (E.numeratorPoly u).coeff m = 0 := by
  rw [E.coeff_numeratorPoly u m, ite_eq_right (not_lt.mpr hm)]

/-- The degree of `E.numeratorPoly u` is strictly less than `E.order` in `WithBot ℕ`. -/
theorem degree_numeratorPoly_lt (E : LinearRecurrence R) (u : ℕ → R) :
    (E.numeratorPoly u).degree < E.order :=
  PowerSeries.degree_trunc_lt _ E.order

end NumeratorPoly

section FixedRecurrence

variable {R : Type*} [CommRing R]

/-- For every `n : ℕ`, the `(n + E.order)`-th coefficient of
`(E.denomPoly : R⟦X⟧) * PowerSeries.mk u` equals the recurrence defect
`u (n + E.order) - ∑ i : Fin E.order, E.coeffs i * u (n + i)`. -/
theorem coeff_coe_denomPoly_mul_mk_add_order (E : LinearRecurrence R) (u : ℕ → R) (n : ℕ) :
    PowerSeries.coeff (n + E.order) ((E.denomPoly : R⟦X⟧) * PowerSeries.mk u) =
      u (n + E.order) - ∑ i : Fin E.order, E.coeffs i * u (n + i) := by
  have hcoe : (E.denomPoly : R⟦X⟧) =
      1 - ∑ i : Fin E.order, PowerSeries.C (E.coeffs i) * PowerSeries.X ^ (E.order - (i : ℕ)) := by
    rw [denomPoly_def, Polynomial.coe_sub, Polynomial.coe_one,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
      PowerSeries.monomial_eq_C_mul_X_pow]
  rw [hcoe, sub_mul, one_mul, Finset.sum_mul, map_sub, PowerSeries.coeff_mk, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  congr 1
  have hidx : n + E.order = (n + (i : ℕ)) + (E.order - (i : ℕ)) := by omega
  rw [hidx, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]

/-- A sequence `u : ℕ → R` solves `E` if and only if
`(E.denomPoly : R⟦X⟧) * PowerSeries.mk u = (E.numeratorPoly u : R⟦X⟧)`. -/
theorem isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly (E : LinearRecurrence R)
    (u : ℕ → R) :
    E.IsSolution u ↔ (E.denomPoly : R⟦X⟧) * PowerSeries.mk u = (E.numeratorPoly u : R⟦X⟧) := by
  constructor
  · intro hu
    ext m
    rw [Polynomial.coeff_coe]
    by_cases hm : m < E.order
    · rw [E.coeff_numeratorPoly_of_lt u hm]
    · have hle : E.order ≤ m := not_lt.mp hm
      rw [E.coeff_numeratorPoly_of_le u hle, ← Nat.sub_add_cancel hle,
        E.coeff_coe_denomPoly_mul_mk_add_order u (m - E.order), sub_eq_zero]
      exact hu (m - E.order)
  · intro h n
    have hcoeff := congrArg (PowerSeries.coeff (n + E.order)) h
    rw [E.coeff_coe_denomPoly_mul_mk_add_order u n, Polynomial.coeff_coe,
      E.coeff_numeratorPoly_of_le u (Nat.le_add_left E.order n), sub_eq_zero] at hcoeff
    exact hcoeff

/-- A sequence `u : ℕ → R` solves `E` if and only if there exists a polynomial `P : R[X]` of degree
strictly less than `E.order` such that `(E.denomPoly : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)`. -/
theorem isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq (E : LinearRecurrence R)
    (u : ℕ → R) :
    E.IsSolution u ↔
      ∃ P : R[X], P.degree < E.order ∧ (E.denomPoly : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧) := by
  constructor
  · intro hu
    exact ⟨E.numeratorPoly u, E.degree_numeratorPoly_lt u,
      (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly u).mp hu⟩
  · rintro ⟨P, hPdeg, hP⟩ n
    have hcoeff := congrArg (PowerSeries.coeff (n + E.order)) hP
    have hlt : P.degree < ↑(n + E.order) :=
      hPdeg.trans_le (Nat.cast_le.mpr (Nat.le_add_left E.order n))
    rw [E.coeff_coe_denomPoly_mul_mk_add_order u n, Polynomial.coeff_coe,
      coeff_eq_zero_of_degree_lt hlt, sub_eq_zero] at hcoeff
    exact hcoeff

/-- Uniqueness of the numerator polynomial: any polynomial `P : R[X]` of degree strictly less than
`E.order` satisfying `(E.denomPoly : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` equals
`E.numeratorPoly u`. -/
theorem eq_numeratorPoly_of_degree_lt {E : LinearRecurrence R} {u : ℕ → R} {P : R[X]}
    (hPdeg : P.degree < E.order) (hP : (E.denomPoly : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)) :
    P = E.numeratorPoly u := by
  ext m
  by_cases hm : m < E.order
  · rw [E.coeff_numeratorPoly_of_lt u hm, hP, Polynomial.coeff_coe]
  · have hle : E.order ≤ m := not_lt.mp hm
    rw [E.coeff_numeratorPoly_of_le u hle,
      coeff_eq_zero_of_degree_lt (hPdeg.trans_le (Nat.cast_le.mpr hle))]

/-- For any solution `u` of `E`, its formal power series generating function equals
`(E.numeratorPoly u : R⟦X⟧) * ↑(E.isUnit_coe_denomPoly.unit⁻¹)`. -/
theorem mk_eq_coe_numeratorPoly_mul_inv {E : LinearRecurrence R} {u : ℕ → R}
    (hu : E.IsSolution u) :
    PowerSeries.mk u = (E.numeratorPoly u : R⟦X⟧) * ↑(E.isUnit_coe_denomPoly.unit⁻¹) := by
  have hinv : (E.denomPoly : R⟦X⟧) * ↑(E.isUnit_coe_denomPoly.unit⁻¹) = 1 := by
    have h := Units.mul_inv E.isUnit_coe_denomPoly.unit
    rwa [IsUnit.unit_spec] at h
  rw [← (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly u).mp hu, mul_right_comm,
    hinv, one_mul]

end FixedRecurrence

section RationalCharacterization

variable {R : Type*} [CommRing R]

/-- Any polynomial `Q : R[X]` with `Q.coeff 0 = 1` and `Q.natDegree ≤ d` is the denominator
polynomial of the order-`d` recurrence `⟨d, fun i : Fin d ↦ -Q.coeff (d - i)⟩`. -/
theorem denomPoly_of_coeff_zero_eq_one {Q : R[X]} {d : ℕ} (hQ0 : Q.coeff 0 = 1)
    (hQd : Q.natDegree ≤ d) :
    (⟨d, fun i : Fin d ↦ -Q.coeff (d - i)⟩ : LinearRecurrence R).denomPoly = Q := by
  let E : LinearRecurrence R := ⟨d, fun i : Fin d ↦ -Q.coeff (d - i)⟩
  change E.denomPoly = Q
  ext k
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [E.denomPoly_coeff_zero, hQ0]
  · by_cases hkd : k ≤ d
    · rw [E.denomPoly_coeff_of_pos (Nat.pos_of_ne_zero hk0) hkd]
      simp only [E, neg_neg, Nat.sub_sub_self hkd]
    · have hgt : d < k := not_le.mp hkd
      rw [E.denomPoly_coeff_of_gt hgt, coeff_eq_zero_of_natDegree_lt (hQd.trans_lt hgt)]

/-- If `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` where `Q.coeff 0 = 1`, `Q.natDegree ≤ d`, and
`P.degree < d`, then `u` solves the explicit order-`d` recurrence
`⟨d, fun i : Fin d ↦ -Q.coeff (d - i)⟩`. -/
theorem isSolution_of_coe_mul_mk_eq_coe {P Q : R[X]} {u : ℕ → R} {d : ℕ}
    (hQ0 : Q.coeff 0 = 1) (hQd : Q.natDegree ≤ d) (hPd : P.degree < d)
    (h : (Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)) :
    (⟨d, fun i : Fin d ↦ -Q.coeff (d - i)⟩ : LinearRecurrence R).IsSolution u := by
  rw [isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq]
  refine ⟨P, hPd, ?_⟩
  rwa [denomPoly_of_coeff_zero_eq_one hQ0 hQd]

/-- If `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` for polynomials `P, Q : R[X]` with
`IsUnit (Q.coeff 0)`, then `u` satisfies some homogeneous linear recurrence over `R`. -/
theorem exists_isSolution_of_coe_mul_mk_eq_coe {P Q : R[X]} {u : ℕ → R}
    (hQ : IsUnit (Q.coeff 0)) (h : (Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)) :
    ∃ E : LinearRecurrence R, E.IsSolution u := by
  let v : Rˣ := hQ.unit
  let P' : R[X] := Polynomial.C (↑v⁻¹ : R) * P
  let Q' : R[X] := Polynomial.C (↑v⁻¹ : R) * Q
  have hQ'0 : Q'.coeff 0 = 1 := by
    rw [coeff_C_mul, ← hQ.unit_spec]
    exact Units.inv_mul v
  have h' : (Q' : R⟦X⟧) * PowerSeries.mk u = (P' : R⟦X⟧) := by
    simp only [P', Q', Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, h]
  let d : ℕ := max Q'.natDegree (P'.natDegree + 1)
  have hQ'd : Q'.natDegree ≤ d := le_max_left _ _
  have hP'd : P'.degree < d := by
    have hlt : P'.natDegree < d := Nat.lt_of_succ_le (le_max_right _ _)
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt)
  exact ⟨⟨d, fun i : Fin d ↦ -Q'.coeff (d - i)⟩,
    isSolution_of_coe_mul_mk_eq_coe hQ'0 hQ'd hP'd h'⟩

/-- A sequence `u : ℕ → R` over a commutative ring satisfies some homogeneous linear recurrence if
and only if its generating function satisfies `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` for some
polynomials `P, Q : R[X]` with `IsUnit (Q.coeff 0)`. -/
theorem exists_isSolution_iff_exists_isUnit_coeff_zero_mul_mk_eq (u : ℕ → R) :
    (∃ E : LinearRecurrence R, E.IsSolution u) ↔
      ∃ P Q : R[X], IsUnit (Q.coeff 0) ∧ (Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧) := by
  constructor
  · rintro ⟨E, hu⟩
    refine ⟨E.numeratorPoly u, E.denomPoly, ?_,
      (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly u).mp hu⟩
    rw [E.denomPoly_coeff_zero]
    exact isUnit_one
  · rintro ⟨P, Q, hQ, h⟩
    exact exists_isSolution_of_coe_mul_mk_eq_coe hQ h

/-- A sequence `u : ℕ → R` over a commutative ring satisfies some homogeneous linear recurrence if
and only if its generating function satisfies `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)` for some
polynomials `P, Q : R[X]` with `Q.coeff 0 = 1`. -/
theorem exists_isSolution_iff_exists_coeff_zero_eq_one_mul_mk_eq (u : ℕ → R) :
    (∃ E : LinearRecurrence R, E.IsSolution u) ↔
      ∃ P Q : R[X], Q.coeff 0 = 1 ∧ (Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧) := by
  constructor
  · rintro ⟨E, hu⟩
    exact ⟨E.numeratorPoly u, E.denomPoly, E.denomPoly_coeff_zero,
      (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly u).mp hu⟩
  · rintro ⟨P, Q, hQ0, h⟩
    exact exists_isSolution_of_coe_mul_mk_eq_coe (hQ0.symm ▸ isUnit_one) h

end RationalCharacterization

section Witnesses

/-- Positive witness over `ℤ`: the geometric sequence `u n = 2 ^ n` solves the order-`1` recurrence
`u (n + 1) = 2 * u n`, so its generating function satisfies
`(E.denomPoly : ℤ⟦X⟧) * PowerSeries.mk u = (E.numeratorPoly u : ℤ⟦X⟧)`. -/
example :
    let E : LinearRecurrence ℤ := ⟨1, ![2]⟩
    let u : ℕ → ℤ := fun n ↦ 2 ^ n
    E.IsSolution u ∧ (E.denomPoly : ℤ⟦X⟧) * PowerSeries.mk u = (E.numeratorPoly u : ℤ⟦X⟧) := by
  dsimp only
  have hu : (⟨1, ![2]⟩ : LinearRecurrence ℤ).IsSolution (fun n ↦ (2 : ℤ) ^ n) := by
    intro n
    simp [pow_succ, mul_comm]
  exact ⟨hu, (isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly _ _).mp hu⟩

/-- Negative witness over `ℤ` for a fixed recurrence: the constant sequence `1` does not solve
`u (n + 1) = 2 * u n`, so its product with `E.denomPoly` differs from `E.numeratorPoly`. -/
example :
    let E : LinearRecurrence ℤ := ⟨1, ![2]⟩
    let u : ℕ → ℤ := fun _ ↦ 1
    ¬ E.IsSolution u ∧
      (E.denomPoly : ℤ⟦X⟧) * PowerSeries.mk u ≠ (E.numeratorPoly u : ℤ⟦X⟧) := by
  dsimp only
  have hnot : ¬ (⟨1, ![2]⟩ : LinearRecurrence ℤ).IsSolution (fun _ ↦ (1 : ℤ)) := by
    intro hu
    have h0 := hu 0
    simp at h0
  exact ⟨hnot, mt (isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly _ _).mpr hnot⟩

/-- Global negative witness over `ℤ`: the square-indicator sequence
`u n = if Nat.sqrt n * Nat.sqrt n = n then 1 else 0` satisfies no linear recurrence over `ℤ`, and
hence its generating function `∑_{k ≥ 0} X ^ (k ^ 2)` is not rational over `ℤ`. -/
example :
    let u : ℕ → ℤ := fun n ↦ if Nat.sqrt n * Nat.sqrt n = n then 1 else 0
    (¬ ∃ E : LinearRecurrence ℤ, E.IsSolution u) ∧
      ¬ ∃ P Q : ℤ[X], IsUnit (Q.coeff 0) ∧ (Q : ℤ⟦X⟧) * PowerSeries.mk u = (P : ℤ⟦X⟧) := by
  dsimp only
  set u : ℕ → ℤ := fun n ↦ if Nat.sqrt n * Nat.sqrt n = n then 1 else 0
  have hno : ¬ ∃ E : LinearRecurrence ℤ, E.IsSolution u := by
    rintro ⟨E, hu⟩
    let d := E.order
    let N := d * d + d + 1
    have hEq := hu N
    have hNd : N + d = (d + 1) * (d + 1) := by ring
    have hlhs : u (N + d) = 1 := by
      simp only [u, hNd, Nat.sqrt_eq, ↓reduceIte]
    have hrhs : ∑ i : Fin d, E.coeffs i * u (N + i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      suffices u (N + i) = 0 by rw [this, mul_zero]
      simp only [u, ite_eq_right_iff, one_ne_zero, imp_false]
      intro hsq
      set s := Nat.sqrt (N + i)
      have hlo : d * d < s * s := by
        have : d * d < N + i := by omega
        omega
      have hhi : s * s < (d + 1) * (d + 1) := by
        have hi := i.isLt
        have : N + i < (d + 1) * (d + 1) := by
          calc N + (i : ℕ) = d * d + d + 1 + i := rfl
            _ < d * d + d + 1 + d := by omega
            _ = (d + 1) * (d + 1) := by ring
        omega
      have hds : d + 1 ≤ s := by
        by_contra hle
        have hsle : s ≤ d := by omega
        have hmul : s * s ≤ d * d := Nat.mul_le_mul hsle hsle
        omega
      have hmul : (d + 1) * (d + 1) ≤ s * s := Nat.mul_le_mul hds hds
      omega
    change u (N + d) = ∑ i : Fin d, E.coeffs i * u (N + i) at hEq
    rw [hlhs, hrhs] at hEq
    exact one_ne_zero hEq
  exact ⟨hno, mt (exists_isSolution_iff_exists_isUnit_coeff_zero_mul_mk_eq u).mpr hno⟩

end Witnesses

end

end LinearRecurrence
