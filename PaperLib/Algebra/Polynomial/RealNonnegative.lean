module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Basic.Real.Basic

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real Non-Negative and Strictly Positive Quadratic Polynomial Factorizations

This module develops the existence and multiset uniqueness theory for quadratic factorizations of
monic pointwise non-negative and monic strictly positive real polynomials in `ℝ[X]`:

1. **Pointwise Non-Negative and Strictly Positive Real Polynomials**:
   `Polynomial.IsNonnegRealPoly` and `Polynomial.IsPosRealPoly`, their algebraic closure under
   addition, multiplication, powers, and multiset products, positivity of the leading coefficient,
   evenness of `natDegree` and of every real `rootMultiplicity`, and factor-cancellation rules.
2. **Monic Non-Negative and Monic Irreducible Real Quadratics**:
   `Polynomial.IsMonicNonnegQuadratic` and `Polynomial.IsMonicIrreducibleQuadratic`,
   completed-square
   and discriminant `TFAE` characterizations, and the dichotomy into monic irreducible quadratics
   versus squared linear factors `(X - C r) ^ 2`.
3. **Unique Multiset Quadratic Factorizations**:
   existence and multiset uniqueness of factorizations into monic non-negative real quadratics
   (`Polynomial.monic_and_isNonnegRealPoly_iff_exists_multiset_quadratic`,
   `Polynomial.existsUnique_multiset_monic_nonneg_quadratic`,
   `Polynomial.monicNonnegQuadraticFactors`) and into monic irreducible real quadratics for
   strictly positive monic polynomials.

## Main declarations

* `Polynomial.IsNonnegRealPoly`, `Polynomial.IsPosRealPoly`: pointwise non-negative and strictly
  positive real polynomials.
* `Polynomial.IsNonnegRealPoly.even_natDegree`,
  `Polynomial.IsNonnegRealPoly.even_rootMultiplicity`: even degree and even real-root multiplicity
  of pointwise non-negative real polynomials.
* `Polynomial.IsMonicNonnegQuadratic`, `Polynomial.IsMonicIrreducibleQuadratic`,
  `Polynomial.isMonicNonnegQuadratic_tfae`, `Polynomial.isMonicIrreducibleQuadratic_tfae`,
  `Polynomial.IsMonicNonnegQuadratic.irreducible_or_existsUnique_eq_X_sub_C_sq`: characterizations
  and dichotomy for monic real quadratics.
* `Polynomial.monic_and_isNonnegRealPoly_iff_exists_multiset_quadratic`,
  `Polynomial.existsUnique_multiset_monic_nonneg_quadratic`,
  `Polynomial.monic_and_isPosRealPoly_iff_exists_multiset_irreducible_quadratic`,
  `Polynomial.existsUnique_multiset_monic_irreducible_quadratic`,
  `Polynomial.monicNonnegQuadraticFactors`: unique multiset quadratic factorizations for monic
  non-negative and monic strictly positive real polynomials.

## References

* Yisheng Song, *Positive definiteness of a class of cyclic symmetric tensors*, arXiv:2409.01747
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section RealNonnegPolynomials

/-- A real polynomial `p : ℝ[X]` is pointwise non-negative (`Polynomial.IsNonnegRealPoly`) if
`0 ≤ p.eval x` for every `x : ℝ`. -/
def IsNonnegRealPoly (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, 0 ≤ p.eval x

/-- Unapplied unfolding equation for `Polynomial.IsNonnegRealPoly`. -/
theorem isNonnegRealPoly_def : IsNonnegRealPoly = fun p : ℝ[X] ↦ ∀ x : ℝ, 0 ≤ p.eval x := rfl

/-- Characterization of `Polynomial.IsNonnegRealPoly`: `p` is pointwise non-negative if and only if
`0 ≤ p.eval x` for all `x : ℝ`. -/
@[simp, grind =]
theorem isNonnegRealPoly_iff {p : ℝ[X]} : p.IsNonnegRealPoly ↔ ∀ x : ℝ, 0 ≤ p.eval x := Iff.rfl

/-- A real polynomial `p : ℝ[X]` is strictly positive (`Polynomial.IsPosRealPoly`) if
`0 < p.eval x` for every `x : ℝ`. -/
def IsPosRealPoly (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, 0 < p.eval x

/-- Unapplied unfolding equation for `Polynomial.IsPosRealPoly`. -/
theorem isPosRealPoly_def : IsPosRealPoly = fun p : ℝ[X] ↦ ∀ x : ℝ, 0 < p.eval x := rfl

/-- Characterization of `Polynomial.IsPosRealPoly`: `p` is strictly positive if and only if
`0 < p.eval x` for all `x : ℝ`. -/
@[simp, grind =]
theorem isPosRealPoly_iff {p : ℝ[X]} : p.IsPosRealPoly ↔ ∀ x : ℝ, 0 < p.eval x := Iff.rfl

/-- Every strictly positive real polynomial is pointwise non-negative. -/
theorem IsPosRealPoly.isNonnegRealPoly {p : ℝ[X]} (hp : p.IsPosRealPoly) :
    p.IsNonnegRealPoly := fun x ↦ (hp x).le

/-- Every strictly positive real polynomial is nonzero. -/
theorem IsPosRealPoly.ne_zero {p : ℝ[X]} (hp : p.IsPosRealPoly) : p ≠ 0 := by
  rintro rfl
  have h0 := hp 0
  rw [eval_zero] at h0
  exact h0.false

/-- A strictly positive real polynomial has no real roots. -/
theorem IsPosRealPoly.not_isRoot {p : ℝ[X]} (hp : p.IsPosRealPoly) (x : ℝ) : ¬ p.IsRoot x :=
  (hp x).ne'

/-- The zero polynomial is pointwise non-negative on `ℝ`. -/
theorem isNonnegRealPoly_zero : (0 : ℝ[X]).IsNonnegRealPoly := by simp

/-- The constant polynomial `1` is strictly positive on `ℝ`. -/
theorem isPosRealPoly_one : (1 : ℝ[X]).IsPosRealPoly := by simp

/-- The constant polynomial `1` is pointwise non-negative on `ℝ`. -/
theorem isNonnegRealPoly_one : (1 : ℝ[X]).IsNonnegRealPoly := isPosRealPoly_one.isNonnegRealPoly

/-- Sum closure for pointwise non-negative real polynomials. -/
theorem IsNonnegRealPoly.add {p q : ℝ[X]} (hp : p.IsNonnegRealPoly) (hq : q.IsNonnegRealPoly) :
    (p + q).IsNonnegRealPoly := fun x ↦ by rw [eval_add]; exact add_nonneg (hp x) (hq x)

/-- Product closure for pointwise non-negative real polynomials. -/
theorem IsNonnegRealPoly.mul {p q : ℝ[X]} (hp : p.IsNonnegRealPoly) (hq : q.IsNonnegRealPoly) :
    (p * q).IsNonnegRealPoly := fun x ↦ by rw [eval_mul]; exact mul_nonneg (hp x) (hq x)

/-- Power closure for pointwise non-negative real polynomials. -/
theorem IsNonnegRealPoly.pow {p : ℝ[X]} (hp : p.IsNonnegRealPoly) (n : ℕ) :
    (p ^ n).IsNonnegRealPoly := fun x ↦ by rw [eval_pow]; exact pow_nonneg (hp x) n

/-- Multiset product closure for pointwise non-negative real polynomials. -/
theorem isNonnegRealPoly_multisetProd {S : Multiset ℝ[X]}
    (hS : ∀ q ∈ S, q.IsNonnegRealPoly) : S.prod.IsNonnegRealPoly := by
  induction S using Multiset.induction_on with
  | empty => exact isNonnegRealPoly_one
  | cons q S ih =>
    rw [Multiset.prod_cons]
    exact (hS q (Multiset.mem_cons_self q S)).mul
      (ih fun r hr ↦ hS r (Multiset.mem_cons_of_mem hr))

/-- Product closure for strictly positive real polynomials. -/
theorem IsPosRealPoly.mul {p q : ℝ[X]} (hp : p.IsPosRealPoly) (hq : q.IsPosRealPoly) :
    (p * q).IsPosRealPoly := fun x ↦ by rw [eval_mul]; exact mul_pos (hp x) (hq x)

/-- Power closure for strictly positive real polynomials. -/
theorem IsPosRealPoly.pow {p : ℝ[X]} (hp : p.IsPosRealPoly) (n : ℕ) :
    (p ^ n).IsPosRealPoly := fun x ↦ by rw [eval_pow]; exact pow_pos (hp x) n

/-- Multiset product closure for strictly positive real polynomials. -/
theorem isPosRealPoly_multisetProd {S : Multiset ℝ[X]}
    (hS : ∀ q ∈ S, q.IsPosRealPoly) : S.prod.IsPosRealPoly := by
  induction S using Multiset.induction_on with
  | empty => exact isPosRealPoly_one
  | cons q S ih =>
    rw [Multiset.prod_cons]
    exact (hS q (Multiset.mem_cons_self q S)).mul
      (ih fun r hr ↦ hS r (Multiset.mem_cons_of_mem hr))

/-- Every squared linear polynomial `(X - C r) ^ 2` is pointwise non-negative on `ℝ`. -/
theorem isNonnegRealPoly_X_sub_C_sq (r : ℝ) : ((X - C r) ^ 2 : ℝ[X]).IsNonnegRealPoly :=
  fun x ↦ by simp [sq_nonneg]

/-- For `0 < s`, `(X - C r) ^ 2 + C s` is strictly positive on `ℝ`. -/
theorem isPosRealPoly_X_sub_C_sq_add_C (r : ℝ) {s : ℝ} (hs : 0 < s) :
    ((X - C r) ^ 2 + C s : ℝ[X]).IsPosRealPoly := by
  intro x
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
  exact add_pos_of_nonneg_of_pos (sq_nonneg (x - r)) hs

/-- Non-vacuity witness: `(X - C 0) ^ 2 + C 1` is strictly positive on `ℝ`. -/
theorem exists_isPosRealPoly : ∃ p : ℝ[X], p.IsPosRealPoly :=
  ⟨(X - C 0) ^ 2 + C 1, isPosRealPoly_X_sub_C_sq_add_C 0 zero_lt_one⟩

/-- Non-vacuity witness for `Polynomial.IsNonnegRealPoly`. -/
theorem exists_isNonnegRealPoly : ∃ p : ℝ[X], p.IsNonnegRealPoly :=
  ⟨(X - C 0) ^ 2 + C 1, (isPosRealPoly_X_sub_C_sq_add_C 0 zero_lt_one).isNonnegRealPoly⟩

/-- Non-tautology witness: `X : ℝ[X]` is not pointwise non-negative on `ℝ`. -/
theorem not_isNonnegRealPoly_X : ¬ (X : ℝ[X]).IsNonnegRealPoly := by
  rw [isNonnegRealPoly_iff]; push Not; exact ⟨-1, by simp⟩

/-- Non-tautology existential witness for `Polynomial.IsNonnegRealPoly`. -/
theorem exists_not_isNonnegRealPoly : ∃ p : ℝ[X], ¬ p.IsNonnegRealPoly :=
  ⟨X, not_isNonnegRealPoly_X⟩

/-- Non-tautology witness: `X ^ 2 : ℝ[X]` is pointwise non-negative yet not strictly positive. -/
theorem not_isPosRealPoly_X_sq : ¬ (X ^ 2 : ℝ[X]).IsPosRealPoly := by
  rw [isPosRealPoly_iff]; push Not; exact ⟨0, by simp⟩

/-- Non-tautology existential witness for `Polynomial.IsPosRealPoly`. -/
theorem exists_not_isPosRealPoly : ∃ p : ℝ[X], ¬ p.IsPosRealPoly :=
  ⟨X ^ 2, not_isPosRealPoly_X_sq⟩

/-- Any nonzero pointwise non-negative real polynomial has strictly positive leading coefficient. -/
theorem IsNonnegRealPoly.leadingCoeff_pos {p : ℝ[X]} (hp : p.IsNonnegRealPoly) (hp0 : p ≠ 0) :
    0 < p.leadingCoeff := by
  by_cases hdeg : p.degree ≤ 0
  · rw [eq_C_of_degree_le_zero hdeg] at hp hp0 ⊢
    rw [leadingCoeff_C]
    have h0 : 0 ≤ p.coeff 0 := by simpa using hp 0
    have hne : p.coeff 0 ≠ 0 := by simpa using hp0
    exact lt_of_le_of_ne h0 hne.symm
  · replace hdeg : 0 < p.degree := not_le.mp hdeg
    by_contra hle
    have hlc : p.leadingCoeff ≤ 0 := not_lt.mp hle
    have htend := p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hlc
    obtain ⟨x, hx⟩ := (htend.eventually_lt_atBot 0).exists
    exact (hp x).not_gt hx

/-- Every pointwise non-negative real polynomial has even `natDegree`. -/
theorem IsNonnegRealPoly.even_natDegree {p : ℝ[X]} (hp : p.IsNonnegRealPoly) :
    Even p.natDegree := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_contra h_odd
  have hodd : Odd p.natDegree := Nat.not_even_iff_odd.mp h_odd
  have hlc_pos : 0 < p.leadingCoeff := hp.leadingCoeff_pos hp0
  have hdeg_pos : 0 < p.degree := by
    rw [degree_eq_natDegree hp0]
    exact mod_cast hodd.pos
  have hcomp_deg : 0 < (p.comp (-X)).degree := by simpa using hdeg_pos
  have hcomp_lc : (p.comp (-X)).leadingCoeff ≤ 0 := by
    rw [comp_neg_X_leadingCoeff_eq, hodd.neg_one_pow]
    linarith
  have htend := (p.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos hcomp_deg hcomp_lc
  obtain ⟨x, hx⟩ := (htend.eventually_lt_atBot 0).exists
  simp only [eval_comp, eval_neg, eval_X] at hx
  exact (hp (-x)).not_gt hx

private lemma exists_pos_eval_add_sub_lt_zero {q : ℝ[X]} {a : ℝ} (hq : q.eval a < 0) :
    ∃ d : ℝ, 0 < d ∧ q.eval (a + d) < 0 ∧ q.eval (a - d) < 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (q.continuousAt.eventually_lt continuousAt_const hq)
  refine ⟨δ / 2, half_pos hδ, h ?_, h ?_⟩
  · simp [abs_of_pos hδ, half_lt_self hδ]
  · simp [abs_of_pos hδ, half_lt_self hδ]

/-- Every real root of a nonzero pointwise non-negative real polynomial has even multiplicity. -/
theorem IsNonnegRealPoly.even_rootMultiplicity {p : ℝ[X]} (hp : p.IsNonnegRealPoly) (hp0 : p ≠ 0)
    (a : ℝ) : Even (p.rootMultiplicity a) := by
  by_contra h_odd
  have hodd : Odd (p.rootMultiplicity a) := Nat.not_even_iff_odd.mp h_odd
  set m := p.rootMultiplicity a
  set q := p /ₘ (X - C a) ^ m
  have hfac : (X - C a) ^ m * q = p := pow_mul_divByMonic_rootMultiplicity_eq p a
  rcases lt_or_gt_of_ne (eval_divByMonic_pow_rootMultiplicity_ne_zero a hp0) with hlt | hgt
  · obtain ⟨d, hd, hqd, -⟩ := exists_pos_eval_add_sub_lt_zero hlt
    have hpx : p.eval (a + d) < 0 := by
      rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left]
      exact mul_neg_of_pos_of_neg (pow_pos hd m) hqd
    exact (hp (a + d)).not_gt hpx
  · obtain ⟨d, hd, -, hqd⟩ := exists_pos_eval_add_sub_lt_zero (q := -q) (by simpa using hgt)
    have hpx : p.eval (a - d) < 0 := by
      rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_sub_cancel_left]
      exact mul_neg_of_neg_of_pos (hodd.pow_neg (neg_lt_zero.mpr hd)) (by simpa using hqd)
    exact (hp (a - d)).not_gt hpx

/-- Dividing a pointwise non-negative real polynomial by `(X - C r) ^ 2` preserves pointwise
non-negativity. -/
theorem IsNonnegRealPoly.of_mul_X_sub_C_sq {q : ℝ[X]} {r : ℝ}
    (h : ((X - C r) ^ 2 * q).IsNonnegRealPoly) : q.IsNonnegRealPoly := by
  intro x
  by_cases hxr : x = r
  · subst hxr
    by_contra hlt
    obtain ⟨d, hd, hqd, -⟩ := exists_pos_eval_add_sub_lt_zero (not_le.mp hlt)
    have hpy : ((X - C x) ^ 2 * q).eval (x + d) < 0 := by
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left]
      exact mul_neg_of_pos_of_neg (pow_pos hd 2) hqd
    exact (h (x + d)).not_gt hpy
  · have hpos : 0 < (x - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxr)
    have hprod := h x
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hprod
    exact nonneg_of_mul_nonneg_right hprod hpos

/-- Cancellation of a strictly positive real polynomial factor from a pointwise non-negative
product. -/
theorem IsNonnegRealPoly.of_mul_isPosRealPoly_left {p q : ℝ[X]} (hp : p.IsPosRealPoly)
    (hpq : (p * q).IsNonnegRealPoly) : q.IsNonnegRealPoly := by
  intro x
  have hprod := hpq x
  rw [eval_mul] at hprod
  exact nonneg_of_mul_nonneg_right hprod (hp x)

/-- A real polynomial is strictly positive everywhere iff it is pointwise non-negative and has no
real roots. -/
theorem isPosRealPoly_iff_isNonnegRealPoly_and_forall_not_isRoot {p : ℝ[X]} :
    p.IsPosRealPoly ↔ p.IsNonnegRealPoly ∧ ∀ x : ℝ, ¬ p.IsRoot x := by
  refine ⟨fun hp ↦ ⟨hp.isNonnegRealPoly, hp.not_isRoot⟩, fun ⟨hp, hnr⟩ x ↦ ?_⟩
  exact lt_of_le_of_ne (hp x) (Ne.symm (hnr x))

end RealNonnegPolynomials

section RealQuadraticFactorization

/-- A real polynomial `q : ℝ[X]` is a monic non-negative quadratic
(`Polynomial.IsMonicNonnegQuadratic`) if `q` is monic, `q.natDegree = 2`, and `q` is pointwise
non-negative on `ℝ`. -/
def IsMonicNonnegQuadratic (q : ℝ[X]) : Prop :=
  q.Monic ∧ q.natDegree = 2 ∧ q.IsNonnegRealPoly

/-- Unapplied unfolding equation for `Polynomial.IsMonicNonnegQuadratic`. -/
theorem isMonicNonnegQuadratic_def :
    IsMonicNonnegQuadratic = fun q : ℝ[X] ↦ q.Monic ∧ q.natDegree = 2 ∧ q.IsNonnegRealPoly :=
  rfl

/-- Characterization of `Polynomial.IsMonicNonnegQuadratic`: `q` is monic of degree `2` and
pointwise non-negative on `ℝ`. -/
@[simp, grind =]
theorem isMonicNonnegQuadratic_iff {q : ℝ[X]} :
    q.IsMonicNonnegQuadratic ↔ q.Monic ∧ q.natDegree = 2 ∧ ∀ x : ℝ, 0 ≤ q.eval x := by
  simp [IsMonicNonnegQuadratic]

/-- A real polynomial `q : ℝ[X]` is a monic irreducible quadratic
(`Polynomial.IsMonicIrreducibleQuadratic`) if `q` is monic, `q.natDegree = 2`, and `Irreducible q`.
-/
def IsMonicIrreducibleQuadratic (q : ℝ[X]) : Prop :=
  q.Monic ∧ q.natDegree = 2 ∧ Irreducible q

/-- Unapplied unfolding equation for `Polynomial.IsMonicIrreducibleQuadratic`. -/
theorem isMonicIrreducibleQuadratic_def :
    IsMonicIrreducibleQuadratic = fun q : ℝ[X] ↦ q.Monic ∧ q.natDegree = 2 ∧ Irreducible q :=
  rfl

/-- Characterization of `Polynomial.IsMonicIrreducibleQuadratic`: `q` is monic, of degree `2`, and
irreducible over `ℝ`. -/
@[simp, grind =]
theorem isMonicIrreducibleQuadratic_iff {q : ℝ[X]} :
    q.IsMonicIrreducibleQuadratic ↔ q.Monic ∧ q.natDegree = 2 ∧ Irreducible q :=
  Iff.rfl

/-- Canonical coefficient expansion `q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0)` for any monic
degree-`2` polynomial over a ring. -/
theorem monic_natDegree_eq_two_eq {R : Type*} [Ring R] {q : R[X]} (hq : q.Monic)
    (hdeg : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  conv_lhs => rw [hq.as_sum, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one]
  abel

/-- Completed-square evaluation identity for any monic degree-`2` real polynomial. -/
theorem eval_monic_natDegree_eq_two_complete_sq {q : ℝ[X]} (hq : q.Monic) (hdeg : q.natDegree = 2)
    (x : ℝ) :
    q.eval x = (x + q.coeff 1 / 2) ^ 2 + (q.coeff 0 - (q.coeff 1 / 2) ^ 2) := by
  conv_lhs => rw [monic_natDegree_eq_two_eq hq hdeg]
  simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
  ring

/-- Completed-square decomposition for any monic degree-`2` real polynomial:
`q = (X - C (-q.coeff 1 / 2)) ^ 2 + C (q.coeff 0 - (q.coeff 1 / 2) ^ 2)`. -/
theorem monic_natDegree_eq_two_eq_complete_sq {q : ℝ[X]} (hq : q.Monic) (hdeg : q.natDegree = 2) :
    q = (X - C (-q.coeff 1 / 2)) ^ 2 + C (q.coeff 0 - (q.coeff 1 / 2) ^ 2) := by
  apply Polynomial.funext
  intro x
  rw [eval_monic_natDegree_eq_two_complete_sq hq hdeg]
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
  ring

/-- Over any ring `R`, `(X - C r) ^ 2 + C s` is monic. -/
theorem monic_X_sub_C_sq_add_C {R : Type*} [Ring R] (r s : R) :
    ((X - C r) ^ 2 + C s : R[X]).Monic := by
  nontriviality R
  have hmon_sq : ((X - C r) ^ 2 : R[X]).Monic := (monic_X_sub_C r).pow 2
  refine hmon_sq.add_of_left ?_
  rw [degree_eq_natDegree hmon_sq.ne_zero, (monic_X_sub_C r).natDegree_pow, natDegree_X_sub_C,
    mul_one]
  exact lt_of_le_of_lt degree_C_le (by norm_num)

/-- Over any nontrivial ring `R`, `(X - C r) ^ 2` has natural degree `2`. -/
@[simp, grind =]
theorem natDegree_X_sub_C_sq {R : Type*} [Ring R] [Nontrivial R] (r : R) :
    ((X - C r) ^ 2 : R[X]).natDegree = 2 := by
  rw [(monic_X_sub_C r).natDegree_pow, natDegree_X_sub_C, mul_one]

/-- Over any nontrivial ring `R`, `(X - C r) ^ 2 + C s` has natural degree `2`. -/
@[grind =]
theorem natDegree_X_sub_C_sq_add_C {R : Type*} [Ring R] [Nontrivial R] (r s : R) :
    ((X - C r) ^ 2 + C s : R[X]).natDegree = 2 := by
  simp

/-- Every squared linear polynomial `(X - C r) ^ 2` is a monic non-negative quadratic. -/
theorem isMonicNonnegQuadratic_X_sub_C_sq (r : ℝ) :
    ((X - C r) ^ 2 : ℝ[X]).IsMonicNonnegQuadratic :=
  ⟨(monic_X_sub_C r).pow 2, natDegree_X_sub_C_sq r, isNonnegRealPoly_X_sub_C_sq r⟩

/-- For `0 ≤ s`, `(X - C r) ^ 2 + C s` is a monic non-negative quadratic. -/
theorem isMonicNonnegQuadratic_X_sub_C_sq_add_C (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ((X - C r) ^ 2 + C s : ℝ[X]).IsMonicNonnegQuadratic := by
  refine ⟨monic_X_sub_C_sq_add_C r s, natDegree_X_sub_C_sq_add_C r s, fun x ↦ ?_⟩
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
  exact add_nonneg (sq_nonneg (x - r)) hs

/-- For `0 < s`, `(X - C r) ^ 2 + C s` is a monic irreducible quadratic over `ℝ`. -/
theorem isMonicIrreducibleQuadratic_X_sub_C_sq_add_C (r : ℝ) {s : ℝ} (hs : 0 < s) :
    ((X - C r) ^ 2 + C s : ℝ[X]).IsMonicIrreducibleQuadratic := by
  have hpos := isPosRealPoly_X_sub_C_sq_add_C r hs
  refine ⟨monic_X_sub_C_sq_add_C r s, natDegree_X_sub_C_sq_add_C r s,
    irreducible_of_degree_le_three_of_not_isRoot ?_ hpos.not_isRoot⟩
  rw [Finset.mem_Icc, natDegree_X_sub_C_sq_add_C]
  omega

/-- Non-vacuity witness for `Polynomial.IsMonicNonnegQuadratic`: `X ^ 2`. -/
theorem isMonicNonnegQuadratic_X_sq : (X ^ 2 : ℝ[X]).IsMonicNonnegQuadratic := by
  simpa using isMonicNonnegQuadratic_X_sub_C_sq 0

/-- Non-vacuity existential witness for `Polynomial.IsMonicNonnegQuadratic`. -/
theorem exists_isMonicNonnegQuadratic : ∃ q : ℝ[X], q.IsMonicNonnegQuadratic :=
  ⟨X ^ 2, isMonicNonnegQuadratic_X_sq⟩

/-- Non-tautology witness: `X ^ 2 - 1` is monic of degree `2` yet not a monic non-negative
quadratic. -/
theorem not_isMonicNonnegQuadratic_X_sq_sub_one :
    ¬ (X ^ 2 - 1 : ℝ[X]).IsMonicNonnegQuadratic := by
  rw [isMonicNonnegQuadratic_iff]
  rintro ⟨-, -, h⟩
  have h0 := h 0
  norm_num at h0

/-- Non-tautology existential witness for `Polynomial.IsMonicNonnegQuadratic`. -/
theorem exists_not_isMonicNonnegQuadratic : ∃ q : ℝ[X], ¬ q.IsMonicNonnegQuadratic :=
  ⟨X ^ 2 - 1, not_isMonicNonnegQuadratic_X_sq_sub_one⟩

/-- Non-vacuity witness for `Polynomial.IsMonicIrreducibleQuadratic`: `X ^ 2 + 1`. -/
theorem isMonicIrreducibleQuadratic_X_sq_add_one :
    (X ^ 2 + 1 : ℝ[X]).IsMonicIrreducibleQuadratic := by
  simpa using isMonicIrreducibleQuadratic_X_sub_C_sq_add_C 0 zero_lt_one

/-- Non-vacuity existential witness for `Polynomial.IsMonicIrreducibleQuadratic`. -/
theorem exists_isMonicIrreducibleQuadratic : ∃ q : ℝ[X], q.IsMonicIrreducibleQuadratic :=
  ⟨X ^ 2 + 1, isMonicIrreducibleQuadratic_X_sq_add_one⟩

/-- Every monic irreducible real quadratic has empty real root multiset (`q.roots = 0`). -/
theorem IsMonicIrreducibleQuadratic.roots_eq_zero {q : ℝ[X]}
    (hq : q.IsMonicIrreducibleQuadratic) : q.roots = 0 :=
  (hq.1.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hq.2.1]) (by rw [hq.2.1]; omega)).mp hq.2.2

/-- For every `r : ℝ`, `(X - C r) ^ 2` is not a monic irreducible real quadratic. -/
theorem not_isMonicIrreducibleQuadratic_X_sub_C_sq (r : ℝ) :
    ¬ ((X - C r) ^ 2 : ℝ[X]).IsMonicIrreducibleQuadratic := by
  intro hq
  have hmem : r ∈ ((X - C r) ^ 2 : ℝ[X]).roots := by
    rw [mem_roots hq.1.ne_zero]; simp
  rw [hq.roots_eq_zero] at hmem
  exact Multiset.notMem_zero r hmem

/-- Non-tautology witness: `X ^ 2` is a monic non-negative quadratic yet not irreducible. -/
theorem not_isMonicIrreducibleQuadratic_X_sq : ¬ (X ^ 2 : ℝ[X]).IsMonicIrreducibleQuadratic := by
  simpa using not_isMonicIrreducibleQuadratic_X_sub_C_sq 0

/-- Non-tautology existential witness for `Polynomial.IsMonicIrreducibleQuadratic`. -/
theorem exists_not_isMonicIrreducibleQuadratic :
    ∃ q : ℝ[X], ¬ q.IsMonicIrreducibleQuadratic :=
  ⟨X ^ 2, not_isMonicIrreducibleQuadratic_X_sq⟩

/-- Discriminant characterization of monic non-negative real quadratics: `q` is a monic
non-negative quadratic iff `q` is monic of natural degree `2` and
`discrim 1 (q.coeff 1) (q.coeff 0) ≤ 0`. -/
theorem isMonicNonnegQuadratic_iff_discrim_le_zero {q : ℝ[X]} :
    q.IsMonicNonnegQuadratic ↔
      q.Monic ∧ q.natDegree = 2 ∧ discrim 1 (q.coeff 1) (q.coeff 0) ≤ 0 := by
  rw [isMonicNonnegQuadratic_iff]
  refine and_congr_right fun hmon ↦ and_congr_right fun hnd ↦ ?_
  constructor
  · intro hnonneg
    refine discrim_le_zero fun x ↦ ?_
    have hx := hnonneg x
    rw [monic_natDegree_eq_two_eq hmon hnd] at hx
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C] at hx
    linarith [show x ^ 2 = 1 * (x * x) by ring]
  · intro hdisc x
    rw [eval_monic_natDegree_eq_two_complete_sq hmon hnd]
    rw [discrim] at hdisc
    have hrem : 0 ≤ q.coeff 0 - (q.coeff 1 / 2) ^ 2 := by linarith
    exact add_nonneg (sq_nonneg _) hrem

/-- Completed-square characterization of monic non-negative real quadratics: `q` is a monic
non-negative quadratic iff `q = (X - C r) ^ 2 + C s` for some `r s : ℝ` with `0 ≤ s`. -/
theorem isMonicNonnegQuadratic_iff_exists_sq_add_C {q : ℝ[X]} :
    q.IsMonicNonnegQuadratic ↔
      ∃ r s : ℝ, 0 ≤ s ∧ q = (X - C r) ^ 2 + C s := by
  constructor
  · rintro ⟨hmon, hnd, hnonneg⟩
    refine ⟨-q.coeff 1 / 2, q.coeff 0 - (q.coeff 1 / 2) ^ 2, ?_,
      monic_natDegree_eq_two_eq_complete_sq hmon hnd⟩
    have hv := hnonneg (-q.coeff 1 / 2)
    rw [eval_monic_natDegree_eq_two_complete_sq hmon hnd] at hv
    linarith [show (-q.coeff 1 / 2 + q.coeff 1 / 2) ^ 2 = (0 : ℝ) by ring]
  · rintro ⟨r, s, hs, rfl⟩
    exact isMonicNonnegQuadratic_X_sub_C_sq_add_C r hs

/-- Three-way equivalence characterizing monic non-negative real quadratics via non-positive
discriminant and completed-square form. -/
theorem isMonicNonnegQuadratic_tfae (q : ℝ[X]) :
    [q.IsMonicNonnegQuadratic,
      q.Monic ∧ q.natDegree = 2 ∧ discrim 1 (q.coeff 1) (q.coeff 0) ≤ 0,
      ∃ r s : ℝ, 0 ≤ s ∧ q = (X - C r) ^ 2 + C s].TFAE := by
  tfae_have 1 ↔ 2 := isMonicNonnegQuadratic_iff_discrim_le_zero
  tfae_have 1 ↔ 3 := isMonicNonnegQuadratic_iff_exists_sq_add_C
  tfae_finish

/-- A real polynomial `q : ℝ[X]` is a monic irreducible quadratic if and only if `q` is monic of
natural degree `2` and strictly positive everywhere on `ℝ`. -/
theorem isMonicIrreducibleQuadratic_iff_monic_natDegree_eq_two_isPosRealPoly {q : ℝ[X]} :
    q.IsMonicIrreducibleQuadratic ↔
      q.Monic ∧ q.natDegree = 2 ∧ q.IsPosRealPoly := by
  rw [isMonicIrreducibleQuadratic_iff]
  refine and_congr_right fun hmon ↦ and_congr_right fun hnd ↦ ?_
  constructor
  · intro hirr x
    have hroots0 : q.roots = 0 := IsMonicIrreducibleQuadratic.roots_eq_zero ⟨hmon, hnd, hirr⟩
    have hnr : ∀ y : ℝ, ¬ q.IsRoot y := by
      intro y hy
      have hmem : y ∈ q.roots := (mem_roots hmon.ne_zero).mpr hy
      rw [hroots0] at hmem
      exact Multiset.notMem_zero y hmem
    exact zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy ↦ (hnr y hy).elim) (by simp [hmon.leadingCoeff])
  · intro hpos
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ hpos.not_isRoot
    rw [Finset.mem_Icc, hnd]
    omega

/-- Every monic irreducible real quadratic is a monic non-negative quadratic. -/
theorem IsMonicIrreducibleQuadratic.isMonicNonnegQuadratic {q : ℝ[X]}
    (hq : q.IsMonicIrreducibleQuadratic) : q.IsMonicNonnegQuadratic := by
  rw [isMonicIrreducibleQuadratic_iff_monic_natDegree_eq_two_isPosRealPoly] at hq
  exact ⟨hq.1, hq.2.1, hq.2.2.isNonnegRealPoly⟩

/-- Every monic irreducible real quadratic is strictly positive on `ℝ`. -/
theorem IsMonicIrreducibleQuadratic.isPosRealPoly {q : ℝ[X]}
    (hq : q.IsMonicIrreducibleQuadratic) : q.IsPosRealPoly :=
  (isMonicIrreducibleQuadratic_iff_monic_natDegree_eq_two_isPosRealPoly.mp hq).2.2

/-- Discriminant characterization of monic irreducible real quadratics: `q` is a monic irreducible
quadratic iff `q` is monic of natural degree `2` and `discrim 1 (q.coeff 1) (q.coeff 0) < 0`. -/
theorem isMonicIrreducibleQuadratic_iff_discrim_lt_zero {q : ℝ[X]} :
    q.IsMonicIrreducibleQuadratic ↔
      q.Monic ∧ q.natDegree = 2 ∧ discrim 1 (q.coeff 1) (q.coeff 0) < 0 := by
  rw [isMonicIrreducibleQuadratic_iff_monic_natDegree_eq_two_isPosRealPoly]
  refine and_congr_right fun hmon ↦ and_congr_right fun hnd ↦ ?_
  constructor
  · intro hpos
    refine discrim_lt_zero one_ne_zero fun x ↦ ?_
    have hx := hpos x
    rw [monic_natDegree_eq_two_eq hmon hnd] at hx
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C] at hx
    linarith [show x ^ 2 = 1 * (x * x) by ring]
  · intro hdisc x
    rw [eval_monic_natDegree_eq_two_complete_sq hmon hnd]
    rw [discrim] at hdisc
    have hrem : 0 < q.coeff 0 - (q.coeff 1 / 2) ^ 2 := by linarith
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hrem

/-- Completed-square characterization of monic irreducible real quadratics: `q` is a monic
irreducible quadratic iff `q = (X - C r) ^ 2 + C s` for some `r s : ℝ` with `0 < s`. -/
theorem isMonicIrreducibleQuadratic_iff_exists_sq_add_C_pos {q : ℝ[X]} :
    q.IsMonicIrreducibleQuadratic ↔
      ∃ r s : ℝ, 0 < s ∧ q = (X - C r) ^ 2 + C s := by
  constructor
  · intro hq
    obtain ⟨hmon, hnd, hpos⟩ :=
      isMonicIrreducibleQuadratic_iff_monic_natDegree_eq_two_isPosRealPoly.mp hq
    refine ⟨-q.coeff 1 / 2, q.coeff 0 - (q.coeff 1 / 2) ^ 2, ?_,
      monic_natDegree_eq_two_eq_complete_sq hmon hnd⟩
    have hv := hpos (-q.coeff 1 / 2)
    rw [eval_monic_natDegree_eq_two_complete_sq hmon hnd] at hv
    linarith [show (-q.coeff 1 / 2 + q.coeff 1 / 2) ^ 2 = (0 : ℝ) by ring]
  · rintro ⟨r, s, hs, rfl⟩
    exact isMonicIrreducibleQuadratic_X_sub_C_sq_add_C r hs

/-- Four-way equivalence characterizing monic irreducible real quadratics via strict positivity on
`ℝ`, negative discriminant, and completed-square form with `0 < s`. -/
theorem isMonicIrreducibleQuadratic_tfae (q : ℝ[X]) :
    [q.IsMonicIrreducibleQuadratic,
      q.Monic ∧ q.natDegree = 2 ∧ q.IsPosRealPoly,
      q.Monic ∧ q.natDegree = 2 ∧ discrim 1 (q.coeff 1) (q.coeff 0) < 0,
      ∃ r s : ℝ, 0 < s ∧ q = (X - C r) ^ 2 + C s].TFAE := by
  tfae_have 1 ↔ 2 := isMonicIrreducibleQuadratic_iff_monic_natDegree_eq_two_isPosRealPoly
  tfae_have 1 ↔ 3 := isMonicIrreducibleQuadratic_iff_discrim_lt_zero
  tfae_have 1 ↔ 4 := isMonicIrreducibleQuadratic_iff_exists_sq_add_C_pos
  tfae_finish

/-- Dichotomy for monic non-negative real quadratics: every `q` satisfying
`Polynomial.IsMonicNonnegQuadratic q` is either a monic irreducible quadratic or of the form
`(X - C r) ^ 2` for some `r : ℝ`. -/
theorem IsMonicNonnegQuadratic.irreducible_or_exists_eq_X_sub_C_sq {q : ℝ[X]}
    (hq : q.IsMonicNonnegQuadratic) :
    q.IsMonicIrreducibleQuadratic ∨ ∃ r : ℝ, q = (X - C r) ^ 2 := by
  obtain ⟨r, s, hs, rfl⟩ := isMonicNonnegQuadratic_iff_exists_sq_add_C.mp hq
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · exact Or.inr ⟨r, by simp⟩
  · exact Or.inl (isMonicIrreducibleQuadratic_X_sub_C_sq_add_C r hs_pos)

/-- For every `r : ℝ`, the real root multiset of `(X - C r) ^ 2 : ℝ[X]` is `{r, r}`. -/
@[grind =]
theorem roots_X_sub_C_sq (r : ℝ) : ((X - C r) ^ 2 : ℝ[X]).roots = {r, r} := by
  rw [roots_pow, roots_X_sub_C]
  rfl

/-- `(X - C r₁) ^ 2 = (X - C r₂) ^ 2` implies `r₁ = r₂`. -/
theorem X_sub_C_sq_injective {r₁ r₂ : ℝ}
    (h : ((X - C r₁) ^ 2 : ℝ[X]) = (X - C r₂) ^ 2) : r₁ = r₂ := by
  have hr := congrArg roots h
  rw [roots_X_sub_C_sq, roots_X_sub_C_sq] at hr
  have hmem : r₁ ∈ ({r₂, r₂} : Multiset ℝ) := hr ▸ Multiset.mem_cons_self r₁ {r₁}
  simpa using hmem

/-- Strengthened dichotomy for monic non-negative real quadratics: every `q` satisfying
`Polynomial.IsMonicNonnegQuadratic q` is either a monic irreducible quadratic or of the form
`(X - C r) ^ 2` for a unique `r : ℝ`. -/
theorem IsMonicNonnegQuadratic.irreducible_or_existsUnique_eq_X_sub_C_sq {q : ℝ[X]}
    (hq : q.IsMonicNonnegQuadratic) :
    q.IsMonicIrreducibleQuadratic ∨ ∃! r : ℝ, q = (X - C r) ^ 2 := by
  rcases hq.irreducible_or_exists_eq_X_sub_C_sq with h_irr | ⟨r, rfl⟩
  · exact Or.inl h_irr
  · exact Or.inr ⟨r, rfl, fun _ hr' ↦ (X_sub_C_sq_injective hr').symm⟩

/-- Over a commutative semiring, the product of a multiset of monic polynomials is monic. -/
theorem monic_multisetProd {R : Type*} [CommSemiring R] {S : Multiset R[X]}
    (hS : ∀ q ∈ S, q.Monic) : S.prod.Monic := by
  simpa using monic_multiset_prod_of_monic S id hS

/-- Strong-induction existence of a multiset of monic non-negative real quadratics whose product
equals any monic non-negative real polynomial `p : ℝ[X]`. -/
theorem exists_multiset_monic_nonneg_quadratic {p : ℝ[X]} (hp_mon : p.Monic)
    (hp_nonneg : p.IsNonnegRealPoly) :
    ∃ Q : Multiset ℝ[X], (∀ q ∈ Q, q.IsMonicNonnegQuadratic) ∧ Q.prod = p := by
  suffices ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree = n → p.Monic → p.IsNonnegRealPoly →
      ∃ Q : Multiset ℝ[X], (∀ q ∈ Q, q.IsMonicNonnegQuadratic) ∧ Q.prod = p from
    this p.natDegree p rfl hp_mon hp_nonneg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hnd hp_mon hp_nonneg
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, by simp, by simp [hp_mon.natDegree_eq_zero.mp hnd]⟩
    · have hp1 : p ≠ 1 := fun h ↦ hn0 (by simpa [h] using hnd.symm)
      have h_ufd := leadingCoeff_mul_prod_normalizedFactors p
      rw [hp_mon.leadingCoeff, C_1, one_mul] at h_ufd
      have hne_empty : UniqueFactorizationMonoid.normalizedFactors p ≠ 0 :=
        fun hemp ↦ hp1 (by simpa [hemp] using h_ufd.symm)
      obtain ⟨f, hf_mem⟩ := Multiset.exists_mem_of_ne_zero hne_empty
      obtain ⟨hf_irr, hf_mon, hf_dvd⟩ :=
        (Polynomial.mem_normalizedFactors_iff hp_mon.ne_zero).mp hf_mem
      rcases natDegree_eq_one_or_two_of_irreducible hf_irr with hf1 | hf2
      · set r := -f.coeff 0
        have hf_eq : f = X - C r := by
          conv_lhs => rw [hf_mon.eq_X_add_C hf1]
          simp [r, sub_eq_add_neg]
        have hroot : p.IsRoot r := dvd_iff_isRoot.mp (hf_eq ▸ hf_dvd)
        have hm_pos : 0 < p.rootMultiplicity r := (rootMultiplicity_pos hp_mon.ne_zero).mpr hroot
        obtain ⟨k, hk⟩ := hp_nonneg.even_rootMultiplicity hp_mon.ne_zero r
        obtain ⟨p', hp'_eq⟩ := dvd_trans
          (pow_dvd_pow (X - C r) (show 2 ≤ p.rootMultiplicity r by omega))
          (pow_rootMultiplicity_dvd p r)
        have hmon_sq : ((X - C r) ^ 2 : ℝ[X]).Monic := (monic_X_sub_C r).pow 2
        have hp'_mon : p'.Monic := hmon_sq.of_mul_monic_left (hp'_eq ▸ hp_mon)
        have hp'_nonneg : p'.IsNonnegRealPoly := .of_mul_X_sub_C_sq (hp'_eq ▸ hp_nonneg)
        have hp'_nd : p'.natDegree + 2 = n := by
          have hmul_nd := hmon_sq.natDegree_mul hp'_mon
          rw [← hp'_eq, hnd, natDegree_X_sub_C_sq] at hmul_nd; omega
        obtain ⟨Q', hQ'_mem, hQ'_prod⟩ := ih p'.natDegree (by omega) p' rfl hp'_mon hp'_nonneg
        refine ⟨(X - C r) ^ 2 ::ₘ Q', fun q hq ↦ ?_, by rw [Multiset.prod_cons, hQ'_prod, ← hp'_eq]⟩
        rcases Multiset.mem_cons.mp hq with rfl | hq'
        · exact isMonicNonnegQuadratic_X_sub_C_sq r
        · exact hQ'_mem q hq'
      · obtain ⟨p', hp'_eq⟩ := hf_dvd
        have hf_quad : f.IsMonicIrreducibleQuadratic := ⟨hf_mon, hf2, hf_irr⟩
        have hp'_mon : p'.Monic := hf_mon.of_mul_monic_left (hp'_eq ▸ hp_mon)
        have hp'_nonneg : p'.IsNonnegRealPoly :=
          .of_mul_isPosRealPoly_left hf_quad.isPosRealPoly (hp'_eq ▸ hp_nonneg)
        have hp'_nd : p'.natDegree + 2 = n := by
          have hmul_nd := hf_mon.natDegree_mul hp'_mon
          rw [← hp'_eq, hnd, hf2] at hmul_nd; omega
        obtain ⟨Q', hQ'_mem, hQ'_prod⟩ := ih p'.natDegree (by omega) p' rfl hp'_mon hp'_nonneg
        refine ⟨f ::ₘ Q', fun q hq ↦ ?_, by rw [Multiset.prod_cons, hQ'_prod, ← hp'_eq]⟩
        rcases Multiset.mem_cons.mp hq with rfl | hq'
        · exact hf_quad.isMonicNonnegQuadratic
        · exact hQ'_mem q hq'

/-- Count of a monic irreducible real quadratic `q` in a multiset `Q` of monic non-negative
quadratics equals its multiplicity in `UniqueFactorizationMonoid.normalizedFactors Q.prod`. -/
theorem count_eq_count_normalizedFactors_of_isMonicIrreducibleQuadratic
    {Q : Multiset ℝ[X]} (hQ : ∀ r ∈ Q, r.IsMonicNonnegQuadratic)
    {q : ℝ[X]} (hq : q.IsMonicIrreducibleQuadratic) :
    Multiset.count q Q =
      Multiset.count q (UniqueFactorizationMonoid.normalizedFactors Q.prod) := by
  classical
  induction Q using Multiset.induction_on with
  | empty =>
    rw [Multiset.count_zero, Multiset.prod_zero,
      UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]
  | cons a S ih =>
    have ha : a.IsMonicNonnegQuadratic := hQ a (Multiset.mem_cons_self a S)
    have hS : ∀ b ∈ S, b.IsMonicNonnegQuadratic :=
      fun b hb ↦ hQ b (Multiset.mem_cons_of_mem hb)
    have ha0 : a ≠ 0 := ha.1.ne_zero
    have hS0 : S.prod ≠ 0 := (monic_multisetProd fun b hb ↦ (hS b hb).1).ne_zero
    rw [Multiset.prod_cons, Multiset.count_cons, ih hS,
      UniqueFactorizationMonoid.normalizedFactors_mul ha0 hS0, Multiset.count_add]
    rcases ha.irreducible_or_exists_eq_X_sub_C_sq with ha_irr | ⟨r, rfl⟩
    · rw [UniqueFactorizationMonoid.normalizedFactors_irreducible ha_irr.2.2,
        ha_irr.1.normalize_eq_self, Multiset.count_singleton]
      by_cases hqa : q = a
      · subst hqa; simp [add_comm]
      · simp [hqa]
    · rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C r),
        (monic_X_sub_C r).normalize_eq_self, Multiset.nsmul_singleton, Multiset.count_replicate]
      have hne_lin : X - C r ≠ q := by
        intro heq
        have hnd := hq.2.1
        rw [← heq, natDegree_X_sub_C] at hnd
        omega
      have hne_sq : q ≠ (X - C r) ^ 2 :=
        fun h ↦ not_isMonicIrreducibleQuadratic_X_sub_C_sq r (h ▸ hq)
      rw [ite_eq_right hne_lin, ite_eq_right hne_sq, zero_add, add_zero]

/-- Count of `(X - C r) ^ 2` in a multiset `Q` of monic non-negative quadratics equals half the
multiplicity of `r` in `Q.prod.roots`. -/
theorem count_X_sub_C_sq_eq_half_count_roots {Q : Multiset ℝ[X]}
    (hQ : ∀ q ∈ Q, q.IsMonicNonnegQuadratic) (r : ℝ) :
    2 * Multiset.count ((X - C r) ^ 2 : ℝ[X]) Q = Multiset.count r Q.prod.roots := by
  classical
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have ha : a.IsMonicNonnegQuadratic := hQ a (Multiset.mem_cons_self a S)
    have hS : ∀ b ∈ S, b.IsMonicNonnegQuadratic :=
      fun b hb ↦ hQ b (Multiset.mem_cons_of_mem hb)
    have ha0 : a ≠ 0 := ha.1.ne_zero
    have hS0 : S.prod ≠ 0 := (monic_multisetProd fun b hb ↦ (hS b hb).1).ne_zero
    rw [Multiset.prod_cons, Multiset.count_cons, mul_add, ih hS,
      roots_mul (mul_ne_zero ha0 hS0), Multiset.count_add]
    rcases ha.irreducible_or_exists_eq_X_sub_C_sq with ha_irr | ⟨r_a, rfl⟩
    · have hne : (X - C r) ^ 2 ≠ a :=
        fun h ↦ not_isMonicIrreducibleQuadratic_X_sub_C_sq r (h.symm ▸ ha_irr)
      rw [ha_irr.roots_eq_zero, Multiset.count_zero, zero_add, ite_eq_right hne, mul_zero, add_zero]
    · rw [roots_X_sub_C_sq]
      by_cases hrr : r = r_a
      · subst hrr
        have hc2 : Multiset.count r ({r, r} : Multiset ℝ) = 2 := by simp
        rw [hc2, ite_eq_left rfl, mul_one, add_comm]
      · have hc0 : Multiset.count r ({r_a, r_a} : Multiset ℝ) = 0 := by simp [hrr]
        have hsq_ne : ((X - C r) ^ 2 : ℝ[X]) ≠ (X - C r_a) ^ 2 :=
          fun heq ↦ hrr (X_sub_C_sq_injective heq)
        rw [hc0, zero_add, ite_eq_right hsq_ne, mul_zero, add_zero]

/-- Uniqueness of the multiset of monic non-negative real quadratics: if `Q₁` and `Q₂` consist of
monic non-negative quadratics and `Q₁.prod = Q₂.prod`, then `Q₁ = Q₂`. -/
theorem multiset_monic_nonneg_quadratic_unique {Q₁ Q₂ : Multiset ℝ[X]}
    (hQ₁ : ∀ q ∈ Q₁, q.IsMonicNonnegQuadratic) (hQ₂ : ∀ q ∈ Q₂, q.IsMonicNonnegQuadratic)
    (hprod : Q₁.prod = Q₂.prod) : Q₁ = Q₂ := by
  classical
  ext q
  by_cases hq : q.IsMonicNonnegQuadratic
  · rcases hq.irreducible_or_exists_eq_X_sub_C_sq with hq_irr | ⟨r, rfl⟩
    · rw [count_eq_count_normalizedFactors_of_isMonicIrreducibleQuadratic hQ₁ hq_irr,
        count_eq_count_normalizedFactors_of_isMonicIrreducibleQuadratic hQ₂ hq_irr, hprod]
    · have h1 := count_X_sub_C_sq_eq_half_count_roots hQ₁ r
      have h2 := count_X_sub_C_sq_eq_half_count_roots hQ₂ r
      rw [hprod] at h1
      omega
  · have hc1 : Multiset.count q Q₁ = 0 := Multiset.count_eq_zero.mpr fun hm ↦ hq (hQ₁ q hm)
    have hc2 : Multiset.count q Q₂ = 0 := Multiset.count_eq_zero.mpr fun hm ↦ hq (hQ₂ q hm)
    rw [hc1, hc2]

/-- **Monic Non-Negative Real Quadratic Factorization Theorem**: a real polynomial `p : ℝ[X]` is
monic and pointwise non-negative on `ℝ` if and only if there exists a (necessarily unique) multiset
`Q : Multiset ℝ[X]` of monic non-negative real quadratics such that `Q.prod = p`. -/
theorem monic_and_isNonnegRealPoly_iff_exists_multiset_quadratic {p : ℝ[X]} :
    p.Monic ∧ p.IsNonnegRealPoly ↔
      ∃ Q : Multiset ℝ[X], (∀ q ∈ Q, q.IsMonicNonnegQuadratic) ∧ Q.prod = p := by
  constructor
  · rintro ⟨hp_mon, hp_nonneg⟩
    exact exists_multiset_monic_nonneg_quadratic hp_mon hp_nonneg
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨monic_multisetProd fun q hq ↦ (hQ q hq).1,
      isNonnegRealPoly_multisetProd fun q hq ↦ (hQ q hq).2.2⟩

/-- Existence and uniqueness of the multiset of monic non-negative real quadratics whose product is
a given monic non-negative real polynomial `p : ℝ[X]`. -/
theorem existsUnique_multiset_monic_nonneg_quadratic {p : ℝ[X]} (hp_mon : p.Monic)
    (hp_nonneg : p.IsNonnegRealPoly) :
    ∃! Q : Multiset ℝ[X], (∀ q ∈ Q, q.IsMonicNonnegQuadratic) ∧ Q.prod = p := by
  obtain ⟨Q, hQ, hprod⟩ := exists_multiset_monic_nonneg_quadratic hp_mon hp_nonneg
  exact ⟨Q, ⟨hQ, hprod⟩, fun Q' ⟨hQ', hprod'⟩ ↦
    multiset_monic_nonneg_quadratic_unique hQ' hQ (hprod'.trans hprod.symm)⟩

/-- **Monic Strictly Positive Real Quadratic Factorization Theorem**: a real polynomial `p : ℝ[X]`
is monic and strictly positive on `ℝ` if and only if there exists a (necessarily unique) multiset
`Q : Multiset ℝ[X]` of monic irreducible real quadratics such that `Q.prod = p`. -/
theorem monic_and_isPosRealPoly_iff_exists_multiset_irreducible_quadratic {p : ℝ[X]} :
    p.Monic ∧ p.IsPosRealPoly ↔
      ∃ Q : Multiset ℝ[X], (∀ q ∈ Q, q.IsMonicIrreducibleQuadratic) ∧ Q.prod = p := by
  constructor
  · rintro ⟨hp_mon, hp_pos⟩
    obtain ⟨Q, hQ, rfl⟩ := exists_multiset_monic_nonneg_quadratic hp_mon hp_pos.isNonnegRealPoly
    refine ⟨Q, fun q hq ↦ ?_, rfl⟩
    rcases (hQ q hq).irreducible_or_exists_eq_X_sub_C_sq with h_irr | ⟨r, rfl⟩
    · exact h_irr
    · exfalso
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hq
      have hev := hp_pos r
      rw [hR, Multiset.prod_cons, eval_mul] at hev
      simp only [eval_pow, eval_sub, eval_X, eval_C, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, lt_self_iff_false] at hev
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨monic_multisetProd fun q hq ↦ (hQ q hq).1,
      isPosRealPoly_multisetProd fun q hq ↦ (hQ q hq).isPosRealPoly⟩

/-- Existence and uniqueness of the multiset of monic irreducible real quadratics whose product is
a given monic strictly positive real polynomial `p : ℝ[X]`. -/
theorem existsUnique_multiset_monic_irreducible_quadratic {p : ℝ[X]} (hp_mon : p.Monic)
    (hp_pos : p.IsPosRealPoly) :
    ∃! Q : Multiset ℝ[X], (∀ q ∈ Q, q.IsMonicIrreducibleQuadratic) ∧ Q.prod = p := by
  obtain ⟨Q, hQ, hprod⟩ :=
    monic_and_isPosRealPoly_iff_exists_multiset_irreducible_quadratic.mp ⟨hp_mon, hp_pos⟩
  refine ⟨Q, ⟨hQ, hprod⟩, fun Q' ⟨hQ', hprod'⟩ ↦ ?_⟩
  exact multiset_monic_nonneg_quadratic_unique
    (fun q hq ↦ (hQ' q hq).isMonicNonnegQuadratic)
    (fun q hq ↦ (hQ q hq).isMonicNonnegQuadratic)
    (hprod'.trans hprod.symm)

/-- Degree-cardinality relation: if `Q` is a multiset of monic non-negative quadratics, then
`Q.prod.natDegree = 2 * Multiset.card Q`. -/
theorem natDegree_prod_of_isMonicNonnegQuadratic {Q : Multiset ℝ[X]}
    (hQ : ∀ q ∈ Q, q.IsMonicNonnegQuadratic) :
    Q.prod.natDegree = 2 * Multiset.card Q := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons q S ih =>
    have hq : q.IsMonicNonnegQuadratic := hQ q (Multiset.mem_cons_self q S)
    have hS : ∀ r ∈ S, r.IsMonicNonnegQuadratic :=
      fun r hr ↦ hQ r (Multiset.mem_cons_of_mem hr)
    have hS_mon : S.prod.Monic := monic_multisetProd fun r hr ↦ (hS r hr).1
    rw [Multiset.prod_cons, Multiset.card_cons, hq.1.natDegree_mul hS_mon, hq.2.1, ih hS]
    ring

/-- Canonical multiset of monic non-negative real quadratics factoring `p : ℝ[X]` when `p` is monic
and pointwise non-negative on `ℝ` (and `0` otherwise). -/
noncomputable def monicNonnegQuadraticFactors (p : ℝ[X]) : Multiset ℝ[X] :=
  dite (p.Monic ∧ p.IsNonnegRealPoly) (h := Classical.propDecidable _)
    (fun h ↦ (exists_multiset_monic_nonneg_quadratic h.1 h.2).choose) (fun _ ↦ 0)

/-- Unfolding equation for `Polynomial.monicNonnegQuadraticFactors`. -/
theorem monicNonnegQuadraticFactors_def (p : ℝ[X]) :
    p.monicNonnegQuadraticFactors =
      dite (p.Monic ∧ p.IsNonnegRealPoly) (h := Classical.propDecidable _)
        (fun h ↦ (exists_multiset_monic_nonneg_quadratic h.1 h.2).choose) (fun _ ↦ 0) :=
  rfl

/-- Outside monic pointwise non-negative polynomials, `Polynomial.monicNonnegQuadraticFactors`
returns `0`. -/
@[grind =]
theorem monicNonnegQuadraticFactors_of_not {p : ℝ[X]}
    (h : ¬ (p.Monic ∧ p.IsNonnegRealPoly)) :
    p.monicNonnegQuadraticFactors = 0 := by
  rw [monicNonnegQuadraticFactors_def, dite_eq_right h]

/-- The zero polynomial is not monic, so `Polynomial.monicNonnegQuadraticFactors 0` defaults to
`0`. -/
@[simp, grind =]
theorem monicNonnegQuadraticFactors_zero :
    (0 : ℝ[X]).monicNonnegQuadraticFactors = 0 :=
  monicNonnegQuadraticFactors_of_not fun h ↦ h.1.ne_zero rfl

/-- Every element of `Polynomial.monicNonnegQuadraticFactors p` is a monic non-negative real
quadratic. -/
theorem mem_monicNonnegQuadraticFactors {p q : ℝ[X]}
    (hq : q ∈ p.monicNonnegQuadraticFactors) : q.IsMonicNonnegQuadratic := by
  rw [monicNonnegQuadraticFactors_def] at hq
  split_ifs at hq with h
  · exact (exists_multiset_monic_nonneg_quadratic h.1 h.2).choose_spec.1 q hq
  · exact (Multiset.notMem_zero q hq).elim

/-- For any monic non-negative real polynomial `p`, the product of
`Polynomial.monicNonnegQuadraticFactors p` equals `p`. -/
theorem prod_monicNonnegQuadraticFactors {p : ℝ[X]} (hp_mon : p.Monic)
    (hp_nonneg : p.IsNonnegRealPoly) :
    p.monicNonnegQuadraticFactors.prod = p := by
  have h : p.Monic ∧ p.IsNonnegRealPoly := ⟨hp_mon, hp_nonneg⟩
  rw [monicNonnegQuadraticFactors_def, dite_eq_left h]
  exact (exists_multiset_monic_nonneg_quadratic h.1 h.2).choose_spec.2

/-- Uniqueness characterization of `Polynomial.monicNonnegQuadraticFactors p`: any multiset `Q` of
monic non-negative real quadratics with `Q.prod = p` equals `p.monicNonnegQuadraticFactors`. -/
theorem eq_monicNonnegQuadraticFactors_of_prod_eq {p : ℝ[X]} {Q : Multiset ℝ[X]}
    (hQ : ∀ q ∈ Q, q.IsMonicNonnegQuadratic) (hprod : Q.prod = p) :
    Q = p.monicNonnegQuadraticFactors := by
  have hp : p.Monic ∧ p.IsNonnegRealPoly :=
    monic_and_isNonnegRealPoly_iff_exists_multiset_quadratic.mpr ⟨Q, hQ, hprod⟩
  exact multiset_monic_nonneg_quadratic_unique hQ
    (fun _ hq ↦ mem_monicNonnegQuadraticFactors hq)
    (hprod.trans (prod_monicNonnegQuadraticFactors hp.1 hp.2).symm)

/-- The constant polynomial `1` factors as the empty multiset of monic non-negative quadratics. -/
@[simp, grind =]
theorem monicNonnegQuadraticFactors_one :
    (1 : ℝ[X]).monicNonnegQuadraticFactors = 0 :=
  (eq_monicNonnegQuadraticFactors_of_prod_eq (by simp) Multiset.prod_zero).symm

/-- When `p` is monic and strictly positive on `ℝ`, every element of
`Polynomial.monicNonnegQuadraticFactors p` is a monic irreducible real quadratic. -/
theorem isMonicIrreducibleQuadratic_of_mem_monicNonnegQuadraticFactors {p q : ℝ[X]}
    (hp_mon : p.Monic) (hp_pos : p.IsPosRealPoly)
    (hq : q ∈ p.monicNonnegQuadraticFactors) : q.IsMonicIrreducibleQuadratic := by
  obtain ⟨Q, hQ, hprod⟩ :=
    monic_and_isPosRealPoly_iff_exists_multiset_irreducible_quadratic.mp ⟨hp_mon, hp_pos⟩
  have hQ_eq : Q = p.monicNonnegQuadraticFactors :=
    eq_monicNonnegQuadraticFactors_of_prod_eq
      (fun r hr ↦ (hQ r hr).isMonicNonnegQuadratic) hprod
  exact hQ q (hQ_eq.symm ▸ hq)

/-- Cardinality formula `2 * card (p.monicNonnegQuadraticFactors) = p.natDegree` for monic
non-negative real polynomials. -/
theorem two_mul_card_monicNonnegQuadraticFactors {p : ℝ[X]} (hp_mon : p.Monic)
    (hp_nonneg : p.IsNonnegRealPoly) :
    2 * Multiset.card p.monicNonnegQuadraticFactors = p.natDegree := by
  have hnd := natDegree_prod_of_isMonicNonnegQuadratic
    (Q := p.monicNonnegQuadraticFactors) fun _ hq ↦ mem_monicNonnegQuadraticFactors hq
  rw [prod_monicNonnegQuadraticFactors hp_mon hp_nonneg] at hnd
  exact hnd.symm

end RealQuadraticFactorization

end Polynomial
