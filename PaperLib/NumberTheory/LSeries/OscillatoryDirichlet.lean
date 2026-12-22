module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Dirichlet Series and Rational Generating Functions

This module develops finite forward differences, iterated summation by parts, uniform decay
estimates for forward differences of `(n + x) ^ (-s)`, holomorphic continuation of oscillatory
polynomial-weighted Dirichlet series `∑' k, P(k) * (k + x) ^ (-s) * w ^ k` for `‖w‖ ≤ 1, w ≠ 1`,
and the rational generating-function bridge yielding analytic continuation to
`{s : ℂ | -1 < s.re}` with exact evaluation at `s = 0` under standard Lean axioms.

## Main declarations

- `forwardDiff`, `forwardDiff_zero`, `forwardDiff_succ`, `forwardDiff_eq_sum_choose`,
  `forwardDiff_polynomial_eq_zero`, `forwardDiff_choose_at_zero`, `discreteLeibniz`,
  `summationByParts_range`, `tsum_eq_summationByParts`: universe-polymorphic forward difference
  calculus and finite/infinite summation by parts.
- `cpowTerm`, `forwardDiff_cpowTerm_succ_eq_integral`, `norm_forwardDiff_cpowTerm_le`,
  `norm_forwardDiff_poly_mul_cpowTerm_le`: 1D integral recursion and uniform half-plane bounds for
  forward differences of `k ↦ P(k) * (k + x) ^ (-s)`.
- `oscillatoryDirichletCont`, `differentiableOn_oscillatoryDirichletCont`,
  `analyticOnNhd_oscillatoryDirichletCont`, `hasSum_oscillatoryDirichletCont`,
  `oscillatoryDirichletCont_eq_tsum`, `oscillatoryDirichletCont_zero`: holomorphic continuation of
  `∑' k, P(k) * (k + x) ^ (-s) * w ^ k` to `{s : ℂ | P.natDegree + 1 - m < s.re}` and closed-form
  value at `s = 0`.
- `coeff_eq_of_rational_gf`, `analyticContinuation_zero_of_rational_gf`,
  `eqOn_of_hasSum_right_half_plane`, `eq_eval_one_div_prod_of_analyticContinuation`:
  partial-fraction and power-series coefficient decomposition for rational generating functions,
  analytic continuation of `∑' k, f k * (k + x) ^ (-s)` to `{s : ℂ | -1 < s.re}`, uniqueness,
  and exact value `A(1) / ∏ (1 - w)` at `s = 0`.

## References

* Sanchita Sharma, *Second-Jet Equivariant $η$ Separations on Lens Spaces*, arXiv:2606.06403
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Set
open scoped Topology

namespace OscillatoryDirichlet

section ForwardDifferences

/-- Iterated forward difference operator `Δ^m f` on sequences `ℕ → α`, defined recursively by
`Δ^0 f = f` and `Δ^(m+1) f k = Δ^m f (k + 1) - Δ^m f k`. -/
def forwardDiff {α : Type*} [AddCommGroup α] : ℕ → (ℕ → α) → (ℕ → α)
  | 0, f => f
  | m + 1, f => fun k ↦ forwardDiff m f (k + 1) - forwardDiff m f k

/-- Definitional unfolding of `forwardDiff`. -/
theorem forwardDiff_def {α : Type*} [AddCommGroup α] (m : ℕ) (f : ℕ → α) :
    forwardDiff m f =
      match m with
      | 0 => f
      | k + 1 => fun n ↦ forwardDiff k f (n + 1) - forwardDiff k f n := by
  cases m <;> rfl

/-- Zeroth forward difference is the identity on sequences. -/
@[simp, grind =] theorem forwardDiff_zero {α : Type*} [AddCommGroup α] (f : ℕ → α) :
    forwardDiff 0 f = f := by rfl

/-- Inductive step of `forwardDiff` at index `k`. -/
@[simp, grind =] theorem forwardDiff_succ {α : Type*} [AddCommGroup α] (m : ℕ) (f : ℕ → α)
    (k : ℕ) :
    forwardDiff (m + 1) f k = forwardDiff m f (k + 1) - forwardDiff m f k := by rfl

/-- First forward difference `(Δ^1 f) k = f (k + 1) - f k`. -/
theorem forwardDiff_one {α : Type*} [AddCommGroup α] (f : ℕ → α) (k : ℕ) :
    forwardDiff 1 f k = f (k + 1) - f k := by rfl

/-- Commutativity of iteration: `Δ^(m+1) f = Δ^m (Δ^1 f)`. -/
theorem forwardDiff_succ_right {α : Type*} [AddCommGroup α] (m : ℕ) (f : ℕ → α) (k : ℕ) :
    forwardDiff (m + 1) f k = forwardDiff m (fun n ↦ f (n + 1) - f n) k := by
  induction m generalizing k with
  | zero => rw [forwardDiff_one, forwardDiff_zero]
  | succ m ih => rw [forwardDiff_succ, ih (k + 1), ih k, forwardDiff_succ]

/-- Shift equivariance of `forwardDiff`. -/
theorem forwardDiff_shift {α : Type*} [AddCommGroup α] (m : ℕ) (f : ℕ → α) (a k : ℕ) :
    forwardDiff m (fun n ↦ f (n + a)) k = forwardDiff m f (k + a) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => simp only [forwardDiff_succ]; rw [ih (k + 1), ih k, Nat.add_right_comm]

/-- Additivity of `forwardDiff`. -/
@[simp, grind =] theorem forwardDiff_add {α : Type*} [AddCommGroup α] (m : ℕ) (f g : ℕ → α) :
    forwardDiff m (f + g) = forwardDiff m f + forwardDiff m g := by
  induction m with
  | zero => simp
  | succ m ih => ext k; simp only [forwardDiff_succ, ih, Pi.add_apply]; abel

/-- Negation equivariance of `forwardDiff`. -/
@[simp, grind =] theorem forwardDiff_neg {α : Type*} [AddCommGroup α] (m : ℕ) (f : ℕ → α) :
    forwardDiff m (-f) = -forwardDiff m f := by
  induction m with
  | zero => simp
  | succ m ih => ext k; simp only [forwardDiff_succ, ih, Pi.neg_apply]; abel

/-- Subtractivity of `forwardDiff`. -/
theorem forwardDiff_sub {α : Type*} [AddCommGroup α] (m : ℕ) (f g : ℕ → α) :
    forwardDiff m (f - g) = forwardDiff m f - forwardDiff m g := by
  rw [sub_eq_add_neg, forwardDiff_add, forwardDiff_neg, ← sub_eq_add_neg]

/-- Scalar linearity of `forwardDiff`. -/
@[simp, grind =] theorem forwardDiff_smul {R α : Type*} [Ring R] [AddCommGroup α] [Module R α]
    (m : ℕ) (c : R) (f : ℕ → α) :
    forwardDiff m (c • f) = c • forwardDiff m f := by
  induction m with
  | zero => simp
  | succ m ih => ext k; simp only [forwardDiff_succ, ih, Pi.smul_apply, smul_sub]

private lemma forwardDiff_zero_fun {α : Type*} [AddCommGroup α] (m : ℕ) :
    forwardDiff m (0 : ℕ → α) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => ext k; simp [forwardDiff_succ, ih]

/-- Finite-sum linearity of `forwardDiff`. -/
@[simp, grind =] theorem forwardDiff_sum {α ι : Type*} [AddCommGroup α] (m : ℕ) (s : Finset ι)
    (f : ι → ℕ → α) :
    forwardDiff m (∑ i ∈ s, f i) = ∑ i ∈ s, forwardDiff m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [forwardDiff_zero_fun]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, forwardDiff_add, ih]

/-- Closed-form binomial expansion of `forwardDiff m f k`. -/
theorem forwardDiff_eq_sum_choose {α : Type*} [AddCommGroup α] (m : ℕ) (f : ℕ → α) (k : ℕ) :
    forwardDiff m f k =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - j) • (m.choose j • f (k + j)) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [forwardDiff_succ, ih (k + 1), ih k, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hA : (∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - j) • (m.choose j • f (k + 1 + j))) =
        (∑ j ∈ Finset.range m, (-1 : ℤ) ^ (m - j) • (m.choose j • f (k + (j + 1)))) +
          f (k + (m + 1)) := by
      rw [Finset.sum_range_succ]; simp [Nat.add_assoc, Nat.add_comm 1]
    have hB : (∑ j ∈ Finset.range (m + 1),
          -((-1 : ℤ) ^ (m - j) • (m.choose j • f (k + j)))) =
        (∑ j ∈ Finset.range m,
          (-1 : ℤ) ^ (m - j) • (m.choose (j + 1) • f (k + (j + 1)))) +
          (-1 : ℤ) ^ (m + 1) • f k := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < m := Finset.mem_range.mp hj
        rw [← neg_zsmul]
        congr 2
        rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ', neg_one_mul]
      · rw [Nat.sub_zero, Nat.choose_zero_right, one_nsmul, add_zero, ← neg_zsmul, pow_succ',
          neg_one_mul]
    have hR : (∑ j ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ (m + 1 - j) • ((m + 1).choose j • f (k + j))) =
        (∑ j ∈ Finset.range m,
          (-1 : ℤ) ^ (m - j) • ((m + 1).choose (j + 1) • f (k + (j + 1)))) +
          f (k + (m + 1)) + (-1 : ℤ) ^ (m + 1) • f k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, pow_zero, one_zsmul, Nat.choose_self, one_nsmul, Nat.sub_zero,
        Nat.choose_zero_right, add_zero, Nat.succ_sub_succ_eq_sub]
      abel
    have hmid : (∑ j ∈ Finset.range m, (-1 : ℤ) ^ (m - j) • (m.choose j • f (k + (j + 1)))) +
        (∑ j ∈ Finset.range m, (-1 : ℤ) ^ (m - j) • (m.choose (j + 1) • f (k + (j + 1)))) =
        ∑ j ∈ Finset.range m,
          (-1 : ℤ) ^ (m - j) • ((m + 1).choose (j + 1) • f (k + (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_add, ← add_nsmul, Nat.choose_succ_succ', add_comm (m.choose j)]
    rw [hA, hB, hR, ← hmid]
    abel

private noncomputable def polyDiff (P : Polynomial ℂ) : Polynomial ℂ :=
  P.comp (Polynomial.X + 1) - P

private lemma iterate_polyDiff_zero (m : ℕ) : polyDiff^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply, polyDiff, ih]

private lemma iterate_polyDiff_eval (P : Polynomial ℂ) (j n : ℕ) :
    (polyDiff^[j] P).eval (n : ℂ) = forwardDiff j (fun k ↦ P.eval (k : ℂ)) n := by
  induction j generalizing P n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih (polyDiff P) n, forwardDiff_succ_right]
    congr 1; ext k; simp [polyDiff, Polynomial.eval_comp, Nat.cast_add, Nat.cast_one]

private lemma polyDiff_natDegree_le (P : Polynomial ℂ) :
    (polyDiff P).natDegree ≤ P.natDegree - 1 := by
  by_cases h0 : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, polyDiff, Polynomial.C_comp, sub_self]
    simp
  · have hdeg : (Polynomial.X + 1 : Polynomial ℂ).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    have hcomp_deg : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_comp, hdeg, mul_one]
    have hcomp_lead : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by simp [hdeg]), ← Polynomial.C_1,
        Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
    have hle : (polyDiff P).natDegree ≤ P.natDegree :=
      (Polynomial.natDegree_sub_le _ _).trans (by rw [hcomp_deg, max_self])
    have hne : (polyDiff P).natDegree ≠ P.natDegree := fun heq ↦ by
      have hc : (polyDiff P).coeff P.natDegree = 0 := by
        rw [polyDiff, Polynomial.coeff_sub, ← Polynomial.leadingCoeff, ← hcomp_deg,
          ← Polynomial.leadingCoeff, hcomp_lead, sub_self]
      have hz : polyDiff P = 0 :=
        Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hc])
      rw [hz, Polynomial.natDegree_zero] at heq; exact h0 heq.symm
    exact Nat.le_pred_of_lt (lt_of_le_of_ne hle hne)

private lemma iterate_polyDiff_natDegree_le (P : Polynomial ℂ) (j : ℕ) :
    (polyDiff^[j] P).natDegree ≤ P.natDegree - j := by
  induction j generalizing P with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (by
      simpa [Nat.sub_sub, Nat.add_comm 1] using Nat.sub_le_sub_right (polyDiff_natDegree_le P) j)

private lemma iterate_polyDiff_eq_zero_of_lt {P : Polynomial ℂ} {m : ℕ} (hm : P.natDegree < m) :
    polyDiff^[m] P = 0 := by
  induction m generalizing P with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, polyDiff, Polynomial.C_comp, sub_self]
      exact iterate_polyDiff_zero m
    · exact ih (lt_of_le_of_lt (polyDiff_natDegree_le P) (by omega))

/-- The `m`-th forward difference of any polynomial of degree `< m` vanishes identically. -/
theorem forwardDiff_polynomial_eq_zero (P : Polynomial ℂ) {m : ℕ} (hm : P.natDegree < m)
    (k : ℕ) :
    forwardDiff m (fun n ↦ P.eval (n : ℂ)) k = 0 := by
  rw [← iterate_polyDiff_eval P m k, iterate_polyDiff_eq_zero_of_lt hm, Polynomial.eval_zero]

/-- Forward differences of the rising binomial sequence `n ↦ Nat.choose (n + r) r`. -/
theorem forwardDiff_choose (r j k : ℕ) :
    forwardDiff j (fun n : ℕ ↦ ((n + r).choose r : ℂ)) k =
      if j ≤ r then ((k + r).choose (r - j) : ℂ) else 0 := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [forwardDiff_succ, ih (k + 1), ih k]
    by_cases hj1 : j + 1 ≤ r
    · have hj : j ≤ r := Nat.le_of_succ_le hj1
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), ite_eq_left_iff.mpr (fun h ↦ (h hj1).elim)]
      have hrj : r - j = (r - (j + 1)) + 1 := by omega
      rw [hrj, show k + 1 + r = (k + r) + 1 by omega]
      rw [Nat.choose_succ_succ (k + r) (r - (j + 1))]; push_cast; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hj1 h).elim)]
      by_cases hj : j ≤ r
      · have hjr : j = r := by omega
        subst hjr; simp
      · simp [hj]

/-- Evaluation at `0` of forward differences of `k ↦ Nat.choose (k + r) r`. -/
theorem forwardDiff_choose_at_zero (r j : ℕ) :
    forwardDiff j (fun k : ℕ ↦ ((k + r).choose r : ℂ)) 0 =
      if j ≤ r then (r.choose j : ℂ) else 0 := by
  rw [forwardDiff_choose r j 0, zero_add]
  split_ifs with h
  · rw [Nat.choose_symm h]
  · rfl

/-- Discrete Leibniz rule for forward differences of a pointwise product. -/
theorem discreteLeibniz {R : Type*} [CommRing R] (m : ℕ) (f g : ℕ → R) (n : ℕ) :
    forwardDiff m (fun k ↦ f k * g k) n =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : R) * forwardDiff j f n * forwardDiff (m - j) g (n + j) := by
  induction m generalizing f g n with
  | zero => simp
  | succ m ih =>
    have hstep : forwardDiff (m + 1) (fun k ↦ f k * g k) n =
        forwardDiff m (fun k ↦ forwardDiff 1 f k * g (k + 1)) n +
          forwardDiff m (fun k ↦ f k * forwardDiff 1 g k) n := by
      rw [forwardDiff_succ_right]
      have hc : (fun k ↦ f (k + 1) * g (k + 1) - f k * g k) =
          (fun k ↦ forwardDiff 1 f k * g (k + 1)) + (fun k ↦ f k * forwardDiff 1 g k) := by
        ext k; simp only [Pi.add_apply, forwardDiff_one]; ring
      rw [hc, forwardDiff_add, Pi.add_apply]
    rw [hstep, ih (forwardDiff 1 f) (fun k ↦ g (k + 1)) n, ih f (forwardDiff 1 g) n]
    have hA : (∑ j ∈ Finset.range (m + 1), (m.choose j : R) *
          forwardDiff j (forwardDiff 1 f) n * forwardDiff (m - j) (fun k ↦ g (k + 1)) (n + j)) =
        (∑ j ∈ Finset.range m, (m.choose j : R) *
            forwardDiff (j + 1) f n * forwardDiff (m - j) g (n + (j + 1))) +
          forwardDiff (m + 1) f n * g (n + (m + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, forwardDiff_zero]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : forwardDiff j (forwardDiff 1 f) n = forwardDiff (j + 1) f n := by
          rw [forwardDiff_succ_right]; rfl
        rw [h1, forwardDiff_shift (m - j) g 1 (n + j), Nat.add_assoc n j 1]
      · have h1 : forwardDiff m (forwardDiff 1 f) n = forwardDiff (m + 1) f n := by
          rw [forwardDiff_succ_right]; rfl
        rw [one_mul, h1, Nat.add_assoc]
    have hB : (∑ j ∈ Finset.range (m + 1), (m.choose j : R) *
          forwardDiff j f n * forwardDiff (m - j) (forwardDiff 1 g) (n + j)) =
        (∑ j ∈ Finset.range m, (m.choose (j + 1) : R) *
            forwardDiff (j + 1) f n * forwardDiff (m - j) g (n + (j + 1))) +
          f n * forwardDiff (m + 1) g n := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < m := Finset.mem_range.mp hj
        have h1 : forwardDiff (m - (j + 1)) (forwardDiff 1 g) (n + (j + 1)) =
            forwardDiff (m - j) g (n + (j + 1)) := by
          rw [show m - j = (m - (j + 1)) + 1 by omega, forwardDiff_succ_right]; rfl
        rw [h1]
      · have h1 : forwardDiff m (forwardDiff 1 g) n = forwardDiff (m + 1) g n := by
          rw [forwardDiff_succ_right]; rfl
        simp [h1]
    have hR : (∑ j ∈ Finset.range (m + 2),
          ((m + 1).choose j : R) * forwardDiff j f n * forwardDiff (m + 1 - j) g (n + j)) =
        (∑ j ∈ Finset.range m, ((m + 1).choose (j + 1) : R) *
            forwardDiff (j + 1) f n * forwardDiff (m - j) g (n + (j + 1))) +
          forwardDiff (m + 1) f n * g (n + (m + 1)) + f n * forwardDiff (m + 1) g n := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, forwardDiff_zero,
        Nat.choose_zero_right, one_mul, Nat.sub_zero, add_zero, Nat.succ_sub_succ_eq_sub]
      ring
    have hmid : (∑ j ∈ Finset.range m, (m.choose j : R) *
            forwardDiff (j + 1) f n * forwardDiff (m - j) g (n + (j + 1))) +
        (∑ j ∈ Finset.range m, (m.choose (j + 1) : R) *
            forwardDiff (j + 1) f n * forwardDiff (m - j) g (n + (j + 1))) =
        ∑ j ∈ Finset.range m, ((m + 1).choose (j + 1) : R) *
            forwardDiff (j + 1) f n * forwardDiff (m - j) g (n + (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ' m j]; push_cast; ring
    rw [hA, hB, hR]
    linear_combination hmid

/-- Finite summation by parts on `Finset.range N`. -/
theorem summationByParts_range {R : Type*} [CommRing R] (f : ℕ → R) (w : R) (N : ℕ) :
    (1 - w) * ∑ k ∈ Finset.range N, f k * w ^ k =
      f 0 - f N * w ^ N + ∑ k ∈ Finset.range N, forwardDiff 1 f k * w ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, forwardDiff_one]
    ring

/-- Infinite summation by parts for `‖w‖ ≤ 1`, `w ≠ 1` when `f k → 0` and both series are
summable. -/
theorem tsum_eq_summationByParts {f : ℕ → ℂ} {w : ℂ} (hw_norm : ‖w‖ ≤ 1) (hw_ne : w ≠ 1)
    (hf : Summable (fun k ↦ f k * w ^ k))
    (hdf : Summable (fun k ↦ forwardDiff 1 f k * w ^ k))
    (hf0 : Tendsto f atTop (𝓝 0)) :
    (∑' k : ℕ, f k * w ^ k) =
      f 0 / (1 - w) + (w / (1 - w)) * ∑' k : ℕ, forwardDiff 1 f k * w ^ k := by
  have hbdy : Tendsto (fun N : ℕ ↦ f N * w ^ N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hf0)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw_norm)
  have htL : Tendsto (fun N : ℕ ↦ (1 - w) * ∑ k ∈ Finset.range N, f k * w ^ k)
      atTop (𝓝 ((1 - w) * ∑' k : ℕ, f k * w ^ k)) :=
    hf.hasSum.tendsto_sum_nat.const_mul (1 - w)
  have hpart : ∀ N : ℕ, (1 - w) * ∑ k ∈ Finset.range N, f k * w ^ k =
      f 0 - f N * w ^ N + w * ∑ k ∈ Finset.range N, forwardDiff 1 f k * w ^ k := fun N ↦ by
    rw [summationByParts_range, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']; ring
  have htR : Tendsto (fun N : ℕ ↦ f 0 - f N * w ^ N + w * ∑ k ∈ Finset.range N,
      forwardDiff 1 f k * w ^ k) atTop
      (𝓝 (f 0 - 0 + w * ∑' k : ℕ, forwardDiff 1 f k * w ^ k)) :=
    (tendsto_const_nhds.sub hbdy).add (hdf.hasSum.tendsto_sum_nat.const_mul w)
  have heq : (1 - w) * ∑' k : ℕ, f k * w ^ k =
      f 0 + w * ∑' k : ℕ, forwardDiff 1 f k * w ^ k := by
    simpa only [sub_zero] using tendsto_nhds_unique (htL.congr fun N ↦ hpart N) htR
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
  field_simp [h1w]
  linear_combination heq

/-- `m`-fold iterated summation by parts for `‖w‖ ≤ 1`, `w ≠ 1`. -/
theorem tsum_eq_iterate_summationByParts (m : ℕ) {f : ℕ → ℂ} {w : ℂ} (hw_norm : ‖w‖ ≤ 1)
    (hw_ne : w ≠ 1)
    (hsum : ∀ j ≤ m, Summable (fun k ↦ forwardDiff j f k * w ^ k))
    (hf0 : ∀ j < m, Tendsto (forwardDiff j f) atTop (𝓝 0)) :
    (∑' k : ℕ, f k * w ^ k) =
      (∑ j ∈ Finset.range m, w ^ j / (1 - w) ^ (j + 1) * forwardDiff j f 0) +
        (w ^ m / (1 - w) ^ m) * ∑' k : ℕ, forwardDiff m f k * w ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun j hj ↦ hsum j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hf0 j (Nat.lt_succ_of_lt hj))
    have hdf_eq : (fun k ↦ forwardDiff 1 (forwardDiff m f) k * w ^ k) =
        fun k ↦ forwardDiff (m + 1) f k * w ^ k := by
      ext k; rw [forwardDiff_one, forwardDiff_succ]
    have hstep := tsum_eq_summationByParts hw_norm hw_ne (hsum m (Nat.le_succ m))
      ((hsum (m + 1) le_rfl).congr fun k ↦ by rw [forwardDiff_one, forwardDiff_succ])
      (hf0 m (Nat.lt_succ_self m))
    rw [hdf_eq] at hstep
    have hp1 : w ^ (m + 1) = w ^ m * w := pow_succ w m
    have hp2 : (1 - w) ^ (m + 1) = (1 - w) ^ m * (1 - w) := pow_succ (1 - w) m
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    rw [ih', hstep, Finset.sum_range_succ, hp1, hp2]
    set S := ∑ j ∈ Finset.range m, w ^ j / (1 - w) ^ (j + 1) * forwardDiff j f 0
    set T := ∑' k : ℕ, forwardDiff (m + 1) f k * w ^ k
    field_simp [h1w]
    ring

end ForwardDifferences

section DecayBounds

/-- Dirichlet power term `(n + x) ^ (-s)`. -/
noncomputable def cpowTerm (x : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + (x : ℂ)) ^ (-s)

/-- Definitional unfolding of `cpowTerm`. -/
theorem cpowTerm_def (x : ℝ) (s : ℂ) (n : ℕ) :
    cpowTerm x s n = ((n : ℂ) + (x : ℂ)) ^ (-s) := by rfl

/-- Evaluation lemma for `cpowTerm`. -/
@[simp, grind =] theorem cpowTerm_apply (x : ℝ) (s : ℂ) (n : ℕ) :
    cpowTerm x s n = ((n : ℂ) + (x : ℂ)) ^ (-s) := by rfl

private lemma cpowTerm_sub_succ_eq_integral {x : ℝ} (hx : 0 < x) (s : ℂ) (m : ℕ) :
    cpowTerm x s (m + 1) - cpowTerm x s m =
      (-s) * ∫ u : ℝ in (0 : ℝ)..1, cpowTerm (x + u) (s + 1) m := by
  have hcast : ∀ u : ℝ, ((m : ℂ) + ((x + u : ℝ) : ℂ)) = (((m : ℝ) + x + u : ℝ) : ℂ) :=
    fun u ↦ by push_cast; ring
  have hcont : ContinuousOn (fun u : ℝ ↦ (-s) * cpowTerm (x + u) (s + 1) m) (uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.mul (ContinuousOn.cpow_const ?_ fun u hu ↦ ?_)
    · exact continuousOn_const.add (Complex.continuous_ofReal.comp
        (continuous_const.add continuous_id)).continuousOn
    · rw [uIcc_of_le zero_le_one] at hu; rw [hcast u]
      exact Complex.ofReal_mem_slitPlane.mpr
        (by linarith [hu.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ((m : ℂ) + (x : ℂ) + (t : ℂ)) ^ (-s))
        ((-s) * cpowTerm (x + u) (s + 1) m) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hinner : HasDerivAt (fun z : ℂ ↦ (m : ℂ) + (x : ℂ) + z) 1 (u : ℂ) := by
      simpa using (hasDerivAt_id (u : ℂ)).const_add ((m : ℂ) + (x : ℂ))
    have hslit : (m : ℂ) + (x : ℂ) + (u : ℂ) ∈ slitPlane := by
      rw [show (m : ℂ) + (x : ℂ) + (u : ℂ) = (((m : ℝ) + x + u : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_mem_slitPlane.mpr
        (by linarith [hu.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have hcp := (HasDerivAt.cpow_const hinner (c := -s) hslit).comp_ofReal
    have heq_d : (-s) * ((m : ℂ) + (x : ℂ) + (u : ℂ)) ^ (-s - 1) * 1 =
        (-s) * cpowTerm (x + u) (s + 1) m := by
      rw [cpowTerm_apply, ofReal_add, add_assoc, show -s - 1 = -(s + 1) by ring, mul_one]
    exact heq_d ▸ hcp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hint
  rw [hint, cpowTerm_apply, cpowTerm_apply]
  simp only [Nat.cast_add, Nat.cast_one, ofReal_one, ofReal_zero, add_zero]
  ring_nf

/-- 1D integral recursion relating `Δ^(q+1)` of `cpowTerm x s` to `Δ^q` of
`cpowTerm (x + u) (s + 1)` integrated over `u ∈ [0, 1]`. -/
theorem forwardDiff_cpowTerm_succ_eq_integral {x : ℝ} (hx : 0 < x) (q : ℕ) (s : ℂ) (n : ℕ) :
    forwardDiff (q + 1) (cpowTerm x s) n =
      (-s) * ∫ u : ℝ in (0 : ℝ)..1, forwardDiff q (cpowTerm (x + u) (s + 1)) n := by
  have hint_term : ∀ j : ℕ, IntervalIntegrable
      (fun u : ℝ ↦ cpowTerm (x + u) (s + 1) (n + j)) MeasureTheory.volume 0 1 := fun j ↦ by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.cpow_const ?_ fun u hu ↦ ?_)
    · exact continuousOn_const.add (Complex.continuous_ofReal.comp
        (continuous_const.add continuous_id)).continuousOn
    · rw [uIcc_of_le zero_le_one] at hu
      rw [show ((n + j : ℕ) : ℂ) + ((x + u : ℝ) : ℂ) = (((n + j : ℕ) + x + u : ℝ) : ℂ) by
        push_cast; ring]
      exact Complex.ofReal_mem_slitPlane.mpr
        (by linarith [hu.1, (Nat.cast_nonneg (n + j) : (0 : ℝ) ≤ (n + j : ℕ))])
  rw [forwardDiff_succ_right, forwardDiff_eq_sum_choose]
  simp_rw [forwardDiff_eq_sum_choose, zsmul_eq_mul, nsmul_eq_mul]
  have h1 : (∑ j ∈ Finset.range (q + 1), (((-1 : ℤ) ^ (q - j) : ℤ) : ℂ) * ((q.choose j : ℂ) *
      (cpowTerm x s (n + j + 1) - cpowTerm x s (n + j)))) =
      (-s) * ∑ j ∈ Finset.range (q + 1), (((-1 : ℤ) ^ (q - j) : ℤ) : ℂ) * ((q.choose j : ℂ) *
        ∫ u : ℝ in (0 : ℝ)..1, cpowTerm (x + u) (s + 1) (n + j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cpowTerm_sub_succ_eq_integral hx s (n + j)]; ring
  have h2 : (∑ j ∈ Finset.range (q + 1), (((-1 : ℤ) ^ (q - j) : ℤ) : ℂ) * ((q.choose j : ℂ) *
        ∫ u : ℝ in (0 : ℝ)..1, cpowTerm (x + u) (s + 1) (n + j))) =
      ∫ u : ℝ in (0 : ℝ)..1, ∑ j ∈ Finset.range (q + 1), (((-1 : ℤ) ^ (q - j) : ℤ) : ℂ) *
        ((q.choose j : ℂ) * cpowTerm (x + u) (s + 1) (n + j)) := by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ ((hint_term j).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← intervalIntegral.integral_const_mul]
  rw [h1, h2]

private lemma rpow_add_shift_le {x u M y p σ₀ : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (huM : u ≤ M)
    (hy : 0 ≤ y) (hp : p ≤ -σ₀) :
    (y + (x + u)) ^ p ≤ (1 + M / x) ^ max 0 (-σ₀) * (y + x) ^ p := by
  have hyx_pos : 0 < y + x := by linarith
  have hM0 : 0 ≤ M := hu.trans huM
  have hbase_ge : 1 ≤ 1 + M / x := by linarith [div_nonneg hM0 hx.le]
  by_cases hp0 : p ≤ 0
  · exact (Real.rpow_le_rpow_of_nonpos hyx_pos (by linarith) hp0).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hyx_pos.le _)
        (Real.one_le_rpow hbase_ge (le_max_left 0 _)))
  · push Not at hp0
    have hle_prod : y + (x + u) ≤ (1 + M / x) * (y + x) := by
      have h1 : M ≤ (M / x) * (y + x) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hx]; nlinarith
      linarith
    have h1 := Real.rpow_le_rpow (by linarith) hle_prod hp0.le
    rw [Real.mul_rpow (by linarith) hyx_pos.le] at h1
    have h2 := Real.rpow_le_rpow_of_exponent_le hbase_ge (hp.trans (le_max_right 0 _))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hyx_pos.le _))

private noncomputable def shiftFactor (x : ℝ) (s : ℂ) : ℝ :=
  (1 + 1 / x) ^ max 0 (-s.re)

private lemma shiftFactor_nonneg {x : ℝ} (hx : 0 < x) (s : ℂ) : 0 ≤ shiftFactor x s :=
  Real.rpow_nonneg (by linarith [one_div_pos.mpr hx]) _

private lemma norm_forwardDiff_cpowTerm_le_explicit :
    ∀ (q : ℕ) {x : ℝ} (_ : 0 < x) (s : ℂ) (n : ℕ),
      ‖forwardDiff q (cpowTerm x s) n‖ ≤
        (∏ i ∈ Finset.range q, ‖s + (i : ℂ)‖) * (shiftFactor x s) ^ q *
          ((n : ℝ) + x) ^ (-s.re - (q : ℝ)) := by
  intro q
  induction q with
  | zero =>
    intro x hx s n
    have hpos : 0 < (n : ℝ) + x := by positivity
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, mul_one, one_mul, Nat.cast_zero,
      sub_zero, forwardDiff_zero, cpowTerm_apply]
    rw [show ((n : ℂ) + (x : ℂ)) = (((n : ℝ) + x : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  | succ q ih =>
    intro x hx s n
    rw [forwardDiff_cpowTerm_succ_eq_integral hx q s n, norm_mul, norm_neg]
    have hcont : ContinuousOn
        (fun u : ℝ ↦ ‖forwardDiff q (cpowTerm (x + u) (s + 1)) n‖) (uIcc (0 : ℝ) 1) := by
      simp_rw [forwardDiff_eq_sum_choose, cpowTerm_apply]
      refine ContinuousOn.norm (continuousOn_finsetSum _ fun j _ ↦ ?_)
      simp only [zsmul_eq_mul, nsmul_eq_mul]
      refine continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.cpow_const ?_ fun u hu ↦ ?_))
      · exact continuousOn_const.add (Complex.continuous_ofReal.comp
          (continuous_const.add continuous_id)).continuousOn
      · rw [uIcc_of_le zero_le_one] at hu
        rw [show ((n + j : ℕ) : ℂ) + ((x + u : ℝ) : ℂ) = (((n + j : ℕ) + x + u : ℝ) : ℂ) by
          push_cast; ring]
        exact Complex.ofReal_mem_slitPlane.mpr
          (by linarith [hu.1, (Nat.cast_nonneg (n + j) : (0 : ℝ) ≤ (n + j : ℕ))])
    set M : ℝ := (∏ i ∈ Finset.range q, ‖s + 1 + (i : ℂ)‖) * (shiftFactor x s) ^ (q + 1) *
        ((n : ℝ) + x) ^ (-s.re - ((q + 1 : ℕ) : ℝ))
    have hpt : ∀ u ∈ Icc (0 : ℝ) 1, ‖forwardDiff q (cpowTerm (x + u) (s + 1)) n‖ ≤ M := by
      intro u hu
      have hxu : 0 < x + u := by linarith [hu.1]
      have hsf_le : shiftFactor (x + u) (s + 1) ≤ shiftFactor x s := by
        refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (le_max_left 0 _))
          (Real.rpow_le_rpow_of_exponent_le (by linarith [one_div_pos.mpr hx])
            (max_le_max_left 0 (by simp)))
        gcongr; linarith [hu.1]
      have hrp : ((n : ℝ) + (x + u)) ^ (-(s + 1).re - (q : ℝ)) ≤
          shiftFactor x s * ((n : ℝ) + x) ^ (-s.re - ((q + 1 : ℕ) : ℝ)) := by
        rw [show -(s + 1).re - (q : ℝ) = -s.re - ((q + 1 : ℕ) : ℝ) by
          simp only [Complex.add_re, Complex.one_re, Nat.cast_add, Nat.cast_one]; ring]
        exact rpow_add_shift_le hx hu.1 hu.2 (Nat.cast_nonneg n)
          (by simp only [Nat.cast_add, Nat.cast_one]; linarith)
      have hih := ih hxu (s + 1) n
      have hprod0 : 0 ≤ ∏ i ∈ Finset.range q, ‖s + 1 + (i : ℂ)‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have hsf0 : 0 ≤ shiftFactor (x + u) (s + 1) := shiftFactor_nonneg hxu (s + 1)
      have hsf_pow : shiftFactor (x + u) (s + 1) ^ q ≤ shiftFactor x s ^ q :=
        pow_le_pow_left₀ hsf0 hsf_le q
      have hrp0 : 0 ≤ ((n : ℝ) + (x + u)) ^ (-(s + 1).re - (q : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      calc ‖forwardDiff q (cpowTerm (x + u) (s + 1)) n‖
          ≤ (∏ i ∈ Finset.range q, ‖s + 1 + (i : ℂ)‖) * shiftFactor (x + u) (s + 1) ^ q *
              ((n : ℝ) + (x + u)) ^ (-(s + 1).re - (q : ℝ)) := hih
        _ ≤ (∏ i ∈ Finset.range q, ‖s + 1 + (i : ℂ)‖) * shiftFactor x s ^ q *
              (shiftFactor x s * ((n : ℝ) + x) ^ (-s.re - ((q + 1 : ℕ) : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsf_pow hprod0) hrp hrp0
              (mul_nonneg hprod0 (pow_nonneg (shiftFactor_nonneg hx s) q))
        _ = M := by dsimp only [M]; rw [pow_succ]; ring
    have hle := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one hcont.intervalIntegrable
        intervalIntegrable_const hpt).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, one_smul]))
    calc ‖s‖ * ‖∫ u : ℝ in (0 : ℝ)..1, forwardDiff q (cpowTerm (x + u) (s + 1)) n‖
        ≤ ‖s‖ * M := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = (∏ i ∈ Finset.range (q + 1), ‖s + (i : ℂ)‖) * (shiftFactor x s) ^ (q + 1) *
            ((n : ℝ) + x) ^ (-s.re - ((q + 1 : ℕ) : ℝ)) := by
          dsimp only [M]; rw [Finset.prod_range_succ']
          simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
          have hpr : (∏ i ∈ Finset.range q, ‖s + ((i : ℂ) + 1)‖) =
              ∏ i ∈ Finset.range q, ‖s + 1 + (i : ℂ)‖ :=
            Finset.prod_congr rfl fun i _ ↦ by ring_nf
          rw [hpr]; ring

/-- Uniform half-plane bound on `‖forwardDiff q (cpowTerm x s) n‖` for `σ₀ ≤ s.re` and
`‖s‖ ≤ B`. -/
theorem norm_forwardDiff_cpowTerm_le {x : ℝ} (hx : 0 < x) (q : ℕ) (σ₀ B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ), σ₀ ≤ s.re → ‖s‖ ≤ B → ∀ n : ℕ,
      ‖forwardDiff q (fun k ↦ ((k : ℂ) + (x : ℂ)) ^ (-s)) n‖ ≤
        C * ((n : ℝ) + x) ^ (-s.re - (q : ℝ)) := by
  let B' : ℝ := max B 0
  let κ₀ : ℝ := (1 + 1 / x) ^ max 0 (-σ₀)
  refine ⟨(∏ i ∈ Finset.range q, (B' + (i : ℝ))) * κ₀ ^ q,
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (pow_nonneg (Real.rpow_nonneg (by positivity) _) q), ?_⟩
  intro s hs_re hs_norm n
  have h1 := norm_forwardDiff_cpowTerm_le_explicit q hx s n
  have hprod : (∏ i ∈ Finset.range q, ‖s + (i : ℂ)‖) ≤ ∏ i ∈ Finset.range q, (B' + (i : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
      (norm_add_le s (i : ℂ)).trans (by simp; linarith [le_max_left B 0])
  have hsf : shiftFactor x s ≤ κ₀ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [one_div_pos.mpr hx])
      (max_le_max_left 0 (neg_le_neg hs_re))
  have hsf_pow : shiftFactor x s ^ q ≤ κ₀ ^ q := pow_le_pow_left₀ (shiftFactor_nonneg hx s) hsf q
  have hmul : (∏ i ∈ Finset.range q, ‖s + (i : ℂ)‖) * shiftFactor x s ^ q ≤
      (∏ i ∈ Finset.range q, (B' + (i : ℝ))) * κ₀ ^ q :=
    mul_le_mul hprod hsf_pow (pow_nonneg (shiftFactor_nonneg hx s) q)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (by positivity) _))

private lemma norm_forwardDiff_polynomial_le (P : Polynomial ℂ) {x : ℝ} (hx : 0 < x) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖forwardDiff j (fun k ↦ P.eval (k : ℂ)) n‖ ≤ C * ((n : ℝ) + x) ^ (P.natDegree - j) := by
  set Q : Polynomial ℂ := polyDiff^[j] P
  have hdeg : Q.natDegree ≤ P.natDegree - j := iterate_polyDiff_natDegree_le P j
  let d : ℕ := P.natDegree - j
  let M : ℝ := max 1 (x ^ (-(d : ℝ)))
  refine ⟨(∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * M, by positivity, fun n ↦ ?_⟩
  rw [← iterate_polyDiff_eval P j n]
  change ‖Q.eval (n : ℂ)‖ ≤ _
  rw [Polynomial.eval_eq_sum_range]
  have hbound : ∀ i ∈ Finset.range (Q.natDegree + 1),
      ‖Q.coeff i * (n : ℂ) ^ i‖ ≤ ‖Q.coeff i‖ * (M * ((n : ℝ) + x) ^ d) := by
    intro i hi
    have hi_le : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hdeg
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hn_le : (n : ℝ) ^ i ≤ ((n : ℝ) + x) ^ i :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) i
    have hpow_le : ((n : ℝ) + x) ^ i ≤ M * ((n : ℝ) + x) ^ d := by
      by_cases h1 : 1 ≤ (n : ℝ) + x
      · exact (pow_le_pow_right₀ h1 hi_le).trans
          (le_mul_of_one_le_left (pow_nonneg (by positivity) d) (le_max_left 1 _))
      · push Not at h1
        have hxd : 1 ≤ x ^ (-(d : ℝ)) * ((n : ℝ) + x) ^ d := by
          rw [Real.rpow_neg hx.le, Real.rpow_natCast, inv_mul_eq_div, one_le_div (pow_pos hx d)]
          exact pow_le_pow_left₀ hx.le (le_add_of_nonneg_left (Nat.cast_nonneg n)) d
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) + x := by positivity
        exact (pow_le_one₀ hn_nonneg h1.le).trans
          (hxd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
            (pow_nonneg (by positivity) d)))
    exact mul_le_mul_of_nonneg_left (hn_le.trans hpow_le) (norm_nonneg _)
  calc ‖∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (n : ℂ) ^ i‖
      ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i * (n : ℂ) ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖ * (M * ((n : ℝ) + x) ^ d) :=
        Finset.sum_le_sum hbound
    _ = (∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * M * ((n : ℝ) + x) ^ d := by
        rw [← Finset.sum_mul]; ring

/-- Uniform half-plane bound on `‖forwardDiff m (fun k ↦ P.eval k * (k + x) ^ (-s)) n‖` via the
discrete Leibniz rule. -/
theorem norm_forwardDiff_poly_mul_cpowTerm_le (P : Polynomial ℂ) {x : ℝ} (hx : 0 < x)
    (m : ℕ) (σ₀ B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ), σ₀ ≤ s.re → ‖s‖ ≤ B → ∀ n : ℕ,
      ‖forwardDiff m (fun k ↦ P.eval (k : ℂ) * ((k : ℂ) + (x : ℂ)) ^ (-s)) n‖ ≤
        C * ((n : ℝ) + x) ^ ((P.natDegree : ℝ) - (m : ℝ) - s.re) := by
  have hterm : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ (j ≤ m → ∀ (s : ℂ), σ₀ ≤ s.re → ‖s‖ ≤ B → ∀ n : ℕ,
      ‖(m.choose j : ℂ) * forwardDiff j (fun k ↦ P.eval (k : ℂ)) n *
          forwardDiff (m - j) (fun k ↦ ((k : ℂ) + (x : ℂ)) ^ (-s)) (n + j)‖ ≤
        Cj * ((n : ℝ) + x) ^ ((P.natDegree : ℝ) - (m : ℝ) - s.re)) := by
    intro j
    by_cases hjdeg : j ≤ P.natDegree
    · obtain ⟨Cp, hCp0, hCp⟩ := norm_forwardDiff_polynomial_le P hx j
      obtain ⟨Cc, hCc0, hCc⟩ := norm_forwardDiff_cpowTerm_le hx (m - j) σ₀ B
      let K : ℝ := (1 + (j : ℝ) / x) ^ max 0 (-σ₀)
      refine ⟨(m.choose j : ℝ) * Cp * Cc * K, by positivity, fun hjm s hs_re hs_norm n ↦ ?_⟩
      have hn_pos : 0 < (n : ℝ) + x := by positivity
      have hshift_rpow :
          (((n + j : ℕ) : ℝ) + x) ^ (-s.re - ((m - j : ℕ) : ℝ)) ≤
            K * ((n : ℝ) + x) ^ (-s.re - ((m - j : ℕ) : ℝ)) := by
        rw [show ((n + j : ℕ) : ℝ) + x = (n : ℝ) + (x + (j : ℝ)) by push_cast; ring]
        exact rpow_add_shift_le hx (Nat.cast_nonneg j) le_rfl (Nat.cast_nonneg n)
          (by have : (0 : ℝ) ≤ ((m - j : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
      have hmul_rpow :
          ((n : ℝ) + x) ^ (P.natDegree - j) * ((n : ℝ) + x) ^ (-s.re - ((m - j : ℕ) : ℝ)) =
            ((n : ℝ) + x) ^ ((P.natDegree : ℝ) - (m : ℝ) - s.re) := by
        rw [← Real.rpow_natCast ((n : ℝ) + x) (P.natDegree - j), ← Real.rpow_add hn_pos]
        congr 1; rw [Nat.cast_sub hjdeg, Nat.cast_sub hjm]; ring
      calc ‖(m.choose j : ℂ) * forwardDiff j (fun k ↦ P.eval (k : ℂ)) n *
              forwardDiff (m - j) (fun k ↦ ((k : ℂ) + (x : ℂ)) ^ (-s)) (n + j)‖
          = (m.choose j : ℝ) * ‖forwardDiff j (fun k ↦ P.eval (k : ℂ)) n‖ *
              ‖forwardDiff (m - j) (fun k ↦ ((k : ℂ) + (x : ℂ)) ^ (-s)) (n + j)‖ := by
            simp only [norm_mul, Complex.norm_natCast]
        _ ≤ (m.choose j : ℝ) * (Cp * ((n : ℝ) + x) ^ (P.natDegree - j)) *
              (Cc * (K * ((n : ℝ) + x) ^ (-s.re - ((m - j : ℕ) : ℝ)))) := by
            gcongr
            · exact hCp n
            · exact (hCc s hs_re hs_norm (n + j)).trans
                (mul_le_mul_of_nonneg_left hshift_rpow hCc0)
        _ = (m.choose j : ℝ) * Cp * Cc * K *
              ((n : ℝ) + x) ^ ((P.natDegree : ℝ) - (m : ℝ) - s.re) := by
            rw [← hmul_rpow]; ring
    · push Not at hjdeg
      refine ⟨0, le_rfl, fun _ s _ _ n ↦ ?_⟩
      rw [forwardDiff_polynomial_eq_zero P hjdeg n]; simp
  choose Cfun hC0 hCbound using hterm
  refine ⟨∑ j ∈ Finset.range (m + 1), Cfun j,
    Finset.sum_nonneg fun j _ ↦ hC0 j, fun s hs_re hs_norm n ↦ ?_⟩
  rw [discreteLeibniz]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj ↦
    hCbound j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) s hs_re hs_norm n

end DecayBounds

section OscillatoryDirichletContinuation

/-- `m`-fold summation-by-parts analytic continuation of
`∑' k, P.eval k * (k + x) ^ (-s) * w ^ k` onto `{s : ℂ | P.natDegree + 1 - m < s.re}`. -/
noncomputable def oscillatoryDirichletCont (m : ℕ) (P : Polynomial ℂ) (x : ℝ) (w s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range m, w ^ j / (1 - w) ^ (j + 1) *
      forwardDiff j (fun k ↦ P.eval (k : ℂ) * ((k : ℂ) + (x : ℂ)) ^ (-s)) 0) +
    (w ^ m / (1 - w) ^ m) *
      ∑' k : ℕ, forwardDiff m (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k * w ^ k

/-- Definitional unfolding of `oscillatoryDirichletCont`. -/
theorem oscillatoryDirichletCont_def (m : ℕ) (P : Polynomial ℂ) (x : ℝ) (w s : ℂ) :
    oscillatoryDirichletCont m P x w s =
      (∑ j ∈ Finset.range m, w ^ j / (1 - w) ^ (j + 1) *
          forwardDiff j (fun k ↦ P.eval (k : ℂ) * ((k : ℂ) + (x : ℂ)) ^ (-s)) 0) +
        (w ^ m / (1 - w) ^ m) *
          ∑' k : ℕ,
            forwardDiff m (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k * w ^ k := by
  rfl

private lemma differentiable_cpowTerm {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ((n : ℂ) + (x : ℂ)) ^ (-s)) := by
  have hne : (n : ℂ) + (x : ℂ) ≠ 0 := by
    rw [show (n : ℂ) + (x : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  intro s
  exact (differentiableAt_id.neg).const_cpow (.inl hne)

private lemma differentiable_forwardDiff_poly_cpow {x : ℝ} (hx : 0 < x) (P : Polynomial ℂ)
    (j k : ℕ) :
    Differentiable ℂ
      (fun s : ℂ ↦ forwardDiff j (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k) := by
  have hfn : (fun s : ℂ ↦
      forwardDiff j (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k) =
      fun s : ℂ ↦ ∑ i ∈ Finset.range (j + 1),
        ((-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) : ℂ) *
          (P.eval ((k + i : ℕ) : ℂ) * ((k + i : ℕ) + (x : ℂ)) ^ (-s)) := by
    ext s; rw [forwardDiff_eq_sum_choose]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
  rw [hfn]
  intro s
  exact DifferentiableAt.fun_sum fun i _ ↦
    (differentiableAt_const _).mul
      ((differentiableAt_const _).mul (differentiable_cpowTerm hx _ s))

private lemma summable_add_rpow {x p : ℝ} (hx : 0 < x) (hp : p < -1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + x) ^ p) := by
  have h1 : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (-p)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (by positivity) _) (fun k ↦ ?_) ((summable_nat_add_iff 1).mpr h1))
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [one_div, ← Real.rpow_neg hk_pos.le, neg_neg]
  have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + x := by linarith
  exact Real.rpow_le_rpow_of_nonpos hk_pos hle (by linarith : p ≤ 0)

/-- Complex differentiability of `oscillatoryDirichletCont m P x w` on the half-plane
`{s : ℂ | P.natDegree + 1 - m < s.re}` whenever `0 < x` and `‖w‖ ≤ 1`. -/
theorem differentiableOn_oscillatoryDirichletCont (m : ℕ) (P : Polynomial ℂ) {x : ℝ} (hx : 0 < x)
    {w : ℂ} (hw_norm : ‖w‖ ≤ 1) :
    DifferentiableOn ℂ (oscillatoryDirichletCont m P x w)
      {s : ℂ | (P.natDegree : ℝ) + 1 - (m : ℝ) < s.re} := by
  have hfin : Differentiable ℂ (fun s : ℂ ↦
      ∑ j ∈ Finset.range m, w ^ j / (1 - w) ^ (j + 1) *
        forwardDiff j (fun k ↦ P.eval (k : ℂ) * ((k : ℂ) + (x : ℂ)) ^ (-s)) 0) := fun s ↦
    DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_const _).mul (differentiable_forwardDiff_poly_cpow hx P j 0 s)
  have htsum : DifferentiableOn ℂ (fun s : ℂ ↦
      ∑' k : ℕ, forwardDiff m (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k * w ^ k)
      {s : ℂ | (P.natDegree : ℝ) + 1 - (m : ℝ) < s.re} := by
    intro s₀ hs₀
    change (P.natDegree : ℝ) + 1 - (m : ℝ) < s₀.re at hs₀
    let σ₀ : ℝ := ((P.natDegree : ℝ) + 1 - (m : ℝ) + s₀.re) / 2
    let B : ℝ := ‖s₀‖ + 1
    let V : Set ℂ := {s : ℂ | σ₀ < s.re ∧ ‖s‖ < B}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hs₀V : s₀ ∈ V := ⟨by dsimp only [σ₀]; linarith, by dsimp only [B]; linarith⟩
    obtain ⟨C, hC0, hC⟩ := norm_forwardDiff_poly_mul_cpowTerm_le P hx m σ₀ B
    let p₀ : ℝ := (P.natDegree : ℝ) - (m : ℝ) - σ₀
    let p₁ : ℝ := (P.natDegree : ℝ) - (m : ℝ) - B
    have hp₀ : p₀ < -1 := by dsimp only [p₀, σ₀]; linarith
    have hp₁ : p₁ < -1 := by
      have hre : s₀.re ≤ ‖s₀‖ := Complex.re_le_norm s₀
      dsimp only [p₁, B]; linarith
    let u : ℕ → ℝ := fun k ↦ C * (((k : ℝ) + x) ^ p₀ + ((k : ℝ) + x) ^ p₁)
    have hu : Summable u :=
      ((summable_add_rpow hx hp₀).add (summable_add_rpow hx hp₁)).mul_left C
    have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ
        (fun s : ℂ ↦
          forwardDiff m (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k * w ^ k) V :=
      fun k ↦ ((differentiable_forwardDiff_poly_cpow hx P m k).mul_const (w ^ k)).differentiableOn
    have hbound : ∀ (k : ℕ) (s : ℂ), s ∈ V →
        ‖forwardDiff m (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k * w ^ k‖ ≤
          u k := by
      intro k s hsV
      have hs_re_le : s.re ≤ B := (Complex.re_le_norm s).trans hsV.2.le
      have hk_pos : 0 < (k : ℝ) + x := by positivity
      have h1 : ‖forwardDiff m (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k * w ^ k‖ ≤
          C * ((k : ℝ) + x) ^ ((P.natDegree : ℝ) - (m : ℝ) - s.re) := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_right (hC s hsV.1.le hsV.2.le k)
          (pow_nonneg (norm_nonneg _) _)).trans
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hw_norm))
      have hrpow_le : ((k : ℝ) + x) ^ ((P.natDegree : ℝ) - (m : ℝ) - s.re) ≤
          ((k : ℝ) + x) ^ p₀ + ((k : ℝ) + x) ^ p₁ := by
        rcases le_or_gt 1 ((k : ℝ) + x) with hge1 | hlt1
        · exact (Real.rpow_le_rpow_of_exponent_le hge1
              (by dsimp only [p₀]; linarith [hsV.1])).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hk_pos.le _))
        · exact (Real.rpow_le_rpow_of_exponent_ge hk_pos hlt1.le
              (by dsimp only [p₁]; linarith)).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg hk_pos.le _))
      exact h1.trans (mul_le_mul_of_nonneg_left hrpow_le hC0)
    have hV_diff := Complex.differentiableOn_tsum_of_summable_norm hu hterm_diff hV_open hbound
    exact (hV_diff.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt
  have hfull : oscillatoryDirichletCont m P x w = fun s : ℂ ↦
      (∑ j ∈ Finset.range m, w ^ j / (1 - w) ^ (j + 1) *
        forwardDiff j (fun k ↦ P.eval (k : ℂ) * ((k : ℂ) + (x : ℂ)) ^ (-s)) 0) +
      (w ^ m / (1 - w) ^ m) *
        ∑' k : ℕ, forwardDiff m (fun n ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-s)) k * w ^ k :=
    funext (oscillatoryDirichletCont_def m P x w)
  rw [hfull]
  exact hfin.differentiableOn.add (htsum.const_mul _)

/-- Analyticity of `oscillatoryDirichletCont m P x w` on
`{s : ℂ | P.natDegree + 1 - m < s.re}`. -/
theorem analyticOnNhd_oscillatoryDirichletCont (m : ℕ) (P : Polynomial ℂ) {x : ℝ} (hx : 0 < x)
    {w : ℂ} (hw_norm : ‖w‖ ≤ 1) :
    AnalyticOnNhd ℂ (oscillatoryDirichletCont m P x w)
      {s : ℂ | (P.natDegree : ℝ) + 1 - (m : ℝ) < s.re} :=
  (differentiableOn_oscillatoryDirichletCont m P hx hw_norm).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

/-- `HasSum` agreement of `oscillatoryDirichletCont` with the oscillatory Dirichlet series for
`(P.natDegree : ℝ) + 1 < s.re`. -/
theorem hasSum_oscillatoryDirichletCont (m : ℕ) (P : Polynomial ℂ) {x : ℝ} (hx : 0 < x)
    {w : ℂ} (hw_norm : ‖w‖ ≤ 1) (hw_ne : w ≠ 1) {s : ℂ}
    (hs : (P.natDegree : ℝ) + 1 < s.re) :
    HasSum (fun k : ℕ ↦ P.eval (k : ℂ) * ((k : ℂ) + (x : ℂ)) ^ (-s) * w ^ k)
      (oscillatoryDirichletCont m P x w s) := by
  let g : ℕ → ℂ := fun k ↦ P.eval (k : ℂ) * ((k : ℂ) + (x : ℂ)) ^ (-s)
  have hsum : ∀ j ≤ m, Summable (fun k ↦ forwardDiff j g k * w ^ k) := by
    intro j _
    obtain ⟨C, _, hC⟩ := norm_forwardDiff_poly_mul_cpowTerm_le P hx j s.re ‖s‖
    have hp : (P.natDegree : ℝ) - (j : ℝ) - s.re < -1 := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
    refine Summable.of_norm_bounded ((summable_add_rpow hx hp).mul_left C) fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (hC s le_rfl le_rfl k) (pow_nonneg (norm_nonneg _) _)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hw_norm))
  have htend : ∀ j < m, Tendsto (forwardDiff j g) atTop (𝓝 0) := by
    intro j _
    obtain ⟨C, _, hC⟩ := norm_forwardDiff_poly_mul_cpowTerm_le P hx j s.re ‖s‖
    have hp : 0 < -((P.natDegree : ℝ) - (j : ℝ) - s.re) := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun k : ℕ ↦ C * ((k : ℝ) + x) ^ ((P.natDegree : ℝ) - (j : ℝ) - s.re))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + x) ^ (-(-((P.natDegree : ℝ) - (j : ℝ) - s.re))))
          atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hp).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [neg_neg, mul_zero] using h0.const_mul C
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hC s le_rfl le_rfl k) ht
  have heq := tsum_eq_iterate_summationByParts m hw_norm hw_ne hsum htend
  rw [← oscillatoryDirichletCont_def] at heq
  have hs0 := (hsum 0 (Nat.zero_le m)).hasSum
  simp only [forwardDiff_zero] at hs0
  rwa [heq] at hs0

/-- Series representation of `oscillatoryDirichletCont` for `P.natDegree + 1 < s.re`. -/
theorem oscillatoryDirichletCont_eq_tsum (m : ℕ) (P : Polynomial ℂ) {x : ℝ} (hx : 0 < x)
    {w : ℂ} (hw_norm : ‖w‖ ≤ 1) (hw_ne : w ≠ 1) {s : ℂ}
    (hs : (P.natDegree : ℝ) + 1 < s.re) :
    oscillatoryDirichletCont m P x w s =
      ∑' k : ℕ, P.eval (k : ℂ) * ((k : ℂ) + (x : ℂ)) ^ (-s) * w ^ k :=
  (hasSum_oscillatoryDirichletCont m P hx hw_norm hw_ne hs).tsum_eq.symm

/-- Exact finite evaluation of `oscillatoryDirichletCont` at `s = 0` when `P.natDegree < m`. -/
theorem oscillatoryDirichletCont_zero {m : ℕ} {P : Polynomial ℂ} (hm : P.natDegree < m)
    (x : ℝ) (w : ℂ) :
    oscillatoryDirichletCont m P x w 0 =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        w ^ j / (1 - w) ^ (j + 1) * forwardDiff j (fun k ↦ P.eval (k : ℂ)) 0 := by
  rw [oscillatoryDirichletCont_def]
  have hzero : (fun n : ℕ ↦ P.eval (n : ℂ) * ((n : ℂ) + (x : ℂ)) ^ (-(0 : ℂ))) =
      fun n : ℕ ↦ P.eval (n : ℂ) := by ext n; simp
  rw [hzero]
  have htsum : (∑' k : ℕ, forwardDiff m (fun n ↦ P.eval (n : ℂ)) k * w ^ k) = 0 := by
    simp_rw [forwardDiff_polynomial_eq_zero P hm, zero_mul, tsum_zero]
  rw [htsum, mul_zero, add_zero, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hm)]
  have htail : (∑ j ∈ Finset.Ico (P.natDegree + 1) m,
      w ^ j / (1 - w) ^ (j + 1) * forwardDiff j (fun k ↦ P.eval (k : ℂ)) 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [forwardDiff_polynomial_eq_zero P (Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1) 0,
        mul_zero]
  rw [htail, add_zero]

end OscillatoryDirichletContinuation

section RationalGeneratingFunction

private noncomputable def binomPoly (r : ℕ) : Polynomial ℂ :=
  Polynomial.C (r.factorial : ℂ)⁻¹ *
    ∏ i ∈ Finset.range r, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))

private lemma binomPoly_natDegree (r : ℕ) : (binomPoly r).natDegree = r := by
  have hfac : (r.factorial : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  rw [binomPoly, Polynomial.natDegree_C_mul hfac,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C _,
    Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_add_C ((i + 1 : ℕ) : ℂ)]
  simp

private lemma binomPoly_eval_natCast (r k : ℕ) :
    (binomPoly r).eval (k : ℂ) = ((k + r).choose r : ℂ) := by
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod :
      (∏ i ∈ Finset.range r, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ)).eval (k : ℂ)) =
      ((r.factorial * (k + r).choose r : ℕ) : ℂ) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, show k + (r + 1) = (k + r) + 1 by omega,
        Nat.succ_descFactorial_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      ring
  rw [hprod]; push_cast
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hfac]

private lemma oscillatoryDirichletCont_binomPoly_zero {x : ℝ} (r : ℕ) {w : ℂ} (hw_ne : w ≠ 1) :
    oscillatoryDirichletCont (r + 2) (binomPoly r) x w 0 = 1 / (1 - w) ^ (r + 1) := by
  have hm : (binomPoly r).natDegree < r + 2 := by rw [binomPoly_natDegree]; omega
  rw [oscillatoryDirichletCont_zero hm x w, binomPoly_natDegree]
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
  have heq : (∑ j ∈ Finset.range (r + 1), w ^ j / (1 - w) ^ (j + 1) *
      forwardDiff j (fun k ↦ (binomPoly r).eval (k : ℂ)) 0) =
      (1 / (1 - w)) * ∑ j ∈ Finset.range (r + 1), (w / (1 - w)) ^ j * (r.choose j : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcongr : forwardDiff j (fun k ↦ (binomPoly r).eval (k : ℂ)) 0 =
        forwardDiff j (fun k ↦ ((k + r).choose r : ℂ)) 0 := by
      congr 1; ext k; exact binomPoly_eval_natCast r k
    rw [hcongr, forwardDiff_choose_at_zero r j, ite_eq_left_iff.mpr (fun h ↦ (h hj_le).elim),
      div_pow, pow_succ']
    field_simp [h1w]
  have hbin : (∑ j ∈ Finset.range (r + 1), (w / (1 - w)) ^ j * (r.choose j : ℂ)) =
      (w / (1 - w) + 1) ^ r := by
    rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hadd : w / (1 - w) + 1 = 1 / (1 - w) := by field_simp [h1w]; ring
  rw [heq, hbin, hadd, one_div_pow]
  field_simp [h1w]
  rw [pow_succ']

private lemma list_mul_sum {α : Type*} (c : ℂ) (l : List α) (g : α → ℂ) :
    c * (l.map g).sum = (l.map fun a ↦ c * g a).sum := by
  induction l with | nil => simp | cons a l ih => simp [mul_add, ih]

private lemma list_sum_mul {α : Type*} (l : List α) (g : α → ℂ) (c : ℂ) :
    (l.map g).sum * c = (l.map fun a ↦ g a * c).sum := by
  induction l with | nil => simp | cons a l ih => simp [add_mul, ih]

private lemma one_div_one_sub_mul_one_sub {a b t : ℂ} (hab : a ≠ b)
    (ha : 1 - a * t ≠ 0) (hb : 1 - b * t ≠ 0) :
    1 / ((1 - a * t) * (1 - b * t)) =
      (a / (a - b)) / (1 - a * t) + (-b / (a - b)) / (1 - b * t) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [div_div, div_div, div_add_div _ _ (mul_ne_zero hsub ha) (mul_ne_zero hsub hb),
    div_eq_div_iff (mul_ne_zero ha hb) (mul_ne_zero (mul_ne_zero hsub ha) (mul_ne_zero hsub hb))]
  ring

private lemma partial_fraction_distinct (u w : ℂ) (huw : u ≠ w) (r : ℕ) :
    ∃ l : List (ℂ × ℂ × ℕ),
      (∀ p ∈ l, (p.2.1 = u ∧ p.2.2 ≤ r) ∨ (p.2.1 = w ∧ p.2.2 = 0)) ∧
      ∀ t : ℂ, 1 - u * t ≠ 0 → 1 - w * t ≠ 0 →
        1 / ((1 - u * t) ^ (r + 1) * (1 - w * t)) =
          (l.map fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum := by
  induction r with
  | zero =>
    refine ⟨[(u / (u - w), u, 0), (-w / (u - w), w, 0)], by simp, fun t hu hw ↦ ?_⟩
    simpa [pow_one] using one_div_one_sub_mul_one_sub huw hu hw
  | succ r ih =>
    obtain ⟨l, hl_mem, hl_eq⟩ := ih
    let step : ℂ × ℂ × ℕ → List (ℂ × ℂ × ℕ) := fun p ↦
      if p.2.1 = u then [(p.1, u, p.2.2 + 1)]
      else [(p.1 * u / (u - w), u, 0), (-p.1 * w / (u - w), w, 0)]
    refine ⟨l.flatMap step, ?_, ?_⟩
    · intro p hp
      rw [List.mem_flatMap] at hp; obtain ⟨q, hq_mem, hq_in⟩ := hp
      rcases hl_mem q hq_mem with ⟨hqu, hqs⟩ | ⟨hqw, _⟩
      · dsimp only [step] at hq_in
        rw [hqu] at hq_in
        simp only [ite_true, List.mem_singleton] at hq_in
        subst hq_in; exact Or.inl ⟨rfl, Nat.succ_le_succ hqs⟩
      · dsimp only [step] at hq_in
        rw [hqw, ite_eq_right_iff.mpr fun h ↦ (huw h.symm).elim] at hq_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
        rcases hq_in with rfl | rfl <;> simp
    · intro t hu hw
      have hsp : 1 / ((1 - u * t) ^ (r + 2) * (1 - w * t)) =
          (1 / (1 - u * t)) * (1 / ((1 - u * t) ^ (r + 1) * (1 - w * t))) := by
        rw [div_mul_div_comm, one_mul, ← mul_assoc, ← pow_succ']
      rw [hsp, hl_eq t hu hw, list_mul_sum]
      clear hl_eq
      induction l with
      | nil => simp
      | cons q l ih_l =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append]
        rw [ih_l fun x hx ↦ hl_mem x (List.mem_cons_of_mem q hx)]
        congr 1
        rcases hl_mem q List.mem_cons_self with ⟨hqu, _⟩ | ⟨hqw, hqs⟩
        · dsimp only [step]
          rw [hqu]
          simp only [ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [div_mul_div_comm, one_mul, ← pow_succ']
        · dsimp only [step]
          rw [hqw, ite_eq_right_iff.mpr fun h ↦ (huw h.symm).elim]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            zero_add, pow_one, hqs]
          have h0 := one_div_one_sub_mul_one_sub huw hu hw
          have h1 : (1 / (1 - u * t)) * (q.1 / (1 - w * t)) =
              q.1 * (1 / ((1 - u * t) * (1 - w * t))) := by
            rw [div_mul_div_comm, mul_div_assoc', one_mul, mul_one]
          rw [h1, h0]; ring

private lemma poly_div_one_sub_mul_X (q : Polynomial ℂ) {w : ℂ} (hw : w ≠ 0) :
    ∃ q' : Polynomial ℂ, ∃ c : ℂ, q'.natDegree ≤ q.natDegree ∧
      ∀ t : ℂ, 1 - w * t ≠ 0 →
        q.eval t / (1 - w * t) = q'.eval t + c / (1 - w * t) := by
  let d := Polynomial.X - Polynomial.C w⁻¹
  have hd : d.Monic := Polynomial.monic_X_sub_C w⁻¹
  refine ⟨Polynomial.C (-w⁻¹) * (q /ₘ d), q.eval w⁻¹, ?_, fun t ht ↦ ?_⟩
  · have hdiv_deg : (q /ₘ d).natDegree ≤ q.natDegree := by
      rw [Polynomial.natDegree_divByMonic q hd]; exact Nat.sub_le _ _
    exact (Polynomial.natDegree_C_mul_le _ _).trans hdiv_deg
  · have hq := Polynomial.modByMonic_add_div q d
    have hrem : q %ₘ d = Polynomial.C (q.eval w⁻¹) :=
      Polynomial.modByMonic_X_sub_C_eq_C_eval q w⁻¹
    have heval := congr_arg (fun P : Polynomial ℂ ↦ P.eval t) hq
    rw [hrem] at heval
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, d] at heval
    have hpoly_eq : q.eval t =
        (Polynomial.C (-w⁻¹) * (q /ₘ d)).eval t * (1 - w * t) + q.eval w⁻¹ := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      calc q.eval t = q.eval w⁻¹ + (t - w⁻¹) * (q /ₘ d).eval t := heval.symm
        _ = (-w⁻¹ * (q /ₘ d).eval t) * (1 - w * t) + q.eval w⁻¹ := by field_simp [hw]; ring
    rw [hpoly_eq]; field_simp [ht]

private lemma partial_fraction_list (L : List ℂ) (A : Polynomial ℂ) :
    ∃ q : Polynomial ℂ, ∃ terms : List (ℂ × ℂ × ℕ),
      q.natDegree ≤ A.natDegree ∧
      (∀ p ∈ terms, p.2.1 ∈ L ∧ p.2.2 < L.length) ∧
      ∀ t : ℂ, (∀ w ∈ L, 1 - w * t ≠ 0) →
        A.eval t / (L.map (fun w ↦ 1 - w * t)).prod =
          q.eval t + (terms.map fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum := by
  induction L generalizing A with
  | nil => exact ⟨A, [], le_rfl, fun _ hp ↦ by simp at hp, fun t _ ↦ by simp⟩
  | cons w L' ih =>
    obtain ⟨q₀, terms₀, hq₀_deg, hterms₀_mem, hterms₀_eq⟩ := ih A
    by_cases hw0 : w = 0
    · refine ⟨q₀, terms₀, hq₀_deg, fun p hp ↦ ?_, fun t ht ↦ ?_⟩
      · exact ⟨List.mem_cons_of_mem w (hterms₀_mem p hp).1,
          (hterms₀_mem p hp).2.trans (Nat.lt_succ_self _)⟩
      · simp only [List.map_cons, List.prod_cons, hw0, zero_mul, sub_zero, one_mul]
        exact hterms₀_eq t fun u hu ↦ ht u (List.mem_cons_of_mem w hu)
    · obtain ⟨q₁, c₁, hq₁_deg, hq₁_eq⟩ := poly_div_one_sub_mul_X q₀ hw0
      have hterm_step : ∀ ls : List (ℂ × ℂ × ℕ),
          (∀ p ∈ ls, p.2.1 ∈ L' ∧ p.2.2 < L'.length) →
          ∃ ls' : List (ℂ × ℂ × ℕ),
            (∀ p ∈ ls', p.2.1 ∈ w :: L' ∧ p.2.2 < (w :: L').length) ∧
            ∀ t : ℂ, (∀ u ∈ w :: L', 1 - u * t ≠ 0) →
              (ls.map fun p ↦ (p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) / (1 - w * t)).sum =
                (ls'.map fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum := by
        intro ls hls
        induction ls with
        | nil => exact ⟨[], by simp, fun _ _ ↦ by simp⟩
        | cons p ls ih_ls =>
          obtain ⟨ls₁, hls₁_mem, hls₁_eq⟩ := ih_ls fun x hx ↦ hls x (List.mem_cons_of_mem p hx)
          have hp_mem := hls p List.mem_cons_self
          by_cases hpu : p.2.1 = w
          · refine ⟨(p.1, w, p.2.2 + 1) :: ls₁, ?_, fun t ht ↦ ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨List.mem_cons_self, by simp [Nat.succ_lt_succ hp_mem.2]⟩
              · exact hls₁_mem x hx'
            · simp only [List.map_cons, List.sum_cons, hls₁_eq t ht, hpu]
              congr 1
              rw [div_div, ← pow_succ]
          · obtain ⟨ld, hld_mem, hld_eq⟩ := partial_fraction_distinct p.2.1 w hpu p.2.2
            let ld' := ld.map fun y ↦ (p.1 * y.1, y.2.1, y.2.2)
            refine ⟨ld' ++ ls₁, ?_, fun t ht ↦ ?_⟩
            · intro x hx
              rcases List.mem_append.mp hx with hx_ld | hx_ls
              · rw [List.mem_map] at hx_ld; obtain ⟨y, hy_mem, rfl⟩ := hx_ld
                rcases hld_mem y hy_mem with ⟨hyu, hys⟩ | ⟨hyw, hys⟩
                · exact ⟨hyu ▸ List.mem_cons_of_mem w hp_mem.1,
                    by simp [hys.trans_lt (Nat.lt_succ_of_lt hp_mem.2)]⟩
                · exact ⟨hyw ▸ List.mem_cons_self, by simp [hys]⟩
              · exact hls₁_mem x hx_ls
            · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
                hls₁_eq t ht]
              congr 1
              have hpu_nz : 1 - p.2.1 * t ≠ 0 := ht p.2.1 (List.mem_cons_of_mem w hp_mem.1)
              have hw_nz : 1 - w * t ≠ 0 := ht w List.mem_cons_self
              have hd := hld_eq t hpu_nz hw_nz
              have hld'_sum : (ld'.map fun y ↦ y.1 / (1 - y.2.1 * t) ^ (y.2.2 + 1)).sum =
                  p.1 * (ld.map fun y ↦ y.1 / (1 - y.2.1 * t) ^ (y.2.2 + 1)).sum := by
                simp only [ld', List.map_map, Function.comp_def, list_mul_sum]
                exact congrArg List.sum
                  (List.map_congr_left fun y _ ↦ (mul_div_assoc' _ _ _).symm)
              have h1 : (p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) / (1 - w * t) =
                  p.1 * (1 / ((1 - p.2.1 * t) ^ (p.2.2 + 1) * (1 - w * t))) := by
                rw [div_div, mul_div_assoc', mul_one]
              rw [h1, hd, ← hld'_sum]
      obtain ⟨terms₁, hterms₁_mem, hterms₁_eq⟩ := hterm_step terms₀ hterms₀_mem
      refine ⟨q₁, (c₁, w, 0) :: terms₁, hq₁_deg.trans hq₀_deg, ?_, fun t ht ↦ ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨List.mem_cons_self, by simp⟩
        · exact hterms₁_mem p hp'
      · have hw_nz : 1 - w * t ≠ 0 := ht w List.mem_cons_self
        have hL'_eq := hterms₀_eq t fun u hu ↦ ht u (List.mem_cons_of_mem w hu)
        rw [List.map_cons, List.prod_cons, mul_comm (1 - w * t), ← div_div, hL'_eq, add_div,
          hq₁_eq t hw_nz, div_eq_mul_inv (List.map _ terms₀).sum, list_sum_mul]
        have hdiv_eq :
            (terms₀.map fun p ↦ (p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) * (1 - w * t)⁻¹).sum =
            (terms₀.map fun p ↦ (p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) / (1 - w * t)).sum := by
          simp only [div_eq_mul_inv]
        rw [hdiv_eq, hterms₁_eq t ht]
        simp only [List.map_cons, List.sum_cons, zero_add, pow_one]; ring

private lemma hasSum_binom_inv_pow {w t : ℂ} (hw : ‖w‖ ≤ 1) (ht : ‖t‖ < 1) (r : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + r).choose r : ℂ) * w ^ k * t ^ k) (1 / (1 - w * t) ^ (r + 1)) := by
  have hwt : ‖w * t‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt ht
  have hps := Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero r
  have hmem : w * t ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.coe_one, eNorm_lt_coe]
    exact hwt
  have hs := hps.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [Nat.add_comm r k, mul_pow]; ring

private lemma hasSum_list_terms {α : Type*} (l : List α) (g : α → ℕ → ℂ) (v : α → ℂ)
    (hg : ∀ a ∈ l, HasSum (g a) (v a)) :
    HasSum (fun k ↦ (l.map fun a ↦ g a k).sum) (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg a List.mem_cons_self).add (ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb))

private lemma hasSum_ite_lt (N : ℕ) (g : ℕ → ℂ) :
    HasSum (fun k : ℕ ↦ if k < N then g k else 0) (∑ k ∈ Finset.range N, g k) := by
  have hsum : (∑ k ∈ Finset.range N, g k) = ∑ k ∈ Finset.range N, (if k < N then g k else 0) :=
    Finset.sum_congr rfl fun k hk ↦
      (ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hk)).elim).symm
  rw [hsum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ (hk (Finset.mem_range.mpr h)).elim

/-- Explicit coefficient and partial-fraction decomposition for sequences whose generating
function on `{t : ℂ | ‖t‖ < 1}` is `A(t) / ∏_{w ∈ L} (1 - w * t)` with `‖w‖ ≤ 1, w ≠ 1`. -/
theorem coeff_eq_of_rational_gf {f : ℕ → ℂ} {L : List ℂ} (hL : ∀ w ∈ L, ‖w‖ ≤ 1 ∧ w ≠ 1)
    (A : Polynomial ℂ)
    (hgf : ∀ t : ℂ, ‖t‖ < 1 →
      HasSum (fun k : ℕ ↦ f k * t ^ k) (A.eval t / (L.map (fun w ↦ 1 - w * t)).prod)) :
    ∃ q : Polynomial ℂ, ∃ terms : List (ℂ × ℂ × ℕ),
      q.natDegree ≤ A.natDegree ∧
      (∀ p ∈ terms, p.2.1 ∈ L ∧ p.2.2 < L.length) ∧
      (∀ t : ℂ, (∀ w ∈ L, 1 - w * t ≠ 0) →
        A.eval t / (L.map (fun w ↦ 1 - w * t)).prod =
          q.eval t + (terms.map fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum) ∧
      ∀ k : ℕ, f k = (if k < q.natDegree + 1 then q.coeff k else 0) +
        (terms.map fun p ↦ p.1 * ((k + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ k).sum := by
  obtain ⟨q, terms, hq_deg, hterms_mem, hterms_eq⟩ := partial_fraction_list L A
  refine ⟨q, terms, hq_deg, hterms_mem, hterms_eq, fun k ↦ ?_⟩
  let g : ℕ → ℂ := fun n ↦
    (if n < q.natDegree + 1 then q.coeff n else 0) +
      (terms.map fun p ↦ p.1 * ((n + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ n).sum
  have hdiff_hasSum : ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun n : ℕ ↦ (f n - g n) * t ^ n) 0 := by
    intro t ht
    have ht_nz : ∀ w ∈ L, 1 - w * t ≠ 0 := fun w hw heq ↦ by
      have hwt : ‖w * t‖ = 1 := by rw [show w * t = 1 by linear_combination -heq, norm_one]
      have hwt_lt : ‖w * t‖ < 1 := by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hL w hw).1).trans_lt ht
      linarith
    have hq_hs : HasSum (fun n : ℕ ↦ (if n < q.natDegree + 1 then q.coeff n else 0) * t ^ n)
        (q.eval t) := by
      rw [Polynomial.eval_eq_sum_range]
      exact (hasSum_ite_lt (q.natDegree + 1) fun n ↦ q.coeff n * t ^ n).congr_fun fun n ↦ by
        split_ifs <;> simp
    have hterms_hs : HasSum (fun n : ℕ ↦
          (terms.map fun p ↦ p.1 * ((n + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ n).sum * t ^ n)
        (terms.map fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum := by
      simp_rw [list_sum_mul]
      refine hasSum_list_terms terms
        (fun p n ↦ p.1 * ((n + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ n * t ^ n)
        (fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) fun p hp ↦ ?_
      simpa only [mul_assoc, mul_div_assoc', mul_one] using
        (hasSum_binom_inv_pow (hL p.2.1 (hterms_mem p hp).1).1 ht p.2.2).mul_left p.1
    have hg_hs : HasSum (fun n : ℕ ↦ g n * t ^ n)
        (A.eval t / (L.map (fun w ↦ 1 - w * t)).prod) := by
      rw [hterms_eq t ht_nz]
      exact (hq_hs.add hterms_hs).congr_fun fun n ↦ by dsimp only [g]; ring
    simpa only [sub_self, sub_mul] using (hgf t ht).sub hg_hs
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ f n - g n)
  have hfps : HasFPowerSeriesAt (0 : ℂ → ℂ) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    simpa [p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using
      hdiff_hasSum t ht
  have hcoeff := congr_fun (congr_arg FormalMultilinearSeries.coeff hfps.eq_zero) k
  simp only [p, FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  have hz : (0 : FormalMultilinearSeries ℂ ℂ ℂ).coeff k = 0 := by
    simp [FormalMultilinearSeries.coeff]
  rw [hz] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- Uniqueness of analytic continuation on any open right half-plane `{s : ℂ | σ₀ < s.re}` when
two holomorphic functions share the same Dirichlet series on `{s : ℂ | σ₁ < s.re}`. -/
theorem eqOn_of_hasSum_right_half_plane {x σ₀ σ₁ : ℝ} {f : ℕ → ℂ} {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {s : ℂ | σ₀ < s.re})
    (hG : AnalyticOnNhd ℂ G {s : ℂ | σ₀ < s.re})
    (hF_sum : ∀ s : ℂ, σ₁ < s.re → HasSum (fun k : ℕ ↦ f k * ((k : ℂ) + (x : ℂ)) ^ (-s)) (F s))
    (hG_sum : ∀ s : ℂ, σ₁ < s.re → HasSum (fun k : ℕ ↦ f k * ((k : ℂ) + (x : ℂ)) ^ (-s)) (G s)) :
    Set.EqOn F G {s : ℂ | σ₀ < s.re} := by
  let σ : ℝ := max σ₀ σ₁
  let z₀ : ℂ := ((σ + 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ {s : ℂ | σ₀ < s.re} := by
    simp only [Set.mem_ofPred_eq, z₀, Complex.ofReal_re, σ]; linarith [le_max_left σ₀ σ₁]
  have hev : F =ᶠ[𝓝 z₀] G := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨{s : ℂ | σ < s.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_, fun s hs ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, z₀, Complex.ofReal_re, σ]; linarith
    · exact (hF_sum s ((le_max_right σ₀ σ₁).trans_lt hs)).unique
        (hG_sum s ((le_max_right σ₀ σ₁).trans_lt hs))
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt σ₀).isPreconnected
    hz₀_mem hev

/-- Analytic continuation to `{s : ℂ | -1 < s.re}` of `∑' k, f k * (k + x) ^ (-s)` when
`f` has rational generating function `A(t) / ∏_{w ∈ L} (1 - w * t)` with `‖w‖ ≤ 1, w ≠ 1`,
together with the exact value `A(1) / ∏_{w ∈ L} (1 - w)` at `s = 0`. -/
theorem analyticContinuation_zero_of_rational_gf {x : ℝ} (hx : 0 < x)
    {f : ℕ → ℂ} {L : List ℂ} (hL : ∀ w ∈ L, ‖w‖ ≤ 1 ∧ w ≠ 1) (A : Polynomial ℂ)
    (hgf : ∀ t : ℂ, ‖t‖ < 1 →
      HasSum (fun k : ℕ ↦ f k * t ^ k) (A.eval t / (L.map (fun w ↦ 1 - w * t)).prod)) :
    ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F {s : ℂ | -1 < s.re} ∧
      (∀ s : ℂ, (L.length : ℝ) + 2 < s.re →
        HasSum (fun k : ℕ ↦ f k * ((k : ℂ) + (x : ℂ)) ^ (-s)) (F s)) ∧
      F 0 = A.eval 1 / (L.map (fun w ↦ 1 - w)).prod := by
  obtain ⟨q, terms, _, hterms_mem, hterms_eq, hf_eq⟩ := coeff_eq_of_rational_gf hL A hgf
  let F₀ : ℂ → ℂ := fun s ↦ ∑ k ∈ Finset.range (q.natDegree + 1),
    q.coeff k * ((k : ℂ) + (x : ℂ)) ^ (-s)
  let Fterm : ℂ × ℂ × ℕ → ℂ → ℂ := fun p s ↦
    p.1 * oscillatoryDirichletCont (p.2.2 + 2) (binomPoly p.2.2) x p.2.1 s
  let F : ℂ → ℂ := fun s ↦ F₀ s + (terms.map fun p ↦ Fterm p s).sum
  refine ⟨F, ?_, ?_, ?_⟩
  · have hdF₀ : Differentiable ℂ F₀ := fun s ↦
      DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_const _).mul (differentiable_cpowTerm hx k s)
    have hF₀ : AnalyticOnNhd ℂ F₀ {s : ℂ | -1 < s.re} :=
      hdF₀.differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
    have hterms_an : AnalyticOnNhd ℂ (fun s ↦ (terms.map fun p ↦ Fterm p s).sum)
        {s : ℂ | -1 < s.re} := by
      have hlist : ∀ ls : List (ℂ × ℂ × ℕ),
          (∀ p ∈ ls, p.2.1 ∈ L ∧ p.2.2 < L.length) →
          AnalyticOnNhd ℂ (fun s ↦ (ls.map fun p ↦ Fterm p s).sum) {s : ℂ | -1 < s.re} := by
        intro ls hls
        induction ls with
        | nil => simp only [List.map_nil, List.sum_nil]; exact analyticOnNhd_const
        | cons p ls ih =>
          simp only [List.map_cons, List.sum_cons]
          have hosc := analyticOnNhd_oscillatoryDirichletCont (p.2.2 + 2) (binomPoly p.2.2)
            hx (hL p.2.1 (hls p List.mem_cons_self).1).1
          have hdom : {s : ℂ | -1 < s.re} ⊆
              {s : ℂ | ((binomPoly p.2.2).natDegree : ℝ) + 1 - ((p.2.2 + 2 : ℕ) : ℝ) < s.re} :=
            fun s hs ↦ by
              change -1 < s.re at hs; change _ < s.re
              rw [binomPoly_natDegree]; push_cast; linarith
          exact (analyticOnNhd_const.mul (hosc.mono hdom)).add
            (ih fun q hq ↦ hls q (List.mem_cons_of_mem p hq))
      exact hlist terms hterms_mem
    exact hF₀.add hterms_an
  · intro s hs
    have hF₀_hs : HasSum (fun k : ℕ ↦
        (if k < q.natDegree + 1 then q.coeff k else 0) * ((k : ℂ) + (x : ℂ)) ^ (-s)) (F₀ s) := by
      have h1 : (fun k : ℕ ↦
            (if k < q.natDegree + 1 then q.coeff k else 0) * ((k : ℂ) + (x : ℂ)) ^ (-s)) =
          fun k : ℕ ↦
            if k < q.natDegree + 1 then q.coeff k * ((k : ℂ) + (x : ℂ)) ^ (-s) else 0 := by
        ext k; split_ifs <;> simp
      rw [h1]
      exact hasSum_ite_lt (q.natDegree + 1) fun k ↦ q.coeff k * ((k : ℂ) + (x : ℂ)) ^ (-s)
    have hterms_hs : HasSum (fun k : ℕ ↦
          (terms.map fun p ↦ p.1 * ((k + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ k).sum *
            ((k : ℂ) + (x : ℂ)) ^ (-s))
        (terms.map fun p ↦ Fterm p s).sum := by
      simp_rw [list_sum_mul]
      refine hasSum_list_terms terms
        (fun p k ↦ (p.1 * ((k + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ k) *
          ((k : ℂ) + (x : ℂ)) ^ (-s))
        (fun p ↦ Fterm p s) fun p hp ↦ ?_
      have hp_w := hL p.2.1 (hterms_mem p hp).1
      have hs_r : ((binomPoly p.2.2).natDegree : ℝ) + 1 < s.re := by
        rw [binomPoly_natDegree]
        have hle : (p.2.2 : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast (hterms_mem p hp).2
        linarith
      refine ((hasSum_oscillatoryDirichletCont (p.2.2 + 2) (binomPoly p.2.2) hx
        hp_w.1 hp_w.2 hs_r).mul_left p.1).congr_fun fun k ↦ ?_
      rw [binomPoly_eval_natCast]; ring
    refine (hF₀_hs.add hterms_hs).congr_fun fun k ↦ ?_
    rw [hf_eq k]; ring
  · have h1_nz : ∀ w ∈ L, 1 - w * (1 : ℂ) ≠ 0 := fun w hw ↦ by
      rw [mul_one]; exact sub_ne_zero.mpr (hL w hw).2.symm
    have hev1 := hterms_eq 1 h1_nz
    simp only [mul_one] at hev1
    rw [hev1]
    have hF₀0 : F₀ 0 = q.eval 1 := by
      rw [Polynomial.eval_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp
    have hterms0 : (terms.map fun p ↦ Fterm p 0).sum =
        (terms.map fun p ↦ p.1 / (1 - p.2.1) ^ (p.2.2 + 1)).sum := by
      congr 1; refine List.map_congr_left fun p hp ↦ ?_
      dsimp only [Fterm]
      rw [oscillatoryDirichletCont_binomPoly_zero p.2.2 (hL p.2.1 (hterms_mem p hp).1).2]; ring
    dsimp only [F]; rw [hF₀0, hterms0]

/-- Corollary: any function `G` holomorphic on `{s : ℂ | -1 < s.re}` that agrees with
`∑' k, f k * (k + x) ^ (-s)` for `Re(s)` sufficiently large must satisfy
`G 0 = A.eval 1 / (L.map (fun w ↦ 1 - w)).prod`. -/
theorem eq_eval_one_div_prod_of_analyticContinuation {x : ℝ} (hx : 0 < x)
    {f : ℕ → ℂ} {L : List ℂ} (hL : ∀ w ∈ L, ‖w‖ ≤ 1 ∧ w ≠ 1) (A : Polynomial ℂ)
    (hgf : ∀ t : ℂ, ‖t‖ < 1 →
      HasSum (fun k : ℕ ↦ f k * t ^ k) (A.eval t / (L.map (fun w ↦ 1 - w * t)).prod))
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G {s : ℂ | -1 < s.re}) {σ₁ : ℝ}
    (hG_sum : ∀ s : ℂ, σ₁ < s.re →
      HasSum (fun k : ℕ ↦ f k * ((k : ℂ) + (x : ℂ)) ^ (-s)) (G s)) :
    G 0 = A.eval 1 / (L.map (fun w ↦ 1 - w)).prod := by
  obtain ⟨F, hF, hF_sum, hF0⟩ := analyticContinuation_zero_of_rational_gf hx hL A hgf
  let σ : ℝ := max σ₁ ((L.length : ℝ) + 2)
  have heq := eqOn_of_hasSum_right_half_plane (x := x) (σ₀ := -1) (σ₁ := σ) hG hF
    (fun s hs ↦ hG_sum s ((le_max_left _ _).trans_lt hs))
    (fun s hs ↦ hF_sum s ((le_max_right _ _).trans_lt hs))
  exact (heq (by simp : (0 : ℂ) ∈ {s : ℂ | (-1 : ℝ) < s.re})).trans hF0

end RationalGeneratingFunction

end OscillatoryDirichlet
