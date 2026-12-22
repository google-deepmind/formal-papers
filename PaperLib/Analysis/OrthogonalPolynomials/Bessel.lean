module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bessel Orthogonal Polynomials

This module defines the generalized Bessel polynomials `Polynomial.genBesselPoly K α n` in `K[X]`
over any field `K` and parameter `α : K`, and over characteristic-zero fields establishes their
coefficients, low degrees, origin normalization, nonvanishing, exact degree criterion,
functoriality, `₂F₀` hypergeometric representation, reciprocal generalized Laguerre bridges,
complex Kummer `₁F₁` bridge, derivative shift, raising identity, standard and shifted second-order
Bessel differential equations, cleared and divided three-term recurrences, real Rodrigues
formula on `(0, ∞)`, and non-vacuity/degree-collapse witnesses.

## Main declarations

* `Polynomial.genBesselPoly`, `Polynomial.genBesselPoly_def`, `Polynomial.coeff_genBesselPoly`,
  `Polynomial.genBesselPoly_zero`, `Polynomial.genBesselPoly_one`, `Polynomial.genBesselPoly_two`,
  `Polynomial.eval_zero_genBesselPoly`, `Polynomial.genBesselPoly_ne_zero`,
  `Polynomial.map_genBesselPoly`: definition, coefficients, low degrees, origin value, nonvanishing,
  and functoriality.
* `Polynomial.degree_genBesselPoly_le`, `Polynomial.natDegree_genBesselPoly_le`,
  `Polynomial.coeff_genBesselPoly_self`, `Polynomial.degree_genBesselPoly`,
  `Polynomial.natDegree_genBesselPoly`, `Polynomial.leadingCoeff_genBesselPoly`: degree bounds, top
  coefficient, and exact degree / leading coefficient under `(n + α + 1)_n ≠ 0`.
* `Polynomial.eval_genBesselPoly_eq_terminatingGeneralized`,
  `Polynomial.eval_genBesselPoly_eq_generalized`: terminating and full `₂F₀` hypergeometric forms.
* `Polynomial.genBesselPoly_eval_eq_mul_genLaguerre`,
  `Polynomial.genLaguerre_eval_eq_mul_genBesselPoly`,
  `Polynomial.genBesselPoly_eval_eq_mul_kummerM`: reciprocal generalized Laguerre and Kummer `₁F₁`
  bridges.
* `Polynomial.derivative_genBesselPoly_succ`, `Polynomial.X_sq_mul_derivative_genBesselPoly_add`,
  `Polynomial.genBesselPoly_ode`, `Polynomial.eval_genBesselPoly_ode`,
  `Polynomial.genBesselPoly_comp_linear_ode`: derivative shift, raising identity, and standard and
  shifted Bessel ODEs.
* `Polynomial.genBesselPoly_mul_succ`, `Polynomial.genBesselPoly_succ_eq_add`,
  `Polynomial.eval_genBesselPoly_succ_eq_add`: cleared and divided three-term recurrences.
* `Polynomial.genBesselPoly_eq_rodrigues`: real Rodrigues differentiation formula on `(0, ∞)`.
* `Polynomial.genBesselPoly_neg_two_one`, `Polynomial.eval_genBesselPoly_neg_five_two`:
  degree-collapse and nontrivial quadratic witnesses.

## References

* E. I. Jafarov, S. M. Nagiyev, *On the exactly-solvable semi-infinite quantum well of the
  non-rectangular step-harmonic profile*, arXiv:2111.04065 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

section Helpers

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (m : ℕ) (a : R) :
    (ascPochhammer R (m + 1)).eval a = a * (ascPochhammer R m).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ring_choose_eq_ascPochhammer_neg {K : Type*} [Field K] [CharZero K]
    (x : K) (k : ℕ) :
    Ring.choose x k = (-1 : K) ^ k * (ascPochhammer K k).eval (-x) / (k ! : K) := by
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdesc : (descPochhammer ℤ k).smeval x = (descPochhammer K k).eval x := by
    rw [← eval₂_smulOneHom_eq_smeval, ← eval_map, descPochhammer_map]
  have hch := Ring.descPochhammer_eq_factorial_smul_choose x k
  rw [hdesc, nsmul_eq_mul] at hch
  have hasc := ascPochhammer_eval_neg_eq_descPochhammer K x k
  have hneg : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [eq_div_iff hkf, mul_comm, ← hch, hasc, ← mul_assoc, hneg, one_mul]

private lemma ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (k : ℕ) (a : R) :
    (ascPochhammer R k).eval a = ∏ j ∈ range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma neg_one_pow_mul_ascPochhammer_eval_neg_sub {R : Type*} [CommRing R]
    (n : ℕ) (α : R) :
    (-1 : R) ^ n * (ascPochhammer R n).eval (-2 * (n : R) - α) =
      (ascPochhammer R n).eval ((n : R) + α + 1) := by
  have hpow : (-1 : R) ^ n = ∏ _j ∈ range n, (-1 : R) := by simp
  rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
    hpow, ← prod_mul_distrib, ← prod_range_reflect]
  refine prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := mem_range.mp hj
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  ring

end Helpers

/-! ### Section 1: Definition, Low Degrees, Degree Bounds, and Base Change -/

/-- The `n`-th generalized Bessel polynomial $y_n(X; \alpha) \in K[X]$ over a field `K` (intended
with `2 ≠ 0`, e.g. characteristic zero) and parameter `α : K`. -/
noncomputable def genBesselPoly (K : Type*) [Field K] (α : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1),
    C ((n.choose k : K) * (ascPochhammer K k).eval ((n : K) + α + 1) / (2 : K) ^ k) * X ^ k

section AlgebraicField

variable (K : Type*) [Field K]

/-- Definitional expansion of `Polynomial.genBesselPoly`. -/
theorem genBesselPoly_def (α : K) (n : ℕ) :
    genBesselPoly K α n =
      ∑ k ∈ range (n + 1),
        C ((n.choose k : K) * (ascPochhammer K k).eval ((n : K) + α + 1) / (2 : K) ^ k) *
          X ^ k :=
  rfl

/-- Closed-form `k`-th coefficient of `genBesselPoly K α n`. -/
@[simp, grind =]
theorem coeff_genBesselPoly (α : K) (n k : ℕ) :
    (genBesselPoly K α n).coeff k =
      if k ≤ n then
        (n.choose k : K) * (ascPochhammer K k).eval ((n : K) + α + 1) / (2 : K) ^ k
      else 0 := by
  rw [genBesselPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [ite_eq_right hk]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by have := mem_range.mp hj; omega
    simp [hjk]

/-- The degree-`0` Bessel polynomial is `1`. -/
@[simp, grind =]
theorem genBesselPoly_zero (α : K) : genBesselPoly K α 0 = 1 := by
  rw [genBesselPoly_def, range_one, sum_singleton]
  simp

/-- The degree-`1` Bessel polynomial is `1 + C ((α + 2) / 2) * X`. -/
theorem genBesselPoly_one (α : K) :
    genBesselPoly K α 1 = 1 + C ((α + 2) / 2) * X := by
  rw [genBesselPoly_def, sum_range_succ, sum_range_one]
  rw [show ((1 : ℕ) : K) + α + 1 = α + 2 by push_cast; ring]
  simp

/-- Constant-term evaluation `y_n(0; α) = 1`. -/
@[simp]
theorem eval_zero_genBesselPoly (α : K) (n : ℕ) : (genBesselPoly K α n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_genBesselPoly]
  simp

/-- Every generalized Bessel polynomial is nonzero. -/
theorem genBesselPoly_ne_zero (α : K) (n : ℕ) : genBesselPoly K α n ≠ 0 := by
  intro h0
  have hev := congrArg (eval 0) h0
  simp at hev

/-- Upper bound `degree ≤ n` for `genBesselPoly K α n`. -/
theorem degree_genBesselPoly_le (α : K) (n : ℕ) : (genBesselPoly K α n).degree ≤ n := by
  rw [degree_le_iff_coeff_zero]
  intro k hk
  norm_cast at hk
  rw [coeff_genBesselPoly, ite_eq_right (not_le.mpr hk)]

/-- Upper bound `natDegree ≤ n` for `genBesselPoly K α n`. -/
theorem natDegree_genBesselPoly_le (α : K) (n : ℕ) : (genBesselPoly K α n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_genBesselPoly_le K α n)

/-- Top-degree coefficient `[X^n] y_n(X; α) = (n + α + 1)_n / 2^n`. -/
theorem coeff_genBesselPoly_self (α : K) (n : ℕ) :
    (genBesselPoly K α n).coeff n = (ascPochhammer K n).eval ((n : K) + α + 1) / (2 : K) ^ n := by
  rw [coeff_genBesselPoly, ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, one_mul]

end AlgebraicField

section AlgebraicCharZero

variable (K : Type*) [Field K] [CharZero K]

/-- The degree-`2` Bessel polynomial is
`1 + C (α + 3) * X + C ((α + 3) * (α + 4) / 4) * X ^ 2`. -/
theorem genBesselPoly_two (α : K) :
    genBesselPoly K α 2 =
      1 + C (α + 3) * X + C ((α + 3) * (α + 4) / 4) * X ^ 2 := by
  rw [genBesselPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
  rw [show ((2 : ℕ) : K) + α + 1 = α + 3 by push_cast; ring]
  have h2 : ((2 : ℕ).choose 1 : K) = 2 := by norm_num
  have h4 : (2 : K) ^ 2 = 4 := by norm_num
  have hp2 : (ascPochhammer K 2).eval (α + 3) = (α + 3) * (α + 4) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    ring
  have hdiv : 2 * (α + 3) / 2 = α + 3 := by
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2ne]
  simp [h4, hp2, hdiv]

/-- Exact degree in `WithBot ℕ` of `genBesselPoly K α n` whenever `(n + α + 1)_n ≠ 0`. -/
theorem degree_genBesselPoly (α : K) (n : ℕ)
    (h : (ascPochhammer K n).eval ((n : K) + α + 1) ≠ 0) :
    (genBesselPoly K α n).degree = n := by
  refine le_antisymm (degree_genBesselPoly_le K α n) (le_degree_of_ne_zero ?_)
  rw [coeff_genBesselPoly_self]
  exact div_ne_zero h (pow_ne_zero n two_ne_zero)

/-- Exact `natDegree` of `genBesselPoly K α n` whenever `(n + α + 1)_n ≠ 0`. -/
theorem natDegree_genBesselPoly (α : K) (n : ℕ)
    (h : (ascPochhammer K n).eval ((n : K) + α + 1) ≠ 0) :
    (genBesselPoly K α n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_genBesselPoly K α n h)

/-- Leading coefficient of `genBesselPoly K α n` whenever `(n + α + 1)_n ≠ 0`. -/
theorem leadingCoeff_genBesselPoly (α : K) (n : ℕ)
    (h : (ascPochhammer K n).eval ((n : K) + α + 1) ≠ 0) :
    (genBesselPoly K α n).leadingCoeff =
      (ascPochhammer K n).eval ((n : K) + α + 1) / (2 : K) ^ n := by
  rw [leadingCoeff, natDegree_genBesselPoly K α n h, coeff_genBesselPoly_self]

end AlgebraicCharZero

/-- Functoriality of `genBesselPoly` under field homomorphisms. -/
@[simp]
theorem map_genBesselPoly {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (α : K) (n : ℕ) :
    (genBesselPoly K α n).map f = genBesselPoly L (f α) n := by
  ext k
  rw [coeff_map, coeff_genBesselPoly, coeff_genBesselPoly]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, ite_eq_left hk, map_div₀, map_mul, map_pow, map_natCast, map_ofNat,
      ← eval_map_apply, ascPochhammer_map, map_add, map_add, map_natCast, map_one]
  · rw [ite_eq_right hk, ite_eq_right hk, map_zero]

/-! ### Section 2: Hypergeometric `₂F₀`, Generalized Laguerre, and Kummer `₁F₁` Bridges -/

section Bridges

variable (K : Type*) [Field K] [CharZero K]

/-- Terminating `₂F₀` hypergeometric representation:
`y_n(x; α) = ₂F₀(-n, n + α + 1; -; -x / 2)`. -/
theorem eval_genBesselPoly_eq_terminatingGeneralized (α : K) (n : ℕ) (x : K) :
    (genBesselPoly K α n).eval x =
      Hypergeometric.terminatingGeneralized n ![-(n : K), (n : K) + α + 1] ![] (-x / 2) := by
  rw [genBesselPoly_def, eval_finsetSum, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2k : (2 : K) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hneg : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [eval_mul, eval_C, eval_pow, eval_X, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rw [ascPochhammer_eval_neg_natCast_eq, show -x / 2 = (-1 : K) * (x / 2) by ring, mul_pow,
    div_pow]
  field_simp [hkf, h2k]
  linear_combination (n.choose k : K) * (ascPochhammer K k).eval ((n : K) + α + 1) * x ^ k *
    hneg.symm

/-- Full `Hypergeometric.generalized` `₂F₀` representation over any topological
characteristic-zero field `K`. -/
theorem eval_genBesselPoly_eq_generalized [TopologicalSpace K] (α : K) (n : ℕ) (x : K) :
    (genBesselPoly K α n).eval x =
      Hypergeometric.generalized ![-(n : K), (n : K) + α + 1] ![] (-x / 2) := by
  rw [eval_genBesselPoly_eq_terminatingGeneralized K α n x,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

/-- Reciprocal generalized Laguerre bridge: for `x ≠ 0`,
`y_n(x; α) = (-1)^n * n! * (x / 2)^n * L_n^{(-2n - α - 1)}(2 / x)`. -/
theorem genBesselPoly_eval_eq_mul_genLaguerre (α : K) (n : ℕ) {x : K} (hx : x ≠ 0) :
    (genBesselPoly K α n).eval x =
      (-1 : K) ^ n * (n ! : K) * (x / 2) ^ n *
        (genLaguerre K (-2 * (n : K) - α - 1) n).eval (2 / x) := by
  rw [genBesselPoly_def, genLaguerre_def, eval_finsetSum, eval_finsetSum, mul_sum]
  conv_rhs => rw [← sum_range_reflect _ (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have href : n + 1 - 1 - k = n - k := by omega
  have hsub : n - (n - k) = k := by omega
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have h2k : (2 : K) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h2nk : (2 : K) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) two_ne_zero
  have h2n : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  have hxnk : x ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hx
  have hchoose : (n.choose k : K) * (k ! : K) * ((n - k)! : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpow_x : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hpow_2 : (2 : K) ^ k * (2 : K) ^ (n - k) = (2 : K) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hpow_neg : (-1 : K) ^ n * ((-1 : K) ^ (n - k) * (-1 : K) ^ k) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hkn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hxk : (x / 2) ^ n * (2 / x) ^ (n - k) = x ^ k / (2 : K) ^ k := by
    rw [div_pow, div_pow, ← hpow_x, ← hpow_2]
    field_simp [hx, h2k, h2nk]
  have hfac : (n ! : K) / ((k ! : K) * ((n - k)! : K)) = (n.choose k : K) := by
    rw [← hchoose]; field_simp [hkf, hnkf]
  rw [href, hsub, eval_mul, eval_C, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X,
    show (-2 * (n : K) - α - 1) + (n : K) = -((n : K) + α + 1) by ring,
    ring_choose_eq_ascPochhammer_neg, neg_neg]
  calc (n.choose k : K) * (ascPochhammer K k).eval ((n : K) + α + 1) / (2 : K) ^ k * x ^ k
      = 1 * ((n.choose k : K) * (x ^ k / (2 : K) ^ k)) *
          (ascPochhammer K k).eval ((n : K) + α + 1) := by ring
    _ = ((-1 : K) ^ n * ((-1 : K) ^ (n - k) * (-1 : K) ^ k)) *
          (((n ! : K) / ((k ! : K) * ((n - k)! : K))) * ((x / 2) ^ n * (2 / x) ^ (n - k))) *
          (ascPochhammer K k).eval ((n : K) + α + 1) := by rw [hpow_neg, hfac, hxk]
    _ = (-1 : K) ^ n * (n ! : K) * (x / 2) ^ n *
          ((-1 : K) ^ (n - k) * ((-1 : K) ^ k * (ascPochhammer K k).eval ((n : K) + α + 1) /
            (k ! : K)) / ((n - k)! : K) * (2 / x) ^ (n - k)) := by ring

/-- Converse Laguerre-to-Bessel bridge: for `z ≠ 0`,
`L_n^{(β)}(z) = ((-1)^n / n!) * z^n * y_n(2 / z; -2n - β - 1)`. -/
theorem genLaguerre_eval_eq_mul_genBesselPoly (β : K) (n : ℕ) {z : K} (hz : z ≠ 0) :
    (genLaguerre K β n).eval z =
      (-1 : K) ^ n / (n ! : K) * z ^ n *
        (genBesselPoly K (-2 * (n : K) - β - 1) n).eval (2 / z) := by
  have hx : (2 / z : K) ≠ 0 := div_ne_zero two_ne_zero hz
  have hbr := genBesselPoly_eval_eq_mul_genLaguerre K (-2 * (n : K) - β - 1) n hx
  have h2z : 2 / (2 / z) = z := by field_simp [hz]
  have h2z2 : (2 / z) / 2 = z⁻¹ := by field_simp [hz]
  have hparam : -2 * (n : K) - (-2 * (n : K) - β - 1) - 1 = β := by ring
  rw [h2z, h2z2, hparam] at hbr
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hzinv : z ^ n * z⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  have hpow_neg : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hbr]
  calc (genLaguerre K β n).eval z
      = ((-1 : K) ^ n * (-1 : K) ^ n) * ((n ! : K) / (n ! : K)) * (z ^ n * z⁻¹ ^ n) *
          (genLaguerre K β n).eval z := by rw [hpow_neg, div_self hnf, hzinv]; ring
    _ = _ := by ring

end Bridges

/-- Complex Kummer `₁F₁` bridge: for `z ≠ 0` and `-2n - α + k ≠ 0` for all `k < n`,
`y_n(z; α) = (n + α + 1)_n * (z / 2)^n * kummerM (-n) (-2n - α) (2 / z)`. -/
theorem genBesselPoly_eval_eq_mul_kummerM (α : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hα : ∀ k < n, (-2 * (n : ℂ) - α) + k ≠ 0) :
    (genBesselPoly ℂ α n).eval z =
      (ascPochhammer ℂ n).eval ((n : ℂ) + α + 1) * (z / 2) ^ n *
        Complex.kummerM (-(n : ℂ)) (-2 * (n : ℂ) - α) (2 / z) := by
  have hα' : ∀ k < n, (-2 * (n : ℂ) - α - 1) + 1 + k ≠ 0 := fun k hk ↦ by
    simpa [sub_add_cancel] using hα k hk
  have hlag := genLaguerre_eval_eq_mul_kummerM n hα' (2 / z)
  rw [show (-2 * (n : ℂ) - α - 1) + 1 = -2 * (n : ℂ) - α by ring] at hlag
  rw [genBesselPoly_eval_eq_mul_genLaguerre ℂ α n hz, hlag]
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpoch := neg_one_pow_mul_ascPochhammer_eval_neg_sub n α
  calc (-1 : ℂ) ^ n * (n ! : ℂ) * (z / 2) ^ n *
          ((ascPochhammer ℂ n).eval (-2 * (n : ℂ) - α) / (n ! : ℂ) *
            Complex.kummerM (-(n : ℂ)) (-2 * (n : ℂ) - α) (2 / z))
      = ((-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (-2 * (n : ℂ) - α)) *
          ((n ! : ℂ) / (n ! : ℂ)) * (z / 2) ^ n *
          Complex.kummerM (-(n : ℂ)) (-2 * (n : ℂ) - α) (2 / z) := by ring
    _ = (ascPochhammer ℂ n).eval ((n : ℂ) + α + 1) * (z / 2) ^ n *
          Complex.kummerM (-(n : ℂ)) (-2 * (n : ℂ) - α) (2 / z) := by
        rw [hpoch, div_self hnf, mul_one]

/-! ### Section 3: Derivative Shift, Raising Identity, ODEs, and Recurrences -/

section DifferentialAndRecurrence

variable (K : Type*) [Field K] [CharZero K]

/-- Derivative shift identity:
`y'_{n+1}(X; α) = ((n + 1)(n + α + 2) / 2) * y_n(X; α + 2)`. -/
theorem derivative_genBesselPoly_succ (α : K) (n : ℕ) :
    (genBesselPoly K α (n + 1)).derivative =
      C (((n : K) + 1) * ((n : K) + α + 2) / 2) * genBesselPoly K (α + 2) n := by
  ext k
  rw [coeff_derivative, coeff_C_mul, coeff_genBesselPoly, coeff_genBesselPoly]
  by_cases hk : k ≤ n
  · have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_succ hk
    rw [ite_eq_left hk1, ite_eq_left hk]
    have hbin : ((n + 1).choose (k + 1) : K) * ((k : K) + 1) =
        ((n : K) + 1) * (n.choose k : K) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    have hpoch : (ascPochhammer K (k + 1)).eval (((n + 1 : ℕ) : K) + α + 1) =
        ((n : K) + α + 2) * (ascPochhammer K k).eval ((n : K) + (α + 2) + 1) := by
      rw [eval_ascPochhammer_succ_left]
      have ha1 : ((n + 1 : ℕ) : K) + α + 1 = (n : K) + α + 2 := by push_cast; ring
      have ha2 : (n : K) + α + 2 + 1 = (n : K) + (α + 2) + 1 := by ring
      rw [ha1, ha2]
    have h2k : (2 : K) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    rw [pow_succ]
    push_cast
    field_simp [h2k, h2]
    calc ((n + 1).choose (k + 1) : K) *
            (ascPochhammer K (k + 1)).eval ((n : K) + 1 + α + 1) * ((k : K) + 1)
        = (((n + 1).choose (k + 1) : K) * ((k : K) + 1)) *
            (ascPochhammer K (k + 1)).eval (((n + 1 : ℕ) : K) + α + 1) := by
            push_cast; ring
      _ = ((n : K) + 1) * (n.choose k : K) *
            (((n : K) + α + 2) * (ascPochhammer K k).eval ((n : K) + (α + 2) + 1)) := by
            rw [hbin, hpoch]
      _ = ((n : K) + 1) * ((n : K) + α + 2) * (n.choose k : K) *
            (ascPochhammer K k).eval ((n : K) + (α + 2) + 1) := by ring
  · have hk1 : ¬ k + 1 ≤ n + 1 := by omega
    rw [ite_eq_right hk1, ite_eq_right hk, zero_mul, mul_zero]

/-- Bessel raising identity:
`X^2 * y'_n(X; α + 2) + ((α + 2) * X + 2) * y_n(X; α + 2) = 2 * y_{n+1}(X; α)`. -/
theorem X_sq_mul_derivative_genBesselPoly_add (α : K) (n : ℕ) :
    X ^ 2 * (genBesselPoly K (α + 2) n).derivative +
        (C (α + 2) * X + 2) * genBesselPoly K (α + 2) n =
      2 * genBesselPoly K α (n + 1) := by
  ext k
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rcases k with _ | _ | m
  · simp [coeff_genBesselPoly]
  · have h2le : ¬ 2 ≤ 1 := by omega
    rw [coeff_add, coeff_X_pow_mul', ite_eq_right h2le, zero_add, add_mul, mul_assoc (C (α + 2)),
      coeff_add, coeff_C_mul, coeff_X_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_genBesselPoly,
      coeff_genBesselPoly, coeff_genBesselPoly, ite_eq_left (Nat.zero_le n),
      ite_eq_left (Nat.le_add_left 1 n)]
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_one_right,
        ascPochhammer_zero, ascPochhammer_one]
      simp only [Nat.cast_one, eval_one, eval_X, pow_zero, mul_one, div_one]
      push_cast; field_simp [h2]; ring
    · obtain rfl : n = 0 := by omega
      simp; field_simp [h2]; ring
  · have hsub : m + 1 + 1 - 2 = m := by omega
    have hm12 : m + 1 + 1 = m + 2 := by omega
    rw [coeff_add, coeff_X_pow_mul', ite_eq_left (Nat.le_add_left 2 m), hsub, add_mul,
      mul_assoc (C (α + 2)), coeff_add, coeff_C_mul, coeff_X_mul, coeff_ofNat_mul,
      coeff_ofNat_mul, coeff_derivative, coeff_genBesselPoly, coeff_genBesselPoly,
      coeff_genBesselPoly]
    by_cases hm2 : m + 2 ≤ n
    · have hm1 : m + 1 ≤ n := by omega
      have hm2' : m + 2 ≤ n + 1 := Nat.le_succ_of_le hm2
      rw [ite_eq_left hm1, ite_eq_left hm2, ite_eq_left hm2', hm12]
      have harg_n : (n : K) + (α + 2) + 1 = (n : K) + α + 3 := by ring
      have hpoch_curr : (ascPochhammer K (m + 2)).eval ((n : K) + (α + 2) + 1) =
          ((n : K) + α + (m : K) + 4) *
            (ascPochhammer K (m + 1)).eval ((n : K) + α + 3) := by
        rw [ascPochhammer_succ_eval, harg_n]; push_cast; ring
      have hpoch_next : (ascPochhammer K (m + 2)).eval (((n + 1 : ℕ) : K) + α + 1) =
          ((n : K) + α + 2) * (ascPochhammer K (m + 1)).eval ((n : K) + α + 3) := by
        rw [eval_ascPochhammer_succ_left]
        have ha1 : ((n + 1 : ℕ) : K) + α + 1 = (n : K) + α + 2 := by push_cast; ring
        have ha2 : (n : K) + α + 2 + 1 = (n : K) + α + 3 := by ring
        rw [ha1, ha2]
      have hbin_abs : (n.choose (m + 2) : K) * ((m : K) + 2) =
          ((n : K) - (m : K) - 1) * (n.choose (m + 1) : K) := by
        have hnat : n.choose (m + 2) * (m + 2) = (n - (m + 1)) * n.choose (m + 1) := by
          rw [mul_comm (n - (m + 1))]
          exact Nat.choose_succ_right_eq n (m + 1)
        have hcast : ((n - (m + 1) : ℕ) : K) = (n : K) - (m : K) - 1 := by
          rw [Nat.cast_sub hm1]; push_cast; ring
        have hk : (n.choose (m + 2) : K) * ((m : K) + 2) =
            ((n - (m + 1) : ℕ) : K) * (n.choose (m + 1) : K) := by
          exact_mod_cast hnat
        rwa [hcast] at hk
      have hpas : ((n + 1).choose (m + 2) : K) =
          (n.choose (m + 2) : K) + (n.choose (m + 1) : K) := by
        exact_mod_cast (Nat.choose_succ_succ n (m + 1)).trans (add_comm _ _)
      have h2m1 : (2 : K) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
      have h2m2 : (2 : K) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) two_ne_zero
      rw [hpoch_curr, hpoch_next, harg_n, hpas, pow_succ (2 : K) (m + 1)]
      set P := (ascPochhammer K (m + 1)).eval ((n : K) + α + 3)
      field_simp [h2m1, h2m2, h2]
      linear_combination P * hbin_abs
    · have hmn : n < m + 2 := Nat.lt_of_not_ge hm2
      rcases eq_or_ne (m + 1) n with hm1_eq | hm1_ne
      · subst hm1_eq
        simp only [hm12, le_refl, ↓reduceIte, Nat.not_succ_le_self, mul_zero, add_zero,
          Nat.choose_self, Nat.cast_one, one_mul]
        have harg : ((m + 1 : ℕ) : K) + (α + 2) + 1 = (m : K) + α + 4 := by push_cast; ring
        have hpoch_next : (ascPochhammer K (m + 2)).eval (((m + 1 + 1 : ℕ) : K) + α + 1) =
            ((m : K) + α + 3) * (ascPochhammer K (m + 1)).eval ((m : K) + α + 4) := by
          rw [eval_ascPochhammer_succ_left]
          have ha1 : ((m + 1 + 1 : ℕ) : K) + α + 1 = (m : K) + α + 3 := by push_cast; ring
          have ha2 : (m : K) + α + 3 + 1 = (m : K) + α + 4 := by ring
          rw [ha1, ha2]
        have h2m1 : (2 : K) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
        have hpow : (2 : K) ^ (m + 2) = (2 : K) ^ (m + 1) * 2 := pow_succ 2 (m + 1)
        rw [hpoch_next, harg, hpow]
        field_simp [h2m1, h2]
        ring
      · have hm1' : ¬ m + 1 ≤ n := by omega
        have hm2' : ¬ m + 2 ≤ n + 1 := by omega
        rw [hm12, ite_eq_right hm1', ite_eq_right hm2, ite_eq_right hm2']
        simp

/-- Standard Bessel second-order differential equation in `K[X]`:
`X^2 * y_n''(X; α) + ((α + 2) * X + 2) * y_n'(X; α) = n(n + α + 1) * y_n(X; α)`. -/
theorem genBesselPoly_ode (α : K) (n : ℕ) :
    X ^ 2 * (genBesselPoly K α n).derivative.derivative +
        (C (α + 2) * X + 2) * (genBesselPoly K α n).derivative =
      C ((n : K) * ((n : K) + α + 1)) * genBesselPoly K α n := by
  cases n with
  | zero => simp
  | succ m =>
    have hd := derivative_genBesselPoly_succ K α m
    have hraise := congrArg (C (((m : K) + 1) * ((m : K) + α + 2) / 2) * ·)
      (X_sq_mul_derivative_genBesselPoly_add K α m)
    have hcoeff : C (((m : K) + 1) * ((m : K) + α + 2) / 2) * 2 =
        C (((m : K) + 1) * (((m : K) + 1) + α + 1)) := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      rw [← C_ofNat 2, ← map_mul]
      congr 1
      field_simp [h2]; ring
    rw [hd, derivative_C_mul]
    push_cast
    linear_combination hraise + genBesselPoly K α (m + 1) * hcoeff

/-- Pointwise Bessel second-order differential equation over `K`. -/
theorem eval_genBesselPoly_ode (α : K) (n : ℕ) (x : K) :
    x ^ 2 * (genBesselPoly K α n).derivative.derivative.eval x +
        ((α + 2) * x + 2) * (genBesselPoly K α n).derivative.eval x =
      (n : K) * ((n : K) + α + 1) * (genBesselPoly K α n).eval x := by
  simpa using congrArg (eval x) (genBesselPoly_ode K α n)

end DifferentialAndRecurrence

/-- Shifted real Bessel second-order differential equation for `t ↦ y_n((2t + 2d) / β; α)`:
`(ξ + d)^2 * ỹ_n''(ξ) + ((α + 2)(ξ + d) + β) * ỹ_n'(ξ) = n(n + α + 1) * ỹ_n(ξ)`. -/
theorem genBesselPoly_comp_linear_ode (d : ℝ) {β : ℝ} (hβ : β ≠ 0) (α : ℝ) (n : ℕ) (ξ : ℝ) :
    (ξ + d) ^ 2 *
        deriv (deriv fun t ↦ (genBesselPoly ℝ α n).eval ((2 * t + 2 * d) / β)) ξ +
      ((α + 2) * (ξ + d) + β) *
        deriv (fun t ↦ (genBesselPoly ℝ α n).eval ((2 * t + 2 * d) / β)) ξ =
      (n : ℝ) * ((n : ℝ) + α + 1) * (genBesselPoly ℝ α n).eval ((2 * ξ + 2 * d) / β) := by
  let p := genBesselPoly ℝ α n
  have hlin : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (2 * u + 2 * d) / β) (2 / β) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u + 2 * d) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const (2 * d)
    simpa using h1.div_const β
  have hd1 : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ p.eval ((2 * u + 2 * d) / β))
        (p.derivative.eval ((2 * t + 2 * d) / β) * (2 / β)) t := fun t ↦ by
    simpa [Function.comp_def] using (p.hasDerivAt ((2 * t + 2 * d) / β)).comp t (hlin t)
  have hfun1 : deriv (fun u : ℝ ↦ p.eval ((2 * u + 2 * d) / β)) =
      fun t : ℝ ↦ p.derivative.eval ((2 * t + 2 * d) / β) * (2 / β) :=
    _root_.funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ p.derivative.eval ((2 * t + 2 * d) / β) * (2 / β))
      (p.derivative.derivative.eval ((2 * ξ + 2 * d) / β) * (2 / β) * (2 / β)) ξ := by
    simpa [Function.comp_def] using
      ((p.derivative.hasDerivAt ((2 * ξ + 2 * d) / β)).comp ξ (hlin ξ)).mul_const (2 / β)
  rw [hfun1, hd2.deriv]
  have hode := eval_genBesselPoly_ode ℝ α n ((2 * ξ + 2 * d) / β)
  dsimp only [p] at hode ⊢
  set y2 := (genBesselPoly ℝ α n).derivative.derivative.eval ((2 * ξ + 2 * d) / β)
  set y1 := (genBesselPoly ℝ α n).derivative.eval ((2 * ξ + 2 * d) / β)
  have hrew : (ξ + d) ^ 2 * (y2 * (2 / β) * (2 / β)) +
        ((α + 2) * (ξ + d) + β) * (y1 * (2 / β)) =
      ((2 * ξ + 2 * d) / β) ^ 2 * y2 + ((α + 2) * ((2 * ξ + 2 * d) / β) + 2) * y1 := by
    field_simp [hβ]
  rw [hrew, hode]

section Recurrence

variable (K : Type*) [Field K] [CharZero K]

private lemma genBesselPoly_mul_succ_coeff_ge_two {α : K} {n m : ℕ} (hn : 1 ≤ n)
    (hm2 : m + 2 ≤ n) :
    2 * ((n : K) + α + 1) * (2 * (n : K) + α) *
        (((n + 1).choose (m + 2) : K) *
          (ascPochhammer K (m + 2)).eval (((n + 1 : ℕ) : K) + α + 1) / (2 : K) ^ (m + 2)) =
      (2 * (n : K) + α + 1) * (2 * α) *
          ((n.choose (m + 2) : K) *
            (ascPochhammer K (m + 2)).eval ((n : K) + α + 1) / (2 : K) ^ (m + 2)) +
        (2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) *
          ((n.choose (m + 1) : K) *
            (ascPochhammer K (m + 1)).eval ((n : K) + α + 1) / (2 : K) ^ (m + 1)) +
        2 * (n : K) * (2 * (n : K) + α + 2) *
          (((n - 1).choose (m + 2) : K) *
            (ascPochhammer K (m + 2)).eval (((n - 1 : ℕ) : K) + α + 1) / (2 : K) ^ (m + 2)) := by
  have hk_le : m + 2 ≤ n + 1 := Nat.le_succ_of_le hm2
  have hk_fac : ((m + 2)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + 2).factorial_ne_zero
  have hn1k_fac : ((n + 1 - (m + 2))! : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n + 1 - (m + 2)).factorial_ne_zero
  have h2m2 : (2 : K) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) two_ne_zero
  have h2m1 : (2 : K) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
  have hn_pos : 0 < n := hn
  have hn_ne_nat : n ≠ 0 := Nat.ne_of_gt hn_pos
  have hn_ne : (n : K) ≠ 0 := by exact_mod_cast hn_ne_nat
  set P : K := (ascPochhammer K m).eval ((n : K) + α + 2)
  have hpoch_np1 : (ascPochhammer K (m + 2)).eval (((n + 1 : ℕ) : K) + α + 1) =
      ((n : K) + α + (m : K) + 2) * ((n : K) + α + (m : K) + 3) * P := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have harg : ((n + 1 : ℕ) : K) + α + 1 = (n : K) + α + 2 := by push_cast; ring
    rw [harg]
    push_cast
    ring
  have hpoch_n_2 : (ascPochhammer K (m + 2)).eval ((n : K) + α + 1) =
      ((n : K) + α + 1) * ((n : K) + α + (m : K) + 2) * P := by
    rw [ascPochhammer_succ_eval, eval_ascPochhammer_succ_left]
    have harg : (n : K) + α + 1 + 1 = (n : K) + α + 2 := by ring
    rw [harg]
    push_cast
    ring
  have hpoch_n_1 : (ascPochhammer K (m + 1)).eval ((n : K) + α + 1) =
      ((n : K) + α + 1) * P := by
    rw [eval_ascPochhammer_succ_left, show (n : K) + α + 1 + 1 = (n : K) + α + 2 by ring]
  have hpoch_nm1 : (ascPochhammer K (m + 2)).eval (((n - 1 : ℕ) : K) + α + 1) =
      ((n : K) + α) * ((n : K) + α + 1) * P := by
    have harg : ((n - 1 : ℕ) : K) + α + 1 = (n : K) + α := by
      rw [Nat.cast_sub hn]; push_cast; ring
    rw [harg, eval_ascPochhammer_succ_left, eval_ascPochhammer_succ_left,
      show (n : K) + α + 1 + 1 = (n : K) + α + 2 by ring]
    ring
  have hch_np1 : ((n + 1).choose (m + 2) : K) * ((m + 2)! : K) * ((n + 1 - (m + 2))! : K) =
      ((n : K) + 1) * (n ! : K) := by
    have h : (n + 1).choose (m + 2) * (m + 2)! * (n + 1 - (m + 2))! = (n + 1) * n ! := by
      rw [Nat.choose_mul_factorial_mul_factorial hk_le, Nat.factorial_succ]
    exact_mod_cast h
  have hch_n_2 : (n.choose (m + 2) : K) * ((m + 2)! : K) * ((n + 1 - (m + 2))! : K) =
      ((n : K) + 1 - ((m : K) + 2)) * (n ! : K) := by
    have hnat : n.choose (m + 2) * (m + 2)! * (n + 1 - (m + 2))! =
        (n + 1 - (m + 2)) * n ! := by
      rw [show n + 1 - (m + 2) = (n - (m + 2)) + 1 by omega, Nat.factorial_succ]
      calc n.choose (m + 2) * (m + 2)! * ((n - (m + 2) + 1) * (n - (m + 2))!)
          = (n - (m + 2) + 1) * (n.choose (m + 2) * (m + 2)! * (n - (m + 2))!) := by ring
        _ = (n - (m + 2) + 1) * n ! := by rw [Nat.choose_mul_factorial_mul_factorial hm2]
    have hcast : ((n + 1 - (m + 2) : ℕ) : K) = (n : K) + 1 - ((m : K) + 2) := by
      rw [Nat.cast_sub hk_le]; push_cast; ring
    have hk : (n.choose (m + 2) : K) * ((m + 2)! : K) * ((n + 1 - (m + 2))! : K) =
        ((n + 1 - (m + 2) : ℕ) : K) * (n ! : K) := by
      exact_mod_cast hnat
    rwa [hcast] at hk
  have hch_n_1 : (n.choose (m + 1) : K) * ((m + 2)! : K) * ((n + 1 - (m + 2))! : K) =
      ((m : K) + 2) * (n ! : K) := by
    have hnat : n.choose (m + 1) * (m + 2)! * (n + 1 - (m + 2))! = (m + 2) * n ! := by
      rw [Nat.factorial_succ (m + 1), show n + 1 - (m + 2) = n - (m + 1) by omega]
      calc n.choose (m + 1) * ((m + 1 + 1) * (m + 1)!) * (n - (m + 1))!
          = (m + 2) * (n.choose (m + 1) * (m + 1)! * (n - (m + 1))!) := by ring
        _ = (m + 2) * n ! := by rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    have hk : (n.choose (m + 1) : K) * ((m + 2)! : K) * ((n + 1 - (m + 2))! : K) =
        ((m + 2 : ℕ) : K) * (n ! : K) := by
      exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_ofNat] using hk
  have hch_nm1 : (n : K) * ((n - 1).choose (m + 2) : K) * ((m + 2)! : K) *
      ((n + 1 - (m + 2))! : K) =
      ((n : K) - ((m : K) + 2)) * ((n : K) + 1 - ((m : K) + 2)) * (n ! : K) := by
    by_cases hnm : m + 2 ≤ n - 1
    · have hnat : n * (n - 1).choose (m + 2) * (m + 2)! * (n + 1 - (m + 2))! =
          (n - (m + 2)) * (n + 1 - (m + 2)) * n ! := by
        have hf1 : (n + 1 - (m + 2))! = (n + 1 - (m + 2)) * (n - (m + 2))! := by
          rw [show n + 1 - (m + 2) = (n - (m + 2)) + 1 by omega, Nat.factorial_succ,
            show n - (m + 2) + 1 = n + 1 - (m + 2) by omega]
        have hf2 : (n - (m + 2))! = (n - (m + 2)) * (n - 1 - (m + 2))! := by
          rw [show n - (m + 2) = (n - 1 - (m + 2)) + 1 by omega, Nat.factorial_succ,
            show n - 1 - (m + 2) + 1 = n - (m + 2) by omega]
        have hch := Nat.choose_mul_factorial_mul_factorial hnm
        have hnfac := Nat.mul_factorial_pred hn_ne_nat
        rw [hf1, hf2]
        calc n * (n - 1).choose (m + 2) * (m + 2)! *
                ((n + 1 - (m + 2)) * ((n - (m + 2)) * (n - 1 - (m + 2))!))
            = (n - (m + 2)) * (n + 1 - (m + 2)) *
                (n * ((n - 1).choose (m + 2) * (m + 2)! * (n - 1 - (m + 2))!)) := by ring
          _ = (n - (m + 2)) * (n + 1 - (m + 2)) * n ! := by rw [hch, hnfac]
      have hc1 : ((n + 1 - (m + 2) : ℕ) : K) = (n : K) + 1 - ((m : K) + 2) := by
        rw [Nat.cast_sub hk_le]; push_cast; ring
      have hc2 : ((n - (m + 2) : ℕ) : K) = (n : K) - ((m : K) + 2) := by
        rw [Nat.cast_sub hm2]; push_cast; ring
      have hk : (n : K) * ((n - 1).choose (m + 2) : K) * ((m + 2)! : K) *
          ((n + 1 - (m + 2))! : K) =
          ((n - (m + 2) : ℕ) : K) * ((n + 1 - (m + 2) : ℕ) : K) * (n ! : K) := by
        exact_mod_cast hnat
      rwa [hc1, hc2] at hk
    · have hmn_eq : n = m + 2 := by omega
      have hlt : n - 1 < m + 2 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, hmn_eq]
      push_cast; ring
  rw [hpoch_np1, hpoch_n_2, hpoch_n_1, hpoch_nm1]
  refine mul_right_cancel₀ h2m2
    (mul_right_cancel₀ hk_fac (mul_right_cancel₀ hn1k_fac (mul_right_cancel₀ hn_ne ?_)))
  have hcL : 2 * ((n : K) + α + 1) * (2 * (n : K) + α) *
      (((n + 1).choose (m + 2) : K) *
        (((n : K) + α + (m : K) + 2) * ((n : K) + α + (m : K) + 3) * P) /
        (2 : K) ^ (m + 2)) * (2 : K) ^ (m + 2) =
      2 * ((n : K) + α + 1) * (2 * (n : K) + α) * ((n + 1).choose (m + 2) : K) *
        ((n : K) + α + (m : K) + 2) * ((n : K) + α + (m : K) + 3) * P := by
    rw [mul_assoc (2 * ((n : K) + α + 1) * (2 * (n : K) + α)), div_mul_cancel₀ _ h2m2]; ring
  have hcR1 : (2 * (n : K) + α + 1) * (2 * α) *
      ((n.choose (m + 2) : K) * (((n : K) + α + 1) * ((n : K) + α + (m : K) + 2) * P) /
        (2 : K) ^ (m + 2)) * (2 : K) ^ (m + 2) =
      (2 * (n : K) + α + 1) * (2 * α) * (n.choose (m + 2) : K) *
        ((n : K) + α + 1) * ((n : K) + α + (m : K) + 2) * P := by
    rw [mul_assoc ((2 * (n : K) + α + 1) * (2 * α)), div_mul_cancel₀ _ h2m2]; ring
  have hcR2 : (2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) *
      ((n.choose (m + 1) : K) * (((n : K) + α + 1) * P) / (2 : K) ^ (m + 1)) *
      (2 : K) ^ (m + 2) =
      (2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) *
        (n.choose (m + 1) : K) * ((n : K) + α + 1) * P * 2 := by
    rw [pow_succ (2 : K) (m + 1), mul_assoc (_ * _), ← mul_assoc (_ / _),
      div_mul_cancel₀ _ h2m1]; ring
  have hcR3 : 2 * (n : K) * (2 * (n : K) + α + 2) *
      (((n - 1).choose (m + 2) : K) * (((n : K) + α) * ((n : K) + α + 1) * P) /
        (2 : K) ^ (m + 2)) * (2 : K) ^ (m + 2) =
      2 * (n : K) * (2 * (n : K) + α + 2) * ((n - 1).choose (m + 2) : K) *
        ((n : K) + α) * ((n : K) + α + 1) * P := by
    rw [mul_assoc (2 * (n : K) * (2 * (n : K) + α + 2)), div_mul_cancel₀ _ h2m2]; ring
  rw [add_mul _ _ ((2 : K) ^ (m + 2)), add_mul _ _ ((2 : K) ^ (m + 2)), hcL, hcR1, hcR2, hcR3]
  have hpoly : 2 * ((n : K) + α + 1) * (2 * (n : K) + α) * (((n : K) + 1) * (n ! : K)) *
        ((n : K) + α + (m : K) + 2) * ((n : K) + α + (m : K) + 3) * P * (n : K) =
      ((2 * (n : K) + α + 1) * (2 * α) * (((n : K) + 1 - ((m : K) + 2)) * (n ! : K)) *
        ((n : K) + α + 1) * ((n : K) + α + (m : K) + 2) * P +
      2 * (2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) *
        (((m : K) + 2) * (n ! : K)) * ((n : K) + α + 1) * P) * (n : K) +
      2 * (2 * (n : K) + α + 2) *
        (((n : K) - ((m : K) + 2)) * ((n : K) + 1 - ((m : K) + 2)) * (n ! : K)) *
        ((n : K) + α) * ((n : K) + α + 1) * P * (n : K) := by
    ring
  linear_combination hpoly +
    2 * ((n : K) + α + 1) * (2 * (n : K) + α) * ((n : K) + α + (m : K) + 2) *
      ((n : K) + α + (m : K) + 3) * P * (n : K) * hch_np1 -
    (2 * (n : K) + α + 1) * (2 * α) * ((n : K) + α + 1) *
      ((n : K) + α + (m : K) + 2) * P * (n : K) * hch_n_2 -
    2 * (2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) *
      ((n : K) + α + 1) * P * (n : K) * hch_n_1 -
    2 * (2 * (n : K) + α + 2) * ((n : K) + α) * ((n : K) + α + 1) * P * (n : K) * hch_nm1

/-- Cleared-denominator three-term recurrence for `genBesselPoly K α` in `K[X]`. -/
theorem genBesselPoly_mul_succ (α : K) (n : ℕ) :
    C (2 * ((n : K) + α + 1) * (2 * (n : K) + α)) * genBesselPoly K α (n + 1) =
      C (2 * (n : K) + α + 1) *
          (C (2 * α) + C ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) * X) *
          genBesselPoly K α n +
        C (2 * (n : K) * (2 * (n : K) + α + 2)) * genBesselPoly K α (n - 1) := by
  cases n with
  | zero =>
    rw [genBesselPoly_one, genBesselPoly_zero]
    have hcoeff : 2 * (α + 1) * α * ((α + 2) / 2) = (α + 1) * (α * (α + 2)) := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]
    simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, map_zero, mul_one, add_zero]
    rw [mul_add, ← mul_assoc (C _), ← C_mul, hcoeff]
    simp only [map_mul]
    ring
  | succ r =>
    set n := r + 1
    have hn : 1 ≤ n := Nat.succ_pos r
    have hrhs_rew : C (2 * (n : K) + α + 1) *
          (C (2 * α) + C ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) * X) *
          genBesselPoly K α n =
        C ((2 * (n : K) + α + 1) * (2 * α)) * genBesselPoly K α n +
          C ((2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2))) *
            (X * genBesselPoly K α n) := by
      simp only [map_mul]; ring
    rw [hrhs_rew]
    ext k
    rcases k with _ | _ | m
    · simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_genBesselPoly, Nat.zero_le,
        ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, eval_one, pow_zero,
        mul_one, div_one, mul_zero, add_zero]
      ring
    · simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_genBesselPoly]
      by_cases hn2 : 1 ≤ n - 1
      · rw [ite_eq_left (Nat.le_add_left 1 n), ite_eq_left hn, ite_eq_left (Nat.zero_le n),
          ite_eq_left hn2]
        simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, ascPochhammer_zero,
          ascPochhammer_one, Nat.cast_one, eval_one, eval_X, pow_zero, pow_one, mul_one, div_one]
        rw [Nat.cast_sub hn, Nat.cast_one]
        have h2 : (2 : K) ≠ 0 := two_ne_zero
        push_cast; field_simp [h2]; ring
      · have hr0 : r = 0 := by omega
        subst hr0
        rw [ite_eq_left (Nat.le_add_left 1 n), ite_eq_left hn, ite_eq_left (Nat.zero_le n),
          ite_eq_right hn2]
        simp only [n, Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
          ascPochhammer_zero, ascPochhammer_one, Nat.cast_one, eval_one, eval_X, pow_zero,
          pow_one, mul_one, mul_zero, add_zero, div_one]
        have h2 : (2 : K) ≠ 0 := two_ne_zero
        push_cast; field_simp [h2]; ring
    · simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_genBesselPoly]
      by_cases hm2 : m + 2 ≤ n
      · have hm1 : m + 1 ≤ n := by omega
        have hm2' : m + 2 ≤ n + 1 := Nat.le_succ_of_le hm2
        have hnm1 : m + 2 ≤ n - 1 ↔ m + 2 < n := by omega
        rw [ite_eq_left hm2', ite_eq_left hm2, ite_eq_left hm1]
        by_cases hlt : m + 2 < n
        · rw [ite_eq_left (hnm1.mpr hlt)]
          exact genBesselPoly_mul_succ_coeff_ge_two K hn hm2
        · rw [ite_eq_right (mt hnm1.mp hlt), mul_zero, add_zero]
          have h := genBesselPoly_mul_succ_coeff_ge_two K (α := α) hn hm2
          rwa [Nat.choose_eq_zero_of_lt (by omega : n - 1 < m + 2), Nat.cast_zero, zero_mul,
            zero_div, mul_zero, add_zero] at h
      · have hgt : n < m + 2 := Nat.lt_of_not_ge hm2
        have hm2_nm1 : ¬ m + 2 ≤ n - 1 := by omega
        rw [ite_eq_right hm2, ite_eq_right hm2_nm1, mul_zero, mul_zero, add_zero, zero_add]
        rcases eq_or_ne (m + 1) n with hm1_eq | hm1_ne
        · rw [hm1_eq]
          simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
          have hpoch : (ascPochhammer K (n + 1)).eval (((n + 1 : ℕ) : K) + α + 1) *
              ((n : K) + α + 1) =
              (2 * (n : K) + α + 1) * (2 * (n : K) + α + 2) *
                (ascPochhammer K n).eval ((n : K) + α + 1) := by
            have h1 : (ascPochhammer K (n + 2)).eval ((n : K) + α + 1) =
                ((n : K) + α + 1) * (ascPochhammer K (n + 1)).eval (((n + 1 : ℕ) : K) + α + 1) := by
              rw [eval_ascPochhammer_succ_left]
              have ha : ((n + 1 : ℕ) : K) + α + 1 = (n : K) + α + 1 + 1 := by push_cast; ring
              rw [ha]
            have h2 : (ascPochhammer K (n + 2)).eval ((n : K) + α + 1) =
                (ascPochhammer K n).eval ((n : K) + α + 1) *
                  (2 * (n : K) + α + 1) * (2 * (n : K) + α + 2) := by
              rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
              push_cast; ring
            linear_combination h2 - h1
          have h2n : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
          have h2 : (2 : K) ≠ 0 := two_ne_zero
          have h2n1 : (2 : K) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) two_ne_zero
          refine mul_right_cancel₀ h2n1 ?_
          have hl : 2 * ((n : K) + α + 1) * (2 * (n : K) + α) *
              ((ascPochhammer K (n + 1)).eval (((n + 1 : ℕ) : K) + α + 1) / (2 : K) ^ (n + 1)) *
              (2 : K) ^ (n + 1) =
              2 * ((n : K) + α + 1) * (2 * (n : K) + α) *
                (ascPochhammer K (n + 1)).eval (((n + 1 : ℕ) : K) + α + 1) := by
            rw [mul_assoc (2 * ((n : K) + α + 1) * (2 * (n : K) + α)), div_mul_cancel₀ _ h2n1]
          have hr : (2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) *
              ((ascPochhammer K n).eval ((n : K) + α + 1) / (2 : K) ^ n) * (2 : K) ^ (n + 1) =
              2 * (2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) *
                (ascPochhammer K n).eval ((n : K) + α + 1) := by
            rw [pow_succ (2 : K) n, mul_assoc (_ * _), ← mul_assoc (_ / _),
              div_mul_cancel₀ _ h2n]; ring
          rw [hl, hr]
          linear_combination 2 * (2 * (n : K) + α) * hpoch
        · have hm2' : ¬ m + 2 ≤ n + 1 := by omega
          have hm1' : ¬ m + 1 ≤ n := by omega
          rw [ite_eq_right hm2', ite_eq_right hm1', mul_zero, mul_zero]

/-- Divided-denominator three-term recurrence for `genBesselPoly K α (n + 1)` whenever
`n + α + 1 ≠ 0` and `2 * n + α ≠ 0`. -/
theorem genBesselPoly_succ_eq_add (α : K) (n : ℕ)
    (h1 : (n : K) + α + 1 ≠ 0) (h2 : 2 * (n : K) + α ≠ 0) :
    genBesselPoly K α (n + 1) =
      (C (α * (2 * (n : K) + α + 1) / (((n : K) + α + 1) * (2 * (n : K) + α))) +
          C ((2 * (n : K) + α + 1) * (2 * (n : K) + α + 2) /
            (2 * ((n : K) + α + 1))) * X) * genBesselPoly K α n +
        C ((n : K) * (2 * (n : K) + α + 2) /
          (((n : K) + α + 1) * (2 * (n : K) + α))) * genBesselPoly K α (n - 1) := by
  have hden : (2 : K) * ((n : K) + α + 1) * (2 * (n : K) + α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero h1) h2
  have hrec := congrArg (C (2 * ((n : K) + α + 1) * (2 * (n : K) + α))⁻¹ * ·)
    (genBesselPoly_mul_succ K α n)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hden, map_one, one_mul] at hrec
  rw [hrec]
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hc1 : (2 * ((n : K) + α + 1) * (2 * (n : K) + α))⁻¹ *
      ((2 * (n : K) + α + 1) * (2 * α)) =
      α * (2 * (n : K) + α + 1) / (((n : K) + α + 1) * (2 * (n : K) + α)) := by
    field_simp [h1, h2, h2ne]
  have hc2 : (2 * ((n : K) + α + 1) * (2 * (n : K) + α))⁻¹ *
      ((2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2))) =
      (2 * (n : K) + α + 1) * (2 * (n : K) + α + 2) / (2 * ((n : K) + α + 1)) := by
    field_simp [h1, h2, h2ne]
  have hc3 : (2 * ((n : K) + α + 1) * (2 * (n : K) + α))⁻¹ *
      (2 * (n : K) * (2 * (n : K) + α + 2)) =
      (n : K) * (2 * (n : K) + α + 2) / (((n : K) + α + 1) * (2 * (n : K) + α)) := by
    field_simp [h1, h2, h2ne]
  calc C (2 * ((n : K) + α + 1) * (2 * (n : K) + α))⁻¹ *
          (C (2 * (n : K) + α + 1) *
            (C (2 * α) + C ((2 * (n : K) + α) * (2 * (n : K) + α + 2)) * X) *
            genBesselPoly K α n +
          C (2 * (n : K) * (2 * (n : K) + α + 2)) * genBesselPoly K α (n - 1))
      = (C ((2 * ((n : K) + α + 1) * (2 * (n : K) + α))⁻¹ * ((2 * (n : K) + α + 1) * (2 * α))) +
            C ((2 * ((n : K) + α + 1) * (2 * (n : K) + α))⁻¹ *
              ((2 * (n : K) + α + 1) * ((2 * (n : K) + α) * (2 * (n : K) + α + 2)))) * X) *
            genBesselPoly K α n +
          C ((2 * ((n : K) + α + 1) * (2 * (n : K) + α))⁻¹ *
            (2 * (n : K) * (2 * (n : K) + α + 2))) * genBesselPoly K α (n - 1) := by
          simp only [map_mul]; ring
    _ = _ := by rw [hc1, hc2, hc3]

/-- Pointwise divided-denominator three-term recurrence for `genBesselPoly K α (n + 1)`. -/
theorem eval_genBesselPoly_succ_eq_add (α : K) (n : ℕ)
    (h1 : (n : K) + α + 1 ≠ 0) (h2 : 2 * (n : K) + α ≠ 0) (x : K) :
    (genBesselPoly K α (n + 1)).eval x =
      (α * (2 * (n : K) + α + 1) / (((n : K) + α + 1) * (2 * (n : K) + α)) +
          (2 * (n : K) + α + 1) * (2 * (n : K) + α + 2) /
            (2 * ((n : K) + α + 1)) * x) * (genBesselPoly K α n).eval x +
        (n : K) * (2 * (n : K) + α + 2) /
          (((n : K) + α + 1) * (2 * (n : K) + α)) * (genBesselPoly K α (n - 1)).eval x := by
  simpa using congrArg (eval x) (genBesselPoly_succ_eq_add K α n h1 h2)

end Recurrence

/-! ### Section 4: Rodrigues Formula and Concrete Witnesses -/

private lemma iteratedDeriv_bessel_rodrigues_aux (n : ℕ) :
    ∀ (α : ℝ) {x : ℝ}, 0 < x →
      iteratedDeriv n (fun t : ℝ ↦ t ^ (2 * (n : ℝ) + α) * Real.exp (-2 / t)) x =
        (2 : ℝ) ^ n * x ^ α * Real.exp (-2 / x) * (genBesselPoly ℝ α n).eval x := by
  induction n with
  | zero =>
    intro α x _
    simp
  | succ m ih =>
    intro α x hx
    have hfun : (fun t : ℝ ↦ t ^ (2 * ((m + 1 : ℕ) : ℝ) + α) * Real.exp (-2 / t)) =
        fun t : ℝ ↦ t ^ (2 * (m : ℝ) + (α + 2)) * Real.exp (-2 / t) := by
      ext t
      rw [show 2 * ((m + 1 : ℕ) : ℝ) + α = 2 * (m : ℝ) + (α + 2) by push_cast; ring]
    rw [iteratedDeriv_succ, hfun]
    have hev : iteratedDeriv m
        (fun t : ℝ ↦ t ^ (2 * (m : ℝ) + (α + 2)) * Real.exp (-2 / t)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (2 : ℝ) ^ m * t ^ (α + 2) * Real.exp (-2 / t) *
          (genBesselPoly ℝ (α + 2) m).eval t := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact ih (α + 2) ht
    rw [hev.deriv_eq]
    have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (α + 2)) ((α + 2) * x ^ (α + 1)) x := by
      have h := Real.hasDerivAt_rpow_const (p := α + 2) (Or.inl hx.ne')
      simpa [show α + 2 - 1 = α + 1 by ring] using h
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 / t))
        (Real.exp (-2 / x) * (2 / x ^ 2)) x := by
      have hdiv : HasDerivAt (fun t : ℝ ↦ -2 / t) (2 / x ^ 2) x := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_inv hx.ne').const_mul (-2 : ℝ)).congr_deriv
          (by ring)
      exact hdiv.exp
    have hd_poly : HasDerivAt (fun t : ℝ ↦ (genBesselPoly ℝ (α + 2) m).eval t)
        ((genBesselPoly ℝ (α + 2) m).derivative.eval x) x :=
      (genBesselPoly ℝ (α + 2) m).hasDerivAt x
    have hd_prod := ((hd_rpow.const_mul ((2 : ℝ) ^ m)).mul hd_exp).mul hd_poly
    have hfun_prod :
        ((fun t : ℝ ↦ (2 : ℝ) ^ m * t ^ (α + 2)) * fun t : ℝ ↦ Real.exp (-2 / t)) *
          (fun t : ℝ ↦ (genBesselPoly ℝ (α + 2) m).eval t) =
        fun t : ℝ ↦ (2 : ℝ) ^ m * t ^ (α + 2) * Real.exp (-2 / t) *
          (genBesselPoly ℝ (α + 2) m).eval t :=
      rfl
    have hpow1 : x ^ (α + 1) = x * x ^ α := by
      rw [Real.rpow_add hx, Real.rpow_one, mul_comm]
    have hpow2 : x ^ (α + 2) = x ^ 2 * x ^ α := by
      rw [Real.rpow_add hx, Real.rpow_two, mul_comm]
    have hraise := congrArg (eval x) (X_sq_mul_derivative_genBesselPoly_add ℝ α m)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hraise
    rw [← hfun_prod, hd_prod.deriv]
    dsimp only [Pi.mul_apply]
    rw [hpow1, hpow2]
    have hcancel : x ^ 2 * x ^ α * (Real.exp (-2 / x) * (2 / x ^ 2)) =
        2 * x ^ α * Real.exp (-2 / x) := by
      have hxne : x ≠ 0 := hx.ne'
      field_simp [hxne]
    calc ((2 : ℝ) ^ m * ((α + 2) * (x * x ^ α)) * Real.exp (-2 / x) +
            (2 : ℝ) ^ m * (x ^ 2 * x ^ α) * (Real.exp (-2 / x) * (2 / x ^ 2))) *
            (genBesselPoly ℝ (α + 2) m).eval x +
          (2 : ℝ) ^ m * (x ^ 2 * x ^ α) * Real.exp (-2 / x) *
            (genBesselPoly ℝ (α + 2) m).derivative.eval x
        = (2 : ℝ) ^ m * x ^ α * Real.exp (-2 / x) *
            (x ^ 2 * (genBesselPoly ℝ (α + 2) m).derivative.eval x +
              ((α + 2) * x + 2) * (genBesselPoly ℝ (α + 2) m).eval x) := by
            linear_combination
              (2 : ℝ) ^ m * (genBesselPoly ℝ (α + 2) m).eval x * hcancel
      _ = (2 : ℝ) ^ m * x ^ α * Real.exp (-2 / x) *
            (2 * (genBesselPoly ℝ α (m + 1)).eval x) := by rw [hraise]
      _ = (2 : ℝ) ^ (m + 1) * x ^ α * Real.exp (-2 / x) *
            (genBesselPoly ℝ α (m + 1)).eval x := by rw [pow_succ]; ring

/-- **Rodrigues differentiation formula** for real Bessel polynomials on `(0, ∞)`:
`y_n(x; α) = 2^(-n) * x^(-α) * exp (2 / x) *`
`iteratedDeriv n (fun t ↦ t^(2n + α) * exp (-2 / t)) x`. -/
theorem genBesselPoly_eq_rodrigues (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (genBesselPoly ℝ α n).eval x =
      (2 : ℝ) ^ (-(n : ℤ)) * x ^ (-α) * Real.exp (2 / x) *
        iteratedDeriv n (fun t : ℝ ↦ t ^ (2 * (n : ℝ) + α) * Real.exp (-2 / t)) x := by
  rw [iteratedDeriv_bessel_rodrigues_aux n α hx]
  have h2 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)]
  have hxpow : x ^ (-α) * x ^ α = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hexp : Real.exp (2 / x) * Real.exp (-2 / x) = 1 := by
    rw [← Real.exp_add, show (2 / x : ℝ) + -2 / x = 0 by ring, Real.exp_zero]
  calc (genBesselPoly ℝ α n).eval x
      = ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) * (x ^ (-α) * x ^ α) *
          (Real.exp (2 / x) * Real.exp (-2 / x)) * (genBesselPoly ℝ α n).eval x := by
          rw [h2, hxpow, hexp, one_mul, one_mul, one_mul]
    _ = _ := by ring

/-- Concrete degree-collapse witness at `α = -2` and `n = 1`, where `(1 + α + 1)_1 = 0` and
`genBesselPoly ℝ (-2) 1 = 1` (degree `0 ≠ 1`). -/
theorem genBesselPoly_neg_two_one : genBesselPoly ℝ (-2) 1 = 1 := by
  rw [genBesselPoly_one]
  norm_num

/-- Concrete nontrivial quadratic witness at `α = -5` and `n = 2`:
`y_2(x; -5) = 1 - 2x + x^2 / 2`. -/
theorem eval_genBesselPoly_neg_five_two (x : ℝ) :
    (genBesselPoly ℝ (-5) 2).eval x = 1 - 2 * x + x ^ 2 / 2 := by
  rw [genBesselPoly_two]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  ring

end Polynomial
