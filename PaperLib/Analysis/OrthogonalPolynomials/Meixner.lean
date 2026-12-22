module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Racah
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Meixner Polynomials

This module defines the univariate discrete Meixner polynomials `Polynomial.meixnerPoly K β c m`
in `K[X]` over any field `K` via their finite rising-Pochhammer expansion (Koekoek–Lesky–Swarttouw):
$$M_m(X; \beta, c) = \sum_{k=0}^m (-1)^k \binom{m}{k} \frac{(1 - c^{-1})^k}{(\beta)_k} (-X)_k,$$
establishes their low-degree formulas, origin normalization `M_m(0; β, c) = 1`, exact degree and
leading coefficient, self-duality `M_m(x; β, c) = M_x(m; β, c)` at natural numbers, functoriality
under field homomorphisms, `${}_2F_1` hypergeometric representations, negative-binomial weight and
generating-function expansion, discrete orthogonality, second-order difference equation on `K[X]`
and on the generating function, and concrete rational witnesses.

## Main declarations

* `Polynomial.meixnerPoly`, `Polynomial.meixnerPoly_def`, `Polynomial.meixnerPoly_zero`,
  `Polynomial.meixnerPoly_one`, `Polynomial.meixnerPoly_two`, `Polynomial.eval_meixnerPoly`,
  `Polynomial.eval_zero_meixnerPoly`, `Polynomial.meixnerPoly_ne_zero`,
  `Polynomial.eval_natCast_meixnerPoly_symm`, `Polynomial.map_meixnerPoly`: definition,
  low-degree expansions, evaluations, self-duality, and base change.
* `Polynomial.degree_meixnerPoly_le`, `Polynomial.natDegree_meixnerPoly_le`,
  `Polynomial.coeff_meixnerPoly_self`, `Polynomial.degree_meixnerPoly`,
  `Polynomial.natDegree_meixnerPoly`, `Polynomial.leadingCoeff_meixnerPoly`: degree bounds and
  exact degree / leading coefficient formulas.
* `Polynomial.eval_meixnerPoly_eq_terminatingGeneralized`,
  `Polynomial.eval_meixnerPoly_eq_generalized`,
  `Polynomial.eval_meixnerPoly_eq_ordinaryHypergeometric`: terminating and analytic `${}_2F_1`
  hypergeometric representations over characteristic-zero fields.
* `Polynomial.meixnerDiffOpPoly`, `Polynomial.meixnerDiffOpPoly_def`,
  `Polynomial.meixnerDiffOpPolyLM`, `Polynomial.meixnerDiffOpPolyLM_apply`,
  `Polynomial.meixnerDiffOpPoly_C`, `Polynomial.degree_meixnerDiffOpPoly_X_pow_sub_lt`,
  `Polynomial.meixnerDiffOpPoly_ascPochhammer_comp_neg_X_succ`,
  `Polynomial.meixnerDiffOpPoly_meixnerPoly`: polynomial second-order difference operator,
  degree-lowering property, and eigenpolynomial identity in `K[X]`.
* `Polynomial.meixnerWeight`, `Polynomial.meixnerWeight_def`, `Polynomial.meixnerWeight_nonneg`,
  `Polynomial.meixnerWeight_pos`, `Polynomial.meixnerWeight_eq_negativeBinomialWeightReal`,
  `Polynomial.hasSum_meixnerWeight`, `Polynomial.meixnerDualNormWeight`,
  `Polynomial.meixnerDualNormWeight_def`, `Polynomial.meixnerDualNormWeight_pos`,
  `Polynomial.meixnerGenFun`, `Polynomial.meixnerGenFun_def`, `Polynomial.hasSum_meixnerGenFun`,
  `Polynomial.summable_meixnerWeight_mul_eval`, `Polynomial.tsum_meixnerWeight_mul_meixnerPoly`:
  negative-binomial orthogonality weight, generating function, and discrete orthogonality.
* `Polynomial.meixnerDiffOp`, `Polynomial.meixnerDiffOp_def`,
  `Polynomial.meixnerDiffOp_eval_eq_eval_meixnerDiffOpPoly`, `Polynomial.meixnerDiffOp_meixnerPoly`,
  `Polynomial.meixnerDiffOp_meixnerGenFun`: real discrete difference operator, eigenpolynomial
  equations, and generating-function differential-difference identity.
* `Polynomial.meixnerPoly_witness_one`, `Polynomial.meixnerPoly_witness_two`: concrete
  non-vacuity witnesses at degrees `1` and `2` over `ℚ` and `ℝ`.

## References

* Ryu Sasaki, *Multivariate Meixner polynomials as Birth and Death polynomials*,
  arXiv:2310.04968 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {β : K} {m k : ℕ}
    (hβ : ∀ j < m, β + (j : K) ≠ 0) (hk : k ≤ m) :
    (ascPochhammer K k).eval β ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hjb⟩
  exact hβ j (lt_of_lt_of_le hj hk) (by linear_combination hjb)

private lemma natDegree_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_neg, natDegree_X, mul_one]

private lemma leadingCoeff_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).leadingCoeff = (-1 : K) ^ k := by
  have hdeg : (-X : K[X]).natDegree ≠ 0 := by rw [natDegree_neg, natDegree_X]; exact Nat.one_ne_zero
  rw [leadingCoeff_comp hdeg, (monic_ascPochhammer K k).leadingCoeff, one_mul,
    leadingCoeff_neg, leadingCoeff_X, ascPochhammer_natDegree]

private lemma degree_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).degree = k := by
  have hne : (ascPochhammer K k).comp (-X) ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_ascPochhammer_comp_neg_X (K := K) k
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero k (by norm_num) hlc.symm
  rw [degree_eq_natDegree hne, natDegree_ascPochhammer_comp_neg_X]

private lemma ascPochhammer_comp_neg_X_sub_add_one {K : Type*} [CommRing K] (k : ℕ) :
    (ascPochhammer K (k + 1)).comp (-X) - (ascPochhammer K (k + 1)).comp (-(X + 1)) =
      C ((k + 1 : ℕ) : K) * (ascPochhammer K k).comp (-X) := by
  have hL : (ascPochhammer K (k + 1)).comp (-X) =
      (ascPochhammer K k).comp (-X) * (-X + (k : K[X])) := by
    rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp]
  have hR : (ascPochhammer K (k + 1)).comp (-(X + 1)) =
      (-X - 1) * (ascPochhammer K k).comp (-X) := by
    have hs : -(X + 1 : K[X]) + 1 = -X := by ring
    rw [ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc, add_comp, X_comp, one_comp, hs]; ring
  rw [hL, hR]; simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]; ring

private lemma X_mul_ascPochhammer_comp_neg_X_sub_sub_one {K : Type*} [CommRing K] (k : ℕ) :
    X * ((ascPochhammer K k).comp (-X) - (ascPochhammer K k).comp (-(X - 1))) =
      C (k : K) * (ascPochhammer K k).comp (-X) := by
  cases k with
  | zero => simp
  | succ k =>
    have hL : (ascPochhammer K (k + 1)).comp (-X) =
        (-X) * (ascPochhammer K k).comp (-X + 1) := by
      rw [ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc, add_comp, X_comp, one_comp]
    have hR : (ascPochhammer K (k + 1)).comp (-(X - 1)) =
        (ascPochhammer K k).comp (-X + 1) * (-(X - 1) + (k : K[X])) := by
      rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp,
        show -(X - 1 : K[X]) = -X + 1 by ring]
    rw [hL, hR]; simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]; ring

private lemma C_add_X_mul_ascPochhammer_comp_neg_X {K : Type*} [CommRing K] (β : K) (k : ℕ) :
    (C β + X) * (ascPochhammer K k).comp (-X) =
      C (β + (k : K)) * (ascPochhammer K k).comp (-X) - (ascPochhammer K (k + 1)).comp (-X) := by
  have h1 : (ascPochhammer K (k + 1)).comp (-X) =
      (ascPochhammer K k).comp (-X) * (-X + C (k : K)) := by
    rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, C_eq_natCast]
  rw [h1, map_add, map_natCast, mul_comm ((ascPochhammer K k).comp (-X)) _]; ring

private lemma ascPochhammer_eval_add_nat {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + (m : R)) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma gamma_add_nat_eq_ascPochhammer_mul_gamma {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Real.Gamma (β + (k : ℝ)) = (ascPochhammer ℝ k).eval β * Real.Gamma β := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]; ring

private lemma multichoose_nonneg_of_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    0 ≤ Ring.multichoose β k := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer β k
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  exact nonneg_of_mul_nonneg_right (h ▸ (ascPochhammer_pos k β hβ).le) (by positivity)

private lemma powerSeries_eq_zero_of_mem_ball {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ x, |x| < r → HasSum (fun n ↦ a n * x ^ n) 0) : ∀ n : ℕ, a n = 0 := by
  have hp : HasFPowerSeriesAt (0 : ℝ → ℝ) (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hsum z hz
  intro n
  simpa [FormalMultilinearSeries.ofScalars] using
    congrArg (fun s : FormalMultilinearSeries ℝ ℝ ℝ ↦ s n (fun _ ↦ 1)) hp.eq_zero

/-! ### Section 1: Definition, Low Degrees, Evaluations, and Base Change -/

section Field

variable (K : Type*) [Field K]

/-- The `m`-th univariate Meixner polynomial $M_m(X; \beta, c) \in K[X]$ over a field `K`
with parameters `β, c : K`. -/
noncomputable def meixnerPoly (β c : K) (m : ℕ) : K[X] :=
  ∑ k ∈ range (m + 1),
    C ((-1 : K) ^ k * (m.choose k : K) * (1 - c⁻¹) ^ k / (ascPochhammer K k).eval β) *
      (ascPochhammer K k).comp (-X)

/-- Definitional expansion of `Polynomial.meixnerPoly`. -/
theorem meixnerPoly_def (β c : K) (m : ℕ) :
    meixnerPoly K β c m =
      ∑ k ∈ range (m + 1),
        C ((-1 : K) ^ k * (m.choose k : K) * (1 - c⁻¹) ^ k / (ascPochhammer K k).eval β) *
          (ascPochhammer K k).comp (-X) :=
  rfl

/-- The degree-`0` Meixner polynomial is `1`. -/
@[simp, grind =]
theorem meixnerPoly_zero (β c : K) : meixnerPoly K β c 0 = 1 := by
  rw [meixnerPoly_def, range_one, sum_singleton]
  simp

/-- The degree-`1` Meixner polynomial is `1 + C ((1 - c⁻¹) / β) * X`. -/
theorem meixnerPoly_one (β c : K) :
    meixnerPoly K β c 1 = 1 + C ((1 - c⁻¹) / β) * X := by
  rw [meixnerPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, mul_one,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, div_one, one_comp, X_comp,
    map_one]
  have h1 : C ((-1 : K) * (1 - c⁻¹) / β) * (-X) = C ((1 - c⁻¹) / β) * X := by
    rw [mul_neg, ← neg_mul, ← C_neg]; congr 2; ring
  rw [h1]

/-- The degree-`2` Meixner polynomial in expanded form. -/
theorem meixnerPoly_two (β c : K) :
    meixnerPoly K β c 2 =
      1 + C (2 * (1 - c⁻¹) / β - (1 - c⁻¹) ^ 2 / (β * (β + 1))) * X +
        C ((1 - c⁻¹) ^ 2 / (β * (β + 1))) * X ^ 2 := by
  rw [meixnerPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
  have hcomp2 : (ascPochhammer K 2).comp (-X) = X ^ 2 - X := by
    rw [ascPochhammer_succ_right, ascPochhammer_one, mul_comp, add_comp, X_comp,
      Nat.cast_one, one_comp]; ring
  have hev2 : (ascPochhammer K 2).eval β = β * (β + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one]
  have hch : ((2 : ℕ).choose 1 : K) = 2 := by norm_num
  simp only [hcomp2, hev2, hch, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero,
    pow_one, mul_one, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, div_one,
    one_comp, X_comp, map_one]
  have hneg1 : (-1 : K) ^ 2 = 1 := by norm_num
  have h1 : C ((-1 : K) * 2 * (1 - c⁻¹) / β) * (-X) = C (2 * (1 - c⁻¹) / β) * X := by
    rw [mul_neg, ← neg_mul, ← C_neg]; congr 2; ring
  have hcollect : ∀ a b : K, C a * X + C b * (X ^ 2 - X) = C (a - b) * X + C b * X ^ 2 :=
    fun a b ↦ by rw [mul_sub, map_sub]; ring
  rw [hneg1, one_mul, h1, add_assoc, hcollect, ← add_assoc]

/-- Pointwise evaluation formula for `meixnerPoly K β c m`. -/
theorem eval_meixnerPoly (β c x : K) (m : ℕ) :
    (meixnerPoly K β c m).eval x =
      ∑ k ∈ range (m + 1),
        (-1 : K) ^ k * (m.choose k : K) * (1 - c⁻¹) ^ k / (ascPochhammer K k).eval β *
          (ascPochhammer K k).eval (-x) := by
  rw [meixnerPoly_def, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_neg, eval_X]

/-- Origin normalization: `(meixnerPoly K β c m).eval 0 = 1`. -/
@[simp]
theorem eval_zero_meixnerPoly (β c : K) (m : ℕ) : (meixnerPoly K β c m).eval 0 = 1 := by
  rw [eval_meixnerPoly, neg_zero, sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [ascPochhammer_ne_zero_eval_zero K hk, mul_zero]
  · simp

/-- Every Meixner polynomial is nonzero. -/
theorem meixnerPoly_ne_zero (β c : K) (m : ℕ) : meixnerPoly K β c m ≠ 0 := by
  intro h0
  have h := eval_zero_meixnerPoly K β c m
  rw [h0, eval_zero] at h
  exact zero_ne_one h

/-- Self-duality of Meixner polynomials at natural-number arguments:
`M_m(x; β, c) = M_x(m; β, c)` for all `m x : ℕ`. -/
theorem eval_natCast_meixnerPoly_symm (β c : K) (m x : ℕ) :
    (meixnerPoly K β c m).eval (x : K) = (meixnerPoly K β c x).eval (m : K) := by
  have htrunc : ∀ p q : ℕ, (meixnerPoly K β c p).eval (q : K) =
      ∑ k ∈ range (min p q + 1),
        (p.choose k : K) * (q.choose k : K) * (k ! : K) * (1 - c⁻¹) ^ k /
          (ascPochhammer K k).eval β := by
    intro p q; rw [eval_meixnerPoly]
    calc ∑ k ∈ range (p + 1),
            (-1 : K) ^ k * (p.choose k : K) * (1 - c⁻¹) ^ k / (ascPochhammer K k).eval β *
              (ascPochhammer K k).eval (-(q : K))
        = ∑ k ∈ range (min p q + 1),
            (-1 : K) ^ k * (p.choose k : K) * (1 - c⁻¹) ^ k / (ascPochhammer K k).eval β *
              (ascPochhammer K k).eval (-(q : K)) := by
          symm
          refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left p q))) fun k hk hnot ↦ ?_
          have hp := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hmin : ¬ k ≤ min p q := fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
          rw [ascPochhammer_eval_neg_natCast_of_lt (by omega : q < k), mul_zero]
      _ = ∑ k ∈ range (min p q + 1),
            (p.choose k : K) * (q.choose k : K) * (k ! : K) * (1 - c⁻¹) ^ k /
              (ascPochhammer K k).eval β := by
          refine sum_congr rfl fun k _ ↦ ?_
          have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by rw [← mul_pow]; norm_num
          rw [ascPochhammer_eval_neg_natCast_eq, div_mul_eq_mul_div,
            show (-1 : K) ^ k * (p.choose k : K) * (1 - c⁻¹) ^ k *
                ((-1 : K) ^ k * (k ! : K) * (q.choose k : K)) =
              ((-1 : K) ^ k * (-1 : K) ^ k) * ((p.choose k : K) * (q.choose k : K) * (k ! : K) *
                (1 - c⁻¹) ^ k) by ring, hsq, one_mul]
  rw [htrunc m x, htrunc x m, min_comm]
  exact sum_congr rfl fun k _ ↦ by ring

/-! ### Section 2: Degree Bounds and Leading Coefficient -/

/-- The degree of `meixnerPoly K β c m` is at most `m`. -/
theorem degree_meixnerPoly_le (β c : K) (m : ℕ) : (meixnerPoly K β c m).degree ≤ m := by
  rw [meixnerPoly_def]
  refine (degree_sum_le (range (m + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
  refine (degree_mul_le _ _).trans ?_
  rw [degree_ascPochhammer_comp_neg_X]
  exact (add_le_add degree_C_le le_rfl).trans
    (by simpa using WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk)))

/-- The `natDegree` of `meixnerPoly K β c m` is at most `m`. -/
theorem natDegree_meixnerPoly_le (β c : K) (m : ℕ) : (meixnerPoly K β c m).natDegree ≤ m :=
  natDegree_le_iff_degree_le.mpr (degree_meixnerPoly_le K β c m)

/-- The `X ^ m`-coefficient of `meixnerPoly K β c m` is
`(1 - c⁻¹) ^ m / (ascPochhammer K m).eval β`. -/
theorem coeff_meixnerPoly_self (β c : K) (m : ℕ) :
    (meixnerPoly K β c m).coeff m = (1 - c⁻¹) ^ m / (ascPochhammer K m).eval β := by
  rw [meixnerPoly_def, finsetSum_coeff, sum_eq_single m]
  · rw [coeff_C_mul, Nat.choose_self, Nat.cast_one, mul_one]
    have hcoeff : ((ascPochhammer K m).comp (-X)).coeff m = (-1 : K) ^ m := by
      have hlc := leadingCoeff_ascPochhammer_comp_neg_X (K := K) m
      rwa [leadingCoeff, natDegree_ascPochhammer_comp_neg_X] at hlc
    have hsq : (-1 : K) ^ m * (1 - c⁻¹) ^ m * (-1 : K) ^ m = (1 - c⁻¹) ^ m := by
      calc (-1 : K) ^ m * (1 - c⁻¹) ^ m * (-1 : K) ^ m
          = ((-1 : K) ^ m * (-1 : K) ^ m) * (1 - c⁻¹) ^ m := by ring
        _ = ((-1 : K) * (-1 : K)) ^ m * (1 - c⁻¹) ^ m := by rw [← mul_pow]
        _ = (1 - c⁻¹) ^ m := by norm_num
    rw [hcoeff, div_mul_eq_mul_div, hsq]
  · intro k hk hkm
    have hlt : k < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkm
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (by rwa [natDegree_ascPochhammer_comp_neg_X]), mul_zero]
  · simp

/-- When `∀ j < m, β + j ≠ 0` and `c ≠ 1`, `meixnerPoly K β c m` has exact degree `m`. -/
theorem degree_meixnerPoly {β c : K} {m : ℕ} (hβ : ∀ j < m, β + (j : K) ≠ 0) (hc1 : c ≠ 1) :
    (meixnerPoly K β c m).degree = m := by
  refine le_antisymm (degree_meixnerPoly_le K β c m) (le_degree_of_ne_zero ?_)
  rw [coeff_meixnerPoly_self]
  have h1c : 1 - c⁻¹ ≠ 0 := fun h0 ↦ hc1 <| by
    have hinv : c⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    calc c = (c⁻¹)⁻¹ := (inv_inv c).symm
      _ = 1 := by rw [hinv, inv_one]
  exact div_ne_zero (pow_ne_zero m h1c) (ascPochhammer_eval_ne_zero_of_forall hβ le_rfl)

/-- When `∀ j < m, β + j ≠ 0` and `c ≠ 1`, `meixnerPoly K β c m` has exact `natDegree` equal to
`m`. -/
theorem natDegree_meixnerPoly {β c : K} {m : ℕ} (hβ : ∀ j < m, β + (j : K) ≠ 0) (hc1 : c ≠ 1) :
    (meixnerPoly K β c m).natDegree = m :=
  natDegree_eq_of_degree_eq_some (degree_meixnerPoly K hβ hc1)

/-- When `∀ j < m, β + j ≠ 0` and `c ≠ 1`, the leading coefficient of `meixnerPoly K β c m` is
`(1 - c⁻¹) ^ m / (ascPochhammer K m).eval β`. -/
theorem leadingCoeff_meixnerPoly {β c : K} {m : ℕ} (hβ : ∀ j < m, β + (j : K) ≠ 0) (hc1 : c ≠ 1) :
    (meixnerPoly K β c m).leadingCoeff = (1 - c⁻¹) ^ m / (ascPochhammer K m).eval β := by
  rw [leadingCoeff, natDegree_meixnerPoly K hβ hc1, coeff_meixnerPoly_self]

end Field

/-- Functoriality of `meixnerPoly` under field homomorphisms. -/
@[simp]
theorem map_meixnerPoly {K L : Type*} [Field K] [Field L] (f : K →+* L) (β c : K) (m : ℕ) :
    (meixnerPoly K β c m).map f = meixnerPoly L (f β) (f c) m := by
  rw [meixnerPoly_def, meixnerPoly_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hev : f ((ascPochhammer K k).eval β) = (ascPochhammer L k).eval (f β) := by
    rw [← eval_map_apply, ascPochhammer_map]
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, ascPochhammer_map,
    Polynomial.map_neg, map_X, map_div₀, map_mul, map_mul, map_pow, map_neg, map_one,
    map_natCast, map_pow, map_sub, map_one, map_inv₀, hev]

/-! ### Section 3: Hypergeometric `₂F₁` Representations and Algebraic Difference Equation -/

section CharZero

variable (K : Type*) [Field K] [CharZero K]

/-- Koekoek–Lesky–Swarttouw terminating `${}_2F_1` representation of `meixnerPoly`:
`M_m(x; β, c) = ₂F₁(-m, -x; β; 1 - c⁻¹)` whenever `β + j ≠ 0` for all `j < m`. -/
theorem eval_meixnerPoly_eq_terminatingGeneralized {β : K} {m : ℕ}
    (hβ : ∀ j < m, β + (j : K) ≠ 0) (c x : K) :
    (meixnerPoly K β c m).eval x =
      Hypergeometric.terminatingGeneralized m ![-(m : K), -x] ![β] (1 - c⁻¹) := by
  rw [eval_meixnerPoly, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hβk : (ascPochhammer K k).eval β ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hβ hkm
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ascPochhammer_eval_neg_natCast_eq]
  field_simp [hkf, hβk]

/-- Full `Hypergeometric.generalized` `${}_2F_1` representation of `meixnerPoly` over any
topological characteristic-zero field `K`: `M_m(x; β, c) = ₂F₁(-m, -x; β; 1 - c⁻¹)`. -/
theorem eval_meixnerPoly_eq_generalized [TopologicalSpace K] {β : K} {m : ℕ}
    (hβ : ∀ j < m, β + (j : K) ≠ 0) (c x : K) :
    (meixnerPoly K β c m).eval x =
      Hypergeometric.generalized ![-(m : K), -x] ![β] (1 - c⁻¹) := by
  rw [eval_meixnerPoly_eq_terminatingGeneralized K hβ c x,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

/-- Direct `ordinaryHypergeometric` (`₂F₁`) representation of `meixnerPoly` over any topological
field `K` of characteristic zero (`[IsTopologicalRing K]`). -/
theorem eval_meixnerPoly_eq_ordinaryHypergeometric [TopologicalSpace K] [IsTopologicalRing K]
    {β : K} {m : ℕ} (hβ : ∀ j < m, β + (j : K) ≠ 0) (c x : K) :
    (meixnerPoly K β c m).eval x =
      ordinaryHypergeometric (-(m : K)) (-x) β (1 - c⁻¹) := by
  rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    eval_meixnerPoly_eq_generalized K hβ c x]

end CharZero

section AlgebraicDiffOp

variable {K : Type*} [Field K]

/-- Formal second-order Meixner difference operator on `K[X]`:
`(\widetilde{\mathcal{H}}_{\mathrm{1D}} P)(X) =`
`(β + X)(P(X) - P(X + 1)) + c⁻¹ X (P(X) - P(X - 1))`. -/
noncomputable def meixnerDiffOpPoly (β c : K) (P : K[X]) : K[X] :=
  (C β + X) * (P - P.comp (X + 1)) + C c⁻¹ * X * (P - P.comp (X - 1))

/-- Definitional unfolding of `Polynomial.meixnerDiffOpPoly`. -/
theorem meixnerDiffOpPoly_def (β c : K) (P : K[X]) :
    meixnerDiffOpPoly β c P =
      (C β + X) * (P - P.comp (X + 1)) + C c⁻¹ * X * (P - P.comp (X - 1)) :=
  rfl

/-- `Polynomial.meixnerDiffOpPoly` as a `K`-linear endomorphism of `K[X]`. -/
noncomputable def meixnerDiffOpPolyLM (β c : K) : K[X] →ₗ[K] K[X] where
  toFun := meixnerDiffOpPoly β c
  map_add' P Q := by
    simp only [meixnerDiffOpPoly_def, add_comp]
    ring
  map_smul' a P := by
    simp only [meixnerDiffOpPoly_def, smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply]
    ring

@[simp]
theorem meixnerDiffOpPolyLM_apply (β c : K) (P : K[X]) :
    meixnerDiffOpPolyLM β c P = meixnerDiffOpPoly β c P :=
  rfl

/-- Constant polynomials lie in the kernel of `meixnerDiffOpPoly`. -/
@[simp]
theorem meixnerDiffOpPoly_C (β c a : K) : meixnerDiffOpPoly β c (C a) = 0 := by
  simp [meixnerDiffOpPoly_def]

/-- For `m ≥ 1`, `meixnerDiffOpPoly β c (X ^ m) - C ((c⁻¹ - 1) * m) * X ^ m` has degree strictly
less than `m`. -/
theorem degree_meixnerDiffOpPoly_X_pow_sub_lt (β c : K) {m : ℕ} (hm : 1 ≤ m) :
    (meixnerDiffOpPoly β c (X ^ m) - C ((c⁻¹ - 1) * (m : K)) * X ^ m).degree <
      (m : WithBot ℕ) := by
  cases m with
  | zero => exact absurd hm (by omega)
  | succ n =>
    have hsum_pow : ∀ a : K, (X + C a) ^ (n + 1) =
        ∑ k ∈ range (n + 2), C (((n + 1).choose k : K) * a ^ (n + 1 - k)) * X ^ k := fun a ↦ by
      rw [add_pow]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← C_pow, ← C_eq_natCast, mul_assoc, ← map_mul, mul_comm (a ^ _), mul_comm (X ^ k)]
    let R₁ : K[X] := ∑ k ∈ range n, C (((n + 1).choose k : K)) * X ^ k
    let R₂ : K[X] := ∑ k ∈ range n, C ((-1 : K) ^ (n + 1 - k) * ((n + 1).choose k : K)) * X ^ k
    have hpow_add : (X ^ (n + 1) : K[X]).comp (X + 1) =
        X ^ (n + 1) + C ((n + 1 : ℕ) : K) * X ^ n + R₁ := by
      have hs := hsum_pow 1
      rw [map_one] at hs
      rw [pow_comp, X_comp, hs, sum_range_succ, sum_range_succ]
      simp only [Nat.choose_self, Nat.choose_succ_self_right, Nat.sub_self, pow_zero, pow_one,
        one_pow, mul_one, Nat.cast_one, Nat.add_sub_cancel_left, map_one, one_mul]
      dsimp only [R₁]; ring
    have hpow_sub : (X ^ (n + 1) : K[X]).comp (X - 1) =
        X ^ (n + 1) - C ((n + 1 : ℕ) : K) * X ^ n + R₂ := by
      have hs := hsum_pow (-1)
      rw [map_neg, map_one, ← sub_eq_add_neg] at hs
      rw [pow_comp, X_comp, hs, sum_range_succ, sum_range_succ]
      simp only [Nat.choose_self, Nat.choose_succ_self_right, Nat.sub_self, pow_zero, pow_one,
        mul_one, Nat.cast_one, Nat.add_sub_cancel_left, map_one]
      have hR : ∑ k ∈ range n, C (↑((n + 1).choose k) * (-1 : K) ^ (n + 1 - k)) * X ^ k = R₂ :=
        sum_congr rfl fun k _ ↦ by rw [mul_comm (↑((n + 1).choose k) : K)]
      rw [hR, show ((n + 1 : ℕ) : K) * (-1) = -((n + 1 : ℕ) : K) by ring, map_neg]; ring
    have hR_deg : ∀ f : ℕ → K, (∑ k ∈ range n, C (f k) * X ^ k).degree < (n : WithBot ℕ) :=
      fun f ↦ (degree_sum_le (range n) _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
        fun k hk ↦ (degree_C_mul_X_pow_le k (f k)).trans_lt
          (WithBot.coe_lt_coe.mpr (mem_range.mp hk)))
    have hmul_lt : ∀ A P : K[X], A.degree ≤ 1 → P.degree < (n : WithBot ℕ) →
        (A * P).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      intro A P hA hP
      by_cases hAP : A * P = 0
      · rw [hAP, degree_zero]; exact WithBot.bot_lt_coe (n + 1)
      · have hAn : A.natDegree ≤ 1 := natDegree_le_iff_degree_le.mpr hA
        have hPn : P.natDegree < n := by
          rw [degree_eq_natDegree (right_ne_zero_of_mul hAP)] at hP
          exact WithBot.coe_lt_coe.mp hP
        rw [degree_eq_natDegree hAP]
        exact_mod_cast (natDegree_mul_le).trans_lt (by omega : A.natDegree + P.natDegree < n + 1)
    have hsplit : meixnerDiffOpPoly β c (X ^ (n + 1)) -
        C ((c⁻¹ - 1) * ((n + 1 : ℕ) : K)) * X ^ (n + 1) =
        -(C (β * ((n + 1 : ℕ) : K)) * X ^ n) - (C β + X) * R₁ - C c⁻¹ * X * R₂ := by
      rw [meixnerDiffOpPoly_def, hpow_add, hpow_sub]; simp only [map_mul, map_sub, map_one]; ring
    rw [hsplit]
    refine (degree_sub_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · rw [degree_neg]
      exact (degree_C_mul_X_pow_le n _).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    · exact hmul_lt (C β + X) R₁ ((degree_add_le _ _).trans
        (max_le (degree_C_le.trans (by simp)) degree_X_le)) (hR_deg _)
    · exact hmul_lt (C c⁻¹ * X) R₂ ((degree_mul_le _ _).trans <| by
        calc (C c⁻¹).degree + X.degree ≤ (0 : WithBot ℕ) + 1 := add_le_add degree_C_le degree_X_le
          _ = 1 := zero_add 1) (hR_deg _)

/-- Action of `meixnerDiffOpPoly` on the falling-sign Pochhammer polynomial `(-X)_k`:
`\widetilde{\mathcal{H}}_{\mathrm{1D}} ((-X)_k) =`
`k(β + k - 1)(-X)_{k - 1} + k(c⁻¹ - 1)(-X)_k` for `k ≥ 1`. -/
theorem meixnerDiffOpPoly_ascPochhammer_comp_neg_X_succ (β c : K) (k : ℕ) :
    meixnerDiffOpPoly β c ((ascPochhammer K (k + 1)).comp (-X)) =
      C (((k + 1 : ℕ) : K) * (β + (k : K))) * (ascPochhammer K k).comp (-X) +
        C (((k + 1 : ℕ) : K) * (c⁻¹ - 1)) * (ascPochhammer K (k + 1)).comp (-X) := by
  have hc1 : (-(X + 1 : K[X])) = (-X).comp (X + 1) := by rw [neg_comp, X_comp]
  have hc2 : (-(X - 1 : K[X])) = (-X).comp (X - 1) := by rw [neg_comp, X_comp]
  rw [meixnerDiffOpPoly_def, comp_assoc, comp_assoc, ← hc1, ← hc2,
    ascPochhammer_comp_neg_X_sub_add_one,
    show C c⁻¹ * X * ((ascPochhammer K (k + 1)).comp (-X) -
        (ascPochhammer K (k + 1)).comp (-(X - 1))) =
      C c⁻¹ * (X * ((ascPochhammer K (k + 1)).comp (-X) -
        (ascPochhammer K (k + 1)).comp (-(X - 1)))) by ring,
    X_mul_ascPochhammer_comp_neg_X_sub_sub_one,
    show (C β + X) * (C ((k + 1 : ℕ) : K) * (ascPochhammer K k).comp (-X)) =
      C ((k + 1 : ℕ) : K) * ((C β + X) * (ascPochhammer K k).comp (-X)) by ring,
    C_add_X_mul_ascPochhammer_comp_neg_X]
  simp only [map_mul, map_sub, map_add, map_natCast, map_one]; ring

/-- **Eigenpolynomial identity in `K[X]`**: over any field `K` with `β + j ≠ 0` for `j < m`
(and any `c : K`, notably `c ≠ 0`),
`\widetilde{\mathcal{H}}_{\mathrm{1D}} M_m(X; β, c) = (c⁻¹ - 1) m M_m(X; β, c)`. -/
theorem meixnerDiffOpPoly_meixnerPoly {β : K} {m : ℕ} (hβ : ∀ j < m, β + (j : K) ≠ 0) (c : K) :
    meixnerDiffOpPoly β c (meixnerPoly K β c m) =
      C ((c⁻¹ - 1) * (m : K)) * meixnerPoly K β c m := by
  let a : ℕ → K := fun k ↦
    (-1 : K) ^ k * (m.choose k : K) * (1 - c⁻¹) ^ k / (ascPochhammer K k).eval β
  have hm_eq : meixnerPoly K β c m =
      ∑ k ∈ range (m + 1), a k • (ascPochhammer K k).comp (-X) := by
    rw [meixnerPoly_def]; exact sum_congr rfl fun k _ ↦ by rw [smul_eq_C_mul]
  rw [hm_eq, ← meixnerDiffOpPolyLM_apply, map_sum]
  simp_rw [map_smul, meixnerDiffOpPolyLM_apply, smul_eq_C_mul]
  have hzero : meixnerDiffOpPoly β c ((ascPochhammer K 0).comp (-X)) = 0 := by
    simp [meixnerDiffOpPoly_def]
  rw [sum_range_succ' (fun k ↦ C (a k) * meixnerDiffOpPoly β c ((ascPochhammer K k).comp (-X))),
    hzero, mul_zero, add_zero]
  simp_rw [meixnerDiffOpPoly_ascPochhammer_comp_neg_X_succ]
  simp_rw [mul_add (C (a _))]
  rw [sum_add_distrib]
  have hshift :
      ∑ k ∈ range m, C (a (k + 1)) * (C (((k + 1 : ℕ) : K) * (β + (k : K))) *
        (ascPochhammer K k).comp (-X)) =
      ∑ k ∈ range (m + 1), C (a k * ((m - k : ℕ) : K) * (c⁻¹ - 1)) *
        (ascPochhammer K k).comp (-X) := by
    rw [sum_range_succ (fun k ↦ C (a k * ((m - k : ℕ) : K) * (c⁻¹ - 1)) *
      (ascPochhammer K k).comp (-X)), Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul,
      map_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := mem_range.mp hk
    have hβk : (ascPochhammer K k).eval β ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hβ hkm.le
    have hβ_step : β + (k : K) ≠ 0 := hβ k hkm
    have hch : (k + 1 : K) * (m.choose (k + 1) : K) = (m.choose k : K) * ((m - k : ℕ) : K) := by
      simpa using congrArg (Nat.cast (R := K))
        ((mul_comm (k + 1) (m.choose (k + 1))).trans (Nat.choose_succ_right_eq m k))
    have hcoeff : a (k + 1) * (((k + 1 : ℕ) : K) * (β + (k : K))) =
        a k * ((m - k : ℕ) : K) * (c⁻¹ - 1) := by
      dsimp only [a]; rw [ascPochhammer_succ_eval, pow_succ, pow_succ (1 - c⁻¹),
        show ((k + 1 : ℕ) : K) = (k : K) + 1 by push_cast; ring]
      calc ((-1 : K) ^ k * (-1) * (m.choose (k + 1) : K) * ((1 - c⁻¹) ^ k * (1 - c⁻¹)) /
              ((ascPochhammer K k).eval β * (β + (k : K)))) * (((k : K) + 1) * (β + (k : K)))
          = ((-1 : K) ^ k * (1 - c⁻¹) ^ k * (-((k : K) + 1) * (m.choose (k + 1) : K)) *
              (1 - c⁻¹)) / (ascPochhammer K k).eval β := by field_simp [hβk, hβ_step]
        _ = ((-1 : K) ^ k * (1 - c⁻¹) ^ k * ((m.choose k : K) * ((m - k : ℕ) : K)) *
              (c⁻¹ - 1)) / (ascPochhammer K k).eval β := by
              rw [show -((k : K) + 1) * (m.choose (k + 1) : K) =
                  -((k + 1 : K) * (m.choose (k + 1) : K)) by ring, hch,
                show (1 - c⁻¹ : K) = -(c⁻¹ - 1) by ring]; ring
        _ = _ := by ring
    rw [← mul_assoc, ← C_mul, hcoeff]
  have hdiag :
      ∑ k ∈ range m, C (a (k + 1)) * (C (((k + 1 : ℕ) : K) * (c⁻¹ - 1)) *
        (ascPochhammer K (k + 1)).comp (-X)) =
      ∑ k ∈ range (m + 1), C (a k * (k : K) * (c⁻¹ - 1)) *
        (ascPochhammer K k).comp (-X) := by
    rw [sum_range_succ' (fun k ↦ C (a k * (k : K) * (c⁻¹ - 1)) * (ascPochhammer K k).comp (-X))]
    simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, add_zero]
    exact sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← C_mul]; congr 2; ring
  rw [hshift, hdiag, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hm_cast : (m : K) = (k : K) + ((m - k : ℕ) : K) := by
    simpa using congrArg (Nat.cast (R := K)) (Nat.add_sub_of_le hkm).symm
  rw [← add_mul, ← C_add, ← mul_assoc, ← C_mul]; congr 2; rw [hm_cast]; ring

end AlgebraicDiffOp

/-! ### Section 4: Weight, Generating Function, Orthogonality, and Analytic Difference Equation -/

section RealTheory

/-- Normalized univariate Meixner orthogonality weight
$W(\beta, c; x) = \frac{(\beta)_x c^x}{x!} (1 - c)^\beta$. -/
noncomputable def meixnerWeight (β c : ℝ) (x : ℕ) : ℝ :=
  ((ascPochhammer ℝ x).eval β * c ^ x / (x ! : ℝ)) * (1 - c) ^ β

/-- Definitional unfolding of `Polynomial.meixnerWeight`. -/
theorem meixnerWeight_def (β c : ℝ) (x : ℕ) :
    meixnerWeight β c x = ((ascPochhammer ℝ x).eval β * c ^ x / (x ! : ℝ)) * (1 - c) ^ β :=
  rfl

/-- For `0 < β` and `0 ≤ c ≤ 1`, `meixnerWeight β c x` is nonnegative. -/
theorem meixnerWeight_nonneg {β c : ℝ} (hβ : 0 < β) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℕ) :
    0 ≤ meixnerWeight β c x := by
  rw [meixnerWeight_def]
  have hpoch := (ascPochhammer_pos x β hβ).le
  have hpow := Real.rpow_nonneg (sub_nonneg.mpr hc1) β
  positivity

/-- For `0 < β` and `0 < c < 1`, `meixnerWeight β c x` is strictly positive for every `x : ℕ`. -/
theorem meixnerWeight_pos {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1) (x : ℕ) :
    0 < meixnerWeight β c x := by
  rw [meixnerWeight_def]
  have hpoch := ascPochhammer_pos x β hβ
  have hpow := Real.rpow_pos_of_pos (sub_pos.mpr hc1) β
  positivity

/-- Bridge identifying `meixnerWeight β c x` with `TauCeti.Probability.negativeBinomialWeightReal`
at shape `β` and success probability `1 - c`. -/
theorem meixnerWeight_eq_negativeBinomialWeightReal {β c : ℝ} (hβ : 0 < β) (x : ℕ) :
    meixnerWeight β c x = TauCeti.Probability.negativeBinomialWeightReal β (1 - c) x := by
  rw [meixnerWeight_def, TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hβ.ne',
    add_comm (x : ℝ) β, gamma_add_nat_eq_ascPochhammer_mul_gamma hβ x]
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hxf : (x ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
  rw [show 1 - (1 - c) = c by ring, show (1 - c).rpow β = (1 - c) ^ β from rfl]
  field_simp [hG, hxf]

/-- Normalization of the univariate Meixner weight: for `0 < β` and `|c| < 1`,
`∑_{x=0}^∞ W(β, c; x) = 1`. -/
theorem hasSum_meixnerWeight {β c : ℝ} (hβ : 0 < β) (hc : |c| < 1) :
    HasSum (meixnerWeight β c) 1 := by
  have h1c_pos : 0 < 1 - c := sub_pos.mpr (abs_lt.mp hc).2
  have hsum := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := β) hc).mul_right
    ((1 - c) ^ β)
  rw [one_div_mul_cancel (Real.rpow_pos_of_pos h1c_pos β).ne'] at hsum
  refine hsum.congr_fun fun x ↦ ?_
  rw [meixnerWeight_eq_negativeBinomialWeightReal hβ x,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hβ.le x]
  simp only [Real.rpow_eq_pow, sub_sub_cancel]; ring

/-- Dual normalization weight $(\beta)_m c^m / m!$ appearing in the squared $L^2(W)$ norm of
$M_m(\cdot; \beta, c)$. -/
noncomputable def meixnerDualNormWeight (β c : ℝ) (m : ℕ) : ℝ :=
  (ascPochhammer ℝ m).eval β * c ^ m / (m ! : ℝ)

/-- Definitional unfolding of `Polynomial.meixnerDualNormWeight`. -/
theorem meixnerDualNormWeight_def (β c : ℝ) (m : ℕ) :
    meixnerDualNormWeight β c m = (ascPochhammer ℝ m).eval β * c ^ m / (m ! : ℝ) :=
  rfl

/-- For `0 < β` and `0 < c`, `meixnerDualNormWeight β c m` is strictly positive. -/
theorem meixnerDualNormWeight_pos {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (m : ℕ) :
    0 < meixnerDualNormWeight β c m := by
  rw [meixnerDualNormWeight_def]
  have hpoch := ascPochhammer_pos m β hβ
  positivity

/-- Generating function of the univariate Meixner polynomials:
$G(\beta, c, x; t) = (1 - t/c)^x (1 - t)^{-\beta - x}$. -/
noncomputable def meixnerGenFun (β c : ℝ) (x : ℕ) (t : ℝ) : ℝ :=
  (1 - t / c) ^ x * (1 - t) ^ (-β - (x : ℝ))

/-- Definitional unfolding of `Polynomial.meixnerGenFun`. -/
theorem meixnerGenFun_def (β c : ℝ) (x : ℕ) (t : ℝ) :
    meixnerGenFun β c x t = (1 - t / c) ^ x * (1 - t) ^ (-β - (x : ℝ)) :=
  rfl

private lemma meixnerPoly_coeff_eq_sum {β c : ℝ} (hβ : 0 < β) (x m : ℕ) :
    (ascPochhammer ℝ m).eval β / (m ! : ℝ) * (meixnerPoly ℝ β c m).eval (x : ℝ) =
      ∑ k ∈ range (x + 1), if k ≤ m then
        (x.choose k : ℝ) * (1 - c⁻¹) ^ k * Ring.multichoose (β + k) (m - k) else 0 := by
  have hβ_pos : ∀ k, (ascPochhammer ℝ k).eval β ≠ 0 := fun k ↦ (ascPochhammer_pos k β hβ).ne'
  have hterm_eq : ∀ k, (if k ≤ m then
      (x.choose k : ℝ) * (1 - c⁻¹) ^ k * Ring.multichoose (β + k) (m - k) else 0) =
      (if k ≤ m then (ascPochhammer ℝ m).eval β / (m ! : ℝ) *
        ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (1 - c⁻¹) ^ k / (ascPochhammer ℝ k).eval β *
          (ascPochhammer ℝ k).eval (-(x : ℝ))) else 0) := by
    intro k
    split_ifs with hkm
    · have hmc : ((m - k)! : ℝ) * Ring.multichoose (β + k) (m - k) =
          (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) := by
        simpa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
          Ring.factorial_nsmul_multichoose_eq_ascPochhammer (β + (k : ℝ)) (m - k)
      have hsplit_poch : (ascPochhammer ℝ m).eval β =
          (ascPochhammer ℝ k).eval β * (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) := by
        conv_lhs => rw [← Nat.add_sub_of_le hkm, ascPochhammer_eval_add_nat]
      have hchoose_m : (m.choose k : ℝ) * (k ! : ℝ) * ((m - k)! : ℝ) = (m ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
      have hmkf : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hneg_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hmc' : Ring.multichoose (β + (k : ℝ)) (m - k) =
          (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) / ((m - k)! : ℝ) :=
        eq_div_of_mul_eq hmkf (by rw [mul_comm, hmc])
      rw [ascPochhammer_eval_neg_natCast_eq, hmc', hsplit_poch]
      field_simp [hmkf, hmf, hβ_pos k]
      rw [← hchoose_m]
      calc (x.choose k : ℝ) * (1 - 1 / c) ^ k * (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) *
              ((m.choose k : ℝ) * (k ! : ℝ) * ((m - k)! : ℝ))
          = ((m - k)! : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) *
              (m.choose k : ℝ) * (1 - 1 / c) ^ k * (k ! : ℝ) * (x.choose k : ℝ) *
              ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [hneg_sq]; ring
        _ = _ := by ring
    · rfl
  simp_rw [hterm_eq, ← sum_filter]
  rw [eval_meixnerPoly, mul_sum, show (range (x + 1)).filter (· ≤ m) = range (min x m + 1) by
    ext k; simp only [mem_filter, mem_range]; omega]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ (min_le_right x m))) fun k hk hnot ↦ ?_
  have hlt : x < k := by
    have := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : ¬ k ≤ min x m := fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
    omega
  rw [ascPochhammer_eval_neg_natCast_of_lt hlt, mul_zero, mul_zero]

private lemma hasSum_meixnerGenFun_aux (β u t : ℝ) (ht : |t| < 1) (x : ℕ) :
    HasSum (fun m : ℕ ↦ ∑ k ∈ range (x + 1), if k ≤ m then
        (x.choose k : ℝ) * u ^ k * Ring.multichoose (β + k) (m - k) * t ^ m else 0)
      (((1 - t) + u * t) ^ x * (1 - t) ^ (-β - (x : ℝ))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr (abs_lt.mp ht).2
  have hsplit : ((1 - t) + u * t) ^ x * (1 - t) ^ (-β - (x : ℝ)) =
      ∑ k ∈ range (x + 1), (x.choose k : ℝ) * u ^ k * t ^ k * (1 - t) ^ (-(β + k)) := by
    rw [add_comm (1 - t), add_pow, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkx : k ≤ x := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_pow, ← Real.rpow_natCast (1 - t) (x - k)]
    have hpow : (1 - t) ^ ((x - k : ℕ) : ℝ) * (1 - t) ^ (-β - (x : ℝ)) =
        (1 - t) ^ (-(β + k)) := by
      rw [← Real.rpow_add h1t, Nat.cast_sub hkx]; congr 1; ring
    rw [← hpow]; ring
  rw [hsplit]
  refine hasSum_sum fun k _ ↦ ?_
  rw [← hasSum_nat_add_iff' k]
  have hhead : ∑ i ∈ range k, (if k ≤ i then
      (x.choose k : ℝ) * u ^ k * Ring.multichoose (β + k) (i - k) * t ^ i else 0) = 0 :=
    sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hki ↦
      absurd hki (not_le_of_gt (mem_range.mp hi))
  rw [hhead, sub_zero]
  have hbin := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := β + k) ht).mul_left
    ((x.choose k : ℝ) * u ^ k * t ^ k)
  rw [one_div, ← Real.rpow_neg h1t.le] at hbin
  exact hbin.congr_fun fun s ↦ by
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring

/-- Power-series expansion of the univariate Meixner generating function: for `0 < β`, `c ≠ 0`,
and `|t| < 1`, `G(β, c, x; t) = ∑_{m=0}^∞ ((β)_m / m!) M_m(x; β, c) t^m`. -/
theorem hasSum_meixnerGenFun {β c t : ℝ} (hβ : 0 < β) (hc : c ≠ 0) (ht : |t| < 1) (x : ℕ) :
    HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval β / (m ! : ℝ) *
        (meixnerPoly ℝ β c m).eval (x : ℝ) * t ^ m)
      (meixnerGenFun β c x t) := by
  have hbase : (1 - t) + (1 - c⁻¹) * t = 1 - t / c := by field_simp [hc]; ring
  have hsum := hasSum_meixnerGenFun_aux β (1 - c⁻¹) t ht x
  rw [hbase, ← meixnerGenFun_def] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [meixnerPoly_coeff_eq_sum hβ x m, sum_mul]
  refine sum_congr rfl fun k _ ↦ by split_ifs <;> ring

private lemma exists_poly_bound_natCast (P : ℝ[X]) :
    ∃ C > 0, ∀ x : ℕ, |P.eval (x : ℝ)| ≤ C * ((x : ℝ) + 1) ^ P.natDegree := by
  refine ⟨∑ k ∈ range (P.natDegree + 1), |P.coeff k| + 1, by positivity, fun x ↦ ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range (P.natDegree + 1), |P.coeff k * (x : ℝ) ^ k|
      ≤ ∑ k ∈ range (P.natDegree + 1), |P.coeff k| * ((x : ℝ) + 1) ^ P.natDegree := by
        refine sum_le_sum fun k hk ↦ ?_
        rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
        gcongr
        calc (x : ℝ) ^ k ≤ ((x : ℝ) + 1) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg x) (by linarith) k
          _ ≤ ((x : ℝ) + 1) ^ P.natDegree := pow_le_pow_right₀
              (by linarith [Nat.cast_nonneg (α := ℝ) x]) (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = (∑ k ∈ range (P.natDegree + 1), |P.coeff k|) *
          ((x : ℝ) + 1) ^ P.natDegree := (sum_mul ..).symm
    _ ≤ (∑ k ∈ range (P.natDegree + 1), |P.coeff k| + 1) * ((x : ℝ) + 1) ^ P.natDegree := by
        gcongr; linarith

private lemma summable_norm_meixnerWeight_mul_eval {β c : ℝ} (hβ : 0 < β) (hc : |c| < 1)
    (P Q : ℝ[X]) :
    Summable (fun x : ℕ ↦ ‖meixnerWeight β c x * P.eval (x : ℝ) * Q.eval (x : ℝ)‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_poly_bound_natCast (P * Q)
  let r : ℝ := (|c| + 1) / 2
  have hcr : |c| < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg c) hcr
  have h1c_pos : 0 < 1 - c := sub_pos.mpr (abs_lt.mp hc).2
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hratio_norm : ‖|c| / r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg c) hr_pos.le)]
    exact (div_lt_one hr_pos).mpr hcr
  have htend : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (P * Q).natDegree * (|c| / r) ^ x) atTop (𝓝 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one (P * Q).natDegree hratio_norm).tendsto_atTop_zero
  obtain ⟨B, hB⟩ := htend.bddAbove_range
  let M : ℝ := max 1 ((2 : ℝ) ^ (P * Q).natDegree * max B 1)
  have hM_bound : ∀ x : ℕ, ((x : ℝ) + 1) ^ (P * Q).natDegree * |c| ^ x ≤ M * r ^ x := by
    intro x
    have hdiv : ((x : ℝ) + 1) ^ (P * Q).natDegree * (|c| / r) ^ x ≤ M := by
      cases x with
      | zero =>
        simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]; exact le_max_left _ _
      | succ k =>
        calc (((k + 1 : ℕ) : ℝ) + 1) ^ (P * Q).natDegree * (|c| / r) ^ (k + 1)
            ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ (P * Q).natDegree * (|c| / r) ^ (k + 1) := by
              gcongr; push_cast; linarith
          _ = (2 : ℝ) ^ (P * Q).natDegree * (((k + 1 : ℕ) : ℝ) ^ (P * Q).natDegree *
                (|c| / r) ^ (k + 1)) := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ (P * Q).natDegree * max B 1 := by
              gcongr; exact le_trans (hB ⟨k + 1, rfl⟩) (le_max_left _ _)
          _ ≤ M := le_max_right _ _
    have hrpow : 0 < r ^ x := pow_pos hr_pos x
    calc ((x : ℝ) + 1) ^ (P * Q).natDegree * |c| ^ x
        = (((x : ℝ) + 1) ^ (P * Q).natDegree * (|c| / r) ^ x) * r ^ x := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ hrpow.ne']
      _ ≤ M * r ^ x := mul_le_mul_of_nonneg_right hdiv hrpow.le
  let K : ℝ := C * M * ((1 - c) ^ β / (1 - r) ^ β)
  have hsum_r : Summable (fun x : ℕ ↦ K * meixnerWeight β r x) :=
    (hasSum_meixnerWeight hβ (by rw [abs_of_pos hr_pos]; exact hr1)).summable.mul_left K
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hsum_r
  have hpoch : 0 < (ascPochhammer ℝ x).eval β := ascPochhammer_pos x β hβ
  have h1c_pow : 0 < (1 - c) ^ β := Real.rpow_pos_of_pos h1c_pos β
  have h1r_pow : 0 < (1 - r) ^ β := Real.rpow_pos_of_pos h1r_pos β
  calc ‖meixnerWeight β c x * P.eval (x : ℝ) * Q.eval (x : ℝ)‖
      = |meixnerWeight β c x| * |(P * Q).eval (x : ℝ)| := by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, eval_mul]
    _ = ((ascPochhammer ℝ x).eval β * |c| ^ x / (x ! : ℝ)) * (1 - c) ^ β *
          |(P * Q).eval (x : ℝ)| := by
        rw [meixnerWeight_def, abs_mul, abs_div, abs_mul, abs_pow,
          abs_of_pos hpoch, abs_of_pos (by positivity : (0 : ℝ) < (x ! : ℝ)), abs_of_pos h1c_pow]
    _ ≤ ((ascPochhammer ℝ x).eval β * |c| ^ x / (x ! : ℝ)) * (1 - c) ^ β *
          (C * ((x : ℝ) + 1) ^ (P * Q).natDegree) := by gcongr; exact hC x
    _ = ((ascPochhammer ℝ x).eval β / (x ! : ℝ)) * (1 - c) ^ β * C *
          (((x : ℝ) + 1) ^ (P * Q).natDegree * |c| ^ x) := by ring
    _ ≤ ((ascPochhammer ℝ x).eval β / (x ! : ℝ)) * (1 - c) ^ β * C * (M * r ^ x) :=
        mul_le_mul_of_nonneg_left (hM_bound x) (by positivity)
    _ = K * meixnerWeight β r x := by
        dsimp only [K]; rw [meixnerWeight_def]; field_simp [h1r_pow.ne']

/-- Summability of `meixnerWeight β c x * P.eval x * Q.eval x` over `x : ℕ` for `0 < β` and
`|c| < 1`. -/
theorem summable_meixnerWeight_mul_eval {β c : ℝ} (hβ : 0 < β) (hc : |c| < 1) (P Q : ℝ[X]) :
    Summable (fun x : ℕ ↦ meixnerWeight β c x * P.eval (x : ℝ) * Q.eval (x : ℝ)) :=
  (summable_norm_meixnerWeight_mul_eval hβ hc P Q).of_norm

private lemma hasSum_meixnerGenFun_abs_bound {β c t : ℝ} (hβ : 0 < β) (ht : |t| < 1) (x : ℕ) :
    (∀ m' : ℕ, ‖(ascPochhammer ℝ m').eval β / (m' ! : ℝ) *
        (meixnerPoly ℝ β c m').eval (x : ℝ) * t ^ m'‖ ≤
      ∑ k ∈ range (x + 1), if k ≤ m' then
        (x.choose k : ℝ) * |1 - c⁻¹| ^ k * Ring.multichoose (β + k) (m' - k) * |t| ^ m'
      else 0) ∧
    HasSum (fun m' : ℕ ↦ ∑ k ∈ range (x + 1), if k ≤ m' then
        (x.choose k : ℝ) * |1 - c⁻¹| ^ k * Ring.multichoose (β + k) (m' - k) * |t| ^ m'
      else 0)
      ((1 + |1 - c⁻¹| * |t| / (1 - |t|)) ^ x * (1 - |t|) ^ (-β)) := by
  have h1t : 0 < 1 - |t| := sub_pos.mpr ht
  constructor
  · intro m'
    rw [Real.norm_eq_abs, abs_mul, meixnerPoly_coeff_eq_sum hβ x m', abs_pow]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
      (pow_nonneg (abs_nonneg t) _)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun k _ ↦ ?_
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
        abs_of_nonneg (multichoose_nonneg_of_pos (by positivity) _)]
    · simp
  · have hsum := hasSum_meixnerGenFun_aux β |1 - c⁻¹| |t| (by simpa [abs_abs] using ht) x
    have hval : ((1 - |t|) + |1 - c⁻¹| * |t|) ^ x * (1 - |t|) ^ (-β - (x : ℝ)) =
        (1 + |1 - c⁻¹| * |t| / (1 - |t|)) ^ x * (1 - |t|) ^ (-β) := by
      have hbase : 1 + |1 - c⁻¹| * |t| / (1 - |t|) =
          ((1 - |t|) + |1 - c⁻¹| * |t|) / (1 - |t|) := by field_simp [h1t.ne']
      rw [hbase, div_pow, ← Real.rpow_natCast (1 - |t|) x, div_eq_mul_inv, mul_assoc,
        ← Real.rpow_neg h1t.le, show -β - (x : ℝ) = -(x : ℝ) + -β by ring, Real.rpow_add h1t,
        mul_left_comm]
    rwa [hval] at hsum

private lemma hasSum_meixnerWeight_mul_poch_mul_genFun {β c t : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (ht : |t| < (1 - c) / 3) (k : ℕ) :
    HasSum (fun x : ℕ ↦
        meixnerWeight β c x * (ascPochhammer ℝ k).eval (-(x : ℝ)) * meixnerGenFun β c x t)
      ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval β * c ^ k * (1 - t / c) ^ k / (1 - c) ^ k) := by
  have ht1 : |t| < 1 := lt_trans ht (by linarith)
  have h1t : 0 < 1 - t := sub_pos.mpr (abs_lt.mp ht1).2
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  let q : ℝ := c * (1 - t / c) / (1 - t)
  have hq_eq : q = (c - t) / (1 - t) := by dsimp only [q]; field_simp [hc0.ne', h1t.ne']
  have hq_abs : |q| < 1 := by
    rw [hq_eq, abs_div, abs_of_pos h1t, div_lt_one h1t]
    have h1 : |c - t| ≤ c + |t| := by simpa [abs_of_pos hc0] using abs_sub c t
    linarith [neg_le_abs t, le_abs_self t]
  have h1q : 0 < 1 - q := sub_pos.mpr (abs_lt.mp hq_abs).2
  let A : ℝ := (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval β * c ^ k * (1 - c) ^ β *
    (1 - t / c) ^ k * (1 - t) ^ (-(β + (k : ℝ)))
  have hsum_y :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := β + k) hq_abs).mul_left A
  have htarget : A * (1 / (1 - q) ^ (β + (k : ℝ))) =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval β * c ^ k * (1 - t / c) ^ k / (1 - c) ^ k := by
    have hprod : (1 - t) ^ (-(β + (k : ℝ))) * (1 / (1 - q) ^ (β + (k : ℝ))) =
        (1 - c) ^ (-(β + (k : ℝ))) := by
      rw [one_div, ← Real.rpow_neg h1q.le, ← Real.mul_rpow h1t.le h1q.le,
        show (1 - t) * (1 - q) = 1 - c by rw [hq_eq]; field_simp [h1t.ne']; ring]
    have h1c_prod : (1 - c) ^ β * (1 - c) ^ (-(β + (k : ℝ))) = ((1 - c) ^ k)⁻¹ := by
      rw [← Real.rpow_add h1c, show β + -(β + (k : ℝ)) = -((k : ℕ) : ℝ) by ring,
        Real.rpow_neg h1c.le, Real.rpow_natCast]
    calc A * (1 / (1 - q) ^ (β + (k : ℝ)))
        = (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval β * c ^ k * (1 - t / c) ^ k *
            ((1 - c) ^ β * ((1 - t) ^ (-(β + (k : ℝ))) * (1 / (1 - q) ^ (β + (k : ℝ))))) := by
            dsimp only [A]; ring
      _ = _ := by rw [hprod, h1c_prod, ← div_eq_mul_inv]
  rw [htarget] at hsum_y
  rw [← hasSum_nat_add_iff' k]
  have hhead : ∑ i ∈ range k,
      meixnerWeight β c i * (ascPochhammer ℝ k).eval (-(i : ℝ)) * meixnerGenFun β c i t = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [ascPochhammer_eval_neg_natCast_of_lt (mem_range.mp hi), mul_zero, zero_mul]
  rw [hhead, sub_zero]
  refine hsum_y.congr_fun fun y ↦ ?_
  have hmc : (y ! : ℝ) * Ring.multichoose (β + k) y = (ascPochhammer ℝ y).eval (β + (k : ℝ)) := by
    simpa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer (β + (k : ℝ)) y
  have hpoch_yk : (ascPochhammer ℝ (y + k)).eval β =
      (ascPochhammer ℝ k).eval β * (ascPochhammer ℝ y).eval (β + (k : ℝ)) := by
    rw [add_comm y k, ascPochhammer_eval_add_nat]
  have hchoose : ((y + k).choose k : ℝ) * (y ! : ℝ) * (k ! : ℝ) = ((y + k)! : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial y k
  have hrpow_t : (1 - t) ^ (-β - ((y + k : ℕ) : ℝ)) =
      (1 - t) ^ (-(β + (k : ℝ))) * ((1 - t)⁻¹) ^ y := by
    rw [inv_pow, ← Real.rpow_natCast (1 - t) y, ← Real.rpow_neg h1t.le, ← Real.rpow_add h1t]
    congr 1; push_cast; ring
  have hyf : (y ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.factorial_ne_zero
  have hykf : ((y + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (y + k).factorial_ne_zero
  have hmc' : Ring.multichoose (β + k) y = (ascPochhammer ℝ y).eval (β + (k : ℝ)) / (y ! : ℝ) :=
    eq_div_of_mul_eq hyf (by rw [mul_comm, hmc])
  rw [meixnerWeight_def, meixnerGenFun_def, hpoch_yk, ascPochhammer_eval_neg_natCast_eq,
    hrpow_t, hmc']
  dsimp only [A, q]
  rw [pow_add c y k, pow_add (1 - t / c) y k, div_pow, mul_pow, div_eq_mul_inv _ ((1 - t) ^ y),
    ← inv_pow]
  clear hc0 hc1 ht
  field_simp [hyf, hykf]; rw [← hchoose]; ring

private lemma hasSum_meixnerWeight_mul_meixnerPoly_mul_genFun {β c t : ℝ} (hβ : 0 < β)
    (hc0 : 0 < c) (hc1 : c < 1) (ht : |t| < (1 - c) / 3) (m : ℕ) :
    HasSum (fun x : ℕ ↦
        meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) * meixnerGenFun β c x t)
      ((c⁻¹) ^ m * t ^ m) := by
  have h1c : 1 - c ≠ 0 := (sub_pos.mpr hc1).ne'
  have hterm : ∀ k ∈ range (m + 1),
      HasSum (fun x : ℕ ↦ meixnerWeight β c x *
          ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (1 - c⁻¹) ^ k / (ascPochhammer ℝ k).eval β *
            (ascPochhammer ℝ k).eval (-(x : ℝ))) * meixnerGenFun β c x t)
        ((m.choose k : ℝ) * (t / c - 1) ^ k * 1 ^ (m - k)) := by
    intro k _
    let coeff : ℝ := (-1 : ℝ) ^ k * (m.choose k : ℝ) * (1 - c⁻¹) ^ k / (ascPochhammer ℝ k).eval β
    have hscaled := (hasSum_meixnerWeight_mul_poch_mul_genFun (β := β) hc0 hc1 ht k).mul_left coeff
    have hpoch : (ascPochhammer ℝ k).eval β ≠ 0 := (ascPochhammer_pos k β hβ).ne'
    have hneg_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hratio : c * (1 - c⁻¹) * (1 - t / c) / (1 - c) = -(1 - t / c) := by
      field_simp [hc0.ne', h1c]; ring
    have htarget : coeff *
        ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval β * c ^ k * (1 - t / c) ^ k / (1 - c) ^ k) =
        (m.choose k : ℝ) * (t / c - 1) ^ k * 1 ^ (m - k) := by
      dsimp only [coeff]
      calc ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (1 - c⁻¹) ^ k / (ascPochhammer ℝ k).eval β) *
              ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval β * c ^ k * (1 - t / c) ^ k / (1 - c) ^ k)
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((ascPochhammer ℝ k).eval β /
              (ascPochhammer ℝ k).eval β) * (m.choose k : ℝ) *
              (c * (1 - c⁻¹) * (1 - t / c) / (1 - c)) ^ k := by
              rw [div_pow, mul_pow, mul_pow]; ring
        _ = (m.choose k : ℝ) * (t / c - 1) ^ k * 1 ^ (m - k) := by
              rw [hneg_sq, div_self hpoch, hratio, one_mul, one_mul, one_pow, mul_one,
                show -(1 - t / c) = t / c - 1 by ring]
    rw [htarget] at hscaled
    exact hscaled.congr_fun fun x ↦ by dsimp only [coeff]; ring
  have hsum := hasSum_sum hterm
  have hbinom : ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (t / c - 1) ^ k * 1 ^ (m - k) =
      (c⁻¹) ^ m * t ^ m := by
    have hb := add_pow (t / c - 1) (1 : ℝ) m
    rw [show (t / c - 1) + 1 = c⁻¹ * t by rw [div_eq_mul_inv]; ring, mul_pow] at hb
    rw [hb]; exact sum_congr rfl fun k _ ↦ by ring
  rw [hbinom] at hsum
  refine hsum.congr_fun fun x ↦ ?_
  rw [eval_meixnerPoly, mul_sum, sum_mul]

private lemma summable_meixner_genFun_prod {β c t : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1)
    (ht : |t| < (1 - c) / 3) (m : ℕ) :
    Summable (Function.uncurry fun x k : ℕ ↦
      meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
        ((ascPochhammer ℝ k).eval β / (k ! : ℝ) * (meixnerPoly ℝ β c k).eval (x : ℝ) * t ^ k)) := by
  have ht1 : |t| < 1 := lt_trans ht (by linarith)
  have h1t : 0 < 1 - |t| := sub_pos.mpr ht1
  let r₁ : ℝ := c * (1 + |1 - c⁻¹| * |t| / (1 - |t|))
  have hinv_abs : |1 - c⁻¹| = c⁻¹ - 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hc0).mpr hc1.le))]; ring
  have hratio_half : |t| / (1 - |t|) < 1 / 2 := by
    have ht3 : |t| < 1 / 3 := lt_trans ht (by linarith)
    rw [div_lt_div_iff₀ h1t (by norm_num)]; linarith
  have hr1_lt : r₁ < (c + 1) / 2 := by
    have hc_id : r₁ = c + (1 - c) * (|t| / (1 - |t|)) := by
      dsimp only [r₁]; rw [hinv_abs]; field_simp [hc0.ne']
    rw [hc_id]; have h1c : 0 < 1 - c := sub_pos.mpr hc1; nlinarith
  have hr1_nonneg : 0 ≤ r₁ := by dsimp only [r₁]; positivity
  have hr1_lt1 : r₁ < 1 := lt_trans hr1_lt (by linarith)
  rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨hB_le, hB_sum⟩ := hasSum_meixnerGenFun_abs_bound hβ ht1 x
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hB_sum.summable.mul_left |meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ)|)
    dsimp only [Function.uncurry]; rw [norm_mul, Real.norm_eq_abs (meixnerWeight β c x * _)]
    exact mul_le_mul_of_nonneg_left (hB_le k) (abs_nonneg _)
  · have h1r1_pow : 0 < (1 - r₁) ^ β := Real.rpow_pos_of_pos (sub_pos.mpr hr1_lt1) β
    have h1t_pow : 0 < (1 - |t|) ^ β := Real.rpow_pos_of_pos h1t β
    let K : ℝ := (1 - c) ^ β / ((1 - r₁) ^ β * (1 - |t|) ^ β)
    have houter : ∀ x : ℕ, (∑' k : ℕ, ‖meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
        ((ascPochhammer ℝ k).eval β / (k ! : ℝ) * (meixnerPoly ℝ β c k).eval (x : ℝ) * t ^ k)‖) ≤
        K * (meixnerWeight β r₁ x * (1 + (meixnerPoly ℝ β c m).eval (x : ℝ) ^ 2)) := by
      intro x
      obtain ⟨hB_le, hB_sum⟩ := hasSum_meixnerGenFun_abs_bound hβ ht1 x
      have hB_le' : ∀ k : ℕ, ‖meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
          ((ascPochhammer ℝ k).eval β / (k ! : ℝ) * (meixnerPoly ℝ β c k).eval (x : ℝ) * t ^ k)‖ ≤
          |meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ)| *
            (∑ j ∈ range (x + 1), if j ≤ k then
              (x.choose j : ℝ) * |1 - c⁻¹| ^ j * Ring.multichoose (β + j) (k - j) * |t| ^ k
            else 0) := fun k ↦ by
        rw [norm_mul, Real.norm_eq_abs (meixnerWeight β c x * _)]
        exact mul_le_mul_of_nonneg_left (hB_le k) (abs_nonneg _)
      have htsum_le : (∑' k : ℕ, ‖meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
          ((ascPochhammer ℝ k).eval β / (k ! : ℝ) * (meixnerPoly ℝ β c k).eval (x : ℝ) * t ^ k)‖) ≤
          |meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ)| *
            ((1 + |1 - c⁻¹| * |t| / (1 - |t|)) ^ x * (1 - |t|) ^ (-β)) := by
        have hi := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hB_le'
          (hB_sum.summable.mul_left _)
        simpa [hB_sum.tsum_eq, tsum_mul_left] using
          hi.tsum_le_tsum hB_le' (hB_sum.summable.mul_left _)
      refine htsum_le.trans ?_
      have habs_le_sq : |(meixnerPoly ℝ β c m).eval (x : ℝ)| ≤
          1 + (meixnerPoly ℝ β c m).eval (x : ℝ) ^ 2 := by
        rcases le_or_gt |(meixnerPoly ℝ β c m).eval (x : ℝ)| 1 with hle | hgt
        · linarith [sq_nonneg ((meixnerPoly ℝ β c m).eval (x : ℝ))]
        · have := le_self_pow₀ hgt.le (by norm_num : 2 ≠ 0); rw [sq_abs] at this; linarith
      rw [abs_mul, abs_of_nonneg (meixnerWeight_nonneg hβ hc0.le hc1.le x), meixnerWeight_def,
        Real.rpow_neg h1t.le]
      calc ((ascPochhammer ℝ x).eval β * c ^ x / (x ! : ℝ)) * (1 - c) ^ β *
              |(meixnerPoly ℝ β c m).eval (x : ℝ)| *
              ((1 + |1 - c⁻¹| * |t| / (1 - |t|)) ^ x * ((1 - |t|) ^ β)⁻¹)
          = ((ascPochhammer ℝ x).eval β * r₁ ^ x / (x ! : ℝ)) * (1 - c) ^ β *
              ((1 - |t|) ^ β)⁻¹ * |(meixnerPoly ℝ β c m).eval (x : ℝ)| := by
              dsimp only [r₁]; rw [mul_pow]; ring
        _ ≤ ((ascPochhammer ℝ x).eval β * r₁ ^ x / (x ! : ℝ)) * (1 - c) ^ β *
              ((1 - |t|) ^ β)⁻¹ * (1 + (meixnerPoly ℝ β c m).eval (x : ℝ) ^ 2) := by
              have hpoch := (ascPochhammer_pos x β hβ).le
              have h1c_pow := (Real.rpow_pos_of_pos (sub_pos.mpr hc1) β).le
              gcongr
        _ = K * (meixnerWeight β r₁ x * (1 + (meixnerPoly ℝ β c m).eval (x : ℝ) ^ 2)) := by
              dsimp only [K]; rw [meixnerWeight_def]; field_simp [h1r1_pow.ne', h1t_pow.ne']
    have hpoly_sum : Summable (fun x : ℕ ↦
        K * (meixnerWeight β r₁ x * (1 + (meixnerPoly ℝ β c m).eval (x : ℝ) ^ 2))) :=
      ((summable_meixnerWeight_mul_eval hβ (by rw [abs_of_nonneg hr1_nonneg]; exact hr1_lt1)
        (1 : ℝ[X]) (1 + meixnerPoly ℝ β c m ^ 2)).mul_left K).congr fun x ↦ by
        simp only [eval_one, mul_one, eval_add, eval_pow]
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) houter hpoly_sum

/-- **Discrete orthogonality and exact $L^2(W)$ norm of Meixner polynomials**: for `0 < β` and
`0 < c < 1`,
`∑_{x=0}^∞ W(β, c; x) M_m(x; β, c) M_{m'}(x; β, c) = δ_{m, m'} / ((β)_m c^m / m!)`. -/
theorem tsum_meixnerWeight_mul_meixnerPoly {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1)
    (m m' : ℕ) :
    (∑' x : ℕ, meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
      (meixnerPoly ℝ β c m').eval (x : ℝ)) =
      if m = m' then (meixnerDualNormWeight β c m)⁻¹ else 0 := by
  let δ : ℝ := (1 - c) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let b : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval β / (k ! : ℝ) *
      ∑' x : ℕ, meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
        (meixnerPoly ℝ β c k).eval (x : ℝ)
  have hps : ∀ t : ℝ, |t| < δ →
      HasSum (fun k : ℕ ↦ (b k - if k = m then (c⁻¹) ^ m else 0) * t ^ k) 0 := by
    intro t ht
    have ht1 : |t| < 1 := lt_trans ht (by dsimp only [δ]; linarith)
    let F : ℕ → ℕ → ℝ := fun x k ↦
      meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
        ((ascPochhammer ℝ k).eval β / (k ! : ℝ) * (meixnerPoly ℝ β c k).eval (x : ℝ) * t ^ k)
    have hF_summable : Summable (Function.uncurry F) :=
      summable_meixner_genFun_prod hβ hc0 hc1 ht m
    have hrow : ∀ x : ℕ, ∑' k : ℕ, F x k =
        meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) * meixnerGenFun β c x t :=
      fun x ↦ by dsimp only [F]; rw [tsum_mul_left, (hasSum_meixnerGenFun hβ hc0.ne' ht1 x).tsum_eq]
    have hcol : ∀ k : ℕ, ∑' x : ℕ, F x k = b k * t ^ k := fun k ↦ by
      dsimp only [F, b]
      have h1 : (fun x : ℕ ↦ meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
          ((ascPochhammer ℝ k).eval β / (k ! : ℝ) * (meixnerPoly ℝ β c k).eval (x : ℝ) * t ^ k)) =
          fun x ↦ ((ascPochhammer ℝ k).eval β / (k ! : ℝ) * t ^ k) *
            (meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
              (meixnerPoly ℝ β c k).eval (x : ℝ)) := by ext x; ring
      rw [h1, tsum_mul_left]; ring
    have hsum_col : HasSum (fun k : ℕ ↦ b k * t ^ k) ((c⁻¹) ^ m * t ^ m) := by
      have hcomm := hF_summable.tsum_comm
      simp_rw [hcol, hrow] at hcomm
      have houter : Summable (fun k : ℕ ↦ b k * t ^ k) := by
        simpa [hcol] using hF_summable.prod_symm.prod
      have hRHS := (hasSum_meixnerWeight_mul_meixnerPoly_mul_genFun hβ hc0 hc1 ht m).tsum_eq
      exact (hcomm.trans hRHS) ▸ houter.hasSum
    have hite : HasSum (fun k : ℕ ↦ (if k = m then (c⁻¹) ^ m else 0) * t ^ k)
        ((c⁻¹) ^ m * t ^ m) := by
      simpa using (hasSum_ite_eq m ((c⁻¹) ^ m * t ^ m)).congr_fun fun k ↦ by
        split_ifs with hkm <;> simp [hkm]
    simpa [sub_mul, sub_self] using hsum_col.sub hite
  have hb_eq : b m' = if m' = m then (c⁻¹) ^ m else 0 :=
    sub_eq_zero.mp (powerSeries_eq_zero_of_mem_ball hδ hps m')
  have hcoeff_pos : 0 < (ascPochhammer ℝ m').eval β / (m' ! : ℝ) := by
    have hpoch := ascPochhammer_pos m' β hβ; positivity
  dsimp only [b] at hb_eq
  by_cases hmm' : m = m'
  · subst m'
    simp only [ite_true] at hb_eq ⊢
    have hres : (∑' x : ℕ, meixnerWeight β c x * (meixnerPoly ℝ β c m).eval (x : ℝ) *
          (meixnerPoly ℝ β c m).eval (x : ℝ)) =
        (c⁻¹) ^ m / ((ascPochhammer ℝ m).eval β / (m ! : ℝ)) :=
      eq_div_of_mul_eq hcoeff_pos.ne' (by rw [mul_comm]; exact hb_eq)
    rw [hres, meixnerDualNormWeight_def, inv_div, inv_pow, div_eq_mul_inv]; field_simp
  · simp only [hmm', Ne.symm hmm', ite_false] at hb_eq ⊢
    exact (mul_eq_zero.mp hb_eq).resolve_left hcoeff_pos.ne'

/-- Discrete second-order Meixner difference operator on sequences `f : ℕ → ℝ`:
`(\widetilde{\mathcal{H}}_{\mathrm{1D}} f)(x) =`
`(β + x)(f(x) - f(x + 1)) + (x / c)(f(x) - f(x - 1))`. -/
noncomputable def meixnerDiffOp (β c : ℝ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (β + (x : ℝ)) * (f x - f (x + 1)) + (x : ℝ) / c * (f x - f (x - 1))

/-- Definitional unfolding of `Polynomial.meixnerDiffOp`. -/
theorem meixnerDiffOp_def (β c : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    meixnerDiffOp β c f x =
      (β + (x : ℝ)) * (f x - f (x + 1)) + (x : ℝ) / c * (f x - f (x - 1)) := rfl

/-- Agreement between the real sequence operator `meixnerDiffOp` and the polynomial operator
`meixnerDiffOpPoly` on polynomial evaluations at natural numbers. -/
theorem meixnerDiffOp_eval_eq_eval_meixnerDiffOpPoly (β c : ℝ) (P : ℝ[X]) (x : ℕ) :
    meixnerDiffOp β c (fun y ↦ P.eval (y : ℝ)) x = (meixnerDiffOpPoly β c P).eval (x : ℝ) := by
  rw [meixnerDiffOp_def, meixnerDiffOpPoly_def]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_comp]
  cases x with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; push_cast; rw [add_sub_cancel_right, div_eq_inv_mul]

/-- **Real eigenpolynomial identity**: for `∀ j < m, β + j ≠ 0` and `c ≠ 0`,
`\widetilde{\mathcal{H}}_{\mathrm{1D}} M_m(x; β, c) = ((1 - c) / c) m M_m(x; β, c)`. -/
theorem meixnerDiffOp_meixnerPoly {β c : ℝ} {m : ℕ} (hβ : ∀ j < m, β + (j : ℝ) ≠ 0)
    (hc : c ≠ 0) (x : ℕ) :
    meixnerDiffOp β c (fun y ↦ (meixnerPoly ℝ β c m).eval (y : ℝ)) x =
      (1 - c) / c * (m : ℝ) * (meixnerPoly ℝ β c m).eval (x : ℝ) := by
  rw [meixnerDiffOp_eval_eq_eval_meixnerDiffOpPoly, meixnerDiffOpPoly_meixnerPoly hβ c,
    eval_mul, eval_C, show c⁻¹ - 1 = (1 - c) / c by field_simp [hc]]

/-- **Generating-function differential-difference identity**: for `c ≠ 0` and `t < 1`,
`\widetilde{\mathcal{H}}_{\mathrm{1D}} G(β, c, x; t) = ((1 - c) / c) t ∂_t G(β, c, x; t)`. -/
theorem meixnerDiffOp_meixnerGenFun {β c t : ℝ} (hc : c ≠ 0) (ht : t < 1) (x : ℕ) :
    meixnerDiffOp β c (fun y ↦ meixnerGenFun β c y t) x =
      (1 - c) / c * t * deriv (meixnerGenFun β c x) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hd1 : HasDerivAt (fun u : ℝ ↦ (1 - u / c) ^ x)
      ((x : ℝ) * (1 - t / c) ^ (x - 1) * (-c⁻¹)) t := by
    have h := (((hasDerivAt_id' t).div_const c).const_sub 1).pow x
    change HasDerivAt (fun u : ℝ ↦ (1 - u / c) ^ x) _ t at h
    convert h using 1; simp
  have hd2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (-β - (x : ℝ)))
      ((-β - (x : ℝ)) * (1 - t) ^ (-β - (x : ℝ) - 1) * (-1)) t := by
    have h := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := -β - (x : ℝ)) (Or.inl h1t.ne')
    convert h using 1; ring
  have hmul : HasDerivAt (meixnerGenFun β c x)
      (((x : ℝ) * (1 - t / c) ^ (x - 1) * (-c⁻¹)) * (1 - t) ^ (-β - (x : ℝ)) +
        (1 - t / c) ^ x * ((-β - (x : ℝ)) * (1 - t) ^ (-β - (x : ℝ) - 1) * (-1))) t :=
    hd1.mul hd2
  rw [meixnerDiffOp_def, hmul.deriv]
  cases x with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero, meixnerGenFun_def,
      pow_zero, pow_one, one_mul, sub_zero, Nat.cast_one]
    rw [show (1 - t) ^ (-β) = (1 - t) * (1 - t) ^ (-β - 1) by
      conv_lhs => rw [show -β = 1 + (-β - 1) by ring, Real.rpow_add h1t, Real.rpow_one]]
    field_simp [hc]; ring
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [meixnerGenFun_def, meixnerGenFun_def, meixnerGenFun_def,
      show (1 - t) ^ (-β - (k : ℝ)) = (1 - t) ^ 2 * (1 - t) ^ (-β - ((k + 1 : ℕ) : ℝ) - 1) by
        rw [← Real.rpow_natCast (1 - t) 2, ← Real.rpow_add h1t]; congr 1; push_cast; ring,
      show (1 - t) ^ (-β - ((k + 1 : ℕ) : ℝ)) =
          (1 - t) * (1 - t) ^ (-β - ((k + 1 : ℕ) : ℝ) - 1) by
        conv_lhs =>
          rw [show -β - ((k + 1 : ℕ) : ℝ) = 1 + (-β - ((k + 1 : ℕ) : ℝ) - 1) by ring,
            Real.rpow_add h1t, Real.rpow_one],
      show (1 - t) ^ (-β - ((k + 2 : ℕ) : ℝ)) = (1 - t) ^ (-β - ((k + 1 : ℕ) : ℝ) - 1) by
        congr 1; push_cast; ring,
      pow_succ (1 - t / c) (k + 1), pow_succ (1 - t / c) k]
    push_cast; field_simp [hc]; ring

end RealTheory

/-! ### Section 5: Non-Vacuity Witnesses -/

/-- Concrete degree-`1` non-vacuity witness over `ℚ` and `ℝ`: `M_1(X; 2, 1/2) = 1 - (1/2) X` has
`natDegree` `1`, vanishes at `2`, and is orthogonal to `M_0(X; 2, 1/2)` with respect to
`meixnerWeight 2 (1 / 2)`. -/
theorem meixnerPoly_witness_one :
    meixnerPoly ℚ 2 (1 / 2 : ℚ) 1 = 1 - C (1 / 2 : ℚ) * X ∧
      (meixnerPoly ℚ 2 (1 / 2 : ℚ) 1).natDegree = 1 ∧
      (meixnerPoly ℚ 2 (1 / 2 : ℚ) 1).eval 2 = 0 ∧
      (∑' x : ℕ, meixnerWeight 2 (1 / 2) x * (meixnerPoly ℝ 2 (1 / 2) 0).eval (x : ℝ) *
        (meixnerPoly ℝ 2 (1 / 2) 1).eval (x : ℝ)) = 0 := by
  have h1 : meixnerPoly ℚ 2 (1 / 2 : ℚ) 1 = 1 - C (1 / 2 : ℚ) * X := by
    rw [meixnerPoly_one]; norm_num; ring
  have hdeg : (meixnerPoly ℚ 2 (1 / 2 : ℚ) 1).natDegree = 1 :=
    natDegree_meixnerPoly ℚ (fun j hj ↦ by interval_cases j; norm_num) (by norm_num)
  have hev : (meixnerPoly ℚ 2 (1 / 2 : ℚ) 1).eval 2 = 0 := by rw [h1]; norm_num
  have horth : (∑' x : ℕ, meixnerWeight 2 (1 / 2) x * (meixnerPoly ℝ 2 (1 / 2) 0).eval (x : ℝ) *
      (meixnerPoly ℝ 2 (1 / 2) 1).eval (x : ℝ)) = 0 := by
    simpa using tsum_meixnerWeight_mul_meixnerPoly (β := 2) (c := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) 0 1
  exact ⟨h1, hdeg, hev, horth⟩

/-- Concrete degree-`2` non-vacuity witness over `ℚ` and `ℝ`:
`M_2(X; 2, 1/2) = 1 - (7/6) X + (1/6) X^2` has `natDegree` `2`, vanishes at `1`, satisfies the
algebraic eigenpolynomial equation with eigenvalue `2`, and has squared `L^2(W)` norm `4 / 3`. -/
theorem meixnerPoly_witness_two :
    meixnerPoly ℚ 2 (1 / 2 : ℚ) 2 = 1 - C (7 / 6 : ℚ) * X + C (1 / 6 : ℚ) * X ^ 2 ∧
      (meixnerPoly ℚ 2 (1 / 2 : ℚ) 2).natDegree = 2 ∧
      (meixnerPoly ℚ 2 (1 / 2 : ℚ) 2).eval 1 = 0 ∧
      meixnerDiffOpPoly (2 : ℚ) (1 / 2 : ℚ) (meixnerPoly ℚ 2 (1 / 2 : ℚ) 2) =
        C (2 : ℚ) * meixnerPoly ℚ 2 (1 / 2 : ℚ) 2 ∧
      (∑' x : ℕ, meixnerWeight 2 (1 / 2) x * (meixnerPoly ℝ 2 (1 / 2) 2).eval (x : ℝ) *
        (meixnerPoly ℝ 2 (1 / 2) 2).eval (x : ℝ)) = 4 / 3 := by
  have h2 : meixnerPoly ℚ 2 (1 / 2 : ℚ) 2 = 1 - C (7 / 6 : ℚ) * X + C (1 / 6 : ℚ) * X ^ 2 := by
    rw [meixnerPoly_two]; norm_num; ring
  have hdeg : (meixnerPoly ℚ 2 (1 / 2 : ℚ) 2).natDegree = 2 :=
    natDegree_meixnerPoly ℚ (fun j hj ↦ by interval_cases j <;> norm_num) (by norm_num)
  have hev : (meixnerPoly ℚ 2 (1 / 2 : ℚ) 2).eval 1 = 0 := by rw [h2]; norm_num
  have heig : meixnerDiffOpPoly (2 : ℚ) (1 / 2 : ℚ) (meixnerPoly ℚ 2 (1 / 2 : ℚ) 2) =
      C (2 : ℚ) * meixnerPoly ℚ 2 (1 / 2 : ℚ) 2 := by
    rw [meixnerDiffOpPoly_meixnerPoly (fun j hj ↦ by interval_cases j <;> norm_num)]; norm_num
  have hnorm : (∑' x : ℕ, meixnerWeight 2 (1 / 2) x * (meixnerPoly ℝ 2 (1 / 2) 2).eval (x : ℝ) *
      (meixnerPoly ℝ 2 (1 / 2) 2).eval (x : ℝ)) = 4 / 3 := by
    have ht := tsum_meixnerWeight_mul_meixnerPoly (β := 2) (c := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) 2 2
    simp only [ite_true] at ht
    rw [meixnerDualNormWeight_def, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_zero] at ht
    norm_num at ht; exact ht
  exact ⟨h2, hdeg, hev, heig, hnorm⟩

end Polynomial
