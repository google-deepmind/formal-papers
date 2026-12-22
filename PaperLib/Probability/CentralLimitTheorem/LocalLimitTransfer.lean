module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.GeneratingFunction.HarperDarroch

import PaperLib.Probability.CentralLimitTheorem.BenderFourier
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Normality Predicates and Local-to-Central Limit Transfer

This module develops row generating polynomials `ProbabilityTheory.polyOfCoeff`, normalized
probability weights `ProbabilityTheory.normalizedProb`, sequence means and variances
(`ProbabilityTheory.seqMean`, `ProbabilityTheory.seqVariance`), integral bridges for the standard
normal cumulative distribution function (`ProbabilityTheory.cdf_gaussianReal_zero_one_eq_integral`,
`ProbabilityTheory.cdf_gaussianReal_zero_one_sub`), the uniform central and local limit predicates
(`ProbabilityTheory.IsAsymptoticallyNormalCLT`, `ProbabilityTheory.IsAsymptoticallyNormalLLT`,
`ProbabilityTheory.IsAsymptoticallyNormal`, `ProbabilityTheory.IsLowerTriangularMatrix`,
`ProbabilityTheory.IsAsymptoticallyNormalMatrix`), uniform `sSup` characterizations, the
Bender–Canfield local-to-central transfer (`IsAsymptoticallyNormalLLT.eventually_pos`,
`tendsto_atTop`, `isAsymptoticallyNormalCLT`, `isAsymptoticallyNormal`,
`isAsymptoticallyNormalMatrix`), and negative witnesses.

## Main declarations

- `ProbabilityTheory.polyOfCoeff`, `ProbabilityTheory.normalizedProb`,
  `ProbabilityTheory.seqMean`, `ProbabilityTheory.seqVariance`,
  `ProbabilityTheory.eval_one_pos_of_coeff_nonneg_of_polyVariance_pos`,
  `ProbabilityTheory.cdf_gaussianReal_zero_one_eq_integral`,
  `ProbabilityTheory.cdf_gaussianReal_zero_one_sub`.
- `ProbabilityTheory.IsAsymptoticallyNormalCLT`, `ProbabilityTheory.IsAsymptoticallyNormalLLT`,
  `ProbabilityTheory.IsAsymptoticallyNormal`, `ProbabilityTheory.IsLowerTriangularMatrix`,
  `ProbabilityTheory.IsAsymptoticallyNormalMatrix`,
  `ProbabilityTheory.tendsto_sSup_abs_nhds_zero_iff`,
  `ProbabilityTheory.bddAbove_range_cltDiff`, `ProbabilityTheory.bddAbove_range_lltDiff`,
  `ProbabilityTheory.isAsymptoticallyNormalCLT_iff_forall_eps`,
  `ProbabilityTheory.isAsymptoticallyNormalLLT_iff_forall_eps`.
- `ProbabilityTheory.IsAsymptoticallyNormalLLT.eventually_pos`, `.tendsto_atTop`,
  `.isAsymptoticallyNormalCLT`, `.isAsymptoticallyNormal`, `.isAsymptoticallyNormalMatrix`.
- `ProbabilityTheory.exists_isLowerTriangularMatrix`, `exists_not_isLowerTriangularMatrix`,
  `exists_not_isAsymptoticallyNormalLLT`, `exists_not_isAsymptoticallyNormalCLT`,
  `exists_not_isAsymptoticallyNormal`, `exists_not_isAsymptoticallyNormalMatrix`.

## References

* Huyile Liang, Yaling Wang, Yi Wang, *Analytic aspects of generalized central trinomial
  coefficients*, arXiv:2303.06922 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Polynomial Real Set

open scoped ENNReal NNReal Topology

section PolynomialProbabilities

/-- The polynomial $f_n(x) = \sum_{k=0}^n a(n, k) x^k$ associated to the $n$-th row of a
coefficient array $a : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$. -/
noncomputable def polyOfCoeff (a : ℕ → ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (a n k) * X ^ k

/-- Definitional unfolding of `ProbabilityTheory.polyOfCoeff`. -/
lemma polyOfCoeff_def (a : ℕ → ℕ → ℝ) (n : ℕ) :
    polyOfCoeff a n = ∑ k ∈ Finset.range (n + 1), C (a n k) * X ^ k := rfl

@[simp]
lemma coeff_polyOfCoeff (a : ℕ → ℕ → ℝ) (n k : ℕ) :
    (polyOfCoeff a n).coeff k = if k ≤ n then a n k else 0 := by simp [polyOfCoeff]

lemma coeff_polyOfCoeff_of_le {a : ℕ → ℕ → ℝ} {n k : ℕ} (hk : k ≤ n) :
    (polyOfCoeff a n).coeff k = a n k := by simp [hk]

lemma coeff_polyOfCoeff_of_gt {a : ℕ → ℕ → ℝ} {n k : ℕ} (hk : n < k) :
    (polyOfCoeff a n).coeff k = 0 := by simp [Nat.not_le_of_gt hk]

/-- The degree of `ProbabilityTheory.polyOfCoeff a n` is at most $n$. -/
lemma natDegree_polyOfCoeff_le (a : ℕ → ℕ → ℝ) (n : ℕ) : (polyOfCoeff a n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ coeff_polyOfCoeff_of_gt hm

@[simp]
lemma eval_polyOfCoeff (a : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (polyOfCoeff a n).eval x = ∑ k ∈ Finset.range (n + 1), a n k * x ^ k := by
  simp [polyOfCoeff, eval_finsetSum]

/-- Evaluation of `ProbabilityTheory.polyOfCoeff a n` at $1$ equals $\sum_{j=0}^n a(n, j)$. -/
lemma eval_one_polyOfCoeff (a : ℕ → ℕ → ℝ) (n : ℕ) :
    (polyOfCoeff a n).eval 1 = ∑ j ∈ Finset.range (n + 1), a n j := by simp [eval_polyOfCoeff]

private lemma eval_one_derivative_C_mul_X_pow (c : ℝ) (k : ℕ) :
    (derivative (C c * X ^ k)).eval 1 = (k : ℝ) * c := by
  rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, mul_comm]

@[simp]
lemma eval_one_derivative_polyOfCoeff (a : ℕ → ℕ → ℝ) (n : ℕ) :
    (derivative (polyOfCoeff a n)).eval 1 = ∑ k ∈ Finset.range (n + 1), (k : ℝ) * a n k := by
  simp only [polyOfCoeff, map_sum, eval_finsetSum, eval_one_derivative_C_mul_X_pow]

private lemma eval_one_derivative_derivative_C_mul_X_pow (c : ℝ) (k : ℕ) :
    (derivative (derivative (C c * X ^ k))).eval 1 = (k : ℝ) * ((k : ℝ) - 1) * c := by
  rw [derivative_C_mul_X_pow, derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one]
  rcases k with _ | k
  · simp
  · simp; ring

@[simp]
lemma eval_one_derivative_two_polyOfCoeff (a : ℕ → ℕ → ℝ) (n : ℕ) :
    (derivative (derivative (polyOfCoeff a n))).eval 1 =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * a n k := by
  simp only [polyOfCoeff, map_sum, eval_finsetSum, eval_one_derivative_derivative_C_mul_X_pow]

/-- The normalized probability $p(n, k) = a(n, k) / \sum_{j=0}^n a(n, j)$ for $0 \le k \le n$,
and $0$ for $k < 0$ or $k > n$. -/
noncomputable def normalizedProb (a : ℕ → ℕ → ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k ≤ (n : ℤ) then a n k.toNat / ∑ j ∈ Finset.range (n + 1), a n j else 0

/-- Definitional unfolding of `ProbabilityTheory.normalizedProb`. -/
lemma normalizedProb_def (a : ℕ → ℕ → ℝ) (n : ℕ) (k : ℤ) :
    normalizedProb a n k =
      if 0 ≤ k ∧ k ≤ (n : ℤ) then a n k.toNat / ∑ j ∈ Finset.range (n + 1), a n j else 0 := rfl

lemma normalizedProb_of_mem_Icc {a : ℕ → ℕ → ℝ} {n : ℕ} {k : ℤ}
    (hk0 : 0 ≤ k) (hkn : k ≤ (n : ℤ)) :
    normalizedProb a n k = a n k.toNat / ∑ j ∈ Finset.range (n + 1), a n j := by
  rw [normalizedProb_def, ite_eq_left_iff]; omega

@[simp]
lemma normalizedProb_natCast (a : ℕ → ℕ → ℝ) (n k : ℕ) :
    normalizedProb a n (k : ℤ) =
      if k ≤ n then a n k / ∑ j ∈ Finset.range (n + 1), a n j else 0 := by
  simp [normalizedProb]

lemma normalizedProb_natCast_of_le {a : ℕ → ℕ → ℝ} {n k : ℕ} (hk : k ≤ n) :
    normalizedProb a n (k : ℤ) = a n k / ∑ j ∈ Finset.range (n + 1), a n j := by simp [hk]

/-- If $a(n, k) \ge 0$ for all $k \le n$, then `ProbabilityTheory.normalizedProb a n k` is
nonnegative for all $k \in \mathbb{Z}$. -/
lemma normalizedProb_nonneg {a : ℕ → ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, 0 ≤ a n k) (k : ℤ) :
    0 ≤ normalizedProb a n k := by
  dsimp [normalizedProb]
  split_ifs with hk
  · exact div_nonneg (ha k.toNat (by omega))
      (Finset.sum_nonneg fun j hj ↦ ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  · exact le_rfl

/-- If $a(n, k) \ge 0$ for all $k \le n$, then `ProbabilityTheory.normalizedProb a n k` is at most
$1$ for all $k \in \mathbb{Z}$. -/
lemma normalizedProb_le_one {a : ℕ → ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, 0 ≤ a n k) (k : ℤ) :
    normalizedProb a n k ≤ 1 := by
  dsimp [normalizedProb]
  split_ifs with hk
  · refine div_le_one_of_le₀ (Finset.single_le_sum (fun j hj ↦
      ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (Finset.mem_range.mpr (by omega)))
      (Finset.sum_nonneg fun j hj ↦ ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  · exact zero_le_one

/-- When $\sum_{j=0}^n a(n, j) \ne 0$, the sum of `ProbabilityTheory.normalizedProb a n k` over
$0 \le k \le n$ equals $1$. -/
lemma sum_normalizedProb_range {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hsum : ∑ j ∈ Finset.range (n + 1), a n j ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), normalizedProb a n (k : ℤ) = 1 := by
  have hcongr : ∑ k ∈ Finset.range (n + 1), normalizedProb a n (k : ℤ) =
      ∑ k ∈ Finset.range (n + 1), a n k / ∑ j ∈ Finset.range (n + 1), a n j :=
    Finset.sum_congr rfl fun k hk ↦
      normalizedProb_natCast_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hcongr, ← Finset.sum_div, div_self hsum]

lemma normalizedProb_eq_zero_of_notMem_Icc {a : ℕ → ℕ → ℝ} {n : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (0 : ℤ) (n : ℤ)) : normalizedProb a n k = 0 := by
  rw [normalizedProb_def, ite_eq_right_iff]; rw [Finset.mem_Icc] at hk; exact fun h ↦ absurd h hk

/-- The function `k ↦ normalizedProb a n k` on $\mathbb{Z}$ is always summable. -/
lemma summable_normalizedProb (a : ℕ → ℕ → ℝ) (n : ℕ) : Summable (normalizedProb a n) :=
  summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) (n : ℤ)) fun _ ↦
    normalizedProb_eq_zero_of_notMem_Icc

lemma sum_normalizedProb_Icc_eq_range (a : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), normalizedProb a n k =
      ∑ k ∈ Finset.range (n + 1), normalizedProb a n (k : ℤ) := by
  refine (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) (fun k hk ↦ Finset.mem_Icc.mpr
    ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun k hk ↦ ?_) fun _ _ ↦ rfl).symm
  rw [Finset.mem_Icc] at hk
  exact ⟨k.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hk.1⟩

/-- When $\sum_{j=0}^n a(n, j) \ne 0$, `∑' k : ℤ, normalizedProb a n k = 1`. -/
lemma tsum_normalizedProb {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hsum : ∑ j ∈ Finset.range (n + 1), a n j ≠ 0) : ∑' k : ℤ, normalizedProb a n k = 1 := by
  rw [tsum_eq_sum fun k ↦ normalizedProb_eq_zero_of_notMem_Icc,
    sum_normalizedProb_Icc_eq_range, sum_normalizedProb_range hsum]

/-- For any $k \in \mathbb{Z}$, $|p(n, k)| \le \sum_{j=0}^n |p(n, j)|$. -/
lemma abs_normalizedProb_le_sum_range (a : ℕ → ℕ → ℝ) (n : ℕ) (k : ℤ) :
    |normalizedProb a n k| ≤ ∑ j ∈ Finset.range (n + 1), |normalizedProb a n (j : ℤ)| := by
  by_cases hk : k ∈ Finset.Icc (0 : ℤ) (n : ℤ)
  · rw [Finset.mem_Icc] at hk; rw [(Int.toNat_of_nonneg hk.1).symm]
    exact Finset.single_le_sum (f := fun j : ℕ ↦ |normalizedProb a n (j : ℤ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))
  · rw [normalizedProb_eq_zero_of_notMem_Icc hk, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end PolynomialProbabilities

section SequenceMoments

/-- The mean $\mu_n = f_n'(1) / f_n(1)$ of the $n$-th row of a coefficient array $a$. -/
noncomputable def seqMean (a : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := polyMean (polyOfCoeff a n)

lemma seqMean_def (a : ℕ → ℕ → ℝ) (n : ℕ) : seqMean a n = polyMean (polyOfCoeff a n) := rfl

/-- The variance $\sigma_n^2 = f_n''(1) / f_n(1) + \mu_n - \mu_n^2$ of the $n$-th row of a
coefficient array $a$. -/
noncomputable def seqVariance (a : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := polyVariance (polyOfCoeff a n)

lemma seqVariance_def (a : ℕ → ℕ → ℝ) (n : ℕ) :
    seqVariance a n = polyVariance (polyOfCoeff a n) := rfl

/-- Explicit formula for `ProbabilityTheory.seqMean a n` in terms of $a(n, k)$. -/
lemma seqMean_eq (a : ℕ → ℕ → ℝ) (n : ℕ) :
    seqMean a n =
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * a n k) / (∑ j ∈ Finset.range (n + 1), a n j) := by
  simp [seqMean_def, polyMean_def]

/-- Explicit formula for `ProbabilityTheory.seqVariance a n`. -/
lemma seqVariance_eq (a : ℕ → ℕ → ℝ) (n : ℕ) :
    seqVariance a n =
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * a n k) /
        (∑ j ∈ Finset.range (n + 1), a n j) + seqMean a n - (seqMean a n) ^ 2 := by
  simp [seqVariance_def, polyVariance_def, seqMean_def]

private lemma sum_mul_div_sum_eq_sum_mul_normalizedProb (a : ℕ → ℕ → ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), f k * a n k) / (∑ j ∈ Finset.range (n + 1), a n j) =
      ∑ k ∈ Finset.range (n + 1), f k * normalizedProb a n (k : ℤ) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [normalizedProb_natCast_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_div_assoc]

/-- The sequence mean `ProbabilityTheory.seqMean a n` equals $\sum_{k=0}^n k \, p(n, k)$. -/
lemma seqMean_eq_sum_normalizedProb (a : ℕ → ℕ → ℝ) (n : ℕ) :
    seqMean a n = ∑ k ∈ Finset.range (n + 1), (k : ℝ) * normalizedProb a n (k : ℤ) := by
  rw [seqMean_eq, sum_mul_div_sum_eq_sum_mul_normalizedProb]

/-- When $\sum_{j=0}^n a(n, j) \ne 0$, `ProbabilityTheory.seqVariance a n` equals
$\sum_{k=0}^n (k - \mu_n)^2 p(n, k)$. -/
lemma seqVariance_eq_sum_normalizedProb {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hsum : ∑ j ∈ Finset.range (n + 1), a n j ≠ 0) :
    seqVariance a n =
      ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - seqMean a n) ^ 2 * normalizedProb a n (k : ℤ) := by
  have h1 : (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) *
        normalizedProb a n (k : ℤ)) + seqMean a n =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * normalizedProb a n (k : ℤ) := by
    rw [seqMean_eq_sum_normalizedProb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∀ k : ℕ, ((k : ℝ) - seqMean a n) ^ 2 * normalizedProb a n (k : ℤ) =
      (k : ℝ) ^ 2 * normalizedProb a n (k : ℤ) - 2 * seqMean a n *
        ((k : ℝ) * normalizedProb a n (k : ℤ)) + seqMean a n ^ 2 * normalizedProb a n (k : ℤ) :=
    fun _ ↦ by ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← seqMean_eq_sum_normalizedProb, sum_normalizedProb_range hsum]
  rw [seqVariance_eq, sum_mul_div_sum_eq_sum_mul_normalizedProb, ← h1]; ring

/-- If $a(n, k) \ge 0$ for all $k \le n$, then `ProbabilityTheory.seqVariance a n` is nonnegative.
-/
lemma seqVariance_nonneg {a : ℕ → ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, 0 ≤ a n k) :
    0 ≤ seqVariance a n := by
  by_cases hsum : ∑ j ∈ Finset.range (n + 1), a n j = 0
  · simp [seqVariance_eq, seqMean_eq, hsum]
  · rw [seqVariance_eq_sum_normalizedProb hsum]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (normalizedProb_nonneg ha (k : ℤ))

/-- If a polynomial $P$ has nonnegative coefficients and `0 < polyVariance P`, then $0 < P(1)$. -/
lemma eval_one_pos_of_coeff_nonneg_of_polyVariance_pos {P : ℝ[X]}
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (hvar : 0 < polyVariance P) : 0 < P.eval 1 := by
  have hnonneg : 0 ≤ P.eval 1 := by
    rw [eval_eq_sum_range]
    exact Finset.sum_nonneg fun k _ ↦ by simpa using hcoeff k
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have hvar0 : polyVariance P = 0 := by simp [polyVariance_def, polyMean_def, ← h0]
  linarith

end SequenceMoments

section GaussianCdfBridges

/-- Mathlib's standard normal CDF `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x`
equals the integral of `ProbabilityTheory.gaussianPDFReal 0 1` over $(-\infty, x]$. -/
lemma cdf_gaussianReal_zero_one_eq_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ t in Set.Iic x, gaussianPDFReal 0 1 t := by
  rw [cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic x),
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic fun t _ ↦ gaussianPDFReal_nonneg 0 1 t

/-- The increment `cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x` equals the interval
integral $\int_x^y \phi(t)\, dt$. -/
lemma cdf_gaussianReal_zero_one_sub (x y : ℝ) :
    cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x = ∫ t in x..y, gaussianPDFReal 0 1 t := by
  rw [cdf_gaussianReal_zero_one_eq_integral, cdf_gaussianReal_zero_one_eq_integral,
    intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn]

end GaussianCdfBridges

section AsymptoticNormalityDefinitions

/-- A coefficient array $a(n, k)$ is asymptotically normal with mean $\mu_n$ and standard
deviation $\sigma_n$ by a central limit theorem if
$\lim_{n \to \infty} \sup_{x \in \mathbb{R}} |\sum_{k \le \mu_n + x \sigma_n} p(n, k) -
\Phi(x)| = 0$, where $\Phi$ is `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`. -/
def IsAsymptoticallyNormalCLT (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ sSup (Set.range (fun x : ℝ ↦
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ μ n + x * σ n),
      normalizedProb a n (k : ℤ)) - cdf (gaussianReal 0 1) x|))) atTop (𝓝 0)

@[simp]
lemma isAsymptoticallyNormalCLT_iff (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) :
    IsAsymptoticallyNormalCLT a μ σ ↔ Tendsto (fun n ↦ sSup (Set.range (fun x : ℝ ↦
      |(∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ μ n + x * σ n),
        normalizedProb a n (k : ℤ)) - cdf (gaussianReal 0 1) x|))) atTop (𝓝 0) := Iff.rfl

/-- A coefficient array $a(n, k)$ is asymptotically normal with mean $\mu_n$ and standard
deviation $\sigma_n$ by a local limit theorem if
$\lim_{n \to \infty} \sup_{x \in \mathbb{R}} |\sigma_n p(n, \lfloor \mu_n + x \sigma_n \rfloor) -
\phi(x)| = 0$, where $\phi$ is `ProbabilityTheory.gaussianPDFReal 0 1`. -/
def IsAsymptoticallyNormalLLT (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ sSup (Set.range (fun x : ℝ ↦
    |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x|))) atTop (𝓝 0)

@[simp]
lemma isAsymptoticallyNormalLLT_iff (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) :
    IsAsymptoticallyNormalLLT a μ σ ↔ Tendsto (fun n ↦ sSup (Set.range (fun x : ℝ ↦
      |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x|))) atTop (𝓝 0) :=
  Iff.rfl

/-- $\sup_x |g_n(x)| \to 0$ iff eventually $|g_n(x)| < \varepsilon$ uniformly in $x$. -/
lemma tendsto_sSup_abs_nhds_zero_iff {g : ℕ → ℝ → ℝ}
    (hbdd : ∀ n, BddAbove (Set.range (fun x : ℝ ↦ |g n x|))) :
    Tendsto (fun n ↦ sSup (Set.range (fun x : ℝ ↦ |g n x|))) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ, |g n x| < ε := by
  have hnn : ∀ n, 0 ≤ sSup (Set.range (fun x : ℝ ↦ |g n x|)) :=
    fun n ↦ (abs_nonneg (g n 0)).trans (le_ciSup (hbdd n) 0)
  rw [tendsto_order]
  refine ⟨fun h ε hε ↦ (h.2 ε hε).mono fun n hn x ↦ (le_ciSup (hbdd n) x).trans_lt hn,
    fun h ↦ ⟨fun _ hε ↦ Eventually.of_forall fun n ↦ hε.trans_le (hnn n), fun ε hε ↦
      (h (ε / 2) (half_pos hε)).mono fun n hn ↦
        (ciSup_le fun x ↦ (hn x).le).trans_lt (half_lt_self hε)⟩⟩

/-- For fixed $n$, the central limit discrepancy is bounded above over all $x \in \mathbb{R}$. -/
lemma bddAbove_range_cltDiff (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) (n : ℕ) :
    BddAbove (Set.range (fun x : ℝ ↦
      |(∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ μ n + x * σ n),
        normalizedProb a n (k : ℤ)) - cdf (gaussianReal 0 1) x|)) := by
  refine ⟨(∑ k ∈ Finset.range (n + 1), |normalizedProb a n (k : ℤ)|) + 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 : |(∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ μ n + x * σ n),
      normalizedProb a n (k : ℤ))| ≤ ∑ k ∈ Finset.range (n + 1), |normalizedProb a n (k : ℤ)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h2 : |cdf (gaussianReal 0 1) x| ≤ 1 := by
    rw [abs_of_nonneg (cdf_nonneg _ x)]; exact cdf_le_one _ x
  linarith [abs_sub (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ μ n + x * σ n),
    normalizedProb a n (k : ℤ)) (cdf (gaussianReal 0 1) x)]

/-- Uniform $\varepsilon$-$N$ characterization of `ProbabilityTheory.IsAsymptoticallyNormalCLT`. -/
lemma isAsymptoticallyNormalCLT_iff_forall_eps (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) :
    IsAsymptoticallyNormalCLT a μ σ ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ,
        |(∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ μ n + x * σ n),
          normalizedProb a n (k : ℤ)) - cdf (gaussianReal 0 1) x| < ε :=
  tendsto_sSup_abs_nhds_zero_iff (bddAbove_range_cltDiff a μ σ)

/-- For fixed $n$, the local limit discrepancy is bounded above over all $x \in \mathbb{R}$. -/
lemma bddAbove_range_lltDiff (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) (n : ℕ) :
    BddAbove (Set.range (fun x : ℝ ↦
      |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x|)) := by
  refine ⟨|σ n| * (∑ j ∈ Finset.range (n + 1), |normalizedProb a n (j : ℤ)|) + 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (abs_normalizedProb_le_sum_range a n ⌊μ n + x * σ n⌋)
    (abs_nonneg (σ n))
  rw [← abs_mul] at h1
  have h2 : |gaussianPDFReal 0 1 x| ≤ 1 := by
    rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]; exact gaussianPDFReal_zero_one_le_one x
  linarith [abs_sub (σ n * normalizedProb a n ⌊μ n + x * σ n⌋) (gaussianPDFReal 0 1 x)]

/-- Uniform $\varepsilon$-$N$ characterization of `ProbabilityTheory.IsAsymptoticallyNormalLLT`. -/
lemma isAsymptoticallyNormalLLT_iff_forall_eps (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) :
    IsAsymptoticallyNormalLLT a μ σ ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℝ,
        |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x| < ε :=
  tendsto_sSup_abs_nhds_zero_iff (bddAbove_range_lltDiff a μ σ)

/-- Asymptotic normality by both central and local limit theorems. -/
def IsAsymptoticallyNormal (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) : Prop :=
  IsAsymptoticallyNormalCLT a μ σ ∧ IsAsymptoticallyNormalLLT a μ σ

@[simp]
lemma isAsymptoticallyNormal_iff (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) :
    IsAsymptoticallyNormal a μ σ ↔
      IsAsymptoticallyNormalCLT a μ σ ∧ IsAsymptoticallyNormalLLT a μ σ := Iff.rfl

lemma IsAsymptoticallyNormal.isAsymptoticallyNormalCLT {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (h : IsAsymptoticallyNormal a μ σ) : IsAsymptoticallyNormalCLT a μ σ := h.1

lemma IsAsymptoticallyNormal.isAsymptoticallyNormalLLT {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (h : IsAsymptoticallyNormal a μ σ) : IsAsymptoticallyNormalLLT a μ σ := h.2

/-- Lower triangularity of $[a(n, k)]_{n,k \ge 0}$: $a(n, k) = 0$ for all $k > n$. -/
def IsLowerTriangularMatrix (a : ℕ → ℕ → ℝ) : Prop := ∀ n k, n < k → a n k = 0

@[simp]
lemma isLowerTriangularMatrix_iff (a : ℕ → ℕ → ℝ) :
    IsLowerTriangularMatrix a ↔ ∀ n k, n < k → a n k = 0 := Iff.rfl

/-- Lower triangularity together with asymptotic normality by CLT and LLT. -/
def IsAsymptoticallyNormalMatrix (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) : Prop :=
  IsLowerTriangularMatrix a ∧ IsAsymptoticallyNormal a μ σ

@[simp]
lemma isAsymptoticallyNormalMatrix_iff (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ) :
    IsAsymptoticallyNormalMatrix a μ σ ↔
      IsLowerTriangularMatrix a ∧ IsAsymptoticallyNormal a μ σ := Iff.rfl

lemma IsAsymptoticallyNormalMatrix.isLowerTriangularMatrix {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (h : IsAsymptoticallyNormalMatrix a μ σ) : IsLowerTriangularMatrix a := h.1

lemma IsAsymptoticallyNormalMatrix.isAsymptoticallyNormal {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (h : IsAsymptoticallyNormalMatrix a μ σ) : IsAsymptoticallyNormal a μ σ := h.2

end AsymptoticNormalityDefinitions

section LLTImpliesCLT

private lemma gaussianPDFReal_zero_one_lt_zero {x : ℝ} (hx : x ≠ 0) :
    gaussianPDFReal 0 1 x < gaussianPDFReal 0 1 0 := by
  rw [gaussianPDFReal_zero_one_apply, gaussianPDFReal_zero_one_apply]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (by linarith [sq_pos_of_ne_zero hx])) (by positivity)

private lemma floor_add_mul_eq_of_mem_Ico {μ σ t : ℝ} (hσ : 0 < σ) {k : ℤ}
    (ht : t ∈ Set.Ico (((k : ℝ) - μ) / σ) (((k : ℝ) + 1 - μ) / σ)) :
    ⌊μ + t * σ⌋ = k := by
  rw [Set.mem_Ico, div_le_iff₀ hσ, lt_div_iff₀ hσ] at ht
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_mul_normalizedProb_sub_gaussianPDFReal_le_on_Icc {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    {n : ℕ} {δ : ℝ} (hσ : 0 < σ n)
    (hllt : ∀ x : ℝ, |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x| ≤ δ)
    (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (((k : ℝ) - μ n) / σ n) (((k : ℝ) + 1 - μ n) / σ n)) :
    |σ n * normalizedProb a n k - gaussianPDFReal 0 1 t| ≤ δ := by
  have hlt : ((k : ℝ) - μ n) / σ n < ((k : ℝ) + 1 - μ n) / σ n := by
    rw [div_lt_div_iff_of_pos_right hσ]; linarith
  have hsub : Set.Ico (((k : ℝ) - μ n) / σ n) (((k : ℝ) + 1 - μ n) / σ n) ⊆
      {x : ℝ | |σ n * normalizedProb a n k - gaussianPDFReal 0 1 x| ≤ δ} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, ← floor_add_mul_eq_of_mem_Ico hσ hx]; exact hllt x
  have hclosed : IsClosed {x : ℝ | |σ n * normalizedProb a n k - gaussianPDFReal 0 1 x| ≤ δ} :=
    isClosed_le (continuous_const.sub continuous_gaussianPDFReal_zero_one).abs continuous_const
  rw [← closure_Ico hlt.ne] at ht
  exact closure_minimal hsub hclosed ht

private lemma abs_normalizedProb_sub_cdf_le {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    {n : ℕ} {δ : ℝ} (hσ : 0 < σ n)
    (hllt : ∀ x : ℝ, |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x| ≤ δ)
    (k : ℤ) :
    |normalizedProb a n k -
      (cdf (gaussianReal 0 1) (((k : ℝ) + 1 - μ n) / σ n) -
        cdf (gaussianReal 0 1) (((k : ℝ) - μ n) / σ n))| ≤ δ / σ n := by
  set ak := ((k : ℝ) - μ n) / σ n
  set bk := ((k : ℝ) + 1 - μ n) / σ n
  have hab : ak ≤ bk := (div_le_div_iff_of_pos_right hσ).mpr (by linarith)
  have hlo : ∫ _ in ak..bk, (σ n * normalizedProb a n k - δ) ≤
      ∫ t in ak..bk, gaussianPDFReal 0 1 t :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (integrable_gaussianPDFReal 0 1).intervalIntegrable fun t ht ↦ by
        dsimp [ak, bk] at ht
        linarith [(abs_le.mp (abs_mul_normalizedProb_sub_gaussianPDFReal_le_on_Icc hσ hllt k ht)).2]
  have hhi : ∫ t in ak..bk, gaussianPDFReal 0 1 t ≤
      ∫ _ in ak..bk, (σ n * normalizedProb a n k + δ) :=
    intervalIntegral.integral_mono_on hab
      (integrable_gaussianPDFReal 0 1).intervalIntegrable intervalIntegrable_const fun t ht ↦ by
        dsimp [ak, bk] at ht
        linarith [(abs_le.mp (abs_mul_normalizedProb_sub_gaussianPDFReal_le_on_Icc hσ hllt k ht)).1]
  rw [intervalIntegral.integral_const, smul_eq_mul, show bk - ak = 1 / σ n by dsimp [ak, bk]; ring]
    at hlo hhi
  rw [cdf_gaussianReal_zero_one_sub, abs_le]
  have h1 : (1 / σ n) * (σ n * normalizedProb a n k - δ) = normalizedProb a n k - δ / σ n := by
    field_simp
  have h2 : (1 / σ n) * (σ n * normalizedProb a n k + δ) = normalizedProb a n k + δ / σ n := by
    field_simp
  exact ⟨by linarith, by linarith⟩

private lemma abs_sum_Ico_normalizedProb_sub_cdf_le {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    {n : ℕ} {δ : ℝ} (hσ : 0 < σ n)
    (hllt : ∀ x : ℝ, |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x| ≤ δ)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    |(∑ k ∈ Finset.Ico k₁ k₂, normalizedProb a n k) -
      (cdf (gaussianReal 0 1) (((k₂ : ℝ) - μ n) / σ n) -
        cdf (gaussianReal 0 1) (((k₁ : ℝ) - μ n) / σ n))| ≤ ((k₂ - k₁ : ℤ) : ℝ) * (δ / σ n) := by
  induction k₂, hk using Int.leInduction with
  | base => simp
  | succ k₂ hk₁₂ ih =>
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hk₁₂, Finset.sum_insert Finset.right_notMem_Ico]
    set S := ∑ k ∈ Finset.Ico k₁ k₂, normalizedProb a n k
    set F₁ := cdf (gaussianReal 0 1) (((k₁ : ℝ) - μ n) / σ n)
    set F₂ := cdf (gaussianReal 0 1) (((k₂ : ℝ) - μ n) / σ n)
    set F₃ := cdf (gaussianReal 0 1) ((((k₂ + 1 : ℤ) : ℝ) - μ n) / σ n)
    have hF₃ : F₃ = cdf (gaussianReal 0 1) (((k₂ : ℝ) + 1 - μ n) / σ n) := by
      dsimp [F₃]; push_cast; rfl
    have hsplit : (normalizedProb a n k₂ + S) - (F₃ - F₁) =
        (S - (F₂ - F₁)) + (normalizedProb a n k₂ - (F₃ - F₂)) := by ring
    have hstep := hF₃ ▸ abs_normalizedProb_sub_cdf_le hσ hllt k₂
    have hcast : ((k₂ + 1 - k₁ : ℤ) : ℝ) * (δ / σ n) =
        ((k₂ - k₁ : ℤ) : ℝ) * (δ / σ n) + δ / σ n := by push_cast; ring
    linarith [hsplit ▸ abs_add_le (S - (F₂ - F₁)) (normalizedProb a n k₂ - (F₃ - F₂))]

private noncomputable def polyEmpiricalCdf (a : ℕ → ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ u), normalizedProb a n (k : ℤ)

private lemma polyEmpiricalCdf_nonneg {a : ℕ → ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, 0 ≤ a n k) (u : ℝ) :
    0 ≤ polyEmpiricalCdf a n u := Finset.sum_nonneg fun k _ ↦ normalizedProb_nonneg ha (k : ℤ)

private lemma monotone_polyEmpiricalCdf {a : ℕ → ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, 0 ≤ a n k) :
    Monotone (polyEmpiricalCdf a n) := fun _ _ huv ↦
  Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨hk.1, hk.2.trans huv⟩)
    fun k _ _ ↦ normalizedProb_nonneg ha (k : ℤ)

private lemma polyEmpiricalCdf_le_one {a : ℕ → ℕ → ℝ} {n : ℕ} (ha : ∀ k ≤ n, 0 ≤ a n k)
    (hsum : ∑ j ∈ Finset.range (n + 1), a n j ≠ 0) (u : ℝ) : polyEmpiricalCdf a n u ≤ 1 := by
  rw [← sum_normalizedProb_range hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun k _ _ ↦ normalizedProb_nonneg ha (k : ℤ)

private lemma polyEmpiricalCdf_eq_sum_Ico {a : ℕ → ℕ → ℝ} {n : ℕ} {u : ℝ} {m : ℤ} (hm : m ≤ 0) :
    polyEmpiricalCdf a n u = ∑ k ∈ Finset.Ico m (⌊u⌋ + 1), normalizedProb a n k := by
  have hsub : ∑ k ∈ (Finset.Ico m (⌊u⌋ + 1)).filter (fun k : ℤ ↦ 0 ≤ k ∧ k ≤ (n : ℤ)),
      normalizedProb a n k = ∑ k ∈ Finset.Ico m (⌊u⌋ + 1), normalizedProb a n k := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    exact normalizedProb_eq_zero_of_notMem_Icc fun h ↦ hnot ⟨hk, Finset.mem_Icc.mp h⟩
  rw [← hsub, polyEmpiricalCdf]
  refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) ?_ (fun _ _ _ _ h ↦ Int.ofNat.inj h) ?_
    fun _ _ ↦ rfl
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk
    have hkfloor : (k : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by exact_mod_cast hk.2)
    simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    refine ⟨k.toNat, ?_, Int.toNat_of_nonneg hk.2.1⟩
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    have hkeq : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk.2.1
    exact ⟨by omega, by exact_mod_cast hkeq.trans_le (Int.le_floor.mp (by omega))⟩

private lemma polyEmpiricalCdf_sub_polyEmpiricalCdf {a : ℕ → ℕ → ℝ} {n : ℕ} {u v : ℝ}
    (huv : u ≤ v) :
    polyEmpiricalCdf a n v - polyEmpiricalCdf a n u =
      ∑ k ∈ Finset.Ico (⌊u⌋ + 1) (⌊v⌋ + 1), normalizedProb a n k := by
  set m := min (0 : ℤ) (⌊u⌋ + 1)
  rw [polyEmpiricalCdf_eq_sum_Ico (u := v) (min_le_left _ _),
    polyEmpiricalCdf_eq_sum_Ico (u := u) (min_le_left _ _),
    ← Finset.Ico_union_Ico_eq_Ico (min_le_right _ _) (Int.add_le_add_right (Int.floor_mono huv) 1),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive m (⌊u⌋ + 1) (⌊v⌋ + 1)),
    add_sub_cancel_left]

private lemma abs_cdf_floor_add_one_sub_le (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    |cdf (gaussianReal 0 1) ((((⌊μ + x * σ⌋ + 1 : ℤ) : ℝ) - μ) / σ) -
      cdf (gaussianReal 0 1) x| ≤ 1 / σ := by
  have hinv : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
    rw [NNReal.coe_one, mul_one, inv_le_one_iff₀]
    exact Or.inr ((Real.le_sqrt zero_le_one (mul_pos two_pos Real.pi_pos).le).mpr
      (by linarith [Real.two_le_pi]))
  have h1 : 0 ≤ ((((⌊μ + x * σ⌋ + 1 : ℤ) : ℝ) - μ) / σ) - x := by
    rw [sub_nonneg, le_div_iff₀ hσ]; have := Int.lt_floor_add_one (μ + x * σ); push_cast; linarith
  have h2 : ((((⌊μ + x * σ⌋ + 1 : ℤ) : ℝ) - μ) / σ) - x ≤ 1 / σ := by
    rw [sub_le_iff_le_add', div_le_iff₀ hσ]
    have hle := Int.floor_le (μ + x * σ)
    have hmul : (x + 1 / σ) * σ = x * σ + 1 := by field_simp [hσ.ne']
    push_cast; linarith
  exact (abs_cdf_gaussianReal_sub_le 0 one_ne_zero _ x).trans <|
    (mul_le_mul hinv (by rwa [abs_of_nonneg h1]) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma abs_polyEmpiricalCdf_sub_cdf_sub_le {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    {n : ℕ} {δ : ℝ} (hσ : 0 < σ n) (hδ : 0 ≤ δ)
    (hllt : ∀ x : ℝ, |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x| ≤ δ)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    |(polyEmpiricalCdf a n (μ n + x₂ * σ n) - polyEmpiricalCdf a n (μ n + x₁ * σ n)) -
      (cdf (gaussianReal 0 1) x₂ - cdf (gaussianReal 0 1) x₁)| ≤
      (x₂ - x₁) * δ + (δ + 2) / σ n := by
  have huv : μ n + x₁ * σ n ≤ μ n + x₂ * σ n := by nlinarith
  set k₁ := ⌊μ n + x₁ * σ n⌋ + 1
  set k₂ := ⌊μ n + x₂ * σ n⌋ + 1
  rw [polyEmpiricalCdf_sub_polyEmpiricalCdf huv]
  set S := ∑ k ∈ Finset.Ico k₁ k₂, normalizedProb a n k
  set A := cdf (gaussianReal 0 1) (((k₂ : ℝ) - μ n) / σ n)
  set B := cdf (gaussianReal 0 1) (((k₁ : ℝ) - μ n) / σ n)
  set C := cdf (gaussianReal 0 1) x₂
  set D := cdf (gaussianReal 0 1) x₁
  have hsum := abs_sum_Ico_normalizedProb_sub_cdf_le hσ hllt
    (Int.add_le_add_right (Int.floor_mono huv) 1)
  have herr₁ := abs_cdf_floor_add_one_sub_le (μ n) hσ x₁
  have herr₂ := abs_cdf_floor_add_one_sub_le (μ n) hσ x₂
  have hkdiff : ((k₂ - k₁ : ℤ) : ℝ) ≤ (x₂ - x₁) * σ n + 1 := by
    dsimp [k₁, k₂]; push_cast
    linarith [Int.floor_le (μ n + x₂ * σ n), Int.lt_floor_add_one (μ n + x₁ * σ n)]
  have hmul : ((k₂ - k₁ : ℤ) : ℝ) * (δ / σ n) ≤ (x₂ - x₁) * δ + δ / σ n :=
    (mul_le_mul_of_nonneg_right hkdiff (div_nonneg hδ hσ.le)).trans_eq (by field_simp [hσ.ne'])
  have hsplit : S - (C - D) = ((S - (A - B)) + (A - C)) - (B - D) := by ring
  linarith [hsplit ▸ abs_sub ((S - (A - B)) + (A - C)) (B - D), abs_add_le (S - (A - B)) (A - C),
    show δ / σ n + 1 / σ n + 1 / σ n = (δ + 2) / σ n by ring]

private lemma abs_polyEmpiricalCdf_sub_cdf_lt_of_bounds {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    {n : ℕ} {M ε : ℝ} (ha : ∀ k ≤ n, 0 ≤ a n k)
    (hsum : ∑ j ∈ Finset.range (n + 1), a n j ≠ 0) (hσ : 0 < σ n)
    (hPhi_bot : cdf (gaussianReal 0 1) (-M) < ε / 8)
    (hPhi_top : 1 - cdf (gaussianReal 0 1) M < ε / 8)
    (hinc : ∀ x ∈ Set.Icc (-M) M,
      |(polyEmpiricalCdf a n (μ n + x * σ n) - polyEmpiricalCdf a n (μ n + (-M) * σ n)) -
        (cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (-M))| < ε / 4)
    (hM : 0 < M) (x : ℝ) :
    |polyEmpiricalCdf a n (μ n + x * σ n) - cdf (gaussianReal 0 1) x| < ε := by
  have hincM := hinc M ⟨by linarith, le_rfl⟩
  have hF_bot_lt : polyEmpiricalCdf a n (μ n + (-M) * σ n) < ε / 2 := by
    linarith [(abs_lt.mp hincM).1, polyEmpiricalCdf_le_one ha hsum (μ n + M * σ n)]
  have hF_top_gt : 1 - ε / 2 < polyEmpiricalCdf a n (μ n + M * σ n) := by
    linarith [(abs_lt.mp hincM).1, polyEmpiricalCdf_nonneg ha (μ n + (-M) * σ n)]
  rcases le_or_gt x (-M) with hx_bot | hx_mid
  · have h1 := monotone_polyEmpiricalCdf ha (by nlinarith : μ n + x * σ n ≤ μ n + (-M) * σ n)
    have h2 := monotone_cdf (gaussianReal 0 1) hx_bot
    exact abs_lt.mpr ⟨by linarith [polyEmpiricalCdf_nonneg ha (μ n + x * σ n)],
      by linarith [cdf_nonneg (gaussianReal 0 1) x]⟩
  · rcases le_or_gt x M with hx_le_M | hx_top
    · have hincx := abs_lt.mp (hinc x ⟨hx_mid.le, hx_le_M⟩)
      have hF_nn := polyEmpiricalCdf_nonneg ha (μ n + (-M) * σ n)
      exact abs_lt.mpr ⟨by linarith, by linarith [cdf_nonneg (gaussianReal 0 1) (-M)]⟩
    · have h1 := monotone_polyEmpiricalCdf ha (by nlinarith : μ n + M * σ n ≤ μ n + x * σ n)
      have h2 := monotone_cdf (gaussianReal 0 1) hx_top.le
      exact abs_lt.mpr ⟨by linarith [cdf_le_one (gaussianReal 0 1) x],
        by linarith [polyEmpiricalCdf_le_one ha hsum (μ n + x * σ n)]⟩

private lemma exists_cutoff_cdf_gaussianReal {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, cdf (gaussianReal 0 1) (-M) < ε / 8 ∧ 1 - cdf (gaussianReal 0 1) M < ε / 8 := by
  have h1 := (tendsto_order.mp ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
    tendsto_neg_atTop_atBot)).2 (ε / 8) (by positivity)
  have h2 : ∀ᶠ M : ℝ in atTop, 1 - cdf (gaussianReal 0 1) M < ε / 8 :=
    ((tendsto_order.mp (tendsto_cdf_atTop (gaussianReal 0 1))).1
      (1 - ε / 8) (by linarith)).mono fun _ hM ↦ by linarith
  obtain ⟨M, hMpos, hM1, hM2⟩ := ((eventually_gt_atTop (0 : ℝ)).and (h1.and h2)).exists
  exact ⟨M, hMpos, hM1, hM2⟩

/-- Under the local limit theorem with eventually nonnegative coefficients, eventually both
$\sigma_n > 0$ and the row sum $\sum_{j=0}^n a(n, j)$ is strictly positive. -/
theorem IsAsymptoticallyNormalLLT.eventually_pos {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (hllt : IsAsymptoticallyNormalLLT a μ σ) (ha : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k) :
    ∀ᶠ n in atTop, 0 < σ n ∧ 0 < ∑ j ∈ Finset.range (n + 1), a n j := by
  have h0 := (isAsymptoticallyNormalLLT_iff_forall_eps a μ σ).mp hllt
    (gaussianPDFReal 0 1 0) (gaussianPDFReal_pos 0 1 0 one_ne_zero)
  filter_upwards [ha, h0] with n han hn
  have hpos : 0 < σ n * normalizedProb a n ⌊μ n + 0 * σ n⌋ := by linarith [(abs_lt.mp (hn 0)).1]
  have hσ : 0 < σ n := pos_of_mul_pos_left hpos (normalizedProb_nonneg han _)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), a n j :=
    Finset.sum_nonneg fun j hj ↦ han j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  refine ⟨hσ, lt_of_le_of_ne hsum_nn fun hsum0 ↦ ?_⟩
  have hp0 : normalizedProb a n ⌊μ n + 0 * σ n⌋ = 0 := by rw [normalizedProb_def]; simp [← hsum0]
  nlinarith

private lemma gaussianPDFReal_zero_sub_le_two_mul_of_llt {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    {n : ℕ} {δ : ℝ} (hσ : 0 < σ n)
    (hllt : ∀ x : ℝ, |σ n * normalizedProb a n ⌊μ n + x * σ n⌋ - gaussianPDFReal 0 1 x| ≤ δ) :
    gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (1 / (2 * σ n)) ≤ 2 * δ := by
  set k := ⌊μ n⌋
  have hk_lo : (k : ℝ) ≤ μ n := Int.floor_le (μ n)
  have hk_hi : μ n < (k : ℝ) + 1 := Int.lt_floor_add_one (μ n)
  have hmem : ∀ s : ℝ, (k : ℝ) - μ n ≤ s → s ≤ (k : ℝ) + 1 - μ n →
      s / σ n ∈ Set.Icc (((k : ℝ) - μ n) / σ n) (((k : ℝ) + 1 - μ n) / σ n) := fun s h1 h2 ↦
    ⟨(div_le_div_iff_of_pos_right hσ).mpr h1, (div_le_div_iff_of_pos_right hσ).mpr h2⟩
  have h0_le := abs_mul_normalizedProb_sub_gaussianPDFReal_le_on_Icc hσ hllt k
    (by simpa [zero_div] using hmem 0 (by linarith) (by linarith))
  rcases le_total (μ n - (k : ℝ)) (1 / 2) with hhalf | hhalf
  · have ht_le := abs_mul_normalizedProb_sub_gaussianPDFReal_le_on_Icc hσ hllt k
      (hmem (1 / 2) (by linarith) (by linarith))
    rw [show (1 / 2 : ℝ) / σ n = 1 / (2 * σ n) by ring] at ht_le
    linarith [(abs_le.mp h0_le).1, (abs_le.mp ht_le).2]
  · have ht_le := abs_mul_normalizedProb_sub_gaussianPDFReal_le_on_Icc hσ hllt k
      (hmem (-(1 / 2)) (by linarith) (by linarith))
    rw [show (-(1 / 2) : ℝ) / σ n = -(1 / (2 * σ n)) by ring,
      TauCeti.Probability.gaussianPDFReal_zero_neg] at ht_le
    linarith [(abs_le.mp h0_le).1, (abs_le.mp ht_le).2]

/-- Under the local limit theorem with eventually nonnegative coefficients, the scale sequence
$\sigma_n$ tends to $+\infty$. -/
theorem IsAsymptoticallyNormalLLT.tendsto_atTop {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (hllt : IsAsymptoticallyNormalLLT a μ σ) (ha : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k) :
    Tendsto σ atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  set M := max b 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  set δ := (gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (1 / (2 * M))) / 3
  have hδ_pos : 0 < δ := by
    dsimp [δ]; linarith [gaussianPDFReal_zero_one_lt_zero (by positivity : 1 / (2 * M) ≠ 0)]
  filter_upwards [hllt.eventually_pos ha,
    (isAsymptoticallyNormalLLT_iff_forall_eps a μ σ).mp hllt δ hδ_pos] with n ⟨hσ, _⟩ hn
  refine (le_max_left b 1).trans (le_of_not_gt fun hσM ↦ ?_)
  have hdrop := gaussianPDFReal_zero_sub_le_two_mul_of_llt hσ fun x ↦ (hn x).le
  have hpdf_le := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
    (one_div_le_one_div_of_le (by positivity) (by linarith : 2 * σ n ≤ 2 * M))
  dsimp [δ] at hdrop hδ_pos
  linarith

/-- If a polynomial coefficient array $a(n, k)$ with eventually nonnegative coefficients
satisfies the local limit theorem, then it also satisfies the central limit theorem. -/
theorem IsAsymptoticallyNormalLLT.isAsymptoticallyNormalCLT {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (hllt : IsAsymptoticallyNormalLLT a μ σ) (ha : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k) :
    IsAsymptoticallyNormalCLT a μ σ := by
  have hpos := hllt.eventually_pos ha
  have hσ := hllt.tendsto_atTop ha
  rw [isAsymptoticallyNormalCLT_iff_forall_eps]
  rw [isAsymptoticallyNormalLLT_iff_forall_eps] at hllt
  intro ε hε
  obtain ⟨M, hM, hPhi_bot, hPhi_top⟩ := exists_cutoff_cdf_gaussianReal hε
  set δ := ε / (16 * (M + 1))
  have hδ : 0 < δ := by positivity
  have h2Mδ : 2 * M * δ ≤ ε / 8 := by
    dsimp [δ]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  filter_upwards [ha, hpos, hσ.eventually_gt_atTop (8 * (δ + 2) / ε),
    hllt δ hδ] with n hanonneg ⟨hσ_pos, hasum⟩ hσ_bound hllt_n x
  refine abs_polyEmpiricalCdf_sub_cdf_lt_of_bounds hanonneg hasum.ne' hσ_pos
    hPhi_bot hPhi_top (fun y hy ↦ ?_) hM x
  have hinc := abs_polyEmpiricalCdf_sub_cdf_sub_le hσ_pos hδ.le (fun t ↦ (hllt_n t).le) hy.1
  have hy_diff : (y - (-M)) * δ ≤ 2 * M * δ :=
    mul_le_mul_of_nonneg_right (by linarith [hy.2]) hδ.le
  have hσ_term : (δ + 2) / σ n < ε / 8 := by
    rw [div_lt_iff₀ hσ_pos]; linarith [(div_lt_iff₀ hε).mp hσ_bound]
  linarith

/-- If a polynomial coefficient array $a(n, k)$ with eventually nonnegative coefficients
satisfies the local limit theorem, then it is asymptotically normal by both central and local
limit theorems. -/
theorem IsAsymptoticallyNormalLLT.isAsymptoticallyNormal {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (hllt : IsAsymptoticallyNormalLLT a μ σ) (ha : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k) :
    IsAsymptoticallyNormal a μ σ :=
  (isAsymptoticallyNormal_iff a μ σ).mpr ⟨hllt.isAsymptoticallyNormalCLT ha, hllt⟩

/-- If a lower triangular matrix $a(n, k)$ with eventually nonnegative entries satisfies the
local limit theorem, then it is an asymptotically normal matrix. -/
theorem IsAsymptoticallyNormalLLT.isAsymptoticallyNormalMatrix {a : ℕ → ℕ → ℝ} {μ σ : ℕ → ℝ}
    (hllt : IsAsymptoticallyNormalLLT a μ σ) (htri : IsLowerTriangularMatrix a)
    (ha : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k) :
    IsAsymptoticallyNormalMatrix a μ σ :=
  (isAsymptoticallyNormalMatrix_iff a μ σ).mpr ⟨htri, hllt.isAsymptoticallyNormal ha⟩

end LLTImpliesCLT

section NonVacuity

/-- Satisfiability witness: Pascal's triangle is a lower triangular matrix. -/
lemma exists_isLowerTriangularMatrix : ∃ a : ℕ → ℕ → ℝ, IsLowerTriangularMatrix a :=
  ⟨fun n k ↦ (Nat.choose n k : ℝ), fun _ _ hnk ↦ by simp [Nat.choose_eq_zero_of_lt hnk]⟩

/-- Non-tautology witness: the constant all-ones array is not lower triangular. -/
lemma exists_not_isLowerTriangularMatrix : ∃ a : ℕ → ℕ → ℝ, ¬ IsLowerTriangularMatrix a :=
  ⟨fun _ _ ↦ 1, fun h ↦ by have h01 := h 0 1 (by omega); norm_num at h01⟩

/-- Non-tautology witness: the point-mass array at $k = 0$ does not satisfy
`ProbabilityTheory.IsAsymptoticallyNormalLLT`. -/
lemma exists_not_isAsymptoticallyNormalLLT :
    ∃ (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ), ¬ IsAsymptoticallyNormalLLT a μ σ := by
  refine ⟨fun _ k ↦ if k = 0 then 1 else 0, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  rw [isAsymptoticallyNormalLLT_iff_forall_eps]
  intro h
  have hpos : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
  obtain ⟨n, hn⟩ := (h _ hpos).exists
  have hle := hn 1
  have hp1 : normalizedProb (fun _ k ↦ if k = 0 then (1 : ℝ) else 0) n ⌊(0 : ℝ) + 1 * 1⌋ = 0 := by
    rw [show (⌊(0 : ℝ) + 1 * 1⌋ : ℤ) = (1 : ℕ) by norm_num, normalizedProb_natCast]; simp
  rw [hp1, mul_zero, zero_sub, abs_neg, abs_of_pos hpos] at hle
  exact lt_irrefl _ hle

/-- Non-tautology witness: the point-mass array at $k = 0$ does not satisfy
`ProbabilityTheory.IsAsymptoticallyNormalCLT`. -/
lemma exists_not_isAsymptoticallyNormalCLT :
    ∃ (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ), ¬ IsAsymptoticallyNormalCLT a μ σ := by
  refine ⟨fun _ k ↦ if k = 0 then 1 else 0, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  rw [isAsymptoticallyNormalCLT_iff_forall_eps]
  intro h
  obtain ⟨n, hn⟩ := (h (1 / 2) (by norm_num)).exists
  have hle := hn 0
  have hfilt : (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ 0 + 0 * 1) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, mul_one, add_zero,
      Nat.cast_nonpos]
    omega
  have hprob0 : normalizedProb (fun _ k ↦ if k = 0 then (1 : ℝ) else 0) n (0 : ℕ) = 1 := by
    rw [normalizedProb_natCast_of_le (Nat.zero_le n)]; simp
  rw [hfilt, Finset.sum_singleton, hprob0, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    at hle
  norm_num at hle

/-- Non-tautology witness: there exists a coefficient array not satisfying
`ProbabilityTheory.IsAsymptoticallyNormal`. -/
lemma exists_not_isAsymptoticallyNormal :
    ∃ (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ), ¬ IsAsymptoticallyNormal a μ σ :=
  let ⟨a, μ, σ, h⟩ := exists_not_isAsymptoticallyNormalLLT
  ⟨a, μ, σ, fun hn ↦ h hn.isAsymptoticallyNormalLLT⟩

/-- Non-tautology witness: there exists a coefficient array not satisfying
`ProbabilityTheory.IsAsymptoticallyNormalMatrix`. -/
lemma exists_not_isAsymptoticallyNormalMatrix :
    ∃ (a : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ), ¬ IsAsymptoticallyNormalMatrix a μ σ :=
  let ⟨a, μ, σ, h⟩ := exists_not_isAsymptoticallyNormal
  ⟨a, μ, σ, fun hmat ↦ h hmat.isAsymptoticallyNormal⟩

end NonVacuity

end ProbabilityTheory
