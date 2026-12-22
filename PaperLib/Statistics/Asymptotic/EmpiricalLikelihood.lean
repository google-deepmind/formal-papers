module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# One-Dimensional Empirical Likelihood and Wilks' Theorem

This module formalizes Owen's (1988, 1990) one-dimensional empirical likelihood method for a finite
tuple of real estimating-equation or pseudo-value observations `v : ι → ℝ`:

1. **Simplex likelihood maximum at uniform weights**:
   for any nonnegative weight vector `p : ι → ℝ` on a nonempty finite index type `ι` with
   `∑ i, p i = 1`, the scaled product satisfies `∏ i, (Fintype.card ι : ℝ) * p i ≤ 1`
   (`ProbabilityTheory.prod_card_mul_le_one_of_sum_eq_one`), equivalently
   `∏ i, p i ≤ (Fintype.card ι : ℝ)⁻¹ ^ Fintype.card ι`
   (`ProbabilityTheory.prod_le_inv_card_pow_of_sum_eq_one`), attained at the uniform weights
   `p i = (Fintype.card ι : ℝ)⁻¹` (`ProbabilityTheory.prod_uniform_eq_inv_card_pow`).
2. **Empirical likelihood moments, dual score, Gibbs optimality, and multiplier uniqueness**:
   empirical first and second moments `ProbabilityTheory.empLikMean` and
   `ProbabilityTheory.empLikSecondMoment`, the dual score function
   `ProbabilityTheory.empLikScore`, dual weights `ProbabilityTheory.empLikWeight`, and the dual
   multiplier predicate `ProbabilityTheory.IsEmpLikMultiplier`. Whenever `t` is an empirical
   likelihood multiplier, the dual weights are strictly positive, sum to `1`, satisfy the moment
   constraint `∑ i, empLikWeight v t i * v i = 0`, globally maximize
   `∏ i, (Fintype.card ι : ℝ) * p i` over all probability weights `p` satisfying
   `∑ i, p i * v i = 0` (`ProbabilityTheory.IsEmpLikMultiplier.prod_card_mul_le`), and are unique
   whenever `0 < empLikSecondMoment v`
   (`ProbabilityTheory.IsEmpLikMultiplier.eq_of_empLikSecondMoment_pos`).
3. **Quantitative multiplier existence and deterministic Taylor remainder bound**:
   under `0 < empLikSecondMoment v`, `∀ i, |v i| ≤ M`, and
   `M * |empLikMean v| ≤ empLikSecondMoment v / 4`, a unique dual multiplier `t` exists with
   `|t| ≤ 2 * |empLikMean v| / empLikSecondMoment v`, `∀ i, |t * v i| ≤ 1 / 2`, and
   `|t - empLikMean v / empLikSecondMoment v| ≤
     8 * M * (empLikMean v) ^ 2 / (empLikSecondMoment v) ^ 2`
   (`ProbabilityTheory.exists_isEmpLikMultiplier_of_bound`), yielding an explicit bound on the
   deviation `|empLikWilksStat v - empLikSelfNormSq v|` between the empirical likelihood Wilks
   statistic and the self-normalized squared `t`-statistic
   (`ProbabilityTheory.abs_empLikWilksStat_sub_empLikSelfNormSq_le`).
4. **Asymptotic $\chi^2_1$ Wilks limit theorem for pseudo-value arrays**:
   for any triangular array `V : (n : ℕ) → Ω n → Fin (n + 1) → ℝ` whose scaled sample mean
   `√(n + 1) * empLikMean (V n ω)` converges in distribution to `gaussianReal 0 ⟨σSq, _⟩`
   (`0 < σSq`), whose empirical second moment `empLikSecondMoment (V n ω)` converges in probability
   to `σSq`, and whose maximum `max_i |V n ω i| / √(n + 1)` vanishes in probability, the
   self-normalized square `empLikSelfNormSq (V n ω)` converges in distribution to
   `chiSquaredMeasure 1` (`ProbabilityTheory.tendstoInDistribution_empLikSelfNormSq`), the Taylor
   remainder `|empLikWilksStat (V n ω) - empLikSelfNormSq (V n ω)|` vanishes in probability
   (`ProbabilityTheory.tendsto_measureReal_abs_empLikWilksStat_sub_empLikSelfNormSq_ge`), and the
   empirical likelihood Wilks statistic `empLikWilksStat (V n ω)` converges in distribution to
   `chiSquaredMeasure 1` (`ProbabilityTheory.tendstoInDistribution_empLikWilksStat`).

## Main declarations

* `ProbabilityTheory.prod_card_mul_le_one_of_sum_eq_one`,
  `ProbabilityTheory.prod_le_inv_card_pow_of_sum_eq_one`,
  `ProbabilityTheory.prod_uniform_eq_inv_card_pow`
* `ProbabilityTheory.empLikMean`, `ProbabilityTheory.empLikSecondMoment`,
  `ProbabilityTheory.empLikScore`, `ProbabilityTheory.empLikWeight`,
  `ProbabilityTheory.IsEmpLikMultiplier`
* `ProbabilityTheory.IsEmpLikMultiplier.empLikWeight_pos`,
  `ProbabilityTheory.IsEmpLikMultiplier.sum_empLikWeight_eq_one`,
  `ProbabilityTheory.IsEmpLikMultiplier.sum_empLikWeight_mul_eq_zero`,
  `ProbabilityTheory.IsEmpLikMultiplier.prod_card_mul_le`,
  `ProbabilityTheory.IsEmpLikMultiplier.eq_of_empLikSecondMoment_pos`
* `ProbabilityTheory.exists_isEmpLikMultiplier_of_bound`,
  `ProbabilityTheory.empLikLambda`, `ProbabilityTheory.empLikLogRatio`,
  `ProbabilityTheory.empLikRatio`, `ProbabilityTheory.empLikWilksStat`,
  `ProbabilityTheory.empLikSelfNormSq`,
  `ProbabilityTheory.abs_empLikWilksStat_sub_empLikSelfNormSq_le`
* `ProbabilityTheory.tendstoInDistribution_empLikSelfNormSq`,
  `ProbabilityTheory.tendsto_measureReal_abs_empLikWilksStat_sub_empLikSelfNormSq_ge`,
  `ProbabilityTheory.tendstoInDistribution_empLikWilksStat`
* `ProbabilityTheory.empLikWilksStat_pair_neg_one_one`,
  `ProbabilityTheory.exists_isEmpLikMultiplier_pair_neg_one_three`

## References

* A. B. Owen, *Empirical likelihood ratio confidence intervals for a single functional*,
  Biometrika 75 (1988), 237–249.
* A. B. Owen, *Empirical likelihood ratio confidence regions*, Ann. Statist. 18 (1990), 90–120.
* Anjana S, Sudheesh Kattumannil, *Jackknife empirical likelihood ratio test for log symmetric
  distribution using probability weighted moments*, arXiv:2410.04082 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Simplex Likelihood Maximum at Uniform Weights -/

/-- For any nonnegative weights `p : ι → ℝ` on a finite index type `ι` summing to `1`,
the uniform-rescaled product satisfies `∏ i, (Fintype.card ι : ℝ) * p i ≤ 1`. -/
theorem prod_card_mul_le_one_of_sum_eq_one {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∏ i : ι, (Fintype.card ι : ℝ) * p i ≤ 1 := by
  calc
    ∏ i : ι, (Fintype.card ι : ℝ) * p i
        ≤ ∏ i : ι, Real.exp ((Fintype.card ι : ℝ) * p i - 1) :=
      Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (hp i))
        fun i _ ↦ by linarith [Real.add_one_le_exp ((Fintype.card ι : ℝ) * p i - 1)]
    _ = Real.exp (∑ i : ι, ((Fintype.card ι : ℝ) * p i - 1)) := (Real.exp_sum _ _).symm
    _ = 1 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, sub_self, Real.exp_zero]

/-- On the probability simplex `{p : ι → ℝ | ∀ i, 0 ≤ p i ∧ ∑ i, p i = 1}` over a nonempty finite
type `ι`, the multinomial likelihood `∏ i, p i` is bounded above by `(Fintype.card ι)⁻¹ ^ card ι`.
-/
theorem prod_le_inv_card_pow_of_sum_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∏ i : ι, p i ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ ^ Fintype.card ι := by
  have h1 := prod_card_mul_le_one_of_sum_eq_one hp hsum
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at h1
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : (0 : ℝ) ≤ ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι :=
    pow_nonneg (inv_nonneg.mpr hc.le) _
  calc
    ∏ i : ι, p i
        = ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι *
            ((Fintype.card ι : ℝ) ^ Fintype.card ι * ∏ i : ι, p i) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    _ ≤ ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι * 1 :=
      mul_le_mul_of_nonneg_left h1 hpow
    _ = ((Fintype.card ι : ℕ) : ℝ)⁻¹ ^ Fintype.card ι := mul_one _

/-- Uniform weights `p i = (Fintype.card ι)⁻¹` on a nonempty finite index type `ι` sum to `1` and
attain the simplex product maximum `(Fintype.card ι)⁻¹ ^ Fintype.card ι`. -/
theorem prod_uniform_eq_inv_card_pow (ι : Type*) [Fintype ι] [Nonempty ι] :
    (∑ _i : ι, ((Fintype.card ι : ℕ) : ℝ)⁻¹ = 1) ∧
      (∏ _i : ι, ((Fintype.card ι : ℕ) : ℝ)⁻¹ =
        ((Fintype.card ι : ℕ) : ℝ)⁻¹ ^ Fintype.card ι) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · rw [Finset.prod_const, Finset.card_univ]

/-! ### Empirical Likelihood Moments, Dual Score, Weights, and Multiplier -/

/-- Empirical mean `n⁻¹ * ∑ i, v i` of a finite observation tuple `v : ι → ℝ`. -/
def empLikMean {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, v i

theorem empLikMean_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    empLikMean v = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, v i := by
  rfl

/-- Empirical second moment `n⁻¹ * ∑ i, (v i) ^ 2` of a finite observation tuple `v : ι → ℝ`. -/
def empLikSecondMoment {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, (v i) ^ 2

theorem empLikSecondMoment_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    empLikSecondMoment v = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, (v i) ^ 2 := by
  rfl

/-- The empirical second moment `empLikSecondMoment v` is always nonnegative. -/
theorem empLikSecondMoment_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ empLikSecondMoment v :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))

/-- Empirical likelihood dual score function `g(t) = n⁻¹ * ∑ i, v i / (1 + t * v i)`. -/
def empLikScore {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, v i / (1 + t * v i)

theorem empLikScore_def {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) :
    empLikScore v t = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, v i / (1 + t * v i) := by
  rfl

@[simp]
theorem empLikScore_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    empLikScore v 0 = empLikMean v := by
  simp [empLikScore_def, empLikMean_def]

/-- Empirical likelihood dual weight `p_i(t) = (n * (1 + t * v i))⁻¹`. -/
def empLikWeight {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (((Fintype.card ι : ℕ) : ℝ) * (1 + t * v i))⁻¹

theorem empLikWeight_def {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) :
    empLikWeight v t = fun i ↦ (((Fintype.card ι : ℕ) : ℝ) * (1 + t * v i))⁻¹ := by
  rfl

@[simp]
theorem empLikWeight_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) (i : ι) :
    empLikWeight v t i = (((Fintype.card ι : ℕ) : ℝ) * (1 + t * v i))⁻¹ := by
  rfl

/-- A real number `t` is an empirical likelihood Lagrange multiplier for `v : ι → ℝ` if all dual
denominators `1 + t * v i` are strictly positive and the dual score vanishes
(`empLikScore v t = 0`). -/
def IsEmpLikMultiplier {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) : Prop :=
  (∀ i : ι, 0 < 1 + t * v i) ∧ empLikScore v t = 0

theorem isEmpLikMultiplier_def {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) :
    IsEmpLikMultiplier v t = ((∀ i : ι, 0 < 1 + t * v i) ∧ empLikScore v t = 0) := by
  rfl

@[simp]
theorem isEmpLikMultiplier_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) :
    IsEmpLikMultiplier v t ↔ (∀ i : ι, 0 < 1 + t * v i) ∧ empLikScore v t = 0 :=
  Iff.rfl

/-- If `empLikMean v = 0`, then `t = 0` is an empirical likelihood Lagrange multiplier for `v`. -/
theorem isEmpLikMultiplier_zero_of_empLikMean_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (h : empLikMean v = 0) : IsEmpLikMultiplier v 0 := by
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  rw [empLikScore_zero, h]

/-- When `t` is an empirical likelihood multiplier on a nonempty finite index type `ι`, every dual
weight `empLikWeight v t i` is strictly positive. -/
theorem IsEmpLikMultiplier.empLikWeight_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} {t : ℝ} (ht : IsEmpLikMultiplier v t) (i : ι) :
    0 < empLikWeight v t i := by
  rw [empLikWeight_apply]
  exact inv_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (ht.1 i))

/-- When `t` is an empirical likelihood multiplier on a nonempty finite index type `ι`, the dual
weights `empLikWeight v t i` sum to `1`. -/
theorem IsEmpLikMultiplier.sum_empLikWeight_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} {t : ℝ} (ht : IsEmpLikMultiplier v t) :
    ∑ i : ι, empLikWeight v t i = 1 := by
  have hc : ((Fintype.card ι : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpoint (i : ι) :
      empLikWeight v t i =
        ((Fintype.card ι : ℕ) : ℝ)⁻¹ -
          t * (((Fintype.card ι : ℕ) : ℝ)⁻¹ * (v i / (1 + t * v i))) := by
    rw [empLikWeight_apply, mul_inv]
    have hpos : 1 + t * v i ≠ 0 := (ht.1 i).ne'
    field_simp [hc, hpos]
    ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, ← empLikScore_def, ht.2, mul_zero,
    sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- When `t` is an empirical likelihood multiplier, the dual weights satisfy the estimating-equation
constraint `∑ i, empLikWeight v t i * v i = 0`. -/
theorem IsEmpLikMultiplier.sum_empLikWeight_mul_eq_zero {ι : Type*} [Fintype ι]
    {v : ι → ℝ} {t : ℝ} (ht : IsEmpLikMultiplier v t) :
    ∑ i : ι, empLikWeight v t i * v i = 0 := by
  have hpoint (i : ι) :
      empLikWeight v t i * v i = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * (v i / (1 + t * v i)) := by
    rw [empLikWeight_apply, mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hpoint, ← Finset.mul_sum, ← empLikScore_def, ht.2]

/-- **Gibbs global optimality of the empirical likelihood dual weights**: if `t` is an empirical
likelihood multiplier for `v`, then `empLikWeight v t` maximizes `∏ i, (Fintype.card ι : ℝ) * p i`
over all nonnegative weights `p : ι → ℝ` satisfying `∑ i, p i = 1` and `∑ i, p i * v i = 0`. -/
theorem IsEmpLikMultiplier.prod_card_mul_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} {t : ℝ} (ht : IsEmpLikMultiplier v t) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hconstraint : ∑ i, p i * v i = 0) :
    ∏ i : ι, (Fintype.card ι : ℝ) * p i ≤
      ∏ i : ι, (Fintype.card ι : ℝ) * empLikWeight v t i := by
  have hc : ((Fintype.card ι : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let q : ι → ℝ := fun i ↦ p i * (1 + t * v i)
  have hq_nonneg (i : ι) : 0 ≤ q i := mul_nonneg (hp i) (ht.1 i).le
  have hq_sum : ∑ i : ι, q i = 1 := by
    have hq_eq (i : ι) : q i = p i + t * (p i * v i) := by dsimp [q]; ring
    simp_rw [hq_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hconstraint, mul_zero,
      add_zero]
  have hprod_q := prod_card_mul_le_one_of_sum_eq_one hq_nonneg hq_sum
  have hprod_split :
      (∏ i : ι, (Fintype.card ι : ℝ) * q i) =
        (∏ i : ι, (Fintype.card ι : ℝ) * p i) * ∏ i : ι, (1 + t * v i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [q]; ring
  rw [hprod_split] at hprod_q
  have hden_pos : 0 < ∏ i : ι, (1 + t * v i) :=
    Finset.prod_pos fun i _ ↦ ht.1 i
  have hw_eq :
      (∏ i : ι, (Fintype.card ι : ℝ) * empLikWeight v t i) = (∏ i : ι, (1 + t * v i))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [empLikWeight_apply, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hw_eq]
  calc
    ∏ i : ι, (Fintype.card ι : ℝ) * p i
        = ((∏ i : ι, (Fintype.card ι : ℝ) * p i) * ∏ i : ι, (1 + t * v i)) *
            (∏ i : ι, (1 + t * v i))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hden_pos.ne', mul_one]
    _ ≤ 1 * (∏ i : ι, (1 + t * v i))⁻¹ :=
      mul_le_mul_of_nonneg_right hprod_q (inv_nonneg.mpr hden_pos.le)
    _ = (∏ i : ι, (1 + t * v i))⁻¹ := one_mul _

private lemma empLikScore_sub_empLikScore {ι : Type*} [Fintype ι] {v : ι → ℝ} {t₁ t₂ : ℝ}
    (h₁ : ∀ i : ι, 0 < 1 + t₁ * v i) (h₂ : ∀ i : ι, 0 < 1 + t₂ * v i) :
    empLikScore v t₁ - empLikScore v t₂ =
      (t₂ - t₁) * (((Fintype.card ι : ℕ) : ℝ)⁻¹ *
        ∑ i : ι, (v i) ^ 2 / ((1 + t₁ * v i) * (1 + t₂ * v i))) := by
  have hsum :
      ∑ i : ι, (v i / (1 + t₁ * v i) - v i / (1 + t₂ * v i)) =
        (t₂ - t₁) * ∑ i : ι, (v i) ^ 2 / ((1 + t₁ * v i) * (1 + t₂ * v i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1i : 1 + t₁ * v i ≠ 0 := (h₁ i).ne'
    have h2i : 1 + t₂ * v i ≠ 0 := (h₂ i).ne'
    rw [div_sub_div _ _ h1i h2i, mul_div_assoc']
    congr 1
    ring
  rw [empLikScore_def, empLikScore_def, ← mul_sub, ← Finset.sum_sub_distrib, hsum]
  ring

private lemma empLikScore_diff_factor_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} {t₁ t₂ : ℝ}
    (h₁ : ∀ i : ι, 0 < 1 + t₁ * v i) (h₂ : ∀ i : ι, 0 < 1 + t₂ * v i)
    (hS : 0 < empLikSecondMoment v) :
    0 < ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
      ∑ i : ι, (v i) ^ 2 / ((1 + t₁ * v i) * (1 + t₂ * v i)) := by
  rw [empLikSecondMoment_def] at hS
  have hc_pos : 0 < ((Fintype.card ι : ℕ) : ℝ)⁻¹ :=
    pos_of_mul_pos_left hS (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))
  have hsum_pos : 0 < ∑ i : ι, (v i) ^ 2 :=
    pos_of_mul_pos_right hS hc_pos.le
  have hex : ∃ i₀ : ι, 0 < (v i₀) ^ 2 := by
    by_contra! hall
    have hzero : ∑ i : ι, (v i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (sq_nonneg (v i))
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  refine mul_pos hc_pos (Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩)
  · exact div_nonneg (sq_nonneg (v i)) (mul_pos (h₁ i) (h₂ i)).le
  · exact div_pos hi₀ (mul_pos (h₁ i₀) (h₂ i₀))

/-- When `0 < empLikSecondMoment v`, the empirical likelihood Lagrange multiplier is unique. -/
theorem IsEmpLikMultiplier.eq_of_empLikSecondMoment_pos {ι : Type*} [Fintype ι]
    {v : ι → ℝ} {t₁ t₂ : ℝ} (ht₁ : IsEmpLikMultiplier v t₁) (ht₂ : IsEmpLikMultiplier v t₂)
    (hS : 0 < empLikSecondMoment v) : t₁ = t₂ := by
  have hdiff := empLikScore_sub_empLikScore ht₁.1 ht₂.1
  rw [ht₁.2, ht₂.2, sub_self] at hdiff
  have hfac := empLikScore_diff_factor_pos ht₁.1 ht₂.1 hS
  have hsub : t₂ - t₁ = 0 := by
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · exact h
    · exact absurd h hfac.ne'
  linarith

/-! ### Quantitative Multiplier Existence, Totalized Wilks Statistic, and Taylor Bound -/

private lemma empLikScore_eq_mean_sub {ι : Type*} [Fintype ι] {v : ι → ℝ} {t : ℝ}
    (ht : ∀ i : ι, 0 < 1 + t * v i) :
    empLikScore v t =
      empLikMean v - t * (((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, (v i) ^ 2 / (1 + t * v i)) := by
  have hpoint (i : ι) : v i / (1 + t * v i) = v i - t * ((v i) ^ 2 / (1 + t * v i)) := by
    have hi : 1 + t * v i ≠ 0 := (ht i).ne'
    rw [mul_div_assoc', sub_div' hi]
    congr 1
    ring
  rw [empLikScore_def, empLikMean_def]
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma empLikScore_eq_quadratic_expansion {ι : Type*} [Fintype ι] {v : ι → ℝ} {t : ℝ}
    (ht : ∀ i : ι, 0 < 1 + t * v i) :
    empLikScore v t =
      empLikMean v - t * empLikSecondMoment v +
        t ^ 2 * (((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, (v i) ^ 3 / (1 + t * v i)) := by
  rw [empLikScore_def, empLikMean_def, empLikSecondMoment_def]
  have hpoint (i : ι) :
      v i / (1 + t * v i) =
        v i - t * (v i) ^ 2 + t ^ 2 * ((v i) ^ 3 / (1 + t * v i)) := by
    have hi : 1 + t * v i ≠ 0 := (ht i).ne'
    rw [mul_div_assoc', add_div' _ _ _ hi]
    congr 1
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **Quantitative existence and first-order linearization of the empirical likelihood multiplier**:
if `0 < empLikSecondMoment v`, `∀ i, |v i| ≤ M`, and
`M * |empLikMean v| ≤ empLikSecondMoment v / 4`, then there exists an empirical likelihood
multiplier `t` satisfying `|t| ≤ 2 * |empLikMean v| / empLikSecondMoment v`,
`∀ i, |t * v i| ≤ 1 / 2`, and
`|t - empLikMean v / empLikSecondMoment v| ≤
  8 * M * (empLikMean v) ^ 2 / (empLikSecondMoment v) ^ 2`. -/
theorem exists_isEmpLikMultiplier_of_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} {M : ℝ} (hS : 0 < empLikSecondMoment v) (hM : ∀ i : ι, |v i| ≤ M)
    (hbound : M * |empLikMean v| ≤ empLikSecondMoment v / 4) :
    ∃ t : ℝ, IsEmpLikMultiplier v t ∧
      |t| ≤ 2 * |empLikMean v| / empLikSecondMoment v ∧
      (∀ i : ι, |t * v i| ≤ 1 / 2) ∧
      |t - empLikMean v / empLikSecondMoment v| ≤
        8 * M * (empLikMean v) ^ 2 / (empLikSecondMoment v) ^ 2 := by
  let μ : ℝ := empLikMean v
  let S : ℝ := empLikSecondMoment v
  have hS_pos : 0 < S := hS
  have hS_ne : S ≠ 0 := hS_pos.ne'
  let Λ : ℝ := 2 * |μ| / S
  have hM_nonneg : 0 ≤ M := (abs_nonneg (v (Classical.arbitrary ι))).trans (hM _)
  have hΛ_nonneg : 0 ≤ Λ := div_nonneg (mul_nonneg zero_le_two (abs_nonneg μ)) hS_pos.le
  have htv_le {t : ℝ} (ht : |t| ≤ Λ) (i : ι) : |t * v i| ≤ 1 / 2 := by
    rw [abs_mul]
    calc
      |t| * |v i| ≤ Λ * M := mul_le_mul ht (hM i) (abs_nonneg _) hΛ_nonneg
      _ = 2 * (M * |μ|) / S := by dsimp [Λ]; ring
      _ ≤ 2 * (S / 4) / S :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound zero_le_two) hS_pos.le
      _ = 1 / 2 := by field_simp [hS_ne]; ring
  have hden_bounds {t : ℝ} (ht : |t| ≤ Λ) (i : ι) :
      1 / 2 ≤ 1 + t * v i ∧ 1 + t * v i ≤ 3 / 2 := by
    have h1 := (abs_le.mp (htv_le ht i)).1
    have h2 := (abs_le.mp (htv_le ht i)).2
    constructor <;> linarith
  have hpos_on {t : ℝ} (ht : |t| ≤ Λ) (i : ι) : 0 < 1 + t * v i :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hden_bounds ht i).1
  have hquad_lower {t : ℝ} (ht : |t| ≤ Λ) :
      2 / 3 * S ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, (v i) ^ 2 / (1 + t * v i) := by
    rw [show 2 / 3 * S = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, 2 / 3 * (v i) ^ 2 by
      dsimp [S, empLikSecondMoment]; rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hpos := hpos_on ht i
    have hhi := (hden_bounds ht i).2
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg (v i)]
  have hcont : ContinuousOn (empLikScore v) (Set.Icc (-Λ) Λ) := by
    unfold empLikScore
    refine continuousOn_const.mul ?_
    classical
    refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun i s hi hs ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact (continuousOn_const.div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ (hpos_on (abs_le.mpr ht) i).ne').add hs
  have hΛS : Λ * (2 / 3 * S) = 4 / 3 * |μ| := by
    dsimp [Λ]; field_simp [hS_ne]; ring
  have h_at_pos : empLikScore v Λ ≤ 0 := by
    have habs : |Λ| ≤ Λ := by rw [abs_of_nonneg hΛ_nonneg]
    rw [empLikScore_eq_mean_sub (hpos_on habs)]
    have hmul : Λ * (2 / 3 * S) ≤ Λ * (((Fintype.card ι : ℕ) : ℝ)⁻¹ *
        ∑ i : ι, (v i) ^ 2 / (1 + Λ * v i)) :=
      mul_le_mul_of_nonneg_left (hquad_lower habs) hΛ_nonneg
    have hμ : empLikMean v ≤ |μ| := le_abs_self μ
    linarith [abs_nonneg μ]
  have h_at_neg : 0 ≤ empLikScore v (-Λ) := by
    have habs : |-Λ| ≤ Λ := by rw [abs_neg, abs_of_nonneg hΛ_nonneg]
    rw [empLikScore_eq_mean_sub (hpos_on habs)]
    have hmul : Λ * (2 / 3 * S) ≤ Λ * (((Fintype.card ι : ℕ) : ℝ)⁻¹ *
        ∑ i : ι, (v i) ^ 2 / (1 + -Λ * v i)) :=
      mul_le_mul_of_nonneg_left (hquad_lower habs) hΛ_nonneg
    have hμ : -|μ| ≤ empLikMean v := neg_abs_le μ
    linarith [abs_nonneg μ]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (empLikScore v Λ) (empLikScore v (-Λ)) :=
    ⟨h_at_pos, h_at_neg⟩
  obtain ⟨t, ht_mem, ht_score⟩ :=
    intermediate_value_Icc' (neg_le_self hΛ_nonneg) hcont h0_mem
  have ht_abs : |t| ≤ Λ := abs_le.mpr ht_mem
  have ht_mult : IsEmpLikMultiplier v t := ⟨hpos_on ht_abs, ht_score⟩
  refine ⟨t, ht_mult, ht_abs, htv_le ht_abs, ?_⟩
  have hexp := empLikScore_eq_quadratic_expansion ht_mult.1
  rw [ht_score] at hexp
  let R3 : ℝ := ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, (v i) ^ 3 / (1 + t * v i)
  have ht_diff_eq : t - μ / S = t ^ 2 / S * R3 := by
    have hlin : t * S - μ = t ^ 2 * R3 := by
      change 0 = μ - t * S + t ^ 2 * R3 at hexp
      linarith
    calc
      t - μ / S = (t * S - μ) / S := by field_simp [hS_ne]
      _ = t ^ 2 / S * R3 := by rw [hlin, mul_div_right_comm]
  have hR3_le : |R3| ≤ 2 * M * S := by
    dsimp [R3]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      show 2 * M * S = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, 2 * M * (v i) ^ 2 by
        dsimp [S, empLikSecondMoment]; rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hlow := (hden_bounds ht_abs i).1
    have hpos := hpos_on ht_abs i
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos,
      show (v i) ^ 3 = v i * (v i) ^ 2 by ring, abs_mul, abs_sq]
    calc
      |v i| * (v i) ^ 2 ≤ M * (v i) ^ 2 :=
        mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
      _ = 2 * M * (v i) ^ 2 * (1 / 2) := by ring
      _ ≤ 2 * M * (v i) ^ 2 * (1 + t * v i) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
  change |t - μ / S| ≤ 8 * M * μ ^ 2 / S ^ 2
  rw [ht_diff_eq, abs_mul, abs_div, abs_sq, abs_of_pos hS_pos]
  calc
    t ^ 2 / S * |R3| ≤ t ^ 2 / S * (2 * M * S) :=
      mul_le_mul_of_nonneg_left hR3_le (div_nonneg (sq_nonneg t) hS_pos.le)
    _ = 2 * M * |t| ^ 2 := by
      rw [sq_abs]; field_simp [hS_ne]
    _ ≤ 2 * M * Λ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg t) ht_abs 2) (mul_nonneg zero_le_two hM_nonneg)
    _ = 8 * M * μ ^ 2 / S ^ 2 := by
      dsimp [Λ]; rw [div_pow, mul_pow, sq_abs]; ring

/-- Totalized empirical likelihood Lagrange multiplier `λ(v)`, defined via the supremum of rational
parameters `q` with positive dual denominators `1 + q * v i > 0` and nonnegative score
`0 ≤ empLikScore v q` (and `0` when `empLikSecondMoment v = 0`). Whenever `0 < empLikSecondMoment v`
and an empirical likelihood multiplier `t` exists, `empLikLambda v = t`
(`IsEmpLikMultiplier.empLikLambda_eq`). -/
def empLikLambda {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  if empLikSecondMoment v = 0 then 0
  else (⨆ q : ℚ, if (∀ i : ι, 0 < 1 + (q : ℝ) * v i) ∧ 0 ≤ empLikScore v (q : ℝ)
    then ((q : ℝ) : EReal) else ⊥).toReal

theorem empLikLambda_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    empLikLambda v =
      if empLikSecondMoment v = 0 then 0
      else (⨆ q : ℚ, if (∀ i : ι, 0 < 1 + (q : ℝ) * v i) ∧ 0 ≤ empLikScore v (q : ℝ)
        then ((q : ℝ) : EReal) else ⊥).toReal := by
  rfl

/-- Whenever `0 < empLikSecondMoment v` and `IsEmpLikMultiplier v t`, the totalized multiplier
`empLikLambda v` equals `t`. -/
theorem IsEmpLikMultiplier.empLikLambda_eq {ι : Type*} [Fintype ι] {v : ι → ℝ} {t : ℝ}
    (ht : IsEmpLikMultiplier v t) (hS : 0 < empLikSecondMoment v) :
    empLikLambda v = t := by
  rw [empLikLambda_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hS.ne']
  let L : EReal := ⨆ q : ℚ, if (∀ i : ι, 0 < 1 + (q : ℝ) * v i) ∧ 0 ≤ empLikScore v (q : ℝ)
    then ((q : ℝ) : EReal) else ⊥
  change L.toReal = t
  have hle : L ≤ (t : EReal) := by
    refine iSup_le fun q ↦ ?_
    split_ifs with hq
    · refine EReal.coe_le_coe_iff.mpr ?_
      by_contra! hlt
      have hdiff := empLikScore_sub_empLikScore ht.1 hq.1
      have hfac := empLikScore_diff_factor_pos ht.1 hq.1 hS
      have hpos : 0 < ((q : ℝ) - t) * (((Fintype.card ι : ℕ) : ℝ)⁻¹ *
          ∑ i : ι, (v i) ^ 2 / ((1 + t * v i) * (1 + (q : ℝ) * v i))) :=
        mul_pos (sub_pos.mpr hlt) hfac
      linarith [ht.2, hq.2]
    · exact bot_le
  have hopen : IsOpen {u : ℝ | ∀ i : ι, 0 < 1 + u * v i} := by
    rw [show {u : ℝ | ∀ i : ι, 0 < 1 + u * v i} =
        ⋂ i : ι, {u : ℝ | 0 < 1 + u * v i} by ext u; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen t ht.1
  have h_forall_lt (x : ℝ) (hx : x < t) : (x : EReal) ≤ L := by
    have hmax_lt : max x (t - δ / 2) < t := max_lt hx (by linarith)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hmax_lt
    have hq_pos : ∀ i : ι, 0 < 1 + (q : ℝ) * v i := by
      refine hδ_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right x (t - δ / 2)]
    have hq_score : 0 ≤ empLikScore v (q : ℝ) := by
      have hdiff := empLikScore_sub_empLikScore hq_pos ht.1
      have hfac := empLikScore_diff_factor_pos hq_pos ht.1 hS
      have hpos : 0 ≤ (t - (q : ℝ)) * (((Fintype.card ι : ℕ) : ℝ)⁻¹ *
          ∑ i : ι, (v i) ^ 2 / ((1 + (q : ℝ) * v i) * (1 + t * v i))) :=
        mul_nonneg (sub_nonneg.mpr hq_lt.le) hfac.le
      linarith [ht.2]
    calc
      (x : EReal) ≤ ((q : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr ((le_max_left x (t - δ / 2)).trans_lt hq_gt).le
      _ ≤ L := by
        refine le_iSup_of_le q ?_
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hq_pos, hq_score⟩ hnot]
  have hne_bot : L ≠ ⊥ := by
    intro hbot
    have h1 := h_forall_lt (t - 1) (by linarith)
    rw [hbot] at h1
    exact not_le_of_gt (EReal.bot_lt_coe (t - 1)) h1
  have hne_top : L ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top t))
  have hcoe : (L.toReal : EReal) = L := EReal.coe_toReal hne_top hne_bot
  have htoReal_le : L.toReal ≤ t := EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hle)
  have htoReal_ge : t ≤ L.toReal := by
    by_contra! hlt
    have hmid : (L.toReal + t) / 2 < t := by linarith
    have h1 : (L.toReal + t) / 2 ≤ L.toReal :=
      EReal.coe_le_coe_iff.mp (hcoe.symm ▸ h_forall_lt ((L.toReal + t) / 2) hmid)
    linarith
  exact le_antisymm htoReal_le htoReal_ge

/-- Whenever `0 < empLikSecondMoment v` and an empirical likelihood multiplier exists,
`empLikLambda v` is itself the unique empirical likelihood multiplier for `v`. -/
theorem isEmpLikMultiplier_empLikLambda {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hS : 0 < empLikSecondMoment v) (h : ∃ t : ℝ, IsEmpLikMultiplier v t) :
    IsEmpLikMultiplier v (empLikLambda v) := by
  rcases h with ⟨t, ht⟩
  rwa [ht.empLikLambda_eq hS]

/-- If `empLikMean v = 0`, then `empLikLambda v = 0`. -/
@[simp]
theorem empLikLambda_of_empLikMean_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (h : empLikMean v = 0) : empLikLambda v = 0 := by
  by_cases hS : empLikSecondMoment v = 0
  · rw [empLikLambda_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hS hnot]
  · exact (isEmpLikMultiplier_zero_of_empLikMean_eq_zero h).empLikLambda_eq
      (lt_of_le_of_ne (empLikSecondMoment_nonneg v) (Ne.symm hS))

/-- Empirical likelihood log-ratio `log R(v) = -∑ i, log (1 + empLikLambda v * v i)`. -/
def empLikLogRatio {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  -∑ i : ι, Real.log (1 + empLikLambda v * v i)

theorem empLikLogRatio_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    empLikLogRatio v = -∑ i : ι, Real.log (1 + empLikLambda v * v i) := by
  rfl

/-- Empirical likelihood ratio `R(v) = exp (empLikLogRatio v)`. -/
def empLikRatio {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.exp (empLikLogRatio v)

theorem empLikRatio_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    empLikRatio v = Real.exp (empLikLogRatio v) := by
  rfl

/-- Empirical likelihood Wilks log-likelihood ratio statistic `-2 * empLikLogRatio v`. -/
def empLikWilksStat {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  -2 * empLikLogRatio v

theorem empLikWilksStat_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    empLikWilksStat v = -2 * empLikLogRatio v := by
  rfl

/-- Self-normalized squared `t`-statistic `n * (empLikMean v) ^ 2 / empLikSecondMoment v`. -/
def empLikSelfNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ) * (empLikMean v) ^ 2 / empLikSecondMoment v

theorem empLikSelfNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    empLikSelfNormSq v =
      ((Fintype.card ι : ℕ) : ℝ) * (empLikMean v) ^ 2 / empLikSecondMoment v := by
  rfl

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  let f₁ : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2 + x ^ 3 - Real.log (1 + x)
  let f₂ : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2 - x ^ 3)
  have hIcc : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [Set.mem_Icc, show (-1 / 2 : ℝ) = -(1 / 2) by ring]
    exact abs_le.mp hu
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hpos {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : 0 < 1 + x := by linarith [hx.1]
  have hderiv₁ {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
      HasDerivAt f₁ (x ^ 2 * (2 + 3 * x) / (1 + x)) x := by
    have hx1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    have hx2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have hx3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (((3 : ℕ) : ℝ) * x ^ (3 - 1)) x :=
      hasDerivAt_pow 3 x
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((0 + 1) / (1 + x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add hx1).log (hpos hx).ne'
    have hd : HasDerivAt f₁
        (1 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + ((3 : ℕ) : ℝ) * x ^ (3 - 1) -
          (0 + 1) / (1 + x)) x :=
      ((hx1.sub hx2).add hx3).sub hlog
    convert hd using 1
    have hne : 1 + x ≠ 0 := (hpos hx).ne'
    push_cast
    field_simp [hne]
    ring
  have hderiv₂ {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
      HasDerivAt f₂ (x ^ 2 * (4 + 3 * x) / (1 + x)) x := by
    have hx1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    have hx2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have hx3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (((3 : ℕ) : ℝ) * x ^ (3 - 1)) x :=
      hasDerivAt_pow 3 x
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((0 + 1) / (1 + x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add hx1).log (hpos hx).ne'
    have hd : HasDerivAt f₂
        ((0 + 1) / (1 + x) -
          (1 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - ((3 : ℕ) : ℝ) * x ^ (3 - 1))) x :=
      hlog.sub ((hx1.sub hx2).sub hx3)
    convert hd using 1
    have hne : 1 + x ≠ 0 := (hpos hx).ne'
    push_cast
    field_simp [hne]
    ring
  have hmono₁ : MonotoneOn f₁ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hderiv₁ hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv₁ (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx
    exact div_nonneg (mul_nonneg (sq_nonneg x) (by linarith [hx'.1])) (hpos hx').le
  have hmono₂ : MonotoneOn f₂ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hderiv₂ hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv₂ (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx
    exact div_nonneg (mul_nonneg (sq_nonneg x) (by linarith [hx'.1])) (hpos hx').le
  have hf₁0 : f₁ 0 = 0 := by simp [f₁]
  have hf₂0 : f₂ 0 = 0 := by simp [f₂]
  rcases le_total 0 u with hu_nonneg | hu_nonpos
  · have h1 := hmono₁ h0_mem hIcc hu_nonneg
    have h2 := hmono₂ h0_mem hIcc hu_nonneg
    rw [hf₁0] at h1; rw [hf₂0] at h2
    rw [abs_of_nonneg hu_nonneg, abs_le]
    dsimp [f₁, f₂] at h1 h2
    constructor <;> linarith
  · have h1 := hmono₁ hIcc h0_mem hu_nonpos
    have h2 := hmono₂ hIcc h0_mem hu_nonpos
    rw [hf₁0] at h1; rw [hf₂0] at h2
    rw [abs_of_nonpos hu_nonpos, abs_le]
    dsimp [f₁, f₂] at h1 h2
    have hpow : (-u) ^ 3 = -(u ^ 3) := by ring
    rw [hpow]
    constructor <;> linarith

/-- **Deterministic Taylor remainder bound for the 1D empirical likelihood Wilks statistic**:
when `0 < empLikSecondMoment v`, `∀ i, |v i| ≤ M`, and
`M * |empLikMean v| ≤ empLikSecondMoment v / 4`, the deviation between `empLikWilksStat v` and the
self-normalized squared `t`-statistic `empLikSelfNormSq v` satisfies
`|empLikWilksStat v - empLikSelfNormSq v| ≤
  card ι * (64 * M^2 * μ^4 / S^3 + 16 * M * |μ|^3 / S^2)`. -/
theorem abs_empLikWilksStat_sub_empLikSelfNormSq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} {M : ℝ} (hS : 0 < empLikSecondMoment v) (hM : ∀ i : ι, |v i| ≤ M)
    (hbound : M * |empLikMean v| ≤ empLikSecondMoment v / 4) :
    |empLikWilksStat v - empLikSelfNormSq v| ≤
      (Fintype.card ι : ℝ) *
        (64 * M ^ 2 * (empLikMean v) ^ 4 / (empLikSecondMoment v) ^ 3 +
          16 * M * |empLikMean v| ^ 3 / (empLikSecondMoment v) ^ 2) := by
  obtain ⟨t, ht_mult, ht_abs, htv, ht_sub⟩ := exists_isEmpLikMultiplier_of_bound hS hM hbound
  let μ : ℝ := empLikMean v
  let S : ℝ := empLikSecondMoment v
  have hS_pos : 0 < S := hS
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hM_nonneg : 0 ≤ M := (abs_nonneg (v (Classical.arbitrary ι))).trans (hM _)
  have hlam : empLikLambda v = t := ht_mult.empLikLambda_eq hS
  have hwilks : empLikWilksStat v = 2 * ∑ i : ι, Real.log (1 + t * v i) := by
    rw [empLikWilksStat_def, empLikLogRatio_def, hlam]; ring
  have hsum_v : ∑ i : ι, v i = n * μ := by
    dsimp [μ, n, empLikMean]; rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hsum_v2 : ∑ i : ι, (v i) ^ 2 = n * S := by
    dsimp [S, n, empLikSecondMoment]; rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hquad_id :
      2 * ∑ i : ι, (t * v i - (t * v i) ^ 2 / 2) =
        empLikSelfNormSq v - n * S * (t - μ / S) ^ 2 := by
    have hpt (i : ι) : t * v i - (t * v i) ^ 2 / 2 = t * v i - t ^ 2 / 2 * (v i) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_v, hsum_v2, empLikSelfNormSq_def]
    change 2 * (t * (n * μ) - t ^ 2 / 2 * (n * S)) = n * μ ^ 2 / S - n * S * (t - μ / S) ^ 2
    have hS_ne : S ≠ 0 := hS_pos.ne'
    field_simp [hS_ne]
    ring
  have hdecomp :
      empLikWilksStat v - empLikSelfNormSq v =
        -(n * S * (t - μ / S) ^ 2) +
          2 * ∑ i : ι, (Real.log (1 + t * v i) - (t * v i - (t * v i) ^ 2 / 2)) := by
    have hsum_sub :
        2 * ∑ i : ι, (Real.log (1 + t * v i) - (t * v i - (t * v i) ^ 2 / 2)) =
          2 * ∑ i : ι, Real.log (1 + t * v i) -
            2 * ∑ i : ι, (t * v i - (t * v i) ^ 2 / 2) := by
      rw [Finset.sum_sub_distrib, mul_sub]
    linarith [hwilks, hquad_id, hsum_sub]
  have h1 :
      n * S * (t - μ / S) ^ 2 ≤ n * (64 * M ^ 2 * μ ^ 4 / S ^ 3) := by
    have hsq : (t - μ / S) ^ 2 ≤ (8 * M * μ ^ 2 / S ^ 2) ^ 2 := by
      rw [← sq_abs (t - μ / S)]
      exact pow_le_pow_left₀ (abs_nonneg _) ht_sub 2
    calc
      n * S * (t - μ / S) ^ 2 ≤ n * S * (8 * M * μ ^ 2 / S ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hn_pos.le hS_pos.le)
      _ = n * (64 * M ^ 2 * μ ^ 4 / S ^ 3) := by
        have hS_ne : S ≠ 0 := hS_pos.ne'
        rw [div_pow]; field_simp [hS_ne]; ring
  have h2 :
      |2 * ∑ i : ι, (Real.log (1 + t * v i) - (t * v i - (t * v i) ^ 2 / 2))| ≤
        n * (16 * M * |μ| ^ 3 / S ^ 2) := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    calc
      2 * |∑ i : ι, (Real.log (1 + t * v i) - (t * v i - (t * v i) ^ 2 / 2))|
          ≤ 2 * ∑ i : ι, |Real.log (1 + t * v i) - (t * v i - (t * v i) ^ 2 / 2)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ ≤ 2 * ∑ i : ι, |t * v i| ^ 3 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ abs_log_one_add_sub_le (htv i))
          zero_le_two
      _ ≤ 2 * ∑ i : ι, |t| ^ 3 * M * (v i) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
        rw [abs_mul, mul_pow, show |v i| ^ 3 = |v i| * |v i| ^ 2 by ring, sq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)) (by positivity)
      _ = n * (2 * M * S * |t| ^ 3) := by
        rw [← Finset.mul_sum, hsum_v2]; ring
      _ ≤ n * (2 * M * S * (2 * |μ| / S) ^ 3) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_abs 3) (by positivity))
          hn_pos.le
      _ = n * (16 * M * |μ| ^ 3 / S ^ 2) := by
        have hS_ne : S ≠ 0 := hS_pos.ne'
        rw [div_pow]; field_simp [hS_ne]; ring
  change |empLikWilksStat v - empLikSelfNormSq v| ≤
    n * (64 * M ^ 2 * μ ^ 4 / S ^ 3 + 16 * M * |μ| ^ 3 / S ^ 2)
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ n * S * (t - μ / S) ^ 2), mul_add]
  exact add_le_add h1 h2

/-! ### Measurability of Empirical Likelihood Quantities and Asymptotic Wilks' Theorem -/

/-- `empLikMean` is Borel measurable on `ι → ℝ`. -/
theorem measurable_empLikMean {ι : Type*} [Fintype ι] :
    Measurable (empLikMean : (ι → ℝ) → ℝ) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)

/-- `empLikSecondMoment` is Borel measurable on `ι → ℝ`. -/
theorem measurable_empLikSecondMoment {ι : Type*} [Fintype ι] :
    Measurable (empLikSecondMoment : (ι → ℝ) → ℝ) :=
  measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2)

/-- For every `t : ℝ`, `v ↦ empLikScore v t` is Borel measurable on `ι → ℝ`. -/
theorem measurable_empLikScore {ι : Type*} [Fintype ι] (t : ℝ) :
    Measurable (fun v : ι → ℝ ↦ empLikScore v t) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i).div
      (measurable_const.add (measurable_const.mul (measurable_pi_apply i))))

/-- The totalized empirical likelihood multiplier `empLikLambda` is Borel measurable on `ι → ℝ`. -/
theorem measurable_empLikLambda {ι : Type*} [Fintype ι] :
    Measurable (empLikLambda : (ι → ℝ) → ℝ) := by
  have hEReal : Measurable (fun v : ι → ℝ ↦
      ⨆ q : ℚ, if (∀ i : ι, 0 < 1 + (q : ℝ) * v i) ∧ 0 ≤ empLikScore v (q : ℝ)
        then ((q : ℝ) : EReal) else ⊥) := by
    refine Measurable.iSup fun q ↦ ?_
    have hset : MeasurableSet {v : ι → ℝ |
        (∀ i : ι, 0 < 1 + (q : ℝ) * v i) ∧ 0 ≤ empLikScore v (q : ℝ)} := by
      rw [show {v : ι → ℝ | (∀ i : ι, 0 < 1 + (q : ℝ) * v i) ∧ 0 ≤ empLikScore v (q : ℝ)} =
          (⋂ i : ι, {v : ι → ℝ | 0 < 1 + (q : ℝ) * v i}) ∩
            {v : ι → ℝ | 0 ≤ empLikScore v (q : ℝ)} by ext v; simp]
      refine (MeasurableSet.iInter fun i ↦ ?_).inter
        (measurableSet_le measurable_const (measurable_empLikScore (q : ℝ)))
      exact measurableSet_lt measurable_const
        (measurable_const.add (measurable_const.mul (measurable_pi_apply i)))
    exact Measurable.ite hset measurable_const measurable_const
  exact Measurable.ite
    (measurable_empLikSecondMoment (measurableSet_singleton (0 : ℝ)))
    measurable_const hEReal.ereal_toReal

/-- `empLikLogRatio` is Borel measurable on `ι → ℝ`. -/
theorem measurable_empLikLogRatio {ι : Type*} [Fintype ι] :
    Measurable (empLikLogRatio : (ι → ℝ) → ℝ) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.add (measurable_empLikLambda.mul (measurable_pi_apply i))).log).neg

/-- `empLikRatio` is Borel measurable on `ι → ℝ`. -/
theorem measurable_empLikRatio {ι : Type*} [Fintype ι] :
    Measurable (empLikRatio : (ι → ℝ) → ℝ) :=
  measurable_empLikLogRatio.exp

/-- `empLikWilksStat` is Borel measurable on `ι → ℝ`. -/
theorem measurable_empLikWilksStat {ι : Type*} [Fintype ι] :
    Measurable (empLikWilksStat : (ι → ℝ) → ℝ) :=
  measurable_const.mul measurable_empLikLogRatio

/-- `empLikSelfNormSq` is Borel measurable on `ι → ℝ`. -/
theorem measurable_empLikSelfNormSq {ι : Type*} [Fintype ι] :
    Measurable (empLikSelfNormSq : (ι → ℝ) → ℝ) :=
  (measurable_const.mul (measurable_empLikMean.pow_const 2)).div measurable_empLikSecondMoment

/-- **Asymptotic $\chi^2_1$ limit of the self-normalized squared `t`-statistic**:
if `√(n + 1) * empLikMean (V n ω)` converges in distribution to a centered Gaussian law
`gaussianReal 0 ⟨σSq, hσ.le⟩` (`0 < σSq`) and `empLikSecondMoment (V n ω)` converges in probability
to `σSq`, then `empLikSelfNormSq (V n ω)` converges in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_empLikSelfNormSq {Ω' Ω'' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {V : (n : ℕ) → Ω n → Fin (n + 1) → ℝ}
    {Z : Ω' → ℝ} {W : Ω'' → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hV : ∀ n i, AEMeasurable (fun ω ↦ V n ω i) (P n))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σSq, hσ.le⟩) P')
    (hW : HasLaw W (chiSquaredMeasure 1) P'')
    (hclt : TendstoInDistribution
      (fun n ω ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)) atTop Z P P')
    (hwlln : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ |empLikSecondMoment (V n ω) - σSq|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ empLikSelfNormSq (V n ω)) atTop W P P'' := by
  have hsq : TendstoInDistribution
      (fun n ω ↦ (√((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)) ^ 2) atTop
      (fun ω' ↦ (Z ω') ^ 2) P P' :=
    hclt.continuous_comp (g := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  have hS_aem (n : ℕ) : AEMeasurable (fun ω ↦ empLikSecondMoment (V n ω)) (P n) :=
    measurable_empLikSecondMoment.comp_aemeasurable (AEMeasurable.of_eval (hV n))
  have hdiv : TendstoInDistribution
      (fun n ω ↦ (√((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)) ^ 2 / empLikSecondMoment (V n ω))
      atTop (fun ω' ↦ (Z ω') ^ 2 / σSq) P P' :=
    hsq.div_of_tendsto_measure_abs_sub_ge hσ.ne' hS_aem hwlln
  have hself_eq :
      (fun n ω ↦ (√((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)) ^ 2 / empLikSecondMoment (V n ω)) =
        (fun n ω ↦ empLikSelfNormSq (V n ω)) := by
    ext n ω
    rw [empLikSelfNormSq_def, Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hself_eq] at hdiv
  let c : ℝ := √σSq
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hσ
  have hZc_law : HasLaw (fun ω' ↦ Z ω' / c) (gaussianReal 0 1) P' := by
    have hv0 : (⟨σSq, hσ.le⟩ : ℝ≥0) = NNReal.mk (c ^ 2) (sq_nonneg c) := by
      ext; simp [c, Real.sq_sqrt hσ.le]
    have hv1 : NNReal.mk (c ^ 2) (sq_nonneg c) ≠ 0 :=
      NNReal.coe_ne_zero.mp (sq_pos_of_pos hc_pos).ne'
    exact congrArg₂ gaussianReal (zero_div c) (div_self hv1) ▸
      gaussianReal_div_const (hv0 ▸ hZ) c
  have hZsq_map : P'.map (fun ω' ↦ (Z ω') ^ 2 / σSq) = chiSquaredMeasure 1 := by
    have hfun : (fun ω' ↦ (Z ω') ^ 2 / σSq) = (fun x : ℝ ↦ x ^ 2) ∘ fun ω' ↦ Z ω' / c := by
      ext ω'; simp [c, div_pow, Real.sq_sqrt hσ.le]
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (continuous_pow 2).measurable.aemeasurable
      hZc_law.aemeasurable, hZc_law.map_eq, gaussianReal_map_sq]
  refine ⟨hdiv.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have hlim_eq : (P'.map (fun ω' ↦ (Z ω') ^ 2 / σSq)).toProbabilityMeasure =
      (P''.map W).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hZsq_map.trans hW.map_eq.symm)
  exact hlim_eq ▸ hdiv.tendsto

/-- **Asymptotic vanishing in probability of the empirical likelihood Wilks Taylor remainder**:
under the central limit theorem for `√(n + 1) * empLikMean (V n ω)`, weak law of large numbers for
`empLikSecondMoment (V n ω) → σSq > 0`, and uniform asymptotic negligibility
`max_i |V n ω i| / √(n + 1) → 0` in probability, the remainder
`|empLikWilksStat (V n ω) - empLikSelfNormSq (V n ω)|` converges to `0` in probability. -/
theorem tendsto_measureReal_abs_empLikWilksStat_sub_empLikSelfNormSq_ge
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} {Z : Ω' → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hV : ∀ n i, AEMeasurable (fun ω ↦ V n ω i) (P n))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σSq, hσ.le⟩) P')
    (hclt : TendstoInDistribution
      (fun n ω ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)) atTop Z P P')
    (hwlln : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ |empLikSecondMoment (V n ω) - σSq|}) atTop (𝓝 0))
    (hmax : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (P n).real
        {ω | ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |V n ω i|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |empLikWilksStat (V n ω) - empLikSelfNormSq (V n ω)|}) atTop (𝓝 0) := by
  let _ : ∀ n, AEMeasurable (fun ω ↦ V n ω) (P n) := fun n ↦ AEMeasurable.of_eval (hV n)
  let X : (n : ℕ) → Ω n → ℝ := fun n ω ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)
  have hX_aem : ∀ n, AEMeasurable (X n) (P n) := hclt.forall_aemeasurable
  have hnegX : TendstoInDistribution (fun n ω ↦ -X n ω) atTop (fun ω' ↦ -Z ω') P P' :=
    hclt.continuous_comp continuous_neg
  have hv_ne : (⟨σSq, hσ.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.mp hσ.ne'
  have hnegZ_law : HasLaw (fun ω' ↦ -Z ω') (gaussianReal 0 ⟨σSq, hσ.le⟩) P' := by
    have h := gaussianReal_const_mul hZ (-1)
    have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1)) * ⟨σSq, hσ.le⟩ = ⟨σSq, hσ.le⟩ := by
      ext; change ((-1 : ℝ) ^ 2) * σSq = σSq; ring
    have hfun : (fun ω ↦ -1 * Z ω) = fun ω' ↦ -Z ω' := by ext; ring
    have h0 : (-1 : ℝ) * 0 = 0 := by ring
    rwa [hfun, h0, hv] at h
  have hunif₁ :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub hv_ne hX_aem hZ).mp hclt
  have hunif₂ :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (X := fun n ω ↦ -X n ω) hv_ne (fun n ↦ (hX_aem n).neg) hnegZ_law).mp hnegX
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη8 : 0 < η / 8 := by positivity
  have hη16 : 0 < η / 16 := by positivity
  obtain ⟨u, hu⟩ :=
    ((tendsto_cdf_atBot (gaussianReal 0 ⟨σSq, hσ.le⟩)).eventually (gt_mem_nhds hη16)).exists
  let K : ℝ := max 1 (-u)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_le : -K ≤ u := by
    have : -u ≤ K := le_max_right 1 (-u)
    linarith
  have hcdf_lt : cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) (-K) < η / 16 :=
    (monotone_cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) hu_le).trans_lt hu
  have hbdd (n : ℕ) (Y : Ω n → ℝ) :
      BddAbove (Set.range fun x : ℝ ↦
        |(P n).real {ω | Y ω ≤ x} - cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) x|) :=
    ⟨2, by
      rintro _ ⟨x, rfl⟩
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ x)]
        linarith [measureReal_le_one (μ := P n) (s := {ω | Y ω ≤ x}),
          cdf_le_one (gaussianReal 0 ⟨σSq, hσ.le⟩) x])⟩
  have hlim₁ : ∀ᶠ n in atTop, (P n).real {ω | X n ω ≤ -K} < η / 8 := by
    filter_upwards [hunif₁.eventually (gt_mem_nhds hη16)] with n hn
    have hle : |(P n).real {ω | X n ω ≤ -K} - cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) (-K)| ≤
        sSup (Set.range fun x : ℝ ↦
          |(P n).real {ω | X n ω ≤ x} - cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) x|) :=
      le_csSup (hbdd n (X n)) ⟨-K, rfl⟩
    linarith [le_abs_self ((P n).real {ω | X n ω ≤ -K} -
      cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) (-K))]
  have hlim₂ : ∀ᶠ n in atTop, (P n).real {ω | -X n ω ≤ -K} < η / 8 := by
    filter_upwards [hunif₂.eventually (gt_mem_nhds hη16)] with n hn
    have hle : |(P n).real {ω | -X n ω ≤ -K} - cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) (-K)| ≤
        sSup (Set.range fun x : ℝ ↦
          |(P n).real {ω | -X n ω ≤ x} - cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) x|) :=
      le_csSup (hbdd n fun ω ↦ -X n ω) ⟨-K, rfl⟩
    linarith [le_abs_self ((P n).real {ω | -X n ω ≤ -K} -
      cdf (gaussianReal 0 ⟨σSq, hσ.le⟩) (-K))]
  let δ : ℝ :=
    min (σSq / (8 * K))
      (min 1 (ε * (σSq / 2) ^ 3 / (128 * K ^ 4 * (1 + σSq / 2))))
  have hδ_pos : 0 < δ := by
    refine lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδK : δ * K ≤ σSq / 8 := by
    have h1 : δ ≤ σSq / (8 * K) := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right h1 hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  have hδ_rem :
      64 * δ ^ 2 * K ^ 4 / (σSq / 2) ^ 3 + 16 * δ * K ^ 3 / (σSq / 2) ^ 2 < ε := by
    have h1 : δ ≤ ε * (σSq / 2) ^ 3 / (128 * K ^ 4 * (1 + σSq / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hK_ge_one : 1 ≤ K := le_max_left _ _
    have hK3_le_K4 : K ^ 3 ≤ K ^ 4 := by
      calc
        K ^ 3 = K ^ 3 * 1 := (mul_one _).symm
        _ ≤ K ^ 3 * K := mul_le_mul_of_nonneg_left hK_ge_one (by positivity)
        _ = K ^ 4 := by ring
    have hδ2_le : δ ^ 2 ≤ δ := by
      calc
        δ ^ 2 = δ * δ := sq δ
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le_one hδ_pos.le
        _ = δ := mul_one δ
    calc
      64 * δ ^ 2 * K ^ 4 / (σSq / 2) ^ 3 + 16 * δ * K ^ 3 / (σSq / 2) ^ 2
          ≤ 64 * δ * K ^ 4 / (σSq / 2) ^ 3 + 16 * δ * K ^ 4 / (σSq / 2) ^ 2 := by
        refine add_le_add ?_ ?_
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2_le (by positivity))
              (by positivity)) (by positivity)
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK3_le_K4 (by positivity)) (by positivity)
      _ = δ * (64 * K ^ 4 + 16 * K ^ 4 * (σSq / 2)) / (σSq / 2) ^ 3 := by
        field_simp [hσ.ne']
      _ ≤ (ε * (σSq / 2) ^ 3 / (128 * K ^ 4 * (1 + σSq / 2))) *
            (64 * K ^ 4 + 16 * K ^ 4 * (σSq / 2)) / (σSq / 2) ^ 3 := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ = ε * (64 + 16 * (σSq / 2)) / (128 * (1 + σSq / 2)) := by
        have hK4_ne : K ^ 4 ≠ 0 := pow_ne_zero 4 hK_pos.ne'
        have hS3_ne : (σSq / 2) ^ 3 ≠ 0 := pow_ne_zero 3 (half_pos hσ).ne'
        field_simp [hK4_ne, hS3_ne]
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
  filter_upwards [
    hlim₁,
    hlim₂,
    (hwlln (σSq / 2) (half_pos hσ)).eventually (gt_mem_nhds hη8),
    (hmax δ hδ_pos).eventually (gt_mem_nhds hη8)] with n hn₁ hn₂ hnS hnM
  have hsub :
      {ω | ε ≤ |empLikWilksStat (V n ω) - empLikSelfNormSq (V n ω)|} ⊆
        (({ω | X n ω ≤ -K} ∪ {ω | -X n ω ≤ -K}) ∪
          {ω | σSq / 2 ≤ |empLikSecondMoment (V n ω) - σSq|}) ∪
            {ω | ∃ i : Fin (n + 1), δ * √((n + 1 : ℕ) : ℝ) ≤ |V n ω i|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hgood
    obtain ⟨⟨⟨hX1, hX2⟩, hS_good⟩, hM_good⟩ := hgood
    have hX_abs : |X n ω| ≤ K := abs_le.mpr ⟨by linarith, by linarith⟩
    have hS_lower : σSq / 2 < empLikSecondMoment (V n ω) := by
      linarith [(abs_lt.mp hS_good).1]
    have hS_pos : 0 < empLikSecondMoment (V n ω) :=
      lt_trans (half_pos hσ) hS_lower
    let r : ℝ := √((n + 1 : ℕ) : ℝ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hM_le (i : Fin (n + 1)) : |V n ω i| ≤ δ * r := (hM_good i).le
    have hmean_eq : empLikMean (V n ω) = X n ω / r := by
      dsimp [X, r]; rw [mul_comm, mul_div_cancel_right₀ _ hr_ne]
    have hbound_ω : (δ * r) * |empLikMean (V n ω)| ≤ empLikSecondMoment (V n ω) / 4 := by
      rw [hmean_eq, abs_div, abs_of_pos hr_pos, mul_assoc, mul_div_cancel₀ _ hr_ne]
      calc
        δ * |X n ω| ≤ δ * K := mul_le_mul_of_nonneg_left hX_abs hδ_pos.le
        _ ≤ σSq / 8 := hδK
        _ ≤ empLikSecondMoment (V n ω) / 4 := by linarith
    have hrem := abs_empLikWilksStat_sub_empLikSelfNormSq_le hS_pos hM_le hbound_ω
    rw [Fintype.card_fin, hmean_eq, abs_div, abs_of_pos hr_pos] at hrem
    have hrem_simp :
        ((n + 1 : ℕ) : ℝ) *
          (64 * (δ * r) ^ 2 * (X n ω / r) ^ 4 / (empLikSecondMoment (V n ω)) ^ 3 +
            16 * (δ * r) * (|X n ω| / r) ^ 3 / (empLikSecondMoment (V n ω)) ^ 2) =
          64 * δ ^ 2 * (X n ω) ^ 4 / (empLikSecondMoment (V n ω)) ^ 3 +
            16 * δ * |X n ω| ^ 3 / (empLikSecondMoment (V n ω)) ^ 2 := by
      rw [← hr_sq, div_pow, div_pow, mul_pow]
      field_simp [hr_ne]
    rw [hrem_simp] at hrem
    have hrem_lt :
        64 * δ ^ 2 * (X n ω) ^ 4 / (empLikSecondMoment (V n ω)) ^ 3 +
          16 * δ * |X n ω| ^ 3 / (empLikSecondMoment (V n ω)) ^ 2 < ε := by
      refine lt_of_le_of_lt (add_le_add ?_ ?_) hδ_rem
      · have hX4 : (X n ω) ^ 4 ≤ K ^ 4 := by
          have hpow4 : (X n ω) ^ 4 = |X n ω| ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          rw [hpow4]
          exact pow_le_pow_left₀ (abs_nonneg _) hX_abs 4
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hX4 (by positivity))
          (pow_pos (half_pos hσ) 3)
          (pow_le_pow_left₀ (half_pos hσ).le hS_lower.le 3)
      · exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hX_abs 3) (by positivity))
          (pow_pos (half_pos hσ) 2)
          (pow_le_pow_left₀ (half_pos hσ).le hS_lower.le 2)
    linarith
  have hmeas_le :
      (P n).real {ω | ε ≤ |empLikWilksStat (V n ω) - empLikSelfNormSq (V n ω)|} ≤
        (P n).real {ω | X n ω ≤ -K} + (P n).real {ω | -X n ω ≤ -K} +
          (P n).real {ω | σSq / 2 ≤ |empLikSecondMoment (V n ω) - σSq|} +
          (P n).real {ω | ∃ i : Fin (n + 1), δ * √((n + 1 : ℕ) : ℝ) ≤ |V n ω i|} := by
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact measureReal_union_le _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **Owen's 1D Empirical Likelihood Wilks Theorem for pseudo-value arrays**:
if `√(n + 1) * empLikMean (V n ω)` converges in distribution to `gaussianReal 0 ⟨σSq, hσ.le⟩`
(`0 < σSq`), `empLikSecondMoment (V n ω)` converges in probability to `σSq`, and
`max_i |V n ω i| / √(n + 1)` converges in probability to `0`, then the empirical likelihood
Wilks statistic `empLikWilksStat (V n ω)` converges in distribution to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_empLikWilksStat {Ω' Ω'' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {V : (n : ℕ) → Ω n → Fin (n + 1) → ℝ}
    {Z : Ω' → ℝ} {W : Ω'' → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hV : ∀ n i, AEMeasurable (fun ω ↦ V n ω i) (P n))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σSq, hσ.le⟩) P')
    (hW : HasLaw W (chiSquaredMeasure 1) P'')
    (hclt : TendstoInDistribution
      (fun n ω ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)) atTop Z P P')
    (hwlln : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ |empLikSecondMoment (V n ω) - σSq|}) atTop (𝓝 0))
    (hmax : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (P n).real
        {ω | ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |V n ω i|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ empLikWilksStat (V n ω)) atTop W P P'' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_empLikSelfNormSq hσ hV hZ hW hclt hwlln)
    (fun n ↦ measurable_empLikWilksStat.comp_aemeasurable (AEMeasurable.of_eval (hV n)))
    fun ε hε ↦ by
      simpa only [Real.dist_eq] using
        tendsto_measureReal_abs_empLikWilksStat_sub_empLikSelfNormSq_ge
          hσ hV hZ hclt hwlln hmax hε

/-! ### Concrete Non-Vacuity and Base-Case Witnesses -/

/-- For the balanced two-point sample `v = ![-1, 1] : Fin 2 → ℝ`, the empirical mean is `0`,
the empirical second moment is `1`, `0` is the unique empirical likelihood multiplier,
`empLikLambda ![-1, 1] = 0`, and `empLikWilksStat ![-1, 1] = 0`. -/
theorem empLikWilksStat_pair_neg_one_one :
    empLikMean ![(-1 : ℝ), 1] = 0 ∧
      empLikSecondMoment ![(-1 : ℝ), 1] = 1 ∧
      IsEmpLikMultiplier ![(-1 : ℝ), 1] 0 ∧
      empLikLambda ![(-1 : ℝ), 1] = 0 ∧
      empLikWilksStat ![(-1 : ℝ), 1] = 0 := by
  have hmean : empLikMean ![(-1 : ℝ), 1] = 0 := by
    simp [empLikMean_def, Fin.sum_univ_two]
  have hsec : empLikSecondMoment ![(-1 : ℝ), 1] = 1 := by
    simp [empLikSecondMoment_def, Fin.sum_univ_two]
    norm_num
  have hmult : IsEmpLikMultiplier ![(-1 : ℝ), 1] 0 :=
    isEmpLikMultiplier_zero_of_empLikMean_eq_zero hmean
  have hlam : empLikLambda ![(-1 : ℝ), 1] = 0 :=
    empLikLambda_of_empLikMean_eq_zero hmean
  have hwilks : empLikWilksStat ![(-1 : ℝ), 1] = 0 := by
    simp [empLikWilksStat_def, empLikLogRatio_def, hlam]
  exact ⟨hmean, hsec, hmult, hlam, hwilks⟩

/-- For the asymmetric two-point sample `v = ![-1, 3] : Fin 2 → ℝ` with nonzero mean `1` and
second moment `5`, `t = 1 / 3` is the unique empirical likelihood multiplier, with strictly
positive Wilks statistic `empLikWilksStat ![-1, 3] = 2 * log (4 / 3) > 0`. -/
theorem exists_isEmpLikMultiplier_pair_neg_one_three :
    0 < empLikSecondMoment ![(-1 : ℝ), 3] ∧
      IsEmpLikMultiplier ![(-1 : ℝ), 3] (1 / 3) ∧
      empLikLambda ![(-1 : ℝ), 3] = 1 / 3 ∧
      0 < empLikWilksStat ![(-1 : ℝ), 3] := by
  have hsec : empLikSecondMoment ![(-1 : ℝ), 3] = 5 := by
    simp [empLikSecondMoment_def, Fin.sum_univ_two]
    norm_num
  have hsec_pos : 0 < empLikSecondMoment ![(-1 : ℝ), 3] := by
    rw [hsec]; norm_num
  have hmult : IsEmpLikMultiplier ![(-1 : ℝ), 3] (1 / 3) := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · simp [empLikScore_def, Fin.sum_univ_two]
      norm_num
  have hlam : empLikLambda ![(-1 : ℝ), 3] = 1 / 3 :=
    hmult.empLikLambda_eq hsec_pos
  have hwilks : 0 < empLikWilksStat ![(-1 : ℝ), 3] := by
    rw [empLikWilksStat_def, empLikLogRatio_def, hlam, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlog :
        Real.log (1 + 1 / 3 * (-1 : ℝ)) + Real.log (1 + 1 / 3 * (3 : ℝ)) = Real.log (4 / 3) := by
      have h1 : (1 + 1 / 3 * (-1 : ℝ)) = 2 / 3 := by norm_num
      have h2 : (1 + 1 / 3 * (3 : ℝ)) = 2 := by norm_num
      rw [h1, h2, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hlog, neg_mul, mul_neg, neg_neg]
    exact mul_pos zero_lt_two (Real.log_pos (by norm_num))
  exact ⟨hsec_pos, hmult, hlam, hwilks⟩

end ProbabilityTheory
