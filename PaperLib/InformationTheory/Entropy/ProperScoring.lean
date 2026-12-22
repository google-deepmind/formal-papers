module

public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Strictly Proper Logarithmic Scoring Rules on Finite Alphabets

This module develops the expected-score calculus and strict propriety (Gibbs' maximum-score
characterization) for the logarithmic scoring rule on finite probability simplices and on the
open unit interval $(0, 1)$, deduced from discrete Kullback–Leibler divergence.

## Main declarations
* `InformationTheory.logScoreExpected`: expected logarithmic score
  $\sum_{i} p_i \log(q_i)$ for probability weights `p q : ι → ℝ`.
* `InformationTheory.logScoreExpected_sub_self_eq_neg_discreteKLDiv`: identity
  `logScoreExpected p q - logScoreExpected p p = -discreteKLDiv p q`.
* `InformationTheory.logScoreExpected_le_self`: Gibbs' inequality
  `logScoreExpected p q ≤ logScoreExpected p p` on the finite probability simplex.
* `InformationTheory.logScoreExpected_eq_self_iff`: strict propriety characterization
  `logScoreExpected p q = logScoreExpected p p ↔ q = p`.
* `InformationTheory.binaryLogScoreExpected`: binary logarithmic expected score
  `p * Real.log q + (1 - p) * Real.log (1 - q)` on `(0, 1)`.
* `InformationTheory.binaryLogScoreExpected_le_self`,
  `InformationTheory.binaryLogScoreExpected_lt_self`: strict global optimality of truthful
  reporting `q = p` for `p, q ∈ (0, 1)`.

## References

* Roger Sewell, *Methods of self-assessment of confidence for secondary school maths students,
  and the benefits or otherwise of using such methods*, arXiv:2309.15822 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace InformationTheory

section FiniteLogScore

variable {ι : Type*} [Fintype ι]

/-- Expected logarithmic score $\sum_{i \in \iota} p_i \log(q_i)$ of reporting probability
weights `q` when the true distribution is `p`. -/
@[expose] noncomputable def logScoreExpected (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (q i)

/-- Unfolding lemma for `logScoreExpected`. -/
lemma logScoreExpected_def (p q : ι → ℝ) :
    logScoreExpected p q = ∑ i, p i * Real.log (q i) :=
  rfl

/-- On positive target weights `q`, the expected logarithmic score gap relative to truthful
reporting `p` equals the negated discrete Kullback–Leibler divergence `-discreteKLDiv p q`. -/
theorem logScoreExpected_sub_self_eq_neg_discreteKLDiv (p : ι → ℝ) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    logScoreExpected p q - logScoreExpected p p = -discreteKLDiv p q := by
  rw [logScoreExpected_def, logScoreExpected_def, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpi : p i = 0
  · simp [hpi]
  · rw [Real.log_div hpi (hq i).ne']
    ring

/-- **Gibbs' inequality for logarithmic scoring rules**: on the finite probability simplex,
truthful reporting `q = p` maximizes the expected logarithmic score. -/
theorem logScoreExpected_le_self {p q : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    logScoreExpected p q ≤ logScoreExpected p p := by
  have hkl : 0 ≤ discreteKLDiv p q :=
    discreteKLDiv_nonneg hp₀ (fun i ↦ (hq i).le) hp₁ hq₁ fun i hq0 ↦ absurd hq0 (hq i).ne'
  linarith [logScoreExpected_sub_self_eq_neg_discreteKLDiv p hq]

private lemma logScore_gap_summand_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ u * Real.log (u / v) - (u - v) := by
  by_cases hu0 : u = 0
  · simp [hu0, hv.le]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu_pos)
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

private lemma logScore_gap_summand_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u * Real.log (u / v) - (u - v) = 0 ↔ v = u := by
  constructor
  · intro h0
    by_cases hu0 : u = 0
    · simp [hu0] at h0
      linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      by_contra hne
      have hdiv_ne : v / u ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hu_pos.ne').mp h)
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hv hu_pos) hdiv_ne
      rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog hu_pos
      have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
      linarith
  · rintro rfl
    simp [div_self hv.ne']

/-- **Strict propriety of the logarithmic scoring rule**: on the finite probability simplex with
strictly positive reported probabilities `q i > 0`, expected logarithmic score equality holds if
and only if `q = p`. -/
theorem logScoreExpected_eq_self_iff {p q : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    logScoreExpected p q = logScoreExpected p p ↔ q = p := by
  constructor
  · intro heq
    have hkl0 : discreteKLDiv p q = 0 := by
      linarith [logScoreExpected_sub_self_eq_neg_discreteKLDiv p hq]
    have hsum0 : ∑ i, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, hkl0, hp₁, hq₁]
      ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      logScore_gap_summand_nonneg (hp₀ i) (hq i)).mp hsum0
    ext i
    exact (logScore_gap_summand_eq_zero_iff (hp₀ i) (hq i)).mp (hall i (Finset.mem_univ i))
  · rintro rfl
    rfl

end FiniteLogScore

section BinaryLogScore

/-- Expected binary logarithmic score $p \log q + (1 - p) \log(1 - q)$ for reporting
confidence `q` when the true success probability is `p`. -/
@[expose] noncomputable def binaryLogScoreExpected (p q : ℝ) : ℝ :=
  p * Real.log q + (1 - p) * Real.log (1 - q)

/-- Unfolding lemma for `binaryLogScoreExpected`. -/
lemma binaryLogScoreExpected_def (p q : ℝ) :
    binaryLogScoreExpected p q = p * Real.log q + (1 - p) * Real.log (1 - q) :=
  rfl

private def bernoulliWeights (p : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => 1 - p

private lemma bernoulliWeights_sum (p : ℝ) : ∑ i : Fin 2, bernoulliWeights p i = 1 := by
  simp [Fin.sum_univ_two, bernoulliWeights]

private lemma bernoulliWeights_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i : Fin 2) :
    0 ≤ bernoulliWeights p i := by
  fin_cases i <;> simp [bernoulliWeights] <;> linarith

private lemma bernoulliWeights_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin 2) :
    0 < bernoulliWeights q i := by
  fin_cases i <;> simp [bernoulliWeights] <;> linarith

private lemma logScoreExpected_bernoulliWeights (p q : ℝ) :
    logScoreExpected (bernoulliWeights p) (bernoulliWeights q) = binaryLogScoreExpected p q := by
  simp [logScoreExpected_def, binaryLogScoreExpected_def, Fin.sum_univ_two, bernoulliWeights]

/-- For `p ∈ [0, 1]` and `q ∈ (0, 1)`, the binary logarithmic expected score satisfies
`binaryLogScoreExpected p q ≤ binaryLogScoreExpected p p`. -/
theorem binaryLogScoreExpected_le_self {p q : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    binaryLogScoreExpected p q ≤ binaryLogScoreExpected p p := by
  rw [← logScoreExpected_bernoulliWeights, ← logScoreExpected_bernoulliWeights]
  exact logScoreExpected_le_self (bernoulliWeights_nonneg hp₀ hp₁) (bernoulliWeights_pos hq₀ hq₁)
    (bernoulliWeights_sum p) (bernoulliWeights_sum q)

/-- **Strict propriety of the binary logarithmic scoring rule**: for `p ∈ [0, 1]`, `q ∈ (0, 1)`,
and `q ≠ p`, truthful reporting strictly dominates `q`. -/
theorem binaryLogScoreExpected_lt_self {p q : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hqp : q ≠ p) :
    binaryLogScoreExpected p q < binaryLogScoreExpected p p := by
  refine lt_of_le_of_ne (binaryLogScoreExpected_le_self hp₀ hp₁ hq₀ hq₁) fun heq ↦ hqp ?_
  rw [← logScoreExpected_bernoulliWeights, ← logScoreExpected_bernoulliWeights] at heq
  have hvec := (logScoreExpected_eq_self_iff (bernoulliWeights_nonneg hp₀ hp₁)
    (bernoulliWeights_pos hq₀ hq₁) (bernoulliWeights_sum p) (bernoulliWeights_sum q)).mp heq
  exact congr_fun hvec 0

end BinaryLogScore

end InformationTheory

end
