module

public import PaperLib.Probability.Moments.MarkovStieltjesInequalities

import PaperLib.Probability.FreeConvolution.Greenstein
import PaperLib.Probability.Moments.MarkovKrein.GeneralizedStieltjes
import PaperLib.Probability.Moments.MarkovKrein.Identity
import PaperLib.Probability.Moments.ShohatTamarkin
import PaperLib.RingTheory.PowerSeries.StieltjesHankel

/-!
# Stieltjes Continued-Fraction Determinacy Criterion

This module establishes Stieltjes's 1894 continued-fraction determinacy criterion for Borel
measures representing a moment sequence on `[0, ∞)` under standard Lean axioms:

1. **Stieltjes parameters** (`PowerSeries.stieltjesCFParam`): `c_0 = 1`, `c_{k+1} = (α_k c_k)⁻¹`.
2. **Stieltjes's determinacy criterion**
   (`MeasureTheory.eq_of_representsStieltjesMoment_of_not_summable`,
   `MeasureTheory.summable_stieltjesCFParam_of_exists_ne`): divergence of `∑ c_k` forces
   uniqueness of the representing finite Borel measure on `[0, ∞)`, via the Markov–Stieltjes
   alternating inequalities and analytic continuation of the Cauchy transform.

## Main declarations

* `PowerSeries.stieltjesCFParam`, `PowerSeries.stieltjesCFParam_zero`,
  `PowerSeries.stieltjesCFParam_succ`, `PowerSeries.stieltjesCFParam_pos`,
  `PowerSeries.stieltjesCFParam_mul_succ`
* `MeasureTheory.eq_of_representsStieltjesMoment_of_not_summable`,
  `MeasureTheory.summable_stieltjesCFParam_of_exists_ne`

## References

* Alan D. Sokal, James Walrad, *Continued-fraction characterization of Stieltjes moment
  sequences with support in $[\xi, \infty)$*, arXiv:2404.12131 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open PaperLib.Polynomial

open scoped BigOperators ENNReal NNReal Polynomial Topology

section StieltjesParameters

namespace PowerSeries

/-- Normalized Stieltjes continued-fraction parameters `(c_k)_{k ≥ 0}` associated with
S-fraction coefficients `α : ℕ → ℝ`, defined recursively by `c_0 = 1` and
`c_{k+1} = (α_k * c_k)⁻¹`. -/
noncomputable def stieltjesCFParam (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (α k * stieltjesCFParam α k)⁻¹

/-- Base term `stieltjesCFParam α 0 = 1`. -/
@[simp, grind =]
theorem stieltjesCFParam_zero (α : ℕ → ℝ) : stieltjesCFParam α 0 = 1 := by rfl

/-- Recursive step `stieltjesCFParam α (k + 1) = (α k * stieltjesCFParam α k)⁻¹`. -/
theorem stieltjesCFParam_succ (α : ℕ → ℝ) (k : ℕ) :
    stieltjesCFParam α (k + 1) = (α k * stieltjesCFParam α k)⁻¹ := by rfl

/-- Positivity of `PowerSeries.stieltjesCFParam α k` when `0 < α j` for all `j`. -/
theorem stieltjesCFParam_pos {α : ℕ → ℝ} (hα : ∀ k : ℕ, 0 < α k) (k : ℕ) :
    0 < stieltjesCFParam α k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stieltjesCFParam_succ]
    exact inv_pos.mpr (mul_pos (hα k) ih)

/-- Product identity `α k * (stieltjesCFParam α k * stieltjesCFParam α (k + 1)) = 1` whenever
`∀ j, 0 < α j`. -/
theorem stieltjesCFParam_mul_succ {α : ℕ → ℝ} (hα : ∀ k : ℕ, 0 < α k) (k : ℕ) :
    α k * (stieltjesCFParam α k * stieltjesCFParam α (k + 1)) = 1 := by
  have hc : stieltjesCFParam α k ≠ 0 := (stieltjesCFParam_pos hα k).ne'
  have hαk : α k ≠ 0 := (hα k).ne'
  rw [stieltjesCFParam_succ]
  field_simp

end PowerSeries

end StieltjesParameters

section DeterminacyCriterion

open MeasureTheory Filter PowerSeries PaperLib.PowerSeries

private noncomputable def scaledContSeq (c : ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + c 1 / t
  | m + 2 =>
    if m % 2 = 0 then scaledContSeq c t m + c (m + 2) * scaledContSeq c t (m + 1)
    else scaledContSeq c t m + (c (m + 2) / t) * scaledContSeq c t (m + 1)

private lemma scaledContSeq_zero (c : ℕ → ℝ) (t : ℝ) : scaledContSeq c t 0 = 1 := rfl

private lemma scaledContSeq_one (c : ℕ → ℝ) (t : ℝ) : scaledContSeq c t 1 = 1 + c 1 / t := rfl

private lemma scaledContSeq_even_succ (c : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    scaledContSeq c t (2 * k + 2) =
      scaledContSeq c t (2 * k) + c (2 * k + 2) * scaledContSeq c t (2 * k + 1) := by
  rw [scaledContSeq]
  simp

private lemma scaledContSeq_odd_succ (c : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    scaledContSeq c t (2 * k + 3) =
      scaledContSeq c t (2 * k + 1) + (c (2 * k + 3) / t) * scaledContSeq c t (2 * k + 2) := by
  change scaledContSeq c t ((2 * k + 1) + 2) = _
  rw [scaledContSeq]
  split_ifs with h
  · exfalso; omega
  · rfl

private lemma one_le_scaledContSeq {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {t : ℝ} (ht : 0 < t)
    (m : ℕ) : 1 ≤ scaledContSeq c t m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [scaledContSeq_zero]
    · rw [scaledContSeq_one]
      have := div_nonneg (hc 1) ht.le
      linarith
    · rw [scaledContSeq]
      split_ifs
      · have ih0 := ih k (by omega)
        have ih1 := ih (k + 1) (by omega)
        have hpos := mul_nonneg (hc (k + 2)) (zero_le_one.trans ih1)
        linarith
      · have ih0 := ih k (by omega)
        have ih1 := ih (k + 1) (by omega)
        have hpos := mul_nonneg (div_nonneg (hc (k + 2)) ht.le) (zero_le_one.trans ih1)
        linarith

private lemma scaledContSeq_even_ge_one_add_sum {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {t : ℝ}
    (ht : 0 < t) (k : ℕ) :
    1 + ∑ j ∈ Finset.range k, c (2 * j + 2) ≤ scaledContSeq c t (2 * k) := by
  induction k with
  | zero => simp [scaledContSeq_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, scaledContSeq_even_succ, Finset.sum_range_succ]
    have h1 : 1 ≤ scaledContSeq c t (2 * k + 1) := one_le_scaledContSeq hc ht _
    have hmul : c (2 * k + 2) ≤ c (2 * k + 2) * scaledContSeq c t (2 * k + 1) :=
      le_mul_of_one_le_right (hc (2 * k + 2)) h1
    linarith

private lemma scaledContSeq_odd_ge_one_add_sum {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {t : ℝ}
    (ht : 0 < t) (k : ℕ) :
    1 + t⁻¹ * ∑ j ∈ Finset.range (k + 1), c (2 * j + 1) ≤ scaledContSeq c t (2 * k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, zero_add, scaledContSeq_one, Finset.range_one, Finset.sum_singleton]
    rw [div_eq_inv_mul]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, scaledContSeq_odd_succ, Finset.sum_range_succ,
      mul_add]
    have h1 : 1 ≤ scaledContSeq c t (2 * k + 2) := one_le_scaledContSeq hc ht _
    have hmul : t⁻¹ * c (2 * k + 3) ≤
        (c (2 * k + 3) / t) * scaledContSeq c t (2 * k + 2) := by
      rw [div_eq_mul_inv, mul_comm (c (2 * k + 3)) t⁻¹]
      exact le_mul_of_one_le_right (mul_nonneg (inv_nonneg.mpr ht.le) (hc (2 * k + 3))) h1
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    linarith

private lemma sFracNum_eval_neg_eq_scaledContSeq {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) {t : ℝ}
    (ht : 0 < t) (m : ℕ) :
    (∏ j ∈ Finset.range m, stieltjesCFParam α (j + 1)) * (sFracNum α m).eval (-t) =
      t ^ ((m + 1) / 2) * scaledContSeq (stieltjesCFParam α) t m := by
  let c := stieltjesCFParam α
  induction m using Nat.twoStepInduction with
  | zero => simp [scaledContSeq_zero]
  | one =>
    simp only [Finset.range_one, Finset.prod_singleton, sFracNum_one, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_neg,
      sub_neg_eq_add, show (1 + 1) / 2 = 1 by omega, pow_one, scaledContSeq_one]
    have h0 : α 0 * (c 0 * c 1) = 1 := stieltjesCFParam_mul_succ hα 0
    dsimp only [c] at h0 ⊢
    rw [stieltjesCFParam_zero, one_mul] at h0
    field_simp [ht.ne']
    linear_combination t * h0
  | more m ih0 ih1 =>
    rw [Finset.prod_range_succ, mul_assoc, sFracNum_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_neg, neg_mul, sub_neg_eq_add]
    have hm1 : α (m + 1) * (c (m + 1) * c (m + 2)) = 1 := stieltjesCFParam_mul_succ hα (m + 1)
    have hprod : (∏ j ∈ Finset.range (m + 1), c (j + 1)) =
        (∏ j ∈ Finset.range m, c (j + 1)) * c (m + 1) := Finset.prod_range_succ _ m
    have hmul2 : c (m + 2) * (∏ j ∈ Finset.range (m + 1), c (j + 1)) *
          (α (m + 1) * (t * (sFracNum α m).eval (-t))) =
        t * ((∏ j ∈ Finset.range m, c (j + 1)) * (sFracNum α m).eval (-t)) := by
      rw [hprod]
      calc
        c (m + 2) * ((∏ j ∈ Finset.range m, c (j + 1)) * c (m + 1)) *
              (α (m + 1) * (t * (sFracNum α m).eval (-t)))
          = (α (m + 1) * (c (m + 1) * c (m + 2))) * t *
              ((∏ j ∈ Finset.range m, c (j + 1)) * (sFracNum α m).eval (-t)) := by ring
        _ = t * ((∏ j ∈ Finset.range m, c (j + 1)) * (sFracNum α m).eval (-t)) := by
            rw [hm1, one_mul]
    rw [show (∏ j ∈ Finset.range (m + 1), stieltjesCFParam α (j + 1)) *
          (stieltjesCFParam α (m + 1 + 1) *
            ((sFracNum α (m + 1)).eval (-t) + α (m + 1) * t * (sFracNum α m).eval (-t))) =
        c (m + 2) * ((∏ j ∈ Finset.range (m + 1), stieltjesCFParam α (j + 1)) *
          (sFracNum α (m + 1)).eval (-t)) +
        c (m + 2) * (∏ j ∈ Finset.range (m + 1), c (j + 1)) *
          (α (m + 1) * (t * (sFracNum α m).eval (-t))) by dsimp only [c]; ring,
      ih1, hmul2, ih0]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, show 2 * k + 2 = 2 * k + 2 by rfl, scaledContSeq_even_succ,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 2 + 1) / 2 = k + 1 by omega]
      rw [pow_succ']
      ring
    · rw [show (2 * k + 1 + 2) = 2 * k + 3 by omega, scaledContSeq_odd_succ,
        show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1 + 2 + 1) / 2 = k + 2 by omega,
        show (2 * k + 3) = 2 * k + 1 + 2 by omega]
      have hpow : t ^ (k + 2) = t * t ^ (k + 1) := pow_succ' t (k + 1)
      rw [hpow]
      field_simp [ht.ne']
      ring

private lemma sFracDen_div_sFracNum_even_sub_odd {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) {t : ℝ}
    (ht : 0 < t) (k : ℕ) :
    (sFracDen α (2 * k)).eval (-t) / (sFracNum α (2 * k)).eval (-t) -
        (sFracDen α (2 * k + 1)).eval (-t) / (sFracNum α (2 * k + 1)).eval (-t) =
      (scaledContSeq (stieltjesCFParam α) t (2 * k) *
        scaledContSeq (stieltjesCFParam α) t (2 * k + 1))⁻¹ := by
  have hsub := sFracDen_div_sFracNum_sub (fun j ↦ (hα j).le) ht.le (2 * k)
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at hsub
  have heven := sFracNum_eval_neg_eq_scaledContSeq hα ht (2 * k)
  have hodd := sFracNum_eval_neg_eq_scaledContSeq hα ht (2 * k + 1)
  rw [show (2 * k + 1) / 2 = k by omega] at heven
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega] at hodd
  let c := stieltjesCFParam α
  have hprod_id : (∏ j ∈ Finset.range (2 * k), c (j + 1)) *
        (∏ j ∈ Finset.range (2 * k + 1), c (j + 1)) *
        ∏ j ∈ Finset.range (2 * k + 1), α j = 1 := by
    clear hsub heven hodd
    induction k with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.range_zero, Finset.prod_empty, one_mul,
        Finset.range_one, Finset.prod_singleton]
      have h0 := stieltjesCFParam_mul_succ hα 0
      dsimp only [c]
      rw [stieltjesCFParam_zero, one_mul] at h0
      rw [mul_comm]
      exact h0
    | succ k ih =>
      have hA : (∏ j ∈ Finset.range (2 * (k + 1)), c (j + 1)) =
          (∏ j ∈ Finset.range (2 * k), c (j + 1)) * c (2 * k + 1) * c (2 * k + 2) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
          Finset.prod_range_succ (fun j ↦ c (j + 1)) (2 * k + 1),
          Finset.prod_range_succ (fun j ↦ c (j + 1)) (2 * k)]
      have hB : (∏ j ∈ Finset.range (2 * (k + 1) + 1), c (j + 1)) =
          (∏ j ∈ Finset.range (2 * k + 1), c (j + 1)) * c (2 * k + 2) * c (2 * k + 3) := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega,
          Finset.prod_range_succ (fun j ↦ c (j + 1)) (2 * k + 1 + 1),
          Finset.prod_range_succ (fun j ↦ c (j + 1)) (2 * k + 1)]
      have hC : (∏ j ∈ Finset.range (2 * (k + 1) + 1), α j) =
          (∏ j ∈ Finset.range (2 * k + 1), α j) * α (2 * k + 1) * α (2 * k + 2) := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega,
          Finset.prod_range_succ α (2 * k + 1 + 1),
          Finset.prod_range_succ α (2 * k + 1)]
      have hm1 : α (2 * k + 1) * (c (2 * k + 1) * c (2 * k + 2)) = 1 :=
        stieltjesCFParam_mul_succ hα (2 * k + 1)
      have hm2 : α (2 * k + 2) * (c (2 * k + 2) * c (2 * k + 3)) = 1 :=
        stieltjesCFParam_mul_succ hα (2 * k + 2)
      rw [hA, hB, hC]
      calc
        ((∏ j ∈ Finset.range (2 * k), c (j + 1)) * c (2 * k + 1) * c (2 * k + 2)) *
              ((∏ j ∈ Finset.range (2 * k + 1), c (j + 1)) * c (2 * k + 2) * c (2 * k + 3)) *
              ((∏ j ∈ Finset.range (2 * k + 1), α j) * α (2 * k + 1) * α (2 * k + 2))
          = ((∏ j ∈ Finset.range (2 * k), c (j + 1)) *
                (∏ j ∈ Finset.range (2 * k + 1), c (j + 1)) *
                ∏ j ∈ Finset.range (2 * k + 1), α j) *
              (α (2 * k + 1) * (c (2 * k + 1) * c (2 * k + 2))) *
              (α (2 * k + 2) * (c (2 * k + 2) * c (2 * k + 3))) := by ring
        _ = 1 := by rw [ih, hm1, hm2, one_mul, one_mul]
  have hp0 : (sFracNum α (2 * k)).eval (-t) ≠ 0 :=
    (zero_lt_one.trans_le (sFracNum_eval_neg_pos (fun j ↦ (hα j).le) ht.le (2 * k))).ne'
  have hp1 : (sFracNum α (2 * k + 1)).eval (-t) ≠ 0 :=
    (zero_lt_one.trans_le (sFracNum_eval_neg_pos (fun j ↦ (hα j).le) ht.le (2 * k + 1))).ne'
  have hc_pos : ∀ j, 0 < c j := stieltjesCFParam_pos hα
  have hu0 : 1 ≤ scaledContSeq c t (2 * k) := one_le_scaledContSeq (fun j ↦ (hc_pos j).le) ht _
  have hu1 : 1 ≤ scaledContSeq c t (2 * k + 1) :=
    one_le_scaledContSeq (fun j ↦ (hc_pos j).le) ht _
  have hmul_den :
      ((∏ j ∈ Finset.range (2 * k), c (j + 1)) * (sFracNum α (2 * k)).eval (-t)) *
        ((∏ j ∈ Finset.range (2 * k + 1), c (j + 1)) *
          (sFracNum α (2 * k + 1)).eval (-t)) =
      t ^ (2 * k + 1) * (scaledContSeq c t (2 * k) * scaledContSeq c t (2 * k + 1)) := by
    rw [heven, hodd, show 2 * k + 1 = k + (k + 1) by omega, pow_add]
    ring
  rw [hsub, div_eq_iff (mul_ne_zero hp0 hp1), inv_mul_eq_div, eq_div_iff
    (mul_ne_zero (zero_lt_one.trans_le hu0).ne' (zero_lt_one.trans_le hu1).ne')]
  calc
    (∏ j ∈ Finset.range (2 * k + 1), α j) * t ^ (2 * k + 1) *
          (scaledContSeq c t (2 * k) * scaledContSeq c t (2 * k + 1))
      = (∏ j ∈ Finset.range (2 * k + 1), α j) *
          (t ^ (2 * k + 1) * (scaledContSeq c t (2 * k) * scaledContSeq c t (2 * k + 1))) := by
        ring
    _ = (∏ j ∈ Finset.range (2 * k + 1), α j) *
          (((∏ j ∈ Finset.range (2 * k), c (j + 1)) * (sFracNum α (2 * k)).eval (-t)) *
            ((∏ j ∈ Finset.range (2 * k + 1), c (j + 1)) *
              (sFracNum α (2 * k + 1)).eval (-t))) := by rw [hmul_den]
    _ = ((∏ j ∈ Finset.range (2 * k), c (j + 1)) *
            (∏ j ∈ Finset.range (2 * k + 1), c (j + 1)) *
            ∏ j ∈ Finset.range (2 * k + 1), α j) *
          ((sFracNum α (2 * k)).eval (-t) * (sFracNum α (2 * k + 1)).eval (-t)) := by ring
    _ = (sFracNum α (2 * k)).eval (-t) * (sFracNum α (2 * k + 1)).eval (-t) := by
        rw [hprod_id, one_mul]

private lemma tendsto_sum_range_atTop_of_not_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hnot : ¬ Summable f) : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, f j) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  by_contra hnb
  push Not at hnb
  exact hnot (summable_of_sum_range_le hf fun m ↦ by
    obtain ⟨n, hmn, hlt⟩ := hnb m
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun _ _ _ ↦ hf _).trans hlt.le)

private lemma tendsto_scaledContSeq_prod_inv_zero {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hdiv : ¬ Summable c) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ (scaledContSeq c t (2 * k) * scaledContSeq c t (2 * k + 1))⁻¹)
      atTop (𝓝 0) := by
  have hnot_even_or_odd : ¬ Summable (fun k ↦ c (2 * k + 2)) ∨
      ¬ Summable (fun k ↦ c (2 * k + 1)) := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨he, ho⟩
    have hsplit : Summable c := by
      refine summable_of_sum_range_le hc
        (c := c 0 + (∑' k, c (2 * k + 1)) + ∑' k, c (2 * k + 2)) fun M ↦ ?_
      have hsum_eq : ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N + 1), c j =
          c 0 + ∑ k ∈ Finset.range N, c (2 * k + 1) + ∑ k ∈ Finset.range N, c (2 * k + 2) := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih,
            Finset.sum_range_succ (fun k ↦ c (2 * k + 1)),
            Finset.sum_range_succ (fun k ↦ c (2 * k + 2))]
          ring
      have hle_odd : ∑ j ∈ Finset.range M, c j ≤ ∑ j ∈ Finset.range (2 * M + 1), c j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hc _
      rw [hsum_eq] at hle_odd
      have hs1 := ho.sum_le_tsum (Finset.range M) fun k _ ↦ hc (2 * k + 1)
      have hs2 := he.sum_le_tsum (Finset.range M) fun k _ ↦ hc (2 * k + 2)
      linarith
    exact hdiv hsplit
  refine tendsto_inv_atTop_zero.comp ?_
  cases hnot_even_or_odd with
  | inl he =>
    have hsum : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, c (2 * j + 2)) atTop atTop :=
      tendsto_sum_range_atTop_of_not_summable (fun j ↦ hc _) he
    have h1 : Tendsto (fun k : ℕ ↦ 1 + ∑ j ∈ Finset.range k, c (2 * j + 2)) atTop atTop :=
      tendsto_const_nhds.add_atTop hsum
    have hu0 : Tendsto (fun k : ℕ ↦ scaledContSeq c t (2 * k)) atTop atTop :=
      tendsto_atTop_mono (scaledContSeq_even_ge_one_add_sum hc ht) h1
    refine tendsto_atTop_mono (fun k ↦ le_mul_of_one_le_right ?_ (one_le_scaledContSeq hc ht _)) hu0
    exact zero_le_one.trans (one_le_scaledContSeq hc ht _)
  | inr ho =>
    have hsum : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), c (2 * j + 1)) atTop atTop :=
      (tendsto_sum_range_atTop_of_not_summable (fun j ↦ hc _) ho).comp (tendsto_add_atTop_nat 1)
    have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
    have h1 : Tendsto (fun k : ℕ ↦ 1 + t⁻¹ * ∑ j ∈ Finset.range (k + 1), c (2 * j + 1))
        atTop atTop :=
      tendsto_const_nhds.add_atTop (hsum.const_mul_atTop ht_inv)
    have hu1 : Tendsto (fun k : ℕ ↦ scaledContSeq c t (2 * k + 1)) atTop atTop :=
      tendsto_atTop_mono (scaledContSeq_odd_ge_one_add_sum hc ht) h1
    refine tendsto_atTop_mono (fun k ↦ le_mul_of_one_le_left ?_ (one_le_scaledContSeq hc ht _)) hu1
    exact zero_le_one.trans (one_le_scaledContSeq hc ht _)

private lemma eq_of_integral_inv_one_add_eq {ρ₁ ρ₂ : Measure ℝ}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hIio₁ : ρ₁ (Set.Iio 0) = 0) (hIio₂ : ρ₂ (Set.Iio 0) = 0)
    (heq : ∀ t : ℝ, 0 < t → ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₁ = ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₂) :
    ρ₁ = ρ₂ := by
  refine PaperLib.MeasureTheory.Measure.ext_of_genStieltjesTransform zero_lt_one fun z hz ↦ ?_
  have hc1 : ∀ μ : Measure ℝ, (h : μ (Set.Iio 0) = 0) →
      μ.restrict (Set.Ioo (-3 : ℝ) (-1))ᶜ = μ := fun μ hμ ↦ by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hμ
    simp only [Set.mem_compl_iff, not_not, Set.mem_Ioo, Set.mem_Iio] at hx ⊢
    linarith [hx.2]
  have hball_an : ∀ μ : Measure ℝ, [IsFiniteMeasure μ] → μ (Set.Iio 0) = 0 →
      AnalyticOnNhd ℂ (PaperLib.ProbabilityTheory.cauchyTransform μ) (Metric.ball (-2 : ℂ) 1) := by
    intro μ _ hμ
    have han := ProbabilityTheory.analyticOnNhd_cauchyTransform_compl_Ioo μ (c := (-3 : ℝ))
      (d := (-1 : ℝ)) (by norm_num)
    rw [hc1 μ hμ] at han
    rw [show ((((-3 : ℝ) + (-1 : ℝ)) / 2 : ℝ) : ℂ) = (-2 : ℂ) by norm_num,
      show ((-1 : ℝ) - (-3 : ℝ)) / 2 = (1 : ℝ) by norm_num] at han
    exact han
  have hreal : ∀ x ∈ Set.Ioo ((-2 : ℝ) - 1 / 2) (-2 + 1 / 2),
      PaperLib.ProbabilityTheory.cauchyTransform ρ₁ (x : ℂ) =
        PaperLib.ProbabilityTheory.cauchyTransform ρ₂ (x : ℂ) := by
    intro x hx
    have hx_neg : x < 0 := by linarith [hx.2]
    let t : ℝ := -x⁻¹
    have ht : 0 < t := neg_pos.mpr (inv_lt_zero.mpr hx_neg)
    have hct : ∀ μ : Measure ℝ, PaperLib.ProbabilityTheory.cauchyTransform μ (x : ℂ) =
        -((t : ℂ) * ((∫ u : ℝ, (1 + t * u)⁻¹ ∂μ : ℝ) : ℂ)) := fun μ ↦ by
      rw [PaperLib.ProbabilityTheory.cauchyTransform_eq_integral]
      have hint : ∀ u : ℝ,
          ((x : ℂ) - (u : ℂ))⁻¹ = ((-(t : ℝ) : ℂ)) * (((1 + t * u)⁻¹ : ℝ) : ℂ) :=
        fun u ↦ by
          have h1 : (x : ℝ) = -t⁻¹ := by simp [t]
          have hu : (x : ℝ) - u = -t⁻¹ * (1 + t * u) := by
            rw [h1]
            field_simp [ht.ne']
            ring
          have hreal_inv : (x - u)⁻¹ = (-t) * (1 + t * u)⁻¹ := by
            rw [hu, mul_inv, neg_inv, inv_inv]
          rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, hreal_inv, Complex.ofReal_mul,
            Complex.ofReal_neg]
      simp_rw [hint]
      rw [integral_const_mul, integral_complex_ofReal]
      ring
    rw [hct ρ₁, hct ρ₂, heq t ht]
  have heq_ball : Set.EqOn (PaperLib.ProbabilityTheory.cauchyTransform ρ₁)
      (PaperLib.ProbabilityTheory.cauchyTransform ρ₂) (Metric.ball (-2 : ℂ) 1) :=
    ProbabilityTheory.eqOn_of_preconnected_of_real_Ioo
      (convex_ball (-2 : ℂ) 1).isPreconnected
      (hball_an ρ₁ hIio₁) (hball_an ρ₂ hIio₂)
      (x₀ := -2) (δ := 1 / 2) (by norm_num) (by simp) hreal
  have hUHP_an : ∀ μ : Measure ℝ, [IsFiniteMeasure μ] →
      AnalyticOnNhd ℂ (PaperLib.ProbabilityTheory.cauchyTransform μ) {w : ℂ | 0 < w.im} := by
    intro μ _
    have hfun : PaperLib.ProbabilityTheory.cauchyTransform μ =
        PaperLib.MeasureTheory.genStieltjesTransform 1 μ := by
      funext w
      rw [PaperLib.ProbabilityTheory.cauchyTransform_def,
        PaperLib.MeasureTheory.genStieltjesTransform_one_eq_neg_resolventTransform]
    rw [hfun]
    exact PaperLib.MeasureTheory.analyticOnNhd_genStieltjesTransform zero_le_one
  let w₀ : ℂ := -2 + Complex.I / 2
  have hw₀_ball : w₀ ∈ Metric.ball (-2 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [w₀, Complex.norm_I]
    norm_num
  have hw₀_uhp : w₀ ∈ {w : ℂ | 0 < w.im} := by simp [w₀]
  have hev : PaperLib.ProbabilityTheory.cauchyTransform ρ₁ =ᶠ[𝓝 w₀]
      PaperLib.ProbabilityTheory.cauchyTransform ρ₂ := by
    have hopen : IsOpen (Metric.ball (-2 : ℂ) 1 ∩ {w : ℂ | 0 < w.im}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [hopen.mem_nhds ⟨hw₀_ball, hw₀_uhp⟩] with w hw
    exact heq_ball hw.1
  have heq_uhp : Set.EqOn (PaperLib.ProbabilityTheory.cauchyTransform ρ₁)
      (PaperLib.ProbabilityTheory.cauchyTransform ρ₂) {w : ℂ | 0 < w.im} :=
    (hUHP_an ρ₁).eqOn_of_preconnected_of_frequently_eq (hUHP_an ρ₂)
      (convex_halfSpace_im_gt 0).isPreconnected hw₀_uhp
      (hev.filter_mono nhdsWithin_le_nhds).frequently
  rw [PaperLib.MeasureTheory.genStieltjesTransform_one_eq_neg_resolventTransform,
    PaperLib.MeasureTheory.genStieltjesTransform_one_eq_neg_resolventTransform,
    ← PaperLib.ProbabilityTheory.cauchyTransform_def,
    ← PaperLib.ProbabilityTheory.cauchyTransform_def]
  exact heq_uhp hz

/-- **Stieltjes's (1894) determinacy criterion**: if `ρ₁` and `ρ₂` both represent a normalized
Stieltjes moment sequence `b` (`b 0 = 1`) with `mk b = sFraction α`, `∀ k, 0 < α k`, and
`¬ Summable (stieltjesCFParam α)`, then `ρ₁ = ρ₂`. -/
theorem MeasureTheory.eq_of_representsStieltjesMoment_of_not_summable {ρ₁ ρ₂ : Measure ℝ}
    {b α : ℕ → ℝ} (hρ₁ : RepresentsStieltjesMoment ρ₁ b) (hρ₂ : RepresentsStieltjesMoment ρ₂ b)
    (hα : ∀ k : ℕ, 0 < α k) (hmk : mk b = sFraction α)
    (hdiv : ¬ Summable (stieltjesCFParam α)) :
    ρ₁ = ρ₂ := by
  have := hρ₁.isFiniteMeasure
  have := hρ₂.isFiniteMeasure
  refine eq_of_integral_inv_one_add_eq hρ₁.measure_Iio_zero hρ₂.measure_Iio_zero fun t ht ↦ ?_
  let q_even : ℕ → ℝ := fun k ↦ (sFracDen α (2 * k)).eval (-t) / (sFracNum α (2 * k)).eval (-t)
  let q_odd : ℕ → ℝ :=
    fun k ↦ (sFracDen α (2 * k + 1)).eval (-t) / (sFracNum α (2 * k + 1)).eval (-t)
  have h1_lo : ∀ k, q_odd k ≤ ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₁ := fun k ↦
    sFracDen_div_sFracNum_le_integral_inv_one_add hρ₁ (fun j ↦ (hα j).le) hmk ht k
  have h1_hi : ∀ k, ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₁ ≤ q_even k := fun k ↦
    integral_inv_one_add_le_sFracDen_div_sFracNum hρ₁ (fun j ↦ (hα j).le) hmk ht k
  have h2_lo : ∀ k, q_odd k ≤ ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₂ := fun k ↦
    sFracDen_div_sFracNum_le_integral_inv_one_add hρ₂ (fun j ↦ (hα j).le) hmk ht k
  have h2_hi : ∀ k, ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₂ ≤ q_even k := fun k ↦
    integral_inv_one_add_le_sFracDen_div_sFracNum hρ₂ (fun j ↦ (hα j).le) hmk ht k
  have hdiff : Tendsto (fun k : ℕ ↦ q_even k - q_odd k) atTop (𝓝 0) := by
    simp_rw [q_even, q_odd, sFracDen_div_sFracNum_even_sub_odd hα ht]
    exact tendsto_scaledContSeq_prod_inv_zero
      (fun j ↦ (stieltjesCFParam_pos hα j).le) hdiv ht
  have hdiff_le : ∀ k : ℕ,
      |∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₁ - ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₂| ≤
        q_even k - q_odd k := fun k ↦ by
    rw [abs_le]
    constructor
    · linarith [h1_lo k, h2_hi k]
    · linarith [h1_hi k, h2_lo k]
  have habs0 : |∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₁ - ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ₂| ≤ 0 :=
    ge_of_tendsto hdiff (Eventually.of_forall hdiff_le)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

private lemma inf_support_pos_sFraction_of_ne {ρ₁ ρ₂ : Measure ℝ} {b : ℕ → ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ b) (hρ₂ : RepresentsStieltjesMoment ρ₂ b)
    (hne : ρ₁ ≠ ρ₂) (hb0 : b 0 = 1) :
    ∃ α : ℕ → ℝ, (∀ k : ℕ, 0 < α k) ∧ mk b = sFraction α := by
  have hinf : (Measure.support ρ₁).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hord := hρ₁.representsHamburgerMoment.isHankelPosDefOfOrder_of_ncard_support_eq hfin rfl
    obtain ⟨μ, _, huniq⟩ := existsUnique_representsHamburgerMoment_of_isHankelPosDefOfOrder hord
    exact hne ((huniq ρ₁ hρ₁.representsHamburgerMoment).trans
      (huniq ρ₂ hρ₂.representsHamburgerMoment).symm)
  obtain ⟨c, α, _, hα_nn, _, hmk⟩ :=
    exists_representsStieltjesMoment_iff_sFraction.mp ⟨ρ₁, hρ₁⟩
  have hc1 : c = 1 := by simpa [hb0] using (congrArg (coeff 0) hmk).symm
  subst hc1
  rw [map_one, one_mul] at hmk
  have hpos_ord :=
    hρ₁.representsHamburgerMoment.isHankelPosDefInfiniteOrder_of_infinite_support hinf
  refine ⟨α, fun k ↦ ?_, hmk⟩
  refine lt_of_le_of_ne (hα_nn k) fun h0 ↦ ?_
  let d : ℕ → ℝ := fun j ↦ match j with | 0 => 1 | j' + 1 => α j'
  have hst : stieltjesFraction d = mk b := by
    rw [stieltjesFraction_eq_C_mul_sFraction, hmk]
    simp [d]
  have hdet0 := shiftedHankelDet_stieltjesFraction_zero_coeff_zero (R := ℝ) (c := d)
    (m := k + 1) (n := (k + 1 + 1) / 2 + 1) (by simpa [d] using h0.symm) le_rfl
  rw [hst, shiftedHankelDet_def] at hdet0
  have heqM : shiftedHankelMatrix (mk b) 0 ((k + 1 + 1) / 2 + 1) =
      hankelMatrix b ((k + 1 + 1) / 2 + 1) := by
    ext i j; simp [shiftedHankelMatrix_apply, MeasureTheory.hankelMatrix_apply]
  rw [heqM] at hdet0
  exact (hpos_ord _ (Nat.succ_pos _)).ne' hdet0

/-- If a normalized Stieltjes moment sequence (`b 0 = 1`) is S-indeterminate (`ρ₁ ≠ ρ₂`), then
its S-fraction coefficients are all strictly positive and its Stieltjes parameter sequence is
summable. -/
theorem MeasureTheory.summable_stieltjesCFParam_of_exists_ne {ρ₁ ρ₂ : Measure ℝ} {b : ℕ → ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ b) (hρ₂ : RepresentsStieltjesMoment ρ₂ b)
    (hne : ρ₁ ≠ ρ₂) (hb0 : b 0 = 1) :
    ∃ α : ℕ → ℝ, (∀ k : ℕ, 0 < α k) ∧ mk b = sFraction α ∧
      Summable (stieltjesCFParam α) := by
  obtain ⟨α, hα, hmk⟩ := inf_support_pos_sFraction_of_ne hρ₁ hρ₂ hne hb0
  refine ⟨α, hα, hmk, ?_⟩
  by_contra hdiv
  exact hne (eq_of_representsStieltjesMoment_of_not_summable hρ₁ hρ₂ hα hmk hdiv)

end DeterminacyCriterion
