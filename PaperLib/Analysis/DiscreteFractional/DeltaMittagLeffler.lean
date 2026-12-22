module

public import PaperLib.Analysis.DiscreteFractional.MittagLeffler

import Mathlib.Analysis.Analytic.Binomial

/-!
# Discrete Delta Mittag-Leffler Functions and Kernel Recurrences

This module develops two-parameter discrete delta Mittag-Leffler kernels, forward differences of
falling factorial powers across Gamma poles, and Chu--Vandermonde discrete kernel recurrences under
standard Lean axioms:

1. **Discrete delta Mittag-Leffler function (`Real.discreteDeltaML`)**: defined by
   `∑' k : ℕ, lam ^ k * fallingPow (x + α * k + β - 1) (α * k + β - 1) / Gamma (α * k + β)`,
   with its unconditional shift identity `Real.discreteDeltaML_eq_discreteNablaML` to
   `Real.discreteNablaML`, closed-form evaluations at `lam = 0`, `x = -1`, `x = 0`, and `x = 1`,
   termwise summability for `0 ≤ α, 0 < β, |lam| < 1` and for general `0 < α, β : ℝ, |lam| < 1`
   via tail splitting, and divergence for `0 < α, 1 < |lam|`.
2. **Forward difference of falling powers (`Real.fwdDiff_fallingPow`)**: unit-step forward
   difference law `Δ_t (t^{(υ)}) = υ t^{(υ - 1)}` valid whenever `Γ(t + 1) ≠ 0`, covering all
   denominator Gamma-pole regimes.
3. **Multichoose expansion and Chu--Vandermonde kernel recurrence**: natural-argument series
   representation `Real.discreteDeltaML_eq_tsum_multichoose` and telescoping discrete kernel
   identity `Real.sum_sub_mul_discreteDeltaML_eq`.
4. **Witnesses and sharpness**: concrete evaluations and pole, radius, and parameter-order
   sharpness counterexamples.

## Main declarations

* `Real.discreteDeltaML`, `Real.discreteDeltaML_def`, `Real.discreteDeltaML_eq_discreteNablaML`,
  `Real.discreteDeltaML_zero_lam`, `Real.discreteDeltaML_at_neg_one`,
  `Real.discreteDeltaML_at_zero`, `Real.discreteDeltaML_at_one`,
  `Real.summable_discreteDeltaML_term_of_nonneg`, `Real.summable_discreteDeltaML_term`,
  `Real.not_summable_discreteDeltaML_of_one_lt_abs`: discrete delta Mittag-Leffler kernel,
  evaluations, summability, and divergence.
* `Real.fwdDiff_fallingPow`: unit-step forward difference of `x ↦ fallingPow x υ`.
* `Real.discreteDeltaML_eq_tsum_multichoose`, `Real.sum_sub_mul_discreteDeltaML_eq`:
  multichoose power-series representation and Chu--Vandermonde kernel recurrence.
* `Real.discreteDeltaML_one_half_witness`, `Real.not_summable_discreteDeltaML_two_witness`,
  `Real.fwdDiff_fallingPow_pole_ne`, `Real.not_sum_sub_mul_discreteDeltaML_eq_of_lt`:
  positive evaluations and hypothesis-sharpness witnesses.

## References

* Alberto Cabada, Nikolay D. Dimitrov, Jagan Mohan Jonnalagadda, *Green's Functions and
  Existence of Solutions of Nonlinear Fractional Implicit Difference Equations with Dirichlet
  Boundary Conditions*, arXiv:2212.08851 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Real

section DiscreteDeltaMittagLeffler

/-- Two-parameter discrete delta Mittag-Leffler function
`e_{α, β}(λ, x) = ∑' k : ℕ, λ ^ k * (x + α k + β - 1)^{(α k + β - 1)} / Γ(α k + β)`. -/
noncomputable def discreteDeltaML (α β lam x : ℝ) : ℝ :=
  ∑' k : ℕ, lam ^ k * fallingPow (x + α * k + β - 1) (α * k + β - 1) / Gamma (α * k + β)

/-- Unfolding identity for `Real.discreteDeltaML`. -/
theorem discreteDeltaML_def (α β lam x : ℝ) :
    discreteDeltaML α β lam x =
      ∑' k : ℕ, lam ^ k * fallingPow (x + α * k + β - 1) (α * k + β - 1) / Gamma (α * k + β) := by
  rfl

/-- Unconditional shift bridge from `Real.discreteDeltaML` to `Real.discreteNablaML`:
`discreteDeltaML α β lam x = discreteNablaML α β lam (x + 1)` for all `α, β, lam, x : ℝ`. -/
theorem discreteDeltaML_eq_discreteNablaML (α β lam x : ℝ) :
    discreteDeltaML α β lam x = discreteNablaML α β lam (x + 1) := by
  rw [discreteDeltaML_def, discreteNablaML_def]
  refine tsum_congr fun k ↦ ?_
  rw [risingPow_eq_fallingPow, show (x + 1) + (α * (k : ℝ) + β - 1) - 1 =
    x + α * (k : ℝ) + β - 1 by ring]

/-- Evaluating `discreteDeltaML` at `lam = 0` collapses the series to its `k = 0` term. -/
@[simp, grind =]
theorem discreteDeltaML_zero_lam (α β x : ℝ) :
    discreteDeltaML α β 0 x = fallingPow (x + β - 1) (β - 1) / Gamma β := by
  rw [discreteDeltaML_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Evaluating `discreteDeltaML` at `x = -1` yields `0` for all `α, β, lam : ℝ`. -/
@[simp, grind =]
theorem discreteDeltaML_at_neg_one (α β lam : ℝ) :
    discreteDeltaML α β lam (-1) = 0 := by
  rw [discreteDeltaML_eq_discreteNablaML, show (-1 : ℝ) + 1 = 0 by norm_num,
    discreteNablaML_at_zero]

/-- Closed-form geometric evaluation of `discreteDeltaML` at `x = 0` when `0 ≤ α`, `0 < β`, and
`|lam| < 1`. -/
theorem discreteDeltaML_at_zero {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hlam : |lam| < 1) :
    discreteDeltaML α β lam 0 = (1 - lam)⁻¹ := by
  rw [discreteDeltaML_eq_discreteNablaML, zero_add, discreteNablaML_at_one_eq_inv hα hβ hlam]

/-- Closed-form evaluation of `discreteDeltaML` at `x = 1` when `0 ≤ α`, `0 < β`, and
`|lam| < 1`. -/
theorem discreteDeltaML_at_one {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hlam : |lam| < 1) :
    discreteDeltaML α β lam 1 = α * lam / (1 - lam) ^ 2 + β / (1 - lam) := by
  rw [discreteDeltaML_def]
  have hterm :
      (fun k : ℕ ↦
          lam ^ k * fallingPow (1 + α * (k : ℝ) + β - 1) (α * (k : ℝ) + β - 1) /
            Gamma (α * (k : ℝ) + β)) =
        fun k : ℕ ↦ (α * (k : ℝ) + β) * lam ^ k := by
    ext k
    have hγpos : 0 < α * (k : ℝ) + β := by positivity
    have hΓne : Gamma (α * (k : ℝ) + β) ≠ 0 := (Gamma_pos_of_pos hγpos).ne'
    rw [fallingPow_def, show 1 + α * (k : ℝ) + β - 1 = α * (k : ℝ) + β by ring,
      show α * (k : ℝ) + β + 1 - (α * (k : ℝ) + β - 1) = 2 by ring,
      show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial, Nat.factorial_one,
      Nat.cast_one, div_one, Gamma_add_one hγpos.ne']
    field_simp [hΓne]
  have hmem : lam ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs]
    exact hlam
  have hsum := (hasFPowerSeriesOnBall_ofScalars_mul_add_zero α β).hasSum hmem
  rw [zero_add] at hsum
  have hsum' : HasSum (fun k : ℕ ↦ (α * (k : ℝ) + β) * lam ^ k)
      ((β - α) / (1 - lam) + α / (1 - lam) ^ 2) := by
    refine hsum.congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  rw [hterm, hsum'.tsum_eq]
  have hne : 1 - lam ≠ 0 := by
    intro h
    have : lam = 1 := by linarith
    rw [this, abs_one] at hlam
    exact lt_irrefl _ hlam
  field_simp [hne]
  ring

/-- Termwise summability of the discrete delta Mittag-Leffler series at `x = n` whenever `0 ≤ α`,
`0 < β`, and `|lam| < 1`. -/
theorem summable_discreteDeltaML_term_of_nonneg {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hlam : |lam| < 1) (n : ℕ) :
    Summable (fun k : ℕ ↦
      lam ^ k * fallingPow ((n : ℝ) + α * k + β - 1) (α * k + β - 1) / Gamma (α * k + β)) := by
  have hcongr :
      (fun k : ℕ ↦
          lam ^ k * fallingPow ((n : ℝ) + α * (k : ℝ) + β - 1) (α * (k : ℝ) + β - 1) /
            Gamma (α * (k : ℝ) + β)) =
        fun k : ℕ ↦
          lam ^ k * risingPow ((n : ℝ) + 1) (α * (k : ℝ) + β - 1) / Gamma (α * (k : ℝ) + β) := by
    ext k
    rw [risingPow_eq_fallingPow,
      show (n : ℝ) + 1 + (α * (k : ℝ) + β - 1) - 1 = (n : ℝ) + α * (k : ℝ) + β - 1 by ring]
  rw [hcongr]
  exact summable_discreteNablaML_term hα hβ hlam n

/-- General termwise summability of the discrete delta Mittag-Leffler series at `x = n` for
`0 < α`, arbitrary `β : ℝ`, and `|lam| < 1`, proved by tail splitting at `α * K + β > 0`. -/
theorem summable_discreteDeltaML_term {α : ℝ} (hα : 0 < α) (β : ℝ) {lam : ℝ}
    (hlam : |lam| < 1) (n : ℕ) :
    Summable (fun k : ℕ ↦
      lam ^ k * fallingPow ((n : ℝ) + α * k + β - 1) (α * k + β - 1) / Gamma (α * k + β)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (-β / α)
  have hβ' : 0 < α * (K : ℝ) + β := by
    have hmul : -β < α * (K : ℝ) := (div_lt_iff₀' hα).mp hK
    linarith
  have htail :
      Summable (fun k' : ℕ ↦
        lam ^ (k' + K) *
            fallingPow ((n : ℝ) + α * ((k' + K : ℕ) : ℝ) + β - 1)
              (α * ((k' + K : ℕ) : ℝ) + β - 1) /
            Gamma (α * ((k' + K : ℕ) : ℝ) + β)) := by
    have hs := (summable_discreteDeltaML_term_of_nonneg hα.le hβ' hlam n).mul_left (lam ^ K)
    refine hs.congr fun k' ↦ ?_
    have hexp : α * ((k' + K : ℕ) : ℝ) + β = α * (k' : ℝ) + (α * (K : ℝ) + β) := by
      push_cast
      ring
    have harg : (n : ℝ) + α * ((k' + K : ℕ) : ℝ) + β - 1 =
        (n : ℝ) + α * (k' : ℝ) + (α * (K : ℝ) + β) - 1 := by
      push_cast
      ring
    rw [hexp, harg, pow_add]
    ring
  exact (summable_nat_add_iff K).mp htail

private lemma factorial_le_ascPochhammer_of_one_le (n : ℕ) {γ : ℝ} (hγ : 1 ≤ γ) :
    (n.factorial : ℝ) ≤ (ascPochhammer ℝ n).eval γ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval, mul_comm ((n + 1 : ℕ) : ℝ)]
    refine mul_le_mul ih ?_ (by positivity) ((by positivity : (0 : ℝ) ≤ n.factorial).trans ih)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma one_le_multichoose_of_one_le (n : ℕ) {γ : ℝ} (hγ : 1 ≤ γ) :
    1 ≤ Ring.multichoose γ n := by
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hle := factorial_le_ascPochhammer_of_one_le n hγ
  rw [← hm] at hle
  have hmul : (n.factorial : ℝ) * 1 ≤ (n.factorial : ℝ) * Ring.multichoose γ n := by
    simpa only [mul_one] using hle
  exact le_of_mul_le_mul_left hmul hfac

/-- Divergence of the discrete delta Mittag-Leffler series at `x = n` whenever `0 < α`,
`β : ℝ`, and `1 < |lam|`. -/
theorem not_summable_discreteDeltaML_of_one_lt_abs {α : ℝ} (hα : 0 < α) (β : ℝ) {lam : ℝ}
    (hlam : 1 < |lam|) (n : ℕ) :
    ¬ Summable (fun k : ℕ ↦
      lam ^ k * fallingPow ((n : ℝ) + α * k + β - 1) (α * k + β - 1) / Gamma (α * k + β)) := by
  intro hs
  obtain ⟨K, hK⟩ := exists_nat_ge ((1 - β) / α)
  have htail :
      ∀ k : ℕ, K ≤ k →
        1 ≤ ‖lam ^ k * fallingPow ((n : ℝ) + α * (k : ℝ) + β - 1) (α * (k : ℝ) + β - 1) /
            Gamma (α * (k : ℝ) + β)‖ := by
    intro k hk
    have hK' : 1 ≤ α * (K : ℝ) + β := by
      have hmul : 1 - β ≤ α * (K : ℝ) := (div_le_iff₀' hα).mp hK
      linarith
    have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hγ1 : 1 ≤ α * (k : ℝ) + β := by nlinarith
    have hγpos : 0 < α * (k : ℝ) + β := by linarith
    have hΓne : Gamma (α * (k : ℝ) + β) ≠ 0 := (Gamma_pos_of_pos hγpos).ne'
    have hterm :
        lam ^ k * fallingPow ((n : ℝ) + α * (k : ℝ) + β - 1) (α * (k : ℝ) + β - 1) /
            Gamma (α * (k : ℝ) + β) =
          lam ^ k * Ring.multichoose (α * (k : ℝ) + β) n := by
      rw [mul_div_assoc, ← risingPow_natCast_sub_one_div_Gamma hΓne n, risingPow_eq_fallingPow,
        show (n : ℝ) + 1 + (α * (k : ℝ) + β - 1) - 1 = (n : ℝ) + α * (k : ℝ) + β - 1 by ring]
    have hmc : 1 ≤ Ring.multichoose (α * (k : ℝ) + β) n := one_le_multichoose_of_one_le n hγ1
    have hpow : 1 ≤ |lam| ^ k := one_le_pow₀ hlam.le
    rw [hterm, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hmc)]
    exact one_le_mul_of_one_le_of_one_le hpow hmc
  have hlim :
      Filter.Tendsto (fun k : ℕ ↦
          ‖lam ^ k * fallingPow ((n : ℝ) + α * (k : ℝ) + β - 1) (α * (k : ℝ) + β - 1) /
              Gamma (α * (k : ℝ) + β)‖)
        Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ‖lam ^ k * fallingPow ((n : ℝ) + α * (k : ℝ) + β - 1) (α * (k : ℝ) + β - 1) /
          Gamma (α * (k : ℝ) + β)‖ < 1 :=
    hlim.eventually (gt_mem_nhds one_pos)
  obtain ⟨k, hklt, hkge⟩ := (hev.and (Filter.eventually_ge_atTop K)).exists
  linarith [htail k hkge]

/-- Unit-step forward difference of the falling factorial power:
`fwdDiff 1 (fallingPow · υ) t = υ * fallingPow t (υ - 1)` whenever `Γ(t + 1) ≠ 0`, holding
across all nonpositive-integer pole regimes of `t + 1 - υ`. -/
theorem fwdDiff_fallingPow {t : ℝ} (ht : Gamma (t + 1) ≠ 0) (υ : ℝ) :
    fwdDiff (1 : ℝ) (fun x ↦ fallingPow x υ) t = υ * fallingPow t (υ - 1) := by
  rw [fwdDiff, fallingPow_def, fallingPow_def, fallingPow_def]
  have ht1 : t + 1 ≠ 0 := fun h ↦ ht (h ▸ Gamma_zero)
  have hGt2 : Gamma (t + 1 + 1) = (t + 1) * Gamma (t + 1) := Gamma_add_one ht1
  by_cases hG : Gamma (t + 1 - υ) = 0
  · obtain ⟨k, hk⟩ := (Gamma_eq_zero_iff (t + 1 - υ)).mp hG
    cases k with
    | zero =>
      have h0 : t + 1 - υ = 0 := by simpa using hk
      have h1 : t + 1 + 1 - υ = 1 := by linarith
      have h2 : t + 1 - (υ - 1) = 1 := by linarith
      have hυ : υ = t + 1 := by linarith
      rw [h1, h2, h0, hGt2, Gamma_zero, Gamma_one, div_zero, sub_zero, div_one, div_one, hυ]
    | succ k =>
      have h1 : t + 1 + 1 - υ = -((k : ℕ) : ℝ) := by
        push_cast at hk
        linarith
      have h2 : t + 1 - (υ - 1) = -((k : ℕ) : ℝ) := by
        push_cast at hk
        linarith
      rw [h1, h2, hk, Gamma_neg_nat_eq_zero, Gamma_neg_nat_eq_zero]
      simp
  · have hz0 : t + 1 - υ ≠ 0 := fun h ↦ hG (h ▸ Gamma_zero)
    have hGz1 : Gamma (t + 1 - υ + 1) = (t + 1 - υ) * Gamma (t + 1 - υ) := Gamma_add_one hz0
    rw [show t + 1 + 1 - υ = t + 1 - υ + 1 by ring,
      show t + 1 - (υ - 1) = t + 1 - υ + 1 by ring, hGt2, hGz1]
    field_simp [hG, hz0]
    ring

/-- Expansion of `discreteDeltaML α β lam m` at natural numbers `m : ℕ` as a multichoose power
series whenever `0 ≤ α` and `0 < β`. -/
theorem discreteDeltaML_eq_tsum_multichoose {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (lam : ℝ)
    (m : ℕ) :
    discreteDeltaML α β lam m = ∑' k : ℕ, lam ^ k * Ring.multichoose (α * k + β) m := by
  rw [discreteDeltaML_def]
  refine tsum_congr fun k ↦ ?_
  have hγpos : 0 < α * (k : ℝ) + β := by positivity
  have hΓne : Gamma (α * (k : ℝ) + β) ≠ 0 := (Gamma_pos_of_pos hγpos).ne'
  rw [mul_div_assoc, ← risingPow_natCast_sub_one_div_Gamma hΓne m, risingPow_eq_fallingPow,
    show (m : ℝ) + 1 + (α * (k : ℝ) + β - 1) - 1 = (m : ℝ) + α * (k : ℝ) + β - 1 by ring]

private lemma ascPochhammer_nonneg_and_le_of_nonneg (m : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ (ascPochhammer ℝ m).eval γ ∧ (ascPochhammer ℝ m).eval γ ≤ (γ + m) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    have hle : γ + (m : ℝ) ≤ γ + ((m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h1 : (ascPochhammer ℝ m).eval γ ≤ (γ + ((m + 1 : ℕ) : ℝ)) ^ m :=
      ih.2.trans (pow_le_pow_left₀ (by positivity) hle m)
    exact ⟨mul_nonneg ih.1 (by positivity), mul_le_mul h1 hle (by positivity) (by positivity)⟩

private lemma multichoose_nonneg_and_le_of_nonneg (m : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ Ring.multichoose γ m ∧ Ring.multichoose γ m ≤ (γ + m) ^ m / (m.factorial : ℝ) := by
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  obtain ⟨hnn, hle⟩ := ascPochhammer_nonneg_and_le_of_nonneg m hγ
  rw [← hm] at hnn hle
  exact ⟨nonneg_of_mul_nonneg_right hnn hfac, (le_div_iff₀' hfac).mpr hle⟩

private lemma summable_lam_pow_mul_multichoose_mul {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : |lam| < 1)
    (m : ℕ) :
    Summable (fun k : ℕ ↦ lam ^ k * Ring.multichoose (δ * k) m) := by
  let C : ℝ := (δ + m) ^ m / (m.factorial : ℝ)
  have hpow : Summable (fun k : ℕ ↦ C * ((k : ℝ) + 1) ^ m * |lam| ^ k) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * |lam| ^ k) := by
      have h := summable_norm_pow_mul_geometric_of_norm_lt_one m (r := |lam|) (by simpa using hlam)
      refine h.congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    have hshift : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * |lam| ^ (k + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    rcases eq_or_ne lam 0 with rfl | hlam0
    · simp only [abs_zero]
      exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        have hk0 : k ≠ 0 := by simpa using hk
        simp [zero_pow hk0]
    · have hdiv : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * |lam| ^ k) := by
        have hmul := hshift.mul_left |lam|⁻¹
        refine hmul.congr fun k ↦ ?_
        have hne : |lam| ≠ 0 := abs_ne_zero.mpr hlam0
        rw [pow_succ']
        field_simp [hne]
      simpa [mul_assoc] using hdiv.mul_left C
  refine Summable.of_norm_bounded hpow fun k ↦ ?_
  have hγ : 0 ≤ δ * (k : ℝ) := mul_nonneg hδ (Nat.cast_nonneg k)
  obtain ⟨hnn, hle⟩ := multichoose_nonneg_and_le_of_nonneg m hγ
  have hbd : δ * (k : ℝ) + (m : ℝ) ≤ (δ + m) * ((k : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hle' : Ring.multichoose (δ * (k : ℝ)) m ≤ C * ((k : ℝ) + 1) ^ m := by
    calc Ring.multichoose (δ * (k : ℝ)) m
        ≤ (δ * (k : ℝ) + m) ^ m / (m.factorial : ℝ) := hle
      _ ≤ ((δ + m) * ((k : ℝ) + 1)) ^ m / (m.factorial : ℝ) := by
          gcongr
      _ = C * ((k : ℝ) + 1) ^ m := by
          dsimp only [C]
          rw [mul_pow, div_mul_eq_mul_div]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
  calc |lam| ^ k * Ring.multichoose (δ * (k : ℝ)) m
      ≤ |lam| ^ k * (C * ((k : ℝ) + 1) ^ m) := mul_le_mul_of_nonneg_left hle' (by positivity)
    _ = C * ((k : ℝ) + 1) ^ m * |lam| ^ k := by ring

/-- Chu--Vandermonde kernel recurrence for `discreteDeltaML`: for `0 < υ`, `μ ≤ υ`, `|lam| < 1`,
and `m : ℕ`, the finite convolution of `multichoose (-υ) j - lam * multichoose (-μ) j` with
`discreteDeltaML (υ - μ) υ lam (m - j)` equals `1` at `m = 0` and `0` for `m > 0`. -/
theorem sum_sub_mul_discreteDeltaML_eq {υ μ lam : ℝ} (hυ : 0 < υ) (hμυ : μ ≤ υ) (hlam : |lam| < 1)
    (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
          discreteDeltaML (υ - μ) υ lam (m - j : ℕ) =
      if m = 0 then 1 else 0 := by
  have hα : 0 ≤ υ - μ := sub_nonneg.mpr hμυ
  have hterm_sum : ∀ n : ℕ,
      Summable (fun k : ℕ ↦ lam ^ k * Ring.multichoose ((υ - μ) * k + υ) n) := by
    intro n
    have hs := summable_discreteDeltaML_term_of_nonneg hα hυ hlam n
    refine hs.congr fun k ↦ ?_
    have hγpos : 0 < (υ - μ) * (k : ℝ) + υ := by positivity
    have hΓne : Gamma ((υ - μ) * (k : ℝ) + υ) ≠ 0 := (Gamma_pos_of_pos hγpos).ne'
    rw [mul_div_assoc, ← risingPow_natCast_sub_one_div_Gamma hΓne n, risingPow_eq_fallingPow,
      show (n : ℝ) + 1 + ((υ - μ) * (k : ℝ) + υ - 1) - 1 =
        (n : ℝ) + (υ - μ) * (k : ℝ) + υ - 1 by ring]
  have hsum_j : ∀ j ∈ Finset.range (m + 1),
      Summable (fun k : ℕ ↦
        (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
          (lam ^ k * Ring.multichoose ((υ - μ) * k + υ) (m - j))) :=
    fun j _ ↦ (hterm_sum (m - j)).mul_left _
  have hrewrite :
      ∑ j ∈ Finset.range (m + 1),
          (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
            discreteDeltaML (υ - μ) υ lam (m - j : ℕ) =
        ∑ j ∈ Finset.range (m + 1), ∑' k : ℕ,
          (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
            (lam ^ k * Ring.multichoose ((υ - μ) * k + υ) (m - j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [discreteDeltaML_eq_tsum_multichoose hα hυ lam (m - j), ← tsum_mul_left]
  let f : ℕ → ℝ := fun k ↦ lam ^ k * Ring.multichoose ((υ - μ) * k) m
  have hf : Summable f := summable_lam_pow_mul_multichoose_mul hα hlam m
  have htele :
      ∑' k : ℕ, ∑ j ∈ Finset.range (m + 1),
          (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
            (lam ^ k * Ring.multichoose ((υ - μ) * k + υ) (m - j)) =
        ∑' k : ℕ, (f k - f (k + 1)) := by
    refine tsum_congr fun k ↦ ?_
    have hsplit :
        ∑ j ∈ Finset.range (m + 1),
            (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
              (lam ^ k * Ring.multichoose ((υ - μ) * k + υ) (m - j)) =
          lam ^ k * ∑ j ∈ Finset.range (m + 1),
              Ring.multichoose (-υ) j * Ring.multichoose ((υ - μ) * k + υ) (m - j) -
            lam ^ (k + 1) * ∑ j ∈ Finset.range (m + 1),
              Ring.multichoose (-μ) j * Ring.multichoose ((υ - μ) * k + υ) (m - j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsplit, ← Ring.multichoose_add_eq_sum_range (-υ) ((υ - μ) * k + υ) m,
      ← Ring.multichoose_add_eq_sum_range (-μ) ((υ - μ) * k + υ) m]
    have h1 : -υ + ((υ - μ) * (k : ℝ) + υ) = (υ - μ) * (k : ℝ) := by ring
    have h2 : -μ + ((υ - μ) * (k : ℝ) + υ) = (υ - μ) * ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h1, h2]
  rw [hrewrite, ← Summable.tsum_finsetSum hsum_j, htele,
    hf.tsum_sub ((summable_nat_add_iff 1).mpr hf), hf.tsum_eq_zero_add, add_sub_cancel_right]
  dsimp only [f]
  rw [pow_zero, one_mul, Nat.cast_zero, mul_zero]
  cases m with
  | zero => simp
  | succ m => simp [Ring.multichoose_zero_succ]

end DiscreteDeltaMittagLeffler

section Witnesses

/-- Positive evaluation witness for `discreteDeltaML`: at `α = 1 / 2`, `β = 1`, `lam = 1 / 2`,
`discreteDeltaML (1 / 2) 1 (1 / 2) 0 = 2` and `discreteDeltaML (1 / 2) 1 (1 / 2) 1 = 3`. -/
theorem discreteDeltaML_one_half_witness :
    discreteDeltaML (1 / 2) 1 (1 / 2) 0 = 2 ∧ discreteDeltaML (1 / 2) 1 (1 / 2) 1 = 3 := by
  rw [discreteDeltaML_at_zero (by norm_num) (by norm_num) (by norm_num),
    discreteDeltaML_at_one (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Divergence witness for `discreteDeltaML` outside the unit disk: at `α = 1`, `β = 1`,
`lam = 2`, `n = 0`, the series fails to be summable. -/
theorem not_summable_discreteDeltaML_two_witness :
    ¬ Summable (fun k : ℕ ↦
      (2 : ℝ) ^ k * fallingPow ((0 : ℕ) + 1 * (k : ℝ) + 1 - 1) (1 * (k : ℝ) + 1 - 1) /
        Gamma (1 * (k : ℝ) + 1)) :=
  not_summable_discreteDeltaML_of_one_lt_abs (by norm_num : (0 : ℝ) < 1) 1
    (by norm_num : 1 < |(2 : ℝ)|) 0

/-- Pole-guard sharpness witness for `fwdDiff_fallingPow`: at `t = -1` and `υ = -1` (where
`Gamma (t + 1) = Gamma 0 = 0`), `fwdDiff 1 (fallingPow · (-1)) (-1) = 1 ≠ 0 =
(-1) * fallingPow (-1) (-1 - 1)`. -/
theorem fwdDiff_fallingPow_pole_ne :
    Gamma ((-1 : ℝ) + 1) = 0 ∧
      fwdDiff (1 : ℝ) (fun x ↦ fallingPow x (-1)) (-1) ≠ (-1 : ℝ) * fallingPow (-1) (-1 - 1) := by
  refine ⟨by simp, ?_⟩
  have hG2 : Gamma (2 : ℝ) = 1 := by simp
  rw [fwdDiff, fallingPow_def, fallingPow_def, fallingPow_def,
    show (-1 : ℝ) + 1 + 1 - (-1) = 2 by norm_num,
    show (-1 : ℝ) + 1 - (-1 - 1) = 2 by norm_num, hG2]
  simp [Gamma_zero, Gamma_one]

/-- Order-condition sharpness witness for `sum_sub_mul_discreteDeltaML_eq`: when `υ = 2 < 3 = μ`,
`0 < υ` and `|lam| < 1` hold, yet the kernel recurrence fails at `lam = 1 / 2, m = 0`
(`3 / 4 ≠ 1`). -/
theorem not_sum_sub_mul_discreteDeltaML_eq_of_lt :
    (1 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ |(1 / 2 : ℝ)| < 1 ∧
      ∑ j ∈ Finset.range (0 + 1),
          (Ring.multichoose (-(2 : ℝ)) j - (1 / 2 : ℝ) * Ring.multichoose (-(3 : ℝ)) j) *
            discreteDeltaML ((2 : ℝ) - 3) 2 (1 / 2) (0 - j : ℕ) ≠
        if (0 : ℕ) = 0 then 1 else 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero, Ring.multichoose_zero_right,
    Ring.multichoose_zero_right]
  have hml : discreteDeltaML (-1) 2 (1 / 2) 0 = 3 / 2 := by
    rw [discreteDeltaML_def]
    have hsplit :
        (∑' k : ℕ, (1 / 2 : ℝ) ^ k *
            fallingPow (0 + (-1 : ℝ) * (k : ℝ) + 2 - 1) ((-1 : ℝ) * (k : ℝ) + 2 - 1) /
              Gamma ((-1 : ℝ) * (k : ℝ) + 2)) =
          ∑ k ∈ Finset.range 2, (1 / 2 : ℝ) ^ k *
              fallingPow (0 + (-1 : ℝ) * (k : ℝ) + 2 - 1) ((-1 : ℝ) * (k : ℝ) + 2 - 1) /
                Gamma ((-1 : ℝ) * (k : ℝ) + 2) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := by
        simp only [Finset.mem_range, not_lt] at hk
        exact hk
      have harg : (-1 : ℝ) * (k : ℝ) + 2 = -((k - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk2]
        ring
      rw [harg, Gamma_neg_nat_eq_zero, div_zero]
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one]
    simp [fallingPow_def]
    norm_num
  norm_num [hml]

end Witnesses

end Real
