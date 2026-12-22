module

public import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry

/-!
# Chvátal–Hoeffding KL and Sub-Gaussian Upper-Tail Bounds for the Hypergeometric Distribution

This module establishes Chvátal's Kullback–Leibler upper-tail inequality and Hoeffding's
sub-Gaussian upper-tail bound for `TauCeti.Probability.hypergeometricMeasure`:

- **Binary Pinsker inequality**: For `p ∈ (0, 1)` and `q ∈ [0, 1]`,
  `2 * (q - p) ^ 2 ≤ InformationTheory.binaryKLDiv q p`, obtained from Massart's rational
  variance-sensitive bound `InformationTheory.massartKLBound_le_binaryKLDiv` via the quadratic
  maximum `u * (1 - u) ≤ 1 / 4`.
- **Exponential KL product identity**: For `p, q ∈ (0, 1)`,
  `Real.exp (-InformationTheory.binaryKLDiv q p) = (p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q)`.
- **Chvátal's KL upper-tail inequality**: For `0 < M < N`, `n ≤ N`, and `0 < t` with
  `p + t < 1` where `p = (M : ℝ) / N`,
  `(hypergeometricMeasure N M n).real {k : ℕ | (p + t) * n ≤ k} ≤
    ((p / (p + t)) ^ (p + t) * ((1 - p) / (1 - p - t)) ^ (1 - p - t)) ^ n =
    Real.exp (-n * InformationTheory.binaryKLDiv (p + t) p)`.
- **Hoeffding's sub-Gaussian upper-tail bound**: For all `M ≤ N`, `n ≤ N`, and `0 ≤ t`,
  `(hypergeometricMeasure N M n).real {k : ℕ | ((M : ℝ) / N + t) * n ≤ k} ≤
    Real.exp (-2 * t ^ 2 * n)`.

## Main declarations

- `InformationTheory.two_mul_sq_le_binaryKLDiv`: Pinsker's quadratic lower bound on
  `binaryKLDiv`.
- `InformationTheory.exp_neg_binaryKLDiv_eq_rpow`: exponential product formula for
  `Real.exp (-binaryKLDiv q p)`.
- `TauCeti.Probability.hypergeometricMeasure_real_ge_le_exp_neg_mul_binaryKLDiv`: Chvátal's
  Kullback–Leibler upper-tail bound for `hypergeometricMeasure`.
- `TauCeti.Probability.hypergeometricMeasure_hoeffding_upper_tail`: Hoeffding's sub-Gaussian
  upper-tail bound for `hypergeometricMeasure`.
- `TauCeti.Probability.exists_nontrivial_hypergeometric_hoeffding_witness`,
  `TauCeti.Probability.exists_hypergeometric_hoeffding_sharpness`: non-vacuity and sharpness
  witnesses.

## References

* Anne-Marie George, *Hypergeometric Distribution Revisited: Tail Inequalities, Confidence
  Bounds and Sample Sizes*, arXiv:2405.06722 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-- **Binary Pinsker inequality**: for all `q ∈ Set.Icc (0 : ℝ) 1` and `p ∈ Set.Ioo (0 : ℝ) 1`,
`2 * (q - p) ^ 2 ≤ binaryKLDiv q p`. -/
theorem two_mul_sq_le_binaryKLDiv {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (q - p) ^ 2 ≤ binaryKLDiv q p := by
  refine le_trans ?_ (massartKLBound_le_binaryKLDiv hq hp)
  rw [massartKLBound_def]
  set u : ℝ := (q + 2 * p) / 3
  have hu_pos : 0 < u := by dsimp [u]; linarith [hq.1, hp.1]
  have hu_lt_one : u < 1 := by dsimp [u]; linarith [hq.2, hp.2]
  have hden_pos : 0 < 2 * u * (1 - u) := by
    have : 0 < 1 - u := sub_pos.mpr hu_lt_one
    positivity
  have hden_le : 2 * u * (1 - u) ≤ (1 / 2 : ℝ) := by
    nlinarith [sq_nonneg (2 * u - 1)]
  rw [le_div_iff₀ hden_pos]
  nlinarith [sq_nonneg (q - p)]

/-- **Exponential product representation of binary KL divergence**: for all
`q, p ∈ Set.Ioo (0 : ℝ) 1`,
`Real.exp (-binaryKLDiv q p) = (p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q)`. -/
theorem exp_neg_binaryKLDiv_eq_rpow {q p : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-binaryKLDiv q p) = (p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q) := by
  have hq0 : 0 < q := hq.1
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have h1 : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div hp0.ne' hq0.ne', Real.log_div hq0.ne' hp0.ne']
    ring
  have h2 : Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) := by
    rw [Real.log_div hp1.ne' hq1.ne', Real.log_div hq1.ne' hp1.ne']
    ring
  rw [rpow_def_of_pos (div_pos hp0 hq0), rpow_def_of_pos (div_pos hp1 hq1), ← Real.exp_add]
  congr 1
  rw [binaryKLDiv_def, h1, h2]
  ring

end InformationTheory

namespace TauCeti.Probability

private lemma chvatal_binomial_mgf_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : p < q) (hq1 : q < 1) (n : ℕ) :
    let s : ℝ := Real.log ((q * (1 - p)) / (p * (1 - q)))
    0 ≤ s ∧
      Real.exp (-s * (q * (n : ℝ))) * (1 - p + p * Real.exp s) ^ n =
        ((p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q)) ^ n := by
  intro s
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hq0' : 0 < q := hp0.trans hq0
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hratio_pos : 0 < (q * (1 - p)) / (p * (1 - q)) := by positivity
  have hratio_gt_one : 1 < (q * (1 - p)) / (p * (1 - q)) := by
    rw [one_lt_div (by positivity)]
    nlinarith
  refine ⟨Real.log_nonneg hratio_gt_one.le, ?_⟩
  have hexp_s : Real.exp s = (q * (1 - p)) / (p * (1 - q)) := Real.exp_log hratio_pos
  have hbase : 1 - p + p * Real.exp s = (1 - p) / (1 - q) := by
    rw [hexp_s, eq_div_iff hq1'.ne']
    have hcancel : p * (q * (1 - p) / (p * (1 - q))) * (1 - q) = q * (1 - p) := by
      have hden : p * (1 - q) ≠ 0 := mul_ne_zero hp0.ne' hq1'.ne'
      calc
        p * (q * (1 - p) / (p * (1 - q))) * (1 - q)
          = (p * (1 - q)) * (q * (1 - p) / (p * (1 - q))) := by ring
        _ = q * (1 - p) := mul_div_cancel₀ _ hden
    linarith [show (1 - p) * (1 - q) + q * (1 - p) = 1 - p by ring]
  have hstep : Real.exp (-s * q) * ((1 - p) / (1 - q)) =
      (p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q) := by
    rw [rpow_def_of_pos (div_pos hp0 hq0'), rpow_def_of_pos (div_pos hp1' hq1'),
      ← Real.exp_log (div_pos hp1' hq1'), ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hs_eq : s = Real.log (q / p) + Real.log ((1 - p) / (1 - q)) := by
      dsimp [s]
      have hdiv_eq : (q * (1 - p)) / (p * (1 - q)) = (q / p) * ((1 - p) / (1 - q)) := by
        field_simp [hp0.ne', hq1'.ne']
      rw [hdiv_eq, Real.log_mul (div_pos hq0' hp0).ne' (div_pos hp1' hq1').ne']
    have hlog_inv : Real.log (q / p) = -Real.log (p / q) := by
      rw [Real.log_div hq0'.ne' hp0.ne', Real.log_div hp0.ne' hq0'.ne']
      ring
    rw [hs_eq, hlog_inv, Real.log_exp]
    ring
  rw [show -s * (q * (n : ℝ)) = (n : ℝ) * (-s * q) by ring, Real.exp_natCast_mul,
    hbase, ← mul_pow, hstep]

/-- **Chvátal's Kullback–Leibler upper-tail inequality for `hypergeometricMeasure`**: for
`0 < M < N`, `n ≤ N`, `0 < t`, and `p + t < 1` where `p = (M : ℝ) / N`,
`(hypergeometricMeasure N M n).real {k : ℕ | (p + t) * n ≤ k} ≤
  ((p / (p + t)) ^ (p + t) * ((1 - p) / (1 - p - t)) ^ (1 - p - t)) ^ n`
and the middle quantity equals `Real.exp (-n * InformationTheory.binaryKLDiv (p + t) p)`. -/
theorem hypergeometricMeasure_real_ge_le_exp_neg_mul_binaryKLDiv
    {N M n : ℕ} (hM0 : 0 < M) (hMN : M < N) (hn : n ≤ N) {t : ℝ} (ht0 : 0 < t)
    (ht1 : (M : ℝ) / N + t < 1) :
    let p : ℝ := (M : ℝ) / N
    (hypergeometricMeasure N M n).real {k : ℕ | (p + t) * (n : ℝ) ≤ (k : ℝ)} ≤
      ((p / (p + t)) ^ (p + t) * ((1 - p) / (1 - p - t)) ^ (1 - p - t)) ^ n ∧
    ((p / (p + t)) ^ (p + t) * ((1 - p) / (1 - p - t)) ^ (1 - p - t)) ^ n =
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv (p + t) p) := by
  intro p
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hM0.trans hMN)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hM0) hN_pos
  have hp1 : p < 1 := (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hMN)
  set q : ℝ := p + t
  have hq_gt : p < q := by dsimp [q]; linarith
  have hq0 : 0 < q := hp0.trans hq_gt
  have hq1 : q < 1 := ht1
  have hsub : 1 - p - t = 1 - q := by dsimp [q]; ring
  have hkl_eq : ((p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q)) ^ n =
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv q p) := by
    rw [← InformationTheory.exp_neg_binaryKLDiv_eq_rpow ⟨hq0, hq1⟩ ⟨hp0, hp1⟩,
      ← Real.exp_natCast_mul]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · set s : ℝ := Real.log ((q * (1 - p)) / (p * (1 - q)))
    obtain ⟨hs0, hprod⟩ := chvatal_binomial_mgf_bound hp0 hp1 hq_gt hq1 n
    let pUnit : unitInterval := ⟨p, hp0.le, hp1.le⟩
    let μCast : Measure ℝ := (hypergeometricMeasure N M n).map (Nat.cast : ℕ → ℝ)
    have _ := isProbabilityMeasure_hypergeometricMeasure hMN.le hn
    have hmeas_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
    have hint : Integrable (fun x : ℝ ↦ Real.exp (s * x)) μCast :=
      integrable_map_cast_hypergeometricMeasure (fun x : ℝ ↦ Real.exp (s * x)) N M n
    have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μCast)
      (X := id) (q * (n : ℝ)) hs0 hint
    have hmgf_le : mgf id μCast s ≤ (1 - p + p * Real.exp s) ^ n := by
      refine (mgf_id_map_cast_hypergeometricMeasure_le_binomial hMN.le hn
        (p := pUnit) rfl s).trans_eq ?_
      exact mgf_id_map_cast_binomial n pUnit s
    have hset : (hypergeometricMeasure N M n).real {k : ℕ | q * (n : ℝ) ≤ (k : ℝ)} =
        μCast.real {x : ℝ | q * (n : ℝ) ≤ x} := by
      dsimp [μCast]
      change ((hypergeometricMeasure N M n) ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici (q * (n : ℝ)))).toReal =
        ((hypergeometricMeasure N M n).map (Nat.cast : ℕ → ℝ) (Set.Ici (q * (n : ℝ)))).toReal
      rw [Measure.map_apply hmeas_cast measurableSet_Ici]
    rw [hset]
    refine hmarkov.trans ?_
    refine (mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)).trans ?_
    rw [hprod, hsub]
  · rw [hsub]
    exact hkl_eq

/-- **Hoeffding's sub-Gaussian upper-tail inequality for `hypergeometricMeasure`**: for all
`M ≤ N`, `n ≤ N`, and `0 ≤ t`,
`(hypergeometricMeasure N M n).real {k : ℕ | ((M : ℝ) / N + t) * n ≤ k} ≤
  Real.exp (-2 * t ^ 2 * n)`. -/
theorem hypergeometricMeasure_hoeffding_upper_tail {N M n : ℕ} (hM : M ≤ N) (hn : n ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    (hypergeometricMeasure N M n).real {k : ℕ | ((M : ℝ) / N + t) * (n : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  set p : ℝ := (M : ℝ) / N
  by_cases hn0 : n = 0
  · subst hn0
    simp only [CharP.cast_eq_zero, mul_zero, Real.exp_zero]
    have _ := isProbabilityMeasure_hypergeometricMeasure hM hn
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  by_cases ht0 : t = 0
  · subst ht0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      Real.exp_zero]
    have _ := isProbabilityMeasure_hypergeometricMeasure hM hn
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hN_pos : 0 < N := hn_pos.trans_le hn
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  by_cases hM0 : M = 0
  · subst hM0
    have hset : (hypergeometricMeasure N 0 n).real
        {k : ℕ | ((0 : ℕ) / (N : ℝ) + t) * (n : ℝ) ≤ (k : ℝ)} = 0 := by
      rw [hypergeometricMeasure_zero_marked hn, Measure.real,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
      simp [not_le.mpr (mul_pos ht_pos (Nat.cast_pos.mpr hn_pos))]
    dsimp [p]
    rw [hset]
    exact Real.exp_nonneg _
  by_cases hMN : M = N
  · subst hMN
    have hset : (hypergeometricMeasure M M n).real
        {k : ℕ | ((M : ℝ) / (M : ℝ) + t) * (n : ℝ) ≤ (k : ℝ)} = 0 := by
      rw [hypergeometricMeasure_full_marked hn, Measure.real,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
      have hnot : n ∉ {k : ℕ | ((M : ℝ) / (M : ℝ) + t) * (n : ℝ) ≤ (k : ℝ)} := by
        simp only [Set.mem_ofPred_eq, div_self hN_cast_pos.ne', not_le]
        nlinarith [Nat.cast_pos (α := ℝ).mpr hn_pos]
      simp [hnot]
    dsimp [p]
    rw [hset]
    exact Real.exp_nonneg _
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
  have hM_lt : M < N := lt_of_le_of_ne hM hMN
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hM_pos) hN_cast_pos,
      (div_lt_one hN_cast_pos).mpr (Nat.cast_lt.mpr hM_lt)⟩
  by_cases hpt : p + t < 1
  · obtain ⟨h1, h2⟩ := hypergeometricMeasure_real_ge_le_exp_neg_mul_binaryKLDiv
      hM_pos hM_lt hn ht_pos hpt
    refine (h1.trans_eq h2).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hq_mem : p + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp_mem.1], hpt.le⟩
    have hpinsker := InformationTheory.two_mul_sq_le_binaryKLDiv hq_mem hp_mem
    have hsub_eq : p + t - p = t := add_sub_cancel_left p t
    rw [hsub_eq] at hpinsker
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · push Not at hpt
    by_cases hpt_eq : p + t = 1
    · have hset_eq : {k : ℕ | (p + t) * (n : ℝ) ≤ (k : ℝ)} = {k : ℕ | n ≤ k} := by
        ext k
        simp only [Set.mem_ofPred_eq, hpt_eq, one_mul, Nat.cast_le]
      rw [hset_eq]
      have hmeas_n : (hypergeometricMeasure N M n).real {k : ℕ | n ≤ k} =
          (hypergeometricMeasure N M n).real {n} := by
        rw [Measure.real, Measure.real, hypergeometricMeasure_eq_sum_dirac hM]
        simp only [sum_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
        congr 1
        simp only [Pi.one_apply]
        rw [Finset.sum_range_succ]
        have hprev : ∑ x ∈ Finset.range n,
            hypergeometricWeight N M n x * (if x ∈ {k : ℕ | n ≤ k} then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxn : x ∉ {k : ℕ | n ≤ k} := by
            simp only [Set.mem_ofPred_eq, not_le]
            exact Finset.mem_range.mp hx
          simp [hxn]
        rw [hprev]
        simp
      rw [hmeas_n, hypergeometricMeasure_real_singleton hM n]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hchoose_le : (M.choose n : ℝ) / (N.choose n : ℝ) ≤ p ^ n := by
        by_cases hMn : n ≤ M
        · have hind : ∀ k ≤ M, (M.choose k : ℝ) / (N.choose k : ℝ) ≤ p ^ k := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ih =>
              have hkM : k < M := Nat.lt_of_succ_le hk
              have hkN : k < N := hkM.trans hM_lt
              have hchooseN_pos : (0 : ℝ) < (N.choose k : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos hkN.le)
              have hchooseN1_pos : (0 : ℝ) < (N.choose (k + 1) : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos (hkN.trans_le (le_refl N)))
              have hstepM : (M.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
                  (M.choose k : ℝ) * ((M - k : ℕ) : ℝ) := by
                exact_mod_cast Nat.choose_succ_right_eq M k
              have hstepN : (N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
                  (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by
                exact_mod_cast Nat.choose_succ_right_eq N k
              have hratio_step : (M.choose (k + 1) : ℝ) / (N.choose (k + 1) : ℝ) =
                  ((M.choose k : ℝ) / (N.choose k : ℝ)) *
                    (((M - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ)) := by
                have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
                have hNk_ne : ((N - k : ℕ) : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hkN)
                rw [div_mul_div_comm, div_eq_div_iff hchooseN1_pos.ne'
                  (mul_ne_zero hchooseN_pos.ne' hNk_ne)]
                calc
                  (M.choose (k + 1) : ℝ) * ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ))
                    = (M.choose (k + 1) : ℝ) * ((N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
                        rw [hstepN]
                  _ = ((M.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (N.choose (k + 1) : ℝ) := by
                        ring
                  _ = ((M.choose k : ℝ) * ((M - k : ℕ) : ℝ)) * (N.choose (k + 1) : ℝ) := by
                        rw [hstepM]
              have hsub_le : ((M - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) ≤ p := by
                have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) :=
                  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkN)
                rw [div_le_div_iff₀ hNk_pos hN_cast_pos,
                  Nat.cast_sub hkM.le, Nat.cast_sub hkN.le]
                nlinarith [Nat.cast_le (α := ℝ).mpr hM_lt.le]
              rw [hratio_step, pow_succ]
              exact mul_le_mul (ih hkM.le) hsub_le
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (pow_nonneg hp_mem.1.le k)
          exact hind n hMn
        · push Not at hMn
          rw [Nat.choose_eq_zero_of_lt hMn]
          simp [pow_nonneg hp_mem.1.le]
      refine hchoose_le.trans ?_
      have hp_pow : p ^ n = Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv 1 p) := by
        rw [InformationTheory.binaryKLDiv_one_left, ← Real.rpow_natCast, rpow_def_of_pos hp_mem.1]
        congr 1
        ring
      rw [hp_pow]
      refine Real.exp_le_exp.mpr ?_
      have hpinsker := InformationTheory.two_mul_sq_le_binaryKLDiv
        (⟨zero_le_one, le_refl 1⟩ : (1 : ℝ) ∈ Set.Icc 0 1) hp_mem
      have ht_eq : 1 - p = t := by linarith
      rw [ht_eq] at hpinsker
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · have hpt_gt : 1 < p + t := lt_of_le_of_ne hpt (Ne.symm hpt_eq)
      have hzero :
          (hypergeometricMeasure N M n).real {k : ℕ | (p + t) * (n : ℝ) ≤ (k : ℝ)} = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff]
        left
        rw [hypergeometricMeasure_eq_sum_dirac hM]
        simp only [sum_apply, smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnot : k ∉ {k : ℕ | (p + t) * (n : ℝ) ≤ (k : ℝ)} := by
          simp only [Set.mem_ofPred_eq, not_le]
          have hk_cast : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le
          have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          nlinarith
        simp [hnot]
      rw [hzero]
      exact Real.exp_nonneg _

/-- **Non-vacuity witness for `hypergeometricMeasure_real_ge_le_exp_neg_mul_binaryKLDiv` and
`hypergeometricMeasure_hoeffding_upper_tail`**: at `(N, M, n) = (10, 7, 5)` and `t = 3 / 10`
(`p = 7 / 10`, `(p + t) * n = 5`), the upper tail probability is strictly positive
(`21 / 252 = 1 / 12`) and strictly bounded by the Chvátal KL bound and Hoeffding sub-Gaussian
bound. -/
theorem exists_nontrivial_hypergeometric_hoeffding_witness :
    Nontrivial ℕ ∧ (0 : ℕ) < 7 ∧ (7 : ℕ) < 10 ∧ (5 : ℕ) ≤ 10 ∧
      (hypergeometricMeasure 10 7 5).real {k : ℕ | ((7 : ℝ) / 10 + 3 / 10) * 5 ≤ (k : ℝ)} =
        1 / 12 ∧
      (0 : ℝ) < (hypergeometricMeasure 10 7 5).real
        {k : ℕ | ((7 : ℝ) / 10 + 3 / 10) * 5 ≤ (k : ℝ)} ∧
      (hypergeometricMeasure 10 7 5).real {k : ℕ | ((7 : ℝ) / 10 + 3 / 10) * 5 ≤ (k : ℝ)} ≤
        Real.exp (-2 * (3 / 10 : ℝ) ^ 2 * 5) := by
  have htail : (hypergeometricMeasure 10 7 5).real
      {k : ℕ | ((7 : ℝ) / 10 + 3 / 10) * 5 ≤ (k : ℝ)} = 1 / 12 := by
    have hset : {k : ℕ | ((7 : ℝ) / 10 + 3 / 10) * 5 ≤ (k : ℝ)} = {k : ℕ | 5 ≤ k} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      norm_num
    rw [hset, Measure.real, hypergeometricMeasure_eq_sum_dirac (by omega : 7 ≤ 10)]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range 5,
        hypergeometricWeight 10 7 5 x * (Measure.dirac x) {k : ℕ | 5 ≤ k} = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
      have hx5 : x ∉ {k : ℕ | 5 ≤ k} := by
        simp only [Set.mem_ofPred_eq, not_le]
        exact Finset.mem_range.mp hx
      simp [hx5]
    rw [hprev, zero_add, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
    have hmem5 : (5 : ℕ) ∈ {k : ℕ | 5 ≤ k} := by simp
    simp only [hmem5, ↓reduceIte, Pi.one_apply, mul_one,
      hypergeometricWeight_of_le (le_refl 5)]
    norm_num [Nat.choose]
  refine ⟨inferInstance, by omega, by omega, by omega, htail, by linarith, ?_⟩
  have hbound := hypergeometricMeasure_hoeffding_upper_tail (N := 10) (M := 7) (n := 5)
    (by omega) (by omega) (t := 3 / 10) (by norm_num)
  simpa using hbound

/-- **Sharpness witness for `hypergeometricMeasure_hoeffding_upper_tail`**: when `t < 0`
(specifically `(N, M, n) = (4, 2, 2)` and `t = -1 / 2`), the upper tail probability equals `1`
and strictly exceeds `Real.exp (-2 * t ^ 2 * n)`. -/
theorem exists_hypergeometric_hoeffding_sharpness :
    ∃ (N M n : ℕ) (t : ℝ), M ≤ N ∧ n ≤ N ∧ t < 0 ∧
      Real.exp (-2 * t ^ 2 * (n : ℝ)) <
        (hypergeometricMeasure N M n).real {k : ℕ | ((M : ℝ) / N + t) * (n : ℝ) ≤ (k : ℝ)} := by
  refine ⟨4, 2, 2, -1 / 2, by omega, by omega, by norm_num, ?_⟩
  have _ := isProbabilityMeasure_hypergeometricMeasure (N := 4) (K := 2) (n := 2)
    (by omega) (by omega)
  have hset2 : {k : ℕ | (((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) + -1 / 2) * ((2 : ℕ) : ℝ) ≤ (k : ℝ)} =
      Set.univ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    norm_num
  rw [hset2, probReal_univ]
  norm_num [Real.exp_lt_one_iff]

end TauCeti.Probability
