module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Martingale.BorelCantelli

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Martingale.Convergence

/-!
# Kronecker's Lemma and Quantitative Conditional Borel–Cantelli Theory

This module develops Kronecker's deterministic summation-by-parts lemma for real sequences together
with Lévy's conditional Borel–Cantelli summability dichotomy, event-localized conditional
comparison principles, and Dubins–Freedman's quantitative almost-sure asymptotic ratio law for
adapted event sequences:

1. **Deterministic Kronecker lemma** (`Real.tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div`,
   `Real.tendsto_inv_mul_sum_range_succ_zero_of_tendsto_sum_div`,
   `Real.tendsto_inv_mul_sum_range_zero_of_summable_div`,
   `Real.tendsto_inv_mul_sum_range_succ_zero_of_summable_div`,
   `Real.exists_nontrivial_kronecker_summable_div`): if `0 < b 0`, `b` is monotone with `b n → +∞`,
   and `∑ k ∈ range n, x k / b k` converges in `ℝ`, then `(b n)⁻¹ * ∑ k ∈ range n, x k → 0` and
   `(b n)⁻¹ * ∑ k ∈ range (n + 1), x k → 0`.
2. **One-step conditional event probabilities and predictable compensators**
   (`MeasureTheory.condEventProb`, `MeasureTheory.cumCondEventProb`,
   `MeasureTheory.stronglyMeasurable_condEventProb`, `MeasureTheory.integrable_condEventProb`,
   `MeasureTheory.condEventProb_nonneg_ae`, `MeasureTheory.condEventProb_le_one_ae`,
   `MeasureTheory.predictablePart_process_eq_cumCondEventProb`,
   `MeasureTheory.integral_cumCondEventProb`): predictable regularity, almost-everywhere `[0, 1]`
   bounds, Doob predictable-part identity for `BorelCantelli.process`, and mean formula.
3. **Conditional summability dichotomy and event-localized comparison**
   (`MeasureTheory.ae_mem_limsup_atTop_iff_not_summable_condEventProb`,
   `MeasureTheory.ae_finite_mem_iff_summable_condEventProb`,
   `MeasureTheory.measure_inter_limsup_eq_zero_of_condEventProb_le`,
   `MeasureTheory.measure_diff_limsup_eq_zero_of_le_condEventProb`): almost-everywhere equivalence
   between `ω ∈ limsup s atTop` and non-summability of `k ↦ condEventProb ℱ μ s k ω`, plus
   localized upper and lower comparison criteria on an arbitrary event `G : Set Ω`.
4. **Dubins–Freedman quantitative conditional Borel–Cantelli ratio theorem**
   (`MeasureTheory.weightedCondMartingale`, `MeasureTheory.martingale_weightedCondMartingale`,
   `MeasureTheory.integral_sq_weightedCondMartingale_le`,
   `MeasureTheory.ae_exists_tendsto_weightedCondMartingale`,
   `MeasureTheory.ae_tendsto_process_div_cumCondEventProb_of_tendsto_atTop`,
   `MeasureTheory.ae_tendsto_process_div_cumCondEventProb_of_not_summable`,
   `MeasureTheory.ae_tendsto_process_div_cumCondEventProb_of_mem_limsup`,
   `MeasureTheory.exists_bernoulli_condEventProb_regime_separation`): uniform `L^2` bound and
   almost-everywhere convergence of the weighted compensated martingale, yielding
   `BorelCantelli.process s n ω / cumCondEventProb ℱ μ s n ω → 1` almost everywhere on the
   divergence locus, together with a fair-Bernoulli regime-separation witness on `Bool`.

## Main declarations

* `Real.tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div`,
  `Real.tendsto_inv_mul_sum_range_succ_zero_of_tendsto_sum_div`,
  `Real.tendsto_inv_mul_sum_range_zero_of_summable_div`,
  `Real.tendsto_inv_mul_sum_range_succ_zero_of_summable_div`,
  `Real.exists_nontrivial_kronecker_summable_div`: deterministic Kronecker lemmas and witness.
* `MeasureTheory.condEventProb`, `MeasureTheory.cumCondEventProb`,
  `MeasureTheory.stronglyMeasurable_condEventProb`, `MeasureTheory.integrable_condEventProb`,
  `MeasureTheory.condEventProb_nonneg_ae`, `MeasureTheory.condEventProb_le_one_ae`,
  `MeasureTheory.predictablePart_process_eq_cumCondEventProb`,
  `MeasureTheory.integral_cumCondEventProb`: one-step conditional event probability, predictable
  compensator, regularity, `[0, 1]` bounds, Doob predictable-part identity, and mean formula.
* `MeasureTheory.ae_mem_limsup_atTop_iff_not_summable_condEventProb`,
  `MeasureTheory.ae_finite_mem_iff_summable_condEventProb`,
  `MeasureTheory.measure_inter_limsup_eq_zero_of_condEventProb_le`,
  `MeasureTheory.measure_diff_limsup_eq_zero_of_le_condEventProb`: conditional summability
  dichotomy and localized conditional comparison principles.
* `MeasureTheory.weightedCondMartingale`, `MeasureTheory.martingale_weightedCondMartingale`,
  `MeasureTheory.integral_sq_weightedCondMartingale_le`,
  `MeasureTheory.ae_exists_tendsto_weightedCondMartingale`,
  `MeasureTheory.ae_tendsto_process_div_cumCondEventProb_of_tendsto_atTop`,
  `MeasureTheory.ae_tendsto_process_div_cumCondEventProb_of_not_summable`,
  `MeasureTheory.ae_tendsto_process_div_cumCondEventProb_of_mem_limsup`,
  `MeasureTheory.exists_bernoulli_condEventProb_regime_separation`: Dubins–Freedman weighted
  martingale, `L^2` bound, quantitative ratio theorems, and Bernoulli separation witness.
-/

public section

open Filter ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace Real

/-! ### Deterministic Kronecker lemma -/

private lemma sum_range_eq_sub_sum_diff (x b : ℕ → ℝ) (hb0 : 0 < b 0) (hb_mono : Monotone b)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, x k =
      b n * (∑ k ∈ Finset.range n, x k / b k) -
        ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (∑ j ∈ Finset.range (k + 1), x j / b j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hbm : b m ≠ 0 := (hb0.trans_le (hb_mono (Nat.zero_le m))).ne'
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun k ↦ (b (k + 1) - b k) * _),
      Finset.sum_range_succ (f := fun k ↦ x k / b k)]
    linear_combination -(mul_div_cancel₀ (x m) hbm)

/-- **Kronecker's lemma** (exclusive range form): if `b : ℕ → ℝ` is monotone with `0 < b 0` and
`b n → +∞`, and if the weighted partial sums `∑ k ∈ Finset.range n, x k / b k` converge to `L`,
then `(b n)⁻¹ * ∑ k ∈ Finset.range n, x k → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div {x b : ℕ → ℝ} {L : ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hu : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, x k / b k
  have hb_pos : ∀ n, 0 < b n := fun n ↦ hb0.trans_le (hb_mono (Nat.zero_le n))
  have hdecomp : ∀ n, (b n)⁻¹ * ∑ k ∈ Finset.range n, x k =
      (u n - L) + b 0 * L * (b n)⁻¹ -
        (b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L) := fun n ↦ by
    have hbn : b n ≠ 0 := (hb_pos n).ne'
    have htel : ∑ k ∈ Finset.range n, (b (k + 1) - b k) * L = (b n - b 0) * L := by
      rw [← Finset.sum_mul, Finset.sum_range_sub]
    have h2 : ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L) =
        (∑ k ∈ Finset.range n, (b (k + 1) - b k) * u (k + 1)) - (b n - b 0) * L := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, htel]
    rw [sum_range_eq_sub_sum_diff x b hb0 hb_mono n, h2]
    field_simp [hbn]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hu.comp (tendsto_add_atTop_nat 1))
    (ε / 3) (by linarith)
  let C : ℝ := ∑ k ∈ Finset.range K, (b (k + 1) - b k) * |u (k + 1) - L|
  have hrem_lim : Tendsto (fun n ↦ |u n - L| + (|b 0 * L| + C) * (b n)⁻¹) atTop (𝓝 0) := by
    simpa [sub_self] using (hu.sub_const L).abs.add
      ((tendsto_inv_atTop_zero.comp hb_top).const_mul (|b 0 * L| + C))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hrem_lim (2 * ε / 3) (by linarith)
  refine ⟨max K N₁, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := le_of_max_le_left hn
  rw [Real.dist_eq, sub_zero, hdecomp n]
  have hbn_pos : 0 < b n := hb_pos n
  have hbn_inv_nn : 0 ≤ (b n)⁻¹ := inv_nonneg.mpr hbn_pos.le
  have hsum_bound : |∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L)| ≤
      C + (ε / 3) * b n := by
    rw [← Finset.sum_range_add_sum_Ico _ hnK]
    have hhead : |∑ k ∈ Finset.range K, (b (k + 1) - b k) * (u (k + 1) - L)| ≤ C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_mono (Nat.le_succ k)))]
    have htail : |∑ k ∈ Finset.Ico K n, (b (k + 1) - b k) * (u (k + 1) - L)| ≤
        (ε / 3) * b n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ Finset.Ico K n, |(b (k + 1) - b k) * (u (k + 1) - L)|
          ≤ ∑ k ∈ Finset.Ico K n, (b (k + 1) - b k) * (ε / 3) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hbk : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr (hb_mono (Nat.le_succ k))
            rw [abs_mul, abs_of_nonneg hbk]
            exact mul_le_mul_of_nonneg_left
              ((Real.dist_eq (u (k + 1)) L ▸ hK k (Finset.mem_Ico.mp hk).1).le) hbk
        _ = (b n - b K) * (ε / 3) := by rw [← Finset.sum_mul, Finset.sum_Ico_sub b hnK]
        _ ≤ (ε / 3) * b n := by nlinarith [hb_pos K]
    exact (abs_add_le _ _).trans (add_le_add hhead htail)
  have hterm3 : |(b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L)| ≤
      C * (b n)⁻¹ + ε / 3 := by
    have hbn_ne : b n ≠ 0 := hbn_pos.ne'
    rw [abs_mul, abs_of_nonneg hbn_inv_nn]
    exact (mul_le_mul_of_nonneg_left hsum_bound hbn_inv_nn).trans_eq (by field_simp [hbn_ne])
  have hrem_lt : |u n - L| + (|b 0 * L| + C) * (b n)⁻¹ < 2 * ε / 3 :=
    (le_abs_self _).trans_lt
      (by simpa only [Real.dist_eq, sub_zero] using hN₁ n (le_of_max_le_right hn))
  have htri : |(u n - L) + b 0 * L * (b n)⁻¹ -
      (b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L)| ≤
      |u n - L| + |b 0 * L| * (b n)⁻¹ +
        |(b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L)| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_mul, abs_of_nonneg hbn_inv_nn]
  linarith

/-- **Kronecker's lemma** (inclusive `range (n + 1)` form): if `b : ℕ → ℝ` is monotone with
`0 < b 0` and `b n → +∞`, and if `∑ k ∈ Finset.range n, x k / b k` converges to `L`, then
`(b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_range_succ_zero_of_tendsto_sum_div {x b : ℕ → ℝ} {L : ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hu : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 0) := by
  have h1 := tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div hb0 hb_mono hb_top hu
  have h2 : Tendsto (fun n ↦ x n / b n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Finset.sum_range_succ_sub_sum, sub_self] using
      (hu.comp (tendsto_add_atTop_nat 1)).sub hu
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by rw [Finset.sum_range_succ, mul_add, div_eq_inv_mul]

/-- **Kronecker's lemma** for summable weighted series: if `b : ℕ → ℝ` is monotone with `0 < b 0`
and `b n → +∞`, and if `fun k ↦ x k / b k` is summable in `ℝ`, then
`(b n)⁻¹ * ∑ k ∈ Finset.range n, x k → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_range_zero_of_summable_div {x b : ℕ → ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hs : Summable (fun k ↦ x k / b k)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop (𝓝 0) :=
  tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div hb0 hb_mono hb_top hs.hasSum.tendsto_sum_nat

/-- **Kronecker's lemma** (inclusive `range (n + 1)` form) for summable weighted series: if
`b : ℕ → ℝ` is monotone with `0 < b 0` and `b n → +∞`, and if `fun k ↦ x k / b k` is summable in
`ℝ`, then `(b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_range_succ_zero_of_summable_div {x b : ℕ → ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hs : Summable (fun k ↦ x k / b k)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 0) :=
  tendsto_inv_mul_sum_range_succ_zero_of_tendsto_sum_div hb0 hb_mono hb_top
    hs.hasSum.tendsto_sum_nat

/-- Concrete nontrivial witness for Kronecker's lemma: `x k = 1` is non-summable while
`b k = ((k : ℝ) + 1) ^ 2` satisfies `0 < b 0`, `Monotone b`, `b → +∞`, `Summable (x / b)`, and
`((n + 1 : ℝ) ^ 2)⁻¹ * n → 0`. -/
theorem exists_nontrivial_kronecker_summable_div :
    ∃ x b : ℕ → ℝ, 0 < b 0 ∧ Monotone b ∧ Tendsto b atTop atTop ∧ ¬ Summable x ∧
      Summable (fun k ↦ x k / b k) ∧
      (∀ n : ℕ, (b n)⁻¹ * ∑ k ∈ Finset.range n, x k = (((n : ℝ) + 1) ^ 2)⁻¹ * n) ∧
      Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop (𝓝 0) := by
  let x : ℕ → ℝ := fun _ ↦ 1
  let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
  have hb0 : 0 < b 0 := by simp [b]
  have hb_mono : Monotone b := fun i j hij ↦ by
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact pow_le_pow_left₀ (by positivity) hij' 2
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx_nsum : ¬ Summable x := fun hsum ↦ by
    have h0 := hsum.tendsto_atTop_zero
    simp only [x, tendsto_const_nhds_iff] at h0; norm_num at h0
  have hxb_sum : Summable (fun k ↦ x k / b k) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
      fun k ↦ by simp [x, b, Nat.cast_add, Nat.cast_one, one_div]
  exact ⟨x, b, hb0, hb_mono, hb_top, hx_nsum, hxb_sum, fun n ↦ by simp [x, b],
    tendsto_inv_mul_sum_range_zero_of_summable_div hb0 hb_mono hb_top hxb_sum⟩

end Real

namespace MeasureTheory

/-! ### One-step conditional event probabilities and predictable compensators -/

section CondEventProbDefs

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The one-step conditional event probability
`p_k(ω) = μ[(s (k + 1)).indicator 1 | ℱ k](ω)` of `s (k + 1)` given `ℱ k`. -/
noncomputable def condEventProb (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω)
    (k : ℕ) : Ω → ℝ :=
  μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k]

/-- Definitional unfolding of `condEventProb`. -/
theorem condEventProb_def (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (k : ℕ) :
    condEventProb ℱ μ s k = μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] := (rfl)

/-- Pointwise evaluation of `condEventProb`. -/
@[simp, grind =]
theorem condEventProb_apply (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (k : ℕ)
    (ω : Ω) :
    condEventProb ℱ μ s k ω = μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω := (rfl)

/-- The cumulative predictable event compensator
`A_n = ∑ k ∈ Finset.range n, condEventProb ℱ μ s k` associated with `BorelCantelli.process s`. -/
noncomputable def cumCondEventProb (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω)
    (n : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range n, condEventProb ℱ μ s k

/-- Definitional unfolding of `cumCondEventProb`. -/
theorem cumCondEventProb_def (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (n : ℕ) :
    cumCondEventProb ℱ μ s n = ∑ k ∈ Finset.range n, condEventProb ℱ μ s k := (rfl)

/-- Pointwise evaluation of `cumCondEventProb`. -/
@[simp, grind =]
theorem cumCondEventProb_apply (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (n : ℕ)
    (ω : Ω) :
    cumCondEventProb ℱ μ s n ω = ∑ k ∈ Finset.range n, condEventProb ℱ μ s k ω := by
  rw [cumCondEventProb_def, Finset.sum_apply]

/-- At horizon `0`, the cumulative predictable event compensator is identically zero. -/
@[simp, grind =]
theorem cumCondEventProb_zero (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) :
    cumCondEventProb ℱ μ s 0 = 0 := by
  rw [cumCondEventProb_def, Finset.range_zero, Finset.sum_empty]

/-- One-step recurrence for `cumCondEventProb` at horizon `n + 1`. -/
@[simp, grind =]
theorem cumCondEventProb_succ (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (n : ℕ) :
    cumCondEventProb ℱ μ s (n + 1) = cumCondEventProb ℱ μ s n + condEventProb ℱ μ s n := by
  rw [cumCondEventProb_def, Finset.sum_range_succ, ← cumCondEventProb_def]

/-! ### Predictable regularity, conditional summability dichotomy, and localized comparison -/

/-- For every `k : ℕ`, `condEventProb ℱ μ s k` is strongly `ℱ k`-measurable. -/
theorem stronglyMeasurable_condEventProb (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (s : ℕ → Set Ω) (k : ℕ) :
    StronglyMeasurable[ℱ k] (condEventProb ℱ μ s k) := stronglyMeasurable_condExp

/-- For every `k : ℕ`, `condEventProb ℱ μ s k` is `μ`-integrable. -/
theorem integrable_condEventProb (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (s : ℕ → Set Ω) (k : ℕ) :
    Integrable (condEventProb ℱ μ s k) μ := integrable_condExp

/-- Almost-everywhere nonnegativity of the one-step conditional event probability. -/
theorem condEventProb_nonneg_ae (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (s : ℕ → Set Ω) (k : ℕ) :
    0 ≤ᵐ[μ] condEventProb ℱ μ s k :=
  condExp_nonneg (ae_of_all _ fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)

/-- Identification of `cumCondEventProb` with the Doob `predictablePart` of
`BorelCantelli.process s`. -/
theorem predictablePart_process_eq_cumCondEventProb (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (s : ℕ → Set Ω) (n : ℕ) :
    predictablePart (BorelCantelli.process s) ℱ μ n = cumCondEventProb ℱ μ s n :=
  BorelCantelli.predictablePart_process_ae_eq ℱ μ s n

section FiniteMeasure

variable {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}

/-- On a finite measure space, if each `s n` is `ℱ n`-measurable, then
`condEventProb ℱ μ s k ≤ 1` `μ`-almost everywhere. -/
theorem condEventProb_le_one_ae (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    condEventProb ℱ μ s k ≤ᵐ[μ] (1 : Ω → ℝ) := by
  have hind_int : Integrable ((s (k + 1)).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hs (k + 1)))
  have hle : (s (k + 1)).indicator (1 : Ω → ℝ) ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) :=
    ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
  have hmono := condExp_mono (m := ℱ k) hind_int (integrable_const (1 : ℝ)) hle
  rwa [condExp_const (ℱ.le k) (1 : ℝ)] at hmono

/-- Expectation of the cumulative predictable compensator on a finite measure space:
`∫ ω, cumCondEventProb ℱ μ s n ω ∂μ = ∑ k ∈ Finset.range n, μ.real (s (k + 1))`. -/
theorem integral_cumCondEventProb (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (n : ℕ) :
    ∫ ω, cumCondEventProb ℱ μ s n ω ∂μ = ∑ k ∈ Finset.range n, μ.real (s (k + 1)) := by
  simp_rw [cumCondEventProb_apply]
  rw [integral_finsetSum _ fun k _ ↦ integrable_condEventProb ℱ μ s k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condEventProb_def, integral_condExp (ℱ.le k),
    integral_indicator (ℱ.le (k + 1) _ (hs (k + 1)))]; simp

/-- **Lévy's conditional Borel–Cantelli summability dichotomy**: for an adapted sequence of events
`s` on a finite measure space, almost everywhere `ω ∈ limsup s atTop` holds if and only if
`fun k ↦ condEventProb ℱ μ s k ω` is not summable in `ℝ`. -/
theorem ae_mem_limsup_atTop_iff_not_summable_condEventProb
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ∀ᵐ ω ∂μ, ω ∈ limsup s atTop ↔ ¬ Summable (fun k ↦ condEventProb ℱ μ s k ω) := by
  filter_upwards [ae_mem_limsup_atTop_iff μ hs,
    ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ s)] with ω hlim hnn
  rw [hlim, not_summable_iff_tendsto_nat_atTop_of_nonneg hnn]; rfl

/-- Dual finite-occurrence form of Lévy's conditional Borel–Cantelli dichotomy: for an adapted
sequence of events `s` on a finite measure space, almost everywhere `{n : ℕ | ω ∈ s n}` is finite
if and only if `fun k ↦ condEventProb ℱ μ s k ω` is summable in `ℝ`. -/
theorem ae_finite_mem_iff_summable_condEventProb
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ∀ᵐ ω ∂μ, {n : ℕ | ω ∈ s n}.Finite ↔ Summable (fun k ↦ condEventProb ℱ μ s k ω) := by
  filter_upwards [ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hs] with ω hω
  have hfin : {n : ℕ | ω ∈ s n}.Finite ↔ ω ∉ limsup s atTop := by
    rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop', not_forall]
    simp only [not_exists, not_and, Set.finite_iff_bddAbove]
    exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun m hm hmem ↦ hm.not_ge (hN hmem)⟩,
      fun ⟨N, hN⟩ ↦ ⟨N, fun m hmem ↦ not_lt.mp fun hlt ↦ hN m hlt hmem⟩⟩
  rw [hfin, hω, not_not]

/-- **Event-localized conditional upper comparison**: if on `G` the conditional probabilities
`condEventProb ℱ μ s k ω` are almost everywhere dominated by a summable sequence `q k ω`, then
`μ (G ∩ limsup s atTop) = 0`. -/
theorem measure_inter_limsup_eq_zero_of_condEventProb_le
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) {G : Set Ω} {q : ℕ → Ω → ℝ}
    (hq : ∀ᵐ ω ∂μ, ω ∈ G → (∀ k, condEventProb ℱ μ s k ω ≤ q k ω) ∧
      Summable (fun k ↦ q k ω)) :
    μ (G ∩ limsup s atTop) = 0 := by
  have hae : ∀ᵐ ω ∂μ, ω ∉ G ∩ limsup s atTop := by
    filter_upwards [hq, ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hs,
      ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ s)] with ω hqω hlim hnn ⟨hG, hmem⟩
    obtain ⟨hle, hsum⟩ := hqω hG
    exact (hlim.mp hmem) (Summable.of_nonneg_of_le hnn hle hsum)
  rw [ae_iff] at hae
  simpa only [Set.compl_def, Classical.not_not, Set.ofPred_mem_eq] using hae

/-- **Event-localized conditional lower comparison**: if on `G` the conditional probabilities
`condEventProb ℱ μ s k ω` almost everywhere minorize a nonnegative non-summable sequence `r k ω`,
then `μ (G \ limsup s atTop) = 0`. -/
theorem measure_diff_limsup_eq_zero_of_le_condEventProb
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) {G : Set Ω} {r : ℕ → Ω → ℝ}
    (hr : ∀ᵐ ω ∂μ, ω ∈ G → (∀ k, 0 ≤ r k ω ∧ r k ω ≤ condEventProb ℱ μ s k ω) ∧
      ¬ Summable (fun k ↦ r k ω)) :
    μ (G \ limsup s atTop) = 0 := by
  have hae : ∀ᵐ ω ∂μ, ω ∉ G \ limsup s atTop := by
    filter_upwards [hr,
      ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hs] with ω hrω hlim ⟨hG, hnmem⟩
    obtain ⟨hle, hnsum⟩ := hrω hG
    have hpsum : Summable (fun k ↦ condEventProb ℱ μ s k ω) := by
      by_contra hnp
      exact hnmem (hlim.mpr hnp)
    exact hnsum (Summable.of_nonneg_of_le (fun k ↦ (hle k).1) (fun k ↦ (hle k).2) hpsum)
  rw [ae_iff] at hae
  simpa only [Set.compl_def, Classical.not_not, Set.ofPred_mem_eq] using hae

end FiniteMeasure

/-! ### Dubins–Freedman quantitative conditional Borel–Cantelli ratio theorem -/

/-- The Dubins–Freedman weighted compensated process
`W_n(ω) = ∑ k ∈ range n, (1_{s (k + 1)}(ω) - p_k(ω)) / (1 + ∑ j ∈ range (k + 1), max 0 (p_j(ω)))`,
which forms an `L^2`-bounded martingale on any finite measure space when `s` is adapted. -/
noncomputable def weightedCondMartingale (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (s : ℕ → Set Ω) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ k ∈ Finset.range n,
    ((s (k + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s k ω) /
      (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω))

/-- Definitional unfolding of `weightedCondMartingale`. -/
theorem weightedCondMartingale_def (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω)
    (n : ℕ) :
    weightedCondMartingale ℱ μ s n =
      fun ω ↦ ∑ k ∈ Finset.range n,
        ((s (k + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s k ω) /
          (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) := (rfl)

/-- Pointwise evaluation of `weightedCondMartingale`. -/
@[simp, grind =]
theorem weightedCondMartingale_apply (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω)
    (n : ℕ) (ω : Ω) :
    weightedCondMartingale ℱ μ s n ω =
      ∑ k ∈ Finset.range n,
        ((s (k + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s k ω) /
          (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) := (rfl)

/-- At horizon `0`, `weightedCondMartingale` is identically zero. -/
@[simp, grind =]
theorem weightedCondMartingale_zero (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) :
    weightedCondMartingale ℱ μ s 0 = 0 := by
  ext ω
  rw [weightedCondMartingale_apply, Finset.range_zero, Finset.sum_empty, Pi.zero_apply]

/-- Pointwise one-step recurrence for `weightedCondMartingale` at horizon `n + 1`. -/
theorem weightedCondMartingale_succ (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω)
    (n : ℕ) (ω : Ω) :
    weightedCondMartingale ℱ μ s (n + 1) ω =
      weightedCondMartingale ℱ μ s n ω +
        ((s (n + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s n ω) /
          (1 + ∑ j ∈ Finset.range (n + 1), max 0 (condEventProb ℱ μ s j ω)) := by
  rw [weightedCondMartingale_apply, Finset.sum_range_succ, ← weightedCondMartingale_apply]

end CondEventProbDefs

section DubinsFreedman

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
  {s : ℕ → Set Ω}

private noncomputable def invCumMaxProb (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (s : ℕ → Set Ω) (k : ℕ) (ω : Ω) : ℝ :=
  (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω))⁻¹

private noncomputable def condEventIncrement (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (s : ℕ → Set Ω) (k : ℕ) (ω : Ω) : ℝ :=
  (s (k + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s k ω

private lemma weightedStep_eq_mul (k : ℕ) (ω : Ω) :
    ((s (k + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s k ω) /
        (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) =
      invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω := by
  simp only [invCumMaxProb, condEventIncrement, div_eq_inv_mul]

private lemma weightedCondMartingale_succ_fn (k : ℕ) :
    weightedCondMartingale ℱ μ s (k + 1) =
      weightedCondMartingale ℱ μ s k +
        invCumMaxProb ℱ μ s k * condEventIncrement ℱ μ s k := by
  ext ω
  rw [Pi.add_apply, Pi.mul_apply, weightedCondMartingale_succ, weightedStep_eq_mul]

private lemma stronglyMeasurable_invCumMaxProb (k : ℕ) :
    StronglyMeasurable[ℱ k] (invCumMaxProb ℱ μ s k) := by
  let instFk : MeasurableSpace Ω := ℱ k
  have hsum : Measurable
      (fun ω ↦ ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) :=
    Finset.measurable_sum _ fun j hj ↦ measurable_const.max
      (stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range_succ_iff.mp hj))).measurable
  exact (measurable_const.add hsum).inv.stronglyMeasurable

private lemma invCumMaxProb_pos (k : ℕ) (ω : Ω) : 0 < invCumMaxProb ℱ μ s k ω := by
  have hnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω) :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  exact inv_pos.mpr (by linarith)

private lemma invCumMaxProb_le_one (k : ℕ) (ω : Ω) : invCumMaxProb ℱ μ s k ω ≤ 1 := by
  rw [invCumMaxProb]
  have hnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω) :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  exact inv_le_one_of_one_le₀ (by linarith)

private lemma stronglyMeasurable_condEventIncrement (hs : ∀ n, MeasurableSet[ℱ n] (s n))
    (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (condEventIncrement ℱ μ s k) :=
  (stronglyMeasurable_one.indicator (hs (k + 1))).sub
    (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))

private lemma stronglyAdapted_weightedCondMartingale (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    StronglyAdapted ℱ (weightedCondMartingale ℱ μ s) := fun n ↦ by
  induction n with
  | zero => rw [weightedCondMartingale_zero]; exact stronglyMeasurable_zero
  | succ k ih =>
    change StronglyMeasurable[ℱ (k + 1)] (weightedCondMartingale ℱ μ s (k + 1))
    rw [weightedCondMartingale_succ_fn]
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).add
      (((stronglyMeasurable_invCumMaxProb k).mono (ℱ.mono (Nat.le_succ k))).mul
        (stronglyMeasurable_condEventIncrement hs k))

section FiniteMeasure

variable [IsFiniteMeasure μ]

private lemma condEventIncrement_abs_le_ae (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    ∀ᵐ ω ∂μ, |condEventIncrement ℱ μ s k ω| ≤ 1 := by
  filter_upwards [condEventProb_nonneg_ae ℱ μ s k,
    condEventProb_le_one_ae (ℱ := ℱ) (μ := μ) hs k] with ω h0 h1
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
  rw [condEventIncrement, abs_le]
  by_cases hmem : ω ∈ s (k + 1)
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply]; exact ⟨by linarith, by linarith⟩
  · simp only [Set.indicator_of_notMem hmem]; exact ⟨by linarith, by linarith⟩

private lemma memLp_two_weightedStep (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    MemLp (invCumMaxProb ℱ μ s k * condEventIncrement ℱ μ s k) 2 μ := by
  have hmeas : StronglyMeasurable (invCumMaxProb ℱ μ s k * condEventIncrement ℱ μ s k) :=
    (((stronglyMeasurable_invCumMaxProb (ℱ := ℱ) (μ := μ) (s := s) k).mono
      (ℱ.mono (Nat.le_succ k))).mul (stronglyMeasurable_condEventIncrement hs k)).mono
        (ℱ.le (k + 1))
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [condEventIncrement_abs_le_ae hs k] with ω hω
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (invCumMaxProb_pos k ω)]
  exact (mul_le_mul_of_nonneg_right (invCumMaxProb_le_one k ω) (abs_nonneg _)).trans
    (by rwa [one_mul])

private lemma memLp_two_weightedCondMartingale (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (n : ℕ) :
    MemLp (weightedCondMartingale ℱ μ s n) 2 μ := by
  induction n with
  | zero => rw [weightedCondMartingale_zero]; exact MemLp.zero
  | succ k ih => rw [weightedCondMartingale_succ_fn]; exact ih.add (memLp_two_weightedStep hs k)

private lemma condExp_weightedStep_eq_zero (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    μ[invCumMaxProb ℱ μ s k * condEventIncrement ℱ μ s k | ℱ k] =ᵐ[μ] 0 := by
  have hind_int : Integrable ((s (k + 1)).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hs (k + 1)))
  have hd_int : Integrable (condEventIncrement ℱ μ s k) μ := hind_int.sub integrable_condExp
  have hvd_int : Integrable (invCumMaxProb ℱ μ s k * condEventIncrement ℱ μ s k) μ :=
    (memLp_two_weightedStep hs k).integrable one_le_two
  have hd_ce : μ[condEventIncrement ℱ μ s k | ℱ k] =ᵐ[μ] 0 := by
    change μ[(s (k + 1)).indicator (1 : Ω → ℝ) - condEventProb ℱ μ s k | ℱ k] =ᵐ[μ] 0
    refine (condExp_sub hind_int integrable_condExp (ℱ k)).trans ?_
    have hce : μ[condEventProb ℱ μ s k | ℱ k] = condEventProb ℱ μ s k :=
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
    exact ae_of_all _ fun ω ↦ by
      rw [Pi.sub_apply, Pi.zero_apply]
      change condEventProb ℱ μ s k ω - μ[condEventProb ℱ μ s k | ℱ k] ω = 0
      rw [hce, sub_self]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_invCumMaxProb k) hvd_int hd_int, hd_ce] with ω hp hz
  rw [Pi.zero_apply, hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]

/-- On a finite measure space, if each `s n` is `ℱ n`-measurable, then
`weightedCondMartingale ℱ μ s` is an `ℱ`-martingale. -/
theorem martingale_weightedCondMartingale (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    Martingale (weightedCondMartingale ℱ μ s) ℱ μ := by
  have hadp := stronglyAdapted_weightedCondMartingale (ℱ := ℱ) (μ := μ) hs
  have hint : ∀ n, Integrable (weightedCondMartingale ℱ μ s n) μ :=
    fun n ↦ (memLp_two_weightedCondMartingale hs n).integrable one_le_two
  refine ⟨hadp, fun {i j} hij ↦ ?_⟩
  induction j, hij using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)).eventuallyEq
  | succ k hik ih =>
    rw [weightedCondMartingale_succ_fn]
    have hstep_int := (memLp_two_weightedStep (μ := μ) hs k).integrable one_le_two
    have htower : μ[invCumMaxProb ℱ μ s k * condEventIncrement ℱ μ s k | ℱ i] =ᵐ[μ] 0 :=
      (ℱ.condExp_condExp _ hik).symm.trans
        ((condExp_congr_ae (condExp_weightedStep_eq_zero hs k)).trans
          (by simp only [condExp_zero]; rfl))
    filter_upwards [condExp_add (hint k) hstep_int (ℱ i), ih, htower] with ω ha h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2
    rw [ha, h1, h2, add_zero]

private lemma sum_maxProb_div_sq_le_one (p : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        max 0 (p k) / (1 + ∑ j ∈ Finset.range (k + 1), max 0 (p j)) ^ 2 ≤ 1 := by
  let A : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, max 0 (p j)
  have hA_nn : ∀ m, 0 ≤ A m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hstep : ∀ k ∈ Finset.range n,
      max 0 (p k) / (1 + A (k + 1)) ^ 2 ≤ (1 + A k)⁻¹ - (1 + A (k + 1))⁻¹ := fun k _ ↦ by
    have hp0 : 0 ≤ max 0 (p k) := le_max_left 0 _
    have hAk : 0 < 1 + A k := by linarith [hA_nn k]
    have hAk1_eq : 1 + A (k + 1) = 1 + A k + max 0 (p k) := by
      simp only [A, Finset.sum_range_succ]; ring
    have hAk1 : 0 < 1 + A (k + 1) := by linarith
    have hdiff : (1 + A k)⁻¹ - (1 + A (k + 1))⁻¹ =
        max 0 (p k) / ((1 + A k) * (1 + A (k + 1))) := by
      have h1 : 1 + A k ≠ 0 := hAk.ne'
      have h2 : 1 + A (k + 1) ≠ 0 := hAk1.ne'
      field_simp [h1, h2]; linarith
    rw [hdiff]
    exact div_le_div_of_nonneg_left hp0 (mul_pos hAk hAk1) (by nlinarith)
  calc
    ∑ k ∈ Finset.range n, max 0 (p k) / (1 + A (k + 1)) ^ 2
      ≤ ∑ k ∈ Finset.range n, ((1 + A k)⁻¹ - (1 + A (k + 1))⁻¹) := Finset.sum_le_sum hstep
    _ = (1 + A 0)⁻¹ - (1 + A n)⁻¹ := by
        simpa only [sub_eq_add_neg] using Finset.sum_range_sub' (fun k ↦ (1 + A k)⁻¹) n
    _ ≤ 1 := by
        have hinv_nn : 0 ≤ (1 + A n)⁻¹ := inv_nonneg.mpr (by linarith [hA_nn n])
        simp only [A, Finset.range_zero, Finset.sum_empty, add_zero, inv_one]; linarith

private lemma integrable_maxProb_div_sq (k : ℕ) :
    Integrable
      (fun ω ↦ max 0 (condEventProb ℱ μ s k ω) /
        (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2) μ := by
  have hmeas_Fk : StronglyMeasurable[ℱ k]
      (fun ω ↦ max 0 (condEventProb ℱ μ s k ω) /
        (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2) := by
    let instFk : MeasurableSpace Ω := ℱ k
    have hprod_m : Measurable
        (fun ω ↦ max 0 (condEventProb ℱ μ s k ω) * invCumMaxProb ℱ μ s k ω ^ 2) :=
      (measurable_const.max stronglyMeasurable_condExp.measurable).mul
        ((stronglyMeasurable_invCumMaxProb k).measurable.pow_const 2)
    have heq : (fun ω ↦ max 0 (condEventProb ℱ μ s k ω) /
        (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2) =
      fun ω ↦ max 0 (condEventProb ℱ μ s k ω) * invCumMaxProb ℱ μ s k ω ^ 2 := by
      ext ω; simp only [invCumMaxProb, div_eq_mul_inv, inv_pow]
    exact heq ▸ hprod_m.stronglyMeasurable
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (hmeas_Fk.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_max_left 0 _) (sq_nonneg _))]
  exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (le_max_left 0 _) (sq_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (sum_maxProb_div_sq_le_one (fun j ↦ condEventProb ℱ μ s j ω) (k + 1))

private lemma integral_sq_weightedCondMartingale_eq_sum (hs : ∀ n, MeasurableSet[ℱ n] (s n))
    (n : ℕ) :
    ∫ ω, weightedCondMartingale ℱ μ s n ω ^ 2 ∂μ =
      ∑ k ∈ Finset.range n,
        ∫ ω, (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω) ^ 2 ∂μ := by
  have hadp := stronglyAdapted_weightedCondMartingale (ℱ := ℱ) (μ := μ) hs
  induction n with
  | zero => simp
  | succ k ih =>
    have hWk_L2 := memLp_two_weightedCondMartingale (ℱ := ℱ) (μ := μ) hs k
    have hstep_L2 := memLp_two_weightedStep (ℱ := ℱ) (μ := μ) hs k
    have hWk_sq : Integrable (fun ω ↦ weightedCondMartingale ℱ μ s k ω ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hWk_L2.integrable_norm_pow (by norm_num)
    have hstep_sq : Integrable
        (fun ω ↦ (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω) ^ 2) μ := by
      simpa only [Pi.mul_apply, Real.norm_eq_abs, sq_abs] using
        hstep_L2.integrable_norm_pow (by norm_num)
    have hprod_int := hWk_L2.integrable_mul hstep_L2
    have hcross_int : Integrable (fun ω ↦ 2 * (weightedCondMartingale ℱ μ s k ω *
        (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω))) μ := hprod_int.const_mul 2
    have hsum12_int : Integrable (fun ω ↦ weightedCondMartingale ℱ μ s k ω ^ 2 +
        2 * (weightedCondMartingale ℱ μ s k ω *
          (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω))) μ := hWk_sq.add hcross_int
    have hcross_zero : ∫ ω, weightedCondMartingale ℱ μ s k ω *
        (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω) ∂μ = 0 := by
      have hce : μ[weightedCondMartingale ℱ μ s k *
          (invCumMaxProb ℱ μ s k * condEventIncrement ℱ μ s k) | ℱ k] =ᵐ[μ] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (hadp k) hprod_int
          (hstep_L2.integrable one_le_two), condExp_weightedStep_eq_zero hs k] with ω hp hz
        rw [Pi.zero_apply, hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
      change ∫ ω, (weightedCondMartingale ℱ μ s k *
        (invCumMaxProb ℱ μ s k * condEventIncrement ℱ μ s k)) ω ∂μ = 0
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hce]
      simp only [Pi.zero_apply, integral_zero]
    have hpt : ∀ ω, weightedCondMartingale ℱ μ s (k + 1) ω ^ 2 =
        (weightedCondMartingale ℱ μ s k ω ^ 2 + 2 * (weightedCondMartingale ℱ μ s k ω *
          (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω))) +
        (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω) ^ 2 := fun ω ↦ by
      rw [weightedCondMartingale_succ, weightedStep_eq_mul]; ring
    simp_rw [hpt]
    rw [integral_add hsum12_int hstep_sq, integral_add hWk_sq hcross_int, integral_const_mul,
      hcross_zero, mul_zero, add_zero, ih, Finset.sum_range_succ]

private lemma condExp_sq_condEventIncrement_le (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    μ[fun ω ↦ condEventIncrement ℱ μ s k ω ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ max 0 (condEventProb ℱ μ s k ω) := by
  have hind_int : Integrable ((s (k + 1)).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hs (k + 1)))
  have hp_nn := condEventProb_nonneg_ae ℱ μ s k
  have hpk_L2 : MemLp (condEventProb ℱ μ s k) 2 μ := by
    refine MemLp.of_bound (stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable 1 ?_
    filter_upwards [hp_nn, condEventProb_le_one_ae (ℱ := ℱ) (μ := μ) hs k] with ω h0 h1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h1⟩
  have hpk_sq_int : Integrable (fun ω ↦ condEventProb ℱ μ s k ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hpk_L2.integrable_norm_pow (by norm_num)
  have hprod_int : Integrable (condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ)) μ :=
    hpk_L2.integrable_mul (MemLp.indicator (ℱ.le (k + 1) _ (hs (k + 1))).nullMeasurableSet
      (memLp_const (1 : ℝ) : MemLp _ 2 μ))
  have hexpand : (fun ω ↦ condEventIncrement ℱ μ s k ω ^ 2) =
      ((s (k + 1)).indicator (1 : Ω → ℝ) -
        (2 : ℝ) • (condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ))) +
        fun ω ↦ condEventProb ℱ μ s k ω ^ 2 := by
    ext ω
    simp only [condEventIncrement, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]
    by_cases hm : ω ∈ s (k + 1)
    · simp only [Set.indicator_of_mem hm, Pi.one_apply]; ring
    · simp only [Set.indicator_of_notMem hm]; ring
  rw [hexpand]
  have hce5 : μ[fun ω ↦ condEventProb ℱ μ s k ω ^ 2 | ℱ k] =
      fun ω ↦ condEventProb ℱ μ s k ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_condExp.pow 2) hpk_sq_int
  filter_upwards [condExp_add (hind_int.sub (hprod_int.smul (2 : ℝ))) hpk_sq_int (ℱ k),
    condExp_sub hind_int (hprod_int.smul (2 : ℝ)) (ℱ k),
    condExp_smul (μ := μ) (2 : ℝ)
      (condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ)) (ℱ k),
    condExp_mul_of_stronglyMeasurable_left (m := ℱ k) stronglyMeasurable_condExp
      hprod_int hind_int] with ω e1 e2 e3 e4
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at e1 e2 e3 e4
  rw [hce5] at e1
  have hpk_def : μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω = condEventProb ℱ μ s k ω := rfl
  have hprod_def : μ[condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω =
      condEventProb ℱ μ s k ω ^ 2 := by
    change μ[μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] *
      (s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω = condEventProb ℱ μ s k ω ^ 2
    rw [e4, hpk_def, sq]
  have hval : μ[((s (k + 1)).indicator (1 : Ω → ℝ) -
        (2 : ℝ) • (condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ))) +
        (fun ω ↦ condEventProb ℱ μ s k ω ^ 2) | ℱ k] ω =
      condEventProb ℱ μ s k ω - condEventProb ℱ μ s k ω ^ 2 := by
    rw [e1, e2, e3, hpk_def, hprod_def]; dsimp only; ring
  rw [hval]
  exact (sub_le_self _ (sq_nonneg _)).trans (le_max_right 0 _)

/-- Uniform `L^2` bound for the Dubins–Freedman weighted compensated martingale:
`∫ ω, weightedCondMartingale ℱ μ s n ω ^ 2 ∂μ ≤ μ.real Set.univ` for every `n : ℕ`. -/
theorem integral_sq_weightedCondMartingale_le (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (n : ℕ) :
    ∫ ω, weightedCondMartingale ℱ μ s n ω ^ 2 ∂μ ≤ μ.real Set.univ := by
  rw [integral_sq_weightedCondMartingale_eq_sum hs n]
  have hterm_le : ∀ k ∈ Finset.range n,
      ∫ ω, (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω) ^ 2 ∂μ ≤
        ∫ ω, max 0 (condEventProb ℱ μ s k ω) /
          (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2 ∂μ := by
    intro k _
    have hd_L2 : MemLp (condEventIncrement ℱ μ s k) 2 μ := by
      refine MemLp.of_bound ((stronglyMeasurable_condEventIncrement hs k).mono
        (ℱ.le (k + 1))).aestronglyMeasurable 1 ?_
      filter_upwards [condEventIncrement_abs_le_ae hs k] with ω hω; rwa [Real.norm_eq_abs]
    have hd_sq_int : Integrable (fun ω ↦ condEventIncrement ℱ μ s k ω ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hd_L2.integrable_norm_pow (by norm_num)
    let v2 : Ω → ℝ := fun ω ↦ invCumMaxProb ℱ μ s k ω ^ 2
    let d2 : Ω → ℝ := fun ω ↦ condEventIncrement ℱ μ s k ω ^ 2
    have hv2_meas : StronglyMeasurable[ℱ k] v2 := (stronglyMeasurable_invCumMaxProb k).pow 2
    have hstep_sq_int : Integrable (v2 * d2) μ := by
      have h1 : Integrable
          (fun ω ↦ (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω) ^ 2) μ := by
        simpa only [Pi.mul_apply, Real.norm_eq_abs, sq_abs] using
          (memLp_two_weightedStep (ℱ := ℱ) (μ := μ) hs k).integrable_norm_pow (by norm_num)
      exact h1.congr (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply, v2, d2]; ring)
    have hpull := condExp_mul_of_stronglyMeasurable_left hv2_meas hstep_sq_int hd_sq_int
    have hlhs_eq : ∫ ω, (invCumMaxProb ℱ μ s k ω * condEventIncrement ℱ μ s k ω) ^ 2 ∂μ =
        ∫ ω, (v2 * d2) ω ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply, v2, d2]; ring)
    rw [hlhs_eq, ← integral_condExp (ℱ.le k), integral_congr_ae hpull]
    refine integral_mono_ae (integrable_condExp.congr hpull) (integrable_maxProb_div_sq k) ?_
    filter_upwards [condExp_sq_condEventIncrement_le hs k] with ω hω
    simp only [Pi.mul_apply, v2, invCumMaxProb, inv_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr (sq_nonneg _))
  have hrhs_int : ∀ k ∈ Finset.range n, Integrable
      (fun ω ↦ max 0 (condEventProb ℱ μ s k ω) /
        (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2) μ :=
    fun k _ ↦ integrable_maxProb_div_sq k
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← integral_finsetSum _ hrhs_int]
  refine (integral_mono (integrable_finsetSum _ hrhs_int) (integrable_const 1)
    fun ω ↦ sum_maxProb_div_sq_le_one (fun j ↦ condEventProb ℱ μ s j ω) n).trans_eq ?_
  simp

private lemma eLpNorm_one_weightedCondMartingale_le (hs : ∀ n, MeasurableSet[ℱ n] (s n))
    (n : ℕ) :
    eLpNorm (weightedCondMartingale ℱ μ s n) 1 μ ≤ ↑(μ.real Set.univ).toNNReal := by
  have hL2 := memLp_two_weightedCondMartingale (ℱ := ℱ) (μ := μ) hs n
  have h_int : Integrable (weightedCondMartingale ℱ μ s n) μ := hL2.integrable one_le_two
  have h_sq_int : Integrable (fun ω ↦ weightedCondMartingale ℱ μ s n ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hL2.integrable_norm_pow (by norm_num)
  have h_add_int : Integrable (fun ω ↦ weightedCondMartingale ℱ μ s n ω ^ 2 + 1) μ :=
    h_sq_int.add (integrable_const 1)
  have h_pt : ∀ ω, ‖weightedCondMartingale ℱ μ s n ω‖ ≤
      (weightedCondMartingale ℱ μ s n ω ^ 2 + 1) / 2 := fun ω ↦ by
    rw [Real.norm_eq_abs]
    linarith [sq_nonneg (|weightedCondMartingale ℱ μ s n ω| - 1),
      sq_abs (weightedCondMartingale ℱ μ s n ω)]
  have h_amgm : ∫ ω, ‖weightedCondMartingale ℱ μ s n ω‖ ∂μ ≤ μ.real Set.univ := by
    refine (integral_mono h_int.norm (h_add_int.div_const 2) h_pt).trans ?_
    rw [integral_div, integral_add h_sq_int (integrable_const 1)]
    simp only [integral_const, smul_eq_mul, mul_one]
    linarith [integral_sq_weightedCondMartingale_le (ℱ := ℱ) (μ := μ) hs n]
  rw [eLpNorm_one_eq_lintegral_eNorm h_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm h_int,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h_amgm

/-- Almost-everywhere convergence of the Dubins–Freedman weighted compensated martingale on any
finite measure space. -/
theorem ae_exists_tendsto_weightedCondMartingale (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n ↦ weightedCondMartingale ℱ μ s n ω) atTop (𝓝 c) :=
  (martingale_weightedCondMartingale hs).submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le (eLpNorm_one_weightedCondMartingale_le hs)).trans_lt ENNReal.coe_lt_top)

/-- **Dubins–Freedman quantitative conditional Borel–Cantelli ratio theorem** (compensator
divergence form): for an adapted sequence of events `s` on a finite measure space, almost
everywhere on the event where `cumCondEventProb ℱ μ s n ω → +∞`, the ratio
`BorelCantelli.process s n ω / cumCondEventProb ℱ μ s n ω` converges to `1` as `n → ∞`. -/
theorem ae_tendsto_process_div_cumCondEventProb_of_tendsto_atTop
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cumCondEventProb ℱ μ s n ω) atTop atTop →
      Tendsto (fun n ↦ BorelCantelli.process s n ω / cumCondEventProb ℱ μ s n ω)
        atTop (𝓝 1) := by
  filter_upwards [ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ s),
    ae_exists_tendsto_weightedCondMartingale (ℱ := ℱ) (μ := μ) hs] with ω hnn ⟨c, hc⟩ hA_top
  let x : ℕ → ℝ := fun k ↦ (s (k + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s k ω
  let b : ℕ → ℝ := fun k ↦ 1 + cumCondEventProb ℱ μ s (k + 1) ω
  have hmax_eq : ∀ j, max 0 (condEventProb ℱ μ s j ω) = condEventProb ℱ μ s j ω :=
    fun j ↦ max_eq_right (hnn j)
  have hnn' : ∀ i, 0 ≤ condEventProb ℱ μ s i ω := fun i ↦ by
    simpa only [Pi.zero_apply] using hnn i
  have hb0 : 0 < b 0 := by
    simp only [b, zero_add, cumCondEventProb_apply, Finset.range_one, Finset.sum_singleton]
    linarith [hnn' 0]
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun k ↦ by
    simp only [b, cumCondEventProb_succ, Pi.add_apply]; linarith [hnn' (k + 1)]
  have hb_top : Tendsto b atTop atTop :=
    tendsto_const_nhds.add_atTop (hA_top.comp (tendsto_add_atTop_nat 1))
  have hu : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 c) :=
    hc.congr fun n ↦ by
      rw [weightedCondMartingale_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [x, b, cumCondEventProb_apply, hmax_eq]
  have hkron := Real.tendsto_inv_mul_sum_range_succ_zero_of_tendsto_sum_div hb0 hb_mono hb_top hu
  have hdiff : Tendsto
      (fun n ↦ (BorelCantelli.process s n ω - cumCondEventProb ℱ μ s n ω) /
        (1 + cumCondEventProb ℱ μ s n ω)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hkron.congr fun n ↦ ?_
    simp only [x, b, Finset.sum_sub_distrib, BorelCantelli.process, Finset.sum_apply,
      cumCondEventProb_apply, div_eq_inv_mul]
  have hfac : Tendsto
      (fun n ↦ (1 + cumCondEventProb ℱ μ s n ω) / cumCondEventProb ℱ μ s n ω) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (cumCondEventProb ℱ μ s n ω)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_inv_atTop_zero.comp hA_top).add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hA_top.eventually_gt_atTop 0] with n hn
    have hne : cumCondEventProb ℱ μ s n ω ≠ 0 := hn.ne'
    field_simp [hne]
  have hprod := (hdiff.mul hfac).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_mul, zero_add] at hprod
  refine hprod.congr' ?_
  filter_upwards [hA_top.eventually_gt_atTop 0] with n hn
  have hAn_ne : cumCondEventProb ℱ μ s n ω ≠ 0 := hn.ne'
  have h1An_ne : 1 + cumCondEventProb ℱ μ s n ω ≠ 0 := by linarith
  field_simp [hAn_ne, h1An_ne]; ring

/-- **Dubins–Freedman quantitative conditional Borel–Cantelli ratio theorem** (non-summable form):
for an adapted sequence of events `s` on a finite measure space, almost everywhere on the event
where `fun k ↦ condEventProb ℱ μ s k ω` is not summable, the ratio
`BorelCantelli.process s n ω / cumCondEventProb ℱ μ s n ω` converges to `1` as `n → ∞`. -/
theorem ae_tendsto_process_div_cumCondEventProb_of_not_summable
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ condEventProb ℱ μ s k ω) →
      Tendsto (fun n ↦ BorelCantelli.process s n ω / cumCondEventProb ℱ μ s n ω)
        atTop (𝓝 1) := by
  filter_upwards [ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ s),
    ae_tendsto_process_div_cumCondEventProb_of_tendsto_atTop (ℱ := ℱ) (μ := μ) hs]
    with ω hnn hrat hnsum
  refine hrat ?_
  simpa only [cumCondEventProb_apply] using
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hnsum

/-- **Dubins–Freedman quantitative conditional Borel–Cantelli ratio theorem** (`limsup` form):
for an adapted sequence of events `s` on a finite measure space, almost everywhere on
`limsup s atTop`, the ratio `BorelCantelli.process s n ω / cumCondEventProb ℱ μ s n ω` converges
to `1` as `n → ∞`. -/
theorem ae_tendsto_process_div_cumCondEventProb_of_mem_limsup
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ∀ᵐ ω ∂μ, ω ∈ limsup s atTop →
      Tendsto (fun n ↦ BorelCantelli.process s n ω / cumCondEventProb ℱ μ s n ω)
        atTop (𝓝 1) := by
  filter_upwards [ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hs,
    ae_tendsto_process_div_cumCondEventProb_of_not_summable (ℱ := ℱ) (μ := μ) hs]
    with ω hiff hrat hmem
  exact hrat (hiff.mp hmem)

end FiniteMeasure

end DubinsFreedman

/-! ### Random-regime separation witness on a fair Bernoulli probability space -/

section SeparationWitness

/-- Random-regime separation witness on `Bool` under the fair `bernoulliMeasure` and constant
discrete filtration `Filtration.const ℕ ⊤`: for the adapted event sequence `s n = {true}`, the
random divergence locus `{ω | ¬ Summable (fun k ↦ condEventProb ℱ μ s k ω)}` equals `{true}` of
probability `1 / 2`, with exact ratio `1` at `true` (`n ≥ 1`) and `0` counts at `false`. -/
theorem exists_bernoulli_condEventProb_regime_separation :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let μ : Measure Bool := bernoulliMeasure true false p
    let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
    let s : ℕ → Set Bool := fun _ ↦ {true}
    (∀ n, MeasurableSet[ℱ n] (s n)) ∧
      (∀ k, condEventProb ℱ μ s k = (s (k + 1)).indicator 1) ∧
      {ω : Bool | ¬ Summable (fun k ↦ condEventProb ℱ μ s k ω)} = {true} ∧
      μ.real {ω : Bool | ¬ Summable (fun k ↦ condEventProb ℱ μ s k ω)} = 1 / 2 ∧
      (∀ n ≥ 1, BorelCantelli.process s n true / cumCondEventProb ℱ μ s n true = 1) ∧
      (∀ n, BorelCantelli.process s n false = 0 ∧ cumCondEventProb ℱ μ s n false = 0) := by
  intro p μ ℱ s
  have hmeas : ∀ n, MeasurableSet[ℱ n] (s n) := fun _ ↦ trivial
  have hcond : ∀ k, condEventProb ℱ μ s k = (s (k + 1)).indicator (1 : Bool → ℝ) := fun k ↦ by
    rw [condEventProb_def]
    exact condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_one.indicator (hmeas (k + 1)))
      ((integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hmeas (k + 1))))
  have hlocus : {ω : Bool | ¬ Summable (fun k ↦ condEventProb ℱ μ s k ω)} = {true} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hcond]
    cases b with
    | false =>
      simp only [s, Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true,
        Set.indicator_of_notMem, summable_zero, not_true_eq_false]
    | true =>
      simp only [s, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, iff_true]
      intro hsum
      have h0 := hsum.tendsto_atTop_zero
      rw [tendsto_const_nhds_iff] at h0; norm_num at h0
  have hprob : μ.real {ω : Bool | ¬ Summable (fun k ↦ condEventProb ℱ μ s k ω)} = 1 / 2 := by
    rw [hlocus, bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) p
      (s := ({true} : Set Bool)) trivial (Set.mem_singleton true) (by simp)]
  have htrue : ∀ n ≥ 1, BorelCantelli.process s n true / cumCondEventProb ℱ μ s n true = 1 := by
    intro n hn
    have hN : BorelCantelli.process s n true = (n : ℝ) := by simp [BorelCantelli.process, s]
    have hA : cumCondEventProb ℱ μ s n true = (n : ℝ) := by
      rw [cumCondEventProb_apply]; simp_rw [hcond]; simp [s]
    rw [hN, hA, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hfalse : ∀ n,
      BorelCantelli.process s n false = 0 ∧ cumCondEventProb ℱ μ s n false = 0 := fun n ↦
    ⟨by simp [BorelCantelli.process, s],
      by rw [cumCondEventProb_apply]; simp_rw [hcond]; simp [s]⟩
  exact ⟨hmeas, hcond, hlocus, hprob, htrue, hfalse⟩

end SeparationWitness

end MeasureTheory

end
