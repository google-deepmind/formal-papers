module

public import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.StoppedEstimate
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Probability.Process.HittingTime

/-!
# Paul Lévy's Martingale Characterization of Brownian Motion

This module completes the proof of Paul Lévy's martingale characterization of real Brownian motion
on arbitrary raw filtrations without right-continuity or null-completion assumptions:

1. **Quadratic-variation to exponential-martingale implication**: via null augmentation onto the
   almost-sure path-continuity event, stopping at the exit times of `[-K, K]`, uniform-grid
   telescoping, the stopped $L^2$ increment and Taylor remainder estimates from
   `PaperLib.Probability.StochasticCalculus.LevyCharacterization.StoppedEstimate`, and
   dominated convergence as `K → ∞`.
2. **Three-way equivalence (`ProbabilityTheory.levy_characterization_tfae`)**: for an `ℱ`-adapted
   real process `W` on a probability space `(Ω, mΩ, P)` with `P`-almost surely continuous sample
   paths and `W 0 =ᵐ[P] 0`, the following three conditions are equivalent:
   - `IsFilteredPreBrownianReal ℱ W P`;
   - `∀ θ : ℝ, Martingale (levyComplexExp θ W) ℱ P`;
   - `Martingale W ℱ P ∧ (∀ t : ℝ≥0, MemLp (W t) 2 P) ∧ Martingale (fun t ω ↦ W t ω ^ 2 - t) ℱ P`.
3. **Pairwise equivalences, `IsBrownianReal` criterion, and `[Nontrivial]` witnesses**: pairwise
   `↔` formulations, direct `IsBrownianReal` criterion from `Martingale W` and
   `Martingale (W² - t)`, and positive and negative witnesses on nontrivial Wiener space.

## Main declarations

* `ProbabilityTheory.levy_characterization_tfae`,
  `ProbabilityTheory.isFilteredPreBrownianReal_iff_martingale_and_sq_sub`,
  `ProbabilityTheory.forall_martingale_levyComplexExp_iff_martingale_and_sq_sub`,
  `ProbabilityTheory.isBrownianReal_of_martingale_and_sq_sub`.
* `ProbabilityTheory.exists_nontrivial_levy_characterization`,
  `ProbabilityTheory.exists_nontrivial_martingale_not_isFilteredPreBrownianReal`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Uniform-grid oscillation, stopping, and exponential martingale convergence -/

section PrivateHelpers

private lemma min_untopA_le (u : ℝ≥0) (c : WithTop ℝ≥0) :
    (min (u : WithTop ℝ≥0) c).untopA ≤ u := by
  cases c with
  | top => rw [min_eq_left le_top]; exact le_rfl
  | coe r => rw [← WithTop.coe_min]; exact min_le_left u r

private lemma sub_min_untopA_bounds {u v : ℝ≥0} (huv : u ≤ v) (c : WithTop ℝ≥0) :
    0 ≤ ((min (v : WithTop ℝ≥0) c).untopA : ℝ) - ((min (u : WithTop ℝ≥0) c).untopA : ℝ) ∧
      ((min (v : WithTop ℝ≥0) c).untopA : ℝ) - ((min (u : WithTop ℝ≥0) c).untopA : ℝ) ≤
        (v : ℝ) - (u : ℝ) := by
  cases c with
  | top =>
    rw [min_eq_left le_top, min_eq_left le_top]
    exact ⟨sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv), le_rfl⟩
  | coe r =>
    rw [← WithTop.coe_min v r, ← WithTop.coe_min u r]
    change 0 ≤ ((min v r : ℝ≥0) : ℝ) - ((min u r : ℝ≥0) : ℝ) ∧
      ((min v r : ℝ≥0) : ℝ) - ((min u r : ℝ≥0) : ℝ) ≤ (v : ℝ) - (u : ℝ)
    rw [NNReal.coe_min, NNReal.coe_min]
    have h1 : (u : ℝ) ≤ v := NNReal.coe_le_coe.mpr huv
    refine ⟨sub_nonneg.mpr (min_le_min_right (r : ℝ) h1), ?_⟩
    rcases le_total (v : ℝ) (r : ℝ) with hvr | hrv
    · rw [min_eq_left hvr, min_eq_left (h1.trans hvr)]
    · rcases le_total (u : ℝ) (r : ℝ) with hur | hru
      · rw [min_eq_right hrv, min_eq_left hur]; linarith
      · rw [min_eq_right hrv, min_eq_right hru]; linarith

private lemma norm_exp_I_add_half_sq_le (θ x : ℝ) {r t : ℝ≥0} (hrt : r ≤ t) (c : WithTop ℝ≥0) :
    ‖Complex.exp (Complex.I * θ * x +
      (1 / 2 : ℂ) * θ ^ 2 * ((min (r : WithTop ℝ≥0) c).untopA : ℝ))‖ ≤
      Real.exp (θ ^ 2 * (t : ℝ) / 2) := by
  have heq : Complex.I * θ * x + (1 / 2 : ℂ) * θ ^ 2 * ((min (r : WithTop ℝ≥0) c).untopA : ℝ) =
      Complex.I * ((θ * x : ℝ) : ℂ) +
        ((θ ^ 2 * ((min (r : WithTop ℝ≥0) c).untopA : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.norm_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.mpr ((min_untopA_le r c).trans hrt)) (sq_nonneg θ)) zero_le_two)

private def gridPt (s t : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  s + (j : ℝ≥0) * (t - s) / ((n + 1 : ℕ) : ℝ≥0)

private def gridOsc {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    (fun j ↦ |X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω|)

private def gridSumSq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω) ^ 2

private lemma gridPt_zero (s t : ℝ≥0) (n : ℕ) : gridPt s t n 0 = s := by simp [gridPt]

private lemma le_gridPt (s t : ℝ≥0) (n j : ℕ) : s ≤ gridPt s t n j := by
  rw [gridPt]; exact le_self_add

private lemma gridPt_top {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : gridPt s t n (n + 1) = t := by
  have hne : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [gridPt, mul_div_cancel_left₀ (t - s) hne, add_tsub_cancel_of_le hst]

private lemma gridPt_mono (s t : ℝ≥0) (n : ℕ) : Monotone (gridPt s t n) :=
  fun _ _ hij ↦ by dsimp only [gridPt]; gcongr

private lemma tendsto_gridOsc_zero {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous (fun r ↦ X r ω)) {s t : ℝ≥0} (hst : s < t) :
    Tendsto (fun n : ℕ ↦ gridOsc X s t n ω) atTop (𝓝 0) := by
  have huc : UniformContinuousOn (fun r ↦ X r ω) (Set.Icc s t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) :
      Tendsto (fun n : ℕ ↦ ((t : ℝ) - s) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hne_range : (Finset.range (n + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)
  have hnonneg : 0 ≤ gridOsc X s t n ω :=
    (abs_nonneg _).trans (Finset.le_sup'
      (fun j ↦ |X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω|)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, gridOsc]
  refine (Finset.sup'_lt_iff hne_range).mpr fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have huj_mem : ∀ k ≤ n + 1, gridPt s t n k ∈ Set.Icc s t := fun k hk ↦
    ⟨le_gridPt s t n k, (gridPt_mono s t n hk).trans_eq (gridPt_top hst.le n)⟩
  have hdist : dist (gridPt s t n (j + 1)) (gridPt s t n j) < δ := by
    have hle : gridPt s t n j ≤ gridPt s t n (j + 1) := gridPt_mono s t n (Nat.le_succ j)
    have hdiff : ((gridPt s t n (j + 1) : ℝ) - (gridPt s t n j : ℝ)) =
        ((t : ℝ) - s) / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [gridPt]; push_cast [NNReal.coe_sub hst.le]; ring
    have hn_dist := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_pos (div_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)) (by positivity))] at hn_dist
    rwa [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)), hdiff]
  simpa only [Real.dist_eq] using hosc (gridPt s t n (j + 1)) (huj_mem (j + 1) hj)
    (gridPt s t n j) (huj_mem j (Nat.le_of_lt hj)) hdist

private lemma tendsto_integral_osc_and_mul_sumSq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hMX : Martingale X ℱ P) (hcX : ∀ ω, Continuous (fun r ↦ X r ω))
    {K : ℝ} (hXb : ∀ r ω, |X r ω| ≤ K) {s t : ℝ≥0} (hst : s < t) :
    Tendsto (fun n ↦ ∫ ω, gridOsc X s t n ω ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P) atTop (𝓝 0) ∧
      (∀ n, Integrable (gridOsc X s t n) P) ∧
      (∀ n, Integrable (fun ω ↦ gridOsc X s t n ω * gridSumSq X s t n ω) P) := by
  have hosc_meas : ∀ n, Measurable (gridOsc X s t n) := fun n ↦ by
    have heq : gridOsc X s t n = (Finset.range (n + 1)).sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
        (fun j ω ↦ |X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω|) := by
      ext ω; rw [gridOsc, Finset.sup'_apply]
    rw [heq]
    exact Finset.measurable_sup' _ fun j _ ↦ continuous_abs.measurable.comp
      (((hMX.stronglyMeasurable _).mono (ℱ.le _)).sub
        ((hMX.stronglyMeasurable _).mono (ℱ.le _))).measurable
  have hosc_bnds : ∀ n ω, 0 ≤ gridOsc X s t n ω ∧ gridOsc X s t n ω ≤ 2 * K := fun n ω ↦
    ⟨(abs_nonneg _).trans (Finset.le_sup'
        (fun j ↦ |X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω|)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))),
      Finset.sup'_le _ _ fun j _ ↦
        (abs_sub _ _).trans (by linarith [hXb (gridPt s t n (j + 1)) ω, hXb (gridPt s t n j) ω])⟩
  have hsumSq_meas : ∀ n, Measurable (gridSumSq X s t n) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦
      ((((hMX.stronglyMeasurable _).mono (ℱ.le _)).sub
        ((hMX.stronglyMeasurable _).mono (ℱ.le _))).measurable.pow_const 2)
  have hsumSq_bnd : ∀ n ω, 0 ≤ gridSumSq X s t n ω ∧
      gridSumSq X s t n ω ≤ (n + 1 : ℝ) * (4 * K ^ 2) := fun n ω ↦ by
    refine ⟨Finset.sum_nonneg fun j _ ↦ sq_nonneg _, ?_⟩
    calc ∑ j ∈ Finset.range (n + 1), (X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω) ^ 2
        ≤ ∑ _ ∈ Finset.range (n + 1), (4 * K ^ 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hjb : |X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω| ≤ 2 * K :=
            (abs_sub _ _).trans (by linarith [hXb (gridPt s t n (j + 1)) ω, hXb (gridPt s t n j) ω])
          linarith [sq_le_sq.mpr (hjb.trans (le_abs_self _))]
      _ = (n + 1 : ℝ) * (4 * K ^ 2) := by simp
  have hosc_norm : ∀ n ω, ‖gridOsc X s t n ω‖ ≤ 2 * K := fun n ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hosc_bnds n ω).1]; exact (hosc_bnds n ω).2
  have hosc_sq_bnd : ∀ n ω, ‖gridOsc X s t n ω ^ 2‖ ≤ 4 * K ^ 2 := fun n ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hosc_abs : |gridOsc X s t n ω| ≤ |2 * K| := by
      rw [abs_of_nonneg (hosc_bnds n ω).1]; exact (hosc_bnds n ω).2.trans (le_abs_self _)
    exact (sq_le_sq.mpr hosc_abs).trans_eq (by ring)
  have hosc_tendsto : ∀ ω, Tendsto (fun n ↦ gridOsc X s t n ω) atTop (𝓝 0) :=
    fun ω ↦ tendsto_gridOsc_zero (hcX ω) hst
  have hosc_int_tendsto : Tendsto (fun n ↦ ∫ ω, gridOsc X s t n ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ 2 * K)
        (fun n ↦ (hosc_meas n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ .of_forall (hosc_norm n)) (.of_forall hosc_tendsto)
  have hosc_sq_tendsto : Tendsto (fun n ↦ ∫ ω, gridOsc X s t n ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hraw := tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ 4 * K ^ 2)
      (fun n ↦ ((hosc_meas n).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall (hosc_sq_bnd n))
      (.of_forall fun ω ↦ by simpa using (hosc_tendsto ω).pow 2)
    simpa only [integral_const, smul_zero] using hraw
  have hint_osc : ∀ n, Integrable (gridOsc X s t n) P := fun n ↦
    Integrable.of_bound (hosc_meas n).aestronglyMeasurable (2 * K) (.of_forall (hosc_norm n))
  have hint_prod : ∀ n, Integrable (fun ω ↦ gridOsc X s t n ω * gridSumSq X s t n ω) P := fun n ↦
    Integrable.of_bound ((hosc_meas n).mul (hsumSq_meas n)).aestronglyMeasurable
      (2 * K * ((n + 1 : ℝ) * (4 * K ^ 2))) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hosc_bnds n ω).1 (hsumSq_bnd n ω).1)]
        exact mul_le_mul (hosc_bnds n ω).2 (hsumSq_bnd n ω).2 (hsumSq_bnd n ω).1
          (by linarith [(hosc_bnds n ω).1, (hosc_bnds n ω).2]))
  refine ⟨hosc_int_tendsto, ?_, hint_osc, hint_prod⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (6 * K ^ 4 + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa using hosc_sq_tendsto.const_mul (4 * δ)⁻¹ :
      Tendsto (fun n ↦ (4 * δ)⁻¹ * ∫ ω, gridOsc X s t n ω ^ 2 ∂P) atTop (𝓝 0))
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hint_osc2 : Integrable (fun ω ↦ gridOsc X s t n ω ^ 2) P :=
    Integrable.of_bound ((hosc_meas n).pow_const 2).aestronglyMeasurable (4 * K ^ 2)
      (.of_forall (hosc_sq_bnd n))
  have hint_sumSq2 : Integrable (fun ω ↦ gridSumSq X s t n ω ^ 2) P :=
    Integrable.of_bound ((hsumSq_meas n).pow_const 2).aestronglyMeasurable
      (((n + 1 : ℝ) * (4 * K ^ 2)) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hsumSq_bnd n ω).1 (hsumSq_bnd n ω).2 2)
  have hyoung : ∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P ≤
      (4 * δ)⁻¹ * (∫ ω, gridOsc X s t n ω ^ 2 ∂P) + δ * (∫ ω, gridSumSq X s t n ω ^ 2 ∂P) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_osc2.const_mul _) (hint_sumSq2.const_mul _)]
    refine integral_mono (hint_prod n) ((hint_osc2.const_mul _).add (hint_sumSq2.const_mul _))
      fun ω ↦ ?_
    dsimp only
    have halg : (4 * δ)⁻¹ * gridOsc X s t n ω ^ 2 + δ * gridSumSq X s t n ω ^ 2 -
        gridOsc X s t n ω * gridSumSq X s t n ω =
        (4 * δ)⁻¹ * (gridOsc X s t n ω - 2 * δ * gridSumSq X s t n ω) ^ 2 := by
      have := hδ.ne'; field_simp; ring
    linarith [show 0 ≤ (4 * δ)⁻¹ * (gridOsc X s t n ω - 2 * δ * gridSumSq X s t n ω) ^ 2 by
      positivity]
  have h6K4 : ∫ ω, gridSumSq X s t n ω ^ 2 ∂P ≤ 6 * K ^ 4 :=
    integral_sq_sum_sub_sq_le hMX hXb (gridPt_mono s t n) n
  have hterm1 : (4 * δ)⁻¹ * ∫ ω, gridOsc X s t n ω ^ 2 ∂P < ε / 2 := by
    have hn' := hN n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))] at hn'
  have hterm2 : δ * ∫ ω, gridSumSq X s t n ω ^ 2 ∂P < ε / 2 := by
    calc δ * ∫ ω, gridSumSq X s t n ω ^ 2 ∂P
        ≤ δ * (6 * K ^ 4) := mul_le_mul_of_nonneg_left h6K4 hδ.le
      _ < δ * (6 * K ^ 4 + 1) := by nlinarith
      _ = ε / 2 := by dsimp only [δ]; field_simp [show (6 * K ^ 4 + 1 : ℝ) ≠ 0 by positivity]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun ω ↦ mul_nonneg (hosc_bnds n ω).1 (hsumSq_bnd n ω).1)]
  linarith

private lemma stopped_martingale_and_sq_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hadp : Adapted ℱ W) (hc : ∀ ω, Continuous (fun r ↦ W r ω))
    (hM : Martingale W ℱ P)
    (hMsq : Martingale (fun r ω ↦ W r ω ^ 2 - (r : ℝ)) ℱ P) (K : ℝ) :
    let τ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (fun r ↦ |W r ω|) (Set.Ici K) 0
    let X : ℝ≥0 → Ω → ℝ := stoppedProcess W τ
    let TK : ℝ≥0 → Ω → ℝ := stoppedProcess (fun (r : ℝ≥0) (_ : Ω) ↦ (r : ℝ)) τ
    Martingale X ℱ P ∧ Martingale (fun r ω ↦ X r ω ^ 2 - TK r ω) ℱ P ∧
      StronglyAdapted ℱ TK ∧ (∀ ω, Continuous (fun r ↦ X r ω)) := by
  intro τ X TK
  have hτ : IsStoppingTime ℱ τ :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed
      (fun r ↦ continuous_abs.measurable.comp (hadp r)) (fun ω ↦ (hc ω).abs) isClosed_Ici 0
  exact ⟨hM.stoppedProcess_of_continuous hc hτ,
    hMsq.stoppedProcess_of_continuous (fun ω ↦ ((hc ω).pow 2).sub NNReal.continuous_coe) hτ,
    (((StronglyAdapted.isStronglyPredictable_of_continuous
      (u := fun (r : ℝ≥0) (_ : Ω) ↦ (r : ℝ)) (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ NNReal.continuous_coe)).isStronglyProgressive).stoppedProcess hτ).stronglyAdapted,
    fun ω ↦ continuous_stoppedProcess (hc ω) τ⟩

private lemma setIntegral_stopped_levyComplexExp_sub_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hadp : Adapted ℱ W) (hc : ∀ ω, Continuous (fun r ↦ W r ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hM : Martingale W ℱ P)
    (hMsq : Martingale (fun r ω ↦ W r ω ^ 2 - (r : ℝ)) ℱ P)
    (θ : ℝ) {K : ℝ} (hK : 0 < K) {s t : ℝ≥0} (hst : s < t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let τ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (fun r ↦ |W r ω|) (Set.Ici K) 0
    let X : ℝ≥0 → Ω → ℝ := stoppedProcess W τ
    let TK : ℝ≥0 → Ω → ℝ := stoppedProcess (fun (r : ℝ≥0) (_ : Ω) ↦ (r : ℝ)) τ
    let Z : ℝ≥0 → Ω → ℂ := fun r ω ↦
      Complex.exp (Complex.I * θ * X r ω + (1 / 2 : ℂ) * θ ^ 2 * TK r ω)
    ∫ ω in A, (Z t ω - Z s ω) ∂P = 0 := by
  intro τ X TK Z
  obtain ⟨hMX, hMXsq, hadpTK, hcX⟩ := stopped_martingale_and_sq_sub hadp hc hM hMsq K
  have hXb : ∀ r ω, |X r ω| ≤ K := abs_stoppedProcess_hittingAfter_Ici_le hc h0 hK
  have hTK_le : ∀ {r b : ℝ≥0}, r ≤ b → ∀ ω, |TK r ω| ≤ (b : ℝ) := fun {r b} hrb ω ↦ by
    have hnonneg : 0 ≤ TK r ω := NNReal.coe_nonneg _
    rw [abs_of_nonneg hnonneg]
    exact NNReal.coe_le_coe.mpr ((min_untopA_le r (τ ω)).trans hrb)
  have hadpZ : StronglyAdapted ℱ Z := fun r ↦
    Continuous.comp_stronglyMeasurable (g := fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * θ * p.1 + (1 / 2 : ℂ) * θ ^ 2 * p.2)) (by fun_prop)
      ((hMX.stronglyMeasurable r).prodMk (hadpTK r))
  let B₀ : ℝ := θ ^ 2 * (t : ℝ) / 2
  let C : ℝ := Real.exp B₀
  have hCpos : 0 < C := Real.exp_pos B₀
  have hZb : ∀ {r : ℝ≥0}, r ≤ t → ∀ ω, ‖Z r ω‖ ≤ C := fun {r} hrt ω ↦
    norm_exp_I_add_half_sq_le θ (X r ω) hrt (τ ω)
  obtain ⟨hosc_int_tendsto, hprod_osc_tendsto, hint_osc, hint_prod⟩ :=
    tendsto_integral_osc_and_mul_sumSq hMX hcX hXb hst
  let E : ℝ := Real.exp (2 * |θ| * K)
  let c₁ : ℝ := C * (|θ| ^ 3 * E)
  let c₂ : ℝ := C ^ 2 * (θ ^ 4 * ((t : ℝ) - s) ^ 2 / 4)
  let c₃ : ℝ := C ^ 2 * |θ| ^ 3 * E * ((t : ℝ) - s) / 2
  have hmain_le : ∀ n : ℕ, ‖∫ ω in A, (Z t ω - Z s ω) ∂P‖ ≤
      c₁ * (∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P) + c₂ / ((n + 1 : ℕ) : ℝ) +
        c₃ * (∫ ω, gridOsc X s t n ω ∂P) := by
    intro n
    let Δ : ℕ → Ω → ℝ := fun j ω ↦ X (gridPt s t n (j + 1)) ω - X (gridPt s t n j) ω
    let η : ℕ → Ω → ℝ := fun j ω ↦ TK (gridPt s t n (j + 1)) ω - TK (gridPt s t n j) ω
    let Mterm : ℕ → Ω → ℂ := fun j ω ↦
      Z (gridPt s t n j) ω * (Complex.I * θ * (Δ j ω : ℂ) -
        (1 / 2 : ℂ) * θ ^ 2 * ((Δ j ω ^ 2 - η j ω : ℝ) : ℂ))
    let Rterm : ℕ → Ω → ℂ := fun j ω ↦
      Z (gridPt s t n (j + 1)) ω - Z (gridPt s t n j) ω - Mterm j ω
    have huj_le_t : ∀ j ≤ n + 1, gridPt s t n j ≤ t := fun j hj ↦
      (gridPt_mono s t n hj).trans_eq (gridPt_top hst.le n)
    have hM_int_zero : ∀ j ∈ Finset.range (n + 1), ∫ ω in A, Mterm j ω ∂P = 0 := fun j hj ↦
      setIntegral_stopped_step_martingale_eq_zero hMX hMXsq hadpTK hadpZ hCpos hXb
        (gridPt_mono s t n (Nat.le_succ j)) (fun r hr ω ↦ hTK_le hr ω)
        (hZb (huj_le_t j (Nat.le_of_lt (Finset.mem_range.mp hj)))) θ
        (ℱ.le s A hA) (ℱ.mono (le_gridPt s t n j) A hA)
    have hZ_int : ∀ k ≤ n + 1, Integrable (Z (gridPt s t n k)) P := fun k hk ↦
      Integrable.of_bound ((hadpZ _).mono (ℱ.le _)).aestronglyMeasurable C
        (.of_forall (hZb (huj_le_t k hk)))
    have hM_int : ∀ j ∈ Finset.range (n + 1), Integrable (Mterm j) P := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have hΔ_sm : StronglyMeasurable (Δ j) :=
        ((hMX.stronglyMeasurable _).mono (ℱ.le _)).sub ((hMX.stronglyMeasurable _).mono (ℱ.le _))
      have hη_sm : StronglyMeasurable (η j) :=
        ((hadpTK _).mono (ℱ.le _)).sub ((hadpTK _).mono (ℱ.le _))
      have hM_sm : StronglyMeasurable (Mterm j) :=
        ((hadpZ _).mono (ℱ.le _)).mul
          ((stronglyMeasurable_const.mul
            (Complex.continuous_ofReal.comp_stronglyMeasurable hΔ_sm)).sub
            (stronglyMeasurable_const.mul
              (Complex.continuous_ofReal.comp_stronglyMeasurable ((hΔ_sm.pow 2).sub hη_sm))))
      refine Integrable.of_bound hM_sm.aestronglyMeasurable
        (C * (|θ| * (2 * K) + (1 / 2 : ℝ) * θ ^ 2 * (4 * K ^ 2 + 2 * (t : ℝ))))
        (.of_forall fun ω ↦ ?_)
      have hΔb : |Δ j ω| ≤ 2 * K :=
        (abs_sub _ _).trans (by linarith [hXb (gridPt s t n (j + 1)) ω, hXb (gridPt s t n j) ω])
      have hΔ2b : Δ j ω ^ 2 ≤ 4 * K ^ 2 := by
        linarith [sq_le_sq.mpr (hΔb.trans (le_abs_self _))]
      have hηb : |η j ω| ≤ 2 * (t : ℝ) := (abs_sub _ _).trans
        (by linarith [hTK_le (huj_le_t (j + 1) hj') ω, hTK_le (huj_le_t j (Nat.le_of_lt hj')) ω])
      have hstep : ‖Complex.I * θ * (Δ j ω : ℂ) -
            (1 / 2 : ℂ) * θ ^ 2 * ((Δ j ω ^ 2 - η j ω : ℝ) : ℂ)‖ ≤
          |θ| * (2 * K) + (1 / 2 : ℝ) * θ ^ 2 * (4 * K ^ 2 + 2 * (t : ℝ)) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hΔb (abs_nonneg θ)
        · simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_ofNat, sq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hZb (huj_le_t j (Nat.le_of_lt hj')) ω) hstep (norm_nonneg _) hCpos.le)
    have hR_int : ∀ j ∈ Finset.range (n + 1), Integrable (Rterm j) P := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      exact ((hZ_int (j + 1) hj').sub (hZ_int j (Nat.le_of_lt hj'))).sub (hM_int j hj)
    have htelZ : ∀ ω, Z t ω - Z s ω =
        ∑ j ∈ Finset.range (n + 1), (Mterm j ω + Rterm j ω) := fun ω ↦ by
      have hMR : ∀ j, Mterm j ω + Rterm j ω =
          Z (gridPt s t n (j + 1)) ω - Z (gridPt s t n j) ω := fun _ ↦ by
        dsimp only [Rterm]; ring
      simp_rw [hMR, Finset.sum_range_sub (fun j ↦ Z (gridPt s t n j) ω)]
      rw [gridPt_top hst.le n, gridPt_zero s t n]
    have hint_Rsum : ∫ ω in A, (Z t ω - Z s ω) ∂P =
        ∫ ω in A, (∑ j ∈ Finset.range (n + 1), Rterm j ω) ∂P := by
      simp_rw [htelZ]
      have hMR_int : ∀ j ∈ Finset.range (n + 1),
          Integrable (fun ω ↦ Mterm j ω + Rterm j ω) (P.restrict A) :=
        fun j hj ↦ ((hM_int j hj).add (hR_int j hj)).integrableOn
      rw [integral_finsetSum (Finset.range (n + 1)) hMR_int,
        integral_finsetSum (Finset.range (n + 1)) fun j hj ↦ (hR_int j hj).integrableOn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_add (hM_int j hj).integrableOn (hR_int j hj).integrableOn,
        hM_int_zero j hj, zero_add]
    have hR_bnd : ∀ j ∈ Finset.range (n + 1), ∀ ω,
        ‖Rterm j ω‖ ≤ c₁ * (gridOsc X s t n ω * Δ j ω ^ 2) + c₂ / ((n + 1 : ℕ) : ℝ) ^ 2 +
          (C ^ 2 * |θ| ^ 3 * E / 2) * (gridOsc X s t n ω * η j ω) := by
      intro j hj ω
      have hj' := Finset.mem_range.mp hj
      have hR_eq : Rterm j ω = Z (gridPt s t n j) ω *
          (Complex.exp (Complex.I * θ * Δ j ω + (1 / 2 : ℂ) * θ ^ 2 * η j ω) - 1 -
            (Complex.I * θ * Δ j ω - (1 / 2 : ℂ) * θ ^ 2 * (Δ j ω ^ 2 - η j ω))) := by
        have hZstep : Z (gridPt s t n (j + 1)) ω = Z (gridPt s t n j) ω *
            Complex.exp (Complex.I * θ * Δ j ω + (1 / 2 : ℂ) * θ ^ 2 * η j ω) := by
          simp only [Z, Δ, η, ← Complex.exp_add]; congr 1; push_cast; ring
        dsimp only [Rterm, Mterm]; rw [hZstep]; push_cast; ring
      have hη_bnds := sub_min_untopA_bounds (gridPt_mono s t n (Nat.le_succ j)) (τ ω)
      have hη_mesh : η j ω ≤ ((t : ℝ) - s) / ((n + 1 : ℕ) : ℝ) :=
        hη_bnds.2.trans_eq (by dsimp only [gridPt]; push_cast [NNReal.coe_sub hst.le]; ring)
      have hyB : (1 / 2 : ℝ) * θ ^ 2 * η j ω ≤ B₀ := by
        have hηt : η j ω ≤ (t : ℝ) :=
          hη_mesh.trans ((div_le_self (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))
            (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))).trans
            (sub_le_self (t : ℝ) s.coe_nonneg))
        dsimp only [B₀]; nlinarith [sq_nonneg θ]
      have hΔ2K : |Δ j ω| ≤ 2 * K :=
        (abs_sub _ _).trans (by linarith [hXb (gridPt s t n (j + 1)) ω, hXb (gridPt s t n j) ω])
      have hΔ_osc : |Δ j ω| ≤ gridOsc X s t n ω := Finset.le_sup' (fun k ↦ |Δ k ω|) hj
      rw [hR_eq]
      have hη0 : 0 ≤ η j ω := hη_bnds.1
      refine (norm_stopped_exp_remainder_le (K := K) (osc := gridOsc X s t n ω)
        (mesh := ((t : ℝ) - s) / ((n + 1 : ℕ) : ℝ))
        (hZb (huj_le_t j (Nat.le_of_lt hj')) ω) hΔ2K hΔ_osc hη0 hη_mesh hyB).trans_eq ?_
      dsimp only [c₁, c₂, C, E]; ring
    have hsum_R_le : ∀ ω, ‖∑ j ∈ Finset.range (n + 1), Rterm j ω‖ ≤
        c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) + c₂ / ((n + 1 : ℕ) : ℝ) +
          c₃ * gridOsc X s t n ω := fun ω ↦ by
      have hosc0 : 0 ≤ gridOsc X s t n ω :=
        (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |Δ k ω|)
          (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
      have hη_sum : ∑ j ∈ Finset.range (n + 1), η j ω ≤ (t : ℝ) - s := by
        dsimp only [η]
        rw [Finset.sum_range_sub (fun j ↦ TK (gridPt s t n j) ω),
          gridPt_top hst.le n, gridPt_zero s t n]
        exact (sub_min_untopA_bounds hst.le (τ ω)).2
      calc ‖∑ j ∈ Finset.range (n + 1), Rterm j ω‖
          ≤ ∑ j ∈ Finset.range (n + 1), ‖Rterm j ω‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (n + 1), (c₁ * (gridOsc X s t n ω * Δ j ω ^ 2) +
              c₂ / ((n + 1 : ℕ) : ℝ) ^ 2 +
              (C ^ 2 * |θ| ^ 3 * E / 2) * (gridOsc X s t n ω * η j ω)) :=
            Finset.sum_le_sum fun j hj ↦ hR_bnd j hj ω
        _ = c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) +
              ((n + 1 : ℕ) : ℝ) * (c₂ / ((n + 1 : ℕ) : ℝ) ^ 2) +
              (C ^ 2 * |θ| ^ 3 * E / 2) * gridOsc X s t n ω *
                (∑ j ∈ Finset.range (n + 1), η j ω) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum, gridSumSq, Δ]
            ring
        _ ≤ c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) + c₂ / ((n + 1 : ℕ) : ℝ) +
              c₃ * gridOsc X s t n ω := by
            have hmid : ((n + 1 : ℕ) : ℝ) * (c₂ / ((n + 1 : ℕ) : ℝ) ^ 2) =
                c₂ / ((n + 1 : ℕ) : ℝ) := by
              have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
              field_simp
            have hlast : (C ^ 2 * |θ| ^ 3 * E / 2) * gridOsc X s t n ω *
                (∑ j ∈ Finset.range (n + 1), η j ω) ≤ c₃ * gridOsc X s t n ω := by
              have h1 := mul_le_mul_of_nonneg_left hη_sum
                (mul_nonneg (by positivity : 0 ≤ C ^ 2 * |θ| ^ 3 * E / 2) hosc0)
              dsimp only [c₃]; linarith
            linarith
    have hint_part1 : Integrable (fun ω ↦ c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) +
        c₂ / ((n + 1 : ℕ) : ℝ)) P :=
      ((hint_prod n).const_mul c₁).add (integrable_const _)
    have hint_part2 : Integrable (fun ω ↦ c₃ * gridOsc X s t n ω) P := (hint_osc n).const_mul c₃
    rw [hint_Rsum]
    calc ‖∫ ω in A, (∑ j ∈ Finset.range (n + 1), Rterm j ω) ∂P‖
        ≤ ∫ ω in A, ‖∑ j ∈ Finset.range (n + 1), Rterm j ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖∑ j ∈ Finset.range (n + 1), Rterm j ω‖ ∂P :=
          setIntegral_le_integral ((integrable_finsetSum _ fun j hj ↦ hR_int j hj).norm)
            (.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ∫ ω, (c₁ * (gridOsc X s t n ω * gridSumSq X s t n ω) + c₂ / ((n + 1 : ℕ) : ℝ) +
            c₃ * gridOsc X s t n ω) ∂P :=
          integral_mono ((integrable_finsetSum _ fun j hj ↦ hR_int j hj).norm)
            (hint_part1.add hint_part2) hsum_R_le
      _ = c₁ * (∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P) + c₂ / ((n + 1 : ℕ) : ℝ) +
            c₃ * (∫ ω, gridOsc X s t n ω ∂P) := by
          rw [integral_add hint_part1 hint_part2,
            integral_add ((hint_prod n).const_mul c₁) (integrable_const _),
            integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hrhs_tendsto : Tendsto
      (fun n : ℕ ↦ c₁ * (∫ ω, gridOsc X s t n ω * gridSumSq X s t n ω ∂P) +
        c₂ / ((n + 1 : ℕ) : ℝ) + c₃ * (∫ ω, gridOsc X s t n ω ∂P)) atTop (𝓝 0) := by
    have hmid : Tendsto (fun n : ℕ ↦ c₂ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ((hprod_osc_tendsto.const_mul c₁).add hmid).add (hosc_int_tendsto.const_mul c₃)
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tendsto hmain_le)

private lemma martingale_levyComplexExp_of_everywhere
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hadp : Adapted ℱ W) (hc : ∀ ω, Continuous (fun r ↦ W r ω)) (h0 : ∀ ω, W 0 ω = 0)
    (hM : Martingale W ℱ P)
    (hMsq : Martingale (fun r ω ↦ W r ω ^ 2 - (r : ℝ)) ℱ P) (θ : ℝ) :
    Martingale (levyComplexExp θ W) ℱ P := by
  refine ⟨hadp.stronglyAdapted_levyComplexExp θ, fun {s t} hst ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · exact condExp_of_stronglyMeasurable (ℱ.le s)
      (hadp.stronglyAdapted_levyComplexExp θ s) (hadp.integrable_levyComplexExp θ s) |>.eventuallyEq
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (hadp.integrable_levyComplexExp θ t)
    (fun A _ _ ↦ (hadp.integrable_levyComplexExp θ s).integrableOn) (fun A hA _ ↦ ?_)
    (hadp.stronglyAdapted_levyComplexExp θ s).aestronglyMeasurable).symm
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun k ω ↦
    Function.hittingAfter (fun r ↦ |W r ω|) (Set.Ici ((k + 1 : ℕ) : ℝ)) 0
  let Z : ℕ → ℝ≥0 → Ω → ℂ := fun k r ω ↦
    Complex.exp (Complex.I * θ * stoppedProcess W (τ k) r ω +
      (1 / 2 : ℂ) * θ ^ 2 * stoppedProcess (fun (u : ℝ≥0) (_ : Ω) ↦ (u : ℝ)) (τ k) r ω)
  have hZ_meas : ∀ (k : ℕ) {r : ℝ≥0}, StronglyMeasurable (Z k r) := fun k {r} ↦ by
    have hτk : IsStoppingTime ℱ (τ k) :=
      Adapted.isStoppingTime_hittingAfter_of_isClosed
        (fun u ↦ continuous_abs.measurable.comp (hadp u)) (fun ω ↦ (hc ω).abs) isClosed_Ici 0
    have hXm := (((hM.stronglyAdapted.isStronglyPredictable_of_continuous hc).isStronglyProgressive
      ).stoppedProcess hτk).stronglyAdapted r
    have hTm := (((StronglyAdapted.isStronglyPredictable_of_continuous
      (u := fun (u : ℝ≥0) (_ : Ω) ↦ (u : ℝ)) (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ NNReal.continuous_coe)).isStronglyProgressive).stoppedProcess hτk).stronglyAdapted r
    exact (Continuous.comp_stronglyMeasurable (g := fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * θ * p.1 + (1 / 2 : ℂ) * θ ^ 2 * p.2)) (by fun_prop)
      (hXm.prodMk hTm)).mono (ℱ.le r)
  have hZ_bnd : ∀ (k : ℕ) {r : ℝ≥0}, r ≤ t → ∀ ω,
      ‖Z k r ω‖ ≤ Real.exp (θ ^ 2 * (t : ℝ) / 2) := fun k {r} hrt ω ↦
    norm_exp_I_add_half_sq_le θ (stoppedProcess W (τ k) r ω) hrt (τ k ω)
  have hZ_tendsto : ∀ (r : ℝ≥0) (ω : Ω),
      Tendsto (fun k ↦ Z k r ω) atTop (𝓝 (levyComplexExp θ W r ω)) := fun r ω ↦ by
    obtain ⟨M, hM_ub⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).bddAbove_image (hc ω).abs.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hnot_le : ¬ (τ k ω ≤ (r : WithTop ℝ≥0)) := by
      rw [isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (X := fun r ω ↦ |W r ω|)
        (hc ω).abs.isRightContinuous]
      rintro ⟨u, huIcc, huK⟩
      exact not_lt_of_ge huK
        ((hM_ub ⟨u, huIcc, rfl⟩).trans_lt (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)))
    have hmin : min (r : WithTop ℝ≥0) (τ k ω) = (r : WithTop ℝ≥0) :=
      min_eq_left (not_le.mp hnot_le).le
    simp only [Z, levyComplexExp_apply, stoppedProcess_eq_stoppedValue_apply, stoppedValue, hmin]
    rfl
  have hlim_sub : Tendsto (fun k ↦ ∫ ω in A, (Z k t ω - Z k s ω) ∂P) atTop
      (𝓝 (∫ ω in A, (levyComplexExp θ W t ω - levyComplexExp θ W s ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Real.exp (θ ^ 2 * (t : ℝ) / 2))
      (fun k ↦ ((hZ_meas k).sub (hZ_meas k)).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ .of_forall fun ω ↦
        (norm_sub_le _ _).trans (by linarith [hZ_bnd k le_rfl ω, hZ_bnd k hst_lt.le ω]))
      (.of_forall fun ω ↦ (hZ_tendsto t ω).sub (hZ_tendsto s ω))
  have hzero_seq : ∀ k, ∫ ω in A, (Z k t ω - Z k s ω) ∂P = 0 := fun k ↦
    setIntegral_stopped_levyComplexExp_sub_eq_zero hadp hc h0 hM hMsq θ
      (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hst_lt hA
  have hint_sub_zero : ∫ ω in A, (levyComplexExp θ W t ω - levyComplexExp θ W s ω) ∂P = 0 :=
    tendsto_nhds_unique hlim_sub (by simpa only [hzero_seq] using tendsto_const_nhds)
  rw [integral_sub (hadp.integrable_levyComplexExp θ t).integrableOn
    (hadp.integrable_levyComplexExp θ s).integrableOn] at hint_sub_zero
  exact (sub_eq_zero.mp hint_sub_zero).symm

private lemma martingale_levyComplexExp_of_martingale_and_sq_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hadp : Adapted ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (h0 : W 0 =ᵐ[P] 0)
    (hM : Martingale W ℱ P)
    (hMsq : Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P) (θ : ℝ) :
    Martingale (levyComplexExp θ W) ℱ P := by
  rw [← (hadp.stronglyAdapted_levyComplexExp θ).martingale_nullAugment_iff (P := P)]
  let Ω' := NullMeasurableSpace Ω P
  let 𝒢 := ℱ.nullAugment P
  have hP' : @IsProbabilityMeasure Ω' (eventuallyMeasurableSpace mΩ (ae P)) P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  let W₀ : ℝ≥0 → Ω' → ℝ := fun t ω ↦ W t ω
  let G : Set Ω := {ω | Continuous (fun t ↦ W t ω) ∧ W 0 ω = 0}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by filter_upwards [hc, h0] with ω h1 h2; exact ⟨h1, h2⟩
  let G' : Set Ω' := {ω : Ω' | Continuous (fun t ↦ W₀ t ω) ∧ W₀ 0 ω = 0}
  have hG'_meas : ∀ t : ℝ≥0, MeasurableSet[𝒢 t] G' := fun t ↦ by
    change MeasurableSet[𝒢 t] G
    rw [← compl_compl G]
    exact (ℱ.measurableSet_nullAugment_of_null P t (ae_iff.mp hG_ae)).compl
  let W' : ℝ≥0 → Ω' → ℝ := fun t ω ↦ G'.indicator (W₀ t) ω
  have hadp' : Adapted 𝒢 W' := fun t ↦
    ((hadp t).mono (ℱ.le_nullAugment P t) le_rfl).indicator (hG'_meas t)
  have hc' : ∀ ω : Ω', Continuous (fun t ↦ W' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ G'
    · rw [show (fun t ↦ W' t ω) = fun t ↦ W₀ t ω from
        funext fun t ↦ Set.indicator_of_mem hω (W₀ t)]
      exact hω.1
    · rw [show (fun t ↦ W' t ω) = fun _ ↦ (0 : ℝ) from
        funext fun t ↦ Set.indicator_of_notMem hω (W₀ t)]
      exact continuous_const
  have h0' : ∀ ω : Ω', W' 0 ω = 0 := fun ω ↦ by
    by_cases hω : ω ∈ G'
    · change G'.indicator (W₀ 0) ω = 0; rw [Set.indicator_of_mem hω, hω.2]
    · exact Set.indicator_of_notMem hω (W₀ 0)
  have hG'_ae : ∀ᵐ ω : Ω' ∂P.completion, ω ∈ G' := by
    change ∀ᵐ ω : Ω' ∂P.completion, ω ∈ G; rwa [Measure.ae_completion]
  have hW'_ae : ∀ t : ℝ≥0, W' t =ᵐ[P.completion] W₀ t := fun t ↦ by
    filter_upwards [hG'_ae] with ω hω; exact Set.indicator_of_mem hω (W₀ t)
  have hM' : Martingale W' 𝒢 P.completion :=
    hM.nullAugment.congr hadp'.stronglyAdapted fun t ↦ (hW'_ae t).symm
  have hMsq' : Martingale (fun t (ω : Ω') ↦ W' t ω ^ 2 - (t : ℝ)) 𝒢 P.completion :=
    hMsq.nullAugment.congr
      (fun t ↦ ((hadp' t).pow_const 2 |>.sub measurable_const).stronglyMeasurable)
      (fun t ↦ by
        filter_upwards [hW'_ae t] with ω hω
        change W₀ t ω ^ 2 - t = W' t ω ^ 2 - t; rw [hω])
  have hlevy' := @martingale_levyComplexExp_of_everywhere Ω'
    (eventuallyMeasurableSpace mΩ (ae P)) P.completion hP' 𝒢 W' hadp' hc' h0' hM' hMsq' θ
  refine hlevy'.congr
    (fun t ↦ (hadp.stronglyAdapted_levyComplexExp θ t).mono (ℱ.le_nullAugment P t)) fun t ↦ ?_
  filter_upwards [hW'_ae t] with ω hω
  change levyComplexExp θ W' t ω = levyComplexExp θ W₀ t ω
  rw [levyComplexExp_apply, levyComplexExp_apply, hω]

end PrivateHelpers

/-! ### Paul Lévy's martingale characterization of Brownian motion -/

namespace ProbabilityTheory

section LevyCharacterization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- **Lévy's Martingale Characterization of Brownian Motion (`List.TFAE`)**:
for an `ℱ`-adapted real process `W` on a probability space `(Ω, mΩ, P)` with `P`-almost surely
continuous sample paths and `W 0 =ᵐ[P] 0`, the following three conditions are equivalent on any
raw filtration `ℱ` (without right-continuity or null-completion hypotheses):
1. `IsFilteredPreBrownianReal ℱ W P`;
2. `∀ θ : ℝ, Martingale (levyComplexExp θ W) ℱ P`;
3. `Martingale W ℱ P ∧ (∀ t : ℝ≥0, MemLp (W t) 2 P) ∧ Martingale (fun t ω ↦ W t ω ^ 2 - t) ℱ P`. -/
theorem levy_characterization_tfae (hadp : Adapted ℱ W)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (h0 : W 0 =ᵐ[P] 0) :
    List.TFAE [
      IsFilteredPreBrownianReal ℱ W P,
      ∀ θ : ℝ, Martingale (levyComplexExp θ W) ℱ P,
      Martingale W ℱ P ∧ (∀ t : ℝ≥0, MemLp (W t) 2 P) ∧
        Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P ] := by
  tfae_have 1 → 3 := fun hW ↦
    ⟨hW.martingale, fun t ↦ hW.memLp_eval t (by simp), hW.martingale_sq_sub⟩
  tfae_have 3 → 2 := fun ⟨hM, _, hMsq⟩ θ ↦
    martingale_levyComplexExp_of_martingale_and_sq_sub hadp hc h0 hM hMsq θ
  tfae_have 2 → 1 := (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hadp h0).mpr
  tfae_finish

/-- **Lévy's Martingale Characterization of Filtered Brownian Motion**:
an `ℱ`-adapted real process `W` on a probability space `(Ω, mΩ, P)` with `P`-almost surely
continuous sample paths and `W 0 =ᵐ[P] 0` is a filtered pre-Brownian motion relative to `ℱ` if and
only if `W` is a square-integrable `ℱ`-martingale whose compensated square `W_t² - t` is an
`ℱ`-martingale. -/
theorem isFilteredPreBrownianReal_iff_martingale_and_sq_sub
    (hadp : Adapted ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (h0 : W 0 =ᵐ[P] 0) :
    IsFilteredPreBrownianReal ℱ W P ↔
      Martingale W ℱ P ∧ (∀ t : ℝ≥0, MemLp (W t) 2 P) ∧
        Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P :=
  (levy_characterization_tfae hadp hc h0).out 1 3

/-- For an `ℱ`-adapted real process `W` on a probability space `(Ω, mΩ, P)` with `P`-almost surely
continuous sample paths and `W 0 =ᵐ[P] 0`, every complex Lévy exponential `levyComplexExp θ W` is
an `ℱ`-martingale if and only if `W` is a square-integrable `ℱ`-martingale whose compensated square
`W_t² - t` is an `ℱ`-martingale. -/
theorem forall_martingale_levyComplexExp_iff_martingale_and_sq_sub
    (hadp : Adapted ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (h0 : W 0 =ᵐ[P] 0) :
    (∀ θ : ℝ, Martingale (levyComplexExp θ W) ℱ P) ↔
      Martingale W ℱ P ∧ (∀ t : ℝ≥0, MemLp (W t) 2 P) ∧
        Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P :=
  (levy_characterization_tfae hadp hc h0).out 2 3

/-- **Lévy's Criterion for `IsBrownianReal`**:
any square-integrable `ℱ`-martingale `W` on a probability space `(Ω, mΩ, P)` with `P`-almost surely
continuous paths, `W 0 =ᵐ[P] 0`, and `fun t ω ↦ W t ω ^ 2 - t` an `ℱ`-martingale is a real Brownian
motion (`IsBrownianReal W P`). -/
theorem isBrownianReal_of_martingale_and_sq_sub
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (h0 : W 0 =ᵐ[P] 0)
    (hM : Martingale W ℱ P) (hL2 : ∀ t : ℝ≥0, MemLp (W t) 2 P)
    (hMsq : Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P) :
    IsBrownianReal W P :=
  ⟨((isFilteredPreBrownianReal_iff_martingale_and_sq_sub
    (fun t ↦ (hM.stronglyAdapted t).measurable) hc h0).mpr
    ⟨hM, hL2, hMsq⟩).toIsPreBrownianReal, hc⟩

end LevyCharacterization

/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses on Wiener space -/

section Witnesses

/-- **Positive witness**: on the nontrivial countable-product Wiener probability space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` equipped with the natural filtration of
`gluedWienerProcess`, all three conditions of Lévy's martingale characterization and
`IsBrownianReal` hold simultaneously. -/
theorem exists_nontrivial_levy_characterization :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ Adapted ℱ W ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧ W 0 = 0 ∧
      IsFilteredPreBrownianReal ℱ W P ∧ IsBrownianReal W P ∧
      (∀ θ : ℝ, Martingale (levyComplexExp θ W) ℱ P) ∧
      Martingale W ℱ P ∧ (∀ t : ℝ≥0, MemLp (W t) 2 P) ∧
      Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hnt, hW.adapted, continuous_gluedWienerProcess,
    funext gluedWienerProcess_zero, hW, isBrownianReal_gluedWienerProcess,
    hW.martingale_levyComplexExp, hW.martingale, fun t ↦ hW.memLp_eval t (by simp),
    hW.martingale_sq_sub⟩

/-- **Negative witness**: on the same nontrivial Wiener probability space, the zero process `X = 0`
is an everywhere-continuous `ℱ`-adapted square-integrable martingale with `X 0 = 0`, yet its
compensated square `X_t² - t = -t` fails the martingale condition, `levyComplexExp θ 0` is not a
martingale for every `θ : ℝ`, and `¬ IsFilteredPreBrownianReal ℱ 0 P`. -/
theorem exists_nontrivial_martingale_not_isFilteredPreBrownianReal :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ Adapted ℱ X ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧ X 0 = 0 ∧
      Martingale X ℱ P ∧ (∀ t : ℝ≥0, MemLp (X t) 2 P) ∧
      ¬ Martingale (fun t ω ↦ X t ω ^ 2 - (t : ℝ)) ℱ P ∧
      ¬ (∀ θ : ℝ, Martingale (levyComplexExp θ X) ℱ P) ∧
      ¬ IsFilteredPreBrownianReal ℱ X P := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩
  let X : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := 0
  have hadpX : Adapted ℱ X := fun _ ↦ measurable_const
  have hcX : ∀ ω, Continuous (fun t ↦ X t ω) := fun _ ↦ continuous_const
  have hMX : Martingale X ℱ stdWienerInfinitePi :=
    ⟨fun _ ↦ stronglyMeasurable_const, fun {_ _} _ ↦ condExp_zero.eventuallyEq⟩
  have hnot_sq : ¬ Martingale (fun t ω ↦ X t ω ^ 2 - (t : ℝ)) ℱ stdWienerInfinitePi := by
    intro hsq
    have heq := hsq.setIntegral_eq (zero_le_one : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
    simp only [X, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      NNReal.coe_one, NNReal.coe_zero, neg_zero, setIntegral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul] at heq
    norm_num at heq
  have hnot_exp : ¬ (∀ θ : ℝ, Martingale (levyComplexExp θ X) ℱ stdWienerInfinitePi) := fun hexp ↦
    hnot_sq (((forall_martingale_levyComplexExp_iff_martingale_and_sq_sub hadpX (.of_forall hcX)
      Filter.EventuallyEq.rfl).mp hexp).2.2)
  have hnot_bm : ¬ IsFilteredPreBrownianReal ℱ X stdWienerInfinitePi := fun hbm ↦
    hnot_sq hbm.martingale_sq_sub
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, X, hnt, hadpX, hcX, rfl, hMX, fun _ ↦ memLp_const 0, hnot_sq, hnot_exp, hnot_bm⟩

end Witnesses

end ProbabilityTheory

end
end
