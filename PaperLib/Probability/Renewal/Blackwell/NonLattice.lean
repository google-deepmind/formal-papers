module

public import TauCeti.Probability.Renewal.Lattice.Basic
public import TauCeti.Probability.Renewal.Measure

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.Probability.Renewal.Compactness
import TauCeti.Probability.Renewal.HarmonicMeasure
import TauCeti.Probability.Renewal.LimitCoefficient
import TauCeti.Probability.Renewal.LocalBound
import TauCeti.Probability.Renewal.Translate.Limit
import TauCeti.Probability.Renewal.VagueLimit

/-!
# General Non-Lattice Blackwell Renewal Theorem and Discrete Renewal Laws

This module establishes the general non-lattice Blackwell renewal theorem on $[0, \infty)$ together
with the API for finitely supported discrete renewal laws, periodic renewal limits, and reusable
exponential-decay, lattice-measure integration, and Cesàro averaging lemmas:

1. **General non-lattice Blackwell renewal theorem**: for any non-lattice probability measure $F$
   on $\mathbb{R}_{\ge 0}$ and any $d \ge 0$, the renewal mass $U((t, t + d])$ converges as
   $t \to \infty$ to $(\int u\,dF(u))^{-1} d$ (with $\infty^{-1} = 0$).
2. **Finitely supported renewal laws and periodic limits**: `ProbabilityTheory.discreteRenewalLaw`
   defines $\vartheta = \sum_i p_i\,\delta_{\alpha_i}$ on $\mathbb{R}_{\ge 0}$ with evaluation,
   Lebesgue/Bochner integration, lattice-span characterizations, and convolution-power support
   bounds, alongside the periodic renewal limit `ProbabilityTheory.periodicRenewalLimit`.
3. **Exponential-decay, lattice-renewal, and Cesàro helpers**: integrability, summability,
   uniform continuity, piecewise decay bounds, lattice-span renewal integration, and Cesàro limits
   for functions with limits at $+\infty$ or continuous periodic functions.

## Main declarations

- `MeasureTheory.Measure.tendsto_renewalMeasure_Ioc_of_not_isLattice`,
  `MeasureTheory.Measure.integral_isLatticeSpan_renewalMeasure`
- `ProbabilityTheory.discreteRenewalLaw`, `ProbabilityTheory.discreteRenewalLaw_def`,
  `ProbabilityTheory.discreteRenewalLaw_apply`,
  `ProbabilityTheory.isProbabilityMeasure_discreteRenewalLaw`,
  `ProbabilityTheory.discreteRenewalLaw_singleton_zero_eq_zero`,
  `ProbabilityTheory.discreteRenewalLaw_singleton_pos`,
  `ProbabilityTheory.lintegral_discreteRenewalLaw`,
  `ProbabilityTheory.lintegral_coe_discreteRenewalLaw`,
  `ProbabilityTheory.integral_discreteRenewalLaw`,
  `ProbabilityTheory.integral_discreteRenewalLaw_of_nonneg`,
  `ProbabilityTheory.isLatticeSpan_discreteRenewalLaw_iff`,
  `ProbabilityTheory.ae_ge_nsmul_convolutionPower_discreteRenewalLaw`
- `ProbabilityTheory.periodicRenewalLimit`, `ProbabilityTheory.periodicRenewalLimit_def`,
  `ProbabilityTheory.periodicRenewalLimit_periodic`
- `ProbabilityTheory.integrable_of_exp_decay_abs`, `ProbabilityTheory.summable_exp_neg_int_abs`,
  `ProbabilityTheory.abs_z_add_int_mul_le`, `ProbabilityTheory.uniformContinuous_of_exp_decay_abs`,
  `ProbabilityTheory.abs_le_exp_decay_of_piecewise`,
  `ProbabilityTheory.tendsto_const_mul_exp_neg_atTop`, `ProbabilityTheory.exists_exp_tail_lt`,
  `ProbabilityTheory.periodic_abs_bound`, `ProbabilityTheory.setIntegral_Ioc_periodicRenewalLimit`,
  `ProbabilityTheory.tendsto_cesaro_of_tendsto`, `ProbabilityTheory.tendsto_cesaro_of_periodic`

## References

* Rohit Pandey, *A simple proof of Blackwell's renewal theorem by mapping to integers*,
  arXiv:2108.00535 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal CompactlySupported

namespace MeasureTheory.Measure

/-! ### 1. General Non-Lattice Blackwell Renewal Theorem -/

/-- **General Non-Lattice Blackwell Renewal Theorem**: for any probability measure `F` on `ℝ≥0`
that is not concentrated on any lattice `a ℕ` (`¬ F.IsLattice`) and any `d : ℝ≥0`, the real
renewal mass `F.renewalMeasure.real (Set.Ioc t (t + d))` converges as `t → ∞` to
`((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * d` (`0` when the mean is infinite). -/
theorem tendsto_renewalMeasure_Ioc_of_not_isLattice (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ¬ F.IsLattice) (d : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ F.renewalMeasure.real (Set.Ioc t (t + d))) atTop
      (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * d)) := by
  have hF0 : F {0} < 1 := measure_singleton_zero_lt_one_of_not_isLattice hF
  set L : ℝ := ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal * d
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose t ht_ge ht_dist using hfreq
  let s : ℕ → ℝ≥0 := fun n ↦ t n + d
  have hs_top : Tendsto s atTop atTop := tendsto_atTop.2 fun b ↦
    eventually_atTop.2 ⟨⌈(b : ℝ)⌉₊, fun n hn ↦ by
      have hb : b ≤ (n : ℝ≥0) := NNReal.coe_le_coe.1 <|
        (Nat.le_ceil (b : ℝ)).trans (by exact_mod_cast hn)
      exact (hb.trans (ht_ge n)).trans le_self_add⟩
  obtain ⟨η, φ, _, hφ_mono, hη_bound, hη_lim⟩ :=
    F.exists_subseq_tendsto_integral_translatedRenewalMeasure hF0 (fun n ↦ (s n : ℝ))
  have hsφ_top : Tendsto (fun k ↦ s (φ k)) atTop atTop := hs_top.comp hφ_mono.tendsto_atTop
  have hconv : F.map ((↑) : ℝ≥0 → ℝ) ∗ η = η :=
    F.map_coe_conv_eq_self_of_tendsto_integral hF0 (NNReal.tendsto_coe_atTop.2 hsφ_top) η hη_lim
  have hC_fin : F.renewalMeasure (Iic 3) ≠ ∞ := (F.renewalMeasure_Iic_lt_top hF0 3).ne
  have hη_smul : η = η (Ioc 0 1) • volume := eq_smul_volume_of_map_coe_conv_eq_self hF
    (fun a ↦ (hη_bound a).trans_eq (ENNReal.coe_toNNReal hC_fin).symm) hconv
  have hη_Ioc_fin : η (Ioc 0 1) ≠ ∞ := ne_top_of_le_ne_top hC_fin
    ((measure_mono Ioc_subset_Icc_self).trans (by simpa only [zero_add] using hη_bound 0))
  set c : ℝ≥0 := (η (Ioc 0 1)).toNNReal
  have hη_eq : η = c • (volume : Measure ℝ) := by
    rw [hη_smul, ← ENNReal.coe_toNNReal hη_Ioc_fin]; rfl
  have hmap_eq (u : ℝ) : F.translatedRenewalMeasure u =
      F.renewalMeasure.map (fun r : ℝ≥0 ↦ (r : ℝ) - u) := by
    ext A hA; rw [F.translatedRenewalMeasure_apply u hA, Measure.map_apply (by fun_prop) hA]
  have hIoc_lim : ∀ u : ℝ≥0, Tendsto (fun k ↦ F.renewalMeasure (Ioc (s (φ k) - u) (s (φ k))))
      atTop (𝓝 ((c : ℝ≥0∞) * u)) :=
    F.tendsto_renewalMeasure_Ioc_of_tendsto_integral_compactlySupported hF0 hsφ_top c
      fun f ↦ by simpa only [← hmap_eq, ← hη_eq] using hη_lim f
  have hc_inv : (c : ℝ≥0∞) = (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ :=
    F.eq_inv_mean_of_tendsto_renewalMeasure_Ioc hF0 hsφ_top hIoc_lim
  have hd_lim : Tendsto (fun k ↦ F.renewalMeasure.real (Ioc (t (φ k)) (t (φ k) + d))) atTop
      (𝓝 L) := by
    have h1 := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.coe_ne_top)).comp (hIoc_lim d)
    rw [show ((c : ℝ≥0∞) * (d : ℝ≥0∞)).toReal = L by
      rw [hc_inv, ENNReal.toReal_mul, ENNReal.coe_toReal]] at h1
    exact h1.congr fun k ↦ by
      simp only [Function.comp_apply, s, add_tsub_cancel_right, measureReal_def]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hd_lim ε hε
  exact absurd (hK K le_rfl) (not_lt.2 (ht_dist (φ K)))

/-- Integration against a lattice renewal measure `F.renewalMeasure` with span `ℓ > 0` reduces
to the discrete sum `∑' k : ℕ, F.renewalMeasure.real {k * ℓ} * g (k * ℓ)`. -/
theorem integral_isLatticeSpan_renewalMeasure {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : F {0} < 1) {ℓ : ℝ≥0} (hspan : F.renewalMeasure.IsLatticeSpan ℓ)
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg : Integrable g F.renewalMeasure) :
    ∫ u : ℝ≥0, g u ∂F.renewalMeasure =
      ∑' k : ℕ, F.renewalMeasure.real {(k : ℝ≥0) * ℓ} * g ((k : ℝ≥0) * ℓ) := by
  have := F.isLocallyFiniteMeasure_renewalMeasure hF
  have hU_sum : F.renewalMeasure = Measure.sum
      (fun k : ℕ ↦ F.renewalMeasure {(k : ℝ≥0) * ℓ} • Measure.dirac ((k : ℝ≥0) * ℓ)) := by
    ext s hs; rw [Measure.sum_apply _ hs]
    let L : Set ℝ≥0 := range (fun k : ℕ ↦ (k : ℝ≥0) * ℓ)
    have hL_meas : MeasurableSet L := (Set.countable_range _).measurableSet
    have hdrop : F.renewalMeasure s = F.renewalMeasure (s ∩ L) := by
      rw [← measure_inter_add_sdiff s hL_meas,
        measure_mono_null (Set.sdiff_subset_compl s L) hspan.measure_compl_range, add_zero]
    have hcov : s ∩ L = ⋃ k : ℕ, s ∩ {(k : ℝ≥0) * ℓ} := by
      ext u; simp only [L, mem_inter_iff, mem_range, mem_iUnion, mem_singleton_iff]
      exact ⟨fun ⟨hu, k, hk⟩ ↦ ⟨k, hu, hk.symm⟩, fun ⟨k, hu, hk⟩ ↦ ⟨hu, k, hk.symm⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ s ∩ {(k : ℝ≥0) * ℓ}) :=
      fun _ _ hij ↦ Set.disjoint_left.2 fun _ hui huj ↦ hij <|
        Nat.cast_inj.1 (mul_right_cancel₀ hspan.pos.ne'
          ((mem_singleton_iff.1 hui.2).symm.trans (mem_singleton_iff.1 huj.2)))
    rw [hdrop, hcov, measure_iUnion hdisj fun _ ↦ hs.inter (measurableSet_singleton _)]
    refine tsum_congr fun k ↦ ?_; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hmem : (k : ℝ≥0) * ℓ ∈ s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
        Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hmem)]
    · rw [Set.indicator_of_notMem hmem, mul_zero, Set.inter_singleton_eq_empty.2 hmem,
        measure_empty]
  have hg' : Integrable g (Measure.sum
      fun k : ℕ ↦ F.renewalMeasure {(k : ℝ≥0) * ℓ} • Measure.dirac ((k : ℝ≥0) * ℓ)) :=
    hU_sum ▸ hg
  calc ∫ u : ℝ≥0, g u ∂F.renewalMeasure
      = ∫ u : ℝ≥0, g u ∂(Measure.sum fun k : ℕ ↦
          F.renewalMeasure {(k : ℝ≥0) * ℓ} • Measure.dirac ((k : ℝ≥0) * ℓ)) :=
        congrArg (fun μ ↦ ∫ u : ℝ≥0, g u ∂μ) hU_sum
    _ = ∑' k : ℕ, F.renewalMeasure.real {(k : ℝ≥0) * ℓ} * g ((k : ℝ≥0) * ℓ) := by
        rw [integral_sum_measure hg']
        exact tsum_congr fun _ ↦ by
          rw [integral_smul_measure, integral_dirac' _ _ hg_meas.stronglyMeasurable,
            smul_eq_mul, Measure.real_def]

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 2. Finitely Supported Positive Renewal Laws and Periodic Renewal Limit -/

section DiscreteLaw

/-- The finitely supported measure `∑ i, p i • δ_{α i}` on `ℝ≥0` associated with weights
`p : ι → ℝ` and step lengths `α : ι → ℝ` (clamped to `ℝ≥0` via `Real.toNNReal`). -/
def discreteRenewalLaw {ι : Type*} [Fintype ι] (p α : ι → ℝ) : Measure ℝ≥0 :=
  ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (Real.toNNReal (α i))

/-- Definitional expansion of `ProbabilityTheory.discreteRenewalLaw`. -/
theorem discreteRenewalLaw_def {ι : Type*} [Fintype ι] (p α : ι → ℝ) :
    discreteRenewalLaw p α =
      ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (Real.toNNReal (α i)) := rfl

private lemma discreteRenewalLaw_eq_sum {ι : Type*} [Fintype ι] (p α : ι → ℝ) :
    discreteRenewalLaw p α =
      Measure.sum fun i : ι ↦ ENNReal.ofReal (p i) • Measure.dirac (Real.toNNReal (α i)) := by
  rw [discreteRenewalLaw_def, Measure.sum_fintype]

@[simp, grind =]
theorem discreteRenewalLaw_apply {ι : Type*} [Fintype ι] (p α : ι → ℝ) (s : Set ℝ≥0) :
    discreteRenewalLaw p α s =
      ∑ i : ι, ENNReal.ofReal (p i) * (Measure.dirac (Real.toNNReal (α i))) s := by
  rw [discreteRenewalLaw_eq_sum, Measure.sum_apply_of_countable, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]

/-- If `∀ i, 0 ≤ p i` and `∑ i, p i = 1`, then `discreteRenewalLaw p α` is a probability
measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_discreteRenewalLaw {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (α : ι → ℝ) :
    IsProbabilityMeasure (discreteRenewalLaw p α) := ⟨by
  rw [discreteRenewalLaw_apply]
  simp only [measure_univ, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp i, hsum,
    ENNReal.ofReal_one]⟩

/-- When all `α i > 0`, `discreteRenewalLaw p α` assigns mass `0` to `{0}`. -/
theorem discreteRenewalLaw_singleton_zero_eq_zero {ι : Type*} [Fintype ι] (p : ι → ℝ)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) : discreteRenewalLaw p α {0} = 0 := by
  rw [discreteRenewalLaw_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0)),
      ne_of_gt (Real.toNNReal_pos.2 (hα i))]

/-- Every index `i` with `0 < p i` gives positive mass to `{Real.toNNReal (α i)}`. -/
theorem discreteRenewalLaw_singleton_pos {ι : Type*} [Fintype ι] {p : ι → ℝ} (α : ι → ℝ) {i : ι}
    (hpi : 0 < p i) : 0 < discreteRenewalLaw p α {Real.toNNReal (α i)} := by
  rw [discreteRenewalLaw_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  simp [ENNReal.ofReal_pos.2 hpi]

/-- Extended Lebesgue integral against `discreteRenewalLaw p α`. -/
theorem lintegral_discreteRenewalLaw {ι : Type*} [Fintype ι] (p α : ι → ℝ)
    {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂discreteRenewalLaw p α =
      ∑ i : ι, ENNReal.ofReal (p i) * g (Real.toNNReal (α i)) := by
  rw [discreteRenewalLaw_eq_sum, lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul]

/-- Extended mean of `discreteRenewalLaw p α` when weights and steps are nonnegative. -/
theorem lintegral_coe_discreteRenewalLaw {ι : Type*} [Fintype ι] {p α : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hα : ∀ i, 0 ≤ α i) :
    ∫⁻ u, (u : ℝ≥0∞) ∂discreteRenewalLaw p α =
      ENNReal.ofReal (∑ i : ι, p i * α i) := by
  rw [lintegral_discreteRenewalLaw p α measurable_coe_nnreal_ennreal,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hp i) (hα i))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ENNReal.ofReal_mul (hp i), ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (hα i)]

/-- Bochner integral against `discreteRenewalLaw p α` for measurable `g : ℝ≥0 → ℝ`. -/
theorem integral_discreteRenewalLaw {ι : Type*} [Fintype ι] (p α : ι → ℝ)
    {g : ℝ≥0 → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂discreteRenewalLaw p α =
      ∑ i : ι, (ENNReal.ofReal (p i)).toReal * g (Real.toNNReal (α i)) := by
  rw [discreteRenewalLaw_eq_sum, integral_sum_measure, tsum_fintype]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, integral_dirac' _ _ hg.stronglyMeasurable, smul_eq_mul]
  · rw [integrable_sum_measure_iff]
    exact ⟨fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
      Summable.of_finite⟩

/-- When `∀ i, 0 ≤ p i`, the Bochner integral against `discreteRenewalLaw p α` simplifies to
`∑ i, p i * g (Real.toNNReal (α i))`. -/
theorem integral_discreteRenewalLaw_of_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (α : ι → ℝ) {g : ℝ≥0 → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂discreteRenewalLaw p α = ∑ i : ι, p i * g (Real.toNNReal (α i)) := by
  rw [integral_discreteRenewalLaw p α hg]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.toReal_ofReal (hp i)]

/-- A discrete law `discreteRenewalLaw p α` with `p i > 0` and `α i ≥ 0` has lattice span `ℓ > 0`
iff every step `α i` is a natural multiple of `ℓ`. -/
theorem isLatticeSpan_discreteRenewalLaw_iff {ι : Type*} [Fintype ι] {p α : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hα : ∀ i, 0 ≤ α i) {ℓ : ℝ≥0} (hℓ : 0 < ℓ) :
    (discreteRenewalLaw p α).IsLatticeSpan ℓ ↔
      ∀ i : ι, ∃ k : ℕ, (k : ℝ) * (ℓ : ℝ) = α i := by
  constructor
  · intro hspan i
    obtain ⟨k, hk⟩ := hspan.exists_nat_mul_eq_of_measure_singleton_ne_zero
      (discreteRenewalLaw_singleton_pos α (hp i)).ne'
    exact ⟨k, by
      simpa [Real.coe_toNNReal _ (hα i)] using congrArg ((↑) : ℝ≥0 → ℝ) hk⟩
  · intro hmul; refine ⟨hℓ, ?_⟩; rw [ae_iff, discreteRenewalLaw_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := hmul i
    have hmem : Real.toNNReal (α i) ∈ range fun n : ℕ ↦ (n : ℝ≥0) * ℓ :=
      ⟨k, NNReal.coe_injective (by simpa [Real.coe_toNNReal _ (hα i)] using hk)⟩
    have hs : MeasurableSet (range fun n : ℕ ↦ (n : ℝ≥0) * ℓ)ᶜ :=
      (countable_range (fun n : ℕ ↦ (n : ℝ≥0) * ℓ)).measurableSet.compl
    change ENNReal.ofReal (p i) *
      (Measure.dirac (Real.toNNReal (α i))) (range fun n : ℕ ↦ (n : ℝ≥0) * ℓ)ᶜ = 0
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem (notMem_compl_iff.2 hmem), mul_zero]

/-- For positive step lengths `α i > 0`, the `n`-fold convolution power of
`discreteRenewalLaw p α` is almost everywhere supported on `[n * α_min, ∞)` for `α_min > 0`. -/
theorem ae_ge_nsmul_convolutionPower_discreteRenewalLaw {ι : Type*} [Fintype ι]
    [Nonempty ι] {p α : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i) :
    ∃ α_min : ℝ≥0, 0 < α_min ∧ ∀ n : ℕ,
      ∀ᵐ u ∂(discreteRenewalLaw p α).convolutionPower n, u ∈ Ici ((n : ℝ≥0) * α_min) := by
  let α_min : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Real.toNNReal (α i))
  refine ⟨α_min,
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ Real.toNNReal_pos.2 (hα i), fun n ↦ ?_⟩
  have := isProbabilityMeasure_discreteRenewalLaw hp hsum α
  induction n with
  | zero => rw [Measure.convolutionPower_zero, ae_dirac_eq]; simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ]
    have hstep : ∀ᵐ v ∂discreteRenewalLaw p α, v ∈ Ici α_min := by
      rw [ae_iff, discreteRenewalLaw_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : Real.toNNReal (α i) ∉ (Ici α_min)ᶜ :=
        notMem_compl_iff.2 (Finset.inf'_le (fun i ↦ Real.toNNReal (α i)) (Finset.mem_univ i))
      change ENNReal.ofReal (p i) * (Measure.dirac (Real.toNNReal (α i))) (Ici α_min)ᶜ = 0
      rw [Measure.dirac_apply' _ measurableSet_Ici.compl, Set.indicator_of_notMem hnot, mul_zero]
    refine Measure.ae_mem_conv_of_ae_mem
      (measurableSet_Ici (a := ((n + 1 : ℕ) : ℝ≥0) * α_min)) ?_ ih hstep
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [mem_Ici, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hx hy ⊢
    exact add_le_add hx hy

/-- The `ℓ`-periodic renewal limit `(ℓ / ∑ i, p i * α i) * ∑' k : ℤ, z (t + k * ℓ)` for a
lattice discrete renewal law with greatest span `ℓ`. -/
def periodicRenewalLimit {ι : Type*} [Fintype ι] (p α : ι → ℝ) (ℓ : ℝ≥0)
    (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((ℓ : ℝ) / ∑ i : ι, p i * α i) * ∑' k : ℤ, z (t + (k : ℝ) * (ℓ : ℝ))

/-- Definitional expansion of `ProbabilityTheory.periodicRenewalLimit`. -/
theorem periodicRenewalLimit_def {ι : Type*} [Fintype ι] (p α : ι → ℝ) (ℓ : ℝ≥0)
    (z : ℝ → ℝ) (t : ℝ) :
    periodicRenewalLimit p α ℓ z t =
      ((ℓ : ℝ) / ∑ i : ι, p i * α i) * ∑' k : ℤ, z (t + (k : ℝ) * (ℓ : ℝ)) := rfl

/-- `periodicRenewalLimit p α ℓ z` is unconditionally `(ℓ : ℝ)`-periodic. -/
theorem periodicRenewalLimit_periodic {ι : Type*} [Fintype ι] (p α : ι → ℝ) (ℓ : ℝ≥0)
    (z : ℝ → ℝ) :
    Function.Periodic (periodicRenewalLimit p α ℓ z) (ℓ : ℝ) := fun t ↦ by
  rw [periodicRenewalLimit_def, periodicRenewalLimit_def]; congr 1
  have hEq : (fun k : ℤ ↦ z (t + (ℓ : ℝ) + (k : ℝ) * (ℓ : ℝ))) =
      fun k : ℤ ↦ z (t + ((k + 1 : ℤ) : ℝ) * (ℓ : ℝ)) := by ext k; push_cast; ring_nf
  rw [hEq]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ z (t + (k : ℝ) * (ℓ : ℝ)))

end DiscreteLaw

/-! ### 3. Exponential-Decay and Cesàro Averaging Helpers -/

section Helpers

/-- Any continuous function `z : ℝ → ℝ` with two-sided exponential decay `|z t| ≤ C e^{-c|t|}`
(`c > 0`) is Lebesgue integrable on `ℝ`. -/
theorem integrable_of_exp_decay_abs {z : ℝ → ℝ} (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) :
    Integrable z volume := by
  obtain ⟨C, c, hc, hC⟩ := hz_dec
  have hpos : IntegrableOn z (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul (max C 0)).mono'
      hz_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; have h1 := hC t; rw [abs_of_pos ht] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hneg : IntegrableOn z (Set.Iic 0) volume := by
    refine ((integrableOn_exp_mul_Iic (a := c) hc 0).const_mul (max C 0)).mono'
      hz_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs]
    have h1 := hC t; rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

/-- For `a > 0`, `k ↦ exp (-a * |k|)` is summable over `ℤ`. -/
theorem summable_exp_neg_int_abs {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ ↦ Real.exp (-a * |(k : ℝ)|)) := by
  have hnat (s : ℕ → ℤ) (hs : ∀ n : ℕ, |((s n : ℤ) : ℝ)| = n) :
      Summable (fun n : ℕ ↦ Real.exp (-a * |((s n : ℤ) : ℝ)|)) := by
    rw [show (fun n : ℕ ↦ Real.exp (-a * |((s n : ℤ) : ℝ)|)) =
        fun n : ℕ ↦ (Real.exp (-a)) ^ n from by
      ext n; rw [hs n, ← Real.exp_natCast_mul]; ring_nf]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))
  exact summable_int_iff_summable_nat_and_neg.2
    ⟨hnat (fun n ↦ n) (fun n ↦ by simp), hnat (fun n ↦ -n) (fun n ↦ by simp)⟩

/-- Uniform lattice-shift decay bound for `|z (t + k * ℓ)|` when `|t| ≤ M`, `ℓ > 0`, and
`|z x| ≤ C * exp (-c * |x|)` (`c > 0`). -/
theorem abs_z_add_int_mul_le {z : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (hC : ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) {ℓ M : ℝ} (hℓ : 0 < ℓ)
    {t : ℝ} (ht : |t| ≤ M) (k : ℤ) :
    |z (t + (k : ℝ) * ℓ)| ≤
      (max C 0 * Real.exp (c * M)) * Real.exp (-(c * ℓ) * |(k : ℝ)|) := by
  have htri : |(k : ℝ)| * ℓ - M ≤ |t + (k : ℝ) * ℓ| := by
    have h1 := abs_sub_abs_le_abs_add ((k : ℝ) * ℓ) t
    rw [abs_mul, abs_of_pos hℓ, add_comm] at h1; linarith
  calc |z (t + (k : ℝ) * ℓ)|
      ≤ max C 0 * Real.exp (-c * |t + (k : ℝ) * ℓ|) :=
        (hC _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    _ ≤ max C 0 * Real.exp (-c * (|(k : ℝ)| * ℓ - M)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (le_max_right _ _)
    _ = (max C 0 * Real.exp (c * M)) * Real.exp (-(c * ℓ) * |(k : ℝ)|) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Any continuous function `z : ℝ → ℝ` with two-sided exponential decay is uniformly continuous
on `ℝ`. -/
theorem uniformContinuous_of_exp_decay_abs {z : ℝ → ℝ} (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) :
    UniformContinuous z := by
  obtain ⟨C, c, hc, hC⟩ := hz_dec
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1
    (by simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hc))).const_mul (max C 0)) (ε / 2) (half_pos hε)
  set R : ℝ := max R₀ 1
  have hR_tail (x : ℝ) (hx : R ≤ |x|) : |z x| < ε / 2 := by
    have h1 := hR₀ R (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (le_max_right C 0) (Real.exp_pos _).le)]
      at h1
    exact ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)).trans_lt
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith))
        (le_max_right C 0)).trans_lt h1)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).uniformContinuousOn_of_continuous
      hz_cont.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun {x y} hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  by_cases hx : |x| ≤ R + 1
  · by_cases hy : |y| ≤ R + 1
    · exact hδ₀ x (abs_le.1 hx) y (abs_le.1 hy) (hxy.trans_le (min_le_left _ _))
    · push Not at hy
      have htri : |y| ≤ |x - y| + |x| := by
        simpa [sub_add_cancel, abs_sub_comm] using abs_add_le (y - x) x
      have hxR : R ≤ |x| := by linarith [hxy.trans_le (min_le_right δ₀ 1)]
      exact (abs_sub _ _).trans_lt
        ((add_lt_add (hR_tail x hxR) (hR_tail y (by linarith))).trans_eq (add_halves ε))
  · push Not at hx
    have := abs_add_le (x - y) y; rw [sub_add_cancel] at this
    have hyR : R ≤ |y| := by linarith [hxy.trans_le (min_le_right δ₀ 1)]
    exact (abs_sub _ _).trans_lt
      ((add_lt_add (hR_tail x (by linarith)) (hR_tail y hyR)).trans_eq (add_halves ε))

/-- Piecewise two-sided exponential decay bound for functions vanishing on `(-∞, 0]`, bounded on
`(0, T)`, and exponentially decaying on `[T, ∞)`. -/
theorem abs_le_exp_decay_of_piecewise {z : ℝ → ℝ} {B C c T : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c)
    (hneg : ∀ t ≤ 0, z t = 0) (hmid : ∀ t, 0 < t → t < T → |z t| ≤ B)
    (htail : ∀ t, T ≤ t → |z t| ≤ C * Real.exp (-c * t)) :
    ∀ t : ℝ, |z t| ≤ max C (B * Real.exp (c * T)) * Real.exp (-c * |t|) := by
  intro t
  have hC'_nn : 0 ≤ max C (B * Real.exp (c * T)) :=
    (mul_nonneg hB (Real.exp_pos _).le).trans (le_max_right _ _)
  by_cases ht0 : t ≤ 0
  · rw [hneg t ht0, abs_zero]; positivity
  · push Not at ht0
    by_cases ht1 : t < T
    · have hexp : 1 ≤ Real.exp (c * T) * Real.exp (-c * |t|) := by
        rw [← Real.exp_add, abs_of_pos ht0, Real.one_le_exp_iff]; nlinarith
      calc |z t| ≤ B := hmid t ht0 ht1
        _ ≤ B * (Real.exp (c * T) * Real.exp (-c * |t|)) := le_mul_of_one_le_right hB hexp
        _ = (B * Real.exp (c * T)) * Real.exp (-c * |t|) := by ring
        _ ≤ max C (B * Real.exp (c * T)) * Real.exp (-c * |t|) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · push Not at ht1; rw [abs_of_pos ht0]
      exact (htail t ht1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Any continuous `ℓ`-periodic function `g : ℝ → ℝ` (`ℓ > 0`) is globally bounded on `ℝ`. -/
theorem periodic_abs_bound {g : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g ℓ) : ∃ M : ℝ, ∀ t : ℝ, |g t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hg_cont.abs.continuousOn
  refine ⟨max M₀ 0, fun t ↦ ?_⟩; let n : ℤ := ⌊t / ℓ⌋
  have hs : t - (n : ℝ) * ℓ ∈ Set.Icc 0 ℓ :=
    ⟨sub_nonneg.2 ((le_div_iff₀ hℓ).1 (Int.floor_le _)),
      by linarith [(div_lt_iff₀ hℓ).1 (Int.lt_floor_add_one (t / ℓ))]⟩
  rw [show g t = g (t - (n : ℝ) * ℓ) from by
    simpa only [sub_add_cancel] using hg_per.int_mul n (t - (n : ℝ) * ℓ)]
  exact (hM₀ ⟨_, hs, rfl⟩).trans (le_max_left _ _)

/-- Exponential decay `A * exp (-c * r) → 0` as `r → ∞` for `c > 0`. -/
theorem tendsto_const_mul_exp_neg_atTop (A : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ A * Real.exp (-c * r)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hc))).const_mul A

/-- For `A ≥ 0`, `c > 0`, and `ε > 0`, there exists `R > 0` with `A * exp (-c * R) < ε`. -/
theorem exists_exp_tail_lt {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, A * Real.exp (-c * R) < ε := by
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 (tendsto_const_mul_exp_neg_atTop A hc) ε hε
  refine ⟨max R₀ 1, by positivity, ?_⟩
  have h1 := hR₀ (max R₀ 1) (le_max_left _ _)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hA (Real.exp_pos _).le)] at h1

/-- The period-averaged integral `ℓ⁻¹ * ∫ t in Set.Ioc 0 ℓ, periodicRenewalLimit p α ℓ z t`
equals `(∑ i, p i * α i)⁻¹ * ∫ x, z x` whenever `p, α > 0`, `ℓ > 0`, and `z` is continuous
with two-sided exponential decay. -/
theorem setIntegral_Ioc_periodicRenewalLimit {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hα : ∀ i, 0 < α i) {ℓ : ℝ≥0}
    (hℓ : 0 < (ℓ : ℝ)) {z : ℝ → ℝ} (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) :
    (ℓ : ℝ)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), periodicRenewalLimit p α ℓ z t =
      (∑ i : ι, p i * α i)⁻¹ * ∫ x : ℝ, z x := by
  obtain ⟨C, c, hc, hC⟩ := hz_dec
  have hm_pos : 0 < ∑ i : ι, p i * α i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (hα i)) Finset.univ_nonempty
  have hz_int : Integrable z volume := integrable_of_exp_decay_abs hz_cont ⟨C, c, hc, hC⟩
  set a : ℝ := c * (ℓ : ℝ); set M_z : ℝ := max C 0 * Real.exp a
  have htsum_bound :
      (∑' k : ℤ, ∫⁻ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), ‖z (t + (k : ℝ) * (ℓ : ℝ))‖ₑ) ≠ ∞ := by
    have hterm (k : ℤ) : ∫⁻ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), ‖z (t + (k : ℝ) * (ℓ : ℝ))‖ₑ ≤
        ENNReal.ofReal ((ℓ : ℝ) * M_z * Real.exp (-a * |(k : ℝ)|)) := by
      have hle1 : ∫⁻ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), ‖z (t + (k : ℝ) * (ℓ : ℝ))‖ₑ ≤
          ∫⁻ _ in Set.Ioc (0 : ℝ) (ℓ : ℝ), ENNReal.ofReal (M_z * Real.exp (-a * |(k : ℝ)|)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_; rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal
          (abs_z_add_int_mul_le hc hC hℓ (abs_le.2 ⟨by linarith [ht.1, hℓ.le], ht.2⟩) k)
      refine hle1.trans ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hℓ.le]
      ring_nf; rfl
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| (tsum_le_tsum hterm).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_exp_neg_int_abs (mul_pos hc hℓ)).mul_left ((ℓ : ℝ) * M_z))).symm
  have hswap := integral_tsum (μ := volume.restrict (Set.Ioc (0 : ℝ) (ℓ : ℝ)))
    (fun _ : ℤ ↦ (hz_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    htsum_bound
  have hterm_shift (k : ℤ) :
      ∫ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), z (t + (k : ℝ) * (ℓ : ℝ)) =
        ∫ x in Set.Ioc ((k : ℝ) * (ℓ : ℝ)) (((k + 1 : ℤ) : ℝ) * (ℓ : ℝ)), z x := by
    have hle : (k : ℝ) * (ℓ : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * (ℓ : ℝ) := by push_cast; linarith
    rw [← intervalIntegral.integral_of_le hℓ.le, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_add_right z ((k : ℝ) * (ℓ : ℝ))]
    simp [show (ℓ : ℝ) + (k : ℝ) * (ℓ : ℝ) = ((k + 1 : ℤ) : ℝ) * (ℓ : ℝ) by push_cast; ring]
  let S : ℤ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) * (ℓ : ℝ)) (((k + 1 : ℤ) : ℝ) * (ℓ : ℝ))
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Set.Ioc_disjoint_Ioc_of_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (hlt : i + 1 ≤ j)) hℓ.le)
    · exact (Set.Ioc_disjoint_Ioc_of_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (hlt : j + 1 ≤ i)) hℓ.le)).symm
  have hS_univ : (⋃ k : ℤ, S k) = Set.univ := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2
    ⟨⌈x / (ℓ : ℝ)⌉ - 1,
      (lt_div_iff₀ hℓ).1 (by push_cast; linarith [Int.ceil_lt_add_one (x / (ℓ : ℝ))]),
      (div_le_iff₀ hℓ).1 (by simp only [sub_add_cancel]; exact Int.le_ceil _)⟩
  have hS_int : ∫ x : ℝ, z x = ∑' k : ℤ, ∫ x in S k, z x := by
    have h1 := integral_iUnion (fun _ ↦ measurableSet_Ioc) hS_disj
      (hS_univ.symm ▸ integrableOn_univ.2 hz_int)
    rwa [hS_univ, setIntegral_univ] at h1
  rw [show ∫ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), periodicRenewalLimit p α ℓ z t =
      ((ℓ : ℝ) / ∑ i : ι, p i * α i) *
        ∫ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), ∑' k : ℤ, z (t + (k : ℝ) * (ℓ : ℝ)) from by
    simp only [periodicRenewalLimit_def]; exact integral_const_mul _ _]
  rw [show ∫ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), ∑' k : ℤ, z (t + (k : ℝ) * (ℓ : ℝ)) =
    ∑' k : ℤ, ∫ t in Set.Ioc (0 : ℝ) (ℓ : ℝ), z (t + (k : ℝ) * (ℓ : ℝ)) from by
      simpa only [Function.comp_def, Pi.add_apply, id_eq] using hswap]
  simp_rw [hterm_shift]; rw [← hS_int]; field_simp [hℓ.ne', hm_pos.ne']

private lemma tendsto_cesaro_of_sub_bound {g : ℝ → ℝ} {L : ℝ}
    (hbd : ∀ ε > 0, ∃ A T : ℝ, 0 ≤ A ∧ 0 < T ∧
      ∀ R ≥ T, |(∫ t in Set.Ioc 0 R, g t) - R * L| ≤ A + (ε / 2) * R) :
    Tendsto (fun R : ℝ ↦ R⁻¹ * ∫ t in Set.Ioc 0 R, g t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨A, T, hA, hT, hRbd⟩ := hbd ε hε
  refine ⟨max T (2 * (A + 1) / ε), fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := hT.trans_le ((le_max_left _ _).trans hR)
  have hsub : R⁻¹ * (∫ t in Set.Ioc 0 R, g t) - L = R⁻¹ * ((∫ t in Set.Ioc 0 R, g t) - R * L) := by
    field_simp [hR_pos.ne']
  have hA_R : R⁻¹ * A < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hR_pos]
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR) (half_pos hε).le
    linarith [show (ε / 2) * (2 * (A + 1) / ε) = A + 1 by field_simp [hε.ne']]
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.2 hR_pos)]
  calc R⁻¹ * |(∫ t in Set.Ioc 0 R, g t) - R * L|
      ≤ R⁻¹ * (A + (ε / 2) * R) :=
        mul_le_mul_of_nonneg_left (hRbd R ((le_max_left _ _).trans hR)) (inv_pos.2 hR_pos).le
    _ = R⁻¹ * A + ε / 2 := by field_simp [hR_pos.ne']
    _ < ε := by linarith

/-- **Cesàro average of convergent functions**: if `g : ℝ → ℝ` is continuous, bounded, and
satisfies `g t → L` as `t → ∞`, then `R⁻¹ * ∫ t in Set.Ioc 0 R, g t → L` as `R → ∞`. -/
theorem tendsto_cesaro_of_tendsto {g : ℝ → ℝ} {L : ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∃ M, ∀ t, |g t| ≤ M) (hg_lim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ R⁻¹ * ∫ t in Set.Ioc 0 R, g t) atTop (𝓝 L) := by
  obtain ⟨M, hM⟩ := hg_bdd
  refine tendsto_cesaro_of_sub_bound fun ε hε ↦ ?_
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hg_lim (ε / 2) (half_pos hε)
  set T : ℝ := max T₀ 1; have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨T * (max M 0 + |L|), T, by positivity, hT_pos, fun R hTR ↦ ?_⟩
  have hR_pos : 0 < R := hT_pos.trans_le hTR
  have hint_0R : IntegrableOn (fun t ↦ g t - L) (Set.Ioc 0 R) volume :=
    ((hg_cont.sub continuous_const).continuousOn.integrableOn_Icc (μ := volume)).mono_set
      Set.Ioc_subset_Icc_self
  have hsub_eq : (∫ t in Set.Ioc 0 R, g t) - R * L = ∫ t in Set.Ioc 0 R, (g t - L) := by
    have hg_int := (hg_cont.continuousOn.integrableOn_Icc (μ := volume)).mono_set
      (Set.Ioc_subset_Icc_self (a := 0) (b := R))
    rw [integral_sub hg_int (integrableOn_const (hs := measure_Ioc_lt_top.ne)), setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc_of_le hR_pos.le, sub_zero]
  have hsplit : ∫ t in Set.Ioc 0 R, (g t - L) =
      (∫ t in Set.Ioc 0 T, (g t - L)) + ∫ t in Set.Ioc T R, (g t - L) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hT_pos.le hTR]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_0R.mono_set (Set.Ioc_subset_Ioc_right hTR))
      (hint_0R.mono_set (Set.Ioc_subset_Ioc_left hT_pos.le))
  have hI0T : |∫ t in Set.Ioc 0 T, (g t - L)| ≤ T * (max M 0 + |L|) := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 T)
      measure_Ioc_lt_top (C := max M 0 + |L|) fun t _ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add ((hM t).trans (le_max_left _ _)) le_rfl)
    rwa [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hT_pos.le, sub_zero, mul_comm] at h1
  have hITR : |∫ t in Set.Ioc T R, (g t - L)| ≤ (ε / 2) * R := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc T R)
      measure_Ioc_lt_top (C := ε / 2) fun t ht ↦ by
        rw [Real.norm_eq_abs]
        simpa only [Real.dist_eq] using (hT₀ t ((le_max_left _ _).trans ht.1.le)).le
    rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hTR] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le)
  rw [hsub_eq, hsplit]; exact (abs_add_le _ _).trans (add_le_add hI0T hITR)

private lemma setIntegral_Ioc_periodic_nat_mul {g : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g ℓ) (n : ℕ) :
    ∫ t in Set.Ioc 0 ((n : ℝ) * ℓ), g t = (n : ℝ) * ∫ t in Set.Ioc 0 ℓ, g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : (n : ℝ) * ℓ ≤ ((n + 1 : ℕ) : ℝ) * ℓ := by push_cast; linarith
    have hint1 := (hg_cont.continuousOn.integrableOn_Icc (μ := volume)).mono_set
      (Set.Ioc_subset_Icc_self (a := 0) (b := (n : ℝ) * ℓ))
    have hint2 := (hg_cont.continuousOn.integrableOn_Icc (μ := volume)).mono_set
      (Set.Ioc_subset_Icc_self (a := (n : ℝ) * ℓ) (b := ((n + 1 : ℕ) : ℝ) * ℓ))
    rw [← Set.Ioc_union_Ioc_eq_Ioc (mul_nonneg (Nat.cast_nonneg n) hℓ.le) hle,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2, ih]
    have hstep :
        ∫ t in Set.Ioc ((n : ℝ) * ℓ) (((n + 1 : ℕ) : ℝ) * ℓ), g t = ∫ t in Set.Ioc 0 ℓ, g t := by
      rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hℓ.le]
      have hcomp := intervalIntegral.integral_comp_add_right g ((n : ℝ) * ℓ) (a := 0) (b := ℓ)
      rw [zero_add, show ℓ + (n : ℝ) * ℓ = ((n + 1 : ℕ) : ℝ) * ℓ by push_cast; ring] at hcomp
      rw [← hcomp]; exact intervalIntegral.integral_congr fun t _ ↦ hg_per.nat_mul n t
    rw [hstep]; push_cast; ring

/-- **Cesàro average of continuous periodic functions**: if `g : ℝ → ℝ` is continuous and
`ℓ`-periodic with `ℓ > 0`, then `R⁻¹ * ∫ t in Set.Ioc 0 R, g t → ℓ⁻¹ * ∫ t in Set.Ioc 0 ℓ, g t`
as `R → ∞`. -/
theorem tendsto_cesaro_of_periodic {g : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g ℓ) :
    Tendsto (fun R : ℝ ↦ R⁻¹ * ∫ t in Set.Ioc 0 R, g t) atTop
      (𝓝 (ℓ⁻¹ * ∫ t in Set.Ioc 0 ℓ, g t)) := by
  obtain ⟨M, hM⟩ := periodic_abs_bound hℓ hg_cont hg_per
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  set L_per : ℝ := ℓ⁻¹ * ∫ t in Set.Ioc 0 ℓ, g t
  refine tendsto_cesaro_of_sub_bound fun ε hε ↦
    ⟨ℓ * (M + |L_per|), ℓ, by positivity, hℓ, fun R hR ↦ ?_⟩
  let n : ℕ := ⌊R / ℓ⌋₊
  have hn_le : (n : ℝ) * ℓ ≤ R :=
    (le_div_iff₀ hℓ).1 (Nat.floor_le (div_nonneg (hℓ.trans_le hR).le hℓ.le))
  have hR_lt : R < ((n : ℝ) + 1) * ℓ := (div_lt_iff₀ hℓ).1 (Nat.lt_floor_add_one _)
  have hint1 := (hg_cont.continuousOn.integrableOn_Icc (μ := volume)).mono_set
    (Set.Ioc_subset_Icc_self (a := 0) (b := (n : ℝ) * ℓ))
  have hint2 := (hg_cont.continuousOn.integrableOn_Icc (μ := volume)).mono_set
    (Set.Ioc_subset_Icc_self (a := (n : ℝ) * ℓ) (b := R))
  have hsplit : ∫ t in Set.Ioc 0 R, g t =
      ((n : ℝ) * ℓ) * L_per + ∫ t in Set.Ioc ((n : ℝ) * ℓ) R, g t := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (mul_nonneg (Nat.cast_nonneg n) hℓ.le) hn_le,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
      setIntegral_Ioc_periodic_nat_mul hℓ hg_cont hg_per n]
    dsimp only [L_per]; field_simp [hℓ.ne']
  have hrem : |∫ t in Set.Ioc ((n : ℝ) * ℓ) R, g t| ≤ ℓ * M := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Set.Ioc ((n : ℝ) * ℓ) R) measure_Ioc_lt_top (C := M)
      fun t _ ↦ by rw [Real.norm_eq_abs]; exact hM t
    rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hn_le] at h1; exact h1.trans (by nlinarith)
  have hgap : |(n : ℝ) * ℓ - R| ≤ ℓ := by
    rw [abs_of_nonpos (sub_nonpos.2 hn_le), neg_sub]; linarith
  have hbd1 : |(∫ t in Set.Ioc 0 R, g t) - R * L_per| ≤ ℓ * (M + |L_per|) := by
    rw [hsplit, show ((n : ℝ) * ℓ * L_per + ∫ t in Set.Ioc ((n : ℝ) * ℓ) R, g t) - R * L_per =
      ((n : ℝ) * ℓ - R) * L_per + ∫ t in Set.Ioc ((n : ℝ) * ℓ) R, g t by ring]
    have hnum : |((n : ℝ) * ℓ - R) * L_per + ∫ t in Set.Ioc ((n : ℝ) * ℓ) R, g t| ≤
        ℓ * |L_per| + ℓ * M := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hrem)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgap (abs_nonneg L_per)
    linarith
  exact hbd1.trans (le_add_of_nonneg_right (mul_nonneg (half_pos hε).le (hℓ.trans_le hR).le))

end Helpers

end ProbabilityTheory

end
