module

public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.MeasureTheory.OptimalTransport.DyadicMultiscale
import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.Probability.McDiarmid.Basic

/-!
# Measure Minkowski Dimension, Reverse Wasserstein Bounds, and Empirical Rates

This module develops four interconnected tools for empirical optimal transport in pseudometric and
Polish spaces, built on `Metric.upperBoxDim`, `TauCeti.wassersteinEDist`,
`TauCeti.Probability.empiricalMeasureOfFintype`, `MeasureTheory.IsMultiscalePartition`, and
`TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin`:

1. **Measure upper Minkowski dimension** (`MeasureTheory.measureMinkowskiDim`), the classical
   `limsup` log-covering-number characterization (`upperBoxDim_eq_limsup_log_coveringNumber`),
   small-scale covering extraction (`exists_coveringNumber_le_of_measureMinkowskiDim_lt`), and
   exact evaluations on Dirac measures and Lebesgue measure on `[0, 1]`.
2. **Reverse Wasserstein inequality** on bounded support (`wassersteinEDist_rpow_le_diam_mul_rpow`,
   `wassersteinEDist_toReal_le_diam_mul_rpow`): `W_q(μ, ν) ≤ D ^ (1 - p / q) * W_p(μ, ν) ^ (p / q)`.
3. **McDiarmid concentration for `W_p^p(μ, μ^N)`**
   (`hasSubgaussianMGF_wassersteinEDist_rpow_empirical`,
   `measureReal_wassersteinEDist_rpow_sub_integral_ge_le`): bounded-difference oscillation
   `D ^ p / N` via coupling gluing, yielding the exponential tail `exp (-2 * N * t ^ 2)`.
4. **Multiscale dyadic empirical Wasserstein rate**
   (`integral_sum_abs_empiricalFreq_sub_measureReal_le_sqrt_div`,
   `exists_const_integral_wassersteinEDist_rpow_empiricalMeasureOfFintype_le`,
   `exists_const_integral_wassersteinEDist_empiricalMeasureOfFintype_le`):
   `𝔼[W_p(μ, μ^N)] ≤ C * D * N ^ (-(1 / s))` whenever `1 ≤ p`, `2 * p < s`, and
   `measureMinkowskiDim μ < s`.

## References

* Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y. He, *Physics Matters in PnP: Recovery Guarantees
  with the MMSE and NN Denoisers*, arXiv:2607.29525 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Measure upper Minkowski dimension and covering-number characterization -/

section MeasureMinkowskiDim

variable {X : Type*} [PseudoMetricSpace X]

/-- The upper Minkowski (box-counting) dimension of a measure `μ`, defined as the infimum of
`Metric.upperBoxDim C` over all full-measure subsets `C` (`μ Cᶜ = 0`). -/
def measureMinkowskiDim [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (C : Set X) (_ : μ Cᶜ = 0), Metric.upperBoxDim C

/-- Definitional unfolding of `MeasureTheory.measureMinkowskiDim`. -/
theorem measureMinkowskiDim_def [MeasurableSpace X] (μ : Measure X) :
    measureMinkowskiDim μ = ⨅ (C : Set X) (_ : μ Cᶜ = 0), Metric.upperBoxDim C := by
  rw [measureMinkowskiDim]

/-- Any full-measure subset `C` (`μ Cᶜ = 0`) bounds `measureMinkowskiDim μ` from above by
`Metric.upperBoxDim C`. -/
theorem measureMinkowskiDim_le_of_compl_eq_zero [MeasurableSpace X] {μ : Measure X} {C : Set X}
    (hC : μ Cᶜ = 0) : measureMinkowskiDim μ ≤ Metric.upperBoxDim C := by
  rw [measureMinkowskiDim_def]; exact iInf₂_le C hC

/-- Every Dirac measure has upper Minkowski dimension `0`. -/
theorem measureMinkowskiDim_dirac [MeasurableSpace X] [MeasurableSingletonClass X] (x₀ : X) :
    measureMinkowskiDim (Measure.dirac x₀) = 0 := by
  refine le_antisymm ?_ zero_le
  have hcompl : Measure.dirac x₀ ({x₀} : Set X)ᶜ = 0 := by
    rw [Measure.dirac_apply' x₀ (measurableSet_singleton x₀).compl]; simp
  exact (measureMinkowskiDim_le_of_compl_eq_zero hcompl).trans_eq (Metric.upperBoxDim_singleton x₀)

/-- Lebesgue measure restricted to `[0, 1] ⊆ ℝ` has upper Minkowski dimension `1`. -/
theorem measureMinkowskiDim_volume_Icc_zero_one :
    measureMinkowskiDim ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) = 1 := by
  refine le_antisymm ?_ ?_
  · have hcompl : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
    exact (measureMinkowskiDim_le_of_compl_eq_zero hcompl).trans_eq Metric.upperBoxDim_Icc_zero_one
  · rw [measureMinkowskiDim_def]
    refine le_iInf₂ fun C hC ↦ ?_
    have hnull : volume (Cᶜ ∩ Set.Icc (0 : ℝ) 1) = 0 := by
      rwa [Measure.restrict_apply' measurableSet_Icc] at hC
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ closure C := fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
      by_contra hnone; push Not at hnone
      have hball : Metric.ball x ε ∩ Set.Icc (0 : ℝ) 1 ⊆ Cᶜ ∩ Set.Icc (0 : ℝ) 1 :=
        fun y ⟨hb, hI⟩ ↦ ⟨fun hC' ↦ (hnone y hC').not_gt
          (by simpa [Metric.mem_ball, dist_comm] using hb), hI⟩
      have hpos : 0 < volume (Metric.ball x ε ∩ Set.Icc (0 : ℝ) 1) := by
        rcases le_or_gt x (1 / 2) with hx_le | hx_gt
        · have hI : 0 < volume (Set.Ioo x (min (x + ε) 1)) := by
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min (by linarith) (by linarith)))
          exact hI.trans_le (measure_mono fun y hy ↦
            ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
                linarith [hy.2.trans_le (min_le_left _ _)],
              ⟨hx.1.trans hy.1.le, hy.2.le.trans (min_le_right _ _)⟩⟩)
        · have hI : 0 < volume (Set.Ioo (max (x - ε) 0) x) := by
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (by linarith) (by linarith)))
          exact hI.trans_le (measure_mono fun y hy ↦
            ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hy.2])]
                linarith [(le_max_left _ _).trans_lt hy.1],
              ⟨(le_max_right _ _).trans hy.1.le, hy.2.le.trans hx.2⟩⟩)
      exact hpos.ne' (measure_mono_null hball hnull)
    exact Metric.upperBoxDim_Icc_zero_one.symm.trans_le
      ((Metric.upperBoxDim_mono hsub).trans_eq (Metric.upperBoxDim_closure C))

private lemma neg_log_pos_of_Ioo {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < -Real.log ε :=
  neg_pos.mpr (Real.log_neg h0 h1)

private lemma upperBoxDim_le_of_limsup_lt {A : Set X} (hA : Bornology.IsBounded A) {s : ℝ≥0}
    (hlt : Filter.limsup
      (fun ε : ℝ ↦ ENNReal.log (Metric.coveringNumber (ε / 2).toNNReal A : ℝ≥0∞) /
        ((-Real.log ε : ℝ) : EReal)) (𝓝[>] 0) < (s : EReal)) :
    Metric.upperBoxDim A ≤ s := by
  obtain ⟨ε₀, hε₀_pos, hε₀_mem⟩ := Metric.mem_nhdsWithin_iff.mp
    ((Filter.eventually_lt_of_limsup_lt hlt).and (Ioo_mem_nhdsGT zero_lt_one))
  let ε₁ : ℝ := min (ε₀ / 2) (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε₀_pos) (by norm_num)
  have hε₁_lt : ε₁ < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have hcov_small : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      (Metric.coveringNumber (ε / 2).toNNReal A : ℝ≥0∞) ≤ ENNReal.ofReal (ε ^ (-(s : ℝ))) := by
    intro ε hε0 hε_le
    obtain ⟨hg_lt, hIoo⟩ := hε₀_mem
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε_le.trans_lt hε₁_lt,
        hε0⟩
    have hposE : (0 : EReal) < ((-Real.log ε : ℝ) : EReal) :=
      EReal.coe_pos.mpr (neg_log_pos_of_Ioo hIoo.1 hIoo.2)
    have hlog_lt : ENNReal.log (Metric.coveringNumber (ε / 2).toNNReal A : ℝ≥0∞) <
        ENNReal.log (ENNReal.ofReal (ε ^ (-(s : ℝ)))) := by
      have hdiv := (EReal.div_lt_iff hposE (EReal.coe_ne_top _)).mp hg_lt
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_mul] at hdiv
      rw [ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hε0 _), Real.log_rpow hε0]
      simpa only [mul_neg, neg_mul] using hdiv
    exact (ENNReal.log_lt_log_iff.mp hlog_lt).le
  let C : ℝ≥0 := (ε₁ / 2).toNNReal⁻¹ ^ (s : ℝ) + 1
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hA, fun δ hδ0 hδ1 ↦ ?_⟩
  by_cases hδ_le : (δ : ℝ) ≤ ε₁ / 2
  · have hcov := hcov_small (2 * (δ : ℝ)) (mul_pos two_pos hδ0) (by linarith)
    rw [show (2 * (δ : ℝ) / 2).toNNReal = δ by ext; simp] at hcov
    refine hcov.trans ?_; rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    have h2le : (2 : ℝ) ^ (-(s : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr s.coe_nonneg)
    have hinv : (((δ⁻¹ : ℝ≥0) ^ (s : ℝ) : ℝ≥0) : ℝ) = (δ : ℝ) ^ (-(s : ℝ)) := by
      rw [NNReal.coe_rpow, NNReal.coe_inv, Real.inv_rpow δ.coe_nonneg, ← Real.rpow_neg δ.coe_nonneg]
    have hC1 : (1 : ℝ) ≤ C := by
      rw [← NNReal.coe_one, NNReal.coe_le_coe]; exact le_add_of_nonneg_left zero_le
    rw [NNReal.coe_mul, hinv, Real.mul_rpow two_pos.le δ.coe_nonneg]
    nlinarith [Real.rpow_nonneg δ.coe_nonneg (-(s : ℝ))]
  · push Not at hδ_le
    have hanti : Metric.coveringNumber δ A ≤ Metric.coveringNumber (ε₁ / 2).toNNReal A :=
      Metric.coveringNumber_anti (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (half_pos hε₁_pos).le]; exact hδ_le.le)
    refine (ENat.toENNReal_mono hanti).trans ((hcov_small ε₁ hε₁_pos le_rfl).trans ?_)
    rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    have hε₁_inv : ε₁ ^ (-(s : ℝ)) ≤ (((ε₁ / 2).toNNReal⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_rpow, NNReal.coe_inv, Real.coe_toNNReal _ (half_pos hε₁_pos).le,
        Real.inv_rpow (half_pos hε₁_pos).le, ← Real.rpow_neg (half_pos hε₁_pos).le]
      exact Real.rpow_le_rpow_of_nonpos (half_pos hε₁_pos) (by linarith)
        (neg_nonpos.mpr s.coe_nonneg)
    have hδ_inv_ge : (1 : ℝ) ≤ (((δ⁻¹ : ℝ≥0) ^ (s : ℝ) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_rpow, NNReal.coe_inv]
      exact Real.one_le_rpow ((one_le_inv₀ hδ0).mpr hδ1) s.coe_nonneg
    have hC_ge : ε₁ ^ (-(s : ℝ)) ≤ (C : ℝ) := hε₁_inv.trans (by dsimp [C]; linarith)
    rw [NNReal.coe_mul]; nlinarith [C.coe_nonneg]

private lemma limsup_le_of_upperBoxDim_lt {A : Set X} {t : ℝ≥0}
    (ht : Metric.upperBoxDim A < (t : ℝ≥0∞)) :
    Filter.limsup
      (fun ε : ℝ ↦ ENNReal.log (Metric.coveringNumber (ε / 2).toNNReal A : ℝ≥0∞) /
        ((-Real.log ε : ℝ) : EReal)) (𝓝[>] 0) ≤ (t : EReal) := by
  obtain ⟨s₀, hs₀_lt, C, hbox⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt ht
  have hdiff_pos : 0 < (t : ℝ) - (s₀ : ℝ) := sub_pos.mpr (by exact_mod_cast hs₀_lt)
  let K : ℝ := (C : ℝ) * (2 : ℝ) ^ (s₀ : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let ε₀ : ℝ := min (1 / 2) (Real.exp (-(Real.log K / ((t : ℝ) - (s₀ : ℝ)))))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num) (Real.exp_pos _) : 0 < ε₀)] with ε hε
  have hε_lt_one : ε < 1 := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (by norm_num))
  have hε2_pos : (0 : ℝ≥0) < (ε / 2).toNNReal := Real.toNNReal_pos.mpr (half_pos hε.1)
  have hε2_le_one : (ε / 2).toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (half_pos hε.1).le, NNReal.coe_one]; linarith
  have hcov_rpow : (Metric.coveringNumber (ε / 2).toNNReal A : ℝ≥0∞) ≤
      ENNReal.ofReal (ε ^ (-(t : ℝ))) := by
    refine (hbox.2 hε2_pos hε2_le_one).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hval : ((C * (ε / 2).toNNReal⁻¹ ^ (s₀ : ℝ) : ℝ≥0) : ℝ) =
        (C : ℝ) * (2 : ℝ) ^ (s₀ : ℝ) * ε ^ (-(s₀ : ℝ)) := by
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv,
        Real.coe_toNNReal _ (half_pos hε.1).le, inv_div, div_eq_mul_inv,
        Real.mul_rpow two_pos.le (inv_nonneg.mpr hε.1.le),
        Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le]; ring
    rw [hval]
    have hlog_ε : Real.log ε ≤ -(Real.log K / ((t : ℝ) - (s₀ : ℝ))) :=
      (Real.log_le_log hε.1 (hε.2.le.trans (min_le_right _ _))).trans_eq (Real.log_exp _)
    have hlog_K : Real.log K ≤ -((t : ℝ) - (s₀ : ℝ)) * Real.log ε := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ε hdiff_pos.le
      rw [mul_neg, mul_div_cancel₀ _ hdiff_pos.ne'] at hmul; linarith
    have hK_le : K ≤ ε ^ (-((t : ℝ) - (s₀ : ℝ))) := by
      calc K = Real.exp (Real.log K) := (Real.exp_log hK_pos).symm
        _ ≤ Real.exp (-((t : ℝ) - (s₀ : ℝ)) * Real.log ε) := Real.exp_le_exp.mpr hlog_K
        _ = ε ^ (-((t : ℝ) - (s₀ : ℝ))) := by rw [Real.rpow_def_of_pos hε.1]; congr 1; ring
    have hpow_nn : 0 ≤ ε ^ (-(s₀ : ℝ)) := Real.rpow_nonneg hε.1.le _
    calc (C : ℝ) * (2 : ℝ) ^ (s₀ : ℝ) * ε ^ (-(s₀ : ℝ)) ≤ K * ε ^ (-(s₀ : ℝ)) := by
          dsimp [K]; nlinarith
      _ ≤ ε ^ (-((t : ℝ) - (s₀ : ℝ))) * ε ^ (-(s₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le hpow_nn
      _ = ε ^ (-(t : ℝ)) := by rw [← Real.rpow_add hε.1]; congr 1; ring
  have hposE : (0 : EReal) < ((-Real.log ε : ℝ) : EReal) :=
    EReal.coe_pos.mpr (neg_log_pos_of_Ioo hε.1 hε_lt_one)
  rw [EReal.div_le_iff_le_mul hposE (EReal.coe_ne_top _), mul_comm]
  have hrhs : (t : EReal) * ((-Real.log ε : ℝ) : EReal) =
      ENNReal.log (ENNReal.ofReal (ε ^ (-(t : ℝ)))) := by
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_mul,
      ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hε.1 _), Real.log_rpow hε.1]
    congr 1; ring
  rw [hrhs]; exact ENNReal.log_le_log hcov_rpow

/-- Classical `limsup` log-covering-number characterization of `Metric.upperBoxDim`: for every
nonempty bounded subset `A` of a pseudometric space,
`(Metric.upperBoxDim A : EReal) = limsup_{ε → 0⁺} log N(ε/2, A) / (-log ε)`. -/
theorem upperBoxDim_eq_limsup_log_coveringNumber {A : Set X} (hA : Bornology.IsBounded A)
    (hne : A.Nonempty) :
    (Metric.upperBoxDim A : EReal) =
      Filter.limsup
        (fun ε : ℝ ↦
          ENNReal.log (Metric.coveringNumber (ε / 2).toNNReal A : ℝ≥0∞) /
            ((-Real.log ε : ℝ) : EReal))
        (𝓝[>] 0) := by
  let g : ℝ → EReal := fun ε ↦
    ENNReal.log (Metric.coveringNumber (ε / 2).toNNReal A : ℝ≥0∞) /
      ((-Real.log ε : ℝ) : EReal)
  have hnonneg : (0 : EReal) ≤ Filter.limsup g (𝓝[>] 0) := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : EReal) ≤ g ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hcov_one : (1 : ℝ≥0∞) ≤ (Metric.coveringNumber (ε / 2).toNNReal A : ℝ≥0∞) := by
        exact_mod_cast Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr hne)
      exact EReal.div_nonneg (ENNReal.zero_le_log_iff.mpr hcov_one)
        (EReal.coe_pos.mpr (neg_log_pos_of_Ioo hε.1 hε.2)).le
    exact le_limsup_of_frequently_le hev.frequently
  have hnbot : Filter.limsup g (𝓝[>] 0) ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hnonneg
  have hcoe_ofReal : ∀ {x : ℝ≥0∞}, x ≠ ⊤ → (x : EReal) = ((x.toReal : ℝ) : EReal) := fun hx ↦ by
    conv_lhs => rw [← ENNReal.ofReal_toReal hx]
    rw [ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg]; rfl
  refine le_antisymm ?_ ?_
  · by_cases htop : Filter.limsup g (𝓝[>] 0) = ⊤
    · rw [htop]; exact le_top
    · have hlt_of : ∀ {δ : ℝ} (hδ : 0 < δ), Filter.limsup g (𝓝[>] 0) <
          (((Filter.limsup g (𝓝[>] 0)).toReal + δ).toNNReal : EReal) := fun hδ ↦ by
        rw [EReal.coe_nnreal_eq_coe_real,
          Real.coe_toNNReal _ (add_nonneg (EReal.toReal_nonneg hnonneg) hδ.le)]
        exact (EReal.coe_toReal htop hnbot).symm.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      have hdim_ne_top : Metric.upperBoxDim A ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (upperBoxDim_le_of_limsup_lt hA (hlt_of zero_lt_one))
      rw [hcoe_ofReal hdim_ne_top, ← EReal.coe_toReal htop hnbot, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hle := ENNReal.toReal_mono ENNReal.coe_ne_top
        (upperBoxDim_le_of_limsup_lt hA (hlt_of hδ))
      rwa [ENNReal.coe_toReal,
        Real.coe_toNNReal _ (add_nonneg (EReal.toReal_nonneg hnonneg) hδ.le)] at hle
  · by_cases htop : Metric.upperBoxDim A = ⊤
    · rw [htop]; exact le_top
    · have hlt_of : ∀ {δ : ℝ} (hδ : 0 < δ), Metric.upperBoxDim A <
          (((Metric.upperBoxDim A).toReal + δ).toNNReal : ℝ≥0∞) := fun hδ ↦ by
        conv_lhs => rw [← ENNReal.ofReal_toReal htop]
        rw [← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ (add_nonneg ENNReal.toReal_nonneg hδ.le)]
        exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ)).mpr
          (by linarith)
      have hlim_ne_top : Filter.limsup g (𝓝[>] 0) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) (limsup_le_of_upperBoxDim_lt (hlt_of zero_lt_one))
      rw [hcoe_ofReal htop, ← EReal.coe_toReal hlim_ne_top hnbot, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hle := limsup_le_of_upperBoxDim_lt (hlt_of hδ)
      rw [← EReal.coe_toReal hlim_ne_top hnbot, EReal.coe_nnreal_eq_coe_real,
        Real.coe_toNNReal _ (add_nonneg ENNReal.toReal_nonneg hδ.le), EReal.coe_le_coe_iff] at hle
      exact hle

private lemma exists_coveringNumber_le_of_upperBoxDim_lt {C : Set X} {s D : ℝ}
    (hs : 0 < s) (hC_lt : Metric.upperBoxDim C < ENNReal.ofReal s) :
    Bornology.IsBounded C ∧ ∃ A : ℝ, 0 < A ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) D,
      (Metric.coveringNumber (ε / 2).toNNReal C : ℝ≥0∞) ≤ ENNReal.ofReal (A * ε ^ (-s)) := by
  obtain ⟨s₀, hs₀_lt, C₀, hbox⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hC_lt
  have hs₀_real : (s₀ : ℝ) < s :=
    (ENNReal.ofReal_lt_ofReal_iff hs).mp (by rwa [ENNReal.ofReal_coe_nnreal])
  have hdiff : 0 ≤ s - (s₀ : ℝ) := sub_nonneg.mpr hs₀_real.le
  let A : ℝ := max 1 (max ((C₀ : ℝ) * (2 : ℝ) ^ (s₀ : ℝ) * D ^ (s - (s₀ : ℝ))) ((C₀ : ℝ) * D ^ s))
  refine ⟨hbox.1, A, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε_nn : 0 ≤ ε ^ (-s) := Real.rpow_nonneg hε0.le (-s)
  by_cases hε2 : ε / 2 ≤ 1
  · have hε2_pos : (0 : ℝ≥0) < (ε / 2).toNNReal := Real.toNNReal_pos.mpr (half_pos hε0)
    have hε2_le : (ε / 2).toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (half_pos hε0).le]; exact hε2
    refine (hbox.2 hε2_pos hε2_le).trans ?_; rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hval : ((C₀ * (ε / 2).toNNReal⁻¹ ^ (s₀ : ℝ) : ℝ≥0) : ℝ) =
        (C₀ : ℝ) * (2 : ℝ) ^ (s₀ : ℝ) * ε ^ (s - (s₀ : ℝ)) * ε ^ (-s) := by
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv,
        Real.coe_toNNReal _ (half_pos hε0).le, inv_div, div_eq_mul_inv,
        Real.mul_rpow two_pos.le (inv_nonneg.mpr hε0.le), Real.inv_rpow hε0.le,
        ← Real.rpow_neg hε0.le, mul_assoc ((C₀ : ℝ) * (2 : ℝ) ^ (s₀ : ℝ)),
        ← Real.rpow_add hε0, show s - (s₀ : ℝ) + -s = -(s₀ : ℝ) by ring]; ring
    rw [hval]
    have hpow_le : ε ^ (s - (s₀ : ℝ)) ≤ D ^ (s - (s₀ : ℝ)) := Real.rpow_le_rpow hε0.le hε.2 hdiff
    have hA_ge : (C₀ : ℝ) * (2 : ℝ) ^ (s₀ : ℝ) * D ^ (s - (s₀ : ℝ)) ≤ A :=
      (le_max_left _ _).trans (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_right ?_ hε_nn).trans (mul_le_mul_of_nonneg_right hA_ge hε_nn)
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  · push Not at hε2
    have hanti : Metric.coveringNumber (ε / 2).toNNReal C ≤ Metric.coveringNumber 1 C :=
      Metric.coveringNumber_anti (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (half_pos hε0).le]; exact hε2.le)
    refine (ENat.toENNReal_mono hanti).trans ((hbox.2 zero_lt_one le_rfl).trans ?_)
    rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    have hA_ge : (C₀ : ℝ) * D ^ s ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    have hpow_le : ε ^ s ≤ D ^ s := Real.rpow_le_rpow hε0.le hε.2 hs.le
    simp only [inv_one, NNReal.one_rpow, mul_one]
    calc (C₀ : ℝ) = (C₀ : ℝ) * ε ^ s * ε ^ (-s) := by
          rw [mul_assoc, ← Real.rpow_add hε0, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (C₀ : ℝ) * D ^ s * ε ^ (-s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le C₀.coe_nonneg) hε_nn
      _ ≤ A * ε ^ (-s) := mul_le_mul_of_nonneg_right hA_ge hε_nn

/-- Covering-number scaling extracted from `measureMinkowskiDim μ < ENNReal.ofReal s`: for any
scale upper bound `D` and any real `s > 0` strictly exceeding `measureMinkowskiDim μ`, there
exists a bounded full-measure set `C` (`μ Cᶜ = 0`) and a constant `A > 0` such that
`Metric.coveringNumber (ε / 2).toNNReal C ≤ ENNReal.ofReal (A * ε ^ (-s))` for all `ε ∈ (0, D]`. -/
theorem exists_coveringNumber_le_of_measureMinkowskiDim_lt [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} (D : ℝ) (hs : 0 < s) (hdim : measureMinkowskiDim μ < ENNReal.ofReal s) :
    ∃ C : Set X, μ Cᶜ = 0 ∧ Bornology.IsBounded C ∧
      ∃ A : ℝ, 0 < A ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) D,
        (Metric.coveringNumber (ε / 2).toNNReal C : ℝ≥0∞) ≤ ENNReal.ofReal (A * ε ^ (-s)) := by
  rw [measureMinkowskiDim_def] at hdim
  simp only [iInf_lt_iff, exists_prop] at hdim
  obtain ⟨C, hC_null, hC_lt⟩ := hdim
  obtain ⟨hbdd, A, hA, hcov⟩ := exists_coveringNumber_le_of_upperBoxDim_lt hs hC_lt
  exact ⟨C, hC_null, hbdd, A, hA, hcov⟩

end MeasureMinkowskiDim

/-! ### 2. Reverse Wasserstein inequality on bounded support -/

section ReverseWasserstein

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

omit [PseudoMetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
private lemma ae_mem_prod_of_compl_eq_zero {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π μ ν) {K : Set X} (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0) :
    ∀ᵐ z ∂π, z.1 ∈ K ∧ z.2 ∈ K := by
  let S : Set X := (toMeasurable μ Kᶜ)ᶜ
  let T : Set X := (toMeasurable ν Kᶜ)ᶜ
  have hS_meas : MeasurableSet S := (measurableSet_toMeasurable μ Kᶜ).compl
  have hT_meas : MeasurableSet T := (measurableSet_toMeasurable ν Kᶜ).compl
  have hS_sub : S ⊆ K := fun _ hx ↦ by by_contra hxK; exact hx (subset_toMeasurable μ Kᶜ hxK)
  have hT_sub : T ⊆ K := fun _ hx ↦ by by_contra hxK; exact hx (subset_toMeasurable ν Kᶜ hxK)
  have hprod_null : π (S ×ˢ T)ᶜ = 0 := by
    have hsub : (S ×ˢ T)ᶜ ⊆ (Prod.fst ⁻¹' Sᶜ) ∪ (Prod.snd ⁻¹' Tᶜ) := by
      rintro ⟨x, y⟩ hxy; by_cases hx : x ∈ S
      · right; exact fun hy ↦ hxy ⟨hx, hy⟩
      · left; exact hx
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [← Measure.fst_apply hS_meas.compl, hπ.fst_eq]; simp [S, measure_toMeasurable, hμ]
    · rw [← Measure.snd_apply hT_meas.compl, hπ.snd_eq]; simp [T, measure_toMeasurable, hν]
  filter_upwards [compl_mem_ae_iff.mpr hprod_null] with z hz
  have hz' : z ∈ S ×ˢ T := by simpa only [Set.mem_compl_iff, not_not] using hz
  exact ⟨hS_sub hz'.1, hT_sub hz'.2⟩

private lemma wassersteinEDist_le_ofReal_diam {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : Set X} {D : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0) {p : ℝ} (hp : 0 < p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≤ ENNReal.ofReal D := by
  have hd : Measurable fun z : X × X ↦ edist z.1 z.2 := continuous_edist.measurable
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
  have hae : ∀ᵐ z ∂(μ.prod ν), edist z.1 z.2 ^ p ≤ ENNReal.ofReal D ^ p := by
    filter_upwards [ae_mem_prod_of_compl_eq_zero hcoup hμ hν] with z ⟨hz1, hz2⟩
    refine ENNReal.rpow_le_rpow ?_ hp.le
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hK z.1 hz1 z.2 hz2)
  have hrpow : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤ ENNReal.ofReal D ^ p := by
    have hstep := TauCeti.wassersteinEDist_rpow_le_lintegral hd hp0 ENNReal.ofReal_ne_top hcoup
    rw [ENNReal.toReal_ofReal hp.le] at hstep
    exact hstep.trans ((lintegral_mono_ae hae).trans_eq (by simp [measure_univ]))
  have hinv := ENNReal.rpow_le_rpow hrpow (inv_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hinv

/-- **Reverse Wasserstein inequality (`ℝ≥0∞` power form)** on bounded support: if `μ` and `ν` are
probability measures giving full measure to a set `K` of diameter at most `D ≥ 0` and `0 < p ≤ q`,
then `W_q(μ, ν) ^ q ≤ ENNReal.ofReal (D ^ (q - p)) * W_p(μ, ν) ^ p`. -/
theorem wassersteinEDist_rpow_le_diam_mul_rpow {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : Set X} {D p q : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hD : 0 ≤ D)
    (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0) (hp : 0 < p) (hpq : p ≤ q) :
    TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν ^ q ≤
      ENNReal.ofReal (D ^ (q - p)) *
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  have hd : Measurable fun z : X × X ↦ edist z.1 z.2 := continuous_edist.measurable
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hdiff : 0 ≤ q - p := sub_nonneg.mpr hpq
  by_cases h0 : ENNReal.ofReal (D ^ (q - p)) = 0
  · have hD0 : D = 0 := by
      by_contra hne
      have hpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hne)
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne' h0
    have hWq := wassersteinEDist_le_ofReal_diam hK hμ hν hq
    rw [hD0, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hWq
    rw [hWq, ENNReal.zero_rpow_of_pos hq]; exact zero_le
  · have hWq := TauCeti.wassersteinEDist_rpow_eq_transportCost hd (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top μ ν
    have hWp := TauCeti.wassersteinEDist_rpow_eq_transportCost hd (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top μ ν
    rw [ENNReal.toReal_ofReal hq.le] at hWq; rw [ENNReal.toReal_ofReal hp.le] at hWp
    rw [hWq, hWp, TauCeti.transportCost_def, TauCeti.transportCost_def,
      ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    refine le_iInf fun π ↦ ?_
    rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hπ ↦ (iInf₂_le π hπ).trans ?_
    rw [← lintegral_const_mul'' _ (hd.pow_const p).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_prod_of_compl_eq_zero hπ hμ hν] with z ⟨hz1, hz2⟩
    rw [show edist z.1 z.2 ^ q = edist z.1 z.2 ^ (q - p) * edist z.1 z.2 ^ p by
      rw [← ENNReal.rpow_add_of_nonneg (q - p) p hdiff hp.le, sub_add_cancel],
      ← ENNReal.ofReal_rpow_of_nonneg hD hdiff]
    gcongr; rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hK z.1 hz1 z.2 hz2)

/-- **Reverse Wasserstein inequality (`.toReal` form)** on bounded support: if `μ` and `ν` are
probability measures giving full measure to a set `K` of diameter at most `D ≥ 0` and `0 < p ≤ q`,
then `W_q(μ, ν) ≤ D ^ (1 - p / q) * W_p(μ, ν) ^ (p / q)`. -/
theorem wassersteinEDist_toReal_le_diam_mul_rpow {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : Set X} {D p q : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hD : 0 ≤ D)
    (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0) (hp : 0 < p) (hpq : p ≤ q) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ≤
      D ^ (1 - p / q) *
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ (p / q) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hWp_fin : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wassersteinEDist_le_ofReal_diam hK hμ hν hp)
  have hmul_fin : ENNReal.ofReal (D ^ (q - p)) *
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hWp_fin)
  have hpow_real :
      (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ^ q ≤
        D ^ (q - p) * (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p := by
    have hto := ENNReal.toReal_mono hmul_fin (wassersteinEDist_rpow_le_diam_mul_rpow hK hD hμ hν hp
      hpq)
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hD _),
      ← ENNReal.toReal_rpow] at hto
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hpow_real
    (inv_nonneg.mpr hq.le)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hq.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hD _) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul hD, ← Real.rpow_mul ENNReal.toReal_nonneg] at hroot
  rwa [show (q - p) * q⁻¹ = 1 - p / q by field_simp [hq.ne'],
    show p * q⁻¹ = p / q from (div_eq_mul_inv p q).symm] at hroot

end ReverseWasserstein

/-! ### 3. McDiarmid concentration for empirical `W_p^p` -/

section McDiarmidConcentration

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma empiricalMeasureOfFintype_compl_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set X} {y : ι → X} (hy : ∀ j, y j ∈ K) :
    (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) Kᶜ = 0 := by
  let U : Set X := ⋃ j : ι, {y j}
  have hsub : Kᶜ ⊆ Uᶜ := fun _ hu hmem ↦ by
    rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hj; exact hu (hj ▸ hy j)
  refine measure_mono_null hsub ?_
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    show (∑ i : ι, ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (y i)) Uᶜ =
      ∑ i : ι, (((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (y i)) Uᶜ by simp]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hU : MeasurableSet Uᶜ := (MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _).compl
  rw [smul_apply, Measure.dirac_apply' _ hU]
  simp [U]

private lemma wassersteinEDist_rpow_empirical_update_le {N : ℕ} [NeZero N]
    {μ : Measure X} {K : Set X} {D p : ℝ}
    (hK : ∀ u ∈ K, ∀ v ∈ K, dist u v ≤ D) (hD : 0 ≤ D) (hμ : μ Kᶜ = 0) (hp : 0 < p)
    {x : Fin N → X} (hx : ∀ j, x j ∈ K) (i : Fin N) {b : X} (hb : b ∈ K) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype (Function.update x i b) : Measure X) ^ p ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) ^ p +
        ENNReal.ofReal (D ^ p / (N : ℝ)) := by
  have hN : 0 < N := NeZero.pos N
  have hd : Measurable fun z : X × X ↦ edist z.1 z.2 := continuous_edist.measurable
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  let x' : Fin N → X := Function.update x i b
  have hx' : ∀ j, x' j ∈ K := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [x'] using hb
    · simpa [x', Function.update_of_ne hj] using hx j
  let γ : Measure (X × X) := ∑ j : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, x' j)
  have hγ_fin : IsFiniteMeasure γ := ⟨by
    have hval : γ Set.univ = 1 := by
      dsimp only [γ]
      rw [show (∑ j : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, x' j)) Set.univ =
        ∑ j : Fin N, (((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, x' j)) Set.univ by simp]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)
    rw [hval]; exact ENNReal.one_lt_top⟩
  have hγ_fst : γ.fst = (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    dsimp only [γ, Measure.fst]
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
  have hγ_snd : γ.snd = (TauCeti.Probability.empiricalMeasureOfFintype x' : Measure X) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    dsimp only [γ, Measure.snd]
    rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
  let E : Set (X × X) := {w : X × X | edist w.1 w.2 ≠ 0}
  have hE_meas : MeasurableSet E :=
    (isClosed_eq continuous_edist continuous_const).measurableSet.compl
  have hγ_E : γ E ≤ (N : ℝ≥0∞)⁻¹ := by
    dsimp only [γ]
    rw [show (∑ j : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, x' j)) E =
      ∑ j : Fin N, (((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, x' j)) E by simp]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [smul_apply, Measure.dirac_apply' _ hE_meas]
      simp [E, x', Function.update_of_ne hj]) (by simp),
      smul_apply, Measure.dirac_apply' _ hE_meas, smul_eq_mul]
    calc (N : ℝ≥0∞)⁻¹ * E.indicator 1 (x i, x' i) ≤ (N : ℝ≥0∞)⁻¹ * 1 := by
          gcongr; exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
      _ = (N : ℝ≥0∞)⁻¹ := mul_one _
  let S : Set X := (toMeasurable μ Kᶜ)ᶜ
  have hS_meas : MeasurableSet S := (measurableSet_toMeasurable μ Kᶜ).compl
  have hS_sub : S ⊆ K := fun _ hu ↦ by by_contra huK; exact hu (subset_toMeasurable μ Kᶜ huK)
  have hW1 := TauCeti.wassersteinEDist_rpow_eq_transportCost hd hp0 ENNReal.ofReal_ne_top μ
    (TauCeti.Probability.empiricalMeasureOfFintype x' : Measure X)
  have hW2 := TauCeti.wassersteinEDist_rpow_eq_transportCost hd hp0 ENNReal.ofReal_ne_top μ
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)
  rw [ENNReal.toReal_ofReal hp.le] at hW1 hW2
  rw [hW1, hW2, TauCeti.transportCost_def, TauCeti.transportCost_def, ENNReal.iInf_add]
  refine le_iInf fun π ↦ ?_; rw [ENNReal.iInf_add]; refine le_iInf fun hπ ↦ ?_
  obtain ⟨θ, hθπ, hθγ⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π γ
    (hπ.snd_eq.trans hγ_fst.symm)
  let π' : Measure (X × X) := θ.map (Prod.map id Prod.snd)
  have hπ'_coup : TauCeti.IsCoupling π' μ
      (TauCeti.Probability.empiricalMeasureOfFintype x' : Measure X) :=
    ⟨(Measure.fst_map_prodMap_id_snd hθπ).trans hπ.fst_eq,
      (Measure.snd_map_prodMap_id_snd hθγ).trans hγ_snd⟩
  refine (iInf₂_le π' hπ'_coup).trans ?_
  have hm12 : Measurable (Prod.map (id : X → X) (Prod.fst : X × X → X)) :=
    measurable_id.prodMap measurable_fst
  have hm13 : Measurable (Prod.map (id : X → X) (Prod.snd : X × X → X)) :=
    measurable_id.prodMap measurable_snd
  have hθ_fst_S : ∀ᵐ t : X × X × X ∂θ, t.1 ∈ S := by
    rw [ae_iff, show {t : X × X × X | ¬ t.1 ∈ S} = Prod.fst ⁻¹' Sᶜ from rfl,
      ← Measure.fst_apply hS_meas.compl]
    have hfst : θ.fst = μ := by
      rw [← hπ.fst_eq, ← hθπ]; dsimp only [Measure.fst]
      rw [Measure.map_map measurable_fst hm12]; rfl
    rw [hfst]; simp [S, measure_toMeasurable, hμ]
  have hθ_snd_K : ∀ᵐ t : X × X × X ∂θ, t.2.2 ∈ K := by
    have hK' : ∀ᵐ w : X × X ∂γ, w.2 ∈ K := by
      let U : Set (X × X) := ⋃ j : Fin N, {(x j, x' j)}
      have hsub : {w : X × X | ¬ w.2 ∈ K} ⊆ Uᶜ := fun w hw hmem ↦ by
        rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
        rw [Set.mem_singleton_iff] at hj; exact hw (hj ▸ hx' j)
      rw [ae_iff]; refine measure_mono_null hsub ?_
      dsimp only [γ]
      rw [show (∑ j : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, x' j)) Uᶜ =
        ∑ j : Fin N, (((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, x' j)) Uᶜ by simp]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_apply, Measure.dirac_apply' _
        ((MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _).compl),
        Set.indicator_of_notMem (not_not.mpr (Set.mem_iUnion.mpr ⟨j, rfl⟩)), smul_zero]
    rw [← hθγ] at hK'; exact ae_of_ae_map measurable_snd.aemeasurable hK'
  let E₃ : Set (X × X × X) := Prod.snd ⁻¹' E
  have hpt : ∀ᵐ t : X × X × X ∂θ,
      edist t.1 t.2.2 ^ p ≤
        edist t.1 t.2.1 ^ p + E₃.indicator (fun _ ↦ ENNReal.ofReal D ^ p) t := by
    filter_upwards [hθ_fst_S, hθ_snd_K] with t ht1 ht3
    by_cases hzero : edist t.2.1 t.2.2 = 0
    · have heq : edist t.1 t.2.2 = edist t.1 t.2.1 :=
        le_antisymm ((edist_triangle t.1 t.2.1 t.2.2).trans (by simp [hzero]))
          ((edist_triangle t.1 t.2.2 t.2.1).trans (by simp [edist_comm, hzero]))
      rw [heq]; exact le_self_add
    · rw [Set.indicator_of_mem (show t ∈ E₃ from hzero)]
      refine le_add_of_le_right (ENNReal.rpow_le_rpow ?_ hp.le)
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hK t.1 (hS_sub ht1) t.2.2 ht3)
  rw [lintegral_map (hd.pow_const p) hm13, ← hθπ, lintegral_map (hd.pow_const p) hm12]
  have hm_lhs : Measurable fun t : X × X × X ↦ edist t.1 t.2.1 ^ p := (hd.pow_const p).comp hm12
  calc ∫⁻ t, edist t.1 t.2.2 ^ p ∂θ
      ≤ ∫⁻ t, (edist t.1 t.2.1 ^ p + E₃.indicator (fun _ ↦ ENNReal.ofReal D ^ p) t) ∂θ :=
        lintegral_mono_ae hpt
    _ = ∫⁻ t, edist t.1 t.2.1 ^ p ∂θ + ENNReal.ofReal D ^ p * γ E := by
        rw [lintegral_add_left hm_lhs, lintegral_indicator (hE_meas.preimage measurable_snd),
          setLIntegral_const, ← hθγ, Measure.snd_apply hE_meas]
    _ ≤ ∫⁻ t, edist t.1 t.2.1 ^ p ∂θ + ENNReal.ofReal D ^ p * (N : ℝ≥0∞)⁻¹ := by gcongr
    _ = ∫⁻ t, edist t.1 t.2.1 ^ p ∂θ + ENNReal.ofReal (D ^ p / (N : ℝ)) := by
        congr 1; rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hN),
          ENNReal.ofReal_rpow_of_nonneg hD hp.le, ENNReal.ofReal_natCast, div_eq_mul_inv]

private lemma abs_wassersteinEDist_toReal_rpow_empirical_update_le {N : ℕ} [NeZero N]
    {μ : Measure X} [IsProbabilityMeasure μ] {K : Set X} {D p : ℝ}
    (hK : ∀ u ∈ K, ∀ v ∈ K, dist u v ≤ D) (hD : 0 ≤ D) (hμ : μ Kᶜ = 0) (hp : 0 < p)
    {x : Fin N → X} (hx : ∀ j, x j ∈ K) (i : Fin N) {b : X} (hb : b ∈ K) :
    |(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype (Function.update x i b) : Measure X)).toReal
          ^ p -
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal ^ p| ≤
      D ^ p / (N : ℝ) := by
  have hstep : ∀ (y : Fin N → X) (c : X), (∀ j, y j ∈ K) → c ∈ K →
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype (Function.update y i c) : Measure X)).toReal
          ^ p ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X)).toReal ^ p +
        D ^ p / (N : ℝ) := fun y c hy hc ↦ by
    have hfin_p := ENNReal.rpow_ne_top_of_nonneg hp.le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (wassersteinEDist_le_ofReal_diam hK hμ (empiricalMeasureOfFintype_compl_eq_zero hy) hp))
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_p, ENNReal.ofReal_ne_top⟩)
      (wassersteinEDist_rpow_empirical_update_le hK hD hμ hp hy i hc)
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_add hfin_p ENNReal.ofReal_ne_top,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at hto
  have hx' : ∀ j, Function.update x i b j ∈ K := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hb
    · simpa [Function.update_of_ne hj] using hx j
  have h1 := hstep x b hx hb
  have h2 := hstep (Function.update x i b) (x i) hx' (hx i)
  rw [show Function.update (Function.update x i b) i (x i) = x from
    funext fun j ↦ by by_cases hj : j = i <;> simp [hj]] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Sub-Gaussian concentration of empirical `W_p^p`** via McDiarmid's bounded-differences
inequality: if `μ` is a probability measure supported on a set `K` of diameter at most `D ≥ 0` and
`0 < p`, `0 < N`, then the centered random variable
`x ↦ W_p(μ, μ^N(x)) ^ p - 𝔼[W_p(μ, μ^N) ^ p]` is sub-Gaussian under `Measure.pi (fun _ : Fin N ↦ μ)`
with variance proxy `N * ((D ^ p / N).toNNReal / 2) ^ 2`. -/
theorem hasSubgaussianMGF_wassersteinEDist_rpow_empirical {N : ℕ} (hN : 0 < N)
    {μ : Measure X} [IsProbabilityMeasure μ] {K : Set X} {D p : ℝ}
    (hK : ∀ u ∈ K, ∀ v ∈ K, dist u v ≤ D) (hD : 0 ≤ D) (hμ : μ Kᶜ = 0) (hp : 0 < p) :
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let f : (Fin N → X) → ℝ := fun x ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal ^ p
    ProbabilityTheory.HasSubgaussianMGF
      (fun x ↦ f x - ∫ y, f y ∂(Measure.pi fun _ : Fin N ↦ μ))
      ((N : ℝ≥0) * ((D ^ p / (N : ℝ)).toNNReal / 2) ^ 2)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  have : NeZero N := ⟨hN.ne'⟩
  classical
  let P : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ μ
  let f : (Fin N → X) → ℝ := fun x ↦
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal ^ p
  let S : Set X := (toMeasurable μ Kᶜ)ᶜ
  have hS_meas : MeasurableSet S := (measurableSet_toMeasurable μ Kᶜ).compl
  have hS_sub : S ⊆ K := fun _ hu ↦ by by_contra huK; exact hu (subset_toMeasurable μ Kᶜ huK)
  have hS_null : μ Sᶜ = 0 := by simp [S, measure_toMeasurable, hμ]
  obtain ⟨k₀, hk₀⟩ : S.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty, measure_univ] at hS_null
  let clamp : X → X := fun u ↦ if u ∈ S then u else k₀
  have hclamp_meas : Measurable clamp := Measurable.ite hS_meas measurable_id measurable_const
  have hclamp_mem : ∀ u, clamp u ∈ S := fun u ↦ by dsimp only [clamp]; split_ifs <;> assumption
  let g : (Fin N → X) → ℝ := fun x ↦ f (fun j ↦ clamp (x j))
  have hg_meas : Measurable g :=
    ((measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype (ENNReal.ofReal p) μ).pow_const
      p).comp (measurable_pi_iff.mpr fun j ↦ hclamp_meas.comp (measurable_pi_apply j))
  have hg_osc : ∀ (x : Fin N → X) (i : Fin N) (b : X),
      |g (Function.update x i b) - g x| ≤ D ^ p / (N : ℝ) := fun x i b ↦ by
    dsimp only [g, f]
    rw [show (fun j ↦ clamp (Function.update x i b j)) =
      Function.update (fun j ↦ clamp (x j)) i (clamp b) from
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]]
    exact abs_wassersteinEDist_toReal_rpow_empirical_update_le hK hD hμ hp
      (fun j ↦ hS_sub (hclamp_mem (x j))) i (hS_sub (hclamp_mem b))
  have hsubg := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
    (fun _ : Fin N ↦ μ) g hg_meas (D ^ p / (N : ℝ)) hg_osc
  have hae_fg : g =ᵐ[P] f := by
    have hcoord : ∀ j : Fin N, ∀ᵐ x ∂P, x j ∈ S := fun j ↦ by
      have hmap : P.map (Function.eval j) = μ := (MeasureTheory.measurePreserving_eval _ j).map_eq
      rw [ae_iff, show {x : Fin N → X | ¬ x j ∈ S} = Function.eval j ⁻¹' Sᶜ from rfl,
        ← Measure.map_apply (measurable_pi_apply j) hS_meas.compl, hmap, hS_null]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    simp only [g, show (fun j ↦ clamp (x j)) = x from funext fun j ↦ by simp [clamp, hx j]]
  have hint_eq : ∫ y, g y ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∫ y, f y ∂(Measure.pi fun _ : Fin N ↦ μ) := integral_congr_ae hae_fg
  exact hsubg.congr (hae_fg.mono fun x hx ↦ by dsimp only [f] at hx hint_eq ⊢; rw [hx, hint_eq])

/-- **McDiarmid exponential tail for empirical `W_p^p`** (Weed--Bach, Proposition 20): if `μ` is a
probability measure supported on a set `K` of diameter at most `D > 0`, `0 < p`, `0 < N`, and
`0 ≤ t`, then
`ℙ[W_p(μ, μ^N) ^ p ≥ 𝔼[W_p(μ, μ^N) ^ p] + D ^ p * t] ≤ exp (-2 * N * t ^ 2)`. -/
theorem measureReal_wassersteinEDist_rpow_sub_integral_ge_le {N : ℕ} (hN : 0 < N)
    {μ : Measure X} [IsProbabilityMeasure μ] {K : Set X} {D p t : ℝ}
    (hK : ∀ u ∈ K, ∀ v ∈ K, dist u v ≤ D) (hD : 0 < D) (hμ : μ Kᶜ = 0)
    (hp : 0 < p) (ht : 0 ≤ t) :
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let f : (Fin N → X) → ℝ := fun x ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal ^ p
    (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → X | ∫ y, f y ∂(Measure.pi fun _ : Fin N ↦ μ) + D ^ p * t ≤ f x} ≤
      Real.exp (-2 * (N : ℝ) * t ^ 2) := by
  dsimp only
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have htail := (hasSubgaussianMGF_wassersteinEDist_rpow_empirical hN hK hD.le hμ hp).measure_ge_le
    (mul_nonneg (Real.rpow_nonneg hD.le p) ht)
  have hset : ∀ a b c : ℝ, a + b ≤ c ↔ b ≤ c - a := fun _ _ _ ↦ by
    constructor <;> intro <;> linarith
  simp_rw [hset]
  refine htail.trans_eq (congrArg Real.exp ?_)
  have hDp_pos : 0 < D ^ p := Real.rpow_pos_of_pos hD p
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcoe : ((((N : ℝ≥0) * ((D ^ p / (N : ℝ)).toNNReal / 2) ^ 2 : ℝ≥0) : ℝ)) =
      (D ^ p) ^ 2 / (4 * (N : ℝ)) := by
    push_cast; rw [Real.coe_toNNReal _ (div_nonneg hDp_pos.le hN_pos.le)]
    field_simp [hN_pos.ne']; ring
  rw [hcoe]; field_simp [hDp_pos.ne', hN_pos.ne']; ring

end McDiarmidConcentration

/-! ### 4. Multiscale dyadic empirical Wasserstein rate -/

section MultiscaleEmpiricalRate

private lemma empiricalMeasureOfFintype_toReal_eq {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [Nonempty ι] {S : Set X} (hS : MeasurableSet S) (x : ι → X) :
    ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) S).toReal =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator (1 : X → ℝ) (x j) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hS, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ ↦ by by_cases h : x j ∈ S <;> simp [h])]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases h : x j ∈ S <;> simp [h]

private lemma integrable_abs_empirical_sub_measureReal {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    {S : Set X} (hS : MeasurableSet S) :
    Integrable (fun x : ι → X ↦
      |((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) S).toReal - (μ S).toReal|)
      (Measure.pi fun _ : ι ↦ μ) := by
  have hmeas : Measurable fun x : ι → X ↦
      ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) S).toReal := by
    simp_rw [empiricalMeasureOfFintype_toReal_eq hS]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_const.indicator hS).comp (measurable_pi_apply j)).const_mul _
  refine (integrable_const (2 : ℝ)).mono'
    (continuous_abs.measurable.comp (hmeas.sub measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  have hle1 : ∀ (ν : Measure X) [IsProbabilityMeasure ν], (ν S).toReal ≤ 1 := fun ν _ ↦
    (ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ S)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
  constructor <;> linarith [hle1 μ,
    hle1 (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X),
    ENNReal.toReal_nonneg (a := μ S),
    ENNReal.toReal_nonneg (a := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) S)]

private lemma integral_abs_empiricalFreq_sub_measureReal_le_sqrt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set X} (hS : MeasurableSet S) :
    ∫ x : ι → X, |((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) S).toReal -
        (μ S).toReal| ∂(Measure.pi fun _ : ι ↦ μ) ≤
      Real.sqrt ((μ S).toReal) / Real.sqrt (Fintype.card ι : ℝ) := by
  classical
  let P : Measure (ι → X) := Measure.pi fun _ : ι ↦ μ
  let p : ℝ := (μ S).toReal
  let f : X → ℝ := fun y ↦ S.indicator (1 : X → ℝ) y - p
  have hp1 : p ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (subset_univ S)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
  have hf_meas : Measurable f := (measurable_const.indicator hS).sub measurable_const
  have hf_bound : ∀ y, |f y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ S
    · simp only [f, indicator_of_mem hy, Pi.one_apply, abs_le]
      constructor <;> linarith [ENNReal.toReal_nonneg (a := μ S)]
    · simpa only [f, indicator_of_notMem hy, zero_sub, abs_neg,
        abs_of_nonneg (show 0 ≤ p from ENNReal.toReal_nonneg)] using hp1
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bound y)
  have hf_sq_int : Integrable (fun y ↦ f y ^ 2) μ :=
    (integrable_const (1 : ℝ)).mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf_bound y) 2)
  have hind_int : Integrable (S.indicator (1 : X → ℝ)) μ :=
    (integrable_indicator_iff hS).2 (integrableOn_const (hs := measure_ne_top μ S))
  have hf_mean : ∫ y, f y ∂μ = 0 := by
    rw [integral_sub hind_int (integrable_const p), integral_indicator_one hS, integral_const]
    simp [Measure.real_def, p]
  have hf_var_le : ∫ y, f y ^ 2 ∂μ ≤ p := by
    simp_rw [show ∀ y, f y ^ 2 = (1 - 2 * p) * S.indicator 1 y + p ^ 2 from fun y ↦ by
      by_cases hy : y ∈ S
      · simp [f, hy]; ring
      · simp [f, hy]]
    rw [integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one hS, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    dsimp only [p]; nlinarith [sq_nonneg (μ S).toReal]
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let g : (ι → X) → ℝ := fun x ↦ n⁻¹ * ∑ j : ι, f (x j)
  simp_rw [show ∀ x : ι → X,
      ((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) S).toReal - (μ S).toReal =
        g x from fun x ↦ by
    rw [empiricalMeasureOfFintype_toReal_eq hS]
    simp only [g, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, n, p]
    rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]]
  have hg_int : Integrable g P :=
    (integrable_finsetSum _ fun j _ ↦ integrable_comp_eval hf_int).const_mul _
  have hprod_int : ∀ j k : ι, Integrable (fun x : ι → X ↦ f (x j) * f (x k)) P := fun j k ↦
    (integrable_const (1 : ℝ)).mono' (((hf_meas.comp (measurable_pi_apply j)).mul
      (hf_meas.comp (measurable_pi_apply k))).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [mul_one] using mul_le_mul (hf_bound (x j)) (hf_bound (x k))
          (abs_nonneg _) zero_le_one)
  have hg_sq_eq : ∀ x : ι → X, g x ^ 2 = n⁻¹ ^ 2 * ∑ j : ι, ∑ k : ι, f (x j) * f (x k) :=
    fun x ↦ by
      dsimp only [g]; rw [mul_pow, sq, sq]; congr 1; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  have hg_sq_int : Integrable (fun x : ι → X ↦ g x ^ 2) P := by
    simp_rw [hg_sq_eq]
    exact (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k).const_mul _
  have hcross : ∀ j k : ι, j ≠ k → ∫ x : ι → X, f (x j) * f (x k) ∂P = 0 := fun j k hjk ↦ by
    let h : ι → X → ℝ := fun i y ↦ if i = j then f y else if i = k then f y else 1
    have hpt : ∀ x : ι → X, f (x j) * f (x k) = ∏ i : ι, h i (x i) := fun x ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _
          (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩),
        Finset.prod_eq_one fun i hi ↦ by
          simp [h, (Finset.mem_erase.1 hi).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1]]
      simp [h, hjk.symm]
    simp_rw [hpt, P, integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h, hf_mean])
  have hg_var : ∫ x : ι → X, g x ^ 2 ∂P ≤ n⁻¹ * p := by
    simp_rw [hg_sq_eq]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k]
    have hsum : ∑ j : ι, ∫ x : ι → X, ∑ k : ι, f (x j) * f (x k) ∂P =
        ∑ _j : ι, ∫ y, f y ^ 2 ∂μ := Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_finsetSum _ fun k _ ↦ hprod_int j k,
        Finset.sum_eq_single j (fun k _ hkj ↦ hcross j k hkj.symm) (by simp)]
      simp_rw [← sq]; exact integral_comp_eval (μ := fun _ : ι ↦ μ) hf_sq_int.aestronglyMeasurable
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      show n⁻¹ ^ 2 * n = n⁻¹ by rw [sq, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]]
    exact mul_le_mul_of_nonneg_left hf_var_le (inv_nonneg.2 hn_pos.le)
  have hcs : ∫ x : ι → X, |g x| ∂P ≤ Real.sqrt (∫ x : ι → X, g x ^ 2 ∂P) := by
    have hmem : MemLp (fun x ↦ |g x|) (ENNReal.ofReal 2) P := by
      rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
        memLp_two_iff_integrable_sq hg_int.abs.aestronglyMeasurable]; simpa [sq_abs] using hg_sq_int
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ zero_le_one)
      (ae_of_all _ fun x ↦ abs_nonneg (g x)) (memLp_const (1 : ℝ)) hmem
    have hnorm : (∫ x, |g x| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ x, g x ^ 2 ∂P) := by
      rw [Real.sqrt_eq_rpow]; congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp only [one_mul, Real.one_rpow, integral_const, probReal_univ, one_smul] at hholder
    rwa [hnorm] at hholder
  refine hcs.trans ((Real.sqrt_le_sqrt hg_var).trans_eq ?_)
  rw [Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv, inv_mul_eq_div]

/-- **Cauchy--Schwarz binomial `L¹` partition bound**: for any finite pairwise disjoint family of
measurable sets `Q : κ → Set X` and probability measure `μ`, the expected `ℓ¹` mass discrepancy of
the empirical measure under `Measure.pi (fun _ : ι ↦ μ)` is at most
`√(card κ) / √(card ι)`. -/
theorem integral_sum_abs_empiricalFreq_sub_measureReal_le_sqrt_div
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {Q : κ → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i))
    (hQ_disj : Pairwise (Disjoint on Q)) :
    ∫ x : ι → X,
        ∑ i : κ,
          |((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) (Q i)).toReal -
            (μ (Q i)).toReal|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      Real.sqrt (Fintype.card κ : ℝ) / Real.sqrt (Fintype.card ι : ℝ) := by
  let P : Measure (ι → X) := Measure.pi fun _ : ι ↦ μ
  rw [integral_finsetSum _ fun i _ ↦ integrable_abs_empirical_sub_measureReal μ (hQ_meas i)]
  have hsum_le : ∑ i : κ, ∫ x : ι → X,
      |((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) (Q i)).toReal -
        (μ (Q i)).toReal| ∂P ≤
      (∑ i : κ, Real.sqrt ((μ (Q i)).toReal)) / Real.sqrt (Fintype.card ι : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦
      integral_abs_empiricalFreq_sub_measureReal_le_sqrt μ (hQ_meas i)
  refine hsum_le.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun _ ↦ (1 : ℝ))
    (fun i ↦ Real.sqrt ((μ (Q i)).toReal))
  have hsum_mu : ∑ i : κ, (μ (Q i)).toReal ≤ 1 := by
    have hdisj : μ (⋃ i : κ, Q i) = ∑ i : κ, μ (Q i) := by
      rw [measure_iUnion hQ_disj hQ_meas, tsum_fintype]
    have hle : (∑ i : κ, μ (Q i)) ≤ 1 :=
      hdisj.symm.trans_le ((measure_mono (subset_univ _)).trans_eq measure_univ)
    have hto := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rwa [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ (Q i)), ENNReal.toReal_one] at hto
  rw [Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (ENNReal.toReal_nonneg (a := μ (Q i)))] at hcs
  exact Real.le_sqrt_of_sq_le (by
    simpa [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      hcs.trans (mul_le_mul_of_nonneg_left hsum_mu (by positivity)))

private lemma wassersteinEDist_map_subtype_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (α β : Measure S) :
    TauCeti.wassersteinEDist p (α.map Subtype.val) (β.map Subtype.val) ≤
      TauCeti.wassersteinEDist p α β := by
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  have hf_emb : MeasurableEmbedding (Prod.map (Subtype.val : S → X) Subtype.val) :=
    (MeasurableEmbedding.subtypeVal hS).prodMap (MeasurableEmbedding.subtypeVal hS)
  have hπ'_coup : TauCeti.IsCoupling (π.map (Prod.map Subtype.val Subtype.val))
      (α.map Subtype.val) (β.map Subtype.val) := ⟨by
    dsimp only [Measure.fst]
    rw [Measure.map_map measurable_fst hf_emb.measurable]
    exact (Measure.map_map measurable_subtypeVal measurable_fst).symm.trans
      (congrArg (Measure.map Subtype.val) hπ.fst_eq), by
    dsimp only [Measure.snd]
    rw [Measure.map_map measurable_snd hf_emb.measurable]
    exact (Measure.map_map measurable_subtypeVal measurable_snd).symm.trans
      (congrArg (Measure.map Subtype.val) hπ.snd_eq)⟩
  refine (TauCeti.wassersteinEDist_le hπ'_coup p).trans ?_
  rw [eLpNorm_map_measure hd.aestronglyMeasurable hf_emb.measurable.aemeasurable]; rfl

private def treeAnc {m : ℕ → ℕ} (par : ∀ k, Fin (m (k + 1)) → Fin (m k)) :
    ∀ (k d : ℕ), Fin (m (k + d)) → Fin (m k)
  | _, 0, i => i
  | k, d + 1, i => treeAnc par k d (par (k + d) i)

private lemma treeAnc_succ_left {m : ℕ → ℕ} (par : ∀ k, Fin (m (k + 1)) → Fin (m k))
    (k d : ℕ) (i : Fin (m (k + (d + 1)))) :
    treeAnc par k (d + 1) i =
      par k (treeAnc par (k + 1) d (Fin.cast (congrArg m (by omega)) i)) := by
  induction d generalizing k with
  | zero => simp only [treeAnc]; congr 1
  | succ d ih =>
      conv_lhs => rw [treeAnc]
      rw [ih k (par (k + (d + 1)) i)]
      conv_rhs => rw [treeAnc]
      congr 1
      have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (x : Fin (m (n₁ + 1))),
          Fin.cast (congrArg m h) (par n₁ x) =
            par n₂ (Fin.cast (congrArg m (congrArg (· + 1) h)) x) := by rintro _ _ rfl _; rfl
      have h1 := hcast (k + (d + 1)) (k + 1 + d) (by omega) i
      have h2 : Fin.cast (congrArg m (congrArg (· + 1) (show k + (d + 1) = k + 1 + d by omega))) i =
          Fin.cast (congrArg m (by omega)) i := Fin.ext rfl
      rw [h2] at h1
      exact congrArg (treeAnc par (k + 1) d) h1

private lemma exists_multiscalePartition_of_covering {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [Nonempty Y]
    {D A s : ℝ} (hD : 0 < D) (hA : 0 < A) (hdiam : ∀ y₁ y₂ : Y, dist y₁ y₂ ≤ D)
    (hcov : ∀ ε ∈ Set.Ioc (0 : ℝ) D,
      (Metric.coveringNumber (ε / 2).toNNReal (Set.univ : Set Y) : ℝ≥0∞) ≤
        ENNReal.ofReal (A * ε ^ (-s)))
    (L : ℕ) :
    ∃ (m : ℕ → ℕ) (Q : ∀ k, Fin (m k) → Set Y),
      IsMultiscalePartition L (fun k ↦ Fin (m k)) Q (fun k ↦ 2 * D * (1 / 2 : ℝ) ^ k) ∧
      ∀ k ∈ Finset.Icc 1 L, (m k : ℝ) ≤ A * (D * (1 / 2 : ℝ) ^ k) ^ (-s) := by
  classical
  have hlevel : ∀ k : ℕ, ∃ (n : ℕ) (c : Fin n → Y),
      (k = 0 → n = 1) ∧ (1 ≤ k → (n : ℝ) ≤ A * (D * (1 / 2 : ℝ) ^ k) ^ (-s)) ∧
      (∀ y : Y, ∃ i : Fin n,
        dist y (c i) ≤ (D / 2) * (1 / 2 : ℝ) ^ k ∨ (k = 0 ∧ dist y (c i) ≤ D)) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, fun _ ↦ Classical.arbitrary Y, fun _ ↦ rfl,
        fun h ↦ (Nat.not_succ_le_zero 0 h).elim, fun y ↦ ⟨0, Or.inr ⟨rfl, hdiam y _⟩⟩⟩
    · let ε : ℝ := D * (1 / 2 : ℝ) ^ k
      have hε_pos : 0 < ε := mul_pos hD (pow_pos (by norm_num) k)
      have hε_le : ε ≤ D := (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by norm_num) (by norm_num)) hD.le).trans_eq (mul_one D)
      have hcov_k := hcov ε ⟨hε_pos, hε_le⟩
      have hne_top : Metric.coveringNumber (ε / 2).toNNReal (Set.univ : Set Y) ≠ ⊤ := fun htop ↦ by
        rw [htop, ENat.toENNReal_top] at hcov_k
        exact ENNReal.ofReal_ne_top (top_le_iff.mp hcov_k)
      obtain ⟨F, _, hF_fin, hF_cov, hF_card⟩ := Metric.exists_set_encard_eq_coveringNumber hne_top
      let n : ℕ := hF_fin.toFinset.card
      let e : Fin n ≃ hF_fin.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
      let c : Fin n → Y := fun i ↦ (e i).val
      have hn_le : (n : ℝ) ≤ A * ε ^ (-s) := by
        have hF_enc : (n : ℝ≥0∞) ≤ ENNReal.ofReal (A * ε ^ (-s)) := by
          rw [← ENat.toENNReal_coe, hF_fin.encard_eq_coe_toFinset_card.symm, hF_card]; exact hcov_k
        rw [← ENNReal.ofReal_natCast] at hF_enc
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hF_enc
      refine ⟨n, c, fun h ↦ (hk0 h).elim, fun _ ↦ hn_le, fun y ↦ ?_⟩
      rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hF_cov
      rcases Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ y)) with ⟨z, hzF, hyz⟩
      refine ⟨e.symm ⟨z, hF_fin.mem_toFinset.mpr hzF⟩, Or.inl ?_⟩
      simp only [c, Equiv.apply_symm_apply]
      rw [Metric.mem_closedEBall, edist_dist] at hyz
      exact ((ENNReal.ofReal_le_ofReal_iff (half_pos hε_pos).le).mp hyz).trans_eq
        (by dsimp [ε]; ring)
  choose m c hm0 hm_le hc_cov using hlevel
  let B : Fin (m L) → Set Y := fun i ↦
    if L = 0 then Set.univ else Metric.closedBall (c L i) ((D / 2) * (1 / 2 : ℝ) ^ L)
  let V : Fin (m L) → Set Y := fun i ↦ B i \ ⋃ (j : Fin (m L)) (_ : j < i), B j
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    dsimp only [B]; split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  have hV_meas : ∀ i, MeasurableSet (V i) := fun i ↦
    (hB_meas i).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hB_meas j)
  have hV_disj : Pairwise (Disjoint on V) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hyj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hyi.1⟩)
    · exact hyi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hyj.1⟩)
  have hV_cover : (⋃ i : Fin (m L), V i) = Set.univ := by
    ext y; refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    have hex : ∃ n : ℕ, ∃ h : n < m L, y ∈ B ⟨n, h⟩ := by
      obtain ⟨i, hi⟩ := hc_cov L y; refine ⟨i.val, i.isLt, ?_⟩
      dsimp only [B]; split_ifs with hL0
      · exact Set.mem_univ y
      · rcases hi with hdist | ⟨h0, _⟩
        · exact hdist
        · exact (hL0 h0).elim
    obtain ⟨hn₀, hyB⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, hn₀⟩, hyB, fun hmem ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨j, hj_lt, hyBj⟩
    exact Nat.find_min hex hj_lt ⟨j.isLt, hyBj⟩
  have hpar : ∀ k : ℕ, ∃ p : Fin (m (k + 1)) → Fin (m k), ∀ i : Fin (m (k + 1)),
      dist (c (k + 1) i) (c k (p i)) ≤ (D / 2) * (1 / 2 : ℝ) ^ k ∨
        (k = 0 ∧ dist (c (k + 1) i) (c k (p i)) ≤ D) := fun k ↦ by
    choose p hp using fun i : Fin (m (k + 1)) ↦ hc_cov k (c (k + 1) i); exact ⟨p, hp⟩
  choose par hpar_dist using hpar
  let anc : ∀ k : ℕ, k ≤ L → Fin (m L) → Fin (m k) := fun k hk i ↦
    treeAnc par k (L - k) (Fin.cast (congrArg m (Nat.add_sub_of_le hk).symm) i)
  have hanc_step : ∀ (k : ℕ) (hk : k < L) (i : Fin (m L)),
      anc k hk.le i = par k (anc (k + 1) hk i) := fun k hk i ↦ by
    dsimp only [anc]
    have hsub : L - k = (L - (k + 1)) + 1 := by omega
    have heq : treeAnc par k (L - k) (Fin.cast (congrArg m (Nat.add_sub_of_le hk.le).symm) i) =
        treeAnc par k ((L - (k + 1)) + 1) (Fin.cast (congrArg m (by omega)) i) := by
      generalize_proofs h1 h2; revert h1 h2; rw [hsub]; intro _ _; rfl
    rw [heq, treeAnc_succ_left]; congr 2
  let Q : ∀ k, Fin (m k) → Set Y := fun k u ↦
    if hk : k ≤ L then ⋃ (i : Fin (m L)) (_ : anc k hk i = u), V i else ∅
  have hQ_eq : ∀ {k : ℕ} (hk : k ≤ L) (u : Fin (m k)),
      Q k u = ⋃ (i : Fin (m L)) (_ : anc k hk i = u), V i := fun hk u ↦ by
    simp only [Q, hk, ↓reduceDIte]
  have hQ_meas : ∀ k ≤ L, ∀ u, MeasurableSet (Q k u) := fun k hk u ↦ by
    rw [hQ_eq hk]; exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hV_meas i
  have hQ_disj : ∀ k ≤ L, Pairwise (Disjoint on Q k) := fun k hk u v huv ↦ by
    rw [Function.onFun, hQ_eq hk, hQ_eq hk, Set.disjoint_left]
    intro y hyu hyv; simp only [Set.mem_iUnion, exists_prop] at hyu hyv
    obtain ⟨i, rfl, hyi⟩ := hyu; obtain ⟨j, hjv, hyj⟩ := hyv
    have hij : i = j := by by_contra hne; exact (hV_disj hne).notMem_of_mem_left hyi hyj
    subst hij; exact huv hjv
  have hQ_cover : ∀ k ≤ L, (⋃ u : Fin (m k), Q k u) = Set.univ := fun k hk ↦ by
    ext y; refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    rcases Set.mem_iUnion.mp (hV_cover ▸ Set.mem_univ y) with ⟨i, hyi⟩
    refine Set.mem_iUnion.mpr ⟨anc k hk i, ?_⟩
    rw [hQ_eq hk]; simp only [Set.mem_iUnion, exists_prop]; exact ⟨i, rfl, hyi⟩
  have hzero_unique : Nonempty (Unique (Fin (m 0))) := by rw [hm0 0 rfl]; exact ⟨inferInstance⟩
  have hnested : ∀ k < L, ∀ (i : Fin (m (k + 1))) (j : Fin (m k)),
      Q (k + 1) i ⊆ Q k j ∨ Disjoint (Q (k + 1) i) (Q k j) := fun k hk i j ↦ by
    rw [hQ_eq hk, hQ_eq hk.le]
    by_cases hpar_eq : par k i = j
    · left; intro y hy; simp only [Set.mem_iUnion, exists_prop] at hy ⊢
      obtain ⟨l, hl, hyl⟩ := hy; exact ⟨l, by rw [hanc_step k hk l, hl, hpar_eq], hyl⟩
    · right; rw [Set.disjoint_left]; intro y hyi hyj
      simp only [Set.mem_iUnion, exists_prop] at hyi hyj
      obtain ⟨l₁, hl₁, hyl₁⟩ := hyi; obtain ⟨l₂, hl₂, hyl₂⟩ := hyj
      have hll : l₁ = l₂ := by by_contra hne; exact (hV_disj hne).notMem_of_mem_left hyl₁ hyl₂
      subst hll; rw [hanc_step k hk l₁, hl₁] at hl₂; exact hpar_eq hl₂
  have hdist_tree : ∀ (d k : ℕ), 1 ≤ k → ∀ l : Fin (m (k + d)),
      dist (c (k + d) l) (c k (treeAnc par k d l)) ≤
        D * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + d)) := fun d ↦ by
    induction d with
    | zero => intro k _ l; simp [treeAnc]
    | succ d ih =>
        intro k hk1 l; simp only [treeAnc]
        have hpd : dist (c (k + d + 1) l) (c (k + d) (par (k + d) l)) ≤
            (D / 2) * (1 / 2 : ℝ) ^ (k + d) := by
          rcases hpar_dist (k + d) l with h | ⟨h0, _⟩
          · exact h
          · omega
        calc
          dist (c (k + (d + 1)) l) (c k (treeAnc par k d (par (k + d) l)))
              ≤ dist (c (k + d + 1) l) (c (k + d) (par (k + d) l)) +
                dist (c (k + d) (par (k + d) l)) (c k (treeAnc par k d (par (k + d) l))) :=
                dist_triangle _ _ _
          _ ≤ (D / 2) * (1 / 2 : ℝ) ^ (k + d) + D * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + d)) :=
                add_le_add hpd (ih k hk1 (par (k + d) l))
          _ = D * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + (d + 1))) := by
                rw [← Nat.add_assoc, pow_succ]; ring
  have hdiam_Q : ∀ k ≤ L, ∀ u : Fin (m k),
      Metric.ediam (Q k u) ≤ ENNReal.ofReal (2 * D * (1 / 2 : ℝ) ^ k) := fun k hk u ↦ by
    refine Metric.ediam_le_of_forall_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0; exact (hdiam y₁ y₂).trans (by simp; linarith)
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hL0 : L ≠ 0 := by omega
      rw [hQ_eq hk] at hy₁ hy₂; simp only [Set.mem_iUnion, exists_prop] at hy₁ hy₂
      obtain ⟨l₁, hl₁, hyl₁⟩ := hy₁; obtain ⟨l₂, hl₂, hyl₂⟩ := hy₂
      have hto_center : ∀ (y : Y) (l : Fin (m L)), anc k hk l = u → y ∈ V l →
          dist y (c k u) ≤ D * (1 / 2 : ℝ) ^ k := fun y l hlu hyl ↦ by
        have hleaf : dist y (c L l) ≤ (D / 2) * (1 / 2 : ℝ) ^ L := by
          have hb := hyl.1; simp only [B, hL0, ↓reduceIte] at hb; exact hb
        let l' : Fin (m (k + (L - k))) := Fin.cast (congrArg m (Nat.add_sub_of_le hk).symm) l
        have hpath := hdist_tree (L - k) k hk1 l'
        have hcL : c (k + (L - k)) l' = c L l := by
          have : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (i : Fin (m n₂)),
              c n₁ (Fin.cast (congrArg m h.symm) i) = c n₂ i := by rintro _ _ rfl _; rfl
          exact this (k + (L - k)) L (Nat.add_sub_of_le hk) l
        rw [hcL, show treeAnc par k (L - k) l' = u from hlu, Nat.add_sub_of_le hk] at hpath
        have hhalf : 0 ≤ D * (1 / 2 : ℝ) ^ L := by positivity
        calc
          dist y (c k u) ≤ dist y (c L l) + dist (c L l) (c k u) := dist_triangle _ _ _
          _ ≤ (D / 2) * (1 / 2 : ℝ) ^ L + D * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ L) :=
                add_le_add hleaf hpath
          _ ≤ D * (1 / 2 : ℝ) ^ k := by linarith
      calc
        dist y₁ y₂ ≤ dist y₁ (c k u) + dist (c k u) y₂ := dist_triangle _ _ _
        _ = dist y₁ (c k u) + dist y₂ (c k u) := by rw [dist_comm (c k u) y₂]
        _ ≤ D * (1 / 2 : ℝ) ^ k + D * (1 / 2 : ℝ) ^ k :=
              add_le_add (hto_center y₁ l₁ hl₁ hyl₁) (hto_center y₂ l₂ hl₂ hyl₂)
        _ = 2 * D * (1 / 2 : ℝ) ^ k := by ring
  exact ⟨m, Q, ⟨hQ_meas, hQ_disj, hQ_cover, hzero_unique,
    fun k _ ↦ by positivity, hdiam_Q, hnested⟩, fun k hk ↦ hm_le k (Finset.mem_Icc.mp hk).1⟩

/-- **Multiscale empirical `W_p^p` convergence rate** (Boissard--Le Gouic 2014 / Weed--Bach 2019):
if `μ` is a probability measure on a Polish space supported on a set `K` of diameter at most
`D > 0`, `0 < p`, `2 * p < s`, and `measureMinkowskiDim μ < ENNReal.ofReal s`, then there exists
`C > 0` such that for all `N > 0`,
`𝔼[W_p(μ, μ^N) ^ p] ≤ C * D ^ p * N ^ (-(p / s))`. -/
theorem exists_const_integral_wassersteinEDist_rpow_empiricalMeasureOfFintype_le
    {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {D p s : ℝ} (hK : ∀ u ∈ K, ∀ v ∈ K, dist u v ≤ D) (hD : 0 < D)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0)
    (hp : 0 < p) (hps : 2 * p < s) (hdim : measureMinkowskiDim μ < ENNReal.ofReal s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N),
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      ∫ x : Fin N → X,
          (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal ^ p
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * D ^ p * (N : ℝ) ^ (-(p / s)) := by
  have hs : 0 < s := by linarith
  rw [measureMinkowskiDim_def] at hdim
  simp only [iInf_lt_iff, exists_prop] at hdim
  obtain ⟨C₀, hC₀_null, hC₀_lt⟩ := hdim
  let C₁ : Set X := closure (C₀ ∩ K)
  have hC₁_meas : MeasurableSet C₁ := isClosed_closure.measurableSet
  have hC₁_null : μ C₁ᶜ = 0 := measure_mono_null (fun x hx ↦ by
    by_contra h
    exact hx (subset_closure ⟨not_not.mp fun hc ↦ h (Or.inl hc),
      not_not.mp fun hk ↦ h (Or.inr hk)⟩)) (measure_union_null hC₀_null hμ)
  have hC₁_diam : ∀ u ∈ C₁, ∀ v ∈ C₁, dist u v ≤ D := fun u hu v hv ↦ by
    have hsub : (C₀ ∩ K) ×ˢ (C₀ ∩ K) ⊆ {w : X × X | dist w.1 w.2 ≤ D} :=
      fun w hw ↦ hK w.1 hw.1.2 w.2 hw.2.2
    exact (isClosed_le continuous_dist continuous_const).closure_subset_iff.mpr hsub
      (by rw [closure_prod_eq]; exact Set.mk_mem_prod hu hv)
  have hC₁_lt : Metric.upperBoxDim C₁ < ENNReal.ofReal s :=
    (Metric.upperBoxDim_closure _).trans_lt
      ((Metric.upperBoxDim_mono Set.inter_subset_left).trans_lt hC₀_lt)
  obtain ⟨_, A₁, hA₁_pos, hC₁_cov⟩ := exists_coveringNumber_le_of_upperBoxDim_lt hs hC₁_lt
  let Y : Type _ := C₁
  have hY_nonempty : Nonempty Y := by
    by_contra hempty
    have hC₁_empty : C₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ ↦ hempty ⟨⟨x, hx⟩⟩
    simp [hC₁_empty, measure_univ] at hC₁_null
  let μY : Measure Y := μ.comap Subtype.val
  have hval_emb : MeasurableEmbedding (Subtype.val : Y → X) :=
    MeasurableEmbedding.subtypeVal hC₁_meas
  have hμY_prob : IsProbabilityMeasure μY := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hval_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      show Subtype.val '' (Set.univ : Set Y) = C₁ by simp]
    have hadd := measure_add_measure_compl hC₁_meas (μ := μ)
    rw [hC₁_null, add_zero, measure_univ] at hadd; exact hadd⟩
  have hμY_map : μY.map Subtype.val = μ := by
    ext t ht
    rw [Measure.map_apply hval_emb.measurable ht,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hval_emb.measurableSet_image.mpr hs) _ (ht.preimage hval_emb.measurable),
      Subtype.image_preimage_coe C₁ t, Set.inter_comm]
    have hadd := measure_inter_add_sdiff t hC₁_meas (μ := μ)
    rw [measure_mono_null (Set.sdiff_subset_compl t C₁) hC₁_null, add_zero] at hadd; exact hadd
  have hY_cov : ∀ ε ∈ Set.Ioc (0 : ℝ) D,
      (Metric.coveringNumber (ε / 2).toNNReal (Set.univ : Set Y) : ℝ≥0∞) ≤
        ENNReal.ofReal (A₁ * ε ^ (-s)) := fun ε hε ↦ by
    have hisom := Isometry.coveringNumber_image' (ε := (ε / 2).toNNReal)
      (A := (Set.univ : Set Y)) isometry_subtypeVal Subtype.val_injective.injOn
    rw [← hisom, show Subtype.val '' (Set.univ : Set Y) = C₁ by simp]; exact hC₁_cov ε hε
  let r : ℝ := (2 : ℝ) ^ (s / 2 - p)
  have hr_gt_one : 1 < r := Real.one_lt_rpow one_lt_two (by linarith)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let C : ℝ := (4 : ℝ) ^ p + 2⁻¹ * (4 : ℝ) ^ p * Real.sqrt (A₁ * D ^ (-s)) * (r / (r - 1))
  have hC_pos : 0 < C := by
    have : 0 < (4 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have : 0 ≤ r / (r - 1) := div_nonneg hr_pos.le (sub_nonneg.mpr hr_gt_one.le)
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  dsimp only; have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let L : ℕ := Nat.floor (Real.log (N : ℝ) / (s * Real.log 2))
  have hslog2 : 0 < s * Real.log 2 := mul_pos hs (Real.log_pos one_lt_two)
  have h2Ls_le : (2 : ℝ) ^ ((L : ℝ) * s) ≤ (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hN)) hslog2.le)) hslog2.le
    rw [div_mul_cancel₀ _ hslog2.ne'] at hmul
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hN_pos, Real.exp_le_exp]; linarith
  have hN_lt_2L1s : (N : ℝ) < (2 : ℝ) ^ (((L : ℝ) + 1) * s) := by
    have hmul := mul_lt_mul_of_pos_right
      (Nat.lt_floor_add_one (Real.log (N : ℝ) / (s * Real.log 2))) hslog2
    rw [div_mul_cancel₀ _ hslog2.ne'] at hmul
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hN_pos, Real.exp_lt_exp]; linarith
  obtain ⟨m, Q, hP, hm_le⟩ := exists_multiscalePartition_of_covering hD hA₁_pos
    (fun y₁ y₂ ↦ hC₁_diam y₁.val y₁.property y₂.val y₂.property) hY_cov L
  let Φ : (Fin N → Y) → (Fin N → X) := fun y j ↦ (y j).val
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun j ↦ hval_emb.measurable.comp (measurable_pi_apply j)
  have hpi_map : (Measure.pi fun _ : Fin N ↦ μY).map Φ = Measure.pi fun _ : Fin N ↦ μ := by
    simpa only [Φ, hμY_map] using Measure.pi_map_pi (μ := fun _ : Fin N ↦ μY)
      (f := fun _ : Fin N ↦ (Subtype.val : Y → X)) (fun _ ↦ hval_emb.measurable.aemeasurable)
  let fX : (Fin N → X) → ℝ := fun x ↦
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal ^ p
  have hfX_meas : Measurable fX :=
    (measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype (ENNReal.ofReal p) μ).pow_const p
  change ∫ x : Fin N → X, fX x ∂(Measure.pi fun _ : Fin N ↦ μ) ≤ _
  rw [← hpi_map, integral_map hΦ_meas.aemeasurable hfX_meas.aestronglyMeasurable]
  have hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2 := continuous_edist.measurable
  let rhsY : (Fin N → Y) → ℝ := fun y ↦
    (2 * D * (1 / 2 : ℝ) ^ L) ^ p +
      2⁻¹ * ∑ k ∈ Finset.Icc 1 L, (2 * D * (1 / 2 : ℝ) ^ (k - 1)) ^ p *
        ∑ u : Fin (m k),
          |((TauCeti.Probability.empiricalMeasureOfFintype y : Measure Y) (Q k u)).toReal -
            (μY (Q k u)).toReal|
  have hpt_Y : ∀ y : Fin N → Y, fX (Φ y) ≤ rhsY y := fun y ↦ by
    have hemp_map : (TauCeti.Probability.empiricalMeasureOfFintype (Φ y) : Measure X) =
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure Y).map Subtype.val := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
        Measure.map_finset_sum hval_emb.measurable.aemeasurable]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Measure.map_smul _ hval_emb.measurable.aemeasurable,
        Measure.map_dirac' hval_emb.measurable]
    have hW_le : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (TauCeti.Probability.empiricalMeasureOfFintype (Φ y) : Measure X) ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μY
          (TauCeti.Probability.empiricalMeasureOfFintype y : Measure Y) := by
      rw [← hμY_map, hemp_map]
      exact wassersteinEDist_map_subtype_le hC₁_meas continuous_edist.measurable _ _
    have hmass : μY Set.univ =
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure Y) Set.univ :=
      (measure_univ (μ := μY)).trans (measure_univ.symm)
    have hY_fin := wassersteinEDist_ne_top_of_isMultiscalePartition hdY
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hmass hP
    have hmulti := wassersteinDist_rpow_le_of_isMultiscalePartition hdY hp hmass hP
    simp only [measure_univ, ENNReal.toReal_one, mul_one] at hmulti
    rw [Finset.sum_congr rfl fun _ _ ↦ congrArg _
      (Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)] at hmulti
    exact (Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hY_fin hW_le) hp.le).trans
      hmulti
  let PY : Measure (Fin N → Y) := Measure.pi fun _ : Fin N ↦ μY
  have hcell_int : ∀ k ∈ Finset.Icc 1 L, Integrable (fun y : Fin N → Y ↦
      (2 * D * (1 / 2 : ℝ) ^ (k - 1)) ^ p * ∑ u : Fin (m k),
        |((TauCeti.Probability.empiricalMeasureOfFintype y : Measure Y) (Q k u)).toReal -
          (μY (Q k u)).toReal|) PY := fun k hk ↦
    (integrable_finsetSum _ fun u _ ↦
      integrable_abs_empirical_sub_measureReal μY
        (hP.measurable_cell k (Finset.mem_Icc.mp hk).2 u)).const_mul _
  have hrhs_int : Integrable rhsY PY :=
    (integrable_const _).add ((integrable_finsetSum _ hcell_int).const_mul _)
  have hfX_comp_int : Integrable (fun y ↦ fX (Φ y)) PY :=
    hrhs_int.mono' (hfX_meas.comp hΦ_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]; exact hpt_Y y)
  have hrhs_eval : ∫ y, rhsY y ∂PY ≤ (2 * D * (1 / 2 : ℝ) ^ L) ^ p +
      2⁻¹ * ∑ k ∈ Finset.Icc 1 L, (2 * D * (1 / 2 : ℝ) ^ (k - 1)) ^ p *
        (Real.sqrt (m k : ℝ) / Real.sqrt (N : ℝ)) := by
    dsimp only [rhsY]
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ hcell_int).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ hcell_int]
    gcongr with k hk
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) p)
    simpa only [Fintype.card_fin] using
      integral_sum_abs_empiricalFreq_sub_measureReal_le_sqrt_div (ι := Fin N) μY
        (hP.measurable_cell k (Finset.mem_Icc.mp hk).2)
        (hP.pairwise_disjoint k (Finset.mem_Icc.mp hk).2)
  have hterm1 : (2 * D * (1 / 2 : ℝ) ^ L) ^ p ≤ (4 : ℝ) ^ p * D ^ p * (N : ℝ) ^ (-(p / s)) := by
    have h1 : (N : ℝ) ^ (1 / s) ≤ (2 : ℝ) ^ ((L : ℝ) + 1) := by
      have hpow := Real.rpow_le_rpow hN_pos.le hN_lt_2L1s.le (div_nonneg zero_le_one hs.le)
      rwa [← Real.rpow_mul two_pos.le, mul_assoc, mul_one_div_cancel hs.ne', mul_one] at hpow
    have h2L : (2 : ℝ) ^ (-(L : ℝ)) ≤ 2 * (N : ℝ) ^ (-(1 / s)) := by
      have h2 : (2 : ℝ) ^ (-((L : ℝ) + 1)) ≤ (N : ℝ) ^ (-(1 / s)) := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_neg hN_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) h1
      have hsplit : (2 : ℝ) ^ (-(L : ℝ)) = 2 * (2 : ℝ) ^ (-((L : ℝ) + 1)) := by
        calc (2 : ℝ) ^ (-(L : ℝ)) = (2 : ℝ) ^ (1 + -((L : ℝ) + 1)) := by congr 1; ring
          _ = 2 * (2 : ℝ) ^ (-((L : ℝ) + 1)) := by rw [Real.rpow_add two_pos, Real.rpow_one]
      exact hsplit.trans_le (mul_le_mul_of_nonneg_left h2 two_pos.le)
    have hbase : 2 * D * (1 / 2 : ℝ) ^ L ≤ 4 * D * (N : ℝ) ^ (-(1 / s)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]; nlinarith [hD]
    exact (Real.rpow_le_rpow (by positivity) hbase hp.le).trans_eq (by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
        Real.mul_rpow (by norm_num) hD.le, ← Real.rpow_mul hN_pos.le]; congr 2; ring)
  have hterm2 : 2⁻¹ * ∑ k ∈ Finset.Icc 1 L,
      (2 * D * (1 / 2 : ℝ) ^ (k - 1)) ^ p * (Real.sqrt (m k : ℝ) / Real.sqrt (N : ℝ)) ≤
      2⁻¹ * (4 : ℝ) ^ p * Real.sqrt (A₁ * D ^ (-s)) * (r / (r - 1)) *
        D ^ p * (N : ℝ) ^ (-(p / s)) := by
    have hterm_k : ∀ k ∈ Finset.Icc 1 L,
        (2 * D * (1 / 2 : ℝ) ^ (k - 1)) ^ p * (Real.sqrt (m k : ℝ) / Real.sqrt (N : ℝ)) ≤
        (4 : ℝ) ^ p * D ^ p * Real.sqrt (A₁ * D ^ (-s)) / Real.sqrt (N : ℝ) * r ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsqrt_mk : Real.sqrt (m k : ℝ) ≤
          Real.sqrt (A₁ * D ^ (-s)) * (2 : ℝ) ^ ((k : ℝ) * (s / 2)) := by
        have hmk_eq : A₁ * (D * (1 / 2 : ℝ) ^ k) ^ (-s) =
            (A₁ * D ^ (-s)) * (2 : ℝ) ^ ((k : ℝ) * s) := by
          rw [Real.mul_rpow hD.le (by positivity), one_div, inv_pow,
            ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le]; ring_nf
        refine (Real.sqrt_le_sqrt ((hm_le k hk).trans_eq hmk_eq)).trans_eq ?_
        rw [Real.sqrt_mul (by positivity)]; congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hscale : (2 * D * (1 / 2 : ℝ) ^ (k - 1)) ^ p =
          (4 : ℝ) ^ p * D ^ p * (2 : ℝ) ^ (-((k : ℝ) * p)) := by
        have hpow : (1 / 2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, Nat.cast_sub hk1]
          calc (2 : ℝ) ^ (-((k : ℝ) - (1 : ℕ))) = (2 : ℝ) ^ (1 + -(k : ℝ)) := by
                congr 1; push_cast; ring
            _ = 2 * (2 : ℝ) ^ (-(k : ℝ)) := by rw [Real.rpow_add two_pos, Real.rpow_one]
        rw [hpow, show 2 * D * (2 * (2 : ℝ) ^ (-(k : ℝ))) = 4 * D * (2 : ℝ) ^ (-(k : ℝ)) by ring,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg two_pos.le _),
          Real.mul_rpow (by norm_num) hD.le, ← Real.rpow_mul two_pos.le]; congr 2; ring
      have hrk : r ^ k = (2 : ℝ) ^ (-((k : ℝ) * p)) * (2 : ℝ) ^ ((k : ℝ) * (s / 2)) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
      calc
        (2 * D * (1 / 2 : ℝ) ^ (k - 1)) ^ p * (Real.sqrt (m k : ℝ) / Real.sqrt (N : ℝ))
            ≤ (4 : ℝ) ^ p * D ^ p * (2 : ℝ) ^ (-((k : ℝ) * p)) *
              (Real.sqrt (A₁ * D ^ (-s)) * (2 : ℝ) ^ ((k : ℝ) * (s / 2)) / Real.sqrt (N : ℝ)) := by
              rw [hscale]; gcongr
        _ = (4 : ℝ) ^ p * D ^ p * Real.sqrt (A₁ * D ^ (-s)) / Real.sqrt (N : ℝ) * r ^ k := by
              rw [hrk]; ring
    have hgeom : ∑ k ∈ Finset.Icc 1 L, r ^ k ≤ (r / (r - 1)) * r ^ L := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) (fun k _ _ ↦ pow_nonneg hr_pos.le k)).trans ?_
      rw [geom_sum_eq hr_gt_one.ne' (L + 1), pow_succ', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr_gt_one).le
    have hrL_div : r ^ L / Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (-(p / s)) := by
      have hrL_eq : r ^ L = ((2 : ℝ) ^ ((L : ℝ) * s)) ^ (1 / 2 - p / s) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
        congr 1; field_simp [hs.ne']
      have hexp_pos : 0 ≤ 1 / 2 - p / s := by rw [sub_nonneg, div_le_div_iff₀ hs two_pos]; linarith
      calc
        r ^ L / Real.sqrt (N : ℝ)
            = ((2 : ℝ) ^ ((L : ℝ) * s)) ^ (1 / 2 - p / s) / (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [hrL_eq, Real.sqrt_eq_rpow]
        _ ≤ (N : ℝ) ^ (1 / 2 - p / s) / (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        _ = (N : ℝ) ^ (-(p / s)) := by rw [← Real.rpow_sub hN_pos]; congr 1; ring
    have hcoeff_nn : 0 ≤ 2⁻¹ * ((4 : ℝ) ^ p * D ^ p * Real.sqrt (A₁ * D ^ (-s)) /
        Real.sqrt (N : ℝ)) := by positivity
    calc
      2⁻¹ * ∑ k ∈ Finset.Icc 1 L,
          (2 * D * (1 / 2 : ℝ) ^ (k - 1)) ^ p * (Real.sqrt (m k : ℝ) / Real.sqrt (N : ℝ))
          ≤ 2⁻¹ * ((4 : ℝ) ^ p * D ^ p * Real.sqrt (A₁ * D ^ (-s)) / Real.sqrt (N : ℝ)) *
            ∑ k ∈ Finset.Icc 1 L, r ^ k := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_k
      _ ≤ 2⁻¹ * (4 : ℝ) ^ p * Real.sqrt (A₁ * D ^ (-s)) * (r / (r - 1)) *
            D ^ p * (r ^ L / Real.sqrt (N : ℝ)) :=
            (mul_le_mul_of_nonneg_left hgeom hcoeff_nn).trans_eq (by ring)
      _ ≤ 2⁻¹ * (4 : ℝ) ^ p * Real.sqrt (A₁ * D ^ (-s)) * (r / (r - 1)) *
            D ^ p * (N : ℝ) ^ (-(p / s)) :=
            mul_le_mul_of_nonneg_left hrL_div (by
              have : 0 ≤ r / (r - 1) := div_nonneg hr_pos.le (sub_nonneg.mpr hr_gt_one.le)
              positivity)
  calc ∫ y, fX (Φ y) ∂PY ≤ ∫ y, rhsY y ∂PY := integral_mono hfX_comp_int hrhs_int hpt_Y
    _ ≤ (4 : ℝ) ^ p * D ^ p * (N : ℝ) ^ (-(p / s)) +
          2⁻¹ * (4 : ℝ) ^ p * Real.sqrt (A₁ * D ^ (-s)) * (r / (r - 1)) *
            D ^ p * (N : ℝ) ^ (-(p / s)) := hrhs_eval.trans (add_le_add hterm1 hterm2)
    _ = C * D ^ p * (N : ℝ) ^ (-(p / s)) := by dsimp only [C]; ring

/-- **Multiscale empirical `W_p` convergence rate** (Boissard--Le Gouic 2014, Corollary 1.2;
Weed--Bach 2019, Theorem 1): if `μ` is a probability measure on a Polish space supported on a set
`K` of diameter at most `D > 0`, `1 ≤ p`, `2 * p < s`, and
`measureMinkowskiDim μ < ENNReal.ofReal s`, then there exists `C > 0` such that for all `N > 0`,
`𝔼[W_p(μ, μ^N)] ≤ C * D * N ^ (-(1 / s))`. -/
theorem exists_const_integral_wassersteinEDist_empiricalMeasureOfFintype_le
    {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {D p s : ℝ} (hK : ∀ u ∈ K, ∀ v ∈ K, dist u v ≤ D) (hD : 0 < D)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0)
    (hp : 1 ≤ p) (hps : 2 * p < s) (hdim : measureMinkowskiDim μ < ENNReal.ofReal s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N),
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      ∫ x : Fin N → X,
          (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * D * (N : ℝ) ^ (-(1 / s)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨C₀, hC₀_pos, hbound⟩ :=
    exists_const_integral_wassersteinEDist_rpow_empiricalMeasureOfFintype_le hK hD hμ hp_pos hps
      hdim
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀_pos _, fun N hN ↦ ?_⟩
  dsimp only; have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let P : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ μ
  let g : (Fin N → X) → ℝ := fun x ↦
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal
  have hg_meas : Measurable g :=
    measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype (ENNReal.ofReal p) μ
  have hg_ae_le : ∀ᵐ x ∂P, g x ≤ D := by
    let S : Set X := (toMeasurable μ Kᶜ)ᶜ
    have hS_meas : MeasurableSet S := (measurableSet_toMeasurable μ Kᶜ).compl
    have hS_sub : S ⊆ K := fun _ hu ↦ by by_contra huK; exact hu (subset_toMeasurable μ Kᶜ huK)
    have hcoord : ∀ j : Fin N, ∀ᵐ x ∂P, x j ∈ S := fun j ↦ by
      rw [ae_iff, show {x : Fin N → X | ¬ x j ∈ S} = Function.eval j ⁻¹' Sᶜ from rfl,
        ← Measure.map_apply (measurable_pi_apply j) hS_meas.compl,
        (MeasureTheory.measurePreserving_eval _ j).map_eq]; simp [S, measure_toMeasurable, hμ]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    have hle := wassersteinEDist_le_ofReal_diam hK hμ
      (empiricalMeasureOfFintype_compl_eq_zero fun j ↦ hS_sub (hx j)) hp_pos
    simpa [g, ENNReal.toReal_ofReal hD.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hjensen : ∫ x, g x ∂P ≤ (∫ x, g x ^ p ∂P) ^ (1 / p) := by
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · simp
    · have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
        ⟨hp_gt, by field_simp [sub_ne_zero.mpr hp_gt.ne']; ring⟩
      have hg_memLp : MemLp g (ENNReal.ofReal p) P :=
        (memLp_const D).mono' hg_meas.aestronglyMeasurable
          (hg_ae_le.mono fun x hx ↦ by rwa [Real.norm_of_nonneg ENNReal.toReal_nonneg])
      simpa only [mul_one, Real.one_rpow, integral_const, probReal_univ, one_smul] using
        MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) (ae_of_all _ fun _ ↦ zero_le_one)
          hg_memLp (memLp_const (1 : ℝ))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc ∫ x, g x ∂P ≤ (∫ x, g x ^ p ∂P) ^ (1 / p) := hjensen
    _ ≤ (C₀ * D ^ p * (N : ℝ) ^ (-(p / s))) ^ (1 / p) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)
        (hbound N hN) (div_nonneg zero_le_one hp_pos.le)
    _ = C₀ ^ (1 / p) * D * (N : ℝ) ^ (-(1 / s)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
        Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hD.le,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, ← Real.rpow_mul hN_pos.le]
      congr 2; field_simp [hp_pos.ne']

end MultiscaleEmpiricalRate

end MeasureTheory

end
