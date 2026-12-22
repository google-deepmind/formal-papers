module

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import PaperLib.Analysis.Fourier.Summability.Convergence

import PaperLib.Analysis.MetricMeasure.DoublingMeasure
import PaperLib.Analysis.MetricMeasure.MaximalFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Pointwise Fejér Kernel Decay, $L^p$ Maximal Bounds, and Lacunary Square Function

This module establishes three foundational quantitative estimates for the one-dimensional periodic
Fejér kernel `AddCircle.circleFejerKernel`, the Cesàro–Fejér means `AddCircle.circleCesaroMean`,
and symmetric Fourier partial sums `AddCircle.circlePartialSum` on `AddCircle T` with normalized
Haar probability measure `haarAddCircle`:

1. Pointwise Fejér kernel decay on `[-T / 2, T / 2]`: uniform peak bound `‖K_N(x)‖ ≤ N` and
   quadratic tail bound `‖K_N(t)‖ ≤ T ^ 2 / (4 * N * t ^ 2)` for `0 < N`, `t ≠ 0`, `|t| ≤ T / 2`.
2. Strong-type `(p, p)` maximal inequality (`1 < p < ∞`) for the Cesàro–Fejér maximal operator
   `x ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ` with a period-independent constant, proved on
   `AddCircle 1` by dyadic kernel domination via `TauCeti.maximalFunction` and Lebesgue doubling
   on `ℝ` (`MeasureTheory.isDoublingMeasureWith_two_volume_real`) and transferred to arbitrary
   `T > 0` via `AddCircle.homeomorphAddCircle`, together with `L²` corollaries.
3. Lacunary $L^2$ square-function bound for
   `circlePartialSum (N s - 1) f - circleCesaroMean (N s) f` when `1 ≤ N s` and
   `2 * N s ≤ N (s + 1)`, with optimal geometric constant `4 / 3`, proved via Parseval's identity
   (`hasSum_sq_fourierCoeff`).

## Main declarations

* `AddCircle.norm_circleFejerKernel_le`, `AddCircle.norm_circleFejerKernel_coe_le_sq`:
  pointwise peak and quadratic off-diagonal decay bounds for `AddCircle.circleFejerKernel`.
* `AddCircle.exists_eLpNorm_iSup_circleCesaroMean_le`,
  `AddCircle.exists_eLpNorm_two_iSup_circleCesaroMean_le`,
  `AddCircle.lintegral_iSup_circleCesaroMean_sq_le`,
  `AddCircle.exists_integral_iSup_circleCesaroMean_sq_le`: period-independent strong-type
  `(p, p)` maximal bounds for `AddCircle.circleCesaroMean` (`1 < p < ∞`) and `L²` forms.
* `AddCircle.circlePartialSum_sub_circleCesaroMean_eq_sum`,
  `AddCircle.sum_integral_norm_circlePartialSum_sub_circleCesaroMean_sq_le`,
  `AddCircle.summable_integral_norm_circlePartialSum_sub_circleCesaroMean_sq`,
  `AddCircle.tsum_integral_norm_circlePartialSum_sub_circleCesaroMean_sq`: finite-sum,
  summability, and `4 / 3`-constant `tsum` bounds for lacunary partial-sum–Cesàro differences.

## References

* Ushangi Goginava, *A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular
  Fourier Series*, arXiv:2606.21637 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace AddCircle

/-! ### 1. Pointwise Fejér Kernel Bounds -/

section PointwiseBounds

variable {T : ℝ}

/-- Uniform pointwise bound `‖circleFejerKernel N x‖ ≤ N` on `AddCircle T`. -/
theorem norm_circleFejerKernel_le (N : ℕ) (x : AddCircle T) :
    ‖circleFejerKernel N x‖ ≤ (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [congr_fun (circleFejerKernel_def (T := T) N) x]
  have hsum : (∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / (N : ℝ))) = (N : ℝ) := by
    have h0 := congrArg Complex.re (circleFejerKernel_zero_right (T := T) N)
    rw [congr_fun (circleFejerKernel_def (T := T) N) 0] at h0
    simpa only [fourier_eval_zero, mul_one, Complex.re_sum, Complex.ofReal_re,
      Complex.natCast_re] using h0
  refine (norm_sum_le _ _).trans_eq ?_
  calc ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          ‖((1 - |(k : ℝ)| / (N : ℝ) : ℝ) : ℂ) * fourier k x‖
      = ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Ioo] at hk
          have hnonneg : 0 ≤ 1 - |(k : ℝ)| / (N : ℝ) := by
            rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hN)]
            exact abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg, fourier_apply,
            Circle.norm_coe, mul_one]
    _ = (N : ℝ) := hsum

/-- Quadratic tail bound `‖circleFejerKernel N (t : AddCircle T)‖ ≤ T ^ 2 / (4 * N * t ^ 2)` for
`0 < N`, `t ≠ 0`, and `|t| ≤ T / 2`. -/
theorem norm_circleFejerKernel_coe_le_sq {N : ℕ} (hN : 0 < N) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| ≤ T / 2) :
    ‖circleFejerKernel N (t : AddCircle T)‖ ≤ T ^ 2 / (4 * (N : ℝ) * t ^ 2) := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht0
  have hT_pos : 0 < T := by linarith
  have hθ_nonneg : 0 ≤ Real.pi * |t| / T := by positivity
  have hθ_le : Real.pi * |t| / T ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hT_pos]
    exact (mul_le_mul_of_nonneg_left ht Real.pi_pos.le).trans_eq (by ring)
  have hjordan := Real.mul_le_sin hθ_nonneg hθ_le
  rw [show 2 / Real.pi * (Real.pi * |t| / T) = 2 * |t| / T by
    field_simp [Real.pi_ne_zero]] at hjordan
  have hsin_abs_sq : Real.sin (Real.pi * |t| / T) ^ 2 = Real.sin (Real.pi * t / T) ^ 2 := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, mul_neg, neg_div]
  have hsin_sq : (2 * |t| / T) ^ 2 ≤ Real.sin (Real.pi * t / T) ^ 2 := by
    rw [← hsin_abs_sq]
    exact pow_le_pow_left₀ (by positivity) hjordan 2
  have hsin_ne : Real.sin (Real.pi * t / T) ≠ 0 := by
    intro hzero
    have hpos : (0 : ℝ) < (2 * |t| / T) ^ 2 := by positivity
    rw [hzero, zero_pow two_ne_zero] at hsin_sq
    linarith
  rw [circleFejerKernel_coe_of_sin_ne_zero hN hsin_ne, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (2 * |t| / T) ^ 2 := by positivity
  calc (N : ℝ)⁻¹ *
          (Real.sin ((N : ℝ) * Real.pi * t / T) / Real.sin (Real.pi * t / T)) ^ 2
      = (N : ℝ)⁻¹ *
          (Real.sin ((N : ℝ) * Real.pi * t / T) ^ 2 / Real.sin (Real.pi * t / T) ^ 2) := by
          rw [div_pow]
    _ ≤ (N : ℝ)⁻¹ * (1 / (2 * |t| / T) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div₀ zero_le_one (Real.sin_sq_le_one _) hden_pos hsin_sq
    _ = T ^ 2 / (4 * (N : ℝ) * t ^ 2) := by
          rw [div_pow, mul_pow, sq_abs]
          field_simp [hN_pos.ne', hT_pos.ne', ht0]
          norm_num

end PointwiseBounds

/-! ### 2. $L^p$ Maximal Bound for `circleCesaroMean` -/

section MaximalBound

private lemma measurable_iSup_circleCesaroMean {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ) :
    Measurable (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) :=
  Measurable.iSup fun N ↦ (continuous_circleCesaroMean N f).measurable.eNorm

private lemma circleCesaroMean_congr_ae {T : ℝ} [Fact (0 < T)] {f₁ f₂ : AddCircle T → ℂ}
    (h : f₁ =ᵐ[haarAddCircle] f₂) (N : ℕ) (x : AddCircle T) :
    circleCesaroMean N f₁ x = circleCesaroMean N f₂ x := by
  rw [circleCesaroMean_eq_sum, circleCesaroMean_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierCoeff_congr_ae h]

private lemma lintegral_indicator_sub_le_maximal {g : ℝ → ℝ≥0∞} {A : Set ℝ}
    (hA_meas : MeasurableSet A) {s r : ℝ} (hr : 0 < r) (hA : ∀ t ∈ A, |t| < r) :
    ∫⁻ t in A, g (s - t) ∂volume ≤
      ENNReal.ofReal (2 * r) * TauCeti.maximalFunction volume g s := by
  have hsub : ∫⁻ t in A, g (s - t) ∂volume ≤
      ∫⁻ t : ℝ, (ball s r).indicator g (s - t) ∂volume := by
    rw [← lintegral_indicator hA_meas]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ A
    · have hst : s - t ∈ ball s r := by
        simpa [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg] using hA t ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hst]
    · rw [Set.indicator_of_notMem ht]
      exact zero_le
  have heq : ∫⁻ t : ℝ, (ball s r).indicator g (s - t) ∂volume =
      ∫⁻ u in ball s r, g u ∂volume := by
    rw [lintegral_sub_left_eq_self (μ := volume) ((ball s r).indicator g) s,
      lintegral_indicator measurableSet_ball]
  have hvol : volume (ball s r) = ENNReal.ofReal (2 * r) := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]
    congr 1; ring
  have hvol_ne0 : volume (ball s r) ≠ 0 := by
    rw [hvol]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvol_top : volume (ball s r) ≠ ∞ := by
    rw [hvol]; exact ENNReal.ofReal_ne_top
  calc ∫⁻ t in A, g (s - t) ∂volume
      ≤ ∫⁻ u in ball s r, g u ∂volume := hsub.trans_eq heq
    _ = volume (ball s r) * ⨍⁻ u in ball s r, g u ∂volume := by
          rw [setLAverage_eq, ENNReal.mul_div_cancel hvol_ne0 hvol_top]
    _ ≤ ENNReal.ofReal (2 * r) * TauCeti.maximalFunction volume g s := by
          rw [hvol]
          gcongr
          exact TauCeti.setLAverage_le_maximalFunction volume g s hr

private lemma enorm_circleCesaroMean_coe_le_maximal {f₀ : AddCircle (1 : ℝ) → ℂ}
    (hf₀ : Integrable f₀ haarAddCircle) (N : ℕ) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ‖circleCesaroMean N f₀ (s : AddCircle (1 : ℝ))‖ₑ ≤
      5 * TauCeti.maximalFunction volume
        (Set.indicator (Set.Icc (-1 : ℝ) 2) (fun u ↦ ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ)) s := by
  let g : ℝ → ℝ≥0∞ :=
    Set.indicator (Set.Icc (-1 : ℝ) 2) (fun u ↦ ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [circleCesaroMean_zero_left]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hconv :
      ‖circleCesaroMean N f₀ (s : AddCircle (1 : ℝ))‖ₑ ≤
        ∫⁻ y : AddCircle (1 : ℝ),
          ‖circleFejerKernel N y‖ₑ * ‖f₀ ((s : AddCircle (1 : ℝ)) - y)‖ₑ ∂haarAddCircle := by
    rw [circleCesaroMean_eq_circleConv N hf₀, circleConv_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    exact lintegral_congr fun y ↦ eNorm_smul _ _
  have hvol1 : (haarAddCircle (T := (1 : ℝ))) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hpre :
      ∫⁻ y : AddCircle (1 : ℝ),
          ‖circleFejerKernel N y‖ₑ * ‖f₀ ((s : AddCircle (1 : ℝ)) - y)‖ₑ ∂haarAddCircle =
        ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
          ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume := by
    rw [hvol1, ← AddCircle.lintegral_preimage (T := (1 : ℝ)) (-1 / 2)]
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hst_mem : s - t ∈ Set.Icc (-1 : ℝ) 2 := by
      rw [Set.mem_Ioc] at hs ht
      rw [Set.mem_Icc]
      constructor <;> linarith
    have hcoe :
        (s : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)) = ((s - t : ℝ) : AddCircle (1 : ℝ)) :=
      (QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (1 : ℝ)) s t).symm
    rw [hcoe]
    dsimp only [g]
    rw [Set.indicator_of_mem hst_mem]
  let B₀ : Set ℝ := {t : ℝ | |t| < 1 / (2 * (N : ℝ))}
  let S : ℕ → Set ℝ := fun k ↦
    {t : ℝ | t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ∧
      (2 : ℝ) ^ k / (2 * (N : ℝ)) ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1) / (2 * (N : ℝ))}
  have hB₀_meas : MeasurableSet B₀ :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hS_meas (k : ℕ) : MeasurableSet (S k) :=
    measurableSet_Ioc.inter
      ((measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_lt continuous_abs.measurable measurable_const))
  have hcov : Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ⊆ B₀ ∪ ⋃ k : ℕ, S k := by
    intro t ht
    by_cases hlt : |t| < 1 / (2 * (N : ℝ))
    · exact Or.inl hlt
    · right
      rw [not_lt] at hlt
      have hge1 : 1 ≤ 2 * (N : ℝ) * |t| := by
        have hpos : (0 : ℝ) < 2 * N := by positivity
        have h1 : (1 : ℝ) ≤ |t| * (2 * N) := (div_le_iff₀ hpos).mp hlt
        linarith
      have hex : ∃ m : ℕ, 2 * (N : ℝ) * |t| < (2 : ℝ) ^ m :=
        pow_unbounded_of_one_lt (2 * (N : ℝ) * |t|) one_lt_two
      let m := Nat.find hex
      have hm_lt : 2 * (N : ℝ) * |t| < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, pow_zero] at hm_lt
        linarith
      let k := m - 1
      have hmk : m = k + 1 := (Nat.sub_add_cancel hm_pos).symm
      have hk_le : (2 : ℝ) ^ k ≤ 2 * (N : ℝ) * |t| := by
        by_contra hnot
        have hlt_k : 2 * (N : ℝ) * |t| < (2 : ℝ) ^ k := not_le.mp hnot
        exact absurd (Nat.find_min hex (show k < m by omega)) (not_not.mpr hlt_k)
      rw [Set.mem_iUnion]
      refine ⟨k, ht, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
        linarith
      · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N), ← hmk]
        linarith
  have hsplit :
      ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
          ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume ≤
        (∫⁻ t in B₀, ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume) +
          ∑' k : ℕ, ∫⁻ t in S k,
            ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume := by
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
    exact add_le_add le_rfl (lintegral_iUnion_le _ _)
  have hB₀ :
      ∫⁻ t in B₀, ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume ≤
        1 * TauCeti.maximalFunction volume g s := by
    have hr0 : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
    have hpt :
        ∫⁻ t in B₀, ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume ≤
          (N : ℝ≥0∞) * ∫⁻ t in B₀, g (s - t) ∂volume := by
      rw [← lintegral_const_mul' (N : ℝ≥0∞) _ (ENNReal.natCast_ne_top N)]
      refine setLIntegral_mono' hB₀_meas fun t _ ↦ ?_
      have hle : ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ ≤ (N : ℝ≥0∞) := by
        have h1 := norm_circleFejerKernel_le (T := (1 : ℝ)) N (t : AddCircle (1 : ℝ))
        simpa only [← ofReal_norm, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal h1
      gcongr
    have hbd : (N : ℝ≥0∞) * ∫⁻ t in B₀, g (s - t) ∂volume ≤
        (N : ℝ≥0∞) * (ENNReal.ofReal (2 * (1 / (2 * (N : ℝ)))) *
          TauCeti.maximalFunction volume g s) := by
      gcongr
      exact lintegral_indicator_sub_le_maximal hB₀_meas hr0 fun t ht ↦ ht
    refine hpt.trans (hbd.trans_eq ?_)
    have hprod : (N : ℝ≥0∞) * ENNReal.ofReal (2 * (1 / (2 * (N : ℝ)))) = 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (N : ℝ) * (2 * (1 / (2 * (N : ℝ)))) = 1 := by field_simp [hN_pos.ne']
      rw [h1, ENNReal.ofReal_one]
    rw [← mul_assoc, hprod]
  have hSk (k : ℕ) :
      ∫⁻ t in S k, ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume ≤
        (2 * (2⁻¹ : ℝ≥0∞) ^ k) * TauCeti.maximalFunction volume g s := by
    have hrk : (0 : ℝ) < (2 : ℝ) ^ (k + 1) / (2 * (N : ℝ)) := by positivity
    have hpt :
        ∫⁻ t in S k, ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume ≤
          ENNReal.ofReal ((N : ℝ) / ((2 : ℝ) ^ k) ^ 2) * ∫⁻ t in S k, g (s - t) ∂volume := by
      rw [← lintegral_const_mul' (ENNReal.ofReal ((N : ℝ) / ((2 : ℝ) ^ k) ^ 2)) _
        ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (hS_meas k) fun t ht ↦ ?_
      have ht_ioc : t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) := ht.1
      have ht_abs_le : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_ioc.1], ht_ioc.2⟩
      have ht_low : (2 : ℝ) ^ k / (2 * (N : ℝ)) ≤ |t| := ht.2.1
      have ht_pos : 0 < |t| := lt_of_lt_of_le (by positivity) ht_low
      have ht0 : t ≠ 0 := abs_pos.mp ht_pos
      have hker := norm_circleFejerKernel_coe_le_sq (T := (1 : ℝ)) hN ht0 ht_abs_le
      have ht_sq : ((2 : ℝ) ^ k / (2 * (N : ℝ))) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (by positivity) ht_low 2
      have hker2 : ‖circleFejerKernel (T := (1 : ℝ)) N (t : AddCircle (1 : ℝ))‖ ≤
          (N : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
        refine hker.trans ?_
        have h1 : (1 : ℝ) ^ 2 / (4 * (N : ℝ) * t ^ 2) ≤
            (1 : ℝ) ^ 2 / (4 * (N : ℝ) * ((2 : ℝ) ^ k / (2 * (N : ℝ))) ^ 2) := by
          gcongr
        refine h1.trans_eq ?_
        field_simp [hN_pos.ne']
        ring
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hker2
    have hbd : ENNReal.ofReal ((N : ℝ) / ((2 : ℝ) ^ k) ^ 2) * ∫⁻ t in S k, g (s - t) ∂volume ≤
        ENNReal.ofReal ((N : ℝ) / ((2 : ℝ) ^ k) ^ 2) *
          (ENNReal.ofReal (2 * ((2 : ℝ) ^ (k + 1) / (2 * (N : ℝ)))) *
            TauCeti.maximalFunction volume g s) := by
      gcongr
      exact lintegral_indicator_sub_le_maximal (hS_meas k) hrk fun t ht ↦ ht.2.2
    refine hpt.trans (hbd.trans_eq ?_)
    rw [← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hcoeff : ((N : ℝ) / ((2 : ℝ) ^ k) ^ 2) * (2 * ((2 : ℝ) ^ (k + 1) / (2 * (N : ℝ)))) =
        2 * (2⁻¹ : ℝ) ^ k := by
      rw [pow_succ, inv_pow]
      field_simp [hN_pos.ne']
      ring
    rw [hcoeff, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hsum_k :
      (∑' k : ℕ, ∫⁻ t in S k,
          ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume) ≤
        4 * TauCeti.maximalFunction volume g s := by
    refine (tsum_le_tsum hSk).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    ring
  calc ‖circleCesaroMean N f₀ (s : AddCircle (1 : ℝ))‖ₑ
      ≤ ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
          ‖circleFejerKernel N (t : AddCircle (1 : ℝ))‖ₑ * g (s - t) ∂volume :=
        hconv.trans_eq hpre
    _ ≤ 1 * TauCeti.maximalFunction volume g s + 4 * TauCeti.maximalFunction volume g s :=
        hsplit.trans (add_le_add hB₀ hsum_k)
    _ = 5 * TauCeti.maximalFunction volume g s := by ring

private lemma eLpNorm_iSup_circleCesaroMean_one_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : AddCircle (1 : ℝ) → ℂ, MemLp f p haarAddCircle →
      eLpNorm (fun x : AddCircle (1 : ℝ) ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ)
          p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  let pr : ℝ := p.toReal
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr_gt1 : 1 < pr := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr_pos : 0 < pr := lt_trans zero_lt_one hpr_gt1
  let K : ℝ := pr * (2 : ℝ) ^ pr / (pr - 1) * 8 * 3
  have hK_nonneg : 0 ≤ K := by
    have : 0 < pr - 1 := sub_pos.mpr hpr_gt1
    positivity
  let Knn : ℝ≥0 := ⟨K, hK_nonneg⟩
  let C : ℝ≥0 := 5 * Knn ^ (1 / pr)
  refine ⟨C, fun f hf ↦ ?_⟩
  let f₀ : AddCircle (1 : ℝ) → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀_ae : f =ᵐ[haarAddCircle] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_mem : MemLp f₀ p haarAddCircle := hf.ae_eq hf₀_ae
  have hf₀_int : Integrable f₀ haarAddCircle := hf₀_mem.integrable hp.le
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  let g : ℝ → ℝ≥0∞ :=
    Set.indicator (Set.Icc (-1 : ℝ) 2) (fun u ↦ ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ)
  have hg_meas : Measurable g :=
    (hf₀_sm.comp_measurable AddCircle.measurable_mk').measurable.eNorm.indicator measurableSet_Icc
  have hvol1 : (haarAddCircle (T := (1 : ℝ))) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hg_int :
      ∫⁻ u : ℝ, g u ^ pr ∂volume ≤ 3 * ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle := by
    have hcov : Set.Icc (-1 : ℝ) 2 ⊆
        ({-1} : Set ℝ) ∪ Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2 := by
      intro u hu
      rw [Set.mem_Icc] at hu
      rcases lt_or_eq_of_le hu.1 with hlt | rfl
      · rcases le_or_gt u 0 with h0 | h0
        · exact Or.inl (Or.inl (Or.inr ⟨hlt, h0⟩))
        · rcases le_or_gt u 1 with h1 | h1
          · exact Or.inl (Or.inr ⟨h0, h1⟩)
          · exact Or.inr ⟨h1, hu.2⟩
      · exact Or.inl (Or.inl (Or.inl rfl))
    have hpow_ind (u : ℝ) : g u ^ pr =
        Set.indicator (Set.Icc (-1 : ℝ) 2) (fun u ↦ ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr) u := by
      dsimp only [g]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 2
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu, ENNReal.zero_rpow_of_pos hpr_pos]
    have hper (a : ℝ) :
        ∫⁻ u in Set.Ioc a (a + 1), ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr ∂volume =
          ∫⁻ x : AddCircle (1 : ℝ), ‖f₀ x‖ₑ ^ pr ∂haarAddCircle := by
      rw [hvol1, AddCircle.lintegral_preimage (T := (1 : ℝ)) a
        (fun x : AddCircle (1 : ℝ) ↦ ‖f₀ x‖ₑ ^ pr)]
    have hper_f₀ :
        ∫⁻ x : AddCircle (1 : ℝ), ‖f₀ x‖ₑ ^ pr ∂haarAddCircle =
          ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle :=
      lintegral_congr_ae (hf₀_ae.symm.mono fun x hx ↦ by simp [hx])
    have hind_eq :
        ∫⁻ u : ℝ, g u ^ pr ∂volume =
          ∫⁻ u in Set.Icc (-1 : ℝ) 2, ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr ∂volume := by
      rw [lintegral_congr hpow_ind, lintegral_indicator measurableSet_Icc]
    rw [hind_eq]
    have hu1 := lintegral_union_le (μ := volume)
      (fun u : ℝ ↦ ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr)
      (({-1} : Set ℝ) ∪ Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 1) (Set.Ioc (1 : ℝ) 2)
    have hu2 := lintegral_union_le (μ := volume)
      (fun u : ℝ ↦ ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr)
      (({-1} : Set ℝ) ∪ Set.Ioc (-1 : ℝ) 0) (Set.Ioc (0 : ℝ) 1)
    have hu3 := lintegral_union_le (μ := volume)
      (fun u : ℝ ↦ ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr)
      ({-1} : Set ℝ) (Set.Ioc (-1 : ℝ) 0)
    have hnull : ∫⁻ u in ({-1} : Set ℝ), ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr ∂volume = 0 := by
      simp
    have hm1 : ∫⁻ u in Set.Ioc (-1 : ℝ) 0, ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr ∂volume =
        ∫⁻ x : AddCircle (1 : ℝ), ‖f₀ x‖ₑ ^ pr ∂haarAddCircle := by
      simpa using hper (-1)
    have h01 : ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr ∂volume =
        ∫⁻ x : AddCircle (1 : ℝ), ‖f₀ x‖ₑ ^ pr ∂haarAddCircle := by
      simpa using hper 0
    have h12 : ∫⁻ u in Set.Ioc (1 : ℝ) 2, ‖f₀ (u : AddCircle (1 : ℝ))‖ₑ ^ pr ∂volume =
        ∫⁻ x : AddCircle (1 : ℝ), ‖f₀ x‖ₑ ^ pr ∂haarAddCircle := by
      simpa [one_add_one_eq_two] using hper 1
    refine (lintegral_mono_set hcov).trans (hu1.trans ?_)
    refine (add_le_add_left (hu2.trans (add_le_add_left hu3 _)) _).trans_eq ?_
    rw [hnull, zero_add, hm1, h01, h12, hper_f₀]
    ring
  have hmax_bd :
      ∫⁻ x : AddCircle (1 : ℝ), (⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) ^ pr ∂haarAddCircle ≤
        (5 : ℝ≥0∞) ^ pr * ((Knn : ℝ≥0∞) *
          ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle) := by
    have hpt (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
        (⨆ N : ℕ, ‖circleCesaroMean N f (s : AddCircle (1 : ℝ))‖ₑ) ^ pr ≤
          (5 * TauCeti.maximalFunction volume g s) ^ pr := by
      refine ENNReal.rpow_le_rpow (iSup_le fun N ↦ ?_) hpr_pos.le
      rw [circleCesaroMean_congr_ae hf₀_ae N]
      exact enorm_circleCesaroMean_coe_le_maximal hf₀_int N hs
    have hK_eq : ENNReal.ofReal (pr * 2 ^ pr / (pr - 1)) * 2 ^ 3 * 3 = (Knn : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (pr * 2 ^ pr / (pr - 1)) * 2 ^ 3 * 3 = ENNReal.ofReal K
      dsimp only [K]
      rw [ENNReal.ofReal_mul (by have : 0 < pr - 1 := sub_pos.mpr hpr_gt1; positivity),
        ENNReal.ofReal_mul (by have : 0 < pr - 1 := sub_pos.mpr hpr_gt1; positivity)]
      norm_num
    calc ∫⁻ x : AddCircle (1 : ℝ), (⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) ^ pr ∂haarAddCircle
        = ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (⨆ N : ℕ, ‖circleCesaroMean N f (s : AddCircle (1 : ℝ))‖ₑ) ^ pr ∂volume := by
          rw [hvol1, ← AddCircle.lintegral_preimage (T := (1 : ℝ)) 0
            (fun x : AddCircle (1 : ℝ) ↦ (⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) ^ pr), zero_add]
      _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) 1, (5 * TauCeti.maximalFunction volume g s) ^ pr ∂volume :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ ∫⁻ s : ℝ, (5 * TauCeti.maximalFunction volume g s) ^ pr ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = (5 : ℝ≥0∞) ^ pr * ∫⁻ s : ℝ, TauCeti.maximalFunction volume g s ^ pr ∂volume := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le (by norm_num))
      _ ≤ (5 : ℝ≥0∞) ^ pr *
            (ENNReal.ofReal (pr * 2 ^ pr / (pr - 1)) * ((2 : ℝ≥0) : ℝ≥0∞) ^ 3 *
              ∫⁻ u : ℝ, g u ^ pr ∂volume) :=
          mul_le_mul_right
            (isDoublingMeasureWith_two_volume_real.lintegral_rpow_maximalFunction_ennreal_le
              hg_meas.aemeasurable hpr_gt1) _
      _ ≤ (5 : ℝ≥0∞) ^ pr *
            (ENNReal.ofReal (pr * 2 ^ pr / (pr - 1)) * ((2 : ℝ≥0) : ℝ≥0∞) ^ 3 *
              (3 * ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle)) :=
          mul_le_mul_right (mul_le_mul_right hg_int _) _
      _ = (5 : ℝ≥0∞) ^ pr * ((Knn : ℝ≥0∞) *
            ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle) := by
          rw [← hK_eq]
          simp only [ENNReal.coe_ofNat]
          ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top
      (measurable_iSup_circleCesaroMean f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf.aestronglyMeasurable]
  simp_rw [eNorm_eq_self]
  calc (∫⁻ x : AddCircle (1 : ℝ), (⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) ^ pr ∂haarAddCircle) ^
          (1 / pr)
      ≤ ((5 : ℝ≥0∞) ^ pr * ((Knn : ℝ≥0∞) *
            ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle)) ^ (1 / pr) :=
          ENNReal.rpow_le_rpow hmax_bd (by positivity)
    _ = ((5 : ℝ≥0∞) ^ pr) ^ (1 / pr) *
          (((Knn : ℝ≥0∞) ^ (1 / pr)) *
            (∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle) ^ (1 / pr)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ = (C : ℝ≥0∞) * (∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle) ^ (1 / pr) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one, ← mul_assoc]
          congr 1
          simp only [C, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_rpow_of_nonneg _
            (by positivity : 0 ≤ 1 / pr)]

private lemma measurePreserving_homeomorphAddCircle {T : ℝ} [hT : Fact (0 < T)] :
    MeasurePreserving
      (homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne').toMeasurableEquiv
      haarAddCircle haarAddCircle := by
  let e := (homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne').toMeasurableEquiv
  refine ⟨e.measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply e.measurable hs]
  have hT_pos : 0 < T := hT.out
  have hLHS :
      haarAddCircle (e ⁻¹' s) =
        ∫⁻ t : ℝ, (Set.Ioc (0 : ℝ) 1).indicator
          (fun t ↦ s.indicator (1 : AddCircle T → ℝ≥0∞) ((t * T : ℝ) : AddCircle T)) t := by
    rw [← lintegral_indicator_one (e.measurable hs)]
    have hvol1 : (haarAddCircle (T := (1 : ℝ))) = volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    rw [hvol1, ← AddCircle.lintegral_preimage 1 0 _, zero_add,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      have he_t : e (t : AddCircle (1 : ℝ)) = ((t * T : ℝ) : AddCircle T) := by
        change homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne'
          (t : AddCircle (1 : ℝ)) = _
        rw [homeomorphAddCircle_apply_mk, inv_one, one_mul]
      by_cases hmem : ((t * T : ℝ) : AddCircle T) ∈ s
      · have hmem' : (t : AddCircle (1 : ℝ)) ∈ e ⁻¹' s := by simpa [he_t] using hmem
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
        simp only [Pi.one_apply]
      · have hmem' : (t : AddCircle (1 : ℝ)) ∉ e ⁻¹' s := by simpa [he_t] using hmem
        rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  let g : ℝ → ℝ≥0∞ :=
    (Set.Ioc (0 : ℝ) T).indicator (fun u ↦ s.indicator (1 : AddCircle T → ℝ≥0∞) (u : AddCircle T))
  have hg_meas : Measurable g :=
    ((measurable_const.indicator hs).comp AddCircle.measurable_mk').indicator measurableSet_Ioc
  have hg_eq1 : ∫⁻ u : ℝ, g u = ENNReal.ofReal T * haarAddCircle (e ⁻¹' s) := by
    have hsmul : ENNReal.ofReal T • Measure.map (· * T) volume = volume := by
      simpa [abs_of_pos hT_pos] using Real.smul_map_volume_mul_right hT_pos.ne'
    conv_lhs => rw [← hsmul]
    rw [lintegral_smul_measure, lintegral_map hg_meas (measurable_mul_const T), hLHS]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    dsimp only [g]
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · have htT : t * T ∈ Set.Ioc (0 : ℝ) T := by
        rw [Set.mem_Ioc] at ht ⊢
        exact ⟨mul_pos ht.1 hT_pos, (mul_le_iff_le_one_left hT_pos).mpr ht.2⟩
      rw [Set.indicator_of_mem htT, Set.indicator_of_mem ht]
    · have htT : t * T ∉ Set.Ioc (0 : ℝ) T := by
        rw [Set.mem_Ioc] at ht ⊢
        intro ⟨h1, h2⟩
        exact ht ⟨pos_of_mul_pos_left h1 hT_pos.le, (mul_le_iff_le_one_left hT_pos).mp h2⟩
      rw [Set.indicator_of_notMem htT, Set.indicator_of_notMem ht]
  have hg_eq2 : ∫⁻ u : ℝ, g u = ENNReal.ofReal T * haarAddCircle s := by
    dsimp only [g]
    rw [lintegral_indicator measurableSet_Ioc,
      show Set.Ioc (0 : ℝ) T = Set.Ioc (0 : ℝ) (0 + T) by rw [zero_add],
      AddCircle.lintegral_preimage T 0 _, AddCircle.volume_eq_smul_haarAddCircle,
      lintegral_smul_measure, lintegral_indicator_one hs, smul_eq_mul]
  have heq : ENNReal.ofReal T * haarAddCircle (e ⁻¹' s) = ENNReal.ofReal T * haarAddCircle s :=
    hg_eq1.symm.trans hg_eq2
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hT_pos).ne' ENNReal.ofReal_ne_top).mp heq

private lemma fourier_homeomorphAddCircle {T : ℝ} [hT : Fact (0 < T)] (k : ℤ)
    (y : AddCircle (1 : ℝ)) :
    fourier (T := T) k
        ((homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne').toMeasurableEquiv y) =
      fourier (T := (1 : ℝ)) k y := by
  refine QuotientAddGroup.induction_on y fun t ↦ ?_
  change fourier (T := T) k
      (homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne' (t : AddCircle (1 : ℝ))) = _
  rw [homeomorphAddCircle_apply_mk, inv_one, one_mul, fourier_coe_apply, fourier_coe_apply]
  congr 1
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
  push_cast
  field_simp [hTc]

/-- Strong-type `(p, p)` maximal inequality for Cesàro–Fejér means on `AddCircle T`
(`1 < p < ∞`), with a constant `C : ℝ≥0` independent of both the period `T > 0` and the
function `f`. -/
theorem exists_eLpNorm_iSup_circleCesaroMean_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) [Fact (0 < T)] (f : AddCircle T → ℂ), MemLp f p haarAddCircle →
      eLpNorm (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  obtain ⟨C, hC⟩ := eLpNorm_iSup_circleCesaroMean_one_le hp hp_top
  refine ⟨C, fun T hT f hf ↦ ?_⟩
  let e := (homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne').toMeasurableEquiv
  have he_mp : MeasurePreserving e haarAddCircle haarAddCircle :=
    measurePreserving_homeomorphAddCircle
  have hfe_mem : MemLp (f ∘ e) p haarAddCircle := hf.comp_measurePreserving he_mp
  have hcoeff : ∀ k : ℤ, fourierCoeff (f ∘ e) k = fourierCoeff f k := fun k ↦ by
    rw [fourierCoeff, fourierCoeff]
    have hfun : (fun y : AddCircle (1 : ℝ) ↦
        fourier (T := (1 : ℝ)) (-k) y • (f ∘ e) y) =
        fun y : AddCircle (1 : ℝ) ↦ fourier (T := T) (-k) (e y) • f (e y) := by
      ext y
      exact congrArg (· • f (e y)) (fourier_homeomorphAddCircle (-k) y).symm
    rw [hfun]
    exact he_mp.integral_comp' (fun x : AddCircle T ↦ fourier (T := T) (-k) x • f x)
  have hces : ∀ (N : ℕ) (y : AddCircle (1 : ℝ)),
      circleCesaroMean N (f ∘ e) y = circleCesaroMean N f (e y) := fun N y ↦ by
    rw [circleCesaroMean_eq_sum, circleCesaroMean_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k, fourier_homeomorphAddCircle k y]
  have hmax_comp :
      (fun y : AddCircle (1 : ℝ) ↦ ⨆ N : ℕ, ‖circleCesaroMean N (f ∘ e) y‖ₑ) =
        (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) ∘ e := by
    ext y
    simp only [Function.comp_apply, hces]
  have hmax_asm :
      AEStronglyMeasurable
        (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) haarAddCircle :=
    (measurable_iSup_circleCesaroMean f).aestronglyMeasurable
  calc eLpNorm (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) p haarAddCircle
      = eLpNorm ((fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) ∘ e)
          p haarAddCircle := (eLpNorm_comp_measurePreserving hmax_asm he_mp).symm
    _ = eLpNorm (fun y : AddCircle (1 : ℝ) ↦ ⨆ N : ℕ, ‖circleCesaroMean N (f ∘ e) y‖ₑ)
          p haarAddCircle := by rw [← hmax_comp]
    _ ≤ C * eLpNorm (f ∘ e) p haarAddCircle := hC (f ∘ e) hfe_mem
    _ = C * eLpNorm f p haarAddCircle := by
        rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable he_mp]

/-- `L²` specialization of `AddCircle.exists_eLpNorm_iSup_circleCesaroMean_le`. -/
theorem exists_eLpNorm_two_iSup_circleCesaroMean_le :
    ∃ C : ℝ≥0, ∀ (T : ℝ) [Fact (0 < T)] (f : AddCircle T → ℂ), MemLp f 2 haarAddCircle →
      eLpNorm (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) 2 haarAddCircle ≤
        C * eLpNorm f 2 haarAddCircle :=
  exists_eLpNorm_iSup_circleCesaroMean_le (by norm_num) ENNReal.ofNat_ne_top

/-- Squared-lintegral `L²` Cesàro–Fejér maximal inequality on `AddCircle T`, with a constant
`C : ℝ≥0` independent of `T > 0` and `f`. -/
theorem lintegral_iSup_circleCesaroMean_sq_le :
    ∃ C : ℝ≥0, ∀ (T : ℝ) [Fact (0 < T)] (f : AddCircle T → ℂ), MemLp f 2 haarAddCircle →
      ∫⁻ x : AddCircle T, (⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ) ^ 2 ∂haarAddCircle ≤
        C * ∫⁻ x : AddCircle T, ‖f x‖ₑ ^ 2 ∂haarAddCircle := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_two_iSup_circleCesaroMean_le
  refine ⟨C₀ ^ 2, fun T _ f hf ↦ ?_⟩
  have h := hC₀ T f hf
  have h2_ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne h2_top
      (measurable_iSup_circleCesaroMean f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne h2_top hf.aestronglyMeasurable] at h
  simp_rw [eNorm_eq_self, ENNReal.toReal_ofNat] at h
  have hsq := ENNReal.rpow_le_rpow h zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  have h2_cast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2_cast, ENNReal.rpow_natCast] at hsq
  rwa [ENNReal.coe_pow]

/-- Bochner `L²` maximal inequality for Cesàro–Fejér means on `AddCircle T`, with a constant
`C : ℝ≥0` independent of `T > 0` and `f`. -/
theorem exists_integral_iSup_circleCesaroMean_sq_le :
    ∃ C : ℝ≥0, ∀ (T : ℝ) [Fact (0 < T)] (f : AddCircle T → ℂ), MemLp f 2 haarAddCircle →
      ∫ x : AddCircle T, (⨆ N : ℕ, ‖circleCesaroMean N f x‖) ^ 2 ∂haarAddCircle ≤
        (C : ℝ) * ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle := by
  obtain ⟨C, hC⟩ := lintegral_iSup_circleCesaroMean_sq_le
  refine ⟨C, fun T _ f hf ↦ ?_⟩
  let Sₑ : AddCircle T → ℝ≥0∞ := fun x ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖ₑ
  let Sᵣ : AddCircle T → ℝ := fun x ↦ ⨆ N : ℕ, ‖circleCesaroMean N f x‖
  have hSₑ_meas : Measurable Sₑ := measurable_iSup_circleCesaroMean f
  have hbound : ∫⁻ x : AddCircle T, Sₑ x ^ 2 ∂haarAddCircle ≤
      (C : ℝ≥0∞) * ∫⁻ x : AddCircle T, ‖f x‖ₑ ^ 2 ∂haarAddCircle := hC T f hf
  have h2_cast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have hf_lt : ∫⁻ x : AddCircle T, ‖f x‖ₑ ^ 2 ∂haarAddCircle < ∞ := by
    have h2_ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hlt := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne h2_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at hlt
    have hlt2 := ENNReal.rpow_lt_top_of_nonneg zero_le_two hlt.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      at hlt2
    simpa only [h2_cast, ENNReal.rpow_natCast] using hlt2
  have hS_lt : ∫⁻ x : AddCircle T, Sₑ x ^ 2 ∂haarAddCircle < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf_lt)
  have hae_lt : ∀ᵐ x ∂haarAddCircle, Sₑ x < ∞ := by
    have hae2 := ae_lt_top' (hSₑ_meas.pow_const 2).aemeasurable hS_lt.ne
    refine hae2.mono fun x hx ↦ ?_
    by_contra! htop
    have htop' : Sₑ x = ∞ := top_le_iff.mp htop
    rw [htop'] at hx
    exact absurd hx (by simp)
  have hae_eq : ∀ᵐ x ∂haarAddCircle, Sᵣ x = (Sₑ x).toReal := by
    refine hae_lt.mono fun x hx ↦ ?_
    have hbdd : BddAbove (Set.range fun N : ℕ ↦ ‖circleCesaroMean N f x‖) := by
      refine ⟨(Sₑ x).toReal, ?_⟩
      rintro _ ⟨N, rfl⟩
      have hle := ENNReal.toReal_mono hx.ne (le_iSup (fun n ↦ ‖circleCesaroMean n f x‖ₑ) N)
      simpa [← ofReal_norm] using hle
    have hnonneg : 0 ≤ Sᵣ x := le_ciSup_of_le hbdd 0 (norm_nonneg _)
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun N ↦ ?_
      have hle := ENNReal.toReal_mono hx.ne (le_iSup (fun n ↦ ‖circleCesaroMean n f x‖ₑ) N)
      simpa [← ofReal_norm] using hle
    · rw [← ENNReal.ofReal_le_ofReal_iff hnonneg, ENNReal.ofReal_toReal hx.ne]
      refine iSup_le fun N ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd N)
  have hSᵣ_asm : AEStronglyMeasurable (fun x : AddCircle T ↦ Sᵣ x ^ 2) haarAddCircle :=
    ((hSₑ_meas.ennreal_toReal.pow_const 2).aestronglyMeasurable).congr
      (hae_eq.mono fun x hx ↦ by simp [hx])
  have hS_pt (x : AddCircle T) : ENNReal.ofReal (Sᵣ x ^ 2) ≤ Sₑ x ^ 2 := by
    rcases eq_or_ne (Sₑ x) ∞ with htop | hx_ne
    · simp [htop]
    · have hbdd : BddAbove (Set.range fun N : ℕ ↦ ‖circleCesaroMean N f x‖) := by
        refine ⟨(Sₑ x).toReal, ?_⟩
        rintro _ ⟨N, rfl⟩
        have hle := ENNReal.toReal_mono hx_ne (le_iSup (fun n ↦ ‖circleCesaroMean n f x‖ₑ) N)
        simpa [← ofReal_norm] using hle
      have hSᵣ_nonneg : 0 ≤ Sᵣ x := le_ciSup_of_le hbdd 0 (norm_nonneg _)
      have hle : Sᵣ x ≤ (Sₑ x).toReal := ciSup_le fun N ↦ by
        have h1 := ENNReal.toReal_mono hx_ne (le_iSup (fun n ↦ ‖circleCesaroMean n f x‖ₑ) N)
        simpa [← ofReal_norm] using h1
      rw [ENNReal.ofReal_pow hSᵣ_nonneg]
      gcongr
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hx_ne)
  have hS_int : Integrable (fun x : AddCircle T ↦ Sᵣ x ^ 2) haarAddCircle := by
    refine ⟨hSᵣ_asm, ?_⟩
    have heq : (fun x : AddCircle T ↦ ‖Sᵣ x ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal (Sᵣ x ^ 2) := by
      ext x
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    rw [HasFiniteIntegral, heq]
    exact (lintegral_mono hS_pt).trans_lt hS_lt
  have hf_sq_int : Integrable (fun x : AddCircle T ↦ ‖f x‖ ^ 2) haarAddCircle :=
    hf.integrable_norm_pow (by norm_num)
  have hLHS_eq :
      ENNReal.ofReal (∫ x : AddCircle T, Sᵣ x ^ 2 ∂haarAddCircle) =
        ∫⁻ x : AddCircle T, ENNReal.ofReal (Sᵣ x ^ 2) ∂haarAddCircle :=
    ofReal_integral_eq_lintegral_ofReal hS_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hRHS_eq :
      ENNReal.ofReal (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) =
        ∫⁻ x : AddCircle T, ‖f x‖ₑ ^ 2 ∂haarAddCircle := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _)),
    hLHS_eq, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, hRHS_eq]
  exact (lintegral_mono hS_pt).trans hbound

end MaximalBound

/-! ### 3. Lacunary $L^2$ Difference Square-Function Bound -/

section LacunarySquare

variable {T : ℝ} [Fact (0 < T)]

/-- Exact Fourier expansion of `circlePartialSum (M - 1) f - circleCesaroMean M f` for `1 ≤ M`.
-/
theorem circlePartialSum_sub_circleCesaroMean_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M : ℕ} (hM : 1 ≤ M) (f : AddCircle T → E) (x : AddCircle T) :
    circlePartialSum (M - 1) f x - circleCesaroMean M f x =
      ∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
        ((|(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) • (fourier k x • fourierCoeff f k) := by
  have hset : Finset.Icc (-((M - 1 : ℕ) : ℤ)) (M - 1 : ℕ) = Finset.Ioo (-(M : ℤ)) M := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioo]
    omega
  rw [circlePartialSum_apply, hset, circleCesaroMean_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc fourier k x • fourierCoeff f k -
          ((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) • (fourier k x • fourierCoeff f k)
      = (1 : ℂ) • (fourier k x • fourierCoeff f k) -
          ((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) • (fourier k x • fourierCoeff f k) := by
          rw [one_smul]
    _ = ((1 : ℂ) - ((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ)) • (fourier k x • fourierCoeff f k) :=
          (sub_smul _ _ _).symm
    _ = ((|(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) • (fourier k x • fourierCoeff f k) := by
          congr 1; push_cast; ring

private lemma integral_norm_finset_sum_fourier_sq (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x : AddCircle T, ‖∑ k ∈ S, c k • fourier k x‖ ^ 2 ∂haarAddCircle =
      ∑ k ∈ S, ‖c k‖ ^ 2 := by
  let P : AddCircle T → ℂ := fun x ↦ ∑ k ∈ S, c k • fourier k x
  have hP_cont : Continuous P := by dsimp only [P]; fun_prop
  have hP_bd (x : AddCircle T) : ‖P x‖ ≤ ∑ k ∈ S, ‖c k‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, mul_one]
  have hP_mem : MemLp P 2 haarAddCircle :=
    MemLp.of_bound hP_cont.aestronglyMeasurable (∑ k ∈ S, ‖c k‖) (ae_of_all _ hP_bd)
  have hparseval := hasSum_sq_fourierCoeff (hP_mem.toLp P)
  have hLHS :
      ∫ t : AddCircle T, ‖(hP_mem.toLp P) t‖ ^ 2 ∂haarAddCircle =
        ∫ x : AddCircle T, ‖P x‖ ^ 2 ∂haarAddCircle :=
    integral_congr_ae (hP_mem.coeFn_toLp.mono fun x hx ↦ by simp [hx])
  have hcoeff (i : ℤ) : fourierCoeff (hP_mem.toLp P) i = if i ∈ S then c i else 0 := by
    rw [fourierCoeff_congr_ae hP_mem.coeFn_toLp]
    have hsum_fn : P = ∑ k ∈ S, c k • ⇑(fourier (T := T) k) := by
      ext x; simp [P]
    have hint : ∀ k ∈ S, Integrable (c k • ⇑(fourier (T := T) k)) haarAddCircle :=
      fun k _ ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    rw [hsum_fn, congr_fun (fourierCoeff_sum S _ hint) i, Finset.sum_apply]
    simp_rw [fourierCoeff_const_smul, fourierCoeff_fourier, smul_eq_mul]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki.symm])
        (fun h ↦ absurd hi h)]
      simp [hi]
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [Pi.single_eq_of_ne (show i ≠ k from fun h ↦ hi (h ▸ hk))]]
      simp [hi]
  have hsum_eq :
      ∑' i : ℤ, ‖fourierCoeff (hP_mem.toLp P) i‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    have hcongr (i : ℤ) :
        ‖fourierCoeff (hP_mem.toLp P) i‖ ^ 2 = if i ∈ S then ‖c i‖ ^ 2 else 0 := by
      rw [hcoeff i]
      split_ifs <;> simp
    simp_rw [hcongr]
    rw [tsum_eq_sum (s := S) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
  rw [← hsum_eq, ← hLHS, hparseval.tsum_eq]

private lemma integral_norm_circlePartialSum_sub_circleCesaroMean_sq {M : ℕ} (hM : 1 ≤ M)
    (f : AddCircle T → ℂ) :
    ∫ x : AddCircle T, ‖circlePartialSum (M - 1) f x - circleCesaroMean M f x‖ ^ 2
        ∂haarAddCircle =
      ∑' k : ℤ,
        if k.natAbs < M then (|(k : ℝ)| / (M : ℝ)) ^ 2 * ‖fourierCoeff f k‖ ^ 2 else 0 := by
  let S : Finset ℤ := Finset.Ioo (-(M : ℤ)) M
  let c : ℤ → ℂ := fun k ↦ ((|(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k
  have hfun : (fun x : AddCircle T ↦ circlePartialSum (M - 1) f x - circleCesaroMean M f x) =
      fun x ↦ ∑ k ∈ S, c k • fourier k x := by
    ext x
    rw [circlePartialSum_sub_circleCesaroMean_eq_sum hM f x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, smul_eq_mul]
    ring
  rw [funext fun x ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (congr_fun hfun x),
    integral_norm_finset_sum_fourier_sq S c]
  have hite :
      (∑ k ∈ S, ‖c k‖ ^ 2) =
        ∑ k ∈ S, if k.natAbs < M then (|(k : ℝ)| / (M : ℝ)) ^ 2 * ‖fourierCoeff f k‖ ^ 2
          else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_nat : k.natAbs < M := by
      rw [Finset.mem_Ioo] at hk
      omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_nat h]
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hite]
  refine (tsum_eq_sum fun k hk ↦ ?_).symm
  have hk_not : ¬ k.natAbs < M := by
    rw [Finset.mem_Ioo] at hk
    omega
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk_not

private lemma pow_two_mul_le_of_lacunary {N : ℕ → ℕ} (hN_lac : ∀ s, 2 * N s ≤ N (s + 1))
    (s₀ r : ℕ) : 2 ^ r * N s₀ ≤ N (s₀ + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc 2 ^ (r + 1) * N s₀
        = 2 * (2 ^ r * N s₀) := by ring
      _ ≤ 2 * N (s₀ + r) := Nat.mul_le_mul_left 2 ih
      _ ≤ N (s₀ + r + 1) := hN_lac (s₀ + r)
      _ = N (s₀ + (r + 1)) := by ring_nf

private lemma exists_lt_of_lacunary {N : ℕ → ℕ} (hN_pos : ∀ s, 1 ≤ N s)
    (hN_lac : ∀ s, 2 * N s ≤ N (s + 1)) (m : ℕ) : ∃ s : ℕ, m < N s := by
  refine ⟨m, ?_⟩
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ^ m ≤ 2 ^ m * N 0 := Nat.le_mul_of_pos_right _ (hN_pos 0)
  have h3 : 2 ^ m * N 0 ≤ N (0 + m) := pow_two_mul_le_of_lacunary hN_lac 0 m
  rw [zero_add] at h3
  exact h1.trans_le (h2.trans h3)

/-- Finite-sum lacunary `L²` square-function bound for partial-sum–Cesàro differences on
`AddCircle T`. -/
theorem sum_integral_norm_circlePartialSum_sub_circleCesaroMean_sq_le {N : ℕ → ℕ}
    (hN_pos : ∀ s, 1 ≤ N s) (hN_lac : ∀ s, 2 * N s ≤ N (s + 1)) {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) (S : Finset ℕ) :
    ∑ s ∈ S, ∫ x : AddCircle T,
        ‖circlePartialSum (N s - 1) f x - circleCesaroMean (N s) f x‖ ^ 2 ∂haarAddCircle ≤
      4 / 3 * ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle := by
  let a : ℕ → ℤ → ℝ := fun s k ↦
    if k.natAbs < N s then (|(k : ℝ)| / (N s : ℝ)) ^ 2 * ‖fourierCoeff f k‖ ^ 2 else 0
  have ha_summable (s : ℕ) : Summable (a s) := by
    refine summable_of_ne_finset_zero (s := Finset.Ioo (-(N s : ℤ)) (N s)) fun k hk ↦ ?_
    have hk_not : ¬ k.natAbs < N s := by
      rw [Finset.mem_Ioo] at hk
      omega
    simp [a, hk_not]
  have hparseval_f :
      HasSum (fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ 2)
        (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) := by
    have hp := hasSum_sq_fourierCoeff (hf.toLp f)
    have hL : ∫ x : AddCircle T, ‖(hf.toLp f) x‖ ^ 2 ∂haarAddCircle =
        ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle :=
      integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp [hx])
    rw [hL] at hp
    refine hp.congr_fun fun k ↦ ?_
    rw [fourierCoeff_congr_ae hf.coeFn_toLp]
  have hf_summable : Summable fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ 2 := hparseval_f.summable
  have hswap :
      ∑ s ∈ S, ∫ x : AddCircle T,
          ‖circlePartialSum (N s - 1) f x - circleCesaroMean (N s) f x‖ ^ 2 ∂haarAddCircle =
        ∑' k : ℤ, ∑ s ∈ S, a s k := by
    simp_rw [fun s ↦ integral_norm_circlePartialSum_sub_circleCesaroMean_sq (hN_pos s) f]
    exact (Summable.tsum_finsetSum fun s _ ↦ ha_summable s).symm
  have hk_bound (k : ℤ) : ∑ s ∈ S, a s k ≤ (4 / 3 : ℝ) * ‖fourierCoeff f k‖ ^ 2 := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [a, Int.natAbs_zero, Int.cast_zero, abs_zero, zero_div, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, ite_self, Finset.sum_const_zero]
      positivity
    · let M : ℕ := S.sup id + 1
      let hex := exists_lt_of_lacunary hN_pos hN_lac k.natAbs
      let s₀ : ℕ := Nat.find hex
      have hs₀_lt : k.natAbs < N s₀ := Nat.find_spec hex
      let F : Finset ℕ := S.filter (fun s ↦ k.natAbs < N s)
      have hF_sum : ∑ s ∈ S, a s k =
          ∑ s ∈ F, (|(k : ℝ)| / (N s : ℝ)) ^ 2 * ‖fourierCoeff f k‖ ^ 2 := by
        dsimp only [F, a]
        rw [Finset.sum_filter]
      have hF_le : ∑ s ∈ F, (|(k : ℝ)| / (N s : ℝ)) ^ 2 * ‖fourierCoeff f k‖ ^ 2 ≤
          ∑ s ∈ F, (1 / 4 : ℝ) ^ (s - s₀) * ‖fourierCoeff f k‖ ^ 2 := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [Finset.mem_filter] at hs
        have hs₀_le : s₀ ≤ s := Nat.find_min' hex hs.2
        have hpow : (2 : ℝ) ^ (s - s₀) * (N s₀ : ℝ) ≤ (N s : ℝ) := by
          have h := pow_two_mul_le_of_lacunary hN_lac s₀ (s - s₀)
          rw [Nat.add_sub_of_le hs₀_le] at h
          exact_mod_cast h
        have hk_le_Ns₀ : |(k : ℝ)| ≤ (N s₀ : ℝ) := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast hs₀_lt.le
        have hNs_pos : (0 : ℝ) < N s := Nat.cast_pos.mpr (hN_pos s)
        have hratio : |(k : ℝ)| / (N s : ℝ) ≤ (1 / 2 : ℝ) ^ (s - s₀) := by
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s - s₀) := by positivity
          have hmul : |(k : ℝ)| * (2 : ℝ) ^ (s - s₀) ≤ (N s : ℝ) := by
            calc |(k : ℝ)| * (2 : ℝ) ^ (s - s₀)
                ≤ (N s₀ : ℝ) * (2 : ℝ) ^ (s - s₀) :=
                  mul_le_mul_of_nonneg_right hk_le_Ns₀ h2pos.le
              _ = (2 : ℝ) ^ (s - s₀) * (N s₀ : ℝ) := mul_comm _ _
              _ ≤ (N s : ℝ) := hpow
          have hdiv1 : |(k : ℝ)| ≤ (N s : ℝ) / (2 : ℝ) ^ (s - s₀) :=
            (le_div_iff₀ h2pos).mpr hmul
          have hdiv2 : |(k : ℝ)| / (N s : ℝ) ≤ ((N s : ℝ) / (2 : ℝ) ^ (s - s₀)) / (N s : ℝ) :=
            div_le_div_of_nonneg_right hdiv1 hNs_pos.le
          refine hdiv2.trans_eq ?_
          rw [one_div, inv_pow]
          field_simp [hNs_pos.ne', h2pos.ne']
        have hsq : (|(k : ℝ)| / (N s : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) ^ (s - s₀) := by
          calc (|(k : ℝ)| / (N s : ℝ)) ^ 2
              ≤ ((1 / 2 : ℝ) ^ (s - s₀)) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
            _ = (1 / 4 : ℝ) ^ (s - s₀) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have himg : ∑ s ∈ F, (1 / 4 : ℝ) ^ (s - s₀) * ‖fourierCoeff f k‖ ^ 2 =
          (∑ r ∈ F.image (· - s₀), (1 / 4 : ℝ) ^ r) * ‖fourierCoeff f k‖ ^ 2 := by
        rw [← Finset.sum_mul]
        congr 1
        refine (Finset.sum_image fun s₁ hs₁ s₂ hs₂ hsub ↦ ?_).symm
        rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
        have h1 : s₀ ≤ s₁ := Nat.find_min' hex hs₁.2
        have h2 : s₀ ≤ s₂ := Nat.find_min' hex hs₂.2
        omega
      have hsub : F.image (· - s₀) ⊆ Finset.range M := by
        intro r hr
        rw [Finset.mem_image] at hr
        rcases hr with ⟨s, hs, rfl⟩
        rw [Finset.mem_filter] at hs
        have hle_sup : s ≤ S.sup id := Finset.le_sup (f := id) hs.1
        rw [Finset.mem_range]
        dsimp only [M]
        omega
      have hgeom_le : ∑ r ∈ F.image (· - s₀), (1 / 4 : ℝ) ^ r ≤ 4 / 3 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M := by positivity
        have heq : ((1 / 4 : ℝ) ^ M - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := by
          ring
        rw [heq]
        linarith
      calc ∑ s ∈ S, a s k
          ≤ (∑ r ∈ F.image (· - s₀), (1 / 4 : ℝ) ^ r) * ‖fourierCoeff f k‖ ^ 2 :=
            (hF_sum ▸ hF_le).trans_eq himg
        _ ≤ (4 / 3 : ℝ) * ‖fourierCoeff f k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hgeom_le (sq_nonneg _)
  have hsum_lhs : Summable fun k : ℤ ↦ ∑ s ∈ S, a s k :=
    summable_sum fun s _ ↦ ha_summable s
  have hsum_rhs : Summable fun k : ℤ ↦ (4 / 3 : ℝ) * ‖fourierCoeff f k‖ ^ 2 :=
    hf_summable.mul_left (4 / 3)
  calc ∑ s ∈ S, ∫ x : AddCircle T,
          ‖circlePartialSum (N s - 1) f x - circleCesaroMean (N s) f x‖ ^ 2 ∂haarAddCircle
      = ∑' k : ℤ, ∑ s ∈ S, a s k := hswap
    _ ≤ ∑' k : ℤ, (4 / 3 : ℝ) * ‖fourierCoeff f k‖ ^ 2 :=
        hsum_lhs.tsum_le_tsum hk_bound hsum_rhs
    _ = (4 / 3 : ℝ) * ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle := by
        rw [tsum_mul_left, hparseval_f.tsum_eq]

/-- Summability of the lacunary `L²` square-function terms for partial-sum–Cesàro differences on
`AddCircle T`. -/
theorem summable_integral_norm_circlePartialSum_sub_circleCesaroMean_sq {N : ℕ → ℕ}
    (hN_pos : ∀ s, 1 ≤ N s) (hN_lac : ∀ s, 2 * N s ≤ N (s + 1)) {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) :
    Summable fun s : ℕ ↦ ∫ x : AddCircle T,
      ‖circlePartialSum (N s - 1) f x - circleCesaroMean (N s) f x‖ ^ 2 ∂haarAddCircle :=
  summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (sum_integral_norm_circlePartialSum_sub_circleCesaroMean_sq_le hN_pos hN_lac hf)

/-- Lacunary `L²` square-function bound: if `1 ≤ N s` and `2 * N s ≤ N (s + 1)` for all `s`,
then `∑' s : ℕ, ∫ x, ‖circlePartialSum (N s - 1) f x - circleCesaroMean (N s) f x‖ ^ 2 ≤
4 / 3 * ∫ x, ‖f x‖ ^ 2` for every `f ∈ L²(AddCircle T)`. -/
theorem tsum_integral_norm_circlePartialSum_sub_circleCesaroMean_sq {N : ℕ → ℕ}
    (hN_pos : ∀ s, 1 ≤ N s) (hN_lac : ∀ s, 2 * N s ≤ N (s + 1)) {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) :
    ∑' s : ℕ, ∫ x : AddCircle T,
        ‖circlePartialSum (N s - 1) f x - circleCesaroMean (N s) f x‖ ^ 2 ∂haarAddCircle ≤
      4 / 3 * ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle :=
  Real.tsum_le_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (sum_integral_norm_circlePartialSum_sub_circleCesaroMean_sq_le hN_pos hN_lac hf)

end LacunarySquare

end AddCircle
