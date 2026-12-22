module

public import PaperLib.InformationTheory.RateDistortion.EuclideanCoding
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.RateDistortion.GaussianExt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Gaussian Rate–Distortion Function

This module completes the Euclidean Gaussian rate–distortion benchmark on `ℝ` by combining the
forward Gaussian test-channel coupling with finite-cell quantization achievability and Shannon's
general block-code converse specialized to the canonical scalar Gaussian rate–distortion function
from `PaperLib.InformationTheory.RateDistortion.GaussianExt`:

- **Forward Gaussian test-channel coupling**:
  `InformationTheory.gaussianForwardCoupling` constructs the backward-additive Gaussian coupling
  with first marginal `gaussianReal m v`, MSE at most `d`, and mutual information equal to
  `2⁻¹ * max 0 (log (v / d))`.
- **Scalar Gaussian operational rate–distortion theorem**:
  `InformationTheory.operationalEuclideanRD_gaussianReal` proves
  `operationalEuclideanRD (gaussianReal m v) D = ENNReal.ofReal (2⁻¹ * max 0 (logb 2 (v / D)))`,
  together with the non-vacuous strict-separation witness
  `InformationTheory.exists_gaussianReal_operationalEuclideanRD_strict_separation`.

## Main declarations

- `InformationTheory.gaussianForwardCoupling`, `InformationTheory.gaussianForwardCoupling_def`,
  `InformationTheory.instIsProbabilityMeasureGaussianForwardCoupling`,
  `InformationTheory.fst_gaussianForwardCoupling`,
  `InformationTheory.memLp_snd_gaussianForwardCoupling`,
  `InformationTheory.integral_sq_sub_gaussianForwardCoupling`,
  `InformationTheory.mutualInfo_gaussianForwardCoupling`
- `InformationTheory.operationalEuclideanRD_gaussianReal`
- `InformationTheory.exists_gaussianReal_operationalEuclideanRD_strict_separation`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Forward Gaussian test channel and operational rate–distortion theorem on `ℝ` -/

section ScalarGaussianBenchmark

/-- Forward Gaussian rate–distortion test channel coupling `(X, Y)` for source `gaussianReal m v`
at MSE level `d`: if `d < v`, `Y ~ gaussianReal m (v - d.toNNReal)` and `X = Y + N` with
independent `N ~ gaussianReal 0 d.toNNReal`; if `v ≤ d`, `Y = m` deterministically. -/
@[expose] def gaussianForwardCoupling (m : ℝ) (v : ℝ≥0) (d : ℝ) : Measure (ℝ × ℝ) :=
  if d < v then
    ((gaussianReal m (v - d.toNNReal)).prod (gaussianReal 0 d.toNNReal)).map
      fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)
  else
    (gaussianReal m v).map fun x : ℝ ↦ (x, m)

/-- Definitional unfolding of `gaussianForwardCoupling`. -/
theorem gaussianForwardCoupling_def (m : ℝ) (v : ℝ≥0) (d : ℝ) :
    gaussianForwardCoupling m v d =
      if d < v then
        ((gaussianReal m (v - d.toNNReal)).prod (gaussianReal 0 d.toNNReal)).map
          fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)
      else
        (gaussianReal m v).map fun x : ℝ ↦ (x, m) := rfl

/-- `gaussianForwardCoupling m v d` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureGaussianForwardCoupling (m : ℝ) (v : ℝ≥0) (d : ℝ) :
    IsProbabilityMeasure (gaussianForwardCoupling m v d) := by
  rw [gaussianForwardCoupling_def]
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_fst.add measurable_snd).prodMk measurable_fst).aemeasurable).mpr inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff
      (measurable_id.prodMk measurable_const).aemeasurable).mpr inferInstance

/-- First marginal of `gaussianForwardCoupling m v d` equals the source law `gaussianReal m v`. -/
theorem fst_gaussianForwardCoupling (m : ℝ) (v : ℝ≥0) (d : ℝ) :
    (gaussianForwardCoupling m v d).fst = gaussianReal m v := by
  rw [gaussianForwardCoupling_def]
  split_ifs with hdv
  · have hmeas : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) :=
      (measurable_fst.add measurable_snd).prodMk measurable_fst
    rw [Measure.fst, Measure.map_map measurable_fst hmeas]
    change ((gaussianReal m (v - d.toNNReal)).prod (gaussianReal 0 d.toNNReal)).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2) = gaussianReal m v
    change (gaussianReal m (v - d.toNNReal)) ∗ (gaussianReal 0 d.toNNReal) = gaussianReal m v
    rw [gaussianReal_conv_gaussianReal, add_zero,
      tsub_add_cancel_of_le (Real.toNNReal_le_iff_le_coe.mpr hdv.le)]
  · have hcomp : Prod.fst ∘ (fun x : ℝ ↦ (x, m)) = id := rfl
    have hm_pair : Measurable fun x : ℝ ↦ (x, m) := measurable_id.prodMk measurable_const
    rw [Measure.fst, Measure.map_map measurable_fst hm_pair, hcomp, Measure.map_id]

/-- Second coordinate `Prod.snd` belongs to `L²(gaussianForwardCoupling m v d)`. -/
theorem memLp_snd_gaussianForwardCoupling (m : ℝ) (v : ℝ≥0) (d : ℝ) :
    MemLp Prod.snd 2 (gaussianForwardCoupling m v d) := by
  rw [gaussianForwardCoupling_def]
  split_ifs
  · refine (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
      ((measurable_fst.add measurable_snd).prodMk measurable_fst).aemeasurable).mpr ?_
    exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      MeasureTheory.measurePreserving_fst
  · refine (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
      (measurable_id.prodMk measurable_const).aemeasurable).mpr ?_
    exact memLp_const m

/-- Expected squared error of `gaussianForwardCoupling m v d` equals `min (max d 0) v ≤ max d 0`. -/
theorem integral_sq_sub_gaussianForwardCoupling (m : ℝ) (v : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) :
    ∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ^ 2 ∂(gaussianForwardCoupling m v d) = min d (v : ℝ) := by
  rw [gaussianForwardCoupling_def]
  split_ifs with hdv
  · have hmeas : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) :=
      (measurable_fst.add measurable_snd).prodMk measurable_fst
    rw [min_eq_left hdv.le, integral_map hmeas.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    have hsimp : (fun p : ℝ × ℝ ↦ ‖(p.1 + p.2) - p.1‖ ^ 2) = fun p : ℝ × ℝ ↦ p.2 ^ 2 := by
      ext p; simp [Real.norm_eq_abs]
    rw [hsimp, integral_prod _ (by
      have hmem : MemLp (fun p : ℝ × ℝ ↦ p.2) 2
          ((gaussianReal m (v - d.toNNReal)).prod (gaussianReal 0 d.toNNReal)) :=
        (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
          MeasureTheory.measurePreserving_snd
      exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem)]
    simp only [integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_sq_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.coe_toNNReal d hd]
  · have hvd : (v : ℝ) ≤ d := not_lt.mp hdv
    have hm_pair : Measurable fun x : ℝ ↦ (x, m) := measurable_id.prodMk measurable_const
    have hdist_meas : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2 :=
      ((measurable_fst.sub measurable_snd).norm).pow_const 2
    rw [min_eq_right hvd, integral_map hm_pair.aemeasurable hdist_meas.aestronglyMeasurable]
    have hsimp : (fun x : ℝ ↦ ‖x - m‖ ^ 2) = fun x : ℝ ↦ (x - m) ^ 2 := by
      ext x; simp [Real.norm_eq_abs]
    rw [hsimp]
    have hm : (gaussianReal m v)[id] = m := integral_id_gaussianReal
    have hv' := variance_eq_integral (μ := gaussianReal m v) measurable_id.aemeasurable
    rw [variance_id_gaussianReal, hm] at hv'
    exact hv'.symm

/-- Mutual information of `gaussianForwardCoupling m v d` (`v ≠ 0`, `0 < d`) equals
`ENNReal.ofReal (2⁻¹ * max 0 (Real.log ((v : ℝ) / d)))`. -/
theorem mutualInfo_gaussianForwardCoupling (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {d : ℝ} (hd : 0 < d) :
    mutualInfo (gaussianForwardCoupling m v d) =
      ENNReal.ofReal (2⁻¹ * max 0 (Real.log ((v : ℝ) / d))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rcases le_or_gt (v : ℝ) d with hvd | hdv
  · have hnp : Real.log ((v : ℝ) / d) ≤ 0 :=
      Real.log_nonpos (div_pos hv_pos hd).le ((div_le_one hd).mpr hvd)
    rw [max_eq_left hnp, mul_zero, ENNReal.ofReal_zero]
    have hfc_eq : gaussianForwardCoupling m v d = (gaussianReal m v).map fun x : ℝ ↦ (x, m) := by
      rw [gaussianForwardCoupling_def]; split_ifs <;> first | rfl | (exfalso; linarith)
    rw [hfc_eq, ← Measure.prod_dirac m]
    exact mutualInfo_prod (gaussianReal m v) (Measure.dirac m)
  · have hnn_log : 0 ≤ Real.log ((v : ℝ) / d) := Real.log_nonneg ((one_le_div hd).mpr hdv.le)
    rw [max_eq_right hnn_log, gaussianForwardCoupling_def]
    simp only [hdv, ↓reduceIte]
    have hdNN_ne : d.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hd).ne'
    have hsum : v - d.toNNReal + d.toNNReal = v :=
      tsub_add_cancel_of_le (Real.toNNReal_le_iff_le_coe.mpr hdv.le)
    simpa only [hsum, Real.coe_toNNReal d hd.le] using
      RateDistortion.mutualInfo_gaussianReal_backwardCoupling m (v - d.toNNReal) hdNN_ne

/-- **Scalar Gaussian operational rate–distortion theorem**: for any mean `m : ℝ`, positive
variance `v : ℝ≥0`, and distortion threshold `D > 0`,
`operationalEuclideanRD (gaussianReal m v) D = ENNReal.ofReal (2⁻¹ * max 0 (Real.logb 2 (v / D)))`.
-/
theorem operationalEuclideanRD_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {D : ℝ} (hD : 0 < D) :
    operationalEuclideanRD (gaussianReal m v) D =
      ENNReal.ofReal (2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : operationalEuclideanRD (gaussianReal m v) D ≤
      ENNReal.ofReal (2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D))) := by
    have h2P : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal' 2 (by norm_num)
    have hdim : 0 < Module.finrank ℝ ℝ := by simp
    have hR0 : 0 ≤ 2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D)) := by positivity
    have hmse : ∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ^ 2 ∂(gaussianForwardCoupling m v D) ≤
        (Module.finrank ℝ ℝ : ℝ) * D := by
      rw [integral_sq_sub_gaussianForwardCoupling m v hD.le, Module.finrank_self, Nat.cast_one,
        one_mul]
      exact min_le_left D (v : ℝ)
    have hmi : mutualInfo (gaussianForwardCoupling m v D) ≤
        ENNReal.ofReal ((Module.finrank ℝ ℝ : ℝ) * Real.log 2 *
          (2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D)))) := by
      rw [mutualInfo_gaussianForwardCoupling m hv hD, Module.finrank_self, Nat.cast_one, one_mul]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rcases le_or_gt (Real.log ((v : ℝ) / D)) 0 with hnp | hnn
      · have hnpb : Real.logb 2 ((v : ℝ) / D) ≤ 0 := by
          rw [Real.logb]; exact div_nonpos_of_nonpos_of_nonneg hnp hlog2.le
        rw [max_eq_left hnp, max_eq_left hnpb, mul_zero, mul_zero]
      · have hnnb : 0 ≤ Real.logb 2 ((v : ℝ) / D) := by
          rw [Real.logb]; exact div_nonneg hnn.le hlog2.le
        rw [max_eq_right hnn.le, max_eq_right hnnb, Real.logb]
        field_simp [hlog2.ne']
    exact operationalEuclideanRD_le_of_coupling h2P hdim (fst_gaussianForwardCoupling m v D)
      (memLp_snd_gaussianForwardCoupling m v D) hR0 hmse hmi
  have hge : ENNReal.ofReal (2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D))) ≤
      operationalEuclideanRD (gaussianReal m v) D := by
    refine le_operationalEuclideanRD fun R hR ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨_, M, C, hM_ge1, hrate, hdist⟩ := isAchievableEuclideanRDRate_iff.mp hR
    have h2P : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal' 2 (by norm_num)
    have happrox : ∀ ε > 0, 2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / (D + ε))) ≤ R + ε := by
      intro ε hε
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hrate ε hε)
      obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hdist ε hε)
      let n : ℕ := max 1 (max m₀ m₁)
      have hn1 : 1 ≤ n := le_max_left 1 _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hMn : 1 ≤ M n := hM_ge1 n hn1
      have hr_n : Real.logb 2 (M n) / (n : ℝ) ≤ R + ε := by
        have h := hm₀ n ((le_max_left m₀ m₁).trans (le_max_right 1 _))
        simpa [Module.finrank_self] using h
      have hd_n : euclideanBlockMSE (gaussianReal m v) (C n) ≤ D + ε :=
        hm₁ n ((le_max_right m₀ m₁).trans (le_max_right 1 _))
      let B : RateDistortion.BlockSourceCode ℝ ℝ (M n) n :=
        ⟨(C n).encoder, (C n).decoder, (C n).measurable_encoder⟩
      have hadm : B.IsAdmissible (gaussianReal m v) (fun x y : ℝ ↦ (x - y) ^ 2) (D + ε) := by
        rw [RateDistortion.BlockSourceCode.isAdmissible_iff,
          RateDistortion.BlockSourceCode.expectedDistortion_def]
        have hcoord : ∀ t : Fin n,
            RateDistortion.expectedDistortion (fun x y : ℝ ↦ (x - y) ^ 2)
                ((Measure.pi fun _ : Fin n ↦ gaussianReal m v).map
                  fun x ↦ (x t, B.reconstruct x t)) =
              ENNReal.ofReal (∫ x : Fin n → ℝ, ‖x t - ((C n).decoder ((C n).encoder x)) t‖ ^ 2
                ∂(Measure.pi fun _ : Fin n ↦ gaussianReal m v)) := by
          intro t
          have hpair : Measurable fun x : Fin n → ℝ ↦ (x t, B.reconstruct x t) :=
            (measurable_pi_apply t).prodMk ((measurable_pi_apply t).comp B.measurable_reconstruct)
          have hsq : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) ^ 2) :=
            ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).pow_const 2)
          rw [RateDistortion.expectedDistortion_def, lintegral_map hsq hpair,
            ofReal_integral_eq_lintegral_ofReal (integrable_euclideanBlockMSE_coord h2P (C n) t)
              (ae_of_all _ fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun x ↦ ?_
          simp [B, RateDistortion.BlockSourceCode.reconstruct_apply, Real.norm_eq_abs]
        simp_rw [hcoord]
        rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _,
          show ((n : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((n : ℝ)⁻¹) by
            rw [ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast],
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmse_eq : euclideanBlockMSE (gaussianReal m v) (C n) =
            (n : ℝ)⁻¹ * ∑ t : Fin n,
              ∫ x : Fin n → ℝ, ‖x t - ((C n).decoder ((C n).encoder x)) t‖ ^ 2
                ∂(Measure.pi fun _ : Fin n ↦ gaussianReal m v) := by
          simpa [Module.finrank_self] using euclideanBlockMSE_eq_sum h2P (C n)
        exact hmse_eq ▸ hd_n
      have hconv := B.rateDistortionBits_le_rateBits (by omega) (by omega) (gaussianReal m v)
        (fun x y : ℝ ↦ (x - y) ^ 2) (by linarith) hadm
      rw [RateDistortion.rateDistortionBits_def,
        RateDistortion.rateDistortion_gaussianReal m v (by linarith),
        Real.posLog_apply, RateDistortion.BlockSourceCode.rateBits_def,
        ← ENNReal.ofReal_div_of_pos hlog2] at hconv
      have hrate_nn : 0 ≤ Real.logb 2 (M n) / (n : ℝ) :=
        div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hMn)) hn_pos.le
      have hreal := (ENNReal.ofReal_le_ofReal_iff hrate_nn).mp hconv
      have hEq : 2⁻¹ * max 0 (Real.log ((v : ℝ) / (D + ε))) / Real.log 2 =
          2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / (D + ε))) := by
        rcases le_or_gt (Real.log ((v : ℝ) / (D + ε))) 0 with hnp | hnn
        · rw [max_eq_left hnp, mul_zero, zero_div, Real.logb,
            max_eq_left (div_nonpos_of_nonpos_of_nonneg hnp hlog2.le), mul_zero]
        · rw [max_eq_right hnn.le, Real.logb,
            max_eq_right (div_nonneg hnn.le hlog2.le)]; ring
      exact (hEq ▸ hreal).trans hr_n
    let g : ℝ → ℝ := fun ε ↦ 2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / (D + ε)))
    have hg_cont : ContinuousAt g 0 := by
      have hdiv_cont : ContinuousAt (fun ε : ℝ ↦ (v : ℝ) / (D + ε)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using hD.ne')
      have hdiv_pos : (v : ℝ) / (D + 0) ≠ 0 := by simpa using (div_pos hv_pos hD).ne'
      have hlog_cont : ContinuousAt (fun ε : ℝ ↦ Real.logb 2 ((v : ℝ) / (D + ε))) 0 :=
        (ContinuousAt.comp' (f := fun ε : ℝ ↦ (v : ℝ) / (D + ε))
          (Real.continuousAt_log hdiv_pos) hdiv_cont).div_const (Real.log 2)
      exact (continuousAt_const.sup hlog_cont).const_mul (2⁻¹ : ℝ)
    have hlim_le : g 0 ≤ R := by
      have htend_l : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
        hg_cont.continuousWithinAt
      have htend_r : Tendsto (fun ε : ℝ ↦ R + ε) (𝓝[>] 0) (𝓝 (R + 0)) :=
        (continuous_const.add continuous_id).continuousAt.continuousWithinAt
      have hev : (fun ε : ℝ ↦ g ε) ≤ᶠ[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ R + ε :=
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ happrox ε hε
      simpa only [add_zero] using le_of_tendsto_of_tendsto htend_l htend_r hev
    simpa only [g, add_zero] using hlim_le
  exact le_antisymm hle hge

/-- Intended-domain non-vacuity and strict separation witness for `operationalEuclideanRD` on a
non-degenerate real Gaussian `gaussianReal 0 4`:
`0 < operationalEuclideanRD (gaussianReal 0 4) 2 < operationalEuclideanRD (gaussianReal 0 4) 1 < ∞`.
-/
theorem exists_gaussianReal_operationalEuclideanRD_strict_separation :
    let P := gaussianReal 0 4
    operationalEuclideanRD P 1 = ENNReal.ofReal 1 ∧
      operationalEuclideanRD P 2 = ENNReal.ofReal (1 / 2) ∧
      0 < operationalEuclideanRD P 2 ∧
      operationalEuclideanRD P 2 < operationalEuclideanRD P 1 ∧
      operationalEuclideanRD P 1 < ∞ := by
  have hv : (4 : ℝ≥0) ≠ 0 := by norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1 : operationalEuclideanRD (gaussianReal 0 4) 1 = ENNReal.ofReal 1 := by
    rw [operationalEuclideanRD_gaussianReal 0 hv zero_lt_one]
    have hlog : Real.logb 2 (((4 : ℝ≥0) : ℝ) / 1) = 2 := by
      rw [NNReal.coe_ofNat, div_one, Real.logb, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog2]
    rw [hlog, max_eq_right (by norm_num)]
    norm_num
  have h2 : operationalEuclideanRD (gaussianReal 0 4) 2 = ENNReal.ofReal (1 / 2) := by
    rw [operationalEuclideanRD_gaussianReal 0 hv (by norm_num)]
    have hlog : Real.logb 2 (((4 : ℝ≥0) : ℝ) / 2) = 1 := by
      rw [NNReal.coe_ofNat, show (4 : ℝ) / 2 = (2 : ℝ) by norm_num, Real.logb, div_self hlog2]
    rw [hlog, max_eq_right (by norm_num)]
    norm_num
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [h2]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [h1, h2]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  · rw [h1]; exact ENNReal.ofReal_lt_top

end ScalarGaussianBenchmark

end InformationTheory

end
