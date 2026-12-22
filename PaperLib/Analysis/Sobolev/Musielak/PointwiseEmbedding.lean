/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.ConjugateScaling
public import PaperLib.Analysis.MusielakSobolev.FractionalSpace
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import PaperLib.Analysis.Sobolev.Musielak.LipschitzMeasureDensity
import PaperLib.Analysis.Sobolev.Musielak.PointwiseHedberg
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pointwise Hedberg--Orlicz Embedding Bounds on Ahlfors-Regular Domains

Pointwise almost-everywhere Hedberg--Orlicz bounds connecting dyadic ball-intersection averages,
two-point `(A1)` modular estimates, and the Hardy--Littlewood maximal function of the Gagliardo
slice on measurable domains `Ω ⊆ ℝ^d` satisfying a uniform Ahlfors lower ball density condition:

1. **Diagonal linear domination (`abs_le_one_add_inv_mul_diagTrace`)**: under lower scaling `ℓ > 1`
   and uniform unit lower bound `C₁ > 0`, `|t| ≤ 1 + C₁⁻¹ * G(y, y, |t|)`.
2. **Base-scale ball-average bound (`abs_setAverage_ball_inter_le_of_modular_le_one`)**: controls
   `|⨍_{B(x, r) ∩ Ω} w|` uniformly whenever
   `genMusielakModular (diagTrace G) w (volume.restrict Ω) ≤ 1`.
3. **Pointwise Hedberg--Orlicz maximal bound (`ae_pointwise_hedberg_bound`)**: combines Lebesgue
   differentiation on `B(x, 2^{-k} R₀) ∩ Ω`, dyadic telescoping, the two-point `(A1)` key estimate
   at exponent `1 / θ` (`θ = (1 + ℓ) / 2`), dyadic Hedberg--Orlicz summation, and the `L^θ`
   Hardy--Littlewood maximal inequality on `ℝ^d` to bound `|w x|` a.e. on `Ω` by
   `A₀ + A₁ * (\widehat{G}_x^*)⁻¹(K_max ^ θ * (M x) ^ θ)`.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

namespace PaperLib.MeasureTheory

open Filter Function _root_.MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

noncomputable section
public section

private lemma volume_ball_euclidean_eq_ofReal' {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have hball : volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x hr
  rw [hball, ENNReal.ofReal_mul (pow_nonneg hr.le d),
    Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- Linear pointwise domination by the diagonal trace under lower scaling `1 < ℓ ≤ m` and uniform
lower unit bound `C₁ > 0`. -/
theorem abs_le_one_add_inv_mul_diagTrace {d : ℕ} {ℓ m C₁ C₂ : ℝ}
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hC₁ : 0 < C₁)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G))
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    |t| ≤ 1 + C₁⁻¹ * diagTrace G y |t| := by
  have hGnn : 0 ≤ diagTrace G y |t| := (hG.diagTrace.isNFunction y).nonneg _
  rcases le_or_gt |t| 1 with ht | ht
  · exact ht.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hC₁.le) hGnn))
  · have hsc_y := (hasScalingBounds_iff.1 (hsc.diagTrace_univ y (mem_univ y))
      1 zero_le_one |t| (abs_nonneg t)).1
    have hunit : C₁ ≤ diagTrace G y 1 := ((hb.diagTrace_univ).2.2 y (mem_univ y)).1
    have hpow : |t| ≤ |t| ^ ℓ := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht.le hℓ.le
    have hlow : C₁ * |t| ≤ diagTrace G y |t| := by
      rw [simonenkoLower_of_one_le hℓm ht.le, one_mul] at hsc_y
      have h2 : C₁ * |t| ^ ℓ ≤ diagTrace G y |t| :=
        calc
          C₁ * |t| ^ ℓ = |t| ^ ℓ * C₁ := mul_comm _ _
          _ ≤ |t| ^ ℓ * diagTrace G y 1 :=
                mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg (abs_nonneg t) ℓ)
          _ ≤ diagTrace G y |t| := hsc_y
      exact (mul_le_mul_of_nonneg_left hpow hC₁.le).trans h2
    have hdiv : |t| ≤ C₁⁻¹ * diagTrace G y |t| := (le_inv_mul_iff₀ hC₁).2 hlow
    exact hdiv.trans (le_add_of_nonneg_left zero_le_one)

/-- Uniform bound on the base-scale average `|⨍_{B(x, r) ∩ Ω} w|` when the diagonal modular
`genMusielakModular (diagTrace G) w (volume.restrict Ω)` is at most `1`. -/
theorem abs_setAverage_ball_inter_le_of_modular_le_one
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {ℓ m C₁ C₂ r c : ℝ}
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hC₁ : 0 < C₁) (hr : 0 < r) (hc : 0 < c)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G))
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdens : ENNReal.ofReal c * volume (Metric.ball x r) ≤ volume (Metric.ball x r ∩ Ω))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmod : genMusielakModular (diagTrace G) w (volume.restrict Ω) ≤ 1) :
    let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    |⨍ y in Metric.ball x r ∩ Ω, w y ∂volume| ≤ 1 + (C₁ * c * (r ^ d * ω))⁻¹ := by
  dsimp only
  set B := Metric.ball x r
  set E := B ∩ Ω
  set ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume x hr
  have hE_pos : 0 < volume E :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' hB_pos.ne') hdens
  have hE_top : volume E ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hB_eq : volume B = ENNReal.ofReal (r ^ d * ω) := volume_ball_euclidean_eq_ofReal' x hr
  have hE_low : ENNReal.ofReal (c * (r ^ d * ω)) ≤ volume E := by
    rw [ENNReal.ofReal_mul hc.le, ← hB_eq]; exact hdens
  have hE_inv : (volume E)⁻¹ ≤ ENNReal.ofReal (c * (r ^ d * ω))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    exact ENNReal.inv_le_inv.2 hE_low
  have hpt : ∀ y, ENNReal.ofReal |w y| ≤
      1 + ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal (diagTrace G y ‖w y‖) := fun y ↦ by
    have hnn := (hG.diagTrace.isNFunction y).nonneg |w y|
    rw [Real.norm_eq_abs, ← ENNReal.ofReal_mul (inv_nonneg.2 hC₁.le), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg (inv_nonneg.2 hC₁.le) hnn)]
    exact ENNReal.ofReal_le_ofReal (abs_le_one_add_inv_mul_diagTrace hℓ hℓm hC₁ hG hsc hb y (w y))
  have hlint_le : ∫⁻ y in E, ENNReal.ofReal |w y| ∂volume ≤
      volume E + ENNReal.ofReal C₁⁻¹ := by
    calc
      ∫⁻ y in E, ENNReal.ofReal |w y| ∂volume
          ≤ ∫⁻ y in E, (1 + ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal (diagTrace G y ‖w y‖)) ∂volume :=
            lintegral_mono hpt
      _ = (∫⁻ _ in E, (1 : ℝ≥0∞) ∂volume) +
            ∫⁻ y in E, ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal (diagTrace G y ‖w y‖) ∂volume :=
            lintegral_add_left measurable_const _
      _ = volume E + ENNReal.ofReal C₁⁻¹ *
            ∫⁻ y in E, ENNReal.ofReal (diagTrace G y ‖w y‖) ∂volume := by
            rw [setLIntegral_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ volume E + ENNReal.ofReal C₁⁻¹ * 1 := by
            refine add_le_add le_rfl (mul_le_mul_right ?_ _)
            calc
              ∫⁻ y in E, ENNReal.ofReal (diagTrace G y ‖w y‖) ∂volume
                  ≤ ∫⁻ y in Ω, ENNReal.ofReal (diagTrace G y ‖w y‖) ∂volume :=
                    lintegral_mono_set inter_subset_right
              _ = genMusielakModular (diagTrace G) w (volume.restrict Ω) :=
                    (genMusielakModular_def _ _ _).symm
              _ ≤ 1 := hmod
      _ = volume E + ENNReal.ofReal C₁⁻¹ := by rw [mul_one]
  have havg_enn : ENNReal.ofReal |⨍ y in E, w y ∂volume| ≤
      ENNReal.ofReal (1 + (C₁ * c * (r ^ d * ω))⁻¹) := by
    have hm_pos : 0 < volume.real E := ENNReal.toReal_pos hE_pos.ne' hE_top
    have havg_eq : ENNReal.ofReal |⨍ y in E, w y ∂volume| =
        (volume E)⁻¹ * ENNReal.ofReal |∫ y in E, w y ∂volume| := by
      rw [setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hm_pos),
        ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le), ENNReal.ofReal_inv_of_pos hm_pos,
        Measure.real, ENNReal.ofReal_toReal hE_top]
    calc
      ENNReal.ofReal |⨍ y in E, w y ∂volume|
          = (volume E)⁻¹ * ENNReal.ofReal |∫ y in E, w y ∂volume| := havg_eq
      _ ≤ (volume E)⁻¹ * ∫⁻ y in E, ENNReal.ofReal |w y| ∂volume := by
            refine mul_le_mul_right ?_ _
            simpa only [Real.eNorm_eq_ofReal_abs] using
              eNorm_integral_le_lintegral_eNorm (μ := volume.restrict E) w
      _ ≤ (volume E)⁻¹ * (volume E + ENNReal.ofReal C₁⁻¹) := mul_le_mul_right hlint_le _
      _ = 1 + (volume E)⁻¹ * ENNReal.ofReal C₁⁻¹ := by
            rw [mul_add, ENNReal.inv_mul_cancel hE_pos.ne' hE_top]
      _ ≤ 1 + ENNReal.ofReal (c * (r ^ d * ω))⁻¹ * ENNReal.ofReal C₁⁻¹ :=
            add_le_add le_rfl (mul_le_mul_left hE_inv _)
      _ = ENNReal.ofReal (1 + (C₁ * c * (r ^ d * ω))⁻¹) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)),
              ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (by positivity)]
            congr 2; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 havg_enn

/-- **Pointwise Hedberg--Orlicz maximal bound**: on a measurable domain `Ω ⊆ ℝ^d` (`d ≥ 1`) with
uniform lower ball density `c` up to scale `R₀` (`volume (ball 0 R₀) ≤ 1`), any integrable function
`w` with diagonal modular `≤ 1` and scaled fractional Gagliardo modular
`≤ min 1 (c² ω / 2^d)` satisfies an `L^θ` maximal bound (`θ = (1 + ℓ) / 2`) and the a.e. pointwise
control `|w x| ≤ A₀ + A₁ * (\widehat{G}_x^*)⁻¹(K_max ^ θ * (M x) ^ θ)` on `Ω`. -/
theorem ae_pointwise_hedberg_bound
    {d : ℕ} (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    {R₀ c : ℝ} (hR₀ : 0 < R₀) (hc : 0 < c)
    (hR₀_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) ≤ 1)
    (hdens : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ R₀ →
      ENNReal.ofReal c * volume (Metric.ball x r) ≤ volume (Metric.ball x r ∩ Ω))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < (d : ℝ))
    (hC₁ : 0 < C₁) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G))
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 d Ω G β)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_int : Integrable w (volume.restrict Ω))
    (hw_mod : genMusielakModular (diagTrace G) w (volume.restrict Ω) ≤ 1)
    (hw_gag : fracGagliardoModular d s G Ω w ≤
      ENNReal.ofReal (min 1 (c ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
        (2 : ℝ) ^ d))) :
    let θ : ℝ := (1 + ℓ) / 2
    let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let c_β : ℝ := β ^ (-(m / ℓ))
    let T₀ : ℝ := max 1 ((C₁⁻¹) ^ (1 / ℓ))
    let C_hed : ℝ :=
      ((1 - (2 : ℝ) ^ (-s))⁻¹ + (1 - (2 : ℝ) ^ (s - (d : ℝ) / m))⁻¹) *
        ω ^ (-(s / (d : ℝ))) * (fracSobolevConjugateExp d s ℓ)⁻¹
    let A₀ : ℝ := (1 + (C₁ * c * (R₀ ^ d * ω))⁻¹) +
      ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * R₀ ^ s * (1 - (2 : ℝ) ^ (-s))⁻¹ * (c_β * T₀)
    let A₁ : ℝ := ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (2 * c_β / β + c_β) * C_hed
    let K_max : ℝ := ((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹ / c
    let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (G p.1 p.2 |fracDiffQuot s w p|)
    let h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      Ω.indicator fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹
    let M : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := TauCeti.maximalFunction volume h
    (∫⁻ x, (M x) ^ θ ∂volume ≤ TauCeti.maximalFunctionConst d θ) ∧
    (∀ᵐ x ∂(volume.restrict Ω), M x < ∞ ∧
      |w x| ≤ A₀ + A₁ * fracSobolevConjugateInv d s (diagTrace G x)
        (K_max ^ θ * (M x).toReal ^ θ)) := by
  dsimp only
  set θ : ℝ := (1 + ℓ) / 2
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set c_β : ℝ := β ^ (-(m / ℓ))
  set T₀ : ℝ := max 1 ((C₁⁻¹) ^ (1 / ℓ))
  set C_hed : ℝ :=
    ((1 - (2 : ℝ) ^ (-s))⁻¹ + (1 - (2 : ℝ) ^ (s - (d : ℝ) / m))⁻¹) *
      ω ^ (-(s / (d : ℝ))) * (fracSobolevConjugateExp d s ℓ)⁻¹
  set A₀ : ℝ := (1 + (C₁ * c * (R₀ ^ d * ω))⁻¹) +
    ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * R₀ ^ s * (1 - (2 : ℝ) ^ (-s))⁻¹ * (c_β * T₀)
  set A₁ : ℝ := ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (2 * c_β / β + c_β) * C_hed
  set K_max : ℝ := ((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹ / c
  set g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (G p.1 p.2 |fracDiffQuot s w p|)
  set h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    Ω.indicator fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹
  set M : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := TauCeti.maximalFunction volume h
  have hθ1 : 1 < θ := by dsimp [θ]; linarith
  have hθℓ : θ < ℓ := by dsimp [θ]; linarith
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  have hm0 : 0 < m := hℓ0.trans_le hℓm
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hcβ_pos : 0 < c_β := Real.rpow_pos_of_pos hβ0 _
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfq_meas : AEMeasurable (fun p ↦ |fracDiffQuot s w p|)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
    let μ₀ := (volume.restrict Ω).prod (volume.restrict Ω)
    have hw1 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ w p.1) μ₀ :=
      hw_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hw2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ w p.2) μ₀ :=
      hw_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hk : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (‖p.1 - p.2‖ ^ s)⁻¹) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const s).inv
    have hfq : AEStronglyMeasurable (fracDiffQuot s w) μ₀ := by
      have heq : fracDiffQuot s w = fun p ↦ (w p.1 - w p.2) * (‖p.1 - p.2‖ ^ s)⁻¹ := by
        ext p; simp [fracDiffQuot_def, div_eq_mul_inv]
      rw [heq]; exact (hw1.sub hw2).mul hk.aestronglyMeasurable
    exact hfq.norm.aemeasurable
  have hg_meas : AEMeasurable g ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hG.aestronglyMeasurable_comp hfq_meas.aestronglyMeasurable).aemeasurable
  have hh_meas : AEMeasurable h volume := aemeasurable_gagliardoSlice_rpow_inv hΩ_meas θ hg_meas
  have hIgag_eq :
      ∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume) =
        fracGagliardoModular d s G Ω w := by
    rw [fracGagliardoModular_def, genMusielakModular_def, lintegral_fracGagliardoMeasure]
    rfl
  have hIgag_le :
      ∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume) ≤
        ENNReal.ofReal (min 1 (c ^ 2 * ω / (2 : ℝ) ^ d)) := hIgag_eq.le.trans hw_gag
  have hIgag_le_one :
      ∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume) ≤ 1 :=
    hIgag_le.trans ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one)
  have hh_rpow_int : ∫⁻ y, (h y) ^ θ ∂volume ≤ 1 := by
    have hpow_eq : (fun y ↦ (h y) ^ θ) =
        Ω.indicator fun y ↦ ∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume := by
      ext y
      dsimp only [h]
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy, indicator_of_mem hy, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hθ0.ne', ENNReal.rpow_one]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hθ0]
    have hF : AEMeasurable (fun p ↦ twoPointGagliardoKernel d p * g p)
        ((volume.restrict Ω).prod (volume.restrict Ω)) :=
      (measurable_twoPointGagliardoKernel d).aemeasurable.mul hg_meas
    rw [hpow_eq, lintegral_indicator hΩ_meas,
      ← lintegral_prod (fun p ↦ twoPointGagliardoKernel d p * g p) hF, Measure.prod_restrict]
    exact hIgag_le_one
  have hM_bound : ∫⁻ x, (M x) ^ θ ∂volume ≤ TauCeti.maximalFunctionConst d θ := by
    have hhl := TauCeti.lintegral_rpow_maximalFunction_le volume (f := h) (by simpa using hh_meas)
      hθ1
    rw [finrank_euclideanSpace_fin] at hhl
    have hh_enorm : ∫⁻ x, ‖h x‖ₑ ^ θ ∂volume ≤ 1 := by simpa using hh_rpow_int
    exact hhl.trans ((mul_le_mul_right hh_enorm _).trans_eq (mul_one _))
  refine ⟨hM_bound, ?_⟩
  have hM_ae_lt : ∀ᵐ x ∂(volume.restrict Ω), M x < ∞ := by
    have hlt_top : ∫⁻ x, (M x) ^ θ ∂volume < ∞ :=
      hM_bound.trans_lt (TauCeti.maximalFunctionConst_ne_top d θ).lt_top
    have hae_vol : ∀ᵐ x ∂volume, (M x) ^ θ < ∞ := ae_lt_top'
      ((TauCeti.measurable_maximalFunction volume h).pow_const θ).aemeasurable hlt_top.ne
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le
      (hae_vol.mono fun x hx ↦ by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos hθ0] at hx
        exact lt_irrefl ∞ hx)
  have hdiff := ae_tendsto_setAverage_ball_inter_of_measure_density hΩ_meas hR₀ hc hdens hw_int
  filter_upwards [ae_restrict_mem hΩ_meas, hM_ae_lt, hdiff] with x hxΩ hMx_lt htend
  refine ⟨hMx_lt, ?_⟩
  set r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k * R₀
  set E : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ Metric.ball x (r k) ∩ Ω
  set a_avg : ℕ → ℝ := fun k ↦ ⨍ y in E k, w y ∂volume
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (pow_pos (inv_pos.2 zero_lt_two) k) hR₀
  have hr_le : ∀ k, r k ≤ R₀ := fun k ↦
    mul_le_of_le_one_left hR₀.le (pow_le_one₀ (by positivity) (by norm_num))
  have hr_succ : ∀ k, r (k + 1) = r k / 2 := fun k ↦ by
    dsimp [r]; rw [pow_succ]; ring
  have hB_le : ∀ k, volume (Metric.ball x (r k)) ≤ 1 := fun k ↦ by
    have hshift : volume (Metric.ball x (r k)) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (r k)) := by
      rw [volume_ball_euclidean_eq_ofReal' x (hr_pos k),
        volume_ball_euclidean_eq_ofReal' 0 (hr_pos k)]
    rw [hshift]
    exact (measure_mono (Metric.ball_subset_ball (hr_le k))).trans hR₀_vol
  have hE_dens : ∀ k, ENNReal.ofReal c * volume (Metric.ball x (r k)) ≤ volume (E k) := fun k ↦
    hdens x hxΩ (r k) (hr_pos k) (hr_le k)
  have hE_pos : ∀ k, 0 < volume (E k) := fun k ↦
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne'
      (Metric.measure_ball_pos volume x (hr_pos k)).ne') (hE_dens k)
  have hE_fin : ∀ k, volume (E k) < ∞ := fun k ↦
    (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
  set J : ℕ → ℝ≥0∞ := fun k ↦
    (volume (E k) * volume (E k))⁻¹ * ∫⁻ p in E k ×ˢ E k, g p ^ θ⁻¹ ∂(volume.prod volume)
  set a : ℕ → ℝ := fun k ↦ (J k).toReal ^ θ
  set Λ : ℝ := K_max ^ θ * (M x).toReal ^ θ
  have hJ_le_vol : ∀ k, J k ≤ (volume (Metric.ball x (r k)))⁻¹ ^ θ⁻¹ := fun k ↦ by
    have htot := setLIntegral_ball_rpow_inv_le_total hd hΩ_meas hθ1 hc (hr_pos k)
      (hE_dens k) hg_meas
    dsimp only at htot
    have hcoeff_le : ENNReal.ofReal (((2 : ℝ) ^ d / (c ^ 2 * ω)) ^ θ⁻¹) *
        (∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume)) ^ θ⁻¹ ≤ 1 := by
      have h1 : (∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume)) ^ θ⁻¹ ≤
          ENNReal.ofReal ((c ^ 2 * ω / (2 : ℝ) ^ d) ^ θ⁻¹) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hθ0.le)]
        exact ENNReal.rpow_le_rpow
          (hIgag_le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) (inv_nonneg.2 hθ0.le)
      calc
        ENNReal.ofReal (((2 : ℝ) ^ d / (c ^ 2 * ω)) ^ θ⁻¹) *
            (∫⁻ p in Ω ×ˢ Ω, twoPointGagliardoKernel d p * g p ∂(volume.prod volume)) ^ θ⁻¹
            ≤ ENNReal.ofReal (((2 : ℝ) ^ d / (c ^ 2 * ω)) ^ θ⁻¹) *
                ENNReal.ofReal ((c ^ 2 * ω / (2 : ℝ) ^ d) ^ θ⁻¹) :=
              mul_le_mul_right h1 _
        _ = ENNReal.ofReal
              ((((2 : ℝ) ^ d / (c ^ 2 * ω)) * (c ^ 2 * ω / (2 : ℝ) ^ d)) ^ θ⁻¹) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
                ← Real.mul_rpow (by positivity) (by positivity)]
        _ = 1 := by
              have hprod : ((2 : ℝ) ^ d / (c ^ 2 * ω)) * (c ^ 2 * ω / (2 : ℝ) ^ d) = 1 := by
                field_simp [hc.ne', hω_pos.ne']
              rw [hprod, Real.one_rpow, ENNReal.ofReal_one]
    exact htot.trans ((mul_le_mul_left hcoeff_le _).trans_eq (one_mul _))
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ Real.rpow_nonneg ENNReal.toReal_nonneg θ
  have ha_vol : ∀ k, a k ≤ (ω * (r k) ^ d)⁻¹ := fun k ↦ by
    have hvol_eq : volume (Metric.ball x (r k)) = ENNReal.ofReal (ω * (r k) ^ d) := by
      rw [volume_ball_euclidean_eq_ofReal' x (hr_pos k), mul_comm]
    have hne_top : (volume (Metric.ball x (r k)))⁻¹ ^ θ⁻¹ ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hθ0.le)
        (ENNReal.inv_ne_top.2 (Metric.measure_ball_pos volume x (hr_pos k)).ne')
    have h1 : (J k).toReal ≤ ((ω * (r k) ^ d)⁻¹) ^ θ⁻¹ := by
      have hto := ENNReal.toReal_mono hne_top (hJ_le_vol k)
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv, hvol_eq,
        ENNReal.toReal_ofReal (by positivity)] at hto
      exact hto
    calc
      a k = (J k).toReal ^ θ := rfl
      _ ≤ (((ω * (r k) ^ d)⁻¹) ^ θ⁻¹) ^ θ := Real.rpow_le_rpow ENNReal.toReal_nonneg h1 hθ0.le
      _ = (ω * (r k) ^ d)⁻¹ := by
            rw [← Real.rpow_mul (inv_nonneg.2 (by positivity)),
              inv_mul_cancel₀ hθ0.ne', Real.rpow_one]
  have ha_le : ∀ k, a k ≤ Λ := fun k ↦ by
    have hmax : J k ≤ ENNReal.ofReal K_max * M x :=
      setLIntegral_ball_rpow_inv_le_maximalFunction hd hΩ_meas hθ1 hc (hr_pos k) (hE_dens k) hg_meas
    have hKmax_nn : 0 ≤ K_max := by positivity
    have hto : (J k).toReal ≤ K_max * (M x).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMx_lt.ne) hmax
      exact h1.trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hKmax_nn])
    calc
      a k = (J k).toReal ^ θ := rfl
      _ ≤ (K_max * (M x).toReal) ^ θ := Real.rpow_le_rpow ENNReal.toReal_nonneg hto hθ0.le
      _ = Λ := Real.mul_rpow hKmax_nn ENNReal.toReal_nonneg
  have hstep : ∀ k : ℕ, |a_avg (k + 1) - a_avg k| ≤
      ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (r k) ^ s *
        (c_β * T₀ + (2 * c_β / β + c_β) * nFunctionInv (diagTrace G x) (a k)) := by
    intro k
    have hw_int_k : IntegrableOn w (E k) volume :=
      IntegrableOn.mono_set hw_int inter_subset_right
    have hosc := abs_setAverage_sub_setAverage_le_lintegral_fracDiffQuot (hr_pos k) hs0 hw_int_k
      (by simpa only [← hr_succ k] using hE_pos (k + 1)) (hE_fin k)
    have hvol_ratio : (volume (E (k + 1)) * volume (E k))⁻¹ ≤
        ENNReal.ofReal ((2 : ℝ) ^ d / c) * (volume (E k) * volume (E k))⁻¹ := by
      have hB_half : volume (Metric.ball x (r (k + 1))) =
          ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) * volume (Metric.ball x (r k)) := by
        rw [volume_ball_euclidean_eq_ofReal' x (hr_pos (k + 1)),
          volume_ball_euclidean_eq_ofReal' x (hr_pos k), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hr_succ k, div_pow]
        ring
      have hE_half : ENNReal.ofReal (c / (2 : ℝ) ^ d) * volume (E k) ≤ volume (E (k + 1)) := by
        calc
          ENNReal.ofReal (c / (2 : ℝ) ^ d) * volume (E k)
              ≤ ENNReal.ofReal (c / (2 : ℝ) ^ d) * volume (Metric.ball x (r k)) :=
                mul_le_mul_right (measure_mono inter_subset_left) _
          _ = ENNReal.ofReal c * volume (Metric.ball x (r (k + 1))) := by
                rw [hB_half, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, div_eq_mul_inv]
          _ ≤ volume (E (k + 1)) := hE_dens (k + 1)
      have hinv1 : (volume (E (k + 1)))⁻¹ ≤
          ENNReal.ofReal ((2 : ℝ) ^ d / c) * (volume (E k))⁻¹ := by
        have h1 := ENNReal.inv_le_inv.2 hE_half
        rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos (by positivity),
          inv_div] at h1
        exact h1
      rw [ENNReal.mul_inv (Or.inl (hE_pos (k + 1)).ne') (Or.inl (hE_fin (k + 1)).ne),
        ENNReal.mul_inv (Or.inl (hE_pos k).ne') (Or.inl (hE_fin k).ne), ← mul_assoc]
      exact mul_le_mul_left hinv1 _
    have hfq_meas_k : AEMeasurable (fun p ↦ |fracDiffQuot s w p|)
        ((volume.restrict (E k)).prod (volume.restrict (E k))) := by
      refine hfq_meas.mono_measure ?_
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact Measure.restrict_mono (Set.prod_mono inter_subset_right inter_subset_right) le_rfl
    have hkey := twoPointA1_rpow_key_estimate hθ1 hθℓ hℓm hC₁ hβ0 hβ1 hG hsc hb ha1 hxΩ
      (hr_pos k) (hB_le k) (hE_pos k) (fun _ ↦ abs_nonneg _) hfq_meas_k (hJ_le_vol k)
    dsimp only at hkey
    have hrhs_nn : 0 ≤ c_β * T₀ + (2 * c_β / β + c_β) * nFunctionInv (diagTrace G x) (a k) :=
      add_nonneg (mul_nonneg hcβ_pos.le hT₀_pos.le)
        (mul_nonneg (by positivity) ((hG.diagTrace.isNFunction x).nFunctionInv_nonneg _))
    have hcomb : ENNReal.ofReal |a_avg (k + 1) - a_avg k| ≤
        ENNReal.ofReal (((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (r k) ^ s *
          (c_β * T₀ + (2 * c_β / β + c_β) * nFunctionInv (diagTrace G x) (a k))) := by
      calc
        ENNReal.ofReal |a_avg (k + 1) - a_avg k|
            ≤ ENNReal.ofReal ((2 * r k) ^ s) *
                (volume (E (k + 1)) * volume (E k))⁻¹ *
                ∫⁻ p in E k ×ˢ E k, ENNReal.ofReal |fracDiffQuot s w p|
                  ∂(volume.prod volume) := by
                  simpa only [a_avg, E, hr_succ k] using hosc
        _ ≤ ENNReal.ofReal ((2 * r k) ^ s) *
              (ENNReal.ofReal ((2 : ℝ) ^ d / c) * (volume (E k) * volume (E k))⁻¹) *
              ∫⁻ p in E k ×ˢ E k, ENNReal.ofReal |fracDiffQuot s w p|
                ∂(volume.prod volume) :=
              mul_le_mul_left (mul_le_mul_right hvol_ratio _) _
        _ = ENNReal.ofReal ((2 * r k) ^ s) * ENNReal.ofReal ((2 : ℝ) ^ d / c) *
              ((volume (E k) * volume (E k))⁻¹ *
                ∫⁻ p in E k ×ˢ E k, ENNReal.ofReal |fracDiffQuot s w p|
                  ∂(volume.prod volume)) := by
              ring
        _ ≤ ENNReal.ofReal ((2 * r k) ^ s) * ENNReal.ofReal ((2 : ℝ) ^ d / c) *
              ENNReal.ofReal
                (c_β * T₀ + (2 * c_β / β + c_β) * nFunctionInv (diagTrace G x) (a k)) :=
              mul_le_mul_right hkey _
        _ = ENNReal.ofReal (((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (r k) ^ s *
              (c_β * T₀ + (2 * c_β / β + c_β) * nFunctionInv (diagTrace G x) (a k))) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) s),
                ← ENNReal.ofReal_mul (by positivity),
                Real.mul_rpow zero_le_two (hr_pos k).le]
              congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hrhs_nn)).1 hcomb
  have hbase0 : |a_avg 0| ≤ 1 + (C₁ * c * (R₀ ^ d * ω))⁻¹ := by
    simpa only [a_avg, E, r, pow_zero, one_mul] using
      abs_setAverage_ball_inter_le_of_modular_le_one hℓ hℓm hC₁ hR₀ hc hG hsc hb
        (by simpa only [E, r, pow_zero, one_mul] using hE_dens 0) hw_mod
  refine abs_le_of_tendsto_dyadic_averages htend fun N ↦ ?_
  have hq₁_lt1 : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hs0)
  have hsum_const : ∑ k ∈ Finset.range N, (r k) ^ s ≤ R₀ ^ s * (1 - (2 : ℝ) ^ (-s))⁻¹ := by
    have hterm : ∀ k, (r k) ^ s = R₀ ^ s * ((2 : ℝ) ^ (-s)) ^ k := fun k ↦ by
      dsimp [r]
      rw [Real.mul_rpow (pow_nonneg (by positivity) k) hR₀.le, mul_comm, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR₀.le s)
    have hgeom : ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-s)) ^ k =
        (1 - ((2 : ℝ) ^ (-s)) ^ N) / (1 - (2 : ℝ) ^ (-s)) := by
      have hne : (2 : ℝ) ^ (-s) ≠ 1 := hq₁_lt1.ne
      rw [geom_sum_eq hne]; field_simp [sub_ne_zero.2 hne, sub_ne_zero.2 hne.symm]; ring
    rw [hgeom, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right
      (sub_le_self 1 (pow_nonneg (Real.rpow_nonneg zero_le_two _) N))
      (inv_nonneg.2 (sub_pos.2 hq₁_lt1).le)).trans_eq (one_mul _)
  have hsum_hed := sum_dyadic_rpow_nFunctionInv_le_fracSobolevConjugateInv hd hs0 hℓ0 hℓm hm_crit
    hR₀ hω_pos (by positivity : 0 ≤ Λ) (hG.diagTrace.isNFunction x)
    (hsc.diagTrace_univ x (mem_univ x)) ha_nn ha_le ha_vol N
  have hsum_step : ∑ k ∈ Finset.range N, |a_avg (k + 1) - a_avg k| ≤
      ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * R₀ ^ s * (1 - (2 : ℝ) ^ (-s))⁻¹ * (c_β * T₀) +
        A₁ * fracSobolevConjugateInv d s (diagTrace G x) Λ := by
    calc
      ∑ k ∈ Finset.range N, |a_avg (k + 1) - a_avg k|
          ≤ ∑ k ∈ Finset.range N,
              (((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (c_β * T₀) * (r k) ^ s +
                ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (2 * c_β / β + c_β) *
                  ((r k) ^ s * nFunctionInv (diagTrace G x) (a k))) := by
            refine Finset.sum_le_sum fun k _ ↦ (hstep k).trans_eq (by ring)
      _ = ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (c_β * T₀) * (∑ k ∈ Finset.range N, (r k) ^ s) +
            ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (2 * c_β / β + c_β) *
              (∑ k ∈ Finset.range N, (r k) ^ s * nFunctionInv (diagTrace G x) (a k)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (c_β * T₀) * (R₀ ^ s * (1 - (2 : ℝ) ^ (-s))⁻¹) +
            ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (2 * c_β / β + c_β) *
              (C_hed * fracSobolevConjugateInv d s (diagTrace G x) Λ) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hsum_const (by positivity))
              (mul_le_mul_of_nonneg_left hsum_hed (by positivity))
      _ = ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * R₀ ^ s * (1 - (2 : ℝ) ^ (-s))⁻¹ * (c_β * T₀) +
            A₁ * fracSobolevConjugateInv d s (diagTrace G x) Λ := by
            dsimp [A₁]; ring
  dsimp [A₀]
  linarith

end
end
end PaperLib.MeasureTheory
