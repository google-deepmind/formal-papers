module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Gehring

/-!
# Reverse Hölder Inequalities, Openness, and Self-Improvement of Muckenhoupt Weights

On finite-dimensional real normed spaces equipped with an additive Haar measure, this module
establishes:

1. **Reverse Hölder inequalities** for Muckenhoupt $A_p$, $A_1$, and $A_\infty$ weights via
   Gehring's lemma (`TauCeti.exists_setLAverage_rpow_add_le`);
2. **Openness** ($w \in A_p \implies \exists q \in (1, p),\, w \in A_q$) and **power-raise
   self-improvement** ($w \in A_p \implies \exists \varepsilon > 0,\, w^{1 + \varepsilon} \in A_p$,
   together with the $A_1$ and $A_\infty$ counterparts);
3. The **forward Coifman–Fefferman subset-comparison inequality** for $A_\infty(\mu)$ weights;
4. **Nontrivial positive and negative witnesses** on $(\mathbb{R}, \mathrm{d}x)$ for both
   $A_\infty(\mathrm{d}x)$ and $RH_s(\mathrm{d}x)$.

## Main declarations

* `MeasureTheory.exists_reverseHolder_of_isMuckenhouptWeight`,
  `MeasureTheory.IsMuckenhouptWeight.exists_isReverseHolder`,
  `MeasureTheory.IsMuckenhouptInfty.exists_isReverseHolder`,
  `MeasureTheory.IsMuckenhouptOne.exists_isReverseHolder`: reverse Hölder inequalities for $A_p$,
  $A_\infty$, and $A_1$ weights.
* `MeasureTheory.IsMuckenhouptWeight.exists_lt_isMuckenhouptWeight`,
  `MeasureTheory.IsMuckenhouptWeight.exists_rpow_isMuckenhouptWeight`,
  `MeasureTheory.IsMuckenhouptOne.exists_rpow_isMuckenhouptOne`,
  `MeasureTheory.IsMuckenhouptInfty.exists_rpow_isMuckenhouptInfty`: openness and power-raise
  self-improvement of Muckenhoupt weights.
* `MeasureTheory.IsMuckenhouptInfty.exists_subset_bound`: forward Coifman–Fefferman
  subset-comparison inequality for $A_\infty(\mu)$.
* `MeasureTheory.exists_isMuckenhouptInfty_real`,
  `MeasureTheory.exists_not_isMuckenhouptInfty_real`,
  `MeasureTheory.exists_isReverseHolder_real`,
  `MeasureTheory.exists_not_isReverseHolder_real`: nontrivial positive and negative witnesses on
  $\mathbb{R}$.

## References

* Xinyu Ren, Chao Zhang, *Boundedness of differential transforms for heat semigroups generated
  by fractional Laplacian*, arXiv:2111.00725 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Reverse Hölder Inequality via Gehring's Lemma -/

section ReverseHolderAndSelfImprovement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma setLAverage_le_muckenhouptConst_mul_sq_setLAverage_rpow_half {p : ℝ}
    (hp : 1 < p) {w : E → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) (x : E) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in ball x r, w y ∂μ ≤
      muckenhouptConst μ p w * (⨍⁻ y in ball x r, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (2 : ℝ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1' : 0 < p + 1 := by linarith
  let B := ball x r
  have hB₀ : 0 < μ B := measure_ball_pos μ x hr
  have hB_top : μ B ≠ ∞ := measure_ball_lt_top.ne
  let q₁ : ℝ := (p + 1) / 2
  let q₂ : ℝ := (p + 1) / (p - 1)
  have hq₁ : 1 < q₁ := by dsimp [q₁]; linarith
  have hq₁₂ : q₁.HolderConjugate q₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq₁, ?_⟩
    dsimp [q₁, q₂]; field_simp [hp1.ne', hp1'.ne']; ring
  let θ : ℝ := 1 / (p + 1)
  let f : E → ℝ≥0∞ := fun y ↦ w y ^ θ
  let g : E → ℝ≥0∞ := fun y ↦ w y ^ (-θ)
  have h1_ae : (fun _ : E ↦ (1 : ℝ≥0∞)) =ᵐ[μ.restrict B] f * g := by
    filter_upwards [ae_restrict_of_ae (isMuckenhouptWeight_iff.mp hw).2.1] with y ⟨hy0, hyt⟩
    dsimp [f, g]; rw [← ENNReal.rpow_add _ _ hy0.ne' hyt.ne, add_neg_cancel, ENNReal.rpow_zero]
  have hfq₁ : ∀ y, f y ^ q₁ = w y ^ (2⁻¹ : ℝ) := fun y ↦ by
    dsimp [f, θ, q₁]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp1'.ne']
  have hgq₂ : ∀ y, g y ^ q₂ = w y ^ (-(1 / (p - 1))) := fun y ↦ by
    dsimp [g, θ, q₂]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp1.ne', hp1'.ne']
  have hhold : μ B ≤ (∫⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (1 / q₁) *
      (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (1 / q₂) := by
    calc μ B = ∫⁻ y in B, (f * g) y ∂μ := (setLIntegral_one B).symm.trans (lintegral_congr_ae h1_ae)
      _ ≤ (∫⁻ y in B, f y ^ q₁ ∂μ) ^ (1 / q₁) * (∫⁻ y in B, g y ^ q₂ ∂μ) ^ (1 / q₂) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hq₁₂
            ((isMuckenhouptWeight_iff.mp hw).1.restrict.pow_const θ)
            ((isMuckenhouptWeight_iff.mp hw).1.restrict.pow_const (-θ))
      _ = _ := by simp_rw [hfq₁, hgq₂]
  have h1_le : (1 : ℝ≥0∞) ≤ (⨍⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (2 : ℝ) *
      (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
    have hdiv : (1 : ℝ≥0∞) ≤ (⨍⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (1 / q₁) *
        (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (1 / q₂) := by
      have hμ_pow : μ B ^ (1 / q₁) * μ B ^ (1 / q₂) = μ B := by
        rw [← ENNReal.rpow_add _ _ hB₀.ne' hB_top, one_div, one_div, hq₁₂.inv_add_inv_eq_one,
          ENNReal.rpow_one]
      have hμ_inv : (μ B)⁻¹ = (μ B ^ (1 / q₁))⁻¹ * (μ B ^ (1 / q₂))⁻¹ := by
        rw [← ENNReal.mul_inv (.inl (ENNReal.rpow_pos hB₀ hB_top).ne')
          (.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity [hq₁₂.pos]) hB_top)), hμ_pow]
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (by positivity [hq₁₂.pos]),
        ENNReal.div_rpow_of_nonneg _ _ (by positivity [hq₁₂.symm.pos]),
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      calc (1 : ℝ≥0∞) = (μ B)⁻¹ * μ B := (ENNReal.inv_mul_cancel hB₀.ne' hB_top).symm
        _ ≤ (μ B)⁻¹ * ((∫⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (1 / q₁) *
              (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (1 / q₂)) := mul_le_mul_right hhold _
        _ = ((μ B ^ (1 / q₁))⁻¹ * (∫⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (1 / q₁)) *
              ((μ B ^ (1 / q₂))⁻¹ * (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (1 / q₂)) := by
            rw [hμ_inv]; ring
    calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (p + 1) := (ENNReal.one_rpow _).symm
      _ ≤ ((⨍⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (1 / q₁) *
            (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (1 / q₂)) ^ (p + 1) :=
          ENNReal.rpow_le_rpow hdiv hp1'.le
      _ = (⨍⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (2 : ℝ) *
            (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1'.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show 1 / q₁ * (p + 1) = 2 by dsimp [q₁]; field_simp [hp1'.ne'],
            show 1 / q₂ * (p + 1) = p - 1 by dsimp [q₂]; field_simp [hp1.ne', hp1'.ne']]
  calc ⨍⁻ y in B, w y ∂μ = (⨍⁻ y in B, w y ∂μ) * 1 := (mul_one _).symm
    _ ≤ (⨍⁻ y in B, w y ∂μ) * ((⨍⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (2 : ℝ) *
          (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) := mul_le_mul_right h1_le _
    _ = ((⨍⁻ y in B, w y ∂μ) * (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) *
          (⨍⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (2 : ℝ) := by ring
    _ ≤ muckenhouptConst μ p w * (⨍⁻ y in B, w y ^ (2⁻¹ : ℝ) ∂μ) ^ (2 : ℝ) :=
        mul_le_mul_left (mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr) _

variable [BorelSpace E]

private lemma setLAverage_ball_two_mul_le {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (x : E) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in ball x (2 * r), w y ∂μ ≤
      muckenhouptConst μ p w * ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E * (p - 1))) *
        ⨍⁻ y in ball x r, w y ∂μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h2r : 0 < 2 * r := by positivity
  have hB₀ : 0 < μ (ball x r) := measure_ball_pos μ x hr
  have hB_top : μ (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have hB2₀ : 0 < μ (ball x (2 * r)) := measure_ball_pos μ x h2r
  have hB2_top : μ (ball x (2 * r)) ≠ ∞ := measure_ball_lt_top.ne
  have hvol : μ (ball x (2 * r)) = ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * μ (ball x r) := by
    rw [Measure.addHaar_ball_mul_of_pos μ x two_pos r, Measure.addHaar_ball_center μ x]
  have hratio : μ (ball x r) / μ (ball x (2 * r)) = (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E))⁻¹ := by
    rw [hvol, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (.inl ENNReal.ofReal_ne_top),
      mul_assoc, ENNReal.inv_mul_cancel hB₀.ne' hB_top, mul_one]
  have hconc := hw.rpow_div_measure_mul_withDensity_ball_le hp h2r hB2₀ hB2_top measurableSet_ball
    (ball_subset_ball (by linarith))
  rw [hratio, ENNReal.inv_rpow] at hconc
  have h2d_pos : ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have h2d_top : ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
  have hν2 : (μ.withDensity w) (ball x (2 * r)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p *
        (muckenhouptConst μ p w * (μ.withDensity w) (ball x r)) := by
    calc (μ.withDensity w) (ball x (2 * r))
      _ = ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p *
            ((ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p)⁻¹ *
              (μ.withDensity w) (ball x (2 * r))) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h2d_pos h2d_top, one_mul]
      _ ≤ _ := mul_le_mul_right hconc _
  rw [setLAverage_eq, setLAverage_eq, ← withDensity_apply _ measurableSet_ball,
    ← withDensity_apply _ measurableSet_ball]
  have h2pow : (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E))⁻¹ *
      ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p =
      ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E * (p - 1))) := by
    have h2d : (0 : ℝ) < (2 : ℝ) ^ finrank ℝ E := by positivity
    calc (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E))⁻¹ *
            ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p
      _ = ENNReal.ofReal (((2 : ℝ) ^ finrank ℝ E)⁻¹) *
            ENNReal.ofReal (((2 : ℝ) ^ finrank ℝ E) ^ p) := by
          rw [ENNReal.ofReal_inv_of_pos h2d, ENNReal.ofReal_rpow_of_pos h2d]
      _ = ENNReal.ofReal (((2 : ℝ) ^ finrank ℝ E)⁻¹ * ((2 : ℝ) ^ finrank ℝ E) ^ p) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E * (p - 1))) := by
          congr 1
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
          congr 1; ring
  calc (μ.withDensity w) (ball x (2 * r)) / μ (ball x (2 * r))
    _ = (μ (ball x (2 * r)))⁻¹ * (μ.withDensity w) (ball x (2 * r)) := ENNReal.div_eq_inv_mul
    _ ≤ (μ (ball x (2 * r)))⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p *
          (muckenhouptConst μ p w * (μ.withDensity w) (ball x r))) := mul_le_mul_right hν2 _
    _ = muckenhouptConst μ p w *
          ((ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E))⁻¹ *
            ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) ^ p) *
          ((μ (ball x r))⁻¹ * (μ.withDensity w) (ball x r)) := by
        rw [hvol, ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
          (.inl ENNReal.ofReal_ne_top)]; ring
    _ = muckenhouptConst μ p w * ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E * (p - 1))) *
          ((μ.withDensity w) (ball x r) / μ (ball x r)) := by rw [h2pow, ENNReal.div_eq_inv_mul]

/-- **Reverse Hölder inequality for $A_p(\mu)$ weights**: every $w \in A_p(\mu)$ (`1 < p`) on a
finite-dimensional real normed space with an additive Haar measure satisfies a reverse Hölder
inequality `IsReverseHolderWith μ s C w` for some exponent `s > 1` and constant `C > 0`. -/
theorem exists_reverseHolder_of_isMuckenhouptWeight {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) :
    ∃ (s : ℝ) (C : ℝ≥0), 1 < s ∧ 0 < C ∧ IsReverseHolderWith μ s C w := by
  have hw' := isMuckenhouptWeight_iff.mp hw
  let d := finrank ℝ E
  let b : ℝ≥0 := (muckenhouptConst μ p w).toNNReal * (4 : ℝ≥0) ^ d
  let δ₀ : ℝ := TauCeti.gehringGain d 2 (b : ℝ)
  have hδ₀ : 0 < δ₀ := TauCeti.gehringGain_pos d one_lt_two (by linarith [b.coe_nonneg])
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_setLAverage_rpow_add_le (μ := μ) one_lt_two b hδ₀ le_rfl
  let s : ℝ := 1 + δ₀ / 2
  have hs : 1 < s := by dsimp [s]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have h2s : (2 : ℝ) + δ₀ = 2 * s := by dsimp [s]; ring
  let D_w : ℝ≥0 := (muckenhouptConst μ p w).toNNReal *
    Real.toNNReal ((2 : ℝ) ^ (d * (p - 1)))
  let C : ℝ≥0 := (C₀ + 1) ^ (1 / s) * D_w + 1
  refine ⟨s, C, hs, add_pos_of_nonneg_of_pos zero_le one_pos,
    isReverseHolderWith_iff.mpr fun x₀ r hr ↦ ?_⟩
  let g : E → ℝ≥0∞ := fun y ↦ w y ^ (2⁻¹ : ℝ)
  have hg_sq : ∀ y, g y ^ (2 : ℝ) = w y := fun y ↦ by
    dsimp [g]; rw [← ENNReal.rpow_mul]; norm_num
  have hg_s : ∀ y, g y ^ (2 + δ₀) = w y ^ s := fun y ↦ by
    dsimp [g]; rw [← ENNReal.rpow_mul, h2s]; congr 1; ring
  have hRH_g : ∀ y ρ, 0 < ρ → ball y (2 * ρ) ⊆ ball x₀ (2 * r) →
      ⨍⁻ z in ball y ρ, g z ^ (2 : ℝ) ∂μ ≤
        (b : ℝ≥0∞) * (⨍⁻ z in ball y (2 * ρ), g z ∂μ) ^ (2 : ℝ) +
          ⨍⁻ z in ball y (2 * ρ), (0 : ℝ≥0∞) ^ (2 : ℝ) ∂μ := by
    intro y ρ hρ _
    have hvol : μ (ball y (2 * ρ)) / μ (ball y ρ) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [Measure.addHaar_ball_mul_of_pos μ y two_pos ρ, Measure.addHaar_ball_center μ y,
        ENNReal.mul_div_cancel_right (measure_ball_pos μ (0 : E) hρ).ne' measure_ball_lt_top.ne]
    have havg_g : ⨍⁻ z in ball y ρ, g z ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ d) * ⨍⁻ z in ball y (2 * ρ), g z ∂μ := by
      have hsub : ball y ρ ⊆ ball y (2 * ρ) := ball_subset_ball (by linarith)
      exact (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub
        (measure_ball_lt_top (μ := μ)).ne (g := g)).trans_eq (by rw [hvol])
    have h4 : ENNReal.ofReal ((2 : ℝ) ^ d) ^ (2 : ℝ) = ((4 : ℝ≥0) ^ d : ℝ≥0∞) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_comm (d : ℝ), ENNReal.rpow_mul, ENNReal.rpow_two,
        show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, ENNReal.rpow_natCast]
      simp
    refine (?_ : ⨍⁻ z in ball y ρ, g z ^ (2 : ℝ) ∂μ ≤
        (b : ℝ≥0∞) * (⨍⁻ z in ball y (2 * ρ), g z ∂μ) ^ (2 : ℝ)).trans le_self_add
    simp_rw [hg_sq]
    calc ⨍⁻ z in ball y ρ, w z ∂μ
      _ ≤ muckenhouptConst μ p w * (⨍⁻ z in ball y ρ, g z ∂μ) ^ (2 : ℝ) :=
          setLAverage_le_muckenhouptConst_mul_sq_setLAverage_rpow_half hp hw y hρ
      _ ≤ muckenhouptConst μ p w *
            (ENNReal.ofReal ((2 : ℝ) ^ d) * ⨍⁻ z in ball y (2 * ρ), g z ∂μ) ^ (2 : ℝ) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow havg_g zero_le_two) _
      _ = (b : ℝ≥0∞) * (⨍⁻ z in ball y (2 * ρ), g z ∂μ) ^ (2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, h4]
          simp [b, ENNReal.coe_toNNReal hw'.2.2.ne, mul_assoc]
  have hgehr := hC₀ (x₀ := x₀) (R := 2 * r) (hw'.1.restrict.pow_const _) aemeasurable_const hRH_g
  rw [mul_div_cancel_left₀ r two_ne_zero] at hgehr
  have hgehr' : ⨍⁻ y in ball x₀ r, w y ^ s ∂μ ≤
      (C₀ : ℝ≥0∞) * (⨍⁻ y in ball x₀ (2 * r), w y ∂μ) ^ s := by
    have h0 : ⨍⁻ _ in ball x₀ (2 * r), (0 : ℝ≥0∞) ^ (2 + δ₀) ∂μ = 0 := by
      simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < 2 + δ₀)]
    have h1 : (fun x ↦ g x ^ (2 + δ₀)) = fun x ↦ w x ^ s := funext hg_s
    have h2 : (fun x ↦ g x ^ (2 : ℝ)) = w := funext hg_sq
    change ⨍⁻ x in ball x₀ r, g x ^ (2 + δ₀) ∂μ ≤
      (C₀ : ℝ≥0∞) * ((⨍⁻ x in ball x₀ (2 * r), g x ^ (2 : ℝ) ∂μ) ^ ((2 + δ₀) / 2) +
        ⨍⁻ _ in ball x₀ (2 * r), (0 : ℝ≥0∞) ^ (2 + δ₀) ∂μ) at hgehr
    rwa [h0, add_zero, h1, h2, show (2 + δ₀) / 2 = s by rw [h2s]; ring] at hgehr
  have hdoub : ⨍⁻ y in ball x₀ (2 * r), w y ∂μ ≤ (D_w : ℝ≥0∞) * ⨍⁻ y in ball x₀ r, w y ∂μ := by
    have h := setLAverage_ball_two_mul_le hp hw x₀ hr
    simpa [D_w, ENNReal.coe_toNNReal hw'.2.2.ne, ENNReal.ofNNReal_toNNReal] using h
  calc (⨍⁻ y in ball x₀ r, w y ^ s ∂μ) ^ (1 / s)
    _ ≤ ((C₀ : ℝ≥0∞) * (⨍⁻ y in ball x₀ (2 * r), w y ∂μ) ^ s) ^ (1 / s) :=
        ENNReal.rpow_le_rpow hgehr' (by positivity)
    _ = (C₀ : ℝ≥0∞) ^ (1 / s) * ⨍⁻ y in ball x₀ (2 * r), w y ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]
    _ ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / s) * ((D_w : ℝ≥0∞) * ⨍⁻ y in ball x₀ r, w y ∂μ) :=
        mul_le_mul (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr le_self_add) (by positivity))
          hdoub zero_le zero_le
    _ ≤ (C : ℝ≥0∞) * ⨍⁻ y in ball x₀ r, w y ∂μ := by
        have hC : ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / s) * (D_w : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by
          rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.coe_mul]
          exact ENNReal.coe_le_coe.mpr le_self_add
        rw [← mul_assoc]
        exact mul_le_mul_left hC _

/-- Every $w \in A_p(\mu)$ (`1 < p`) satisfies `IsReverseHolder μ s w` for some `s > 1`. -/
theorem IsMuckenhouptWeight.exists_isReverseHolder {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) : ∃ s : ℝ, 1 < s ∧ IsReverseHolder μ s w := by
  have hw' := isMuckenhouptWeight_iff.mp hw
  obtain ⟨s, C, hs, _, hRH⟩ := exists_reverseHolder_of_isMuckenhouptWeight hp hw
  exact ⟨s, hs, isReverseHolder_iff.mpr ⟨hw'.1, hw'.2.1, C, hRH⟩⟩

/-- Every $w \in A_\infty(\mu)$ satisfies `IsReverseHolder μ s w` for some `s > 1`. -/
theorem IsMuckenhouptInfty.exists_isReverseHolder {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) : ∃ s : ℝ, 1 < s ∧ IsReverseHolder μ s w := by
  obtain ⟨p, hp, h⟩ := isMuckenhouptInfty_iff.mp hw
  exact h.exists_isReverseHolder hp

/-- Every $w \in A_1(\mu)$ satisfies `IsReverseHolder μ s w` for some `s > 1`. -/
theorem IsMuckenhouptOne.exists_isReverseHolder {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) : ∃ s : ℝ, 1 < s ∧ IsReverseHolder μ s w :=
  (hw.isMuckenhouptWeight one_lt_two).exists_isReverseHolder one_lt_two

/-! ### 2. Openness and Power-Raise Self-Improvement of Muckenhoupt Weights -/

/-- **Openness of $A_p(\mu)$**: if `1 < p` and `w ∈ A_p(μ)`, then there exists `1 < q < p` such
that `w ∈ A_q(μ)`. -/
theorem IsMuckenhouptWeight.exists_lt_isMuckenhouptWeight {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) :
    ∃ q : ℝ, 1 < q ∧ q < p ∧ IsMuckenhouptWeight μ q w := by
  have hw' := isMuckenhouptWeight_iff.mp hw
  have hpq' : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hσ : IsMuckenhouptWeight μ (p / (p - 1)) (fun y ↦ w y ^ (-(1 / (p - 1)))) :=
    (isMuckenhouptWeight_dual_iff hpq' hw'.1 hw'.2.1).mpr hw
  obtain ⟨s, hs, hRH⟩ := hσ.exists_isReverseHolder hpq'.symm.lt
  exact hRH.exists_lt_isMuckenhouptWeight hp hs hw

/-- **Power-raise self-improvement of $A_p(\mu)$**: if `1 < p` and `w ∈ A_p(μ)`, then there exists
`ε > 0` such that `w ^ (1 + ε) ∈ A_p(μ)`. -/
theorem IsMuckenhouptWeight.exists_rpow_isMuckenhouptWeight {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) :
    ∃ ε : ℝ, 0 < ε ∧ IsMuckenhouptWeight μ p (fun x ↦ w x ^ (1 + ε)) := by
  have hw' := isMuckenhouptWeight_iff.mp hw
  have hpq' : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hσ : IsMuckenhouptWeight μ (p / (p - 1)) (fun y ↦ w y ^ (-(1 / (p - 1)))) :=
    (isMuckenhouptWeight_dual_iff hpq' hw'.1 hw'.2.1).mpr hw
  obtain ⟨s₁, hs₁, hRH₁⟩ := hw.exists_isReverseHolder hp
  obtain ⟨s₂, hs₂, hRH₂⟩ := hσ.exists_isReverseHolder hpq'.symm.lt
  exact hRH₁.exists_rpow_isMuckenhouptWeight hp hs₁ hs₂ hw hRH₂

/-- **Power-raise self-improvement of $A_1(\mu)$**: if `w ∈ A_1(μ)`, then there exists `ε > 0` such
that `w ^ (1 + ε) ∈ A_1(μ)`. -/
theorem IsMuckenhouptOne.exists_rpow_isMuckenhouptOne {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) :
    ∃ ε : ℝ, 0 < ε ∧ IsMuckenhouptOne μ (fun x ↦ w x ^ (1 + ε)) := by
  obtain ⟨s, hs, hRH⟩ := hw.exists_isReverseHolder
  exact hRH.exists_rpow_isMuckenhouptOne hs hw

/-- **Power-raise self-improvement of $A_\infty(\mu)$**: if `w ∈ A_∞(μ)`, then there exists `ε > 0`
such that `w ^ (1 + ε) ∈ A_∞(μ)`. -/
theorem IsMuckenhouptInfty.exists_rpow_isMuckenhouptInfty {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) :
    ∃ ε : ℝ, 0 < ε ∧ IsMuckenhouptInfty μ (fun x ↦ w x ^ (1 + ε)) := by
  obtain ⟨p, hp, h⟩ := isMuckenhouptInfty_iff.mp hw
  obtain ⟨ε, hε, h'⟩ := h.exists_rpow_isMuckenhouptWeight hp
  exact ⟨ε, hε, h'.isMuckenhouptInfty hp⟩

/-- Every $w \in A_\infty(\mu)$ satisfies a quantitative Coifman–Fefferman subset comparison: there
exist `C : ℝ≥0` (`0 < C`) and `δ : ℝ` (`0 < δ`) such that for every open ball `ball x r` (`0 < r`)
and every measurable `S ⊆ ball x r`,
`(μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤ C * (μ S / μ (ball x r)) ^ δ`. -/
theorem IsMuckenhouptInfty.exists_subset_bound {w : E → ℝ≥0∞} (hw : IsMuckenhouptInfty μ w) :
    ∃ (C : ℝ≥0) (δ : ℝ), 0 < C ∧ 0 < δ ∧ ∀ (x : E) {r : ℝ}, 0 < r → ∀ {S : Set E},
      MeasurableSet S → S ⊆ ball x r →
        (μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤
          (C : ℝ≥0∞) * (μ S / μ (ball x r)) ^ δ := by
  obtain ⟨p, hp, h⟩ := isMuckenhouptInfty_iff.mp hw
  obtain ⟨s, C, hs, hC, hRH⟩ := exists_reverseHolder_of_isMuckenhouptWeight hp h
  have hs_pos : 0 < s := zero_lt_one.trans hs
  exact ⟨C, 1 - 1 / s, hC, sub_pos.mpr ((div_lt_one hs_pos).mpr hs), fun x _ hr _ hSm hSB ↦
    hRH.withDensity_div_le hs (isMuckenhouptWeight_iff.mp h).1 hr (measure_ball_pos μ x hr)
      (measure_ball_lt_top (μ := μ)).ne hSm hSB⟩

end ReverseHolderAndSelfImprovement

/-! ### 3. Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Nontrivial positive witness on `ℝ`: there exists an $A_\infty(\mathrm{d}x)$ weight. -/
theorem exists_isMuckenhouptInfty_real :
    ∃ w : ℝ → ℝ≥0∞, IsMuckenhouptInfty (volume : Measure ℝ) w :=
  ⟨realPowerWeight (-1 / 2),
    (isMuckenhouptOne_realPowerWeight (by norm_num) (by norm_num)).isMuckenhouptInfty⟩

/-- Nontrivial negative witness on `ℝ`: there exists an a.e. measurable, a.e. positive and finite
weight on `ℝ` that is not in $A_\infty(\mathrm{d}x)$. -/
theorem exists_not_isMuckenhouptInfty_real :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w (volume : Measure ℝ) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
      ¬ IsMuckenhouptInfty (volume : Measure ℝ) w := by
  refine ⟨realPowerWeight (-1), (measurable_realPowerWeight (-1)).aemeasurable,
    ae_realPowerWeight_pos_lt_top (-1), fun h ↦ ?_⟩
  obtain ⟨p, hp, hAp⟩ := isMuckenhouptInfty_iff.mp h
  exact not_isMuckenhouptWeight_realPowerWeight_of_le_neg_one hp le_rfl hAp

/-- Nontrivial positive witness on `ℝ`: for every `1 < s`, there exists a weight in
`IsReverseHolder volume s`. -/
theorem exists_isReverseHolder_real {s : ℝ} (hs : 1 < s) :
    ∃ w : ℝ → ℝ≥0∞, IsReverseHolder (volume : Measure ℝ) s w :=
  ⟨fun _ ↦ 1, isReverseHolder_const (volume : Measure ℝ) (zero_lt_one.trans hs) one_pos
    ENNReal.one_lt_top⟩

/-- Nontrivial negative witness on `ℝ`: for every `1 < s`, there exists an a.e. measurable, a.e.
positive and finite weight on `ℝ` that is not in `IsReverseHolder volume s`. -/
theorem exists_not_isReverseHolder_real {s : ℝ} (hs : 1 < s) :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w (volume : Measure ℝ) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
      ¬ IsReverseHolder (volume : Measure ℝ) s w := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  let γ : ℝ := -(1 / s)
  have hγ_lo : -1 < γ := by
    dsimp [γ]; linarith [(div_lt_one hs_pos).mpr hs]
  have hγ_hi : γ ≤ 0 := by dsimp [γ]; linarith [div_pos one_pos hs_pos]
  refine ⟨realPowerWeight γ, (measurable_realPowerWeight γ).aemeasurable,
    ae_realPowerWeight_pos_lt_top γ, fun hRH ↦ ?_⟩
  obtain ⟨_, _, C, hC⟩ := isReverseHolder_iff.mp hRH
  have hball := (isReverseHolderWith_iff.mp hC) (0 : ℝ) zero_lt_one
  have hvol : (volume : Measure ℝ) (ball (0 : ℝ) 1) = 2 := by rw [Real.volume_ball]; norm_num
  have hpow_eq : (fun y : ℝ ↦ realPowerWeight γ y ^ s) = realPowerWeight (-1) := by
    ext y; rw [realPowerWeight_apply, realPowerWeight_apply, ← ENNReal.rpow_mul]
    congr 1; dsimp [γ]; field_simp [hs_pos.ne']
  have hlhs : (⨍⁻ y in ball (0 : ℝ) 1, realPowerWeight γ y ^ s ∂(volume : Measure ℝ)) ^ (1 / s) =
      ∞ := by
    rw [hpow_eq, setLAverage_eq, hvol]
    have htop : ∫⁻ y in ball (0 : ℝ) 1, realPowerWeight (-1) y ∂(volume : Measure ℝ) = ∞ := by
      by_contra hfin
      have h1 : IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ (-1 : ℝ)) (ball (0 : ℝ) 1) volume := by
        refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ ‖x‖ ^ (-1 : ℝ)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hae : (fun x : ℝ ↦ ‖‖x‖ ^ (-1 : ℝ)‖ₑ) =ᵐ[(volume : Measure ℝ).restrict (ball 0 1)]
            realPowerWeight (-1) := by
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
            (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ)))] with x hx
          have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hxpos.le _),
            ← ENNReal.ofReal_rpow_of_pos hxpos, ofReal_norm, realPowerWeight_apply]
        simpa only [lintegral_congr_ae hae] using lt_top_iff_ne_top.mpr hfin
      have h1' : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 1) volume :=
        (h1.mono_set fun x hx ↦ by
          rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩).congr_fun
            (fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx.1.le]) measurableSet_Ioo
      have h2 := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h1'
      linarith
    rw [htop, ENNReal.top_div_of_ne_top (by norm_num), ENNReal.top_rpow_of_pos (by positivity)]
  have hrhs : (C : ℝ≥0∞) * ⨍⁻ y in ball (0 : ℝ) 1, realPowerWeight γ y ∂(volume : Measure ℝ) <
      ∞ := by
    have hA1 := isMuckenhouptOne_realPowerWeight hγ_lo hγ_hi
    have hfin := (hA1.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two
      (x := (0 : ℝ)) zero_lt_one (by rw [hvol]; exact ENNReal.ofNat_lt_top)
    rw [withDensity_apply _ measurableSet_ball] at hfin
    rw [setLAverage_eq, hvol]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.div_lt_top hfin.ne (by norm_num))
  rw [hlhs] at hball
  exact lt_irrefl ∞ (hrhs.trans_le' hball)

end Witnesses

end MeasureTheory

end
