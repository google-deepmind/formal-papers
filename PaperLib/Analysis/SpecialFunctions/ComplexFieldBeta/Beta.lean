module

public import PaperLib.Analysis.SpecialFunctions.ComplexFieldBeta.Gamma

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Complex-Field Beta Function and Convolution Beta Integral

This module develops the Gelfand–Graev–Retakh complex-field Beta function `Complex.betaC` on
`Complex.FieldExponent`, its sharp integrability criterion, its closed-form evaluation via
Gaussian regularization, and its rescaled/translated convolution identity:

1. **Complex-field Beta integrand and Beta function (`Complex.betaCIntegrand`, `Complex.betaC`)**:
   $\beta^{\mathbb{C}}(\mathbf{a}, \mathbf{b}) := \frac{1}{\pi} \int_{\mathbb{C}}
   z^{\mathbf{a} - \mathbf{1}} (1 - z)^{\mathbf{b} - \mathbf{1}}\,\mathrm{d}z$, together with
   measurability, modulus evaluation (`norm_betaCIntegrand`), conjugation symmetry (`betaC_conj`),
   and commutativity (`betaC_comm`).
2. **Sharp integrability criterion (`integrable_betaCIntegrand_iff`)**:
   `Integrable (betaCIntegrand α β)` holds if and only if `0 < α.floor`, `0 < β.floor`, and
   `(α + β).floor < 1`, proved via polar coordinates on `ball 0 (1 / 2)`, `ball 1 (1 / 2)` (by
   `z ↦ 1 - z` symmetry), the bounded annulus `closedBall 0 2 \ (ball 0 (1 / 2) ∪ ball 1 (1 / 2))`,
   and `(closedBall 0 2)ᶜ`.
3. **Gaussian regularization evaluation (`betaC_eq_gammaC_mul_gammaC_div`)**:
   for `0 < α.floor`, `0 < β.floor`, and `(α + β).floor < 1`,
   `betaC α β = gammaC α * gammaC β / gammaC (α + β)`, proved by Fubini factorization and the
   open change of variables `(v, t) ↦ (v * t, v * (1 - t))` on `{p : ℂ × ℂ | p.1 ≠ 0}`, followed
   by Dominated Convergence via `exists_bound_gaussianGammaC` and `tendsto_gaussianGammaC_zero`.
4. **Rescaled convolution Beta integral (`integral_fieldPow_mul_sub_eq`)**:
   integrability for `u ≠ 0` (`integrable_fieldPow_mul_sub`), the Bochner integral identity
   for all `u : ℂ` (including `u = 0`), and the exact `ENNReal` Lebesgue integral identity
   (`lintegral_norm_fieldPow_mul_sub_eq`).
5. **Non-vacuity and sharpness witnesses**: concrete evaluations at diagonal exponents
   `(1/2, 1/4)` and nonzero-spin exponents `⟨3 / 4, 1⟩`, `⟨1 / 4, 0⟩`, together with divergence
   witnesses at boundary weights `α.floor = 0`, `β.floor = 0`, and `(α + β).floor = 1`.

## Main declarations

- `Complex.betaCIntegrand`, `Complex.betaCIntegrand_def`, `Complex.measurable_betaCIntegrand`,
  `Complex.norm_betaCIntegrand`, `Complex.norm_betaCIntegrand_eq_betaCIntegrand_ofComplex`,
  `Complex.betaCIntegrand_one_sub`:
  complex-field Beta integrand and its symmetry/measurability/norm API.
- `Complex.betaC`, `Complex.betaC_def`, `Complex.betaC_comm`, `Complex.betaC_conj`:
  complex-field Beta function and its symmetry properties.
- `Complex.integrable_betaCIntegrand_iff`:
  sharp necessary and sufficient integrability condition on `Complex.FieldExponent`.
- `Complex.betaC_eq_gammaC_mul_gammaC_div`, `Complex.betaC_ofComplex_real_pos`:
  exact evaluation `gammaC α * gammaC β / gammaC (α + β)` via Gaussian regularization
  and positivity on real weights.
- `Complex.integrable_fieldPow_mul_sub`, `Complex.integral_fieldPow_mul_sub_eq`,
  `Complex.lintegral_norm_fieldPow_mul_sub_eq`:
  rescaled/translated convolution Beta integral and its `ENNReal` norm identity.
- `Complex.betaC_half_quarter_witness`, `Complex.betaC_three_fourths_spin_one_quarter_witness`,
  `Complex.not_integrable_betaCIntegrand_zero_left`,
  `Complex.not_integrable_betaCIntegrand_zero_right`,
  `Complex.not_integrable_betaCIntegrand_sum_one`:
  non-vacuity evaluations and integrability-sharpness witnesses.

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Complex-field Beta integrand and Beta function -/

/-- The complex-field Beta integrand `z ^ (α - 1) * (1 - z) ^ (β - 1)` on `ℂ`. -/
noncomputable def betaCIntegrand (α β : FieldExponent) (z : ℂ) : ℂ :=
  fieldPow z (α - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit)

/-- Unfolding identity for `Complex.betaCIntegrand`. -/
theorem betaCIntegrand_def (α β : FieldExponent) (z : ℂ) :
    betaCIntegrand α β z =
      fieldPow z (α - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit) :=
  rfl

@[simp, grind =]
theorem betaCIntegrand_zero (α β : FieldExponent) : betaCIntegrand α β 0 = 0 := by
  simp [betaCIntegrand_def]

@[simp, grind =]
theorem betaCIntegrand_one (α β : FieldExponent) : betaCIntegrand α β 1 = 0 := by
  simp [betaCIntegrand_def]

/-- Reflection symmetry `betaCIntegrand α β (1 - z) = betaCIntegrand β α z`. -/
@[simp, grind =]
theorem betaCIntegrand_one_sub (α β : FieldExponent) (z : ℂ) :
    betaCIntegrand α β (1 - z) = betaCIntegrand β α z := by
  rw [betaCIntegrand_def, betaCIntegrand_def, sub_sub_cancel, mul_comm]

/-- Conjugation symmetry:
`betaCIntegrand α.conj β.conj (starRingEnd ℂ z) = betaCIntegrand α β z`. -/
@[simp, grind =]
theorem betaCIntegrand_conj (α β : FieldExponent) (z : ℂ) :
    betaCIntegrand α.conj β.conj (starRingEnd ℂ z) = betaCIntegrand α β z := by
  rw [betaCIntegrand_def, betaCIntegrand_def,
    show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp, fieldPow_conj, fieldPow_conj,
    FieldExponent.conj_sub, FieldExponent.conj_unit, FieldExponent.conj_conj,
    FieldExponent.conj_sub, FieldExponent.conj_unit, FieldExponent.conj_conj]

/-- Measurability of `z ↦ betaCIntegrand α β z` on `ℂ`. -/
theorem measurable_betaCIntegrand (α β : FieldExponent) : Measurable (betaCIntegrand α β) := by
  have h : betaCIntegrand α β = fun z : ℂ ↦
      fieldPow z (α - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit) := rfl
  rw [h]
  exact (measurable_fieldPow _).mul
    ((measurable_fieldPow _).comp (continuous_const.sub continuous_id).measurable)

/-- Modulus of `betaCIntegrand α β z` away from `z = 0` and `z = 1`. -/
theorem norm_betaCIntegrand (α β : FieldExponent) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ‖betaCIntegrand α β z‖ = ‖z‖ ^ (2 * α.floor - 2) * ‖1 - z‖ ^ (2 * β.floor - 2) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [betaCIntegrand_def, norm_mul, norm_fieldPow hz0, norm_fieldPow h1z,
    FieldExponent.floor_sub, FieldExponent.floor_unit, FieldExponent.floor_sub,
    FieldExponent.floor_unit]
  ring_nf

/-- Embedding of `‖betaCIntegrand α β z‖` into `ℂ` for all `z : ℂ`. -/
theorem norm_betaCIntegrand_eq_betaCIntegrand_ofComplex (α β : FieldExponent) (z : ℂ) :
    (‖betaCIntegrand α β z‖ : ℂ) =
      betaCIntegrand (FieldExponent.ofComplex α.floor) (FieldExponent.ofComplex β.floor) z := by
  rw [betaCIntegrand_def, betaCIntegrand_def, norm_mul, ofReal_mul,
    norm_fieldPow_eq_fieldPow_ofComplex, norm_fieldPow_eq_fieldPow_ofComplex]
  simp only [FieldExponent.floor_sub, FieldExponent.floor_unit, ofReal_sub, ofReal_one,
    FieldExponent.ofComplex_sub]
  rw [← FieldExponent.unit_def]

/-- The Gelfand–Graev–Retakh complex-field Beta function
`betaC α β = π⁻¹ * ∫ z : ℂ, fieldPow z (α - 1) * fieldPow (1 - z) (β - 1)`. -/
noncomputable def betaC (α β : FieldExponent) : ℂ :=
  (π : ℂ)⁻¹ * ∫ z : ℂ, betaCIntegrand α β z

/-- Unfolding identity for `Complex.betaC`. -/
theorem betaC_def (α β : FieldExponent) :
    betaC α β = (π : ℂ)⁻¹ * ∫ z : ℂ, betaCIntegrand α β z :=
  rfl

/-- Symmetry `betaC α β = betaC β α` for all `α, β : FieldExponent`. -/
theorem betaC_comm (α β : FieldExponent) : betaC α β = betaC β α := by
  rw [betaC_def, betaC_def, ← integral_sub_left_eq_self (betaCIntegrand α β) volume (1 : ℂ)]
  simp_rw [betaCIntegrand_one_sub]

/-- Conjugation symmetry `betaC α.conj β.conj = betaC α β`. -/
@[simp, grind =]
theorem betaC_conj (α β : FieldExponent) : betaC α.conj β.conj = betaC α β := by
  rw [betaC_def, betaC_def]
  congr 1
  rw [← conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding]
  congr 1
  ext z
  exact betaCIntegrand_conj α β z

/-! ### Sharp integrability criterion for `betaCIntegrand` -/

private lemma rpow_mem_Icc_bounds {a b x p : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (a ^ p) (b ^ p) ≤ x ^ p ∧ x ^ p ≤ max (a ^ p) (b ^ p) := by
  rcases le_or_gt 0 p with hp | hp
  · have h1 : a ^ p ≤ x ^ p := Real.rpow_le_rpow ha.le hax hp
    have h2 : x ^ p ≤ b ^ p := Real.rpow_le_rpow (ha.le.trans hax) hxb hp
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · have h1 : b ^ p ≤ x ^ p := Real.rpow_le_rpow_of_nonpos (ha.trans_le hax) hxb hp.le
    have h2 : x ^ p ≤ a ^ p := Real.rpow_le_rpow_of_nonpos ha hax hp.le
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

private lemma integrableOn_radial_iff {f : ℂ → ℂ} (hf : Measurable f) {S : Set ℂ}
    (hS : MeasurableSet S) {R : Set ℝ} (hR : MeasurableSet R) (hR_pos : R ⊆ Ioi (0 : ℝ))
    (hS_iff : ∀ p ∈ Complex.polarCoord.target, Complex.polarCoord.symm p ∈ S ↔ p.1 ∈ R)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ r ∈ R, 0 ≤ g r)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbounds : ∀ p ∈ R ×ˢ Ioo (-π) π,
      c₁ * g p.1 ≤ p.1 * ‖f (Complex.polarCoord.symm p)‖ ∧
        p.1 * ‖f (Complex.polarCoord.symm p)‖ ≤ c₂ * g p.1) :
    IntegrableOn f S volume ↔ IntegrableOn g R volume := by
  have hsub : R ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    intro p hp
    exact ⟨hR_pos hp.1, hp.2⟩
  have hprod_meas : MeasurableSet (R ×ˢ Ioo (-π) π) := hR.prod measurableSet_Ioo
  have hlin_eq : ∫⁻ z in S, ENNReal.ofReal ‖f z‖ =
      ∫⁻ p in R ×ˢ Ioo (-π) π, ENNReal.ofReal (p.1 * ‖f (Complex.polarCoord.symm p)‖) := by
    have hpol := (Complex.lintegral_comp_polarCoord_symm
      (S.indicator (fun z : ℂ ↦ ENNReal.ofReal ‖f z‖))).symm
    have hcongr : EqOn
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
          S.indicator (fun z : ℂ ↦ ENNReal.ofReal ‖f z‖) (Complex.polarCoord.symm p))
        (fun p : ℝ × ℝ ↦ (R ×ˢ Ioo (-π) π).indicator
          (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 * ‖f (Complex.polarCoord.symm q)‖)) p)
        Complex.polarCoord.target := by
      intro p hp
      have hp1 : 0 ≤ p.1 := le_of_lt hp.1
      simp only [smul_eq_mul]
      by_cases hpR : p ∈ R ×ˢ Ioo (-π) π
      · have hpS : Complex.polarCoord.symm p ∈ S := (hS_iff p hp).mpr hpR.1
        rw [indicator_of_mem hpS, indicator_of_mem hpR, ENNReal.ofReal_mul hp1]
      · have hpS : Complex.polarCoord.symm p ∉ S := fun h ↦ hpR ⟨(hS_iff p hp).mp h, hp.2⟩
        rw [indicator_of_notMem hpS, indicator_of_notMem hpR, mul_zero]
    rw [← lintegral_indicator hS, hpol,
      show _root_.polarCoord.target = Complex.polarCoord.target from rfl,
      setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hcongr,
      ← lintegral_indicator Complex.polarCoord.open_target.measurableSet,
      Set.indicator_indicator, Set.inter_eq_right.mpr hsub, lintegral_indicator hprod_meas]
  let L : ℝ≥0∞ := ∫⁻ r in R, ENNReal.ofReal (g r)
  let V : ℝ≥0∞ := volume (Ioo (-π) π)
  have hV_pos : V ≠ 0 := by
    dsimp only [V]
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hV_top : V ≠ ⊤ := by
    dsimp only [V]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hconst_prod (c : ℝ) (hc : 0 ≤ c) :
      ∫⁻ p in R ×ˢ Ioo (-π) π, ENNReal.ofReal (c * g p.1) = ENNReal.ofReal c * (L * V) := by
    have hcongr : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c * g p.1))
        (fun p : ℝ × ℝ ↦ (ENNReal.ofReal c * ENNReal.ofReal (g p.1)) * (1 : ℝ≥0∞))
        (R ×ˢ Ioo (-π) π) := by
      intro p _
      dsimp only
      rw [ENNReal.ofReal_mul hc, mul_one]
    rw [setLIntegral_congr_fun hprod_meas hcongr, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict]
    have hmul := lintegral_prod_mul (μ := volume.restrict R) (ν := volume.restrict (Ioo (-π) π))
      (f := fun r : ℝ ↦ ENNReal.ofReal c * ENNReal.ofReal (g r)) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
      (aemeasurable_const.mul hg_meas.ennreal_ofReal.aemeasurable) aemeasurable_const
    rw [hmul, lintegral_const_mul _ hg_meas.ennreal_ofReal, setLIntegral_const, one_mul, mul_assoc]
  have hlow : ENNReal.ofReal c₁ * (L * V) ≤ ∫⁻ z in S, ENNReal.ofReal ‖f z‖ := by
    rw [← hconst_prod c₁ hc₁.le, hlin_eq]
    refine setLIntegral_mono_ae' hprod_meas (Eventually.of_forall fun p hp ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (hbounds p hp).1
  have hupp : ∫⁻ z in S, ENNReal.ofReal ‖f z‖ ≤ ENNReal.ofReal c₂ * (L * V) := by
    rw [← hconst_prod c₂ hc₂.le, hlin_eq]
    refine setLIntegral_mono_ae' hprod_meas (Eventually.of_forall fun p hp ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (hbounds p hp).2
  have hf_iff : IntegrableOn f S volume ↔ ∫⁻ z in S, ENNReal.ofReal ‖f z‖ < ⊤ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hf.aestronglyMeasurable.restrict, ?_⟩⟩
    · have hfin := h.hasFiniteIntegral
      rwa [hasFiniteIntegral_iff_norm] at hfin
    · rwa [hasFiniteIntegral_iff_norm]
  have hg_iff : IntegrableOn g R volume ↔ L < ⊤ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hg_meas.aestronglyMeasurable.restrict, ?_⟩⟩
    · have hfin := h.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hfin
      refine lt_of_le_of_lt (le_of_eq ?_) hfin
      refine setLIntegral_congr_fun hR fun r hr ↦ ?_
      rw [Real.norm_of_nonneg (hg_nn r hr)]
    · rw [hasFiniteIntegral_iff_norm]
      refine lt_of_le_of_lt (le_of_eq ?_) h
      refine setLIntegral_congr_fun hR fun r hr ↦ ?_
      rw [Real.norm_of_nonneg (hg_nn r hr)]
  rw [hf_iff, hg_iff]
  constructor
  · intro hfin
    by_contra htop
    have hL_top : L = ⊤ := top_le_iff.mp (not_lt.mp htop)
    have hmul_top : ENNReal.ofReal c₁ * (L * V) = ⊤ := by
      rw [hL_top, ENNReal.top_mul hV_pos, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₁).ne']
    rw [hmul_top, top_le_iff] at hlow
    exact hfin.ne hlow
  · intro hL_lt
    refine lt_of_le_of_lt hupp ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hL_lt hV_top.lt_top)

private lemma integrableOn_ball_zero_iff {α β : FieldExponent} :
    IntegrableOn (betaCIntegrand α β) (Metric.ball (0 : ℂ) (1 / 2)) volume ↔ 0 < α.floor := by
  let q : ℝ := 2 * β.floor - 2
  let c₁ : ℝ := min ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q)
  let c₂ : ℝ := max ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q)
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ min_le_max
  have hrad : IntegrableOn (betaCIntegrand α β) (Metric.ball (0 : ℂ) (1 / 2)) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (2 * α.floor - 1)) (Ioo (0 : ℝ) (1 / 2)) volume := by
    refine integrableOn_radial_iff (measurable_betaCIntegrand α β) measurableSet_ball
      measurableSet_Ioo Ioo_subset_Ioi_self ?_ (measurable_id.pow_const _)
      (fun r hr ↦ Real.rpow_nonneg hr.1.le _) hc₁ hc₂ ?_
    · intro p hp
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      exact ⟨fun h ↦ ⟨hp.1, h⟩, fun h ↦ h.2⟩
    · rintro ⟨r, θ⟩ ⟨⟨hr0, hr12⟩, _⟩
      let z := Complex.polarCoord.symm (r, θ)
      have hz_norm : ‖z‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hr0.ne')
      have hz1 : z ≠ 1 := fun h ↦ by
        rw [h, norm_one] at hz_norm
        linarith
      have h1z_low : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one, hz_norm] at htri
        linarith
      have h1z_upp : ‖1 - z‖ ≤ 3 / 2 := by
        have htri := norm_sub_le (1 : ℂ) z
        rw [norm_one, hz_norm] at htri
        linarith
      have hq := rpow_mem_Icc_bounds (a := 1 / 2) (b := 3 / 2) (x := ‖1 - z‖) (p := q)
        (by positivity) h1z_low h1z_upp
      have hr_mul : r * ‖z‖ ^ (2 * α.floor - 2) = r ^ (2 * α.floor - 1) := by
        rw [hz_norm, mul_comm, ← Real.rpow_add_one hr0.ne']
        congr 1
        ring
      have hprod_eq : r * ‖betaCIntegrand α β z‖ = r ^ (2 * α.floor - 1) * ‖1 - z‖ ^ q := by
        rw [norm_betaCIntegrand α β hz0 hz1, ← mul_assoc, hr_mul]
      rw [hprod_eq, mul_comm c₁, mul_comm c₂]
      have hr_nn : 0 ≤ r ^ (2 * α.floor - 1) := Real.rpow_nonneg hr0.le _
      exact ⟨mul_le_mul_of_nonneg_left hq.1 hr_nn, mul_le_mul_of_nonneg_left hq.2 hr_nn⟩
  rw [hrad, intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)]
  constructor <;> intro h <;> linarith

private lemma integrableOn_ball_one_iff {α β : FieldExponent} :
    IntegrableOn (betaCIntegrand α β) (Metric.ball (1 : ℂ) (1 / 2)) volume ↔ 0 < β.floor := by
  let e := MeasurableEquiv.subLeft (1 : ℂ)
  have hmp : MeasurePreserving e volume volume := volume.measurePreserving_sub_left (1 : ℂ)
  have hpre : e ⁻¹' Metric.ball (0 : ℂ) (1 / 2) = Metric.ball (1 : ℂ) (1 / 2) := by
    ext z
    rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm,
      norm_sub_rev]
    rfl
  have hsymm : betaCIntegrand β α ∘ e = betaCIntegrand α β := by
    ext z
    exact betaCIntegrand_one_sub β α z
  rw [← integrableOn_ball_zero_iff (α := β) (β := α), ← hsymm, ← hpre]
  exact hmp.integrableOn_comp_preimage e.measurableEmbedding

private lemma integrableOn_compact_middle (α β : FieldExponent) :
    IntegrableOn (betaCIntegrand α β)
      (Metric.closedBall (0 : ℂ) 2 \ (Metric.ball (0 : ℂ) (1 / 2) ∪ Metric.ball (1 : ℂ) (1 / 2)))
      volume := by
  let K : Set ℂ :=
    Metric.closedBall (0 : ℂ) 2 \ (Metric.ball (0 : ℂ) (1 / 2) ∪ Metric.ball (1 : ℂ) (1 / 2))
  let p : ℝ := 2 * α.floor - 2
  let q : ℝ := 2 * β.floor - 2
  let M : ℝ := max ((1 / 2 : ℝ) ^ p) (2 ^ p) * max ((1 / 2 : ℝ) ^ q) (3 ^ q)
  have hmeas_K : MeasurableSet K :=
    measurableSet_closedBall.diff (measurableSet_ball.union measurableSet_ball)
  have hvol_K : volume K < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt
      (ProperSpace.isCompact_closedBall (0 : ℂ) 2).measure_lt_top
  refine (integrableOn_const_iff (C := M) (μ := volume) (s := K)).mpr (Or.inr hvol_K) |>.mono'
    (measurable_betaCIntegrand α β).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hmeas_K] with z hz
  have hz_ball2 : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
  have hz_low : (1 / 2 : ℝ) ≤ ‖z‖ := by
    have hnb : z ∉ Metric.ball (0 : ℂ) (1 / 2) := fun h ↦ hz.2 (Or.inl h)
    simpa [Metric.mem_ball, dist_zero_right, not_lt] using hnb
  have h1z_low : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
    have hnb : z ∉ Metric.ball (1 : ℂ) (1 / 2) := fun h ↦ hz.2 (Or.inr h)
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hnb
  have h1z_upp : ‖1 - z‖ ≤ 3 := by
    have htri := norm_sub_le (1 : ℂ) z
    rw [norm_one] at htri
    linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1z_low; linarith
  have hp := rpow_mem_Icc_bounds (a := 1 / 2) (b := 2) (x := ‖z‖) (p := p)
    (by positivity) hz_low hz_ball2
  have hq := rpow_mem_Icc_bounds (a := 1 / 2) (b := 3) (x := ‖1 - z‖) (p := q)
    (by positivity) h1z_low h1z_upp
  rw [norm_betaCIntegrand α β hz0 hz1]
  exact mul_le_mul hp.2 hq.2 (by positivity) (le_trans (by positivity) hp.2)

private lemma integrableOn_compl_closedBall_two_iff {α β : FieldExponent} :
    IntegrableOn (betaCIntegrand α β) (Metric.closedBall (0 : ℂ) 2)ᶜ volume ↔
      (α + β).floor < 1 := by
  let q : ℝ := 2 * β.floor - 2
  let c₁ : ℝ := min ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q)
  let c₂ : ℝ := max ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q)
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ min_le_max
  have hrad : IntegrableOn (betaCIntegrand α β) (Metric.closedBall (0 : ℂ) 2)ᶜ volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (2 * (α + β).floor - 3)) (Ioi (2 : ℝ)) volume := by
    refine integrableOn_radial_iff (measurable_betaCIntegrand α β) measurableSet_closedBall.compl
      measurableSet_Ioi (Ioi_subset_Ioi zero_le_two) ?_ (measurable_id.pow_const _)
      (fun r hr ↦ Real.rpow_nonneg (zero_lt_two.trans hr).le _) hc₁ hc₂ ?_
    · intro p hp
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
        Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      rfl
    · rintro ⟨r, θ⟩ ⟨hr2, _⟩
      have hr2' : 2 < r := hr2
      have hr0 : 0 < r := zero_lt_two.trans hr2'
      let z := Complex.polarCoord.symm (r, θ)
      have hz_norm : ‖z‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hr0.ne')
      have hz1 : z ≠ 1 := fun h ↦ by
        rw [h, norm_one] at hz_norm
        linarith
      have h1z_low : (1 / 2 : ℝ) ≤ ‖1 - z‖ / r := by
        rw [le_div_iff₀ hr0]
        have htri := norm_sub_norm_le z (1 : ℂ)
        rw [norm_sub_rev, norm_one, hz_norm] at htri
        linarith
      have h1z_upp : ‖1 - z‖ / r ≤ 3 / 2 := by
        rw [div_le_iff₀ hr0]
        have htri := norm_sub_le (1 : ℂ) z
        rw [norm_one, hz_norm] at htri
        linarith
      have hq := rpow_mem_Icc_bounds (a := 1 / 2) (b := 3 / 2) (x := ‖1 - z‖ / r) (p := q)
        (by positivity) h1z_low h1z_upp
      have hprod_eq : r * ‖betaCIntegrand α β z‖ =
          r ^ (2 * (α + β).floor - 3) * (‖1 - z‖ / r) ^ q := by
        rw [norm_betaCIntegrand α β hz0 hz1, hz_norm,
          Real.div_rpow (norm_nonneg _) hr0.le]
        calc
          r * (r ^ (2 * α.floor - 2) * ‖1 - z‖ ^ q)
              = (r * r ^ (2 * α.floor - 2) * r ^ q) * (‖1 - z‖ ^ q / r ^ q) := by
                field_simp [Real.rpow_pos_of_pos hr0 q]
          _ = r ^ (2 * (α + β).floor - 3) * (‖1 - z‖ ^ q / r ^ q) := by
                rw [mul_comm r, ← Real.rpow_add_one hr0.ne', ← Real.rpow_add hr0,
                  FieldExponent.floor_add]
                congr 2
                dsimp only [q]
                ring
      rw [hprod_eq, mul_comm c₁, mul_comm c₂]
      have hr_nn : 0 ≤ r ^ (2 * (α + β).floor - 3) := Real.rpow_nonneg hr0.le _
      exact ⟨mul_le_mul_of_nonneg_left hq.1 hr_nn, mul_le_mul_of_nonneg_left hq.2 hr_nn⟩
  rw [hrad, integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- Sharp necessary and sufficient condition for Lebesgue integrability of `betaCIntegrand α β`
on `ℂ`: `0 < α.floor ∧ 0 < β.floor ∧ (α + β).floor < 1`. -/
theorem integrable_betaCIntegrand_iff {α β : FieldExponent} :
    Integrable (betaCIntegrand α β) volume ↔
      0 < α.floor ∧ 0 < β.floor ∧ (α + β).floor < 1 := by
  let B₀ := Metric.ball (0 : ℂ) (1 / 2)
  let B₁ := Metric.ball (1 : ℂ) (1 / 2)
  let K := Metric.closedBall (0 : ℂ) 2 \ (B₀ ∪ B₁)
  let E := (Metric.closedBall (0 : ℂ) 2)ᶜ
  have huniv : B₀ ∪ B₁ ∪ K ∪ E = univ := by
    ext z
    simp only [mem_univ, iff_true, mem_union, Set.mem_sdiff, mem_compl_iff,
      Metric.mem_closedBall, dist_zero_right, B₀, B₁, K, E]
    by_cases h2 : ‖z‖ ≤ 2
    · by_cases hb : z ∈ Metric.ball (0 : ℂ) (1 / 2) ∨ z ∈ Metric.ball (1 : ℂ) (1 / 2)
      · rcases hb with h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr ⟨h2, hb⟩)
    · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv, integrableOn_union, integrableOn_union, integrableOn_union,
    integrableOn_ball_zero_iff, integrableOn_ball_one_iff,
    integrableOn_compl_closedBall_two_iff]
  have hK := integrableOn_compact_middle α β
  exact ⟨fun ⟨⟨⟨h1, h2⟩, _⟩, h4⟩ ↦ ⟨h1, h2, h4⟩,
    fun ⟨h1, h2, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, hK⟩, h4⟩⟩

/-! ### Evaluation of `betaC` via Gaussian regularization -/

private noncomputable def gaussianPairIntegrand (α β : FieldExponent) (ε : ℝ) (p : ℂ × ℂ) : ℂ :=
  fieldPow p.1 (α - FieldExponent.unit) * fieldPow p.2 (β - FieldExponent.unit) *
    exp (-(ε : ℂ) * ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) + 2 * I * (p.1 + p.2).re)

private lemma gaussianPairIntegrand_eq_mul (α β : FieldExponent) (ε : ℝ) (p : ℂ × ℂ) :
    gaussianPairIntegrand α β ε p =
      gaussianGammaCIntegrand ε α p.1 * gaussianGammaCIntegrand ε β p.2 := by
  rw [gaussianPairIntegrand, gaussianGammaCIntegrand_def, gaussianGammaCIntegrand_def]
  have hexp :
      exp (-(ε : ℂ) * ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) + 2 * I * (p.1 + p.2).re) =
        exp (-(ε : ℂ) * (‖p.1‖ ^ 2 : ℂ) + 2 * I * p.1.re) *
          exp (-(ε : ℂ) * (‖p.2‖ ^ 2 : ℂ) + 2 * I * p.2.re) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [ofReal_add, ofReal_pow, add_re]
    ring
  rw [hexp]
  ring

private lemma integrable_gaussianPairIntegrand {α β : FieldExponent} (hα : 0 < α.floor)
    (hβ : 0 < β.floor) {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussianPairIntegrand α β ε) volume := by
  have hfun : gaussianPairIntegrand α β ε = fun p : ℂ × ℂ ↦
      gaussianGammaCIntegrand ε α p.1 * gaussianGammaCIntegrand ε β p.2 :=
    funext (gaussianPairIntegrand_eq_mul α β ε)
  rw [hfun, Measure.volume_eq_prod ℂ ℂ]
  exact (integrable_gaussianGammaCIntegrand hε hα).mul_prod
    (integrable_gaussianGammaCIntegrand hε hβ)

private noncomputable def phiBeta (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 * p.2, p.1 * (1 - p.2))

private noncomputable def dphiBetaCLM (p : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((1 - p.2) • ContinuousLinearMap.fst ℂ ℂ ℂ - p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ)

private lemma hasFDerivAt_phiBeta (p : ℂ × ℂ) :
    HasFDerivAt phiBeta ((dphiBetaCLM p).restrictScalars ℝ) p := by
  rcases p with ⟨v, t⟩
  have hc : HasFDerivAt phiBeta (dphiBetaCLM (v, t)) (v, t) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : ℂ × ℂ ↦ phiBeta ((v, t) + h) - phiBeta (v, t) - dphiBetaCLM (v, t) h) =
        fun h : ℂ × ℂ ↦ (h.1 * h.2, -(h.1 * h.2)) := by
      ext ⟨dv, dt⟩
      · change (v + dv) * (t + dt) - v * t - (t * dv + v * dt) = dv * dt
        ring
      · change (v + dv) * (1 - (t + dt)) - v * (1 - t) - ((1 - t) * dv - v * dt) = -(dv * dt)
        ring
    rw [hrem, Asymptotics.isLittleO_iff]
    intro c hc0
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) hc0] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have h1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    have h2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
    have hnorm : ‖(h.1 * h.2, -(h.1 * h.2))‖ = ‖h.1‖ * ‖h.2‖ := by
      rw [Prod.norm_def, norm_neg, norm_mul, max_self]
    rw [hnorm]
    calc ‖h.1‖ * ‖h.2‖ ≤ ‖h‖ * ‖h‖ := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  exact hc.restrictScalars ℝ

private lemma det_dphiBetaCLM (p : ℂ × ℂ) :
    ((dphiBetaCLM p).restrictScalars ℝ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).det = ‖p.1‖ ^ 2 := by
  let fL : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := (dphiBetaCLM p : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ)
  have hfL_det : fL.det = -p.1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
    simp only [fL, dphiBetaCLM, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, add_apply,
      sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [show ((dphiBetaCLM p).restrictScalars ℝ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = fL.restrictScalars ℝ from rfl,
    LinearMap.det_restrictScalars_eq_normSq, hfL_det, normSq_neg, normSq_eq_norm_sq]

private lemma phiBeta_injOn : Set.InjOn phiBeta {p : ℂ × ℂ | p.1 ≠ 0} := by
  rintro ⟨v₁, t₁⟩ hv₁ ⟨v₂, t₂⟩ hv₂ heq
  have hv₁' : v₁ ≠ 0 := hv₁
  have h1 : v₁ * t₁ = v₂ * t₂ := congrArg Prod.fst heq
  have h2 : v₁ * (1 - t₁) = v₂ * (1 - t₂) := congrArg Prod.snd heq
  have hv_eq : v₁ = v₂ := by
    calc v₁ = v₁ * t₁ + v₁ * (1 - t₁) := by ring
      _ = v₂ * t₂ + v₂ * (1 - t₂) := by rw [h1, h2]
      _ = v₂ := by ring
  subst hv_eq
  exact Prod.ext rfl (mul_left_cancel₀ hv₁' h1)

private lemma phiBeta_image :
    phiBeta '' {p : ℂ × ℂ | p.1 ≠ 0} = {q : ℂ × ℂ | q.1 + q.2 ≠ 0} := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨v, t⟩, hv, h⟩
    have hv' : v ≠ 0 := hv
    have hsum : (phiBeta (v, t)).1 + (phiBeta (v, t)).2 = v := by
      simp only [phiBeta]
      ring
    have hzw : (phiBeta (v, t)).1 + (phiBeta (v, t)).2 = z + w := by rw [h]
    change z + w ≠ 0
    rw [← hzw, hsum]
    exact hv'
  · intro hzw
    have hzw' : z + w ≠ 0 := hzw
    refine ⟨(z + w, z / (z + w)), hzw', ?_⟩
    simp only [phiBeta]
    ext
    · exact mul_div_cancel₀ z hzw'
    · field_simp [hzw']
      ring

private lemma phiBeta_image_ae_eq_univ :
    phiBeta '' {p : ℂ × ℂ | p.1 ≠ 0} =ᵐ[volume] Set.univ := by
  rw [phiBeta_image]
  let L : ℂ × ℂ →ₗ[ℝ] ℂ := LinearMap.fst ℝ ℂ ℂ + LinearMap.snd ℝ ℂ ℂ
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.ker L := htop ▸ trivial
    rw [LinearMap.mem_ker] at hmem
    simp [L] at hmem
  have hvol0 : volume (LinearMap.ker L : Set (ℂ × ℂ)) = 0 := by
    rw [Measure.volume_eq_prod ℂ ℂ]
    exact Measure.addHaar_submodule ((volume : Measure ℂ).prod (volume : Measure ℂ)) L.ker hker_ne
  have hcompl : ({q : ℂ × ℂ | q.1 + q.2 ≠ 0}ᶜ : Set (ℂ × ℂ)) = (LinearMap.ker L : Set (ℂ × ℂ)) := by
    ext q
    simp [L, LinearMap.mem_ker]
  rw [ae_eq_univ, hcompl]
  exact hvol0

private lemma norm_sq_smul_gaussianPairIntegrand_phiBeta (α β : FieldExponent) (ε : ℝ)
    (p : ℂ × ℂ) :
    ‖p.1‖ ^ 2 • gaussianPairIntegrand α β ε (phiBeta p) =
      betaCIntegrand α β p.2 *
        gaussianGammaCIntegrand (ε * (‖p.2‖ ^ 2 + ‖1 - p.2‖ ^ 2)) (α + β) p.1 := by
  rcases p with ⟨v, t⟩
  dsimp only
  rw [real_smul, ofReal_pow, ← fieldPow_unit v, gaussianPairIntegrand, phiBeta, betaCIntegrand_def,
    gaussianGammaCIntegrand_def]
  have hpow :
      fieldPow v FieldExponent.unit *
          (fieldPow (v * t) (α - FieldExponent.unit) *
            fieldPow (v * (1 - t)) (β - FieldExponent.unit)) =
        betaCIntegrand α β t * fieldPow v (α + β - FieldExponent.unit) := by
    rw [fieldPow_mul, fieldPow_mul, betaCIntegrand_def]
    have hcomb :
        fieldPow v FieldExponent.unit *
            (fieldPow v (α - FieldExponent.unit) * fieldPow v (β - FieldExponent.unit)) =
          fieldPow v (α + β - FieldExponent.unit) := by
      rw [← fieldPow_add, ← fieldPow_add]
      congr 1
      abel
    calc
      fieldPow v FieldExponent.unit *
          (fieldPow v (α - FieldExponent.unit) * fieldPow t (α - FieldExponent.unit) *
            (fieldPow v (β - FieldExponent.unit) * fieldPow (1 - t) (β - FieldExponent.unit)))
          = (fieldPow t (α - FieldExponent.unit) * fieldPow (1 - t) (β - FieldExponent.unit)) *
              (fieldPow v FieldExponent.unit *
                (fieldPow v (α - FieldExponent.unit) * fieldPow v (β - FieldExponent.unit))) := by
        ring
      _ = (fieldPow t (α - FieldExponent.unit) * fieldPow (1 - t) (β - FieldExponent.unit)) *
            fieldPow v (α + β - FieldExponent.unit) := by rw [hcomb]
  have hexp :
      -(ε : ℂ) * ((‖v * t‖ ^ 2 + ‖v * (1 - t)‖ ^ 2 : ℝ) : ℂ) +
          2 * I * (v * t + v * (1 - t)).re =
        -((ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2) : ℝ) : ℂ) * (‖v‖ ^ 2 : ℂ) + 2 * I * v.re := by
    rw [show v * t + v * (1 - t) = v by ring, norm_mul, norm_mul, mul_pow, mul_pow]
    push_cast
    ring
  rw [← mul_assoc, hpow, betaCIntegrand_def, hexp]
  ring

private lemma one_half_le_norm_sq_add_norm_sq_one_sub (t : ℂ) :
    (1 / 2 : ℝ) ≤ ‖t‖ ^ 2 + ‖1 - t‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ ‖t‖ + ‖1 - t‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖t + (1 - t)‖ := by ring_nf
      _ ≤ ‖t‖ + ‖1 - t‖ := norm_add_le _ _
  have h2 : (1 : ℝ) ^ 2 ≤ (‖t‖ + ‖1 - t‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg t, norm_nonneg (1 - t)]) h1
  nlinarith [sq_nonneg (‖t‖ - ‖1 - t‖)]

private lemma continuousOn_gaussianGammaC (γ : FieldExponent) (h0 : 0 < γ.floor) :
    ContinuousOn (fun δ : ℝ ↦ gaussianGammaC δ γ) (Ioi (0 : ℝ)) := by
  intro δ hδ
  have hδ_pos : 0 < δ := hδ
  refine ContinuousAt.continuousWithinAt ?_
  rw [show (fun d : ℝ ↦ gaussianGammaC d γ) =
      fun d : ℝ ↦ (π : ℂ)⁻¹ * ∫ z : ℂ, gaussianGammaCIntegrand d γ z from
    funext fun d ↦ gaussianGammaC_def d γ]
  refine continuousAt_const.mul (continuousAt_of_dominated (bound := fun z ↦
    ‖gaussianGammaCIntegrand (δ / 2) γ z‖) ?_ ?_ (integrable_gaussianGammaCIntegrand
      (half_pos hδ_pos) h0).norm ?_)
  · filter_upwards with d
    exact ((measurable_fieldPow (γ - FieldExponent.unit)).mul (continuous_exp.measurable.comp
      (by fun_prop : Continuous (fun z : ℂ ↦ -(d : ℂ) * (‖z‖ ^ 2 : ℂ) + 2 * I * z.re)).measurable)
      ).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self hδ_pos)] with d hd
    filter_upwards with z
    by_cases hz : z = 0
    · subst hz
      simp [gaussianGammaCIntegrand_def]
    · rw [gaussianGammaCIntegrand_def, gaussianGammaCIntegrand_def, norm_mul, norm_mul,
        Complex.norm_exp, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hd' : δ / 2 < d := hd
      simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im,
        mul_zero, zero_sub, sq, neg_mul]
      have hsq : 0 ≤ ‖z‖ * ‖z‖ := mul_nonneg (norm_nonneg z) (norm_nonneg z)
      nlinarith
  · filter_upwards with z
    simp only [gaussianGammaCIntegrand_def]
    exact continuousAt_const.mul (ContinuousAt.cexp (((continuousAt_id.ofReal.neg).mul
      continuousAt_const).add continuousAt_const))

/-- Evaluation of the complex-field Beta function in terms of `gammaC`:
for `0 < α.floor`, `0 < β.floor`, and `(α + β).floor < 1`,
`betaC α β = gammaC α * gammaC β / gammaC (α + β)`. -/
theorem betaC_eq_gammaC_mul_gammaC_div {α β : FieldExponent} (hα : 0 < α.floor) (hβ : 0 < β.floor)
    (hαβ : (α + β).floor < 1) :
    betaC α β = gammaC α * gammaC β / gammaC (α + β) := by
  have hα_lt : α.floor < 1 := by
    have hfl := FieldExponent.floor_add α β
    linarith
  have hβ_lt : β.floor < 1 := by
    have hfl := FieldExponent.floor_add α β
    linarith
  have hαβ_pos : 0 < (α + β).floor := by
    rw [FieldExponent.floor_add]
    exact add_pos hα hβ
  let J : ℝ → ℂ := fun ε ↦ ∫ p : ℂ × ℂ, gaussianPairIntegrand α β ε p
  have hJ_fubini : ∀ ε > 0, J ε = (π : ℂ) ^ 2 * gaussianGammaC ε α * gaussianGammaC ε β := by
    intro ε hε
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfun : gaussianPairIntegrand α β ε = fun p : ℂ × ℂ ↦
        gaussianGammaCIntegrand ε α p.1 * gaussianGammaCIntegrand ε β p.2 :=
      funext (gaussianPairIntegrand_eq_mul α β ε)
    rw [show J ε = ∫ p : ℂ × ℂ, gaussianPairIntegrand α β ε p from rfl, hfun,
      Measure.volume_eq_prod ℂ ℂ, integral_prod_mul, gaussianGammaC_def, gaussianGammaC_def]
    field_simp [hpi]
  have htend_lhs : Tendsto J (𝓝[>] 0) (𝓝 ((π : ℂ) ^ 2 * gammaC α * gammaC β)) := by
    have hlim := ((tendsto_const_nhds (x := (π : ℂ) ^ 2)).mul
      (tendsto_gaussianGammaC_zero hα hα_lt)).mul (tendsto_gaussianGammaC_zero hβ hβ_lt)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hJ_fubini ε hε).symm
  let U : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage continuous_fst
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  let G : ℝ → ℂ × ℂ → ℂ := fun ε p ↦ betaCIntegrand α β p.2 *
    gaussianGammaCIntegrand (ε * (‖p.2‖ ^ 2 + ‖1 - p.2‖ ^ 2)) (α + β) p.1
  have hJ_cov : ∀ ε > 0,
      J ε = (π : ℂ) * ∫ t : ℂ, betaCIntegrand α β t *
        gaussianGammaC (ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2)) (α + β) := by
    intro ε hε
    have hint_pair : Integrable (gaussianPairIntegrand α β ε) volume :=
      integrable_gaussianPairIntegrand hα hβ hε
    have hcov_int : IntegrableOn (fun p : ℂ × ℂ ↦
        |(dphiBetaCLM p |>.restrictScalars ℝ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).det| •
          gaussianPairIntegrand α β ε (phiBeta p)) U volume := by
      rw [Measure.volume_eq_prod ℂ ℂ,
        ← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
          ((volume : Measure ℂ).prod (volume : Measure ℂ)) hU_meas
          (fun p _ ↦ (hasFDerivAt_phiBeta p).hasFDerivWithinAt) phiBeta_injOn]
      rw [← Measure.volume_eq_prod ℂ ℂ]
      exact hint_pair.integrableOn
    have hG_eq : ∀ p : ℂ × ℂ,
        |(dphiBetaCLM p |>.restrictScalars ℝ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).det| •
          gaussianPairIntegrand α β ε (phiBeta p) = G ε p := by
      intro p
      rw [det_dphiBetaCLM p, abs_of_nonneg (sq_nonneg _),
        norm_sq_smul_gaussianPairIntegrand_phiBeta]
    have hG_int_U : IntegrableOn (G ε) U volume :=
      hcov_int.congr_fun (fun p _ ↦ hG_eq p) hU_meas
    have hG_zero_compl : ∀ p ∉ U, G ε p = 0 := by
      intro p hp
      have hp1 : p.1 = 0 := not_ne_iff.mp hp
      simp [G, hp1, gaussianGammaCIntegrand_def]
    have hG_int : Integrable (G ε) volume :=
      hG_int_U.integrable_of_forall_notMem_eq_zero hG_zero_compl
    have hcov_eq : J ε = ∫ p in U, G ε p := by
      have himg_ae : phiBeta '' U =ᵐ[(volume : Measure ℂ).prod (volume : Measure ℂ)] Set.univ := by
        rw [← Measure.volume_eq_prod ℂ ℂ]
        exact phiBeta_image_ae_eq_univ
      calc J ε = ∫ q in Set.univ, gaussianPairIntegrand α β ε q := setIntegral_univ.symm
        _ = ∫ q in phiBeta '' U, gaussianPairIntegrand α β ε q := by
            rw [Measure.volume_eq_prod ℂ ℂ]
            exact (setIntegral_congr_set himg_ae).symm
        _ = ∫ p in U, |(dphiBetaCLM p |>.restrictScalars ℝ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).det| •
              gaussianPairIntegrand α β ε (phiBeta p) := by
            rw [Measure.volume_eq_prod ℂ ℂ]
            exact integral_image_eq_integral_abs_det_fderiv_smul
              ((volume : Measure ℂ).prod (volume : Measure ℂ)) hU_meas
              (fun p _ ↦ (hasFDerivAt_phiBeta p).hasFDerivWithinAt) phiBeta_injOn _
        _ = ∫ p in U, G ε p :=
            setIntegral_congr_fun hU_meas (fun p _ ↦ hG_eq p)
    rw [hcov_eq, setIntegral_eq_integral_of_forall_compl_eq_zero hG_zero_compl,
      Measure.volume_eq_prod ℂ ℂ, integral_prod_symm (G ε) (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ t : ℂ, ∫ v : ℂ, G ε (v, t) =
        (π : ℂ) * (betaCIntegrand α β t *
          gaussianGammaC (ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2)) (α + β)) := by
      intro t
      have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      change ∫ v : ℂ, betaCIntegrand α β t *
          gaussianGammaCIntegrand (ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2)) (α + β) v = _
      rw [integral_const_mul, gaussianGammaC_def]
      field_simp [hpi]
    simp_rw [hinner, integral_const_mul]
  obtain ⟨M, _, hM⟩ := exists_bound_gaussianGammaC hαβ_pos hαβ
  have hbeta_int : Integrable (betaCIntegrand α β) volume :=
    integrable_betaCIntegrand_iff.mpr ⟨hα, hβ, hαβ⟩
  have hcont_g : ContinuousOn (fun δ : ℝ ↦ gaussianGammaC δ (α + β)) (Ioi 0) :=
    continuousOn_gaussianGammaC (α + β) hαβ_pos
  have htend_rhs : Tendsto J (𝓝[>] 0)
      (𝓝 ((π : ℂ) ^ 2 * betaC α β * gammaC (α + β))) := by
    have hint_lim : Tendsto
        (fun ε : ℝ ↦ ∫ t : ℂ, betaCIntegrand α β t *
          gaussianGammaC (ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2)) (α + β))
        (𝓝[>] 0) (𝓝 (∫ t : ℂ, betaCIntegrand α β t * gammaC (α + β))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ M * ‖betaCIntegrand α β t‖)
        ?_ ?_ (hbeta_int.norm.const_mul M) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : 0 < ε := hε
        have hmaps : Continuous (fun t : ℂ ↦ ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2)) := by fun_prop
        have hcomp : Continuous (fun t : ℂ ↦
            gaussianGammaC (ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2)) (α + β)) :=
          hcont_g.comp_continuous hmaps fun t ↦
            mul_pos hε_pos
              (lt_of_lt_of_le (by positivity) (one_half_le_norm_sq_add_norm_sq_one_sub t))
        exact ((measurable_betaCIntegrand α β).mul hcomp.measurable).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        filter_upwards with t
        have hδ_pos : 0 < ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2) :=
          mul_pos hε (lt_of_lt_of_le (by positivity) (one_half_le_norm_sq_add_norm_sq_one_sub t))
        rw [norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _ hδ_pos) (norm_nonneg _)
      · filter_upwards with t
        have hc_pos : 0 < ‖t‖ ^ 2 + ‖1 - t‖ ^ 2 :=
          lt_of_lt_of_le (by positivity) (one_half_le_norm_sq_add_norm_sq_one_sub t)
        have ht_in : Tendsto (fun ε : ℝ ↦ ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hlim : Tendsto (fun ε : ℝ ↦ ε * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2)) (𝓝 (0 : ℝ))
                (𝓝 (0 * (‖t‖ ^ 2 + ‖1 - t‖ ^ 2))) :=
              (continuous_id.mul continuous_const).continuousAt.tendsto
            rw [zero_mul] at hlim
            exact hlim.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact mul_pos hε hc_pos
        exact tendsto_const_nhds.mul ((tendsto_gaussianGammaC_zero hαβ_pos hαβ).comp ht_in)
    have hmul := tendsto_const_nhds (x := (π : ℂ)) |>.mul hint_lim
    have hlim_eq : (π : ℂ) * ∫ t : ℂ, betaCIntegrand α β t * gammaC (α + β) =
        (π : ℂ) ^ 2 * betaC α β * gammaC (α + β) := by
      have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [integral_mul_const, betaC_def]
      field_simp [hpi]
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hJ_cov ε hε).symm
  have heq := tendsto_nhds_unique htend_rhs htend_lhs
  have hpi2 : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hG_ne : gammaC (α + β) ≠ 0 := gammaC_ne_zero_of_floor_mem_Ioo hαβ_pos hαβ
  have heq' : betaC α β * gammaC (α + β) = gammaC α * gammaC β := by
    apply mul_left_cancel₀ hpi2
    calc
      (π : ℂ) ^ 2 * (betaC α β * gammaC (α + β))
          = (π : ℂ) ^ 2 * betaC α β * gammaC (α + β) := by ring
      _ = (π : ℂ) ^ 2 * gammaC α * gammaC β := heq
      _ = (π : ℂ) ^ 2 * (gammaC α * gammaC β) := by ring
  exact eq_div_of_mul_eq hG_ne heq'

/-- For real weights `a, b > 0` with `a + b < 1`, `betaC (ofComplex a) (ofComplex b)` is real
and strictly positive. -/
theorem betaC_ofComplex_real_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    0 < (betaC (FieldExponent.ofComplex (a : ℂ)) (FieldExponent.ofComplex (b : ℂ))).re ∧
      (betaC (FieldExponent.ofComplex (a : ℂ)) (FieldExponent.ofComplex (b : ℂ))).im = 0 := by
  have hα : 0 < (FieldExponent.ofComplex (a : ℂ)).floor := by simpa using ha
  have hβ : 0 < (FieldExponent.ofComplex (b : ℂ)).floor := by simpa using hb
  have hαβ : (FieldExponent.ofComplex (a : ℂ) + FieldExponent.ofComplex (b : ℂ)).floor < 1 := by
    simpa [FieldExponent.floor_add] using hab
  rw [betaC_eq_gammaC_mul_gammaC_div hα hβ hαβ, ← FieldExponent.ofComplex_add, ← ofReal_add]
  obtain ⟨ha_re, ha_im⟩ := gammaC_ofComplex_real_pos ha (by linarith)
  obtain ⟨hb_re, hb_im⟩ := gammaC_ofComplex_real_pos hb (by linarith)
  obtain ⟨hab_re, hab_im⟩ := gammaC_ofComplex_real_pos (add_pos ha hb) hab
  have hre : (gammaC (FieldExponent.ofComplex (a : ℂ)) : ℂ) =
      ((gammaC (FieldExponent.ofComplex (a : ℂ))).re : ℂ) := Complex.ext rfl ha_im
  have hre_b : (gammaC (FieldExponent.ofComplex (b : ℂ)) : ℂ) =
      ((gammaC (FieldExponent.ofComplex (b : ℂ))).re : ℂ) := Complex.ext rfl hb_im
  have hre_ab : (gammaC (FieldExponent.ofComplex ((a + b : ℝ) : ℂ)) : ℂ) =
      ((gammaC (FieldExponent.ofComplex ((a + b : ℝ) : ℂ))).re : ℂ) := Complex.ext rfl hab_im
  rw [hre, hre_b, hre_ab, ← ofReal_mul, ← ofReal_div, ofReal_re, ofReal_im]
  exact ⟨div_pos (mul_pos ha_re hb_re) hab_re, rfl⟩

/-! ### Rescaled and translated convolution Beta integral -/

private lemma fieldPow_mul_sub_comp_mul (α β : FieldExponent) (u z : ℂ) :
    fieldPow (u * z) (α - FieldExponent.unit) * fieldPow (u - u * z) (β - FieldExponent.unit) =
      fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) * betaCIntegrand α β z := by
  rw [show u - u * z = u * (1 - z) by ring, fieldPow_mul, fieldPow_mul, betaCIntegrand_def]
  have hcomb :
      fieldPow u (α - FieldExponent.unit) * fieldPow u (β - FieldExponent.unit) =
        fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) := by
    rw [← fieldPow_add]
    congr 1
    simp only [two_nsmul]
    abel
  calc
    fieldPow u (α - FieldExponent.unit) * fieldPow z (α - FieldExponent.unit) *
        (fieldPow u (β - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit))
        = (fieldPow u (α - FieldExponent.unit) * fieldPow u (β - FieldExponent.unit)) *
            (fieldPow z (α - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit)) := by
      ring
    _ = fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) *
          (fieldPow z (α - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit)) := by
      rw [hcomb]

/-- Integrability of the rescaled/translated Beta convolution integrand
`t ↦ fieldPow t (α - 1) * fieldPow (u - t) (β - 1)` for `u ≠ 0` when
`0 < α.floor`, `0 < β.floor`, and `(α + β).floor < 1`. -/
theorem integrable_fieldPow_mul_sub {α β : FieldExponent} (hα : 0 < α.floor) (hβ : 0 < β.floor)
    (hαβ : (α + β).floor < 1) {u : ℂ} (hu : u ≠ 0) :
    Integrable (fun t : ℂ ↦
      fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit)) volume := by
  rw [← integrable_comp_mul_complex_iff _ hu]
  have hfun : (fun z : ℂ ↦
      fieldPow (u * z) (α - FieldExponent.unit) * fieldPow (u - u * z) (β - FieldExponent.unit)) =
      fun z : ℂ ↦ fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) * betaCIntegrand α β z :=
    funext (fieldPow_mul_sub_comp_mul α β u)
  rw [hfun]
  exact (integrable_betaCIntegrand_iff.mpr ⟨hα, hβ, hαβ⟩).const_mul _

/-- Rescaled/translated convolution Beta integral identity:
for `0 < α.floor`, `0 < β.floor`, `(α + β).floor < 1`, and ALL `u: ℂ` (including `u = 0`),
`∫ t: ℂ, fieldPow t (α - 1) * fieldPow (u - t) (β - 1) =
  π * fieldPow u (α + β - 1) * (gammaC α * gammaC β / gammaC (α + β))`. -/
theorem integral_fieldPow_mul_sub_eq {α β : FieldExponent} (hα : 0 < α.floor) (hβ : 0 < β.floor)
    (hαβ : (α + β).floor < 1) (u : ℂ) :
    ∫ t : ℂ, fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit) =
      (π : ℂ) * fieldPow u (α + β - FieldExponent.unit) *
        (gammaC α * gammaC β / gammaC (α + β)) := by
  by_cases hu : u = 0
  · subst hu
    simp only [zero_sub, fieldPow_zero_left, mul_zero, zero_mul]
    have hnot : ¬ Integrable (fun t : ℂ ↦
        fieldPow t (α - FieldExponent.unit) * fieldPow (-t) (β - FieldExponent.unit)) volume := by
      let f : ℂ → ℂ := fun t ↦
        fieldPow t (α - FieldExponent.unit) * fieldPow (-t) (β - FieldExponent.unit)
      have hf_meas : Measurable f :=
        (measurable_fieldPow _).mul ((measurable_fieldPow _).comp measurable_neg)
      have hrad : IntegrableOn f univ volume ↔
          IntegrableOn (fun r : ℝ ↦ r ^ (2 * (α + β).floor - 3)) (Ioi (0 : ℝ)) volume := by
        refine integrableOn_radial_iff hf_meas MeasurableSet.univ measurableSet_Ioi Subset.rfl
          (fun p hp ↦ by simpa using hp.1) (measurable_id.pow_const _)
          (fun r hr ↦ Real.rpow_nonneg hr.le _) zero_lt_one zero_lt_one ?_
        rintro ⟨r, θ⟩ ⟨hr0, _⟩
        have hr0' : 0 < r := hr0
        let z := Complex.polarCoord.symm (r, θ)
        have hz_norm : ‖z‖ = r := by rw [Complex.norm_polarCoord_symm, abs_of_pos hr0']
        have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hr0'.ne')
        have hnz0 : -z ≠ 0 := neg_ne_zero.mpr hz0
        have hprod : r * ‖f z‖ = r ^ (2 * (α + β).floor - 3) := by
          simp only [f, norm_mul, norm_fieldPow hz0, norm_fieldPow hnz0, norm_neg, hz_norm,
            FieldExponent.floor_sub, FieldExponent.floor_unit, FieldExponent.floor_add]
          rw [← Real.rpow_add hr0', mul_comm r, ← Real.rpow_add_one hr0'.ne']
          congr 1
          ring
        rw [hprod, one_mul]
        exact ⟨le_rfl, le_rfl⟩
      rw [← integrableOn_univ, hrad]
      exact not_integrableOn_Ioi_rpow (2 * (α + β).floor - 3)
    exact integral_undef hnot
  · have hscale := integral_comp_mul_complex
      (fun t : ℂ ↦ fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit))
      hu
    have hu_sq_ne : (‖u‖ ^ 2 : ℝ) ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
    have hfun : (fun z : ℂ ↦
        fieldPow (u * z) (α - FieldExponent.unit) * fieldPow (u - u * z) (β - FieldExponent.unit)) =
        fun z : ℂ ↦ fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) * betaCIntegrand α β z :=
      funext (fieldPow_mul_sub_comp_mul α β u)
    rw [hfun, integral_const_mul, real_smul, ofReal_inv, ofReal_pow] at hscale
    have hint_beta : ∫ z : ℂ, betaCIntegrand α β z =
        (π : ℂ) * (gammaC α * gammaC β / gammaC (α + β)) := by
      have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [← betaC_eq_gammaC_mul_gammaC_div hα hβ hαβ, betaC_def]
      field_simp [hpi]
    have hsol :
        ∫ t : ℂ, fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit) =
          ((‖u‖ : ℂ) ^ 2) *
            (fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) *
              ∫ z : ℂ, betaCIntegrand α β z) := by
      have hu_sq_c : ((‖u‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hu_sq_ne
      calc
        ∫ t : ℂ, fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit)
            = ((‖u‖ : ℂ) ^ 2) * (((‖u‖ : ℂ) ^ 2)⁻¹ *
                ∫ t : ℂ, fieldPow t (α - FieldExponent.unit) *
                  fieldPow (u - t) (β - FieldExponent.unit)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hu_sq_c, one_mul]
        _ = ((‖u‖ : ℂ) ^ 2) *
              (fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) *
                ∫ z : ℂ, betaCIntegrand α β z) := by rw [← hscale]
    have hcomb : ((‖u‖ : ℂ) ^ 2) * fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) =
        fieldPow u (α + β - FieldExponent.unit) := by
      rw [← fieldPow_unit u, ← fieldPow_add]
      congr 1
      simp only [two_nsmul]
      abel
    rw [hsol, ← mul_assoc, hcomb, hint_beta]
    ring

/-- Exact `ENNReal` Lebesgue integral identity for the modulus of the Beta convolution integrand
when `u ≠ 0` and `0 < α.floor`, `0 < β.floor`, `(α + β).floor < 1`. -/
theorem lintegral_norm_fieldPow_mul_sub_eq {α β : FieldExponent} (hα : 0 < α.floor)
    (hβ : 0 < β.floor) (hαβ : (α + β).floor < 1) {u : ℂ} (hu : u ≠ 0) :
    ∫⁻ t : ℂ, ENNReal.ofReal
        ‖fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit)‖ =
      ENNReal.ofReal (π * ‖u‖ ^ (2 * (α + β).floor - 2) *
        (gammaC (FieldExponent.ofComplex α.floor) * gammaC (FieldExponent.ofComplex β.floor) /
          gammaC (FieldExponent.ofComplex (α + β).floor)).re) := by
  let α₀ := FieldExponent.ofComplex (α.floor : ℂ)
  let β₀ := FieldExponent.ofComplex (β.floor : ℂ)
  have hα₀ : 0 < α₀.floor := by simpa [α₀] using hα
  have hβ₀ : 0 < β₀.floor := by simpa [β₀] using hβ
  have hαβ₀ : (α₀ + β₀).floor < 1 := by simpa [α₀, β₀, FieldExponent.floor_add] using hαβ
  have hint : Integrable (fun t : ℂ ↦
      ‖fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit)‖) volume :=
    (integrable_fieldPow_mul_sub hα hβ hαβ hu).norm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  congr 1
  have hcast : ((∫ t : ℂ,
      ‖fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit)‖ : ℝ) : ℂ) =
      ∫ t : ℂ,
        fieldPow t (α₀ - FieldExponent.unit) * fieldPow (u - t) (β₀ - FieldExponent.unit) := by
    rw [← integral_complex_ofReal]
    congr 1
    ext t
    rw [norm_mul, ofReal_mul, norm_fieldPow_eq_fieldPow_ofComplex,
      norm_fieldPow_eq_fieldPow_ofComplex]
    simp only [α₀, β₀, FieldExponent.floor_sub, FieldExponent.floor_unit, ofReal_sub, ofReal_one,
      FieldExponent.ofComplex_sub]
    rw [← FieldExponent.unit_def]
  have hval := integral_fieldPow_mul_sub_eq hα₀ hβ₀ hαβ₀ u
  have hu_pow : fieldPow u (α₀ + β₀ - FieldExponent.unit) =
      ((‖u‖ ^ (2 * (α + β).floor - 2) : ℝ) : ℂ) := by
    have hpow_eq : α₀ + β₀ - FieldExponent.unit =
        FieldExponent.ofComplex ((α + β - FieldExponent.unit).floor : ℂ) := by
      simp only [α₀, β₀, FieldExponent.floor_sub, FieldExponent.floor_unit,
        FieldExponent.floor_add, ofReal_sub, ofReal_add, ofReal_one,
        ← FieldExponent.ofComplex_add]
      rw [FieldExponent.unit_def, ← FieldExponent.ofComplex_sub]
    rw [hpow_eq, ← norm_fieldPow_eq_fieldPow_ofComplex, norm_fieldPow hu,
      FieldExponent.floor_sub, FieldExponent.floor_unit]
    ring_nf
  have hαβ_eq : α₀ + β₀ = FieldExponent.ofComplex ((α + β).floor : ℂ) := by
    simp only [α₀, β₀, ← FieldExponent.ofComplex_add, FieldExponent.floor_add, ofReal_add]
  have hre := congrArg Complex.re hcast
  rw [ofReal_re, hval, hu_pow, hαβ_eq] at hre
  rw [hre, ← ofReal_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness at diagonal exponents `(1/2, 1/4)`:
`betaC (ofComplex (1 / 2)) (ofComplex (1 / 4)) = (Gamma (1 / 4) / Gamma (3 / 4)) ^ 2`. -/
theorem betaC_half_quarter_witness :
    betaC (FieldExponent.ofComplex (1 / 2)) (FieldExponent.ofComplex (1 / 4)) =
      (Gamma (1 / 4) / Gamma (3 / 4)) ^ 2 := by
  have hα : 0 < (FieldExponent.ofComplex (1 / 2)).floor := by
    rw [FieldExponent.floor_ofComplex]
    norm_num
  have hβ : 0 < (FieldExponent.ofComplex (1 / 4)).floor := by
    rw [FieldExponent.floor_ofComplex]
    norm_num
  have hαβ : (FieldExponent.ofComplex (1 / 2) + FieldExponent.ofComplex (1 / 4)).floor < 1 := by
    rw [FieldExponent.floor_add, FieldExponent.floor_ofComplex, FieldExponent.floor_ofComplex]
    norm_num
  rw [betaC_eq_gammaC_mul_gammaC_div hα hβ hαβ, ← FieldExponent.ofComplex_add,
    ← FieldExponent.half_def, gammaC_half_eq_one, one_mul, gammaC_ofComplex, gammaC_ofComplex]
  norm_num [sq, div_eq_mul_inv]

/-- Non-vacuity witness with nonzero angular spin: `betaC ⟨3 / 4, 1⟩ ⟨1 / 4, 0⟩ = 4`. -/
theorem betaC_three_fourths_spin_one_quarter_witness :
    betaC ⟨3 / 4, 1⟩ ⟨1 / 4, 0⟩ = 4 := by
  let α : FieldExponent := ⟨3 / 4, 1⟩
  let β : FieldExponent := ⟨1 / 4, 0⟩
  have hα : 0 < α.floor := by rw [FieldExponent.floor_eq_fst_sub]; norm_num [α]
  have hβ : 0 < β.floor := by rw [FieldExponent.floor_eq_fst_sub]; norm_num [β]
  have hαβ : (α + β).floor < 1 := by
    rw [FieldExponent.floor_add, FieldExponent.floor_eq_fst_sub, FieldExponent.floor_eq_fst_sub]
    norm_num [α, β]
  rw [betaC_eq_gammaC_mul_gammaC_div hα hβ hαβ,
    gammaC_eq_fst_div_of_diff_nonneg (by norm_num [α] : (0 : ℤ) ≤ α.diff),
    gammaC_eq_fst_div_of_diff_nonneg (by norm_num [β] : (0 : ℤ) ≤ β.diff),
    gammaC_eq_fst_div_of_diff_nonneg (by norm_num [α, β] : (0 : ℤ) ≤ (α + β).diff)]
  have hα_snd : 1 - α.snd = 5 / 4 := by
    simp only [α, FieldExponent.snd_def, Int.cast_one]
    norm_num
  have hβ_snd : 1 - β.snd = 3 / 4 := by
    simp only [β, FieldExponent.snd_def, Int.cast_zero, sub_zero]
    norm_num
  have hsum_fst : (α + β).fst = 1 := by
    simp only [FieldExponent.add_fst, α, β]
    norm_num
  have hsum_snd : 1 - (α + β).snd = 1 := by
    simp only [FieldExponent.snd_def, FieldExponent.add_fst, FieldExponent.add_diff, α, β,
      Int.cast_add, Int.cast_one, Int.cast_zero]
    norm_num
  have hG54 : Gamma (5 / 4 : ℂ) = (1 / 4 : ℂ) * Gamma (1 / 4 : ℂ) := by
    rw [show (5 / 4 : ℂ) = (1 / 4 : ℂ) + 1 by norm_num, Gamma_add_one (1 / 4) (by norm_num)]
  have hG14 : Gamma (1 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hG34 : Gamma (3 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hdiffs : α.diff = 1 ∧ β.diff = 0 ∧ (α + β).diff = 1 := ⟨rfl, rfl, rfl⟩
  rw [hdiffs.1, hdiffs.2.1, hdiffs.2.2, hα_snd, hβ_snd, hsum_fst, hsum_snd,
    show α.fst = 3 / 4 from rfl, show β.fst = 1 / 4 from rfl, hG54, Gamma_one]
  field_simp [hG14, hG34, I_ne_zero]

/-- Sharpness witness: `betaCIntegrand 0 (ofComplex (1 / 2))` fails integrability
(`α.floor = 0`). -/
theorem not_integrable_betaCIntegrand_zero_left :
    ¬ Integrable (betaCIntegrand 0 (FieldExponent.ofComplex (1 / 2))) volume := by
  rw [integrable_betaCIntegrand_iff]
  simp

/-- Sharpness witness: `betaCIntegrand (ofComplex (1 / 2)) 0` fails integrability
(`β.floor = 0`). -/
theorem not_integrable_betaCIntegrand_zero_right :
    ¬ Integrable (betaCIntegrand (FieldExponent.ofComplex (1 / 2)) 0) volume := by
  rw [integrable_betaCIntegrand_iff]
  simp

/-- Sharpness witness: `betaCIntegrand (ofComplex (1 / 2)) (ofComplex (1 / 2))` fails
integrability (`(α + β).floor = 1`). -/
theorem not_integrable_betaCIntegrand_sum_one :
    ¬ Integrable (betaCIntegrand (FieldExponent.ofComplex (1 / 2))
        (FieldExponent.ofComplex (1 / 2))) volume := by
  rw [integrable_betaCIntegrand_iff]
  norm_num

end Complex
