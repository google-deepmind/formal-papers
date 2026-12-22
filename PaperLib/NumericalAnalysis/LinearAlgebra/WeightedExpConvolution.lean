module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Convolution Densities and Unimodality of Weighted Exponential Sums

This module develops the one-dimensional convolution density calculus for positive weighted sums
`∑ i, w i * E i` of independent unit-rate exponential random variables:

1. **Recursive convolution density `ProbabilityTheory.weightedExpPDF` and its `C¹` derivative**:
   the explicit smooth kernel recursion `ProbabilityTheory.expConvStep`, strict positivity on
   `(0, ∞)`, vanishing at `0` for `2 ≤ ws.length`, the derivative formula
   `ProbabilityTheory.hasDerivAt_weightedExpPDF`, and the ODE identity
   `p + w * p' = p_tail`.
2. **Distributional law, permutation invariance, and unimodality**: identification of the law of
   `∑ i, ws[i] * x i` under `Measure.pi (fun _ ↦ expMeasure 1)` with the `withDensity` measure
   of `weightedExpPDF ws`, permutation invariance of `weightedExpPDF` and
   `weightedExpPDFDeriv` on `[0, ∞)`, and weak unimodality (`weightedExpPDFDeriv` changes sign at
   most once from `≥ 0` to `≤ 0` on `(0, ∞)`).

## Main declarations

- `ProbabilityTheory.expConvStep`, `ProbabilityTheory.weightedExpPDF`,
  `ProbabilityTheory.weightedExpPDFDeriv`.
- `ProbabilityTheory.continuous_weightedExpPDF`,
  `ProbabilityTheory.continuous_weightedExpPDFDeriv`, `ProbabilityTheory.weightedExpPDF_nonneg`,
  `ProbabilityTheory.weightedExpPDF_pos`, `ProbabilityTheory.weightedExpPDF_zero_of_two_le`,
  `ProbabilityTheory.hasDerivAt_weightedExpPDF`,
  `ProbabilityTheory.weightedExpPDF_add_mul_deriv`.
- `ProbabilityTheory.hasLaw_sum_weighted_exp_withDensity`,
  `ProbabilityTheory.weightedExpPDF_perm`, `ProbabilityTheory.weightedExpPDFDeriv_perm`,
  `ProbabilityTheory.weightedExpPDF_unimodal`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped BigOperators ENNReal NNReal Topology Interval

namespace ProbabilityTheory

/-! ### 1. Recursive exponential convolution PDF and its `C¹` derivative -/

/-- One step of exponential convolution: for weight `w` and density `g`, computes
`y ↦ w⁻¹ * exp (-y / w) * ∫ x in 0..y, exp (x / w) * g x`. -/
noncomputable def expConvStep (w : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  w⁻¹ * Real.exp (-y / w) * ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g x

/-- Recursive probability density (on `(0, ∞)`) of `∑ i, ws[i] * E_i` for positive weights `ws`
and independent unit-rate exponential variables `E_i`. -/
noncomputable def weightedExpPDF : List ℝ → ℝ → ℝ
  | [] => fun _ ↦ 0
  | [w] => fun y ↦ w⁻¹ * Real.exp (-y / w)
  | w :: w' :: ws => expConvStep w (weightedExpPDF (w' :: ws))

/-- Recursive `C¹` derivative of `weightedExpPDF`. -/
noncomputable def weightedExpPDFDeriv : List ℝ → ℝ → ℝ
  | [] => fun _ ↦ 0
  | [w] => fun y ↦ -(w ^ 2)⁻¹ * Real.exp (-y / w)
  | w :: w' :: ws => fun y ↦
      w⁻¹ * Real.exp (-y / w) *
        (weightedExpPDF (w' :: ws) 0 +
          ∫ x in (0 : ℝ)..y, Real.exp (x / w) * weightedExpPDFDeriv (w' :: ws) x)

@[simp]
theorem expConvStep_zero (w : ℝ) (g : ℝ → ℝ) : expConvStep w g 0 = 0 := by
  simp [expConvStep]

@[simp]
theorem weightedExpPDF_nil (y : ℝ) : weightedExpPDF [] y = 0 := by
  simp [weightedExpPDF]

@[simp]
theorem weightedExpPDF_singleton (w y : ℝ) :
    weightedExpPDF [w] y = w⁻¹ * Real.exp (-y / w) := by
  simp [weightedExpPDF]

@[simp]
theorem weightedExpPDF_cons_cons (w w' : ℝ) (ws : List ℝ) (y : ℝ) :
    weightedExpPDF (w :: w' :: ws) y = expConvStep w (weightedExpPDF (w' :: ws)) y := by
  simp [weightedExpPDF]

@[simp]
theorem weightedExpPDFDeriv_nil (y : ℝ) : weightedExpPDFDeriv [] y = 0 := by
  simp [weightedExpPDFDeriv]

@[simp]
theorem weightedExpPDFDeriv_singleton (w y : ℝ) :
    weightedExpPDFDeriv [w] y = -(w ^ 2)⁻¹ * Real.exp (-y / w) := by
  simp [weightedExpPDFDeriv]

@[simp]
theorem weightedExpPDFDeriv_cons_cons (w w' : ℝ) (ws : List ℝ) (y : ℝ) :
    weightedExpPDFDeriv (w :: w' :: ws) y =
      w⁻¹ * Real.exp (-y / w) *
        (weightedExpPDF (w' :: ws) 0 +
          ∫ x in (0 : ℝ)..y, Real.exp (x / w) * weightedExpPDFDeriv (w' :: ws) x) := by
  simp [weightedExpPDFDeriv]

private lemma continuous_expConvStep (w : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (expConvStep w g) := by
  have hint : Continuous (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g x) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦
        ((Real.continuous_exp.comp (continuous_id.div_const w)).mul hg).intervalIntegrable a b)
      0
  unfold expConvStep
  fun_prop

/-- `weightedExpPDF ws` is continuous on `ℝ` for every weight list `ws`. -/
theorem continuous_weightedExpPDF : ∀ ws : List ℝ, Continuous (weightedExpPDF ws)
  | [] => continuous_const
  | [w] => by dsimp [weightedExpPDF]; fun_prop
  | w :: w' :: ws => continuous_expConvStep w (continuous_weightedExpPDF (w' :: ws))

/-- `weightedExpPDFDeriv ws` is continuous on `ℝ` for every weight list `ws`. -/
theorem continuous_weightedExpPDFDeriv : ∀ ws : List ℝ, Continuous (weightedExpPDFDeriv ws)
  | [] => continuous_const
  | [w] => by dsimp [weightedExpPDFDeriv]; fun_prop
  | w :: w' :: ws => by
      have hg' : Continuous (weightedExpPDFDeriv (w' :: ws)) :=
        continuous_weightedExpPDFDeriv (w' :: ws)
      have hint : Continuous (fun y : ℝ ↦
          ∫ x in (0 : ℝ)..y, Real.exp (x / w) * weightedExpPDFDeriv (w' :: ws) x) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ ((Real.continuous_exp.comp (continuous_id.div_const w)).mul
            hg').intervalIntegrable a b) 0
      dsimp [weightedExpPDFDeriv]
      fun_prop

private lemma expConvStep_pos {w : ℝ} (hw : 0 < w) {g : ℝ → ℝ} (hg : Continuous g)
    (hg_pos : ∀ x : ℝ, 0 < x → 0 < g x) {y : ℝ} (hy : 0 < y) : 0 < expConvStep w g y := by
  unfold expConvStep
  refine mul_pos (by positivity) ?_
  rw [intervalIntegral.integral_of_le hy.le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (hg_pos x hx.1).le
  · exact ((Real.continuous_exp.comp (continuous_id.div_const w)).mul hg).integrableOn_Ioc
  · have hsub : Ioc 0 y ⊆ Function.support (fun x ↦ Real.exp (x / w) * g x) ∩ Ioc 0 y :=
      fun x hx ↦ ⟨Function.mem_support.mpr (mul_pos (Real.exp_pos _) (hg_pos x hx.1)).ne', hx⟩
    exact lt_of_lt_of_le (by simp [hy]) (measure_mono hsub)

/-- For any nonempty list of positive weights, `weightedExpPDF ws` is strictly positive on
`(0, ∞)`. -/
theorem weightedExpPDF_pos :
    ∀ {ws : List ℝ}, ws ≠ [] → (∀ w ∈ ws, 0 < w) → ∀ {y : ℝ}, 0 < y → 0 < weightedExpPDF ws y
  | [], hne, _, _, _ => absurd rfl hne
  | [w], _, hws, y, _ => by
      have hw : 0 < w := hws w (by simp)
      dsimp [weightedExpPDF]
      positivity
  | w :: w' :: ws, _, hws, y, hy => by
      have hw : 0 < w := hws w (by simp)
      have hws' : ∀ v ∈ w' :: ws, 0 < v := fun v hv ↦ hws v (by simp [hv])
      exact expConvStep_pos hw (continuous_weightedExpPDF (w' :: ws))
        (fun x hx ↦ weightedExpPDF_pos (List.cons_ne_nil _ _) hws' hx) hy

/-- When at least two weights are present, the convolution density vanishes at `0`. -/
theorem weightedExpPDF_zero_of_two_le :
    ∀ {ws : List ℝ}, 2 ≤ ws.length → weightedExpPDF ws 0 = 0
  | [], h => by simp at h
  | [_], h => by simp at h
  | w :: _ :: _, _ => by simp [weightedExpPDF, expConvStep]

/-- For any list of positive weights, `weightedExpPDF ws` is nonnegative on `[0, ∞)`. -/
theorem weightedExpPDF_nonneg :
    ∀ {ws : List ℝ}, (∀ w ∈ ws, 0 < w) → ∀ {y : ℝ}, 0 ≤ y → 0 ≤ weightedExpPDF ws y
  | [], _, _, _ => by simp [weightedExpPDF]
  | [w], hws, y, _ => by
      have hw : 0 < w := hws w (by simp)
      dsimp [weightedExpPDF]
      positivity
  | w :: w' :: ws, hws, y, hy => by
      rcases hy.eq_or_lt with rfl | hy_pos
      · rw [weightedExpPDF_zero_of_two_le (by simp)]
      · exact (weightedExpPDF_pos (List.cons_ne_nil _ _) hws hy_pos).le

private lemma hasDerivAt_expConvStep_raw {w : ℝ} (hw : w ≠ 0) {g : ℝ → ℝ} (hg : Continuous g)
    (y : ℝ) :
    HasDerivAt (expConvStep w g) (w⁻¹ * (g y - expConvStep w g y)) y := by
  let I : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, Real.exp (x / w) * g x
  have hcont_int : Continuous (fun x : ℝ ↦ Real.exp (x / w) * g x) :=
    (Real.continuous_exp.comp (continuous_id.div_const w)).mul hg
  have hI : HasDerivAt I (Real.exp (y / w) * g y) y :=
    intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable 0 y)
      (hcont_int.stronglyMeasurableAtFilter volume (𝓝 y)) hcont_int.continuousAt
  have hpre : HasDerivAt (fun t : ℝ ↦ w⁻¹ * Real.exp (-t / w))
      (-(w ^ 2)⁻¹ * Real.exp (-y / w)) y := by
    have h1 := ((hasDerivAt_neg y).div_const w).exp.const_mul w⁻¹
    refine h1.congr_deriv ?_
    field_simp [hw]
  have hprod := hpre.fun_mul hI
  refine hprod.congr_deriv ?_
  change -(w ^ 2)⁻¹ * Real.exp (-y / w) * I y +
      w⁻¹ * Real.exp (-y / w) * (Real.exp (y / w) * g y) =
    w⁻¹ * (g y - w⁻¹ * Real.exp (-y / w) * I y)
  have hexp1 : Real.exp (-y / w) * Real.exp (y / w) = 1 := by
    rw [← Real.exp_add, show -y / w + y / w = 0 by ring, Real.exp_zero]
  calc -(w ^ 2)⁻¹ * Real.exp (-y / w) * I y +
        w⁻¹ * Real.exp (-y / w) * (Real.exp (y / w) * g y)
      = -(w ^ 2)⁻¹ * Real.exp (-y / w) * I y +
          w⁻¹ * (Real.exp (-y / w) * Real.exp (y / w)) * g y := by ring
    _ = -(w ^ 2)⁻¹ * Real.exp (-y / w) * I y + w⁻¹ * 1 * g y := by rw [hexp1]
    _ = w⁻¹ * (g y - w⁻¹ * Real.exp (-y / w) * I y) := by field_simp [hw]; ring

private lemma expConvStep_eq_sub_integral {w : ℝ} (hw : w ≠ 0) {g g' : ℝ → ℝ}
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (hg' : Continuous g') (y : ℝ) :
    expConvStep w g y = g y - Real.exp (-y / w) *
      (g 0 + ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g' x) := by
  have hv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ w * Real.exp (t / w)) (Real.exp (x / w)) x := by
    intro x
    have h1 := ((hasDerivAt_id' x).div_const w).exp.const_mul w
    refine h1.congr_deriv ?_
    field_simp [hw]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := y)
    (fun x _ ↦ hg x) (fun x _ ↦ hv x) (hg'.intervalIntegrable 0 y)
    ((Real.continuous_exp.comp (continuous_id.div_const w)).intervalIntegrable 0 y)
  have hI_eq : ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g x =
      ∫ x in (0 : ℝ)..y, g x * Real.exp (x / w) :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hI_tail : ∫ x in (0 : ℝ)..y, g' x * (w * Real.exp (x / w)) =
      w * ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g' x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  unfold expConvStep
  rw [hI_eq, hibp, hI_tail]
  simp only [zero_div, Real.exp_zero, mul_one]
  have hexp1 : Real.exp (-y / w) * Real.exp (y / w) = 1 := by
    rw [← Real.exp_add, show -y / w + y / w = 0 by ring, Real.exp_zero]
  calc w⁻¹ * Real.exp (-y / w) *
        (g y * (w * Real.exp (y / w)) - g 0 * w -
          w * ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g' x)
      = (w⁻¹ * w) * (Real.exp (-y / w) * Real.exp (y / w)) * g y -
          (w⁻¹ * w) * Real.exp (-y / w) *
            (g 0 + ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g' x) := by ring
    _ = 1 * 1 * g y - 1 * Real.exp (-y / w) *
          (g 0 + ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g' x) := by
        rw [inv_mul_cancel₀ hw, hexp1]
    _ = g y - Real.exp (-y / w) * (g 0 + ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g' x) := by ring

/-- `weightedExpPDF ws` is everywhere differentiable on `ℝ` with derivative
`weightedExpPDFDeriv ws` whenever all weights are nonzero. -/
theorem hasDerivAt_weightedExpPDF :
    ∀ {ws : List ℝ}, (∀ w ∈ ws, w ≠ 0) → ∀ y : ℝ,
      HasDerivAt (weightedExpPDF ws) (weightedExpPDFDeriv ws y) y
  | [], _, y => by simpa [weightedExpPDF, weightedExpPDFDeriv] using hasDerivAt_const y (0 : ℝ)
  | [w], hws, y => by
      have hw : w ≠ 0 := hws w (by simp)
      have h1 := ((hasDerivAt_neg y).div_const w).exp.const_mul w⁻¹
      refine h1.congr_deriv ?_
      dsimp only [weightedExpPDFDeriv]
      field_simp [hw]
  | w :: w' :: ws, hws, y => by
      have hw : w ≠ 0 := hws w (by simp)
      have hws' : ∀ v ∈ w' :: ws, v ≠ 0 := fun v hv ↦ hws v (by simp [hv])
      have ih : ∀ x : ℝ, HasDerivAt (weightedExpPDF (w' :: ws))
          (weightedExpPDFDeriv (w' :: ws) x) x :=
        hasDerivAt_weightedExpPDF hws'
      have hraw := hasDerivAt_expConvStep_raw hw (continuous_weightedExpPDF (w' :: ws)) y
      have heq := expConvStep_eq_sub_integral hw ih (continuous_weightedExpPDFDeriv (w' :: ws)) y
      refine hraw.congr_deriv ?_
      dsimp [weightedExpPDF, weightedExpPDFDeriv]
      rw [heq]
      ring

/-- First-order ODE identity relating `weightedExpPDF (w :: ws)` and its derivative to
`weightedExpPDF ws`. -/
theorem weightedExpPDF_add_mul_deriv {w : ℝ} (hw : w ≠ 0) {ws : List ℝ} (hne : ws ≠ [])
    (hws : ∀ v ∈ ws, v ≠ 0) (y : ℝ) :
    weightedExpPDF (w :: ws) y + w * weightedExpPDFDeriv (w :: ws) y = weightedExpPDF ws y := by
  rcases ws with _ | ⟨w', ws'⟩
  · exact absurd rfl hne
  · have h1 := hasDerivAt_weightedExpPDF (ws := w :: w' :: ws')
      (fun v hv ↦ by rcases List.mem_cons.mp hv with rfl | hv; exacts [hw, hws v hv]) y
    have h2 := hasDerivAt_expConvStep_raw hw (continuous_weightedExpPDF (w' :: ws')) y
    have hd : weightedExpPDFDeriv (w :: w' :: ws') y =
        w⁻¹ * (weightedExpPDF (w' :: ws') y - expConvStep w (weightedExpPDF (w' :: ws')) y) :=
      h1.unique h2
    change expConvStep w (weightedExpPDF (w' :: ws')) y +
        w * weightedExpPDFDeriv (w :: w' :: ws') y = weightedExpPDF (w' :: ws') y
    rw [hd]
    field_simp [hw]
    ring

/-! ### 2. Convolution law, permutation invariance, and unimodality -/

private lemma measure_withDensity_expConvStep {w : ℝ} (hw : 0 < w) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_nn : ∀ y : ℝ, 0 < y → 0 ≤ g y) :
    ((expMeasure (1 / w)).prod
        ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (g y)))).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun u ↦ ENNReal.ofReal (expConvStep w g u)) := by
  let ν : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (g y))
  have hσ : SigmaFinite ν :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  let ρ₁ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w⁻¹ * Real.exp (-x / w))
  have hρ₁_meas : Measurable ρ₁ := by fun_prop
  have hexp_eq : expMeasure (1 / w) = (volume.restrict (Ioi (0 : ℝ))).withDensity ρ₁ := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi (1 / w)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [exponentialPDF_eq]
    simp [hx.le, ρ₁, div_eq_mul_inv, mul_comm x w⁻¹]
  rw [hexp_eq]
  have hmeas_add : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  ext s hs
  rw [Measure.map_apply hmeas_add hs]
  let φ : ℝ → ℝ≥0∞ := s.indicator 1
  have hφ : Measurable φ := measurable_one.indicator hs
  have hLHS : (((volume.restrict (Ioi (0 : ℝ))).withDensity ρ₁).prod ν)
      ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) =
      ∫⁻ y in Ioi (0 : ℝ), (∫⁻ x in Ioi (0 : ℝ), φ (x + y) * ρ₁ x) * ENNReal.ofReal (g y) := by
    rw [← lintegral_indicator_one (hmeas_add hs)]
    have hind : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) =
        fun p : ℝ × ℝ ↦ φ (p.1 + p.2) := by
      ext p; by_cases hp : p.1 + p.2 ∈ s <;> simp [φ, hp]
    rw [hind]
    change ∫⁻ p, (φ ∘ fun p : ℝ × ℝ ↦ p.1 + p.2) p ∂
      (((volume.restrict (Ioi (0 : ℝ))).withDensity ρ₁).prod ν) = _
    rw [lintegral_prod_symm _ (hφ.comp hmeas_add).aemeasurable]
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (hg.measurable.ennreal_ofReal.aemeasurable.restrict)]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [mul_comm, lintegral_withDensity_eq_lintegral_mul₀ hρ₁_meas.aemeasurable.restrict]
      · congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [mul_comm]
      · exact (hφ.comp (measurable_id.add_const y)).aemeasurable
    · exact (Measurable.lintegral_prod_left (f := fun x y ↦ φ (x + y))
        (hφ.comp (measurable_fst.add measurable_snd))).aemeasurable
  have hRHS : ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun u ↦ ENNReal.ofReal (expConvStep w g u))) s =
      ∫⁻ u in Ioi (0 : ℝ), φ u * ENNReal.ofReal (expConvStep w g u) := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    have hind : s.indicator (fun u ↦ ENNReal.ofReal (expConvStep w g u)) =
        fun u ↦ φ u * ENNReal.ofReal (expConvStep w g u) := by
      ext u; by_cases hu : u ∈ s <;> simp [φ, hu]
    change ∫⁻ u in Ioi (0 : ℝ), s.indicator (fun u ↦ ENNReal.ofReal (expConvStep w g u)) u = _
    rw [hind]
  rw [hLHS, hRHS]
  have hshift : ∀ y : ℝ, ∫⁻ x in Ioi (0 : ℝ), φ (x + y) * ρ₁ x =
      ∫⁻ u in Ioi y, φ u * ρ₁ (u - y) := by
    intro y
    have heq := lintegral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ (Ioi y).indicator (fun t ↦ φ t * ρ₁ (t - y)) u) y
    rw [lintegral_indicator measurableSet_Ioi] at heq
    rw [← lintegral_indicator measurableSet_Ioi (s := Ioi (0 : ℝ)), ← heq]
    congr 1
    ext x
    by_cases hx : 0 < x
    · have hxy : y < x + y := lt_add_of_pos_left y hx
      simp [hx, hxy, add_sub_cancel_right]
    · have hxy : ¬ y < x + y := fun h ↦ hx (by linarith)
      simp [hx, hxy]
  simp_rw [hshift]
  have hprod_eq : ∫⁻ y in Ioi (0 : ℝ), (∫⁻ u in Ioi y, φ u * ρ₁ (u - y)) * ENNReal.ofReal (g y) =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        (if y < u then φ u * ENNReal.ofReal (w⁻¹ * Real.exp (-(u - y) / w) * g y) else 0) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [← lintegral_mul_const _ (by fun_prop)]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    ext u
    by_cases hyu : y < u
    · have hu0 : 0 < u := hy.trans hyu
      have hnn1 : 0 ≤ w⁻¹ * Real.exp (-(u - y) / w) := by positivity
      rw [Set.indicator_of_mem (mem_Ioi.mpr hyu), Set.indicator_of_mem (mem_Ioi.mpr hu0)]
      simp only [hyu, ↓reduceIte]
      dsimp [ρ₁]
      rw [mul_assoc, ← ENNReal.ofReal_mul hnn1]
    · by_cases hu0 : 0 < u <;> simp [hyu, hu0]
  rw [hprod_eq]
  have hF_meas : Measurable (Function.uncurry fun y u : ℝ ↦
      if y < u then φ u * ENNReal.ofReal (w⁻¹ * Real.exp (-(u - y) / w) * g y) else 0) := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    exact (hφ.comp measurable_snd).mul (Measurable.ennreal_ofReal (by fun_prop))
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  have hswap : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
      (if y < u then φ u * ENNReal.ofReal (w⁻¹ * Real.exp (-(u - y) / w) * g y) else 0) =
      ∫⁻ u in Ioi (0 : ℝ), φ u * ENNReal.ofReal (expConvStep w g u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    have hind : ∀ y : ℝ, (Ioi (0 : ℝ)).indicator (fun y ↦
        if y < u then φ u * ENNReal.ofReal (w⁻¹ * Real.exp (-(u - y) / w) * g y) else 0) y =
        φ u * (Ioo (0 : ℝ) u).indicator
          (fun y ↦ ENNReal.ofReal (w⁻¹ * Real.exp (-(u - y) / w) * g y)) y := by
      intro y
      by_cases hy0 : 0 < y
      · by_cases hyu : y < u
        · simp [hy0, hyu]
        · have hy_nmem : y ∉ Ioo (0 : ℝ) u := fun h ↦ hyu h.2
          simp [hy0, hyu, hy_nmem]
      · have hy_nmem : y ∉ Ioo (0 : ℝ) u := fun h ↦ hy0 h.1
        simp [hy0, hy_nmem]
    simp_rw [hind]
    rw [lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_Ioo)]
    congr 1
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hcont : Continuous (fun y : ℝ ↦ w⁻¹ * Real.exp (-(u - y) / w) * g y) := by
      fun_prop
    have hint_on : IntegrableOn (fun y : ℝ ↦ w⁻¹ * Real.exp (-(u - y) / w) * g y) (Ioc 0 u) :=
      hcont.integrableOn_Ioc
    have hnn_ae : ∀ᵐ y ∂(volume.restrict (Ioc 0 u)),
        0 ≤ w⁻¹ * Real.exp (-(u - y) / w) * g y :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
        mul_nonneg (by positivity) (hg_nn y hy.1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae,
      ← intervalIntegral.integral_of_le hu.le]
    congr 1
    unfold expConvStep
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hexp : Real.exp (-(u - y) / w) = Real.exp (-u / w) * Real.exp (y / w) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  exact hswap

/-- The weighted exponential sum `∑ i, ws[i] * x i` under the product of unit-rate exponential
laws has density `weightedExpPDF ws` on `(0, ∞)`. -/
theorem hasLaw_sum_weighted_exp_withDensity :
    ∀ (ws : List ℝ), ws ≠ [] → (∀ w ∈ ws, 0 < w) →
      HasLaw (fun x : Fin ws.length → ℝ ↦ ∑ i, ws[i] * x i)
        ((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun y ↦ ENNReal.ofReal (weightedExpPDF ws y)))
        (Measure.pi fun _ : Fin ws.length ↦ expMeasure 1)
  | [], hne, _ => absurd rfl hne
  | [w], _, hws => by
      have hw : 0 < w := hws w (by simp)
      have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
      let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ expMeasure 1
      have hmp : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) μ (expMeasure 1) :=
        measurePreserving_piUnique (fun _ : Fin 1 ↦ expMeasure 1)
      have hmeas : Measurable (fun x : Fin 1 → ℝ ↦ ∑ i : Fin 1, [w][i] * x i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
      refine ⟨hmeas.aemeasurable, ?_⟩
      change Measure.map (fun x : Fin 1 → ℝ ↦ ∑ i : Fin 1, [w][i] * x i) μ = _
      have hfn : (fun x : Fin 1 → ℝ ↦ ∑ i : Fin 1, [w][i] * x i) =
          (fun t ↦ w * t) ∘ (fun x ↦ x 0) := by
        ext x; simp
      rw [hfn, ← Measure.map_map (continuous_const_mul w).measurable hmp.measurable, hmp.map_eq,
        TauCeti.Probability.expMeasure_map_const_mul hw,
        TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi (1 / w)]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [exponentialPDF_eq]
      simp [hy.le, weightedExpPDF, div_eq_mul_inv, mul_comm y w⁻¹]
  | w :: w' :: ws, _, hws => by
      have hw : 0 < w := hws w (by simp)
      have hws' : ∀ v ∈ w' :: ws, 0 < v := fun v hv ↦ hws v (by simp [hv])
      have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
      have ih := hasLaw_sum_weighted_exp_withDensity (w' :: ws) (List.cons_ne_nil _ _) hws'
      let m := (w' :: ws).length
      have hsplit : MeasurePreserving (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ ℝ) 0)
          (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1)
          ((expMeasure 1).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure 1) 0
      have hscale : MeasurePreserving (fun t : ℝ ↦ w * t) (expMeasure 1) (expMeasure (1 / w)) :=
        ⟨(continuous_const_mul w).measurable, TauCeti.Probability.expMeasure_map_const_mul hw⟩
      have hmeas : Measurable (fun x : Fin (w :: w' :: ws).length → ℝ ↦
          ∑ i, (w :: w' :: ws)[i] * x i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
      refine ⟨hmeas.aemeasurable, ?_⟩
      have hcomp : (fun x : Fin (m + 1) → ℝ ↦ ∑ i, (w :: w' :: ws)[i] * x i) =
          (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
            (Prod.map (fun t : ℝ ↦ w * t) (fun y : Fin m → ℝ ↦ ∑ i, (w' :: ws)[i] * y i)) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) := by
        ext x
        simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ]
        rfl
      change Measure.map (fun x : Fin (m + 1) → ℝ ↦ ∑ i, (w :: w' :: ws)[i] * x i)
          (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1) = _
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) hsplit.measurable, hsplit.map_eq]
      have hmeas_sum : Measurable (fun y : Fin m → ℝ ↦ ∑ i, (w' :: ws)[i] * y i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
      have hmap_prod : Measure.map (Prod.map (fun t : ℝ ↦ w * t)
            (fun y : Fin m → ℝ ↦ ∑ i, (w' :: ws)[i] * y i))
          ((expMeasure 1).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1)) =
          (expMeasure (1 / w)).prod ((volume.restrict (Ioi (0 : ℝ))).withDensity
            (fun y ↦ ENNReal.ofReal (weightedExpPDF (w' :: ws) y))) := by
        rw [← Measure.map_prod_map (expMeasure 1) (Measure.pi fun _ : Fin m ↦ expMeasure 1)
          (continuous_const_mul w).measurable hmeas_sum, hscale.map_eq, ih.map_eq]
      rw [hmap_prod]
      exact measure_withDensity_expConvStep hw (continuous_weightedExpPDF (w' :: ws))
        fun y hy ↦ (weightedExpPDF_pos (List.cons_ne_nil _ _) hws' hy).le

private lemma le_of_withDensity_eq {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hf₁ : ∀ y : ℝ, 0 < y → 0 ≤ f₁ y) (hf₂ : ∀ y : ℝ, 0 < y → 0 ≤ f₂ y)
    (heq : (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f₁ y)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f₂ y)))
    {y : ℝ} (hy : 0 < y) : f₁ y ≤ f₂ y := by
  by_contra hlt
  push Not at hlt
  have hsub_cont : ContinuousAt (fun x : ℝ ↦ f₁ x - f₂ x) y := (h₁.sub h₂).continuousAt
  obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hsub_cont (f₁ y - f₂ y) (sub_pos.mpr hlt)
  let δ : ℝ := min δ' (y / 2)
  have hδ : 0 < δ := lt_min hδ' (half_pos hy)
  let s : Set ℝ := Ioo (y - δ) (y + δ)
  have hs_sub : s ⊆ Ioi 0 := fun x hx ↦ by
    dsimp [s] at hx
    have hle : δ ≤ y / 2 := min_le_right _ _
    have hx1 : y - δ < x := hx.1
    change 0 < x
    linarith
  have hs_pos : ∀ x ∈ s, 0 < f₁ x - f₂ x := fun x hx ↦ by
    dsimp [s] at hx
    have hdist : dist x y < δ' := by
      rw [Real.dist_eq, abs_lt]
      have hδle : δ ≤ δ' := min_le_left _ _
      constructor <;> linarith [hx.1, hx.2]
    have hd := hball hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hm : ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f₁ x))) s =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) s := by
    rw [heq]
  rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hs_sub] at hm
  have hint1 : IntegrableOn f₁ s :=
    (h₁.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint2 : IntegrableOn f₂ s :=
    (h₂.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn1 : 0 ≤ᵐ[volume.restrict s] f₁ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ hf₁ x (hs_sub hx)
  have hnn2 : 0 ≤ᵐ[volume.restrict s] f₂ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ hf₂ x (hs_sub hx)
  have hreal1 : (∫⁻ x in s, ENNReal.ofReal (f₁ x)).toReal = ∫ x in s, f₁ x := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 hnn1, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦ hf₁ x (hs_sub hx)
  have hreal2 : (∫⁻ x in s, ENNReal.ofReal (f₂ x)).toReal = ∫ x in s, f₂ x := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦ hf₂ x (hs_sub hx)
  have hint_eq : ∫ x in s, f₁ x = ∫ x in s, f₂ x := by
    rw [← hreal1, ← hreal2, hm]
  have hsub_zero : ∫ x in s, (f₁ x - f₂ x) = 0 := by
    rw [integral_sub hint1 hint2, hint_eq, sub_self]
  have hsub_pos : 0 < ∫ x in s, (f₁ x - f₂ x) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hs_pos x hx).le)
      (hint1.sub hint2)).mpr ?_
    have hsub_supp : s ⊆ Function.support (fun x ↦ f₁ x - f₂ x) ∩ s := fun x hx ↦
      ⟨Function.mem_support.mpr (hs_pos x hx).ne', hx⟩
    exact lt_of_lt_of_le (by simp [s, hδ]) (measure_mono hsub_supp)
  linarith

private lemma continuous_of_withDensity_eq {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂)
    (hf₁ : ∀ y : ℝ, 0 < y → 0 ≤ f₁ y) (hf₂ : ∀ y : ℝ, 0 < y → 0 ≤ f₂ y)
    (heq : (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f₁ y)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f₂ y)))
    {y : ℝ} (hy : 0 ≤ y) : f₁ y = f₂ y := by
  have hpos : ∀ z : ℝ, 0 < z → f₁ z = f₂ z := fun z hz ↦
    le_antisymm (le_of_withDensity_eq h₁ h₂ hf₁ hf₂ heq hz)
      (le_of_withDensity_eq h₂ h₁ hf₂ hf₁ heq.symm hz)
  rcases hy.eq_or_lt with rfl | hy_pos
  · exact tendsto_nhds_unique
      ((h₁.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).congr'
        (eventually_nhdsWithin_of_forall fun z hz ↦ hpos z hz))
      (h₂.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  · exact hpos y hy_pos

private lemma weightedExpPDF_swap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ws : List ℝ)
    (hws : ∀ w ∈ ws, 0 < w) {y : ℝ} (hy : 0 ≤ y) :
    weightedExpPDF (a :: b :: ws) y = weightedExpPDF (b :: a :: ws) y := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h_abws : ∀ v ∈ a :: b :: ws, 0 < v := fun v hv ↦ by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact hb
      · exact hws v hv'
  have h_baws : ∀ v ∈ b :: a :: ws, 0 < v := fun v hv ↦ by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hb
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact ha
      · exact hws v hv'
  have h1 := hasLaw_sum_weighted_exp_withDensity (a :: b :: ws) (List.cons_ne_nil _ _) h_abws
  have h2 := hasLaw_sum_weighted_exp_withDensity (b :: a :: ws) (List.cons_ne_nil _ _) h_baws
  let n := (a :: b :: ws).length
  let σ : Equiv.Perm (Fin n) := Equiv.swap 0 1
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ expMeasure 1) σ
  have hmap : Measure.map (fun x : Fin n → ℝ ↦ ∑ i, (b :: a :: ws)[i] * x i)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) =
      Measure.map (fun x : Fin n → ℝ ↦ ∑ i, (a :: b :: ws)[i] * x i)
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by
    have hcomp : (fun x : Fin n → ℝ ↦ ∑ i, (b :: a :: ws)[i] * x i) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ) =
        fun x : Fin n → ℝ ↦ ∑ i, (a :: b :: ws)[i] * x i := by
      ext x
      simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
      have hπ : ∀ k : Fin n,
          (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ) x k = x (σ k) := fun k ↦ by
        conv_lhs => rw [← σ.apply_symm_apply k]
        rw [Equiv.piCongrLeft_apply_apply]
        simp [σ]
      simp_rw [hπ]
      refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
      congr 1
      have h1n : (1 : ℕ) < n := by dsimp [n]; simp
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · simp [σ, Nat.mod_eq_of_lt h1n]
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨l, rfl⟩
        · simp [σ]
        · have hne0 : l.succ.succ ≠ (0 : Fin n) := Fin.succ_ne_zero _
          have hne1 : l.succ.succ ≠ (1 : Fin n) := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          rfl
    have hmeas_b : Measurable (fun x : Fin n → ℝ ↦ ∑ i, (b :: a :: ws)[i] * x i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
    conv_lhs => rw [← hmp.map_eq]
    rw [Measure.map_map hmeas_b hmp.measurable, hcomp]
  have hdens : (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (weightedExpPDF (a :: b :: ws) y)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y ↦ ENNReal.ofReal (weightedExpPDF (b :: a :: ws) y)) := by
    have h2eq : Measure.map (fun x : Fin (b :: a :: ws).length → ℝ ↦
        ∑ i, (b :: a :: ws)[i] * x i) (Measure.pi fun _ ↦ expMeasure 1) = _ := h2.map_eq
    have h1eq : Measure.map (fun x : Fin n → ℝ ↦ ∑ i, (a :: b :: ws)[i] * x i)
        (Measure.pi fun _ ↦ expMeasure 1) = _ := h1.map_eq
    rw [← h1eq, ← hmap]
    exact h2eq
  exact continuous_of_withDensity_eq (continuous_weightedExpPDF _) (continuous_weightedExpPDF _)
    (fun z hz ↦ weightedExpPDF_nonneg h_abws hz.le)
    (fun z hz ↦ weightedExpPDF_nonneg h_baws hz.le)
    hdens hy

/-- Permutation invariance of `weightedExpPDF` on `[0, ∞)` for positive weights. -/
theorem weightedExpPDF_perm {ws₁ ws₂ : List ℝ} (hp : ws₁.Perm ws₂) (h₁ : ∀ w ∈ ws₁, 0 < w)
    {y : ℝ} (hy : 0 ≤ y) : weightedExpPDF ws₁ y = weightedExpPDF ws₂ y := by
  induction hp generalizing y with
  | nil => rfl
  | @cons x l₁ l₂ hp' ih =>
      have hl₁ : ∀ w ∈ l₁, 0 < w := fun w hw ↦ h₁ w (by simp [hw])
      rcases eq_or_ne l₁ [] with rfl | hne
      · have : l₂ = [] := (List.Perm.nil_eq hp').symm
        subst this; rfl
      · have hne2 : l₂ ≠ [] := by
          intro h; rw [h] at hp'; exact hne (List.Perm.nil_eq hp'.symm).symm
        rcases l₁ with _ | ⟨a, as⟩
        · exact absurd rfl hne
        · rcases l₂ with _ | ⟨b, bs⟩
          · exact absurd rfl hne2
          · change expConvStep x (weightedExpPDF (a :: as)) y =
              expConvStep x (weightedExpPDF (b :: bs)) y
            unfold expConvStep
            congr 1
            refine intervalIntegral.integral_congr fun z hz ↦ ?_
            have hz0 : 0 ≤ z := by
              rw [uIcc_of_le hy] at hz; exact hz.1
            rw [ih hl₁ hz0]
  | swap x z l =>
      exact weightedExpPDF_swap z x (h₁ z (by simp)) (h₁ x (by simp)) l
        (fun w hw ↦ h₁ w (by simp [hw])) hy
  | trans hp₁ _ ih₁ ih₂ =>
      exact (ih₁ h₁ hy).trans (ih₂ (fun w hw ↦ h₁ w (hp₁.mem_iff.mpr hw)) hy)

/-- Permutation invariance of `weightedExpPDFDeriv` on `[0, ∞)` for positive weights. -/
theorem weightedExpPDFDeriv_perm {ws₁ ws₂ : List ℝ} (hp : ws₁.Perm ws₂)
    (h₁ : ∀ w ∈ ws₁, 0 < w) {y : ℝ} (hy : 0 ≤ y) :
    weightedExpPDFDeriv ws₁ y = weightedExpPDFDeriv ws₂ y := by
  have h₂ : ∀ w ∈ ws₂, 0 < w := fun w hw ↦ h₁ w (hp.mem_iff.mpr hw)
  have hpos : EqOn (weightedExpPDFDeriv ws₁) (weightedExpPDFDeriv ws₂) (Ioi 0) := fun z hz ↦ by
    have hd1 := hasDerivAt_weightedExpPDF (fun w hw ↦ (h₁ w hw).ne') z
    have hd2 : HasDerivAt (weightedExpPDF ws₁) (weightedExpPDFDeriv ws₂ z) z :=
      (hasDerivAt_weightedExpPDF (fun w hw ↦ (h₂ w hw).ne') z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hz) fun x hx ↦
          weightedExpPDF_perm hp h₁ hx.le)
    exact hd1.unique hd2
  exact (hpos.closure (continuous_weightedExpPDFDeriv ws₁)
    (continuous_weightedExpPDFDeriv ws₂)) (by simpa [closure_Ioi] using hy)

/-- Weak unimodality: for any nonempty list of positive weights, `weightedExpPDFDeriv ws`
changes sign at most once from nonnegative to nonpositive on `(0, ∞)`. -/
theorem weightedExpPDF_unimodal :
    ∀ {ws : List ℝ}, ws ≠ [] → (∀ w ∈ ws, 0 < w) →
      ∃ y₀ : ℝ, 0 ≤ y₀ ∧
        (∀ y ∈ Ioo 0 y₀, 0 ≤ weightedExpPDFDeriv ws y) ∧
        (∀ y ∈ Ioi y₀, weightedExpPDFDeriv ws y ≤ 0)
  | [], hne, _ => absurd rfl hne
  | [w], _, hws => by
      have hw : 0 < w := hws w (by simp)
      refine ⟨0, le_rfl, fun y hy ↦ absurd hy.2 (not_lt_of_ge hy.1.le), fun y _ ↦ ?_⟩
      dsimp [weightedExpPDFDeriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  | w :: w' :: ws, _, hws => by
      have hw : 0 < w := hws w (by simp)
      have hws' : ∀ v ∈ w' :: ws, 0 < v := fun v hv ↦ hws v (by simp [hv])
      obtain ⟨y₀', hy₀'_nn, hpos', hneg'⟩ :=
        weightedExpPDF_unimodal (List.cons_ne_nil w' ws) hws'
      let g := weightedExpPDF (w' :: ws)
      let g' := weightedExpPDFDeriv (w' :: ws)
      let H : ℝ → ℝ := fun y ↦ g 0 + ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g' x
      have hg' : Continuous g' := continuous_weightedExpPDFDeriv (w' :: ws)
      have hH_cont : Continuous H := by
        have hint : Continuous (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, Real.exp (x / w) * g' x) :=
          intervalIntegral.continuous_primitive (fun a b ↦
            ((Real.continuous_exp.comp (continuous_id.div_const w)).mul hg').intervalIntegrable
              a b) 0
        exact continuous_const.add hint
      have hH_deriv : ∀ y : ℝ, HasDerivAt H (Real.exp (y / w) * g' y) y := fun y ↦ by
        have hcont : Continuous (fun x : ℝ ↦ Real.exp (x / w) * g' x) :=
          (Real.continuous_exp.comp (continuous_id.div_const w)).mul hg'
        exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
          (hcont.stronglyMeasurableAtFilter volume (𝓝 y)) hcont.continuousAt).const_add (g 0)
      have hH0 : 0 ≤ H 0 := by
        simp only [H, intervalIntegral.integral_same, add_zero]
        exact weightedExpPDF_nonneg hws' le_rfl
      have hH_mono : MonotoneOn H (Icc 0 y₀') := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y₀')
          hH_cont.continuousOn (fun y _ ↦ (hH_deriv y).hasDerivWithinAt) fun y hy ↦ ?_
        have hy' : y ∈ Ioo 0 y₀' := by simpa [interior_Icc] using hy
        exact mul_nonneg (Real.exp_pos _).le (hpos' y hy')
      have hH_anti : AntitoneOn H (Ici y₀') := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici y₀')
          hH_cont.continuousOn (fun y _ ↦ (hH_deriv y).hasDerivWithinAt) fun y hy ↦ ?_
        have hy' : y ∈ Ioi y₀' := by simpa [interior_Ici] using hy
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hneg' y hy')
      have hex_nonpos : ∃ y₂ ∈ Ici y₀', H y₂ ≤ 0 := by
        by_contra hnone
        push Not at hnone
        let M : ℝ := max y₀' 1
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hM_ge : y₀' ≤ M := le_max_left _ _
        let f := weightedExpPDF (w :: w' :: ws)
        let f' := weightedExpPDFDeriv (w :: w' :: ws)
        have hf_deriv : ∀ y : ℝ, HasDerivAt f (f' y) y :=
          hasDerivAt_weightedExpPDF fun v hv ↦ (hws v hv).ne'
        have hf_mono : MonotoneOn f (Ici M) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici M)
            (continuous_weightedExpPDF _).continuousOn
            (fun y _ ↦ (hf_deriv y).hasDerivWithinAt) fun y hy ↦ ?_
          have hy' : y ∈ Ioi M := by simpa [interior_Ici] using hy
          have hy_ge : y ∈ Ici y₀' := hM_ge.trans hy'.le
          have hHy : 0 < H y := hnone y hy_ge
          change 0 ≤ w⁻¹ * Real.exp (-y / w) * H y
          positivity
        have hc_pos : 0 < f M := weightedExpPDF_pos (List.cons_ne_nil _ _) hws hM_pos
        have hlaw := hasLaw_sum_weighted_exp_withDensity (w :: w' :: ws)
          (List.cons_ne_nil _ _) hws
        have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
        have hprob : ((volume.restrict (Ioi (0 : ℝ))).withDensity
            (fun y ↦ ENNReal.ofReal (f y))) univ = 1 := by
          have hmeas_sum : Measurable (fun x : Fin (w :: w' :: ws).length → ℝ ↦
              ∑ i, (w :: w' :: ws)[i] * x i) :=
            Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
          rw [← hlaw.map_eq, Measure.map_apply hmeas_sum MeasurableSet.univ, Set.preimage_univ,
            measure_univ]
        have hinf : ∫⁻ y in Ioi M, ENNReal.ofReal (f M) ≤
            ((volume.restrict (Ioi (0 : ℝ))).withDensity
              (fun y ↦ ENNReal.ofReal (f y))) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi hM_pos.le))
          refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
          exact ENNReal.ofReal_le_ofReal (hf_mono le_rfl hy.le hy.le)
        rw [setLIntegral_const, Real.volume_Ioi,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hinf
        rw [hprob] at hinf
        exact not_le_of_gt ENNReal.one_lt_top hinf
      let S : Set ℝ := {y ∈ Ici y₀' | H y ≤ 0}
      have hS_ne : S.Nonempty := hex_nonpos
      have hS_bdd : BddBelow S := ⟨y₀', fun _ hy ↦ hy.1⟩
      let y₁ : ℝ := sInf S
      have hy₁_ge : y₀' ≤ y₁ := le_csInf hS_ne fun _ hy ↦ hy.1
      have hy₁_nn : 0 ≤ y₁ := hy₀'_nn.trans hy₁_ge
      have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_le hH_cont continuous_const)
      have hy₁_mem : y₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      refine ⟨y₁, hy₁_nn, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · have hHy : 0 ≤ H y := by
          rcases le_or_gt y y₀' with hy_le | hy_gt
          · exact hH0.trans (hH_mono ⟨le_rfl, hy₀'_nn⟩ ⟨hy.1.le, hy_le⟩ hy.1.le)
          · by_contra hlt
            push Not at hlt
            have hy_mem : y ∈ S := ⟨hy_gt.le, hlt.le⟩
            exact not_le_of_gt hy.2 (csInf_le hS_bdd hy_mem)
        change 0 ≤ w⁻¹ * Real.exp (-y / w) * H y
        exact mul_nonneg (by positivity) hHy
      · have hHy : H y ≤ 0 := (hH_anti hy₁_mem.1 (hy₁_ge.trans hy.le) hy.le).trans hy₁_mem.2
        change w⁻¹ * Real.exp (-y / w) * H y ≤ 0
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hHy

end ProbabilityTheory
