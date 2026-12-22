/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HarmonicWeight
public import PaperLib.Analysis.SemigroupMultiplier.HeatMaximal
public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex Heat Semigroup Integral Operator and Time Continuity

Foundational operator-level properties of the complex heat integral operator
`heatOp μ P t f x = ∫ y, (P t x y : ℂ) * f y ∂μ` for symmetric heat kernels satisfying polynomial
volume doubling `(D)`, upper and lower Gaussian bounds `(UG)` and `(LG)`, joint measurability,
a.e. Chapman–Kolmogorov `HasChapmanKolmogorov`, and positive finite ball volumes.

We establish:
1. A bridge from `(D)` and positive finite ball volumes to `MeasureTheory.IsDoublingMetricMeasure`
   (giving `SecondCountableTopology` and `SeparableSpace` without extra topological hypotheses).
2. Pointwise everywhere identification of `heatOp μ P t f` with `regKernel μ P`, `L¹` integrability
   of `heatOp μ P t f`, the pointwise semigroup law `heatOp_add`, symmetric left-variable Hölder
   regularity and Gaussian-moment bounds for Markov `regKernel`.
3. Right-continuity of `t ↦ heatOp μ P t f x` on `(0, ∞)` for Markov kernels and `f ∈ L¹(μ)`,
   yielding rational-time reduction `heatMaximalOp_eq_iSup_rat_of_markov` and measurability
   `aemeasurable_heatMaximalOp_of_markov`.

## Main declarations

* `MeasureTheory.IsPolyDoublingMeasure.isDoublingMetricMeasureWith`,
  `MeasureTheory.IsPolyDoublingMeasure.isDoublingMetricMeasure`.
* `MeasureTheory.heatOp`, `MeasureTheory.heatOp_eq_regKernel`,
  `MeasureTheory.heatMaximalOp_eq_regKernel`, `MeasureTheory.integral_regKernel_eq_one_of_markov`,
  `MeasureTheory.norm_heatOp_le`, `MeasureTheory.integrable_heatOp`, `MeasureTheory.heatOp_add`,
  `MeasureTheory.integrable_regKernel_mul`.
* `MeasureTheory.holder_regKernel_left_of_markov`, `MeasureTheory.lintegral_regKernel_mul_poly_le`,
  `MeasureTheory.continuousWithinAt_Ioi_heatOp_of_markov`,
  `MeasureTheory.heatMaximalOp_eq_iSup_rat_of_markov`,
  `MeasureTheory.aemeasurable_heatMaximalOp_of_markov`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Metric Set PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Metric-Measure Doubling Bridge -/

section MetricDoublingBridge

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Bridge from polynomial volume doubling `(D)` and positive finite ball volumes to global
closed-ball doubling `IsDoublingMetricMeasureWith`. -/
theorem IsPolyDoublingMeasure.isDoublingMetricMeasureWith {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    IsDoublingMetricMeasureWith (max 1 (C_d * (3 : ℝ) ^ d)) μ := by
  refine ⟨le_max_left _ _, fun x r hr ↦ ?_⟩
  have h1 : 0 < μ (closedBall x (2 * r)) :=
    (hBall x (2 * r) (by positivity)).1.trans_le (measure_mono ball_subset_closedBall)
  have h3 : μ (closedBall x (2 * r)) ≤
      ENNReal.ofReal (max 1 (C_d * (3 : ℝ) ^ d)) * μ (closedBall x r) := by
    calc μ (closedBall x (2 * r))
      _ ≤ μ (ball x (3 * r)) := measure_mono (closedBall_subset_ball (by linarith))
      _ ≤ ENNReal.ofReal (C_d * (3 : ℝ) ^ d) * μ (ball x r) :=
        hD.measure_ball_mul_le x hr (by norm_num)
      _ ≤ ENNReal.ofReal (max 1 (C_d * (3 : ℝ) ^ d)) * μ (closedBall x r) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_right _ _))
          (measure_mono ball_subset_closedBall) zero_le zero_le
  have hfin : μ (closedBall x r) < ⊤ :=
    (measure_mono (closedBall_subset_ball (by linarith : r < 2 * r))).trans_lt
      (hBall x (2 * r) (by positivity)).2
  exact ⟨h1, h3, hfin⟩

/-- Bridge from polynomial volume doubling `(D)` and positive finite ball volumes to
`IsDoublingMetricMeasure`. -/
theorem IsPolyDoublingMeasure.isDoublingMetricMeasure {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    IsDoublingMetricMeasure μ :=
  (hD.isDoublingMetricMeasureWith hBall).isDoublingMetricMeasure

end MetricDoublingBridge

/-! ### 2. Complex Heat Semigroup Integral Operator -/

section HeatOp

variable {Y : Type*} [MeasurableSpace Y]

/-- Complex heat semigroup integral operator `(P_t f)(x) = ∫ y, (P t x y : ℂ) * f y ∂μ`. -/
def heatOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (f : Y → ℂ) (x : Y) : ℂ :=
  ∫ y, (P t x y : ℂ) * f y ∂μ

/-- Definitional unfolding of `MeasureTheory.heatOp`. -/
theorem heatOp_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (f : Y → ℂ) (x : Y) :
    heatOp μ P t f x = ∫ y, (P t x y : ℂ) * f y ∂μ :=
  rfl

@[simp]
theorem heatOp_zero (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (x : Y) :
    heatOp μ P t 0 x = 0 := by
  simp [heatOp_def]

theorem heatOp_congr_ae {μ : Measure Y} {P : ℝ → Y → Y → ℝ} {t : ℝ} {f g : Y → ℂ}
    (hfg : f =ᵐ[μ] g) (x : Y) :
    heatOp μ P t f x = heatOp μ P t g x :=
  integral_congr_ae (hfg.mono fun _ hy ↦ by dsimp only; rw [hy])

theorem heatOp_const_smul (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (t : ℝ) (c : ℂ)
    (f : Y → ℂ) (x : Y) :
    heatOp μ P t (c • f) x = c * heatOp μ P t f x := by
  rw [heatOp_def, heatOp_def, ← integral_const_mul]
  congr 1; ext y; simp [mul_left_comm]

theorem enorm_heatOp_le_heatMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ)
    {t : ℝ} (ht : 0 < t) (f : Y → ℂ) (x : Y) :
    ‖heatOp μ P t f x‖ₑ ≤ heatMaximalOp μ P f x :=
  le_heatMaximalOp μ P f x ht

/-- Under symmetry and a.e. `HasChapmanKolmogorov`, `heatOp μ P t f x` equals the integral against
the canonical regularized kernel `regKernel μ P t x ·` at EVERY point `x : Y`. -/
theorem heatOp_eq_regKernel {μ : Measure Y} {P : ℝ → Y → Y → ℝ}
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hCK : HasChapmanKolmogorov μ P) {t : ℝ} (ht : 0 < t) (f : Y → ℂ) (x : Y) :
    heatOp μ P t f x = ∫ y, (regKernel μ P t x y : ℂ) * f y ∂μ := by
  rw [heatOp_def]
  refine integral_congr_ae ?_
  filter_upwards [regKernel_ae_eq hCK ht x] with y hy
  rw [hSymm t ht x y, hy, regKernel_symm hSymm ht x y]

/-- `heatMaximalOp` coincides pointwise everywhere for `P` and `regKernel μ P`. -/
theorem heatMaximalOp_eq_regKernel {μ : Measure Y} {P : ℝ → Y → Y → ℝ}
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hCK : HasChapmanKolmogorov μ P) (f : Y → ℂ) (x : Y) :
    heatMaximalOp μ P f x = heatMaximalOp μ (regKernel μ P) f x := by
  rw [heatMaximalOp_def, heatMaximalOp_def]
  congr 1; ext t
  exact congrArg (‖·‖ₑ) (heatOp_eq_regKernel hSymm hCK t.property f x)

/-- For a symmetric Markov kernel satisfying a.e. `HasChapmanKolmogorov`, `regKernel` is Markov
everywhere. -/
theorem integral_regKernel_eq_one_of_markov {μ : Measure Y} {P : ℝ → Y → Y → ℝ}
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hCK : HasChapmanKolmogorov μ P)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1)
    {t : ℝ} (ht : 0 < t) (x : Y) :
    ∫ y, regKernel μ P t x y ∂μ = 1 := by
  rw [← hMarkov t ht x]
  refine integral_congr_ae ?_
  filter_upwards [regKernel_ae_eq hCK ht x] with y hy
  rw [hSymm t ht x y, hy, regKernel_symm hSymm ht x y]

end HeatOp

/-! ### 3. Integrability, Semigroup Law, and Regularized Kernel Bounds -/

section HeatOpBounds

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Pointwise `L¹` bound `‖heatOp μ P t f x‖ ≤ C₂ * (μ (ball x √t)).toReal⁻¹ * ∫ ‖f‖`. -/
theorem norm_heatOp_le {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    {t : ℝ} (ht : 0 < t) {f : Y → ℂ} (hf : Integrable f μ) (x : Y) :
    ‖heatOp μ P t f x‖ ≤ C₂ * (μ (ball x (Real.sqrt t))).toReal⁻¹ * ∫ y, ‖f y‖ ∂μ := by
  rw [heatOp_def]
  calc ‖∫ y, (P t x y : ℂ) * f y ∂μ‖
    _ ≤ ∫ y, ‖(P t x y : ℂ) * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C₂ * (μ (ball x (Real.sqrt t))).toReal⁻¹) * ‖f y‖ ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (hf.norm.const_mul _) (.of_forall fun y ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hSymm t ht x y]
      exact mul_le_mul_of_nonneg_right (hUG.abs_kernel_le_bound ht y x) (norm_nonneg _)
    _ = C₂ * (μ (ball x (Real.sqrt t))).toReal⁻¹ * ∫ y, ‖f y‖ ∂μ := integral_const_mul _ _

end HeatOpBounds

section HeatOpProps

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Under `(D)`, `(UG)`, symmetry, joint measurability, and positive finite ball volumes,
`heatOp μ P t f` is integrable whenever `f` is integrable. -/
theorem integrable_heatOp {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {t : ℝ} (ht : 0 < t) {f : Y → ℂ} (hf : Integrable f μ) :
    Integrable (heatOp μ P t f) μ := by
  have : SigmaFinite μ := sigmaFinite_of_ball_lt_top hD hBall
  obtain ⟨a₂, ha₂, ha₂_le⟩ := exists_heatMass_le hD hUG hSymm
  have hprod_meas : AEStronglyMeasurable (fun p : Y × Y ↦ (P t p.1 p.2 : ℂ) * f p.2)
      (μ.prod μ) :=
    (Complex.continuous_ofReal.measurable.comp (hMeas t ht)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd
  refine ⟨hprod_meas.integral_prod_right', ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖heatOp μ P t f x‖ₑ ∂μ
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal |P t x y| * ‖f y‖ₑ ∂μ ∂μ := by
      refine lintegral_mono fun x ↦ (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      exact lintegral_congr fun y ↦ by
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal |P t x y| ∂μ) * ‖f y‖ₑ ∂μ := by
      have hm : AEMeasurable (fun p : Y × Y ↦ ENNReal.ofReal |P t p.1 p.2| * ‖f p.2‖ₑ)
          (μ.prod μ) :=
        (ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp (hMeas t ht))).aemeasurable.mul
          hf.aestronglyMeasurable.eNorm.comp_snd
      rw [lintegral_lintegral_swap hm]
      exact lintegral_congr fun y ↦ lintegral_mul_const' _ _ eNorm_lt_top.ne
    _ ≤ ∫⁻ y, ENNReal.ofReal a₂ * ‖f y‖ₑ ∂μ := by
      refine lintegral_mono fun y ↦ mul_le_mul_left ?_ _
      calc ∫⁻ x, ENNReal.ofReal |P t x y| ∂μ
        _ = ∫⁻ x, ENNReal.ofReal |P t y x| ∂μ := lintegral_congr fun x ↦ by rw [hSymm t ht x y]
        _ ≤ ENNReal.ofReal a₂ := (ha₂_le t ht y).1
    _ = ENNReal.ofReal a₂ * ∫⁻ y, ‖f y‖ₑ ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

/-- Pointwise everywhere semigroup law for `heatOp` acting on `f ∈ L¹(μ)`. -/
theorem heatOp_add {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {f : Y → ℂ} (hf : Integrable f μ) (x : Y) :
    heatOp μ P (s + t) f x = ∫ w, (regKernel μ P s x w : ℂ) * heatOp μ P t f w ∂μ := by
  have : SigmaFinite μ := sigmaFinite_of_ball_lt_top hD hBall
  obtain ⟨a₂, ha₂, ha₂_le⟩ := exists_heatMass_le hD hUG hSymm
  have h1 : ∫ w, (regKernel μ P s x w : ℂ) * heatOp μ P t f w ∂μ =
      ∫ w, (P s x w : ℂ) * heatOp μ P t f w ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [regKernel_ae_eq hCK hs x] with w hw
    rw [hSymm s hs x w, hw, regKernel_symm hSymm hs x w]
  rw [h1]
  have hinner : ∀ w : Y, (P s x w : ℂ) * heatOp μ P t f w =
      ∫ y, ((P s x w * P t w y : ℝ) : ℂ) * f y ∂μ := fun w ↦ by
    rw [heatOp_def, ← integral_const_mul]
    congr 1; ext y; push_cast; ring
  simp_rw [hinner]
  have hint_prod : Integrable (fun p : Y × Y ↦ ((P s x p.1 * P t p.1 p.2 : ℝ) : ℂ) * f p.2)
      (μ.prod μ) := by
    have hms : Measurable (fun w ↦ P s x w) :=
      (hMeas s hs).comp (measurable_const.prodMk measurable_id)
    have hprod_m : AEStronglyMeasurable
        (fun p : Y × Y ↦ ((P s x p.1 * P t p.1 p.2 : ℝ) : ℂ) * f p.2) (μ.prod μ) :=
      (Complex.continuous_ofReal.measurable.comp
        ((hms.comp measurable_fst).mul (hMeas t ht))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.comp_snd
    refine ⟨hprod_m, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hprod_m.eNorm]
    have hbd : ∀ y : Y, ∫⁻ w, ‖((P s x w * P t w y : ℝ) : ℂ) * f y‖ₑ ∂μ ≤
        ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt s))).toReal⁻¹ * a₂) * ‖f y‖ₑ := fun y ↦ by
      have hM : 0 ≤ C₂ * (μ (ball x (Real.sqrt s))).toReal⁻¹ :=
        mul_nonneg hUG.1.le (inv_nonneg.mpr ENNReal.toReal_nonneg)
      calc ∫⁻ w, ‖((P s x w * P t w y : ℝ) : ℂ) * f y‖ₑ ∂μ
        _ = ∫⁻ w, ENNReal.ofReal |P s x w| * ENNReal.ofReal |P t w y| * ‖f y‖ₑ ∂μ :=
          lintegral_congr fun w ↦ by
            rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              ENNReal.ofReal_mul (abs_nonneg _)]
        _ ≤ ∫⁻ w, ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt s))).toReal⁻¹) *
              (ENNReal.ofReal |P t w y| * ‖f y‖ₑ) ∂μ := by
          refine lintegral_mono fun w ↦ ?_
          rw [mul_assoc]; refine mul_le_mul_left ?_ _
          rw [hSymm s hs x w]; exact ENNReal.ofReal_le_ofReal (hUG.abs_kernel_le_bound hs w x)
        _ = ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt s))).toReal⁻¹) *
              ((∫⁻ w, ENNReal.ofReal |P t w y| ∂μ) * ‖f y‖ₑ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_const' _ _ eNorm_lt_top.ne]
        _ ≤ ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt s))).toReal⁻¹) *
              (ENNReal.ofReal a₂ * ‖f y‖ₑ) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc ∫⁻ w, ENNReal.ofReal |P t w y| ∂μ
            _ = ∫⁻ w, ENNReal.ofReal |P t y w| ∂μ :=
              lintegral_congr fun w ↦ by rw [hSymm t ht w y]
            _ ≤ ENNReal.ofReal a₂ := (ha₂_le t ht y).1
        _ = ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt s))).toReal⁻¹ * a₂) * ‖f y‖ₑ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM]
    calc ∫⁻ y, ∫⁻ w, ‖((P s x w * P t w y : ℝ) : ℂ) * f y‖ₑ ∂μ ∂μ
      _ ≤ ∫⁻ y, ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt s))).toReal⁻¹ * a₂) * ‖f y‖ₑ ∂μ :=
        lintegral_mono hbd
      _ = ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt s))).toReal⁻¹ * a₂) *
            ∫⁻ y, ‖f y‖ₑ ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2
  rw [integral_integral_swap hint_prod, heatOp_eq_regKernel hSymm hCK (add_pos hs ht) f x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [integral_mul_const]
  have hR : (∫ a, ((P s x a * P t a y : ℝ) : ℂ) ∂μ) = ((∫ a, P s x a * P t a y ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hR, regKernel_eq_integral_split hD hUG hSymm hMeas hCK hBall hs ht x y]

/-- Integrability of `y ↦ (regKernel μ P t u y : ℂ) * f y` for `f ∈ L¹(μ)`. -/
theorem integrable_regKernel_mul {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {t : ℝ} (ht : 0 < t) {f : Y → ℂ} (hf : Integrable f μ) (u : Y) :
    Integrable (fun y ↦ (regKernel μ P t u y : ℂ) * f y) μ := by
  obtain ⟨C_r, hC_r, hreg⟩ := regKernel_le_gaussian hD hUG hSymm hMeas hBall
  refine hf.bdd_mul (c := C_r * (μ (ball u (Real.sqrt t))).toReal⁻¹)
    (Complex.continuous_ofReal.measurable.comp
      (measurable_regKernel_right hD hSymm hMeas hBall ht u)).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := hreg t ht u y
  have hexp : Real.exp (-(dist u y) ^ 2 / (4 * c₂ * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by have := hUG.2.1; positivity))
  have hnn : 0 ≤ C_r * (μ (ball u (Real.sqrt t))).toReal⁻¹ :=
    mul_nonneg hC_r.le (inv_nonneg.mpr ENNReal.toReal_nonneg)
  nlinarith

/-- Symmetric Hölder estimate for `regKernel μ P` in the first variable when `P` is Markov. -/
theorem holder_regKernel_left_of_markov {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1) :
    ∃ γ c C : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → ∀ y z w : Y, dist y z ≤ Real.sqrt t →
        |regKernel μ P t y w - regKernel μ P t z w| ≤
          C * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
            (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist y w) ^ 2 / (c * t)) := by
  have hω : IsHarmonicWeight μ P (fun _ ↦ (1 : ℝ)) :=
    ⟨measurable_const, ⟨1, 1, zero_lt_one, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
      fun t ht x ↦ by simpa only [mul_one] using hMarkov t ht x⟩
  obtain ⟨γ, c, C₀, hγ, hc, hC₀, hreg⟩ :=
    hω.holder_regKernel_div hD hUG hLG hSymm hMeas hCK hBall
  obtain ⟨M, hM, hpoly⟩ := poly_mul_exp_neg_sq_le d (a := (2 * c)⁻¹) (by positivity)
  refine ⟨γ, 2 * c, C₀ * C_d * M, hγ, by positivity, by have := hD.const_pos; positivity,
    fun t ht y z w hyz ↦ ?_⟩
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h0 := hreg t ht w y z hyz
  simp only [div_one] at h0
  rw [regKernel_symm hSymm ht w y, regKernel_symm hSymm ht w z] at h0
  have hinv := hD.inv_toReal_ball_le_mul y w hrt
  have hexp_split : Real.exp (-(dist w y) ^ 2 / (c * t)) =
      Real.exp (-((2 * c)⁻¹ * (dist y w / Real.sqrt t) ^ 2)) *
        Real.exp (-(dist y w) ^ 2 / (2 * c * t)) := by
    rw [← Real.exp_add, dist_comm w y, div_pow, Real.sq_sqrt ht.le]
    congr 1; field_simp [hc.ne', ht.ne']; ring
  have hpe := hpoly (dist y w / Real.sqrt t) (div_nonneg dist_nonneg hrt.le)
  calc |regKernel μ P t y w - regKernel μ P t z w|
    _ ≤ C₀ * (μ (ball w (Real.sqrt t))).toReal⁻¹ * (dist y z / Real.sqrt t) ^ γ *
          Real.exp (-(dist w y) ^ 2 / (c * t)) := h0
    _ ≤ C₀ * (C_d * (1 + dist y w / Real.sqrt t) ^ d * (μ (ball y (Real.sqrt t))).toReal⁻¹) *
          (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist w y) ^ 2 / (c * t)) := by gcongr
    _ = C₀ * C_d * (μ (ball y (Real.sqrt t))).toReal⁻¹ * (dist y z / Real.sqrt t) ^ γ *
          ((1 + dist y w / Real.sqrt t) ^ d *
            Real.exp (-((2 * c)⁻¹ * (dist y w / Real.sqrt t) ^ 2))) *
          Real.exp (-(dist y w) ^ 2 / (2 * c * t)) := by rw [hexp_split]; ring
    _ ≤ C₀ * C_d * (μ (ball y (Real.sqrt t))).toReal⁻¹ * (dist y z / Real.sqrt t) ^ γ *
          M * Real.exp (-(dist y w) ^ 2 / (2 * c * t)) := by
      have := hD.const_pos.le
      have : 0 ≤ (μ (ball y (Real.sqrt t))).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
      gcongr
    _ = C₀ * C_d * M * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
          (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist y w) ^ 2 / (2 * c * t)) := by ring

/-- Weighted Gaussian-moment integral bound for `regKernel μ P`. -/
theorem lintegral_regKernel_mul_poly_le {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ α : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → ∀ x : Y,
      ∫⁻ w, ENNReal.ofReal (|regKernel μ P t x w| * (1 + dist x w / Real.sqrt t) ^ α) ∂μ ≤
        ENNReal.ofReal C := by
  obtain ⟨C_r, hC_r, hreg⟩ := regKernel_le_gaussian hD hUG hSymm hMeas hBall
  obtain ⟨C_int, hC_int, htail⟩ :=
    lintegral_poly_mul_exp_le hD hα (c := 4 * c₂) (by have := hUG.2.1; positivity)
  refine ⟨C_r * C_int, by positivity, fun t ht x ↦ ?_⟩
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hbx : 0 < (μ (ball x (Real.sqrt t))).toReal :=
    ENNReal.toReal_pos (hBall x _ hrt).1.ne' (hBall x _ hrt).2.ne
  have hvol : μ (ball x (Real.sqrt t)) = ENNReal.ofReal (μ (ball x (Real.sqrt t))).toReal :=
    (ENNReal.ofReal_toReal (hBall x _ hrt).2.ne).symm
  calc ∫⁻ w, ENNReal.ofReal (|regKernel μ P t x w| * (1 + dist x w / Real.sqrt t) ^ α) ∂μ
    _ ≤ ∫⁻ w, ENNReal.ofReal (C_r * (μ (ball x (Real.sqrt t))).toReal⁻¹) *
          ENNReal.ofReal ((1 + dist x w / Real.sqrt t) ^ α *
            Real.exp (-(dist x w) ^ 2 / (4 * c₂ * (Real.sqrt t) ^ 2))) ∂μ := by
      refine lintegral_mono fun w ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hreg t ht x w
      rw [Real.sq_sqrt ht.le]
      calc |regKernel μ P t x w| * (1 + dist x w / Real.sqrt t) ^ α
        _ ≤ (C_r * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
              Real.exp (-(dist x w) ^ 2 / (4 * c₂ * t))) *
              (1 + dist x w / Real.sqrt t) ^ α := by gcongr
        _ = C_r * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
              ((1 + dist x w / Real.sqrt t) ^ α *
                Real.exp (-(dist x w) ^ 2 / (4 * c₂ * t))) := by ring
    _ = ENNReal.ofReal (C_r * (μ (ball x (Real.sqrt t))).toReal⁻¹) *
          ∫⁻ w, ENNReal.ofReal ((1 + dist x w / Real.sqrt t) ^ α *
            Real.exp (-(dist x w) ^ 2 / (4 * c₂ * (Real.sqrt t) ^ 2))) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C_r * (μ (ball x (Real.sqrt t))).toReal⁻¹) *
          (ENNReal.ofReal C_int * μ (ball x (Real.sqrt t))) := by gcongr; exact htail x hrt
    _ = ENNReal.ofReal (C_r * C_int) := by
      nth_rw 2 [hvol]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hbx.ne']

/-! ### 4. Right-Continuity in Time and Measurability of `heatMaximalOp` -/

/-- Helper: uniform modulus of continuity bound for `heatOp μ P (t₀ + h) f x - heatOp μ P t₀ f x`
with `0 < h ≤ t₀`. -/
private lemma norm_heatOp_add_sub_le {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1)
    {f : Y → ℂ} (hf : Integrable f μ) (x : Y) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ γ A₁ A₂ : ℝ, 0 < γ ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ ∀ h : ℝ, 0 < h → h ≤ t₀ →
      ‖heatOp μ P (t₀ + h) f x - heatOp μ P t₀ f x‖ ≤
        A₁ * (Real.sqrt h) ^ γ + A₂ * Real.exp (-t₀ / (8 * c₂ * h)) := by
  obtain ⟨γ, c_h, C_h, hγ, hc_h, hC_h, hhold⟩ :=
    holder_regKernel_left_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
  obtain ⟨C_mγ, hC_mγ, hmomγ⟩ := lintegral_regKernel_mul_poly_le hD hUG hSymm hMeas hBall hγ.le
  obtain ⟨C_r, hC_r, hreg⟩ := regKernel_le_gaussian hD hUG hSymm hMeas hBall
  obtain ⟨C_md, hC_md, htaild⟩ :=
    lintegral_poly_mul_exp_le hD (α := d) (c := 8 * c₂)
      hD.dim_pos.le (by have := hUG.2.1; positivity)
  have hrt₀ : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀
  have hbx : 0 < (μ (ball x (Real.sqrt t₀))).toReal :=
    ENNReal.toReal_pos (hBall x _ hrt₀).1.ne' (hBall x _ hrt₀).2.ne
  set L1 : ℝ := ∫ y, ‖f y‖ ∂μ
  have hL1 : 0 ≤ L1 := integral_nonneg fun _ ↦ norm_nonneg _
  set A₁ : ℝ := C_h * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ * L1 * C_mγ / (Real.sqrt t₀) ^ γ
  set A₂ : ℝ := 2 * C_r * C_d * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ * L1 * C_r * C_md
  refine ⟨γ, A₁, A₂, hγ, by positivity, by have := hD.const_pos.le; positivity, fun h hh hle ↦ ?_⟩
  have hrh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hbh : 0 < (μ (ball x (Real.sqrt h))).toReal :=
    ENNReal.toReal_pos (hBall x _ hrh).1.ne' (hBall x _ hrh).2.ne
  rw [add_comm t₀ h, heatOp_add hD hUG hSymm hMeas hCK hBall hh ht₀ hf x]
  have hconst : heatOp μ P t₀ f x =
      ∫ w, (regKernel μ P h x w : ℂ) * heatOp μ P t₀ f x ∂μ := by
    rw [integral_mul_const]
    have hR : (∫ a, (regKernel μ P h x a : ℂ) ∂μ) = ((∫ a, regKernel μ P h x a ∂μ : ℝ) : ℂ) :=
      integral_ofReal
    rw [hR, integral_regKernel_eq_one_of_markov hSymm hCK hMarkov hh x, Complex.ofReal_one, one_mul]
  have hint1 : Integrable (fun w ↦ (regKernel μ P h x w : ℂ) * heatOp μ P t₀ f w) μ :=
    integrable_regKernel_mul hD hUG hSymm hMeas hBall hh
      (integrable_heatOp hD hUG hSymm hMeas hBall ht₀ hf) x
  have hint2 : Integrable (fun w ↦ (regKernel μ P h x w : ℂ) * heatOp μ P t₀ f x) μ := by
    have h0 : Integrable (fun w ↦ regKernel μ P h x w) μ := by
      have hp := hUG.integrable_kernel_real hD hSymm hh x
        ((hMeas h hh).comp (measurable_const.prodMk measurable_id))
      exact hp.congr ((regKernel_ae_eq hCK hh x).mono fun w hw ↦ by
        dsimp only at hw ⊢; rw [hSymm h hh x w, hw, regKernel_symm hSymm hh x w])
    exact (Complex.ofRealCLM.integrable_comp h0).mul_const _
  rw [hconst, ← integral_sub hint1 hint2]
  have hsub_eq : (fun w ↦ (regKernel μ P h x w : ℂ) * heatOp μ P t₀ f w -
      (regKernel μ P h x w : ℂ) * heatOp μ P t₀ f x) =
      fun w ↦ (regKernel μ P h x w : ℂ) * (heatOp μ P t₀ f w - heatOp μ P t₀ f x) := by
    ext w; ring
  rw [hsub_eq]
  have hnear : ∫⁻ w in ball x (Real.sqrt t₀),
      ‖(regKernel μ P h x w : ℂ) * (heatOp μ P t₀ f w - heatOp μ P t₀ f x)‖ₑ ∂μ ≤
      ENNReal.ofReal (A₁ * (Real.sqrt h) ^ γ) := by
    set K₁ : ℝ := C_h * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ * L1 *
        ((Real.sqrt h) ^ γ / (Real.sqrt t₀) ^ γ)
    have hK₁ : 0 ≤ K₁ := by positivity
    have hpt_near : ∀ w ∈ ball x (Real.sqrt t₀),
        ‖heatOp μ P t₀ f w - heatOp μ P t₀ f x‖ ≤
          C_h * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ * (dist x w / Real.sqrt t₀) ^ γ * L1 :=
      fun w hw ↦ by
        rw [heatOp_eq_regKernel hSymm hCK ht₀ f w, heatOp_eq_regKernel hSymm hCK ht₀ f x,
          ← integral_sub (integrable_regKernel_mul hD hUG hSymm hMeas hBall ht₀ hf w)
            (integrable_regKernel_mul hD hUG hSymm hMeas hBall ht₀ hf x)]
        have hsub2 : (fun y ↦ (regKernel μ P t₀ w y : ℂ) * f y -
            (regKernel μ P t₀ x y : ℂ) * f y) =
            fun y ↦ ((regKernel μ P t₀ w y - regKernel μ P t₀ x y : ℝ) : ℂ) * f y := by
          ext y; push_cast; ring
        rw [hsub2]
        calc ‖∫ y, ((regKernel μ P t₀ w y - regKernel μ P t₀ x y : ℝ) : ℂ) * f y ∂μ‖
          _ ≤ ∫ y, ‖((regKernel μ P t₀ w y - regKernel μ P t₀ x y : ℝ) : ℂ) * f y‖ ∂μ :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ y, (C_h * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ *
                (dist x w / Real.sqrt t₀) ^ γ) * ‖f y‖ ∂μ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (hf.norm.const_mul _) (.of_forall fun y ↦ ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            have hh1 := hhold t₀ ht₀ x w y (by rw [dist_comm]; exact (mem_ball.mp hw).le)
            have hexp : Real.exp (-(dist x y) ^ 2 / (c_h * t₀)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
            have hnn : 0 ≤ C_h * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ *
                (dist x w / Real.sqrt t₀) ^ γ := by positivity
            exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
          _ = C_h * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ *
                (dist x w / Real.sqrt t₀) ^ γ * L1 := integral_const_mul _ _
    calc ∫⁻ w in ball x (Real.sqrt t₀),
          ‖(regKernel μ P h x w : ℂ) * (heatOp μ P t₀ f w - heatOp μ P t₀ f x)‖ₑ ∂μ
      _ ≤ ∫⁻ w in ball x (Real.sqrt t₀), ENNReal.ofReal K₁ *
            ENNReal.ofReal (|regKernel μ P h x w| * (1 + dist x w / Real.sqrt h) ^ γ) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
        rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hK₁]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_eq : (dist x w / Real.sqrt t₀) ^ γ =
            ((Real.sqrt h) ^ γ / (Real.sqrt t₀) ^ γ) * (dist x w / Real.sqrt h) ^ γ := by
          rw [Real.div_rpow dist_nonneg hrt₀.le, Real.div_rpow dist_nonneg hrh.le]
          field_simp [(Real.rpow_pos_of_pos hrh γ).ne', (Real.rpow_pos_of_pos hrt₀ γ).ne']
        have hpow_le : (dist x w / Real.sqrt h) ^ γ ≤ (1 + dist x w / Real.sqrt h) ^ γ :=
          Real.rpow_le_rpow (div_nonneg dist_nonneg hrh.le) (by linarith) hγ.le
        calc |regKernel μ P h x w| * ‖heatOp μ P t₀ f w - heatOp μ P t₀ f x‖
          _ ≤ |regKernel μ P h x w| *
                (C_h * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ *
                  (dist x w / Real.sqrt t₀) ^ γ * L1) :=
            mul_le_mul_of_nonneg_left (hpt_near w hw) (abs_nonneg _)
          _ = K₁ * (|regKernel μ P h x w| * (dist x w / Real.sqrt h) ^ γ) := by
            rw [hpow_eq]; dsimp [K₁]; ring
          _ ≤ K₁ * (|regKernel μ P h x w| * (1 + dist x w / Real.sqrt h) ^ γ) := by gcongr
      _ ≤ ENNReal.ofReal K₁ *
            ∫⁻ w, ENNReal.ofReal (|regKernel μ P h x w| *
              (1 + dist x w / Real.sqrt h) ^ γ) ∂μ :=
        (setLIntegral_le_lintegral _ _).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal K₁ * ENNReal.ofReal C_mγ := by gcongr; exact hmomγ h hh x
      _ = ENNReal.ofReal (A₁ * (Real.sqrt h) ^ γ) := by
        rw [← ENNReal.ofReal_mul hK₁]; congr 1; dsimp [K₁, A₁]; ring
  have hfar : ∫⁻ w in (ball x (Real.sqrt t₀))ᶜ,
      ‖(regKernel μ P h x w : ℂ) * (heatOp μ P t₀ f w - heatOp μ P t₀ f x)‖ₑ ∂μ ≤
      ENNReal.ofReal (A₂ * Real.exp (-t₀ / (8 * c₂ * h))) := by
    have hpt_far : ∀ w : Y,
        ‖heatOp μ P t₀ f w - heatOp μ P t₀ f x‖ ≤
          2 * C_r * C_d * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ *
            (1 + dist x w / Real.sqrt h) ^ d * L1 := fun w ↦ by
      have hbw : ∀ u : Y, ‖heatOp μ P t₀ f u‖ ≤
          C_r * (μ (ball u (Real.sqrt t₀))).toReal⁻¹ * L1 := fun u ↦ by
        rw [heatOp_eq_regKernel hSymm hCK ht₀ f u]
        calc ‖∫ y, (regKernel μ P t₀ u y : ℂ) * f y ∂μ‖
          _ ≤ ∫ y, ‖(regKernel μ P t₀ u y : ℂ) * f y‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ y, (C_r * (μ (ball u (Real.sqrt t₀))).toReal⁻¹) * ‖f y‖ ∂μ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (hf.norm.const_mul _) (.of_forall fun y ↦ ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 := hreg t₀ ht₀ u y
            have hexp : Real.exp (-(dist u y) ^ 2 / (4 * c₂ * t₀)) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (by rw [neg_div]; exact neg_nonpos.mpr (by have := hUG.2.1; positivity))
            have hnn : 0 ≤ C_r * (μ (ball u (Real.sqrt t₀))).toReal⁻¹ :=
              mul_nonneg hC_r.le (inv_nonneg.mpr ENNReal.toReal_nonneg)
            exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
          _ = C_r * (μ (ball u (Real.sqrt t₀))).toReal⁻¹ * L1 := integral_const_mul _ _
      have hinv := hD.inv_toReal_ball_le_mul x w hrt₀
      have hle_r : Real.sqrt h ≤ Real.sqrt t₀ := Real.sqrt_le_sqrt hle
      have hmono_d : (1 + dist x w / Real.sqrt t₀) ^ d ≤ (1 + dist x w / Real.sqrt h) ^ d :=
        Real.rpow_le_rpow (by positivity)
          (add_le_add_right (div_le_div_of_nonneg_left dist_nonneg hrh hle_r) 1) hD.dim_pos.le
      have h1d : (1 : ℝ) ≤ C_d * (1 + dist x w / Real.sqrt h) ^ d := by
        have hself := hD.inv_toReal_ball_le_mul x x hrt₀
        simp only [dist_self, zero_div, add_zero, Real.one_rpow, mul_one] at hself
        have hCd1 : 1 ≤ C_d := (mul_le_mul_iff_left₀ (inv_pos.mpr hbx)).mp (by simpa using hself)
        have hge1 : 1 ≤ (1 + dist x w / Real.sqrt h) ^ d :=
          Real.one_le_rpow (by linarith [div_nonneg (dist_nonneg (x := x) (y := w)) hrh.le])
            hD.dim_pos.le
        nlinarith
      calc ‖heatOp μ P t₀ f w - heatOp μ P t₀ f x‖
        _ ≤ ‖heatOp μ P t₀ f w‖ + ‖heatOp μ P t₀ f x‖ := norm_sub_le _ _
        _ ≤ C_r * (μ (ball w (Real.sqrt t₀))).toReal⁻¹ * L1 +
              C_r * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ * L1 := add_le_add (hbw w) (hbw x)
        _ ≤ C_r * (C_d * (1 + dist x w / Real.sqrt h) ^ d *
              (μ (ball x (Real.sqrt t₀))).toReal⁻¹) * L1 +
              C_r * (C_d * (1 + dist x w / Real.sqrt h) ^ d *
                (μ (ball x (Real.sqrt t₀))).toReal⁻¹) * L1 := by
          gcongr
          · exact hinv.trans (by have := hD.const_pos.le; gcongr)
          · nlinarith [inv_pos.mpr hbx]
        _ = 2 * C_r * C_d * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ *
              (1 + dist x w / Real.sqrt h) ^ d * L1 := by ring
    set K₂ : ℝ := 2 * C_r * C_d * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ * L1 *
        (C_r * (μ (ball x (Real.sqrt h))).toReal⁻¹ * Real.exp (-t₀ / (8 * c₂ * h)))
    have hK₂ : 0 ≤ K₂ := by have := hD.const_pos.le; positivity
    have hvol_h : μ (ball x (Real.sqrt h)) = ENNReal.ofReal (μ (ball x (Real.sqrt h))).toReal :=
      (ENNReal.ofReal_toReal (hBall x _ hrh).2.ne).symm
    calc ∫⁻ w in (ball x (Real.sqrt t₀))ᶜ,
          ‖(regKernel μ P h x w : ℂ) * (heatOp μ P t₀ f w - heatOp μ P t₀ f x)‖ₑ ∂μ
      _ ≤ ∫⁻ w in (ball x (Real.sqrt t₀))ᶜ, ENNReal.ofReal K₂ *
            ENNReal.ofReal ((1 + dist x w / Real.sqrt h) ^ d *
              Real.exp (-(dist x w) ^ 2 / (8 * c₂ * (Real.sqrt h) ^ 2))) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball.compl fun w hw ↦ ?_
        rw [mem_compl_iff, mem_ball, not_lt, dist_comm] at hw
        rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hK₂]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp_s : Real.exp (-(dist x w) ^ 2 / (4 * c₂ * h)) ≤
            Real.exp (-t₀ / (8 * c₂ * h)) *
              Real.exp (-(dist x w) ^ 2 / (8 * c₂ * (Real.sqrt h) ^ 2)) := by
          rw [← Real.exp_add, Real.sq_sqrt hh.le]
          refine Real.exp_le_exp.mpr ?_
          have hsq : t₀ ≤ (dist x w) ^ 2 := by
            have := pow_le_pow_left₀ hrt₀.le hw 2; rwa [Real.sq_sqrt ht₀.le] at this
          have hc2 : 0 < c₂ := hUG.2.1
          rw [show -(dist x w) ^ 2 / (4 * c₂ * h) =
            -(dist x w) ^ 2 / (8 * c₂ * h) + -(dist x w) ^ 2 / (8 * c₂ * h) by
              field_simp [hc2.ne', hh.ne']; ring]
          have hneg : -(dist x w) ^ 2 / (8 * c₂ * h) ≤ -t₀ / (8 * c₂ * h) := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right hsq (by positivity)
          linarith
        have h1 := (hreg h hh x w).trans (mul_le_mul_of_nonneg_left hexp_s (by positivity))
        calc |regKernel μ P h x w| * ‖heatOp μ P t₀ f w - heatOp μ P t₀ f x‖
          _ ≤ (C_r * (μ (ball x (Real.sqrt h))).toReal⁻¹ *
                (Real.exp (-t₀ / (8 * c₂ * h)) *
                  Real.exp (-(dist x w) ^ 2 / (8 * c₂ * (Real.sqrt h) ^ 2)))) *
                (2 * C_r * C_d * (μ (ball x (Real.sqrt t₀))).toReal⁻¹ *
                  (1 + dist x w / Real.sqrt h) ^ d * L1) :=
            mul_le_mul h1 (hpt_far w) (norm_nonneg _) (by positivity)
          _ = K₂ * ((1 + dist x w / Real.sqrt h) ^ d *
                Real.exp (-(dist x w) ^ 2 / (8 * c₂ * (Real.sqrt h) ^ 2))) := by
            dsimp [K₂]; ring
      _ ≤ ENNReal.ofReal K₂ *
            ∫⁻ w, ENNReal.ofReal ((1 + dist x w / Real.sqrt h) ^ d *
              Real.exp (-(dist x w) ^ 2 / (8 * c₂ * (Real.sqrt h) ^ 2))) ∂μ :=
        (setLIntegral_le_lintegral _ _).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal K₂ * (ENNReal.ofReal C_md * μ (ball x (Real.sqrt h))) := by
        gcongr; exact htaild x hrh
      _ = ENNReal.ofReal (A₂ * Real.exp (-t₀ / (8 * c₂ * h))) := by
        rw [hvol_h, ← mul_assoc, ← ENNReal.ofReal_mul hK₂, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [K₂, A₂]; field_simp [hbh.ne']
  have hlin_total : ∫⁻ w, ‖(regKernel μ P h x w : ℂ) *
      (heatOp μ P t₀ f w - heatOp μ P t₀ f x)‖ₑ ∂μ ≤
      ENNReal.ofReal (A₁ * (Real.sqrt h) ^ γ + A₂ * Real.exp (-t₀ / (8 * c₂ * h))) := by
    rw [← lintegral_add_compl _ measurableSet_ball]
    exact (add_le_add hnear hfar).trans_eq
      (ENNReal.ofReal_add (by positivity) (by have := hD.const_pos.le; positivity)).symm
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((eNorm_integral_le_lintegral_eNorm _).trans hlin_total)
  rwa [toReal_eNorm, ENNReal.toReal_ofReal (by have := hD.const_pos.le; positivity)] at htr

/-- Right-continuity of `t ↦ heatOp μ P t f x` on `(0, ∞)` for a Markov kernel and `f ∈ L¹(μ)`. -/
theorem continuousWithinAt_Ioi_heatOp_of_markov {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1)
    {f : Y → ℂ} (hf : Integrable f μ) (x : Y) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousWithinAt (fun t ↦ heatOp μ P t f x) (Ioi t₀) t₀ := by
  obtain ⟨γ, A₁, A₂, hγ, _, _, hdiff_le⟩ :=
    norm_heatOp_add_sub_le hD hUG hLG hSymm hMeas hCK hBall hMarkov hf x ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t ↦ A₁ * (Real.sqrt (t - t₀)) ^ γ +
      A₂ * Real.exp (-t₀ / (8 * c₂ * (t - t₀)))) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show t₀ < t₀ + t₀ by linarith))] with t ht1 ht2
    have hh : 0 < t - t₀ := sub_pos.mpr (mem_Ioi.mp ht1)
    have hle : t - t₀ ≤ t₀ := by have := mem_Iio.mp ht2; linarith
    simpa only [Real.norm_eq_abs, abs_norm, add_sub_cancel] using hdiff_le (t - t₀) hh hle
  · have hsub_ten : Tendsto (fun t ↦ t - t₀) (𝓝[>] t₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 (t₀ - t₀)) :=
          (continuous_id.sub continuous_const).continuousAt.tendsto
        rw [sub_self] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr (mem_Ioi.mp ht)
    have h1 : Tendsto (fun h : ℝ ↦ A₁ * (Real.sqrt h) ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto
        rw [Real.sqrt_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hr : Tendsto (fun h : ℝ ↦ (Real.sqrt h) ^ γ) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun u : ℝ ↦ u ^ γ) (𝓝 0) (𝓝 ((0 : ℝ) ^ γ)) :=
          (Real.continuous_rpow_const hγ.le).continuousAt.tendsto
        rw [Real.zero_rpow hγ.ne'] at h0
        exact h0.comp hs
      simpa only [mul_zero] using hr.const_mul A₁
    have h2 : Tendsto (fun h : ℝ ↦ A₂ * Real.exp (-t₀ / (8 * c₂ * h))) (𝓝[>] 0) (𝓝 0) := by
      have hc2 : 0 < c₂ := hUG.2.1
      have hdiv : Tendsto (fun h : ℝ ↦ t₀ / (8 * c₂) * h⁻¹) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
      have hneg : Tendsto (fun h : ℝ ↦ -t₀ / (8 * c₂ * h)) (𝓝[>] 0) atBot := by
        have heq : (fun h : ℝ ↦ -t₀ / (8 * c₂ * h)) = fun h ↦ -(t₀ / (8 * c₂) * h⁻¹) := by
          ext h; field_simp [hc2.ne']
        rw [heq]
        exact tendsto_neg_atTop_atBot.comp hdiv
      have hexp : Tendsto (fun h : ℝ ↦ Real.exp (-t₀ / (8 * c₂ * h))) (𝓝[>] 0) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa only [mul_zero] using hexp.const_mul A₂
    have hsum : Tendsto (fun h : ℝ ↦ A₁ * (Real.sqrt h) ^ γ + A₂ * Real.exp (-t₀ / (8 * c₂ * h)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact hsum.comp hsub_ten

/-- Rational-time reduction of `heatMaximalOp` for a Markov kernel and `f ∈ L¹(μ)`. -/
theorem heatMaximalOp_eq_iSup_rat_of_markov {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1)
    {f : Y → ℂ} (hf : Integrable f μ) (x : Y) :
    heatMaximalOp μ P f x = ⨆ q : {q : ℚ // 0 < q}, ‖heatOp μ P (q.val : ℝ) f x‖ₑ := by
  refine le_antisymm (heatMaximalOp_le fun t ht ↦ ?_)
    (iSup_le fun q ↦ le_heatMaximalOp μ P f x (Rat.cast_pos.mpr q.property))
  set S : ℝ≥0∞ := ⨆ q : {q : ℚ // 0 < q}, ‖heatOp μ P (q.val : ℝ) f x‖ₑ
  by_contra! hlt
  have hcont := continuousWithinAt_Ioi_heatOp_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
    hf x ht
  have hten : Tendsto (fun s ↦ ‖heatOp μ P s f x‖ₑ) (𝓝[>] t) (𝓝 ‖heatOp μ P t f x‖ₑ) :=
    continuous_eNorm.continuousAt.tendsto.comp hcont
  have hev := hten.eventually (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hmem⟩ := hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  have hq_pos : 0 < q := Rat.cast_pos.mp (ht.trans hq1)
  have hdist : dist (q : ℝ) t < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith
  have hgt : S < ‖heatOp μ P (q : ℝ) f x‖ₑ := hmem hdist hq1
  exact hgt.not_ge (le_iSup (fun r : {r : ℚ // 0 < r} ↦ ‖heatOp μ P (r.val : ℝ) f x‖ₑ) ⟨q, hq_pos⟩)

/-- Almost-everywhere measurability of `heatMaximalOp μ P f` for a Markov kernel and `f ∈ L¹(μ)`. -/
theorem aemeasurable_heatMaximalOp_of_markov {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1)
    {f : Y → ℂ} (hf : Integrable f μ) :
    AEMeasurable (heatMaximalOp μ P f) μ := by
  have heq : heatMaximalOp μ P f =
      fun x ↦ ⨆ q : {q : ℚ // 0 < q}, ‖heatOp μ P (q.val : ℝ) f x‖ₑ :=
    funext fun x ↦ heatMaximalOp_eq_iSup_rat_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
      hf x
  rw [heq]
  refine AEMeasurable.iSup fun q ↦ ?_
  exact (integrable_heatOp hD hUG hSymm hMeas hBall
    (Rat.cast_pos.mpr q.property) hf).aestronglyMeasurable.eNorm

end HeatOpProps

end MeasureTheory
