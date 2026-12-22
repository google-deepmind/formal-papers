module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Right-Half-Plane Hardy Class and Shifted-Slice Boundedness

This module defines the right-half-plane Hardy class `Complex.IsRightHalfPlaneHardy` on open
right half-planes `{s : ℂ | σ₀ < s.re}` and proves its structural closure properties, uniform
boundedness on shifted right half-planes, and nontrivial positive/negative witnesses:

1. **Right-half-plane Hardy class (`Complex.IsRightHalfPlaneHardy`)**:
   pairs `(F, f)` where `F` is analytic on `{s : ℂ | σ₀ < s.re}` and `f : ℝ → ℂ` is its locally
   `L²`-convergent vertical boundary limit with uniform unit-interval `L²` bounds across
   `[0, ∞) × ℝ`, together with a.e. boundary congruence (`congr_ae`), vertical translation
   (`comp_add_mul_I`), and right-abscissa shift (`shift_right`).
2. **Uniform boundedness on shifted half-planes (`exists_norm_le_on_re_ge`)**:
   mean value property on circles plus polar area integration on disks inside `{s : ℂ | σ₀ < s.re}`
   gives a uniform supremum bound on every closed shifted half-plane `{s : ℂ | σ₀ + ε ≤ s.re}`
   (`ε > 0`).
3. **`[Nontrivial]` witnesses**:
   `Complex.isRightHalfPlaneHardy_exp_neg_sub` (the decaying exponential `s ↦ exp (-(s - σ₀))`)
   and `Complex.not_isRightHalfPlaneHardy_sub` (the unbounded linear map `s ↦ s - σ₀`).

## Main declarations

* `Complex.IsRightHalfPlaneHardy`, `Complex.isRightHalfPlaneHardy_def`,
  `Complex.isRightHalfPlaneHardy_iff`: right-half-plane Hardy class and unfolding API.
* `Complex.IsRightHalfPlaneHardy.congr_ae`, `Complex.IsRightHalfPlaneHardy.comp_add_mul_I`,
  `Complex.IsRightHalfPlaneHardy.shift_right`: boundary congruence, vertical shift, and
  right-abscissa shift closure.
* `Complex.IsRightHalfPlaneHardy.exists_norm_le_on_re_ge`: uniform boundedness on every shifted
  half-plane `{s : ℂ | σ₀ + ε ≤ s.re}` (`ε > 0`).
* `Complex.isRightHalfPlaneHardy_exp_neg_sub`, `Complex.not_isRightHalfPlaneHardy_sub`:
  `[Nontrivial]` positive and negative witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

section RightHalfPlaneHardy

/-- A pair `(F, f)` belongs to the **right-half-plane Hardy class** at abscissa `σ₀` if:
1. `F` is analytic on the open right half-plane `{s : ℂ | σ₀ < s.re}`;
2. `f` is almost everywhere strongly measurable with respect to Lebesgue measure on `ℝ`;
3. on every compact interval `[a, b]`, the vertical slices `t ↦ F (σ₀ + ε + t * I)` converge to `f`
   in `L²([a, b])` as `ε → 0⁺`; and
4. there exists `C₀ ≥ 0` uniformly bounding the unit-interval `L²` integrals of `f` and of all
   shifted vertical slices `t ↦ F (σ₀ + ε + t * I)` (`ε > 0`). -/
def IsRightHalfPlaneHardy (F : ℂ → ℂ) (f : ℝ → ℂ) (σ₀ : ℝ) : Prop :=
  AnalyticOnNhd ℂ F {s : ℂ | σ₀ < s.re} ∧
    AEStronglyMeasurable f volume ∧
    (∀ a b : ℝ, a ≤ b →
      Tendsto (fun ε : ℝ ↦ ∫ t in a..b, ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
        (𝓝[>] 0) (𝓝 0)) ∧
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ a : ℝ, IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc a (a + 1)) volume ∧
        ∫ t in a..(a + 1), ‖f t‖ ^ 2 ≤ C₀) ∧
      ∀ ε : ℝ, 0 < ε → ∀ a : ℝ,
        ∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2 ≤ C₀

/-- Definitional expansion of `Complex.IsRightHalfPlaneHardy`. -/
theorem isRightHalfPlaneHardy_def (F : ℂ → ℂ) (f : ℝ → ℂ) (σ₀ : ℝ) :
    IsRightHalfPlaneHardy F f σ₀ =
      (AnalyticOnNhd ℂ F {s : ℂ | σ₀ < s.re} ∧
        AEStronglyMeasurable f volume ∧
        (∀ a b : ℝ, a ≤ b →
          Tendsto (fun ε : ℝ ↦ ∫ t in a..b, ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
            (𝓝[>] 0) (𝓝 0)) ∧
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧
          (∀ a : ℝ, IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc a (a + 1)) volume ∧
            ∫ t in a..(a + 1), ‖f t‖ ^ 2 ≤ C₀) ∧
          ∀ ε : ℝ, 0 < ε → ∀ a : ℝ,
            ∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2 ≤ C₀) := by
  rw [IsRightHalfPlaneHardy]

@[simp, grind =]
theorem isRightHalfPlaneHardy_iff {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ} :
    IsRightHalfPlaneHardy F f σ₀ ↔
      AnalyticOnNhd ℂ F {s : ℂ | σ₀ < s.re} ∧
        AEStronglyMeasurable f volume ∧
        (∀ a b : ℝ, a ≤ b →
          Tendsto (fun ε : ℝ ↦ ∫ t in a..b, ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
            (𝓝[>] 0) (𝓝 0)) ∧
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧
          (∀ a : ℝ, IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc a (a + 1)) volume ∧
            ∫ t in a..(a + 1), ‖f t‖ ^ 2 ≤ C₀) ∧
          ∀ ε : ℝ, 0 < ε → ∀ a : ℝ,
            ∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2 ≤ C₀ := by
  rw [IsRightHalfPlaneHardy]

/-! #### Closure & Shift Properties -/

namespace IsRightHalfPlaneHardy

theorem analyticOnNhd {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ} (h : IsRightHalfPlaneHardy F f σ₀) :
    AnalyticOnNhd ℂ F {s : ℂ | σ₀ < s.re} :=
  h.1

theorem differentiableOn {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ} (h : IsRightHalfPlaneHardy F f σ₀) :
    DifferentiableOn ℂ F {s : ℂ | σ₀ < s.re} :=
  h.1.differentiableOn

theorem aestronglyMeasurable {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ} (h : IsRightHalfPlaneHardy F f σ₀) :
    AEStronglyMeasurable f volume :=
  h.2.1

theorem tendsto_intervalIntegral_norm_sub_sq {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ}
    (h : IsRightHalfPlaneHardy F f σ₀) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun ε : ℝ ↦ ∫ t in a..b, ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  h.2.2.1 a b hab

theorem exists_unit_interval_bound {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ}
    (h : IsRightHalfPlaneHardy F f σ₀) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ a : ℝ, IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc a (a + 1)) volume ∧
        ∫ t in a..(a + 1), ‖f t‖ ^ 2 ≤ C₀) ∧
      ∀ ε : ℝ, 0 < ε → ∀ a : ℝ,
        ∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2 ≤ C₀ :=
  h.2.2.2

/-- A boundary function `f` a.e. equal to the boundary function of a right-half-plane Hardy pair
forms a right-half-plane Hardy pair with the same `F`. -/
theorem congr_ae {F : ℂ → ℂ} {f g : ℝ → ℂ} {σ₀ : ℝ} (h : IsRightHalfPlaneHardy F f σ₀)
    (hfg : f =ᵐ[volume] g) :
    IsRightHalfPlaneHardy F g σ₀ := by
  obtain ⟨C₀, hC₀, hf_step, hF_step⟩ := h.exists_unit_interval_bound
  refine ⟨h.analyticOnNhd, h.aestronglyMeasurable.congr hfg, fun a b hab ↦ ?_,
    C₀, hC₀, fun a ↦ ?_, hF_step⟩
  · refine (h.tendsto_intervalIntegral_norm_sub_sq hab).congr fun ε ↦ ?_
    refine intervalIntegral.integral_congr_ae (hfg.mono fun t ht _ ↦ ?_)
    rw [ht]
  · refine ⟨(hf_step a).1.congr_fun_ae (hfg.restrict.mono fun t ht ↦ by dsimp only; rw [ht]), ?_⟩
    have heq : (∫ t in a..(a + 1), ‖g t‖ ^ 2) = ∫ t in a..(a + 1), ‖f t‖ ^ 2 :=
      intervalIntegral.integral_congr_ae (hfg.mono fun t ht _ ↦ by rw [ht])
    rw [heq]
    exact (hf_step a).2

/-- Vertical translation `s ↦ F (s + i y₀)` preserves `IsRightHalfPlaneHardy`. -/
theorem comp_add_mul_I {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ}
    (h : IsRightHalfPlaneHardy F f σ₀) (y₀ : ℝ) :
    IsRightHalfPlaneHardy (fun s ↦ F (s + (y₀ : ℂ) * I)) (fun t ↦ f (t + y₀)) σ₀ := by
  obtain ⟨C₀, hC₀, hf_step, hF_step⟩ := h.exists_unit_interval_bound
  refine ⟨?_, ?_, ?_, C₀, hC₀, ?_, ?_⟩
  · intro s hs
    have hs' : σ₀ < (s + (y₀ : ℂ) * I).re := by
      simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact hs
    exact AnalyticAt.comp (h.analyticOnNhd _ hs')
      (analyticAt_id.add (analyticAt_const (𝕜 := ℂ) (x := s) (v := (y₀ : ℂ) * I)))
  · exact h.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume y₀).quasiMeasurePreserving
  · intro a b hab
    have hlim := h.tendsto_intervalIntegral_norm_sub_sq (a := a + y₀) (b := b + y₀) (by linarith)
    refine hlim.congr fun ε ↦ ?_
    rw [← intervalIntegral.integral_comp_add_right
      (fun u ↦ ‖F ((σ₀ + ε : ℝ) + (u : ℂ) * I) - f u‖ ^ 2) y₀]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have harg : ((σ₀ + ε : ℝ) : ℂ) + ((t + y₀ : ℝ) : ℂ) * I =
        ((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I + (y₀ : ℂ) * I := by
      push_cast
      ring
    simp only [harg]
  · intro a
    have hmp := measurePreserving_add_right (volume : Measure ℝ) y₀
    have hemb : MeasurableEmbedding (fun t : ℝ ↦ t + y₀) := measurableEmbedding_addRight y₀
    have hint : IntegrableOn (fun t ↦ ‖f (t + y₀)‖ ^ 2) (Set.Icc a (a + 1)) volume := by
      have hpre : (fun t : ℝ ↦ t + y₀) ⁻¹' Set.Icc (a + y₀) (a + y₀ + 1) = Set.Icc a (a + 1) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Icc]
        constructor <;> intro ht <;> constructor <;> linarith
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).mpr (hf_step (a + y₀)).1
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_comp_add_right (fun u ↦ ‖f u‖ ^ 2) y₀,
      show a + 1 + y₀ = a + y₀ + 1 by ring]
    exact (hf_step (a + y₀)).2
  · intro ε hε a
    have hrew : (∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I + (y₀ : ℂ) * I)‖ ^ 2) =
        ∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + ((t + y₀ : ℝ) : ℂ) * I)‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : ((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I + (y₀ : ℂ) * I =
          ((σ₀ + ε : ℝ) : ℂ) + ((t + y₀ : ℝ) : ℂ) * I := by
        push_cast
        ring
      simp only [harg]
    rw [hrew, intervalIntegral.integral_comp_add_right
      (fun u ↦ ‖F ((σ₀ + ε : ℝ) + (u : ℂ) * I)‖ ^ 2) y₀,
      show a + 1 + y₀ = a + y₀ + 1 by ring]
    exact hF_step ε hε (a + y₀)

/-- Shifting to a strictly larger abscissa `σ₁ > σ₀` gives a right-half-plane Hardy pair with
smooth analytic boundary trace `t ↦ F (σ₁ + t * I)`. -/
theorem shift_right {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ σ₁ : ℝ}
    (h : IsRightHalfPlaneHardy F f σ₀) (hσ : σ₀ < σ₁) :
    IsRightHalfPlaneHardy F (fun t ↦ F ((σ₁ : ℂ) + (t : ℂ) * I)) σ₁ := by
  obtain ⟨C₀, hC₀, -, hF_step⟩ := h.exists_unit_interval_bound
  have hcont_f : Continuous (fun t : ℝ ↦ F ((σ₁ : ℂ) + (t : ℂ) * I)) := by
    refine h.analyticOnNhd.continuousOn.comp_continuous (by fun_prop) fun t ↦ ?_
    simp [hσ]
  refine ⟨h.analyticOnNhd.mono fun s hs ↦ hσ.trans hs, hcont_f.aestronglyMeasurable, ?_,
    C₀, hC₀, ?_, ?_⟩
  · intro a b hab
    have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦
        ‖F ((σ₁ + p.1 : ℝ) + (p.2 : ℂ) * I) - F ((σ₁ : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
        (Set.Icc 0 1 ×ˢ Set.Icc a b) := by
      have hcontF : ContinuousOn (fun p : ℝ × ℝ ↦ F ((σ₁ + p.1 : ℝ) + (p.2 : ℂ) * I))
          (Set.Icc 0 1 ×ˢ Set.Icc a b) := by
        refine h.analyticOnNhd.continuousOn.comp (by fun_prop) fun p hp ↦ ?_
        change σ₀ < (((σ₁ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I).re
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        linarith [hp.1.1]
      exact (hcontF.sub (hcont_f.comp continuous_snd).continuousOn).norm.pow 2
    -- Uniform continuity on `[0, 1] × [a, b]` gives convergence of the interval integral to `0`
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    by_cases hab_eq : a = b
    · subst hab_eq
      refine ⟨1, one_pos, fun ε _ _ ↦ ?_⟩
      simp [hδ]
    · have hab_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hab_eq)
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨η, hη_pos, hη⟩ := huc (δ / (2 * (b - a))) (by positivity)
      refine ⟨min η 1, lt_min hη_pos one_pos, fun ε hε_pos hε_lt ↦ ?_⟩
      have hε0 : 0 < ε := hε_pos
      rw [Real.dist_0_eq_abs, abs_of_pos hε0] at hε_lt
      have hε1 : ε ≤ 1 := hε_lt.le.trans (min_le_right _ _)
      have hεη : ε < η := hε_lt.trans_le (min_le_left _ _)
      have hint_ε : IntervalIntegrable
          (fun t ↦ ‖F ((σ₁ + ε : ℝ) + (t : ℂ) * I) - F ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2)
          volume a b := by
        refine Continuous.intervalIntegrable ?_ a b
        have hc1 : Continuous (fun t : ℝ ↦ F ((σ₁ + ε : ℝ) + (t : ℂ) * I)) := by
          refine h.analyticOnNhd.continuousOn.comp_continuous (by fun_prop) fun t ↦ ?_
          change σ₀ < (((σ₁ + ε : ℝ) : ℂ) + (t : ℂ) * I).re
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          linarith
        exact (hc1.sub hcont_f).norm.pow 2
      have hle : ∫ t in a..b, ‖F ((σ₁ + ε : ℝ) + (t : ℂ) * I) - F ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          ∫ _ in a..b, (δ / (2 * (b - a))) := by
        refine intervalIntegral.integral_mono_on hab hint_ε intervalIntegrable_const fun t ht ↦ ?_
        have hd := hη (ε, t) ⟨⟨hε0.le, hε1⟩, ht⟩ (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩
          (by simp [Prod.dist_eq, abs_of_pos hε0, hεη, hη_pos])
        simp only [add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Real.dist_0_eq_abs] at hd
        exact (le_abs_self _).trans hd.le
      have hnonneg : 0 ≤ ∫ t in a..b,
          ‖F ((σ₁ + ε : ℝ) + (t : ℂ) * I) - F ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
      rw [Real.dist_0_eq_abs, abs_of_nonneg hnonneg]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hval : (b - a) * (δ / (2 * (b - a))) = δ / 2 := by field_simp [hab_pos.ne']
      linarith
  · intro a
    refine ⟨(hcont_f.norm.pow 2).continuousOn.integrableOn_Icc, ?_⟩
    have hstep := hF_step (σ₁ - σ₀) (sub_pos.mpr hσ) a
    simpa only [add_sub_cancel] using hstep
  · intro ε hε a
    have hstep := hF_step ((σ₁ - σ₀) + ε) (by linarith) a
    refine (le_of_eq ?_).trans hstep
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have harg : ((σ₁ + ε : ℝ) : ℂ) + (t : ℂ) * I =
        ((σ₀ + (σ₁ - σ₀ + ε) : ℝ) : ℂ) + (t : ℂ) * I := by
      push_cast
      ring
    simp only [harg]

/-! #### Shifted-Slice Uniform Boundedness -/

/-- Jensen/Cauchy--Schwarz inequality on circles: `‖circleAverage g c r‖ ^ 2` is bounded by
`circleAverage (fun z ↦ ‖g z‖ ^ 2) c r` whenever `g` is continuous on the circle. -/
private lemma norm_circleAverage_sq_le_circleAverage_norm_sq {g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hg : ContinuousOn g (Metric.sphere c |r|)) :
    ‖Real.circleAverage g c r‖ ^ 2 ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) c r := by
  let a : ℝ := Real.circleAverage (fun z ↦ ‖g z‖) c r
  have ha_nonneg : 0 ≤ a := by
    dsimp only [a]
    rw [Real.circleAverage_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _)
  have h1 : ‖Real.circleAverage g c r‖ ≤ a := Real.norm_circleAverage_le_circleAverage_norm
  have hsq : ‖Real.circleAverage g c r‖ ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hsq.trans ?_
  have hc_norm : ContinuousOn (fun z ↦ ‖g z‖) (Metric.sphere c |r|) := hg.norm
  have hc_sq : ContinuousOn (fun z ↦ ‖g z‖ ^ 2) (Metric.sphere c |r|) := hc_norm.pow 2
  have hc_var : ContinuousOn (fun z ↦ (‖g z‖ - a) ^ 2) (Metric.sphere c |r|) :=
    (hc_norm.sub continuousOn_const).pow 2
  have hvar_nonneg : 0 ≤ Real.circleAverage (fun z ↦ (‖g z‖ - a) ^ 2) c r := by
    rw [Real.circleAverage_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  have hexpand : Real.circleAverage (fun z ↦ (‖g z‖ - a) ^ 2) c r =
      Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) c r - a ^ 2 := by
    have hfun : (fun z ↦ (‖g z‖ - a) ^ 2) =
        ((fun z ↦ ‖g z‖ ^ 2) + fun z ↦ -(2 * a) * ‖g z‖) + fun _ ↦ a ^ 2 := by
      funext z
      simp only [Pi.add_apply]
      ring
    have hint1 : CircleIntegrable (fun z ↦ ‖g z‖ ^ 2) c r := hc_sq.circleIntegrable'
    have hint2 : CircleIntegrable (fun z ↦ -(2 * a) * ‖g z‖) c r :=
      (continuousOn_const.mul hc_norm).circleIntegrable'
    have hint3 : CircleIntegrable (fun _ : ℂ ↦ a ^ 2) c r := circleIntegrable_const _ c r
    rw [hfun, Real.circleAverage_add (hint1.add hint2) hint3,
      Real.circleAverage_add hint1 hint2, Real.circleAverage_const]
    have hmul : Real.circleAverage (fun z ↦ -(2 * a) * ‖g z‖) c r = -(2 * a) * a := by
      simp only [Real.circleAverage_def, smul_eq_mul, a]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hmul]
    ring
  linarith

/-- Polar area bound via Tonelli's theorem: if `g` is analytic on a neighborhood of the square
`{z : ℂ | z.re ∈ [c.re - R, c.re + R] ∧ z.im ∈ [c.im - R, c.im + R]}` (`R > 0`), then
`π * R ^ 2 * ‖g c‖ ^ 2 ≤ ∫ x in Icc (c.re - R) (c.re + R), ∫ y in Icc (c.im - R) (c.im + R),
  ‖g ((x : ℂ) + (y : ℂ) * I)‖ ^ 2`. -/
private lemma pi_mul_sq_mul_norm_sq_le_iterated_integral {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g
      {z : ℂ | z.re ∈ Set.Icc (c.re - R) (c.re + R) ∧ z.im ∈ Set.Icc (c.im - R) (c.im + R)}) :
    π * R ^ 2 * ‖g c‖ ^ 2 ≤
      ∫ x in Set.Icc (c.re - R) (c.re + R),
        ∫ y in Set.Icc (c.im - R) (c.im + R), ‖g ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
  classical
  let Q : Set ℂ :=
    {z : ℂ | z.re ∈ Set.Icc (c.re - R) (c.re + R) ∧ z.im ∈ Set.Icc (c.im - R) (c.im + R)}
  have hQ_closed : IsClosed Q :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hcb_sub_Q : Metric.closedBall c R ⊆ Q := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre : |z.re - c.re| ≤ R := (Complex.abs_re_le_norm (z - c)).trans hz
    have him : |z.im - c.im| ≤ R := (Complex.abs_im_le_norm (z - c)).trans hz
    rw [abs_le] at hre him
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hg_cb : AnalyticOnNhd ℂ g (Metric.closedBall c R) := hg.mono hcb_sub_Q
  let h : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) R).indicator
    (Set.piecewise (Metric.closedBall (0 : ℂ) R)
      (fun w ↦ ENNReal.ofReal (‖g (c + w)‖ ^ 2)) 0)
  have hcont_cb : ContinuousOn (fun w ↦ ENNReal.ofReal (‖g (c + w)‖ ^ 2))
      (Metric.closedBall 0 R) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    refine ((hg_cb.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_).norm
      |>.pow 2)
    intro w hw
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hmeas_piece : Measurable (Set.piecewise (Metric.closedBall (0 : ℂ) R)
      (fun w ↦ ENNReal.ofReal (‖g (c + w)‖ ^ 2)) 0) :=
    hcont_cb.measurable_piecewise continuousOn_const isClosed_closedBall.measurableSet
  have hmeas_h : Measurable h := hmeas_piece.indicator measurableSet_ball
  have hh_apply : ∀ w ∈ Metric.ball (0 : ℂ) R, h w = ENNReal.ofReal (‖g (c + w)‖ ^ 2) := by
    intro w hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hw
    dsimp only [h]
    rw [Set.indicator_of_mem hw, Set.piecewise_eq_of_mem _ _ _ hw_cb]
  -- Polar coordinate representation of `∫⁻ w, h w`
  have hpolar := Complex.lintegral_comp_polarCoord_symm h
  have hmeas_polar : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 • h (Complex.polarCoord.symm p)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) :=
      ENNReal.measurable_ofReal.comp measurable_fst
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ h (Complex.polarCoord.symm p)) := by
      refine hmeas_h.comp ?_
      have hc : Continuous Complex.polarCoord.symm := by
        have : Complex.polarCoord.symm =
            fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) :=
          funext Complex.polarCoord_symm_apply
        rw [this]
        fun_prop
      exact hc.measurable
    exact hm1.smul hm2
  have htarget_eq : _root_.polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
  rw [htarget_eq, Measure.volume_eq_prod,
    setLIntegral_prod _ hmeas_polar.aemeasurable.restrict] at hpolar
  -- Lower bound on `∫⁻ r in Ioo 0 R, ∫⁻ θ in Ioo (-π) π, ...`
  have hinner : ∀ r ∈ Set.Ioo 0 R,
      ENNReal.ofReal (2 * π * r * ‖g c‖ ^ 2) ≤
        ∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ)) := by
    intro r ⟨hr0, hrR⟩
    have hsub_cb : Metric.closedBall c |r| ⊆ Metric.closedBall c R := by
      rw [abs_of_pos hr0]
      exact Metric.closedBall_subset_closedBall hrR.le
    have hmvp : Real.circleAverage g c r = g c :=
      ((hg_cb.mono hsub_cb).differentiableOn.mono closure_ball_subset_closedBall
        |>.diffContOnCl).circleAverage
    have hcs := norm_circleAverage_sq_le_circleAverage_norm_sq
      (hg_cb.continuousOn.mono (Metric.sphere_subset_closedBall.trans hsub_cb))
    rw [hmvp] at hcs
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖g (circleMap c r θ)‖ ^ 2) (2 * π) := by
      intro θ
      dsimp only
      rw [periodic_circleMap c r θ]
    have hshift : ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap c r θ)‖ ^ 2 =
        ∫ θ in (-π)..π, ‖g (circleMap c r θ)‖ ^ 2 := by
      have h1 := hper.intervalIntegral_add_eq 0 (-π)
      simpa [show (-π : ℝ) + 2 * π = π by ring] using h1
    have hcave : Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) c r =
        (2 * π)⁻¹ * ∫ θ in Set.Ioo (-π) π, ‖g (circleMap c r θ)‖ ^ 2 := by
      rw [Real.circleAverage_def, smul_eq_mul, hshift,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hcont_θ : Continuous (fun θ : ℝ ↦ r * ‖g (circleMap c r θ)‖ ^ 2) := by
      refine continuous_const.mul ?_
      refine ((hg_cb.continuousOn.comp_continuous (continuous_circleMap c r) fun θ ↦ ?_).norm).pow 2
      exact hsub_cb (Metric.sphere_subset_closedBall (circleMap_mem_sphere' c r θ))
    have hint_θ : IntegrableOn (fun θ : ℝ ↦ r * ‖g (circleMap c r θ)‖ ^ 2)
        (Set.Ioo (-π) π) volume :=
      hcont_θ.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hl_eq : ∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ)) =
        ENNReal.ofReal (∫ θ in Set.Ioo (-π) π, r * ‖g (circleMap c r θ)‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_θ
        (.of_forall fun θ ↦ mul_nonneg hr0.le (sq_nonneg _))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        exact hrR
      rw [smul_eq_mul, hh_apply _ hmem, ← ENNReal.ofReal_mul hr0.le]
      congr 3
      rw [Complex.polarCoord_symm_apply, circleMap]
      dsimp only
      congr 1
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hl_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul]
    rw [hcave] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * π * r)
    have hcancel : 2 * π * r * ((2 * π)⁻¹ * ∫ θ in Set.Ioo (-π) π, ‖g (circleMap c r θ)‖ ^ 2) =
        r * ∫ θ in Set.Ioo (-π) π, ‖g (circleMap c r θ)‖ ^ 2 := by
      field_simp [Real.pi_ne_zero]
    linarith
  -- Integrate `r` over `Ioo 0 R ⊆ Ioi 0`
  have houter_le : ENNReal.ofReal (π * R ^ 2 * ‖g c‖ ^ 2) ≤ ∫⁻ w, h w := by
    rw [← hpolar]
    have hmono1 : ∫⁻ r in Set.Ioo 0 R,
        ENNReal.ofReal (2 * π * r * ‖g c‖ ^ 2) ≤
        ∫⁻ r in Set.Ioo 0 R,
          ∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ)) :=
      setLIntegral_mono_ae (by measurability) (.of_forall fun r hr ↦ hinner r hr)
    have hmono2 : ∫⁻ r in Set.Ioo 0 R,
          (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ))) ≤
        ∫⁻ r in Set.Ioi 0,
          ∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ)) :=
      lintegral_mono_set Set.Ioo_subset_Ioi_self
    have hlhs : ∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (2 * π * r * ‖g c‖ ^ 2) =
        ENNReal.ofReal (π * R ^ 2 * ‖g c‖ ^ 2) := by
      have hint_lin : IntegrableOn (fun r : ℝ ↦ 2 * π * r * ‖g c‖ ^ 2) (Set.Ioo 0 R) volume :=
        ((continuous_const.mul continuous_id).mul continuous_const
          |>.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lin
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          have := hr.1; positivity)]
      congr 1
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
      have hrew : (fun r : ℝ ↦ 2 * π * r * ‖g c‖ ^ 2) =
          fun r : ℝ ↦ (2 * π * ‖g c‖ ^ 2) * r ^ 1 := by
        funext r; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow 1]
      norm_num
      ring
    exact hlhs ▸ hmono1.trans hmono2
  -- Bound `∫⁻ w, h w` by the box integral on `[c.re - R, c.re + R] × [c.im - R, c.im + R]`
  let box : Set (ℝ × ℝ) := Set.Icc (c.re - R) (c.re + R) ×ˢ Set.Icc (c.im - R) (c.im + R)
  let G : ℝ × ℝ → ℝ := fun p ↦ ‖g ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2
  have hcont_G : ContinuousOn G box := by
    refine ((hg.continuousOn.comp ?_ ?_).norm).pow 2
    · fun_prop
    · intro p hp
      change (((p.1 : ℂ) + (p.2 : ℂ) * I).re ∈ Set.Icc (c.re - R) (c.re + R) ∧
        ((p.1 : ℂ) + (p.2 : ℂ) * I).im ∈ Set.Icc (c.im - R) (c.im + R))
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      exact hp
  have hint_G : IntegrableOn G box volume :=
    hcont_G.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  -- Translate `w ↦ c + w` and pass to `ℝ × ℝ` via `Complex.volume_preserving_equiv_real_prod`
  let H : ℂ → ℝ≥0∞ := Set.indicator Q
    (Set.piecewise Q (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) 0)
  have hle_H : ∀ w : ℂ, h w ≤ H (c + w) := by
    intro w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) R
    · have hcw_cb : c + w ∈ Metric.closedBall c R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
        exact hw'.le
      have hcw_Q : c + w ∈ Q := hcb_sub_Q hcw_cb
      rw [hh_apply w hw]
      dsimp only [H]
      rw [Set.indicator_of_mem hcw_Q, Set.piecewise_eq_of_mem _ _ _ hcw_Q]
    · simp [h, Set.indicator_of_notMem hw]
  have hmeas_H : Measurable H := by
    have hcQ : ContinuousOn (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) Q :=
      ENNReal.continuous_ofReal.comp_continuousOn (hg.continuousOn.norm.pow 2)
    exact (hcQ.measurable_piecewise continuousOn_const hQ_closed.measurableSet).indicator
      hQ_closed.measurableSet
  have htrans : ∫⁻ w, h w ≤ ∫⁻ z, H z := by
    calc ∫⁻ w, h w ≤ ∫⁻ w, H (c + w) := lintegral_mono hle_H
      _ = ∫⁻ z, H z :=
          (measurePreserving_add_left volume c).lintegral_comp_emb
            (measurableEmbedding_addLeft c) H
  have hprod_H : ∫⁻ z, H z = ∫⁻ p in box, ENNReal.ofReal (G p) := by
    rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding H]
    rw [← lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    refine lintegral_congr fun p ↦ ?_
    have hsymm : (Complex.measurableEquivRealProd.symm p : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * I := by
      change Complex.equivRealProdCLM.symm p = _
      simp [Complex.equivRealProdCLM_symm_apply]
    have hmem_iff : (Complex.measurableEquivRealProd.symm p : ℂ) ∈ Q ↔ p ∈ box := by
      rw [hsymm]
      simp only [Q, box, Set.mem_ofPred_eq, Set.mem_prod, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    by_cases hp : p ∈ box
    · have hpQ : (Complex.measurableEquivRealProd.symm p : ℂ) ∈ Q := hmem_iff.mpr hp
      dsimp only [H]
      rw [Set.indicator_of_mem hpQ, Set.piecewise_eq_of_mem _ _ _ hpQ,
        Set.indicator_of_mem hp, hsymm]
    · have hpQ : (Complex.measurableEquivRealProd.symm p : ℂ) ∉ Q := mt hmem_iff.mp hp
      dsimp only [H]
      rw [Set.indicator_of_notMem hpQ, Set.indicator_of_notMem hp]
  have hbox_eq : ∫⁻ p in box, ENNReal.ofReal (G p) =
      ENNReal.ofReal (∫ x in Set.Icc (c.re - R) (c.re + R),
        ∫ y in Set.Icc (c.im - R) (c.im + R), G (x, y)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_G (.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    dsimp only [box]
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod G (by rwa [← Measure.volume_eq_prod])
  have hfinal_ennreal : ENNReal.ofReal (π * R ^ 2 * ‖g c‖ ^ 2) ≤
      ENNReal.ofReal (∫ x in Set.Icc (c.re - R) (c.re + R),
        ∫ y in Set.Icc (c.im - R) (c.im + R), G (x, y)) :=
    houter_le.trans (htrans.trans (hprod_H.trans hbox_eq).le)
  have hnonneg_rhs : 0 ≤ ∫ x in Set.Icc (c.re - R) (c.re + R),
      ∫ y in Set.Icc (c.im - R) (c.im + R), G (x, y) :=
    integral_nonneg fun x ↦ integral_nonneg fun y ↦ sq_nonneg _
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg_rhs).mp hfinal_ennreal

/-- **Uniform half-plane boundedness of shifted slices.**
If `(F, f)` belongs to the right-half-plane Hardy class at abscissa `σ₀`, then for every `ε > 0`,
`F` is uniformly bounded on the closed shifted half-plane `{s: ℂ | σ₀ + ε ≤ s.re}`. -/
theorem exists_norm_le_on_re_ge {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ}
    (h : IsRightHalfPlaneHardy F f σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, σ₀ + ε ≤ s.re → ‖F s‖ ≤ M := by
  obtain ⟨C₀, hC₀, -, hF_step⟩ := h.exists_unit_interval_bound
  let R : ℝ := min (ε / 2) (1 / 2)
  have hR_pos : 0 < R := lt_min (half_pos hε) (by norm_num)
  have hR_le_half : R ≤ 1 / 2 := min_le_right _ _
  have hR_le_eps : R ≤ ε / 2 := min_le_left _ _
  let M : ℝ := Real.sqrt (2 * C₀ / (π * R))
  refine ⟨M, Real.sqrt_nonneg _, fun s hs ↦ ?_⟩
  have han_box : AnalyticOnNhd ℂ F
      {z : ℂ | z.re ∈ Set.Icc (s.re - R) (s.re + R) ∧ z.im ∈ Set.Icc (s.im - R) (s.im + R)} := by
    refine h.analyticOnNhd.mono fun z hz ↦ ?_
    change σ₀ < z.re
    linarith [hz.1.1]
  have harea := pi_mul_sq_mul_norm_sq_le_iterated_integral hR_pos han_box
  -- Bound each inner vertical integral on `[s.im - R, s.im + R]` by `C₀` (since `2 * R ≤ 1`)
  have hinner_le : ∀ x ∈ Set.Icc (s.re - R) (s.re + R),
      ∫ y in Set.Icc (s.im - R) (s.im + R), ‖F ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤ C₀ := by
    intro x hx
    have hx_gt : σ₀ < x := by linarith [hx.1]
    have hcont_y : Continuous (fun y : ℝ ↦ ‖F ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) := by
      refine ((h.analyticOnNhd.continuousOn.comp_continuous (by fun_prop) fun y ↦ ?_).norm).pow 2
      change σ₀ < (((x : ℂ) + (y : ℂ) * I)).re
      simp [hx_gt]
    have hsub_y : Set.Icc (s.im - R) (s.im + R) ⊆ Set.Icc (s.im - R) (s.im - R + 1) :=
      Set.Icc_subset_Icc_right (by linarith)
    have hmono_y : ∫ y in Set.Icc (s.im - R) (s.im + R), ‖F ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤
        ∫ y in Set.Icc (s.im - R) (s.im - R + 1), ‖F ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 :=
      setIntegral_mono_set hcont_y.continuousOn.integrableOn_Icc
        (.of_forall fun _ ↦ sq_nonneg _) hsub_y.eventuallySubset
    have heq_unit : ∫ y in Set.Icc (s.im - R) (s.im - R + 1), ‖F ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
        ∫ y in (s.im - R)..(s.im - R + 1), ‖F ((σ₀ + (x - σ₀) : ℝ) + (y : ℂ) * I)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      have hx_eq : (x : ℂ) = ((σ₀ + (x - σ₀) : ℝ) : ℂ) := by push_cast; ring
      rw [hx_eq]
    exact hmono_y.trans (heq_unit.trans_le (hF_step (x - σ₀) (sub_pos.mpr hx_gt) (s.im - R)))
  -- Integrate the `C₀` bound over `x ∈ [s.re - R, s.re + R]`
  have hint_outer : IntegrableOn
      (fun x : ℝ ↦ ∫ y in Set.Icc (s.im - R) (s.im + R), ‖F ((x : ℂ) + (y : ℂ) * I)‖ ^ 2)
      (Set.Icc (s.re - R) (s.re + R)) volume := by
    have hcont_G : ContinuousOn (fun p : ℝ × ℝ ↦ ‖F ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
        (Set.Icc (s.re - R) (s.re + R) ×ˢ Set.Icc (s.im - R) (s.im + R)) := by
      refine ((han_box.continuousOn.comp (by fun_prop) fun p hp ↦ ?_).norm).pow 2
      change (((p.1 : ℂ) + (p.2 : ℂ) * I).re ∈ Set.Icc (s.re - R) (s.re + R) ∧
        ((p.1 : ℂ) + (p.2 : ℂ) * I).im ∈ Set.Icc (s.im - R) (s.im + R))
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      exact hp
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ ‖F ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
        ((volume.restrict (Set.Icc (s.re - R) (s.re + R))).prod
          (volume.restrict (Set.Icc (s.im - R) (s.im + R)))) := by
      rw [Measure.prod_restrict]
      exact hcont_G.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hint_prod.integral_prod_left
  have houter_bound : ∫ x in Set.Icc (s.re - R) (s.re + R),
      (∫ y in Set.Icc (s.im - R) (s.im + R), ‖F ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) ≤ 2 * R * C₀ := by
    calc ∫ x in Set.Icc (s.re - R) (s.re + R),
          (∫ y in Set.Icc (s.im - R) (s.im + R), ‖F ((x : ℂ) + (y : ℂ) * I)‖ ^ 2)
        ≤ ∫ _ in Set.Icc (s.re - R) (s.re + R), C₀ :=
          setIntegral_mono_on hint_outer (integrableOn_const (by simp)) measurableSet_Icc hinner_le
      _ = 2 * R * C₀ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          ring
  have hsq_bound : ‖F s‖ ^ 2 ≤ 2 * C₀ / (π * R) := by
    have htot : π * R ^ 2 * ‖F s‖ ^ 2 ≤ 2 * R * C₀ := harea.trans houter_bound
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  exact Real.le_sqrt_of_sq_le hsq_bound

end IsRightHalfPlaneHardy

/-! #### Nontrivial Witnesses -/

/-- Positive `[Nontrivial]` witness: the decaying exponential `s ↦ Complex.exp (-(s - σ₀))` with
boundary trace `t ↦ Complex.exp (-((t : ℂ) * I))` belongs to `IsRightHalfPlaneHardy` at every
abscissa `σ₀ : ℝ`. -/
theorem isRightHalfPlaneHardy_exp_neg_sub (σ₀ : ℝ) :
    IsRightHalfPlaneHardy (fun s ↦ Complex.exp (-(s - σ₀)))
      (fun t ↦ Complex.exp (-((t : ℂ) * I))) σ₀ := by
  refine ⟨?_, ?_, ?_, 1, zero_le_one, ?_, ?_⟩
  · intro s _
    exact (analyticAt_id.sub analyticAt_const).neg.cexp
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro a b _
    have heq : ∀ ε : ℝ,
        (∫ t in a..b,
          ‖Complex.exp (-(((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I - (σ₀ : ℂ))) -
            Complex.exp (-((t : ℂ) * I))‖ ^ 2) =
        (b - a) * (Real.exp (-ε) - 1) ^ 2 := by
      intro ε
      have hpt : ∀ t : ℝ,
          ‖Complex.exp (-(((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I - (σ₀ : ℂ))) -
            Complex.exp (-((t : ℂ) * I))‖ ^ 2 = (Real.exp (-ε) - 1) ^ 2 := by
        intro t
        have hexp : -(((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I - (σ₀ : ℂ)) =
            ((-ε : ℝ) : ℂ) + -((t : ℂ) * I) := by
          push_cast; ring
        rw [hexp, Complex.exp_add, ← sub_one_mul, norm_mul, ← Complex.ofReal_exp,
          ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp]
        have hre : (-((t : ℂ) * I)).re = 0 := by simp
        rw [hre, Real.exp_zero, mul_one, sq_abs]
      simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul]
    simp_rw [heq]
    have hc : Continuous (fun ε : ℝ ↦ (b - a) * (Real.exp (-ε) - 1) ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · intro a
    have hnorm : ∀ t : ℝ, ‖Complex.exp (-((t : ℂ) * I))‖ ^ 2 = 1 := by
      intro t
      rw [Complex.norm_exp]
      have hre : (-((t : ℂ) * I)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_pow]
    simp_rw [hnorm]
    refine ⟨integrableOn_const (by simp), ?_⟩
    rw [intervalIntegral.integral_const, smul_eq_mul]
    linarith
  · intro ε hε a
    have hnorm : ∀ t : ℝ,
        ‖Complex.exp (-(((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I - (σ₀ : ℂ)))‖ ^ 2 =
          Real.exp (-2 * ε) := by
      intro t
      rw [Complex.norm_exp]
      have hre : (-(((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I - (σ₀ : ℂ))).re = -ε := by
        simp
      rw [hre, ← Real.exp_natCast_mul]
      congr 1
      ring
    simp_rw [hnorm, intervalIntegral.integral_const, smul_eq_mul]
    have hle : Real.exp (-2 * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith

/-- Negative `[Nontrivial]` witness: the unbounded linear map `s ↦ s - σ₀` with boundary trace
`t ↦ (t : ℂ) * I` does not belong to `IsRightHalfPlaneHardy` at any abscissa `σ₀ : ℝ`. -/
theorem not_isRightHalfPlaneHardy_sub (σ₀ : ℝ) :
    ¬ IsRightHalfPlaneHardy (fun s ↦ s - σ₀) (fun t ↦ (t : ℂ) * I) σ₀ := by
  intro h
  obtain ⟨C₀, hC₀, hf_step, -⟩ := h.exists_unit_interval_bound
  let a : ℝ := C₀ + 1
  have hle : ∫ t in a..(a + 1), ‖(t : ℂ) * I‖ ^ 2 ≤ C₀ := (hf_step a).2
  have hnorm : ∀ t : ℝ, ‖(t : ℂ) * I‖ ^ 2 = t ^ 2 := by
    intro t
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm] at hle
  have hge : C₀ + 1 ≤ ∫ t in a..(a + 1), t ^ 2 := by
    have hmono : ∫ _ in a..(a + 1), (C₀ + 1) ≤ ∫ t in a..(a + 1), t ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((continuous_id.pow 2).intervalIntegrable a (a + 1)) fun t ht ↦ ?_
      have ht1 : C₀ + 1 ≤ t := ht.1
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  linarith

end RightHalfPlaneHardy

end Complex
