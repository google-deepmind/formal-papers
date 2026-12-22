/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.SeparatedBoundary

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted Prüfer Comparison, Strict Spectral Monotonicity, and `λ → ±∞` Asymptotics

Spectral parameter theory for the weighted Carathéodory Prüfer phase
`ODE.weightedSLPruferPhase w q lam θ₀ a b` of `-(y')' + q(x) y = λ w(x) y` on `[a, b]` with
`w, q ∈ L¹([a, b])`:

1. **Shift invariance and unit-weight bridges**: identification with `ODE.slPruferPhase` at
   `w = 1, θ₀ = 0`, integer-`π` initial-phase translation, and affine shift `q ↦ q + c * w`.
2. **Weighted Duhamel identity, comparison, strict monotonicity, and continuity**: unified
   comparison `ODE.weightedSLPruferPhase_le_weightedSLPruferPhase` under `θ₀₁ ≤ θ₀₂` and
   `q₂ - lam₂ w₂ ≤ᵐ q₁ - lam₁ w₁`, strict spectral monotonicity on `(a, b]` for a.e. positive
   weights, and continuity in `lam`.
3. **High-energy (`λ → +∞`) and low-energy (`λ → -∞`) asymptotics**: `θ(b; lam) → +∞` as
   `lam → +∞` (`0 ≤ θ₀`) and `θ(b; lam) → 0` as `lam → -∞` (`θ₀ ∈ [0, π)`) whenever `w` is
   uniformly bounded below a.e. by `c_w > 0`.

## Main declarations

* `ODE.weightedSLPruferPhase_one_zero_eq`, `ODE.weightedSLPruferPhase_add_int_mul_pi`,
  `ODE.weightedSLPruferPhase_add_const_mul_weight`.
* `ODE.weightedSLPruferPhase_le_weightedSLPruferPhase`,
  `ODE.weightedSLPruferPhase_lt_weightedSLPruferPhase_of_lt`,
  `ODE.strictMono_weightedSLPruferPhase_of_mem_Ioc`,
  `ODE.strictMono_weightedSLPruferPhase_terminal`, `ODE.continuous_weightedSLPruferPhase`.
* `ODE.tendsto_weightedSLPruferPhase_atTop`, `ODE.tendsto_weightedSLPruferPhase_atBot`,
  `ODE.not_strictMono_weightedSLPruferPhase_initial`.

## References

* Yuri Ashrafyan, Dominik L. Michels, *On Ambarzumyan-type Inverse Problems of Vibrating String
  Equations*, arXiv:2008.13035 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Unit-Weight Bridges and Shift Laws -/

section Bridges

/-- Identification of `ODE.weightedSLPruferPhase 1 q lam 0 a b` with `ODE.slPruferPhase q lam a b`
on `Icc a b`. -/
theorem weightedSLPruferPhase_one_zero_eq {q : ℝ → ℝ} {lam a b x : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    weightedSLPruferPhase 1 q lam 0 a b x = slPruferPhase q lam a b x := by
  have hw : IntegrableOn (1 : ℝ → ℝ) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine eqOn_slPruferPhase_of_eq_intervalIntegral hab hq
    (continuousOn_weightedSLPruferPhase hab hw hq lam 0) (fun y hy ↦ ?_) hx
  simpa only [zero_add, Pi.one_apply, mul_one] using
    weightedSLPruferPhase_eq_intervalIntegral (w := (1 : ℝ → ℝ)) (q := q) (lam := lam) (θ₀ := 0)
      hab hw hq hy

/-- Integer-`π` initial-phase translation invariance of `ODE.weightedSLPruferPhase` on
`Icc a b`. -/
theorem weightedSLPruferPhase_add_int_mul_pi {w q : ℝ → ℝ} {lam θ₀ a b x : ℝ} {k : ℤ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx : x ∈ Icc a b) :
    weightedSLPruferPhase w q lam (θ₀ + (k : ℝ) * Real.pi) a b x =
      weightedSLPruferPhase w q lam θ₀ a b x + (k : ℝ) * Real.pi := by
  let ψ : ℝ → ℝ := fun t ↦ weightedSLPruferPhase w q lam θ₀ a b t + (k : ℝ) * Real.pi
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    (continuousOn_weightedSLPruferPhase hab hw hq lam θ₀).add continuousOn_const
  refine (eqOn_weightedSLPruferPhase_of_eq_intervalIntegral hab hw hq hψ_cont
    (fun y hy ↦ ?_) hx).symm
  dsimp only [ψ]
  have hz : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  have hcos : ∀ t, Real.cos (weightedSLPruferPhase w q lam θ₀ a b t + (k : ℝ) * Real.pi) ^ 2 =
      Real.cos (weightedSLPruferPhase w q lam θ₀ a b t) ^ 2 := fun t ↦ by
    rw [Real.cos_add_int_mul_pi, mul_pow, hz, one_mul]
  have hsin : ∀ t, Real.sin (weightedSLPruferPhase w q lam θ₀ a b t + (k : ℝ) * Real.pi) ^ 2 =
      Real.sin (weightedSLPruferPhase w q lam θ₀ a b t) ^ 2 := fun t ↦ by
    rw [Real.sin_add_int_mul_pi, mul_pow, hz, one_mul]
  simp_rw [hcos, hsin]
  rw [weightedSLPruferPhase_eq_intervalIntegral hab hw hq hy]; ring

/-- Affine potential-spectral shift invariance `(q, lam) ↦ (q + c * w, lam + c)` on
`Icc a b`. -/
theorem weightedSLPruferPhase_add_const_mul_weight {w q : ℝ → ℝ} {lam θ₀ a b x : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (c : ℝ) (hx : x ∈ Icc a b) :
    weightedSLPruferPhase w (fun t ↦ q t + c * w t) (lam + c) θ₀ a b x =
      weightedSLPruferPhase w q lam θ₀ a b x := by
  have hq_c : IntegrableOn (fun t ↦ q t + c * w t) (Icc a b) := hq.add (hw.const_mul c)
  refine eqOn_weightedSLPruferPhase_of_eq_intervalIntegral hab hw hq
    (continuousOn_weightedSLPruferPhase hab hw hq_c (lam + c) θ₀) (fun y hy ↦ ?_) hx
  have hint := weightedSLPruferPhase_eq_intervalIntegral hab hw hq_c (lam := lam + c) (θ₀ := θ₀) hy
  have hrew : ∀ t, (lam + c) * w t - (q t + c * w t) = lam * w t - q t := fun t ↦ by ring
  simpa only [hrew] using hint

end Bridges

/-! ### 2. Weighted Duhamel Comparison, Strict Monotonicity, and Spectral Continuity -/

section ComparisonAndContinuity

private lemma abs_sin_sq_sub_sin_sq_le_spec (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ |x - y| := by
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  have htrig : Real.sin x ^ 2 - Real.sin y ^ 2 = Real.sin (x + y) * Real.sin (x - y) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination Real.sin y ^ 2 * hcx - Real.sin x ^ 2 * hcy
  rw [htrig, abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private lemma weighted_prufer_duhamel_identity
    {w₁ q₁ w₂ q₂ : ℝ → ℝ} {lam₁ lam₂ θ₀₁ θ₀₂ a b x : ℝ}
    (hw₁ : IntegrableOn w₁ (Icc a b)) (hq₁ : IntegrableOn q₁ (Icc a b))
    (hw₂ : IntegrableOn w₂ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hx : x ∈ Icc a b) :
    ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc a b) ∧ (∀ t, 0 < μ t) ∧
      μ x * (weightedSLPruferPhase w₂ q₂ lam₂ θ₀₂ a b x -
          weightedSLPruferPhase w₁ q₁ lam₁ θ₀₁ a b x) =
        (θ₀₂ - θ₀₁) + ∫ t in a..x,
          μ t * ((lam₂ * w₂ t - q₂ t) - (lam₁ * w₁ t - q₁ t)) *
            Real.sin (weightedSLPruferPhase w₁ q₁ lam₁ θ₀₁ a b t) ^ 2 := by
  have hab : a ≤ b := hx.1.trans hx.2
  let θ₁ := weightedSLPruferPhase w₁ q₁ lam₁ θ₀₁ a b
  let θ₂ := weightedSLPruferPhase w₂ q₂ lam₂ θ₀₂ a b
  let δ : ℝ → ℝ := fun t ↦ θ₂ t - θ₁ t
  let Q : ℝ → ℝ := fun t ↦ (Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2) / δ t
  let A : ℝ → ℝ := fun t ↦ (lam₂ * w₂ t - q₂ t - 1) * Q t
  have hθ₁_cont := continuousOn_weightedSLPruferPhase hab hw₁ hq₁ lam₁ θ₀₁
  have hθ₂_cont := continuousOn_weightedSLPruferPhase hab hw₂ hq₂ lam₂ θ₀₂
  have hQ_meas : AEStronglyMeasurable Q (volume.restrict (Icc a b)) :=
    (((Real.continuous_sin.comp_continuousOn hθ₂_cont).pow 2).sub
      ((Real.continuous_sin.comp_continuousOn hθ₁_cont).pow 2)).aestronglyMeasurable
      measurableSet_Icc |>.div₀ ((hθ₂_cont.sub hθ₁_cont).aestronglyMeasurable measurableSet_Icc)
  have hQ_le : ∀ t, |Q t| ≤ 1 := fun t ↦ by
    dsimp only [Q]
    by_cases hδ : δ t = 0
    · simp [hδ]
    · rw [abs_div, div_le_one (abs_pos.mpr hδ)]
      exact abs_sin_sq_sub_sin_sq_le_spec (θ₂ t) (θ₁ t)
  have hcoeff_int : IntegrableOn (fun t ↦ lam₂ * w₂ t - q₂ t - 1) (Icc a b) :=
    ((hw₂.const_mul lam₂).sub hq₂).sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hA_int : IntegrableOn A (Icc a b) := by
    refine hcoeff_int.norm.mono' (hcoeff_int.aestronglyMeasurable.mul hQ_meas) ?_
    filter_upwards with t
    simp only [A, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hQ_le t) (abs_nonneg _)).trans_eq (mul_one _)
  have hA_iv : IntervalIntegrable A volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA_int
  let μ : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in a..t, A s)
  have hμ_ac : AbsolutelyContinuousOnInterval μ a b :=
    (hA_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hδ_ac : AbsolutelyContinuousOnInterval δ a b :=
    (absolutelyContinuousOnInterval_weightedSLPruferPhase hab hw₂ hq₂ lam₂ θ₀₂).sub
      (absolutelyContinuousOnInterval_weightedSLPruferPhase hab hw₁ hq₁ lam₁ θ₀₁)
  let Ψ : ℝ → ℝ := fun t ↦ μ t * δ t
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a x :=
    (hμ_ac.mul hδ_ac).mono
      (by rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2)
  refine ⟨μ, uIcc_of_le hab ▸ hμ_ac.continuousOn, fun t ↦ Real.exp_pos _, ?_⟩
  have hμa : μ a = 1 := by simp [μ]
  have hΨa : Ψ a = θ₀₂ - θ₀₁ := by simp [Ψ, δ, θ₁, θ₂, hμa]
  rw [show μ x * (θ₂ x - θ₁ x) = (θ₀₂ - θ₀₁) + (Ψ x - Ψ a) by simp [Ψ, δ, hΨa],
    ← hΨ_ac.integral_deriv_eq_sub]
  congr 1
  refine (intervalIntegral.integral_congr_ae ?_).symm
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_weightedSLPruferPhase hab hw₁ hq₁ lam₁ θ₀₁),
    (ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_weightedSLPruferPhase hab hw₂ hq₂ lam₂ θ₀₂),
    hA_iv.ae_hasDerivAt_integral] with t hθ₁t hθ₂t hAt htx
  have htb : t ∈ Icc a b :=
    ⟨(uIoc_of_le hx.1 ▸ htx).1.le, (uIoc_of_le hx.1 ▸ htx).2.trans hx.2⟩
  have hdμ : HasDerivAt μ (-A t * μ t) t := by
    have hd_neg : HasDerivAt (fun u ↦ -∫ s in a..u, A s) (-A t) t :=
      (hAt (uIcc_of_le hab ▸ htb) a left_mem_uIcc).neg
    exact hd_neg.exp.congr_deriv (by dsimp only [μ]; ring)
  have hAδ : A t * δ t =
      (lam₂ * w₂ t - q₂ t - 1) * (Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2) := by
    dsimp only [A, Q]
    by_cases hδ : δ t = 0
    · have heq : θ₂ t = θ₁ t := sub_eq_zero.mp hδ
      simp [hδ, heq]
    · rw [mul_assoc, div_mul_cancel₀ _ hδ]
  have hdδ : HasDerivAt δ
      (A t * δ t + ((lam₂ * w₂ t - q₂ t) - (lam₁ * w₁ t - q₁ t)) * Real.sin (θ₁ t) ^ 2) t := by
    refine ((hθ₂t htb).sub (hθ₁t htb)).congr_deriv ?_
    have hcos_diff : Real.cos (θ₂ t) ^ 2 - Real.cos (θ₁ t) ^ 2 =
        -(Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2) := by
      linarith [Real.sin_sq_add_cos_sq (θ₂ t), Real.sin_sq_add_cos_sq (θ₁ t)]
    rw [hAδ]; linear_combination hcos_diff
  have hdΨ : HasDerivAt Ψ
      (μ t * ((lam₂ * w₂ t - q₂ t) - (lam₁ * w₁ t - q₁ t)) * Real.sin (θ₁ t) ^ 2) t :=
    (hdμ.mul hdδ).congr_deriv (by ring)
  exact hdΨ.deriv.symm

/-- **Weighted Sturm–Prüfer comparison theorem**: if `θ₀₁ ≤ θ₀₂` and
`q₂ - lam₂ * w₂ ≤ᵐ q₁ - lam₁ * w₁` on `Icc a b`, then
`weightedSLPruferPhase w₁ q₁ lam₁ θ₀₁ a b x ≤ weightedSLPruferPhase w₂ q₂ lam₂ θ₀₂ a b x` for every
`x ∈ Icc a b`. -/
theorem weightedSLPruferPhase_le_weightedSLPruferPhase
    {w₁ q₁ w₂ q₂ : ℝ → ℝ} {lam₁ lam₂ θ₀₁ θ₀₂ a b x : ℝ}
    (hw₁ : IntegrableOn w₁ (Icc a b)) (hq₁ : IntegrableOn q₁ (Icc a b))
    (hw₂ : IntegrableOn w₂ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hθ₀ : θ₀₁ ≤ θ₀₂)
    (hle : (fun t ↦ q₂ t - lam₂ * w₂ t) ≤ᵐ[volume.restrict (Icc a b)]
      fun t ↦ q₁ t - lam₁ * w₁ t)
    (hx : x ∈ Icc a b) :
    weightedSLPruferPhase w₁ q₁ lam₁ θ₀₁ a b x ≤
      weightedSLPruferPhase w₂ q₂ lam₂ θ₀₂ a b x := by
  obtain ⟨μ, _, hμ_pos, hduh⟩ := weighted_prufer_duhamel_identity
    (w₁ := w₁) (q₁ := q₁) (w₂ := w₂) (q₂ := q₂)
    (lam₁ := lam₁) (lam₂ := lam₂) (θ₀₁ := θ₀₁) (θ₀₂ := θ₀₂) hw₁ hq₁ hw₂ hq₂ hx
  have hnn_int : 0 ≤ ∫ t in a..x,
      μ t * ((lam₂ * w₂ t - q₂ t) - (lam₁ * w₁ t - q₁ t)) *
        Real.sin (weightedSLPruferPhase w₁ q₁ lam₁ θ₀₁ a b t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine integral_nonneg_of_ae ?_
    have hle_ioc : (fun t ↦ q₂ t - lam₂ * w₂ t) ≤ᵐ[volume.restrict (Ioc a x)]
        fun t ↦ q₁ t - lam₁ * w₁ t :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)) le_rfl)
        hle
    filter_upwards [hle_ioc] with t hqt
    have hdiff : 0 ≤ (lam₂ * w₂ t - q₂ t) - (lam₁ * w₁ t - q₁ t) := by linarith
    exact mul_nonneg (mul_nonneg (hμ_pos t).le hdiff) (sq_nonneg _)
  have hprod_nn : 0 ≤ μ x * (weightedSLPruferPhase w₂ q₂ lam₂ θ₀₂ a b x -
      weightedSLPruferPhase w₁ q₁ lam₁ θ₀₁ a b x) := by
    rw [hduh]; linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod_nn (hμ_pos x))

/-- **Strict spectral monotonicity on `(a, b]`**: for fixed `w, q ∈ L¹([a, b])` with `0 < w` a.e.
on `Icc a b`, `lam₁ < lam₂`, and `x ∈ Ioc a b`,
`weightedSLPruferPhase w q lam₁ θ₀ a b x < weightedSLPruferPhase w q lam₂ θ₀ a b x`. -/
theorem weightedSLPruferPhase_lt_weightedSLPruferPhase_of_lt
    {w q : ℝ → ℝ} {lam₁ lam₂ θ₀ a b x : ℝ}
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hw_pos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < w t)
    (hlam : lam₁ < lam₂) (hx : x ∈ Ioc a b) :
    weightedSLPruferPhase w q lam₁ θ₀ a b x <
      weightedSLPruferPhase w q lam₂ θ₀ a b x := by
  have hab : a ≤ b := hx.1.le.trans hx.2
  obtain ⟨μ, hμ_cont, hμ_pos, hduh⟩ := weighted_prufer_duhamel_identity
    (w₁ := w) (q₁ := q) (w₂ := w) (q₂ := q) (lam₁ := lam₁) (lam₂ := lam₂)
    (θ₀₁ := θ₀) (θ₀₂ := θ₀) hw hq hw hq (Ioc_subset_Icc_self hx)
  let θ₁ := weightedSLPruferPhase w q lam₁ θ₀ a b
  let F : ℝ → ℝ := fun t ↦ μ t * (lam₂ - lam₁) * w t * Real.sin (θ₁ t) ^ 2
  have hduh' : μ x * (weightedSLPruferPhase w q lam₂ θ₀ a b x - θ₁ x) = ∫ t in a..x, F t := by
    have hrw : ∀ t, μ t * ((lam₂ * w t - q t) - (lam₁ * w t - q t)) * Real.sin (θ₁ t) ^ 2 =
        F t := fun t ↦ by dsimp only [F]; ring
    simpa only [θ₁, sub_self, zero_add, hrw] using hduh
  have hθ₁_cont := continuousOn_weightedSLPruferPhase hab hw hq lam₁ θ₀
  have hF_int : IntegrableOn F (Icc a b) := by
    have hcoeff : IntegrableOn (fun t ↦ (lam₂ - lam₁) * w t) (Icc a b) := hw.const_mul _
    have hu : ContinuousOn (fun t ↦ μ t * Real.sin (θ₁ t) ^ 2) (Icc a b) :=
      hμ_cont.mul ((Real.continuous_sin.comp_continuousOn hθ₁_cont).pow 2)
    have hmul : IntegrableOn (fun t ↦ ((lam₂ - lam₁) * w t) * (μ t * Real.sin (θ₁ t) ^ 2))
        (Icc a b) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
      refine (hcoeff.norm.mul_const (max M 0)).mono'
        (hcoeff.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)
    exact hmul.congr_fun (fun t _ ↦ by dsimp only [F]; ring) measurableSet_Icc
  have hF_iv : IntervalIntegrable F volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le).mpr
      (hF_int.mono_set (Icc_subset_Icc_right hx.2))
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hex_c : ∃ c ∈ Ioo a x, ∀ t ∈ Ioo a c, 0 < Real.sin (θ₁ t) ^ 2 := by
    by_cases hsin0 : Real.sin θ₀ = 0
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
        (hθ₁_cont a ha_mem) (Real.pi / 2) (half_pos Real.pi_pos)
      let c := min ((a + x) / 2) (a + δ / 2)
      have hc_mem : c ∈ Ioo a x := ⟨lt_min (by linarith [hx.1]) (by linarith),
        (min_le_left _ _).trans_lt (by linarith [hx.1])⟩
      refine ⟨c, hc_mem, fun t ht ↦ ?_⟩
      have htb : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans (hc_mem.2.le.trans hx.2)⟩
      have hdist : dist t a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        linarith [ht.2.trans_le (min_le_right ((a + x) / 2) (a + δ / 2))]
      have hclose : dist (θ₁ t) (θ₁ a) < Real.pi / 2 := hδ_ball htb hdist
      rw [Real.dist_eq, show θ₁ a = (k : ℝ) * Real.pi by
        dsimp only [θ₁]; rw [weightedSLPruferPhase_initial, hk]] at hclose
      have htc_lt : θ₁ t < ((k + 1 : ℤ) : ℝ) * Real.pi := by
        push_cast; linarith [(abs_lt.mp hclose).2, Real.pi_pos]
      have htc_gt : (k : ℝ) * Real.pi < θ₁ t :=
        weightedSLPruferPhase_gt_of_eq_int_mul_pi (k := k) hw hq ha_mem
          (by rw [weightedSLPruferPhase_initial, hk])
          ⟨ht.1, ht.2.le.trans (hc_mem.2.le.trans hx.2)⟩
      refine sq_pos_of_ne_zero fun hsin_z ↦ ?_
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_z
      have hkm₁ : k < m := by
        exact_mod_cast lt_of_mul_lt_mul_right (hm ▸ htc_gt) Real.pi_pos.le
      have hlt_pi : (m : ℝ) * Real.pi < ((k + 1 : ℤ) : ℝ) * Real.pi := hm.symm ▸ htc_lt
      have hkm₂ : m < k + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right hlt_pi Real.pi_pos.le
      omega
    · have hsin_sq0 : 0 < Real.sin θ₀ ^ 2 := sq_pos_of_ne_zero hsin0
      have hsin_cont : ContinuousOn (fun t ↦ Real.sin (θ₁ t) ^ 2) (Icc a b) :=
        (Real.continuous_sin.comp_continuousOn hθ₁_cont).pow 2
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
        (hsin_cont a ha_mem) (Real.sin θ₀ ^ 2 / 2) (half_pos hsin_sq0)
      let c := min ((a + x) / 2) (a + δ / 2)
      have hc_mem : c ∈ Ioo a x := ⟨lt_min (by linarith [hx.1]) (by linarith),
        (min_le_left _ _).trans_lt (by linarith [hx.1])⟩
      refine ⟨c, hc_mem, fun t ht ↦ ?_⟩
      have htb : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans (hc_mem.2.le.trans hx.2)⟩
      have hdist : dist t a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        linarith [ht.2.trans_le (min_le_right ((a + x) / 2) (a + δ / 2))]
      have hclose := hδ_ball htb hdist
      rw [Real.dist_eq, show Real.sin (θ₁ a) ^ 2 = Real.sin θ₀ ^ 2 by
        dsimp only [θ₁]; rw [weightedSLPruferPhase_initial]] at hclose
      linarith [(abs_lt.mp hclose).1]
  obtain ⟨c, hc_mem, hsin_pos⟩ := hex_c
  have hF_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ F t := by
    filter_upwards [hw_pos] with t hwt
    exact mul_nonneg (mul_nonneg (mul_nonneg (hμ_pos t).le (sub_pos.mpr hlam).le) hwt.le)
      (sq_nonneg _)
  have hF_nn_ac : 0 ≤ᵐ[volume.restrict (uIoc a c)] F := by
    rw [uIoc_of_le hc_mem.1.le]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hc_mem.2.le.trans hx.2))) le_rfl) hF_nn
  have hint_c : 0 < ∫ t in a..c, F t := by
    have hF_c_iv : IntervalIntegrable F volume a c :=
      hF_iv.mono_set (uIcc_of_le hc_mem.1.le ▸ uIcc_of_le hx.1.le ▸
        Icc_subset_Icc_right hc_mem.2.le)
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hF_nn_ac hF_c_iv]
    refine ⟨hc_mem.1, ?_⟩
    have hw_pos_ioc : ∀ᵐ t ∂volume.restrict (Ioo a c), 0 < w t := ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hc_mem.2.le.trans hx.2))) le_rfl) hw_pos
    have hae_supp : ∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ support F ∩ Ioc a c := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_pos_ioc] with t ht hwt
      have hFt : 0 < F t := mul_pos (mul_pos (mul_pos (hμ_pos t) (sub_pos.mpr hlam)) hwt)
        (hsin_pos t ht)
      exact ⟨mem_support.mpr hFt.ne', Ioo_subset_Ioc_self ht⟩
    by_contra! hle
    have hsupp0 : volume (support F ∩ Ioc a c) = 0 := nonpos_iff_eq_zero.mp hle
    have hrest0 : volume.restrict (Ioo a c) (support F ∩ Ioc a c) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hsupp0.le)
    have hcompl0 : volume.restrict (Ioo a c) (support F ∩ Ioc a c)ᶜ = 0 := ae_iff.mp hae_supp
    have huniv0 : volume.restrict (Ioo a c) univ = 0 := by
      have hun : (univ : Set ℝ) = (support F ∩ Ioc a c) ∪ (support F ∩ Ioc a c)ᶜ :=
        (union_compl_self _).symm
      rw [hun]
      exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hrest0, hcompl0, zero_add]))
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at huniv0
    exact ((Measure.measure_Ioo_pos volume).mpr hc_mem.1).ne' huniv0
  have hint_mono : (∫ t in a..c, F t) ≤ ∫ t in a..x, F t := by
    have hF_nn_ax : ∀ᵐ t ∂volume.restrict (Icc a x), 0 ≤ F t :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl) hF_nn
    have hF_cx_iv : IntervalIntegrable F volume c x :=
      hF_iv.mono_set (uIcc_of_le hc_mem.2.le ▸ uIcc_of_le hx.1.le ▸
        Icc_subset_Icc_left hc_mem.1.le)
    have hcx_nn : 0 ≤ ∫ t in c..x, F t := by
      rw [intervalIntegral.integral_of_le hc_mem.2.le]
      exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hc_mem.1.le)) le_rfl) hF_nn_ax)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hF_iv.mono_set (uIcc_of_le hc_mem.1.le ▸ uIcc_of_le hx.1.le ▸
        Icc_subset_Icc_right hc_mem.2.le)) hF_cx_iv
    linarith
  have hint_x : 0 < ∫ t in a..x, F t := hint_c.trans_le hint_mono
  rw [← hduh'] at hint_x
  exact sub_pos.mp (pos_of_mul_pos_right hint_x (hμ_pos x).le)

/-- Strict monotonicity of `lam ↦ weightedSLPruferPhase w q lam θ₀ a b x` at `x ∈ Ioc a b`
when `0 < w` a.e. on `Icc a b`. -/
theorem strictMono_weightedSLPruferPhase_of_mem_Ioc
    {w q : ℝ → ℝ} {θ₀ a b x : ℝ}
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hw_pos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < w t) (hx : x ∈ Ioc a b) :
    StrictMono (fun lam ↦ weightedSLPruferPhase w q lam θ₀ a b x) :=
  fun _ _ hlt ↦ weightedSLPruferPhase_lt_weightedSLPruferPhase_of_lt hw hq hw_pos hlt hx

/-- **Strict spectral monotonicity of the terminal weighted Prüfer phase**
`lam ↦ weightedSLPruferPhase w q lam θ₀ a b b` when `a < b` and `0 < w` a.e. on `Icc a b`. -/
theorem strictMono_weightedSLPruferPhase_terminal
    {w q : ℝ → ℝ} {θ₀ a b : ℝ} (hab : a < b)
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hw_pos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < w t) :
    StrictMono (fun lam ↦ weightedSLPruferPhase w q lam θ₀ a b b) :=
  strictMono_weightedSLPruferPhase_of_mem_Ioc hw hq hw_pos ⟨hab, le_rfl⟩

/-- **Continuity of `ODE.weightedSLPruferPhase` in `lam`** at any `x ∈ Icc a b`. -/
theorem continuous_weightedSLPruferPhase {w q : ℝ → ℝ} {θ₀ a b x : ℝ}
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    Continuous (fun lam ↦ weightedSLPruferPhase w q lam θ₀ a b x) := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let W : ℝ := ∫ t in Icc a b, |w t|
  let E : ℝ := Real.exp (∫ t in Icc a b, (1 + |lam₀ * w t - q t|))
  let L : ℝ := W * E + 1
  have hW_nn : 0 ≤ W := integral_nonneg fun _ ↦ abs_nonneg _
  have hL_pos : 0 < L := by
    have hnn : 0 ≤ W * E := mul_nonneg hW_nn (Real.exp_pos _).le
    dsimp [L]; positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun {lam} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hbnd := abs_weightedSLPruferPhase_sub_le (lam₁ := lam₀) (lam₂ := lam) (θ₀ := θ₀)
    hw hq hw hq hx
  have hint_rew : (∫ t in Icc a b, |(lam₀ * w t - q t) - (lam * w t - q t)|) =
      |lam - lam₀| * W := by
    have hpt : (fun t ↦ |(lam₀ * w t - q t) - (lam * w t - q t)|) =
        fun t ↦ |lam - lam₀| * |w t| := by
      ext t
      rw [show (lam₀ * w t - q t) - (lam * w t - q t) = -(lam - lam₀) * w t by ring,
        abs_mul, abs_neg]
    rw [hpt, integral_const_mul]
  rw [hint_rew, abs_sub_comm (weightedSLPruferPhase w q lam₀ θ₀ a b x)] at hbnd
  have hle1 : |lam - lam₀| * W * E ≤ L * |lam - lam₀| := by
    dsimp [L]; nlinarith [abs_nonneg (lam - lam₀)]
  have hlt : L * |lam - lam₀| < ε := by
    simpa only [mul_div_cancel₀ ε hL_pos.ne'] using mul_lt_mul_of_pos_left hdist hL_pos
  exact (hbnd.trans hle1).trans_lt hlt

end ComparisonAndContinuity

/-! ### 3. High-Energy (`λ → +∞`) and Low-Energy (`λ → -∞`) Asymptotics -/

section Asymptotics

private noncomputable def slAngleDenomSep (α s : ℝ) : ℝ :=
  Real.cos s ^ 2 + α ^ 2 * Real.sin s ^ 2

private lemma slAngleDenomSep_pos {α : ℝ} (hα : 0 < α) (s : ℝ) : 0 < slAngleDenomSep α s := by
  dsimp only [slAngleDenomSep]
  by_cases hsin : Real.sin s = 0
  · have hcos : Real.cos s ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq s, show Real.sin s ^ 2 = 0 by simp [hsin]]
    rw [hcos, hsin]; positivity
  · have hpos : 0 < α ^ 2 * Real.sin s ^ 2 := mul_pos (pow_pos hα 2) (sq_pos_of_ne_zero hsin)
    linarith [sq_nonneg (Real.cos s)]

private noncomputable def slRescaledAngleSep (α u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, α / slAngleDenomSep α s

private lemma hasDerivAt_slRescaledAngleSep {α : ℝ} (hα : 0 < α) (u : ℝ) :
    HasDerivAt (slRescaledAngleSep α) (α / slAngleDenomSep α u) u := by
  have hcont : Continuous (fun s ↦ α / slAngleDenomSep α s) :=
    continuous_const.div
      ((Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun s ↦ (slAngleDenomSep_pos hα s).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt

private lemma contDiff_one_slRescaledAngleSep {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 1 (slRescaledAngleSep α) := by
  have hcont : Continuous (fun s ↦ α / slAngleDenomSep α s) :=
    continuous_const.div
      ((Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun s ↦ (slAngleDenomSep_pos hα s).ne'
  exact contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_slRescaledAngleSep hα u).differentiableAt,
    hcont.congr fun u ↦ (hasDerivAt_slRescaledAngleSep hα u).deriv.symm⟩

private lemma strictMono_slRescaledAngleSep {α : ℝ} (hα : 0 < α) :
    StrictMono (slRescaledAngleSep α) :=
  strictMono_of_deriv_pos fun u ↦ by
    rw [(hasDerivAt_slRescaledAngleSep hα u).deriv]
    exact div_pos hα (slAngleDenomSep_pos hα u)

private lemma cos_and_sin_slRescaledAngleSep {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Real.cos (slRescaledAngleSep α u) = Real.cos u / Real.sqrt (slAngleDenomSep α u) ∧
      Real.sin (slRescaledAngleSep α u) = α * Real.sin u / Real.sqrt (slAngleDenomSep α u) := by
  let R : ℝ → ℝ := fun s ↦ Real.sqrt (slAngleDenomSep α s)
  let X : ℝ → ℝ := fun s ↦ Real.cos s / R s
  let Y : ℝ → ℝ := fun s ↦ α * Real.sin s / R s
  let g : ℝ → ℝ := slRescaledAngleSep α
  let Φ : ℝ → ℝ := fun s ↦ Real.cos (g s) * X s + Real.sin (g s) * Y s
  have hR_pos : ∀ s, 0 < R s := fun s ↦ Real.sqrt_pos.mpr (slAngleDenomSep_pos hα s)
  have hR_sq : ∀ s, R s ^ 2 = slAngleDenomSep α s := fun s ↦
    Real.sq_sqrt (slAngleDenomSep_pos hα s).le
  have hdΦ : ∀ s, HasDerivAt Φ 0 s := fun s ↦ by
    have hD_pos := slAngleDenomSep_pos hα s
    have hdD : HasDerivAt (slAngleDenomSep α)
        ((2 * α ^ 2 - 2) * Real.sin s * Real.cos s) s :=
      (((Real.hasDerivAt_cos s).pow 2).add
        (((Real.hasDerivAt_sin s).pow 2).const_mul (α ^ 2))).congr_deriv (by ring)
    have hdR : HasDerivAt R (((α ^ 2 - 1) * Real.sin s * Real.cos s) / R s) s :=
      (hdD.sqrt hD_pos.ne').congr_deriv (by dsimp only [R]; field_simp [(hR_pos s).ne'])
    have hdX : HasDerivAt X (-(α / slAngleDenomSep α s) * Y s) s := by
      refine ((Real.hasDerivAt_cos s).div hdR (hR_pos s).ne').congr_deriv ?_
      dsimp only [Y]; rw [← hR_sq s]
      have hsq : R s ^ 2 = Real.cos s ^ 2 + α ^ 2 * Real.sin s ^ 2 := hR_sq s
      have hc2 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      have hR_ne := (hR_pos s).ne'
      field_simp [hR_ne]; rw [hsq, hc2]; ring
    have hdY : HasDerivAt Y ((α / slAngleDenomSep α s) * X s) s := by
      refine (((Real.hasDerivAt_sin s).const_mul α).div hdR (hR_pos s).ne').congr_deriv ?_
      dsimp only [X]; rw [← hR_sq s]
      have hsq : R s ^ 2 = Real.cos s ^ 2 + α ^ 2 * Real.sin s ^ 2 := hR_sq s
      have hc2 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      have hR_ne := (hR_pos s).ne'
      field_simp [hR_ne]; rw [hsq, hc2]; ring
    have hdg := hasDerivAt_slRescaledAngleSep hα s
    exact ((hdg.cos.mul hdX).add (hdg.sin.mul hdY)).congr_deriv (by ring)
  have hΦ_const : Φ u = Φ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hdΦ s).differentiableAt) (fun s ↦ (hdΦ s).deriv) u 0
  have hΦ0 : Φ 0 = 1 := by simp [Φ, g, slRescaledAngleSep, X, Y, R, slAngleDenomSep]
  have hXY_sq : X u ^ 2 + Y u ^ 2 = 1 := by
    dsimp only [X, Y]; rw [div_pow, div_pow, mul_pow, ← add_div, hR_sq u]
    exact div_self (slAngleDenomSep_pos hα u).ne'
  have hsum_sq : (Real.cos (g u) - X u) ^ 2 + (Real.sin (g u) - Y u) ^ 2 = 0 := by
    have hcs := Real.sin_sq_add_cos_sq (g u)
    have hΦu : Φ u = 1 := hΦ_const.trans hΦ0
    dsimp only [Φ] at hΦu; linarith [hcs, hXY_sq, hΦu]
  have hx0 : Real.cos (g u) - X u = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.sin (g u) - Y u)]) (sq_nonneg _))
  have hy0 : Real.sin (g u) - Y u = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.cos (g u) - X u)]) (sq_nonneg _))
  exact ⟨sub_eq_zero.mp hx0, sub_eq_zero.mp hy0⟩

private lemma slRescaledAngleSep_zero (α : ℝ) : slRescaledAngleSep α 0 = 0 := by
  simp [slRescaledAngleSep]

private lemma slRescaledAngleSep_pi_div_two {α : ℝ} (hα : 0 < α) :
    slRescaledAngleSep α (Real.pi / 2) = Real.pi / 2 := by
  have h0 : 0 ≤ slRescaledAngleSep α (Real.pi / 2) := by
    rw [← slRescaledAngleSep_zero α]
    exact (strictMono_slRescaledAngleSep hα).monotone (by positivity)
  have hle : slRescaledAngleSep α (Real.pi / 2) ≤ Real.pi / 2 := by
    by_contra! hgt
    obtain ⟨u₀, hu₀, hgu₀⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      (contDiff_one_slRescaledAngleSep hα).continuous.continuousOn
      ⟨by simpa [slRescaledAngleSep_zero] using (by positivity : (0 : ℝ) < Real.pi / 2), hgt⟩
    have hcos_pos : 0 < Real.cos u₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu₀.1], hu₀.2⟩
    have hcos_eq := (cos_and_sin_slRescaledAngleSep hα u₀).1
    rw [hgu₀, Real.cos_pi_div_two] at hcos_eq
    exact (div_pos hcos_pos (Real.sqrt_pos.mpr (slAngleDenomSep_pos hα u₀))).ne' hcos_eq.symm
  have hcos_pi2 : Real.cos (slRescaledAngleSep α (Real.pi / 2)) = 0 := by
    rw [(cos_and_sin_slRescaledAngleSep hα (Real.pi / 2)).1, Real.cos_pi_div_two, zero_div]
  have harccos := Real.arccos_cos h0 (hle.trans (by linarith [Real.pi_pos]))
  rw [hcos_pi2, Real.arccos_zero] at harccos
  exact harccos.symm

private lemma slRescaledAngleSep_pi {α : ℝ} (hα : 0 < α) :
    slRescaledAngleSep α Real.pi = Real.pi := by
  let f : ℝ → ℝ := fun s ↦ α / slAngleDenomSep α s
  have hf_cont : Continuous f :=
    continuous_const.div
      ((Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun s ↦ (slAngleDenomSep_pos hα s).ne'
  have hsymm : ∀ s, f (Real.pi - s) = f s := fun s ↦ by
    simp only [f, slAngleDenomSep, Real.cos_pi_sub, Real.sin_pi_sub, neg_sq]
  have h2 : (∫ s in (Real.pi / 2)..Real.pi, f s) = ∫ s in (0 : ℝ)..(Real.pi / 2), f s := by
    have hc := intervalIntegral.integral_comp_sub_left f Real.pi (a := Real.pi / 2) (b := Real.pi)
    rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun s _ ↦ (hsymm s).symm
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hf_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  change slRescaledAngleSep α (Real.pi / 2) + ∫ s in (Real.pi / 2)..Real.pi, f s =
    slRescaledAngleSep α Real.pi at hadj
  rw [h2, show (∫ s in (0 : ℝ)..(Real.pi / 2), f s) = slRescaledAngleSep α (Real.pi / 2) from rfl,
    slRescaledAngleSep_pi_div_two hα] at hadj
  linarith

/-- **High-energy spectral asymptotics (`lam → +∞`)**: for `a < b`, `0 ≤ θ₀`, `w, q ∈ L¹([a, b])`,
and `c_w > 0` with `c_w ≤ᵐ w` on `Icc a b`,
`Tendsto (fun lam ↦ weightedSLPruferPhase w q lam θ₀ a b b) atTop atTop`. -/
theorem tendsto_weightedSLPruferPhase_atTop {w q : ℝ → ℝ} {θ₀ a b c_w : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t) (hθ₀ : 0 ≤ θ₀) :
    Tendsto (fun lam ↦ weightedSLPruferPhase w q lam θ₀ a b b) atTop atTop := by
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hcomp : ∀ᶠ lam in atTop,
      slPruferPhase q (lam * c_w) a b b ≤ weightedSLPruferPhase w q lam θ₀ a b b := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    rw [← weightedSLPruferPhase_one_zero_eq hab.le hq hb_mem]
    refine weightedSLPruferPhase_le_weightedSLPruferPhase hw1 hq hw hq hθ₀ ?_ hb_mem
    filter_upwards [hw_lb] with t hwt
    simp only [Pi.one_apply, mul_one]
    nlinarith [hlam, hwt]
  have hlim : Tendsto (fun lam ↦ slPruferPhase q (lam * c_w) a b b) atTop atTop :=
    (tendsto_slPruferPhase_atTop hab hq).comp (tendsto_id.atTop_mul_const hc_w)
  exact tendsto_atTop_mono' atTop hcomp hlim

/-- **Low-energy spectral asymptotics (`lam → -∞`)**: for `a < b`, `θ₀ ∈ [0, π)`,
`w, q ∈ L¹([a, b])`, and `c_w > 0` with `c_w ≤ᵐ w` on `Icc a b`,
`Tendsto (fun lam ↦ weightedSLPruferPhase w q lam θ₀ a b b) atBot (𝓝 0)`. -/
theorem tendsto_weightedSLPruferPhase_atBot {w q : ℝ → ℝ} {θ₀ a b c_w : ℝ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hc_w : 0 < c_w) (hw_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c_w ≤ w t)
    (hθ₀ : θ₀ ∈ Ico 0 Real.pi) :
    Tendsto (fun lam ↦ weightedSLPruferPhase w q lam θ₀ a b b) atBot (𝓝 0) := by
  let Q : ℝ := ∫ t in Icc a b, |q t|
  have hQ_nn : 0 ≤ Q := integral_nonneg fun _ ↦ abs_nonneg _
  have hc0_pos : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos916_neg : Real.cos (9 * Real.pi / 16) < 0 := by
    rw [show 9 * Real.pi / 16 = Real.pi / 16 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]))
  let κ₀ : ℝ := max (16 * Q / Real.pi + 1)
    (max ((Real.pi / 2) / (Real.cos (3 * Real.pi / 8) * (b - a)) + 1)
      (if h : Real.pi / 2 < θ₀ then
        (-Real.cos θ₀) / ((-Real.cos (9 * Real.pi / 16)) * Real.sin θ₀) + 1
      else 1))
  have hκ₀_pos : 0 < κ₀ := by positivity
  let lam_cut : ℝ := -(κ₀ ^ 2 / c_w)
  have hmain : ∀ lam < lam_cut,
      weightedSLPruferPhase w q lam θ₀ a b b ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        0 ≤ Real.sin (weightedSLPruferPhase w q lam θ₀ a b b) ∧
        Real.sin (weightedSLPruferPhase w q lam θ₀ a b b) ≤
          1 / (Real.sqrt (-lam * c_w) * Real.cos (3 * Real.pi / 8)) := by
    intro lam hlam_lt
    have hlam_neg : lam < 0 := hlam_lt.trans_le (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hc_w.le))
    let κ := Real.sqrt (-lam * c_w)
    have hκ_gt : κ₀ < κ := by
      rw [← Real.sqrt_sq hκ₀_pos.le]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      dsimp only [lam_cut] at hlam_lt
      have h1 : κ₀ ^ 2 / c_w < -lam := by linarith
      exact (div_lt_iff₀ hc_w).mp h1
    have hκ : 0 < κ := hκ₀_pos.trans hκ_gt
    have hκ_sq : κ ^ 2 = -lam * c_w := Real.sq_sqrt (mul_nonneg (neg_pos.mpr hlam_neg).le hc_w.le)
    have hQκ_lt : Q / κ < Real.pi / 16 := by
      have h1 : 16 * Q / Real.pi + 1 < κ := (le_max_left _ _).trans_lt hκ_gt
      rw [div_lt_div_iff₀ hκ (by positivity)]
      have h2 := (div_lt_iff₀ Real.pi_pos).mp (by linarith : 16 * Q / Real.pi < κ)
      linarith
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hdrift_gt : Real.pi / 2 < κ * Real.cos (3 * Real.pi / 8) * (b - a) := by
      have h1 : (Real.pi / 2) / (Real.cos (3 * Real.pi / 8) * (b - a)) + 1 < κ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hκ_gt
      have hden : 0 < Real.cos (3 * Real.pi / 8) * (b - a) := mul_pos hc0_pos hba_pos
      have h2 := (div_lt_iff₀ hden).mp (by linarith : (Real.pi / 2) / (Real.cos (3 * Real.pi / 8) *
        (b - a)) < κ)
      linarith
    let θ := weightedSLPruferPhase w q lam θ₀ a b
    let φ : ℝ → ℝ := slRescaledAngleSep κ ∘ θ
    have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
      (absolutelyContinuousOnInterval_weightedSLPruferPhase hab.le hw hq lam θ₀).comp_of_contDiffAt
        fun _ _ ↦ (contDiff_one_slRescaledAngleSep hκ).contDiffAt
    have hφ_cont : ContinuousOn φ (Icc a b) := uIcc_of_le hab.le ▸ hφ_ac.continuousOn
    have hφa_lt : φ a < 9 * Real.pi / 16 := by
      have hθa : θ a = θ₀ := weightedSLPruferPhase_initial w q lam θ₀ a b
      dsimp only [φ, Function.comp_apply]; rw [hθa]
      by_cases hhalf : θ₀ ≤ Real.pi / 2
      · calc slRescaledAngleSep κ θ₀
            ≤ slRescaledAngleSep κ (Real.pi / 2) :=
              (strictMono_slRescaledAngleSep hκ).monotone hhalf
          _ = Real.pi / 2 := slRescaledAngleSep_pi_div_two hκ
          _ < 9 * Real.pi / 16 := by linarith [Real.pi_pos]
      · push Not at hhalf
        have hκ_init : (-Real.cos θ₀) / ((-Real.cos (9 * Real.pi / 16)) * Real.sin θ₀) < κ := by
          have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hκ_gt
          split_ifs at h1 with h
          · linarith
          · exact False.elim (h hhalf)
        have hθ₀_pos : 0 < θ₀ := by linarith [Real.pi_pos, hhalf]
        have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀.2
        have hcos_neg : Real.cos θ₀ < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hhalf (by linarith [hθ₀.2, Real.pi_pos])
        have hden_ge : κ * Real.sin θ₀ ≤ Real.sqrt (slAngleDenomSep κ θ₀) := by
          rw [← Real.sqrt_sq (mul_pos hκ hsin_pos).le]
          apply Real.sqrt_le_sqrt
          dsimp only [slAngleDenomSep]
          nlinarith [sq_nonneg (Real.cos θ₀)]
        have hdiv_lt : (-Real.cos θ₀) / Real.sqrt (slAngleDenomSep κ θ₀) <
            -Real.cos (9 * Real.pi / 16) := by
          have hm_pos : 0 < -Real.cos (9 * Real.pi / 16) := neg_pos.mpr hcos916_neg
          have hmul_pos : 0 < (-Real.cos (9 * Real.pi / 16)) * Real.sin θ₀ :=
            mul_pos hm_pos hsin_pos
          have hκ_mul : (-Real.cos θ₀) < κ * ((-Real.cos (9 * Real.pi / 16)) * Real.sin θ₀) :=
            (div_lt_iff₀ hmul_pos).mp hκ_init
          have hstep1 : (-Real.cos θ₀) / (κ * Real.sin θ₀) < -Real.cos (9 * Real.pi / 16) := by
            rw [div_lt_iff₀ (mul_pos hκ hsin_pos)]; linarith
          have hstep2 : (-Real.cos θ₀) / Real.sqrt (slAngleDenomSep κ θ₀) ≤
              (-Real.cos θ₀) / (κ * Real.sin θ₀) :=
            div_le_div_of_nonneg_left (neg_pos.mpr hcos_neg).le (mul_pos hκ hsin_pos) hden_ge
          exact hstep2.trans_lt hstep1
        have hcos_gt : Real.cos (9 * Real.pi / 16) < Real.cos (slRescaledAngleSep κ θ₀) := by
          rw [(cos_and_sin_slRescaledAngleSep hκ θ₀).1]
          rw [neg_div] at hdiv_lt
          linarith [hdiv_lt]
        have hmem_pi : slRescaledAngleSep κ θ₀ ∈ Icc 0 Real.pi :=
          ⟨(slRescaledAngleSep_zero κ) ▸ (strictMono_slRescaledAngleSep hκ).monotone hθ₀.1,
           (slRescaledAngleSep_pi hκ) ▸ (strictMono_slRescaledAngleSep hκ).monotone hθ₀.2.le⟩
        have hmem_916 : 9 * Real.pi / 16 ∈ Icc 0 Real.pi :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        exact (Real.strictAntiOn_cos.lt_iff_gt hmem_916 hmem_pi).mp hcos_gt
    have hcos_band : ∀ s : ℝ, s ∈ Icc (5 * Real.pi / 16) (5 * Real.pi / 8) →
        Real.cos (2 * s) ≤ -Real.cos (3 * Real.pi / 8) := fun s hs ↦ by
      have hrew : Real.cos (2 * s) = -Real.cos (2 * s - Real.pi) := by
        conv_lhs => rw [show 2 * s = (2 * s - Real.pi) + Real.pi by ring, Real.cos_add_pi]
      rw [hrew, neg_le_neg_iff, ← Real.cos_abs (2 * s - Real.pi)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hderiv_le : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b →
        (∀ s ∈ Icc c d, φ s ∈ Icc (5 * Real.pi / 16) (5 * Real.pi / 8)) →
        deriv φ ≤ᵐ[volume.restrict (Icc c d)]
          fun s ↦ -κ * Real.cos (3 * Real.pi / 8) + |q s| / κ := by
      intro c d hac hcd hdb hband
      have hae_ab := ae_mono (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl)
        (ae_hasDerivAt_weightedSLPruferPhase hab.le hw hq lam θ₀)
      have hw_cd : ∀ᵐ s ∂volume.restrict (Icc c d), c_w ≤ w s :=
        ae_mono (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl) hw_lb
      filter_upwards [hae_ab, hw_cd, ae_restrict_mem measurableSet_Icc] with s hθs hws hs_t
      have hdφ := (hasDerivAt_slRescaledAngleSep hκ (θ s)).comp s hθs
      rw [hdφ.deriv]
      obtain ⟨hcosφ, hsinφ⟩ := cos_and_sin_slRescaledAngleSep hκ (θ s)
      have hD_pos := slAngleDenomSep_pos hκ (θ s)
      have hD_ne : Real.cos (θ s) ^ 2 + κ ^ 2 * Real.sin (θ s) ^ 2 ≠ 0 := hD_pos.ne'
      have hstep1 : κ / slAngleDenomSep κ (θ s) *
          (Real.cos (θ s) ^ 2 + (lam * w s - q s) * Real.sin (θ s) ^ 2) ≤
          κ / slAngleDenomSep κ (θ s) *
            (Real.cos (θ s) ^ 2 + (-κ ^ 2 - q s) * Real.sin (θ s) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hκ.le hD_pos.le)
        have hlam_w : lam * w s ≤ -κ ^ 2 := by
          rw [hκ_sq]; nlinarith [hlam_neg, hws]
        nlinarith [sq_nonneg (Real.sin (θ s))]
      have hrew : κ / slAngleDenomSep κ (θ s) *
          (Real.cos (θ s) ^ 2 + (-κ ^ 2 - q s) * Real.sin (θ s) ^ 2) =
          κ * Real.cos (2 * φ s) - (q s / κ) * Real.sin (φ s) ^ 2 := by
        dsimp only [φ, Function.comp_apply]
        rw [Real.cos_two_mul', hcosφ, hsinφ, div_pow, div_pow, Real.sq_sqrt hD_pos.le]
        dsimp only [slAngleDenomSep, θ] at hD_ne ⊢
        field_simp [hD_ne, hκ.ne']; ring
      have hq_term : -(q s / κ) * Real.sin (φ s) ^ 2 ≤ |q s| / κ :=
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_neg, abs_div, abs_of_pos hκ, abs_of_nonneg (sq_nonneg (Real.sin (φ s)))]
          exact (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _)
            (div_nonneg (abs_nonneg _) hκ.le)).trans_eq (mul_one _)
      have hcos_neg_term : κ * Real.cos (2 * φ s) ≤ -κ * Real.cos (3 * Real.pi / 8) := by
        linarith [mul_le_mul_of_nonneg_left (hcos_band (φ s) (hband s hs_t)) hκ.le]
      linarith [hstep1, hrew, hq_term, hcos_neg_term]
    have hq_abs : IntegrableOn (fun s ↦ |q s|) (Icc a b) :=
      hq.norm.congr (Eventually.of_forall fun s ↦ Real.norm_eq_abs (q s))
    have hq_div_int : IntegrableOn (fun s ↦ |q s| / κ) (Icc a b) := hq_abs.div_const κ
    have hφ_lt_58 : ∀ x ∈ Icc a b, φ x < 5 * Real.pi / 8 := by
      by_contra! hge
      obtain ⟨x₀, hx₀, hx₀_ge⟩ := hge
      let S₂ : Set ℝ := Icc a b ∩ φ ⁻¹' Ici (5 * Real.pi / 8)
      have hS₂_cl : IsClosed S₂ :=
        hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS₂_bdd : BddBelow S₂ := ⟨a, fun s hs ↦ hs.1.1⟩
      let t₂ : ℝ := sInf S₂
      have ht₂_mem : t₂ ∈ S₂ := hS₂_cl.csInf_mem ⟨x₀, hx₀, hx₀_ge⟩ hS₂_bdd
      have ha_lt_t₂ : a < t₂ := ht₂_mem.1.1.lt_of_ne fun heq ↦ by
        linarith [show 5 * Real.pi / 8 ≤ φ a from heq ▸ ht₂_mem.2, hφa_lt, Real.pi_pos]
      have hlt_t₂ : ∀ s ∈ Ico a t₂, φ s < 5 * Real.pi / 8 := fun s hs ↦ by
        by_contra! hs_ge
        exact hs.2.not_ge (csInf_le hS₂_bdd ⟨⟨hs.1, hs.2.le.trans ht₂_mem.1.2⟩, hs_ge⟩)
      have : (𝓝[Ioo a t₂] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
        rw [closure_Ioo ha_lt_t₂.ne]; exact right_mem_Icc.mpr ha_lt_t₂.le
      have hφ_t₂ : φ t₂ = 5 * Real.pi / 8 := le_antisymm
        (le_of_tendsto (((hφ_cont t₂ ht₂_mem.1).mono (s := Ioo a t₂) fun s hs ↦
          ⟨hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩).tendsto)
          (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo a t₂) ↦
            (hlt_t₂ s ⟨hs.1.le, hs.2⟩).le)) ht₂_mem.2
      let S₁ : Set ℝ := Icc a t₂ ∩ φ ⁻¹' Iic (9 * Real.pi / 16)
      have hS₁_cl : IsClosed S₁ :=
        (hφ_cont.mono (Icc_subset_Icc_right ht₂_mem.1.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      have hS₁_bdd : BddAbove S₁ := ⟨t₂, fun s hs ↦ hs.1.2⟩
      let t₁ : ℝ := sSup S₁
      have ht₁_mem : t₁ ∈ S₁ := hS₁_cl.csSup_mem
        ⟨a, left_mem_Icc.mpr ha_lt_t₂.le, hφa_lt.le⟩ hS₁_bdd
      have ht₁_lt_t₂ : t₁ < t₂ := ht₁_mem.1.2.lt_of_ne fun heq ↦ by
        linarith [show φ t₂ ≤ 9 * Real.pi / 16 from heq ▸ ht₁_mem.2, hφ_t₂, Real.pi_pos]
      have hgt_t₁ : ∀ s ∈ Ioc t₁ t₂, 9 * Real.pi / 16 < φ s := fun s hs ↦ by
        by_contra! hs_le
        exact hs.1.not_ge (le_csSup hS₁_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hs_le⟩)
      have : (𝓝[Ioo t₁ t₂] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
        rw [closure_Ioo ht₁_lt_t₂.ne]; exact left_mem_Icc.mpr ht₁_lt_t₂.le
      have hφ_t₁ : φ t₁ = 9 * Real.pi / 16 := le_antisymm ht₁_mem.2
        (ge_of_tendsto (((hφ_cont t₁ ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₂_mem.1.2⟩).mono
          (s := Ioo t₁ t₂) fun s hs ↦
          ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩).tendsto)
          (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo t₁ t₂) ↦
            (hgt_t₁ s ⟨hs.1, hs.2.le⟩).le))
      have hband : ∀ s ∈ Icc t₁ t₂, φ s ∈ Icc (5 * Real.pi / 16) (5 * Real.pi / 8) := fun s hs ↦ by
        have hlow : 9 * Real.pi / 16 ≤ φ s := hs.1.eq_or_lt.elim (fun h ↦ h ▸ hφ_t₁.ge)
          fun h ↦ (hgt_t₁ s ⟨h, hs.2⟩).le
        have hhigh : φ s ≤ 5 * Real.pi / 8 := hs.2.eq_or_lt.elim (fun h ↦ h ▸ hφ_t₂.le)
          fun h ↦ (hlt_t₂ s ⟨ht₁_mem.1.1.trans hs.1, h⟩).le
        exact ⟨by linarith [Real.pi_pos, hlow], hhigh⟩
      have hφ_ac_sub : AbsolutelyContinuousOnInterval φ t₁ t₂ :=
        hφ_ac.mono (by rw [uIcc_of_le ht₁_lt_t₂.le, uIcc_of_le hab.le]
                       exact Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2)
      have hae_sub : deriv φ ≤ᵐ[volume.restrict (Icc t₁ t₂)] fun s ↦ |q s| / κ :=
        (hderiv_le ht₁_mem.1.1 ht₁_lt_t₂.le ht₂_mem.1.2 hband).mono fun s hs ↦
          hs.trans (by linarith [mul_pos hκ hc0_pos])
      have hdom_iv : IntervalIntegrable (fun s ↦ |q s| / κ) volume t₁ t₂ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_lt_t₂.le).mpr
          (hq_div_int.mono_set (Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2))
      have hint_diff : φ t₂ - φ t₁ ≤ ∫ s in t₁..t₂, |q s| / κ := by
        rw [← hφ_ac_sub.integral_deriv_eq_sub]
        exact intervalIntegral.integral_mono_ae_restrict ht₁_lt_t₂.le
          hφ_ac_sub.intervalIntegrable_deriv hdom_iv hae_sub
      have hint_Q : (∫ s in t₁..t₂, |q s| / κ) ≤ Q / κ := by
        rw [intervalIntegral.integral_div]
        refine div_le_div_of_nonneg_right ?_ hκ.le
        rw [intervalIntegral.integral_of_le ht₁_lt_t₂.le]
        exact setIntegral_mono_set hq_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((Ioc_subset_Icc_self.trans
            (Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2)).eventuallySubset)
      linarith [hφ_t₁, hφ_t₂, hint_diff, hint_Q, hQκ_lt]
    have hφb_lt : φ b < 3 * Real.pi / 8 := by
      by_contra! hge_38
      by_cases hex_low : ∃ x ∈ Icc a b, φ x ≤ 5 * Real.pi / 16
      · let S₁ : Set ℝ := Icc a b ∩ φ ⁻¹' Iic (5 * Real.pi / 16)
        have hS₁_cl : IsClosed S₁ :=
          hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hS₁_bdd : BddAbove S₁ := ⟨b, fun s hs ↦ hs.1.2⟩
        let t₁ : ℝ := sSup S₁
        have ht₁_mem : t₁ ∈ S₁ := hS₁_cl.csSup_mem hex_low hS₁_bdd
        have ht₁_lt_b : t₁ < b := ht₁_mem.1.2.lt_of_ne fun heq ↦ by
          linarith [show φ b ≤ 5 * Real.pi / 16 from heq ▸ ht₁_mem.2, hge_38, Real.pi_pos]
        have hgt_t₁ : ∀ s ∈ Ioc t₁ b, 5 * Real.pi / 16 < φ s := fun s hs ↦ by
          by_contra! hs_le
          exact hs.1.not_ge (le_csSup hS₁_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hs_le⟩)
        have : (𝓝[Ioo t₁ b] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
          rw [closure_Ioo ht₁_lt_b.ne]; exact left_mem_Icc.mpr ht₁_lt_b.le
        have hφ_t₁ : φ t₁ = 5 * Real.pi / 16 := le_antisymm ht₁_mem.2
          (ge_of_tendsto (((hφ_cont t₁ ht₁_mem.1).mono (s := Ioo t₁ b) fun s hs ↦
            ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le⟩).tendsto)
            (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo t₁ b) ↦
              (hgt_t₁ s ⟨hs.1, hs.2.le⟩).le))
        let S₂ : Set ℝ := Icc t₁ b ∩ φ ⁻¹' Ici (3 * Real.pi / 8)
        have hS₂_cl : IsClosed S₂ :=
          (hφ_cont.mono (Icc_subset_Icc_left ht₁_mem.1.1)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici
        have hS₂_bdd : BddBelow S₂ := ⟨t₁, fun s hs ↦ hs.1.1⟩
        let t₂ : ℝ := sInf S₂
        have ht₂_mem : t₂ ∈ S₂ :=
          hS₂_cl.csInf_mem ⟨b, right_mem_Icc.mpr ht₁_lt_b.le, hge_38⟩ hS₂_bdd
        have ht₁_lt_t₂ : t₁ < t₂ := ht₂_mem.1.1.lt_of_ne fun heq ↦ by
          linarith [show 3 * Real.pi / 8 ≤ φ t₁ from heq ▸ ht₂_mem.2, hφ_t₁, Real.pi_pos]
        have hlt_t₂ : ∀ s ∈ Ico t₁ t₂, φ s < 3 * Real.pi / 8 := fun s hs ↦ by
          by_contra! hs_ge
          exact hs.2.not_ge (csInf_le hS₂_bdd ⟨⟨hs.1, hs.2.le.trans ht₂_mem.1.2⟩, hs_ge⟩)
        have : (𝓝[Ioo t₁ t₂] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
          rw [closure_Ioo ht₁_lt_t₂.ne]; exact right_mem_Icc.mpr ht₁_lt_t₂.le
        have hφ_t₂ : φ t₂ = 3 * Real.pi / 8 := le_antisymm
          (le_of_tendsto (((hφ_cont t₂ ⟨ht₁_mem.1.1.trans ht₂_mem.1.1, ht₂_mem.1.2⟩).mono
            (s := Ioo t₁ t₂) fun s hs ↦
            ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩).tendsto)
            (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo t₁ t₂) ↦
              (hlt_t₂ s ⟨hs.1.le, hs.2⟩).le)) ht₂_mem.2
        have hband : ∀ s ∈ Icc t₁ t₂, φ s ∈ Icc (5 * Real.pi / 16) (5 * Real.pi / 8) :=
          fun s hs ↦ by
            have hlow : 5 * Real.pi / 16 ≤ φ s := hs.1.eq_or_lt.elim (fun h ↦ h ▸ hφ_t₁.ge)
              fun h ↦ (hgt_t₁ s ⟨h, hs.2.trans ht₂_mem.1.2⟩).le
            have hhigh : φ s ≤ 3 * Real.pi / 8 := hs.2.eq_or_lt.elim (fun h ↦ h ▸ hφ_t₂.le)
              fun h ↦ (hlt_t₂ s ⟨hs.1, h⟩).le
            exact ⟨hlow, by linarith [Real.pi_pos, hhigh]⟩
        have hφ_ac_sub : AbsolutelyContinuousOnInterval φ t₁ t₂ :=
          hφ_ac.mono (by rw [uIcc_of_le ht₁_lt_t₂.le, uIcc_of_le hab.le]
                         exact Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2)
        have hae_sub : deriv φ ≤ᵐ[volume.restrict (Icc t₁ t₂)] fun s ↦ |q s| / κ :=
          (hderiv_le ht₁_mem.1.1 ht₁_lt_t₂.le ht₂_mem.1.2 hband).mono fun s hs ↦
            hs.trans (by linarith [mul_pos hκ hc0_pos])
        have hdom_iv : IntervalIntegrable (fun s ↦ |q s| / κ) volume t₁ t₂ :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_lt_t₂.le).mpr
            (hq_div_int.mono_set (Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2))
        have hint_diff : φ t₂ - φ t₁ ≤ ∫ s in t₁..t₂, |q s| / κ := by
          rw [← hφ_ac_sub.integral_deriv_eq_sub]
          exact intervalIntegral.integral_mono_ae_restrict ht₁_lt_t₂.le
            hφ_ac_sub.intervalIntegrable_deriv hdom_iv hae_sub
        have hint_Q : (∫ s in t₁..t₂, |q s| / κ) ≤ Q / κ := by
          rw [intervalIntegral.integral_div]
          refine div_le_div_of_nonneg_right ?_ hκ.le
          rw [intervalIntegral.integral_of_le ht₁_lt_t₂.le]
          exact setIntegral_mono_set hq_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((Ioc_subset_Icc_self.trans
              (Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2)).eventuallySubset)
        linarith [hφ_t₁, hφ_t₂, hint_diff, hint_Q, hQκ_lt]
      · push Not at hex_low
        have hband : ∀ s ∈ Icc a b, φ s ∈ Icc (5 * Real.pi / 16) (5 * Real.pi / 8) := fun s hs ↦
          ⟨(hex_low s hs).le, (hφ_lt_58 s hs).le⟩
        have hdom_iv : IntervalIntegrable (fun s ↦ -κ * Real.cos (3 * Real.pi / 8) + |q s| / κ)
            volume a b :=
          intervalIntegrable_const.add
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hq_div_int)
        have hint_diff :
            φ b - φ a ≤ ∫ s in a..b, (-κ * Real.cos (3 * Real.pi / 8) + |q s| / κ) := by
          rw [← hφ_ac.integral_deriv_eq_sub]
          exact intervalIntegral.integral_mono_ae_restrict hab.le
            hφ_ac.intervalIntegrable_deriv hdom_iv (hderiv_le le_rfl hab.le le_rfl hband)
        have hint_eval : (∫ s in a..b, (-κ * Real.cos (3 * Real.pi / 8) + |q s| / κ)) =
            -κ * Real.cos (3 * Real.pi / 8) * (b - a) + Q / κ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hq_div_int),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
            intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
          ring
        linarith [hφa_lt, hge_38, hint_diff, hint_eval, hdrift_gt, hQκ_lt, Real.pi_pos]
    have hθb_pos : 0 < θ b :=
      weightedSLPruferPhase_pos_of_mem_Ioc hw hq hθ₀.1 ⟨hab, le_rfl⟩
    have hθb_lt : θ b < Real.pi / 2 := by
      by_contra! hge
      have hmono_b := (strictMono_slRescaledAngleSep hκ).monotone hge
      rw [slRescaledAngleSep_pi_div_two hκ] at hmono_b
      dsimp only [φ, Function.comp_apply] at hφb_lt
      linarith [Real.pi_pos]
    have hφb_pos : 0 < φ b := by
      simpa only [φ, Function.comp_apply, slRescaledAngleSep_zero] using
        strictMono_slRescaledAngleSep hκ hθb_pos
    have hcos_φb : Real.cos (3 * Real.pi / 8) ≤ Real.cos (φ b) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφb_pos.le (by linarith [Real.pi_pos]) hφb_lt.le
    obtain ⟨hcosφ, hsinφ⟩ := cos_and_sin_slRescaledAngleSep hκ (θ b)
    have hR_pos : 0 < Real.sqrt (slAngleDenomSep κ (θ b)) :=
      Real.sqrt_pos.mpr (slAngleDenomSep_pos hκ (θ b))
    have hcross : κ * Real.cos (φ b) * Real.sin (θ b) = Real.sin (φ b) * Real.cos (θ b) := by
      dsimp only [φ, Function.comp_apply]; rw [hcosφ, hsinφ]; field_simp [hR_pos.ne']
    have hsinθ_nn : 0 ≤ Real.sin (θ b) :=
      (Real.sin_pos_of_pos_of_lt_pi hθb_pos (by linarith [Real.pi_pos])).le
    have hprod_le : Real.sin (φ b) * Real.cos (θ b) ≤ 1 :=
      (mul_le_mul (Real.sin_le_one _) (Real.cos_le_one _)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθb_lt⟩).le zero_le_one).trans_eq
        (mul_one 1)
    have hsinθ_le : Real.sin (θ b) ≤ 1 / (κ * Real.cos (3 * Real.pi / 8)) := by
      rw [le_div_iff₀ (mul_pos hκ hc0_pos)]
      calc Real.sin (θ b) * (κ * Real.cos (3 * Real.pi / 8))
          ≤ Real.sin (θ b) * (κ * Real.cos (φ b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_φb hκ.le) hsinθ_nn
        _ = κ * Real.cos (φ b) * Real.sin (θ b) := by ring
        _ = Real.sin (φ b) * Real.cos (θ b) := hcross
        _ ≤ 1 := hprod_le
    exact ⟨⟨by linarith [Real.pi_pos], hθb_lt.le⟩, hsinθ_nn, hsinθ_le⟩
  have hsin_lim : Tendsto (fun lam ↦ Real.sin (weightedSLPruferPhase w q lam θ₀ a b b))
      atBot (𝓝 0) := by
    have hsqrt_bot : Tendsto (fun lam : ℝ ↦ Real.sqrt (-lam * c_w)) atBot atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_neg_atBot_atTop.atTop_mul_const hc_w)
    have hrhs_lim :
        Tendsto (fun lam : ℝ ↦ 1 / (Real.sqrt (-lam * c_w) * Real.cos (3 * Real.pi / 8)))
          atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_bot.atTop_mul_const hc0_pos)
    exact squeeze_zero' ((eventually_lt_atBot lam_cut).mono fun lam h ↦ (hmain lam h).2.1)
      ((eventually_lt_atBot lam_cut).mono fun lam h ↦ (hmain lam h).2.2) hrhs_lim
  have harcsin_lim : Tendsto
      (Real.arcsin ∘ fun lam ↦ Real.sin (weightedSLPruferPhase w q lam θ₀ a b b)) atBot (𝓝 0) := by
    rw [← Real.arcsin_zero]; exact (Real.continuous_arcsin.tendsto 0).comp hsin_lim
  exact harcsin_lim.congr' ((eventually_lt_atBot lam_cut).mono fun lam h ↦
    Real.arcsin_sin (hmain lam h).1.1 (hmain lam h).1.2)

/-- **Hypothesis-sharpness witness**: at the initial endpoint `x = a`,
`lam ↦ weightedSLPruferPhase 1 0 lam θ₀ 0 1 0` is constant (`θ₀`) and hence NOT strictly
monotone. -/
theorem not_strictMono_weightedSLPruferPhase_initial (θ₀ : ℝ) :
    ¬ StrictMono (fun lam ↦ weightedSLPruferPhase 1 0 lam θ₀ 0 1 0) := by
  intro hsm
  have hlt := hsm zero_lt_one
  simp at hlt

end Asymptotics

end ODE
