/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DichotomyInequality
public import PaperLib.Analysis.ODE.NonautonomousDichotomy.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Nonautonomous Green Operator, Half-Line Variation of Constants, and Kernel Shift

Banach-space nonautonomous Green kernel, whole-line Green operator, half-line variation-of-constants
characterizations, and the Tonelli exponential kernel shift inequality:

* `ODE.nonautGreenKernel`, `ODE.nonautGreenOp`, `ODE.integrable_nonautGreenKernel_apply`,
  `ODE.nonautGreenOp_add`, `ODE.nonautGreenOp_sub`: the two-parameter Green kernel `k(t, s)` and
  whole-line Green operator `∫ s : ℝ, nonautGreenKernel A P t s (φ s)` for a continuous linear
  family `A : ℝ → E →L[ℝ] E` and projection family `P : ℝ → E →L[ℝ] E`.
* `ODE.norm_nonautGreenOp_le`, `ODE.hasDerivAt_nonautGreenOp`: kernel norm bound and
  differentiation formula `(nonautGreenOp A P φ)' t = A t (nonautGreenOp A P φ t) + φ t`.
* `ODE.eq_nonautGreenOp_of_hasDerivAt_of_bdd`: uniqueness of `nonautGreenOp A P φ` among
  globally bounded solutions under a nonuniform exponential dichotomy.
* `ODE.eq_halfLine_green_of_hasDerivAt_Ici`, `ODE.hasDerivAt_halfLine_green_Ici`,
  `ODE.eq_halfLine_green_of_hasDerivAt_Iic`, `ODE.hasDerivAt_halfLine_green_Iic`: forward and
  backward half-line variation-of-constants characterizations on `[t₀, ∞)` and `(-∞, t₀]`.
* `ODE.expKernelOp_shift_le`: Tonelli exponential kernel shift bound
  `expKernelOp (α - δ) r t ≤ (α / (α - δ)) * M` for `0 < δ < α` and nonnegative `r`.

## References

* Weijie Lu, Manuel Pinto, Y-H Xia, *Higher regularity of homeomorphisms in the Hartman-Grobman
  theorem and a conjecture on its sharpness*, arXiv:2201.12945 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ODE

/-! ### 1. Exponential Kernel Shift Inequality -/

section ExpKernelShift

private lemma integral_exp_mul_Iic_eval {c : ℝ} (hc : 0 < c) :
    (∫ v in Iic (0 : ℝ), Real.exp (c * v)) = 1 / c := by
  have hc_lt : -c < 0 := neg_lt_zero.mpr hc
  have heq : (∫ v in Iic (0 : ℝ), Real.exp (c * v)) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-c * v) := by
    have h0 := integral_comp_neg_Ioi (0 : ℝ) (fun v ↦ Real.exp (c * v))
    rw [neg_zero] at h0
    rw [← h0]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by congr 1; ring
  rw [heq, integral_exp_mul_Ioi hc_lt 0, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private lemma integrable_exp_neg_mul_abs' {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ ↦ Real.exp (-a * |v|)) := by
  simpa only [neg_mul] using TauCeti.integrable_exp_neg_mul_abs ha

private lemma integral_exp_neg_mul_abs_conv_aux {b α x : ℝ} (hb : 0 < b) (hba : b < α)
    (hx : 0 ≤ x) :
    (∫ v : ℝ, Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) =
      (2 * α * Real.exp (-b * x) - 2 * b * Real.exp (-α * x)) / (α ^ 2 - b ^ 2) := by
  have ha : 0 < α := hb.trans hba
  have hab2 : α ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  have hba0 : α - b ≠ 0 := by linarith
  have hab0 : α + b ≠ 0 := by linarith
  have hab_pos : 0 < α + b := by positivity
  have hint_all : Integrable (fun v : ℝ ↦ Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) := by
    have h1 := (integrable_exp_neg_mul_abs' ha).bdd_mul
      (c := 1) (f := fun v : ℝ ↦ Real.exp (-b * |x - v|)) (by fun_prop) (.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (abs_nonneg _))
    exact h1
  -- Split `univ` into `Iic 0`, `Ioc 0 x`, `Ioi x`.
  have hpart1 : (Iic (0 : ℝ) ∪ Ioc 0 x) ∪ Ioi x = univ := by
    ext v; simp only [mem_union, mem_Iic, mem_Ioc, mem_Ioi, mem_univ, iff_true]
    rcases le_or_gt v 0 with hv0 | hv0
    · exact Or.inl (Or.inl hv0)
    · rcases le_or_gt v x with hvx | hvx
      · exact Or.inl (Or.inr ⟨hv0, hvx⟩)
      · exact Or.inr hvx
  have hdisj1 : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1
  have hdisj2 : Disjoint (Iic (0 : ℝ) ∪ Ioc 0 x) (Ioi x) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1
      · linarith [h1.out, h2.out]
      · linarith [h1.2, h2.out]
  have hsplit : (∫ v : ℝ, Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) =
      (∫ v in Iic (0 : ℝ), Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) +
      (∫ v in Ioc 0 x, Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) +
      (∫ v in Ioi x, Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) := by
    rw [← setIntegral_univ, ← hpart1,
      setIntegral_union hdisj2 measurableSet_Ioi
        (hint_all.integrableOn) (hint_all.integrableOn),
      setIntegral_union hdisj1 measurableSet_Ioc
        (hint_all.integrableOn) (hint_all.integrableOn)]
  have hIic : (∫ v in Iic (0 : ℝ), Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) =
      Real.exp (-b * x) / (α + b) := by
    have hrew : (∫ v in Iic (0 : ℝ), Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) =
        ∫ v in Iic (0 : ℝ), Real.exp (-b * x) * Real.exp ((α + b) * v) := by
      refine setIntegral_congr_fun measurableSet_Iic fun v hv ↦ ?_
      rw [abs_of_nonneg (by linarith [hv.out]), abs_of_nonpos hv, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hrew, integral_const_mul, integral_exp_mul_Iic_eval hab_pos]
    ring
  have hIoc : (∫ v in Ioc 0 x, Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) =
      (Real.exp (-b * x) - Real.exp (-α * x)) / (α - b) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hrew : (∫ v in (0 : ℝ)..x, Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) =
        ∫ v in (0 : ℝ)..x, Real.exp (-b * x) * Real.exp (-(α - b) * v) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hx] at hv
      rw [abs_of_nonneg (sub_nonneg.mpr hv.2), abs_of_nonneg hv.1, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hd : ∀ v : ℝ, HasDerivAt (fun r : ℝ ↦ -Real.exp (-(α - b) * r) / (α - b))
        (Real.exp (-(α - b) * v)) v := fun v ↦ by
      have h1 := (((hasDerivAt_id v).const_mul (-(α - b))).exp).neg.div_const (α - b)
      refine h1.congr_deriv ?_
      simp only [id_eq]
      field_simp
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
        ((by fun_prop : Continuous _).intervalIntegrable 0 x)]
    have h_exp : Real.exp (-b * x) * Real.exp (-(α - b) * x) = Real.exp (-α * x) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [mul_zero, Real.exp_zero]
    calc Real.exp (-b * x) * (-Real.exp (-(α - b) * x) / (α - b) - -1 / (α - b))
        = (Real.exp (-b * x) - Real.exp (-b * x) * Real.exp (-(α - b) * x)) / (α - b) := by
            ring
      _ = (Real.exp (-b * x) - Real.exp (-α * x)) / (α - b) := by rw [h_exp]
  have hIoi : (∫ v in Ioi x, Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) =
      Real.exp (-α * x) / (α + b) := by
    have hrew : (∫ v in Ioi x, Real.exp (-b * |x - v|) * Real.exp (-α * |v|)) =
        ∫ v in Ioi x, Real.exp (b * x) * Real.exp (-(α + b) * v) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hvx : x < v := hv
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvx.le),
        abs_of_nonneg (hx.trans hvx.le), ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hrew, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hab_pos) x]
    have h_exp : Real.exp (b * x) * Real.exp (-(α + b) * x) = Real.exp (-α * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [neg_div_neg_eq, ← mul_div_assoc, h_exp]
  rw [hsplit, hIic, hIoc, hIoi]
  field_simp [hab2, hba0, hab0]
  ring

private lemma exp_shift_kernel_identity {b α t s : ℝ} (hb : 0 < b) (hba : b < α) :
    Real.exp (-b * |t - s|) =
      (b / α) * Real.exp (-α * |t - s|) +
        ((α ^ 2 - b ^ 2) / (2 * α)) *
          ∫ u : ℝ, Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|) := by
  have ha : 0 < α := hb.trans hba
  have hab2 : α ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  have hsub : (∫ u : ℝ, Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|)) =
      ∫ v : ℝ, Real.exp (-b * |(|t - s|) - v|) * Real.exp (-α * |v|) := by
    have h1 : (∫ u : ℝ, Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|)) =
        ∫ v : ℝ, Real.exp (-b * |(t - s) - v|) * Real.exp (-α * |v|) := by
      have htr := integral_add_right_eq_self
        (μ := volume) (fun u : ℝ ↦ Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|)) s
      refine htr.symm.trans (integral_congr_ae (.of_forall fun v ↦ ?_))
      dsimp only
      rw [show t - (v + s) = t - s - v by ring, add_sub_cancel_right]
    rcases le_total 0 (t - s) with hts | hts
    · rw [abs_of_nonneg hts]; exact h1
    · rw [abs_of_nonpos hts, h1]
      rw [← integral_neg_eq_self
        (fun v : ℝ ↦ Real.exp (-b * |(t - s) - v|) * Real.exp (-α * |v|))]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      have heq1 : |t - s - -v| = |-(t - s) - v| := by
        rw [show t - s - -v = -(-(t - s) - v) by ring, abs_neg]
      have heq2 : |-v| = |v| := abs_neg v
      dsimp only; rw [heq1, heq2]
  rw [hsub, integral_exp_neg_mul_abs_conv_aux hb hba (abs_nonneg (t - s))]
  field_simp [ha.ne', hab2]
  ring

/-- **Exponential kernel shift inequality**: if `0 < δ < α`, `r ≥ 0` on `ℝ` satisfies
`Integrable (fun s ↦ Real.exp (-α * |t - s|) * r s)` and `expKernelOp α r t ≤ M` for all `t : ℝ`,
then `r` is locally integrable on `ℝ`, `s ↦ Real.exp (-(α - δ) * |t - s|) * r s` is integrable
for all `t : ℝ`, and `expKernelOp (α - δ) r t ≤ (α / (α - δ)) * M` for all `t : ℝ`. -/
theorem expKernelOp_shift_le {α δ M : ℝ} (hδ : 0 < δ) (hδα : δ < α) {r : ℝ → ℝ}
    (hr_meas : AEStronglyMeasurable r volume) (hr₀ : ∀ s : ℝ, 0 ≤ r s)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (hr_bdd : ∀ t : ℝ, expKernelOp α r t ≤ M) :
    LocallyIntegrable r volume ∧
      (∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-(α - δ) * |t - s|) * r s)) ∧
      (∀ t : ℝ, expKernelOp (α - δ) r t ≤ (α / (α - δ)) * M) := by
  set b : ℝ := α - δ with hb_def
  have hb : 0 < b := sub_pos.mpr hδα
  have hba : b < α := sub_lt_self α hδ
  have ha : 0 < α := hb.trans hba
  have hab2 : 0 < α ^ 2 - b ^ 2 := by nlinarith
  have hM0 : 0 ≤ M := (expKernelOp_nonneg (Eventually.of_forall hr₀) 0).trans (hr_bdd 0)
  have hlin_int (t : ℝ) :
      (∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-b * |t - s|) * r s)) ≤
        ENNReal.ofReal ((α / b) * M) := by
    let c₁ : ℝ := b / α
    let c₂ : ℝ := (α ^ 2 - b ^ 2) / (2 * α)
    have hc₁ : 0 ≤ c₁ := by positivity
    have hc₂ : 0 ≤ c₂ := by positivity
    let f : ℝ → ℝ → ℝ≥0∞ := fun s u ↦
      ENNReal.ofReal (Real.exp (-b * |t - u|) * (Real.exp (-α * |u - s|) * r s))
    have hf_meas : AEMeasurable (Function.uncurry f) (volume.prod volume) := by
      have hm1 : Continuous
          (fun p : ℝ × ℝ ↦ Real.exp (-b * |t - p.2|) * Real.exp (-α * |p.2 - p.1|)) :=
        by fun_prop
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ r p.1) (volume.prod volume) :=
        hr_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hmul : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ Real.exp (-b * |t - p.2|) * (Real.exp (-α * |p.2 - p.1|) * r p.1))
          (volume.prod volume) :=
        (hm1.aestronglyMeasurable.mul hm2).congr (.of_forall fun p ↦ by
          simp only [Pi.mul_apply, mul_assoc])
      exact hmul.aemeasurable.ennreal_ofReal
    have hpt (s : ℝ) : ENNReal.ofReal (Real.exp (-b * |t - s|) * r s) =
        ENNReal.ofReal (c₁ * (Real.exp (-α * |t - s|) * r s)) +
        ENNReal.ofReal c₂ * ∫⁻ u : ℝ, ENNReal.ofReal
          (Real.exp (-b * |t - u|) * (Real.exp (-α * |u - s|) * r s)) := by
      have hrs : 0 ≤ r s := hr₀ s
      have hid := congrArg (· * r s) (exp_shift_kernel_identity (t := t) (s := s) hb hba)
      have hker_int :
          Integrable (fun u : ℝ ↦ Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|)) := by
        have h1 := ((integrable_exp_neg_mul_abs' hb).comp_sub_left t).bdd_mul
          (c := 1) (f := fun u : ℝ ↦ Real.exp (-α * |u - s|)) (by fun_prop)
          (.of_forall fun u ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))
        refine h1.congr (.of_forall fun u ↦ ?_)
        dsimp only; rw [mul_comm (Real.exp (-α * |u - s|))]
      have hlint : ∫⁻ u : ℝ, ENNReal.ofReal
            (Real.exp (-b * |t - u|) * (Real.exp (-α * |u - s|) * r s)) =
          ENNReal.ofReal ((∫ u : ℝ, Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|)) * r s) := by
        rw [← integral_mul_const]
        have hrew : (fun u : ℝ ↦ ENNReal.ofReal
              (Real.exp (-b * |t - u|) * (Real.exp (-α * |u - s|) * r s))) =
            fun u : ℝ ↦ ENNReal.ofReal
              (Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|) * r s) := by
          ext u; rw [mul_assoc]
        rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (hker_int.mul_const (r s))
          (.of_forall fun _ ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hrs)]
      rw [hlint, ← ENNReal.ofReal_mul hc₂,
        ← ENNReal.ofReal_add (mul_nonneg hc₁ (mul_nonneg (Real.exp_nonneg _) hrs))
          (mul_nonneg hc₂ (mul_nonneg (integral_nonneg fun _ ↦
            mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hrs))]
      congr 1
      calc Real.exp (-b * |t - s|) * r s
          = (c₁ * Real.exp (-α * |t - s|) +
              c₂ * ∫ u : ℝ, Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|)) * r s := hid
        _ = c₁ * (Real.exp (-α * |t - s|) * r s) +
              c₂ * ((∫ u : ℝ, Real.exp (-b * |t - u|) * Real.exp (-α * |u - s|)) * r s) := by
            ring
    have hfirst : (∫⁻ s : ℝ, ENNReal.ofReal (c₁ * (Real.exp (-α * |t - s|) * r s))) ≤
        ENNReal.ofReal (c₁ * M) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hr_int t).const_mul c₁)
        (.of_forall fun s ↦ mul_nonneg hc₁ (mul_nonneg (Real.exp_nonneg _) (hr₀ s))),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr_bdd t) hc₁)
    have hton : (∫⁻ s : ℝ, ∫⁻ u : ℝ, ENNReal.ofReal
          (Real.exp (-b * |t - u|) * (Real.exp (-α * |u - s|) * r s))) =
        ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-b * |t - u|)) *
          ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-α * |u - s|) * r s) := by
      rw [lintegral_lintegral_swap hf_meas]
      refine lintegral_congr fun u ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun s ↦ ?_
      dsimp only [f]
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hton_le : (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-b * |t - u|)) *
          ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-α * |u - s|) * r s)) ≤
        ENNReal.ofReal (2 / b * M) := by
      have h1 : ∀ u : ℝ, (∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-α * |u - s|) * r s)) ≤
          ENNReal.ofReal M := fun u ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hr_int u)
          (.of_forall fun s ↦ mul_nonneg (Real.exp_nonneg _) (hr₀ s))]
        exact ENNReal.ofReal_le_ofReal (hr_bdd u)
      calc (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-b * |t - u|)) *
            ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-α * |u - s|) * r s))
          ≤ ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-b * |t - u|)) * ENNReal.ofReal M :=
            lintegral_mono fun u ↦ mul_le_mul_of_nonneg_left (h1 u) bot_le
        _ = ENNReal.ofReal M * ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-b * |t - u|)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun _ ↦ mul_comm _ _
        _ = ENNReal.ofReal M * ENNReal.ofReal (2 / b) := by
            congr 1
            have hlt : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-b * |x|))) =
                ENNReal.ofReal (2 / b) := by
              simpa only [one_mul, neg_mul, mul_one] using
                TauCeti.lintegral_ofReal_mul_exp_neg_mul_abs hb 1
            exact (lintegral_sub_left_eq_self
              (fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-b * |v|))) t).trans hlt
        _ = ENNReal.ofReal (2 / b * M) := by
            rw [← ENNReal.ofReal_mul hM0, mul_comm]
    calc (∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-b * |t - s|) * r s))
        = (∫⁻ s : ℝ, ENNReal.ofReal (c₁ * (Real.exp (-α * |t - s|) * r s))) +
            ENNReal.ofReal c₂ * ∫⁻ s : ℝ, ∫⁻ u : ℝ, ENNReal.ofReal
              (Real.exp (-b * |t - u|) * (Real.exp (-α * |u - s|) * r s)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left']
          · refine lintegral_congr hpt
          · have hcont_c : Continuous fun s : ℝ ↦ c₁ * Real.exp (-α * |t - s|) := by fun_prop
            have hm_c : AEStronglyMeasurable
                (fun s : ℝ ↦ c₁ * (Real.exp (-α * |t - s|) * r s)) volume :=
              (hcont_c.aestronglyMeasurable.mul hr_meas).congr
                (.of_forall fun s ↦ by simp only [Pi.mul_apply, mul_assoc])
            exact hm_c.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (c₁ * M) + ENNReal.ofReal c₂ * ENNReal.ofReal (2 / b * M) :=
          add_le_add hfirst (mul_le_mul_of_nonneg_left (hton.trans_le hton_le) bot_le)
      _ = ENNReal.ofReal ((α / b) * M) := by
          rw [← ENNReal.ofReal_mul hc₂, ← ENNReal.ofReal_add (mul_nonneg hc₁ hM0)
            (mul_nonneg hc₂ (mul_nonneg (by positivity) hM0))]
          congr 1
          dsimp only [c₁, c₂]
          field_simp [ha.ne', hb.ne']
          ring
  have hb_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-b * |t - s|) * r s) := fun t ↦ by
    have hcont_b : Continuous fun s : ℝ ↦ Real.exp (-b * |t - s|) := by fun_prop
    refine ⟨hcont_b.aestronglyMeasurable.mul hr_meas, ?_⟩
    have hof : (∫⁻ s : ℝ, ‖Real.exp (-b * |t - s|) * r s‖ₑ) =
        ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-b * |t - s|) * r s) :=
      lintegral_congr_ae (.of_forall fun s ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hr₀ s))])
    dsimp only [HasFiniteIntegral]; rw [hof]
    exact (hlin_int t).trans_lt ENNReal.ofReal_lt_top
  have hr_loc : LocallyIntegrable r volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact integrableOn_empty
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      have h0 : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * |0 - s|) * r s) K :=
        (hr_int 0).integrableOn
      refine ((h0.const_mul (Real.exp (α * max R 0))).mono'
        (hr_meas.mono_measure Measure.restrict_le_self) ?_)
      filter_upwards [ae_restrict_mem hK.measurableSet] with s hs
      have hsR : |s| ≤ max R 0 := by
        have := hR hs
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
        exact this.trans (le_max_left R 0)
      rw [Real.norm_of_nonneg (hr₀ s), zero_sub, abs_neg]
      calc r s = Real.exp (α * |s| + -(α * |s|)) * r s := by
            rw [add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (α * |s|) * (Real.exp (-α * |s|) * r s) := by
            rw [Real.exp_add, mul_assoc, neg_mul]
        _ ≤ Real.exp (α * max R 0) * (Real.exp (-α * |s|) * r s) := by
            gcongr; exact mul_nonneg (Real.exp_nonneg _) (hr₀ s)
  refine ⟨hr_loc, hb_int, fun t ↦ ?_⟩
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [expKernelOp_def, ofReal_integral_eq_lintegral_ofReal (hb_int t)
    (.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _) (hr₀ _))]
  exact hlin_int t

end ExpKernelShift

/-! ### 2. Whole-Line Nonautonomous Green Kernel and Operator -/

section NonautonomousGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-parameter nonautonomous Green kernel `k(t, s)` attached to a continuous operator family
`A : ℝ → E →L[ℝ] E` and projection family `P : ℝ → E →L[ℝ] E`: `U(t, s) P(s)` for `s ≤ t`, and
`-U(t, s) (1 - P(s))` for `t < s`, where `U(t, s) = TauCeti.linearPropagator A t s`. -/
def nonautGreenKernel (A P : ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E :=
  if s ≤ t then TauCeti.linearPropagator A t s * P s
  else -(TauCeti.linearPropagator A t s * (1 - P s))

/-- Definitional unfolding of `ODE.nonautGreenKernel`. -/
theorem nonautGreenKernel_def (A P : ℝ → E →L[ℝ] E) (t s : ℝ) :
    nonautGreenKernel A P t s =
      if s ≤ t then TauCeti.linearPropagator A t s * P s
      else -(TauCeti.linearPropagator A t s * (1 - P s)) := rfl

@[simp, grind =]
theorem nonautGreenKernel_of_le (A P : ℝ → E →L[ℝ] E) {t s : ℝ} (hst : s ≤ t) :
    nonautGreenKernel A P t s = TauCeti.linearPropagator A t s * P s := by
  simp only [nonautGreenKernel_def, ite_eq_left_iff, not_le]
  intro h; exact absurd hst h.not_ge

@[simp, grind =]
theorem nonautGreenKernel_of_lt (A P : ℝ → E →L[ℝ] E) {t s : ℝ} (hts : t < s) :
    nonautGreenKernel A P t s = -(TauCeti.linearPropagator A t s * (1 - P s)) := by
  simp only [nonautGreenKernel_def, ite_eq_right_iff]
  intro h; exact absurd h hts.not_ge

/-- Pointwise operator-norm bound for `ODE.nonautGreenKernel` under a nonuniform exponential
dichotomy: `‖nonautGreenKernel A P t s‖ ≤ K * exp (-α * |t - s| + ε * |s|)`. -/
theorem norm_nonautGreenKernel_le {A P : ℝ → E →L[ℝ] E} {K α ε : ℝ}
    (hD : HasNonuniformExpDichotomy A P K α ε) (t s : ℝ) :
    ‖nonautGreenKernel A P t s‖ ≤ K * Real.exp (-α * |t - s| + ε * |s|) := by
  by_cases hst : s ≤ t
  · rw [nonautGreenKernel_of_le A P hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hD.bound_forward hst
  · have hts : t < s := lt_of_not_ge hst
    rw [nonautGreenKernel_of_lt A P hts, norm_neg, abs_of_neg (sub_neg.mpr hts), neg_sub]
    calc ‖TauCeti.linearPropagator A t s * (1 - P s)‖
        ≤ K * Real.exp (α * (t - s) + ε * |s|) := hD.bound_backward hts.le
      _ = K * Real.exp (-α * (s - t) + ε * |s|) := by congr 2; ring

/-- Whole-line nonautonomous Green operator
`nonautGreenOp A P φ t = ∫ s : ℝ, nonautGreenKernel A P t s (φ s)`. -/
def nonautGreenOp (A P : ℝ → E →L[ℝ] E) (φ : ℝ → E) (t : ℝ) : E :=
  ∫ s : ℝ, nonautGreenKernel A P t s (φ s)

/-- Definitional unfolding of `ODE.nonautGreenOp`. -/
theorem nonautGreenOp_def (A P : ℝ → E →L[ℝ] E) (φ : ℝ → E) (t : ℝ) :
    nonautGreenOp A P φ t = ∫ s : ℝ, nonautGreenKernel A P t s (φ s) := rfl

@[simp, grind =]
theorem nonautGreenOp_zero (A P : ℝ → E →L[ℝ] E) (t : ℝ) : nonautGreenOp A P 0 t = 0 := by
  simp [nonautGreenOp_def]

@[simp]
theorem nonautGreenOp_smul (A P : ℝ → E →L[ℝ] E) (c : ℝ) (φ : ℝ → E) (t : ℝ) :
    nonautGreenOp A P (c • φ) t = c • nonautGreenOp A P φ t := by
  simp only [nonautGreenOp_def, Pi.smul_apply, map_smul, integral_smul]

@[simp]
theorem nonautGreenOp_neg (A P : ℝ → E →L[ℝ] E) (φ : ℝ → E) (t : ℝ) :
    nonautGreenOp A P (-φ) t = -nonautGreenOp A P φ t := by
  simp only [nonautGreenOp_def, Pi.neg_apply, map_neg, integral_neg]

/-- Additivity of `ODE.nonautGreenOp` for integrable Green-kernel integrands. -/
theorem nonautGreenOp_add {A P : ℝ → E →L[ℝ] E} {φ₁ φ₂ : ℝ → E} {t : ℝ}
    (h₁ : Integrable (fun s : ℝ ↦ nonautGreenKernel A P t s (φ₁ s)))
    (h₂ : Integrable (fun s : ℝ ↦ nonautGreenKernel A P t s (φ₂ s))) :
    nonautGreenOp A P (φ₁ + φ₂) t = nonautGreenOp A P φ₁ t + nonautGreenOp A P φ₂ t := by
  simp only [nonautGreenOp_def, Pi.add_apply, map_add]
  exact integral_add h₁ h₂

/-- Subtraction linearity of `ODE.nonautGreenOp` for integrable Green-kernel integrands. -/
theorem nonautGreenOp_sub {A P : ℝ → E →L[ℝ] E} {φ₁ φ₂ : ℝ → E} {t : ℝ}
    (h₁ : Integrable (fun s : ℝ ↦ nonautGreenKernel A P t s (φ₁ s)))
    (h₂ : Integrable (fun s : ℝ ↦ nonautGreenKernel A P t s (φ₂ s))) :
    nonautGreenOp A P (φ₁ - φ₂) t = nonautGreenOp A P φ₁ t - nonautGreenOp A P φ₂ t := by
  simp only [nonautGreenOp_def, Pi.sub_apply, map_sub]
  exact integral_sub h₁ h₂

section IntegrabilityAndDeriv

variable [CompleteSpace E] {A P : ℝ → E →L[ℝ] E} {K α ε : ℝ}

private lemma prop_nonautGreen_conj_left (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) (t s : ℝ) :
    TauCeti.linearPropagator A t s * P s =
      TauCeti.linearPropagator A t 0 * (P 0 * TauCeti.linearPropagator A 0 s) := by
  calc TauCeti.linearPropagator A t s * P s
      = (TauCeti.linearPropagator A t 0 * TauCeti.linearPropagator A 0 s) * P s := by
        rw [TauCeti.linearPropagator_mul_linearPropagator hA t 0 s]
    _ = TauCeti.linearPropagator A t 0 * (TauCeti.linearPropagator A 0 s * P s) := mul_assoc _ _ _
    _ = TauCeti.linearPropagator A t 0 * (P 0 * TauCeti.linearPropagator A 0 s) := by
        rw [hD.commute_propagator 0 s]

private lemma prop_nonautGreen_conj_right (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) (t s : ℝ) :
    TauCeti.linearPropagator A t s * (1 - P s) =
      TauCeti.linearPropagator A t 0 * ((1 - P 0) * TauCeti.linearPropagator A 0 s) := by
  calc TauCeti.linearPropagator A t s * (1 - P s)
      = (TauCeti.linearPropagator A t 0 * TauCeti.linearPropagator A 0 s) * (1 - P s) := by
        rw [TauCeti.linearPropagator_mul_linearPropagator hA t 0 s]
    _ = TauCeti.linearPropagator A t 0 * (TauCeti.linearPropagator A 0 s * (1 - P s)) :=
        mul_assoc _ _ _
    _ = TauCeti.linearPropagator A t 0 * ((1 - P 0) * TauCeti.linearPropagator A 0 s) := by
        rw [hD.commute_one_sub_propagator 0 s]

private lemma continuous_propagator_proj_apply (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → E} (hφ : Continuous φ) (t : ℝ) :
    Continuous fun s : ℝ ↦ (TauCeti.linearPropagator A t s * P s) (φ s) := by
  have h1 : Continuous fun s : ℝ ↦
      (TauCeti.linearPropagator A t 0 * (P 0 * TauCeti.linearPropagator A 0 s)) (φ s) :=
    (Continuous.mul continuous_const (Continuous.mul continuous_const
      ((TauCeti.continuous_linearPropagator hA).comp
        (continuous_const.prodMk continuous_id)))).clm_apply hφ
  simpa only [prop_nonautGreen_conj_left hA hD t] using h1

private lemma continuous_propagator_one_sub_proj_apply (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → E} (hφ : Continuous φ) (t : ℝ) :
    Continuous fun s : ℝ ↦ (TauCeti.linearPropagator A t s * (1 - P s)) (φ s) := by
  have h1 : Continuous fun s : ℝ ↦
      (TauCeti.linearPropagator A t 0 * ((1 - P 0) * TauCeti.linearPropagator A 0 s)) (φ s) :=
    (Continuous.mul continuous_const (Continuous.mul continuous_const
      ((TauCeti.continuous_linearPropagator hA).comp
        (continuous_const.prodMk continuous_id)))).clm_apply hφ
  simpa only [prop_nonautGreen_conj_right hA hD t] using h1

private lemma aestronglyMeasurable_nonautGreenKernel_apply (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → E} (hφ : Continuous φ) (t : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ nonautGreenKernel A P t s (φ s)) volume := by
  let f₁ : ℝ → E := fun s ↦ (TauCeti.linearPropagator A t s * P s) (φ s)
  let f₂ : ℝ → E := fun s ↦ -(TauCeti.linearPropagator A t s * (1 - P s)) (φ s)
  have hf₁ : StronglyMeasurable f₁ :=
    (continuous_propagator_proj_apply hA hD hφ t).stronglyMeasurable
  have hf₂ : StronglyMeasurable f₂ :=
    (continuous_propagator_one_sub_proj_apply hA hD hφ t).neg.stronglyMeasurable
  have heq : (fun s : ℝ ↦ nonautGreenKernel A P t s (φ s)) =
      fun s : ℝ ↦ if s ≤ t then f₁ s else f₂ s := by
    ext s; by_cases hst : s ≤ t
    · simp only [nonautGreenKernel_of_le A P hst, hst, ite_true, f₁]
    · simp only [nonautGreenKernel_of_lt A P (lt_of_not_ge hst), hst, ite_false, neg_apply, f₂]
  rw [heq]
  exact (StronglyMeasurable.ite measurableSet_Iic hf₁ hf₂).aestronglyMeasurable

/-- Integrability of `s ↦ nonautGreenKernel A P t s (φ s)` under a nonuniform exponential
dichotomy and damped kernel integrability. -/
theorem integrable_nonautGreenKernel_apply (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → E} {μ : ℝ → ℝ}
    (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s) (t : ℝ)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s)) :
    Integrable (fun s : ℝ ↦ nonautGreenKernel A P t s (φ s)) := by
  refine (hμ_int.const_mul K).mono' (aestronglyMeasurable_nonautGreenKernel_apply hA hD hφ t) ?_
  filter_upwards with s
  calc ‖nonautGreenKernel A P t s (φ s)‖
      ≤ ‖nonautGreenKernel A P t s‖ * ‖φ s‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * Real.exp (-α * |t - s| + ε * |s|)) * μ s :=
        mul_le_mul (norm_nonautGreenKernel_le hD t s) (hφ_le s) (norm_nonneg _)
          (mul_nonneg hD.K_pos.le (Real.exp_nonneg _))
    _ = K * (Real.exp (-α * |t - s| + ε * |s|) * μ s) := by ring

private lemma nonautGreenOp_split (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → E} {μ : ℝ → ℝ}
    (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s) (r : ℝ)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |r - s| + ε * |s|) * μ s)) :
    nonautGreenOp A P φ r =
      (∫ s in Iic r, (TauCeti.linearPropagator A r s * P s) (φ s)) -
        ∫ s in Ioi r, (TauCeti.linearPropagator A r s * (1 - P s)) (φ s) := by
  have hint := integrable_nonautGreenKernel_apply hA hD hφ hφ_le r hμ_int
  rw [nonautGreenOp_def, ← setIntegral_univ, ← Iic_union_Ioi (a := r),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hleft : (∫ s in Iic r, nonautGreenKernel A P r s (φ s)) =
      ∫ s in Iic r, (TauCeti.linearPropagator A r s * P s) (φ s) :=
    setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
      rw [nonautGreenKernel_of_le A P hs]
  have hright : (∫ s in Ioi r, nonautGreenKernel A P r s (φ s)) =
      -∫ s in Ioi r, (TauCeti.linearPropagator A r s * (1 - P s)) (φ s) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [nonautGreenKernel_of_lt A P hs, neg_apply]
  rw [hleft, hright, sub_eq_add_neg]

private lemma integrableOn_propagator_proj_Iic (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → E} {μ : ℝ → ℝ}
    (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s) (t : ℝ)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s)) :
    IntegrableOn (fun s ↦ (TauCeti.linearPropagator A t s * P s) (φ s)) (Iic t) := by
  have h' := (integrable_nonautGreenKernel_apply hA hD hφ hφ_le t hμ_int).integrableOn
    (s := Iic t)
  refine h'.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
  change (nonautGreenKernel A P t s) (φ s) = _
  rw [nonautGreenKernel_of_le A P hs]

private lemma integrableOn_propagator_one_sub_Ioi (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → E} {μ : ℝ → ℝ}
    (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s) (t : ℝ)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s)) :
    IntegrableOn (fun s ↦ (TauCeti.linearPropagator A t s * (1 - P s)) (φ s)) (Ioi t) := by
  have h' := (integrable_nonautGreenKernel_apply hA hD hφ hφ_le t hμ_int).integrableOn
    (s := Ioi t)
  refine h'.neg.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  change -(nonautGreenKernel A P t s (φ s)) = _
  rw [nonautGreenKernel_of_lt A P hs, neg_apply, neg_neg]

/-- Pointwise norm bound for `ODE.nonautGreenOp` under a nonuniform exponential dichotomy:
`‖nonautGreenOp A P φ t‖ ≤ K * ∫ s, Real.exp (-α * |t - s| + ε * |s|) * μ s`. -/
theorem norm_nonautGreenOp_le (hA : Continuous A) (hD : HasNonuniformExpDichotomy A P K α ε)
    {φ : ℝ → E} {μ : ℝ → ℝ} (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s) {t : ℝ}
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s)) :
    ‖nonautGreenOp A P φ t‖ ≤ K * ∫ s : ℝ, Real.exp (-α * |t - s| + ε * |s|) * μ s := by
  have hint := integrable_nonautGreenKernel_apply hA hD hφ hφ_le t hμ_int
  rw [nonautGreenOp_def]
  calc ‖∫ s : ℝ, nonautGreenKernel A P t s (φ s)‖
      ≤ ∫ s : ℝ, ‖nonautGreenKernel A P t s (φ s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, K * (Real.exp (-α * |t - s| + ε * |s|) * μ s) := by
        refine integral_mono hint.norm (hμ_int.const_mul K) fun s ↦ ?_
        calc ‖nonautGreenKernel A P t s (φ s)‖
            ≤ ‖nonautGreenKernel A P t s‖ * ‖φ s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * Real.exp (-α * |t - s| + ε * |s|)) * μ s :=
              mul_le_mul (norm_nonautGreenKernel_le hD t s) (hφ_le s) (norm_nonneg _)
                (mul_nonneg hD.K_pos.le (Real.exp_nonneg _))
          _ = K * (Real.exp (-α * |t - s| + ε * |s|) * μ s) := by ring
    _ = K * ∫ s : ℝ, Real.exp (-α * |t - s| + ε * |s|) * μ s := integral_const_mul _ _

/-- **Whole-line Green operator solves the forced linear ODE**: if `(A, P)` has a nonuniform
exponential dichotomy, `φ` is continuous with `‖φ s‖ ≤ μ s`, and the damped kernel weight
`s ↦ exp (-α * |t - s| + ε * |s|) * μ s` is integrable for every `t : ℝ`, then
`t ↦ nonautGreenOp A P φ t` satisfies `z'(t) = A(t) z(t) + φ(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_nonautGreenOp (hA : Continuous A) (hD : HasNonuniformExpDichotomy A P K α ε)
    {φ : ℝ → E} {μ : ℝ → ℝ} (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s)
    (hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s))
    (t : ℝ) :
    HasDerivAt (nonautGreenOp A P φ) (A t (nonautGreenOp A P φ t) + φ t) t := by
  let g₁ : ℝ → E := fun s ↦ (P 0 * TauCeti.linearPropagator A 0 s) (φ s)
  let g₂ : ℝ → E := fun s ↦ ((1 - P 0) * TauCeti.linearPropagator A 0 s) (φ s)
  have hg₁_cont : Continuous g₁ :=
    (Continuous.mul continuous_const
      ((TauCeti.continuous_linearPropagator hA).comp
        (continuous_const.prodMk continuous_id))).clm_apply hφ
  have hg₂_cont : Continuous g₂ :=
    (Continuous.mul continuous_const
      ((TauCeti.continuous_linearPropagator hA).comp
        (continuous_const.prodMk continuous_id))).clm_apply hφ
  have hIic_int (r : ℝ) : IntegrableOn g₁ (Iic r) := by
    have hker := integrableOn_propagator_proj_Iic hA hD hφ hφ_le r (hμ_int r)
    have hpull := (TauCeti.linearPropagator A 0 r).integrable_comp hker
    refine hpull.congr (.of_forall fun s ↦ ?_)
    change (TauCeti.linearPropagator A 0 r) ((TauCeti.linearPropagator A r s * P s) (φ s)) = g₁ s
    dsimp only [g₁]
    rw [← mul_apply_eq_comp, ← mul_assoc, TauCeti.linearPropagator_mul_linearPropagator hA 0 r s,
      hD.commute_propagator 0 s]
  have hIoi_int (r : ℝ) : IntegrableOn g₂ (Ioi r) := by
    have hker := integrableOn_propagator_one_sub_Ioi hA hD hφ hφ_le r (hμ_int r)
    have hpull := (TauCeti.linearPropagator A 0 r).integrable_comp hker
    refine hpull.congr (.of_forall fun s ↦ ?_)
    change (TauCeti.linearPropagator A 0 r) ((TauCeti.linearPropagator A r s * (1 - P s)) (φ s)) =
      g₂ s
    dsimp only [g₂]
    rw [← mul_apply_eq_comp, ← mul_assoc, TauCeti.linearPropagator_mul_linearPropagator hA 0 r s,
      hD.commute_one_sub_propagator 0 s]
  let c₁ : ℝ → E := fun r ↦ ∫ s in Iic r, g₁ s
  let c₂ : ℝ → E := fun r ↦ ∫ s in Ioi r, g₂ s
  have hc₁_eq (r : ℝ) : c₁ r = (∫ s in Iic (0 : ℝ), g₁ s) + ∫ s in (0 : ℝ)..r, g₁ s := by
    dsimp only [c₁]
    rw [← intervalIntegral.integral_Iic_sub_Iic (hIic_int 0) (hIic_int r), add_sub_cancel]
  have hc₂_eq (r : ℝ) : c₂ r = (∫ s in Ioi (0 : ℝ), g₂ s) - ∫ s in (0 : ℝ)..r, g₂ s := by
    dsimp only [c₂]
    rcases le_or_gt 0 r with hr | hr
    · have hsub := intervalIntegral.integral_Ioi_sub_Ioi (hIoi_int 0) hr
      rw [← hsub]; abel
    · have hsub := intervalIntegral.integral_Ioi_sub_Ioi (hIoi_int r) hr.le
      rw [intervalIntegral.integral_symm r 0, ← hsub]; abel
  have hc₁_deriv : HasDerivAt c₁ (g₁ t) t := by
    have hfun : c₁ = fun r ↦ (∫ s in Iic (0 : ℝ), g₁ s) + ∫ s in (0 : ℝ)..r, g₁ s :=
      funext hc₁_eq
    rw [hfun]
    exact (hg₁_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hc₂_deriv : HasDerivAt c₂ (-g₂ t) t := by
    have hfun : c₂ = fun r ↦ (∫ s in Ioi (0 : ℝ), g₂ s) - ∫ s in (0 : ℝ)..r, g₂ s :=
      funext hc₂_eq
    rw [hfun]
    exact (hg₂_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _
  have hGreen_eq (r : ℝ) :
      nonautGreenOp A P φ r = TauCeti.linearPropagator A r 0 (c₁ r - c₂ r) := by
    have hsplit := nonautGreenOp_split hA hD hφ hφ_le r (hμ_int r)
    have hpull₁ : (∫ s in Iic r, (TauCeti.linearPropagator A r s * P s) (φ s)) =
        TauCeti.linearPropagator A r 0 (c₁ r) := by
      rw [← (TauCeti.linearPropagator A r 0).integral_comp_comm (hIic_int r)]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      dsimp only [g₁]
      rw [prop_nonautGreen_conj_left hA hD r s, mul_apply_eq_comp]
    have hpull₂ : (∫ s in Ioi r, (TauCeti.linearPropagator A r s * (1 - P s)) (φ s)) =
        TauCeti.linearPropagator A r 0 (c₂ r) := by
      rw [← (TauCeti.linearPropagator A r 0).integral_comp_comm (hIoi_int r)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [g₂]
      rw [prop_nonautGreen_conj_right hA hD r s, mul_apply_eq_comp]
    rw [hsplit, hpull₁, hpull₂, map_sub]
  have hfun : nonautGreenOp A P φ = fun r ↦ TauCeti.linearPropagator A r 0 (c₁ r - c₂ r) :=
    funext hGreen_eq
  rw [hfun]
  have hd_prop : HasDerivAt (fun r ↦ TauCeti.linearPropagator A r 0)
      (A t * TauCeti.linearPropagator A t 0) t :=
    TauCeti.hasDerivAt_linearPropagator_left hA t 0
  refine (hd_prop.clm_apply (hc₁_deriv.sub hc₂_deriv)).congr_deriv ?_
  have hsum_g : g₁ t - -g₂ t = TauCeti.linearPropagator A 0 t (φ t) := by
    dsimp only [g₁, g₂]
    rw [sub_neg_eq_add]
    calc (P 0 * TauCeti.linearPropagator A 0 t) (φ t) +
          ((1 - P 0) * TauCeti.linearPropagator A 0 t) (φ t)
        = ((P 0 + (1 - P 0)) * TauCeti.linearPropagator A 0 t) (φ t) := by
            rw [add_mul, add_apply]
      _ = TauCeti.linearPropagator A 0 t (φ t) := by rw [add_sub_cancel, one_mul]
  have hcancel : TauCeti.linearPropagator A t 0 (g₁ t - -g₂ t) = φ t := by
    rw [hsum_g, ← mul_apply_eq_comp, TauCeti.linearPropagator_mul_swap hA t 0, one_apply_eq_self]
  change (A t * TauCeti.linearPropagator A t 0) (c₁ t - c₂ t) +
      TauCeti.linearPropagator A t 0 (g₁ t - -g₂ t) =
    A t (TauCeti.linearPropagator A t 0 (c₁ t - c₂ t)) + φ t
  rw [mul_apply_eq_comp, hcancel]

/-- **Whole-line bounded forced uniqueness**: if `(A, P)` has a nonuniform exponential dichotomy
and `φ` satisfies `‖φ s‖ ≤ μ s` with `sup_t ∫ exp(-α|t-s| + ε|s|) μ(s) ds ≤ B`, then
`nonautGreenOp A P φ` is the unique globally bounded solution of `z'(t) = A(t) z(t) + φ(t)`. -/
theorem eq_nonautGreenOp_of_hasDerivAt_of_bdd (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → E} {μ : ℝ → ℝ} {B : ℝ}
    (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s)
    (hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s))
    (hμ_bdd : ∀ t : ℝ, (∫ s : ℝ, Real.exp (-α * |t - s| + ε * |s|) * μ s) ≤ B)
    {z : ℝ → E} (hz : ∀ t : ℝ, HasDerivAt z (A t (z t) + φ t) t)
    (hz_bdd : ∃ M : ℝ, ∀ s : ℝ, ‖z s‖ ≤ M) :
    ∀ t : ℝ, z t = nonautGreenOp A P φ t := by
  obtain ⟨M, hM⟩ := hz_bdd
  have hdiff : ∀ t : ℝ, HasDerivAt (fun r ↦ z r - nonautGreenOp A P φ r)
      (A t (z t - nonautGreenOp A P φ t)) t := fun t ↦ by
    refine ((hz t).sub (hasDerivAt_nonautGreenOp hA hD hφ hφ_le hμ_int t)).congr_deriv ?_
    rw [map_sub]; abel
  have hdiff_bdd : ∃ M' : ℝ, ∀ s : ℝ, ‖z s - nonautGreenOp A P φ s‖ ≤ M' := by
    refine ⟨M + K * B, fun s ↦ ?_⟩
    calc ‖z s - nonautGreenOp A P φ s‖
        ≤ ‖z s‖ + ‖nonautGreenOp A P φ s‖ := norm_sub_le _ _
      _ ≤ M + K * ∫ u : ℝ, Real.exp (-α * |s - u| + ε * |u|) * μ u :=
          add_le_add (hM s) (norm_nonautGreenOp_le hA hD hφ hφ_le (hμ_int s))
      _ ≤ M + K * B := by
          gcongr
          · exact hD.K_pos.le
          · exact hμ_bdd s
  intro t
  exact sub_eq_zero.mp (eq_zero_of_hasNonuniformExpDichotomy_of_bdd hA hD hdiff hdiff_bdd t)

end IntegrabilityAndDeriv

end NonautonomousGreen

/-! ### 3. Half-Line Variation of Constants -/

section HalfLineVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A P : ℝ → E →L[ℝ] E} {K α ε : ℝ}

/-- Helper: for any continuous curve `x` solving `x' t = A t (x t) + g t` on a closed interval
`Icc a b`, `(U(t, s) * Q) (x s)` has derivative `U(t, s) * Q (g s)` in `s`. -/
private lemma hasDerivWithinAt_propagator_proj_apply (hA : Continuous A)
    {g x : ℝ → E} {t a b : ℝ} (Q : ℝ → E →L[ℝ] E)
    (hQ : ∀ u v : ℝ, TauCeti.linearPropagator A u v * Q v = Q u * TauCeti.linearPropagator A u v)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (A s (x s) + g s) s)
    {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivAt (fun σ ↦ (TauCeti.linearPropagator A t σ * Q σ) (x σ))
      ((TauCeti.linearPropagator A t s * Q s) (g s)) s := by
  have hrew : (fun σ ↦ (TauCeti.linearPropagator A t σ * Q σ) (x σ)) =
      fun σ ↦ (TauCeti.linearPropagator A t 0 * Q 0) (TauCeti.linearPropagator A 0 σ (x σ)) := by
    ext σ
    calc (TauCeti.linearPropagator A t σ * Q σ) (x σ)
        = ((TauCeti.linearPropagator A t 0 * TauCeti.linearPropagator A 0 σ) * Q σ) (x σ) := by
            rw [TauCeti.linearPropagator_mul_linearPropagator hA t 0 σ]
      _ = (TauCeti.linearPropagator A t 0 * (TauCeti.linearPropagator A 0 σ * Q σ)) (x σ) := by
            rw [mul_assoc]
      _ = (TauCeti.linearPropagator A t 0 * (Q 0 * TauCeti.linearPropagator A 0 σ)) (x σ) := by
            rw [hQ 0 σ]
      _ = (TauCeti.linearPropagator A t 0 * Q 0) (TauCeti.linearPropagator A 0 σ (x σ)) := rfl
  rw [hrew]
  have hd_prop : HasDerivAt (fun σ ↦ TauCeti.linearPropagator A 0 σ)
      (-(TauCeti.linearPropagator A 0 s * A s)) s :=
    TauCeti.hasDerivAt_linearPropagator_right hA 0 s
  have hd_u := hd_prop.clm_apply (hx s hs)
  have hd_all := (TauCeti.linearPropagator A t 0 * Q 0).hasFDerivAt.comp_hasDerivAt s hd_u
  refine hd_all.congr_deriv ?_
  have hmid : (-(TauCeti.linearPropagator A 0 s * A s)) (x s) +
      TauCeti.linearPropagator A 0 s (A s (x s) + g s) =
      TauCeti.linearPropagator A 0 s (g s) := by
    rw [neg_apply, mul_apply_eq_comp, map_add]
    abel
  change (TauCeti.linearPropagator A t 0 * Q 0) _ = _
  rw [hmid]
  calc (TauCeti.linearPropagator A t 0 * Q 0) (TauCeti.linearPropagator A 0 s (g s))
      = (TauCeti.linearPropagator A t 0 * (Q 0 * TauCeti.linearPropagator A 0 s)) (g s) := rfl
    _ = (TauCeti.linearPropagator A t 0 * (TauCeti.linearPropagator A 0 s * Q s)) (g s) := by
          rw [← hQ 0 s]
    _ = ((TauCeti.linearPropagator A t 0 * TauCeti.linearPropagator A 0 s) * Q s) (g s) := by
          rw [mul_assoc]
    _ = (TauCeti.linearPropagator A t s * Q s) (g s) := by
          rw [TauCeti.linearPropagator_mul_linearPropagator hA t 0 s]

/-- **Forward half-line variation of constants on `[t₀, ∞)`**: if `(A, P)` has a nonuniform
exponential dichotomy, `g` is continuous and bounded by `μ` with
`∫ exp(-α|t-s| + ε|s|) μ(s) ds < ∞`, and `x` is a bounded solution of `x'(t) = A(t)x(t) + g(t)`
on `[t₀, ∞)`, then for every `t ≥ t₀`, `x t` equals `U(t, t₀) P(t₀) (x t₀) +`
`∫ s in t₀..t, U(t, s) P(s) (g s) - ∫ s in Ioi t, U(t, s) (1 - P(s)) (g s)`. -/
theorem eq_halfLine_green_of_hasDerivAt_Ici (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {g x : ℝ → E} {μ : ℝ → ℝ} {t₀ M : ℝ}
    (hg : Continuous g) (hg_le : ∀ s : ℝ, ‖g s‖ ≤ μ s)
    (hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s))
    (hx : ∀ t ∈ Ici t₀, HasDerivAt x (A t (x t) + g t) t)
    (hx_bdd : ∀ t ∈ Ici t₀, ‖x t‖ ≤ M) {t : ℝ} (ht : t ∈ Ici t₀) :
    x t = TauCeti.linearPropagator A t t₀ (P t₀ (x t₀)) +
        (∫ s in t₀..t, (TauCeti.linearPropagator A t s * P s) (g s)) -
        ∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) := by
  have hp_left : (TauCeti.linearPropagator A t t₀ * P t₀) (x t₀) +
      ∫ s in t₀..t, (TauCeti.linearPropagator A t s * P s) (g s) = P t (x t) := by
    have hd : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun σ ↦ (TauCeti.linearPropagator A t σ * P σ) (x σ))
        ((TauCeti.linearPropagator A t s * P s) (g s)) s := fun s hs ↦
      hasDerivWithinAt_propagator_proj_apply hA P hD.commute_propagator
        (fun τ hτ ↦ hx τ hτ.1) (uIcc_of_le ht ▸ hs)
    have hint_c : Continuous fun s ↦ (TauCeti.linearPropagator A t s * P s) (g s) :=
      continuous_propagator_proj_apply hA hD hg t
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_c.intervalIntegrable t₀ t)
    rw [TauCeti.linearPropagator_self hA t, one_mul] at heval
    rw [heval]; abel
  have hIoi_int := integrableOn_propagator_one_sub_Ioi hA hD hg hg_le t (hμ_int t)
  have hp_right : (1 - P t) (x t) =
      -∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) := by
    have htend_int : Tendsto
        (fun R : ℝ ↦ ∫ s in t..R, (TauCeti.linearPropagator A t s * (1 - P s)) (g s))
        atTop (𝓝 (∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (g s))) :=
      intervalIntegral_tendsto_integral_Ioi t hIoi_int tendsto_id
    have heval (R : ℝ) (hR : t ≤ R) :
        (∫ s in t..R, (TauCeti.linearPropagator A t s * (1 - P s)) (g s)) =
          (TauCeti.linearPropagator A t R * (1 - P R)) (x R) - (1 - P t) (x t) := by
      have hd : ∀ s ∈ uIcc t R,
          HasDerivAt (fun σ ↦ (TauCeti.linearPropagator A t σ * (1 - P σ)) (x σ))
            ((TauCeti.linearPropagator A t s * (1 - P s)) (g s)) s := fun s hs ↦
        hasDerivWithinAt_propagator_proj_apply hA (fun u ↦ 1 - P u)
          hD.commute_one_sub_propagator (fun τ hτ ↦ hx τ hτ.1)
          ⟨ht.trans (uIcc_of_le hR ▸ hs).1, (uIcc_of_le hR ▸ hs).2⟩
      have hint_c : Continuous fun s ↦ (TauCeti.linearPropagator A t s * (1 - P s)) (g s) :=
        continuous_propagator_one_sub_proj_apply hA hD hg t
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_c.intervalIntegrable t R)
      rwa [TauCeti.linearPropagator_self hA t, one_mul] at hi
    have hM0 : 0 ≤ M := (norm_nonneg (x t₀)).trans (hx_bdd t₀ self_mem_Ici)
    have hae : 0 < α - ε := sub_pos.mpr hD.eps_lt
    have hzero : Tendsto
        (fun R : ℝ ↦ K * M * Real.exp (α * t) * Real.exp (-(α - ε) * R)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using Tendsto.const_mul
        (K * M * Real.exp (α * t))
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hae)))
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖(TauCeti.linearPropagator A t R * (1 - P R)) (x R)‖ ≤
          K * M * Real.exp (α * t) * Real.exp (-(α - ε) * R) := by
      filter_upwards [eventually_ge_atTop (max t 0)] with R hR
      have htR : t ≤ R := (le_max_left t 0).trans hR
      have h0R : 0 ≤ R := (le_max_right t 0).trans hR
      calc ‖(TauCeti.linearPropagator A t R * (1 - P R)) (x R)‖
          ≤ ‖TauCeti.linearPropagator A t R * (1 - P R)‖ * ‖x R‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (α * (t - R) + ε * |R|)) * M :=
            mul_le_mul (hD.bound_backward htR) (hx_bdd R (ht.trans htR)) (norm_nonneg _)
              (mul_nonneg hD.K_pos.le (Real.exp_nonneg _))
        _ = K * M * Real.exp (α * t) * Real.exp (-(α - ε) * R) := by
            rw [abs_of_nonneg h0R, mul_assoc, mul_comm (Real.exp _), ← mul_assoc,
              mul_assoc (K * M), ← Real.exp_add]
            congr 2; ring
    have hbdry_zero : Tendsto
        (fun R : ℝ ↦ (TauCeti.linearPropagator A t R * (1 - P R)) (x R)) atTop (𝓝 0) :=
      squeeze_zero_norm' hbound hzero
    have hsub_tend : Tendsto
        (fun R : ℝ ↦ (TauCeti.linearPropagator A t R * (1 - P R)) (x R) - (1 - P t) (x t))
        atTop (𝓝 (0 - (1 - P t) (x t))) := hbdry_zero.sub tendsto_const_nhds
    have hcongr : Tendsto
        (fun R : ℝ ↦ ∫ s in t..R, (TauCeti.linearPropagator A t s * (1 - P s)) (g s))
        atTop (𝓝 (-(1 - P t) (x t))) := by
      refine (hsub_tend.congr' ?_).mono_right ?_
      · filter_upwards [eventually_ge_atTop t] with R hR; exact (heval R hR).symm
      · rw [zero_sub]
    have heq := tendsto_nhds_unique htend_int hcongr
    rw [heq, neg_neg]
  have hsum : x t = P t (x t) + (1 - P t) (x t) := by
    simp only [sub_apply, one_apply_eq_self]; abel
  rw [hsum, ← hp_left, hp_right, ← sub_eq_add_neg]
  rfl

/-- **Backward half-line variation of constants on `(-∞, t₀]`**: if `(A, P)` has a nonuniform
exponential dichotomy, `g` is continuous and bounded by `μ` with
`∫ exp(-α|t-s| + ε|s|) μ(s) ds < ∞`, and `x` is a bounded solution of `x'(t) = A(t)x(t) + g(t)`
on `(-∞, t₀]`, then for every `t ≤ t₀`, `x t` equals `U(t, t₀) (1 - P(t₀)) (x t₀) +`
`∫ s in Iic t, U(t, s) P(s) (g s) - ∫ s in t..t₀, U(t, s) (1 - P(s)) (g s)`. -/
theorem eq_halfLine_green_of_hasDerivAt_Iic (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {g x : ℝ → E} {μ : ℝ → ℝ} {t₀ M : ℝ}
    (hg : Continuous g) (hg_le : ∀ s : ℝ, ‖g s‖ ≤ μ s)
    (hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s))
    (hx : ∀ t ∈ Iic t₀, HasDerivAt x (A t (x t) + g t) t)
    (hx_bdd : ∀ t ∈ Iic t₀, ‖x t‖ ≤ M) {t : ℝ} (ht : t ∈ Iic t₀) :
    x t = TauCeti.linearPropagator A t t₀ ((1 - P t₀) (x t₀)) +
        (∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (g s)) -
        ∫ s in t..t₀, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) := by
  have hp_right : (TauCeti.linearPropagator A t t₀ * (1 - P t₀)) (x t₀) -
      ∫ s in t..t₀, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) = (1 - P t) (x t) := by
    have hd : ∀ s ∈ uIcc t t₀,
        HasDerivAt (fun σ ↦ (TauCeti.linearPropagator A t σ * (1 - P σ)) (x σ))
          ((TauCeti.linearPropagator A t s * (1 - P s)) (g s)) s := fun s hs ↦
      hasDerivWithinAt_propagator_proj_apply hA (fun u ↦ 1 - P u)
        hD.commute_one_sub_propagator (fun τ hτ ↦ hx τ hτ.2) (uIcc_of_le ht ▸ hs)
    have hint_c : Continuous fun s ↦ (TauCeti.linearPropagator A t s * (1 - P s)) (g s) :=
      continuous_propagator_one_sub_proj_apply hA hD hg t
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_c.intervalIntegrable t t₀)
    rw [TauCeti.linearPropagator_self hA t, one_mul] at heval
    rw [heval]; abel
  have hIic_int := integrableOn_propagator_proj_Iic hA hD hg hg_le t (hμ_int t)
  have hp_left : P t (x t) = ∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (g s) := by
    have htend_int : Tendsto
        (fun R : ℝ ↦ ∫ s in R..t, (TauCeti.linearPropagator A t s * P s) (g s))
        atBot (𝓝 (∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (g s))) :=
      intervalIntegral_tendsto_integral_Iic t hIic_int tendsto_id
    have heval (R : ℝ) (hR : R ≤ t) :
        (∫ s in R..t, (TauCeti.linearPropagator A t s * P s) (g s)) =
          P t (x t) - (TauCeti.linearPropagator A t R * P R) (x R) := by
      have hd : ∀ s ∈ uIcc R t,
          HasDerivAt (fun σ ↦ (TauCeti.linearPropagator A t σ * P σ) (x σ))
            ((TauCeti.linearPropagator A t s * P s) (g s)) s := fun s hs ↦
        hasDerivWithinAt_propagator_proj_apply hA P
          hD.commute_propagator (fun τ hτ ↦ hx τ hτ.2)
          ⟨(uIcc_of_le hR ▸ hs).1, (uIcc_of_le hR ▸ hs).2.trans ht⟩
      have hint_c : Continuous fun s ↦ (TauCeti.linearPropagator A t s * P s) (g s) :=
        continuous_propagator_proj_apply hA hD hg t
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_c.intervalIntegrable R t)
      rwa [TauCeti.linearPropagator_self hA t, one_mul] at hi
    have hM0 : 0 ≤ M := (norm_nonneg (x t₀)).trans (hx_bdd t₀ self_mem_Iic)
    have hae : 0 < α - ε := sub_pos.mpr hD.eps_lt
    have hzero : Tendsto
        (fun R : ℝ ↦ K * M * Real.exp (-α * t) * Real.exp ((α - ε) * R)) atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using Tendsto.const_mul
        (K * M * Real.exp (-α * t))
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hae))
    have hbound : ∀ᶠ R : ℝ in atBot,
        ‖(TauCeti.linearPropagator A t R * P R) (x R)‖ ≤
          K * M * Real.exp (-α * t) * Real.exp ((α - ε) * R) := by
      filter_upwards [eventually_le_atBot (min t 0)] with R hR
      have hRt : R ≤ t := hR.trans (min_le_left t 0)
      have hR0 : R ≤ 0 := hR.trans (min_le_right t 0)
      calc ‖(TauCeti.linearPropagator A t R * P R) (x R)‖
          ≤ ‖TauCeti.linearPropagator A t R * P R‖ * ‖x R‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-α * (t - R) + ε * |R|)) * M :=
            mul_le_mul (hD.bound_forward hRt) (hx_bdd R (hRt.trans ht)) (norm_nonneg _)
              (mul_nonneg hD.K_pos.le (Real.exp_nonneg _))
        _ = K * M * Real.exp (-α * t) * Real.exp ((α - ε) * R) := by
            rw [abs_of_nonpos hR0, mul_assoc, mul_comm (Real.exp _), ← mul_assoc,
              mul_assoc (K * M), ← Real.exp_add]
            congr 2; ring
    have hbdry_zero : Tendsto
        (fun R : ℝ ↦ (TauCeti.linearPropagator A t R * P R) (x R)) atBot (𝓝 0) :=
      squeeze_zero_norm' hbound hzero
    have hsub_tend : Tendsto
        (fun R : ℝ ↦ P t (x t) - (TauCeti.linearPropagator A t R * P R) (x R))
        atBot (𝓝 (P t (x t) - 0)) := tendsto_const_nhds.sub hbdry_zero
    have hcongr : Tendsto (fun R : ℝ ↦ ∫ s in R..t, (TauCeti.linearPropagator A t s * P s) (g s))
        atBot (𝓝 (P t (x t))) := by
      refine (hsub_tend.congr' ?_).mono_right ?_
      · filter_upwards [eventually_le_atBot t] with R hR; exact (heval R hR).symm
      · rw [sub_zero]
    exact (tendsto_nhds_unique htend_int hcongr).symm
  have hsum : x t = P t (x t) + (1 - P t) (x t) := by
    simp only [sub_apply, one_apply_eq_self]; abel
  rw [hsum, hp_left, ← hp_right]
  change _ = (TauCeti.linearPropagator A t t₀ * (1 - P t₀)) (x t₀) + _ - _
  abel

/-- **Converse forward half-line differentiation on `[t₀, ∞)`**: any curve satisfying the forward
half-line Green integral equation with continuous forcing `g` solves `x'(t) = A(t)x(t) + g(t)` on
`[t₀, ∞)` (with `HasDerivWithinAt` at `t₀` and `HasDerivAt` for `t > t₀`). -/
theorem hasDerivAt_halfLine_green_Ici (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {g x : ℝ → E} {μ : ℝ → ℝ} {t₀ : ℝ}
    (hg : Continuous g) (hg_le : ∀ s : ℝ, ‖g s‖ ≤ μ s)
    (hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s))
    (ξ₁ : E)
    (hx_eq : ∀ t ∈ Ici t₀,
      x t = TauCeti.linearPropagator A t t₀ (P t₀ ξ₁) +
        (∫ s in t₀..t, (TauCeti.linearPropagator A t s * P s) (g s)) -
        ∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (g s)) :
    (∀ t ∈ Ioi t₀, HasDerivAt x (A t (x t) + g t) t) ∧
      HasDerivWithinAt x (A t₀ (x t₀) + g t₀) (Ici t₀) t₀ := by
  let k : ℝ → E := fun t ↦ nonautGreenOp A P g t
  let h : ℝ → E := fun t ↦ TauCeti.linearPropagator A t t₀ (P t₀ ξ₁ -
    (∫ s in Iic t₀, (TauCeti.linearPropagator A t₀ s * P s) (g s)))
  have heq_Ici : ∀ t ∈ Ici t₀, x t = h t + k t := by
    intro t ht
    rw [hx_eq t ht]
    have hIic_int := integrableOn_propagator_proj_Iic hA hD hg hg_le t₀ (hμ_int t₀)
    have hIic_t := integrableOn_propagator_proj_Iic hA hD hg hg_le t (hμ_int t)
    have hIic_pull_int : IntegrableOn (fun s ↦ (TauCeti.linearPropagator A t s * P s) (g s))
        (Iic t₀) :=
      hIic_t.mono_set (Iic_subset_Iic.mpr ht)
    have hpull_Iic : TauCeti.linearPropagator A t t₀
          (∫ s in Iic t₀, (TauCeti.linearPropagator A t₀ s * P s) (g s)) =
        ∫ s in Iic t₀, (TauCeti.linearPropagator A t s * P s) (g s) := by
      rw [← (TauCeti.linearPropagator A t t₀).integral_comp_comm hIic_int]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      rw [← mul_apply_eq_comp, ← mul_assoc, TauCeti.linearPropagator_mul_linearPropagator hA t t₀ s]
    have hk_eq := nonautGreenOp_split hA hD hg hg_le t (hμ_int t)
    have hsplit_Iic : (∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (g s)) =
        (∫ s in Iic t₀, (TauCeti.linearPropagator A t s * P s) (g s)) +
          ∫ s in t₀..t, (TauCeti.linearPropagator A t s * P s) (g s) := by
      rw [← intervalIntegral.integral_Iic_sub_Iic hIic_pull_int hIic_t, add_sub_cancel]
    dsimp only [h, k]; rw [map_sub, hpull_Iic, hk_eq, hsplit_Iic]; abel
  have hdiff_hk : ∀ t : ℝ, HasDerivAt (fun r ↦ h r + k r) (A t (h t + k t) + g t) t := fun t ↦ by
    have hd_h : HasDerivAt h (A t (h t)) t := by
      simpa only [mul_apply_eq_comp, map_zero, add_zero] using
        (TauCeti.hasDerivAt_linearPropagator_left hA t t₀).clm_apply (hasDerivAt_const t _)
    have hd_k : HasDerivAt k (A t (k t) + g t) t :=
      hasDerivAt_nonautGreenOp hA hD hg hg_le hμ_int t
    refine (hd_h.add hd_k).congr_deriv ?_
    rw [map_add]; abel
  constructor
  · intro t ht
    refine ((hdiff_hk t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
      exact heq_Ici r hr.le
    · rw [heq_Ici t ht.le]
  · refine ((hdiff_hk t₀).hasDerivWithinAt.congr ?_ (heq_Ici t₀ self_mem_Ici)).congr_deriv ?_
    · intro r hr
      exact heq_Ici r hr
    · rw [heq_Ici t₀ self_mem_Ici]

/-- **Converse backward half-line differentiation on `(-∞, t₀]`**: any curve satisfying the backward
half-line Green integral equation with continuous forcing `g` solves `x'(t) = A(t)x(t) + g(t)` on
`(-∞, t₀]` (with `HasDerivWithinAt` at `t₀` and `HasDerivAt` for `t < t₀`). -/
theorem hasDerivAt_halfLine_green_Iic (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {g x : ℝ → E} {μ : ℝ → ℝ} {t₀ : ℝ}
    (hg : Continuous g) (hg_le : ∀ s : ℝ, ‖g s‖ ≤ μ s)
    (hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ s))
    (ξ₂ : E)
    (hx_eq : ∀ t ∈ Iic t₀,
      x t = TauCeti.linearPropagator A t t₀ ((1 - P t₀) ξ₂) +
        (∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (g s)) -
        ∫ s in t..t₀, (TauCeti.linearPropagator A t s * (1 - P s)) (g s)) :
    (∀ t ∈ Iio t₀, HasDerivAt x (A t (x t) + g t) t) ∧
      HasDerivWithinAt x (A t₀ (x t₀) + g t₀) (Iic t₀) t₀ := by
  let k : ℝ → E := fun t ↦ nonautGreenOp A P g t
  let h : ℝ → E := fun t ↦ TauCeti.linearPropagator A t t₀ ((1 - P t₀) ξ₂ +
    ∫ s in Ioi t₀, (TauCeti.linearPropagator A t₀ s * (1 - P s)) (g s))
  have heq_Iic : ∀ t ∈ Iic t₀, x t = h t + k t := by
    intro t ht
    rw [hx_eq t ht]
    have hIoi_int := integrableOn_propagator_one_sub_Ioi hA hD hg hg_le t₀ (hμ_int t₀)
    have hIoi_t := integrableOn_propagator_one_sub_Ioi hA hD hg hg_le t (hμ_int t)
    have hpull_Ioi : TauCeti.linearPropagator A t t₀
          (∫ s in Ioi t₀, (TauCeti.linearPropagator A t₀ s * (1 - P s)) (g s)) =
        ∫ s in Ioi t₀, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) := by
      rw [← (TauCeti.linearPropagator A t t₀).integral_comp_comm hIoi_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← mul_apply_eq_comp, ← mul_assoc, TauCeti.linearPropagator_mul_linearPropagator hA t t₀ s]
    have hk_eq := nonautGreenOp_split hA hD hg hg_le t (hμ_int t)
    have hsplit_Ioi : (∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (g s)) =
        (∫ s in t..t₀, (TauCeti.linearPropagator A t s * (1 - P s)) (g s)) +
          ∫ s in Ioi t₀, (TauCeti.linearPropagator A t s * (1 - P s)) (g s) := by
      have h0 := intervalIntegral.integral_Ioi_sub_Ioi hIoi_t ht
      rw [← h0]; abel
    dsimp only [h, k]; rw [map_add, hpull_Ioi, hk_eq, hsplit_Ioi]; abel
  have hdiff_hk : ∀ t : ℝ, HasDerivAt (fun r ↦ h r + k r) (A t (h t + k t) + g t) t := fun t ↦ by
    have hd_h : HasDerivAt h (A t (h t)) t := by
      simpa only [mul_apply_eq_comp, map_zero, add_zero] using
        (TauCeti.hasDerivAt_linearPropagator_left hA t t₀).clm_apply (hasDerivAt_const t _)
    have hd_k : HasDerivAt k (A t (k t) + g t) t :=
      hasDerivAt_nonautGreenOp hA hD hg hg_le hμ_int t
    refine (hd_h.add hd_k).congr_deriv ?_
    rw [map_add]; abel
  constructor
  · intro t ht
    refine ((hdiff_hk t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Iio.mem_nhds ht] with r hr
      exact heq_Iic r hr.le
    · rw [heq_Iic t ht.le]
  · refine ((hdiff_hk t₀).hasDerivWithinAt.congr ?_ (heq_Iic t₀ self_mem_Iic)).congr_deriv ?_
    · intro r hr
      exact heq_Iic r hr
    · rw [heq_Iic t₀ self_mem_Iic]

end HalfLineVariation

end ODE
