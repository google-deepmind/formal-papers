module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# 1D Weighted Hardy–Sobolev Inequality on Open Intervals `(a, b)`

Formalizes Opic–Kufner (*Hardy-type inequalities*, Pitman 219, Longman, 1990, Theorem 1.14) on
`(a, b) ⊂ ℝ` (`a < b`), its necessity converse, and an `L²` Bochner corollary under standard Lean
axioms.

## Main declarations

* `MeasureTheory.IsPositiveWeightOn`, `MeasureTheory.isPositiveWeightOn_iff`
* `MeasureTheory.IsLocallyAbsContOnIoo`, `MeasureTheory.isLocallyAbsContOnIoo_iff`
* `MeasureTheory.hardySobolevConstant`, `MeasureTheory.hardySobolevConstant_def`,
  `MeasureTheory.hardySobolevConstant_two_two`
* `MeasureTheory.hardySobolevSupFunctional`, `MeasureTheory.hardySobolevSupFunctional_def`
* `MeasureTheory.lintegral_rpow_mul_le_of_isLocallyAbsContOnIoo`
* `MeasureTheory.hardySobolevSupFunctional_le_of_lintegral_rpow_mul_le`
* `MeasureTheory.integral_rpow_mul_le_of_isLocallyAbsContOnIoo_two`

## References

* Carlos Alberto Reyes Peña, Olimpio Hiroshi Miyagaki, Rodrigo da Silva Rodrigues, *Nonexistence
  results for a degenerate Goursat type Problem*, arXiv:2411.03970 (2024) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory
open Filter Set
open scoped ENNReal Topology

/-! ### 1. Positive Weights and Locally Absolutely Continuous Functions on `(a, b)` -/
section Defs
/-- `w : ℝ → ℝ` is a positive weight on `[a, b]` if it is measurable and `0 < w` a.e. on
`Set.Icc a b`. -/
def IsPositiveWeightOn (w : ℝ → ℝ) (a b : ℝ) : Prop :=
  Measurable w ∧ ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), 0 < w x

/-- Equivalence characterization for `MeasureTheory.IsPositiveWeightOn`. -/
@[simp, grind =] theorem isPositiveWeightOn_iff (w : ℝ → ℝ) (a b : ℝ) : IsPositiveWeightOn w a b ↔
    Measurable w ∧ ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), 0 < w x := Iff.rfl

/-- `φ : ℝ → ℝ` is locally absolutely continuous on `(a, b)` with vanishing right trace at `a` if
it is `AbsolutelyContinuousOnInterval` on every `[c, d] ⊂ (a, b)` and `φ(x) → 0` as `x → a⁺`. -/
def IsLocallyAbsContOnIoo (φ : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ c d, a < c → c ≤ d → d < b → AbsolutelyContinuousOnInterval φ c d) ∧
    Filter.Tendsto φ (nhdsWithin a (Set.Ioi a)) (nhds 0)

/-- Equivalence characterization for `MeasureTheory.IsLocallyAbsContOnIoo`. -/
@[simp, grind =] theorem isLocallyAbsContOnIoo_iff (φ : ℝ → ℝ) (a b : ℝ) :
    IsLocallyAbsContOnIoo φ a b ↔
      (∀ c d, a < c → c ≤ d → d < b → AbsolutelyContinuousOnInterval φ c d) ∧
        Filter.Tendsto φ (nhdsWithin a (Set.Ioi a)) (nhds 0) := Iff.rfl

/-- Opic–Kufner constant `(1 + q / p')^(1 / q) * (1 + p' / q)^(1 / q')` for `1 < p ≤ q`. -/
def hardySobolevConstant (p q : ℝ) : ℝ := let p' := p / (p - 1); let q' := q / (q - 1)
  (1 + q / p') ^ (1 / q) * (1 + p' / q) ^ (1 / q')

/-- Definitional unfolding of `MeasureTheory.hardySobolevConstant`. -/
theorem hardySobolevConstant_def (p q : ℝ) : hardySobolevConstant p q =
    (1 + q / (p / (p - 1))) ^ (1 / q) * (1 + (p / (p - 1)) / q) ^ (1 / (q / (q - 1))) := by
  dsimp [hardySobolevConstant]

/-- Evaluation of `MeasureTheory.hardySobolevConstant` at `p = q = 2`. -/
@[simp, grind =] theorem hardySobolevConstant_two_two : hardySobolevConstant 2 2 = 2 := by
  rw [hardySobolevConstant_def, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    show (1 + (2 : ℝ) / 2) = 2 by norm_num, ← Real.rpow_add zero_lt_two]; norm_num

/-- Muckenhoupt–Bradley–Opic–Kufner supremum functional on `(a, b)`. -/
def hardySobolevSupFunctional (p q : ℝ) (v w : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Set.Ioo a b, (∫⁻ t in Set.Ioo x b, ENNReal.ofReal (w t)) ^ (1 / q) *
    (∫⁻ t in Set.Ioo a x, ENNReal.ofReal (v t ^ (1 - p / (p - 1)))) ^ (1 / (p / (p - 1)))

/-- Definitional unfolding of `MeasureTheory.hardySobolevSupFunctional`. -/
theorem hardySobolevSupFunctional_def (p q : ℝ) (v w : ℝ → ℝ) (a b : ℝ) :
    hardySobolevSupFunctional p q v w a b =
      ⨆ x ∈ Set.Ioo a b, (∫⁻ t in Set.Ioo x b, ENNReal.ofReal (w t)) ^ (1 / q) *
        (∫⁻ t in Set.Ioo a x, ENNReal.ofReal (v t ^ (1 - p / (p - 1)))) ^ (1 / (p / (p - 1))) :=
  by dsimp [hardySobolevSupFunctional]
end Defs

/-! ### 2. Sharp Parameterized Bradley Bound on `(0, ∞)` and Interval Helpers -/
section Helpers

private lemma eHardyOp_le_holder_power_theta {p θ : ℝ} (hp : 1 < p) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ω f : ℝ → ℝ≥0∞} (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hfω : ∀ᵐ s ∂volume.restrict (Ioi 0), f s = 0 ∨ (0 < ω s ∧ ω s < ⊤ ∧
      0 < eHardyOp (dualPowerWeightENNReal p ω) s ∧
      eHardyOp (dualPowerWeightENNReal p ω) s < ⊤)) {t : ℝ} (ht0 : 0 < t) :
    eHardyOp f t ≤ (ENNReal.ofReal (1 / (1 - θ))) ^ (1 - 1 / p) *
      (eHardyOp (dualPowerWeightENNReal p ω) t) ^ ((1 - θ) * (1 - 1 / p)) *
      (∫⁻ s in Ioo 0 t, f s ^ p * ω s *
        (eHardyOp (dualPowerWeightENNReal p ω) s) ^ (θ * (p - 1))) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp; set p' := p / (p - 1)
  have hc : p.HolderConjugate p' := .conjExponent hp; have hp'0 := hc.symm.pos
  have h1p' : 1 - 1 / p = 1 / p' := by simp only [p']; field_simp [hp0.ne', hp1.ne']
  set σ := dualPowerWeightENNReal p ω; set W : ℝ → ℝ≥0∞ := eHardyOp σ; set α := θ / p'
  have hsub : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  let u : ℝ → ℝ≥0∞ := fun s ↦ f s * ω s ^ (1 / p) * W s ^ α
  let v : ℝ → ℝ≥0∞ := fun s ↦ ω s ^ (-(1 / p)) * W s ^ (-α)
  have hf_eq : ∀ᵐ s ∂volume.restrict (Ioo 0 t), f s = u s * v s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hfω] with s hs
    rcases hs with hf0 | ⟨h0, ht, hW0, hWt⟩; · simp [u, hf0]
    rw [show u s * v s = f s * ((ω s ^ (1 / p) * ω s ^ (-(1 / p))) * (W s ^ α * W s ^ (-α))) by
        dsimp only [u, v]; ring, ← ENNReal.rpow_add _ _ h0.ne' ht.ne,
      ← ENNReal.rpow_add _ _ hW0.ne' hWt.ne, add_neg_cancel, add_neg_cancel]; simp
  rw [eHardyOp_def, lintegral_congr_ae hf_eq]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 t)) hc (f := u) (g := v)
    (((hf.mono_measure hsub).mul ((hω.mono_measure hsub).pow_const _)).mul
      ((measurable_eHardyOp σ).pow_const _).aemeasurable)
    (((hω.mono_measure hsub).pow_const _).mul
      ((measurable_eHardyOp σ).pow_const _).aemeasurable)).trans <|
    (?_ : _ ≤ (∫⁻ s in Ioo 0 t, f s ^ p * ω s * W s ^ (θ * (p - 1))) ^ (1 / p) *
      (ENNReal.ofReal (1 / (1 - θ)) * W t ^ (1 - θ)) ^ (1 / p')).trans_eq (by rw [
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp'0).le, ← ENNReal.rpow_mul, ← h1p',
        mul_comm])
  rw [show ∫⁻ s in Ioo 0 t, u s ^ p = ∫⁻ s in Ioo 0 t, f s ^ p * ω s * W s ^ (θ * (p - 1)) from
      lintegral_congr fun _ ↦ by simp only [u, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        show α * p = θ * (p - 1) by simp only [α, p']; field_simp [hp0.ne', hp1.ne']],
    show ∫⁻ s in Ioo 0 t, v s ^ p' = ∫⁻ s in Ioo 0 t, σ s * W s ^ (-θ) from lintegral_congr
      fun _ ↦ by simp only [v, σ, dualPowerWeightENNReal_def, p', ENNReal.mul_rpow_of_nonneg _ _
        hp'0.le, ← ENNReal.rpow_mul, neg_mul,
        show α * p' = θ by simp only [α]; field_simp [hp'0.ne'],
        show -(1 / p) * (p / (p - 1)) = -(1 / (p - 1)) by field_simp [hp0.ne', hp1.ne']]]
  gcongr; simpa only [W, eHardyOp_def] using lintegral_Ioo_mul_setLIntegral_Ioo_rpow_neg_le
    ((aemeasurable_dualPowerWeightENNReal (p := p) hω).mono_measure hsub) ht0 hθ0 hθ1

private lemma setLIntegral_Ioi_rpow_inner_le_theta {p q θ : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {h ω : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hB0 : hardyBradleyConst p q h ω ≠ 0)
    (hBtop : hardyBradleyConst p q h ω ≠ ⊤) {s : ℝ} (hs : 0 < s)
    (hWs_pos : 0 < eHardyOp (dualPowerWeightENNReal p ω) s) : (∫⁻ t in Ioi s, h t *
      (eHardyOp (dualPowerWeightENNReal p ω) t) ^ ((1 - θ) * (1 - 1 / p) * q)) ^ (p / q) ≤
        (ENNReal.ofReal (1 / θ)) ^ (p / q) * hardyBradleyConst p q h ω ^ ((1 - θ) * p) *
          (∫⁻ r in Ioi s, h r) ^ (θ * (p / q)) := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  set B := hardyBradleyConst p q h ω; set H : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ r in Ioi t, h r
  set W : ℝ → ℝ≥0∞ := eHardyOp (dualPowerWeightENNReal p ω); have h1θ := sub_pos.mpr hθ1
  have hW_bd (t : ℝ) (ht : s < t) :
      W t ^ ((1 - θ) * (1 - 1 / p) * q) ≤ B ^ ((1 - θ) * q) * H t ^ (-(1 - θ)) := by
    rcases eq_or_ne (H t) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr h1θ),
        ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop).ne']; exact le_top
    have hWt_pos : 0 < ∫⁻ r in Ioo 0 t, dualPowerWeightENNReal p ω r := hWs_pos.trans_le
      (by simpa only [W, eHardyOp_def] using monotone_eHardyOp (dualPowerWeightENNReal p ω) ht.le)
    have hHtop := (setLIntegral_Ioi_lt_top_of_hardyBradleyConst_lt_top hp hq0
      (lt_top_iff_ne_top.mpr hBtop) (hs.trans ht) hWt_pos).ne
    have hmul : H t ^ (1 - θ) * W t ^ ((1 - θ) * (1 - 1 / p) * q) ≤ B ^ ((1 - θ) * q) := by
      have h1 : (H t ^ (1 / q) * W t ^ (1 - 1 / p)) ^ ((1 - θ) * q) ≤ B ^ ((1 - θ) * q) := by
        gcongr; simpa only [W, eHardyOp_def] using mul_le_hardyBradleyConst (hs.trans ht)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (mul_pos h1θ hq0).le, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show (1 / q) * ((1 - θ) * q) = 1 - θ by field_simp [hq0.ne'],
        show (1 - 1 / p) * ((1 - θ) * q) = (1 - θ) * (1 - 1 / p) * q by ring] at h1
    calc W t ^ ((1 - θ) * (1 - 1 / p) * q)
        = (H t ^ (1 - θ) * W t ^ ((1 - θ) * (1 - 1 / p) * q)) * H t ^ (-(1 - θ)) := by
          rw [mul_comm (H t ^ (1 - θ)), mul_assoc (W t ^ _), ← ENNReal.rpow_add _ _ h0 hHtop,
            add_neg_cancel, ENNReal.rpow_zero, mul_one]
      _ ≤ B ^ ((1 - θ) * q) * H t ^ (-(1 - θ)) := by gcongr
  have h1 : ∫⁻ t in Ioi s, h t * W t ^ ((1 - θ) * (1 - 1 / p) * q) ≤
      B ^ ((1 - θ) * q) * ENNReal.ofReal (1 / θ) * H s ^ θ := calc
    ∫⁻ t in Ioi s, h t * W t ^ ((1 - θ) * (1 - 1 / p) * q)
        ≤ ∫⁻ t in Ioi s, B ^ ((1 - θ) * q) * (h t * H t ^ (-(1 - θ))) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ by
            rw [← mul_left_comm (h t)]; exact mul_le_mul_right (hW_bd t ht) (h t))
    _ = B ^ ((1 - θ) * q) * ∫⁻ t in Ioi s, h t * H t ^ (-(1 - θ)) := lintegral_const_mul' _ _
          (ENNReal.rpow_lt_top_of_nonneg (mul_pos h1θ hq0).le hBtop).ne
    _ ≤ B ^ ((1 - θ) * q) * (ENNReal.ofReal (1 / θ) * H s ^ θ) := by
          gcongr; simpa only [sub_sub_cancel] using lintegral_Ioi_mul_setLIntegral_Ioi_rpow_neg_le
            (hh.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hs.le) le_rfl))
            hs h1θ (sub_lt_self 1 hθ0)
    _ = _ := by ring
  refine (ENNReal.rpow_le_rpow h1 (div_pos hp0 hq0).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp0 hq0).le, ENNReal.mul_rpow_of_nonneg _ _
    (div_pos hp0 hq0).le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((1 - θ) * q) * (p / q) = (1 - θ) * p by field_simp [hq0.ne']]; ring

private lemma lintegral_eHardyOp_rpow_mul_le_theta_main {p q θ : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {h ω f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hfω : ∀ᵐ s ∂volume.restrict (Ioi 0), f s = 0 ∨ (0 < ω s ∧ ω s < ⊤ ∧
      0 < eHardyOp (dualPowerWeightENNReal p ω) s ∧ eHardyOp (dualPowerWeightENNReal p ω) s < ⊤))
    (hB0 : hardyBradleyConst p q h ω ≠ 0) (hBtop : hardyBradleyConst p q h ω ≠ ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal ((1 / (1 - θ)) ^ (1 - 1 / p) * (1 / θ) ^ (1 / q)) *
        hardyBradleyConst p q h ω * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  have h1θ := sub_pos.mpr hθ1; set B := hardyBradleyConst p q h ω
  set F := ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s; set σ := dualPowerWeightENNReal p ω
  set W : ℝ → ℝ≥0∞ := eHardyOp σ; set S : Set ℝ := {t ∈ Ioi (0 : ℝ) | W t < ⊤}
  have hS_m : MeasurableSet S := measurableSet_Ioi.inter (measurableSet_lt (measurable_eHardyOp σ)
    measurable_const)
  have hS_sub : S ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht.1; have houter_eq : ∫⁻ t in Ioi (0 : ℝ),
      (eHardyOp f t) ^ q * h t = ∫⁻ t in S, (eHardyOp f t) ^ q * h t := by
    conv_lhs => rw [← union_sdiff_cancel hS_sub]
    have hdiff_zero : ∫⁻ t in Ioi (0 : ℝ) \ S, h t = 0 := by
      simpa only [S, W, eHardyOp_def, σ] using setLIntegral_Ioi_sdiff_dualPowerWeight_lt_top_eq_zero
        hp hq0 (lt_top_iff_ne_top.mpr hBtop)
    rw [lintegral_union (measurableSet_Ioi.diff hS_m) disjoint_sdiff_self_right, lintegral_congr_ae
      (((lintegral_eq_zero_iff' (hh.mono_measure (Measure.restrict_mono sdiff_subset
        le_rfl))).mp hdiff_zero).mono fun t ht ↦ by rw [show h t = 0 from ht, mul_zero]),
      lintegral_zero, add_zero]
  set r := q / p; have hr1 : 1 ≤ r := (one_le_div hp0).mpr hpq; have hr0 := zero_lt_one.trans_le hr1
  set g : ℝ → ℝ≥0∞ := fun s ↦ f s ^ p * ω s * W s ^ (θ * (p - 1))
  set w : ℝ → ℝ≥0∞ := fun t ↦ h t * W t ^ ((1 - θ) * (1 - 1 / p) * q)
  have hMink := TauCeti.lintegral_mul_setLIntegral_rpow_le (ν := volume.restrict S)
    (μ := volume.restrict (Ioi (0 : ℝ))) (R := fun t s ↦ s < t) (w := w) (g := g)
    (measurableSet_lt measurable_snd measurable_fst) ((hh.mono_measure (Measure.restrict_mono
      hS_sub le_rfl)).mul ((measurable_eHardyOp σ).pow_const _).aemeasurable)
    (((hf.pow_const p).mul hω).mul ((measurable_eHardyOp σ).pow_const _).aemeasurable) hr1
  have hstep2 : ∫⁻ t in S, (eHardyOp f t) ^ q * h t ≤
      (ENNReal.ofReal (1 / (1 - θ))) ^ ((1 - 1 / p) * q) * (∫⁻ s in Ioi (0 : ℝ), g s *
        (∫⁻ t in S, {t | s < t}.indicator w t) ^ r⁻¹) ^ r := by
    refine (?_ : ∫⁻ t in S, (eHardyOp f t) ^ q * h t ≤ (ENNReal.ofReal (1 / (1 - θ))) ^
        ((1 - 1 / p) * q) * ∫⁻ t in S, w t * (∫⁻ s in {s | s < t}, g s ∂volume.restrict (Ioi 0)) ^
        r).trans (by gcongr); rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg
      (mul_nonneg (sub_nonneg.mpr ((div_lt_one hp0).mpr hp).le) hq0.le) ENNReal.ofReal_ne_top).ne]
    refine setLIntegral_mono_ae' hS_m (ae_of_all _ fun t ht ↦ ?_)
    rw [show ∫⁻ s in {s | s < t}, g s ∂volume.restrict (Ioi 0) = ∫⁻ s in Ioo 0 t, g s by
      change ∫⁻ s in Iio t, g s ∂volume.restrict (Ioi 0) = _; rw [Measure.restrict_restrict
        measurableSet_Iio, show Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t by
          ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]]]
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow
      (eHardyOp_le_holder_power_theta hp hθ0 hθ1 hω hf hfω ht.1) hq0.le) (h t)).trans_eq ?_
    simp only [w, r, g, W, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
      show (1 / p) * q = q / p by ring]; ring
  have hstep3 : ∫⁻ s in Ioi (0 : ℝ), g s * (∫⁻ t in S, {t | s < t}.indicator w t) ^ r⁻¹ ≤
      (ENNReal.ofReal (1 / θ)) ^ (p / q) * B ^ p * F := by
    refine (lintegral_mono_ae ?_).trans_eq (lintegral_const_mul'' _ ((hf.pow_const p).mul hω))
    filter_upwards [hfω, ae_restrict_mem measurableSet_Ioi] with s hs_case hs
    rcases hs_case with hf0 | ⟨_, _, hWs_pos, _⟩; · simp [g, hf0, ENNReal.zero_rpow_of_pos hp0]
    have hsub : ∫⁻ t in S, {t | s < t}.indicator w t ≤ ∫⁻ t in Ioi s, w t := by
      change ∫⁻ t in S, (Ioi s).indicator w t ≤ _
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      exact lintegral_mono_set inter_subset_left
    calc g s * (∫⁻ t in S, {t | s < t}.indicator w t) ^ r⁻¹
        ≤ g s * (∫⁻ t in Ioi s, w t) ^ (p / q) := by rw [show r⁻¹ = p / q by simp [r]]; gcongr
      _ ≤ g s * ((ENNReal.ofReal (1 / θ)) ^ (p / q) * B ^ ((1 - θ) * p) *
            (∫⁻ r in Ioi s, h r) ^ (θ * (p / q))) := by
          gcongr; exact setLIntegral_Ioi_rpow_inner_le_theta hp hpq hθ0 hθ1 hh hB0 hBtop hs hWs_pos
      _ = (ENNReal.ofReal (1 / θ)) ^ (p / q) * B ^ ((1 - θ) * p) * ((∫⁻ r in Ioi s, h r) ^
            (1 / q) * W s ^ (1 - 1 / p)) ^ (θ * p) * (f s ^ p * ω s) := by
          simp only [g, ENNReal.mul_rpow_of_nonneg _ _ (mul_pos hθ0 hp0).le, ← ENNReal.rpow_mul,
            show θ * (p - 1) = (1 - 1 / p) * (θ * p) by field_simp [hp0.ne'],
            show θ * (p / q) = (1 / q) * (θ * p) by field_simp [hq0.ne']]; ring
      _ ≤ (ENNReal.ofReal (1 / θ)) ^ (p / q) * B ^ ((1 - θ) * p) * B ^ (θ * p) * (f s ^ p * ω s) :=
          by gcongr; simpa only [W, eHardyOp_def] using mul_le_hardyBradleyConst hs
      _ = _ := by rw [mul_assoc ((ENNReal.ofReal (1 / θ)) ^ (p / q)),
            ← ENNReal.rpow_add _ _ hB0 hBtop, show (1 - θ) * p + θ * p = p by ring]
  rw [one_div, ENNReal.rpow_inv_le_iff hq0, houter_eq]
  refine (hstep2.trans (by gcongr : _ ≤ (ENNReal.ofReal (1 / (1 - θ))) ^ ((1 - 1 / p) * q) *
    ((ENNReal.ofReal (1 / θ)) ^ (p / q) * B ^ p * F) ^ r)).trans_eq ?_
  simp only [r, ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg zero_le_one h1θ.le) _),
    ← ENNReal.ofReal_rpow_of_pos (div_pos zero_lt_one h1θ), ← ENNReal.ofReal_rpow_of_pos
    (div_pos zero_lt_one hθ0), ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, show (p / q) * (q / p) = 1 by
      field_simp [hp0.ne', hq0.ne'],
    show p * (q / p) = q by field_simp [hp0.ne'], show (1 / p) * q = q / p by ring]
  rw [ENNReal.rpow_one, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]; ring

private lemma setLIntegral_Ioo_add_left (a c d : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo c d, g (a + u) = ∫⁻ x in Ioo (a + c) (a + d), g x := by
  have himg : (fun u : ℝ ↦ a + u) '' Ioo c d = Ioo (a + c) (a + d) := by
    ext x; simp only [mem_image, mem_Ioo]; exact ⟨fun ⟨_, _, h⟩ ↦ h ▸ ⟨by linarith, by linarith⟩,
      fun _ ↦ ⟨x - a, ⟨by linarith, by linarith⟩, add_sub_cancel a x⟩⟩
  rw [← himg, ← (measurePreserving_add_left (volume : Measure ℝ) a).setLIntegral_comp_emb
    (measurableEmbedding_addLeft a) g (Ioo c d)]

private lemma ae_add_left_Ioo {a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume.restrict (Ioo a b)), P x) :
    ∀ᵐ u ∂(volume.restrict (Ioo 0 (b - a))), P (a + u) :=
  ((show (fun u : ℝ ↦ a + u) ⁻¹' Ioo a b = Ioo 0 (b - a) by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩) ▸
      (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
        measurableSet_Ioo).quasiMeasurePreserving.ae hP

private lemma setLIntegral_Ioo_ofReal_pos {u v : ℝ} (huv : u < v) {g : ℝ → ℝ}
    (hg : AEMeasurable g (volume.restrict (Ioo u v)))
    (hpos : ∀ᵐ x ∂(volume.restrict (Ioo u v)), 0 < g x) :
    0 < ∫⁻ x in Ioo u v, ENNReal.ofReal (g x) := by
  rw [pos_iff_ne_zero]; intro h0; rw [lintegral_eq_zero_iff' hg.ennreal_ofReal] at h0
  have hvol0 : volume (Ioo u v) = 0 := by
    rw [← ae_restrict_eq_bot, ← eventually_false_iff_eq_bot]
    exact (h0.and hpos).mono fun _ ⟨hx0, hxpos⟩ ↦ (ENNReal.ofReal_pos.mpr hxpos).ne' hx0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0; linarith

private lemma tendsto_add_sub_div_nat (a x : ℝ) :
    Tendsto (fun n : ℕ ↦ a + (x - a) / ((n : ℝ) + 2)) atTop (𝓝 a) := by
  simpa only [add_zero] using (tendsto_const_nhds (x := a)).add
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma ennreal_ofReal_abs_le_lintegral_deriv {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsLocallyAbsContOnIoo φ a b) {x : ℝ} (hx : x ∈ Ioo a b) :
    ENNReal.ofReal |φ x| ≤ ∫⁻ t in Ioo a x, ENNReal.ofReal |deriv φ t| := by
  let c : ℕ → ℝ := fun n ↦ a + (x - a) / ((n : ℝ) + 2)
  have hc_mem (n : ℕ) : c n ∈ Ioo a x :=
    ⟨lt_add_of_pos_right a (div_pos (sub_pos.mpr hx.1) (by positivity)), by
      have := div_lt_self (sub_pos.mpr hx.1) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
      dsimp [c]; linarith⟩
  have hbound (n : ℕ) :
      ENNReal.ofReal |φ x - φ (c n)| ≤ ∫⁻ t in Ioo a x, ENNReal.ofReal |deriv φ t| := by
    have hac := hφ.1 (c n) x (hc_mem n).1 (hc_mem n).2.le hx.2
    refine (ENNReal.ofReal_le_ofReal (show |φ x - φ (c n)| ≤ ∫ t in c n..x, |deriv φ t| by
      rw [← hac.integral_deriv_eq_sub]
      exact intervalIntegral.abs_integral_le_integral_abs (hc_mem n).2.le)).trans ?_
    have hnorm := ofReal_integral_eq_lintegral_ofReal hac.intervalIntegrable_deriv.norm.1
      (ae_of_all _ fun _ ↦ norm_nonneg _); simp only [Real.norm_eq_abs] at hnorm
    rw [intervalIntegral.integral_of_le (hc_mem n).2.le, hnorm,
      setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    exact lintegral_mono_set (Ioo_subset_Ioo_left (hc_mem n).1.le)
  have h0 : Tendsto (fun n ↦ φ (c n)) atTop (𝓝 0) := hφ.2.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_add_sub_div_nat a x)
      (Eventually.of_forall fun n ↦ (hc_mem n).1))
  have hsub : Tendsto (fun n ↦ φ x - φ (c n)) atTop (𝓝 (φ x)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := φ x)).sub h0
  exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((continuous_abs.tendsto (φ x)).comp hsub)) (Eventually.of_forall hbound)
end Helpers

/-! ### 3. Main Weighted Hardy–Sobolev Theorems on `(a, b)` -/

section MainTheorems
/-- **1D Weighted Hardy–Sobolev inequality on `(a, b)`** (Opic–Kufner, 1990, Theorem 1.14):
for `a < b`, `1 < p ≤ q`, positive weights `v, w` on `[a, b]`, and locally absolutely continuous
`φ` on `(a, b)` vanishing as `x → a⁺`. -/
theorem lintegral_rpow_mul_le_of_isLocallyAbsContOnIoo {p q a b : ℝ} (hab : a < b) (hp : 1 < p)
    (hpq : p ≤ q) {v w φ : ℝ → ℝ} (hv : IsPositiveWeightOn v a b) (hw : IsPositiveWeightOn w a b)
    (hφ : IsLocallyAbsContOnIoo φ a b) :
    (∫⁻ x in Set.Ioo a b, ENNReal.ofReal (|φ x| ^ q * w x)) ^ (1 / q) ≤
      ENNReal.ofReal (hardySobolevConstant p q) * hardySobolevSupFunctional p q v w a b *
        (∫⁻ x in Set.Ioo a b, ENNReal.ofReal (|deriv φ x| ^ p * v x)) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; have hq := hp.trans_le hpq; have hq0 := zero_lt_one.trans hq
  have hp1 := sub_pos.mpr hp; set p' := p / (p - 1); have hp' := div_pos hp0 hp1
  have hc_pos : 0 < hardySobolevConstant p q := by rw [hardySobolevConstant_def]; positivity
  have hv_ae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv.2
  have hw_ae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hw.2
  have hv_pos {u z : ℝ} (hau : a ≤ u) (huz : u < z) (hzb : z ≤ b) :
      0 < ∫⁻ t in Ioo u z, ENNReal.ofReal (v t ^ (1 - p')) := setLIntegral_Ioo_ofReal_pos huz
    (hv.1.pow_const _).aemeasurable ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hau hzb)
      hv_ae).mono fun _ h ↦ Real.rpow_pos_of_pos h _)
  set F := ∫⁻ x in Ioo a b, ENNReal.ofReal (|deriv φ x| ^ p * v x)
  rcases eq_or_ne F ⊤ with hF_top | hF_ne_top
  · set x₀ := (a + b) / 2
    have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    have hw_pos := setLIntegral_Ioo_ofReal_pos hx₀.2 hw.1.aemeasurable
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hx₀.1.le) hw_ae)
    have hM_pos : 0 < hardySobolevSupFunctional p q v w a b := by
      rw [hardySobolevSupFunctional_def]
      exact (ENNReal.mul_pos (ENNReal.rpow_pos_of_nonneg hw_pos (one_div_pos.mpr hq0).le).ne'
        (ENNReal.rpow_pos_of_nonneg (hv_pos le_rfl hx₀.1 hx₀.2.le)
          (one_div_pos.mpr hp').le).ne').trans_le
        (le_iSup₂ (f := fun x (_ : x ∈ Ioo a b) ↦ (∫⁻ t in Ioo x b, ENNReal.ofReal (w t)) ^
          (1 / q) * (∫⁻ t in Ioo a x, ENNReal.ofReal (v t ^ (1 - p'))) ^ (1 / p')) x₀ hx₀)
    rw [hF_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hc_pos).ne' hM_pos.ne')]; exact le_top
  rcases eq_or_ne F 0 with hF0 | hF_ne0
  · have hae0 : ∀ᵐ x ∂(volume.restrict (Ioo a b)), deriv φ x = 0 := by
      have hm := (((continuous_abs.measurable.comp (measurable_deriv φ)).pow_const p).mul
        hv.1).ennreal_ofReal.aemeasurable (μ := volume.restrict (Ioo a b))
      filter_upwards [(lintegral_eq_zero_iff' hm).mp hF0, hv_ae] with x hx0 hxv
      exact abs_eq_zero.mp <| by_contra fun hne ↦ (Real.rpow_pos_of_pos (lt_of_le_of_ne
        (abs_nonneg _) (Ne.symm hne)) p).not_ge (nonpos_of_mul_nonpos_left
          (ENNReal.ofReal_eq_zero.mp hx0) hxv)
    have hLHS0 : ∫⁻ x in Ioo a b, ENNReal.ofReal (|φ x| ^ q * w x) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans lintegral_zero
      have hle := ennreal_ofReal_abs_le_lintegral_deriv hφ hx
      rw [show ∫⁻ t in Ioo a x, ENNReal.ofReal |deriv φ t| = 0 from (lintegral_congr_ae
        (g := fun _ ↦ 0) ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)
          hae0).mono fun _ ht ↦ by simp [ht])).trans lintegral_zero, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at hle
      simp [abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)), Real.zero_rpow hq0.ne']
    rw [hLHS0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]; exact bot_le
  rcases eq_or_ne (hardySobolevSupFunctional p q v w a b) ⊤ with hM_top | hM_ne_top
  · rw [hM_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne',
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hF_ne0) hF_ne_top).ne']; exact le_top
  let h₀ : ℝ → ℝ≥0∞ := (Ioo 0 (b - a)).indicator (fun t ↦ ENNReal.ofReal (w (a + t)))
  let ω₀ : ℝ → ℝ≥0∞ := fun t ↦ if t ∈ Ioo 0 (b - a) then ENNReal.ofReal (v (a + t)) else ⊤
  let f₀ : ℝ → ℝ≥0∞ := (Ioo 0 (b - a)).indicator (fun s ↦ ENNReal.ofReal |deriv φ (a + s)|)
  have hω_eq (s : ℝ) (hs : s ∈ Ioo 0 (b - a)) : ω₀ s = ENNReal.ofReal (v (a + s)) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have h1p' : 1 - 1 / p = 1 / p' := by simp only [p']; field_simp [hp0.ne', hp1.ne']
  have hneg_exp : -(1 / (p - 1)) = 1 - p' := by simp only [p']; field_simp [hp1.ne']; ring
  have hdual_eq {t : ℝ} (htb : t ≤ b - a) : ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω₀ s =
      ∫⁻ u in Ioo a (a + t), ENNReal.ofReal (v u ^ (1 - p')) := by
    rw [show ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω₀ s =
        ∫⁻ s in Ioo 0 t, ENNReal.ofReal (v (a + s) ^ (1 - p')) by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htb)
        (ae_add_left_Ioo hv_ae), ae_restrict_mem measurableSet_Ioo] with s hs_pos hs_mem
      rw [dualPowerWeightENNReal_def, hω_eq s (Ioo_subset_Ioo_right htb hs_mem), hneg_exp,
        ENNReal.ofReal_rpow_of_pos hs_pos],
      setLIntegral_Ioo_add_left a 0 t (fun u ↦ ENNReal.ofReal (v u ^ (1 - p'))), add_zero]
  have hh_ioo (s : ℝ) (hs : 0 < s) (hsb : s < b - a) :
      ∫⁻ r in Ioi s, h₀ r = ∫⁻ u in Ioo (a + s) b, ENNReal.ofReal (w u) := by
    rw [show ∫⁻ r in Ioi s, h₀ r = ∫⁻ r in Ioo s (b - a), ENNReal.ofReal (w (a + r)) from by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_comm, show Ioi s ∩ Ioo 0 (b - a) = Ioo s (b - a) by
            ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
            exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.trans h1, h2⟩⟩],
      setLIntegral_Ioo_add_left a s (b - a) (fun u ↦ ENNReal.ofReal (w u)),
      show a + (b - a) = b by ring]
  have hB_le : hardyBradleyConst p q h₀ ω₀ ≤ hardySobolevSupFunctional p q v w a b := by
    rw [hardyBradleyConst_le_iff]; intro t ht; by_cases htb : t < b - a
    · rw [hh_ioo t ht htb, hdual_eq htb.le, h1p', hardySobolevSupFunctional_def]
      exact le_iSup₂ (f := fun y (_ : y ∈ Ioo a b) ↦ (∫⁻ u in Ioo y b, ENNReal.ofReal (w u)) ^
        (1 / q) * (∫⁻ u in Ioo a y, ENNReal.ofReal (v u ^ (1 - p'))) ^ (1 / p')) (a + t)
        ⟨by linarith, by linarith⟩
    · rw [show ∫⁻ s in Ioi t, h₀ s = 0 from by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          show Ioo 0 (b - a) ∩ Ioi t = ∅ by
            ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi, mem_empty_iff_false, iff_false]
            exact fun ⟨_, hts⟩ ↦ by linarith, setLIntegral_empty],
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0), zero_mul]; exact bot_le
  have hB0 : hardyBradleyConst p q h₀ ω₀ ≠ 0 := by
    let t₀ := (b - a) / 2; have ht₀ : 0 < t₀ := half_pos (sub_pos.mpr hab)
    have ht₀b : t₀ < b - a := half_lt_self (sub_pos.mpr hab)
    have hH0 : 0 < ∫⁻ s in Ioi t₀, h₀ s := by
      rw [hh_ioo t₀ ht₀ ht₀b]; exact setLIntegral_Ioo_ofReal_pos (by linarith) hw.1.aemeasurable
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by linarith)) hw_ae)
    have hW0 : 0 < ∫⁻ s in Ioo 0 t₀, dualPowerWeightENNReal p ω₀ s := by
      rw [hdual_eq ht₀b.le]; exact hv_pos le_rfl (by linarith) (by linarith)
    exact (ENNReal.mul_pos (ENNReal.rpow_pos_of_nonneg hH0 (one_div_pos.mpr hq0).le).ne'
      (ENNReal.rpow_pos_of_nonneg hW0 (by rw [h1p']; exact (one_div_pos.mpr hp').le)).ne'
      |>.trans_le (mul_le_hardyBradleyConst ht₀)).ne'
  have hBtop : hardyBradleyConst p q h₀ ω₀ ≠ ⊤ :=
    (hB_le.trans_lt (lt_top_iff_ne_top.mpr hM_ne_top)).ne
  have hfω : ∀ᵐ s ∂volume.restrict (Ioi 0), f₀ s = 0 ∨ (0 < ω₀ s ∧ ω₀ s < ⊤ ∧
      0 < eHardyOp (dualPowerWeightENNReal p ω₀) s ∧
      eHardyOp (dualPowerWeightENNReal p ω₀) s < ⊤) := by
    filter_upwards [ae_restrict_of_ae <| (ae_restrict_iff' measurableSet_Ioo).mp
      (ae_add_left_Ioo hv_ae)] with s hs_v; by_cases hs : s ∈ Ioo 0 (b - a)
    · have hWs_pos : 0 < eHardyOp (dualPowerWeightENNReal p ω₀) s := by
        rw [eHardyOp_def, hdual_eq hs.2.le]
        exact hv_pos le_rfl (by linarith [hs.1]) (by linarith [hs.2])
      have hHs_pos : 0 < ∫⁻ r in Ioi s, h₀ r := by
        rw [hh_ioo s hs.1 hs.2]
        exact setLIntegral_Ioo_ofReal_pos (by linarith [hs.2]) hw.1.aemeasurable
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by linarith [hs.1])) hw_ae)
      exact Or.inr ⟨by rw [hω_eq s hs]; exact ENNReal.ofReal_pos.mpr (hs_v hs),
        by rw [hω_eq s hs]; exact ENNReal.ofReal_lt_top, hWs_pos, by
          rw [eHardyOp_def]; exact
            setLIntegral_Ioo_dualPowerWeight_lt_top_of_hardyBradleyConst_lt_top
              hp hq0 (lt_top_iff_ne_top.mpr hBtop) hs.1 hHs_pos⟩
    · exact Or.inl (indicator_of_notMem hs _)
  set θ := p' / (p' + q); have hθ0 := div_pos hp' (add_pos hp' hq0)
  have hθ1 : θ < 1 := (div_lt_one (add_pos hp' hq0)).mpr (lt_add_of_pos_right p' hq0)
  have hBr := lintegral_eHardyOp_rpow_mul_le_theta_main (h := h₀) (ω := ω₀) (f := f₀)
    hp hpq hθ0 hθ1 ((ENNReal.measurable_ofReal.comp
      (hw.1.comp (measurable_const_add a))).indicator measurableSet_Ioo).aemeasurable
    (Measurable.ite measurableSet_Ioo (ENNReal.measurable_ofReal.comp
      (hv.1.comp (measurable_const_add a))) measurable_const).aemeasurable
    ((ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
      (measurable_deriv φ)).comp (measurable_const_add a))).indicator
      measurableSet_Ioo).aemeasurable hfω hB0 hBtop
  have hLHS_le : ∫⁻ x in Ioo a b, ENNReal.ofReal (|φ x| ^ q * w x) ≤
      ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f₀ t) ^ q * h₀ t := by
    rw [← show ∫⁻ t in Ioo 0 (b - a), ENNReal.ofReal (|φ (a + t)| ^ q * w (a + t)) =
        ∫⁻ x in Ioo a b, ENNReal.ofReal (|φ x| ^ q * w x) from by
      rw [setLIntegral_Ioo_add_left a 0 (b - a) (fun x ↦ ENNReal.ofReal (|φ x| ^ q * w x)),
        add_zero, show a + (b - a) = b by ring]]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)).trans
      (lintegral_mono_set Ioo_subset_Ioi_self)
    have hφt : ENNReal.ofReal |φ (a + t)| ≤ eHardyOp f₀ t := by
      have h2 : ∫⁻ u in Ioo a (a + t), ENNReal.ofReal |deriv φ u| = eHardyOp f₀ t := by
        have hadd0 := setLIntegral_Ioo_add_left a 0 t (fun u ↦ ENNReal.ofReal |deriv φ u|)
        rw [add_zero] at hadd0; rw [eHardyOp_def, ← hadd0]
        exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (indicator_of_mem
          (Ioo_subset_Ioo_right ht.2.le hs) (fun s ↦ ENNReal.ofReal |deriv φ (a + s)|)).symm
      exact (ennreal_ofReal_abs_le_lintegral_deriv hφ
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_eq h2
    by_cases hwt : 0 ≤ w (a + t)
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
        show h₀ t = ENNReal.ofReal (w (a + t)) from indicator_of_mem ht _]; gcongr
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (abs_nonneg _) _) (le_of_not_ge hwt))]; exact bot_le
  have hRHS_eq : ∫⁻ s in Ioi (0 : ℝ), f₀ s ^ p * ω₀ s = F := by
    rw [show ∫⁻ s in Ioi (0 : ℝ), f₀ s ^ p * ω₀ s = ∫⁻ s in Ioo 0 (b - a), f₀ s ^ p * ω₀ s by
        conv_lhs => rw [← union_sdiff_cancel (Ioo_subset_Ioi_self : Ioo 0 (b - a) ⊆ Ioi 0)]
        rw [lintegral_union (measurableSet_Ioi.diff measurableSet_Ioo) disjoint_sdiff_self_right,
          setLIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioo) (g := fun _ ↦ 0)
            fun s hs ↦ by simp only [f₀, indicator_of_notMem hs.2, ENNReal.zero_rpow_of_pos hp0,
              zero_mul], lintegral_zero, add_zero],
      show F = ∫⁻ s in Ioo 0 (b - a), ENNReal.ofReal (|deriv φ (a + s)| ^ p * v (a + s)) by rw
        [setLIntegral_Ioo_add_left a 0 (b - a) (fun x ↦ ENNReal.ofReal (|deriv φ x| ^ p * v x)),
          add_zero, show a + (b - a) = b by ring]]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [f₀]; rw [indicator_of_mem hs, hω_eq s hs]; by_cases hvs : 0 ≤ v (a + s)
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hvs), ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) (le_of_not_ge hvs)),
        mul_zero]
  have hK_le : ENNReal.ofReal ((1 / (1 - θ)) ^ (1 - 1 / p) * (1 / θ) ^ (1 / q)) ≤
      ENNReal.ofReal (hardySobolevConstant p q) := by
    have hsum : 0 < p' + q := add_pos hp' hq0; have hq1 := sub_pos.mpr hq
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h1p', show 1 / (1 - θ) = 1 + p' / q by dsimp [θ]; field_simp [hsum.ne', hq0.ne']; ring,
      show 1 / θ = 1 + q / p' by dsimp [θ]; rw [one_div_div, add_div, div_self hp'.ne'],
      mul_comm, hardySobolevConstant_def]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [div_pos hp' hq0]) ?_) (Real.rpow_nonneg (by positivity) _)
    rw [← h1p', show 1 / (q / (q - 1)) = 1 - 1 / q by field_simp [hq0.ne', hq1.ne']]
    linarith [one_div_le_one_div_of_le hp0 hpq]
  exact ((ENNReal.rpow_le_rpow hLHS_le (one_div_pos.mpr hq0).le).trans hBr).trans
    (by rw [hRHS_eq]; gcongr)

/-- **Necessity of the Opic–Kufner finiteness condition on `(a, b)`**:
if the weighted Hardy–Sobolev inequality holds with constant `C : ℝ≥0∞` for all `φ` satisfying
`IsLocallyAbsContOnIoo φ a b`, then `hardySobolevSupFunctional p q v w a b ≤ C`. -/
theorem hardySobolevSupFunctional_le_of_lintegral_rpow_mul_le {p q a b : ℝ} (_hab : a < b)
    (hp : 1 < p) (hq : 0 < q) {v w : ℝ → ℝ} (hv : IsPositiveWeightOn v a b)
    (hw : IsPositiveWeightOn w a b) {C : ℝ≥0∞} (hC : ∀ φ : ℝ → ℝ, IsLocallyAbsContOnIoo φ a b →
      (∫⁻ x in Set.Ioo a b, ENNReal.ofReal (|φ x| ^ q * w x)) ^ (1 / q) ≤
        C * (∫⁻ x in Set.Ioo a b, ENNReal.ofReal (|deriv φ x| ^ p * v x)) ^ (1 / p)) :
    hardySobolevSupFunctional p q v w a b ≤ C := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp; set p' := p / (p - 1)
  have hp' := div_pos hp0 hp1
  have h1p' : 1 - 1 / p = 1 / p' := by simp only [p']; field_simp [hp0.ne', hp1.ne']
  have hexp_neg : 1 - p' < 0 := by simp only [p']; rw [sub_lt_zero, one_lt_div hp1]; linarith
  have hexp_mul : (1 - p') * p = -p' := by simp only [p']; field_simp [hp1.ne']; ring
  have hv_ae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv.2
  rw [hardySobolevSupFunctional_def, iSup₂_le_iff]; intro x₀ hx₀
  let c : ℕ → ℝ := fun n ↦ a + (x₀ - a) / ((n : ℝ) + 2); let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hc_gt (n : ℕ) : a < c n :=
    lt_add_of_pos_right a (div_pos (sub_pos.mpr hx₀.1) (by positivity))
  have hc_lt (n : ℕ) : c n < x₀ := by
    have := div_lt_self (sub_pos.mpr hx₀.1) (by linarith : (1 : ℝ) < (n : ℝ) + 2); dsimp [c]
    linarith
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let G : ℕ → ℝ → ℝ := fun n s ↦ (max (v s) 0 + ε n) ^ (1 - p')
  let g : ℕ → ℝ → ℝ := fun n s ↦ (Ioo (c n) x₀).indicator (G n) s
  let φ : ℕ → ℝ → ℝ := fun n t ↦ ∫ s in a..t, g n s
  have hG_pos (n : ℕ) (s : ℝ) : 0 < G n s :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le (hε_pos n) (le_add_of_nonneg_left (le_max_right _ _))) _
  have hG_le (n : ℕ) (s : ℝ) : G n s ≤ (ε n) ^ (1 - p') :=
    Real.rpow_le_rpow_of_nonpos (hε_pos n) (le_add_of_nonneg_left (le_max_right _ _)) hexp_neg.le
  have hg_int (n : ℕ) (u v' : ℝ) : IntervalIntegrable (g n) volume u v' := by
    refine IntervalIntegrable.mono_fun (intervalIntegrable_const : IntervalIntegrable
      (fun _ ↦ (ε n) ^ (1 - p')) volume u v') ((((hv.1.max measurable_const).add
      measurable_const).pow_const _).indicator measurableSet_Ioo).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Ioo (c n) x₀
    · simpa [g, indicator_of_mem hs, Real.norm_of_nonneg (hG_pos n s).le,
        Real.norm_of_nonneg (Real.rpow_nonneg (hε_pos n).le _)] using hG_le n s
    · simp [g, indicator_of_notMem hs]
  have hG_int (n : ℕ) : IntegrableOn (G n) (Ioo (c n) x₀) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hc_lt n).le).mp
      (hg_int n (c n) x₀)).congr_fun (fun s hs ↦ indicator_of_mem hs _) measurableSet_Ioo
  have hφ_ac (n : ℕ) : IsLocallyAbsContOnIoo (φ n) a b := by
    refine ⟨fun c' d' hc' hc'd' _ ↦ ?_, tendsto_const_nhds.congr' ((Eventually.and
      (nhdsWithin_le_nhds (Iio_mem_nhds (hc_gt n))) self_mem_nhdsWithin).mono fun t ht ↦ ?_)⟩
    · refine ((hg_int n a d').absolutelyContinuousOnInterval_intervalIntegral
        left_mem_uIcc).mono ?_
      rw [uIcc_of_le hc'd', uIcc_of_le (hc'.le.trans hc'd')]; exact Icc_subset_Icc_left hc'.le
    · rw [eq_comm, show φ n t = ∫ s in a..t, g n s from rfl, intervalIntegral.integral_of_le
        ht.2.le]; exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
          indicator_of_notMem (fun hm ↦ (hm.1.trans_le (hs.2.trans ht.1.le)).false) _
  let I : ℕ → ℝ := fun n ↦ ∫ s in Ioo (c n) x₀, G n s; have hI_pos (n : ℕ) : 0 < I n := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s ↦ (hG_pos n s).le)
      (hG_int n)).mpr ?_; rw [Function.support_eq_univ (fun s ↦ (hG_pos n s).ne'), univ_inter,
        Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hc_lt n))
  have hI_bound (n : ℕ) : (∫⁻ t in Ioo x₀ b, ENNReal.ofReal (w t)) ^ (1 / q) *
      (ENNReal.ofReal (I n)) ^ (1 / p') ≤ C := by
    have hφ_eq {t : ℝ} (ht : x₀ < t) : φ n t = I n := by
      have h0 : ∫ s in x₀..t, g n s = 0 := by
        rw [intervalIntegral.integral_of_le ht.le]; exact setIntegral_eq_zero_of_forall_eq_zero
          fun s hs ↦ indicator_of_notMem (fun hm ↦ (hm.2.trans hs.1).false) _
      have h1 : ∫ s in a..x₀, g n s = I n := by
        rw [intervalIntegral.integral_of_le hx₀.1.le, integral_Ioc_eq_integral_Ioo,
          show ∫ s in Ioo a x₀, g n s = ∫ s in Ioo a x₀, (Ioo (c n) x₀).indicator (G n) s
            from rfl, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_left (hc_gt n).le)]
      dsimp only [φ]; rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_int n a x₀) (hg_int n x₀ t), h0, add_zero, h1]
    have hI_nn := (hI_pos n).le
    have hLHS : ENNReal.ofReal (I n) * (∫⁻ t in Ioo x₀ b, ENNReal.ofReal (w t)) ^ (1 / q) ≤
        (∫⁻ t in Ioo a b, ENNReal.ofReal (|φ n t| ^ q * w t)) ^ (1 / q) := calc
      ENNReal.ofReal (I n) * (∫⁻ t in Ioo x₀ b, ENNReal.ofReal (w t)) ^ (1 / q)
          = ((ENNReal.ofReal (I n)) ^ q * ∫⁻ t in Ioo x₀ b, ENNReal.ofReal (w t)) ^ (1 / q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq).le, ← ENNReal.rpow_mul,
              mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      _ = (∫⁻ t in Ioo x₀ b, ENNReal.ofReal (|φ n t| ^ q * w t)) ^ (1 / q) := by
            congr 1; rw [← lintegral_const_mul'' (ENNReal.ofReal (I n) ^ q)
              (ENNReal.measurable_ofReal.comp hw.1).aemeasurable
              (f := fun t ↦ ENNReal.ofReal (w t))]
            exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
              rw [hφ_eq ht.1, abs_of_nonneg hI_nn, ENNReal.ofReal_mul (Real.rpow_nonneg hI_nn _),
                ENNReal.ofReal_rpow_of_nonneg hI_nn hq.le]
      _ ≤ _ := ENNReal.rpow_le_rpow (lintegral_mono_set (Ioo_subset_Ioo_left hx₀.1.le))
              (one_div_pos.mpr hq).le
    have hRHS :
        ∫⁻ s in Ioo a b, ENNReal.ofReal (|deriv (φ n) s| ^ p * v s) ≤ ENNReal.ofReal (I n) := by
      have hae_deriv : ∀ᵐ s ∂(volume.restrict (Ioo a b)), deriv (φ n) s = g n s := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [(hg_int n a b).ae_hasDerivAt_integral] with s hs_der hs_mem
        exact (hs_der (Icc_subset_uIcc (Ioo_subset_Icc_self hs_mem)) a left_mem_uIcc).deriv
      refine (lintegral_mono_ae ?_ : ∫⁻ s in Ioo a b, ENNReal.ofReal (|deriv (φ n) s| ^ p * v s) ≤
          ∫⁻ s in Ioo a b, ENNReal.ofReal (g n s)).trans_eq ?_
      · filter_upwards [hae_deriv, hv_ae] with s hds hsv
        rw [hds]; by_cases hs_mem : s ∈ Ioo (c n) x₀
        · have hsum_pos := add_pos hsv (hε_pos n)
          simp only [g, indicator_of_mem hs_mem, G, max_eq_left hsv.le,
            abs_of_nonneg (Real.rpow_nonneg hsum_pos.le _)]
          refine ENNReal.ofReal_le_ofReal ?_; rw [← Real.rpow_mul hsum_pos.le, hexp_mul]
          refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hε_pos n).le)
            (Real.rpow_nonneg hsum_pos.le _)).trans_eq ?_
          nth_rw 2 [← Real.rpow_one (v s + ε n)]; rw [← Real.rpow_add hsum_pos, neg_add_eq_sub]
        · simp [g, indicator_of_notMem hs_mem, Real.zero_rpow hp0.ne']
      · rw [show ∫⁻ s in Ioo a b, ENNReal.ofReal (g n s) = ∫⁻ s in Ioo a b, (Ioo (c n)
            x₀).indicator (fun s ↦ ENNReal.ofReal (G n s)) s from setLIntegral_congr_fun
            measurableSet_Ioo fun s _ ↦ by by_cases hs : s ∈ Ioo (c n) x₀ <;> simp [g, hs],
          lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo (hc_gt n).le hx₀.2.le),
          ← ofReal_integral_eq_lintegral_ofReal (hG_int n) (ae_of_all _ fun s ↦ (hG_pos n s).le)]
    have hsplit : ENNReal.ofReal (I n) =
        (ENNReal.ofReal (I n)) ^ (1 / p') * (ENNReal.ofReal (I n)) ^ (1 / p) := by
      rw [← h1p', ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (hI_pos n)).ne'
        ENNReal.ofReal_ne_top, sub_add_cancel, ENNReal.rpow_one]
    refine (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hI_pos n))
      ENNReal.ofReal_ne_top).ne' (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp0).le
      ENNReal.ofReal_ne_top)).mp ?_
    calc (∫⁻ t in Ioo x₀ b, ENNReal.ofReal (w t)) ^ (1 / q) * (ENNReal.ofReal (I n)) ^ (1 / p') *
          (ENNReal.ofReal (I n)) ^ (1 / p)
          = ((ENNReal.ofReal (I n)) ^ (1 / p') * (ENNReal.ofReal (I n)) ^ (1 / p)) *
              (∫⁻ t in Ioo x₀ b, ENNReal.ofReal (w t)) ^ (1 / q) := by ring
      _ = ENNReal.ofReal (I n) * (∫⁻ t in Ioo x₀ b, ENNReal.ofReal (w t)) ^ (1 / q) := by
            rw [← hsplit]
      _ ≤ C * (ENNReal.ofReal (I n)) ^ (1 / p) := hLHS.trans ((hC (φ n) (hφ_ac n)).trans
            (mul_le_mul_right (ENNReal.rpow_le_rpow hRHS (one_div_pos.mpr hp0).le) C))
  have hsup_eq :
      ⨆ n : ℕ, ENNReal.ofReal (I n) = ∫⁻ s in Ioo a x₀, ENNReal.ofReal (v s ^ (1 - p')) := by
    let F_n : ℕ → ℝ → ℝ≥0∞ :=
      fun n s ↦ (Ioo (c n) x₀).indicator (fun s ↦ ENNReal.ofReal (G n s)) s
    have hFn_m (n : ℕ) : Measurable (F_n n) := (ENNReal.measurable_ofReal.comp (((hv.1.max
      measurable_const).add measurable_const).pow_const _)).indicator measurableSet_Ioo
    have hFn_mono : Monotone F_n := by
      intro m n hmn s; dsimp only [F_n]; by_cases hm : s ∈ Ioo (c m) x₀
      · have hc_anti : c n ≤ c m := add_le_add_right (div_le_div_of_nonneg_left (sub_nonneg.mpr
          hx₀.1.le) (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])) a
        have hn : s ∈ Ioo (c n) x₀ := ⟨hc_anti.trans_lt hm.1, hm.2⟩
        rw [indicator_of_mem hm, indicator_of_mem hn]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (hε_pos n)
          (le_add_of_nonneg_left (le_max_right _ _))) (add_le_add le_rfl (by
            dsimp only [ε]; gcongr)) hexp_neg.le)
      · rw [indicator_of_notMem hm]; exact bot_le
    have hIn_eq (n : ℕ) : ENNReal.ofReal (I n) = ∫⁻ s in Ioo a x₀, F_n n s := by
      rw [show I n = ∫ s in Ioo (c n) x₀, G n s from rfl, ofReal_integral_eq_lintegral_ofReal
        (hG_int n) (ae_of_all _ fun s ↦ (hG_pos n s).le), ← inter_eq_left.mpr
        (Ioo_subset_Ioo_left (hc_gt n).le), ← Measure.restrict_restrict measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo]
    simp_rw [hIn_eq]; rw [← lintegral_iSup hFn_m hFn_mono]; refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx₀.2.le) hv_ae,
      ae_restrict_mem measurableSet_Ioo] with s hsv hs_mem
    have h_ev : ∀ᶠ n in atTop, s ∈ Ioo (c n) x₀ := ((tendsto_add_sub_div_nat a x₀).eventually
      (Iio_mem_nhds hs_mem.1)).mono fun _ hn ↦ ⟨hn, hs_mem.2⟩
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hG_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (G n s)) atTop
        (𝓝 (ENNReal.ofReal (v s ^ (1 - p')))) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_rpow_const _ _ (Or.inl hsv.ne')).tendsto.comp (by
        simpa only [max_eq_left hsv.le, add_zero] using
          (tendsto_const_nhds (x := max (v s) 0)).add hε_tend))
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ h ↦ hFn_mono h s)
      (hG_tend.congr' (h_ev.mono fun n hn ↦ by simp only [F_n, indicator_of_mem hn]))
  rw [← hsup_eq, ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hp'), ENNReal.mul_iSup]
  exact iSup_le hI_bound

/-- **Ergonomic real-valued `L²` weighted Hardy–Sobolev inequality on `(a, b)`**. -/
theorem integral_rpow_mul_le_of_isLocallyAbsContOnIoo_two {a b : ℝ} (hab : a < b)
    {v w φ : ℝ → ℝ} (hv : IsPositiveWeightOn v a b) (hw : IsPositiveWeightOn w a b)
    (hφ : IsLocallyAbsContOnIoo φ a b) (hM : hardySobolevSupFunctional 2 2 v w a b ≠ ⊤)
    (hint : IntervalIntegrable (fun x ↦ |deriv φ x| ^ 2 * v x) volume a b) :
    Real.sqrt (∫ x in a..b, |φ x| ^ 2 * w x) ≤
      2 * (hardySobolevSupFunctional 2 2 v w a b).toReal *
        Real.sqrt (∫ x in a..b, |deriv φ x| ^ 2 * v x) := by
  have hRHS_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hint
  have hRHS_nn : ∀ᵐ x ∂(volume.restrict (Ioo a b)), 0 ≤ |deriv φ x| ^ 2 * v x :=
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv.2).mono fun _ h ↦
      mul_nonneg (sq_nonneg _) h.le
  have h_lin := lintegral_rpow_mul_le_of_isLocallyAbsContOnIoo hab one_lt_two le_rfl hv hw hφ
  simp_rw [show ∀ r : ℝ, r ^ (2 : ℝ) = r ^ 2 from fun r ↦ by norm_cast] at h_lin
  have hRHS_eq : ∫⁻ x in Ioo a b, ENNReal.ofReal (|deriv φ x| ^ 2 * v x) =
      ENNReal.ofReal (∫ x in a..b, |deriv φ x| ^ 2 * v x) := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hRHS_int hRHS_nn]
  rw [hardySobolevConstant_two_two, hRHS_eq] at h_lin
  have hLHS_lt_top : ∫⁻ x in Ioo a b, ENNReal.ofReal (|φ x| ^ 2 * w x) < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp (h_lin.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hM))
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
  have hφ_cont : ContinuousOn φ (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro ⟨x, hx⟩
    have hsub : ContinuousOn φ (Icc ((a + x) / 2) ((x + b) / 2)) := by
      simpa only [uIcc_of_le (by linarith [hx.1, hx.2] : (a + x) / 2 ≤ (x + b) / 2)] using
        (hφ.1 ((a + x) / 2) ((x + b) / 2) (by linarith [hx.1]) (by linarith)
          (by linarith [hx.2])).continuousOn
    exact (hsub.continuousAt (mem_nhds_iff.mpr ⟨Ioo ((a + x) / 2) ((x + b) / 2),
      Ioo_subset_Icc_self, isOpen_Ioo, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩)).comp
      continuousAt_subtypeVal
  have hLHS_nn : ∀ᵐ x ∂(volume.restrict (Ioo a b)), 0 ≤ |φ x| ^ 2 * w x :=
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hw.2).mono fun _ h ↦
      mul_nonneg (sq_nonneg _) h.le
  have hLHS_int : IntegrableOn (fun x ↦ |φ x| ^ 2 * w x) (Ioo a b) :=
    ⟨(((hφ_cont.aestronglyMeasurable measurableSet_Ioo).norm.pow 2).mul
      hw.1.aestronglyMeasurable).congr (.of_forall fun _ ↦ by simp),
      (lintegral_congr_ae (hLHS_nn.mono fun x hx ↦ Real.eNorm_eq_ofReal hx)).trans_lt hLHS_lt_top⟩
  have h_lhs_nn : 0 ≤ ∫ x in Ioo a b, |φ x| ^ 2 * w x :=
    setIntegral_nonneg_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hLHS_nn)
  have h_rhs_nn : 0 ≤ ∫ x in a..b, |deriv φ x| ^ 2 * v x := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hRHS_nn)
  rw [show ∫⁻ x in Ioo a b, ENNReal.ofReal (|φ x| ^ 2 * w x) =
        ENNReal.ofReal (∫ x in a..b, |φ x| ^ 2 * w x) from by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hLHS_int hLHS_nn],
    ENNReal.ofReal_rpow_of_nonneg (by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]; exact h_lhs_nn)
      (by norm_num), ENNReal.ofReal_rpow_of_nonneg h_rhs_nn (by norm_num),
    ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (mul_nonneg zero_le_two ENNReal.toReal_nonneg)] at h_lin
  simpa only [Real.sqrt_eq_rpow, one_div] using (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg zero_le_two ENNReal.toReal_nonneg) (Real.rpow_nonneg h_rhs_nn _))).mp h_lin
end MainTheorems
end MeasureTheory
