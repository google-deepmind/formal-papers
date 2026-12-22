/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.TwoSidedExponential.SubUnitBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Sided Exponential Family: Phase Transition and Super-Unit Extremal Bound

Existence and uniqueness of the phase-transition exponent `p₀ ∈ (2.92, 3)` where
`‖bar E_1‖_{p₀} = ‖bar E_0‖_{p₀}`, three-crossing comparison between the symmetric exponential
density `f_1` and shifted one-sided exponential density `f_0`, transition-point domination
`‖bar E_t‖_{p₀} ≤ ‖bar E_1‖_{p₀}` for all `t ∈ [0, 1]`, and the sharp super-unit bound
`‖bar E_t‖_p ≤ twoSidedExpOptConst p := max (expLpConst p) ‖bar E_0‖_p` for all `1 ≤ p` and
`t ∈ [0, 1]`.

## Main declarations

- `ProbabilityTheory.hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_one_sub_zero`:
  `f_1 - f_0` admits three strict sign changes on `(0, ∞)` with sign pattern `(+, -, +, -)`.
- `ProbabilityTheory.exists_twoSidedExpPhaseTransition`,
  `ProbabilityTheory.twoSidedExpPhaseTransition`,
  `ProbabilityTheory.twoSidedExpPhaseTransition_mem_Ioo`,
  `ProbabilityTheory.measureLpNorm_one_eq_zero_at_phaseTransition`,
  `ProbabilityTheory.measureLpNorm_zero_lt_one_of_lt_phaseTransition`,
  `ProbabilityTheory.measureLpNorm_one_lt_zero_of_phaseTransition_lt`,
  `ProbabilityTheory.twoSidedExpPhaseTransition_unique`: existence, bounds, sign separation, and
  uniqueness of `p₀`.
- `ProbabilityTheory.measureLpNorm_le_at_phaseTransition`: global domination at `p₀` for all
  `t ∈ [0, 1]`.
- `ProbabilityTheory.twoSidedExpOptConst`, `ProbabilityTheory.twoSidedExpOptConst_def`,
  `ProbabilityTheory.twoSidedExpOptConst_eq_expLpConst`,
  `ProbabilityTheory.twoSidedExpOptConst_eq_zero_norm`,
  `ProbabilityTheory.measureLpNorm_le_twoSidedExpOptConst`,
  `ProbabilityTheory.measureLpNorm_le_max_one_zero`: sharp super-unit bound for all `1 ≤ p` and
  `t ∈ [0, 1]`.

## References

* James Melbourne, Michael Roysdon, Colin Tang, Tomasz Tkocz, *From simplex slicing to sharp
  reverse Hölder inequalities*, arXiv:2505.00944 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma strictMono_fin3' {x : Fin 3 → ℝ} (h01 : x 0 < x 1) (h12 : x 1 < x 2) :
    StrictMono x := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h01
  · exact h01.trans h12
  · exact h12

private lemma normTwoSidedExpAbsPDFReal_zero_eq {x : ℝ} (hx : 0 ≤ x) :
    normTwoSidedExpAbsPDFReal 0 x =
      if x ≤ (twoSidedExpNormFactor 0)⁻¹ then
        2 * Real.exp (-2) *
          (Real.exp (twoSidedExpNormFactor 0 * x) + Real.exp (-(twoSidedExpNormFactor 0 * x)))
      else
        2 * Real.exp (-2) * Real.exp (-(twoSidedExpNormFactor 0 * x)) := by
  set μ₀ := twoSidedExpNormFactor 0
  have hμ₀_pos : 0 < μ₀ := twoSidedExpNormFactor_pos (by norm_num)
  rw [normTwoSidedExpAbsPDFReal_def, ite_eq_left hx,
    twoSidedExpPDFReal_of_le zero_lt_one le_rfl (by nlinarith)]
  have hexp1 : Real.exp (-(μ₀ * x + 1 - 0) / 1) = Real.exp (-1) * Real.exp (-(μ₀ * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hμ₀_def : μ₀ = 2 * Real.exp (-1) := by
    simp [μ₀, twoSidedExpNormFactor_def]
  have hfac_eq : μ₀ * ((1 + (0 : ℝ))⁻¹ * Real.exp (-1)) = 2 * Real.exp (-2) := by
    rw [hμ₀_def]
    have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    calc 2 * Real.exp (-1) * ((1 + (0 : ℝ))⁻¹ * Real.exp (-1))
        = 2 * (Real.exp (-1) * Real.exp (-1)) := by ring
      _ = 2 * Real.exp (-2) := by rw [hexp2]
  split_ifs with hle
  · have hle' : -(1 - 0 : ℝ) ≤ -(μ₀ * x) := by
      have hmul := mul_le_mul_of_nonneg_left hle hμ₀_pos.le
      rw [mul_inv_cancel₀ hμ₀_pos.ne'] at hmul
      linarith
    rw [twoSidedExpPDFReal_of_le zero_lt_one le_rfl hle']
    have hexp2 : Real.exp (-(-(μ₀ * x) + 1 - 0) / 1) = Real.exp (-1) * Real.exp (μ₀ * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp1, hexp2]
    calc μ₀ * ((1 + (0 : ℝ))⁻¹ * (Real.exp (-1) * Real.exp (-(μ₀ * x))) +
          (1 + (0 : ℝ))⁻¹ * (Real.exp (-1) * Real.exp (μ₀ * x)))
        = (μ₀ * ((1 + (0 : ℝ))⁻¹ * Real.exp (-1))) *
            (Real.exp (μ₀ * x) + Real.exp (-(μ₀ * x))) := by ring
      _ = 2 * Real.exp (-2) * (Real.exp (μ₀ * x) + Real.exp (-(μ₀ * x))) := by rw [hfac_eq]
  · have hlt' : -(μ₀ * x) < -(1 - 0 : ℝ) := by
      have hlt := lt_of_not_ge hle
      have hmul := mul_lt_mul_of_pos_left hlt hμ₀_pos
      rw [mul_inv_cancel₀ hμ₀_pos.ne'] at hmul
      linarith
    dsimp only [μ₀] at hlt'
    simp only [sub_zero] at hlt'
    rw [twoSidedExpPDFReal_zero_right_of_lt zero_lt_one hlt', add_zero, hexp1]
    calc μ₀ * ((1 + (0 : ℝ))⁻¹ * (Real.exp (-1) * Real.exp (-(μ₀ * x))))
        = (μ₀ * ((1 + (0 : ℝ))⁻¹ * Real.exp (-1))) * Real.exp (-(μ₀ * x)) := by ring
      _ = 2 * Real.exp (-2) * Real.exp (-(μ₀ * x)) := by rw [hfac_eq]

/-- `f_1 - f_0` admits three strict sign changes on `(0, ∞)` with sign pattern `(+, -, +, -)`. -/
theorem hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_one_sub_zero :
    Real.HasSignChangesOnIoi
      (fun x ↦ normTwoSidedExpAbsPDFReal 1 x - normTwoSidedExpAbsPDFReal 0 x) 3 1 := by
  set μ₀ := twoSidedExpNormFactor 0
  have hμ₀_pos : 0 < μ₀ := twoSidedExpNormFactor_pos (by norm_num)
  have hμ₀_lt1 : μ₀ < 1 := twoSidedExpNormFactor_lt_one ⟨le_rfl, zero_lt_one⟩
  have hμ₀_def : μ₀ = 2 * Real.exp (-1) := by
    simp [μ₀, twoSidedExpNormFactor_def]
  let rA : ℝ → ℝ := fun x ↦
    2 * Real.exp (-2) * (Real.exp ((1 + μ₀) * x) + Real.exp ((1 - μ₀) * x))
  let rB : ℝ → ℝ := fun x ↦ 2 * Real.exp (-2) * Real.exp ((1 - μ₀) * x)
  have hrA_eq : ∀ x, 0 ≤ x → x ≤ μ₀⁻¹ →
      normTwoSidedExpAbsPDFReal 1 x - normTwoSidedExpAbsPDFReal 0 x =
        Real.exp (-x) * (1 - rA x) := by
    intro x hx hle
    rw [normTwoSidedExpAbsPDFReal_one hx, normTwoSidedExpAbsPDFReal_zero_eq hx, ite_eq_left hle]
    have h1 : Real.exp x * Real.exp (μ₀ * x) = Real.exp ((1 + μ₀) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp x * Real.exp (-(μ₀ * x)) = Real.exp ((1 - μ₀) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp0 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-x) - 2 * Real.exp (-2) * (Real.exp (μ₀ * x) + Real.exp (-(μ₀ * x)))
        = Real.exp (-x) * (1 - 2 * Real.exp (-2) *
            (Real.exp x * Real.exp (μ₀ * x) + Real.exp x * Real.exp (-(μ₀ * x)))) := by
            have h := mul_sub (Real.exp (-x)) 1 (2 * Real.exp (-2) *
              (Real.exp x * Real.exp (μ₀ * x) + Real.exp x * Real.exp (-(μ₀ * x))))
            rw [mul_one] at h
            rw [h]
            congr 1
            calc 2 * Real.exp (-2) * (Real.exp (μ₀ * x) + Real.exp (-(μ₀ * x)))
                = (Real.exp (-x) * Real.exp x) *
                    (2 * Real.exp (-2) * (Real.exp (μ₀ * x) + Real.exp (-(μ₀ * x)))) := by
                    rw [hexp0, one_mul]
              _ = Real.exp (-x) * (2 * Real.exp (-2) *
                    (Real.exp x * Real.exp (μ₀ * x) + Real.exp x * Real.exp (-(μ₀ * x)))) := by
                    ring
      _ = Real.exp (-x) * (1 - rA x) := by rw [h1, h2]
  have hrB_eq : ∀ x, μ₀⁻¹ < x →
      normTwoSidedExpAbsPDFReal 1 x - normTwoSidedExpAbsPDFReal 0 x =
        Real.exp (-x) * (1 - rB x) := by
    intro x hgt
    have hx : 0 ≤ x := (inv_pos.mpr hμ₀_pos).trans hgt |>.le
    rw [normTwoSidedExpAbsPDFReal_one hx, normTwoSidedExpAbsPDFReal_zero_eq hx,
      ite_eq_right (not_le.mpr hgt)]
    have h2 : Real.exp x * Real.exp (-(μ₀ * x)) = Real.exp ((1 - μ₀) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp0 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-x) - 2 * Real.exp (-2) * Real.exp (-(μ₀ * x))
        = Real.exp (-x) * (1 - 2 * Real.exp (-2) * (Real.exp x * Real.exp (-(μ₀ * x)))) := by
            calc Real.exp (-x) - 2 * Real.exp (-2) * Real.exp (-(μ₀ * x))
                = Real.exp (-x) - (Real.exp (-x) * Real.exp x) *
                    (2 * Real.exp (-2) * Real.exp (-(μ₀ * x))) := by rw [hexp0, one_mul]
              _ = Real.exp (-x) * (1 - 2 * Real.exp (-2) *
                    (Real.exp x * Real.exp (-(μ₀ * x)))) := by ring
      _ = Real.exp (-x) * (1 - rB x) := by rw [h2]
  have hrA_mono : StrictMono rA := by
    intro a b hab
    have h1 : Real.exp ((1 + μ₀) * a) < Real.exp ((1 + μ₀) * b) :=
      Real.exp_strictMono (mul_lt_mul_of_pos_left hab (by linarith))
    have h2 : Real.exp ((1 - μ₀) * a) < Real.exp ((1 - μ₀) * b) :=
      Real.exp_strictMono (mul_lt_mul_of_pos_left hab (sub_pos.mpr hμ₀_lt1))
    exact mul_lt_mul_of_pos_left (add_lt_add h1 h2) (by positivity)
  have hrB_mono : StrictMono rB := by
    intro a b hab
    exact mul_lt_mul_of_pos_left
      (Real.exp_strictMono (mul_lt_mul_of_pos_left hab (sub_pos.mpr hμ₀_lt1))) (by positivity)
  have hrA_0 : rA 0 < 1 := by
    simp only [rA, mul_zero, Real.exp_zero]
    have he1 : 27182818283 / 10000000000 < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp (-2) = ((Real.exp 1) ^ 2)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      norm_num
    rw [he2]
    have hsq : (27182818283 / 10000000000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he1 (by positivity) (by norm_num)
    have hinv : ((Real.exp 1) ^ 2)⁻¹ < 1 / 7 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hrA_inv : 1 < rA μ₀⁻¹ := by
    have hμα : μ₀ * μ₀⁻¹ = 1 := mul_inv_cancel₀ hμ₀_pos.ne'
    have hinv_eq : μ₀⁻¹ = Real.exp 1 / 2 := by
      rw [hμ₀_def, mul_inv, ← Real.exp_neg, neg_neg, inv_eq_one_div]
      ring
    have hexp_1 : Real.exp ((1 + μ₀) * μ₀⁻¹) = Real.exp μ₀⁻¹ * Real.exp 1 := by
      rw [← Real.exp_add, add_mul, one_mul, hμα]
    have hexp_2 : Real.exp ((1 - μ₀) * μ₀⁻¹) = Real.exp μ₀⁻¹ * Real.exp (-1) := by
      rw [← Real.exp_add, sub_mul, one_mul, hμα, sub_eq_add_neg]
    have hfac : Real.exp (-2) * Real.exp μ₀⁻¹ = Real.exp (μ₀⁻¹ - 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hrA_val : rA μ₀⁻¹ = 2 * Real.exp (μ₀⁻¹ - 2) * (Real.exp 1 + Real.exp (-1)) := by
      calc rA μ₀⁻¹
          = 2 * Real.exp (-2) * (Real.exp μ₀⁻¹ * Real.exp 1 + Real.exp μ₀⁻¹ * Real.exp (-1)) := by
              simp only [rA, hexp_1, hexp_2]
        _ = 2 * (Real.exp (-2) * Real.exp μ₀⁻¹) * (Real.exp 1 + Real.exp (-1)) := by ring
        _ = 2 * Real.exp (μ₀⁻¹ - 2) * (Real.exp 1 + Real.exp (-1)) := by rw [hfac]
    rw [hrA_val]
    have he1 : 27182818283 / 10000000000 < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    have he_neg : 3678794411 / 10000000000 < Real.exp (-1) := by
      linarith [Real.exp_neg_one_gt_d9]
    have hadd_exp : μ₀⁻¹ - 2 + 1 ≤ Real.exp (μ₀⁻¹ - 2) :=
      Real.add_one_le_exp (μ₀⁻¹ - 2)
    have hlb1 : (359 / 1000 : ℝ) < Real.exp (μ₀⁻¹ - 2) := by
      rw [hinv_eq] at hadd_exp ⊢
      linarith
    have hlb2 : (3085 / 1000 : ℝ) < Real.exp 1 + Real.exp (-1) := by linarith
    nlinarith
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Ioo (inv_pos.mpr hμ₀_pos).le
    (by fun_prop : ContinuousOn rA (Icc 0 μ₀⁻¹)) ⟨hrA_0, hrA_inv⟩
  have hrB_inv : rB μ₀⁻¹ < 1 := by
    have hμα : μ₀ * μ₀⁻¹ = 1 := mul_inv_cancel₀ hμ₀_pos.ne'
    have hinv_eq : μ₀⁻¹ = Real.exp 1 / 2 := by
      rw [hμ₀_def, mul_inv, ← Real.exp_neg, neg_neg, inv_eq_one_div]
      ring
    have hexp_eq : rB μ₀⁻¹ = 2 * Real.exp (μ₀⁻¹ - 3) := by
      have harg : (1 - μ₀) * μ₀⁻¹ = μ₀⁻¹ - 1 := by
        rw [sub_mul, one_mul, hμα]
      simp only [rB]
      rw [harg, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hexp_eq]
    have he1 : Real.exp 1 < 27182818286 / 10000000000 := by
      linarith [Real.exp_one_lt_d9]
    have hlt_neg1 : μ₀⁻¹ - 3 < -1 := by
      rw [hinv_eq]
      linarith
    have hexp_lt := Real.exp_strictMono hlt_neg1
    have he_neg_ub : Real.exp (-1) < 3678794412 / 10000000000 := by
      linarith [Real.exp_neg_one_lt_d9]
    linarith
  have hrB_top : Tendsto rB atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (sub_pos.mpr hμ₀_lt1) tendsto_id))
  obtain ⟨b, hb_gt, hb_gt1⟩ := (tendsto_atTop.mp hrB_top 2).and
    (eventually_gt_atTop μ₀⁻¹) |>.exists
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Ioo hb_gt1.le
    (by fun_prop : ContinuousOn rB (Icc μ₀⁻¹ b)) ⟨hrB_inv, by linarith⟩
  let x : Fin 3 → ℝ := ![x₀, μ₀⁻¹, x₂]
  have hx_mono : StrictMono x := strictMono_fin3' hx₀_mem.2 hx₂_mem.1
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by
    fin_cases i
    · exact hx₀_mem.1
    · exact inv_pos.mpr hμ₀_pos
    · exact (inv_pos.mpr hμ₀_pos).trans hx₂_mem.1
  refine ⟨x, Or.inl rfl, hx_mono, hx_pos, fun j t ht ↦ ?_⟩
  fin_cases j
  · have hj0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    rw [hj0, Real.signChangeInterval_succ_zero, mem_Ioo] at ht
    have hx0 : x 0 = x₀ := rfl
    rw [hx0] at ht
    have hrA_lt : rA t < 1 := hx₀_eq ▸ hrA_mono ht.2
    have hpow : (-1 : ℝ) ^ (⟨0, by omega⟩ : Fin 4).val * 1 = 1 := by norm_num
    dsimp only
    rw [hpow, one_mul, hrA_eq t ht.1.le (ht.2.le.trans hx₀_mem.2.le)]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hrA_lt)
  · have hj1 : (⟨1, by omega⟩ : Fin 4) = (0 : Fin 2).succ.castSucc := rfl
    rw [hj1, Real.signChangeInterval_succ_succ_castSucc, mem_Ioo] at ht
    have ha : x (0 : Fin 2).castSucc = x₀ := rfl
    have hb : x (0 : Fin 2).succ = μ₀⁻¹ := rfl
    rw [ha, hb] at ht
    have hrA_gt : 1 < rA t := hx₀_eq ▸ hrA_mono ht.1
    have hpow : (-1 : ℝ) ^ (⟨1, by omega⟩ : Fin 4).val * 1 = -1 := by norm_num
    dsimp only
    rw [hpow, hrA_eq t (hx₀_mem.1.trans ht.1).le ht.2.le]
    nlinarith [Real.exp_pos (-t)]
  · have hj2 : (⟨2, by omega⟩ : Fin 4) = (1 : Fin 2).succ.castSucc := rfl
    rw [hj2, Real.signChangeInterval_succ_succ_castSucc, mem_Ioo] at ht
    have ha : x (1 : Fin 2).castSucc = μ₀⁻¹ := rfl
    have hb : x (1 : Fin 2).succ = x₂ := rfl
    rw [ha, hb] at ht
    have hrB_lt : rB t < 1 := hx₂_eq ▸ hrB_mono ht.2
    have hpow : (-1 : ℝ) ^ (⟨2, by omega⟩ : Fin 4).val * 1 = 1 := by norm_num
    dsimp only
    rw [hpow, one_mul, hrB_eq t ht.1]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hrB_lt)
  · have hj3 : (⟨3, by omega⟩ : Fin 4) = Fin.last 3 := rfl
    rw [hj3, Real.signChangeInterval_succ_last, mem_Ioi] at ht
    have hl : x (Fin.last 2) = x₂ := rfl
    rw [hl] at ht
    have hrB_gt : 1 < rB t := hx₂_eq ▸ hrB_mono ht
    have hpow : (-1 : ℝ) ^ (⟨3, by omega⟩ : Fin 4).val * 1 = -1 := by norm_num
    dsimp only
    rw [hpow, hrB_eq t (hx₂_mem.1.trans ht)]
    nlinarith [Real.exp_pos (-t)]

private lemma integral_abs_rpow_normTwoSidedExpMeasure_lt_of_one_sub_zero {q p : ℝ}
    (hq : 2 < q) (hp_gt : -1 < p) (hp_ne : p ∉ ({0, 1, q} : Set ℝ))
    (hq_eq : ∫ x, |x| ^ q ∂normTwoSidedExpMeasure 1 = ∫ x, |x| ^ q ∂normTwoSidedExpMeasure 0) :
    ((1 < p ∧ p < q) →
        ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 0 < ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1) ∧
      (q < p →
        ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1 < ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 0) := by
  obtain ⟨x, hx⟩ := hasSignChangesOnIoi_normTwoSidedExpAbsPDFReal_one_sub_zero
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  let d : ℝ → ℝ := fun y ↦ normTwoSidedExpAbsPDFReal 1 y - normTwoSidedExpAbsPDFReal 0 y
  have h1_0 : IntegrableOn (normTwoSidedExpAbsPDFReal 1) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi h1_mem
      (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_zero, mul_one]) measurableSet_Ioi
  have h0_0 : IntegrableOn (normTwoSidedExpAbsPDFReal 0) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi h0_mem
      (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_zero, mul_one]) measurableSet_Ioi
  have h1_1 : IntegrableOn (fun y ↦ normTwoSidedExpAbsPDFReal 1 y * y) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi h1_mem
      (by norm_num : (-1 : ℝ) < 1)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
  have h0_1 : IntegrableOn (fun y ↦ normTwoSidedExpAbsPDFReal 0 y * y) (Ioi 0) :=
    (integrableOn_normTwoSidedExpAbsPDFReal_mul_rpow_Ioi h0_mem
      (by norm_num : (-1 : ℝ) < 1)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
  have hInt0 : IntegrableOn d (Ioi 0) := h1_0.sub h0_0
  have hfn1 : (fun y ↦ y * d y) =
      fun y ↦ normTwoSidedExpAbsPDFReal 1 y * y - normTwoSidedExpAbsPDFReal 0 y * y := by
    ext y
    simp only [d]
    ring
  have hInt1 : IntegrableOn (fun y ↦ y * d y) (Ioi 0) := by
    rw [hfn1]
    exact h1_1.sub h0_1
  have hIntq : IntegrableOn (fun y ↦ y ^ q * d y) (Ioi 0) :=
    integrableOn_mul_sub_rpow_Ioi h1_mem h0_mem (by linarith)
  have hIntp : IntegrableOn (fun y ↦ y ^ p * d y) (Ioi 0) :=
    integrableOn_mul_sub_rpow_Ioi h1_mem h0_mem hp_gt
  have hz0 : ∫ y in Ioi 0, d y = 0 := by
    rw [integral_sub h1_0 h0_0, integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one h1_mem,
      integral_Ioi_normTwoSidedExpAbsPDFReal_eq_one h0_mem, sub_self]
  have hz1 : ∫ y in Ioi 0, y * d y = 0 := by
    rw [hfn1, integral_sub h1_1 h0_1, integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one h1_mem,
      integral_Ioi_mul_normTwoSidedExpAbsPDFReal_eq_one h0_mem, sub_self]
  have hzq : ∫ y in Ioi 0, y ^ q * d y = 0 := by
    rw [integral_mul_sub_rpow_Ioi_eq h1_mem h0_mem (by linarith), hq_eq, sub_self]
  have hmain := integral_rpow_mul_pos_of_three_signChanges hq hp_ne hx hInt0 hInt1 hIntq hIntp
    hz0 hz1 hzq
  rw [integral_mul_sub_rpow_Ioi_eq h1_mem h0_mem hp_gt] at hmain
  exact ⟨fun hp_r ↦ sub_pos.mp (hmain.1 (Or.inr hp_r)),
    fun hp_r ↦ sub_neg.mp (hmain.2 (Or.inr hp_r))⟩

/-- Strict domination `‖bar E_0‖_{292/100} < ‖bar E_1‖_{292/100}` at `p = 2.92`. -/
theorem measureLpNorm_zero_lt_one_at_292 :
    measureLpNorm (normTwoSidedExpMeasure 0) (292 / 100) <
      measureLpNorm (normTwoSidedExpMeasure 1) (292 / 100) := by
  let p : ℝ := 292 / 100
  have hp0 : 0 < p := by norm_num [p]
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine measureLpNorm_lt_of_integral_lt_of_pos hp0
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) ?_
  rw [integral_abs_rpow_normTwoSidedExpMeasure h0_mem,
    integral_abs_rpow_twoSidedExpMeasure_one h0_mem (by linarith),
    integral_abs_rpow_normTwoSidedExpMeasure h1_mem,
    integral_abs_rpow_twoSidedExpMeasure_one h1_mem (by linarith),
    twoSidedExpNormFactor_one, Real.one_rpow, one_mul]
  simp only [sub_zero, add_zero, div_one, zero_mul]
  have hfac0 : (twoSidedExpNormFactor 0) ^ (-p) = (Real.exp 1 / 2) ^ p := by
    have hinv0 : (twoSidedExpNormFactor 0)⁻¹ = Real.exp 1 / 2 := by
      rw [twoSidedExpNormFactor_def, zero_sub, add_zero, div_one, mul_inv,
        ← Real.exp_neg, neg_neg, inv_eq_one_div]
      ring
    rw [Real.rpow_neg (twoSidedExpNormFactor_pos (by norm_num)).le,
      ← Real.inv_rpow (twoSidedExpNormFactor_pos (by norm_num)).le, hinv0]
  have hint_bnd : ∫ x in (0 : ℝ)..1, x ^ p * Real.exp x ≤
      1 / (p + 1) + 1 / (p + 2) + 1 / (2 * (p + 3)) + 1 / (6 * (p + 4)) +
        1 / (24 * (p + 5)) + 1 / (100 * (p + 6)) := by
    let Q : ℝ → ℝ := fun x ↦
      x ^ p * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100)
    let R : ℝ → ℝ := fun x ↦
      x ^ p + x ^ (p + 1) + (1 / 2 : ℝ) * x ^ (p + 2) +
        (1 / 6 : ℝ) * x ^ (p + 3) + (1 / 24 : ℝ) * x ^ (p + 4) +
        (1 / 100 : ℝ) * x ^ (p + 5)
    have hEq : EqOn Q R (Icc 0 1) := by
      intro x hx
      have hp1 : x ^ (p + 1) = x ^ p * x := by
        rw [Real.rpow_add' hx.1 (by linarith), Real.rpow_one]
      have hp2 : x ^ (p + 2) = x ^ p * x ^ 2 := by
        rw [Real.rpow_add' hx.1 (by linarith), Real.rpow_two]
      have hp3 : x ^ (p + 3) = x ^ p * x ^ 3 := by
        rw [Real.rpow_add' hx.1 (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hp4 : x ^ (p + 4) = x ^ p * x ^ 4 := by
        rw [Real.rpow_add' hx.1 (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hp5 : x ^ (p + 5) = x ^ p * x ^ 5 := by
        rw [Real.rpow_add' hx.1 (by linarith), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      simp only [Q, R, hp1, hp2, hp3, hp4, hp5]
      ring
    have i0 : IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have i1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (p + 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have i2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (p + 2)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have i3 : IntervalIntegrable (fun x : ℝ ↦ (1 / 6 : ℝ) * x ^ (p + 3)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have i4 : IntervalIntegrable (fun x : ℝ ↦ (1 / 24 : ℝ) * x ^ (p + 4)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have i5 : IntervalIntegrable (fun x : ℝ ↦ (1 / 100 : ℝ) * x ^ (p + 5)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hint_lhs : IntervalIntegrable (fun x : ℝ ↦ x ^ p * Real.exp x) volume 0 1 :=
      i0.mul_continuousOn Real.continuous_exp.continuousOn
    have hint_rhs : IntervalIntegrable R volume 0 1 :=
      ((((i0.add i1).add i2).add i3).add i4).add i5
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun x hx ↦ ?_
    · refine hmono.trans_eq ?_
      have hi : ∀ r : ℝ, -1 < r → ∫ x in (0 : ℝ)..1, x ^ r = 1 / (r + 1) := by
        intro r hr
        rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), Real.one_rpow, sub_zero]
      dsimp only [R]
      rw [intervalIntegral.integral_add ((((i0.add i1).add i2).add i3).add i4) i5,
        intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
        intervalIntegral.integral_add ((i0.add i1).add i2) i3,
        intervalIntegral.integral_add (i0.add i1) i2,
        intervalIntegral.integral_add i0 i1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hi p (by linarith), hi (p + 1) (by linarith), hi (p + 2) (by linarith),
        hi (p + 3) (by linarith), hi (p + 4) (by linarith), hi (p + 5) (by linarith)]
      ring
    · rw [← hEq hx]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.1 p)
      have hb := Real.exp_bound' hx.1 hx.2 (by norm_num : 0 < 5)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb ⊢
      linarith
  have hgam_lb : 532288 / 100000 ≤ Real.Gamma (p + 1) := by
    have hg := gamma_add_one_ge_of_mem_Icc_two_three (p := p) (by norm_num [p])
    have hexp_neg : 3678794411 / 10000000000 < Real.exp (-1) := by
      linarith [Real.exp_neg_one_gt_d9]
    have h1 : (532288 / 100000 : ℝ) ≤
        p * (p - 1) * (1 - (3 - p) * (1 - Real.exp (-1))) := by
      norm_num [p]
      linarith
    exact h1.trans hg
  have hratio_ub : (Real.exp 1 / 2) ^ p * Real.exp (-1) ≤ 902685 / 1000000 := by
    have hdecomp : (Real.exp 1 / 2) ^ p * Real.exp (-1) =
        (Real.exp 1) ^ 2 * Real.exp (-8 / 100) / (8 * Real.exp (-8 / 100 * Real.log 2)) := by
      have hp_eq : p = 3 - 8 / 100 := by norm_num [p]
      rw [Real.div_rpow (Real.exp_pos _).le zero_le_two, ← Real.exp_mul, one_mul]
      have h2p : (2 : ℝ) ^ p = 8 * Real.exp (-8 / 100 * Real.log 2) := by
        rw [Real.rpow_def_of_pos zero_lt_two, hp_eq,
          show Real.log 2 * (3 - 8 / 100) = Real.log (2 ^ 3) + (-8 / 100 * Real.log 2) by
            rw [Real.log_pow]; norm_num; ring,
          Real.exp_add, Real.exp_log (by positivity)]
        norm_num
      have hexp_num : Real.exp p * Real.exp (-1) = (Real.exp 1) ^ 2 * Real.exp (-8 / 100) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, hp_eq]
        congr 1
        ring
      rw [div_mul_eq_mul_div, hexp_num, h2p]
    rw [hdecomp]
    have he1 : Real.exp 1 < 27182818286 / 10000000000 := by
      linarith [Real.exp_one_lt_d9]
    have he_sq : (Real.exp 1) ^ 2 ≤ (27182818286 / 10000000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le he1.le 2
    have he_neg : Real.exp (-8 / 100) ≤ 923117 / 1000000 := by
      have hb := Real.exp_bound (x := -8 / 100) (by norm_num) (by norm_num : 0 < 4)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      linarith [abs_le.mp hb |>.2]
    have hden_lb : (755638 / 100000 : ℝ) ≤ 8 * Real.exp (-8 / 100 * Real.log 2) := by
      have hl2 : Real.log 2 < 6931471808 / 10000000000 := by
        linarith [Real.log_two_lt_d9]
      linarith [Real.add_one_le_exp (-8 / 100 * Real.log 2)]
    have hnum_le : (Real.exp 1) ^ 2 * Real.exp (-8 / 100) ≤
        (27182818286 / 10000000000 : ℝ) ^ 2 * (923117 / 1000000) :=
      mul_le_mul he_sq he_neg (Real.exp_pos _).le (by positivity)
    rw [div_le_iff₀ (by linarith)]
    norm_num at hnum_le hden_lb ⊢
    linarith
  have hint_num : ∫ x in (0 : ℝ)..1, x ^ p * Real.exp x ≤ 573281 / 1000000 := by
    norm_num [p] at hint_bnd
    linarith
  have hcomb : (Real.exp 1 / 2) ^ p * Real.exp (-1) *
      ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1)) < Real.Gamma (p + 1) := by
    set R := (Real.exp 1 / 2) ^ p * Real.exp (-1)
    have hR0 : 0 ≤ R := by positivity
    have hmul1 : R * ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1)) ≤
        R * (573281 / 1000000 + Real.Gamma (p + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hR0
    have hmul2 : R * (573281 / 1000000 + Real.Gamma (p + 1)) ≤
        (902685 / 1000000 : ℝ) * (573281 / 1000000) +
          (902685 / 1000000) * Real.Gamma (p + 1) := by
      have h := mul_le_mul_of_nonneg_right hratio_ub (by linarith :
        0 ≤ (573281 / 1000000 : ℝ) + Real.Gamma (p + 1))
      linarith
    have hgap : (902685 / 1000000 : ℝ) * (573281 / 1000000) <
        (97315 / 1000000 : ℝ) * (532288 / 100000) := by norm_num
    have hgam_mul : (97315 / 1000000 : ℝ) * (532288 / 100000) ≤
        (97315 / 1000000) * Real.Gamma (p + 1) :=
      mul_le_mul_of_nonneg_left hgam_lb (by norm_num)
    have hlt_gam : (902685 / 1000000 : ℝ) * (573281 / 1000000) <
        (97315 / 1000000) * Real.Gamma (p + 1) := hgap.trans_le hgam_mul
    calc R * ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1))
        ≤ R * (573281 / 1000000 + Real.Gamma (p + 1)) := hmul1
      _ ≤ (902685 / 1000000 : ℝ) * (573281 / 1000000) +
            (902685 / 1000000) * Real.Gamma (p + 1) := hmul2
      _ < (97315 / 1000000) * Real.Gamma (p + 1) +
            (902685 / 1000000) * Real.Gamma (p + 1) := by linarith
      _ = Real.Gamma (p + 1) := by ring
  have hrhs1 : Real.exp (1 - 1) / (1 + (1 : ℝ)) *
      ((∫ x in (0 : ℝ)..(1 - 1), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
      (1 : ℝ) / (1 + 1) * ∫ x : ℝ, ((1 : ℝ) * x + (1 - 1)) ^ p ∂expMeasure 1 =
      Real.Gamma (p + 1) := by
    have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    have hfn1 : (fun x : ℝ ↦ ((1 : ℝ) * x + (1 - 1)) ^ p) = fun x : ℝ ↦ x ^ p := by
      ext x
      simp
    rw [hfn1, integral_rpow_expMeasure one_pos (by linarith)]
    simp only [sub_self, Real.exp_zero, one_div, intervalIntegral.integral_same, zero_add,
      add_comm 1 p, one_add_one_eq_two]
    ring
  rw [hrhs1, hfac0, zero_sub]
  calc (Real.exp 1 / 2) ^ p *
        (Real.exp (-1) * ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1)))
      = (Real.exp 1 / 2) ^ p * Real.exp (-1) *
          ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1)) := by ring
    _ < Real.Gamma (p + 1) := hcomb

/-- Existence of a phase-transition exponent `p₀ ∈ (292 / 100, 3)` where
`‖bar E_1‖_{p₀} = ‖bar E_0‖_{p₀}`, with `‖bar E_0‖_p < ‖bar E_1‖_p` for `p ∈ (1, p₀)` and
`‖bar E_1‖_p < ‖bar E_0‖_p` for `p ∈ (p₀, ∞)`. -/
theorem exists_twoSidedExpPhaseTransition :
    ∃ p₀ ∈ Ioo (292 / 100 : ℝ) 3,
      measureLpNorm (normTwoSidedExpMeasure 1) p₀ = measureLpNorm (normTwoSidedExpMeasure 0) p₀ ∧
      (∀ p ∈ Ioo (1 : ℝ) p₀,
        measureLpNorm (normTwoSidedExpMeasure 0) p < measureLpNorm (normTwoSidedExpMeasure 1) p) ∧
      (∀ p ∈ Ioi p₀,
        measureLpNorm (normTwoSidedExpMeasure 1) p <
          measureLpNorm (normTwoSidedExpMeasure 0) p) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have h3_lt : measureLpNorm (normTwoSidedExpMeasure 1) 3 <
      measureLpNorm (normTwoSidedExpMeasure 0) 3 := by
    rw [measureLpNorm_normTwoSidedExpMeasure_one_three, measureLpNorm_of_ne_zero _ (by norm_num),
      integral_abs_rpow_normTwoSidedExpMeasure h0_mem,
      integral_abs_cube_twoSidedExpMeasure_one h0_mem]
    have hfac3 : (twoSidedExpNormFactor 0) ^ (-3 : ℝ) = (1 / 8 : ℝ) * Real.exp 3 := by
      have hinv0 : (twoSidedExpNormFactor 0)⁻¹ = Real.exp 1 / 2 := by
        rw [twoSidedExpNormFactor_def, zero_sub, add_zero, div_one, mul_inv,
          ← Real.exp_neg, neg_neg, inv_eq_one_div]
        ring
      rw [Real.rpow_neg (twoSidedExpNormFactor_pos (by norm_num)).le,
        ← Real.inv_rpow (twoSidedExpNormFactor_pos (by norm_num)).le, hinv0,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        ← Real.exp_natCast_mul]
      norm_num
      ring
    have hexp_eq : (1 / 8 : ℝ) * Real.exp 3 * (2 * (6 * Real.exp (0 - 1) / (1 + 0) + 0 ^ 3 - 1)) =
        (3 / 2 : ℝ) * (Real.exp 1) ^ 2 - (1 / 4 : ℝ) * (Real.exp 1) ^ 3 := by
      have h1 : Real.exp 3 * Real.exp (0 - 1) = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]
        congr 1
        ring
      have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      calc (1 / 8 : ℝ) * Real.exp 3 * (2 * (6 * Real.exp (0 - 1) / (1 + 0) + 0 ^ 3 - 1))
          = (3 / 2 : ℝ) * (Real.exp 3 * Real.exp (0 - 1)) - (1 / 4 : ℝ) * Real.exp 3 := by ring
        _ = (3 / 2 : ℝ) * (Real.exp 1) ^ 2 - (1 / 4 : ℝ) * (Real.exp 1) ^ 3 := by rw [h1, h2]
    rw [hfac3, hexp_eq]
    have he_lb : 27182818283 / 10000000000 < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    have he_ub : Real.exp 1 < 27182818286 / 10000000000 := by
      linarith [Real.exp_one_lt_d9]
    have hsq : (27182818283 / 10000000000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he_lb (by positivity) (by norm_num)
    have hcu : (Real.exp 1) ^ 3 < (27182818286 / 10000000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he_ub (Real.exp_pos _).le (by norm_num)
    have hgt6 : (6 : ℝ) < (3 / 2 : ℝ) * (Real.exp 1) ^ 2 - (1 / 4 : ℝ) * (Real.exp 1) ^ 3 := by
      norm_num at hsq hcu ⊢
      linarith
    exact Real.rpow_lt_rpow (by positivity) hgt6 (by norm_num)
  let ψ : ℝ → ℝ := fun p ↦
    measureLpNorm (normTwoSidedExpMeasure 1) p - measureLpNorm (normTwoSidedExpMeasure 0) p
  have hψ_cont : ContinuousOn ψ (Icc (292 / 100) 3) :=
    (continuousOn_measureLpNorm_normTwoSidedExpMeasure_exp h1_mem (by norm_num) (by norm_num)).sub
      (continuousOn_measureLpNorm_normTwoSidedExpMeasure_exp h0_mem (by norm_num) (by norm_num))
  have hψ_a : 0 < ψ (292 / 100) := sub_pos.mpr measureLpNorm_zero_lt_one_at_292
  have hψ_b : ψ 3 < 0 := sub_neg.mpr h3_lt
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := intermediate_value_Icc' (by norm_num : (292 / 100 : ℝ) ≤ 3)
    hψ_cont ⟨hψ_b.le, hψ_a.le⟩
  have hp₀_gt : 292 / 100 < p₀ :=
    lt_of_le_of_ne hp₀_mem.1 fun heq ↦ by rw [← heq] at hp₀_eq; linarith
  have hp₀_lt : p₀ < 3 :=
    lt_of_le_of_ne hp₀_mem.2 fun heq ↦ by rw [heq] at hp₀_eq; linarith
  have hp₀_norm_eq :
      measureLpNorm (normTwoSidedExpMeasure 1) p₀ = measureLpNorm (normTwoSidedExpMeasure 0) p₀ :=
    sub_eq_zero.mp hp₀_eq
  have hp₀_mom_eq :
      ∫ x, |x| ^ p₀ ∂normTwoSidedExpMeasure 1 = ∫ x, |x| ^ p₀ ∂normTwoSidedExpMeasure 0 := by
    have h := hp₀_norm_eq
    rw [measureLpNorm_of_ne_zero _ (by linarith), measureLpNorm_of_ne_zero _ (by linarith)] at h
    have hpow := congrArg (· ^ p₀) h
    rwa [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _),
      ← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _),
      one_div_mul_cancel (by linarith), Real.rpow_one, Real.rpow_one] at hpow
  refine ⟨p₀, ⟨hp₀_gt, hp₀_lt⟩, hp₀_norm_eq, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp_ne : p ∉ ({0, 1, p₀} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith [hp.1], hp.1.ne', hp.2.ne⟩
    have hlt := (integral_abs_rpow_normTwoSidedExpMeasure_lt_of_one_sub_zero (by linarith)
      (by linarith [hp.1]) hp_ne hp₀_mom_eq).1 hp
    exact measureLpNorm_lt_of_integral_lt_of_pos (by linarith [hp.1])
      (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) hlt
  · have hp_gt : p₀ < p := hp
    have hp_ne : p ∉ ({0, 1, p₀} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith, hp_gt.ne'⟩
    have hlt := (integral_abs_rpow_normTwoSidedExpMeasure_lt_of_one_sub_zero (by linarith)
      (by linarith) hp_ne hp₀_mom_eq).2 hp_gt
    exact measureLpNorm_lt_of_integral_lt_of_pos (by linarith)
      (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) hlt

/-- The unique phase-transition exponent `p₀ ∈ (292 / 100, 3) ⊂ (1, ∞)` where
`‖bar E_1‖_{p₀} = ‖bar E_0‖_{p₀}`. -/
def twoSidedExpPhaseTransition : ℝ :=
  Classical.choose exists_twoSidedExpPhaseTransition

/-- The phase-transition exponent `p₀` lies in `(292 / 100, 3)`. -/
theorem twoSidedExpPhaseTransition_mem_Ioo :
    twoSidedExpPhaseTransition ∈ Ioo (292 / 100 : ℝ) 3 :=
  (Classical.choose_spec exists_twoSidedExpPhaseTransition).1

/-- At the phase transition `p₀`, `‖bar E_1‖_{p₀} = ‖bar E_0‖_{p₀}`. -/
theorem measureLpNorm_one_eq_zero_at_phaseTransition :
    measureLpNorm (normTwoSidedExpMeasure 1) twoSidedExpPhaseTransition =
      measureLpNorm (normTwoSidedExpMeasure 0) twoSidedExpPhaseTransition :=
  (Classical.choose_spec exists_twoSidedExpPhaseTransition).2.1

/-- For `1 < p < p₀`, `‖bar E_0‖_p < ‖bar E_1‖_p`. -/
theorem measureLpNorm_zero_lt_one_of_lt_phaseTransition {p : ℝ}
    (hp : p ∈ Ioo (1 : ℝ) twoSidedExpPhaseTransition) :
    measureLpNorm (normTwoSidedExpMeasure 0) p < measureLpNorm (normTwoSidedExpMeasure 1) p :=
  (Classical.choose_spec exists_twoSidedExpPhaseTransition).2.2.1 p hp

/-- For `p > p₀`, `‖bar E_1‖_p < ‖bar E_0‖_p`. -/
theorem measureLpNorm_one_lt_zero_of_phaseTransition_lt {p : ℝ}
    (hp : twoSidedExpPhaseTransition < p) :
    measureLpNorm (normTwoSidedExpMeasure 1) p < measureLpNorm (normTwoSidedExpMeasure 0) p :=
  (Classical.choose_spec exists_twoSidedExpPhaseTransition).2.2.2 p hp

/-- Uniqueness of the phase-transition exponent in `(1, ∞)`. -/
theorem twoSidedExpPhaseTransition_unique {p : ℝ} (hp : 1 < p)
    (heq : measureLpNorm (normTwoSidedExpMeasure 1) p =
      measureLpNorm (normTwoSidedExpMeasure 0) p) :
    p = twoSidedExpPhaseTransition := by
  rcases lt_trichotomy p twoSidedExpPhaseTransition with hlt | rfl | hgt
  · exact absurd heq (measureLpNorm_zero_lt_one_of_lt_phaseTransition ⟨hp, hlt⟩).ne'
  · rfl
  · exact absurd heq (measureLpNorm_one_lt_zero_of_phaseTransition_lt hgt).ne

/-! ### Transition-Point Domination and Sharp Super-Unit Bound (`1 ≤ p`) -/

private lemma integrable_pow_expMeasure_one' (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (expMeasure 1) := by
  have hfn : (fun x : ℝ ↦ x ^ k) = fun x : ℝ ↦ x ^ (k : ℝ) :=
    funext fun x ↦ (Real.rpow_natCast x k).symm
  rw [hfn, integrable_rpow_expMeasure_iff one_pos]
  linarith

private lemma integral_pow_expMeasure_one' (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂expMeasure 1 = (k.factorial : ℝ) := by
  have h := integral_rpow_expMeasure (r := 1) (q := (k : ℝ)) one_pos (by linarith)
  have hgam : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := by
    rw [Real.Gamma_nat_eq_factorial]
  simp_rw [← Real.rpow_natCast]
  rw [h, add_comm 1 (k : ℝ), hgam]
  simp

private lemma integral_poly3_expMeasure_one (a₀ a₁ a₂ a₃ : ℝ) :
    ∫ x : ℝ, (a₀ + (a₁ * x + (a₂ * x ^ 2 + a₃ * x ^ 3))) ∂expMeasure 1 =
      a₀ + a₁ * 1 + a₂ * 2 + a₃ * 6 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have h0 : Integrable (fun _ : ℝ ↦ a₀) (expMeasure 1) := integrable_const _
  have h1 : Integrable (fun x : ℝ ↦ a₁ * x) (expMeasure 1) := by
    simpa using (integrable_pow_expMeasure_one' 1).const_mul a₁
  have h2 : Integrable (fun x : ℝ ↦ a₂ * x ^ 2) (expMeasure 1) :=
    (integrable_pow_expMeasure_one' 2).const_mul _
  have h3 : Integrable (fun x : ℝ ↦ a₃ * x ^ 3) (expMeasure 1) :=
    (integrable_pow_expMeasure_one' 3).const_mul _
  have hi1 : ∫ x : ℝ, x ∂expMeasure 1 = 1 := by
    convert integral_pow_expMeasure_one' 1 <;> norm_num [Nat.factorial_one]
  have h23 : Integrable (fun x : ℝ ↦ a₂ * x ^ 2 + a₃ * x ^ 3) (expMeasure 1) := h2.add h3
  have h123 : Integrable (fun x : ℝ ↦ a₁ * x + (a₂ * x ^ 2 + a₃ * x ^ 3)) (expMeasure 1) :=
    h1.add h23
  rw [integral_add h0 h123, integral_add h1 h23, integral_add h2 h3,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    hi1, integral_pow_expMeasure_one' 2, integral_pow_expMeasure_one' 3]
  norm_num
  ring

private lemma ae_pos_expMeasure_one' : ∀ᵐ y : ℝ ∂expMeasure 1, 0 < y := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hcdf := cdf_expMeasure_eq one_pos 0
  rw [cdf_eq_real, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self, measureReal_def,
    ENNReal.toReal_eq_zero_iff] at hcdf
  rcases hcdf with h0 | htop
  · rw [ae_iff, show {a : ℝ | ¬0 < a} = Iic 0 by ext a; simp, h0]
  · exact absurd htop (measure_ne_top _ _)

private lemma integral_rpow_sub_exp_le {p t : ℝ} (hp : p ∈ Ioo (2 : ℝ) 3)
    (ht : t ∈ Icc (0 : ℝ) (1 / 5)) :
    ∫ y : ℝ, (t * y + (1 - t)) ^ p ∂expMeasure 1 ≤ 2 * t ^ 3 + 3 * t ^ 2 + 1 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  set M : ℝ := 2 * t ^ 3 + 3 * t ^ 2 + 1
  have hM1 : 1 ≤ M := by
    have ht0 : 0 ≤ t := ht.1
    dsimp only [M]
    nlinarith
  have hMpos : 0 < M := by linarith
  have hw1 : 0 ≤ p / 3 := by linarith [hp.1]
  have hw2 : 0 ≤ 1 - p / 3 := by linarith [hp.2]
  have hw_sum : p / 3 + (1 - p / 3) = 1 := by ring
  have hpt : ∀ᵐ y ∂expMeasure 1,
      (t * y + (1 - t)) ^ p ≤ M * ((p / 3) * ((t * y + (1 - t)) ^ 3 / M) + (1 - p / 3)) := by
    filter_upwards [ae_pos_expMeasure_one'] with y hy
    have hu_pos : 0 < t * y + (1 - t) := by
      have ht0 : 0 ≤ t := ht.1
      have hmul : 0 ≤ t * y := mul_nonneg ht0 hy.le
      linarith [ht.2]
    have ha : 0 ≤ (t * y + (1 - t)) ^ 3 / M := by positivity
    have hyg := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha zero_le_one hw_sum
    simp only [Real.one_rpow, mul_one] at hyg
    have hpow_eq : ((t * y + (1 - t)) ^ 3 / M) ^ (p / 3) =
        (t * y + (1 - t)) ^ p / M ^ (p / 3) := by
      rw [Real.div_rpow (by positivity) hMpos.le, ← Real.rpow_natCast (t * y + (1 - t)) 3,
        ← Real.rpow_mul hu_pos.le]
      congr 1
      norm_num
      ring
    rw [hpow_eq, div_le_iff₀ (Real.rpow_pos_of_pos hMpos _)] at hyg
    have hMp : M ^ (p / 3) ≤ M := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [hp.2] : p / 3 ≤ 1)
    calc (t * y + (1 - t)) ^ p
        ≤ ((p / 3) * ((t * y + (1 - t)) ^ 3 / M) + (1 - p / 3)) * M ^ (p / 3) := hyg
      _ ≤ ((p / 3) * ((t * y + (1 - t)) ^ 3 / M) + (1 - p / 3)) * M := by
          refine mul_le_mul_of_nonneg_left hMp ?_
          positivity
      _ = M * ((p / 3) * ((t * y + (1 - t)) ^ 3 / M) + (1 - p / 3)) := by ring
  have hpoly_int : Integrable (fun y : ℝ ↦ (y + 1) ^ 3 + 1) (expMeasure 1) := by
    have hfn : (fun y : ℝ ↦ (y + 1) ^ 3 + 1) =
        fun y : ℝ ↦ 2 * y ^ 0 + (3 * y ^ 1 + (3 * y ^ 2 + 1 * y ^ 3)) := by
      ext y
      ring
    rw [hfn]
    exact ((integrable_pow_expMeasure_one' 0).const_mul 2).add
      (((integrable_pow_expMeasure_one' 1).const_mul 3).add
        (((integrable_pow_expMeasure_one' 2).const_mul 3).add
          ((integrable_pow_expMeasure_one' 3).const_mul 1)))
  have hint_lhs : Integrable (fun y : ℝ ↦ (t * y + (1 - t)) ^ p) (expMeasure 1) := by
    refine Integrable.mono' hpoly_int ?_ ?_
    · exact ((continuous_const.mul continuous_id |>.add continuous_const).rpow_const fun _ ↦
        Or.inr (by linarith [hp.1])).aestronglyMeasurable
    · filter_upwards [ae_pos_expMeasure_one'] with y hy
      have ht0 : 0 ≤ t := ht.1
      have hmul_nn : 0 ≤ t * y := mul_nonneg ht0 hy.le
      have hu_pos : 0 < t * y + (1 - t) := by linarith [ht.2]
      have hu_le : t * y + (1 - t) ≤ y + 1 := by nlinarith [ht.2]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le p)]
      rcases le_total (t * y + (1 - t)) 1 with hu1 | hu1
      · have h1 : (t * y + (1 - t)) ^ p ≤ 1 :=
          Real.rpow_le_one hu_pos.le hu1 (by linarith [hp.1])
        have hy3 : 0 ≤ (y + 1) ^ 3 := by positivity
        linarith
      · have h1 := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [hp.2] : p ≤ 3)
        have h2 : (t * y + (1 - t)) ^ (3 : ℝ) ≤ (y + 1) ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ hu_pos.le hu_le 3
        linarith
  have hcube_int : Integrable (fun y : ℝ ↦ (t * y + (1 - t)) ^ 3) (expMeasure 1) := by
    have hfn : (fun y : ℝ ↦ (t * y + (1 - t)) ^ 3) =
        fun y : ℝ ↦ (1 - t) ^ 3 * y ^ 0 + (3 * t * (1 - t) ^ 2 * y ^ 1 +
          (3 * t ^ 2 * (1 - t) * y ^ 2 + t ^ 3 * y ^ 3)) := by
      ext y
      ring
    rw [hfn]
    exact ((integrable_pow_expMeasure_one' 0).const_mul _).add
      (((integrable_pow_expMeasure_one' 1).const_mul _).add
        (((integrable_pow_expMeasure_one' 2).const_mul _).add
          ((integrable_pow_expMeasure_one' 3).const_mul _)))
  have hcube_val : ∫ y : ℝ, (t * y + (1 - t)) ^ 3 ∂expMeasure 1 = M := by
    have hfn : (fun y : ℝ ↦ (t * y + (1 - t)) ^ 3) =
        fun y : ℝ ↦ (1 - t) ^ 3 + (3 * t * (1 - t) ^ 2 * y +
          (3 * t ^ 2 * (1 - t) * y ^ 2 + t ^ 3 * y ^ 3)) := by
      ext y
      ring
    rw [hfn, integral_poly3_expMeasure_one]
    dsimp only [M]
    ring
  have hint_rhs : Integrable
      (fun y : ℝ ↦ M * ((p / 3) * ((t * y + (1 - t)) ^ 3 / M) + (1 - p / 3))) (expMeasure 1) :=
    ((hcube_int.div_const M).const_mul (p / 3)).add (integrable_const _) |>.const_mul M
  have hmono := integral_mono_ae hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_add ((hcube_int.div_const M).const_mul (p / 3))
      (integrable_const _), integral_const_mul, integral_div, hcube_val,
    div_self hMpos.ne', integral_const, probReal_univ] at hmono
  have hrhs_eq : M * (p / 3 * 1 + 1 * (1 - p / 3)) = M := by ring
  exact hmono.trans_eq hrhs_eq

private lemma small_t_const_ge_four {p : ℝ} (hp : p ∈ Ioo (292 / 100 : ℝ) 3) :
    4 ≤ (2 : ℝ) ^ p * Real.exp (-p) * Real.Gamma (p + 1) * (p - 1) := by
  have hμ₀_pos : 0 < twoSidedExpNormFactor 0 := twoSidedExpNormFactor_pos (by norm_num)
  have hμ₀_lt1 : twoSidedExpNormFactor 0 < 1 := twoSidedExpNormFactor_lt_one ⟨le_rfl, zero_lt_one⟩
  have hμ₀_pow : (twoSidedExpNormFactor 0) ^ (3 : ℝ) ≤ (2 : ℝ) ^ p * Real.exp (-p) := by
    have hge := Real.rpow_le_rpow_of_exponent_ge' hμ₀_pos.le hμ₀_lt1.le
      (by linarith [hp.1] : 0 ≤ p) hp.2.le
    have hlhs : (twoSidedExpNormFactor 0) ^ p = (2 : ℝ) ^ p * Real.exp (-p) := by
      rw [twoSidedExpNormFactor_def, zero_sub, add_zero, div_one,
        Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul]
      simp
    exact hlhs ▸ hge
  have hμ₀_lb : 8 * ((27182818286 / 10000000000 : ℝ) ^ 3)⁻¹ ≤
      (twoSidedExpNormFactor 0) ^ (3 : ℝ) := by
    have he1 : Real.exp 1 < 27182818286 / 10000000000 := by
      linarith [Real.exp_one_lt_d9]
    have hinv_lt : ((27182818286 / 10000000000 : ℝ) ^ 3)⁻¹ ≤ Real.exp (-3) := by
      have he3 : Real.exp (-3) = ((Real.exp 1) ^ 3)⁻¹ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_neg]
        norm_num
      rw [he3, inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he1.le 3
    rw [twoSidedExpNormFactor_def, zero_sub, add_zero, div_one,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
      ← Real.exp_natCast_mul]
    have hexp_eq : Real.exp ((3 : ℕ) * -1) = Real.exp (-3) := by
      congr 1
      ring
    rw [hexp_eq]
    norm_num
    linarith
  have hp_lb : (292 / 100 : ℝ) < p := hp.1
  have hgam_lb : 532288 / 100000 ≤ Real.Gamma (p + 1) := by
    have hg := gamma_add_one_ge_of_mem_Icc_two_three ⟨by linarith, hp.2.le⟩
    have hexp_neg : 3678794411 / 10000000000 < Real.exp (-1) := by
      linarith [Real.exp_neg_one_gt_d9]
    have hsub1 : 3 - p < (8 / 100 : ℝ) := by linarith
    have h1_nn : 0 ≤ 1 - Real.exp (-1) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    have h2 : 1 - (8 / 100 : ℝ) * (1 - Real.exp (-1)) ≤ 1 - (3 - p) * (1 - Real.exp (-1)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hsub1.le h1_nn) 1
    have h3 : (292 / 100 : ℝ) * (192 / 100) ≤ p * (p - 1) := by nlinarith
    have h8_nn : 0 ≤ 1 - (8 / 100 : ℝ) * (1 - Real.exp (-1)) := by linarith
    have h4 : (292 / 100 : ℝ) * (192 / 100) * (1 - (8 / 100 : ℝ) * (1 - Real.exp (-1))) ≤
        p * (p - 1) * (1 - (3 - p) * (1 - Real.exp (-1))) :=
      mul_le_mul h3 h2 h8_nn (by positivity)
    linarith
  have hp1_lb : (192 / 100 : ℝ) ≤ p - 1 := by linarith
  have hprod1 : 8 * ((27182818286 / 10000000000 : ℝ) ^ 3)⁻¹ ≤ (2 : ℝ) ^ p * Real.exp (-p) :=
    hμ₀_lb.trans hμ₀_pow
  have hprod2 : (532288 / 100000 : ℝ) * (192 / 100) ≤ Real.Gamma (p + 1) * (p - 1) :=
    mul_le_mul hgam_lb hp1_lb (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le
  have hprod3 : 8 * ((27182818286 / 10000000000 : ℝ) ^ 3)⁻¹ *
      ((532288 / 100000 : ℝ) * (192 / 100)) ≤
      (2 : ℝ) ^ p * Real.exp (-p) * (Real.Gamma (p + 1) * (p - 1)) :=
    mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
  calc (4 : ℝ)
      ≤ 8 * ((27182818286 / 10000000000 : ℝ) ^ 3)⁻¹ *
          ((532288 / 100000 : ℝ) * (192 / 100)) := by norm_num
    _ ≤ (2 : ℝ) ^ p * Real.exp (-p) * (Real.Gamma (p + 1) * (p - 1)) := hprod3
    _ = (2 : ℝ) ^ p * Real.exp (-p) * Real.Gamma (p + 1) * (p - 1) := by ring

/-- At the phase transition `p₀`, `‖bar E_t‖_{p₀} ≤ ‖bar E_1‖_{p₀}` for all `t ∈ [0, 1]`. -/
theorem measureLpNorm_le_at_phaseTransition {t : ℝ} (ht : t ∈ Icc 0 1) :
    measureLpNorm (normTwoSidedExpMeasure t) twoSidedExpPhaseTransition ≤
      measureLpNorm (normTwoSidedExpMeasure 1) twoSidedExpPhaseTransition := by
  have hp₀ := twoSidedExpPhaseTransition_mem_Ioo
  rcases le_total (1 / 5 : ℝ) t with ht_ge | ht_le
  · exact measureLpNorm_le_one_of_one_fifth_le ⟨ht_ge, ht.2⟩ ⟨by linarith [hp₀.1], hp₀.2.le⟩
  · set p := twoSidedExpPhaseTransition
    have hp_pos : 0 < p := by linarith [hp₀.1]
    have hp_ioo23 : p ∈ Ioo (2 : ℝ) 3 := ⟨by linarith [hp₀.1], hp₀.2⟩
    let F : ℝ → ℝ := fun s ↦
      ((∫ x in (0 : ℝ)..(1 - s), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
        Real.exp (1 - s) * s * (2 * s ^ 3 + 3 * s ^ 2 + 1)
    let G : ℝ → ℝ := fun s ↦
      (2 : ℝ) ^ p * Real.Gamma (p + 1) * Real.exp ((s - 1) * (p - 1)) * (1 + s) ^ (1 - p)
    have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    have hF0_eq_G0 : F 0 = G 0 := by
      have heq0 := measureLpNorm_one_eq_zero_at_phaseTransition
      rw [measureLpNorm_normTwoSidedExpMeasure_one (by linarith), expLpConst_of_ne_zero hp_pos.ne',
        measureLpNorm_of_ne_zero _ hp_pos.ne', integral_abs_rpow_normTwoSidedExpMeasure h0_mem,
        integral_abs_rpow_twoSidedExpMeasure_one h0_mem (by linarith)] at heq0
      have hpow0 := congrArg (· ^ p) heq0
      have hgam_nn : 0 ≤ Real.Gamma (p + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
      have hmom_nn : 0 ≤ (twoSidedExpNormFactor 0) ^ (-p) *
          ((Real.exp (0 - 1) / (1 + 0)) *
            ((∫ x in (0 : ℝ)..(1 - 0), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
          (0 / (1 + 0)) * ∫ y : ℝ, (0 * y + (1 - 0)) ^ p ∂expMeasure 1) := by
        rw [← integral_abs_rpow_twoSidedExpMeasure_one h0_mem (by linarith),
          ← integral_abs_rpow_normTwoSidedExpMeasure h0_mem]
        exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _
      rw [← Real.rpow_mul hgam_nn, ← Real.rpow_mul hmom_nn, one_div_mul_cancel hp_pos.ne',
        Real.rpow_one, Real.rpow_one] at hpow0
      simp only [sub_zero, add_zero, div_one, zero_mul] at hpow0
      have hfac0 : (twoSidedExpNormFactor 0) ^ (-p) = (2 : ℝ) ^ (-p) * Real.exp p := by
        rw [twoSidedExpNormFactor_def, zero_sub, add_zero, div_one,
          Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul]
        simp
      rw [hfac0] at hpow0
      have hmul := congrArg (fun z : ℝ ↦ (2 : ℝ) ^ p * Real.exp (-(p - 1)) * z) hpow0
      rw [zero_sub] at hmul
      have h2p : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
        rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
      have hexp_l : Real.exp (-(p - 1)) * Real.exp p * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, show -(p - 1) + p + -1 = 0 by ring, Real.exp_zero]
      have hlhs_eq : (2 : ℝ) ^ p * Real.exp (-(p - 1)) *
          ((2 : ℝ) ^ (-p) * Real.exp p *
            (Real.exp (-1) * ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1)))) =
          F 0 := by
        calc (2 : ℝ) ^ p * Real.exp (-(p - 1)) *
              ((2 : ℝ) ^ (-p) * Real.exp p *
                (Real.exp (-1) * ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1))))
            = ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) *
                (Real.exp (-(p - 1)) * Real.exp p * Real.exp (-1)) *
                ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1)) := by ring
          _ = F 0 := by
              rw [h2p, hexp_l, one_mul, one_mul]
              simp [F]
      have hrhs_eq : (2 : ℝ) ^ p * Real.exp (-(p - 1)) * Real.Gamma (p + 1) = G 0 := by
        simp only [G, zero_sub, neg_one_mul, add_zero, Real.one_rpow, mul_one]
        ring
      rw [hlhs_eq, hrhs_eq] at hmul
      exact hmul.symm
    have hF_deriv : ∀ s ∈ Icc (0 : ℝ) (1 / 5), HasDerivAt F
        (-((1 - s) ^ p * Real.exp (1 - s)) +
          Real.exp (1 - s) * (5 * s ^ 3 + 9 * s ^ 2 + 1 - 2 * s ^ 4 - s)) s := by
      intro s _
      have hint_cont : Continuous (fun x : ℝ ↦ x ^ p * Real.exp x) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).mul Real.continuous_exp
      have hprim : HasDerivAt (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, x ^ p * Real.exp x)
          ((1 - s) ^ p * Real.exp (1 - s)) (1 - s) :=
        intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 (1 - s))
          (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
      have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s :=
        (hasDerivAt_id' s).const_sub 1 |>.congr_deriv (by ring)
      have hd1 : HasDerivAt (fun r : ℝ ↦
          (∫ x in (0 : ℝ)..(1 - r), x ^ p * Real.exp x) + Real.Gamma (p + 1))
          (-((1 - s) ^ p * Real.exp (1 - s))) s := by
        have hc := (hprim.comp s hsub).add_const (Real.Gamma (p + 1))
        simpa [mul_neg, neg_mul] using hc
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (1 - r) * r * (2 * r ^ 3 + 3 * r ^ 2 + 1))
          (Real.exp (1 - s) * (5 * s ^ 3 + 9 * s ^ 2 + 1 - 2 * s ^ 4 - s)) s := by
        have ha : HasDerivAt (fun r : ℝ ↦ Real.exp (1 - r) * r)
            (Real.exp (1 - s) * (1 - s)) s := by
          have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (1 - r)) (-Real.exp (1 - s)) s :=
            hsub.exp |>.congr_deriv (by ring)
          exact (hexp.mul (hasDerivAt_id' s)).congr_deriv (by ring)
        have hb : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 3 + 3 * r ^ 2 + 1)
            (6 * s ^ 2 + 6 * s) s :=
          (((hasDerivAt_pow 3 s).const_mul 2).add ((hasDerivAt_pow 2 s).const_mul 3)).add_const 1
            |>.congr_deriv (by ring)
        exact (ha.mul hb).congr_deriv (by ring)
      exact hd1.add hd2
    have hG_deriv : ∀ s ∈ Icc (0 : ℝ) (1 / 5), HasDerivAt G
        ((2 : ℝ) ^ p * Real.Gamma (p + 1) * (p - 1) * Real.exp ((s - 1) * (p - 1)) * s *
          (1 + s) ^ (-p)) s := by
      intro s hs
      have h1s : 0 < 1 + s := by linarith [hs.1]
      have hexp : HasDerivAt (fun r : ℝ ↦
          (2 : ℝ) ^ p * Real.Gamma (p + 1) * Real.exp ((r - 1) * (p - 1)))
          ((2 : ℝ) ^ p * Real.Gamma (p + 1) * ((p - 1) * Real.exp ((s - 1) * (p - 1)))) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ (r - 1) * (p - 1)) (p - 1) s :=
          ((hasDerivAt_id' s).sub_const 1).mul_const (p - 1) |>.congr_deriv (by ring)
        exact (hlin.exp.congr_deriv (by ring)).const_mul ((2 : ℝ) ^ p * Real.Gamma (p + 1))
      have hrpow : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ (1 - p))
          (-(p - 1) * (1 + s) ^ (-p)) s := by
        have hadd : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s :=
          (hasDerivAt_id' s).const_add 1 |>.congr_deriv (by ring)
        have hcomp := (Real.hasDerivAt_rpow_const (Or.inl h1s.ne') (p := 1 - p)).comp s hadd
        rw [show (1 - p) - 1 = -p by ring] at hcomp
        exact hcomp.congr_deriv (by ring)
      have hprod := hexp.mul hrpow
      refine hprod.congr_deriv ?_
      have hpow_add : (1 + s) ^ (1 - p) = (1 + s) ^ (-p) * (1 + s) := by
        rw [show (1 - p : ℝ) = -p + 1 by ring, Real.rpow_add h1s, Real.rpow_one]
      rw [hpow_add]
      ring
    have hGF_deriv : ∀ s ∈ interior (Icc (0 : ℝ) (1 / 5)), 0 ≤ deriv (fun u : ℝ ↦ G u - F u) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hs_icc : s ∈ Icc (0 : ℝ) (1 / 5) := Ioo_subset_Icc_self hs
      have hd : HasDerivAt (fun u : ℝ ↦ G u - F u)
          ((2 : ℝ) ^ p * Real.Gamma (p + 1) * (p - 1) * Real.exp ((s - 1) * (p - 1)) * s *
            (1 + s) ^ (-p) -
            (-((1 - s) ^ p * Real.exp (1 - s)) +
              Real.exp (1 - s) * (5 * s ^ 3 + 9 * s ^ 2 + 1 - 2 * s ^ 4 - s))) s :=
        (hG_deriv s hs_icc).sub (hF_deriv s hs_icc)
      rw [hd.deriv]
      have h1s_pos : 0 < 1 + s := by linarith [hs.1]
      have h1ms_nn : 0 ≤ 1 - s := by linarith [hs.2]
      have h1ms_le : 1 - s ≤ 1 := by linarith [hs.1]
      have h3le : (1 - s) ^ 3 ≤ (1 - s) ^ p := by
        rw [← Real.rpow_natCast (1 - s) 3]
        exact Real.rpow_le_rpow_of_exponent_ge' h1ms_nn h1ms_le hp_pos.le hp₀.2.le
      have hF_ub : -((1 - s) ^ p * Real.exp (1 - s)) +
          Real.exp (1 - s) * (5 * s ^ 3 + 9 * s ^ 2 + 1 - 2 * s ^ 4 - s) ≤
          Real.exp (1 - s) * (4 * s) := by
        have hpoly : -(1 - s) ^ 3 + (5 * s ^ 3 + 9 * s ^ 2 + 1 - 2 * s ^ 4 - s) ≤ 4 * s := by
          have hs0 : 0 ≤ s := hs.1.le
          have hs1 : s ≤ 1 / 5 := hs.2.le
          nlinarith
        calc -((1 - s) ^ p * Real.exp (1 - s)) +
              Real.exp (1 - s) * (5 * s ^ 3 + 9 * s ^ 2 + 1 - 2 * s ^ 4 - s)
            = Real.exp (1 - s) * (-(1 - s) ^ p + (5 * s ^ 3 + 9 * s ^ 2 + 1 - 2 * s ^ 4 - s)) := by
                ring
          _ ≤ Real.exp (1 - s) * (-(1 - s) ^ 3 + (5 * s ^ 3 + 9 * s ^ 2 + 1 - 2 * s ^ 4 - s)) := by
                refine mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ ≤ Real.exp (1 - s) * (4 * s) :=
                mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      have hG_lb : Real.exp (1 - s) * (4 * s) ≤
          (2 : ℝ) ^ p * Real.Gamma (p + 1) * (p - 1) * Real.exp ((s - 1) * (p - 1)) * s *
            (1 + s) ^ (-p) := by
        have hexp_decomp : Real.exp ((s - 1) * (p - 1)) =
            Real.exp (1 - s) * Real.exp (-p) * Real.exp (s * p) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have h1le : 1 ≤ Real.exp (s * p) * (1 + s) ^ (-p) := by
          have hadd := Real.add_one_le_exp s
          have hrpow : (1 + s) ^ p ≤ Real.exp (s * p) := by
            rw [Real.exp_mul]
            exact Real.rpow_le_rpow h1s_pos.le (by linarith) hp_pos.le
          rw [Real.rpow_neg h1s_pos.le, ← div_eq_mul_inv,
            one_le_div (Real.rpow_pos_of_pos h1s_pos p)]
          exact hrpow
        have h4A := small_t_const_ge_four hp₀
        have hs0 : 0 ≤ s := hs.1.le
        have h4s : 4 * s ≤ ((2 : ℝ) ^ p * Real.exp (-p) * Real.Gamma (p + 1) * (p - 1)) * s *
            (Real.exp (s * p) * (1 + s) ^ (-p)) := by
          have hA_nn : 0 ≤ (2 : ℝ) ^ p * Real.exp (-p) * Real.Gamma (p + 1) * (p - 1) := by linarith
          calc 4 * s
              ≤ ((2 : ℝ) ^ p * Real.exp (-p) * Real.Gamma (p + 1) * (p - 1)) * s := by nlinarith
            _ = ((2 : ℝ) ^ p * Real.exp (-p) * Real.Gamma (p + 1) * (p - 1)) * s * 1 :=
                (mul_one _).symm
            _ ≤ ((2 : ℝ) ^ p * Real.exp (-p) * Real.Gamma (p + 1) * (p - 1)) * s *
                  (Real.exp (s * p) * (1 + s) ^ (-p)) :=
                mul_le_mul_of_nonneg_left h1le (mul_nonneg hA_nn hs0)
        calc Real.exp (1 - s) * (4 * s)
            ≤ Real.exp (1 - s) *
                (((2 : ℝ) ^ p * Real.exp (-p) * Real.Gamma (p + 1) * (p - 1)) * s *
                  (Real.exp (s * p) * (1 + s) ^ (-p))) :=
                mul_le_mul_of_nonneg_left h4s (Real.exp_pos _).le
          _ = (2 : ℝ) ^ p * Real.Gamma (p + 1) * (p - 1) *
                (Real.exp (1 - s) * Real.exp (-p) * Real.exp (s * p)) * s *
                (1 + s) ^ (-p) := by ring
          _ = (2 : ℝ) ^ p * Real.Gamma (p + 1) * (p - 1) * Real.exp ((s - 1) * (p - 1)) * s *
                (1 + s) ^ (-p) := by rw [← hexp_decomp]
      linarith
    have hGF_mono : MonotoneOn (fun s : ℝ ↦ G s - F s) (Icc 0 (1 / 5)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
        (fun s hs ↦ ((hG_deriv s hs).sub (hF_deriv s hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ ((hG_deriv s (interior_subset hs)).sub
          (hF_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt)
        hGF_deriv
    have ht_mem15 : t ∈ Icc (0 : ℝ) (1 / 5) := ⟨ht.1, ht_le⟩
    have hGF_t := hGF_mono (left_mem_Icc.mpr (by norm_num)) ht_mem15 ht.1
    have hFt_le_Gt : F t ≤ G t := by
      dsimp only at hGF_t
      linarith
    have h1t_pos : 0 < 1 + t := by linarith [ht.1]
    have hfac_pos : 0 < Real.exp (t - 1) / (1 + t) := div_pos (Real.exp_pos _) h1t_pos
    have hmul_FG := mul_le_mul_of_nonneg_left hFt_le_Gt hfac_pos.le
    have hlhs_expand : (Real.exp (t - 1) / (1 + t)) * F t =
        (Real.exp (t - 1) / (1 + t)) *
          ((∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
        (t / (1 + t)) * (2 * t ^ 3 + 3 * t ^ 2 + 1) := by
      have hexp1 : Real.exp (t - 1) * Real.exp (1 - t) = 1 := by
        rw [← Real.exp_add, show t - 1 + (1 - t) = 0 by ring, Real.exp_zero]
      calc (Real.exp (t - 1) / (1 + t)) *
            (((∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
              Real.exp (1 - t) * t * (2 * t ^ 3 + 3 * t ^ 2 + 1))
          = (Real.exp (t - 1) / (1 + t)) *
              ((∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
            ((Real.exp (t - 1) * Real.exp (1 - t)) * t / (1 + t)) *
              (2 * t ^ 3 + 3 * t ^ 2 + 1) := by ring
        _ = (Real.exp (t - 1) / (1 + t)) *
              ((∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
            (t / (1 + t)) * (2 * t ^ 3 + 3 * t ^ 2 + 1) := by rw [hexp1, one_mul]
    have hrhs_expand : (Real.exp (t - 1) / (1 + t)) * G t =
        (twoSidedExpNormFactor t) ^ p * Real.Gamma (p + 1) := by
      have hexp_eq : Real.exp (t - 1) * Real.exp ((t - 1) * (p - 1)) =
          (Real.exp (t - 1)) ^ p := by
        rw [← Real.exp_add, ← Real.exp_mul]
        congr 1
        ring
      have hrpow_eq : (1 + t) ^ (1 - p) / (1 + t) = ((1 + t) ^ p)⁻¹ := by
        have h1 : (1 + t) ^ (1 - p) = (1 + t) ^ (-p) * (1 + t) := by
          rw [show (1 - p : ℝ) = -p + 1 by ring, Real.rpow_add h1t_pos, Real.rpow_one]
        rw [h1, mul_div_cancel_right₀ _ h1t_pos.ne', Real.rpow_neg h1t_pos.le]
      rw [twoSidedExpNormFactor_def,
        Real.div_rpow (mul_pos zero_lt_two (Real.exp_pos _)).le h1t_pos.le,
        Real.mul_rpow zero_le_two (Real.exp_pos _).le, div_eq_mul_inv]
      calc (Real.exp (t - 1) / (1 + t)) *
            ((2 : ℝ) ^ p * Real.Gamma (p + 1) * Real.exp ((t - 1) * (p - 1)) * (1 + t) ^ (1 - p))
          = (2 : ℝ) ^ p * (Real.exp (t - 1) * Real.exp ((t - 1) * (p - 1))) *
              ((1 + t) ^ (1 - p) / (1 + t)) * Real.Gamma (p + 1) := by ring
        _ = (2 : ℝ) ^ p * (Real.exp (t - 1)) ^ p * ((1 + t) ^ p)⁻¹ * Real.Gamma (p + 1) := by
            rw [hexp_eq, hrpow_eq]
    have hexp_mom := integral_rpow_sub_exp_le hp_ioo23 ht_mem15
    have ht1_nn : 0 ≤ t / (1 + t) := div_nonneg ht.1 h1t_pos.le
    have hmom_le : ∫ x, |x| ^ p ∂twoSidedExpMeasure 1 t ≤
        (twoSidedExpNormFactor t) ^ p * Real.Gamma (p + 1) := by
      calc ∫ x, |x| ^ p ∂twoSidedExpMeasure 1 t
          = (Real.exp (t - 1) / (1 + t)) *
              ((∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
            (t / (1 + t)) * ∫ y : ℝ, (t * y + (1 - t)) ^ p ∂expMeasure 1 :=
            integral_abs_rpow_twoSidedExpMeasure_one ht (by linarith [hp₀.1])
        _ ≤ (Real.exp (t - 1) / (1 + t)) *
              ((∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
            (t / (1 + t)) * (2 * t ^ 3 + 3 * t ^ 2 + 1) := by
            have h1 := mul_le_mul_of_nonneg_left hexp_mom ht1_nn
            linarith
        _ = (Real.exp (t - 1) / (1 + t)) * F t := hlhs_expand.symm
        _ ≤ (Real.exp (t - 1) / (1 + t)) * G t := hmul_FG
        _ = (twoSidedExpNormFactor t) ^ p * Real.Gamma (p + 1) := hrhs_expand
    have hfac_t_pos : 0 < twoSidedExpNormFactor t := twoSidedExpNormFactor_pos (by linarith [ht.1])
    have hnorm_mom_le : ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t ≤ Real.Gamma (p + 1) := by
      rw [integral_abs_rpow_normTwoSidedExpMeasure ht]
      have hmul := mul_le_mul_of_nonneg_left hmom_le
        (Real.rpow_pos_of_pos hfac_t_pos (-p)).le
      have hinv : (twoSidedExpNormFactor t) ^ (-p) * (twoSidedExpNormFactor t) ^ p = 1 := by
        rw [← Real.rpow_add hfac_t_pos, neg_add_cancel, Real.rpow_zero]
      calc (twoSidedExpNormFactor t) ^ (-p) * ∫ x, |x| ^ p ∂twoSidedExpMeasure 1 t
          ≤ (twoSidedExpNormFactor t) ^ (-p) *
              ((twoSidedExpNormFactor t) ^ p * Real.Gamma (p + 1)) := hmul
        _ = ((twoSidedExpNormFactor t) ^ (-p) * (twoSidedExpNormFactor t) ^ p) *
              Real.Gamma (p + 1) := by ring
        _ = Real.Gamma (p + 1) := by rw [hinv, one_mul]
    rw [measureLpNorm_normTwoSidedExpMeasure_one (by linarith [hp₀.1]),
      expLpConst_of_ne_zero hp_pos.ne', measureLpNorm_of_ne_zero _ hp_pos.ne']
    exact Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)
      hnorm_mom_le (one_div_pos.mpr hp_pos).le

/-- Sharp super-unit reverse Hölder constant `C_p = max (expLpConst p) ‖bar E_0‖_p`. -/
def twoSidedExpOptConst (p : ℝ) : ℝ :=
  max (expLpConst p) (measureLpNorm (normTwoSidedExpMeasure 0) p)

/-- Definitional unfolding identity for `twoSidedExpOptConst`. -/
theorem twoSidedExpOptConst_def (p : ℝ) :
    twoSidedExpOptConst p =
      max (expLpConst p) (measureLpNorm (normTwoSidedExpMeasure 0) p) := rfl

private lemma measureLpNorm_one_eq_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    measureLpNorm (normTwoSidedExpMeasure t) 1 = 1 := by
  rw [measureLpNorm_of_ne_zero _ one_ne_zero, one_div_one, Real.rpow_one]
  simp_rw [Real.rpow_one]
  exact integral_abs_normTwoSidedExpMeasure ht

/-- For `1 ≤ p ≤ p₀`, `twoSidedExpOptConst p = expLpConst p`. -/
theorem twoSidedExpOptConst_eq_expLpConst {p : ℝ}
    (hp : p ∈ Icc (1 : ℝ) twoSidedExpPhaseTransition) :
    twoSidedExpOptConst p = expLpConst p := by
  rw [twoSidedExpOptConst_def]
  rcases eq_or_lt_of_le hp.1 with rfl | hp1
  · rw [measureLpNorm_one_eq_one (left_mem_Icc.mpr zero_le_one)]
    have hexp1 : expLpConst (1 : ℝ) = 1 := by
      rw [← measureLpNorm_normTwoSidedExpMeasure_one (by norm_num)]
      exact measureLpNorm_one_eq_one (right_mem_Icc.mpr zero_le_one)
    rw [hexp1, max_self]
  · rw [← measureLpNorm_normTwoSidedExpMeasure_one (by linarith)]
    rcases eq_or_lt_of_le hp.2 with rfl | hpp₀
    · rw [measureLpNorm_one_eq_zero_at_phaseTransition, max_self]
    · exact max_eq_left (measureLpNorm_zero_lt_one_of_lt_phaseTransition ⟨hp1, hpp₀⟩).le

/-- For `p₀ ≤ p`, `twoSidedExpOptConst p = ‖bar E_0‖_p`. -/
theorem twoSidedExpOptConst_eq_zero_norm {p : ℝ}
    (hp : twoSidedExpPhaseTransition ≤ p) :
    twoSidedExpOptConst p = measureLpNorm (normTwoSidedExpMeasure 0) p := by
  have hp_gt : 1 < p := by linarith [twoSidedExpPhaseTransition_mem_Ioo.1]
  rw [twoSidedExpOptConst_def, ← measureLpNorm_normTwoSidedExpMeasure_one (by linarith)]
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [measureLpNorm_one_eq_zero_at_phaseTransition, max_self]
  · exact max_eq_right (measureLpNorm_one_lt_zero_of_phaseTransition_lt hgt).le

/-- Sharp super-unit `L_p` bound: for all `t ∈ [0, 1]` and `1 ≤ p`,
`‖bar E_t‖_p ≤ twoSidedExpOptConst p`. -/
theorem measureLpNorm_le_twoSidedExpOptConst {t p : ℝ}
    (ht : t ∈ Icc 0 1) (hp : 1 ≤ p) :
    measureLpNorm (normTwoSidedExpMeasure t) p ≤ twoSidedExpOptConst p := by
  have hp₀ := twoSidedExpPhaseTransition_mem_Ioo
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  rcases le_total p twoSidedExpPhaseTransition with hp_le | hp_ge
  · rw [twoSidedExpOptConst_eq_expLpConst ⟨hp, hp_le⟩,
      ← measureLpNorm_normTwoSidedExpMeasure_one (by linarith)]
    rcases eq_or_lt_of_le hp with rfl | hp1
    · rw [measureLpNorm_one_eq_one ht, measureLpNorm_one_eq_one h1_mem]
    · rcases eq_or_lt_of_le hp_le with rfl | hpp₀
      · exact measureLpNorm_le_at_phaseTransition ht
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · exact le_rfl
        · rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact (measureLpNorm_zero_lt_one_of_lt_phaseTransition ⟨hp1, hpp₀⟩).le
          · have hp₀_le : ∫ x, |x| ^ twoSidedExpPhaseTransition ∂normTwoSidedExpMeasure t ≤
                ∫ x, |x| ^ twoSidedExpPhaseTransition ∂normTwoSidedExpMeasure 1 := by
              have h := measureLpNorm_le_at_phaseTransition ht
              rw [measureLpNorm_of_ne_zero _ (by linarith [hp₀.1]),
                measureLpNorm_of_ne_zero _ (by linarith [hp₀.1])] at h
              have hpow := Real.rpow_le_rpow
                (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) _)
                h (by linarith [hp₀.1] : 0 ≤ twoSidedExpPhaseTransition)
              rwa [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _),
                ← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _),
                one_div_mul_cancel (by linarith [hp₀.1]), Real.rpow_one, Real.rpow_one] at hpow
            obtain ⟨q, hq_mem, hq_eq⟩ := exists_crossing_exp_one_eq_of_lt_four ⟨ht0, ht1⟩
              (by linarith [hp₀.1]) (by linarith [hp₀.2]) hp₀_le
            have hp_ne : p ∉ ({0, 1, q} : Set ℝ) := by
              simp only [mem_insert_iff, mem_singleton_iff, not_or]
              exact ⟨by linarith, hp1.ne', by linarith [hq_mem.1]⟩
            have hq_ge : twoSidedExpPhaseTransition ≤ q := hq_mem.1
            have hlt := (integral_abs_rpow_normTwoSidedExpMeasure_lt_of_one_sub ⟨ht0, ht1⟩
              (by linarith [hp₀.1]) (by linarith) hp_ne hq_eq).1
              (Or.inr ⟨hp1, by linarith⟩)
            exact (measureLpNorm_lt_of_integral_lt_of_pos (by linarith)
              (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) hlt).le
  · rw [twoSidedExpOptConst_eq_zero_norm hp_ge]
    rcases eq_or_lt_of_le hp_ge with rfl | hpp₀
    · rw [← measureLpNorm_one_eq_zero_at_phaseTransition]
      exact measureLpNorm_le_at_phaseTransition ht
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact le_rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · exact (measureLpNorm_one_lt_zero_of_phaseTransition_lt hpp₀).le
        · have hp₀_le : ∫ x, |x| ^ twoSidedExpPhaseTransition ∂normTwoSidedExpMeasure t ≤
              ∫ x, |x| ^ twoSidedExpPhaseTransition ∂normTwoSidedExpMeasure 0 := by
            have h := measureLpNorm_le_at_phaseTransition ht
            rw [measureLpNorm_one_eq_zero_at_phaseTransition,
              measureLpNorm_of_ne_zero _ (by linarith [hp₀.1]),
              measureLpNorm_of_ne_zero _ (by linarith [hp₀.1])] at h
            have hpow := Real.rpow_le_rpow
              (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) _)
              h (by linarith [hp₀.1] : 0 ≤ twoSidedExpPhaseTransition)
            rwa [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _),
              ← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _),
              one_div_mul_cancel (by linarith [hp₀.1]), Real.rpow_one, Real.rpow_one] at hpow
          have h2_lt : ∫ x, |x| ^ (2 : ℝ) ∂normTwoSidedExpMeasure 0 <
              ∫ x, |x| ^ (2 : ℝ) ∂normTwoSidedExpMeasure t :=
            integral_abs_rpow_le_of_measureLpNorm_lt (by norm_num : (0 : ℝ) < 2)
              (strictMonoOn_measureLpNorm_two h0_mem ht ht0)
          let φ₀ : ℝ → ℝ := fun q ↦
            ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t - ∫ x, |x| ^ q ∂normTwoSidedExpMeasure 0
          have hφ₀_cont : ContinuousOn φ₀ (Icc 2 twoSidedExpPhaseTransition) :=
            (continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp ht
              (by norm_num) (by linarith [hp₀.1])).sub
              (continuousOn_integral_abs_rpow_normTwoSidedExpMeasure_exp h0_mem
                (by norm_num) (by linarith [hp₀.1]))
          obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc' (by linarith [hp₀.1])
            hφ₀_cont ⟨sub_nonpos.mpr hp₀_le, sub_nonneg.mpr h2_lt.le⟩
          have hq_gt2 : 2 < q := lt_of_le_of_ne hq_mem.1 fun heq ↦ by
            rw [← heq] at hq_eq
            exact h2_lt.ne (sub_eq_zero.mp hq_eq).symm
          have hp_ne : p ∉ ({0, 1, q} : Set ℝ) := by
            simp only [mem_insert_iff, mem_singleton_iff, not_or]
            exact ⟨by linarith [hp₀.1], by linarith [hp₀.1], by linarith [hq_mem.2]⟩
          have hle := (integral_abs_rpow_normTwoSidedExpMeasure_le_of_sub_zero ⟨ht0, ht1⟩ hq_gt2
            (by linarith [hp₀.1]) hp_ne (sub_eq_zero.mp hq_eq)).2
            (Or.inr (by linarith [hq_mem.2]))
          rw [measureLpNorm_of_ne_zero _ (by linarith [hp₀.1]),
            measureLpNorm_of_ne_zero _ (by linarith [hp₀.1])]
          exact Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)
            hle (one_div_pos.mpr (by linarith [hp₀.1])).le

/-- Equivalence form of `\eqref{eq:E_t-p>1}`: for all `t ∈ [0, 1]` and `1 ≤ p`,
`‖bar E_t‖_p ≤ max ‖bar E_1‖_p ‖bar E_0‖_p`. -/
theorem measureLpNorm_le_max_one_zero {t p : ℝ} (ht : t ∈ Icc 0 1) (hp : 1 ≤ p) :
    measureLpNorm (normTwoSidedExpMeasure t) p ≤
      max (measureLpNorm (normTwoSidedExpMeasure 1) p)
        (measureLpNorm (normTwoSidedExpMeasure 0) p) := by
  have h := measureLpNorm_le_twoSidedExpOptConst ht hp
  rwa [twoSidedExpOptConst_def, ← measureLpNorm_normTwoSidedExpMeasure_one (by linarith)] at h

end ProbabilityTheory

end
