module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Generalized Incomplete Gamma and Fox's H-Functions

This module develops Chaudhry–Zubair's generalized incomplete Gamma function
`Complex.genIncompleteGamma`, Yilmaz–Alouini's generalized upper incomplete Fox's $H$-function
`Complex.upperIncompleteFoxH`, and Shi–Ma–Yang–Tam–Xia's generalized Fox's $H$-function
`Complex.generalizedFoxHY`, together with their Mellin–Barnes integral identities and
shifted-exponential product distribution formula.

## Main declarations

* `Complex.genIncompleteGamma`, `Complex.genIncompleteGamma_def`,
  `Complex.genIncompleteGamma_zero_one`, `Complex.genIncompleteGamma_one_right`,
  `Complex.integral_one_add_cpow_neg_expMeasure`
* `Complex.upperIncompleteFoxHKernel`, `Complex.upperIncompleteFoxH`,
  `Complex.upperIncompleteFoxHKernel_def`, `Complex.upperIncompleteFoxH_def`,
  `Complex.upperIncompleteFoxH_one_one`, `Complex.integral_Ioo_exp_neg_div_sub_mul_eq_foxH`
* `Complex.generalizedFoxHYKernel`, `Complex.generalizedFoxHY`,
  `Complex.generalizedFoxHYKernel_def`, `Complex.generalizedFoxHY_def`,
  `Complex.prob_prod_one_add_exp_lt_eq_foxHY`

## References

* Jiahui Feng, Zheng Shi, Guanghua Yang, Nikolaos I. Miridakis, Shaodan Ma, et al., *Outage
  Performance of Cross-Packet HARQ*, arXiv:2209.12785 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Complex

/-! ### Private complex power, vertical regularity, and measure helpers -/

private lemma ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = exp (w * Real.log x) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le, mul_comm]

private lemma inv_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x⁻¹ : ℝ) : ℂ) ^ w = (x : ℂ) ^ (-w) := by
  rw [ofReal_cpow_of_pos (inv_pos.mpr hx), ofReal_cpow_of_pos hx, Real.log_inv]
  congr 1; push_cast; ring

private lemma div_ofReal_cpow_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℂ) :
    ((x / y : ℝ) : ℂ) ^ w = (x : ℂ) ^ w * (y : ℂ) ^ (-w) := by
  rw [div_eq_mul_inv, ofReal_mul, ofReal_mul_cpow hx.le, inv_ofReal_cpow_of_pos hy]

private lemma prod_ofReal_cpow_of_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (w : ℂ) :
    ((∏ i ∈ s, f i : ℝ) : ℂ) ^ w = ∏ i ∈ s, (f i : ℂ) ^ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, 0 < f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ofReal_mul,
      ofReal_mul_cpow (hf i (Finset.mem_insert_self i s)).le, ih hfs]

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      ((hf0 i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private lemma continuous_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun u : ℝ ↦ ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    have h1 : (fun u : ℝ ↦ ∏ j ∈ insert i s, f j u) = fun u : ℝ ↦ f i u * ∏ j ∈ s, f j u :=
      funext fun u ↦ Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_exp_neg_ofReal (x : ℝ) : ‖exp (-x)‖ = Real.exp (-x) := by
  rw [← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma ofReal_integral_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    ((∫ a, f a ∂μ : ℝ) : ℂ) = ∫ a, (f a : ℂ) ∂μ := (_root_.integral_ofReal (𝕜 := ℂ)).symm

private lemma continuous_Gamma_vertical {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ Gamma (c + t * I)) := by
  rw [continuous_iff_continuousAt]; intro t
  refine (differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hre : c = -m := by simpa using congrArg re hm
  linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]

private lemma continuous_ofReal_cpow_vertical {x : ℝ} (hx : 0 < x) (a : ℂ) :
    Continuous (fun t : ℝ ↦ (x : ℂ) ^ (a + t * I)) := by
  have h : (fun t : ℝ ↦ (x : ℂ) ^ (a + t * I)) = fun t : ℝ ↦ exp ((a + t * I) * Real.log x) :=
    funext fun t ↦ ofReal_cpow_of_pos hx _
  rw [h]; fun_prop

private lemma integrable_norm_Gamma_vertical {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ ‖Gamma (c + t * I)‖) volume :=
  (verticalIntegrable_Gamma fun n _ ↦ by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]).norm

private lemma re_add_mul_I_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c + t * I : ℂ) ≠ 0 := by
  intro h; have : (c + t * I : ℂ).re = 0 := by rw [h, zero_re]
  simp at this; linarith

private lemma sqrt_one_add_sq_le_of_ge_one (a t : ℝ) (ht : 1 ≤ |t|) :
    Real.sqrt (1 + t ^ 2) ≤ Real.sqrt 2 * ‖(a + t * I : ℂ)‖ := by
  have hnsq : ‖(a + t * I : ℂ)‖ ^ 2 = a ^ 2 + t ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have ht1 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
  have hpos : 0 < ‖(a + t * I : ℂ)‖ := norm_pos_iff.mpr fun h ↦ by
    have him : t = 0 := by simpa using congrArg im h
    rw [him, abs_zero] at ht; linarith
  calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt (2 * ‖(a + t * I : ℂ)‖ ^ 2) :=
        Real.sqrt_le_sqrt (by rw [hnsq]; nlinarith [sq_nonneg a])
    _ = Real.sqrt 2 * ‖(a + t * I : ℂ)‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hpos.le]

private lemma norm_add_mul_I_inv_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(a + t * I : ℂ)‖⁻¹ ≤ max (1 / a) 1 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcs_pos : 0 < ‖(a + t * I : ℂ)‖ := norm_pos_iff.mpr (re_add_mul_I_ne_zero ha t)
  rw [le_div_iff₀ hsqrt_pos]
  rcases lt_or_ge |t| 1 with ht | ht
  · have h1 : ‖(a + t * I : ℂ)‖⁻¹ ≤ 1 / a := by
      rw [one_div, inv_le_inv₀ hcs_pos ha]; simpa using Complex.re_le_norm (a + t * I)
    exact (mul_le_mul h1 (Real.sqrt_le_sqrt (by nlinarith [sq_abs t, abs_nonneg t, ht]))
      hsqrt_pos.le (by positivity)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _))
  · refine (mul_le_mul_of_nonneg_left (sqrt_one_add_sq_le_of_ge_one a t ht)
      (inv_nonneg.mpr hcs_pos.le)).trans ?_
    rw [mul_left_comm, inv_mul_cancel₀ hcs_pos.ne', mul_one]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_right _ _)

private lemma ae_pos_pi_expMeasure {K : ℕ} (lam : Fin K → ℝ) (hlam : ∀ k, 0 < lam k) :
    ∀ᵐ u ∂(Measure.pi fun k ↦ ProbabilityTheory.expMeasure (lam k)), ∀ k : Fin K, 0 < u k := by
  have _ (k : Fin K) := ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam k)
  rw [ae_all_iff]
  exact fun k ↦
    ((measurePreserving_eval (fun k ↦ ProbabilityTheory.expMeasure (lam k)) k).hasLaw.ae_iff
      measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_expMeasure (lam k))

private lemma integral_ite_lt_eq_measureReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Measurable f) (y : ℝ) :
    (∫ a : α, (if f a < y then (1 : ℝ) else 0) ∂μ) = μ.real {a | f a < y} := by
  have h : (fun a : α ↦ if f a < y then (1 : ℝ) else 0) = {a | f a < y}.indicator 1 := by
    ext a; by_cases ha : f a < y <;> simp [ha]
  rw [h, integral_indicator_one (measurableSet_lt hf measurable_const)]

private lemma integral_ite_lt_complex_eq_measureReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Measurable f) (y : ℝ) :
    (∫ a : α, (if f a < y then (1 : ℂ) else 0) ∂μ) = (μ.real {a | f a < y} : ℂ) := by
  have h : (fun a : α ↦ if f a < y then (1 : ℂ) else 0) =
      fun a : α ↦ ((if f a < y then (1 : ℝ) else 0 : ℝ) : ℂ) := by ext a; split_ifs <;> simp
  rw [h, ← ofReal_integral_eq, integral_ite_lt_eq_measureReal μ f hf y]

/-! ### Private complex upper incomplete Gamma helpers -/

private noncomputable def upperGamma (a : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (max x 0), (t : ℂ) ^ (a - 1) * exp (-t)

private lemma upperGamma_def (a : ℂ) (x : ℝ) :
    upperGamma a x = ∫ t in Ioi (max x 0), (t : ℂ) ^ (a - 1) * exp (-t) := by rfl

private lemma upperGamma_add_one_eq (s : ℂ) (X : ℝ) :
    (∫ u in Ioi (max X 0), (u : ℂ) ^ s * exp (-u)) = upperGamma (s + 1) X := by
  rw [upperGamma_def]
  simp only [add_sub_cancel_right]

private lemma integrableOn_cpow_mul_exp_neg_Ioi {x : ℝ} (hx : 0 < x) (a : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * exp (-t)) (Ioi x) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := a.re) hx).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact ((continuousAt_cpow_const (ofReal_mem_slitPlane.2 (hx.trans ht))).comp
      continuous_ofReal.continuousAt |>.mul (by fun_prop)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hx.trans ht), sub_re, one_re, norm_exp_neg_ofReal]

private lemma upperGamma_eq_integral {a : ℂ} {x : ℝ} (hx : 0 ≤ x) :
    upperGamma a x = ∫ t in Ioi x, (t : ℂ) ^ (a - 1) * exp (-t) := by
  rw [upperGamma_def, max_eq_left hx]

private lemma upperGamma_zero_right {a : ℂ} (ha : 0 < a.re) :
    upperGamma a 0 = Gamma a := by
  rw [upperGamma_eq_integral le_rfl, Gamma_eq_integral ha, GammaIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [mul_comm, ← ofReal_neg, ← ofReal_exp]

private lemma integral_Ioo_cpow_mul_exp_neg {A B lam : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hlam : 0 < lam) (s : ℂ) :
    (∫ z in A..B, (z : ℂ) ^ s * exp (-(lam * z))) =
      (lam : ℂ) ^ (-(s + 1)) *
        (upperGamma (s + 1) (lam * A) - upperGamma (s + 1) (lam * B)) := by
  have h1 : ∫ z in A..B, (z : ℂ) ^ s * exp (-(lam * z)) =
      ∫ z in A..B, (lam : ℂ) ^ (-s) * (((lam * z : ℝ) : ℂ) ^ s * exp (-((lam * z : ℝ) : ℂ))) := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [ofReal_mul, ofReal_mul_cpow hlam.le, ← mul_assoc, ← mul_assoc,
      ← cpow_add _ _ (ofReal_ne_zero.mpr hlam.ne'), neg_add_cancel, cpow_zero, one_mul]
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ (t : ℂ) ^ s * exp (-t)) hlam.ne',
    real_smul, ← mul_assoc, ofReal_inv, ← cpow_neg_one (lam : ℂ),
    ← cpow_add _ _ (ofReal_ne_zero.mpr hlam.ne'), show -s + -1 = -(s + 1) by ring]
  congr 1
  have hlamA : 0 < lam * A := mul_pos hlam hA
  have hlamAB : lam * A ≤ lam * B := mul_le_mul_of_nonneg_left hAB hlam.le
  have hint := integrableOn_cpow_mul_exp_neg_Ioi hlamA (s + 1)
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hlamAB))
  rw [Ioc_union_Ioi_eq_Ioi hlamAB] at hu
  rw [upperGamma_eq_integral hlamA.le,
    upperGamma_eq_integral (hlamA.le.trans hlamAB),
    intervalIntegral.integral_of_le hlamAB]
  simp only [add_sub_cancel_right] at hu ⊢; exact eq_sub_of_add_eq hu.symm

/-! ### Generalized incomplete Gamma function -/

/-- Chaudhry–Zubair's generalized incomplete Gamma function `Γ(a, x; φ)`. -/
noncomputable def genIncompleteGamma (a : ℂ) (x : ℝ) (φ : ℂ) : ℂ :=
  if x = 0 then
    if φ = 1 then Gamma a
    else (Gamma φ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a + φ - 2) * exp (-t)
  else
    (exp ((max x 0 : ℝ) : ℂ) / Gamma φ) *
      ∫ t in Ioi (max x 0), (t : ℂ) ^ (a - 1) * ((t - max x 0 : ℝ) : ℂ) ^ (φ - 1) * exp (-t)

/-- Unfolding lemma for `Complex.genIncompleteGamma`. -/
theorem genIncompleteGamma_def (a : ℂ) (x : ℝ) (φ : ℂ) :
    genIncompleteGamma a x φ =
      if x = 0 then
        if φ = 1 then Gamma a
        else (Gamma φ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a + φ - 2) * exp (-t)
      else
        (exp ((max x 0 : ℝ) : ℂ) / Gamma φ) *
          ∫ t in Ioi (max x 0),
            (t : ℂ) ^ (a - 1) * ((t - max x 0 : ℝ) : ℂ) ^ (φ - 1) * exp (-t) := by rfl

/-- At `x = 0` and `φ = 1`, `genIncompleteGamma a 0 1 = Complex.Gamma a`. -/
@[simp]
theorem genIncompleteGamma_zero_one (a : ℂ) : genIncompleteGamma a 0 1 = Gamma a := by
  simp [genIncompleteGamma]

/-- For `0 < x` and `φ = 1`,
`genIncompleteGamma a x 1 = Complex.exp x * ∫ t in Set.Ioi x, (t : ℂ) ^ (a - 1) * Complex.exp (-t)`.
-/
theorem genIncompleteGamma_one_right (a : ℂ) {x : ℝ} (hx : 0 < x) :
    genIncompleteGamma a x 1 = exp x * ∫ t in Ioi x, (t : ℂ) ^ (a - 1) * exp (-t) := by
  rw [genIncompleteGamma_def, ite_eq_right hx.ne', max_eq_left hx.le, Gamma_one, div_one]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [sub_self, cpow_zero, mul_one]

/-- Shifted-exponential complex moment identity: for `0 < lam` and every `s : ℂ`,
`∫ x : ℝ, ((1 + x : ℝ) : ℂ) ^ (-s) ∂(ProbabilityTheory.expMeasure lam) =`
`(lam : ℂ) ^ s * genIncompleteGamma (1 - s) lam 1`. -/
theorem integral_one_add_cpow_neg_expMeasure {lam : ℝ} (hlam : 0 < lam) (s : ℂ) :
    (∫ x : ℝ, ((1 + x : ℝ) : ℂ) ^ (-s) ∂(ProbabilityTheory.expMeasure lam)) =
      (lam : ℂ) ^ s * genIncompleteGamma (1 - s) lam 1 := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  let F : ℝ → ℂ := fun u ↦ (lam : ℂ) * (u : ℂ) ^ (-s) * exp (-(lam * (u - 1)))
  have hshift : ∫ x in Ioi (0 : ℝ),
      (lam * Real.exp (-(lam * x))) • ((1 + x : ℝ) : ℂ) ^ (-s) = ∫ u in Ioi (1 : ℝ), F u := by
    have hcongr : ∫ x in Ioi (0 : ℝ),
        (lam * Real.exp (-(lam * x))) • ((1 + x : ℝ) : ℂ) ^ (-s) =
        ∫ x in Ioi (0 : ℝ), F (x + 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp [F]
        rw [ofReal_mul, ofReal_exp, ofReal_neg, ofReal_mul, add_comm 1 x, ofReal_add, ofReal_one,
          add_sub_cancel_right, mul_right_comm]
    rw [hcongr, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hind : (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ F (x + 1)) =
        fun x : ℝ ↦ (Ioi (1 : ℝ)).indicator F (x + 1) := by
      ext x; by_cases hx : (0 : ℝ) < x
      · rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 (by linarith))]
      · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
          indicator_of_notMem (show x + 1 ∉ Ioi (1 : ℝ) from by simp [hx])]
    rw [hind, integral_add_right_eq_self ((Ioi (1 : ℝ)).indicator F) 1]
  have hF : ∫ u in Ioi (1 : ℝ), F u =
      ∫ u in Ioi (1 : ℝ), ((lam : ℂ) * (lam : ℂ) ^ s * exp lam) *
        (((lam * u : ℝ) : ℂ) ^ (-s) * exp (-((lam * u : ℝ) : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hcp : (lam : ℂ) ^ s * ((lam * u : ℝ) : ℂ) ^ (-s) = (u : ℂ) ^ (-s) := by
      rw [ofReal_mul, ofReal_mul_cpow hlam.le, ← mul_assoc,
        ← cpow_add _ _ (ofReal_ne_zero.mpr hlam.ne'), add_neg_cancel, cpow_zero, one_mul]
    have hexp : exp lam * exp (-((lam * u : ℝ) : ℂ)) = exp (-(lam * (u - 1))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp [F]; rw [← hcp, ← hexp]; ring
  rw [hshift, hF, integral_const_mul,
    integral_comp_mul_left_Ioi (fun t : ℝ ↦ (t : ℂ) ^ (-s) * exp (-t)) 1 hlam,
    mul_one, real_smul, genIncompleteGamma_one_right (1 - s) hlam]
  have hcancel : (lam : ℂ) * (lam : ℂ) ^ s * exp lam * ((lam⁻¹ : ℝ) : ℂ) =
      (lam : ℂ) ^ s * exp lam := by
    rw [mul_right_comm ((lam : ℂ) * (lam : ℂ) ^ s) (exp lam) ((lam⁻¹ : ℝ) : ℂ),
      mul_assoc (lam : ℂ) ((lam : ℂ) ^ s),
      mul_comm ((lam : ℂ) ^ s) ((lam⁻¹ : ℝ) : ℂ), ← mul_assoc (lam : ℂ),
      ← ofReal_mul, mul_inv_cancel₀ hlam.ne', ofReal_one, one_mul]
  rw [← mul_assoc, hcancel, mul_assoc]
  congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [sub_sub_cancel_left]

/-! ### Yilmaz–Alouini generalized upper incomplete Fox's H-function -/

/-- Integrand kernel of Yilmaz–Alouini's generalized upper incomplete Fox's $H$-function. -/
noncomputable def upperIncompleteFoxHKernel {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ × ℝ) (b : Fin q → ℂ × ℝ × ℝ) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
      ∫ t in Ioi (max (b j).2.2 0),
        (t : ℂ) ^ (((b j).1 + ((b j).2.1 : ℂ) * s) - 1) * exp (-t)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n),
      ∫ t in Ioi (max (a j).2.2 0),
        (t : ℂ) ^ ((1 - (a j).1 - ((a j).2.1 : ℂ) * s) - 1) * exp (-t))) /
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
      ∫ t in Ioi (max (b j).2.2 0),
        (t : ℂ) ^ ((1 - (b j).1 - ((b j).2.1 : ℂ) * s) - 1) * exp (-t)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ)),
      ∫ t in Ioi (max (a j).2.2 0),
        (t : ℂ) ^ (((a j).1 + ((a j).2.1 : ℂ) * s) - 1) * exp (-t)))

/-- Unfolding lemma for `Complex.upperIncompleteFoxHKernel`. -/
theorem upperIncompleteFoxHKernel_def {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ × ℝ) (b : Fin q → ℂ × ℝ × ℝ) (s : ℂ) :
    upperIncompleteFoxHKernel m n a b s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
          ∫ t in Ioi (max (b j).2.2 0),
            (t : ℂ) ^ (((b j).1 + ((b j).2.1 : ℂ) * s) - 1) * exp (-t)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n),
          ∫ t in Ioi (max (a j).2.2 0),
            (t : ℂ) ^ ((1 - (a j).1 - ((a j).2.1 : ℂ) * s) - 1) * exp (-t))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
          ∫ t in Ioi (max (b j).2.2 0),
            (t : ℂ) ^ ((1 - (b j).1 - ((b j).2.1 : ℂ) * s) - 1) * exp (-t)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ)),
          ∫ t in Ioi (max (a j).2.2 0),
            (t : ℂ) ^ (((a j).1 + ((a j).2.1 : ℂ) * s) - 1) * exp (-t))) := by rfl

/-- Yilmaz–Alouini's generalized upper incomplete Fox's $H$-function evaluated along the vertical
contour $\mathrm{Re}(s) = c$. -/
noncomputable def upperIncompleteFoxH {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ × ℝ) (b : Fin q → ℂ × ℝ × ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t : ℝ, upperIncompleteFoxHKernel m n a b (c + t * I) * z ^ (-(c + t * I))

/-- Unfolding lemma for `Complex.upperIncompleteFoxH`. -/
theorem upperIncompleteFoxH_def {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ × ℝ) (b : Fin q → ℂ × ℝ × ℝ) (c : ℝ) (z : ℂ) :
    upperIncompleteFoxH m n a b c z =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, upperIncompleteFoxHKernel m n a b (c + t * I) * z ^ (-(c + t * I)) := by rfl

/-- Specialization of `Complex.upperIncompleteFoxH` at `(m, n, p, q) = (1, 1, 1, 1)` for
`a = ![((0 : ℂ), (-1 : ℝ), A)]` and `b = ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]`. -/
theorem upperIncompleteFoxH_one_one (A : ℝ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    upperIncompleteFoxH 1 1
        ![((0 : ℂ), (-1 : ℝ), A)] ![((0 : ℂ), (1 : ℝ), (0 : ℝ))] c z =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, Gamma (c + t * I) *
          (∫ u in Ioi (max A 0), (u : ℂ) ^ (c + t * I) * exp (-u)) *
          z ^ (-(c + t * I)) := by
  rw [upperIncompleteFoxH_def]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  have hlt1 : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 1) = {0} := by decide
  have hge1 : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ (j : ℕ)) = ∅ := by decide
  rw [upperIncompleteFoxHKernel_def, hlt1, hge1, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_empty, Finset.prod_empty, mul_one, div_one]
  simp only [Matrix.cons_val_zero, zero_add, ofReal_one, one_mul, sub_zero, ofReal_neg,
    neg_mul, sub_neg_eq_add, add_sub_cancel_left]
  have h1 : (∫ u in Ioi (max (0 : ℝ) 0), (u : ℂ) ^ (c + t * I - 1) * exp (-u)) =
      Gamma (c + t * I) := by
    rw [← upperGamma_def, upperGamma_zero_right (by simpa using hc)]
  rw [h1]

private lemma continuous_upperGamma_vertical (a : ℂ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun t : ℝ ↦ upperGamma (a + t * I) x) := by
  rw [continuous_iff_continuousAt]; intro t₀
  simp_rw [upperGamma_eq_integral hx.le]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r : ℝ ↦ r ^ (a.re - 1) * Real.exp (-r))
    (Eventually.of_forall fun t ↦ ContinuousOn.aestronglyMeasurable (fun r hr ↦
      ((continuousAt_cpow_const (ofReal_mem_slitPlane.2 (hx.trans hr))).comp
        continuous_ofReal.continuousAt |>.mul (by fun_prop)).continuousWithinAt)
      measurableSet_Ioi)
    (Eventually.of_forall fun t ↦ ?_) (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := a.re) hx) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : x < r)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hx.trans hr), norm_exp_neg_ofReal]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : x < r)
    have hrew : ∀ t : ℝ, (r : ℂ) ^ (a + t * I - 1) * exp (-r) =
        exp ((a + t * I - 1) * Real.log r) * exp (-r) :=
      fun t ↦ by rw [ofReal_cpow_of_pos (hx.trans hr)]
    simp_rw [hrew]; exact Continuous.continuousAt (by fun_prop)

private lemma norm_upperGamma_le (b : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖upperGamma b x‖ ≤ Real.upperIncompleteGamma b.re x := by
  rw [upperGamma_eq_integral hx.le, Real.upperIncompleteGamma_eq_integral hx.le]
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hx.trans hr), sub_re, one_re, norm_exp_neg_ofReal]

private lemma integrable_foxH_branch {c lam₁ lam₂ X : ℝ}
    (hc : 0 < c) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hX : 0 < X) :
    Integrable (fun t : ℝ ↦ (lam₂ : ℂ)⁻¹ * (Gamma (c + t * I) *
      upperGamma ((c + t * I) + 1) (lam₂ * X) *
      ((lam₁ * lam₂ : ℝ) : ℂ) ^ (-(c + t * I)))) := by
  have hlamX : 0 < lam₂ * X := mul_pos hlam₂ hX
  have hlam12 : 0 < lam₁ * lam₂ := mul_pos hlam₁ hlam₂
  let K : ℝ := lam₂⁻¹ * Real.upperIncompleteGamma (c + 1) (lam₂ * X) * (lam₁ * lam₂) ^ (-c)
  refine ((integrable_norm_Gamma_vertical hc).const_mul K).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have huig : ContinuousAt
        (fun u : ℝ ↦ upperGamma ((c + u * I) + 1) (lam₂ * X)) t := by
      rw [show (fun u : ℝ ↦ upperGamma ((c + u * I) + 1) (lam₂ * X)) =
          fun u : ℝ ↦ upperGamma ((c + 1 : ℂ) + u * I) (lam₂ * X) from
        funext fun u ↦ by congr 1; ring]
      exact (continuous_upperGamma_vertical (c + 1) hlamX).continuousAt
    have hw : ContinuousAt (fun u : ℝ ↦ ((lam₁ * lam₂ : ℝ) : ℂ) ^ (-(c + u * I))) t := by
      rw [show (fun u : ℝ ↦ ((lam₁ * lam₂ : ℝ) : ℂ) ^ (-(c + u * I))) =
          fun u : ℝ ↦ exp (-(c + u * I) * Real.log (lam₁ * lam₂)) from
        funext fun u ↦ ofReal_cpow_of_pos hlam12 _]
      fun_prop
    exact continuousAt_const.mul (((continuous_Gamma_vertical hc).continuousAt.mul huig).mul hw)
  · refine Eventually.of_forall fun t ↦ ?_
    have huig : ‖upperGamma ((c + t * I) + 1) (lam₂ * X)‖ ≤
        Real.upperIncompleteGamma (c + 1) (lam₂ * X) := by
      simpa using norm_upperGamma_le ((c + t * I) + 1) hlamX
    have hwnorm : ‖((lam₁ * lam₂ : ℝ) : ℂ) ^ (-(c + t * I))‖ = (lam₁ * lam₂) ^ (-c) := by
      rw [norm_cpow_eq_rpow_re_of_pos hlam12]; simp
    simp only [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hlam₂.le, hwnorm]
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left huig (norm_nonneg (Gamma (c + t * I))))
      (Real.rpow_nonneg hlam12.le (-c))) (inv_nonneg.mpr hlam₂.le)
    refine hle.trans_eq ?_; dsimp [K]; ring

/-- Mellin–Barnes representation of shifted reciprocal-linear exponential integrals:
for `0 < A`, `A ≤ B`, `0 < lam₁`, `0 < lam₂`, and `0 < c`,
`((∫ z in A..B, Real.exp (-(lam₁ / z) - lam₂ * z) : ℝ) : ℂ) =`
`(lam₂ : ℂ)⁻¹ * (upperIncompleteFoxH 1 1 ![((0 : ℂ), (-1 : ℝ), lam₂ * A)] ... -`
`upperIncompleteFoxH 1 1 ![((0 : ℂ), (-1 : ℝ), lam₂ * B)] ...)`. -/
theorem integral_Ioo_exp_neg_div_sub_mul_eq_foxH {A B lam₁ lam₂ c : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hc : 0 < c) :
    ((∫ z in A..B, Real.exp (-(lam₁ / z) - lam₂ * z) : ℝ) : ℂ) =
      (lam₂ : ℂ)⁻¹ *
        (upperIncompleteFoxH 1 1
          ![((0 : ℂ), (-1 : ℝ), lam₂ * A)] ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
          c ((lam₁ * lam₂ : ℝ) : ℂ) -
         upperIncompleteFoxH 1 1
          ![((0 : ℂ), (-1 : ℝ), lam₂ * B)] ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
          c ((lam₁ * lam₂ : ℝ) : ℂ)) := by
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hlam12 : 0 < lam₁ * lam₂ := mul_pos hlam₁ hlam₂
  let w : ℂ := ((lam₁ * lam₂ : ℝ) : ℂ)
  let F : ℝ × ℝ → ℂ := fun p ↦
    Gamma (c + p.2 * I) * (p.1 : ℂ) ^ (c + p.2 * I) * exp (-(lam₂ * p.1)) *
      (lam₂ : ℂ) ^ (c + p.2 * I) * w ^ (-(c + p.2 * I))
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioc A B)).prod volume) := by
    have hF_cont : ContinuousOn F ((Ioc A B) ×ˢ univ) := by
      intro p hp
      have hz : 0 < p.1 := hA.trans hp.1.1
      have hpow : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (c + q.2 * I)) p := by
        have hnhds : Ioi (0 : ℝ) ∈ 𝓝 p.1 := Metric.mem_nhds_iff.mpr ⟨p.1, hz, fun y hy ↦ by
          have hdist : |y - p.1| < p.1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
          have h1 := add_lt_add_left (abs_lt.mp hdist).1 p.1
          rw [neg_add_cancel, sub_add_cancel] at h1; exact h1⟩
        have h_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
            (q.1 : ℂ) ^ (c + q.2 * I) = exp ((c + q.2 * I) * Real.log q.1) :=
          ((continuousAt_fst : ContinuousAt (Prod.fst : (ℝ × ℝ) → ℝ) p).eventually hnhds).mono
            fun q hq ↦ ofReal_cpow_of_pos hq _
        refine ContinuousAt.congr ?_ (EventuallyEq.symm h_eq)
        fun_prop (disch := exact hz.ne')
      have hfst : ContinuousAt (Prod.fst : (ℝ × ℝ) → ℝ) p := continuousAt_fst
      have hsnd : ContinuousAt (Prod.snd : (ℝ × ℝ) → ℝ) p := continuousAt_snd
      have hΓ : ContinuousAt (fun q : ℝ × ℝ ↦ Gamma (c + q.2 * I)) p :=
        (continuous_Gamma_vertical hc).continuousAt.comp hsnd
      have hexp : ContinuousAt (fun q : ℝ × ℝ ↦ exp (-(lam₂ * q.1))) p := by
        convert (continuous_ofReal.continuousAt.comp hfst |>.const_mul (-(lam₂ : ℂ))).cexp using 2
        simp only [Function.comp_apply, neg_mul]
      have hlam₂_cp : ContinuousAt (fun q : ℝ × ℝ ↦ (lam₂ : ℂ) ^ (c + q.2 * I)) p :=
        (continuous_ofReal_cpow_vertical hlam₂ c).continuousAt.comp hsnd
      have hw_cp : ContinuousAt (fun q : ℝ × ℝ ↦ w ^ (-(c + q.2 * I))) p := by
        convert (continuous_ofReal_cpow_vertical hlam12 (-c)).continuousAt.comp hsnd.neg using 2
        dsimp [w]; simp only [ofReal_neg, neg_add_rev, neg_mul, add_comm]
      exact ((((hΓ.mul hpow).mul hexp).mul hlam₂_cp).mul hw_cp).continuousWithinAt
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict, Measure.restrict_univ]
    exact hF_cont.aestronglyMeasurable
      ((measurableSet_Ioc : MeasurableSet (Ioc A B)).prod MeasurableSet.univ)
  have hF_int : Integrable F ((volume.restrict (Ioc A B)).prod volume) := by
    let C : ℝ := B ^ c * lam₂ ^ c * (lam₁ * lam₂) ^ (-c)
    refine ((integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
      ((integrable_norm_Gamma_vertical hc).const_mul C)).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    have hz : 0 < p.1 := hA.trans hp.1
    have hnormF : ‖F p‖ = ‖Gamma (c + p.2 * I)‖ * p.1 ^ c * ‖exp (-(lam₂ * p.1))‖ *
        lam₂ ^ c * (lam₁ * lam₂) ^ (-c) := by
      dsimp [F, w]
      simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos hz, norm_cpow_eq_rpow_re_of_pos hlam₂,
        norm_cpow_eq_rpow_re_of_pos hlam12, add_re, ofReal_re, ofReal_im, mul_re, I_re, mul_zero,
        I_im, mul_one, sub_zero, add_zero, neg_re]
    have h1 : p.1 ^ c ≤ B ^ c := Real.rpow_le_rpow hz.le hp.2 hc.le
    have h2 : ‖exp (-(lam₂ * p.1))‖ ≤ 1 := by
      rw [← ofReal_mul, norm_exp_neg_ofReal]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hlam₂ hz).le)
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg (Gamma (c + p.2 * I))))
        h2 (norm_nonneg _)
        (mul_nonneg (norm_nonneg (Gamma (c + p.2 * I))) (Real.rpow_nonneg (hA.trans_le hAB).le c)))
        (Real.rpow_nonneg hlam₂.le c))
      (Real.rpow_nonneg hlam12.le (-c))
    rw [one_mul, hnormF]; refine hle.trans_eq ?_; dsimp [C]; ring
  have hLHS : (2 * Real.pi : ℂ) * ((∫ z in A..B, Real.exp (-(lam₁ / z) - lam₂ * z) : ℝ) : ℂ) =
      ∫ z in Ioc A B, ∫ t : ℝ, F (z, t) := by
    rw [intervalIntegral.integral_of_le hAB, ofReal_integral_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    have hz_pos : 0 < z := hA.trans hz.1
    have hsplit : (2 * Real.pi : ℂ) * ((Real.exp (-(lam₁ / z) - lam₂ * z) : ℝ) : ℂ) =
        (2 * Real.pi * Real.exp (-(lam₁ / z))) * exp (-(lam₂ * z)) := by
      simp only [sub_eq_add_neg, Real.exp_add, ofReal_mul, ofReal_exp, ofReal_neg]; ring
    rw [hsplit, ← integral_cpow_neg_mul_Gamma hc (div_pos hlam₁ hz_pos), ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hpow : ((lam₁ / z : ℝ) : ℂ) ^ (-(c + t * I)) =
        (z : ℂ) ^ (c + t * I) * (lam₂ : ℂ) ^ (c + t * I) *
          ((lam₁ * lam₂ : ℝ) : ℂ) ^ (-(c + t * I)) := by
      rw [← inv_ofReal_cpow_of_pos (div_pos hlam₁ hz_pos), inv_div,
        ← inv_ofReal_cpow_of_pos hlam12,
        show z / lam₁ = z * lam₂ * (lam₁ * lam₂)⁻¹ by field_simp [hlam₁.ne', hlam₂.ne'],
        ofReal_mul, ofReal_mul_cpow (mul_pos hz_pos hlam₂).le,
        ofReal_mul, ofReal_mul_cpow hz_pos.le]
    dsimp [F, w]; rw [hpow]; ring
  have hinner : ∀ t : ℝ, (∫ z in Ioc A B, F (z, t)) =
      (lam₂ : ℂ)⁻¹ * (Gamma (c + t * I) *
        upperGamma ((c + t * I) + 1) (lam₂ * A) * w ^ (-(c + t * I))) -
      (lam₂ : ℂ)⁻¹ * (Gamma (c + t * I) *
        upperGamma ((c + t * I) + 1) (lam₂ * B) * w ^ (-(c + t * I))) := by
    intro t; set s : ℂ := c + t * I
    have hcongr : ∫ z in Ioc A B, F (z, t) =
        ∫ z in Ioc A B, (Gamma s * (lam₂ : ℂ) ^ s * w ^ (-s)) *
          ((z : ℂ) ^ s * exp (-(lam₂ * z))) :=
      setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by dsimp [F, s]; ring
    rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hAB,
      integral_Ioo_cpow_mul_exp_neg hA hAB hlam₂ s,
      ← mul_assoc (Gamma s * (lam₂ : ℂ) ^ s * w ^ (-s)),
      mul_right_comm (Gamma s) ((lam₂ : ℂ) ^ s) (w ^ (-s)), mul_assoc (Gamma s * w ^ (-s)),
      ← cpow_add _ _ (ofReal_ne_zero.mpr hlam₂.ne'),
      show s + -(s + 1) = (-1 : ℂ) by ring, cpow_neg_one]; ring
  have hint_sub : (∫ t : ℝ, ∫ z in Ioc A B, F (z, t)) =
      (lam₂ : ℂ)⁻¹ *
        ((∫ t : ℝ, Gamma (c + t * I) *
          upperGamma ((c + t * I) + 1) (lam₂ * A) * w ^ (-(c + t * I))) -
         (∫ t : ℝ, Gamma (c + t * I) *
          upperGamma ((c + t * I) + 1) (lam₂ * B) * w ^ (-(c + t * I)))) := by
    simp_rw [hinner]
    rw [integral_sub (integrable_foxH_branch hc hlam₁ hlam₂ hA)
      (integrable_foxH_branch hc hlam₁ hlam₂ (hA.trans_le hAB)),
      integral_const_mul, integral_const_mul, mul_sub]
  rw [upperIncompleteFoxH_one_one (lam₂ * A) hc ((lam₁ * lam₂ : ℝ) : ℂ),
    upperIncompleteFoxH_one_one (lam₂ * B) hc ((lam₁ * lam₂ : ℝ) : ℂ)]
  simp only [upperGamma_add_one_eq]
  have hcomb := hLHS.trans ((integral_integral_swap hF_int).trans hint_sub)
  calc ((∫ z in A..B, Real.exp (-(lam₁ / z) - lam₂ * z) : ℝ) : ℂ)
      = (1 / (2 * Real.pi : ℂ)) *
          ((2 * Real.pi : ℂ) * ((∫ z in A..B, Real.exp (-(lam₁ / z) - lam₂ * z) : ℝ) : ℂ)) := by
        rw [← mul_assoc, one_div_mul_cancel h2π, one_mul]
    _ = _ := by rw [hcomb]; ring

/-! ### Shi–Ma–Yang–Tam–Xia generalized Fox's H-function -/

/-- Integrand kernel of Shi–Ma–Yang–Tam–Xia's generalized Fox's $H$-function. -/
noncomputable def generalizedFoxHYKernel {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ × ℝ × ℂ) (b : Fin q → ℂ × ℝ × ℝ × ℂ) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
      genIncompleteGamma ((b j).1 + ((b j).2.1 : ℂ) * s) (b j).2.2.1 (b j).2.2.2) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n),
      genIncompleteGamma (1 - (a j).1 - ((a j).2.1 : ℂ) * s) (a j).2.2.1 (a j).2.2.2)) /
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
      genIncompleteGamma (1 - (b j).1 - ((b j).2.1 : ℂ) * s) (b j).2.2.1 (b j).2.2.2) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ)),
      genIncompleteGamma ((a j).1 + ((a j).2.1 : ℂ) * s) (a j).2.2.1 (a j).2.2.2))

/-- Unfolding lemma for `Complex.generalizedFoxHYKernel`. -/
theorem generalizedFoxHYKernel_def {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ × ℝ × ℂ) (b : Fin q → ℂ × ℝ × ℝ × ℂ) (s : ℂ) :
    generalizedFoxHYKernel m n a b s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
          genIncompleteGamma ((b j).1 + ((b j).2.1 : ℂ) * s) (b j).2.2.1 (b j).2.2.2) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n),
          genIncompleteGamma (1 - (a j).1 - ((a j).2.1 : ℂ) * s) (a j).2.2.1 (a j).2.2.2)) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
          genIncompleteGamma (1 - (b j).1 - ((b j).2.1 : ℂ) * s) (b j).2.2.1 (b j).2.2.2) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ)),
          genIncompleteGamma ((a j).1 + ((a j).2.1 : ℂ) * s) (a j).2.2.1 (a j).2.2.2)) := by rfl

/-- Shi–Ma–Yang–Tam–Xia's generalized Fox's $H$-function evaluated along the vertical contour
$\mathrm{Re}(s) = c$. -/
noncomputable def generalizedFoxHY {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ × ℝ × ℂ) (b : Fin q → ℂ × ℝ × ℝ × ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t : ℝ, generalizedFoxHYKernel m n a b (c + t * I) * z ^ (-(c + t * I))

/-- Unfolding lemma for `Complex.generalizedFoxHY`. -/
theorem generalizedFoxHY_def {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ × ℝ × ℂ) (b : Fin q → ℂ × ℝ × ℝ × ℂ) (c : ℝ) (z : ℂ) :
    generalizedFoxHY m n a b c z =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, generalizedFoxHYKernel m n a b (c + t * I) * z ^ (-(c + t * I)) := by rfl

private lemma norm_upperGamma_one_sub_le {c lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ‖upperGamma (1 - (c + t * I)) lam‖ ≤
      Real.sqrt 2 * max (Real.upperIncompleteGamma (1 - c) lam)
        (lam ^ (1 - c) * Real.exp (-lam) + Real.upperIncompleteGamma (2 - c) lam) /
        Real.sqrt (1 + t ^ 2) := by
  set M : ℝ := max (Real.upperIncompleteGamma (1 - c) lam)
    (lam ^ (1 - c) * Real.exp (-lam) + Real.upperIncompleteGamma (2 - c) lam)
  have hM1 : Real.upperIncompleteGamma (1 - c) lam ≤ M := le_max_left _ _
  have hM2 : lam ^ (1 - c) * Real.exp (-lam) + Real.upperIncompleteGamma (2 - c) lam ≤ M :=
    le_max_right _ _
  have hM0 : 0 ≤ M := (Real.upperIncompleteGamma_nonneg (1 - c) lam).trans hM1
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rcases lt_or_ge |t| 1 with ht | ht
  · have hbase : ‖upperGamma (1 - (c + t * I)) lam‖ ≤ M := by
      have hle := norm_upperGamma_le (1 - (c + t * I)) hlam
      have hre : (1 - (c + t * I)).re = 1 - c := by simp
      exact (hre ▸ hle).trans hM1
    rw [le_div_iff₀ hsqrt_pos]
    exact (mul_le_mul hbase (Real.sqrt_le_sqrt (by nlinarith [sq_abs t, abs_nonneg t, ht]))
      hsqrt_pos.le hM0).trans_eq (mul_comm _ _)
  · set s : ℂ := c + t * I
    have hint1 : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (1 - s) * exp (-u)) (Ioi lam) :=
      (integrableOn_cpow_mul_exp_neg_Ioi hlam (2 - s)).congr_fun
        (fun u _ ↦ by rw [show (2 - s) - 1 = 1 - s by ring]) measurableSet_Ioi
    have hint0 : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-s) * exp (-u)) (Ioi lam) := by
      simpa using integrableOn_cpow_mul_exp_neg_Ioi hlam (1 - s)
    have hderiv : ∀ u ∈ Ici lam, HasDerivAt (fun v : ℝ ↦ -((v : ℂ) ^ (1 - s) * exp (-v)))
        ((u : ℂ) ^ (1 - s) * exp (-u) - (1 - s) * ((u : ℂ) ^ (-s) * exp (-u))) u := by
      intro u hu
      have h1 : HasDerivAt (fun v : ℝ ↦ (v : ℂ) ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (-s)) u := by
        have hcp := (@HasDerivAt.cpow_const _ _ _ (1 - s) (hasDerivAt_id' (u : ℂ))
          (ofReal_mem_slitPlane.2 (hlam.trans_le hu))).comp_ofReal
        convert hcp using 1; rw [mul_one, show (1 - s) - 1 = -s by ring]
      have h2 : HasDerivAt (fun v : ℝ ↦ exp (-v)) (-exp (-u)) u := by
        have hex := ((Complex.hasDerivAt_exp (-(u : ℂ))).comp (u : ℂ)
          (hasDerivAt_id' (u : ℂ)).neg).comp_ofReal
        convert hex using 1 <;> simp
      convert (h1.mul h2).neg using 1; ring
    have htend : Tendsto (fun v : ℝ ↦ -((v : ℂ) ^ (1 - s) * exp (-v))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact (tendsto_congr' (eventuallyEq_of_mem (Ioi_mem_atTop 0) fun v (hv : 0 < v) ↦ by
        rw [norm_neg, norm_mul, norm_cpow_eq_rpow_re_of_pos hv, norm_exp_neg_ofReal, neg_one_mul]
        simp [s])).mpr (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - c) 1 zero_lt_one)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub (hint0.const_mul (1 - s)))
      htend
    rw [integral_sub hint1 (hint0.const_mul (1 - s)), integral_const_mul, zero_sub, neg_neg] at hftc
    have h2s : ∫ u in Ioi lam, (u : ℂ) ^ (1 - s) * exp (-u) = upperGamma (2 - s) lam := by
      rw [upperGamma_eq_integral hlam.le]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [show (2 - s) - 1 = 1 - s by ring]
    have h1s : ∫ u in Ioi lam, (u : ℂ) ^ (-s) * exp (-u) = upperGamma (1 - s) lam := by
      rw [upperGamma_eq_integral hlam.le]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [sub_sub_cancel_left]
    rw [h2s, h1s] at hftc
    have hid : (1 - s) * upperGamma (1 - s) lam =
        upperGamma (2 - s) lam - (lam : ℂ) ^ (1 - s) * exp (-lam) := by
      linear_combination -hftc
    have hnorm_id : ‖1 - s‖ * ‖upperGamma (1 - s) lam‖ ≤
        lam ^ (1 - c) * Real.exp (-lam) + Real.upperIncompleteGamma (2 - c) lam := by
      rw [← norm_mul, hid]; refine (norm_sub_le _ _).trans ?_
      have hlam_norm : ‖(lam : ℂ) ^ (1 - s) * exp (-lam)‖ = lam ^ (1 - c) * Real.exp (-lam) := by
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hlam, norm_exp_neg_ofReal]; simp [s]
      have h2_norm :
          ‖upperGamma (2 - s) lam‖ ≤ Real.upperIncompleteGamma (2 - c) lam := by
        simpa [s] using norm_upperGamma_le (2 - s) hlam
      linarith
    have h1s_pos : 0 < ‖1 - s‖ := norm_pos_iff.mpr fun h ↦ by
      have him : t = 0 := by simpa [s] using congrArg im h
      rw [him, abs_zero] at ht; linarith
    have hinv_le : ‖1 - s‖⁻¹ ≤ Real.sqrt 2 / Real.sqrt (1 + t ^ 2) := by
      have h1s_eq : (1 - s : ℂ) = (((1 - c : ℝ) + ((-t : ℝ) : ℂ) * I)) := by
        dsimp [s]; push_cast; ring
      have hrt : Real.sqrt (1 + t ^ 2) ≤ Real.sqrt 2 * ‖1 - s‖ := by
        rw [h1s_eq, show (1 + t ^ 2 : ℝ) = 1 + (-t) ^ 2 by ring]
        exact sqrt_one_add_sq_le_of_ge_one (1 - c) (-t) (by simpa using ht)
      rw [le_div_iff₀ hsqrt_pos, inv_mul_le_iff₀ h1s_pos]; simpa [mul_comm] using hrt
    calc ‖upperGamma (1 - s) lam‖
        = ‖1 - s‖⁻¹ * (‖1 - s‖ * ‖upperGamma (1 - s) lam‖) := by
          field_simp [h1s_pos.ne']
      _ ≤ (Real.sqrt 2 / Real.sqrt (1 + t ^ 2)) * M := mul_le_mul hinv_le (hnorm_id.trans hM2)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = Real.sqrt 2 * M / Real.sqrt (1 + t ^ 2) := by ring

private lemma integrable_and_integral_pi_prod {K : ℕ} (μ : Fin K → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] (f : Fin K → ℝ → ℂ)
    (hf : ∀ k, Integrable (f k) (μ k)) :
    Integrable (fun u : Fin K → ℝ ↦ ∏ k : Fin K, f k (u k)) (Measure.pi μ) ∧
      (∫ u : Fin K → ℝ, (∏ k : Fin K, f k (u k)) ∂(Measure.pi μ)) =
        ∏ k : Fin K, ∫ x : ℝ, f k x ∂(μ k) := by
  induction K with
  | zero => simp only [Fin.prod_univ_zero]; exact ⟨integrable_const (1 : ℂ), by simp⟩
  | succ K ih =>
    have _ (j : Fin K) : IsProbabilityMeasure (Fin.tail μ j) :=
      inferInstanceAs (IsProbabilityMeasure (μ j.succ))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi (Fin.tail μ))) :=
      measurePreserving_piFinSuccAbove μ 0
    have ih' := ih (Fin.tail μ) (Fin.tail f) (fun j ↦ hf j.succ)
    have hcomp_eq : (fun u : Fin (K + 1) → ℝ ↦ ∏ k : Fin (K + 1), f k (u k)) =
        (fun p : ℝ × (Fin K → ℝ) ↦ f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j)) ∘ e := by
      ext u; simp [e, Fin.prod_univ_succ, Fin.tail]
    rw [hcomp_eq]
    refine ⟨he.integrable_comp_emb e.measurableEmbedding |>.mpr ((hf 0).mul_prod ih'.1), ?_⟩
    have h_int_eq : (∫ u : Fin (K + 1) → ℝ,
        (fun p : ℝ × (Fin K → ℝ) ↦ f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j)) (e u)
        ∂Measure.pi μ) =
        ∫ p : ℝ × (Fin K → ℝ), f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j)
          ∂((μ 0).prod (Measure.pi (Fin.tail μ))) :=
      he.integral_comp' (g := fun p : ℝ × (Fin K → ℝ) ↦ f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j))
    have htail : (∫ v : Fin K → ℝ, ∏ j : Fin K, f j.succ (v j) ∂Measure.pi (Fin.tail μ)) =
        ∏ j : Fin K, ∫ x : ℝ, f j.succ x ∂Fin.tail μ j := ih'.2
    change (∫ u : Fin (K + 1) → ℝ,
        (fun p : ℝ × (Fin K → ℝ) ↦ f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j)) (e u)
        ∂Measure.pi μ) = _
    rw [h_int_eq, integral_prod_mul (f 0) (fun v : Fin K → ℝ ↦ ∏ j : Fin K, f j.succ (v j)),
      htail, Fin.prod_univ_succ]; rfl

private lemma integrable_one_add_cpow_neg_expMeasure {lam : ℝ} (hlam : 0 < lam) (s : ℂ) :
    Integrable (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-s)) (ProbabilityTheory.expMeasure lam) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam]
  refine (Real.integrableOn_one_add_rpow_mul_pow_exp_neg 0 (-s.re) hlam).const_mul lam |>.mono'
    ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have h_eq : ∀ᶠ u : ℝ in 𝓝 x, ((1 + u : ℝ) : ℂ) ^ (-s) = exp (-s * Real.log (1 + u)) := by
      filter_upwards [Ioi_mem_nhds (a := (-1 : ℝ)) (by linarith)] with u (hu : -1 < u)
      exact ofReal_cpow_of_pos (by linarith) _
    have h2 : ContinuousAt (fun u : ℝ ↦ ((1 + u : ℝ) : ℂ) ^ (-s)) x := by
      refine ContinuousAt.congr ?_ (EventuallyEq.symm h_eq)
      have h1x : (1 + x : ℝ) ≠ 0 := by linarith
      fun_prop (disch := assumption)
    exact ((by fun_prop : ContinuousAt (fun u : ℝ ↦ ((lam * Real.exp (-(lam * u)) : ℝ) : ℂ)) x).mul
      h2).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam (Real.exp_pos _)).le,
      norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, pow_zero, mul_one,
      mul_assoc, mul_comm (Real.exp (-(lam * x)))]

private lemma mellin_prob_prod_one_add_exp_inv {K : ℕ} {lam : Fin K → ℝ}
    (hlam : ∀ k, 0 < lam k) {c : ℝ} (hc : 0 < c) :
    let μ : Fin K → Measure ℝ := fun k ↦ ProbabilityTheory.expMeasure (lam k)
    let ν : Measure (Fin K → ℝ) := Measure.pi μ
    let g : ℝ → ℂ := fun y ↦
      if 0 < y then (ν.real {u : Fin K → ℝ | (∏ k : Fin K, (1 + u k)) < y⁻¹} : ℂ) else 0
    MellinConvergent g c ∧
      ∀ t : ℝ, mellin g (c + t * I) =
        (∏ k : Fin K, (lam k : ℂ) ^ (c + t * I) *
          genIncompleteGamma (1 - (c + t * I)) (lam k) 1) / (c + t * I) := by
  intro μ ν g
  have _ (k : Fin K) : IsProbabilityMeasure (μ k) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam k)
  let P : (Fin K → ℝ) → ℝ := fun u ↦ ∏ k : Fin K, (1 + u k)
  have hP_meas : Measurable P := (by fun_prop : Continuous P).measurable
  have hae_pos : ∀ᵐ u ∂ν, ∀ k : Fin K, 0 < u k := ae_pos_pi_expMeasure lam hlam
  have hae_P_ge : ∀ᵐ u ∂ν, 1 ≤ P u :=
    hae_pos.mono fun u hu ↦ one_le_finset_prod Finset.univ fun k _ ↦ by linarith [hu k]
  have hg_zero_of_ge : ∀ {y : ℝ}, 1 ≤ y → g y = 0 := by
    intro y hy
    rcases le_or_gt y 0 with hy0 | hy0
    · simp [g, not_lt.mpr hy0]
    · have hy_inv : y⁻¹ ≤ 1 := by rw [← one_div, div_le_iff₀ hy0, one_mul]; exact hy
      have hnull : ν {u : Fin K → ℝ | P u < y⁻¹} = 0 :=
        measure_mono_null (fun u (hu : P u < y⁻¹) ↦ not_le.mpr (hu.trans_le hy_inv))
          (ae_iff.1 hae_P_ge)
      simp only [g, ite_eq_left hy0, measureReal_def]
      rw [show {u : Fin K → ℝ | ∏ k : Fin K, (1 + u k) < y⁻¹} = {u | P u < y⁻¹} from rfl, hnull]
      simp
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) := by
    let F₀ : ℝ → (Fin K → ℝ) → ℝ := fun y u ↦ if P u < y⁻¹ then (1 : ℝ) else 0
    have hFm : StronglyMeasurable (Function.uncurry F₀) :=
      (Measurable.ite (measurableSet_lt (hP_meas.comp measurable_snd)
        (measurable_inv.comp measurable_fst)) measurable_const measurable_const).stronglyMeasurable
    refine AEStronglyMeasurable.congr (μ := volume.restrict (Ioi (0 : ℝ)))
      (continuous_ofReal.comp_stronglyMeasurable
        (hFm.integral_prod_right (ν := ν))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    simp only [g, ite_eq_left hy, F₀]
    exact congrArg Complex.ofReal (integral_ite_lt_eq_measureReal ν P hP_meas y⁻¹)
  have hconv : MellinConvergent g c := by
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hg_meas]
    have hIoc : IntegrableOn (fun y : ℝ ↦ y ^ (c - 1) * ‖g y‖) (Ioc 0 1) := by
      have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (c - 1)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < c - 1)).1
      refine hrpow.mono' ?_ ?_
      · refine (hrpow.aestronglyMeasurable.norm.mul
          (hg_meas.mono_set Ioc_subset_Ioi_self).norm).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Pi.mul_apply, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _), norm_norm]
        have hgn : ‖g y‖ ≤ 1 := by
          simp only [g, ite_eq_left hy.1, norm_real, Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
        exact mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _) hgn
    have hIoi : IntegrableOn (fun y : ℝ ↦ y ^ (c - 1) * ‖g y‖) (Ioi 1) :=
      (integrableOn_zero (μ := volume) (s := Ioi (1 : ℝ))).congr_fun
        (fun y hy ↦ by rw [hg_zero_of_ge (mem_Ioi.mp hy).le, norm_zero, mul_zero])
        measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi
  refine ⟨hconv, fun t ↦ ?_⟩
  set s : ℂ := c + t * I
  have hs_re : s.re = c := by simp [s]
  have hs0 : s ≠ 0 := re_add_mul_I_ne_zero hc t
  let F : ℝ × (Fin K → ℝ) → ℂ := fun p ↦
    (p.1 : ℂ) ^ (s - 1) * (if P p.2 < p.1⁻¹ then (1 : ℂ) else 0)
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
    have h1 : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ exp ((s - 1) * Real.log p.1)) :=
      Complex.measurable_exp.comp (measurable_const.mul
        (continuous_ofReal.measurable.comp (Real.measurable_log.comp measurable_fst)))
    have h2 : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ if P p.2 < p.1⁻¹ then (1 : ℂ) else 0) :=
      Measurable.ite (measurableSet_lt (hP_meas.comp measurable_snd)
        (measurable_inv.comp measurable_fst)) measurable_const measurable_const
    refine (h1.mul h2).aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p (hp : 0 < p.1)
    dsimp [F]; rw [ofReal_cpow_of_pos hp]
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
    let b : ℝ → ℝ := fun y ↦ if y ≤ 1 then y ^ (c - 1) else 0
    have hb_int : Integrable b (volume.restrict (Ioi (0 : ℝ))) := by
      have hIoc : IntegrableOn b (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by linarith : (-1 : ℝ) < c - 1)).1.congr_fun
          (fun y hy ↦ by simp [b, hy.2]) measurableSet_Ioc
      have hIoi : IntegrableOn b (Ioi 1) :=
        (integrableOn_zero (μ := volume) (s := Ioi (1 : ℝ))).congr_fun
          (fun y hy ↦ by simp [b, not_le.mpr (mem_Ioi.mp hy)]) measurableSet_Ioi
      change IntegrableOn b (Ioi 0)
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi
    refine (Integrable.mul_prod hb_int (integrable_const (1 : ℝ))).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae hae_P_ge] with p hy hP1
    rw [mul_one]; dsimp [F]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hy, sub_re, one_re, hs_re]
    split_ifs with hlt
    · have hy1 : p.1 ≤ 1 := (one_lt_inv_iff₀.mp (lt_of_le_of_lt hP1 hlt)).2.le
      simp [b, hy1]
    · simp only [norm_zero, mul_zero, b]; split_ifs
      · exact Real.rpow_nonneg hy.le _
      · exact le_rfl
  have h_order1 : mellin g s = ∫ y in Ioi (0 : ℝ), ∫ u : Fin K → ℝ, F (y, u) ∂ν := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    dsimp [F]; rw [integral_const_mul]; simp only [g, ite_eq_left hy]
    rw [integral_ite_lt_complex_eq_measureReal ν P hP_meas y⁻¹]
  have h_order2 : (∫ u : Fin K → ℝ, (∫ y in Ioi (0 : ℝ), F (y, u)) ∂ν) =
      (∫ u : Fin K → ℝ, (∏ k : Fin K, ((1 + u k : ℝ) : ℂ) ^ (-s)) ∂ν) / s := by
    rw [← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hae_pos] with u hu
    have hPu : 0 < P u := Finset.prod_pos fun k _ ↦ by linarith [hu k]
    have h_eq_ind : ∫ y in Ioi (0 : ℝ), F (y, u) =
        ∫ y in Ioc (0 : ℝ) (P u)⁻¹, (y : ℂ) ^ (s - 1) := by
      have h_ioo : ∫ y in Ioi (0 : ℝ), F (y, u) =
          ∫ y in Ioi (0 : ℝ), (Ioo (0 : ℝ) (P u)⁻¹).indicator
            (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) y := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        dsimp [F]
        have hlt_iff : P u < y⁻¹ ↔ y < (P u)⁻¹ := by
          rw [← one_div, lt_div_iff₀ hy, mul_comm, ← lt_div_iff₀ hPu, one_div]
        by_cases hlt : y < (P u)⁻¹
        · have hmem : y ∈ Ioo (0 : ℝ) (P u)⁻¹ := ⟨hy, hlt⟩
          rw [ite_eq_left (hlt_iff.mpr hlt), indicator_of_mem hmem, mul_one]
        · rw [ite_eq_right (mt hlt_iff.mp hlt),
            indicator_of_notMem (fun (h : y ∈ Ioo (0 : ℝ) (P u)⁻¹) ↦ hlt h.2), mul_zero]
      rw [h_ioo, setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right Ioo_subset_Ioi_self]
      exact setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [h_eq_ind, ← intervalIntegral.integral_of_le (inv_pos.mpr hPu).le,
      integral_cpow (Or.inl (by rw [sub_re, one_re, hs_re]; linarith)), sub_add_cancel,
      ofReal_zero, zero_cpow hs0, sub_zero, inv_ofReal_cpow_of_pos hPu s,
      prod_ofReal_cpow_of_pos Finset.univ (fun k _ ↦ by linarith [hu k]) (-s)]
  have hpi := integrable_and_integral_pi_prod μ
    (fun (_ : Fin K) (x : ℝ) ↦ ((1 + x : ℝ) : ℂ) ^ (-s))
    (fun k ↦ integrable_one_add_cpow_neg_expMeasure (hlam k) s)
  rw [h_order1, integral_integral_swap hF_int, h_order2, hpi.2]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ integral_one_add_cpow_neg_expMeasure (hlam k) s

private lemma continuousAt_prob_prod_one_add_exp_inv {K : ℕ} (hK : 0 < K)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) {x : ℝ} (hx : 1 < x) :
    let μ : Fin K → Measure ℝ := fun k ↦ ProbabilityTheory.expMeasure (lam k)
    let ν : Measure (Fin K → ℝ) := Measure.pi μ
    let g : ℝ → ℂ := fun y ↦
      if 0 < y then (ν.real {u : Fin K → ℝ | (∏ k : Fin K, (1 + u k)) < y⁻¹} : ℂ) else 0
    ContinuousAt g x⁻¹ := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  intro μ ν g
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K' + 1) ↦ ℝ) 0
  let ν' : Measure (Fin K' → ℝ) := Measure.pi (Fin.tail μ)
  have _ (k : Fin (K' + 1)) : IsProbabilityMeasure (μ k) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam k)
  have _ (j : Fin K') : IsProbabilityMeasure (Fin.tail μ j) :=
    inferInstanceAs (IsProbabilityMeasure (μ j.succ))
  have _ : IsProbabilityMeasure ν' := Measure.pi.instIsProbabilityMeasure _
  have he : MeasurePreserving e ν ((μ 0).prod ν') := measurePreserving_piFinSuccAbove μ 0
  let Q : (Fin K' → ℝ) → ℝ := fun v ↦ ∏ j : Fin K', (1 + v j)
  let Φ : ℝ × (Fin K' → ℝ) → ℝ := fun p ↦ (1 + p.1) * Q p.2
  have hΦ_meas : Measurable Φ := (by fun_prop : Continuous Φ).measurable
  let H : ℝ → (Fin K' → ℝ) → ℝ := fun y v ↦
    ∫ r : ℝ, (if Φ (r, v) < y⁻¹ then (1 : ℝ) else 0) ∂(μ 0)
  have hg_eq : ∀ y : ℝ, 0 < y → g y = ((∫ v : Fin K' → ℝ, H y v ∂ν' : ℝ) : ℂ) := by
    intro y hy
    simp only [g, ite_eq_left hy]; congr 1
    have hpre : {u : Fin (K' + 1) → ℝ | (∏ k : Fin (K' + 1), (1 + u k)) < y⁻¹} =
        e ⁻¹' {p | Φ p < y⁻¹} := by
      ext u; dsimp [e, Φ, Q]; rw [Fin.prod_univ_succ]; rfl
    rw [hpre, he.measureReal_preimage (measurableSet_lt hΦ_meas measurable_const).nullMeasurableSet]
    let F : ℝ × (Fin K' → ℝ) → ℝ := fun p ↦ if Φ p < y⁻¹ then 1 else 0
    have hF_int : Integrable F ((μ 0).prod ν') :=
      (integrable_const (1 : ℝ)).mono'
        (Measurable.ite (measurableSet_lt hΦ_meas measurable_const)
          measurable_const measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by dsimp [F]; split_ifs <;> norm_num)
    rw [← integral_ite_lt_eq_measureReal ((μ 0).prod ν') Φ hΦ_meas y⁻¹,
      integral_prod_symm F hF_int]
  have hy0 : 0 < x⁻¹ := inv_pos.mpr (zero_lt_one.trans hx)
  have htend : Tendsto (fun y : ℝ ↦ ∫ v : Fin K' → ℝ, H y v ∂ν') (𝓝 x⁻¹)
      (𝓝 (∫ v : Fin K' → ℝ, H x⁻¹ v ∂ν')) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Fin K' → ℝ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · refine Eventually.of_forall fun y ↦ ?_
      have hFm : StronglyMeasurable (Function.uncurry fun (v : Fin K' → ℝ) (r : ℝ) ↦
          if Φ (r, v) < y⁻¹ then (1 : ℝ) else 0) :=
        (Measurable.ite (measurableSet_lt (hΦ_meas.comp measurable_swap)
          measurable_const) measurable_const measurable_const).stronglyMeasurable
      exact hFm.integral_prod_right.aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ Eventually.of_forall fun v ↦ ?_
      have hΦv : Measurable (fun r : ℝ ↦ Φ (r, v)) := hΦ_meas.comp measurable_prodMk_right
      dsimp [H]
      rw [integral_ite_lt_eq_measureReal (μ 0) (fun r ↦ Φ (r, v)) hΦv y⁻¹,
        abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · filter_upwards [ae_pos_pi_expMeasure (Fin.tail lam) (fun j ↦ hlam j.succ)] with v hv
      have hQv : 0 < Q v := Finset.prod_pos fun j _ ↦ by linarith [hv j]
      have hΦv : Measurable (fun r : ℝ ↦ Φ (r, v)) := hΦ_meas.comp measurable_prodMk_right
      have hH_eq : ∀ y : ℝ, 0 < y →
          H y v = 1 - Real.exp (-(lam 0 * max ((y * Q v)⁻¹ - 1) 0)) := by
        intro y hy
        have hset : {r : ℝ | Φ (r, v) < y⁻¹} = Iio ((y * Q v)⁻¹ - 1) := by
          ext r; simp only [Φ, mem_ofPred_eq, mem_Iio]
          rw [← lt_div_iff₀ hQv, div_eq_mul_inv, ← mul_inv, lt_sub_iff_add_lt, add_comm]
        have hIic : (μ 0).real (Iio ((y * Q v)⁻¹ - 1)) = (μ 0).real (Iic ((y * Q v)⁻¹ - 1)) := by
          rw [← Iio_union_right,
            measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
              (measurableSet_singleton _)]
          simp only [measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
        dsimp [H]
        rw [integral_ite_lt_eq_measureReal (μ 0) (fun r ↦ Φ (r, v)) hΦv y⁻¹, hset, hIic,
          ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq (hlam 0)]
        split_ifs with ha
        · rw [max_eq_left ha]
        · rw [max_eq_right (not_le.mp ha).le, mul_zero, neg_zero, Real.exp_zero, sub_self]
      have hcont : ContinuousAt
          (fun y : ℝ ↦ 1 - Real.exp (-(lam 0 * max ((y * Q v)⁻¹ - 1) 0))) x⁻¹ := by
        have hmul0 : x⁻¹ * Q v ≠ 0 := (mul_pos hy0 hQv).ne'
        fun_prop (disch := assumption)
      rw [hH_eq x⁻¹ hy0]
      exact hcont.tendsto.congr'
        (eventually_of_mem (Ioi_mem_nhds hy0) fun y hy ↦ (hH_eq y hy).symm)
  exact (continuous_ofReal.continuousAt.comp htend).congr
    (eventually_of_mem (Ioi_mem_nhds hy0) fun y hy ↦ (hg_eq y hy).symm)

private lemma verticalIntegrable_mellin_prod_exp {K : ℕ} (hK : 0 < K)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) {c : ℝ} (hc : 0 < c) :
    VerticalIntegrable (fun s : ℂ ↦
      (∏ k : Fin K, (lam k : ℂ) ^ s * genIncompleteGamma (1 - s) (lam k) 1) / s) c := by
  rw [VerticalIntegrable]
  let k₀ : Fin K := ⟨0, hK⟩
  have hk₀ : k₀ ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ k₀
  have hC : ∀ k : Fin K, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ t : ℝ,
      ‖genIncompleteGamma (1 - (c + t * I)) (lam k) 1‖ ≤ Ck / Real.sqrt (1 + t ^ 2) := by
    intro k
    let Ck : ℝ := Real.exp (lam k) * Real.sqrt 2 *
      max (Real.upperIncompleteGamma (1 - c) (lam k))
        ((lam k) ^ (1 - c) * Real.exp (-lam k) + Real.upperIncompleteGamma (2 - c) (lam k))
    have hCk0 : 0 ≤ Ck :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
        ((Real.upperIncompleteGamma_nonneg (1 - c) (lam k)).trans (le_max_left _ _))
    refine ⟨Ck, hCk0, fun t ↦ ?_⟩
    rw [genIncompleteGamma_one_right (1 - (c + t * I)) (hlam k),
      ← upperGamma_eq_integral (hlam k).le, norm_mul,
      ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (norm_upperGamma_one_sub_le (hlam k) t)
      (Real.exp_pos _).le).trans_eq ?_; dsimp [Ck]; ring
  choose Ck hCk0 hCk_le using hC
  have hconst : ∀ k : Fin K, ∀ t : ℝ,
      ‖genIncompleteGamma (1 - (c + t * I)) (lam k) 1‖ ≤ Ck k := fun k t ↦
    (hCk_le k t).trans (div_le_self (hCk0 k)
      (Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])))
  let B : ℝ := max (1 / c) 1 * Real.sqrt 2 * (∏ k : Fin K, (lam k) ^ c) *
    (∏ k ∈ Finset.univ.erase k₀, Ck k) * Ck k₀
  refine (integrable_inv_one_add_sq.const_mul B).mono' ?_ ?_
  · have hfactor : ∀ k : Fin K, Continuous (fun u : ℝ ↦ (lam k : ℂ) ^ (c + u * I) *
        genIncompleteGamma (1 - (c + u * I)) (lam k) 1) := by
      intro k
      have huig : Continuous (fun u : ℝ ↦ genIncompleteGamma (1 - (c + u * I)) (lam k) 1) := by
        have h_eq : (fun u : ℝ ↦ genIncompleteGamma (1 - (c + u * I)) (lam k) 1) =
            fun u : ℝ ↦ exp (lam k) *
              ((fun t : ℝ ↦ upperGamma ((1 - c : ℂ) + t * I) (lam k)) ∘ Neg.neg) u :=
          funext fun u ↦ by
            rw [genIncompleteGamma_one_right _ (hlam k), ← upperGamma_eq_integral (hlam k).le]
            congr 2; push_cast; ring
        rw [h_eq]
        exact continuous_const.mul
          ((continuous_upperGamma_vertical (1 - c) (hlam k)).comp continuous_neg)
      exact (continuous_ofReal_cpow_vertical (hlam k) c).mul huig
    have hnum : Continuous (fun u : ℝ ↦
        ∏ k : Fin K, (lam k : ℂ) ^ (c + u * I) *
          genIncompleteGamma (1 - (c + u * I)) (lam k) 1) :=
      continuous_finset_prod' Finset.univ _ fun k _ ↦ hfactor k
    exact (hnum.div (by fun_prop) (re_add_mul_I_ne_zero hc)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    have hinv_le := norm_add_mul_I_inv_le hc t
    have hprod_le : ‖∏ k : Fin K, (lam k : ℂ) ^ (c + t * I) *
          genIncompleteGamma (1 - (c + t * I)) (lam k) 1‖ ≤
        (∏ k : Fin K, (lam k) ^ c) * (∏ k ∈ Finset.univ.erase k₀, Ck k) *
          (Ck k₀ / Real.sqrt (1 + t ^ 2)) := by
      rw [norm_prod]
      have hsplit : (∏ k : Fin K, ‖(lam k : ℂ) ^ (c + t * I) *
            genIncompleteGamma (1 - (c + t * I)) (lam k) 1‖) =
          (∏ k : Fin K, (lam k) ^ c) *
            ∏ k : Fin K, ‖genIncompleteGamma (1 - (c + t * I)) (lam k) 1‖ := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ by
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hlam k)]; simp
      rw [hsplit, ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ ‖genIncompleteGamma (1 - (c + t * I)) (lam k) 1‖) hk₀]
      have h_erase : (∏ k ∈ Finset.univ.erase k₀,
            ‖genIncompleteGamma (1 - (c + t * I)) (lam k) 1‖) ≤
          ∏ k ∈ Finset.univ.erase k₀, Ck k :=
        finset_prod_le_prod_of_nonneg (Finset.univ.erase k₀)
          (fun k ↦ ‖genIncompleteGamma (1 - (c + t * I)) (lam k) 1‖) Ck
          (fun k _ ↦ norm_nonneg _) (fun k _ ↦ hconst k t)
      have hle := mul_le_mul_of_nonneg_left (mul_le_mul (hCk_le k₀ t) h_erase
        (Finset.prod_nonneg fun k _ ↦ norm_nonneg _)
        (div_nonneg (hCk0 k₀) (Real.sqrt_nonneg _)))
        (Finset.prod_nonneg (s := Finset.univ) fun k _ ↦ Real.rpow_nonneg (hlam k).le c)
      refine hle.trans_eq ?_; ring
    rw [norm_div, div_eq_inv_mul]
    have hle := mul_le_mul hinv_le hprod_le (norm_nonneg _) (by positivity)
    refine hle.trans_eq ?_
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc (max (1 / c) 1 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2)) *
          ((∏ k : Fin K, (lam k) ^ c) * (∏ k ∈ Finset.univ.erase k₀, Ck k) *
            (Ck k₀ / Real.sqrt (1 + t ^ 2)))
        = B / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by dsimp [B]; ring
      _ = B * (1 + t ^ 2)⁻¹ := by rw [hsq, div_eq_mul_inv]

/-- Cumulative distribution function of a product of shifted independent exponential random
variables: for `0 < K`, independent `γ : Fin K → Ω → ℝ` with `γ k ~ expMeasure (lam k)`,
`x > 1`, and `c > 0`,
`(ℙ.real {ω | ∏ k : Fin K, (1 + γ k ω) < x} : ℂ) =`
`generalizedFoxHY 1 K (Fin.snoc (fun k ↦ (0, 1, lam k, 1)) (1, 1, 0, 1))`
`(fun _ ↦ (0, 1, 0, 1)) c ((∏ k, (lam k)⁻¹) / x)`. -/
theorem prob_prod_one_add_exp_lt_eq_foxHY {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : Fin K → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun γ ℙ)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k)
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (lam k)) ℙ)
    {x : ℝ} (hx : 1 < x) {c : ℝ} (hc : 0 < c) :
    (ℙ.real {ω | ∏ k : Fin K, (1 + γ k ω) < x} : ℂ) =
      generalizedFoxHY 1 K
        (Fin.snoc (fun k : Fin K ↦ ((0 : ℂ), (1 : ℝ), lam k, (1 : ℂ)))
          ((1 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        (fun _ : Fin 1 ↦ ((0 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        c (((∏ k : Fin K, (lam k)⁻¹) / x : ℝ) : ℂ) := by
  let μ : Fin K → Measure ℝ := fun k ↦ ProbabilityTheory.expMeasure (lam k)
  let ν : Measure (Fin K → ℝ) := Measure.pi μ
  let g : ℝ → ℂ := fun y ↦
    if 0 < y then (ν.real {u : Fin K → ℝ | (∏ k : Fin K, (1 + u k)) < y⁻¹} : ℂ) else 0
  have hpi : ProbabilityTheory.HasLaw (fun ω k ↦ γ k ω) ν ℙ := hind.hasLaw_pi hlaw
  have hy0 : 0 < x⁻¹ := inv_pos.mpr (zero_lt_one.trans hx)
  have hg_at : g x⁻¹ = (ℙ.real {ω | ∏ k : Fin K, (1 + γ k ω) < x} : ℂ) := by
    have hS : MeasurableSet {u : Fin K → ℝ | (∏ k : Fin K, (1 + u k)) < x} :=
      measurableSet_lt (by fun_prop : Continuous fun u : Fin K → ℝ ↦
        ∏ k : Fin K, (1 + u k)).measurable measurable_const
    simp only [g, ite_eq_left hy0, inv_inv]
    exact congrArg Complex.ofReal (hpi.measureReal_eq hS).symm
  obtain ⟨hconv, hmellin⟩ := mellin_prob_prod_one_add_exp_inv hlam hc
  have hcont : ContinuousAt g x⁻¹ := continuousAt_prob_prod_one_add_exp_inv hK hlam hx
  have hvert : VerticalIntegrable (mellin g) c := by
    rw [VerticalIntegrable, funext hmellin]; exact verticalIntegrable_mellin_prod_exp hK hlam hc
  rw [← hg_at, ← mellinInv_mellin_eq c g hy0 hconv hvert hcont, mellinInv, generalizedFoxHY_def]
  simp only [real_smul, one_div, ofReal_inv, ofReal_mul, ofReal_ofNat]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; set s : ℂ := c + t * I
  rw [smul_eq_mul, hmellin t]
  have hq_lt : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 1) = {0} := by decide
  have hq_ge : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ (j : ℕ)) = ∅ := by decide
  have hp_lt : Finset.univ.filter (fun j : Fin (K + 1) ↦ (j : ℕ) < K) =
      Finset.univ.image Fin.castSucc := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.isLt⟩
  have hp_ge : Finset.univ.filter (fun j : Fin (K + 1) ↦ K ≤ (j : ℕ)) = {Fin.last K} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) hj),
      by rintro rfl; simp⟩
  rw [generalizedFoxHYKernel_def, hq_lt, hq_ge, hp_lt, hp_ge,
    Finset.prod_singleton, Finset.prod_empty, Finset.prod_singleton, one_mul,
    Finset.prod_image (fun i _ j _ h ↦ Fin.castSucc_injective K h)]
  simp only [zero_add, ofReal_one, one_mul, Fin.snoc_castSucc, Fin.snoc_last, sub_zero,
    genIncompleteGamma_zero_one]
  have hs0 : s ≠ 0 := re_add_mul_I_ne_zero hc t
  have hΓs0 : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa [s] using hc)
  have hΓ_ratio : Gamma s / Gamma (1 + s) = 1 / s := by
    rw [add_comm 1 s, Gamma_add_one s hs0]; field_simp [hΓs0, hs0]
  have h_arg : ((((∏ k : Fin K, (lam k)⁻¹) / x : ℝ) : ℂ) ^ (-s)) =
      (x : ℂ)⁻¹ ^ (-s) * ∏ k : Fin K, (lam k : ℂ) ^ s := by
    have hx_pos : 0 < x := zero_lt_one.trans hx
    rw [div_ofReal_cpow_of_pos (Finset.prod_pos fun k _ ↦ inv_pos.mpr (hlam k)) hx_pos,
      prod_ofReal_cpow_of_pos Finset.univ (fun k _ ↦ inv_pos.mpr (hlam k)) (-s), mul_comm]
    congr 1
    · rw [← ofReal_inv, inv_ofReal_cpow_of_pos hx_pos (-s)]
    · exact Finset.prod_congr rfl fun k _ ↦ by rw [inv_ofReal_cpow_of_pos (hlam k), neg_neg]
  rw [h_arg]
  have hkern : (Gamma s * ∏ k : Fin K, genIncompleteGamma (1 - s) (lam k) 1) / Gamma (1 + s) =
      (∏ k : Fin K, genIncompleteGamma (1 - s) (lam k) 1) / s := by
    rw [mul_div_right_comm, hΓ_ratio, one_div, inv_mul_eq_div]
  rw [hkern, Finset.prod_mul_distrib]
  change (x : ℂ)⁻¹ ^ (-s) *
      (((∏ k : Fin K, (lam k : ℂ) ^ s) *
        ∏ k : Fin K, genIncompleteGamma (1 - s) (lam k) 1) / s) =
    ((∏ k : Fin K, genIncompleteGamma (1 - s) (lam k) 1) / s) *
      ((x : ℂ)⁻¹ ^ (-s) * ∏ k : Fin K, (lam k : ℂ) ^ s)
  ring

end Complex

end
