module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Heavy-on-Left Martingales and Canonical Self-Normalized Inequalities

Heavy-on-left random variables, conditionally symmetric and conditionally heavy-on-left martingale
difference sequences, the Bercu–Touati exponential supermartingale, and canonical self-normalized
concentration inequalities of de la Peña, de la Peña–Klass–Lai, de la Peña–Pang, and Bercu–Touati.

## Main declarations

* `ProbabilityTheory.signTrunc`, `ProbabilityTheory.IsHeavyOnLeft`,
  `ProbabilityTheory.isHeavyOnLeft_iff`, `ProbabilityTheory.IsHeavyOnLeft.of_identDistrib_neg`,
  `ProbabilityTheory.IsHeavyOnLeft.integral_exp_mul_sub_half_sq_le_one`
* `ProbabilityTheory.IsCondSymmetric`, `ProbabilityTheory.isCondSymmetric_iff`,
  `ProbabilityTheory.IsCondHeavyOnLeft`, `ProbabilityTheory.isCondHeavyOnLeft_iff`,
  `ProbabilityTheory.isCondHeavyOnLeft_of_isCondSymmetric`
* `ProbabilityTheory.heavyOnLeftExpProcess`, `ProbabilityTheory.heavyOnLeftExpProcess_def`,
  `ProbabilityTheory.IsCondHeavyOnLeft.supermartingale_heavyOnLeftExpProcess`,
  `ProbabilityTheory.IsCondHeavyOnLeft.integral_heavyOnLeftExpProcess_le_one`,
  `ProbabilityTheory.IsCondHeavyOnLeft.hasOneSidedCanonicalSelfNormalizedMGF`
* `ProbabilityTheory.HasOneSidedCanonicalSelfNormalizedMGF`,
  `ProbabilityTheory.HasCanonicalSelfNormalizedMGF`,
  `ProbabilityTheory.HasOneSidedCanonicalSelfNormalizedMGF.measureReal_ge_and_le_sq_le_exp`,
  `ProbabilityTheory.HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_add_mul_ge_le_sInf`,
  `HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_add_mul_ge_and_ge_le_exp`,
  `ProbabilityTheory.HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_ge_le_sqrt`,
  `ProbabilityTheory.HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_ge_and_ge_le_exp`,
  `HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_sqrt_add_sq_ge_and_le`,
  `ProbabilityTheory.HasCanonicalSelfNormalizedMGF.integral_gaussianMixture_le_one`,
  `ProbabilityTheory.HasCanonicalSelfNormalizedMGF.measureReal_abs_div_sqrt_ge_le`
* `ProbabilityTheory.exists_nontrivial_isHeavyOnLeft_and_not_isHeavyOnLeft`,
  `ProbabilityTheory.exists_nontrivial_isCondHeavyOnLeft`,
  `ProbabilityTheory.exists_nontrivial_hasCanonicalSelfNormalizedMGF`
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Signed truncation and analytic exponential kernel -/

section SignTrunc

/-- The signed truncation `T_a(x) = min |x| a * Real.sign x` at threshold `a : ℝ`. -/
noncomputable def signTrunc (a x : ℝ) : ℝ := min |x| a * Real.sign x

/-- Definitional unfolding of `ProbabilityTheory.signTrunc`. -/
theorem signTrunc_def (a x : ℝ) : signTrunc a x = min |x| a * Real.sign x := rfl

@[simp, grind =] theorem signTrunc_zero_right (a : ℝ) : signTrunc a 0 = 0 := by simp [signTrunc_def]

@[simp, grind =] theorem signTrunc_zero_left (x : ℝ) : signTrunc 0 x = 0 := by simp [signTrunc_def]

@[simp, grind =] theorem signTrunc_neg (a x : ℝ) : signTrunc a (-x) = -signTrunc a x := by
  simp [signTrunc_def, Real.sign_neg]

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

theorem abs_signTrunc_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |signTrunc a x| ≤ a := by
  rw [signTrunc_def, abs_mul, abs_of_nonneg (le_min (abs_nonneg x) ha)]
  exact (mul_le_mul (min_le_right _ _) (abs_sign_le_one x) (abs_nonneg _) ha).trans_eq (mul_one a)

theorem abs_signTrunc_le_abs {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |signTrunc a x| ≤ |x| := by
  rw [signTrunc_def, abs_mul, abs_of_nonneg (le_min (abs_nonneg x) ha)]
  exact (mul_le_mul (min_le_left _ _) (abs_sign_le_one x) (abs_nonneg _) (abs_nonneg x)).trans_eq
    (mul_one |x|)

theorem signTrunc_mul_pos {t a : ℝ} (ht : 0 < t) (x : ℝ) :
    signTrunc a (t * x) = t * signTrunc (a / t) x := by
  rw [signTrunc_def, signTrunc_def, abs_mul, abs_of_pos ht,
    show min (t * |x|) a = t * min |x| (a / t) by
      rw [mul_min_of_nonneg _ _ ht.le, mul_div_cancel₀ _ ht.ne']]
  have hsign : Real.sign (t * x) = Real.sign x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg ht hx)]
    · simp
    · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos ht hx)]
  rw [hsign, mul_assoc]

private lemma measurable_real_sign : Measurable Real.sign := by
  change Measurable fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

theorem measurable_signTrunc (a : ℝ) : Measurable (signTrunc a) :=
  ((continuous_abs.measurable).min measurable_const).mul measurable_real_sign

theorem measurable_signTrunc_uncurry : Measurable (Function.uncurry signTrunc) :=
  ((continuous_abs.measurable.comp measurable_snd).min measurable_fst).mul
    (measurable_real_sign.comp measurable_snd)

end SignTrunc

section AnalyticKernel

private lemma cosh_mul_exp_neg_half_sq_le_one (u : ℝ) :
    Real.cosh u * Real.exp (-(u ^ 2 / 2)) ≤ 1 :=
  (mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq u) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

/-- Elementary hyperbolic-cosine / exponential inequality:
`exp (u - u ^ 2 / 2) ≤ 1 + sinh u * exp (-u ^ 2 / 2)` for every real `u`. -/
theorem exp_sub_half_sq_le_one_add_sinh_mul_exp (u : ℝ) :
    Real.exp (u - u ^ 2 / 2) ≤ 1 + Real.sinh u * Real.exp (-(u ^ 2 / 2)) := by
  have hsplit : Real.exp (u - u ^ 2 / 2) =
      Real.cosh u * Real.exp (-(u ^ 2 / 2)) + Real.sinh u * Real.exp (-(u ^ 2 / 2)) := by
    rw [← add_mul, Real.cosh_add_sinh, ← Real.exp_add, sub_eq_add_neg]
  linarith [cosh_mul_exp_neg_half_sq_le_one u]

/-- Sharp odd concave-on-`[0, ∞)` exponential majorant: for every real `u`,
`exp (u - u ^ 2 / 2) ≤ 1 + Real.sign u * (1 - exp (-|u| - u ^ 2 / 2))`. -/
theorem exp_sub_half_sq_le_one_add_sign_mul (u : ℝ) :
    Real.exp (u - u ^ 2 / 2) ≤ 1 + Real.sign u * (1 - Real.exp (-|u| - u ^ 2 / 2)) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu, abs_of_neg hu, neg_neg]; linarith
  · simp
  · rw [Real.sign_of_pos hu, abs_of_pos hu, one_mul]
    have hcosh := cosh_mul_exp_neg_half_sq_le_one u
    rw [Real.cosh_eq] at hcosh
    linarith [show Real.exp u * Real.exp (-(u ^ 2 / 2)) = Real.exp (u - u ^ 2 / 2) by
        rw [← Real.exp_add, sub_eq_add_neg],
      show Real.exp (-u) * Real.exp (-(u ^ 2 / 2)) = Real.exp (-u - u ^ 2 / 2) by
        rw [← Real.exp_add, sub_eq_add_neg]]

private lemma exp_mul_sub_half_sq_le (t x : ℝ) :
    Real.exp (t * x - t ^ 2 / 2 * x ^ 2) ≤ Real.exp (1 / 2) :=
  Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t * x - 1)])

private noncomputable def holKernel (a : ℝ) : ℝ := a * (a + 2) * Real.exp (-a - a ^ 2 / 2)

private lemma holKernel_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ holKernel a := by
  dsimp [holKernel]; positivity

private lemma integrableOn_mul_holKernel_Ioi :
    IntegrableOn (fun a : ℝ ↦ a * holKernel a) (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun a : ℝ ↦ 4 * Real.exp (-a)) (Set.Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 4).congr
      (ae_of_all _ fun a ↦ by simp)
  refine hdom.mono' (by dsimp [holKernel]; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [Real.norm_of_nonneg (mul_nonneg ha.le (holKernel_nonneg ha.le))]
  dsimp [holKernel]
  have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2)
  have hpoly : a * (a * (a + 2)) ≤ 4 * Real.exp (a ^ 2 / 2) := by
    have : a * (a * (a + 2)) ≤ 4 * (1 + a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 / 2) := by
      nlinarith [sq_nonneg (a ^ 2 - a - 1), sq_nonneg (a - 1)]
    linarith
  calc a * (a * (a + 2) * Real.exp (-a - a ^ 2 / 2))
      = a * (a * (a + 2)) * Real.exp (-a - a ^ 2 / 2) := by ring
    _ ≤ 4 * Real.exp (a ^ 2 / 2) * Real.exp (-a - a ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = 4 * Real.exp (-a) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma hasDerivAt_exp_neg_sub_half_sq (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s - s ^ 2 / 2))
      (Real.exp (-a - a ^ 2 / 2) * (-1 - a)) a :=
  ((hasDerivAt_id a).neg.sub
    (by convert (hasDerivAt_pow 2 a).div_const 2 using 1; ring)).exp

private lemma integral_holKernel_mul_signTrunc_pos {u : ℝ} (hu : 0 < u) :
    ∫ a in Set.Ioi (0 : ℝ), holKernel a * signTrunc a u = 1 - Real.exp (-u - u ^ 2 / 2) := by
  have hint_all : IntegrableOn (fun a : ℝ ↦ holKernel a * signTrunc a u) (Set.Ioi 0) volume := by
    refine integrableOn_mul_holKernel_Ioi.mono'
      ((by unfold holKernel; fun_prop : Measurable holKernel).mul
        (measurable_signTrunc_uncurry.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (holKernel_nonneg ha.le)]
    exact (mul_le_mul_of_nonneg_left (abs_signTrunc_le ha.le u) (holKernel_nonneg ha.le)).trans_eq
      (mul_comm _ _)
  rw [(Set.Ioc_union_Ioi_eq_Ioi hu.le).symm, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint_all.mono_set Set.Ioc_subset_Ioi_self)
    (hint_all.mono_set (Set.Ioi_subset_Ioi hu.le))]
  have h1_eq : ∫ a in Set.Ioc (0 : ℝ) u, holKernel a * signTrunc a u =
      ∫ a in (0 : ℝ)..u, a * holKernel a := by
    rw [intervalIntegral.integral_of_le hu.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
    rw [signTrunc_def, abs_of_pos hu, Real.sign_of_pos hu, mul_one, min_eq_right ha.2, mul_comm]
  have h1_val : ∫ a in (0 : ℝ)..u, a * holKernel a =
      (1 - Real.exp (-u - u ^ 2 / 2)) - u * (1 + u) * Real.exp (-u - u ^ 2 / 2) := by
    let F₁ : ℝ → ℝ := fun a ↦
      (1 - Real.exp (-a - a ^ 2 / 2)) - a * (1 + a) * Real.exp (-a - a ^ 2 / 2)
    have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F₁ (a * holKernel a) a := fun a _ ↦
      (((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_exp_neg_sub_half_sq a)).sub
        (((hasDerivAt_id a).mul ((hasDerivAt_const a (1 : ℝ)).add (hasDerivAt_id a))).mul
          (hasDerivAt_exp_neg_sub_half_sq a))).congr_deriv (by dsimp [holKernel]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by dsimp [holKernel]; fun_prop : Continuous fun a ↦ a * holKernel a).intervalIntegrable
        0 u)]
    simp [F₁]
  have h2_eq : ∫ a in Set.Ioi u, holKernel a * signTrunc a u =
      u * ∫ a in Set.Ioi u, holKernel a := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    rw [signTrunc_def, abs_of_pos hu, Real.sign_of_pos hu, mul_one, min_eq_left ha.le, mul_comm]
  have h2_val : ∫ a in Set.Ioi u, holKernel a = (1 + u) * Real.exp (-u - u ^ 2 / 2) := by
    let F₂ : ℝ → ℝ := fun a ↦ -((1 + a) * Real.exp (-a - a ^ 2 / 2))
    have htend : Tendsto (fun a : ℝ ↦ (1 + a) * Real.exp (-a - a ^ 2 / 2)) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun a : ℝ ↦ 2 * Real.exp (-a)) ?_ (by
        have ht : Tendsto (fun a : ℝ ↦ 2 * Real.exp (-a)) atTop (nhds (2 * 0)) :=
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
        simpa only [mul_zero] using ht)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : 1 + a ≤ 2 * Real.exp (a ^ 2 / 2) := by
        have := Real.add_one_le_exp (a ^ 2 / 2); nlinarith [sq_nonneg (a - 1)]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hderiv : ∀ a ∈ Set.Ici u, HasDerivAt F₂ (holKernel a) a := fun a _ ↦
      (((hasDerivAt_const a (1 : ℝ)).add (hasDerivAt_id a)).mul
        (hasDerivAt_exp_neg_sub_half_sq a)).neg.congr_deriv (by dsimp [holKernel]; ring)
    have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun a ha ↦ holKernel_nonneg (hu.le.trans (Set.mem_Ioi.mp ha).le))
      (by simpa only [F₂, neg_zero] using htend.neg)
    rw [hI]; dsimp [F₂]; ring
  rw [h1_eq, h1_val, h2_eq, h2_val]; ring

private lemma integral_holKernel_mul_signTrunc (u : ℝ) :
    ∫ a in Set.Ioi (0 : ℝ), holKernel a * signTrunc a u =
      Real.sign u * (1 - Real.exp (-|u| - u ^ 2 / 2)) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hrew : (fun a : ℝ ↦ holKernel a * signTrunc a u) =
        fun a ↦ -(holKernel a * signTrunc a (-u)) :=
      funext fun a ↦ by rw [signTrunc_neg, mul_neg, neg_neg]
    rw [hrew, integral_neg, integral_holKernel_mul_signTrunc_pos (neg_pos.mpr hu),
      Real.sign_of_neg hu, abs_of_neg hu, neg_sq]; ring
  · simp
  · rw [integral_holKernel_mul_signTrunc_pos hu, Real.sign_of_pos hu, abs_of_pos hu, one_mul]

end AnalyticKernel

/-! ### 2. Heavy-on-left and conditionally symmetric random variables -/

section HeavyOnLeftDefs

variable {Ω : Type*}

/-- A real random variable `X` is *heavy on left* under `μ` (Bercu–Touati 2008) if `X` is
`μ`-integrable, has mean `∫ ω, X ω ∂μ = 0`, and satisfies `∫ ω, signTrunc a (X ω) ∂μ ≤ 0` for
every truncation level `a > 0`. -/
def IsHeavyOnLeft [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  Integrable X μ ∧ (∫ ω, X ω ∂μ = 0) ∧ ∀ a : ℝ, 0 < a → ∫ ω, signTrunc a (X ω) ∂μ ≤ 0

@[simp, grind =]
theorem isHeavyOnLeft_iff [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω} :
    IsHeavyOnLeft X μ ↔
      Integrable X μ ∧ (∫ ω, X ω ∂μ = 0) ∧ ∀ a : ℝ, 0 < a → ∫ ω, signTrunc a (X ω) ∂μ ≤ 0 :=
  Iff.rfl

theorem IsHeavyOnLeft.integrable [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsHeavyOnLeft X μ) : Integrable X μ := h.1

theorem IsHeavyOnLeft.integral_eq_zero [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsHeavyOnLeft X μ) : ∫ ω, X ω ∂μ = 0 := h.2.1

theorem IsHeavyOnLeft.integral_signTrunc_nonpos [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsHeavyOnLeft X μ) {a : ℝ} (ha : 0 < a) : ∫ ω, signTrunc a (X ω) ∂μ ≤ 0 := h.2.2 a ha

/-- Almost-everywhere congruence for `ProbabilityTheory.IsHeavyOnLeft`. -/
theorem IsHeavyOnLeft.congr [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : IsHeavyOnLeft X μ) (hXY : X =ᵐ[μ] Y) : IsHeavyOnLeft Y μ :=
  ⟨hX.integrable.congr hXY, (integral_congr_ae hXY).symm.trans hX.integral_eq_zero,
    fun a ha ↦ (integral_congr_ae (hXY.mono fun _ hω ↦ congrArg (signTrunc a) hω)).symm.le.trans
      (hX.integral_signTrunc_nonpos ha)⟩

/-- Any integrable symmetrically distributed random variable (`IdentDistrib X (-X) μ μ`) is heavy
on left. -/
theorem IsHeavyOnLeft.of_identDistrib_neg [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    (hX : Integrable X μ) (hsym : IdentDistrib X (-X) μ μ) : IsHeavyOnLeft X μ := by
  have hint0 : ∫ ω, X ω ∂μ = 0 := by
    have h := hsym.integral_eq; simp only [Pi.neg_apply, integral_neg] at h; linarith
  refine ⟨hX, hint0, fun a _ ↦ ?_⟩
  have h := (hsym.comp (measurable_signTrunc a)).integral_eq
  rw [show (fun ω ↦ (signTrunc a ∘ (-X)) ω) = fun ω ↦ -signTrunc a (X ω) by ext ω; simp,
    integral_neg] at h
  change ∫ ω, signTrunc a (X ω) ∂μ = -∫ ω, signTrunc a (X ω) ∂μ at h
  linarith

/-- Distributional invariance of `ProbabilityTheory.IsHeavyOnLeft`. -/
theorem IdentDistrib.isHeavyOnLeft_iff {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (h : IdentDistrib X Y μ ν) : IsHeavyOnLeft X μ ↔ IsHeavyOnLeft Y ν :=
  ⟨fun hL ↦ ⟨h.integrable_iff.mp hL.integrable, h.integral_eq.symm.trans hL.integral_eq_zero,
      fun a ha ↦ (h.comp (measurable_signTrunc a)).integral_eq.symm.le.trans
        (hL.integral_signTrunc_nonpos ha)⟩,
   fun hL ↦ ⟨h.integrable_iff.mpr hL.integrable, h.integral_eq.trans hL.integral_eq_zero,
      fun a ha ↦ (h.comp (measurable_signTrunc a)).integral_eq.le.trans
        (hL.integral_signTrunc_nonpos ha)⟩⟩

private lemma integral_exp_mul_sub_half_sq_le_measureReal_univ [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hneg : ∀ a : ℝ, 0 < a → ∫ ω, signTrunc a (X ω) ∂μ ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (t * X ω - t ^ 2 / 2 * (X ω) ^ 2) ∂μ ≤ μ.real Set.univ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Measure.real]
  let Y : Ω → ℝ := hX.mk X
  have hY_meas : Measurable Y := hX.measurable_mk
  have hXY : X =ᵐ[μ] Y := hX.ae_eq_mk
  have hcongr : ∫ ω, Real.exp (t * X ω - t ^ 2 / 2 * (X ω) ^ 2) ∂μ =
      ∫ ω, Real.exp (t * Y ω - t ^ 2 / 2 * (Y ω) ^ 2) ∂μ :=
    integral_congr_ae (hXY.mono fun ω hω ↦ by simp only [hω])
  rw [hcongr]
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : Ω → ℝ → ℝ := fun ω a ↦ holKernel a * signTrunc a (t * Y ω)
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    have hdom : Integrable (fun p : Ω × ℝ ↦ p.2 * holKernel p.2) (μ.prod ν) :=
      ((integrable_const (1 : ℝ)).mul_prod integrableOn_mul_holKernel_Ioi).congr
        (ae_of_all _ fun p ↦ by simp)
    refine hdom.mono' (((by unfold holKernel; fun_prop : Measurable holKernel).comp
      measurable_snd).mul (measurable_signTrunc_uncurry.comp
        (measurable_snd.prodMk ((hY_meas.comp measurable_fst).const_mul t)))).aestronglyMeasurable
      ?_
    have h_ae : ∀ᵐ p : Ω × ℝ ∂(μ.prod ν), 0 < p.2 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
      exact ae_of_all _ fun _ ↦ ae_restrict_mem measurableSet_Ioi
    filter_upwards [h_ae] with p hp
    dsimp only [Function.uncurry, F, Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (holKernel_nonneg hp.le)]
    exact (mul_le_mul_of_nonneg_left (abs_signTrunc_le hp.le _)
      (holKernel_nonneg hp.le)).trans_eq (mul_comm _ _)
  have hpsi_int : Integrable (fun ω ↦ ∫ a, F ω a ∂ν) μ := hF_int.integral_prod_left
  have hpsi_nonpos : ∫ ω, (∫ a, F ω a ∂ν) ∂μ ≤ 0 := by
    rw [integral_integral_swap hF_int]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [show (fun ω ↦ F ω a) = fun ω ↦ (holKernel a * t) * signTrunc (a / t) (Y ω) by
      ext ω; dsimp [F]; rw [signTrunc_mul_pos ht_pos (Y ω)]; ring, integral_const_mul]
    have htrunc_le : ∫ ω, signTrunc (a / t) (Y ω) ∂μ ≤ 0 := by
      rw [← integral_congr_ae (hXY.mono fun ω hω ↦ congrArg (signTrunc (a / t)) hω)]
      exact hneg (a / t) (div_pos ha ht_pos)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (holKernel_nonneg ha.le) ht_pos.le) htrunc_le
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * Y ω - t ^ 2 / 2 * (Y ω) ^ 2)) μ :=
    (integrable_const (Real.exp (1 / 2))).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_mul_sub_half_sq_le t (Y ω))
  have hpt : ∀ ω, Real.exp (t * Y ω - t ^ 2 / 2 * (Y ω) ^ 2) ≤ 1 + ∫ a, F ω a ∂ν := fun ω ↦ by
    rw [show t * Y ω - t ^ 2 / 2 * (Y ω) ^ 2 = (t * Y ω) - (t * Y ω) ^ 2 / 2 by ring,
      show ∫ a, F ω a ∂ν = Real.sign (t * Y ω) * (1 - Real.exp (-|t * Y ω| - (t * Y ω) ^ 2 / 2))
        from integral_holKernel_mul_signTrunc (t * Y ω)]
    exact exp_sub_half_sq_le_one_add_sign_mul (t * Y ω)
  calc ∫ ω, Real.exp (t * Y ω - t ^ 2 / 2 * (Y ω) ^ 2) ∂μ
      ≤ ∫ ω, (1 + ∫ a, F ω a ∂ν) ∂μ :=
        integral_mono hexp_int ((integrable_const (1 : ℝ)).add hpsi_int) hpt
    _ = μ.real Set.univ + ∫ ω, (∫ a, F ω a ∂ν) ∂μ := by
        rw [integral_add (integrable_const 1) hpsi_int, integral_const, smul_eq_mul, mul_one]
    _ ≤ μ.real Set.univ := by linarith

/-- **Bercu–Touati single-step exponential inequality**: if `X` is heavy on left under a
probability measure `μ`, then `∫ ω, exp (t * X ω - t ^ 2 / 2 * (X ω) ^ 2) ∂μ ≤ 1` for `t ≥ 0`. -/
theorem IsHeavyOnLeft.integral_exp_mul_sub_half_sq_le_one [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : IsHeavyOnLeft X μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (t * X ω - t ^ 2 / 2 * (X ω) ^ 2) ∂μ ≤ 1 := by
  simpa only [probReal_univ] using
    integral_exp_mul_sub_half_sq_le_measureReal_univ hX.integrable.aemeasurable
      (fun a ha ↦ hX.integral_signTrunc_nonpos ha) ht

/-- A real random variable `X` is *conditionally symmetric* given a sub-σ-algebra `m` under `μ`
if for every `m`-measurable event `s` and Borel set `B`,
`μ (s ∩ X ⁻¹' B) = μ (s ∩ (-X) ⁻¹' B)`. -/
def IsCondSymmetric {m₀ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (μ : @Measure Ω m₀) (X : Ω → ℝ) : Prop :=
  ∀ s, MeasurableSet[m] s → ∀ B : Set ℝ, MeasurableSet B →
    μ (s ∩ X ⁻¹' B) = μ (s ∩ (fun ω ↦ -X ω) ⁻¹' B)

@[simp, grind =]
theorem isCondSymmetric_iff {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀} {X : Ω → ℝ} :
    IsCondSymmetric m μ X ↔
      ∀ s, MeasurableSet[m] s → ∀ B : Set ℝ, MeasurableSet B →
        μ (s ∩ X ⁻¹' B) = μ (s ∩ (fun ω ↦ -X ω) ⁻¹' B) :=
  Iff.rfl

/-- Conditional symmetry implies `IdentDistrib X (-X) (μ.restrict s) (μ.restrict s)` for every
`m`-measurable set `s`. -/
theorem IsCondSymmetric.identDistrib_restrict {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    {X : Ω → ℝ} (hm : m ≤ m₀) (hX : @AEMeasurable Ω ℝ _ m₀ X μ) (hsym : IsCondSymmetric m μ X)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    @IdentDistrib Ω Ω ℝ m₀ m₀ _ X (-X) (μ.restrict s) (μ.restrict s) := by
  let _ : MeasurableSpace Ω := m₀
  refine ⟨hX.restrict, hX.neg.restrict, ?_⟩
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hX.restrict hB,
    Measure.map_apply_of_aemeasurable hX.neg.restrict hB,
    Measure.restrict_apply' (hm s hs), Measure.restrict_apply' (hm s hs),
    Set.inter_comm _ s, Set.inter_comm _ s]
  exact hsym s hs B hB

/-- For a conditionally symmetric random variable `X` given `m ≤ m₀` and any odd measurable
function `g : ℝ → ℝ` with `g ∘ X` integrable, `μ[g ∘ X | m] =ᵐ[μ] 0`. -/
theorem IsCondSymmetric.condExp_comp_odd_ae_eq_zero {m₀ m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : @Measure Ω m₀} [@SigmaFinite Ω m (μ.trim hm)] {X : Ω → ℝ}
    (hX : @AEMeasurable Ω ℝ _ m₀ X μ) (hsym : IsCondSymmetric m μ X) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_odd : ∀ x, g (-x) = -g x)
    (hg_int : Integrable[m₀] (fun ω ↦ g (X ω)) μ) : μ[fun ω ↦ g (X ω) | m] =ᵐ[μ] 0 := by
  let _ : MeasurableSpace Ω := m₀
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hg_int (fun _ _ _ ↦ integrableOn_zero) ?_
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  intro s hs _
  rw [integral_zero]
  have h := ((hsym.identDistrib_restrict hm hX hs).comp hg_meas).integral_eq
  rw [show (g ∘ (-X)) = fun ω ↦ -g (X ω) by ext ω; simp [Function.comp, hg_odd], integral_neg] at h
  change ∫ ω in s, g (X ω) ∂μ = -∫ ω in s, g (X ω) ∂μ at h
  linarith

/-- A discrete-time real process `ξ` is *conditionally heavy on left* with respect to `(ℱ, μ)` if
it is a martingale-difference sequence and `μ[signTrunc a (ξ n) | ℱ n] ≤ᵐ[μ] 0` for all `n` and
`a > 0`. -/
def IsCondHeavyOnLeft {m₀ : MeasurableSpace Ω} (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀)
    (μ : Measure Ω) : Prop :=
  IsMartingaleDifference ξ ℱ μ ∧
    ∀ n : ℕ, ∀ a : ℝ, 0 < a → μ[fun ω ↦ signTrunc a (ξ n ω) | ℱ n] ≤ᵐ[μ] 0

@[simp, grind =]
theorem isCondHeavyOnLeft_iff {m₀ : MeasurableSpace Ω} {ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀}
    {μ : Measure Ω} :
    IsCondHeavyOnLeft ξ ℱ μ ↔
      IsMartingaleDifference ξ ℱ μ ∧
        ∀ n : ℕ, ∀ a : ℝ, 0 < a → μ[fun ω ↦ signTrunc a (ξ n ω) | ℱ n] ≤ᵐ[μ] 0 :=
  Iff.rfl

theorem IsCondHeavyOnLeft.isMartingaleDifference {m₀ : MeasurableSpace Ω} {ξ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} (h : IsCondHeavyOnLeft ξ ℱ μ) :
    IsMartingaleDifference ξ ℱ μ := h.1

theorem IsCondHeavyOnLeft.condExp_signTrunc_nonpos {m₀ : MeasurableSpace Ω} {ξ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} (h : IsCondHeavyOnLeft ξ ℱ μ) (n : ℕ) {a : ℝ}
    (ha : 0 < a) : μ[fun ω ↦ signTrunc a (ξ n ω) | ℱ n] ≤ᵐ[μ] 0 := h.2 n a ha

/-- Every adapted integrable conditionally symmetric process on a `σ`-finite filtration is
conditionally heavy on left (and in particular a martingale-difference sequence). -/
theorem isCondHeavyOnLeft_of_isCondSymmetric {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {μ : @Measure Ω m₀} [SigmaFiniteFiltration μ ℱ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hint : ∀ n, Integrable[m₀] (ξ n) μ)
    (hsym : ∀ n, IsCondSymmetric (ℱ n) μ (ξ n)) : IsCondHeavyOnLeft ξ ℱ μ := by
  let _ : MeasurableSpace Ω := m₀
  refine ⟨isMartingaleDifference_iff.mpr ⟨hmeas, hint, fun n ↦ ?_⟩, fun n a ha ↦ ?_⟩
  · exact (hsym n).condExp_comp_odd_ae_eq_zero (ℱ.le n) (hint n).aemeasurable measurable_id
      (fun _ ↦ rfl) (hint n)
  · have hint_tr : Integrable (fun ω ↦ signTrunc a (ξ n ω)) μ :=
      (hint n).mono
        ((measurable_signTrunc a).comp_aemeasurable (hint n).aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_signTrunc_le_abs ha.le (ξ n ω))
    exact ((hsym n).condExp_comp_odd_ae_eq_zero (ℱ.le n) (hint n).aemeasurable
      (measurable_signTrunc a) (signTrunc_neg a) hint_tr).le

end HeavyOnLeftDefs

/-! ### 3. Bercu–Touati exponential supermartingale -/

section HeavyOnLeftSupermartingale

variable {Ω : Type*}

/-- The quadratic variation of `martingaleSum ξ` equals `∑ k ∈ Finset.range n, (ξ k ω) ^ 2`. -/
@[simp, grind =]
theorem quadraticVariation_martingaleSum_eq_sum_sq (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    quadraticVariation (martingaleSum ξ) n ω = ∑ k ∈ Finset.range n, (ξ k ω) ^ 2 := by
  simp [quadraticVariation_def, martingaleSum_succ, Real.norm_eq_abs, sq_abs]

/-- The Bercu–Touati exponential process `ℰ_n(t) = exp (t * M_n - t ^ 2 / 2 * [M]_n)`. -/
noncomputable def heavyOnLeftExpProcess (ξ : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (t * martingaleSum ξ n ω - t ^ 2 / 2 * quadraticVariation (martingaleSum ξ) n ω)

/-- Definitional unfolding of `ProbabilityTheory.heavyOnLeftExpProcess`. -/
theorem heavyOnLeftExpProcess_def (ξ : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    heavyOnLeftExpProcess ξ t n ω =
      Real.exp (t * martingaleSum ξ n ω - t ^ 2 / 2 * quadraticVariation (martingaleSum ξ) n ω) :=
  rfl

@[simp, grind =]
theorem heavyOnLeftExpProcess_zero (ξ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    heavyOnLeftExpProcess ξ t 0 ω = 1 := by simp [heavyOnLeftExpProcess_def]

@[simp, grind =]
theorem heavyOnLeftExpProcess_succ (ξ : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    heavyOnLeftExpProcess ξ t (n + 1) ω =
      heavyOnLeftExpProcess ξ t n ω * Real.exp (t * ξ n ω - t ^ 2 / 2 * (ξ n ω) ^ 2) := by
  simp only [heavyOnLeftExpProcess_def, martingaleSum_succ, quadraticVariation_succ,
    add_sub_cancel_left, Real.norm_eq_abs, sq_abs, ← Real.exp_add]
  congr 1; ring

theorem heavyOnLeftExpProcess_pos (ξ : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    0 < heavyOnLeftExpProcess ξ t n ω := Real.exp_pos _

theorem heavyOnLeftExpProcess_le (ξ : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    heavyOnLeftExpProcess ξ t n ω ≤ Real.exp ((n : ℝ) / 2) := by
  rw [heavyOnLeftExpProcess_def, martingaleSum_def, quadraticVariation_martingaleSum_eq_sum_sq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Real.exp_le_exp.mpr ?_
  calc ∑ k ∈ Finset.range n, (t * ξ k ω - t ^ 2 / 2 * (ξ k ω) ^ 2)
      ≤ ∑ _k ∈ Finset.range n, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (t * ξ k ω - 1)]
    _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma stronglyMeasurable_martingaleSum {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {ξ : ℕ → Ω → ℝ} (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (martingaleSum ξ n) := by
  rw [show martingaleSum ξ n = ∑ k ∈ Finset.range n, ξ k by ext ω; simp [martingaleSum_def]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    (hmeas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma stronglyMeasurable_quadraticVariation_martingaleSum {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (quadraticVariation (martingaleSum ξ) n) := by
  rw [show quadraticVariation (martingaleSum ξ) n =
      ∑ k ∈ Finset.range n, fun ω ↦ (ξ k ω) ^ 2 by
    ext ω; simp [quadraticVariation_martingaleSum_eq_sum_sq]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    ((hmeas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).pow 2

theorem stronglyAdapted_heavyOnLeftExpProcess {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {ξ : ℕ → Ω → ℝ} (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (t : ℝ) :
    StronglyAdapted ℱ (heavyOnLeftExpProcess ξ t) := fun n ↦
  Real.continuous_exp.comp_stronglyMeasurable
    (((stronglyMeasurable_martingaleSum hmeas n).const_mul t).sub
      ((stronglyMeasurable_quadraticVariation_martingaleSum hmeas n).const_mul (t ^ 2 / 2)))

theorem integrable_heavyOnLeftExpProcess {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (t : ℝ) (n : ℕ) :
    Integrable (heavyOnLeftExpProcess ξ t n) μ :=
  (integrable_const (Real.exp ((n : ℝ) / 2))).mono'
    ((stronglyAdapted_heavyOnLeftExpProcess hmeas t n).mono (ℱ.le n)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (heavyOnLeftExpProcess_pos ξ t n ω).le]
      exact heavyOnLeftExpProcess_le ξ t n ω)

private lemma integrable_exp_step [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : StronglyMeasurable X) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω - t ^ 2 / 2 * (X ω) ^ 2)) μ :=
  (integrable_const (Real.exp (1 / 2))).mono'
    (Real.continuous_exp.comp_stronglyMeasurable
      ((hX.const_mul t).sub ((hX.pow 2).const_mul (t ^ 2 / 2)))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_mul_sub_half_sq_le t (X ω))

/-- One-step conditional exponential bound for conditionally heavy-on-left martingale differences:
`μ[exp (t * ξ n - t ^ 2 / 2 * (ξ n) ^ 2) | ℱ n] ≤ᵐ[μ] 1` for all `t ≥ 0` and `n : ℕ`. -/
theorem IsCondHeavyOnLeft.condExp_exp_mul_sub_half_sq_le_one {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ}
    (h : IsCondHeavyOnLeft ξ ℱ μ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    μ[fun ω ↦ Real.exp (t * ξ n ω - t ^ 2 / 2 * (ξ n ω) ^ 2) | ℱ n] ≤ᵐ[μ] 1 := by
  have hξ_m : StronglyMeasurable (ξ n) :=
    (h.isMartingaleDifference.stronglyMeasurable_succ n).mono (ℱ.le (n + 1))
  let g : Ω → ℝ := fun ω ↦ Real.exp (t * ξ n ω - t ^ 2 / 2 * (ξ n ω) ^ 2)
  have hg_int : Integrable g μ := integrable_exp_step hξ_m t
  have hle_trim : μ[g | ℱ n] ≤ᵐ[μ.trim (ℱ.le n)] (fun _ ↦ (1 : ℝ)) := by
    refine ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim (ℱ.le n) stronglyMeasurable_condExp)
      ((integrable_const (1 : ℝ)).trim (ℱ.le n) stronglyMeasurable_const) ?_
    intro s hs _
    rw [← setIntegral_trim (ℱ.le n) stronglyMeasurable_condExp hs,
      ← setIntegral_trim (ℱ.le n) stronglyMeasurable_const hs,
      setIntegral_condExp (ℱ.le n) hg_int hs, setIntegral_const, smul_eq_mul, mul_one]
    have hneg_s : ∀ a : ℝ, 0 < a → ∫ ω, signTrunc a (ξ n ω) ∂(μ.restrict s) ≤ 0 := fun a ha ↦ by
      have hint_tr : Integrable (fun ω ↦ signTrunc a (ξ n ω)) μ :=
        (integrable_const a).mono'
          ((measurable_signTrunc a).comp hξ_m.measurable).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_signTrunc_le ha.le _)
      rw [← setIntegral_condExp (ℱ.le n) hint_tr hs]
      exact setIntegral_nonpos_of_ae_restrict (ae_restrict_of_ae (h.condExp_signTrunc_nonpos n ha))
    simpa only [Measure.real, Measure.restrict_apply_univ] using
      integral_exp_mul_sub_half_sq_le_measureReal_univ hξ_m.measurable.aemeasurable.restrict
        hneg_s ht
  exact ae_of_ae_trim (ℱ.le n) hle_trim

/-- **Bercu–Touati exponential supermartingale theorem**: for a conditionally heavy-on-left
martingale difference sequence `ξ` on a finite measure space and any `t ≥ 0`,
`heavyOnLeftExpProcess ξ t` is a supermartingale with respect to `(ℱ, μ)`. -/
theorem IsCondHeavyOnLeft.supermartingale_heavyOnLeftExpProcess {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ}
    (h : IsCondHeavyOnLeft ξ ℱ μ) {t : ℝ} (ht : 0 ≤ t) :
    Supermartingale (heavyOnLeftExpProcess ξ t) ℱ μ := by
  have hadp := stronglyAdapted_heavyOnLeftExpProcess
    h.isMartingaleDifference.stronglyMeasurable_succ t
  have hint : ∀ n, Integrable (heavyOnLeftExpProcess ξ t n) μ :=
    integrable_heavyOnLeftExpProcess (μ := μ) h.isMartingaleDifference.stronglyMeasurable_succ t
  refine supermartingale_nat hadp hint fun m ↦ ?_
  let g : Ω → ℝ := fun ω ↦ Real.exp (t * ξ m ω - t ^ 2 / 2 * (ξ m ω) ^ 2)
  have hg_int : Integrable g μ :=
    integrable_exp_step ((h.isMartingaleDifference.stronglyMeasurable_succ m).mono (ℱ.le (m + 1))) t
  have hprod : heavyOnLeftExpProcess ξ t (m + 1) = heavyOnLeftExpProcess ξ t m * g := by
    ext ω; exact heavyOnLeftExpProcess_succ ξ t m ω
  rw [hprod]
  have hpull := condExp_mul_of_stronglyMeasurable_left (hadp m) (hprod ▸ hint (m + 1)) hg_int
  filter_upwards [hpull, h.condExp_exp_mul_sub_half_sq_le_one ht m] with ω hp hle
  rw [hp, Pi.mul_apply]
  exact (mul_le_mul_of_nonneg_left hle (heavyOnLeftExpProcess_pos ξ t m ω).le).trans_eq (mul_one _)

/-- On a probability space, the Bercu–Touati exponential process of a conditionally heavy-on-left
martingale difference sequence has expectation at most `1` for all `t ≥ 0` and `n : ℕ`. -/
theorem IsCondHeavyOnLeft.integral_heavyOnLeftExpProcess_le_one {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (h : IsCondHeavyOnLeft ξ ℱ μ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ ω, heavyOnLeftExpProcess ξ t n ω ∂μ ≤ 1 := by
  have hle := (h.supermartingale_heavyOnLeftExpProcess ht).setIntegral_le (Nat.zero_le n)
    MeasurableSet.univ
  simp only [Measure.restrict_univ, heavyOnLeftExpProcess_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at hle
  exact hle

end HeavyOnLeftSupermartingale

/-! ### 4. Canonical self-normalized MGF inequalities -/

section CanonicalSelfNormalized

/-- A pair `(A, V)` satisfies the *one-sided canonical self-normalized exponential assumption*
under `μ` if `A, V` are `AEStronglyMeasurable`, `0 ≤ᵐ[μ] V`, and for every `t ≥ 0`,
`exp (t * A - t ^ 2 / 2 * V)` is `μ`-integrable with integral at most `1`. -/
structure HasOneSidedCanonicalSelfNormalizedMGF {Ω : Type*} [MeasurableSpace Ω]
    (A V : Ω → ℝ) (μ : Measure Ω) : Prop where
  /-- `A` is a.e. strongly measurable under `μ`. -/
  aestronglyMeasurable_left : AEStronglyMeasurable A μ
  /-- `V` is a.e. strongly measurable under `μ`. -/
  aestronglyMeasurable_right : AEStronglyMeasurable V μ
  /-- `V` is nonnegative `μ`-almost everywhere. -/
  ae_nonneg_right : 0 ≤ᵐ[μ] V
  /-- Integrability of the canonical exponential tilt for all `t ≥ 0`. -/
  integrable_exp : ∀ t : ℝ, 0 ≤ t →
    Integrable (fun ω ↦ Real.exp (t * A ω - t ^ 2 / 2 * V ω)) μ
  /-- Unit upper bound on the integral of the canonical exponential tilt for all `t ≥ 0`. -/
  integral_exp_le_one : ∀ t : ℝ, 0 ≤ t →
    ∫ ω, Real.exp (t * A ω - t ^ 2 / 2 * V ω) ∂μ ≤ 1

@[simp, grind =]
theorem hasOneSidedCanonicalSelfNormalizedMGF_iff {Ω : Type*} [MeasurableSpace Ω]
    {A V : Ω → ℝ} {μ : Measure Ω} :
    HasOneSidedCanonicalSelfNormalizedMGF A V μ ↔
      AEStronglyMeasurable A μ ∧ AEStronglyMeasurable V μ ∧ (0 ≤ᵐ[μ] V) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun ω ↦ Real.exp (t * A ω - t ^ 2 / 2 * V ω)) μ) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ ω, Real.exp (t * A ω - t ^ 2 / 2 * V ω) ∂μ ≤ 1) :=
  ⟨fun h ↦ ⟨h.aestronglyMeasurable_left, h.aestronglyMeasurable_right, h.ae_nonneg_right,
      h.integrable_exp, h.integral_exp_le_one⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- A pair `(A, B)` satisfies the *two-sided canonical self-normalized exponential assumption*
(de la Peña–Klass–Lai 2004, de la Peña–Pang 2009) under `μ` if `A, B` are `AEStronglyMeasurable`
and for every `t : ℝ`, `exp (t * A - t ^ 2 / 2 * B ^ 2)` is `μ`-integrable with integral `≤ 1`. -/
structure HasCanonicalSelfNormalizedMGF {Ω : Type*} [MeasurableSpace Ω]
    (A B : Ω → ℝ) (μ : Measure Ω) : Prop where
  /-- `A` is a.e. strongly measurable under `μ`. -/
  aestronglyMeasurable_left : AEStronglyMeasurable A μ
  /-- `B` is a.e. strongly measurable under `μ`. -/
  aestronglyMeasurable_right : AEStronglyMeasurable B μ
  /-- Integrability of the canonical exponential tilt for all `t : ℝ`. -/
  integrable_exp : ∀ t : ℝ,
    Integrable (fun ω ↦ Real.exp (t * A ω - t ^ 2 / 2 * (B ω) ^ 2)) μ
  /-- Unit upper bound on the integral of the canonical exponential tilt for all `t : ℝ`. -/
  integral_exp_le_one : ∀ t : ℝ,
    ∫ ω, Real.exp (t * A ω - t ^ 2 / 2 * (B ω) ^ 2) ∂μ ≤ 1

@[simp, grind =]
theorem hasCanonicalSelfNormalizedMGF_iff {Ω : Type*} [MeasurableSpace Ω]
    {A B : Ω → ℝ} {μ : Measure Ω} :
    HasCanonicalSelfNormalizedMGF A B μ ↔
      AEStronglyMeasurable A μ ∧ AEStronglyMeasurable B μ ∧
      (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * A ω - t ^ 2 / 2 * (B ω) ^ 2)) μ) ∧
      (∀ t : ℝ, ∫ ω, Real.exp (t * A ω - t ^ 2 / 2 * (B ω) ^ 2) ∂μ ≤ 1) :=
  ⟨fun h ↦ ⟨h.aestronglyMeasurable_left, h.aestronglyMeasurable_right, h.integrable_exp,
      h.integral_exp_le_one⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every conditionally heavy-on-left martingale difference sequence induces a one-sided canonical
self-normalized pair `(martingaleSum ξ n, quadraticVariation (martingaleSum ξ) n)`. -/
theorem IsCondHeavyOnLeft.hasOneSidedCanonicalSelfNormalizedMGF {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (h : IsCondHeavyOnLeft ξ ℱ μ) (n : ℕ) :
    HasOneSidedCanonicalSelfNormalizedMGF (martingaleSum ξ n)
      (quadraticVariation (martingaleSum ξ) n) μ where
  aestronglyMeasurable_left :=
    ((stronglyMeasurable_martingaleSum h.isMartingaleDifference.stronglyMeasurable_succ n).mono
      (ℱ.le n)).aestronglyMeasurable
  aestronglyMeasurable_right :=
    ((stronglyMeasurable_quadraticVariation_martingaleSum
      h.isMartingaleDifference.stronglyMeasurable_succ n).mono (ℱ.le n)).aestronglyMeasurable
  ae_nonneg_right := ae_of_all _ fun ω ↦ quadraticVariation_nonneg _ n ω
  integrable_exp t _ := integrable_heavyOnLeftExpProcess
    h.isMartingaleDifference.stronglyMeasurable_succ t n
  integral_exp_le_one _ ht := h.integral_heavyOnLeftExpProcess_le_one ht n

/-- A finite family of mutually independent heavy-on-left random variables induces a one-sided
canonical self-normalized pair `(∑ i, X i, ∑ i, (X i) ^ 2)`. -/
theorem hasOneSidedCanonicalSelfNormalizedMGF_of_iIndepFun_isHeavyOnLeft {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_hol : ∀ i, IsHeavyOnLeft (X i) μ) :
    HasOneSidedCanonicalSelfNormalizedMGF (fun ω ↦ ∑ i : ι, X i ω)
      (fun ω ↦ ∑ i : ι, (X i ω) ^ 2) μ where
  aestronglyMeasurable_left :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (h_hol i).integrable.aestronglyMeasurable
  aestronglyMeasurable_right :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (continuous_pow 2).comp_aestronglyMeasurable (h_hol i).integrable.aestronglyMeasurable
  ae_nonneg_right := ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  integrable_exp t _ := by
    have h1 : AEStronglyMeasurable (fun ω ↦ ∑ i : ι, X i ω) μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (h_hol i).integrable.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω ↦ ∑ i : ι, (X i ω) ^ 2) μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (continuous_pow 2).comp_aestronglyMeasurable (h_hol i).integrable.aestronglyMeasurable
    refine (integrable_const (Real.exp ((Fintype.card ι : ℝ) / 2))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((h1.const_mul t).sub (h2.const_mul (t ^ 2 / 2))))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ i : ι, (t * X i ω - t ^ 2 / 2 * (X i ω) ^ 2)
        ≤ ∑ _i : ι, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (t * X i ω - 1)]
      _ = (Fintype.card ι : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  integral_exp_le_one t ht := by
    let g : ℝ → ℝ := fun u ↦ Real.exp (t * u - t ^ 2 / 2 * u ^ 2)
    have hprod : ∀ ω, Real.exp (t * (∑ i : ι, X i ω) - t ^ 2 / 2 * (∑ i : ι, (X i ω) ^ 2)) =
        ∏ i : ι, g (X i ω) := fun ω ↦ by
      dsimp [g]; rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [hprod]
    rw [h_indep.integral_fun_prod_comp (fun i ↦ (h_hol i).integrable.aemeasurable)
      (fun _ ↦ (by dsimp [g]; fun_prop : Measurable g).aestronglyMeasurable)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun i _ ↦ (h_hol i).integral_exp_mul_sub_half_sq_le_one ht

private lemma integral_mul_le_of_rpow_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g)
    (hfp : Integrable (fun ω ↦ (f ω) ^ p) μ) (hgq : Integrable (fun ω ↦ (g ω) ^ q) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧
      ∫ ω, f ω * g ω ∂μ ≤ (∫ ω, (f ω) ^ p ∂μ) ^ (1 / p) * (∫ ω, (g ω) ^ q ∂μ) ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hmem_f : MemLp f (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hf_meas (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
    exact hfp.congr (hf_nn.mono fun ω hω ↦ by
      change (f ω) ^ p = ‖f ω‖ ^ p; rw [Real.norm_of_nonneg hω])
  have hmem_g : MemLp g (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff hg_meas (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
    exact hgq.congr (hg_nn.mono fun ω hω ↦ by
      change (g ω) ^ q = ‖g ω‖ ^ q; rw [Real.norm_of_nonneg hω])
  have htr : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  exact ⟨memLp_one_iff_integrable.mp (hmem_f.mul hmem_g),
    integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn hmem_f hmem_g⟩

private lemma gaussian_exponent_identity {a b v t : ℝ} (hs : v + b ≠ 0) :
    -(b / 2) * t ^ 2 + (t * a - t ^ 2 / 2 * v) =
      a ^ 2 / (2 * (v + b)) + -((v + b) / 2) * (t - a / (v + b)) ^ 2 := by
  field_simp [hs]; ring

/-- Shared Gaussian-kernel completion-of-square rewrite helper. -/
private lemma gaussian_kernel_eq {y a v : ℝ} (hs : v + y ^ 2 ≠ 0) (t : ℝ) :
    (y / Real.sqrt (2 * Real.pi)) * Real.exp (-(y ^ 2 / 2) * t ^ 2) *
      Real.exp (t * a - t ^ 2 / 2 * v) =
    ((y / Real.sqrt (2 * Real.pi)) * Real.exp (a ^ 2 / (2 * (v + y ^ 2)))) *
      Real.exp (-((v + y ^ 2) / 2) * (t - a / (v + y ^ 2)) ^ 2) := by
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; exact gaussian_exponent_identity hs

/-- Shared Tonelli helper for Gaussian-mixture self-normalized bounds over any domain `ν` of `t`. -/
private lemma lintegral_gaussian_mixture_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ν : Measure ℝ} [SFinite ν] {A' V' : Ω → ℝ}
    (hA' : Measurable A') (hV' : Measurable V') {y : ℝ} (hy : 0 < y)
    (hmgf : ∀ᵐ t ∂ν,
      Integrable (fun ω ↦ Real.exp (t * A' ω - t ^ 2 / 2 * V' ω)) μ ∧
      ∫ ω, Real.exp (t * A' ω - t ^ 2 / 2 * V' ω) ∂μ ≤ 1) :
    ∫⁻ ω, (∫⁻ t, ENNReal.ofReal ((y / Real.sqrt (2 * Real.pi)) * Real.exp (-(y ^ 2 / 2) * t ^ 2) *
        Real.exp (t * A' ω - t ^ 2 / 2 * V' ω)) ∂ν) ∂μ ≤
      ∫⁻ t, ENNReal.ofReal ((y / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(y ^ 2 / 2) * t ^ 2)) ∂ν := by
  let K : Ω × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((y / Real.sqrt (2 * Real.pi)) * Real.exp (-(y ^ 2 / 2) * p.2 ^ 2) *
      Real.exp (p.2 * A' p.1 - p.2 ^ 2 / 2 * V' p.1))
  have hK_meas : Measurable K := ENNReal.measurable_ofReal.comp
    (((measurable_const.mul ((measurable_snd.pow_const 2).const_mul _).exp)).mul
      (((measurable_snd.mul (hA'.comp measurable_fst)).sub
        (((measurable_snd.pow_const 2).div_const 2).mul (hV'.comp measurable_fst))).exp))
  rw [lintegral_lintegral_swap hK_meas.aemeasurable]
  refine lintegral_mono_ae (hmgf.mono fun t ⟨hint, hle⟩ ↦ ?_)
  have hpull : (fun ω ↦ K (ω, t)) = fun ω ↦
      ENNReal.ofReal ((y / Real.sqrt (2 * Real.pi)) * Real.exp (-(y ^ 2 / 2) * t ^ 2)) *
        ENNReal.ofReal (Real.exp (t * A' ω - t ^ 2 / 2 * V' ω)) := by
    ext ω; dsimp [K]; rw [ENNReal.ofReal_mul (by positivity)]
  rw [hpull, lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one)
    (by positivity)).trans_eq (mul_one _)

private lemma lintegral_gaussian_density_univ {y : ℝ} (hy : 0 < y) :
    ∫⁻ t, ENNReal.ofReal ((y / Real.sqrt (2 * Real.pi)) *
      Real.exp (-(y ^ 2 / 2) * t ^ 2)) ∂volume = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)
      (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_gaussian (y ^ 2 / 2),
    show Real.pi / (y ^ 2 / 2) = 2 * Real.pi / y ^ 2 by field_simp [hy.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_sq hy.le,
    show y / Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) / y) = 1 by
      field_simp [hy.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne'],
    ENNReal.ofReal_one]

private lemma lintegral_gaussian_density_Ioi {y : ℝ} (hy : 0 < y) :
    ∫⁻ t, ENNReal.ofReal ((y / Real.sqrt (2 * Real.pi)) *
      Real.exp (-(y ^ 2 / 2) * t ^ 2)) ∂(volume.restrict (Set.Ioi 0)) = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_mul_sq (by positivity)).integrableOn.const_mul _)
      (ae_of_all _ fun _ ↦ by positivity)]
  congr 1
  rw [integral_const_mul, integral_gaussian_Ioi (y ^ 2 / 2),
    show Real.pi / (y ^ 2 / 2) = 2 * Real.pi / y ^ 2 by field_simp [hy.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_sq hy.le]
  field_simp [hy.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

section OneSidedBounds

variable {Ω : Type*} [MeasurableSpace Ω] {A V : Ω → ℝ} {μ : Measure Ω}

/-- Any measure supporting a `HasOneSidedCanonicalSelfNormalizedMGF` pair is finite. -/
theorem HasOneSidedCanonicalSelfNormalizedMGF.isFiniteMeasure
    (h : HasOneSidedCanonicalSelfNormalizedMGF A V μ) : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).mp <| by
    simpa only [zero_mul, sq, zero_div, sub_zero, Real.exp_zero] using h.integrable_exp 0 le_rfl

/-- Joint upper tail bound: for `x ≥ 0`, `v > 0`,
`μ.real {ω | x ≤ A ω ∧ V ω ≤ v ^ 2} ≤ exp (-x ^ 2 / (2 * v ^ 2))`. -/
theorem HasOneSidedCanonicalSelfNormalizedMGF.measureReal_ge_and_le_sq_le_exp
    (h : HasOneSidedCanonicalSelfNormalizedMGF A V μ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real {ω | x ≤ A ω ∧ V ω ≤ v ^ 2} ≤ Real.exp (-(x ^ 2 / (2 * v ^ 2))) := by
  let _ := h.isFiniteMeasure
  set t : ℝ := x / v ^ 2
  set c : ℝ := Real.exp (x ^ 2 / (2 * v ^ 2))
  have hsub : {ω | x ≤ A ω ∧ V ω ≤ v ^ 2} ⊆
      {ω | c ≤ Real.exp (t * A ω - t ^ 2 / 2 * V ω)} := fun ω ⟨hA, hV⟩ ↦ by
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ t)
    have h2 := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ t ^ 2 / 2)
    have hval : t * x - t ^ 2 / 2 * v ^ 2 = x ^ 2 / (2 * v ^ 2) := by
      dsimp [t]; field_simp [hv.ne']; ring
    linarith
  have h1 : c * μ.real {ω | x ≤ A ω ∧ V ω ≤ v ^ 2} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ (Real.exp_pos _).le)
        (h.integrable_exp t (by positivity)) c).trans (h.integral_exp_le_one t (by positivity)))
  exact ((le_div_iff₀' (Real.exp_pos _)).mpr h1).trans_eq (by rw [one_div, Real.exp_neg])

/-- **Bercu–Touati self-normalized infimum inequality**: for `x > 0`, `a ≥ 0`, `b > 0`,
`μ.real {ω | x ≤ A ω / (a + b * V ω)}` is bounded by
`⨅_{p > 1} (∫ exp (-(p - 1) x ^ 2 (a b + b ^ 2 V / 2)) ∂μ) ^ (1 / p)`. -/
theorem HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_add_mul_ge_le_sInf
    (h : HasOneSidedCanonicalSelfNormalizedMGF A V μ)
    {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | x ≤ A ω / (a + b * V ω)} ≤
      sInf ((fun p : ℝ ↦
        (∫ ω, Real.exp (-(p - 1) * x ^ 2 * (a * b + b ^ 2 / 2 * V ω)) ∂μ) ^ (1 / p)) ''
          Set.Ioi 1) := by
  let _ := h.isFiniteMeasure
  refine le_csInf ⟨_, ⟨2, by norm_num, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp1 : (1 : ℝ) < p := hp
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
    dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']; ring⟩
  have hq_pos : 0 < q := hpq.symm.pos
  set t : ℝ := b * x
  have ht_pos : 0 < t := mul_pos hb hx
  let A' := h.aestronglyMeasurable_left.mk A
  let V' := h.aestronglyMeasurable_right.mk V
  have hA'_meas : Measurable A' := h.aestronglyMeasurable_left.stronglyMeasurable_mk.measurable
  have hV'_meas : Measurable V' := h.aestronglyMeasurable_right.stronglyMeasurable_mk.measurable
  have hAA' : A =ᵐ[μ] A' := h.aestronglyMeasurable_left.ae_eq_mk
  have hVV' : V =ᵐ[μ] V' := h.aestronglyMeasurable_right.ae_eq_mk
  let W : Set Ω := {ω | x ≤ A' ω / (a + b * V' ω) ∧ 0 ≤ V' ω}
  have hW_meas : MeasurableSet W := (measurableSet_le measurable_const
      (hA'_meas.div (measurable_const.add (hV'_meas.const_mul b)))).inter
    (measurableSet_le measurable_const hV'_meas)
  have hmeas_le : μ.real {ω | x ≤ A ω / (a + b * V ω)} ≤ μ.real W :=
    ENNReal.toReal_mono (measure_ne_top μ _) <| measure_mono_ae <| by
      filter_upwards [hAA', hVV', h.ae_nonneg_right] with ω hAω hVω hV0 hmem
      exact ⟨by simpa only [Set.mem_ofPred_eq, hAω, hVω] using hmem, hVω ▸ hV0⟩
  let f : Ω → ℝ := fun ω ↦ Real.exp (-x ^ 2 * (a * b + b ^ 2 / 2 * max (V' ω) 0) / q)
  let g : Ω → ℝ := fun ω ↦ Real.exp ((t * A' ω - t ^ 2 / 2 * V' ω) / q)
  have hfp_int : Integrable (fun ω ↦ (f ω) ^ p) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)]
      refine Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_) hpq.pos.le
      have hpos : 0 ≤ x ^ 2 * (a * b + b ^ 2 / 2 * max (V' ω) 0) :=
        mul_nonneg (sq_nonneg x) (add_nonneg (mul_nonneg ha hb.le)
          (mul_nonneg (by positivity) (le_max_right _ _)))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hq_pos.le)
  have hg_pow_eq : (fun ω ↦ (g ω) ^ q) =ᵐ[μ] fun ω ↦ Real.exp (t * A ω - t ^ 2 / 2 * V ω) := by
    filter_upwards [hAA', hVV'] with ω hAω hVω
    change (Real.exp ((t * A' ω - t ^ 2 / 2 * V' ω) / q)) ^ q = _
    rw [← Real.exp_mul, div_mul_cancel₀ _ hq_pos.ne', hAω, hVω]
  obtain ⟨hfg_int, hholder⟩ := integral_mul_le_of_rpow_integrable hpq (by fun_prop) (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hfp_int ((h.integrable_exp t ht_pos.le).congr hg_pow_eq.symm)
  have hind_le : ∀ ω, W.indicator (1 : Ω → ℝ) ω ≤ f ω * g ω := fun ω ↦ by
    by_cases hω : ω ∈ W
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      rcases hω with ⟨hdiv, hV0⟩
      have hden_pos : 0 < a + b * V' ω := by
        rcases eq_or_lt_of_le (by positivity : 0 ≤ a + b * V' ω) with h0 | hpos
        · exfalso; rw [← h0, div_zero] at hdiv; linarith
        · exact hpos
      have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hden_pos).mp hdiv) ht_pos.le
      dsimp only [f, g]
      rw [← Real.exp_add, Real.one_le_exp_iff, max_eq_left hV0, ← add_div]
      exact div_nonneg (by dsimp [t] at h1 ⊢; nlinarith) hq_pos.le
    · rw [Set.indicator_of_notMem hω]; positivity
  have hfp_eq : ∫ ω, (f ω) ^ p ∂μ =
      ∫ ω, Real.exp (-(p - 1) * x ^ 2 * (a * b + b ^ 2 / 2 * V ω)) ∂μ :=
    integral_congr_ae <| by
      filter_upwards [hVV', h.ae_nonneg_right] with ω hVω hV0
      have hV0' : 0 ≤ V ω := hV0
      change (Real.exp (-x ^ 2 * (a * b + b ^ 2 / 2 * max (V' ω) 0) / q)) ^ p = _
      rw [← Real.exp_mul, ← hVω, max_eq_left hV0']
      congr 1; dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']
  have hgq_le : (∫ ω, (g ω) ^ q ∂μ) ^ (1 / q) ≤ 1 := by
    rw [integral_congr_ae hg_pow_eq]
    exact Real.rpow_le_one (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (h.integral_exp_le_one t ht_pos.le) (by positivity)
  calc μ.real {ω | x ≤ A ω / (a + b * V ω)} ≤ μ.real W := hmeas_le
    _ = ∫ ω, W.indicator (1 : Ω → ℝ) ω ∂μ := (integral_indicator_one hW_meas).symm
    _ ≤ ∫ ω, f ω * g ω ∂μ :=
        integral_mono ((integrable_const (1 : ℝ)).indicator hW_meas) hfg_int hind_le
    _ ≤ (∫ ω, (f ω) ^ p ∂μ) ^ (1 / p) * (∫ ω, (g ω) ^ q ∂μ) ^ (1 / q) := hholder
    _ ≤ (∫ ω, (f ω) ^ p ∂μ) ^ (1 / p) * 1 := mul_le_mul_of_nonneg_left hgq_le
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _) _)
    _ = _ := by rw [mul_one, hfp_eq]

/-- **Bercu–Touati truncated self-normalized tail inequality**: for `x > 0`, `a ≥ 0`, `b > 0`,
and `y : ℝ`,
`μ.real {ω | x ≤ A ω / (a + b * V ω) ∧ y ≤ V ω} ≤ exp (-x ^ 2 * (a * b + b ^ 2 * y / 2))`. -/
theorem HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_add_mul_ge_and_ge_le_exp
    (h : HasOneSidedCanonicalSelfNormalizedMGF A V μ)
    {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 < b) (y : ℝ) :
    μ.real {ω | x ≤ A ω / (a + b * V ω) ∧ y ≤ V ω} ≤
      Real.exp (-x ^ 2 * (a * b + b ^ 2 * y / 2)) := by
  let _ := h.isFiniteMeasure
  set t : ℝ := b * x
  have ht_pos : 0 < t := mul_pos hb hx
  set c : ℝ := Real.exp (x ^ 2 * (a * b + b ^ 2 * y / 2))
  have hae_sub : ({ω | x ≤ A ω / (a + b * V ω) ∧ y ≤ V ω} : Set Ω) ≤ᵐ[μ]
      {ω | c ≤ Real.exp (t * A ω - t ^ 2 / 2 * V ω)} := by
    filter_upwards [h.ae_nonneg_right] with ω hV0 ⟨hdiv, hVy⟩
    have hV0' : 0 ≤ V ω := hV0
    have hden_pos : 0 < a + b * V ω := by
      rcases eq_or_lt_of_le (by positivity : 0 ≤ a + b * V ω) with h0 | hpos
      · exfalso; rw [← h0, div_zero] at hdiv; linarith
      · exact hpos
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hden_pos).mp hdiv) ht_pos.le
    have h2 := mul_le_mul_of_nonneg_left hVy (by positivity : 0 ≤ b ^ 2 * x ^ 2 / 2)
    dsimp [t] at h1 ⊢; nlinarith
  have h1 : c * μ.real {ω | x ≤ A ω / (a + b * V ω) ∧ y ≤ V ω} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub))
      (Real.exp_pos _).le).trans ((mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ (Real.exp_pos _).le) (h.integrable_exp t ht_pos.le) c).trans
      (h.integral_exp_le_one t ht_pos.le))
  exact ((le_div_iff₀' (Real.exp_pos _)).mpr h1).trans_eq (by
    rw [one_div, ← Real.exp_neg]; congr 1; ring)

/-- **de la Peña self-normalized square-root inequality** (`a = 0, b = 1`):
for `x > 0`, `μ.real {ω | x ≤ A ω / V ω} ≤ √(∫ ω, exp (-(x ^ 2 / 2) * V ω) ∂μ)`. -/
theorem HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_ge_le_sqrt
    (h : HasOneSidedCanonicalSelfNormalizedMGF A V μ) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ A ω / V ω} ≤ Real.sqrt (∫ ω, Real.exp (-(x ^ 2 / 2) * V ω) ∂μ) := by
  have h1 := h.measureReal_div_add_mul_ge_le_sInf hx le_rfl zero_lt_one
  simp only [zero_add, one_mul] at h1
  have hbdd : BddBelow ((fun p : ℝ ↦
      (∫ ω, Real.exp (-(p - 1) * x ^ 2 * (0 * 1 + 1 ^ 2 / 2 * V ω)) ∂μ) ^ (1 / p)) ''
        Set.Ioi 1) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩
           exact Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _⟩
  refine h1.trans ((csInf_le hbdd ⟨2, by norm_num, rfl⟩).trans_eq ?_)
  dsimp only; rw [Real.sqrt_eq_rpow]; congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Real.exp (by ring))

/-- **de la Peña truncated self-normalized inequality** (`a = 0, b = 1`):
for `x > 0` and `y : ℝ`, `μ.real {ω | x ≤ A ω / V ω ∧ y ≤ V ω} ≤ exp (-(x ^ 2 * y / 2))`. -/
theorem HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_ge_and_ge_le_exp
    (h : HasOneSidedCanonicalSelfNormalizedMGF A V μ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    μ.real {ω | x ≤ A ω / V ω ∧ y ≤ V ω} ≤ Real.exp (-(x ^ 2 * y / 2)) := by
  have h1 := h.measureReal_div_add_mul_ge_and_ge_le_exp hx le_rfl zero_lt_one y
  simp only [zero_add, one_mul, zero_mul, one_pow] at h1
  exact h1.trans_eq (by congr 1; ring)

/-- **de la Peña–Klass–Lai one-sided Gaussian-mixture tail bound**: for `y > 0`, `M ≥ 0`, `x ≥ 0`,
`μ.real {ω | x ≤ A ω / √(V ω + y ^ 2) ∧ V ω ≤ M} ≤ √(1 + M / y ^ 2) * exp (-(x ^ 2 / 2))`. -/
theorem HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_sqrt_add_sq_ge_and_le
    (h : HasOneSidedCanonicalSelfNormalizedMGF A V μ)
    {y M x : ℝ} (hy : 0 < y) (hM : 0 ≤ M) (hx : 0 ≤ x) :
    μ.real {ω | x ≤ A ω / Real.sqrt (V ω + y ^ 2) ∧ V ω ≤ M} ≤
      Real.sqrt (1 + M / y ^ 2) * Real.exp (-(x ^ 2 / 2)) := by
  let _ := h.isFiniteMeasure
  have hsum_pos : 0 < M + y ^ 2 := by positivity
  let A' := h.aestronglyMeasurable_left.mk A
  let V' := h.aestronglyMeasurable_right.mk V
  have hA'_meas : Measurable A' := h.aestronglyMeasurable_left.stronglyMeasurable_mk.measurable
  have hV'_meas : Measurable V' := h.aestronglyMeasurable_right.stronglyMeasurable_mk.measurable
  have hAA' : A =ᵐ[μ] A' := h.aestronglyMeasurable_left.ae_eq_mk
  have hVV' : V =ᵐ[μ] V' := h.aestronglyMeasurable_right.ae_eq_mk
  let E : Set Ω := {ω | x ≤ A' ω / Real.sqrt (V' ω + y ^ 2) ∧ 0 ≤ V' ω ∧ V' ω ≤ M}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const (hA'_meas.div ((hV'_meas.add measurable_const).sqrt))).inter
      ((measurableSet_le measurable_const hV'_meas).inter
        (measurableSet_le hV'_meas measurable_const))
  have hmeas_le : μ.real {ω | x ≤ A ω / Real.sqrt (V ω + y ^ 2) ∧ V ω ≤ M} ≤ μ.real E :=
    ENNReal.toReal_mono (measure_ne_top μ _) <| measure_mono_ae <| by
      filter_upwards [hAA', hVV', h.ae_nonneg_right] with ω hAω hVω hV0 ⟨h1, h2⟩
      exact ⟨by rwa [← hAω, ← hVω], hVω ▸ hV0, hVω ▸ h2⟩
  set c : ℝ := (y / (2 * Real.sqrt (M + y ^ 2))) * Real.exp (x ^ 2 / 2)
  have hc_pos : 0 < c := by positivity
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hmgf_ae : ∀ᵐ t ∂ν,
      Integrable (fun ω ↦ Real.exp (t * A' ω - t ^ 2 / 2 * V' ω)) μ ∧
      ∫ ω, Real.exp (t * A' ω - t ^ 2 / 2 * V' ω) ∂μ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have heq : (fun ω ↦ Real.exp (t * A' ω - t ^ 2 / 2 * V' ω)) =ᵐ[μ]
        fun ω ↦ Real.exp (t * A ω - t ^ 2 / 2 * V ω) := by
      filter_upwards [hAA', hVV'] with ω hAω hVω; rw [hAω, hVω]
    exact ⟨(h.integrable_exp t ht.le).congr heq.symm,
      (integral_congr_ae heq).le.trans (h.integral_exp_le_one t ht.le)⟩
  have hlb_lin : ENNReal.ofReal c * μ E ≤
      ∫⁻ ω in E, (∫⁻ t, ENNReal.ofReal ((y / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(y ^ 2 / 2) * t ^ 2) * Real.exp (t * A' ω - t ^ 2 / 2 * V' ω)) ∂ν) ∂μ := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hE_meas fun ω ⟨hdiv, hV0, hVM⟩ ↦ ?_
    set s : ℝ := V' ω + y ^ 2
    have hs_pos : 0 < s := by positivity
    have hA_nn : 0 ≤ A' ω :=
      (mul_nonneg hx (Real.sqrt_nonneg _)).trans ((le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)).mp hdiv)
    have hrew := funext (gaussian_kernel_eq (y := y) (a := A' ω) (v := V' ω) hs_pos.ne')
    rw [← ofReal_integral_eq_lintegral_ofReal (by
        rw [hrew]
        exact ((integrable_exp_neg_mul_sq (by positivity : 0 < s / 2)).comp_sub_right
          (A' ω / s)).integrableOn.const_mul _) (ae_of_all _ fun _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hrew, integral_const_mul]
    have hshift : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s / 2) * u ^ 2) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s / 2) * (t - A' ω / s) ^ 2) := by
      have h1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s / 2) * (t - A' ω / s) ^ 2) =
          ∫ t : ℝ, (Set.Ioi (-(A' ω / s))).indicator
            (fun u ↦ Real.exp (-(s / 2) * u ^ 2)) (t - A' ω / s) := by
        rw [← integral_indicator measurableSet_Ioi]
        congr 1; ext t; by_cases ht : 0 < t <;> simp [Set.indicator, ht, sub_eq_add_neg]
      rw [h1, integral_sub_right_eq_self
        (fun u : ℝ ↦ (Set.Ioi (-(A' ω / s))).indicator (fun z ↦ Real.exp (-(s / 2) * z ^ 2)) u) _,
        integral_indicator measurableSet_Ioi]
      exact setIntegral_mono_set (integrable_exp_neg_mul_sq (by positivity)).integrableOn
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall (Set.Ioi_subset_Ioi (neg_nonpos.mpr (div_nonneg hA_nn hs_pos.le))))
    have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s / 2) * u ^ 2) =
        Real.sqrt (2 * Real.pi / s) / 2 := by
      simpa [div_div_eq_mul_div, mul_comm] using integral_gaussian_Ioi (s / 2)
    have hA_sq : x ^ 2 / 2 ≤ A' ω ^ 2 / (2 * s) := by
      have h2 : x ^ 2 * s ≤ A' ω ^ 2 := by
        calc x ^ 2 * s = (x * Real.sqrt s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hs_pos.le]
          _ ≤ A' ω ^ 2 := pow_le_pow_left₀ (by positivity)
              ((le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)).mp hdiv) 2
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
    have hs_le : Real.sqrt s ≤ Real.sqrt (M + y ^ 2) := Real.sqrt_le_sqrt (by dsimp [s]; linarith)
    calc c ≤ (y / (2 * Real.sqrt s)) * Real.exp (A' ω ^ 2 / (2 * s)) :=
          mul_le_mul (div_le_div_of_nonneg_left hy.le (by positivity) (by linarith))
            (Real.exp_le_exp.mpr hA_sq) (Real.exp_pos _).le (by positivity)
      _ = ((y / Real.sqrt (2 * Real.pi)) * Real.exp (A' ω ^ 2 / (2 * s))) *
            (Real.sqrt (2 * Real.pi / s) / 2) := by
          rw [Real.sqrt_div (by positivity)]
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
            (Real.sqrt_pos.mpr hs_pos).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hval ▸ hshift) (by positivity)
  have hprod_le : c * μ.real E ≤ 1 / 2 := by
    have hton := hlb_lin.trans ((setLIntegral_le_lintegral E _).trans
      ((lintegral_gaussian_mixture_le hA'_meas hV'_meas hy hmgf_ae).trans_eq
        (lintegral_gaussian_density_Ioi hy)))
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hton
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hto
  refine hmeas_le.trans (((le_div_iff₀' hc_pos).mpr hprod_le).trans_eq ?_)
  dsimp [c]
  rw [show 1 + M / y ^ 2 = (M + y ^ 2) / y ^ 2 by field_simp [hy.ne']; ring,
    Real.sqrt_div hsum_pos.le, Real.sqrt_sq hy.le, Real.exp_neg]
  field_simp [hy.ne', (Real.sqrt_pos.mpr hsum_pos).ne', (Real.exp_pos _).ne']

end OneSidedBounds

section TwoSidedBounds

variable {Ω : Type*} [MeasurableSpace Ω] {A B : Ω → ℝ} {μ : Measure Ω}

/-- Any measure supporting a `HasCanonicalSelfNormalizedMGF` pair is finite. -/
theorem HasCanonicalSelfNormalizedMGF.isFiniteMeasure
    (h : HasCanonicalSelfNormalizedMGF A B μ) : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).mp <| by
    simpa only [zero_mul, sq, zero_div, sub_zero, Real.exp_zero] using h.integrable_exp 0

/-- Negating `A` preserves `HasCanonicalSelfNormalizedMGF`. -/
theorem HasCanonicalSelfNormalizedMGF.neg (h : HasCanonicalSelfNormalizedMGF A B μ) :
    HasCanonicalSelfNormalizedMGF (-A) B μ where
  aestronglyMeasurable_left := h.aestronglyMeasurable_left.neg
  aestronglyMeasurable_right := h.aestronglyMeasurable_right
  integrable_exp t := by
    convert h.integrable_exp (-t) using 1; ext ω; simp only [Pi.neg_apply]; congr 1; ring
  integral_exp_le_one t := by
    convert h.integral_exp_le_one (-t) using 1
    congr 1; ext ω; simp only [Pi.neg_apply]; congr 1; ring

/-- Any two-sided canonical pair `(A, B)` gives a one-sided canonical pair `(A, B ^ 2)`. -/
theorem HasCanonicalSelfNormalizedMGF.toOneSided (h : HasCanonicalSelfNormalizedMGF A B μ) :
    HasOneSidedCanonicalSelfNormalizedMGF A (fun ω ↦ (B ω) ^ 2) μ where
  aestronglyMeasurable_left := h.aestronglyMeasurable_left
  aestronglyMeasurable_right :=
    (continuous_pow 2).comp_aestronglyMeasurable h.aestronglyMeasurable_right
  ae_nonneg_right := ae_of_all _ fun _ ↦ sq_nonneg _
  integrable_exp t _ := h.integrable_exp t
  integral_exp_le_one t _ := h.integral_exp_le_one t

/-- **de la Peña–Klass–Lai two-sided Gaussian-mixture master inequality**: for any
`HasCanonicalSelfNormalizedMGF A B μ` and every `y > 0`, the function
`ω ↦ (y / √(B ω ^ 2 + y ^ 2)) * exp (A ω ^ 2 / (2 * (B ω ^ 2 + y ^ 2)))` is `μ`-integrable with
integral at most `1`. -/
theorem HasCanonicalSelfNormalizedMGF.integrable_and_integral_gaussianMixture_le_one
    (h : HasCanonicalSelfNormalizedMGF A B μ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ω ↦ (y / Real.sqrt ((B ω) ^ 2 + y ^ 2)) *
      Real.exp ((A ω) ^ 2 / (2 * ((B ω) ^ 2 + y ^ 2)))) μ ∧
    ∫ ω, (y / Real.sqrt ((B ω) ^ 2 + y ^ 2)) *
      Real.exp ((A ω) ^ 2 / (2 * ((B ω) ^ 2 + y ^ 2))) ∂μ ≤ 1 := by
  let _ := h.isFiniteMeasure
  let A' := h.aestronglyMeasurable_left.mk A
  let B' := h.aestronglyMeasurable_right.mk B
  have hA'_meas : Measurable A' := h.aestronglyMeasurable_left.stronglyMeasurable_mk.measurable
  have hB'_meas : Measurable B' := h.aestronglyMeasurable_right.stronglyMeasurable_mk.measurable
  have hAA' : A =ᵐ[μ] A' := h.aestronglyMeasurable_left.ae_eq_mk
  have hBB' : B =ᵐ[μ] B' := h.aestronglyMeasurable_right.ae_eq_mk
  let Z : Ω → ℝ := fun ω ↦ (y / Real.sqrt ((B ω) ^ 2 + y ^ 2)) *
    Real.exp ((A ω) ^ 2 / (2 * ((B ω) ^ 2 + y ^ 2)))
  let Z' : Ω → ℝ := fun ω ↦ (y / Real.sqrt ((B' ω) ^ 2 + y ^ 2)) *
    Real.exp ((A' ω) ^ 2 / (2 * ((B' ω) ^ 2 + y ^ 2)))
  have hZZ' : Z =ᵐ[μ] Z' := by
    filter_upwards [hAA', hBB'] with ω hAω hBω; dsimp [Z, Z']; rw [hAω, hBω]
  have hinner : ∀ ω, ∫⁻ t, ENNReal.ofReal ((y / Real.sqrt (2 * Real.pi)) *
      Real.exp (-(y ^ 2 / 2) * t ^ 2) *
      Real.exp (t * A' ω - t ^ 2 / 2 * (B' ω) ^ 2)) ∂volume = ENNReal.ofReal (Z' ω) := fun ω ↦ by
    set s : ℝ := (B' ω) ^ 2 + y ^ 2
    have hs_pos : 0 < s := by positivity
    have hrew := funext (gaussian_kernel_eq (y := y) (a := A' ω) (v := (B' ω) ^ 2) hs_pos.ne')
    rw [← ofReal_integral_eq_lintegral_ofReal (by
        rw [hrew]
        exact ((integrable_exp_neg_mul_sq (by positivity : 0 < s / 2)).comp_sub_right
          (A' ω / s)).const_mul _) (ae_of_all _ fun _ ↦ by positivity)]
    congr 1
    rw [hrew, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(s / 2) * u ^ 2)) (A' ω / s),
      integral_gaussian (s / 2),
      show Real.pi / (s / 2) = 2 * Real.pi / s by field_simp [hs_pos.ne'],
      Real.sqrt_div (by positivity)]
    dsimp [Z', s]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr hs_pos).ne']
  have hmgf_ae : ∀ᵐ t ∂volume,
      Integrable (fun ω ↦ Real.exp (t * A' ω - t ^ 2 / 2 * (B' ω) ^ 2)) μ ∧
      ∫ ω, Real.exp (t * A' ω - t ^ 2 / 2 * (B' ω) ^ 2) ∂μ ≤ 1 := ae_of_all _ fun t ↦ by
    have heq : (fun ω ↦ Real.exp (t * A' ω - t ^ 2 / 2 * (B' ω) ^ 2)) =ᵐ[μ]
        fun ω ↦ Real.exp (t * A ω - t ^ 2 / 2 * (B ω) ^ 2) := by
      filter_upwards [hAA', hBB'] with ω hAω hBω; rw [hAω, hBω]
    exact ⟨(h.integrable_exp t).congr heq.symm,
      (integral_congr_ae heq).le.trans (h.integral_exp_le_one t)⟩
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (Z' ω) ∂μ ≤ 1 := by
    simp_rw [← hinner]
    exact (lintegral_gaussian_mixture_le hA'_meas (hB'_meas.pow_const 2) hy hmgf_ae).trans_eq
      (lintegral_gaussian_density_univ hy)
  have hZ'_int : Integrable Z' μ := ⟨by dsimp [Z']; fun_prop, by
    rw [HasFiniteIntegral]
    simp_rw [show ∀ ω, ‖Z' ω‖ₑ = ENNReal.ofReal (Z' ω) from fun ω ↦
      Real.eNorm_eq_ofReal (by dsimp [Z']; positivity)]
    exact lt_of_le_of_lt hlin_le ENNReal.one_lt_top⟩
  refine ⟨hZ'_int.congr hZZ'.symm, ?_⟩
  rw [integral_congr_ae hZZ']
  have hto := ENNReal.toReal_mono ENNReal.one_ne_top
    ((ofReal_integral_eq_lintegral_ofReal hZ'_int
      (ae_of_all _ fun _ ↦ by dsimp [Z']; positivity)).symm ▸ hlin_le)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by dsimp [Z']; positivity),
    ENNReal.toReal_one] at hto

/-- **de la Peña–Klass–Lai two-sided Gaussian-mixture master integral bound**. -/
theorem HasCanonicalSelfNormalizedMGF.integral_gaussianMixture_le_one
    (h : HasCanonicalSelfNormalizedMGF A B μ) {y : ℝ} (hy : 0 < y) :
    ∫ ω, (y / Real.sqrt ((B ω) ^ 2 + y ^ 2)) *
      Real.exp ((A ω) ^ 2 / (2 * ((B ω) ^ 2 + y ^ 2))) ∂μ ≤ 1 :=
  (h.integrable_and_integral_gaussianMixture_le_one hy).2

/-- **de la Peña–Pang `L^p`-regularized canonical self-normalized inequality** (sharp exponent):
for `HasCanonicalSelfNormalizedMGF A B μ`, `p.HolderConjugate q`, `|A| ^ p ∈ L¹(μ)`, and `x > 0`,
`μ.real {ω | x ≤ |A ω| / √(((2 * q - 1) / q) * (B ω ^ 2 + (∫ |A| ^ p ∂μ) ^ (2 / p)))}` is at most
`(q / (2 * q - 1)) ^ (q / (2 * (2 * q - 1))) * x ^ (-q / (2 * q - 1)) * exp (-(x ^ 2 / 2))`. -/
theorem HasCanonicalSelfNormalizedMGF.measureReal_abs_div_sqrt_ge_le
    (h : HasCanonicalSelfNormalizedMGF A B μ)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hA_lp : Integrable (fun ω ↦ |A ω| ^ p) μ) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ |A ω| /
        Real.sqrt (((2 * q - 1) / q) * ((B ω) ^ 2 + (∫ ω', |A ω'| ^ p ∂μ) ^ (2 / p)))} ≤
      (q / (2 * q - 1)) ^ (q / (2 * (2 * q - 1))) * x ^ (-q / (2 * q - 1)) *
        Real.exp (-(x ^ 2 / 2)) := by
  let _ := h.isFiniteMeasure
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have h2q1_pos : 0 < 2 * q - 1 := by linarith [hpq.symm.lt]
  set α : ℝ := (2 * q - 1) / q
  have hα_pos : 0 < α := div_pos h2q1_pos hq_pos
  set s : ℝ := q / (2 * q - 1)
  have hs_pos : 0 < s := by positivity
  have hs_eq_inv : s = α⁻¹ := by dsimp [s, α]; rw [inv_div]
  have hsα : s * α = 1 := by rw [hs_eq_inv, inv_mul_cancel₀ hα_pos.ne']
  set I_p : ℝ := ∫ ω', |A ω'| ^ p ∂μ
  have hIp_nn : 0 ≤ I_p := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le hIp_nn with hIp0 | hIp_pos
  · have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hA_lp).mp hIp0.symm
    have hE0 : μ {ω | x ≤ |A ω| / Real.sqrt (α * ((B ω) ^ 2 + I_p ^ (2 / p)))} = 0 := by
      refine measure_mono_null (t := {ω | |A ω| ^ p ≠ 0}) ?_ (ae_iff.mp (hae0.mono fun _ hω ↦ hω))
      intro ω hω h0
      have hA0 : |A ω| = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) p).ne' h0
      simp only [Set.mem_ofPred_eq, hA0, zero_div] at hω; linarith
    rw [Measure.real, hE0, ENNReal.toReal_zero]; positivity
  · set y : ℝ := I_p ^ (1 / p)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hIp_pos _
    have hy_sq : y ^ 2 = I_p ^ (2 / p) := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hIp_nn]; congr 1; push_cast; ring
    have hy_pow_p : y ^ p = I_p := by
      dsimp [y]; rw [← Real.rpow_mul hIp_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    obtain ⟨hZ_int, hZ_le⟩ := h.integrable_and_integral_gaussianMixture_le_one hy_pos
    let Z : Ω → ℝ := fun ω ↦ (y / Real.sqrt ((B ω) ^ 2 + y ^ 2)) *
      Real.exp ((A ω) ^ 2 / (2 * ((B ω) ^ 2 + y ^ 2)))
    set u : ℝ := p / s
    have huv : u.HolderConjugate α := Real.holderConjugate_iff.mpr ⟨by
      dsimp [u]; rw [one_lt_div hs_pos]
      have hs_lt1 : s < 1 := by dsimp [s]; rw [div_lt_one h2q1_pos]; linarith [hpq.symm.lt]
      linarith [hpq.lt], by
      have hinv := hpq.inv_add_inv_eq_one
      have hu_inv : u⁻¹ = s * p⁻¹ := by dsimp [u]; rw [inv_div, div_eq_mul_inv]
      rw [hu_inv, ← hs_eq_inv, show s * p⁻¹ + s = s * (p⁻¹ + 1) by ring,
        show p⁻¹ + 1 = (2 * q - 1) / q by
          have : p⁻¹ = 1 - q⁻¹ := by linarith
          rw [this]; field_simp [hq_pos.ne']; ring]
      dsimp [s]; field_simp [hq_pos.ne', h2q1_pos.ne']; exact div_self (by linarith)⟩
    let A' := h.aestronglyMeasurable_left.mk A
    let B' := h.aestronglyMeasurable_right.mk B
    have hAA' : A =ᵐ[μ] A' := h.aestronglyMeasurable_left.ae_eq_mk
    have hBB' : B =ᵐ[μ] B' := h.aestronglyMeasurable_right.ae_eq_mk
    let E' : Set Ω := {ω | x ≤ |A' ω| / Real.sqrt (α * ((B' ω) ^ 2 + y ^ 2))}
    have hE'_meas : MeasurableSet E' := measurableSet_le measurable_const
      ((continuous_abs.measurable.comp
          h.aestronglyMeasurable_left.stronglyMeasurable_mk.measurable).div
        ((((h.aestronglyMeasurable_right.stronglyMeasurable_mk.measurable.pow_const 2).add
          measurable_const).const_mul α).sqrt))
    have hmeas_eq : μ.real {ω | x ≤ |A ω| / Real.sqrt (α * ((B ω) ^ 2 + I_p ^ (2 / p)))} =
        μ.real E' := congrArg ENNReal.toReal <| measure_congr <| by
      filter_upwards [hAA', hBB'] with ω hAω hBω
      simp only [Set.mem_ofPred_eq, E', hAω, hBω, hy_sq]
    let f : Ω → ℝ := fun ω ↦ (|A ω| / y) ^ s
    let g : Ω → ℝ := fun ω ↦ (Z ω) ^ s
    have hf_pow_eq : ∀ ω, (f ω) ^ u = |A ω| ^ p / I_p := fun ω ↦ by
      dsimp [f]; rw [← Real.rpow_mul (by positivity),
        show s * u = p by dsimp [u]; field_simp [hs_pos.ne'],
        Real.div_rpow (abs_nonneg _) hy_pos.le, hy_pow_p]
    have hg_pow_eq : ∀ ω, (g ω) ^ α = Z ω := fun ω ↦ by
      dsimp [g]; rw [← Real.rpow_mul (by dsimp [Z]; positivity), hsα, Real.rpow_one]
    obtain ⟨hfg_int, hholder⟩ := integral_mul_le_of_rpow_integrable huv
      (((continuous_abs.comp_aestronglyMeasurable
        h.aestronglyMeasurable_left).aemeasurable.div_const y |>.pow_const s).aestronglyMeasurable)
      ((hZ_int.aestronglyMeasurable.aemeasurable.pow_const s).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (by rw [show (fun ω ↦ (f ω) ^ u) = fun ω ↦ |A ω| ^ p / I_p from funext hf_pow_eq]
          exact hA_lp.div_const I_p)
      (by rw [show (fun ω ↦ (g ω) ^ α) = Z from funext hg_pow_eq]; exact hZ_int)
    set C : ℝ := s ^ (s / 2) * x ^ (-s) * Real.exp (-(x ^ 2 / 2))
    have hC_eq : C = (q / (2 * q - 1)) ^ (q / (2 * (2 * q - 1))) * x ^ (-q / (2 * q - 1)) *
        Real.exp (-(x ^ 2 / 2)) := by
      dsimp only [C, s]
      rw [show q / (2 * q - 1) / 2 = q / (2 * (2 * q - 1)) by field_simp [h2q1_pos.ne'],
        show -(q / (2 * q - 1)) = -q / (2 * q - 1) by ring]
    have hind_le : E'.indicator (1 : Ω → ℝ) ≤ᵐ[μ] fun ω ↦ C * (f ω * g ω) := by
      filter_upwards [hAA', hBB'] with ω hAω hBω
      by_cases hω : ω ∈ E'
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        simp only [E', Set.mem_ofPred_eq, ← hAω, ← hBω] at hω
        set r : ℝ := (B ω) ^ 2 + y ^ 2
        have hr_pos : 0 < r := by positivity
        have hden_pos : 0 < Real.sqrt (α * r) := Real.sqrt_pos.mpr (mul_pos hα_pos hr_pos)
        have hA_ge : x * Real.sqrt (α * r) ≤ |A ω| := (le_div_iff₀ hden_pos).mp hω
        have hsq_ge : α * x ^ 2 / 2 ≤ (A ω) ^ 2 / (2 * r) := by
          have h1 : x ^ 2 * (α * r) ≤ (A ω) ^ 2 := by
            rw [← sq_abs (A ω)]
            exact (by rw [mul_pow, Real.sq_sqrt (mul_pos hα_pos hr_pos).le] :
              x ^ 2 * (α * r) = (x * Real.sqrt (α * r)) ^ 2).trans_le
              (pow_le_pow_left₀ (by positivity) hA_ge 2)
          rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
        refine (one_mul (1 : ℝ) ▸ mul_le_mul
            (Real.one_le_rpow ((one_le_div (mul_pos hx hden_pos)).mpr hA_ge) hs_pos.le)
            (Real.one_le_exp (mul_nonneg hs_pos.le (sub_nonneg.mpr hsq_ge)))
            zero_le_one (by positivity)).trans_eq ?_
        have hbase : |A ω| / (x * Real.sqrt (α * r)) =
            (α ^ (-(1 / 2 : ℝ)) * x⁻¹) * ((|A ω| / y) * (y / Real.sqrt r)) := by
          rw [Real.sqrt_mul hα_pos.le, Real.rpow_neg hα_pos.le, ← Real.sqrt_eq_rpow]
          field_simp [hx.ne', hy_pos.ne', (Real.sqrt_pos.mpr hα_pos).ne',
            (Real.sqrt_pos.mpr hr_pos).ne']
        have hα_pow : (α ^ (-(1 / 2 : ℝ))) ^ s = s ^ (s / 2) := by
          rw [← Real.rpow_mul hα_pos.le, hs_eq_inv, Real.inv_rpow hα_pos.le,
            ← Real.rpow_neg hα_pos.le]; congr 1; ring
        have hexp_split : Real.exp (s * ((A ω) ^ 2 / (2 * r) - α * x ^ 2 / 2)) =
            Real.exp (-(x ^ 2 / 2)) * (Real.exp ((A ω) ^ 2 / (2 * r))) ^ s := by
          rw [← Real.exp_mul, ← Real.exp_add]; congr 1
          have : s * (α * x ^ 2 / 2) = x ^ 2 / 2 := by
            rw [show s * (α * x ^ 2 / 2) = (s * α) * (x ^ 2 / 2) by ring, hsα, one_mul]
          linarith
        rw [hbase, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), hα_pow,
          Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, hexp_split]
        dsimp only [C, f, g, Z, r]; rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le]; ring
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _))
    have hfg_le : ∫ ω, f ω * g ω ∂μ ≤ 1 := by
      have hfp : ∫ ω, (f ω) ^ u ∂μ = 1 := by
        simp_rw [hf_pow_eq]; rw [integral_div, div_self hIp_pos.ne']
      have hgv : (∫ ω, (g ω) ^ α ∂μ) ^ (1 / α) ≤ 1 := by
        simp_rw [hg_pow_eq]
        exact Real.rpow_le_one (integral_nonneg fun _ ↦ by dsimp [Z]; positivity)
          hZ_le (by positivity)
      exact hholder.trans (by rw [hfp, Real.one_rpow, one_mul]; exact hgv)
    rw [← hC_eq, hmeas_eq, ← integral_indicator_one hE'_meas]
    have hmul : ∫ ω, C * (f ω * g ω) ∂μ ≤ C := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hfg_le (by positivity)).trans_eq (mul_one C)
    exact (integral_mono_ae ((integrable_const (1 : ℝ)).indicator hE'_meas) (hfg_int.const_mul C)
      hind_le).trans hmul

end TwoSidedBounds

end CanonicalSelfNormalized

/-! ### 5. Nontrivial witnesses and counterexamples on `Bool` -/

section Witnesses

private noncomputable def holTwoPoint (p q : ℝ≥0∞) : Measure Bool :=
  p • Measure.dirac true + q • Measure.dirac false

private lemma isProbabilityMeasure_holTwoPoint {p q : ℝ≥0∞} (hpq : p + q = 1) :
    IsProbabilityMeasure (holTwoPoint p q) := ⟨by
  simp only [holTwoPoint, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, hpq]⟩

private lemma integral_holTwoPoint {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) (f : Bool → ℝ) :
    ∫ b, f b ∂(holTwoPoint p q) = p.toReal * f true + q.toReal * f false := by
  rw [holTwoPoint, integral_add_measure (Integrable.smul_measure Integrable.of_finite hp)
      (Integrable.smul_measure Integrable.of_finite hq),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private noncomputable def holFairCoinMeasure : Measure Bool := holTwoPoint 2⁻¹ 2⁻¹

private lemma isProbabilityMeasure_holFairCoinMeasure : IsProbabilityMeasure holFairCoinMeasure :=
  isProbabilityMeasure_holTwoPoint ENNReal.inv_two_add_inv_two

private lemma integral_holFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂holFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [holFairCoinMeasure]
  simpa [ENNReal.toReal_inv] using
    integral_holTwoPoint (p := (2⁻¹ : ℝ≥0∞)) (q := (2⁻¹ : ℝ≥0∞)) (by simp) (by simp) f

private noncomputable def holFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private def holRademacher (b : Bool) : ℝ := if b then 1 else -1

private lemma holRademacher_ne_zero : holRademacher ≠ 0 := fun h0 ↦ by
  have h1 : holRademacher true = 0 := by rw [h0]; rfl
  norm_num [holRademacher] at h1

/-- Non-vacuity and non-tautology witness on `Bool`: the fair-coin Rademacher variable satisfies
`IsHeavyOnLeft`, whereas a right-skewed zero-mean variable (`+1` w.p. `2/3`, `-2` w.p. `1/3`)
fails `IsHeavyOnLeft`. -/
theorem exists_nontrivial_isHeavyOnLeft_and_not_isHeavyOnLeft :
    (∃ (μ : Measure Bool) (X : Bool → ℝ), IsProbabilityMeasure μ ∧ IsHeavyOnLeft X μ ∧ X ≠ 0) ∧
    (∃ (μ : Measure Bool) (Y : Bool → ℝ),
      IsProbabilityMeasure μ ∧ Integrable Y μ ∧ (∫ b, Y b ∂μ = 0) ∧ ¬ IsHeavyOnLeft Y μ) := by
  let _ : IsProbabilityMeasure holFairCoinMeasure := isProbabilityMeasure_holFairCoinMeasure
  refine ⟨⟨holFairCoinMeasure, holRademacher, isProbabilityMeasure_holFairCoinMeasure,
    ⟨Integrable.of_finite, by rw [integral_holFairCoinMeasure]; norm_num [holRademacher],
      fun a _ ↦ by
        rw [integral_holFairCoinMeasure]
        simp only [holRademacher, ↓reduceIte, Bool.false_eq_true, signTrunc_def]
        norm_num [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]⟩, holRademacher_ne_zero⟩, ?_⟩
  let μ : Measure Bool := holTwoPoint (2 / 3) (1 / 3)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_holTwoPoint <| by
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  have hint_μ : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (2 / 3 : ℝ) * f true + (1 / 3 : ℝ) * f false :=
    fun f ↦ by
      dsimp only [μ]
      simpa [ENNReal.toReal_div] using integral_holTwoPoint (p := (2 / 3 : ℝ≥0∞))
        (q := (1 / 3 : ℝ≥0∞)) (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num)) f
  let Y : Bool → ℝ := fun b ↦ if b then 1 else -2
  refine ⟨μ, Y, hμ_prob, Integrable.of_finite, by rw [hint_μ]; norm_num [Y], fun hhol ↦ ?_⟩
  have h1 := hhol.integral_signTrunc_nonpos (a := 1) zero_lt_one
  rw [hint_μ] at h1
  simp only [Y, ↓reduceIte, Bool.false_eq_true, signTrunc_def] at h1
  rw [Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0)] at h1; norm_num at h1

/-- Non-vacuity witness for `ProbabilityTheory.IsCondHeavyOnLeft` on `Bool`. -/
theorem exists_nontrivial_isCondHeavyOnLeft :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ξ : ℕ → Bool → ℝ), IsProbabilityMeasure μ ∧ IsCondHeavyOnLeft ξ ℱ μ ∧ ξ ≠ 0 := by
  let _ : IsProbabilityMeasure holFairCoinMeasure := isProbabilityMeasure_holFairCoinMeasure
  let ξ : ℕ → Bool → ℝ := fun n b ↦ match n with | 0 => holRademacher b | _ + 1 => 0
  have hmd : IsMartingaleDifference ξ holFairCoinFiltration holFairCoinMeasure := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
    cases n with
    | zero =>
      change holFairCoinMeasure[holRademacher | ⊥] =ᵐ[holFairCoinMeasure] 0; rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by rw [integral_holFairCoinMeasure]; norm_num [holRademacher]
    | succ k =>
      change holFairCoinMeasure[(0 : Bool → ℝ) | ⊤] =ᵐ[holFairCoinMeasure] 0; rw [condExp_zero]
  refine ⟨holFairCoinMeasure, holFairCoinFiltration, ξ, isProbabilityMeasure_holFairCoinMeasure,
    ⟨hmd, fun n a _ ↦ ?_⟩, fun h0 ↦ holRademacher_ne_zero (congrFun h0 0)⟩
  cases n with
  | zero =>
    change holFairCoinMeasure[fun b ↦ signTrunc a (holRademacher b) | ⊥] ≤ᵐ[holFairCoinMeasure] 0
    rw [condExp_bot]
    exact ae_of_all _ fun _ ↦ by
      rw [integral_holFairCoinMeasure]
      simp only [holRademacher, ↓reduceIte, Bool.false_eq_true, signTrunc_def, Pi.zero_apply]
      norm_num [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
  | succ k =>
    change holFairCoinMeasure[fun _ ↦ signTrunc a 0 | ⊤] ≤ᵐ[holFairCoinMeasure] 0
    simp only [signTrunc_zero_right]
    exact EventuallyEq.le (by
      change holFairCoinMeasure[(0 : Bool → ℝ) | ⊤] =ᵐ[holFairCoinMeasure] 0; rw [condExp_zero])

/-- Non-vacuity witness for `ProbabilityTheory.HasCanonicalSelfNormalizedMGF` on `Bool`. -/
theorem exists_nontrivial_hasCanonicalSelfNormalizedMGF :
    ∃ (μ : Measure Bool) (A B : Bool → ℝ),
      IsProbabilityMeasure μ ∧ HasCanonicalSelfNormalizedMGF A B μ ∧ A ≠ 0 ∧ ∀ b, 0 < B b := by
  let _ : IsProbabilityMeasure holFairCoinMeasure := isProbabilityMeasure_holFairCoinMeasure
  refine ⟨holFairCoinMeasure, holRademacher, fun _ ↦ 1, isProbabilityMeasure_holFairCoinMeasure,
    ⟨(measurable_of_countable holRademacher).aestronglyMeasurable, aestronglyMeasurable_const,
      fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩, holRademacher_ne_zero, fun _ ↦ zero_lt_one⟩
  rw [integral_holFairCoinMeasure]
  simp only [holRademacher, ↓reduceIte, Bool.false_eq_true, one_pow, mul_one]
  rw [show (1 / 2 : ℝ) * Real.exp (t - t ^ 2 / 2) + (1 / 2 : ℝ) * Real.exp (t * -1 - t ^ 2 / 2) =
      Real.cosh t * Real.exp (-(t ^ 2 / 2)) by
    rw [Real.cosh_eq, show t - t ^ 2 / 2 = t + -(t ^ 2 / 2) by ring,
      show t * -1 - t ^ 2 / 2 = -t + -(t ^ 2 / 2) by ring, Real.exp_add, Real.exp_add]; ring]
  exact cosh_mul_exp_neg_half_sq_le_one t

end Witnesses

end ProbabilityTheory
