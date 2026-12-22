module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.CadlagModification
public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.DiscountShift
public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.FeynmanKac

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Universe-Polymorphic Skorokhod Realization of Conservative CBI Families

This module formalizes, proving
single-time almost-everywhere agreement `ae_eq_cbiCadlagMod` between `cbiCadlagMod P hcons` and
coordinate evaluations under `cbiRawLaw P hcons x`, lifting the resulting Skorokhod laws to
`ULift.{u} (SkorokhodSpace ℝ)`, and establishing the constructive Dawson–Li conservative CBI
realization theorem `dawson_li_conservative_cbi_realization_aux`.

## Main declarations

* `ProbabilityTheory.ae_eq_cbiCadlagMod`.
* `ProbabilityTheory.dawson_li_conservative_cbi_realization_aux`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Single-Time A.E. Agreement of `cbiCadlagMod` -/

private lemma toNNReal_coe_nnrealPR (r : ℝ≥0) : (r : ℝ).toNNReal = r :=
  NNReal.eq (Real.coe_toNNReal (r : ℝ) r.coe_nonneg)

private def ratTimePR (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

private lemma coe_ratTimePR_of_nonneg {q : ℚ} (hq : 0 ≤ q) : (ratTimePR q : ℝ) = (q : ℝ) :=
  Real.coe_toNNReal (q : ℝ) (Rat.cast_nonneg.mpr hq)

private def dyadicRightRatPR (m : ℕ) (t : ℝ≥0) : ℚ :=
  ((⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℚ) + 1) / (2 : ℚ) ^ m

private lemma dyadicRightRatPR_nonneg (m : ℕ) (t : ℝ≥0) : 0 ≤ dyadicRightRatPR m t := by
  dsimp only [dyadicRightRatPR]
  positivity

private lemma dyadicRightRatPR_bounds (m : ℕ) (t : ℝ≥0) :
    (t : ℝ) < (dyadicRightRatPR m t : ℝ) ∧
      (dyadicRightRatPR m t : ℝ) ≤ (t : ℝ) + (1 / 2 : ℝ) ^ m := by
  have hcast : (dyadicRightRatPR m t : ℝ) =
      ((⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) + 1) / (2 : ℝ) ^ m := by
    dsimp only [dyadicRightRatPR]
    push_cast
    rfl
  rw [hcast]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ m)
  · rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow]
    have hmul_one : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hmul_one, one_pow]
    linarith [Nat.floor_le (show 0 ≤ (t : ℝ) * (2 : ℝ) ^ m by positivity)]

private lemma integral_sq_exp_sub_cbiRawLaw_add (P : CBIParams) (hcons : P.IsConservative)
    (x s h : ℝ≥0) :
    ∫ ω, (Real.exp (-(ω (s + h) : ℝ)) - Real.exp (-(ω s : ℝ))) ^ 2 ∂(cbiRawLaw P hcons x) =
      ∫ ω, (∫ z : ℝ≥0, (Real.exp (-(z : ℝ)) - Real.exp (-(ω s : ℝ))) ^ 2
        ∂(cbiKernel P hcons h (ω s))) ∂(cbiRawLaw P hcons x) := by
  let μ := cbiRawLaw P hcons x
  let _ := isProbabilityMeasure_cbiRawLaw P hcons x
  let e1 : ℝ≥0 → ℝ := fun y ↦ Real.exp (-(y : ℝ))
  let e2 : ℝ≥0 → ℝ := fun y ↦ Real.exp (-2 * (y : ℝ))
  have he1_m : Measurable e1 := by
    dsimp only [e1]
    fun_prop
  have he2_m : Measurable e2 := by
    dsimp only [e2]
    fun_prop
  have he1_bd : ∀ y : ℝ≥0, |e1 y| ≤ 1 := fun y ↦ by
    dsimp only [e1]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr y.coe_nonneg)
  have he2_bd : ∀ y : ℝ≥0, |e2 y| ≤ 1 := fun y ↦ by
    dsimp only [e2]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [y.coe_nonneg])
  have hterm2 := integral_cbiRawLaw_eval_add P hcons x s h he2_m he2_bd
  let 𝒢_s : MeasurableSpace (ℝ≥0 → ℝ≥0) :=
    MeasurableSpace.comap (({s} : Finset ℝ≥0).restrict (π := fun _ : ℝ≥0 ↦ ℝ≥0)) MeasurableSpace.pi
  have h𝒢_le : 𝒢_s ≤ MeasurableSpace.pi :=
    (Finset.measurable_restrict {s}).comap_le
  let k1 : ℝ≥0 → ℝ := fun y ↦ ∫ z, e1 z ∂(cbiKernel P hcons h y)
  have hk1_m : Measurable k1 := he1_m.stronglyMeasurable.integral_kernel.measurable
  have hes_m : Measurable[𝒢_s] (fun ω : ℝ≥0 → ℝ≥0 ↦ e1 (ω s)) := by
    let g_s : (∀ _ : ({s} : Finset ℝ≥0), ℝ≥0) → ℝ :=
      fun u ↦ e1 (u ⟨s, Finset.mem_singleton_self s⟩)
    have hg_m : Measurable g_s := he1_m.comp (measurable_pi_apply _)
    exact hg_m.comp (Measurable.of_comap_le le_rfl)
  have hks_m : Measurable[𝒢_s] (fun ω : ℝ≥0 → ℝ≥0 ↦ k1 (ω s)) := by
    let g_k : (∀ _ : ({s} : Finset ℝ≥0), ℝ≥0) → ℝ :=
      fun u ↦ k1 (u ⟨s, Finset.mem_singleton_self s⟩)
    have hg_m : Measurable g_k := hk1_m.comp (measurable_pi_apply _)
    exact hg_m.comp (Measurable.of_comap_le le_rfl)
  have hk1_bd : ∀ y : ℝ≥0, |k1 y| ≤ 1 := fun y ↦ by
    let _ := isProbabilityMeasure_cbiKernel P hcons h y
    dsimp only [k1]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact he1_bd z
  have he1_sh_int : Integrable (fun ω : ℝ≥0 → ℝ≥0 ↦ e1 (ω (s + h))) μ :=
    Integrable.of_bound (he1_m.comp (measurable_pi_apply (s + h))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact he1_bd _)
  have hk1_s_int : Integrable (fun ω : ℝ≥0 → ℝ≥0 ↦ k1 (ω s)) μ :=
    Integrable.of_bound (hk1_m.comp (measurable_pi_apply s)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hk1_bd _)
  have hce : μ[fun ω ↦ e1 (ω (s + h)) | 𝒢_s] =ᵐ[μ] fun ω ↦ k1 (ω s) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢_le he1_sh_int
      (fun _ _ _ ↦ hk1_s_int.integrableOn) (fun A hA _ ↦ ?_)
      hks_m.stronglyMeasurable.aestronglyMeasurable).symm
    obtain ⟨B, hB, rfl⟩ := hA
    exact (setIntegral_cylinder_cbiRawLaw_eval_add P hcons x s h
      (J := {s}) (fun r hr ↦ (Finset.mem_singleton.mp hr).le) hB he1_m he1_bd).symm
  have hcross : ∫ ω, e1 (ω s) * e1 (ω (s + h)) ∂μ = ∫ ω, e1 (ω s) * k1 (ω s) ∂μ := by
    have hmul_int : Integrable (fun ω : ℝ≥0 → ℝ≥0 ↦ e1 (ω s) * e1 (ω (s + h))) μ :=
      Integrable.of_bound ((he1_m.comp (measurable_pi_apply s)).mul
        (he1_m.comp (measurable_pi_apply (s + h)))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (he1_bd _) (he1_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hpull := condExp_mul_of_aestronglyMeasurable_left
      hes_m.stronglyMeasurable.aestronglyMeasurable hmul_int he1_sh_int
    have h1 : ∫ ω, e1 (ω s) * e1 (ω (s + h)) ∂μ =
        ∫ ω, (μ[(fun ω' ↦ e1 (ω' s)) * (fun ω' ↦ e1 (ω' (s + h))) | 𝒢_s]) ω ∂μ :=
      (integral_condExp h𝒢_le).symm
    rw [h1, integral_congr_ae hpull]
    exact integral_congr_ae (hce.mono fun ω hω ↦ congrArg (fun z ↦ e1 (ω s) * z) hω)
  have he2_s_int : Integrable (fun ω : ℝ≥0 → ℝ≥0 ↦ e2 (ω s)) μ :=
    Integrable.of_bound (he2_m.comp (measurable_pi_apply s)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact he2_bd _)
  have he2_sh_int : Integrable (fun ω : ℝ≥0 → ℝ≥0 ↦ e2 (ω (s + h))) μ :=
    Integrable.of_bound (he2_m.comp (measurable_pi_apply (s + h))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact he2_bd _)
  have hmul_int1 : Integrable (fun ω : ℝ≥0 → ℝ≥0 ↦ e1 (ω s) * e1 (ω (s + h))) μ :=
    Integrable.of_bound ((he1_m.comp (measurable_pi_apply s)).mul
      (he1_m.comp (measurable_pi_apply (s + h)))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (he1_bd _) (he1_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hmul_int2 : Integrable (fun ω : ℝ≥0 → ℝ≥0 ↦ e1 (ω s) * k1 (ω s)) μ :=
    Integrable.of_bound ((he1_m.comp (measurable_pi_apply s)).mul
      (hk1_m.comp (measurable_pi_apply s))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (he1_bd _) (hk1_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hk2_int : Integrable
      (fun ω : ℝ≥0 → ℝ≥0 ↦ ∫ z, e2 z ∂(cbiKernel P hcons h (ω s))) μ :=
    Integrable.of_bound
      ((he2_m.stronglyMeasurable.integral_kernel.measurable.comp
        (measurable_pi_apply s)).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by
        let _ := isProbabilityMeasure_cbiKernel P hcons h (ω s)
        refine (norm_integral_le_of_norm_le_const (C := 1)
          (Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
        rw [Real.norm_eq_abs]
        exact he2_bd z)
  have hlhs_alg : (fun ω : ℝ≥0 → ℝ≥0 ↦
      (Real.exp (-(ω (s + h) : ℝ)) - Real.exp (-(ω s : ℝ))) ^ 2) =
      fun ω ↦ (e2 (ω (s + h)) - 2 * (e1 (ω s) * e1 (ω (s + h)))) + e2 (ω s) := by
    funext ω
    dsimp only [e1, e2]
    have hsq1 : Real.exp (-(ω (s + h) : ℝ)) ^ 2 = Real.exp (-2 * (ω (s + h) : ℝ)) := by
      rw [sq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have hsq2 : Real.exp (-(ω s : ℝ)) ^ 2 = Real.exp (-2 * (ω s : ℝ)) := by
      rw [sq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    linear_combination hsq1 + hsq2
  have hlhs_split : ∫ ω, (Real.exp (-(ω (s + h) : ℝ)) - Real.exp (-(ω s : ℝ))) ^ 2 ∂μ =
      ∫ ω, ((∫ z, e2 z ∂(cbiKernel P hcons h (ω s))) - 2 * (e1 (ω s) * k1 (ω s)) + e2 (ω s))
        ∂μ := by
    rw [hlhs_alg]
    have hi1 := integral_add (he2_sh_int.sub (hmul_int1.const_mul 2)) he2_s_int
    have hi2 := integral_sub he2_sh_int (hmul_int1.const_mul 2)
    have hi3 := integral_const_mul (2 : ℝ) (fun ω : ℝ≥0 → ℝ≥0 ↦ e1 (ω s) * e1 (ω (s + h))) (μ := μ)
    have hi4 := integral_add (hk2_int.sub (hmul_int2.const_mul 2)) he2_s_int
    have hi5 := integral_sub hk2_int (hmul_int2.const_mul 2)
    have hi6 := integral_const_mul (2 : ℝ) (fun ω : ℝ≥0 → ℝ≥0 ↦ e1 (ω s) * k1 (ω s)) (μ := μ)
    simp only [Pi.sub_apply] at hi1 hi4
    dsimp only [μ] at hi1 hi2 hi3 hi4 hi5 hi6 hcross ⊢
    linarith
  dsimp only [μ] at hlhs_split
  rw [hlhs_split]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  let ν := cbiKernel P hcons h (ω s)
  let _ := isProbabilityMeasure_cbiKernel P hcons h (ω s)
  have hz2_int : Integrable e2 ν :=
    Integrable.of_bound he2_m.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact he2_bd z)
  have hz1_int : Integrable e1 ν :=
    Integrable.of_bound he1_m.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact he1_bd z)
  have hrhs_alg : (fun z : ℝ≥0 ↦ (Real.exp (-(z : ℝ)) - Real.exp (-(ω s : ℝ))) ^ 2) =
      fun z ↦ (e2 z - 2 * (e1 (ω s) * e1 z)) + e2 (ω s) := by
    funext z
    dsimp only [e1, e2]
    have hsq1 : Real.exp (-(z : ℝ)) ^ 2 = Real.exp (-2 * (z : ℝ)) := by
      rw [sq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have hsq2 : Real.exp (-(ω s : ℝ)) ^ 2 = Real.exp (-2 * (ω s : ℝ)) := by
      rw [sq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    linear_combination hsq1 + hsq2
  rw [hrhs_alg]
  have hj1 : ∫ z : ℝ≥0, ((e2 z - 2 * (e1 (ω s) * e1 z)) + e2 (ω s)) ∂ν =
      (∫ z : ℝ≥0, (e2 z - 2 * (e1 (ω s) * e1 z)) ∂ν) + ∫ _ : ℝ≥0, e2 (ω s) ∂ν :=
    integral_add (hz2_int.sub ((hz1_int.const_mul (e1 (ω s))).const_mul 2)) (integrable_const _)
  have hj2 : ∫ z : ℝ≥0, (e2 z - 2 * (e1 (ω s) * e1 z)) ∂ν =
      (∫ z : ℝ≥0, e2 z ∂ν) - ∫ z : ℝ≥0, 2 * (e1 (ω s) * e1 z) ∂ν :=
    integral_sub hz2_int ((hz1_int.const_mul (e1 (ω s))).const_mul 2)
  have hj3 : ∫ z : ℝ≥0, 2 * (e1 (ω s) * e1 z) ∂ν =
      2 * (e1 (ω s) * ∫ z : ℝ≥0, e1 z ∂ν) := by
    rw [integral_const_mul, integral_const_mul]
  have hj5 : ∫ _ : ℝ≥0, e2 (ω s) ∂ν = e2 (ω s) := by
    rw [integral_const, probReal_univ, one_smul]
  dsimp only [ν, k1] at hj1 hj2 hj3 hj5 ⊢
  linarith

/-- At every deterministic time `t : ℝ≥0` and initial state `x : ℝ≥0`, the Skorokhod modification
`cbiCadlagMod P hcons` agrees `(cbiRawLaw P hcons x)`-almost everywhere with coordinate evaluation
`ω ↦ (ω t : ℝ)`. -/
theorem ae_eq_cbiCadlagMod (P : CBIParams) (hcons : P.IsConservative) (x t : ℝ≥0) :
    ∀ᵐ ω ∂(cbiRawLaw P hcons x), cbiCadlagMod P hcons ω t = (ω t : ℝ) := by
  let μ := cbiRawLaw P hcons x
  let _ := isProbabilityMeasure_cbiRawLaw P hcons x
  let r_m (m : ℕ) : ℝ≥0 := ratTimePR (dyadicRightRatPR m t)
  let h_m (m : ℕ) : ℝ≥0 := r_m m - t
  have hrm_gt : ∀ m : ℕ, t < r_m m := fun m ↦ by
    rw [← NNReal.coe_lt_coe, coe_ratTimePR_of_nonneg (dyadicRightRatPR_nonneg m t)]
    exact (dyadicRightRatPR_bounds m t).1
  have hrm_add : ∀ m : ℕ, t + h_m m = r_m m := fun m ↦ add_tsub_cancel_of_le (hrm_gt m).le
  have hhm_tend : Tendsto h_m atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun m ↦ tsub_pos_of_lt (hrm_gt m))
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ (1 / 2 : ℝ) ^ m)
      (fun m ↦ (h_m m).coe_nonneg) (fun m ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    dsimp only [h_m, r_m]
    rw [NNReal.coe_sub (hrm_gt m).le, coe_ratTimePR_of_nonneg (dyadicRightRatPR_nonneg m t)]
    linarith [(dyadicRightRatPR_bounds m t).2]
  let F_seq (m : ℕ) (ω : ℝ≥0 → ℝ≥0) : ℝ :=
    (Real.exp (-(ω (r_m m) : ℝ)) - Real.exp (-(ω t : ℝ))) ^ 2
  let F_lim (ω : ℝ≥0 → ℝ≥0) : ℝ :=
    (Real.exp (-cbiCadlagMod P hcons ω t) - Real.exp (-(ω t : ℝ))) ^ 2
  have hF_lim_meas : Measurable F_lim := by
    have hm1 := (SkorokhodSpace.measurable_eval t).comp (measurable_cbiCadlagMod P hcons)
    have hm2 : Measurable (fun ω : ℝ≥0 → ℝ≥0 ↦ (ω t : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply t)
    exact ((Real.continuous_exp.measurable.comp hm1.neg).sub
      (Real.continuous_exp.measurable.comp hm2.neg)).pow_const 2
  have hF_lim_bd : ∀ ω, ‖F_lim ω‖ ≤ 4 := fun ω ↦ by
    dsimp only [F_lim]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ Real.exp (-cbiCadlagMod P hcons ω t) := (Real.exp_pos _).le
    have h2 : Real.exp (-cbiCadlagMod P hcons ω t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cbiCadlagMod_nonneg P hcons ω t))
    have h3 : 0 ≤ Real.exp (-(ω t : ℝ)) := (Real.exp_pos _).le
    have h4 : Real.exp (-(ω t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ω t).coe_nonneg)
    nlinarith
  have hLHS_tend : Tendsto (fun m ↦ ∫ ω, F_seq m ω ∂μ) atTop (𝓝 (∫ ω, F_lim ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
      (fun m ↦ ?_) (integrable_const 4) (fun m ↦ Eventually.of_forall fun ω ↦ ?_) ?_
    · have hm_f : Measurable (F_seq m) := by
        dsimp only [F_seq]
        fun_prop
      exact hm_f.aestronglyMeasurable
    · dsimp only [F_seq]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ Real.exp (-(ω (r_m m) : ℝ)) := (Real.exp_pos _).le
      have h2 : Real.exp (-(ω (r_m m) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ω (r_m m)).coe_nonneg)
      have h3 : 0 ≤ Real.exp (-(ω t : ℝ)) := (Real.exp_pos _).le
      have h4 : Real.exp (-(ω t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ω t).coe_nonneg)
      nlinarith
    · filter_upwards [ae_mem_cbiGoodSet_cbiRawLaw P hcons x] with ω hω
      have ht_mod : Tendsto (fun m : ℕ ↦ (ω (r_m m) : ℝ)) atTop
          (𝓝 (cbiCadlagMod P hcons ω t)) :=
        tendsto_cbiCadlagMod_dyadic_of_good P hcons hω t
      exact (((Real.continuous_exp.continuousAt.tendsto.comp ht_mod.neg).sub_const _).pow 2)
  have hRHS_tend : Tendsto (fun m ↦ ∫ ω, F_seq m ω ∂μ) atTop (𝓝 0) := by
    have heq_m : ∀ m : ℕ, ∫ ω, F_seq m ω ∂μ =
        ∫ ω, (∫ z : ℝ≥0, (Real.exp (-(z : ℝ)) - Real.exp (-(ω t : ℝ))) ^ 2
          ∂(cbiKernel P hcons (h_m m) (ω t))) ∂μ := fun m ↦ by
      have h1 := integral_sq_exp_sub_cbiRawLaw_add P hcons x t (h_m m)
      have h2 : F_seq m = fun ω ↦
          (Real.exp (-(ω (t + h_m m) : ℝ)) - Real.exp (-(ω t : ℝ))) ^ 2 := by
        funext ω
        dsimp only [F_seq]
        rw [hrm_add m]
      rw [h2, h1]
    simp_rw [heq_m]
    have h0 : ∫ _ : ℝ≥0 → ℝ≥0, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
      (fun m ↦ ?_) (integrable_const 4) (fun m ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦
        (tendsto_integral_sq_exp_neg_sub_cbiKernel P hcons (ω t)).comp
          (hhm_tend.mono_right nhdsWithin_le_nhds))
    · let g_ker (m : ℕ) (y : ℝ≥0) : ℝ :=
        ∫ z : ℝ≥0, (Real.exp (-(z : ℝ)) - Real.exp (-(y : ℝ))) ^ 2 ∂(cbiKernel P hcons (h_m m) y)
      have hg_m : Measurable (g_ker m) := by
        let _ := isMarkovKernel_cbiKernel P hcons (h_m m)
        have hp_m : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦
            (Real.exp (-(p.2 : ℝ)) - Real.exp (-(p.1 : ℝ))) ^ 2) := by
          fun_prop
        exact hp_m.stronglyMeasurable.integral_kernel_prod_right'.measurable
      exact (hg_m.comp (measurable_pi_apply t)).aestronglyMeasurable
    · let _ := isProbabilityMeasure_cbiKernel P hcons (h_m m) (ω t)
      refine (norm_integral_le_of_norm_le_const (C := 4)
        (Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ Real.exp (-(z : ℝ)) := (Real.exp_pos _).le
      have h2 : Real.exp (-(z : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr z.coe_nonneg)
      have h3 : 0 ≤ Real.exp (-(ω t : ℝ)) := (Real.exp_pos _).le
      have h4 : Real.exp (-(ω t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ω t).coe_nonneg)
      nlinarith
  have hint_zero : ∫ ω, F_lim ω ∂μ = 0 := tendsto_nhds_unique hLHS_tend hRHS_tend
  have hF_lim_int : Integrable F_lim μ :=
    Integrable.of_bound hF_lim_meas.aestronglyMeasurable 4 (Eventually.of_forall hF_lim_bd)
  have hae_zero : F_lim =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hF_lim_int).mp hint_zero
  filter_upwards [hae_zero] with ω hω
  have hsq : (Real.exp (-cbiCadlagMod P hcons ω t) - Real.exp (-(ω t : ℝ))) ^ 2 = 0 := hω
  have hexp_eq : Real.exp (-cbiCadlagMod P hcons ω t) = Real.exp (-(ω t : ℝ)) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact neg_inj.mp (Real.exp_injective hexp_eq)

/-! ### 2. Universe-Polymorphic Canonical Realization on `ULift.{u} (SkorokhodSpace ℝ)` -/

section ULiftRealization

@[instance_reducible]
private def uliftSkorokhodMeasurableSpace.{u} :
    MeasurableSpace (ULift.{u} (SkorokhodSpace ℝ)) :=
  MeasurableSpace.comap ULift.down inferInstance

attribute [local instance] uliftSkorokhodMeasurableSpace

private def uliftEval.{u} (t : ℝ≥0) (ω : ULift.{u} (SkorokhodSpace ℝ)) : ℝ :=
  ω.down t

private def uliftFiltration.{u} :
    Filtration ℝ≥0 (uliftSkorokhodMeasurableSpace.{u}) where
  seq s := ⨆ r : Iic s, MeasurableSpace.comap (uliftEval.{u} r.val) inferInstance
  mono' s t hst := by
    dsimp only
    refine iSup_le fun r ↦ ?_
    exact le_iSup_of_le ⟨r.val, r.property.trans hst⟩ le_rfl
  le' _ := by
    refine iSup_le fun r ↦ ?_
    have hm : Measurable (uliftEval.{u} r.val) :=
      (SkorokhodSpace.measurable_eval r.val).comp (Measurable.of_comap_le le_rfl)
    exact hm.comap_le

private def uliftFinCylinders.{u} (s : ℝ≥0) : Set (Set (ULift.{u} (SkorokhodSpace ℝ))) :=
  {S | ∃ (J : Finset ℝ≥0) (_ : ∀ r ∈ J, r ≤ s) (B : Set (∀ _ : J, ℝ)),
    MeasurableSet B ∧ S = {ω | (fun r : J ↦ uliftEval.{u} r.val ω) ∈ B}}

private lemma isPiSystem_uliftFinCylinders.{u} (s : ℝ≥0) :
    IsPiSystem (uliftFinCylinders.{u} s) := by
  rintro S₁ ⟨J₁, hJ₁, B₁, hB₁, rfl⟩ S₂ ⟨J₂, hJ₂, B₂, hB₂, rfl⟩ _
  classical
  let J : Finset ℝ≥0 := J₁ ∪ J₂
  have hJ : ∀ r ∈ J, r ≤ s := fun r hr ↦ by
    rcases Finset.mem_union.mp hr with h1 | h2
    · exact hJ₁ r h1
    · exact hJ₂ r h2
  let p₁ : (∀ _ : J, ℝ) → (∀ _ : J₁, ℝ) :=
    Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ) Finset.subset_union_left
  let p₂ : (∀ _ : J, ℝ) → (∀ _ : J₂, ℝ) :=
    Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ) Finset.subset_union_right
  have hp₁ : Measurable p₁ := Finset.measurable_restrict₂ _
  have hp₂ : Measurable p₂ := Finset.measurable_restrict₂ _
  refine ⟨J, hJ, p₁ ⁻¹' B₁ ∩ p₂ ⁻¹' B₂, (hp₁ hB₁).inter (hp₂ hB₂), ?_⟩
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, p₁, p₂, Finset.restrict₂_def]

private lemma generateFrom_uliftFinCylinders.{u} (s : ℝ≥0) :
    MeasurableSpace.generateFrom (uliftFinCylinders.{u} s) = uliftFiltration.{u} s := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨J, hJ, B, hB, rfl⟩
    have hm : @Measurable (ULift.{u} (SkorokhodSpace ℝ)) (∀ _ : J, ℝ)
        (uliftFiltration.{u} s) inferInstance (fun ω (r : J) ↦ uliftEval.{u} r.val ω) :=
      @Measurable.of_eval _ J (fun _ ↦ ℝ) (uliftFiltration.{u} s) _ _ fun r ↦
        Measurable.of_comap_le (le_iSup
          (fun u : Iic s ↦ MeasurableSpace.comap (uliftEval.{u} u.val) inferInstance)
          ⟨r.val, hJ r.val r.property⟩)
    exact hm hB
  · refine iSup_le fun r ↦ ?_
    rintro _ ⟨A, hA, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨{r.val}, fun u hu ↦ (Finset.mem_singleton.mp hu).le.trans r.property,
        (fun w : (∀ _ : ({r.val} : Finset ℝ≥0), ℝ) ↦
          w ⟨r.val, Finset.mem_singleton_self r.val⟩) ⁻¹' A,
        measurable_pi_apply _ hA, ?_⟩
    ext ω
    simp

private lemma setIntegral_eq_of_uliftFinCylinders.{u}
    {μ : Measure (ULift.{u} (SkorokhodSpace ℝ))}
    {s : ℝ≥0} {f₁ f₂ : ULift.{u} (SkorokhodSpace ℝ) → ℝ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (hcyl : ∀ S ∈ uliftFinCylinders.{u} s, ∫ ω in S, f₁ ω ∂μ = ∫ ω in S, f₂ ω ∂μ) :
    ∀ A : Set (ULift.{u} (SkorokhodSpace ℝ)), MeasurableSet[uliftFiltration.{u} s] A →
      ∫ ω in A, f₁ ω ∂μ = ∫ ω in A, f₂ ω ∂μ := by
  have huniv_mem : Set.univ ∈ uliftFinCylinders.{u} s :=
    ⟨∅, fun _ hr ↦ (Finset.notMem_empty _ hr).elim, Set.univ, MeasurableSet.univ, by simp⟩
  have huniv_eq : ∫ ω, f₁ ω ∂μ = ∫ ω, f₂ ω ∂μ := by
    have h := hcyl Set.univ huniv_mem
    rwa [setIntegral_univ, setIntegral_univ] at h
  intro A hA
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ ↦ ∫ ω in S, f₁ ω ∂μ = ∫ ω in S, f₂ ω ∂μ)
    (generateFrom_uliftFinCylinders.{u} s).symm
    (isPiSystem_uliftFinCylinders.{u} s)
    (by simp)
    (fun S hS ↦ hcyl S hS)
    (fun S hSm hS_eq ↦ ?_)
    (fun g hg_disj hg_m hg_eq ↦ ?_)
    A hA
  · have hSm_tot : MeasurableSet S := (uliftFiltration.{u}.le s) S hSm
    have h1 := integral_add_compl hSm_tot hf₁
    have h2 := integral_add_compl hSm_tot hf₂
    linarith
  · have hg_tot : ∀ i, MeasurableSet (g i) := fun i ↦ (uliftFiltration.{u}.le s) (g i) (hg_m i)
    rw [integral_iUnion hg_tot hg_disj hf₁.integrableOn,
      integral_iUnion hg_tot hg_disj hf₂.integrableOn]
    exact tsum_congr hg_eq

/-- Constructive universe-polymorphic Dawson–Li realization theorem: every conservative admissible
`params : CBIParams` is realized on `ULift.{u} (SkorokhodSpace ℝ)` by a stochastically continuous,
Feller conservative CBI family generating an affine bond market. -/
theorem dawson_li_conservative_cbi_realization_aux.{u}
    {params : CBIParams} (hcons : params.IsConservative) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ),
      IsConservativeCBIFamily params ℱ P R ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
        Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0)) ∧
      ((∀ (t : ℝ≥0) (g : ℝ →ᵇ ℝ),
          ContinuousOn (fun x : ℝ ↦ ∫ ω, g (R t ω) ∂(P x)) (Ici 0)) ∧
        (∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
          Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))) ∧
      GeneratesAffineBondMarket ℱ P R := by
  let Ω : Type u := ULift.{u} (SkorokhodSpace ℝ)
  let mΩ : MeasurableSpace Ω := uliftSkorokhodMeasurableSpace.{u}
  let ℱ : Filtration ℝ≥0 mΩ := uliftFiltration.{u}
  let R : ℝ≥0 → Ω → ℝ := uliftEval.{u}
  let Φ_up : (ℝ≥0 → ℝ≥0) → Ω := fun w ↦ ULift.up (cbiCadlagMod params hcons w)
  have hup_meas : Measurable (ULift.up : SkorokhodSpace ℝ → Ω) := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap ULift.up (MeasurableSpace.comap ULift.down inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id.le
  have hΦ_meas : Measurable Φ_up :=
    hup_meas.comp (measurable_cbiCadlagMod params hcons)
  let law : ℝ → Measure Ω := fun x ↦ (cbiRawLaw params hcons x.toNNReal).map Φ_up
  have hprob : ∀ x : ℝ, IsProbabilityMeasure (law x) := fun x ↦ by
    let _ := isProbabilityMeasure_cbiRawLaw params hcons x.toNNReal
    exact (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  have hR_meas : ∀ t : ℝ≥0, Measurable (R t) := fun t ↦
    (SkorokhodSpace.measurable_eval t).comp (Measurable.of_comap_le le_rfl)
  have hR_adp : StronglyAdapted ℱ R := fun t ↦
    (Measurable.of_comap_le (le_iSup
      (fun r : Iic t ↦ MeasurableSpace.comap (uliftEval.{u} r.val) inferInstance)
      ⟨t, le_rfl⟩)).stronglyMeasurable
  have hR_cad : ∀ ω : Ω, IsCadlag (fun t : ℝ≥0 ↦ R t ω) := fun ω ↦ ω.down.isCadlag
  have hmap_R : ∀ (x : ℝ) (t : ℝ≥0),
      (law x).map (R t) = (cbiKernel params hcons t x.toNNReal).map ((↑) : ℝ≥0 → ℝ) :=
    fun x t ↦ by
      dsimp only [law]
      rw [Measure.map_map (hR_meas t) hΦ_meas]
      have hcomp_ae : (R t ∘ Φ_up) =ᵐ[cbiRawLaw params hcons x.toNNReal]
          (fun w : ℝ≥0 → ℝ≥0 ↦ (w t : ℝ)) :=
        ae_eq_cbiCadlagMod params hcons x.toNNReal t
      rw [Measure.map_congr hcomp_ae,
        show (fun w : ℝ≥0 → ℝ≥0 ↦ (w t : ℝ)) = ((↑) : ℝ≥0 → ℝ) ∘ (fun w ↦ w t) from rfl,
        ← Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply t),
        cbiRawLaw_map_eval params hcons x.toNNReal t]
  have hint_R : ∀ (x : ℝ) (t : ℝ≥0) {h : ℝ → ℝ} (hh_m : Measurable h),
      ∫ ω, h (R t ω) ∂(law x) =
        ∫ z : ℝ≥0, h (z : ℝ) ∂(cbiKernel params hcons t x.toNNReal) :=
    fun x t h hh_m ↦ by
      rw [← integral_map (hR_meas t).aemeasurable hh_m.aestronglyMeasurable,
        hmap_R x t,
        integral_map NNReal.continuous_coe.measurable.aemeasurable hh_m.aestronglyMeasurable]
  have hae_init : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ᵐ ω ∂(law x), R 0 ω = x := fun x hx ↦ by
    have hmap0 : (law x).map (R 0) = Measure.dirac x := by
      rw [hmap_R x 0, cbiKernel_zero_apply,
        Measure.map_dirac' NNReal.continuous_coe.measurable x.toNNReal, Real.coe_toNNReal x hx]
    have hmeas_ne : MeasurableSet ({x}ᶜ : Set ℝ) := (measurableSet_singleton x).compl
    have h0 : (law x) {ω | R 0 ω ≠ x} = 0 := by
      have hm := congrArg (fun ν : Measure ℝ ↦ ν ({x}ᶜ)) hmap0
      rw [Measure.map_apply (hR_meas 0) hmeas_ne, Measure.dirac_apply' x hmeas_ne,
        Set.indicator_of_notMem (by simp)] at hm
      exact hm
    rwa [ae_iff]
  have hae_nonneg : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ᵐ ω ∂(law x), ∀ t : ℝ≥0, 0 ≤ R t ω := fun x _ ↦ by
    let S_rat : Set Ω := ⋂ (q : ℚ) (_ : 0 ≤ q), {ω : Ω | 0 ≤ R (ratTimePR q) ω}
    have hS_meas : MeasurableSet S_rat :=
      MeasurableSet.biInter (to_countable _) fun q _ ↦
        measurableSet_le measurable_const (hR_meas (ratTimePR q))
    have hpre_univ : Φ_up ⁻¹' S_ratᶜ = ∅ := by
      ext w
      simp only [S_rat, mem_preimage, mem_compl_iff, mem_iInter, mem_ofPred_eq, not_forall,
        mem_empty_iff_false, iff_false, not_exists, not_not]
      intro q _
      exact cbiCadlagMod_nonneg params hcons w (ratTimePR q)
    have hnull : (law x) S_ratᶜ = 0 := by
      dsimp only [law]
      rw [Measure.map_apply hΦ_meas hS_meas.compl, hpre_univ, measure_empty]
    have hae_rat : ∀ᵐ ω ∂(law x), ω ∈ S_rat := by
      rwa [ae_iff]
    filter_upwards [hae_rat] with ω hω t
    simp only [S_rat, mem_iInter, mem_ofPred_eq] at hω
    have htend : Tendsto (fun m : ℕ ↦ R (ratTimePR (dyadicRightRatPR m t)) ω) atTop
        (𝓝 (R t ω)) := by
      refine ((hR_cad ω).isRightContinuous t).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun m ↦ by
          rw [mem_Ioi, ← NNReal.coe_lt_coe, coe_ratTimePR_of_nonneg (dyadicRightRatPR_nonneg m t)]
          exact (dyadicRightRatPR_bounds m t).1)
      rw [← NNReal.tendsto_coe]
      refine tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (g := fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      rw [Real.dist_eq, coe_ratTimePR_of_nonneg (dyadicRightRatPR_nonneg m t),
        abs_of_pos (sub_pos.mpr (dyadicRightRatPR_bounds m t).1)]
      linarith [(dyadicRightRatPR_bounds m t).2]
    exact ge_of_tendsto' htend fun m ↦ hω (dyadicRightRatPR m t) (dyadicRightRatPR_nonneg m t)
  have hmeas_semi : ∀ (t : ℝ≥0) (g : ℝ →ᵇ ℝ),
      Measurable (fun y : ℝ≥0 ↦ ∫ ω, g (R t ω) ∂(law (y : ℝ))) := fun t g ↦ by
    have heq : (fun y : ℝ≥0 ↦ ∫ ω, g (R t ω) ∂(law (y : ℝ))) =
        fun y : ℝ≥0 ↦ ∫ z : ℝ≥0, g (z : ℝ) ∂(cbiKernel params hcons t y) := by
      funext y
      rw [hint_R (y : ℝ) t g.continuous.measurable, toNNReal_coe_nnrealPR]
    rw [heq]
    exact (continuous_integral_bounded_cbiKernel params hcons t g).measurable
  have hmarkov_ce : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ (s t : ℝ≥0) (g : ℝ →ᵇ ℝ),
      (law x)[fun ω ↦ g (R (s + t) ω) | ℱ s] =ᵐ[law x]
        fun ω ↦ ∫ ω', g (R t ω') ∂(law (R s ω)) := by
    intro x _ s t g
    let _ := hprob x
    let f₁ : Ω → ℝ := fun ω ↦ g (R (s + t) ω)
    let k_g : ℝ → ℝ := fun y ↦ ∫ ω', g (R t ω') ∂(law y)
    let f₂ : Ω → ℝ := fun ω ↦ k_g (R s ω)
    have hk_cont : Continuous k_g := by
      have heq_k : k_g = fun y : ℝ ↦
          ∫ z : ℝ≥0, g (z : ℝ) ∂(cbiKernel params hcons t y.toNNReal) := by
        funext y
        dsimp only [k_g]
        rw [hint_R y t g.continuous.measurable]
      rw [heq_k]
      exact (continuous_integral_bounded_cbiKernel params hcons t g).comp
        continuous_real_toNNReal
    have hf₂_sm : StronglyMeasurable[ℱ s] f₂ :=
      hk_cont.comp_stronglyMeasurable (hR_adp s)
    have hf₁_int : Integrable f₁ (law x) :=
      Integrable.of_bound (g.continuous.measurable.comp (hR_meas (s + t))).aestronglyMeasurable
        ‖g‖ (Eventually.of_forall fun ω ↦ g.norm_coe_le_norm (R (s + t) ω))
    have hf₂_int : Integrable f₂ (law x) :=
      Integrable.of_bound ((hf₂_sm.mono (ℱ.le s)).aestronglyMeasurable) ‖g‖
        (Eventually.of_forall fun ω ↦ by
          let _ := hprob (R s ω)
          dsimp only [f₂, k_g]
          exact (norm_integral_le_of_norm_le_const (C := ‖g‖)
            (Eventually.of_forall fun ω' ↦ g.norm_coe_le_norm (R t ω'))).trans_eq (by simp))
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hf₁_int
      (fun _ _ _ ↦ hf₂_int.integrableOn) (fun A hA _ ↦ ?_) hf₂_sm.aestronglyMeasurable).symm
    refine setIntegral_eq_of_uliftFinCylinders.{u} hf₂_int hf₁_int (fun S hS ↦ ?_) A hA
    rcases hS with ⟨J, hJ, B, hB, rfl⟩
    have hS_m : MeasurableSet {ω : Ω | (fun r : J ↦ R r.val ω) ∈ B} :=
      (Measurable.of_eval fun r : J ↦ hR_meas r.val) hB
    rw [← integral_indicator hS_m, ← integral_indicator hS_m]
    dsimp only [law]
    have hind1_m : Measurable (Set.indicator {ω : Ω | (fun r : J ↦ R r.val ω) ∈ B} f₂) :=
      (hk_cont.measurable.comp (hR_meas s)).indicator hS_m
    have hind2_m : Measurable (Set.indicator {ω : Ω | (fun r : J ↦ R r.val ω) ∈ B} f₁) :=
      (g.continuous.measurable.comp (hR_meas (s + t))).indicator hS_m
    rw [integral_map hΦ_meas.aemeasurable hind1_m.aestronglyMeasurable,
      integral_map hΦ_meas.aemeasurable hind2_m.aestronglyMeasurable]
    let J_all : Finset ℝ≥0 := insert s (insert (s + t) J)
    have hae_J : ∀ᵐ w ∂(cbiRawLaw params hcons x.toNNReal),
        ∀ r ∈ J_all, cbiCadlagMod params hcons w r = (w r : ℝ) := by
      rw [Finset.eventually_all]
      intro r _
      exact ae_eq_cbiCadlagMod params hcons x.toNNReal r
    let coe_J : (∀ _ : J, ℝ≥0) → (∀ _ : J, ℝ) := fun u r ↦ (u r : ℝ)
    have hcoe_J : Measurable coe_J :=
      Measurable.of_eval fun r ↦ NNReal.continuous_coe.measurable.comp (measurable_pi_apply r)
    let B_nn : Set (∀ _ : J, ℝ≥0) := coe_J ⁻¹' B
    have hB_nn : MeasurableSet B_nn := hcoe_J hB
    have hcyl_m : MeasurableSet (cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B_nn) := by
      rw [← generateFrom_measurableCylinders]
      exact MeasurableSpace.measurableSet_generateFrom
        (cylinder_mem_measurableCylinders (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B_nn hB_nn)
    have hcongr1 : (fun w : ℝ≥0 → ℝ≥0 ↦
        Set.indicator {ω : Ω | (fun r : J ↦ R r.val ω) ∈ B} f₂ (Φ_up w))
          =ᵐ[cbiRawLaw params hcons x.toNNReal]
        Set.indicator (cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B_nn)
          (fun w ↦ ∫ z : ℝ≥0, g (z : ℝ) ∂(cbiKernel params hcons t (w s))) := by
      filter_upwards [hae_J] with w hw
      have hs_eq : R s (Φ_up w) = (w s : ℝ) :=
        hw s (Finset.mem_insert_self s _)
      have hmem_iff : Φ_up w ∈ {ω : Ω | (fun r : J ↦ R r.val ω) ∈ B} ↔
          w ∈ cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B_nn := by
        have hfn : (fun r : J ↦ R r.val (Φ_up w)) = coe_J (J.restrict w) := by
          funext r
          exact hw r.val (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem r.property))
        change (fun r : J ↦ R r.val (Φ_up w)) ∈ B ↔ coe_J (J.restrict w) ∈ B
        rw [hfn]
      by_cases hm : w ∈ cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B_nn
      · rw [Set.indicator_of_mem (hmem_iff.mpr hm), Set.indicator_of_mem hm]
        dsimp only [f₂, k_g]
        rw [hs_eq, hint_R (w s : ℝ) t g.continuous.measurable, toNNReal_coe_nnrealPR]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hm), Set.indicator_of_notMem hm]
    have hcongr2 : (fun w : ℝ≥0 → ℝ≥0 ↦
        Set.indicator {ω : Ω | (fun r : J ↦ R r.val ω) ∈ B} f₁ (Φ_up w))
          =ᵐ[cbiRawLaw params hcons x.toNNReal]
        Set.indicator (cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B_nn)
          (fun w ↦ g (w (s + t) : ℝ)) := by
      filter_upwards [hae_J] with w hw
      have hst_eq : R (s + t) (Φ_up w) = (w (s + t) : ℝ) :=
        hw (s + t) (Finset.mem_insert_of_mem (Finset.mem_insert_self (s + t) J))
      have hmem_iff : Φ_up w ∈ {ω : Ω | (fun r : J ↦ R r.val ω) ∈ B} ↔
          w ∈ cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B_nn := by
        have hfn : (fun r : J ↦ R r.val (Φ_up w)) = coe_J (J.restrict w) := by
          funext r
          exact hw r.val (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem r.property))
        change (fun r : J ↦ R r.val (Φ_up w)) ∈ B ↔ coe_J (J.restrict w) ∈ B
        rw [hfn]
      by_cases hm : w ∈ cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B_nn
      · rw [Set.indicator_of_mem (hmem_iff.mpr hm), Set.indicator_of_mem hm]
        dsimp only [f₁]
        rw [hst_eq]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hm), Set.indicator_of_notMem hm]
    rw [integral_congr_ae hcongr1, integral_congr_ae hcongr2,
      integral_indicator hcyl_m, integral_indicator hcyl_m]
    exact (setIntegral_cylinder_cbiRawLaw_eval_add params hcons x.toNNReal s t hJ hB_nn
      (g.continuous.measurable.comp NNReal.continuous_coe.measurable)
      (fun y ↦ by
        rw [← Real.norm_eq_abs]
        exact g.norm_coe_le_norm (y : ℝ))).symm
  have hmarkov : IsNonnegCadlagMarkovFamily ℱ law R :=
    ⟨fun x _ ↦ hprob x, hR_adp, hR_cad, hae_init, hae_nonneg, hmeas_semi, hmarkov_ce⟩
  have hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (law x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0) := by
    intro x hx ε hε
    have heq : (fun t : ℝ≥0 ↦ (law x) {ω : Ω | ε < |R t ω - x|}) =
        fun t : ℝ≥0 ↦ cbiKernel params hcons t x.toNNReal
          {z : ℝ≥0 | ε < |(z : ℝ) - (x.toNNReal : ℝ)|} := by
      funext t
      have hm_set : MeasurableSet {y : ℝ | ε < |y - x|} :=
        measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable
      have hm_map := congrArg (fun ν : Measure ℝ ↦ ν {y : ℝ | ε < |y - x|}) (hmap_R x t)
      rw [Measure.map_apply (hR_meas t) hm_set,
        Measure.map_apply NNReal.continuous_coe.measurable hm_set] at hm_map
      simpa only [Set.preimage, mem_ofPred_eq, Real.coe_toNNReal x hx] using hm_map
    rw [heq]
    exact (tendsto_measure_abs_sub_gt_cbiKernel params hcons x.toNNReal hε).mono_left
      nhdsWithin_le_nhds
  have hfeller_cont : ∀ (t : ℝ≥0) (g : ℝ →ᵇ ℝ),
      ContinuousOn (fun x : ℝ ↦ ∫ ω, g (R t ω) ∂(law x)) (Ici 0) := fun t g ↦ by
    have hc : Continuous (fun x : ℝ ↦
        ∫ z : ℝ≥0, g (z : ℝ) ∂(cbiKernel params hcons t x.toNNReal)) :=
      (continuous_integral_bounded_cbiKernel params hcons t g).comp continuous_real_toNNReal
    refine hc.continuousOn.congr fun x _ ↦ ?_
    rw [hint_R x t g.continuous.measurable]
  have hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(law x)) atTop (𝓝 0) :=
    fun t lam hlam ↦ by
      refine (tendsto_integral_exp_neg_cbiKernel_atTop params hcons t hlam).congr'
        (Eventually.of_forall fun x ↦ ?_)
      exact (hint_R x t (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).measurable).symm
  have hexp_mart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃lam : ℝ⦄, 0 < lam →
      Martingale (dynkinProcess (cbiGenerator params) R (expNegTest lam)) ℱ (law x) := by
    intro x hx lam hlam
    let _ := hprob x
    let M_dyn := dynkinProcess (cbiGenerator params) R (expNegTest lam)
    have hL_cont : Continuous (cbiGenerator params (expNegTest lam)) := by
      rw [funext (cbiGenerator_expNegTest params lam), expNegTest_def]
      fun_prop
    have hprog_R := hR_adp.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hR_cad ω).isRightContinuous
    have hprog_L : IsStronglyProgressive ℱ
        (fun u ω ↦ cbiGenerator params (expNegTest lam) (R u ω)) :=
      fun T ↦ hL_cont.comp_stronglyMeasurable (hprog_R T)
    have hadp_int := hprog_L.stronglyAdapted_timeIntegral
    have hadp_M : StronglyAdapted ℱ M_dyn := fun u ↦ by
      have heq_u : M_dyn u = fun ω ↦ expNegTest lam (R u ω) - expNegTest lam (R 0 ω) -
          ∫ r in (0 : ℝ)..(u : ℝ), cbiGenerator params (expNegTest lam) (R r.toNNReal ω) :=
        funext fun _ ↦ rfl
      rw [heq_u]
      exact (((contDiff_expNegTest lam (n := 1)).continuous.comp_stronglyMeasurable (hR_adp u)).sub
        ((contDiff_expNegTest lam (n := 1)).continuous.comp_stronglyMeasurable
          ((hR_adp 0).mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ u))))).sub (hadp_int u)
    let C_gen : ℝ := |params.branchingMechanism lam| * (1 / lam) +
      |params.immigrationMechanism lam|
    have hC_nn : 0 ≤ C_gen := by
      dsimp only [C_gen]
      positivity
    have hgen_bd_nn : ∀ y ≥ (0 : ℝ), |cbiGenerator params (expNegTest lam) y| ≤ C_gen :=
      fun y hy ↦ by
        rw [cbiGenerator_expNegTest, expNegTest_apply, abs_mul, abs_neg,
          abs_of_pos (Real.exp_pos _)]
        have h1 : |params.branchingMechanism lam * y + params.immigrationMechanism lam| ≤
            |params.branchingMechanism lam| * y + |params.immigrationMechanism lam| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_nonneg hy]
        have hy_exp : y * Real.exp (-lam * y) ≤ 1 / lam := by
          have hm := mul_le_mul_of_nonneg_right
            (show lam * y ≤ Real.exp (lam * y) by linarith [Real.add_one_le_exp (lam * y)])
            (Real.exp_pos (-lam * y)).le
          rw [← Real.exp_add, show lam * y + -lam * y = 0 by ring, Real.exp_zero,
            mul_assoc] at hm
          exact (le_div_iff₀' hlam).mpr hm
        have he_le1 : Real.exp (-lam * y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc |params.branchingMechanism lam * y + params.immigrationMechanism lam| *
              Real.exp (-lam * y)
            ≤ (|params.branchingMechanism lam| * y + |params.immigrationMechanism lam|) *
                Real.exp (-lam * y) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = |params.branchingMechanism lam| * (y * Real.exp (-lam * y)) +
              |params.immigrationMechanism lam| * Real.exp (-lam * y) := by ring
          _ ≤ |params.branchingMechanism lam| * (1 / lam) +
              |params.immigrationMechanism lam| * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hy_exp (abs_nonneg _))
                (mul_le_mul_of_nonneg_left he_le1 (abs_nonneg _))
          _ = C_gen := by
              dsimp only [C_gen]
              ring
    have hM_int : ∀ u : ℝ≥0, Integrable (M_dyn u) (law x) := fun u ↦ by
      refine Integrable.of_bound ((hadp_M u).mono (ℱ.le u)).aestronglyMeasurable
        (2 + (u : ℝ) * C_gen) ?_
      filter_upwards [hae_nonneg hx] with ω hω
      dsimp only [M_dyn, dynkinProcess_apply]
      rw [Real.norm_eq_abs]
      have he_u : |expNegTest lam (R u ω)| ≤ 1 := by
        rw [expNegTest_apply, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hω u])
      have he_0 : |expNegTest lam (R 0 ω)| ≤ 1 := by
        rw [expNegTest_apply, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hω 0])
      have hi_cad : IntervalIntegrable
          (fun r : ℝ ↦ cbiGenerator params (expNegTest lam) (R r.toNNReal ω))
          volume 0 (u : ℝ) := by
        let yPath : SkorokhodSpace ℝ := ⟨fun s ↦ cbiGenerator params (expNegTest lam) (R s ω),
          ⟨fun s ↦ hL_cont.continuousAt.comp_continuousWithinAt
            ((hR_cad ω).isRightContinuous s),
            fun s ↦ by
              obtain ⟨l, hl⟩ := (hR_cad ω).tendsto_nhdsLT s
              exact ⟨_, hL_cont.continuousAt.tendsto.comp hl⟩⟩⟩
        exact yPath.intervalIntegrable 0 (u : ℝ)
      have hI_bd : |∫ r in (0 : ℝ)..(u : ℝ),
          cbiGenerator params (expNegTest lam) (R r.toNNReal ω)| ≤ (u : ℝ) * C_gen := by
        refine (intervalIntegral.abs_integral_le_integral_abs u.coe_nonneg).trans ?_
        calc ∫ r in (0 : ℝ)..(u : ℝ), |cbiGenerator params (expNegTest lam) (R r.toNNReal ω)|
            ≤ ∫ _ in (0 : ℝ)..(u : ℝ), C_gen :=
              intervalIntegral.integral_mono_on u.coe_nonneg hi_cad.abs
                (continuous_const.intervalIntegrable 0 (u : ℝ))
                (fun r _ ↦ hgen_bd_nn _ (hω r.toNNReal))
          _ = (u : ℝ) * C_gen := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have ht1 := norm_sub_le (expNegTest lam (R u ω) - expNegTest lam (R 0 ω))
        (∫ r in (0 : ℝ)..(u : ℝ), cbiGenerator params (expNegTest lam) (R r.toNNReal ω))
      have ht2 := norm_sub_le (expNegTest lam (R u ω)) (expNegTest lam (R 0 ω))
      simp only [Real.norm_eq_abs] at ht1 ht2
      linarith
    refine ⟨hadp_M, fun {s t} hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hM_int t)
      (fun _ _ _ ↦ (hM_int s).integrableOn) (fun A hA _ ↦ ?_)
      (hadp_M s).aestronglyMeasurable).symm
    have hA_m : MeasurableSet A := (ℱ.le s) A hA
    let e_bcf : ℝ →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y : ℝ ↦ expNegTest lam (max 0 y))
        ((contDiff_expNegTest lam (n := 1)).continuous.comp (continuous_const.max continuous_id))
        1 (fun y ↦ by
          rw [Real.norm_eq_abs, expNegTest_apply, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_left (0 : ℝ) y]))
    let g_bcf : ℝ →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y : ℝ ↦ cbiGenerator params (expNegTest lam) (max 0 y))
        (hL_cont.comp (continuous_const.max continuous_id))
        C_gen (fun y ↦ by
          rw [Real.norm_eq_abs]
          exact hgen_bd_nn (max 0 y) (le_max_left 0 y))
    have hdiff_eq : ∀ᵐ ω ∂(law x).restrict A,
        M_dyn t ω - M_dyn s ω =
          (e_bcf (R t ω) - e_bcf (R s ω)) -
            ∫ r in Ioc (s : ℝ) (t : ℝ), g_bcf (R r.toNNReal ω) := by
      filter_upwards [ae_restrict_of_ae (hae_nonneg hx)] with ω hω
      dsimp only [M_dyn, dynkinProcess_apply]
      have hi_cad : ∀ a b : ℝ, IntervalIntegrable
          (fun r : ℝ ↦ cbiGenerator params (expNegTest lam) (R r.toNNReal ω)) volume a b := by
        intro a b
        let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ cbiGenerator params (expNegTest lam) (R u ω),
          ⟨fun u ↦ hL_cont.continuousAt.comp_continuousWithinAt
            ((hR_cad ω).isRightContinuous u),
            fun u ↦ by
              obtain ⟨l, hl⟩ := (hR_cad ω).tendsto_nhdsLT u
              exact ⟨_, hL_cont.continuousAt.tendsto.comp hl⟩⟩⟩
        exact yPath.intervalIntegrable a b
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hi_cad 0 (s : ℝ)) (hi_cad (s : ℝ) (t : ℝ))
      have he_t : e_bcf (R t ω) = expNegTest lam (R t ω) := by
        change expNegTest lam (max 0 (R t ω)) = expNegTest lam (R t ω)
        rw [max_eq_right (hω t)]
      have he_s : e_bcf (R s ω) = expNegTest lam (R s ω) := by
        change expNegTest lam (max 0 (R s ω)) = expNegTest lam (R s ω)
        rw [max_eq_right (hω s)]
      have hg_int : ∫ r in (s : ℝ)..(t : ℝ),
            cbiGenerator params (expNegTest lam) (R r.toNNReal ω) =
          ∫ r in Ioc (s : ℝ) (t : ℝ), g_bcf (R r.toNNReal ω) := by
        rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        change cbiGenerator params (expNegTest lam) (R r.toNNReal ω) =
          cbiGenerator params (expNegTest lam) (max 0 (R r.toNNReal ω))
        rw [max_eq_right (hω r.toNNReal)]
      linarith
    suffices hzero : ∫ ω in A, (M_dyn t ω - M_dyn s ω) ∂(law x) = 0 by
      rw [integral_sub (hM_int t).integrableOn (hM_int s).integrableOn] at hzero
      exact (sub_eq_zero.mp hzero).symm
    rw [integral_congr_ae hdiff_eq]
    have hprod_sm : StronglyMeasurable
        (Function.uncurry fun r : ℝ ↦ fun ω : Ω ↦ g_bcf (R (min r.toNNReal t) ω)) := by
      have h1 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
          (fun p : ℝ × Ω ↦ R (min p.1.toNNReal t) p.2) :=
        (hprog_R t).comp_measurable
          (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
            (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
      exact g_bcf.continuous.comp_stronglyMeasurable
        (h1.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t)))
    let ν_t : Measure ℝ := volume.restrict (Ioc (s : ℝ) (t : ℝ))
    let μ_A : Measure Ω := (law x).restrict A
    have _ : IsFiniteMeasure ν_t := ⟨by simp [ν_t]⟩
    have _ : IsFiniteMeasure μ_A :=
      ⟨(Measure.restrict_apply_univ A).trans_lt (measure_lt_top _ _)⟩
    have hprod_int : Integrable
        (Function.uncurry fun r : ℝ ↦ fun ω : Ω ↦ g_bcf (R (min r.toNNReal t) ω))
        (ν_t.prod μ_A) :=
      Integrable.of_bound hprod_sm.aestronglyMeasurable C_gen
        (Eventually.of_forall fun p ↦ (g_bcf.norm_coe_le_norm _).trans (by
          dsimp only [g_bcf]
          exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC_nn _))
    have hfub1 : ∫ ω in A, (∫ r in Ioc (s : ℝ) (t : ℝ), g_bcf (R r.toNNReal ω)) ∂(law x) =
        ∫ r in Ioc (s : ℝ) (t : ℝ), (∫ ω in A, g_bcf (R r.toNNReal ω) ∂(law x)) := by
      have hmin_eq : ∀ ω : Ω,
          (∫ r in Ioc (s : ℝ) (t : ℝ), g_bcf (R r.toNNReal ω)) =
            ∫ r, g_bcf (R (min r.toNNReal t) ω) ∂ν_t := fun ω ↦
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          have hrt : r.toNNReal ≤ t := by
            rw [← NNReal.coe_le_coe,
              Real.coe_toNNReal r (s.coe_nonneg.trans hr.1.le)]
            exact hr.2
          rw [min_eq_left hrt]
      simp_rw [hmin_eq]
      change (∫ ω, (∫ r, g_bcf (R (min r.toNNReal t) ω) ∂ν_t) ∂μ_A) = _
      rw [(MeasureTheory.integral_integral_swap hprod_int).symm]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hrt : r.toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (s.coe_nonneg.trans hr.1.le)]
        exact hr.2
      simp_rw [min_eq_left hrt]
      rfl
    obtain ⟨K_fn, hK_def, hK_cont, hK_bd⟩ : ∃ K_fn : ℝ → ℝ≥0 → ℝ,
        (∀ v z, K_fn v z = ∫ y : ℝ≥0, cbiGenerator params (expNegTest lam) (y : ℝ)
          ∂(cbiKernel params hcons v.toNNReal z)) ∧
        Continuous (Function.uncurry K_fn) ∧
        (∀ v z, |K_fn v z| ≤ C_gen) := by
      refine ⟨fun v z ↦ -(params.immigrationMechanism (cbiPsi params hcons v.toNNReal lam) +
            (z : ℝ) * params.branchingMechanism (cbiPsi params hcons v.toNNReal lam)) *
          Real.exp (-cbiPhi params hcons v.toNNReal lam -
            (z : ℝ) * cbiPsi params hcons v.toNNReal lam),
        fun v z ↦ (integral_cbiGenerator_expNegTest_eq_deriv
          params hcons hlam v.toNNReal z).symm, ?_, ?_⟩
      · have hc_psi : Continuous (fun q : ℝ × ℝ≥0 ↦ cbiPsi params hcons q.1.toNNReal lam) :=
          ((continuous_cbiPsi_time params hcons hlam.le).comp continuous_real_toNNReal).comp
            continuous_fst
        have hc_phi : Continuous (fun q : ℝ × ℝ≥0 ↦ cbiPhi params hcons q.1.toNNReal lam) :=
          ((continuous_cbiPhi_time params hcons hlam.le).comp continuous_real_toNNReal).comp
            continuous_fst
        have hc_z : Continuous (fun q : ℝ × ℝ≥0 ↦ (q.2 : ℝ)) :=
          NNReal.continuous_coe.comp continuous_snd
        exact ((params.continuousOn_immigrationMechanism.comp_continuous hc_psi
            fun q ↦ cbiPsi_nonneg params hcons q.1.toNNReal lam).add
          (hc_z.mul (params.continuousOn_branchingMechanism.comp_continuous hc_psi
            fun q ↦ cbiPsi_nonneg params hcons q.1.toNNReal lam))).neg.mul
          (Real.continuous_exp.comp (hc_phi.neg.sub (hc_z.mul hc_psi)))
      · intro v z
        dsimp only
        rw [← integral_cbiGenerator_expNegTest_eq_deriv params hcons hlam v.toNNReal z]
        let _ := isProbabilityMeasure_cbiKernel params hcons v.toNNReal z
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := C_gen)
          (Eventually.of_forall fun y ↦ ?_)).trans_eq (by simp)
        rw [Real.norm_eq_abs]
        exact hgen_bd_nn (y : ℝ) y.coe_nonneg
    have hstep_r : ∀ r ∈ Ioc (s : ℝ) (t : ℝ),
        ∫ ω in A, g_bcf (R r.toNNReal ω) ∂(law x) =
          ∫ ω in A, K_fn (r - (s : ℝ)) (R s ω).toNNReal ∂(law x) :=
      fun r hr ↦ by
        have hrs : r.toNNReal = s + (r - (s : ℝ)).toNNReal := by
          apply NNReal.eq
          rw [NNReal.coe_add, Real.coe_toNNReal r (s.coe_nonneg.trans hr.1.le),
            Real.coe_toNNReal (r - (s : ℝ)) (sub_nonneg.mpr hr.1.le)]
          ring
        rw [hrs]
        have hce := hmarkov_ce hx s (r - (s : ℝ)).toNNReal g_bcf
        have hg_st_int : Integrable (fun ω ↦ g_bcf (R (s + (r - (s : ℝ)).toNNReal) ω)) (law x) :=
          Integrable.of_bound
            (g_bcf.continuous.measurable.comp (hR_meas _)).aestronglyMeasurable ‖g_bcf‖
            (Eventually.of_forall fun ω ↦ g_bcf.norm_coe_le_norm _)
        rw [← setIntegral_condExp (ℱ.le s) hg_st_int hA, setIntegral_congr_ae hA_m
          (hce.mono fun ω hω _ ↦ hω)]
        refine setIntegral_congr_fun hA_m fun ω _ ↦ ?_
        rw [hK_def, hint_R (R s ω) (r - (s : ℝ)).toNNReal g_bcf.continuous.measurable]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        change cbiGenerator params (expNegTest lam) (max 0 (y : ℝ)) = _
        rw [max_eq_right y.coe_nonneg]
    have hprod2_m : Measurable
        (Function.uncurry fun r : ℝ ↦ fun ω : Ω ↦ K_fn (r - (s : ℝ)) (R s ω).toNNReal) :=
      hK_cont.measurable.comp ((measurable_fst.sub measurable_const).prodMk
        (measurable_real_toNNReal.comp ((hR_meas s).comp measurable_snd)))
    have hprod2_int : Integrable
        (Function.uncurry fun r : ℝ ↦ fun ω : Ω ↦ K_fn (r - (s : ℝ)) (R s ω).toNNReal)
        (ν_t.prod μ_A) :=
      Integrable.of_bound hprod2_m.aestronglyMeasurable C_gen
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]
          exact hK_bd _ _)
    have hfub2 : ∫ r in Ioc (s : ℝ) (t : ℝ),
          (∫ ω in A, K_fn (r - (s : ℝ)) (R s ω).toNNReal ∂(law x)) =
        ∫ ω in A, (∫ r in Ioc (s : ℝ) (t : ℝ), K_fn (r - (s : ℝ)) (R s ω).toNNReal) ∂(law x) :=
      MeasureTheory.integral_integral_swap hprod2_int
    have hI_eval : ∫ ω in A, (∫ r in Ioc (s : ℝ) (t : ℝ), g_bcf (R r.toNNReal ω)) ∂(law x) =
        ∫ ω in A, (e_bcf (R t ω) - e_bcf (R s ω)) ∂(law x) := by
      rw [hfub1, setIntegral_congr_fun measurableSet_Ioc hstep_r, hfub2]
      have hinner_eq : ∀ᵐ ω ∂(law x).restrict A,
          (∫ r in Ioc (s : ℝ) (t : ℝ), K_fn (r - (s : ℝ)) (R s ω).toNNReal) =
            (∫ ω', e_bcf (R (t - s) ω') ∂(law (R s ω))) - e_bcf (R s ω) := by
        filter_upwards [ae_restrict_of_ae (hae_nonneg hx)] with ω hω
        rw [← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst),
          intervalIntegral.integral_comp_sub_right (fun v ↦ K_fn v (R s ω).toNNReal) (s : ℝ),
          sub_self, ← NNReal.coe_sub hst]
        have hftc := integral_cbiGenerator_expNegTest_cbiKernel params hcons hlam
          (t - s) (R s ω).toNNReal
        have hk_congr : ∫ x_1 in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), K_fn x_1 (R s ω).toNNReal =
            ∫ x_1 in (0 : ℝ)..((t - s : ℝ≥0) : ℝ),
              ∫ y : ℝ≥0, cbiGenerator params (expNegTest lam) (y : ℝ)
                ∂(cbiKernel params hcons x_1.toNNReal (R s ω).toNNReal) :=
          intervalIntegral.integral_congr fun v _ ↦ hK_def v (R s ω).toNNReal
        rw [hk_congr, ← hftc, Real.coe_toNNReal (R s ω) (hω s),
          hint_R (R s ω) (t - s) e_bcf.continuous.measurable]
        have he1 : ∀ y : ℝ≥0, e_bcf (y : ℝ) = expNegTest lam (y : ℝ) := fun y ↦ by
          change expNegTest lam (max 0 (y : ℝ)) = expNegTest lam (y : ℝ)
          rw [max_eq_right y.coe_nonneg]
        have he2 : e_bcf (R s ω) = expNegTest lam (R s ω) := by
          change expNegTest lam (max 0 (R s ω)) = expNegTest lam (R s ω)
          rw [max_eq_right (hω s)]
        simp_rw [he1, he2]
      rw [integral_congr_ae hinner_eq]
      have he_t_int : Integrable (fun ω ↦ e_bcf (R t ω)) (law x) :=
        Integrable.of_bound (e_bcf.continuous.measurable.comp (hR_meas t)).aestronglyMeasurable
          ‖e_bcf‖ (Eventually.of_forall fun ω ↦ e_bcf.norm_coe_le_norm _)
      have he_s_int : Integrable (fun ω ↦ e_bcf (R s ω)) (law x) :=
        Integrable.of_bound (e_bcf.continuous.measurable.comp (hR_meas s)).aestronglyMeasurable
          ‖e_bcf‖ (Eventually.of_forall fun ω ↦ e_bcf.norm_coe_le_norm _)
      have hke_m : Measurable (fun y : ℝ ↦ ∫ ω', e_bcf (R (t - s) ω') ∂(law y)) := by
        have heq_ke : (fun y : ℝ ↦ ∫ ω', e_bcf (R (t - s) ω') ∂(law y)) =
            fun y : ℝ ↦ ∫ z : ℝ≥0, e_bcf (z : ℝ)
              ∂(cbiKernel params hcons (t - s) y.toNNReal) := by
          funext y
          rw [hint_R y (t - s) e_bcf.continuous.measurable]
        rw [heq_ke]
        exact ((continuous_integral_bounded_cbiKernel params hcons (t - s) e_bcf).comp
          continuous_real_toNNReal).measurable
      have hk_e_int : Integrable (fun ω ↦ ∫ ω', e_bcf (R (t - s) ω') ∂(law (R s ω))) (law x) :=
        Integrable.of_bound
          ((hke_m.comp (hR_meas s)).aestronglyMeasurable)
          ‖e_bcf‖ (Eventually.of_forall fun ω ↦ by
            let _ := hprob (R s ω)
            exact (norm_integral_le_of_norm_le_const (C := ‖e_bcf‖)
              (Eventually.of_forall fun _ ↦ e_bcf.norm_coe_le_norm _)).trans_eq (by simp))
      have hts_eq : s + (t - s) = t := add_tsub_cancel_of_le hst
      have hce_e := hmarkov_ce hx s (t - s) e_bcf
      rw [hts_eq] at hce_e
      have hset_e : ∫ ω in A, (∫ ω', e_bcf (R (t - s) ω') ∂(law (R s ω))) ∂(law x) =
          ∫ ω in A, e_bcf (R t ω) ∂(law x) := by
        rw [← setIntegral_congr_ae hA_m (hce_e.mono fun ω hω _ ↦ hω),
          setIntegral_condExp (ℱ.le s) he_t_int hA]
      rw [integral_sub hk_e_int.integrableOn he_s_int.integrableOn, hset_e,
        ← integral_sub he_t_int.integrableOn he_s_int.integrableOn]
    have he_diff_int : Integrable (fun ω ↦ e_bcf (R t ω) - e_bcf (R s ω)) μ_A :=
      ((Integrable.of_bound (e_bcf.continuous.measurable.comp (hR_meas t)).aestronglyMeasurable
        ‖e_bcf‖ (Eventually.of_forall fun _ ↦ e_bcf.norm_coe_le_norm _)).sub
      (Integrable.of_bound (e_bcf.continuous.measurable.comp (hR_meas s)).aestronglyMeasurable
        ‖e_bcf‖ (Eventually.of_forall fun _ ↦ e_bcf.norm_coe_le_norm _))).integrableOn
    have hg_I_int : Integrable
        (fun ω ↦ ∫ r in Ioc (s : ℝ) (t : ℝ), g_bcf (R r.toNNReal ω)) μ_A := by
      have h1 := hprod_int.integral_prod_right
      refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        dsimp only [Function.uncurry]
        have hrt : r.toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (s.coe_nonneg.trans hr.1.le)]
          exact hr.2
        rw [min_eq_left hrt]
    rw [integral_sub he_diff_int hg_I_int, hI_eval, sub_self]
  have hCBI : IsConservativeCBIFamily params ℱ law R :=
    isConservativeCBIFamily_of_expNegTest_martingale hmarkov hexp_mart
  exact ⟨Ω, mΩ, ℱ, law, R, hCBI, hstoch, ⟨hfeller_cont, hfeller_decay⟩,
    hCBI.exists_martingale_discountedBondProcess.2⟩

end ULiftRealization

end ProbabilityTheory

end
