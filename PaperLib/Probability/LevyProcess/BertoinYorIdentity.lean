/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ExponentialFunctional
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.LevyProcess.LevyMaximal
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bertoin–Yor Negative-Moment Identity for Exponential Functionals

Proves the right-differentiability and Jensen lower bound of the cumulant generating function
$\psi(q) = \log \mathbb{E}[e^{q\xi_1}]$ at $0$, the Bertoin–Yor negative-moment recursion
$\mathbb{E}[I_\xi^{-(\alpha + 1)}] = (\psi(\alpha)/\alpha)\,\mathbb{E}[I_\xi^{-\alpha}]$, the
first negative-moment identity $\mathbb{E}[I_\xi^{-1}] = \mathbb{E}[\xi_1]$, the explicit
closed-form negative integer moments
$\mathbb{E}[I_\xi^{-k}] = \mathbb{E}[\xi_1]\,\prod_{j=1}^{k-1}\psi(j) / (k-1)!$, and positive
and sharpness witnesses under standard Lean axioms.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Bertoin–Yor Negative-Moment Identity and Witnesses -/

section BertoinYor

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}

/-- Right-derivative of the cumulant generating function `q ↦ cgf (ξ 1) P q` at `0`. -/
theorem hasDerivWithinAt_cgf_zero (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    (h1 : Integrable (ξ 1) P) :
    HasDerivWithinAt (fun q ↦ cgf (ξ 1) P q) (∫ ω, ξ 1 ω ∂P) (Set.Ici 0) 0 := by
  have hP := hξ.isProbabilityMeasure
  let F (q : ℝ) : ℝ := ∫ ω, Real.exp (q * ξ 1 ω) ∂P
  have hF0 : F 0 = 1 := by simp [F]
  have hF_deriv : HasDerivWithinAt F (∫ ω, ξ 1 ω ∂P) (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]]
    have hslope_eq : slope F 0 =ᶠ[𝓝[>] 0] fun q ↦ ∫ ω, (Real.exp (q * ξ 1 ω) - 1) / q ∂P := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with q hq
      have hsub : F q - 1 = ∫ ω, (Real.exp (q * ξ 1 ω) - 1) ∂P := by
        simpa [F] using (integral_sub (hexp q hq.1.le) (integrable_const 1)).symm
      rw [slope_def_field, sub_zero, hF0, hsub, div_eq_inv_mul, ← integral_const_mul]
      congr 1; ext ω; ring
    have hten : Tendsto (fun q ↦ ∫ ω, (Real.exp (q * ξ 1 ω) - 1) / q ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, ξ 1 ω ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω ↦ |ξ 1 ω| + Real.exp (ξ 1 ω))
        (Eventually.of_forall fun q ↦ (((Real.continuous_exp.measurable.comp
          (measurable_const.mul (hξ.measurable_eval zero_le_one))).sub_const 1).div_const
          q).aestronglyMeasurable)
        ?_ (h1.abs.add (by simpa using hexp 1 zero_le_one)) ?_
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with q hq
        refine ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hq.1, div_le_iff₀ hq.1]
        rcases le_or_gt 0 (ξ 1 ω) with hx | hx
        · have h1le : 1 ≤ Real.exp (q * ξ 1 ω) := Real.one_le_exp (mul_nonneg hq.1.le hx)
          have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (ξ 1 ω))
            (sub_nonneg.mpr hq.2) hq.1.le (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
          rw [abs_of_nonneg (sub_nonneg.mpr h1le)]
          nlinarith [abs_nonneg (ξ 1 ω), Real.exp_pos (ξ 1 ω), hq.1]
        · have hle1 : Real.exp (q * ξ 1 ω) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq.1.le hx.le)
          have hadd := Real.add_one_le_exp (q * ξ 1 ω)
          rw [abs_of_nonpos (sub_nonpos.mpr hle1), abs_of_neg hx]
          nlinarith [Real.exp_pos (ξ 1 ω), hq.1]
      · refine ae_of_all _ fun ω ↦ ?_
        have hd : HasDerivAt (fun q : ℝ ↦ Real.exp (q * ξ 1 ω)) (ξ 1 ω) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ 1 ω)).exp
        refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q _
        simp [slope_def_field, div_eq_inv_mul]
    exact hten.congr' hslope_eq.symm
  have hlog : HasDerivAt Real.log 1⁻¹ (F 0) := by
    simpa [hF0] using Real.hasDerivAt_log one_ne_zero
  simpa [F, cgf, mgf, Function.comp_def] using hlog.comp_hasDerivWithinAt (0 : ℝ) hF_deriv

/-- Jensen lower bound `q * 𝔼[ξ 1] ≤ cgf (ξ 1) P q` for all `q ≥ 0`. -/
theorem mul_le_cgf_of_nonneg (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    (h1 : Integrable (ξ 1) P) {q : ℝ} (hq : 0 ≤ q) :
    q * ∫ ω, ξ 1 ω ∂P ≤ cgf (ξ 1) P q := by
  have hP := hξ.isProbabilityMeasure
  have hjensen : Real.exp (∫ ω, q * ξ 1 ω ∂P) ≤ ∫ ω, Real.exp (q * ξ 1 ω) ∂P :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) (h1.const_mul q) (hexp q hq)
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rwa [Real.log_exp, integral_const_mul] at hlog

private lemma expFunctionalTail_split_Icc {f : ℝ → ℝ}
    (hint : IntegrableOn (fun s ↦ Real.exp (-f s)) (Set.Ioi 0) volume)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in Set.Ioi t, Real.exp (-f s) =
      ((∫ s in Set.Ioi 1, Real.exp (-f s)) +
        ∫ s in (0 : ℝ)..1, (Set.Ioc (0 : ℝ) 1).indicator (fun u ↦ Real.exp (-f u)) s) -
        ∫ s in (0 : ℝ)..t, (Set.Ioc (0 : ℝ) 1).indicator (fun u ↦ Real.exp (-f u)) s := by
  let g (s : ℝ) := (Set.Ioc (0 : ℝ) 1).indicator (fun u ↦ Real.exp (-f u)) s
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hint.mono_set Set.Ioc_subset_Ioi_self)
  have hint_t := hint.mono_set (Set.Ioi_subset_Ioi ht.1)
  have hadd : (∫ s in Set.Ioi t, Real.exp (-f s)) =
      (∫ s in t..1, g s) + ∫ s in Set.Ioi 1, Real.exp (-f s) := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi ht.2).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_t.mono_set Set.Ioc_subset_Ioi_self) (hint_t.mono_set (Set.Ioi_subset_Ioi ht.2)),
      intervalIntegral.integral_of_le ht.2]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1.trans_lt hs.1, hs.2⟩)
        (fun u ↦ Real.exp (-f u))).symm
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg_int.intervalIntegrable (a := 0) (b := t))
    (hg_int.intervalIntegrable (a := t) (b := 1))
  linarith

private lemma intervalIntegrable_deriv_expFunctionalTail {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    (hint : IntegrableOn (fun s ↦ Real.exp (-f s)) (Set.Ioi 0) volume)
    {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun t ↦ α * Real.exp (-f t) *
        (∫ s in Set.Ioi t, Real.exp (-f s)) ^ (-(α + 1))) volume 0 1 := by
  let J (t : ℝ) : ℝ := ∫ s in Set.Ioi t, Real.exp (-f s)
  let g (s : ℝ) := (Set.Ioc (0 : ℝ) 1).indicator (fun u ↦ Real.exp (-f u)) s
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hint.mono_set Set.Ioc_subset_Ioi_self)
  have hJ_cont : ContinuousOn J (Set.Icc 0 1) :=
    (continuousOn_const.sub ((intervalIntegral.continuousOn_primitive_interval
      hg_int.integrableOn).mono (by rw [Set.uIcc_of_le zero_le_one]))).congr
      fun t ht ↦ expFunctionalTail_split_Icc hint ht
  have hJ_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < J t :=
    pos_expFunctionalTail_of_integrableOn hf ht.1 (hint.mono_set (Set.Ioi_subset_Ioi ht.1))
  have hmeas_g : AEStronglyMeasurable
      (fun t ↦ α * Real.exp (-f t) * (J t) ^ (-(α + 1))) (volume.restrict (Set.Ioc 0 1)) :=
    ((hint.mono_set Set.Ioc_subset_Ioi_self).aestronglyMeasurable.const_mul α).mul
      (((hJ_cont.rpow_const (fun t ht ↦ Or.inl (hJ_pos ht).ne')).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  obtain ⟨M, _, hM⟩ := ((isCadlag_bdd_Icc (f := fun s ↦ Real.exp (-f s))
    (hf.continuous_comp (Real.continuous_exp.comp continuous_neg)) zero_le_one).1).exists_ge 0
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := α * M * (J 1) ^ (-(α + 1)))).mono' hmeas_g ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hα.le (Real.exp_pos _).le)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _))]
  have hJ_anti : J 1 ≤ J t := setIntegral_mono_set
    (hint.mono_set (Set.Ioi_subset_Ioi ht.1.le)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (Set.Ioi_subset_Ioi ht.2).eventuallySubset
  have hf_le : Real.exp (-f t) ≤ M := hM _ (Set.mem_image_of_mem _ ⟨ht.1.le, ht.2⟩)
  have hrpow_le : (J t) ^ (-(α + 1)) ≤ (J 1) ^ (-(α + 1)) :=
    Real.rpow_le_rpow_of_nonpos (hJ_pos ⟨zero_le_one, le_rfl⟩) hJ_anti (by linarith)
  gcongr

/-- Bertoin–Yor recursion for negative moments of `expFunctional ξ`: for all `α > 0`,
`𝔼[I_ξ^{-(α + 1)}] = (ψ(α) / α) * 𝔼[I_ξ^{-α}]`. -/
theorem integral_rpow_neg_expFunctional_succ (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    (h1 : Integrable (ξ 1) P) (hmean : 0 < ∫ ω, ξ 1 ω ∂P) {α : ℝ} (hα : 0 < α) :
    ∫ ω, (expFunctional ξ ω) ^ (-(α + 1)) ∂P =
      (cgf (ξ 1) P α / α) * ∫ ω, (expFunctional ξ ω) ^ (-α) ∂P := by
  have hP := hξ.isProbabilityMeasure
  let c : ℝ := cgf (ξ 1) P α
  have hc_pos : 0 < c := (mul_pos hα hmean).trans_le (mul_le_cgf_of_nonneg hξ hexp h1 hα.le)
  let J (t : ℝ) (ω : Ω) : ℝ := expFunctionalTail ξ t ω
  have hpath_ae : ∀ᵐ ω ∂P,
      (J 1 ω) ^ (-α) - (J 0 ω) ^ (-α) =
        ∫ t in Set.Ioc (0 : ℝ) 1, α * Real.exp (-ξ t ω) * (J t ω) ^ (-(α + 1)) := by
    filter_upwards [ae_integrableOn_exp_neg_Ioi hξ h1 hmean] with ω hint
    let f (s : ℝ) : ℝ := Real.exp (-ξ s ω)
    let g (s : ℝ) : ℝ := (Set.Ioc (0 : ℝ) 1).indicator f s
    have hg_int : Integrable g volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (hint.mono_set Set.Ioc_subset_Ioi_self)
    have hJ_split {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        J t ω = (J 1 ω + ∫ s in (0 : ℝ)..1, g s) - ∫ s in (0 : ℝ)..t, g s := by
      dsimp only [J]; simp only [expFunctionalTail_apply]
      exact expFunctionalTail_split_Icc hint ht
    have hJ_cont : ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 1) :=
      (continuousOn_const.sub ((intervalIntegral.continuousOn_primitive_interval
        hg_int.integrableOn).mono (by rw [Set.uIcc_of_le zero_le_one]))).congr
        fun t ht ↦ hJ_split ht
    have hJ_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < J t ω := by
      dsimp only [J]; rw [expFunctionalTail_apply]
      exact pos_expFunctionalTail_of_integrableOn (hξ.isCadlag ω) ht.1
        (hint.mono_set (Set.Ioi_subset_Ioi ht.1))
    have hJrpow_cont : ContinuousOn (fun t ↦ (J t ω) ^ (-α)) (Set.Icc 0 1) :=
      hJ_cont.rpow_const fun t ht ↦ Or.inl (hJ_pos ht).ne'
    have hJ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ (J s ω) ^ (-α))
          (α * Real.exp (-ξ t ω) * (J t ω) ^ (-(α + 1))) (Set.Ioi t) t := by
      intro t ht
      have hrc_f : ContinuousWithinAt f (Set.Ioi t) t :=
        (continuousWithinAt_Ici_of_isCadlag (f := f)
          ((hξ.isCadlag ω).continuous_comp (Real.continuous_exp.comp continuous_neg))
          ht.1.le).mono Set.Ioi_subset_Ici_self
      have hrc_g : ContinuousWithinAt g (Set.Ioi t) t :=
        hrc_f.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioc_mem_nhdsGT ht.2)
          fun s hs ↦ Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1.trans hs.1, hs.2⟩) f)
          (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, ht.2.le⟩) f)
      have hprim_deriv := intervalIntegral.integral_hasDerivWithinAt_right
        (s := Set.Ici t) (t := Set.Ioi t)
        (hg_int.intervalIntegrable (a := 0) (b := t))
        (hg_int.aestronglyMeasurable.stronglyMeasurableAtFilter (l := 𝓝[Set.Ioi t] t)) hrc_g
      have hconst := (hprim_deriv.mono Set.Ioi_subset_Ici_self).const_sub
        (J 1 ω + ∫ s in (0 : ℝ)..1, g s)
      dsimp only [g] at hconst
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, ht.2.le⟩)] at hconst
      have hJ_d : HasDerivWithinAt (fun u ↦ J u ω) (-f t) (Set.Ioi t) t :=
        hconst.congr_of_eventuallyEq
          (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (Ioo_mem_nhdsGT ht.2))
            fun u ⟨hu_gt, hu_lt⟩ ↦ hJ_split ⟨ht.1.le.trans hu_gt.le, hu_lt.2.le⟩)
          (hJ_split ⟨ht.1.le, ht.2.le⟩)
      refine ((Real.hasDerivAt_rpow_const (p := -α)
        (Or.inl (hJ_pos ⟨ht.1.le, ht.2.le⟩).ne')).comp_hasDerivWithinAt t hJ_d).congr_deriv ?_
      dsimp only [f]
      rw [show -α - 1 = -(α + 1) by ring]
      ring
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hderiv_int := intervalIntegrable_deriv_expFunctionalTail (hξ.isCadlag ω) hint hα
    have hderiv_int' : IntervalIntegrable
        (fun t ↦ α * Real.exp (-ξ t ω) * (J t ω) ^ (-(α + 1))) volume 0 1 := by
      simpa only [J, expFunctionalTail_apply] using hderiv_int
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      zero_le_one hJrpow_cont hJ_deriv hderiv_int').symm
  have hJ0_eq : (fun ω ↦ (J 0 ω) ^ (-α)) = fun ω ↦ (expFunctional ξ ω) ^ (-α) := by
    ext ω; simp [J, expFunctionalTail_apply, expFunctional_apply]
  have hJ1_eq : (fun ω ↦ (J 1 ω) ^ (-α)) =
      fun ω ↦ Real.exp (α * ξ 1 ω) *
        (expFunctional (fun u ω ↦ ξ (1 + u) ω - ξ 1 ω) ω) ^ (-α) := by
    ext ω
    rw [show J 1 ω = Real.exp (-ξ 1 ω) * expFunctional (fun u ω ↦ ξ (1 + u) ω - ξ 1 ω) ω from
        expFunctionalTail_eq_exp_neg_mul ξ 1 ω,
      Real.mul_rpow (Real.exp_pos _).le (expFunctional_nonneg _ _), ← Real.exp_mul]
    congr 2; ring
  have hind1 : (fun ω ↦ Real.exp (α * ξ 1 ω)) ⟂ᵢ[P]
      (fun ω ↦ (expFunctional (fun u ω ↦ ξ (1 + u) ω - ξ 1 ω) ω) ^ (-α)) :=
    (indepFun_past_expFunctional_future hξ zero_le_one).comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_pi_apply ⟨1, zero_le_one, le_rfl⟩)))
      (measurable_id.pow_const (-α))
  have hid1 : IdentDistrib (fun ω ↦ (expFunctional (fun u ω ↦ ξ (1 + u) ω - ξ 1 ω) ω) ^ (-α))
      (fun ω ↦ (expFunctional ξ ω) ^ (-α)) P P :=
    (identDistrib_expFunctional_future hξ zero_le_one).comp (measurable_id.pow_const (-α))
  have hfut_int :
      Integrable (fun ω ↦ (expFunctional (fun u ω ↦ ξ (1 + u) ω - ξ 1 ω) ω) ^ (-α)) P :=
    hid1.integrable_iff.mpr (integrable_rpow_neg_expFunctional hξ hexp h1 hmean hα.le)
  have hJ1_int : Integrable (fun ω ↦ (J 1 ω) ^ (-α)) P :=
    hJ1_eq ▸ hind1.integrable_mul (hexp α hα.le) hfut_int
  have hJ0_int : Integrable (fun ω ↦ (J 0 ω) ^ (-α)) P :=
    hJ0_eq ▸ integrable_rpow_neg_expFunctional hξ hexp h1 hmean hα.le
  let RHS (ω : Ω) : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, α * Real.exp (-ξ t ω) * (J t ω) ^ (-(α + 1))
  have hRHS_eq : ∫ ω, RHS ω ∂P = (Real.exp c - 1) * ∫ ω, (expFunctional ξ ω) ^ (-α) ∂P := by
    rw [← integral_congr_ae hpath_ae, integral_sub hJ1_int hJ0_int, hJ1_eq, hJ0_eq,
      hind1.integral_fun_mul_eq_mul_integral
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (hξ.measurable_eval zero_le_one))).aestronglyMeasurable
        hfut_int.aestronglyMeasurable,
      integral_exp_mul_eq_exp_mul_cgf hξ hexp zero_le_one hα.le, hid1.integral_eq]
    simp only [one_mul, c]; ring
  have hRHS_nn (ω : Ω) : 0 ≤ RHS ω :=
    integral_nonneg fun t ↦ mul_nonneg (mul_nonneg hα.le (Real.exp_pos _).le)
      (Real.rpow_nonneg (expFunctionalTail_nonneg ξ t ω) _)
  let Jtilde (p : Ω × ℝ) : ℝ :=
    ∫ s in Set.Ioi (0 : ℝ), if max p.2 0 < s then Real.exp (-ξ (max s 0) p.1) else 0
  have hJtilde_meas : Measurable Jtilde :=
    (Measurable.ite (measurableSet_lt ((measurable_snd.comp measurable_fst).max measurable_const)
        measurable_snd)
      (Real.continuous_exp.measurable.comp (hξ.measurable_uncurry.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).neg)
      measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hJtilde_eq (ω : Ω) {t : ℝ} (ht : 0 ≤ t) : Jtilde (ω, t) = J t ω := by
    dsimp only [Jtilde, J]
    have hind :
        ∫ s in Set.Ioi (0 : ℝ), (if max t 0 < s then Real.exp (-ξ (max s 0) ω) else 0) =
          ∫ s in Set.Ioi (0 : ℝ), (Set.Ioi t).indicator (fun s ↦ Real.exp (-ξ s ω)) s :=
      setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
        rw [max_eq_left ht, max_eq_left hs.le]; by_cases hts : t < s <;> simp [hts]
    rw [hind, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ht), expFunctionalTail_apply]
  let Φ (ω : Ω) (t : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (α * Real.exp (-ξ (max t 0) ω) * (Jtilde (ω, t)) ^ (-(α + 1)))
  have hΦ_meas : Measurable (uncurry Φ) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.mul (Real.continuous_exp.measurable.comp
        hξ.measurable_uncurry.neg)).mul (hJtilde_meas.pow_const (-(α + 1)))))
  have hLHS_enn : ENNReal.ofReal (∫ ω, RHS ω ∂P) =
      ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ) 1, Φ ω t ∂volume ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal ((hJ1_int.sub hJ0_int).congr hpath_ae)
      (ae_of_all _ hRHS_nn)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_integrableOn_exp_neg_Ioi hξ h1 hmean] with ω hint
    have h_int_loc := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_deriv_expFunctionalTail (hξ.isCadlag ω) hint hα)
    dsimp only [RHS, J]; simp only [expFunctionalTail_apply]
    rw [ofReal_integral_eq_lintegral_ofReal h_int_loc (ae_of_all _ fun t ↦
      mul_nonneg (mul_nonneg hα.le (Real.exp_pos _).le)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [Φ]; rw [max_eq_left ht.1.le, hJtilde_eq ω ht.1.le]; dsimp only [J]
    rw [expFunctionalTail_apply]
  have hinner (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      ∫⁻ ω, Φ ω t ∂P =
        ENNReal.ofReal (α * Real.exp (t * c) * ∫ ω, (expFunctional ξ ω) ^ (-(α + 1)) ∂P) := by
    have ht0 : 0 ≤ t := ht.1.le
    let f_t : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (α * ξ t ω))
    let g_t : Ω → ℝ≥0∞ := fun ω ↦
      ENNReal.ofReal ((expFunctional (fun u ω ↦ ξ (t + u) ω - ξ t ω) ω) ^ (-(α + 1)))
    have hΦ_eq (ω : Ω) : Φ ω t = ENNReal.ofReal α * (f_t ω * g_t ω) := by
      simp only [Φ, f_t, g_t, max_eq_left ht0, hJtilde_eq ω ht0, J,
        expFunctionalTail_eq_exp_neg_mul,
        Real.mul_rpow (Real.exp_pos _).le (expFunctional_nonneg _ _)]
      rw [← Real.exp_mul, show (-ξ t ω) * -(α + 1) = (α + 1) * ξ t ω by ring,
        ← mul_assoc, mul_assoc α, ← Real.exp_add,
        show -ξ t ω + (α + 1) * ξ t ω = α * ξ t ω by ring,
        ENNReal.ofReal_mul (mul_nonneg hα.le (Real.exp_pos _).le),
        ENNReal.ofReal_mul hα.le, mul_assoc]
    have hm_ft : Measurable f_t := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hξ.measurable_eval ht0)))
    have hm_gt : Measurable g_t := ENNReal.measurable_ofReal.comp
      ((measurable_expFunctional (hξ.shift ht0)).pow_const (-(α + 1)))
    have hind_t : f_t ⟂ᵢ[P] g_t :=
      (indepFun_past_expFunctional_future hξ ht0).comp
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_pi_apply ⟨t, ht0, le_rfl⟩))))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(α + 1))))
    simp_rw [hΦ_eq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmul_int : ∫⁻ ω, f_t ω * g_t ω ∂P = (∫⁻ ω, f_t ω ∂P) * ∫⁻ ω, g_t ω ∂P :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm_ft hm_gt hind_t
    have h1_val : ∫⁻ ω, f_t ω ∂P = ENNReal.ofReal (Real.exp (t * c)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_exp_mul_of_nonneg hξ hexp ht0 hα.le)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        integral_exp_mul_eq_exp_mul_cgf hξ hexp ht0 hα.le]
    have h2_val :
        ∫⁻ ω, g_t ω ∂P = ENNReal.ofReal (∫ ω, (expFunctional ξ ω) ^ (-(α + 1)) ∂P) := by
      have hid_t := (identDistrib_expFunctional_future hξ ht0).comp
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(α + 1))))
      have hlint : ∫⁻ ω, g_t ω ∂P =
          ∫⁻ ω, ENNReal.ofReal ((expFunctional ξ ω) ^ (-(α + 1))) ∂P := by
        simpa only [g_t, Function.comp_def, id_eq] using hid_t.lintegral_eq
      rw [hlint, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_rpow_neg_expFunctional hξ hexp h1 hmean (by linarith))
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (expFunctional_nonneg ξ ω) _)]
    rw [hmul_int, h1_val, h2_val, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hα.le, mul_assoc]
  have houter :
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ ω, Φ ω t ∂P =
        ENNReal.ofReal
          (α * ((Real.exp c - 1) / c) * ∫ ω, (expFunctional ξ ω) ^ (-(α + 1)) ∂P) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
    have hcont : Continuous (fun t : ℝ ↦
        α * Real.exp (t * c) * ∫ ω, (expFunctional ξ ω) ^ (-(α + 1)) ∂P) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).mul
        continuous_const
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        (ae_of_all _ fun t ↦ mul_nonneg (mul_nonneg hα.le (Real.exp_pos _).le)
          (integral_nonneg fun ω ↦ Real.rpow_nonneg (expFunctional_nonneg ξ ω) _)),
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.exp (s * c) / c) (Real.exp (t * c)) t := fun t _ ↦ by
      have hd := (((hasDerivAt_id t).mul_const c).exp).div_const c
      rwa [one_mul, mul_div_cancel_right₀ _ hc_pos.ne'] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
    simp [sub_div]
  have htot := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hRHS_nn)
    (mul_nonneg (mul_nonneg hα.le (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hc_pos.le))
      hc_pos.le)) (integral_nonneg fun ω ↦ Real.rpow_nonneg (expFunctional_nonneg ξ ω) _))).mp
    (hLHS_enn.trans ((lintegral_lintegral_swap hΦ_meas.aemeasurable).trans houter))
  rw [hRHS_eq] at htot
  have hexp_ne : Real.exp c - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hc_pos).ne'
  field_simp [hexp_ne, hc_pos.ne', hα.ne'] at htot ⊢; linarith

/-- Bertoin–Yor first negative-moment identity: `𝔼[I_ξ⁻¹] = 𝔼[ξ_1]`. -/
theorem integral_inv_expFunctional_eq_mean (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    (h1 : Integrable (ξ 1) P) (hmean : 0 < ∫ ω, ξ 1 ω ∂P) :
    ∫ ω, (expFunctional ξ ω)⁻¹ ∂P = ∫ ω, ξ 1 ω ∂P := by
  have hP := hξ.isProbabilityMeasure
  have hae := ae_pos_expFunctional hξ h1 hmean
  have h_cgf : Tendsto (fun α : ℝ ↦ cgf (ξ 1) P α / α) (𝓝[>] 0) (𝓝 (∫ ω, ξ 1 ω ∂P)) := by
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_cgf_zero hξ hexp h1)
    rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]] at hd
    have h0 : cgf (ξ 1) P 0 = 0 := by simp [cgf, mgf]
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α _
    simp [slope_def_field, h0, div_eq_inv_mul]
  have h_num : Tendsto (fun α : ℝ ↦ ∫ ω, (expFunctional ξ ω) ^ (-α) ∂P) (𝓝[>] 0) (𝓝 1) := by
    rw [show (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 1 + (expFunctional ξ ω)⁻¹)
      (Eventually.of_forall fun α ↦
        ((measurable_expFunctional hξ).pow_const (-α)).aestronglyMeasurable) ?_
      ((integrable_const 1).add (by
        simpa [Real.rpow_neg_one] using
          integrable_rpow_neg_expFunctional hξ hexp h1 hmean zero_le_one)) ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with α hα
      filter_upwards [hae] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.le (-α))]
      rcases le_or_gt 1 (expFunctional ξ ω) with hge | hlt
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hge (neg_nonpos.mpr hα.1.le)).trans
          (le_add_of_nonneg_right (inv_nonneg.mpr hω.le))
      · have := Real.rpow_le_rpow_of_exponent_ge hω hlt.le (by linarith [hα.2] : -1 ≤ -α)
        rw [Real.rpow_neg_one] at this; exact this.trans (le_add_of_nonneg_left zero_le_one)
    · filter_upwards [hae] with ω hω
      simpa [Real.rpow_zero] using
        (tendsto_const_nhds.rpow (continuous_neg.tendsto (0 : ℝ))
          (Or.inl hω.ne')).mono_left nhdsWithin_le_nhds
  have h_lhs : Tendsto (fun α : ℝ ↦ ∫ ω, (expFunctional ξ ω) ^ (-(α + 1)) ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, (expFunctional ξ ω)⁻¹ ∂P)) := by
    rw [show (fun ω ↦ (expFunctional ξ ω)⁻¹) = fun ω ↦ (expFunctional ξ ω) ^ (-1 : ℝ) by
      ext ω; rw [Real.rpow_neg_one]]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ 1 + (expFunctional ξ ω) ^ (-2 : ℝ))
      (Eventually.of_forall fun α ↦
        ((measurable_expFunctional hξ).pow_const (-(α + 1))).aestronglyMeasurable) ?_
      ((integrable_const 1).add
        (integrable_rpow_neg_expFunctional hξ hexp h1 hmean (by norm_num : (0 : ℝ) ≤ 2))) ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with α hα
      filter_upwards [hae] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.le (-(α + 1)))]
      rcases le_or_gt 1 (expFunctional ξ ω) with hge | hlt
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith [hα.1])).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hω.le (-2)))
      · exact (Real.rpow_le_rpow_of_exponent_ge hω hlt.le
            (by linarith [hα.2] : -2 ≤ -(α + 1))).trans
          (le_add_of_nonneg_left zero_le_one)
    · filter_upwards [hae] with ω hω
      simpa using (tendsto_const_nhds.rpow
        ((continuous_id.add continuous_const).neg.tendsto (0 : ℝ))
        (Or.inl hω.ne')).mono_left nhdsWithin_le_nhds
  have h_eq : (fun α : ℝ ↦ ∫ ω, (expFunctional ξ ω) ^ (-(α + 1)) ∂P) =ᶠ[𝓝[>] 0]
      fun α : ℝ ↦ (cgf (ξ 1) P α / α) * ∫ ω, (expFunctional ξ ω) ^ (-α) ∂P := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact integral_rpow_neg_expFunctional_succ hξ hexp h1 hmean hα
  exact tendsto_nhds_unique (h_lhs.congr' h_eq) (by simpa using h_cgf.mul h_num)

/-- **Bertoin–Yor negative-moment identity**: for every integer `k ≥ 1`,
`𝔼[I_ξ^{-k}] = 𝔼[ξ_1] * ∏_{j=1}^{k-1} ψ(j) / (k - 1)!`. -/
theorem integral_inv_pow_expFunctional_eq (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    (h1 : Integrable (ξ 1) P) (hmean : 0 < ∫ ω, ξ 1 ω ∂P) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (expFunctional ξ ω)⁻¹ ^ k ∂P =
      (∫ ω, ξ 1 ω ∂P) * (∏ j ∈ Finset.Ico 1 k, cgf (ξ 1) P (j : ℝ)) /
        ((k - 1).factorial : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.prod_empty, mul_one, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, div_one]
    simpa using integral_inv_expFunctional_eq_mean hξ hexp h1 hmean
  | succ k hk ih =>
    have hsucc := integral_rpow_neg_expFunctional_succ hξ hexp h1 hmean
      (by exact_mod_cast hk : (0 : ℝ) < k)
    have hpow_k : (fun ω ↦ (expFunctional ξ ω) ^ (-(k : ℝ))) =
        fun ω ↦ (expFunctional ξ ω)⁻¹ ^ k := by
      ext ω; rw [Real.rpow_neg (expFunctional_nonneg ξ ω), Real.rpow_natCast, inv_pow]
    have hpow_k1 : (fun ω ↦ (expFunctional ξ ω) ^ (-((k : ℝ) + 1))) =
        fun ω ↦ (expFunctional ξ ω)⁻¹ ^ (k + 1) := by
      ext ω
      rw [show -((k : ℝ) + 1) = -((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (expFunctional_nonneg ξ ω), Real.rpow_natCast, inv_pow]
    rw [hpow_k1, hpow_k, ih] at hsucc
    rw [hsucc, Finset.prod_Ico_succ_top hk, Nat.add_sub_cancel,
      show k = (k - 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    have hk_ne : ((k - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hfac_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hk_ne, hfac_ne]

/-- Non-vacuity witness on a deterministic positive linear drift `ξ t = t * c`:
`expFunctional ξ () = c⁻¹` and `𝔼[I_ξ^{-k}] = c^k`. -/
theorem expFunctional_linearDrift_witness {c : ℝ} (hc : 0 < c) {k : ℕ} :
    IsLevyProcess (Measure.dirac ()) (fun t (_ : Unit) ↦ t * c) ∧
      expFunctional (fun t (_ : Unit) ↦ t * c) () = c⁻¹ ∧
      ∫ ω, (expFunctional (fun t (_ : Unit) ↦ t * c) ω)⁻¹ ^ k ∂(Measure.dirac ()) = c ^ k := by
  have hlevy : IsLevyProcess (Measure.dirac ()) (fun t (_ : Unit) ↦ t * c) := by
    simpa [smul_eq_mul] using isLevyProcess_mul_const (P := Measure.dirac ()) c
  have hexp_val : expFunctional (fun t (_ : Unit) ↦ t * c) () = c⁻¹ := by
    rw [expFunctional_apply, show (fun t : ℝ ↦ Real.exp (-(t * c))) =
        fun t ↦ Real.exp ((-c) * t) by ext t; ring_nf,
      integral_exp_mul_Ioi (by linarith : -c < 0) 0]
    simp [div_eq_mul_inv]
  refine ⟨hlevy, hexp_val, ?_⟩
  rw [integral_dirac, hexp_val, inv_inv]

/-- Sharpness witness for the positive-mean assumption `0 < 𝔼[ξ 1]`: for the deterministic zero
Lévy process `ξ t () = 0` on `Measure.dirac ()`, `t ↦ Real.exp (-ξ t ω)` is not almost surely
integrable on `(0, ∞)`. -/
theorem not_ae_integrableOn_exp_neg_Ioi_zero_drift :
    IsLevyProcess (Measure.dirac ()) (fun (_ : ℝ) (_ : Unit) ↦ (0 : ℝ)) ∧
      ¬ ∀ᵐ ω ∂(Measure.dirac ()),
        IntegrableOn (fun t ↦ Real.exp (-((fun (_ : ℝ) (_ : Unit) ↦ (0 : ℝ)) t ω)))
          (Set.Ioi 0) volume := by
  have hlevy : IsLevyProcess (Measure.dirac ()) (fun (_ : ℝ) (_ : Unit) ↦ (0 : ℝ)) := by
    simpa [smul_eq_mul] using isLevyProcess_mul_const (P := Measure.dirac ()) (0 : ℝ)
  refine ⟨hlevy, fun h ↦ ?_⟩
  rw [ae_dirac_eq, eventually_pure] at h
  simp at h

end BertoinYor

end ProbabilityTheory
