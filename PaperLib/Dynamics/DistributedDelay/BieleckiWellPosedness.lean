module

public import PaperLib.Dynamics.DistributedDelay.MeasureLinear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bielecki Well-Posedness for Measure-Distributed Linear Delay Equations

This module establishes global existence, uniqueness, and delay-uniform exponential growth bounds
for autonomous measure-distributed linear delay differential equations on general real Banach spaces
using an exponentially weighted Bielecki contraction on spaces of continuous trajectories.

## Main declarations

* `Dynamics.existsUnique_isMeasureDelaySol_of_bounded`,
  `Dynamics.existsUnique_isMeasureDelaySol_of_bddSupport`: global well-posedness via Bielecki
  contraction.
* `Dynamics.measureDelaySol`, `Dynamics.constantDelaySol`: canonical global solutions.
* `Dynamics.isMeasureDelaySol_measureDelaySol`, `Dynamics.eq_measureDelaySol`,
  `Dynamics.isMeasureDelaySol_measureDelaySol_of_bounded`,
  `Dynamics.isMeasureDelaySol_measureDelaySol_of_bddSupport`: canonical solution characterizations.
* `Dynamics.norm_measureDelaySol_le`: delay-uniform exponential bound
  $\|u_\mu(t)\| \le C \mathrm{e}^{|\alpha| t}$ for probability measures $\mu$ on $[0, \infty)$.

## References

* Philip Doldo, Jamol Pender, *A Note on the Interpretation of Distributed Delay Equations*,
  arXiv:2106.11413 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Dynamics

private lemma ae_nonneg_of_Iio_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ τ : ℝ ∂μ, 0 ≤ τ := by
  rw [ae_iff]
  simpa only [not_le, Set.Iio_def] using hμ

section WellPosednessHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def bieleckiGamma (α : ℝ) (μ : Measure ℝ) : ℝ :=
  2 * |α| * μ.real Set.univ + 1

private lemma bieleckiGamma_pos (α : ℝ) (μ : Measure ℝ) : 0 < bieleckiGamma α μ := by
  unfold bieleckiGamma; positivity

private noncomputable def clampIcc {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min r T), le_max_left 0 _, max_le hT (min_le_right r T)⟩

private lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id'.min continuous_const)) _

private lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    (clampIcc hT r : ℝ) = r := by
  simp [clampIcc, min_eq_left hrT, max_eq_right hr0]

private noncomputable def spliceTraj {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    (φ : ℝ → E) (z : C(Set.Icc (0 : ℝ) T, E)) (r : ℝ) : E :=
  if r ≤ 0 then φ (min r 0)
  else Real.exp (bieleckiGamma α μ * min r T) • z (clampIcc hT r)

private lemma spliceTraj_of_nonpos {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    (φ : ℝ → E) (z : C(Set.Icc (0 : ℝ) T, E)) {r : ℝ} (hr : r ≤ 0) :
    spliceTraj hT α μ φ z r = φ r := by
  rw [spliceTraj, ite_eq_left_iff.mpr fun h ↦ absurd hr h, min_eq_left hr]

private lemma spliceTraj_of_pos_le {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    (φ : ℝ → E) (z : C(Set.Icc (0 : ℝ) T, E)) {r : ℝ} (hr0 : 0 < r) (hrT : r ≤ T) :
    spliceTraj hT α μ φ z r = Real.exp (bieleckiGamma α μ * r) • z ⟨r, hr0.le, hrT⟩ := by
  rw [spliceTraj, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr0), min_eq_left hrT]
  congr 2; ext; exact clampIcc_of_mem hT hr0.le hrT

private lemma stronglyMeasurable_spliceTraj {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    {φ : ℝ → E} (hφ : ContinuousOn φ (Set.Iic 0)) (z : C(Set.Icc (0 : ℝ) T, E)) :
    StronglyMeasurable (spliceTraj hT α μ φ z) := by
  have h1 : Continuous (fun r : ℝ ↦ φ (min r 0)) :=
    hφ.comp_continuous (continuous_id'.min continuous_const) fun r ↦ min_le_right r 0
  have h2 : Continuous (fun r : ℝ ↦
      Real.exp (bieleckiGamma α μ * min r T) • z (clampIcc hT r)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id'.min continuous_const))).smul
      (z.continuous.comp (continuous_clampIcc hT))
  exact h1.stronglyMeasurable.ite measurableSet_Iic h2.stronglyMeasurable

private lemma norm_spliceTraj_le {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    {φ : ℝ → E} {C : ℝ} (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C) (z : C(Set.Icc (0 : ℝ) T, E)) (r : ℝ) :
    ‖spliceTraj hT α μ φ z r‖ ≤ max C (Real.exp (bieleckiGamma α μ * T) * ‖z‖) := by
  rw [spliceTraj]
  split_ifs with hr
  · exact (hC (min r 0) (min_le_right r 0)).trans (le_max_left _ _)
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right r T)
      (bieleckiGamma_pos α μ).le)) (z.norm_coe_le_norm _) (norm_nonneg _)
      (Real.exp_pos _).le).trans (le_max_right _ _)

private lemma continuous_spliceTraj_of_eq {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    {φ : ℝ → E} (hφ : ContinuousOn φ (Set.Iic 0)) (z : C(Set.Icc (0 : ℝ) T, E))
    (hz0 : z ⟨0, le_rfl, hT⟩ = φ 0) :
    Continuous (spliceTraj hT α μ φ z) := by
  have h1 : Continuous (fun r : ℝ ↦ φ (min r 0)) :=
    hφ.comp_continuous (continuous_id'.min continuous_const) fun r ↦ min_le_right r 0
  have h2 : Continuous (fun r : ℝ ↦
      Real.exp (bieleckiGamma α μ * min r T) • z (clampIcc hT r)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id'.min continuous_const))).smul
      (z.continuous.comp (continuous_clampIcc hT))
  refine Continuous.if_le h1 h2 continuous_id' continuous_const fun r hr ↦ ?_
  subst hr
  have hclamp : clampIcc hT (0 : ℝ) = ⟨0, le_rfl, hT⟩ := by ext; simp [clampIcc, hT]
  simp [min_eq_left hT, hclamp, hz0]

private lemma integrable_spliceTraj_sub {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    {C : ℝ} (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C) (z : C(Set.Icc (0 : ℝ) T, E)) (s : ℝ) :
    Integrable (fun τ : ℝ ↦ spliceTraj hT α μ φ z (s - τ)) μ := by
  refine Integrable.of_bound
    ((stronglyMeasurable_spliceTraj hT α μ hφ_cont z).comp_measurable
      (measurable_const.sub measurable_id')).aestronglyMeasurable
    (max C (Real.exp (bieleckiGamma α μ * T) * ‖z‖))
    (Filter.Eventually.of_forall fun τ ↦ norm_spliceTraj_le hT α μ hC z (s - τ))

private lemma integrableOn_delayMean_spliceTraj {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    {C : ℝ} (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C) (z : C(Set.Icc (0 : ℝ) T, E)) :
    IntegrableOn (fun s : ℝ ↦ ∫ τ : ℝ, spliceTraj hT α μ φ z (s - τ) ∂μ)
      (Set.Icc (0 : ℝ) T) volume := by
  have hmeas : StronglyMeasurable
      (fun p : ℝ × ℝ ↦ spliceTraj hT α μ φ z (p.1 - p.2)) :=
    (stronglyMeasurable_spliceTraj hT α μ hφ_cont z).comp_measurable
      (measurable_fst.sub measurable_snd)
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using isCompact_Icc.measure_lt_top⟩
  have hprod : Integrable (Function.uncurry fun s τ : ℝ ↦ spliceTraj hT α μ φ z (s - τ))
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod μ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable
      (max C (Real.exp (bieleckiGamma α μ * T) * ‖z‖))
      (Filter.Eventually.of_forall fun p ↦ norm_spliceTraj_le hT α μ hC z (p.1 - p.2))
  exact hprod.integral_prod_left

private noncomputable def bieleckiMap {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) (z : C(Set.Icc (0 : ℝ) T, E)) :
    C(Set.Icc (0 : ℝ) T, E) where
  toFun t := Real.exp (-bieleckiGamma α μ * (t : ℝ)) •
    (φ 0 + α • ∫ s in (0 : ℝ)..(t : ℝ), ∫ τ : ℝ, spliceTraj hT α μ φ z (s - τ) ∂μ)
  continuous_toFun := by
    have ⟨C, hC⟩ := hφ_bdd
    have hint := integrableOn_delayMean_spliceTraj hT α μ hφ_cont hC z
    rw [← Set.uIcc_of_le hT] at hint
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le hT] at hprim
    have hprim_sub : Continuous (fun t : Set.Icc (0 : ℝ) T ↦
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ τ : ℝ, spliceTraj hT α μ φ z (s - τ) ∂μ) :=
      hprim.comp_continuous continuous_subtypeVal fun t ↦ t.property
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
      (continuous_const.add (hprim_sub.const_smul α))

private lemma bieleckiMap_apply {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) (z : C(Set.Icc (0 : ℝ) T, E))
    (t : Set.Icc (0 : ℝ) T) :
    bieleckiMap hT α μ hφ_cont hφ_bdd z t = Real.exp (-bieleckiGamma α μ * (t : ℝ)) •
      (φ 0 + α • ∫ s in (0 : ℝ)..(t : ℝ), ∫ τ : ℝ, spliceTraj hT α μ φ z (s - τ) ∂μ) := rfl

private lemma integral_exp_mul_zero_to {γ t : ℝ} (hγ : 0 < γ) :
    ∫ s in (0 : ℝ)..t, Real.exp (γ * s) = (Real.exp (γ * t) - 1) / γ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (γ * x) / γ) (Real.exp (γ * s)) s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ γ * x) γ s := by
        simpa using (hasDerivAt_id' s).const_mul γ
      exact (h1.exp.div_const γ).congr_deriv (by field_simp [hγ.ne'])
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (γ * x)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma contractingWith_bieleckiMap {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) :
    ContractingWith (1 / 2 : ℝ≥0) (bieleckiMap hT α μ hφ_cont hφ_bdd) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
  intro t
  have ⟨C, hC⟩ := hφ_bdd
  set γ : ℝ := bieleckiGamma α μ
  have hγ : 0 < γ := bieleckiGamma_pos α μ
  let g₁ : ℝ → E := fun s ↦ ∫ τ : ℝ, spliceTraj hT α μ φ z₁ (s - τ) ∂μ
  let g₂ : ℝ → E := fun s ↦ ∫ τ : ℝ, spliceTraj hT α μ φ z₂ (s - τ) ∂μ
  have hg₁_int : IntervalIntegrable g₁ volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).mpr
      ((integrableOn_delayMean_spliceTraj hT α μ hφ_cont hC z₁).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right t.property.2)))
  have hg₂_int : IntervalIntegrable g₂ volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).mpr
      ((integrableOn_delayMean_spliceTraj hT α μ hφ_cont hC z₂).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right t.property.2)))
  have hdiff_eq : bieleckiMap hT α μ hφ_cont hφ_bdd z₁ t -
      bieleckiMap hT α μ hφ_cont hφ_bdd z₂ t =
      (Real.exp (-γ * (t : ℝ)) * α) • ∫ s in (0 : ℝ)..(t : ℝ), (g₁ s - g₂ s) := by
    simp only [bieleckiMap_apply, ← smul_sub, add_sub_add_left_eq_sub, smul_smul]
    rw [intervalIntegral.integral_sub hg₁_int hg₂_int]
  rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      ‖g₁ s - g₂ s‖ ≤ μ.real Set.univ * dist z₁ z₂ * Real.exp (γ * s) := fun s hs ↦ by
    have hs1 := integrable_spliceTraj_sub hT α μ hφ_cont hC z₁ s
    have hs2 := integrable_spliceTraj_sub hT α μ hφ_cont hC z₂ s
    rw [show g₁ s - g₂ s = ∫ τ : ℝ, (spliceTraj hT α μ φ z₁ (s - τ) -
      spliceTraj hT α μ φ z₂ (s - τ)) ∂μ from (integral_sub hs1 hs2).symm]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const (dist z₁ z₂ * Real.exp (γ * s))) ?_).trans_eq ?_
    · filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ0
      rcases le_or_gt (s - τ) 0 with hst | hst
      · rw [spliceTraj_of_nonpos hT α μ φ z₁ hst, spliceTraj_of_nonpos hT α μ φ z₂ hst,
          sub_self, norm_zero]
        positivity
      · have hst_T : s - τ ≤ T := (sub_le_self s hτ0).trans (hs.2.trans t.property.2)
        rw [spliceTraj_of_pos_le hT α μ φ z₁ hst hst_T,
          spliceTraj_of_pos_le hT α μ φ z₂ hst hst_T, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hle : Real.exp (γ * (s - τ)) ≤ Real.exp (γ * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self s hτ0) hγ.le)
        rw [mul_comm (dist z₁ z₂), dist_eq_norm]
        exact mul_le_mul hle ((z₁ - z₂).norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le
    · rw [integral_const, smul_eq_mul]; ring
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.property.1
    (Filter.Eventually.of_forall fun s hs ↦ hg_bound s ⟨hs.1.le, hs.2⟩)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id')).const_mul
      (μ.real Set.univ * dist z₁ z₂)).intervalIntegrable 0 (t : ℝ))
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_zero_to hγ] at hint_norm
  have hbound : Real.exp (-γ * (t : ℝ)) * |α| *
      (μ.real Set.univ * dist z₁ z₂ * ((Real.exp (γ * (t : ℝ)) - 1) / γ)) ≤
      1 / 2 * dist z₁ z₂ := by
    have hexp_mul : Real.exp (-γ * (t : ℝ)) * (Real.exp (γ * (t : ℝ)) - 1) =
        1 - Real.exp (-γ * (t : ℝ)) := by
      rw [mul_sub, ← Real.exp_add, mul_one, show -γ * (t : ℝ) + γ * (t : ℝ) = 0 by ring,
        Real.exp_zero]
    have hrew : Real.exp (-γ * (t : ℝ)) * |α| *
        (μ.real Set.univ * dist z₁ z₂ * ((Real.exp (γ * (t : ℝ)) - 1) / γ)) =
        (|α| * μ.real Set.univ / γ) * (1 - Real.exp (-γ * (t : ℝ))) * dist z₁ z₂ := by
      rw [← hexp_mul]; ring
    rw [hrew]
    have hcoeff : |α| * μ.real Set.univ / γ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hγ zero_lt_two]
      change |α| * μ.real Set.univ * 2 ≤ 1 * (2 * |α| * μ.real Set.univ + 1)
      linarith
    have h1exp : 1 - Real.exp (-γ * (t : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-γ * (t : ℝ))]
    have h1exp0 : 0 ≤ 1 - Real.exp (-γ * (t : ℝ)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
        t.property.1))
    calc
      |α| * μ.real Set.univ / γ * (1 - Real.exp (-γ * (t : ℝ))) * dist z₁ z₂
        ≤ (1 / 2) * 1 * dist z₁ z₂ := by gcongr
      _ = 1 / 2 * dist z₁ z₂ := by ring
  exact (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans hbound

end WellPosednessHelpers

section WellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma fixedPoint_eq_integral_of_bounded {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) :
    ∃! z : C(Set.Icc (0 : ℝ) T, E),
      ∀ t : Set.Icc (0 : ℝ) T,
        Real.exp (bieleckiGamma α μ * (t : ℝ)) • z t =
          φ 0 + α • ∫ s in (0 : ℝ)..(t : ℝ), ∫ τ : ℝ, spliceTraj hT α μ φ z (s - τ) ∂μ := by
  have hcontr := contractingWith_bieleckiMap hT α μ hμ hφ_cont hφ_bdd
  refine ⟨hcontr.fixedPoint _, fun t ↦ ?_, fun z hz ↦ hcontr.fixedPoint_unique ?_⟩
  · have hfp : bieleckiMap hT α μ hφ_cont hφ_bdd (hcontr.fixedPoint _) t =
        hcontr.fixedPoint _ t :=
      DFunLike.congr_fun hcontr.fixedPoint_isFixedPt t
    rw [bieleckiMap_apply] at hfp
    have h := congr_arg (Real.exp (bieleckiGamma α μ * (t : ℝ)) • ·) hfp
    rw [smul_smul, ← Real.exp_add, show bieleckiGamma α μ * (t : ℝ) +
      -bieleckiGamma α μ * (t : ℝ) = 0 by ring, Real.exp_zero, one_smul] at h
    exact h.symm
  · ext t
    rw [bieleckiMap_apply, ← hz t, smul_smul, ← Real.exp_add,
      show -bieleckiGamma α μ * (t : ℝ) + bieleckiGamma α μ * (t : ℝ) = 0 by ring,
      Real.exp_zero, one_smul]

private noncomputable def localSol {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) :
    C(Set.Icc (0 : ℝ) T, E) :=
  (fixedPoint_eq_integral_of_bounded hT α μ hμ hφ_cont hφ_bdd).choose

private lemma localSol_eq_integral {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    (t : Set.Icc (0 : ℝ) T) :
    Real.exp (bieleckiGamma α μ * (t : ℝ)) •
      localSol hT α μ hμ hφ_cont hφ_bdd t =
      φ 0 + α • ∫ s in (0 : ℝ)..(t : ℝ),
        ∫ τ : ℝ, spliceTraj hT α μ φ (localSol hT α μ hμ hφ_cont hφ_bdd) (s - τ) ∂μ :=
  (fixedPoint_eq_integral_of_bounded hT α μ hμ hφ_cont hφ_bdd).choose_spec.1 t

private lemma localSol_agree {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (α : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ T₁) :
    localSol hT₁ α μ hμ hφ_cont hφ_bdd ⟨t, ht0, ht1⟩ =
      localSol (hT₁.trans hT₁₂) α μ hμ hφ_cont hφ_bdd ⟨t, ht0, ht1.trans hT₁₂⟩ := by
  have hT₂ := hT₁.trans hT₁₂
  let z₂ := localSol hT₂ α μ hμ hφ_cont hφ_bdd
  let z_res : C(Set.Icc (0 : ℝ) T₁, E) :=
    ⟨fun s ↦ z₂ ⟨s.val, s.property.1, s.property.2.trans hT₁₂⟩,
      z₂.continuous.comp (Continuous.subtype_mk continuous_subtypeVal _)⟩
  have hspec := (fixedPoint_eq_integral_of_bounded hT₁ α μ hμ hφ_cont hφ_bdd).choose_spec
  have hres_eq : z_res = localSol hT₁ α μ hμ hφ_cont hφ_bdd := by
    refine hspec.2 z_res fun s ↦ ?_
    change Real.exp (bieleckiGamma α μ * (s : ℝ)) • z₂ ⟨s.val, s.property.1,
      s.property.2.trans hT₁₂⟩ = _
    rw [localSol_eq_integral hT₂ α μ hμ hφ_cont hφ_bdd ⟨s.val, s.property.1,
      s.property.2.trans hT₁₂⟩]
    congr 2
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr_le : r ≤ T₁ := by
      rw [Set.uIcc_of_le s.property.1] at hr; exact hr.2.trans s.property.2
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ0
    rcases le_or_gt (r - τ) 0 with hneg | hpos
    · rw [spliceTraj_of_nonpos hT₁ α μ φ z_res hneg, spliceTraj_of_nonpos hT₂ α μ φ z₂ hneg]
    · have hle1 : r - τ ≤ T₁ := (sub_le_self r hτ0).trans hr_le
      have hle2 : r - τ ≤ T₂ := hle1.trans hT₁₂
      rw [spliceTraj_of_pos_le hT₁ α μ φ z_res hpos hle1,
        spliceTraj_of_pos_le hT₂ α μ φ z₂ hpos hle2]
      rfl
  exact (DFunLike.congr_fun hres_eq ⟨t, ht0, ht1⟩).symm

private lemma isMeasureDelaySol_val_eq_localSol {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ v : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    (hv : IsMeasureDelaySol α μ φ v) :
    v T = Real.exp (bieleckiGamma α μ * T) •
      localSol hT α μ hμ hφ_cont hφ_bdd ⟨T, hT, le_rfl⟩ := by
  let zv : C(Set.Icc (0 : ℝ) T, E) :=
    ⟨fun s ↦ Real.exp (-bieleckiGamma α μ * (s : ℝ)) • v s,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
        (hv.continuous.comp continuous_subtypeVal)⟩
  have hzv_splice : ∀ r ≤ T, spliceTraj hT α μ φ zv r = v r := fun r hr ↦ by
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [spliceTraj_of_nonpos hT α μ φ zv hr0, hv.eq_history hr0]
    · rw [spliceTraj_of_pos_le hT α μ φ zv hr0 hr]
      change Real.exp (bieleckiGamma α μ * r) • (Real.exp (-bieleckiGamma α μ * r) • v r) = v r
      rw [smul_smul, ← Real.exp_add, show bieleckiGamma α μ * r + -bieleckiGamma α μ * r = 0
        by ring, Real.exp_zero, one_smul]
  have hzv_eq : zv = localSol hT α μ hμ hφ_cont hφ_bdd := by
    refine (fixedPoint_eq_integral_of_bounded hT α μ hμ hφ_cont hφ_bdd).choose_spec.2
      zv fun s ↦ ?_
    change Real.exp (bieleckiGamma α μ * (s : ℝ)) •
      (Real.exp (-bieleckiGamma α μ * (s : ℝ)) • v s) = _
    rw [smul_smul, ← Real.exp_add, show bieleckiGamma α μ * (s : ℝ) +
      -bieleckiGamma α μ * (s : ℝ) = 0 by ring, Real.exp_zero, one_smul,
      hv.eq_integral hμ hφ_bdd s.property.1]
    congr 2
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le s.property.1] at hr
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ0
    exact (hzv_splice (r - τ) ((sub_le_self r hτ0).trans (hr.2.trans s.property.2))).symm
  have hmul := congr_arg (Real.exp (bieleckiGamma α μ * T) • ·)
    (DFunLike.congr_fun hzv_eq ⟨T, hT, le_rfl⟩)
  change Real.exp (bieleckiGamma α μ * T) • (Real.exp (-bieleckiGamma α μ * T) • v T) = _ at hmul
  rw [smul_smul, ← Real.exp_add, show bieleckiGamma α μ * T + -bieleckiGamma α μ * T = 0
    by ring, Real.exp_zero, one_smul] at hmul
  exact hmul

/-- Global existence and uniqueness for the measure-distributed linear delay differential
equation when $\mu((-\infty, 0)) = 0$, $\phi$ is continuous on $(-\infty, 0]$, and $\phi$ is
norm-bounded on $(-\infty, 0]$. -/
theorem existsUnique_isMeasureDelaySol_of_bounded {α : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) :
    ∃! u : ℝ → E, IsMeasureDelaySol α μ φ u := by
  let u_of (T : ℝ) (hT : 0 ≤ T) (r : ℝ) : E :=
    spliceTraj hT α μ φ (localSol hT α μ hμ hφ_cont hφ_bdd) r
  have hu_of_eq : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) {r : ℝ},
      r ≤ T₁ → u_of T₁ hT₁ r = u_of T₂ (hT₁.trans hT₁₂) r := by
    intro T₁ T₂ hT₁ hT₁₂ r hr
    rcases le_or_gt r 0 with hr0 | hr0
    · simp only [u_of]
      rw [spliceTraj_of_nonpos hT₁ _ _ _ _ hr0, spliceTraj_of_nonpos (hT₁.trans hT₁₂) _ _ _ _ hr0]
    · simp only [u_of]
      rw [spliceTraj_of_pos_le hT₁ _ _ _ _ hr0 hr,
        spliceTraj_of_pos_le (hT₁.trans hT₁₂) _ _ _ _ hr0 (hr.trans hT₁₂),
        localSol_agree hT₁ hT₁₂ α μ hμ hφ_cont hφ_bdd hr0.le hr]
  let u : ℝ → E := fun t ↦ if t ≤ 0 then φ t else u_of (max t 0 + 1) (by positivity) t
  have hu_eq_u_of : ∀ {T : ℝ} (hT : 0 ≤ T) {r : ℝ}, r ≤ T → u r = u_of T hT r := by
    intro T hT r hr
    rcases le_or_gt r 0 with hr0 | hr0
    · simp only [u, ite_eq_left_iff.mpr fun h ↦ absurd hr0 h, u_of]
      rw [spliceTraj_of_nonpos hT _ _ _ _ hr0]
    · simp only [u, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr0)]
      have h1 := hu_of_eq (by positivity : 0 ≤ max r 0 + 1) (le_max_left (max r 0 + 1) T)
        (le_trans (le_max_left r 0) (le_add_of_nonneg_right zero_le_one))
      have h2 := hu_of_eq hT (le_max_right (max r 0 + 1) T) hr
      exact h1.trans h2.symm
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro t₀
    set T : ℝ := max t₀ 0 + 1
    have hT : 0 ≤ T := by positivity
    have hz0 : localSol hT α μ hμ hφ_cont hφ_bdd ⟨0, le_rfl, hT⟩ = φ 0 := by
      have h := localSol_eq_integral hT α μ hμ hφ_cont hφ_bdd ⟨0, le_rfl, hT⟩
      simpa using h
    have hcont_T : Continuous (u_of T hT) :=
      continuous_spliceTraj_of_eq hT α μ hφ_cont _ hz0
    refine hcont_T.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))] with r hr
    exact (hu_eq_u_of hT hr.le).symm
  have hu_hist : ∀ t ≤ 0, u t = φ t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  obtain ⟨C, hC⟩ := hφ_bdd
  have hu_int : ∀ t ≥ 0, Integrable (fun τ : ℝ ↦ u (t - τ)) μ := fun t ht ↦ by
    have hle : ∀ᵐ τ ∂μ, u_of t ht (t - τ) = u (t - τ) := by
      filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ0
      exact (hu_eq_u_of ht (sub_le_self t hτ0)).symm
    exact (integrable_spliceTraj_sub ht α μ hφ_cont hC _ t).congr hle
  have hu_sol : IsMeasureDelaySol α μ φ u := by
    rw [isMeasureDelaySol_iff_integral hμ ⟨C, hC⟩ hu_cont hu_hist hu_int]
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hu_hist 0 le_rfl]
    · rw [hu_eq_u_of ht le_rfl]
      change spliceTraj ht α μ φ (localSol ht α μ hμ hφ_cont ⟨C, hC⟩) t = _
      rw [spliceTraj_of_pos_le ht α μ φ _ ht_pos le_rfl,
        localSol_eq_integral ht α μ hμ hφ_cont ⟨C, hC⟩ ⟨t, ht, le_rfl⟩]
      congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht] at hs
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ0
      exact (hu_eq_u_of ht ((sub_le_self s hτ0).trans hs.2)).symm
  refine ⟨u, hu_sol, fun v hv ↦ ?_⟩
  ext t
  rcases le_or_gt t 0 with ht0 | ht0
  · exact (hv.eq_history ht0).trans (hu_sol.eq_history ht0).symm
  · have hv_eq := isMeasureDelaySol_val_eq_localSol ht0.le α μ hμ hφ_cont ⟨C, hC⟩ hv
    have hu_eq := isMeasureDelaySol_val_eq_localSol ht0.le α μ hμ hφ_cont ⟨C, hC⟩ hu_sol
    exact hv_eq.trans hu_eq.symm

end WellPosedness

section SpliceClamp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isMeasureDelaySol_splice_clamp {α : ℝ} {μ : Measure ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hμ : μ (Set.Iio 0) = 0) (hμR : μ (Set.Ioi R) = 0) {φ₁ φ₂ w : ℝ → E}
    (hφ₁ : ContinuousOn φ₁ (Set.Iic 0)) (heq : ∀ r ∈ Set.Icc (-R) 0, φ₁ r = φ₂ r)
    (hw : IsMeasureDelaySol α μ φ₂ w) :
    IsMeasureDelaySol α μ φ₁ (fun t ↦ if t ≤ 0 then φ₁ t else w t) := by
  have hw0 : w 0 = φ₁ 0 := (hw.eq_history le_rfl).trans (heq 0 ⟨neg_nonpos.mpr hR, le_rfl⟩).symm
  have h1 : Continuous (fun r : ℝ ↦ φ₁ (min r 0)) :=
    hφ₁.comp_continuous (continuous_id'.min continuous_const) fun x ↦ min_le_right x 0
  have hcont' : Continuous (fun t : ℝ ↦ if t ≤ 0 then φ₁ (min t 0) else w t) :=
    Continuous.if_le h1 hw.continuous continuous_id' continuous_const fun r hr ↦ by
      subst hr; simp [hw0]
  have hcont : Continuous (fun t ↦ if t ≤ 0 then φ₁ t else w t) :=
    hcont'.congr fun t ↦ by split_ifs with ht <;> simp [ht]
  have hμ_le_R : ∀ᵐ τ : ℝ ∂μ, τ ≤ R := by
    rw [ae_iff]; simpa only [not_le, Set.Ioi_def] using hμR
  have hae : ∀ {t : ℝ}, 0 ≤ t →
      ∀ᵐ τ ∂μ, (if t - τ ≤ 0 then φ₁ (t - τ) else w (t - τ)) = w (t - τ) := fun {t} ht ↦ by
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ, hμ_le_R] with τ _ hτR
    rcases le_or_gt (t - τ) 0 with hle | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hw.eq_history hle]
      exact heq (t - τ) ⟨by linarith, hle⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
  refine (isMeasureDelaySol_iff _ _ _ _).mpr
    ⟨hcont, fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hw.integrable_sub ht).congr ((hae ht).mono fun _ hτ ↦ hτ.symm)
  · rw [integral_congr_ae (hae ht)]
    have hagree : ∀ s ∈ Set.Ici (0 : ℝ), (if s ≤ 0 then φ₁ s else w s) = w s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hgt
      · simp [hw0]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
    exact (hw.hasDerivWithinAt_Ici ht).congr hagree (hagree t ht)

end SpliceClamp

section WellPosednessBddSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global existence and uniqueness for the measure-distributed linear delay differential
equation when $\mu$ is supported in $[0, R]$ for some $R \ge 0$ and $\phi$ is continuous on
$(-\infty, 0]$ (without assuming past boundedness of $\phi$). -/
theorem existsUnique_isMeasureDelaySol_of_bddSupport {α : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) (hsupp : ∃ R ≥ 0, μ (Set.Ioi R) = 0)
    {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    ∃! u : ℝ → E, IsMeasureDelaySol α μ φ u := by
  obtain ⟨R, hR, hμR⟩ := hsupp
  let φ_clamp : ℝ → E := fun r ↦ φ (max r (-R))
  have hclamp_cont : ContinuousOn φ_clamp (Set.Iic 0) :=
    hφ_cont.comp (continuous_id'.max continuous_const).continuousOn
      fun r hr ↦ max_le hr (neg_nonpos.mpr hR)
  have hcomp : IsCompact (Set.Icc (-R) 0) := isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hcomp.bddAbove_image
    (continuous_norm.comp_continuousOn (hφ_cont.mono Set.Icc_subset_Iic_self))
  have hclamp_bdd : ∃ C, ∀ s ≤ 0, ‖φ_clamp s‖ ≤ C :=
    ⟨max C₀ 0, fun s hs ↦ (hC₀ ⟨max s (-R), ⟨le_max_right _ _, max_le hs (neg_nonpos.mpr hR)⟩,
      rfl⟩).trans (le_max_left C₀ 0)⟩
  obtain ⟨u₀, hu₀_sol, hu₀_uniq⟩ :=
    existsUnique_isMeasureDelaySol_of_bounded hμ hclamp_cont hclamp_bdd
  have hagree : ∀ r ∈ Set.Icc (-R) 0, φ r = φ_clamp r := fun r hr ↦ by
    simp [φ_clamp, max_eq_left hr.1]
  have hu_sol := isMeasureDelaySol_splice_clamp hR hμ hμR hφ_cont hagree hu₀_sol
  refine ⟨_, hu_sol, fun v hv ↦ ?_⟩
  have hagree' : ∀ r ∈ Set.Icc (-R) 0, φ_clamp r = φ r := fun r hr ↦ (hagree r hr).symm
  have hv_eq_u₀ : (fun t ↦ if t ≤ 0 then φ_clamp t else v t) = u₀ :=
    hu₀_uniq _ (isMeasureDelaySol_splice_clamp hR hμ hμR hclamp_cont hagree' hv)
  ext t
  rcases le_or_gt t 0 with ht0 | ht0
  · exact (hv.eq_history ht0).trans (ite_eq_left_iff.mpr fun h ↦ absurd ht0 h).symm
  · have h1 := congr_fun hv_eq_u₀ t
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0)] at h1
    exact h1.trans (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0)).symm

end WellPosednessBddSupport

section CanonicalSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical global solution $u_\mu : \mathbb{R} \to E$ of the measure-distributed linear delay
equation $u'(t) = \alpha \int u(t - \tau)\,\mathrm{d}\mu(\tau)$ with initial history $\phi$
(equal to `0` when no unique global solution exists). -/
noncomputable def measureDelaySol (α : ℝ) (μ : Measure ℝ) (φ : ℝ → E) : ℝ → E :=
  @dite _ (∃! u : ℝ → E, IsMeasureDelaySol α μ φ u) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `Dynamics.measureDelaySol`. -/
theorem measureDelaySol_def (α : ℝ) (μ : Measure ℝ) (φ : ℝ → E) :
    measureDelaySol α μ φ =
      @dite _ (∃! u : ℝ → E, IsMeasureDelaySol α μ φ u) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- When `∃! u, IsMeasureDelaySol α μ φ u`, `measureDelaySol α μ φ` solves the measure-distributed
linear delay equation. -/
theorem isMeasureDelaySol_measureDelaySol {α : ℝ} {μ : Measure ℝ} {φ : ℝ → E}
    (h : ∃! u : ℝ → E, IsMeasureDelaySol α μ φ u) :
    IsMeasureDelaySol α μ φ (measureDelaySol α μ φ) := by
  rw [measureDelaySol_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.1

/-- Uniqueness characterization of `Dynamics.measureDelaySol`: any solution of `IsMeasureDelaySol`
under well-posedness equals `measureDelaySol α μ φ`. -/
theorem eq_measureDelaySol {α : ℝ} {μ : Measure ℝ} {φ u : ℝ → E}
    (h : ∃! w : ℝ → E, IsMeasureDelaySol α μ φ w) (hu : IsMeasureDelaySol α μ φ u) :
    u = measureDelaySol α μ φ := by
  rw [measureDelaySol_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2 u hu

/-- `measureDelaySol α μ φ` satisfies `IsMeasureDelaySol` when $\mu((-\infty, 0)) = 0$ and $\phi$ is
continuous and bounded on $(-\infty, 0]$. -/
theorem isMeasureDelaySol_measureDelaySol_of_bounded [CompleteSpace E]
    {α : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) :
    IsMeasureDelaySol α μ φ (measureDelaySol α μ φ) :=
  isMeasureDelaySol_measureDelaySol
    (existsUnique_isMeasureDelaySol_of_bounded hμ hφ_cont hφ_bdd)

/-- `measureDelaySol α μ φ` satisfies `IsMeasureDelaySol` when $\mu$ is supported in $[0, R]$ and
$\phi$ is continuous on $(-\infty, 0]$. -/
theorem isMeasureDelaySol_measureDelaySol_of_bddSupport [CompleteSpace E]
    {α : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hsupp : ∃ R ≥ 0, μ (Set.Ioi R) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    IsMeasureDelaySol α μ φ (measureDelaySol α μ φ) :=
  isMeasureDelaySol_measureDelaySol
    (existsUnique_isMeasureDelaySol_of_bddSupport hμ hsupp hφ_cont)

/-- Delay-uniform exponential growth bound for probability-measure-distributed linear delay
solutions: if $\mu$ is a Borel probability measure supported on $[0, \infty)$ and
$\|\phi(s)\| \le C$ for all $s \le 0$ ($C \ge 0$), then $\|u_\mu(t)\| \le C \mathrm{e}^{|\alpha| t}$
for all $t \ge 0$. -/
theorem norm_measureDelaySol_le [CompleteSpace E] {α : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖measureDelaySol α μ φ t‖ ≤ C * Real.exp (|α| * t) := by
  let h := existsUnique_isMeasureDelaySol_of_bounded (α := α) hμ hφ_cont ⟨C, hC⟩
  set γ : ℝ := bieleckiGamma α μ
  have hγ : 0 < γ := bieleckiGamma_pos α μ
  let S : Set (C(Set.Icc (0 : ℝ) t, E)) :=
    {z | ∀ s : Set.Icc (0 : ℝ) t, Real.exp (γ * (s : ℝ)) * ‖z s‖ ≤ C * Real.exp (|α| * (s : ℝ))}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ s : Set.Icc (0 : ℝ) t,
      {z : C(Set.Icc (0 : ℝ) t, E) | Real.exp (γ * (s : ℝ)) * ‖z s‖ ≤
        C * Real.exp (|α| * (s : ℝ))} by ext z; simp [S]]
    refine isClosed_iInter fun s ↦ isClosed_le ?_ continuous_const
    have heval : Continuous (fun z : C(Set.Icc (0 : ℝ) t, E) ↦ z s) :=
      Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε, hε, fun z' hz' ↦ by
        rw [dist_eq_norm, ← sub_apply]
        exact ((z' - z).norm_coe_le_norm s).trans_lt (by rwa [← dist_eq_norm])⟩
    exact continuous_const.mul (continuous_norm.comp heval)
  let z₀ : C(Set.Icc (0 : ℝ) t, E) :=
    ⟨fun s ↦ Real.exp (-γ * (s : ℝ)) • φ 0,
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_subtypeVal)).smul continuous_const⟩
  have hz₀_mem : z₀ ∈ S := fun s ↦ by
    change Real.exp (γ * (s : ℝ)) * ‖Real.exp (-γ * (s : ℝ)) • φ 0‖ ≤ C * Real.exp (|α| * (s : ℝ))
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
      show γ * (s : ℝ) + -γ * (s : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    exact (hC 0 le_rfl).trans (le_mul_of_one_le_right hC0
      (Real.one_le_exp (mul_nonneg (abs_nonneg α) s.property.1)))
  have hS_inv : ∀ z ∈ S, bieleckiMap ht α μ hφ_cont ⟨C, hC⟩ z ∈ S := fun z hz s ↦ by
    rw [bieleckiMap_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add, show γ * (s : ℝ) + -γ * (s : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    have hg_le : ∀ r ∈ Set.Icc (0 : ℝ) (s : ℝ),
        ‖∫ τ : ℝ, spliceTraj ht α μ φ z (r - τ) ∂μ‖ ≤ C * Real.exp (|α| * r) := fun r hr ↦ by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const (C * Real.exp (|α| * r))) ?_).trans_eq ?_
      · filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ0
        rcases le_or_gt (r - τ) 0 with hneg | hpos
        · rw [spliceTraj_of_nonpos ht α μ φ z hneg]
          exact (hC (r - τ) hneg).trans (le_mul_of_one_le_right hC0
            (Real.one_le_exp (mul_nonneg (abs_nonneg α) hr.1)))
        · have hle_t : r - τ ≤ t := (sub_le_self r hτ0).trans (hr.2.trans s.property.2)
          rw [spliceTraj_of_pos_le ht α μ φ z hpos hle_t, norm_smul,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          refine (hz ⟨r - τ, hpos.le, hle_t⟩).trans ?_
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (sub_le_self r hτ0) (abs_nonneg α))) hC0
      · rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) s.property.1
      (Filter.Eventually.of_forall fun r hr ↦ hg_le r ⟨hr.1.le, hr.2⟩)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id')).const_mul
        C).intervalIntegrable 0 (s : ℝ))
    rw [intervalIntegral.integral_const_mul] at hint_norm
    rcases eq_or_ne α 0 with rfl | hα
    · simp only [abs_zero, zero_mul, Real.exp_zero, mul_one, add_zero]
      exact hC 0 le_rfl
    · have hα_pos : 0 < |α| := abs_pos.mpr hα
      rw [integral_exp_mul_zero_to hα_pos] at hint_norm
      have hmul := mul_le_mul_of_nonneg_left hint_norm hα_pos.le
      have hcalc : |α| * (C * ((Real.exp (|α| * (s : ℝ)) - 1) / |α|)) =
          C * Real.exp (|α| * (s : ℝ)) - C := by field_simp [hα_pos.ne']
      calc
        ‖φ 0‖ + |α| * ‖∫ r in (0 : ℝ)..(s : ℝ), ∫ τ : ℝ, spliceTraj ht α μ φ z (r - τ) ∂μ‖
          ≤ C + (C * Real.exp (|α| * (s : ℝ)) - C) :=
            add_le_add (hC 0 le_rfl) (hmul.trans_eq hcalc)
        _ = C * Real.exp (|α| * (s : ℝ)) := by ring
  have hcontr := contractingWith_bieleckiMap ht α μ hμ hφ_cont ⟨C, hC⟩
  have hfp_mem : localSol ht α μ hμ hφ_cont ⟨C, hC⟩ ∈ S := by
    have hiter : ∀ n : ℕ, (bieleckiMap ht α μ hφ_cont ⟨C, hC⟩)^[n] z₀ ∈ S := fun n ↦ by
      induction n with
      | zero => exact hz₀_mem
      | succ n ih => rw [Function.iterate_succ_apply']; exact hS_inv _ ih
    have hfp_eq : localSol ht α μ hμ hφ_cont ⟨C, hC⟩ = hcontr.fixedPoint _ := by
      refine ((fixedPoint_eq_integral_of_bounded ht α μ hμ hφ_cont ⟨C, hC⟩).choose_spec.2
        (hcontr.fixedPoint _) fun s ↦ ?_).symm
      have hfp := DFunLike.congr_fun hcontr.fixedPoint_isFixedPt s
      rw [bieleckiMap_apply] at hfp
      have hm := congr_arg (Real.exp (γ * (s : ℝ)) • ·) hfp
      rw [smul_smul, ← Real.exp_add, show γ * (s : ℝ) + -γ * (s : ℝ) = 0 by ring, Real.exp_zero,
        one_smul] at hm
      exact hm.symm
    rw [hfp_eq]
    exact hS_closed.mem_of_tendsto (hcontr.tendsto_iterate_fixedPoint z₀)
      (Filter.Eventually.of_forall hiter)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [(isMeasureDelaySol_measureDelaySol h).eq_history le_rfl, mul_zero, Real.exp_zero, mul_one]
    exact hC 0 le_rfl
  · rw [isMeasureDelaySol_val_eq_localSol ht α μ hμ hφ_cont ⟨C, hC⟩
      (isMeasureDelaySol_measureDelaySol h), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hfp_mem ⟨t, ht, le_rfl⟩

/-- Canonical global solution $v_\delta : \mathbb{R} \to E$ of the constant-delay linear
differential equation $v'(t) = \alpha \cdot v(t - \delta)$ with initial history $\phi$, defined
as `measureDelaySol α (Measure.dirac δ) φ`. -/
noncomputable def constantDelaySol (α δ : ℝ) (φ : ℝ → E) : ℝ → E :=
  measureDelaySol α (Measure.dirac δ) φ

/-- Definitional unfolding of `Dynamics.constantDelaySol`. -/
theorem constantDelaySol_def (α δ : ℝ) (φ : ℝ → E) :
    constantDelaySol α δ φ = measureDelaySol α (Measure.dirac δ) φ := by rfl

end CanonicalSolutions

end Dynamics
