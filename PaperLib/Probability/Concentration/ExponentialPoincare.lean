/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.Probability.Concentration.EfronStein
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Poincaré Inequality for Exponential Distributions and Product Tensorization

This module proves the sharp one-dimensional Poincaré inequality for exponential distributions
`ProbabilityTheory.expMeasure r` (`r > 0`) with optimal constant `4 / r ^ 2`, together with its
tensorization to finite products `Measure.pi (fun i ↦ ProbabilityTheory.expMeasure (r i))` via the
Efron–Stein inequality (`TauCeti.Probability.efronStein`).

## Main results

- `MeasureTheory.Measure.variance_le_expMeasure_of_hasDerivAt`: one-dimensional exponential
  Poincaré inequality `Var[g; expMeasure r] ≤ (4 / r ^ 2) * ∫ t, (g' t) ^ 2 ∂expMeasure r` for
  any `g : ℝ → ℝ` continuous on `[0, ∞)` with derivative `g'` on `(0, ∞)` such that `g, g' ∈ L²`.
- `MeasureTheory.Measure.poincareInequality_expMeasure`: for every `r > 0`,
  `(ProbabilityTheory.expMeasure r).PoincareInequality (4 / r ^ 2)`.
- `MeasureTheory.Measure.not_poincareInequality_expMeasure_of_lt`: sharpness of the constant
  `4 / r ^ 2` (tested along exponential tilts `x ↦ exp (α * x)` as `α ↑ r / 2`).
- `MeasureTheory.Measure.exists_expMeasure_poincareInequality`: existence of a positive rate
  satisfying the exponential Poincaré inequality (instantiated at `r = 1`, constant `4`).
- `MeasureTheory.Measure.variance_pi_expMeasure_le`: tensorized Poincaré inequality on
  `Measure.pi (fun i ↦ ProbabilityTheory.expMeasure (r i))` via `TauCeti.Probability.efronStein`.

## References

- S. G. Bobkov and M. Ledoux, *Poincaré's inequalities and Talagrand's concentration phenomenon for
  the exponential distribution*, Probab. Theory Related Fields 107 (1997), 383–400.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 3.1 and §3.5.
* Rafael Flock, Yiqiu Dong, Felipe Uribe, Olivier Zahm, *Continuous Gaussian mixture solution
  for linear Bayesian inversion with application to Laplace priors*, arXiv:2408.16594 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Real Topology ContDiff

namespace MeasureTheory.Measure

/-! ### 1. One-dimensional exponential Poincaré inequality -/

section OneDim

/-- Elementary Cauchy–Schwarz inequality `(∫ u v)^2 ≤ (∫ u^2) (∫ v^2)` for square-integrable
real functions on a measure space, proved via nonnegativity of `∫ (u - s • v)^2`. -/
private lemma sq_integral_mul_le_mul_sq_integral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {u v : α → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    (∫ x, u x * v x ∂ν) ^ 2 ≤ (∫ x, u x ^ 2 ∂ν) * (∫ x, v x ^ 2 ∂ν) := by
  have hu2 : Integrable (fun x ↦ u x ^ 2) ν := by
    have h := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    exact h.congr (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hv2 : Integrable (fun x ↦ v x ^ 2) ν := by
    have h := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    exact h.congr (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have huv : Integrable (fun x ↦ u x * v x) ν :=
    hu.integrable_mul hv
  set A : ℝ := ∫ x, u x ^ 2 ∂ν
  set B : ℝ := ∫ x, u x * v x ∂ν
  set C : ℝ := ∫ x, v x ^ 2 ∂ν
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · have hv_ae : (fun x ↦ v x ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv2).mp hC0.symm
    have hB0 : B = 0 := by
      refine integral_eq_zero_of_ae (hv_ae.mono fun x hx ↦ ?_)
      have hvx : v x = 0 := sq_eq_zero_iff.mp hx
      simp [hvx]
    rw [hB0, ← hC0]; norm_num
  · let s : ℝ := B / C
    have hquad : 0 ≤ ∫ x, (u x - s * v x) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (∫ x, (u x - s * v x) ^ 2 ∂ν) = A - 2 * s * B + s ^ 2 * C := by
      have h1 : ∀ x, (u x - s * v x) ^ 2 = (u x ^ 2 - 2 * s * (u x * v x)) + s ^ 2 * v x ^ 2 :=
        fun x ↦ by ring
      have hsub_int : Integrable (fun x ↦ u x ^ 2 - 2 * s * (u x * v x)) ν :=
        hu2.sub (huv.const_mul (2 * s))
      simp_rw [h1]
      rw [integral_add hsub_int (hv2.const_mul (s ^ 2)),
        integral_sub hu2 (huv.const_mul (2 * s)), integral_const_mul, integral_const_mul]
    rw [hexp] at hquad
    have hident : A - 2 * s * B + s ^ 2 * C = A - B ^ 2 / C := by
      dsimp only [s]; field_simp [hC_pos.ne']; ring
    rw [hident, sub_nonneg, div_le_iff₀ hC_pos] at hquad
    exact hquad

/-- An almost-everywhere statement under `expMeasure r` (`r > 0`) holds Lebesgue-almost
everywhere on `(0, ∞)`. -/
private lemma ae_Ioi_of_ae_expMeasure {r : ℝ} (hr : 0 < r) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂expMeasure r, p t) : ∀ᵐ t ∂(volume.restrict (Ioi 0)), p t := by
  rw [ae_iff, TauCeti.Probability.expMeasure_eq_withDensity,
    withDensity_apply' _ {t | ¬ p t}] at hp
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
  have hzero : ∀ᵐ t ∂(volume.restrict {t | ¬ p t}), exponentialPDF r t = 0 :=
    (lintegral_eq_zero_iff (measurable_exponentialPDFReal r).ennreal_ofReal).mp hp
  have hmeas_ne : MeasurableSet {a | ¬exponentialPDF r a = 0} :=
    ((measurable_exponentialPDFReal r).ennreal_ofReal (measurableSet_singleton 0)).compl
  rw [ae_iff, Measure.restrict_apply hmeas_ne] at hzero
  refine measure_mono_null (fun t ht ↦ ?_) hzero
  refine ⟨fun hpdf ↦ ?_, ht.1⟩
  have hpos : 0 < exponentialPDF r t := by
    rw [exponentialPDF_of_nonneg (le_of_lt ht.2), ENNReal.ofReal_pos]
    exact mul_pos hr (Real.exp_pos _)
  exact hpos.ne' hpdf

/-- Fundamental theorem of calculus on `[0, x]` (`x > 0`) for `g` continuous on `[0, ∞)` with
derivative `g' ∈ L²(expMeasure r)` on `(0, ∞)`. -/
private lemma hasDerivAt_expMeasure_ftc {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t)
    (hg'_mem : MemLp g' 2 (expMeasure r)) :
    ∫ t in Ioc 0 x, g' t = g x - g 0 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hg'_int : Integrable g' (expMeasure r) := hg'_mem.integrable one_le_two
  have hIoi : IntegrableOn (fun t : ℝ ↦ (r * Real.exp (-(r * t))) • g' t) (Ioi 0) :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr g').mp hg'_int
  have hIoc : IntegrableOn g' (Ioc 0 x) := by
    have hsub : IntegrableOn (fun t : ℝ ↦ (r * Real.exp (-(r * t))) • g' t) (Ioc 0 x) :=
      hIoi.mono_set Ioc_subset_Ioi_self
    have hc_pos : 0 < r * Real.exp (-(r * x)) := mul_pos hr (Real.exp_pos _)
    have hmeas_g' : AEStronglyMeasurable g' (volume.restrict (Ioc 0 x)) := by
      have hae_Ioi : g' =ᵐ[volume.restrict (Ioi 0)] hg'_mem.aestronglyMeasurable.mk g' :=
        ae_Ioi_of_ae_expMeasure hr hg'_mem.aestronglyMeasurable.ae_eq_mk
      have hae_Ioc : g' =ᵐ[volume.restrict (Ioc 0 x)] hg'_mem.aestronglyMeasurable.mk g' :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae_Ioi
      exact hg'_mem.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable.congr
        hae_Ioc.symm
    refine (hsub.const_mul (r * Real.exp (-(r * x)))⁻¹).mono hmeas_g'
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have hle : r * Real.exp (-(r * x)) ≤ r * Real.exp (-(r * t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hr.le
    simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hc_pos), abs_of_pos (mul_pos hr (Real.exp_pos _)),
      le_inv_mul_iff₀ hc_pos]
    nlinarith [abs_nonneg (g' t)]
  have hiv : IntervalIntegrable g' volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr hIoc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
    (hg_cont.mono Icc_subset_Ici_self) (fun t ht ↦ hg_deriv t ht.1) hiv
  rwa [intervalIntegral.integral_of_le hx.le] at hftc

/-- Pointwise weighted Cauchy–Schwarz bound on `(0, x]` (`x > 0`):
`(g x - g 0)^2 ≤ (2 / r) * exp (r * x / 2) * ∫ t in Ioc 0 x, G t ^ 2 * exp (-(r * t / 2))`
for a measurable representative `G` of `g'`. -/
private lemma pointwise_sq_bound_of_hasDerivAt {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    {g g' G : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t)
    (hg'_mem : MemLp g' 2 (expMeasure r))
    (hG_meas : Measurable G) (hG_ae : g' =ᵐ[expMeasure r] G) :
    (g x - g 0) ^ 2 ≤
      ((2 / r) * Real.exp (r * x / 2)) *
        ∫ t in Ioc 0 x, G t ^ 2 * Real.exp (-(r * t / 2)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hG_Ioi : g' =ᵐ[volume.restrict (Ioi 0)] G := ae_Ioi_of_ae_expMeasure hr hG_ae
  have hG_Ioc : g' =ᵐ[volume.restrict (Ioc 0 x)] G :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hG_Ioi
  have hftc : g x - g 0 = ∫ t in Ioc 0 x, G t := by
    rw [← hasDerivAt_expMeasure_ftc hr hx hg_cont hg_deriv hg'_mem]
    exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hG_Ioc)
  let u : ℝ → ℝ := fun t ↦ G t * Real.exp (-(r * t / 4))
  let v : ℝ → ℝ := fun t ↦ Real.exp (r * t / 4)
  have huv_eq : (fun t ↦ u t * v t) = G := by
    ext t
    dsimp only [u, v]
    rw [mul_assoc, ← Real.exp_add]
    simp
  have hu2_int : IntegrableOn (fun t ↦ u t ^ 2) (Ioc 0 x) := by
    have hG2_exp : Integrable (fun t ↦ G t ^ 2) (expMeasure r) := by
      have hmemG : MemLp G 2 (expMeasure r) := hg'_mem.ae_eq hG_ae
      have h := (memLp_two_iff_integrable_sq_norm hmemG.aestronglyMeasurable).mp hmemG
      exact h.congr (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hIoi : IntegrableOn (fun t : ℝ ↦ (r * Real.exp (-(r * t))) • G t ^ 2) (Ioi 0) :=
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr _).mp hG2_exp
    have hsub : IntegrableOn (fun t : ℝ ↦ (r * Real.exp (-(r * t))) • G t ^ 2) (Ioc 0 x) :=
      hIoi.mono_set Ioc_subset_Ioi_self
    have hc_pos : 0 < r * Real.exp (-(r * x)) := mul_pos hr (Real.exp_pos _)
    refine (hsub.const_mul (r * Real.exp (-(r * x)))⁻¹).mono (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    dsimp only [u]
    have hsq : (G t * Real.exp (-(r * t / 4))) ^ 2 = G t ^ 2 * Real.exp (-(r * t / 2)) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2; ring
    have hexp1 : Real.exp (-(r * t / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      have : 0 < t := ht.1
      positivity
    have hle : r * Real.exp (-(r * x)) ≤ r * Real.exp (-(r * t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hr.le
    simp only [Real.norm_eq_abs, hsq, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hc_pos), abs_of_pos (mul_pos hr (Real.exp_pos _)),
      abs_of_nonneg (sq_nonneg (G t)), abs_of_nonneg (Real.exp_nonneg _),
      le_inv_mul_iff₀ hc_pos]
    have hprod : (r * Real.exp (-(r * x))) * Real.exp (-(r * t / 2)) ≤ r * Real.exp (-(r * t)) :=
      (mul_le_of_le_one_right (mul_nonneg hr.le (Real.exp_nonneg _)) hexp1).trans hle
    nlinarith [sq_nonneg (G t)]
  have hu_mem : MemLp u 2 (volume.restrict (Ioc 0 x)) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (hu2_int.congr (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, sq_abs]))
  have hv_mem : MemLp v 2 (volume.restrict (Ioc 0 x)) := by
    refine MemLp.of_bound (by fun_prop) (Real.exp (r * x / 4))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    dsimp only [v]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hcs := sq_integral_mul_le_mul_sq_integral hu_mem hv_mem
  rw [huv_eq, ← hftc] at hcs
  have hv_int : (∫ t in Ioc 0 x, v t ^ 2) ≤ (2 / r) * Real.exp (r * x / 2) := by
    have hv2 : (fun t ↦ v t ^ 2) = fun t ↦ Real.exp (r * t / 2) := by
      ext t; dsimp only [v]; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hv2, ← intervalIntegral.integral_of_le hx.le]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s ↦ (2 / r) * Real.exp (r * s / 2)) (Real.exp (r * t / 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ r * s / 2) (r / 2) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_mul r).mul_const (2 : ℝ)⁻¹
      convert h1.exp.const_mul (2 / r) using 1
      field_simp [hr.ne']
    have hint_v : IntervalIntegrable (fun t : ℝ ↦ Real.exp (r * t / 2)) volume 0 x :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (r * t / 2)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_v]
    simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
    have : 0 < 2 / r := by positivity
    linarith
  have hu_nn : 0 ≤ ∫ t in Ioc 0 x, u t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hu2_simp : (∫ t in Ioc 0 x, u t ^ 2) =
      ∫ t in Ioc 0 x, G t ^ 2 * Real.exp (-(r * t / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only [u]; rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  calc (g x - g 0) ^ 2
      ≤ (∫ t in Ioc 0 x, u t ^ 2) * (∫ t in Ioc 0 x, v t ^ 2) := hcs
    _ ≤ (∫ t in Ioc 0 x, u t ^ 2) * ((2 / r) * Real.exp (r * x / 2)) :=
        mul_le_mul_of_nonneg_left hv_int hu_nn
    _ = ((2 / r) * Real.exp (r * x / 2)) *
          ∫ t in Ioc 0 x, G t ^ 2 * Real.exp (-(r * t / 2)) := by
        rw [hu2_simp, mul_comm]

/-- **1D exponential Poincaré inequality for differentiable functions.** For rate `r > 0`
and `g : ℝ → ℝ` continuous on `[0, ∞)` with derivative `g'` on `(0, ∞)` such that `g` and
`g'` belong to `L²(expMeasure r)`, the variance of `g` under `expMeasure r` is at most
`(4 / r ^ 2) * ∫ t, (g' t) ^ 2 ∂expMeasure r`. -/
theorem variance_le_expMeasure_of_hasDerivAt {r : ℝ} (hr : 0 < r)
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t)
    (hg_mem : MemLp g 2 (expMeasure r))
    (hg'_mem : MemLp g' 2 (expMeasure r)) :
    variance g (expMeasure r) ≤ (4 / r ^ 2) * ∫ t, (g' t) ^ 2 ∂expMeasure r := by
  let μ : Measure ℝ := expMeasure r
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hr
  let h : ℝ → ℝ := fun x ↦ g x - g 0
  have hh_mem : MemLp h 2 μ := hg_mem.sub (memLp_const (g 0))
  have hvar_eq : variance g μ = variance h μ :=
    (variance_add_const hg_mem.aestronglyMeasurable (-g 0)).symm
  have hvar_le : variance h μ ≤ ∫ x, h x ^ 2 ∂μ :=
    variance_le_expectation_sq hh_mem.aestronglyMeasurable
  let G : ℝ → ℝ := hg'_mem.aestronglyMeasurable.mk g'
  have hG_meas : Measurable G := hg'_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hG_ae : g' =ᵐ[μ] G := hg'_mem.aestronglyMeasurable.ae_eq_mk
  -- Bound `∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ` via Tonelli's theorem on `(0, ∞) × (0, ∞)`.
  let K : ℝ → ℝ := fun t ↦ G t ^ 2 * Real.exp (-(r * t / 2))
  have hK_meas : Measurable K := by dsimp only [K]; fun_prop
  have hK_nn : ∀ t, 0 ≤ K t := fun t ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  let W : ℝ → ℝ := fun x ↦ (2 / r) * Real.exp (r * x / 2)
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hpoint_enn : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (h x ^ 2) ≤
        ENNReal.ofReal (W x) *
          ∫⁻ t in Ioi (0 : ℝ), (Iic x).indicator (fun s ↦ ENNReal.ofReal (K s)) t := by
    intro x hx
    have hx0 : 0 < x := hx
    have hpt := pointwise_sq_bound_of_hasDerivAt hr hx0 hg_cont hg_deriv hg'_mem hG_meas hG_ae
    have hind : (∫⁻ t in Ioi (0 : ℝ), (Iic x).indicator (fun s ↦ ENNReal.ofReal (K s)) t) =
        ∫⁻ t in Ioc 0 x, ENNReal.ofReal (K t) := by
      rw [setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi]
    rw [hind]
    by_cases hfin : ∫⁻ t in Ioc 0 x, ENNReal.ofReal (K t) = ⊤
    · rw [hfin, ENNReal.mul_top]
      · exact le_top
      · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact mul_pos (by positivity) (Real.exp_pos _)
    · have hint_K : IntegrableOn K (Ioc 0 x) :=
        ⟨hK_meas.aestronglyMeasurable, by
          simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal (hK_nn _)] using
            lt_top_iff_ne_top.mpr hfin⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint_K (ae_of_all _ hK_nn),
        ← ENNReal.ofReal_mul (hW_nn x)]
      exact ENNReal.ofReal_le_ofReal hpt
  have hμ_Ioi : μ = (volume.restrict (Ioi 0)).withDensity (exponentialPDF r) :=
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
    (Iic x).indicator
      (fun s ↦ ENNReal.ofReal (2 * Real.exp (-(r * x / 2))) * ENNReal.ofReal (K s)) t
  have hmeas_pair : Measurable (Function.uncurry Φ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    have heq : Function.uncurry Φ =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
          (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (2 * Real.exp (-(r * p.1 / 2))) * ENNReal.ofReal (K p.2)) := by
      ext p; dsimp only [Function.uncurry, Φ]; by_cases hp : p.2 ≤ p.1 <;> simp [hp]
    rw [heq]
    exact Measurable.indicator (by fun_prop) hset
  have hexp_eq : exponentialPDF r = fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := rfl
  have hton_lhs : (∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ) ≤
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), Φ x t := by
    let H : ℝ → ℝ := hh_mem.aestronglyMeasurable.mk h
    have hH_meas : Measurable H := hh_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hH_ae : h =ᵐ[μ] H := hh_mem.aestronglyMeasurable.ae_eq_mk
    have hcongr_h : (∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ) = ∫⁻ x, ENNReal.ofReal (H x ^ 2) ∂μ :=
      lintegral_congr_ae (hH_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr_h, hμ_Ioi, hexp_eq,
      lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi 0))
        (measurable_exponentialPDFReal r).ennreal_ofReal (hH_meas.pow_const 2).ennreal_ofReal]
    have hae_Ioi : ∀ᵐ x, x ∈ Ioi (0 : ℝ) → h x = H x :=
      (ae_restrict_iff' measurableSet_Ioi).mp (ae_Ioi_of_ae_expMeasure hr hH_ae)
    refine setLIntegral_mono_ae (Measurable.lintegral_prod_right' hmeas_pair).aemeasurable
      (hae_Ioi.mono fun x hHx hx ↦ ?_)
    have hx0 : 0 < x := hx
    calc ((fun y ↦ ENNReal.ofReal (exponentialPDFReal r y)) *
            fun y ↦ ENNReal.ofReal (H y ^ 2)) x
        = exponentialPDF r x * ENNReal.ofReal (h x ^ 2) := by
            simp only [Pi.mul_apply]; rw [← hHx hx]; rfl
      _ ≤ exponentialPDF r x * (ENNReal.ofReal (W x) *
            ∫⁻ t in Ioi (0 : ℝ), (Iic x).indicator (fun s ↦ ENNReal.ofReal (K s)) t) :=
          mul_le_mul_of_nonneg_left (hpoint_enn x hx) bot_le
      _ = (exponentialPDF r x * ENNReal.ofReal (W x)) *
            ∫⁻ t in Ioi (0 : ℝ), (Iic x).indicator (fun s ↦ ENNReal.ofReal (K s)) t := by
          rw [mul_assoc]
      _ = ENNReal.ofReal (2 * Real.exp (-(r * x / 2))) *
            ∫⁻ t in Ioi (0 : ℝ), (Iic x).indicator (fun s ↦ ENNReal.ofReal (K s)) t := by
          congr 1
          rw [exponentialPDF_of_nonneg hx0.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [W]
          calc r * Real.exp (-(r * x)) * ((2 / r) * Real.exp (r * x / 2))
              = (r * (2 / r)) * (Real.exp (-(r * x)) * Real.exp (r * x / 2)) := by ring
            _ = 2 * Real.exp (-(r * x / 2)) := by
                rw [← Real.exp_add]
                have hr2 : r * (2 / r) = 2 := by field_simp [hr.ne']
                have hexp2 : -(r * x) + r * x / 2 = -(r * x / 2) := by ring
                rw [hr2, hexp2]
      _ = ∫⁻ t in Ioi (0 : ℝ), Φ x t := by
          rw [← lintegral_const_mul (ENNReal.ofReal (2 * Real.exp (-(r * x / 2))))
            (Measurable.indicator (by fun_prop) measurableSet_Iic)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          dsimp only [Φ]
          by_cases htx : t ≤ x <;> simp [htx]
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioi (0 : ℝ))) hmeas_pair.aemeasurable
  have hinner_x : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ x in Ioi (0 : ℝ), Φ x t) =
      ENNReal.ofReal (K t) * ENNReal.ofReal ((4 / r) * Real.exp (-(r * t / 2))) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hcongr : (∫⁻ x in Ioi (0 : ℝ), Φ x t) =
        ENNReal.ofReal (K t) * ∫⁻ x in Ioi t, ENNReal.ofReal (2 * Real.exp (-(r * x / 2))) := by
      have hind2 : (∫⁻ x in Ioi (0 : ℝ), Φ x t) =
          ∫⁻ x in Ici t, ENNReal.ofReal (2 * Real.exp (-(r * x / 2))) * ENNReal.ofReal (K t) := by
        have h1 : (∫⁻ x in Ioi (0 : ℝ), Φ x t) =
            ∫⁻ x in Ioi (0 : ℝ), (Ici t).indicator
              (fun y ↦ ENNReal.ofReal (2 * Real.exp (-(r * y / 2))) * ENNReal.ofReal (K t)) x := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          by_cases htx : t ≤ x <;> simp [Φ, htx]
        have hset_eq : Ici t ∩ Ioi 0 = Ici t :=
          inter_eq_left.mpr fun x hx ↦ lt_of_lt_of_le ht0 hx
        rw [h1, setLIntegral_indicator measurableSet_Ici, hset_eq]
      rw [hind2, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        lintegral_mul_const _ (by fun_prop), mul_comm]
    rw [hcongr]
    congr 1
    have hmeas_tail := TauCeti.Probability.measure_Ioi_expMeasure (by positivity : 0 < r / 2) t
    rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioi]
      at hmeas_tail
    rw [ite_eq_left ht0.le] at hmeas_tail
    have hexp2 : exponentialPDF (r / 2) = fun x ↦ ENNReal.ofReal (exponentialPDFReal (r / 2) x) :=
      rfl
    have hscale : (∫⁻ x in Ioi t, ENNReal.ofReal (2 * Real.exp (-(r * x / 2)))) =
        ENNReal.ofReal (4 / r) * ∫⁻ x in Ioi t, exponentialPDF (r / 2) x := by
      rw [hexp2, ← lintegral_const_mul (ENNReal.ofReal (4 / r))
        (measurable_exponentialPDFReal (r / 2)).ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := lt_trans ht0 hx
      change ENNReal.ofReal (2 * Real.exp (-(r * x / 2))) =
        ENNReal.ofReal (4 / r) * exponentialPDF (r / 2) x
      rw [exponentialPDF_of_nonneg hx0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : (4 / r) * ((r / 2) * Real.exp (-((r / 2) * x))) = 2 * Real.exp (-(r * x / 2)) := by
        have h4r : (4 / r) * (r / 2) = 2 := by field_simp [hr.ne']; norm_num
        have hexp : -((r / 2) * x) = -(r * x / 2) := by ring
        rw [← mul_assoc, h4r, hexp]
      exact this.symm
    rw [hscale, hmeas_tail, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring_nf
  have hton_rhs :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), Φ x t) =
      ENNReal.ofReal (4 / r ^ 2) * ∫⁻ t, ENNReal.ofReal (g' t ^ 2) ∂μ := by
    calc _ = ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (K t) * ENNReal.ofReal ((4 / r) * Real.exp (-(r * t / 2))) :=
          setLIntegral_congr_fun measurableSet_Ioi hinner_x
      _ = ENNReal.ofReal (4 / r ^ 2) *
            ∫⁻ t in Ioi (0 : ℝ), exponentialPDF r t * ENNReal.ofReal (G t ^ 2) := by
          rw [← lintegral_const_mul (ENNReal.ofReal (4 / r ^ 2))
            (f := fun t ↦ exponentialPDF r t * ENNReal.ofReal (G t ^ 2))
            ((measurable_exponentialPDFReal r).ennreal_ofReal.mul
              (hG_meas.pow_const 2).ennreal_ofReal)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := ht
          rw [exponentialPDF_of_nonneg ht0.le, ← ENNReal.ofReal_mul (hK_nn t),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [K]
          calc G t ^ 2 * Real.exp (-(r * t / 2)) * ((4 / r) * Real.exp (-(r * t / 2)))
              = (4 / r ^ 2) *
                  (r * (Real.exp (-(r * t / 2)) * Real.exp (-(r * t / 2))) * G t ^ 2) := by
                field_simp [hr.ne']
            _ = (4 / r ^ 2) * (r * Real.exp (-(r * t)) * G t ^ 2) := by
                rw [← Real.exp_add]
                have : -(r * t / 2) + -(r * t / 2) = -(r * t) := by ring
                rw [this]
      _ = ENNReal.ofReal (4 / r ^ 2) * ∫⁻ t, ENNReal.ofReal (G t ^ 2) ∂μ := by
          congr 1
          rw [hμ_Ioi, hexp_eq,
            lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi 0))
              (measurable_exponentialPDFReal r).ennreal_ofReal
              (hG_meas.pow_const 2).ennreal_ofReal]
          rfl
      _ = ENNReal.ofReal (4 / r ^ 2) * ∫⁻ t, ENNReal.ofReal (g' t ^ 2) ∂μ := by
          congr 1
          refine lintegral_congr_ae (hG_ae.mono fun t ht ↦ ?_)
          dsimp only; rw [ht]
  have henn_le : (∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ) ≤
      ENNReal.ofReal (4 / r ^ 2) * ∫⁻ t, ENNReal.ofReal (g' t ^ 2) ∂μ :=
    hton_lhs.trans (by rw [hswap, hton_rhs])
  have hh2_int : Integrable (fun x ↦ h x ^ 2) μ := by
    have h1 := (memLp_two_iff_integrable_sq_norm hh_mem.aestronglyMeasurable).mp hh_mem
    exact h1.congr (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hg'2_int : Integrable (fun t ↦ g' t ^ 2) μ := by
    have h1 := (memLp_two_iff_integrable_sq_norm hg'_mem.aestronglyMeasurable).mp hg'_mem
    exact h1.congr (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [← ofReal_integral_eq_lintegral_ofReal hh2_int (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hg'2_int (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at henn_le
  have hint_le : ∫ x, h x ^ 2 ∂μ ≤ (4 / r ^ 2) * ∫ t, g' t ^ 2 ∂μ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ sq_nonneg _))).mp henn_le
  exact hvar_eq ▸ hvar_le.trans hint_le

/-- **Poincaré inequality for the exponential distribution.** For every rate `r > 0`,
`ProbabilityTheory.expMeasure r` satisfies `PoincareInequality` with constant `4 / r ^ 2`. -/
theorem poincareInequality_expMeasure {r : ℝ} (hr : 0 < r) :
    (expMeasure r).PoincareInequality (4 / r ^ 2) := by
  rw [PoincareInequality_def]
  intro f hf hfL hdf
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hnorm_deriv : ∀ x : ℝ, ‖fderiv ℝ f x‖ ^ 2 = (deriv f x) ^ 2 := fun x ↦ by
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs]
  have hmem_deriv : MemLp (deriv f) 2 (expMeasure r) := by
    have h1 := (memLp_two_iff_integrable_sq_norm hdf.aestronglyMeasurable).mp hdf
    refine (memLp_two_iff_integrable_sq_norm
      (hf.continuous_deriv (by simp)).aestronglyMeasurable).mpr ?_
    exact h1.congr (ae_of_all _ fun x ↦ by simp [norm_deriv_eq_norm_fderiv])
  have h1d := variance_le_expMeasure_of_hasDerivAt hr hf.continuous.continuousOn
    (fun t _ ↦ (hdiff t).hasDerivAt) hfL hmem_deriv
  simpa only [hnorm_deriv] using h1d

/-- **Sharpness of the constant `4 / r ^ 2`.** No constant `C < 4 / r ^ 2` suffices for the
Poincaré inequality of `ProbabilityTheory.expMeasure r` (`r > 0`). -/
theorem not_poincareInequality_expMeasure_of_lt {r C : ℝ} (hr : 0 < r) (hC : C < 4 / r ^ 2) :
    ¬ (expMeasure r).PoincareInequality C := by
  rw [PoincareInequality_def]
  intro hP
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  -- Choose `α ∈ (0, r / 2)` sufficiently close to `r / 2` so that `1 / (r - α)^2 > C`.
  have hC_lt : C * r ^ 2 < 4 := (lt_div_iff₀ (sq_pos_of_pos hr)).mp hC
  let ε : ℝ := min (min (r / 4) 1) ((4 - C * r ^ 2) / ((|C| + 1) * (4 * r + 4)))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by positivity) zero_lt_one) (div_pos (by linarith) (by positivity))
  have hε_lt : ε < r / 2 :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hε_le_one : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  let α : ℝ := r / 2 - ε
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have h2α_lt : 2 * α < r := by dsimp only [α]; linarith
  have hα_lt : α < r := by linarith
  let f : ℝ → ℝ := fun x ↦ Real.exp (α * x)
  have hf_smooth : ContDiff ℝ ∞ f := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hf2_eq : (fun x ↦ f x ^ 2) = fun x ↦ Real.exp ((2 * α) * x) := by
    ext x; dsimp only [f]; rw [← Real.exp_natCast_mul]; congr 1; ring
  have hf2_int : Integrable (fun x ↦ f x ^ 2) (expMeasure r) := by
    rw [hf2_eq]
    exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr h2α_lt
  have hf_mem : MemLp f 2 (expMeasure r) :=
    (memLp_two_iff_integrable_sq_norm hf_smooth.continuous.aestronglyMeasurable).mpr
      (hf2_int.congr (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs]))
  have hfderiv_norm : ∀ x : ℝ, ‖fderiv ℝ f x‖ = α * f x := fun x ↦ by
    have hd : HasDerivAt f (α * f x) x := by
      simpa [f, mul_comm] using ((hasDerivAt_id x).const_mul α).exp
    rw [← norm_deriv_eq_norm_fderiv, hd.deriv, Real.norm_of_nonneg (mul_nonneg hα_pos.le
      (Real.exp_nonneg _))]
  have hdf_mem : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (expMeasure r) := by
    have heq : (fun x ↦ ‖fderiv ℝ f x‖) = fun x ↦ α * f x := funext hfderiv_norm
    rw [heq]
    exact hf_mem.const_mul α
  have hmean : (∫ x, f x ∂expMeasure r) = r / (r - α) := by
    have hmgf := TauCeti.Probability.mgf_id_expMeasure hr hα_lt
    simpa [mgf, f] using hmgf
  have hmean2 : (∫ x, f x ^ 2 ∂expMeasure r) = r / (r - 2 * α) := by
    rw [hf2_eq]
    have hmgf := TauCeti.Probability.mgf_id_expMeasure hr h2α_lt
    simpa [mgf] using hmgf
  have hvar : variance f (expMeasure r) = r / (r - 2 * α) - (r / (r - α)) ^ 2 := by
    rw [variance_eq_sub hf_mem]
    simp only [Pi.pow_apply, hmean2, hmean]
  have hgrad : (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂expMeasure r) = α ^ 2 * (r / (r - 2 * α)) := by
    have heq : (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) = fun x ↦ α ^ 2 * f x ^ 2 := by
      ext x; rw [hfderiv_norm]; ring
    rw [heq, integral_const_mul, hmean2]
  have hbound := hP f hf_smooth hf_mem hdf_mem
  rw [hvar, hgrad] at hbound
  have hrα : 0 < r - α := sub_pos.mpr hα_lt
  have hr2α : 0 < r - 2 * α := sub_pos.mpr h2α_lt
  have hvar_id : r / (r - 2 * α) - (r / (r - α)) ^ 2 =
      (1 / (r - α) ^ 2) * (α ^ 2 * (r / (r - 2 * α))) := by
    field_simp [hrα.ne', hr2α.ne']; ring
  rw [hvar_id] at hbound
  have hgrad_pos : 0 < α ^ 2 * (r / (r - 2 * α)) := by positivity
  have h1_le_C : 1 / (r - α) ^ 2 ≤ C := le_of_mul_le_mul_right hbound hgrad_pos
  have hC_ge : 1 ≤ C * (r - α) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hrα)).mp h1_le_C
  have hε_bound : ε ≤ (4 - C * r ^ 2) / ((|C| + 1) * (4 * r + 4)) := min_le_right _ _
  have hε_mul : ε * ((|C| + 1) * (4 * r + 4)) ≤ 4 - C * r ^ 2 :=
    (le_div_iff₀ (by positivity)).mp hε_bound
  have hrα_sq : (r - α) ^ 2 = r ^ 2 / 4 + r * ε + ε ^ 2 := by dsimp only [α]; ring
  rcases le_or_gt C 0 with hC0 | hCpos
  · have : C * (r - α) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (sq_nonneg _)
    linarith
  · have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    have hquad_le : (r - α) ^ 2 ≤ (r ^ 2 + 4 * r * ε + 4 * ε) / 4 := by
      rw [hrα_sq]; linarith
    have hmul_le : 4 ≤ C * (r ^ 2 + 4 * r * ε + 4 * ε) := by
      have h1 : C * (r - α) ^ 2 ≤ C * ((r ^ 2 + 4 * r * ε + 4 * ε) / 4) :=
        mul_le_mul_of_nonneg_left hquad_le hCpos.le
      linarith
    have hC_abs : |C| = C := abs_of_pos hCpos
    rw [hC_abs] at hε_mul
    nlinarith

/-- The standard rate-`1` exponential distribution `expMeasure 1` satisfies the Poincaré
inequality with constant `4`. -/
theorem exists_expMeasure_poincareInequality :
    ∃ r : ℝ, 0 < r ∧ (expMeasure r).PoincareInequality (4 / r ^ 2) :=
  ⟨1, zero_lt_one, poincareInequality_expMeasure zero_lt_one⟩

end OneDim

/-! ### 2. Tensorization to finite products via Efron–Stein -/

section Tensorization

/-- **Tensorized exponential Poincaré inequality.** For a finite family of rate parameters
`r : ι → ℝ` (`∀ i, 0 < r i`) and a measurable square-integrable function `f : (ι → ℝ) → ℝ`
whose coordinate sections `y ↦ f (Function.update w i y)` are continuous on `[0, ∞)` and
differentiable on `(0, ∞)` with square-integrable partial derivatives `df i`,
`variance f (Measure.pi fun i ↦ expMeasure (r i))` is at most
`∑ i, (4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂Measure.pi fun j ↦ expMeasure (r j)`. -/
theorem variance_pi_expMeasure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {f : (ι → ℝ) → ℝ} {df : ι → (ι → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_cont : ∀ (i : ι) (w : ι → ℝ),
      ContinuousOn (fun y ↦ f (Function.update w i y)) (Ici 0))
    (hf_deriv : ∀ (i : ι) (w : ι → ℝ) (t : ℝ), 0 < t →
      HasDerivAt (fun y ↦ f (Function.update w i y)) (df i (Function.update w i t)) t)
    (hf_mem : MemLp f 2 (Measure.pi fun i ↦ expMeasure (r i)))
    (hdf_mem : ∀ i, MemLp (df i) 2 (Measure.pi fun j ↦ expMeasure (r j))) :
    variance f (Measure.pi fun i ↦ expMeasure (r i)) ≤
      ∑ i, (4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂Measure.pi fun j ↦ expMeasure (r j) := by
  let μ : ι → Measure ℝ := fun i ↦ expMeasure (r i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  let P : Measure (ι → ℝ) := Measure.pi μ
  have _ : IsProbabilityMeasure P := inferInstance
  have hes : evariance f P ≤
      ∑ i, ∫⁻ w, evariance (fun y ↦ f (Function.update w i y)) (μ i) ∂P :=
    TauCeti.Probability.efronStein μ hf_meas hf_mem
  have hcoord : ∀ i : ι,
      (∫⁻ w, evariance (fun y ↦ f (Function.update w i y)) (μ i) ∂P) ≤
        ENNReal.ofReal ((4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂P) := by
    intro i
    have mp := TauCeti.measurePreserving_update_prod_pi μ i
    have hf_prod :
        MemLp (fun q : (ι → ℝ) × ℝ ↦ f (Function.update q.1 i q.2)) 2 (P.prod (μ i)) :=
      hf_mem.comp_measurePreserving mp
    have hdf_prod :
        MemLp (fun q : (ι → ℝ) × ℝ ↦ df i (Function.update q.1 i q.2)) 2 (P.prod (μ i)) :=
      (hdf_mem i).comp_measurePreserving mp
    have hae_slice : ∀ᵐ w ∂P,
        MemLp (fun y ↦ f (Function.update w i y)) 2 (μ i) ∧
          MemLp (fun y ↦ df i (Function.update w i y)) 2 (μ i) :=
      hf_prod.ae_memLp_prod_right.and hdf_prod.ae_memLp_prod_right
    have hmono : (∫⁻ w, evariance (fun y ↦ f (Function.update w i y)) (μ i) ∂P) ≤
        ∫⁻ w, ENNReal.ofReal
          ((4 / (r i) ^ 2) * ∫ y, (df i (Function.update w i y)) ^ 2 ∂μ i) ∂P := by
      refine lintegral_mono_ae (hae_slice.mono fun w ⟨hfw, hdfw⟩ ↦ ?_)
      have h1d := variance_le_expMeasure_of_hasDerivAt (hr i) (hf_cont i w) (hf_deriv i w) hfw hdfw
      have hev_eq : evariance (fun y ↦ f (Function.update w i y)) (μ i) =
          ENNReal.ofReal (variance (fun y ↦ f (Function.update w i y)) (μ i)) := by
        rw [variance, ENNReal.ofReal_toReal (evariance_lt_top hfw).ne]
      rw [hev_eq]
      exact ENNReal.ofReal_le_ofReal h1d
    let G_i : (ι → ℝ) → ℝ := (hdf_mem i).aestronglyMeasurable.mk (df i)
    have hGi_meas : Measurable G_i :=
      (hdf_mem i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hGi_sq_meas_map :
        AEStronglyMeasurable (fun w ↦ G_i w ^ 2)
          (Measure.map (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 i q.2) (P.prod (μ i))) := by
      rw [mp.map_eq]
      exact (hGi_meas.pow_const 2).aestronglyMeasurable
    have hGi_ae : df i =ᵐ[P] G_i := (hdf_mem i).aestronglyMeasurable.ae_eq_mk
    have hGi_upd_ae :
        (fun q : (ι → ℝ) × ℝ ↦ df i (Function.update q.1 i q.2)) =ᵐ[P.prod (μ i)]
          fun q ↦ G_i (Function.update q.1 i q.2) :=
      mp.quasiMeasurePreserving.ae_eq_comp hGi_ae
    have hGi_sq_int : Integrable (fun w ↦ G_i w ^ 2) P := by
      have hmem : MemLp G_i 2 P := (hdf_mem i).ae_eq hGi_ae
      have h1 := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
      exact h1.congr (ae_of_all _ fun w ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hdf_sq_prod : Integrable
        (fun q : (ι → ℝ) × ℝ ↦ (4 / (r i) ^ 2) * (df i (Function.update q.1 i q.2)) ^ 2)
        (P.prod (μ i)) := by
      have hGi_prod : Integrable
          (fun q : (ι → ℝ) × ℝ ↦ (4 / (r i) ^ 2) * G_i (Function.update q.1 i q.2) ^ 2)
          (P.prod (μ i)) := by
        have hcomp :
            Integrable (fun q : (ι → ℝ) × ℝ ↦ G_i (Function.update q.1 i q.2) ^ 2)
              (P.prod (μ i)) := by
          refine (integrable_map_measure hGi_sq_meas_map mp.aemeasurable).mp ?_
          rw [mp.map_eq]
          exact hGi_sq_int
        exact hcomp.const_mul (4 / (r i) ^ 2)
      exact hGi_prod.congr (hGi_upd_ae.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
    have hinner_int : Integrable
        (fun w ↦ (4 / (r i) ^ 2) * ∫ y, (df i (Function.update w i y)) ^ 2 ∂μ i) P := by
      have h1 := hdf_sq_prod.integral_prod_left
      refine h1.congr (ae_of_all _ fun w ↦ ?_)
      dsimp only
      rw [integral_const_mul]
    have hfub :
        (∫ w, (4 / (r i) ^ 2) * ∫ y, (df i (Function.update w i y)) ^ 2 ∂μ i ∂P) =
          (4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂P := by
      have h1 : (∫ w, (4 / (r i) ^ 2) * ∫ y, (df i (Function.update w i y)) ^ 2 ∂μ i ∂P) =
          ∫ w, ∫ y, (4 / (r i) ^ 2) * (df i (Function.update w i y)) ^ 2 ∂μ i ∂P := by
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp only
        rw [integral_const_mul]
      have hmap_Gi :
          (∫ q : (ι → ℝ) × ℝ, G_i (Function.update q.1 i q.2) ^ 2 ∂P.prod (μ i)) =
            ∫ w, G_i w ^ 2 ∂P := by
        rw [← integral_map mp.aemeasurable hGi_sq_meas_map, mp.map_eq]
      rw [h1, ← integral_prod _ hdf_sq_prod, integral_const_mul]
      congr 1
      calc (∫ q : (ι → ℝ) × ℝ, df i (Function.update q.1 i q.2) ^ 2 ∂P.prod (μ i))
          = ∫ q : (ι → ℝ) × ℝ, G_i (Function.update q.1 i q.2) ^ 2 ∂P.prod (μ i) :=
            integral_congr_ae (hGi_upd_ae.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
        _ = ∫ w, G_i w ^ 2 ∂P := hmap_Gi
        _ = ∫ w, df i w ^ 2 ∂P :=
            integral_congr_ae (hGi_ae.mono fun w hw ↦ by dsimp only; rw [hw])
    refine hmono.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hinner_int
      (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)),
      hfub]
  have henn_sum : evariance f P ≤
      ENNReal.ofReal (∑ i, (4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂P) := by
    calc evariance f P
        ≤ ∑ i, ∫⁻ w, evariance (fun y ↦ f (Function.update w i y)) (μ i) ∂P := hes
      _ ≤ ∑ i, ENNReal.ofReal ((4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂P) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ENNReal.ofReal (∑ i, (4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂P) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hsum_nn : 0 ≤ ∑ i, (4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  calc variance f (Measure.pi fun i ↦ expMeasure (r i))
      = (evariance f P).toReal := rfl
    _ ≤ (ENNReal.ofReal (∑ i, (4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂P)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_sum
    _ = ∑ i, (4 / (r i) ^ 2) * ∫ w, (df i w) ^ 2 ∂P := ENNReal.toReal_ofReal hsum_nn

end Tensorization

end MeasureTheory.Measure
