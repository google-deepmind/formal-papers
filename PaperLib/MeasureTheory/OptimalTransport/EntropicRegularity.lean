/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
import PaperLib.MeasureTheory.OptimalTransport.EntropicPushforward
import PaperLib.MeasureTheory.OptimalTransport.SchroedingerFactorization
import PaperLib.MeasureTheory.OptimalTransport.SubgaussianEntropic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Convex.Hessian

/-!
# Smooth and Integrable Schrödinger Potentials under Strongly Log-Concave Targets

This module constructs smooth primal Schrödinger potentials `φ ∈ C^∞(E; ℝ)` and measurable
`L¹(ν)`-integrable dual potentials `ψ` solving both Schrödinger marginal equations everywhere on a
finite-dimensional real inner product space `E`, whenever the source probability measure `μ` has
finite second moment and the target probability measure `ν = e^(-W) dvol` has a strongly convex
potential `W`.

## Main declarations

* `MeasureTheory.exists_schroedinger_of_strongConvex_target`: constructs `(φ, ψ)` with
  `ContDiff ℝ ∞ φ`, `Measurable ψ`, `Integrable ψ ν`, and both Schrödinger marginal equations under
  `TauCeti.HasFiniteMoment 2 μ` and `StrongConvexOn Set.univ β W` (`0 < β`).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

section ConvexityHelper

private lemma memLp_rpow_of_integrable_eh {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable (fun x ↦ f x ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have heq : (fun x ↦ ‖f x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (f x ^ p) := by
    ext x
    rw [Real.eNorm_of_nonneg (hf_nonneg x), ENNReal.ofReal_rpow_of_nonneg (hf_nonneg x) hp.le]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf_nonneg x) p)]
  exact ENNReal.ofReal_lt_top

private lemma schroedinger_rep_and_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {φ ψ : E → ℝ} (hψ : Measurable ψ)
    (hmarg : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) :
    (∀ x : E, Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - ψ y) / ε)) ν) ∧
      (∀ x : E, φ x = ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν)) ∧
      ConvexOn ℝ Set.univ φ ∧
      (ContDiff ℝ 2 φ → ∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ) x v, v⟫) := by
  have hint : ∀ x : E, Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - ψ y) / ε)) ν := fun x ↦ by
    have hsplit : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun y : E ↦ Real.exp (-φ x / ε) * Real.exp ((⟪x, y⟫ - ψ y) / ε) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    have hx := hmarg x
    rw [hsplit, integral_const_mul] at hx
    by_contra hnot
    rw [integral_undef hnot, mul_zero] at hx
    norm_num at hx
  have hrep : ∀ x : E, φ x = ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν) :=
    fun x ↦ by
      have hsplit : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
          fun y : E ↦ Real.exp (-φ x / ε) * Real.exp ((⟪x, y⟫ - ψ y) / ε) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      have hx := hmarg x
      rw [hsplit, integral_const_mul] at hx
      have hI : ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν = Real.exp (φ x / ε) := by
        have hpos : 0 < Real.exp (-φ x / ε) := Real.exp_pos _
        calc ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν
            = (Real.exp (-φ x / ε))⁻¹ * (Real.exp (-φ x / ε) *
                ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ = (Real.exp (-φ x / ε))⁻¹ * 1 := by rw [hx]
          _ = Real.exp (φ x / ε) := by rw [mul_one, ← Real.exp_neg]; congr 1; ring
      rw [hI, Real.log_exp]; field_simp
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have hpq : a⁻¹.HolderConjugate b⁻¹ := by
      rw [Real.holderConjugate_iff]; exact ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [hab]⟩
    let f : E → ℝ := fun y ↦ Real.exp (a * ((⟪x₁, y⟫ - ψ y) / ε))
    let g : E → ℝ := fun y ↦ Real.exp (b * ((⟪x₂, y⟫ - ψ y) / ε))
    have hf_meas : Measurable f := by
      have : Measurable fun y : E ↦ ⟪x₁, y⟫ := (continuous_const.inner continuous_id).measurable
      dsimp only [f]; fun_prop
    have hg_meas : Measurable g := by
      have : Measurable fun y : E ↦ ⟪x₂, y⟫ := (continuous_const.inner continuous_id).measurable
      dsimp only [g]; fun_prop
    have hfp : (fun y ↦ f y ^ a⁻¹) = fun y ↦ Real.exp ((⟪x₁, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [f]
      have hexp : a * ((⟪x₁, y⟫ - ψ y) / ε) * a⁻¹ = (⟪x₁, y⟫ - ψ y) / ε := by field_simp
      rw [← Real.exp_mul, hexp]
    have hgq : (fun y ↦ g y ^ b⁻¹) = fun y ↦ Real.exp ((⟪x₂, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [g]
      have hexp : b * ((⟪x₂, y⟫ - ψ y) / ε) * b⁻¹ = (⟪x₂, y⟫ - ψ y) / ε := by field_simp
      rw [← Real.exp_mul, hexp]
    have hf_lp := memLp_rpow_of_integrable_eh (inv_pos.mpr ha_pos) hf_meas
      (fun _ ↦ (Real.exp_pos _).le) (hfp ▸ hint x₁)
    have hg_lq := memLp_rpow_of_integrable_eh (inv_pos.mpr hb_pos) hg_meas
      (fun _ ↦ (Real.exp_pos _).le) (hgq ▸ hint x₂)
    have hfg : (fun y ↦ f y * g y) =
        fun y ↦ Real.exp ((⟪a • x₁ + b • x₂, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [f, g]; rw [← Real.exp_add]; congr 1
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      have hψ_split : ψ y = (a + b) * ψ y := by rw [hab, one_mul]
      calc a * ((⟪x₁, y⟫ - ψ y) / ε) + b * ((⟪x₂, y⟫ - ψ y) / ε)
          = (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫ - (a + b) * ψ y) / ε := by ring
        _ = (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫ - ψ y) / ε := by rw [← hψ_split]
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hf_lp hg_lq
    rw [hfg, hfp, hgq] at hholder; simp only [one_div, inv_inv] at hholder
    set I₁ := ∫ y : E, Real.exp ((⟪x₁, y⟫ - ψ y) / ε) ∂ν
    set I₂ := ∫ y : E, Real.exp ((⟪x₂, y⟫ - ψ y) / ε) ∂ν
    set Iab := ∫ y : E, Real.exp ((⟪a • x₁ + b • x₂, y⟫ - ψ y) / ε) ∂ν
    have hI₁_pos : 0 < I₁ := MeasureTheory.integral_exp_pos (hint x₁)
    have hI₂_pos : 0 < I₂ := MeasureTheory.integral_exp_pos (hint x₂)
    have hIab_pos : 0 < Iab := MeasureTheory.integral_exp_pos (hint (a • x₁ + b • x₂))
    have hlog : Real.log Iab ≤ a * Real.log I₁ + b * Real.log I₂ := by
      calc Real.log Iab ≤ Real.log (I₁ ^ a * I₂ ^ b) := Real.log_le_log hIab_pos hholder
        _ = Real.log (I₁ ^ a) + Real.log (I₂ ^ b) :=
            Real.log_mul (Real.rpow_pos_of_pos hI₁_pos a).ne' (Real.rpow_pos_of_pos hI₂_pos b).ne'
        _ = a * Real.log I₁ + b * Real.log I₂ := by
            rw [Real.log_rpow hI₁_pos, Real.log_rpow hI₂_pos]
    rw [hrep (a • x₁ + b • x₂), hrep x₁, hrep x₂]
    simp only [smul_eq_mul]
    calc ε * Real.log Iab ≤ ε * (a * Real.log I₁ + b * Real.log I₂) :=
          mul_le_mul_of_nonneg_left hlog hε.le
      _ = a * (ε * Real.log I₁) + b * (ε * Real.log I₂) := by ring
  refine ⟨hint, hrep, hconv, fun hcd2 x v ↦ ?_⟩
  have hgrad_diff : Differentiable ℝ (∇ φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hcd2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient (mem_univ x |> IsOpen.mem_nhds isOpen_univ)
    (Eventually.of_forall fun y ↦ hcd2.differentiable two_ne_zero y) (hgrad_diff x).hasFDerivAt
  rw [real_inner_comm]
  exact hpos.inner_nonneg_right v

end ConvexityHelper

/-! ### 3. Existence of Smooth/Integrable Schrödinger Potentials under Subgaussian Target -/

section ExistenceProof

private lemma isEuclideanSubgaussian_of_strongConvex_withDensity {d : ℕ} [NeZero d]
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) (hW : StrongConvexOn Set.univ β W)
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y))) :
    ∃ σ : ℝ, IsEuclideanSubgaussian σ ν := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hW_int := hW.integrable_exp_neg hβ
  have hZ1 : logConcavePartition W = 1 := by
    rw [logConcavePartition_def]
    have h1 : ν univ = 1 := measure_univ
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      zero_le_one).mp h1
  obtain ⟨C, a, hC, ha, henv⟩ := hW.exists_gaussian_envelope_logConcaveDensity hβ
  have henv' : ∀ y : E, Real.exp (-W y) ≤ C * Real.exp (-a * ‖y‖ ^ 2) := fun y ↦ by
    have h := henv y; rwa [logConcaveDensity_apply, hZ1, inv_one, one_mul] at h
  have hgauss_vol : Integrable (fun y : E ↦ Real.exp (-(a / 2) * ‖y‖ ^ 2)) volume := by
    have hc : Integrable
        (fun y : E ↦ Complex.exp (-((a / 2 : ℝ) : ℂ) * ‖y‖ ^ 2 + 0 * (⟪(0 : E), y⟫ : ℂ)))
        volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := ((a / 2 : ℝ) : ℂ)) (by simpa using half_pos ha) 0 0
    exact hc.norm.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
      simp [Complex.mul_re, ← Complex.ofReal_pow])
  have hg_int : Integrable (fun y : E ↦ Real.exp ((a / 2) * ‖y‖ ^ 2)) ν := by
    have hmW : Measurable fun y : E ↦ ENNReal.ofReal (Real.exp (-W y)) :=
      (Real.continuous_exp.comp hW.continuous_of_univ.neg).measurable.ennreal_ofReal
    rw [hν, integrable_withDensity_iff hmW (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hm_prod : Measurable fun y : E ↦
        Real.exp ((a / 2) * ‖y‖ ^ 2) * (ENNReal.ofReal (Real.exp (-W y))).toReal :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable).mul
        hmW.ennreal_toReal
    refine (hgauss_vol.const_mul C).mono' hm_prod.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)), mul_comm]
    calc Real.exp (-W y) * Real.exp ((a / 2) * ‖y‖ ^ 2)
        ≤ (C * Real.exp (-a * ‖y‖ ^ 2)) * Real.exp ((a / 2) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (henv' y) (Real.exp_nonneg _)
      _ = C * Real.exp (-(a / 2) * ‖y‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.sqrt (1 / ((d : ℝ) * a)))
  let σ_seq : ℕ → ℝ := fun n ↦ (n : ℝ) + (N₀ : ℝ) + 1
  have hσ_pos : ∀ n : ℕ, 0 < σ_seq n := fun n ↦ by dsimp only [σ_seq]; positivity
  have hσ_dom : ∀ (n : ℕ) (y : E),
      Real.exp (‖y‖ ^ 2 / (2 * (d : ℝ) * (σ_seq n) ^ 2)) ≤ Real.exp ((a / 2) * ‖y‖ ^ 2) := by
    intro n y
    refine Real.exp_le_exp.mpr ?_
    have h1 : Real.sqrt (1 / ((d : ℝ) * a)) ≤ σ_seq n := by dsimp only [σ_seq]; linarith
    have hsq : 1 / ((d : ℝ) * a) ≤ (σ_seq n) ^ 2 := by
      calc 1 / ((d : ℝ) * a)
          = (Real.sqrt (1 / ((d : ℝ) * a))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (σ_seq n) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hden : 2 / a ≤ 2 * (d : ℝ) * (σ_seq n) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (d : ℝ) by positivity)
      calc 2 / a = 2 * (d : ℝ) * (1 / ((d : ℝ) * a)) := by field_simp [hd_pos.ne', ha.ne']
        _ ≤ 2 * (d : ℝ) * (σ_seq n) ^ 2 := hmul
    rw [div_le_iff₀ (by positivity)]
    have hmul2 := mul_le_mul_of_nonneg_left hden (mul_nonneg (ha.le) (sq_nonneg ‖y‖))
    calc ‖y‖ ^ 2
        = (a * ‖y‖ ^ 2) * (2 / a) / 2 := by field_simp [ha.ne']
      _ ≤ (a * ‖y‖ ^ 2) * (2 * (d : ℝ) * (σ_seq n) ^ 2) / 2 :=
          div_le_div_of_nonneg_right hmul2 zero_le_two
      _ = a / 2 * ‖y‖ ^ 2 * (2 * (d : ℝ) * (σ_seq n) ^ 2) := by ring
  let u : ℕ → E → ℝ := fun n y ↦ Real.exp (‖y‖ ^ 2 / (2 * (d : ℝ) * (σ_seq n) ^ 2))
  have hu_meas : ∀ n : ℕ, AEStronglyMeasurable (u n) ν := fun n ↦
    (Real.continuous_exp.comp ((continuous_norm.pow 2).div_const _)).aestronglyMeasurable
  have hu_tend : ∀ y : E, Tendsto (fun n : ℕ ↦ u n y) atTop (𝓝 1) := fun y ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ ‖y‖ ^ 2 / (2 * (d : ℝ) * (σ_seq n) ^ 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (σ_seq n)⁻¹) atTop (𝓝 0) := by
        have hsh := (tendsto_add_atTop_iff_nat 0).mpr
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have ht_top : Tendsto σ_seq atTop atTop := by
          dsimp only [σ_seq]
          exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            |>.atTop_add tendsto_const_nhds
        exact tendsto_inv_atTop_zero.comp ht_top
      have heq : (fun n : ℕ ↦ ‖y‖ ^ 2 / (2 * (d : ℝ) * (σ_seq n) ^ 2)) =
          fun n : ℕ ↦ (‖y‖ ^ 2 / (2 * (d : ℝ))) * ((σ_seq n)⁻¹) ^ 2 := by
        ext n; field_simp [(hσ_pos n).ne', hd_pos.ne']
      rw [heq]
      simpa using (hinv.pow 2).const_mul (‖y‖ ^ 2 / (2 * (d : ℝ)))
    simpa [u, Function.comp_def] using
      (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp h0
  have hint_tend := tendsto_integral_of_dominated_convergence
    (fun y ↦ Real.exp ((a / 2) * ‖y‖ ^ 2)) hu_meas hg_int
    (fun n ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hσ_dom n y)
    (ae_of_all _ hu_tend)
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hint_tend
  obtain ⟨n, hn⟩ := (hint_tend.eventually (Iio_mem_nhds one_lt_two)).exists
  have hu_int : Integrable (u n) ν := hg_int.mono' (hu_meas n) (ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hσ_dom n y)
  refine ⟨σ_seq n, ?_⟩
  rw [isEuclideanSubgaussian_def]
  exact ⟨hσ_pos n, hu_int, le_of_lt hn⟩

private lemma norm_iteratedFDeriv_neg_half_sq_eh {d : ℕ} (j : ℕ) (h1 : 1 ≤ j)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (fun x : EuclideanSpace ℝ (Fin d) ↦ -‖x‖ ^ 2 / 2) u‖ ≤
      (1 + ‖u‖) ^ j := by
  let E := EuclideanSpace ℝ (Fin d)
  let q : E → ℝ := fun x ↦ -‖x‖ ^ 2 / 2
  have hq_eq : q = fun x : E ↦ (-2⁻¹ : ℝ) * ‖x‖ ^ 2 := by ext x; dsimp only [q]; ring
  have hfderiv_q : fderiv ℝ q = fun x : E ↦ -(innerSL ℝ x) := by
    ext x v
    have hd : HasFDerivAt q ((-2⁻¹ : ℝ) • (2 • innerSL ℝ x)) x := by
      rw [hq_eq]; exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-2⁻¹ : ℝ)
    rw [hd.fderiv]; simp
  have hfderiv2_q : fderiv ℝ (fderiv ℝ q) = fun _ : E ↦ -(innerSL ℝ (E := E)) := by
    ext x v w; rw [hfderiv_q]
    have hd : HasFDerivAt (fun y : E ↦ -(innerSL ℝ y)) (-(innerSL ℝ (E := E))) x :=
      (innerSL ℝ (E := E)).hasFDerivAt.neg
    rw [hd.fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
  match j with
  | 0 => omega
  | 1 =>
    rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := q) (x := u) w,
      iteratedFDeriv_zero_apply, hfderiv_q]
    simp only [Fin.last, neg_apply, innerSL_apply_apply, Real.norm_eq_abs,
      abs_neg, Fin.prod_univ_one, pow_one]
    exact (abs_real_inner_le_norm u (w 0)).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg u]) (norm_nonneg _))
  | 2 =>
    have hstep1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 1) (f := q) (x := u) w
    have hstep2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := fderiv ℝ q) (x := u)
      (Fin.init w)
    have hval : iteratedFDeriv ℝ 2 q u w = -⟪w 0, w 1⟫ := by
      rw [hstep1, hstep2, iteratedFDeriv_zero_apply, hfderiv2_q]
      simp only [Fin.init, Fin.last, neg_apply]; rfl
    rw [hval, Real.norm_eq_abs, abs_neg, Fin.prod_univ_two]
    exact (abs_real_inner_le_norm (w 0) (w 1)).trans
      (le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by nlinarith [norm_nonneg u]))
  | m + 3 =>
    have hstep1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 2) (f := q) (x := u) w
    have hstep2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 1) (f := fderiv ℝ q)
      (x := u) (Fin.init w)
    have hconst : iteratedFDeriv ℝ (m + 1) (fderiv ℝ (fderiv ℝ q)) u = 0 := by
      rw [hfderiv2_q]
      exact congr_fun
        (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero m) (-(innerSL ℝ (E := E)))) u
    have hval : iteratedFDeriv ℝ (m + 3) q u w = 0 := by
      have h12 : iteratedFDeriv ℝ (m + 3) q u w =
          (iteratedFDeriv ℝ (m + 2) (fderiv ℝ q) u (Fin.init w)) (w (Fin.last (m + 2))) := hstep1
      have h23 : iteratedFDeriv ℝ (m + 2) (fderiv ℝ q) u (Fin.init w) =
          (iteratedFDeriv ℝ (m + 1) (fderiv ℝ (fderiv ℝ q)) u (Fin.init (Fin.init w)))
            ((Fin.init w) (Fin.last (m + 1))) := hstep2
      rw [h12, h23, hconst]; rfl
    rw [hval, norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma sinkhorn_smooth_step_eh {d : ℕ} [NeZero d] {σ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g)
    {C_g M_g : ℝ} (hg_up : ∀ y, g y ≤ C_g + M_g * ‖y‖ + ‖y‖ ^ 2 / 2)
    {B₀ : Set (EuclideanSpace ℝ (Fin d))} (hB₀_m : MeasurableSet B₀) (hB₀_pos : Q B₀ ≠ 0)
    {K_g : ℝ} (hK_g : 0 ≤ K_g) (hB₀_bd : ∀ y ∈ B₀, ‖y‖ ≤ K_g ∧ -K_g ≤ g y) :
    let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, Real.exp (g y - ‖x - y‖ ^ 2 / 2) ∂Q
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -Real.log (Z x)
    (∀ x, Integrable (fun y ↦ Real.exp (g y - ‖x - y‖ ^ 2 / 2)) Q) ∧
      (∀ x, 0 < Z x) ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x, Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
        ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1) ∧
      (∃ C_f M_f : ℝ, 0 ≤ M_f ∧ ∀ x, f x ≤ C_f + M_f * ‖x‖ + ‖x‖ ^ 2 / 2) ∧
      (∃ A_f B_f : ℝ, 0 ≤ A_f ∧ 0 ≤ B_f ∧ ∀ x, -(A_f + B_f * ‖x‖ ^ 2) ≤ f x) := by
  intro Z f
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hσ_pos := hQ.sigma_pos
  have hexp_cancel : ∀ x y : E,
      g y - ‖x - y‖ ^ 2 / 2 ≤ C_g - ‖x‖ ^ 2 / 2 + (M_g + ‖x‖) * ‖y‖ := fun x y ↦ by
    linarith [norm_sub_sq_real x y, real_inner_le_norm x y, hg_up y]
  have hint_Z : ∀ x : E, Integrable (fun y ↦ Real.exp (g y - ‖x - y‖ ^ 2 / 2)) Q := fun x ↦ by
    refine ((hQ.integrable_exp_mul_norm (M_g + ‖x‖)).const_mul
      (Real.exp (C_g - ‖x‖ ^ 2 / 2))).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    exact Real.exp_le_exp.2 (hexp_cancel x y)
  have hQB₀_real : 0 < Q.real B₀ := ENNReal.toReal_pos hB₀_pos (measure_ne_top Q B₀)
  have hZ_lower : ∀ x : E,
      Q.real B₀ * Real.exp (-K_g - K_g ^ 2 / 2 - K_g * ‖x‖ - ‖x‖ ^ 2 / 2) ≤ Z x := fun x ↦ by
    have hlow_B₀ : ∀ y ∈ B₀,
        Real.exp (-K_g - K_g ^ 2 / 2 - K_g * ‖x‖ - ‖x‖ ^ 2 / 2) ≤
          Real.exp (g y - ‖x - y‖ ^ 2 / 2) := fun y hy ↦ by
      rcases hB₀_bd y hy with ⟨hy_n, hy_g⟩
      have hin : -‖x‖ * ‖y‖ ≤ ⟪x, y⟫ := by linarith [abs_le.1 (abs_real_inner_le_norm x y)]
      have hmul : ‖x‖ * ‖y‖ ≤ K_g * ‖x‖ := by
        linarith [mul_le_mul_of_nonneg_left hy_n (norm_nonneg x)]
      have hsq : ‖y‖ ^ 2 ≤ K_g ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy_n 2
      exact Real.exp_le_exp.2 (by linarith [norm_sub_sq_real x y])
    calc Q.real B₀ * Real.exp (-K_g - K_g ^ 2 / 2 - K_g * ‖x‖ - ‖x‖ ^ 2 / 2)
      _ = ∫ _ in B₀, Real.exp (-K_g - K_g ^ 2 / 2 - K_g * ‖x‖ - ‖x‖ ^ 2 / 2) ∂Q := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in B₀, Real.exp (g y - ‖x - y‖ ^ 2 / 2) ∂Q :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top Q B₀))
            (hint_Z x).integrableOn hB₀_m hlow_B₀
      _ ≤ Z x := setIntegral_le_integral (hint_Z x) (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hZ_pos : ∀ x : E, 0 < Z x := fun x ↦
    (mul_pos hQB₀_real (Real.exp_pos _)).trans_le (hZ_lower x)
  have hf_up : ∃ C_f M_f : ℝ, 0 ≤ M_f ∧ ∀ x : E, f x ≤ C_f + M_f * ‖x‖ + ‖x‖ ^ 2 / 2 := by
    refine ⟨-Real.log (Q.real B₀) + K_g + K_g ^ 2 / 2, K_g, hK_g, fun x ↦ ?_⟩
    have hlog := Real.log_le_log (mul_pos hQB₀_real (Real.exp_pos _)) (hZ_lower x)
    rw [Real.log_mul hQB₀_real.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    dsimp only [f]; linarith
  have hf_low : ∃ A_f B_f : ℝ, 0 ≤ A_f ∧ 0 ≤ B_f ∧ ∀ x : E, -(A_f + B_f * ‖x‖ ^ 2) ≤ f x := by
    let A_f := max 0 (C_g + Real.log 2 + (d : ℝ) * σ ^ 2 * M_g ^ 2)
    let B_f := (d : ℝ) * σ ^ 2
    refine ⟨A_f, B_f, le_max_left _ _, by positivity, fun x ↦ ?_⟩
    have hZ_up : Z x ≤ 2 * Real.exp (C_g + (d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2) := by
      calc Z x
        _ ≤ ∫ y, Real.exp (C_g - ‖x‖ ^ 2 / 2) * Real.exp ((M_g + ‖x‖) * ‖y‖) ∂Q :=
            integral_mono (hint_Z x) ((hQ.integrable_exp_mul_norm _).const_mul _) fun y ↦ by
              rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hexp_cancel x y)
        _ = Real.exp (C_g - ‖x‖ ^ 2 / 2) * ∫ y, Real.exp ((M_g + ‖x‖) * ‖y‖) ∂Q :=
            integral_const_mul _ _
        _ ≤ Real.exp (C_g - ‖x‖ ^ 2 / 2) *
              (2 * Real.exp ((d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (hQ.integral_exp_mul_norm_le (M_g + ‖x‖))
              (Real.exp_nonneg _)
        _ = 2 * (Real.exp (C_g - ‖x‖ ^ 2 / 2) *
              Real.exp ((d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2)) := by ring
        _ = 2 * Real.exp (C_g - ‖x‖ ^ 2 / 2 + (d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2) := by
            rw [← Real.exp_add]
        _ ≤ 2 * Real.exp (C_g + (d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [sq_nonneg ‖x‖])) zero_le_two
    have hlog := Real.log_le_log (hZ_pos x) hZ_up
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hsq_le : (M_g + ‖x‖) ^ 2 / 2 ≤ M_g ^ 2 + ‖x‖ ^ 2 := by
      linarith [sq_nonneg (M_g - ‖x‖), add_sq M_g ‖x‖, sub_sq M_g ‖x‖]
    have hmul_sq : (d : ℝ) * σ ^ 2 * ((M_g + ‖x‖) ^ 2 / 2) ≤
        (d : ℝ) * σ ^ 2 * M_g ^ 2 + B_f * ‖x‖ ^ 2 := by
      dsimp only [B_f]
      linarith [mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ (d : ℝ) * σ ^ 2 by positivity)]
    have hA_le : C_g + Real.log 2 + (d : ℝ) * σ ^ 2 * M_g ^ 2 ≤ A_f := le_max_right _ _
    dsimp only [f]; linarith
  have hZ_smooth : ContDiff ℝ (⊤ : ℕ∞) Z := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let R : ℝ := ‖x₀‖ + 1
    let s : Set E := Metric.ball 0 R
    have hx₀_s : x₀ ∈ s := by simp only [s, Metric.mem_ball, dist_zero_right, R]; linarith
    let h_gauss : E → ℝ := fun u ↦ Real.exp (-‖u‖ ^ 2 / 2)
    have hh_gauss : ContDiff ℝ (⊤ : ℕ∞) h_gauss :=
      Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const 2)
    have hsub_le : ∀ (i : ℕ) (x y : E),
        ‖iteratedFDeriv ℝ i (fun z : E ↦ h_gauss (z - y)) x‖ ≤
          (i.factorial : ℝ) * Real.exp (-‖x - y‖ ^ 2 / 2) * (1 + ‖x - y‖) ^ i := by
      intro i x y
      rw [iteratedFDeriv_comp_sub (f := h_gauss) i y x]
      let q : E → ℝ := fun u ↦ -‖u‖ ^ 2 / 2
      have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q := ((contDiff_norm_sq ℝ).neg).div_const 2
      have hexp_d : ∀ (k : ℕ) (t : ℝ), ‖iteratedFDeriv ℝ k Real.exp t‖ ≤ Real.exp t := fun k t ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
        have hit : deriv^[k] Real.exp = Real.exp := by
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, Real.deriv_exp]
        rw [hit, Real.norm_of_nonneg (Real.exp_nonneg t)]
      exact norm_iteratedFDeriv_comp_le Real.contDiff_exp hq_smooth (by simp) (x - y)
        (fun k _ ↦ hexp_d k (q (x - y)))
        (fun j hj1 _ ↦ norm_iteratedFDeriv_neg_half_sq_eh j hj1 (x - y))
    let F : E → E → ℝ := fun x y ↦ Real.exp (g y) • h_gauss (x - y)
    have hZ_eq : Z = fun x ↦ ∫ y, F x y ∂Q := by
      ext x; dsimp only [Z, F, h_gauss, smul_eq_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1; ring)
    have hF_smooth : ∀ y : E, ContDiff ℝ (⊤ : ℕ∞) (F · y) := fun y ↦
      (hh_gauss.comp (contDiff_id.sub contDiff_const)).const_smul (Real.exp (g y))
    let bound : ℕ → E → ℝ := fun i y ↦
      (i.factorial : ℝ) ^ 2 * Real.exp (C_g + i * (1 + R)) * Real.exp ((M_g + R + i) * ‖y‖)
    have hp_eq : ∀ (x y : E) (i : ℕ),
        iteratedFDeriv ℝ i (F · y) x =
          Real.exp (g y) • iteratedFDeriv ℝ i (fun z ↦ h_gauss (z - y)) x := fun x y i ↦
      iteratedFDeriv_const_smul_apply (a := Real.exp (g y))
        (((hh_gauss.comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (by simp))
    have h_meas : ∀ x ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞) →
        AEStronglyMeasurable (fun y ↦ ftaylorSeries ℝ (F · y) x i) Q := fun x _ i _ ↦ by
      change AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ i (F · y) x) Q
      simp_rw [hp_eq x _ i]
      have hcont_y : Continuous (fun y : E ↦ iteratedFDeriv ℝ i (fun z ↦ h_gauss (z - y)) x) := by
        rw [show (fun y : E ↦ iteratedFDeriv ℝ i (fun z ↦ h_gauss (z - y)) x) =
            fun y ↦ iteratedFDeriv ℝ i h_gauss (x - y) from
          funext fun y ↦ iteratedFDeriv_comp_sub (f := h_gauss) i y x]
        exact (hh_gauss.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id)
      exact hg_m.exp.aestronglyMeasurable.smul hcont_y.aestronglyMeasurable
    have h_bound : ∀ᵐ y ∂Q, ∀ x ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞) →
        ‖ftaylorSeries ℝ (F · y) x i‖ ≤ bound i y := ae_of_all _ fun y x hx i _ ↦ by
      have hxR : ‖x‖ < R := by simpa [s, dist_zero_right] using hx
      change ‖iteratedFDeriv ℝ i (F · y) x‖ ≤ bound i y
      rw [hp_eq x y i, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp_xy : Real.exp (g y) * Real.exp (-‖x - y‖ ^ 2 / 2) ≤
          Real.exp (C_g + (M_g + R) * ‖y‖) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have hmulR : (M_g + ‖x‖) * ‖y‖ ≤ (M_g + R) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
        linarith [hexp_cancel x y, sq_nonneg ‖x‖]
      have hpow_xy : (1 + ‖x - y‖) ^ i ≤
          (i.factorial : ℝ) * Real.exp (i * (1 + R) + i * ‖y‖) := by
        have hexp_1 : 1 + ‖x - y‖ ≤ Real.exp (1 + R + ‖y‖) :=
          (by linarith [Real.add_one_le_exp ‖x - y‖] : 1 + ‖x - y‖ ≤ Real.exp ‖x - y‖).trans
            (Real.exp_le_exp.2 (by linarith [norm_sub_le x y]))
        have hpow_e : (1 + ‖x - y‖) ^ i ≤ Real.exp (i * (1 + R) + i * ‖y‖) := by
          calc (1 + ‖x - y‖) ^ i
            _ ≤ (Real.exp (1 + R + ‖y‖)) ^ i := pow_le_pow_left₀ (by positivity) hexp_1 i
            _ = Real.exp (i * (1 + R + ‖y‖)) := (Real.exp_natCast_mul i _).symm
            _ = Real.exp (i * (1 + R) + i * ‖y‖) := by ring_nf
        exact hpow_e.trans (le_mul_of_one_le_left (Real.exp_nonneg _)
          (by exact_mod_cast Nat.factorial_pos i))
      calc Real.exp (g y) * ‖iteratedFDeriv ℝ i (fun z ↦ h_gauss (z - y)) x‖
        _ ≤ Real.exp (g y) * ((i.factorial : ℝ) * Real.exp (-‖x - y‖ ^ 2 / 2) *
              (1 + ‖x - y‖) ^ i) :=
            mul_le_mul_of_nonneg_left (hsub_le i x y) (Real.exp_nonneg _)
        _ = (i.factorial : ℝ) * (Real.exp (g y) * Real.exp (-‖x - y‖ ^ 2 / 2)) *
              (1 + ‖x - y‖) ^ i := by ring
        _ ≤ (i.factorial : ℝ) * Real.exp (C_g + (M_g + R) * ‖y‖) *
              ((i.factorial : ℝ) * Real.exp (i * (1 + R) + i * ‖y‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_xy (by positivity)) hpow_xy
              (by positivity) (by positivity)
        _ = (i.factorial : ℝ) ^ 2 *
              (Real.exp (C_g + (M_g + R) * ‖y‖) * Real.exp (i * (1 + R) + i * ‖y‖)) := by ring
        _ = bound i y := by
            dsimp only [bound]
            rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
            congr 2; ring
    have h_int_bound : ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (bound i) Q := fun i _ ↦
      (hQ.integrable_exp_mul_norm (M_g + R + i)).const_mul _
    have h_diff : ∀ᵐ y ∂Q,
        HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : WithTop ℕ∞) (F · y) (ftaylorSeries ℝ (F · y)) s :=
      ae_of_all _ fun y ↦ (hF_smooth y).ftaylorSeries.hasFTaylorSeriesUpToOn s
    have h_ft := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      Metric.isOpen_ball h_meas h_bound h_int_bound h_diff
    rw [hZ_eq]
    have hcd_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ ∫ y, F x y ∂Q) s := fun x hx m _ ↦
      ⟨s, (insert_eq_of_mem hx).symm ▸ self_mem_nhdsWithin, _, h_ft.of_le (by simp)⟩
    exact (hcd_on x₀ hx₀_s).contDiffAt (Metric.isOpen_ball.mem_nhds hx₀_s)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := (hZ_smooth.log fun x ↦ (hZ_pos x).ne').neg
  have hmarg : ∀ x : E, Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
      ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := fun x ↦ by
    have heq_fn : (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) =
        fun y ↦ Real.exp (f x) * Real.exp (g y - ‖x - y‖ ^ 2 / 2) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [heq_fn]
    refine ⟨(hint_Z x).const_mul (Real.exp (f x)), ?_⟩
    rw [integral_const_mul]
    change Real.exp (f x) * Z x = 1
    dsimp only [f]
    rw [Real.exp_neg, Real.exp_log (hZ_pos x), inv_mul_cancel₀ (hZ_pos x).ne']
  exact ⟨hint_Z, hZ_pos, hf_smooth, hmarg, hf_up, hf_low⟩

private lemma exists_positive_bounded_level_eh {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) :
    ∃ M : ℕ, μ {x | ‖x‖ ≤ (M : ℝ) ∧ |h x| ≤ (M : ℝ)} ≠ 0 ∧
      MeasurableSet {x | ‖x‖ ≤ (M : ℝ) ∧ |h x| ≤ (M : ℝ)} := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun M ↦ {x | ‖x‖ ≤ (M : ℝ) ∧ |h x| ≤ (M : ℝ)}
  have hA_m : ∀ M, MeasurableSet (A M) := fun M ↦
    (measurable_norm measurableSet_Iic).inter (hh.norm measurableSet_Iic)
  have hunion : (⋃ M : ℕ, A M) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, A]
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge ‖x‖
    obtain ⟨M₂, hM₂⟩ := exists_nat_ge |h x|
    exact ⟨max M₁ M₂, hM₁.trans (by exact_mod_cast le_max_left M₁ M₂),
      hM₂.trans (by exact_mod_cast le_max_right M₁ M₂)⟩
  have hex : ∃ M : ℕ, μ (A M) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h0 : μ univ = 0 := by rw [← hunion]; exact measure_iUnion_null hall0
    exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.1 h0)
  obtain ⟨M, hM⟩ := hex
  exact ⟨M, hM, hA_m M⟩

private lemma exists_unit_schroedinger_euclidean {d : ℕ} [NeZero d] {σ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ : IsEuclideanSubgaussian σ Q)
    (hvol_Q : volume ≪ Q) :
    ∃ φ₁ ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ₁ ∧ Measurable ψ₁ ∧ Integrable ψ₁ Q ∧
        (∀ x, ∫ y, Real.exp (⟪x, y⟫ - φ₁ x - ψ₁ y) ∂Q = 1) ∧
        (∀ y, ∫ x, Real.exp (⟪x, y⟫ - φ₁ x - ψ₁ y) ∂P = 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c := quadraticTransportCost (d := d)
  have hc_m : Measurable c := by
    rw [show c = fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) from
      funext quadraticTransportCost_def]
    fun_prop
  have hexp_c : Integrable (fun z : E × E ↦ Real.exp (-((c z).toReal / (1 : ℝ≥0))))
      (P.prod Q) :=
    (integrable_const (1 : ℝ)).mono'
      (((hc_m.ennreal_toReal.div_const _).neg).exp.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg ENNReal.toReal_nonneg zero_le_one)))
  let R := (P.prod Q).tilted fun z : E × E ↦ -((c z).toReal / (1 : ℝ≥0))
  have : IsProbabilityMeasure R := isProbabilityMeasure_tilted hexp_c
  have hR_ac : R ≪ P.prod Q := tilted_absolutelyContinuous _ _
  have hPQ_ac : P.prod Q ≪ R := absolutelyContinuous_tilted hexp_c
  have hOT_fin := entropicTransportCost_quadratic_ne_top_of_integrable_norm_sq 1 hP2
    (hQ.integrable_norm_pow 2)
  have hOT_eq := TauCeti.entropicTransportCost_eq_mul_schroedingerValue_add (μ := P) (ν := Q)
    hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) one_ne_zero
  have hS_fin : TauCeti.schroedingerValue R P Q ≠ (⊤ : ℝ≥0∞) := fun htop ↦ by
    rw [htop, ENNReal.coe_one, one_mul, top_add] at hOT_eq; exact hOT_fin hOT_eq
  obtain ⟨π, hπ, hπ_val⟩ := TauCeti.exists_isCoupling_klDiv_eq_schroedingerValue hS_fin
  obtain ⟨φ_r, ψ_r, hφ_rm, hψ_rm, hae_rn, hπ_R⟩ :=
    TauCeti.exists_measurable_add_eq_ae_of_klDiv_eq_schroedingerValue hR_ac hPQ_ac hπ hπ_val hS_fin
  let Z₀ : ℝ := ∫ z, Real.exp (-((c z).toReal / (1 : ℝ≥0))) ∂P.prod Q
  have hZ₀_pos : 0 < Z₀ := integral_exp_pos hexp_c
  let f₀ : E → ℝ := fun x ↦ φ_r x - Real.log Z₀
  let g₀ : E → ℝ := ψ_r
  have hf₀_m : Measurable f₀ := hφ_rm.sub_const _
  have hg₀_m : Measurable g₀ := hψ_rm
  let ρ₀ : E × E → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (Real.exp (f₀ z.1 + g₀ z.2 - ‖z.1 - z.2‖ ^ 2 / 2))
  have hρ₀_m : Measurable ρ₀ := by unfold ρ₀; fun_prop
  have hπ_prod : π = (P.prod Q).withDensity ρ₀ := by
    have hh_c : Measurable (fun z : E × E ↦ Real.exp (-((c z).toReal / (1 : ℝ≥0)))) :=
      (((hc_m.ennreal_toReal).div_const _).neg).exp
    have hh_φψ : Measurable (fun z : E × E ↦ ENNReal.ofReal (Real.exp (φ_r z.1 + ψ_r z.2))) :=
      ((hφ_rm.comp measurable_fst).add (hψ_rm.comp measurable_snd)).exp.ennreal_ofReal
    rw [hπ_R, show R = (P.prod Q).tilted _ from rfl, Measure.tilted,
      ← withDensity_mul₀ (hh_c.div_const _).ennreal_ofReal.aemeasurable hh_φψ.aemeasurable]
    congr 1; funext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hZ_eq : (∫ x, Real.exp (-((c x).toReal / (1 : ℝ≥0))) ∂P.prod Q) =
        Real.exp (Real.log Z₀) := (Real.exp_log hZ₀_pos).symm
    rw [hZ_eq, ← Real.exp_sub, ← Real.exp_add]
    dsimp only [f₀, g₀, c]
    rw [quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
    congr 1; ring
  have hrow₀ : ∀ᵐ x ∂P, ∫⁻ y, ρ₀ (x, y) ∂Q = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hρ₀_m.lintegral_prod_right'
      measurable_const fun s hs _ ↦ ?_
    have hp : ∫⁻ z in s ×ˢ univ, ρ₀ z ∂P.prod Q = ∫⁻ x in s, (∫⁻ y, ρ₀ (x, y) ∂Q) ∂P := by
      rw [setLIntegral_prod _ hρ₀_m.aemeasurable.restrict]; simp_rw [Measure.restrict_univ]; rfl
    rw [← hp, ← withDensity_apply _ (hs.prod MeasurableSet.univ), ← hπ_prod,
      hπ.measure_prod_univ hs, setLIntegral_const, one_mul]
  have hcol₀ : ∀ᵐ y ∂Q, ∫⁻ x, ρ₀ (x, y) ∂P = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hρ₀_m.lintegral_prod_left'
      measurable_const fun t ht _ ↦ ?_
    have hp : ∫⁻ z in univ ×ˢ t, ρ₀ z ∂P.prod Q = ∫⁻ y in t, (∫⁻ x, ρ₀ (x, y) ∂P) ∂Q := by
      rw [setLIntegral_prod_symm _ hρ₀_m.aemeasurable.restrict]
      simp_rw [Measure.restrict_univ]; rfl
    rw [← hp, ← withDensity_apply _ (MeasurableSet.univ.prod ht), ← hπ_prod,
      hπ.measure_univ_prod ht, setLIntegral_const, one_mul]
  let S_col : Set E := {y | ∫⁻ x, ρ₀ (x, y) ∂P = 1}
  have hS_col_m : MeasurableSet S_col := hρ₀_m.lintegral_prod_left' (measurableSet_singleton 1)
  let g₀' : E → ℝ := S_col.indicator g₀
  have hg₀'_m : Measurable g₀' := hg₀_m.indicator hS_col_m
  have hg₀'_ae : g₀' =ᵐ[Q] g₀ := hcol₀.mono fun y hy ↦ indicator_of_mem hy g₀
  obtain ⟨M₀, hA₀_pos, hA₀_m⟩ := exists_positive_bounded_level_eh P hf₀_m
  let A₀ : Set E := {x | ‖x‖ ≤ (M₀ : ℝ) ∧ |f₀ x| ≤ (M₀ : ℝ)}
  have hP_A₀ : 0 < P.real A₀ := ENNReal.toReal_pos hA₀_pos (measure_ne_top P A₀)
  let C_g₀ : ℝ := max 0 (-Real.log (P.real A₀) + (M₀ : ℝ) + (M₀ : ℝ) ^ 2 / 2)
  have hg₀'_up : ∀ y : E, g₀' y ≤ C_g₀ + (M₀ : ℝ) * ‖y‖ + ‖y‖ ^ 2 / 2 := fun y ↦ by
    by_cases hy : y ∈ S_col
    · rw [show g₀' y = g₀ y from indicator_of_mem hy g₀]
      have hy_lint : ∫⁻ x, ρ₀ (x, y) ∂P = 1 := hy
      have hlow_A₀ : ∀ x ∈ A₀,
          ENNReal.ofReal (Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
            (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2)) ≤ ρ₀ (x, y) := fun x ⟨hx_n, hx_f⟩ ↦ by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hin : -‖x‖ * ‖y‖ ≤ ⟪x, y⟫ := by linarith [abs_le.1 (abs_real_inner_le_norm x y)]
        have hmul : ‖x‖ * ‖y‖ ≤ (M₀ : ℝ) * ‖y‖ := mul_le_mul_of_nonneg_right hx_n (norm_nonneg y)
        have hsq : ‖x‖ ^ 2 ≤ (M₀ : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_n 2
        linarith [norm_sub_sq_real x y, (abs_le.1 hx_f).1]
      have hset_le : P A₀ * ENNReal.ofReal (Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
          (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2)) ≤ 1 := by
        calc P A₀ * ENNReal.ofReal (Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
            (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2))
          _ = ∫⁻ _ in A₀, ENNReal.ofReal (Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
                (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2)) ∂P := by rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ x in A₀, ρ₀ (x, y) ∂P := setLIntegral_mono' hA₀_m hlow_A₀
          _ ≤ ∫⁻ x, ρ₀ (x, y) ∂P := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = 1 := hy_lint
      have hreal_le : P.real A₀ * Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
          (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2) ≤ 1 := by
        have htr := ENNReal.toReal_mono ENNReal.one_ne_top hset_le
        rwa [ENNReal.toReal_one, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htr
      have hlog := Real.log_le_log (mul_pos hP_A₀ (Real.exp_pos _)) hreal_le
      rw [Real.log_one, Real.log_mul hP_A₀.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      linarith [le_max_right 0 (-Real.log (P.real A₀) + (M₀ : ℝ) + (M₀ : ℝ) ^ 2 / 2)]
    · rw [show g₀' y = 0 from indicator_of_notMem hy g₀]
      have hC0 : 0 ≤ C_g₀ := le_max_left _ _
      positivity
  obtain ⟨M₁, hB₀_pos, hB₀_m⟩ := exists_positive_bounded_level_eh Q hg₀'_m
  obtain ⟨hint_Z₁, _, hf₁_smooth, hmarg_f₁, ⟨C_f₁, M_f₁, _, hf₁_up⟩,
      ⟨A_f₁, B_f₁, _, _, hf₁_low⟩⟩ :=
    sinkhorn_smooth_step_eh hQ hg₀'_m hg₀'_up hB₀_m hB₀_pos
      (Nat.cast_nonneg M₁) (fun y ⟨hy_n, hy_g⟩ ↦ ⟨hy_n, (abs_le.1 hy_g).1⟩)
  let Z₁ : E → ℝ := fun x ↦ ∫ y, Real.exp (g₀' y - ‖x - y‖ ^ 2 / 2) ∂Q
  let f₁ : E → ℝ := fun x ↦ -Real.log (Z₁ x)
  have hf₁_ae : f₁ =ᵐ[P] f₀ := by
    filter_upwards [hrow₀] with x hx
    have hcongr : (fun y ↦ ENNReal.ofReal (Real.exp (f₀ x + g₀ y - ‖x - y‖ ^ 2 / 2))) =ᵐ[Q]
        fun y ↦ ENNReal.ofReal (Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) :=
      hg₀'_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy]
    have hlint : ∫⁻ y, ENNReal.ofReal (Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) ∂Q = 1 :=
      (lintegral_congr_ae hcongr).symm.trans hx
    have hint_x : Integrable (fun y ↦ Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) Q := by
      rw [show (fun y ↦ Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) =
          fun y ↦ Real.exp (f₀ x) * Real.exp (g₀' y - ‖x - y‖ ^ 2 / 2) from
        funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring]
      exact (hint_Z₁ x).const_mul _
    have hint_eq1 : ∫ y, Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := by
      have hof := ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      rw [hlint, ← ENNReal.ofReal_one] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
        zero_le_one).1 hof
    have hfac : Real.exp (f₀ x) * Z₁ x = 1 := by
      rwa [show (fun y ↦ Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) =
          fun y ↦ Real.exp (f₀ x) * Real.exp (g₀' y - ‖x - y‖ ^ 2 / 2) from
        funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring, integral_const_mul] at hint_eq1
    have hZ₁_eq : Z₁ x = Real.exp (-f₀ x) := by
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right hfac
    dsimp only [f₁]; rw [hZ₁_eq, Real.log_exp, neg_neg]
  have hf₁_int : Integrable f₁ P := by
    let K₁ := |C_f₁| + A_f₁ + M_f₁ ^ 2 + 1
    let K₂ := B_f₁ + 1
    refine (((integrable_const K₁).add (hP2.const_mul K₂))).mono'
      hf₁_smooth.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hf₁_up x; have h2 := hf₁_low x
    have hlin : M_f₁ * ‖x‖ ≤ M_f₁ ^ 2 + ‖x‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg (M_f₁ - ‖x‖ / 2)]
    dsimp only [Pi.add_apply, K₁, K₂]
    exact ⟨by nlinarith [le_abs_self C_f₁, neg_le_abs C_f₁, sq_nonneg ‖x‖],
      by nlinarith [le_abs_self C_f₁, sq_nonneg ‖x‖]⟩
  let φ₁ : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 - f₁ x
  have hφ₁_cd : ContDiff ℝ ∞ φ₁ := ((contDiff_norm_sq ℝ).div_const 2).sub hf₁_smooth
  have hφ₁_m : Measurable φ₁ := hφ₁_cd.continuous.measurable
  have hexp_ident : ∀ x y : E,
      f₁ x + g₀' y - ‖x - y‖ ^ 2 / 2 = (g₀' y - ‖y‖ ^ 2 / 2) + (⟪x, y⟫ - φ₁ x) := fun x y ↦ by
    dsimp only [φ₁]; linarith [norm_sub_sq_real x y]
  have hint_S : ∀ y ∈ S_col,
      Integrable (fun x : E ↦ Real.exp (⟪x, y⟫ - φ₁ x)) P ∧
        ∫ x : E, Real.exp (⟪x, y⟫ - φ₁ x) ∂P = Real.exp (‖y‖ ^ 2 / 2 - g₀' y) := by
    intro y hy
    have hy_eq : g₀' y = g₀ y := indicator_of_mem hy g₀
    have hcongr : (fun x ↦ ENNReal.ofReal (Real.exp (f₀ x + g₀ y - ‖x - y‖ ^ 2 / 2))) =ᵐ[P]
        fun x ↦ ENNReal.ofReal (Real.exp ((g₀' y - ‖y‖ ^ 2 / 2) + (⟪x, y⟫ - φ₁ x))) :=
      hf₁_ae.symm.mono fun x hx ↦ by
        dsimp only; rw [← hexp_ident x y, hx, hy_eq]
    have hlint : ∫⁻ x,
        ENNReal.ofReal (Real.exp ((g₀' y - ‖y‖ ^ 2 / 2) + (⟪x, y⟫ - φ₁ x))) ∂P = 1 :=
      (lintegral_congr_ae hcongr).symm.trans hy
    have hm_ker : Measurable fun x : E ↦ Real.exp (⟪x, y⟫ - φ₁ x) :=
      ((continuous_id.inner continuous_const).measurable.sub hφ₁_m).exp
    have hlint_fac : ∫⁻ x, ENNReal.ofReal (Real.exp (⟪x, y⟫ - φ₁ x)) ∂P =
        ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / 2 - g₀' y)) := by
      have hmul : ENNReal.ofReal (Real.exp (g₀' y - ‖y‖ ^ 2 / 2)) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (⟪x, y⟫ - φ₁ x)) ∂P = 1 := by
        rw [← lintegral_const_mul _ hm_ker.ennreal_ofReal]
        refine (lintegral_congr fun x ↦ ?_).trans hlint
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      have hc_ne0 : ENNReal.ofReal (Real.exp (g₀' y - ‖y‖ ^ 2 / 2)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      calc ∫⁻ x, ENNReal.ofReal (Real.exp (⟪x, y⟫ - φ₁ x)) ∂P
          = (ENNReal.ofReal (Real.exp (g₀' y - ‖y‖ ^ 2 / 2)))⁻¹ * 1 := by
              rw [← hmul, ENNReal.inv_mul_cancel_left hc_ne0 ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / 2 - g₀' y)) := by
              rw [mul_one, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
              congr 2; ring
    have hint_k : Integrable (fun x : E ↦ Real.exp (⟪x, y⟫ - φ₁ x)) P := by
      refine ⟨hm_ker.aestronglyMeasurable, ?_⟩
      have heq_n : (∫⁻ x, ‖Real.exp (⟪x, y⟫ - φ₁ x)‖ₑ ∂P) =
          ∫⁻ x, ENNReal.ofReal (Real.exp (⟪x, y⟫ - φ₁ x)) ∂P :=
        lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [hasFiniteIntegral_def, heq_n, hlint_fac]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_k, ?_⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    rw [hlint_fac] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (Real.exp_nonneg _)).mp hof
  have hQ_Sc : Q S_colᶜ = 0 := hcol₀
  have hvol_Sc : (volume : Measure E) S_colᶜ = 0 := hvol_Q hQ_Sc
  have hint_all : ∀ y : E, Integrable (fun x : E ↦ Real.exp (⟪x, y⟫ - φ₁ x)) P := fun y ↦ by
    have hnull1 : (volume : Measure E) ((fun u : E ↦ y + u) ⁻¹' S_colᶜ) = 0 := by
      rw [measure_preimage_add, hvol_Sc]
    have hnull2 : (volume : Measure E) ((fun u : E ↦ y - u) ⁻¹' S_colᶜ) = 0 := by
      have heq : (fun u : E ↦ y - u) = (fun v : E ↦ y + v) ∘ Neg.neg := by
        ext u; simp [sub_eq_add_neg]
      rw [heq, Set.preimage_comp, Measure.measure_preimage_neg, measure_preimage_add, hvol_Sc]
    have huniv_pos : (volume : Measure E) univ ≠ 0 := by
      have hball : 0 < (volume : Measure E) (Metric.ball (0 : E) 1) :=
        Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
      exact ((hball.trans_le (measure_mono (subset_univ _)))).ne'
    have hne : (((fun u : E ↦ y + u) ⁻¹' S_col) ∩ ((fun u : E ↦ y - u) ⁻¹' S_col)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcov : (univ : Set E) ⊆
          ((fun u : E ↦ y + u) ⁻¹' S_colᶜ) ∪ ((fun u : E ↦ y - u) ⁻¹' S_colᶜ) := by
        intro u _
        by_contra hnot
        simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hnot
        exact Set.eq_empty_iff_forall_notMem.mp hempty u hnot
      exact huniv_pos (measure_mono_null hcov (measure_union_null hnull1 hnull2))
    obtain ⟨u, hu1, hu2⟩ := hne
    have hm_ker : Measurable fun x : E ↦ Real.exp (⟪x, y⟫ - φ₁ x) :=
      ((continuous_id.inner continuous_const).measurable.sub hφ₁_m).exp
    refine ((hint_S (y + u) hu1).1.add (hint_S (y - u) hu2).1).mono' hm_ker.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have havg : (⟪x, y + u⟫ - φ₁ x) + (⟪x, y - u⟫ - φ₁ x) = 2 * (⟪x, y⟫ - φ₁ x) := by
      rw [inner_add_right, inner_sub_right]; ring
    by_cases hle : ⟪x, y⟫ - φ₁ x ≤ ⟪x, y + u⟫ - φ₁ x
    · linarith [Real.exp_le_exp.mpr hle, Real.exp_pos (⟪x, y - u⟫ - φ₁ x)]
    · have hle2 : ⟪x, y⟫ - φ₁ x ≤ ⟪x, y - u⟫ - φ₁ x := by linarith
      linarith [Real.exp_le_exp.mpr hle2, Real.exp_pos (⟪x, y + u⟫ - φ₁ x)]
  let ψ₁ : E → ℝ := fun y ↦ Real.log (∫ x : E, Real.exp (⟪x, y⟫ - φ₁ x) ∂P)
  have hcol₁ : ∀ y : E, ∫ x : E, Real.exp (⟪x, y⟫ - φ₁ x - ψ₁ y) ∂P = 1 := fun y ↦ by
    have hpos : 0 < ∫ x : E, Real.exp (⟪x, y⟫ - φ₁ x) ∂P :=
      MeasureTheory.integral_exp_pos (hint_all y)
    have hsplit : (fun x : E ↦ Real.exp (⟪x, y⟫ - φ₁ x - ψ₁ y)) =
        fun x : E ↦ Real.exp (-ψ₁ y) * Real.exp (⟪x, y⟫ - φ₁ x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_const_mul]
    dsimp only [ψ₁]
    rw [Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
  have hcol₁_symm : ∀ y : E, ∫ x : E, Real.exp ((⟪y, x⟫ - ψ₁ y - φ₁ x) / 1) ∂P = 1 := fun y ↦ by
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (hcol₁ y)
    rw [div_one, real_inner_comm y, sub_right_comm]
  obtain ⟨_, _, hψ₁_conv, _⟩ := schroedinger_rep_and_convex zero_lt_one hφ₁_m hcol₁_symm
  have hψ₁_cont : Continuous ψ₁ := continuousOn_univ.mp (hψ₁_conv.continuousOn isOpen_univ)
  have hψ₁_m : Measurable ψ₁ := hψ₁_cont.measurable
  let g₁ : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2 - ψ₁ y
  have hg₁_m : Measurable g₁ := ((measurable_norm.pow_const 2).div_const 2).sub hψ₁_m
  have hg₁_ae : g₁ =ᵐ[Q] g₀' := by
    filter_upwards [hcol₀] with y hy
    have hval := (hint_S y hy).2
    dsimp only [g₁, ψ₁]
    rw [hval, Real.log_exp]; ring
  have hrow₁ : ∀ x : E, ∫ y : E, Real.exp (⟪x, y⟫ - φ₁ x - ψ₁ y) ∂Q = 1 := fun x ↦ by
    have hcongr : (fun y : E ↦ Real.exp (⟪x, y⟫ - φ₁ x - ψ₁ y)) =ᵐ[Q]
        fun y : E ↦ Real.exp (f₁ x + g₀' y - ‖x - y‖ ^ 2 / 2) :=
      hg₁_ae.mono fun y hy ↦ by
        dsimp only [φ₁, g₁] at hy ⊢
        congr 1; linarith [norm_sub_sq_real x y]
    exact (integral_congr_ae hcongr).trans (hmarg_f₁ x).2
  have hg₁_int : Integrable g₁ Q := by
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hkl_fin : klDiv π R ≠ (⊤ : ℝ≥0∞) := hπ_val ▸ hS_fin
    have hπR : π ≪ R := (klDiv_ne_top_iff.1 hkl_fin).1
    have hkl_lint : ∫⁻ z, ENNReal.ofReal (klFun (π.rnDeriv R z).toReal) ∂R ≠ (⊤ : ℝ≥0∞) := by
      rwa [← klDiv_eq_lintegral_klFun_of_ac hπR]
    let L : E × E → ℝ := fun z ↦ f₁ z.1 + g₁ z.2 + Real.log Z₀
    let w : E × E → ℝ := fun z ↦ Real.exp (L z)
    have hL_m : Measurable L :=
      ((hf₁_smooth.continuous.measurable.comp measurable_fst).add
        (hg₁_m.comp measurable_snd)).add_const _
    have hw_m : Measurable w := hL_m.exp
    have hae_prod : (fun z : E × E ↦ f₀ z.1 + g₀ z.2 + Real.log Z₀) =ᵐ[P.prod Q] L := by
      have h1 : (fun z : E × E ↦ f₀ z.1) =ᵐ[P.prod Q] fun z ↦ f₁ z.1 :=
        QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hf₁_ae.symm
      have h2 : (fun z : E × E ↦ g₀ z.2) =ᵐ[P.prod Q] fun z ↦ g₁ z.2 :=
        QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd
          (hg₀'_ae.symm.trans hg₁_ae.symm)
      filter_upwards [h1, h2] with z hz1 hz2
      dsimp only [L]; rw [hz1, hz2]
    have hae_w : ∀ᵐ z ∂R, π.rnDeriv R z = ENNReal.ofReal (w z) := by
      filter_upwards [hae_rn, hR_ac.ae_le hae_prod] with z hrn hsum
      rw [hrn]; congr 2; dsimp only [f₀, g₀] at hsum; linarith
    have hπ_w : π = R.withDensity fun z ↦ ENNReal.ofReal (w z) :=
      (Measure.withDensity_rnDeriv_eq π R hπR).symm.trans (withDensity_congr_ae hae_w)
    have hkl_int : Integrable (fun z ↦ klFun (w z)) R := by
      have hm_kl : Measurable fun z ↦ klFun (w z) := by
        have heq : (fun z ↦ klFun (w z)) = fun z ↦ w z * Real.log (w z) + 1 - w z := by
          ext z; rfl
        rw [heq]; exact ((hw_m.mul hw_m.log).add_const 1).sub hw_m
      refine ⟨hm_kl.aestronglyMeasurable, ?_⟩
      have hcongr : (∫⁻ z, ‖klFun (w z)‖ₑ ∂R) =
          ∫⁻ z, ENNReal.ofReal (klFun (π.rnDeriv R z).toReal) ∂R :=
        lintegral_congr_ae (hae_w.mono fun z hz ↦ by
          dsimp only
          rw [hz, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← ofReal_norm,
            Real.norm_of_nonneg (klFun_nonneg (Real.exp_nonneg _))])
      rw [hasFiniteIntegral_def, hcongr]
      exact lt_top_iff_ne_top.mpr hkl_lint
    have hw_int : Integrable w R := by
      refine ⟨hw_m.aestronglyMeasurable, ?_⟩
      have h1 : ∫⁻ z, ENNReal.ofReal (w z) ∂R = 1 := by
        have hp : π univ = 1 := measure_univ
        rwa [hπ_w, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hp
      have hcongr : (∫⁻ z, ‖w z‖ₑ ∂R) = ∫⁻ z, ENNReal.ofReal (w z) ∂R :=
        lintegral_congr fun z ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [hasFiniteIntegral_def, hcongr, h1]
      exact ENNReal.one_lt_top
    have hwL_int : Integrable (fun z ↦ L z * (ENNReal.ofReal (w z)).toReal) R := by
      have hid : (fun z ↦ L z * (ENNReal.ofReal (w z)).toReal) =
          fun z ↦ klFun (w z) + w z - 1 := by
        ext z
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
        dsimp only [klFun, w]
        rw [Real.log_exp]; ring
      rw [hid]
      exact (hkl_int.add hw_int).sub (integrable_const 1)
    have hL_π : Integrable L π := by
      rwa [hπ_w, integrable_withDensity_iff hw_m.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hπ_fst : π.map Prod.fst = P := Measure.ext fun s hs ↦ by
      rw [Measure.map_apply measurable_fst hs, show Prod.fst ⁻¹' s = s ×ˢ univ by ext; simp]
      exact hπ.measure_prod_univ hs
    have hπ_snd : π.map Prod.snd = Q := Measure.ext fun t ht ↦ by
      rw [Measure.map_apply measurable_snd ht, show Prod.snd ⁻¹' t = univ ×ˢ t by ext; simp]
      exact hπ.measure_univ_prod ht
    have hf₁_π : Integrable (fun z : E × E ↦ f₁ z.1 + Real.log Z₀) π := by
      have hf_fst : Integrable (fun z : E × E ↦ f₁ z.1) π := by
        rw [← hπ_fst] at hf₁_int
        exact (integrable_map_measure hf₁_smooth.continuous.aestronglyMeasurable
          measurable_fst.aemeasurable).mp hf₁_int
      exact hf_fst.add (integrable_const _)
    have hg₁_π : Integrable (fun z : E × E ↦ g₁ z.2) π := by
      have heq : (fun z : E × E ↦ g₁ z.2) = fun z ↦ L z - (f₁ z.1 + Real.log Z₀) := by
        ext z; dsimp only [L]; ring
      rw [heq]; exact hL_π.sub hf₁_π
    rw [← hπ_snd]
    exact (integrable_map_measure hg₁_m.aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hg₁_π
  have hψ₁_int : Integrable ψ₁ Q := by
    have heq : ψ₁ = fun y ↦ ‖y‖ ^ 2 / 2 - g₁ y := by ext y; dsimp only [g₁]; ring
    rw [heq]
    exact ((hQ.integrable_norm_pow 2).div_const 2).sub hg₁_int
  exact ⟨φ₁, ψ₁, hφ₁_cd, hψ₁_m, hψ₁_int, hrow₁, hcol₁⟩

private lemma exists_schroedinger_euclidean {d : ℕ} [NeZero d] {σ ε : ℝ} (hε : 0 < ε)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ : IsEuclideanSubgaussian σ Q)
    (hvol_Q : volume ≪ Q) :
    ∃ φ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧ Measurable ψ ∧ Integrable ψ Q ∧
        (∀ x, ∫ y, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂Q = 1) ∧
        (∀ y, ∫ x, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂P = 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let s : ℝ := (Real.sqrt ε)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hε)
  let T : E → E := fun x ↦ s • x
  have hT_m : Measurable T := (continuous_const_smul s).measurable
  have hP'_prob : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT_m.aemeasurable).mpr inferInstance
  have hQ'_prob : IsProbabilityMeasure (Q.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT_m.aemeasurable).mpr inferInstance
  have hP'2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) (P.map T) := by
    rw [integrable_map_measure (by fun_prop) hT_m.aemeasurable]
    have heq : ((fun x : E ↦ ‖x‖ ^ 2) ∘ T) = fun x : E ↦ s ^ 2 * ‖x‖ ^ 2 := by
      ext x; dsimp only [Function.comp_apply, T]
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
    rw [heq]; exact hP2.const_mul _
  have hvol_Q' : (volume : Measure E) ≪ Q.map T :=
    Measure.AbsolutelyContinuous.mk fun A hAm hA ↦ by
      have hQA : Q (T ⁻¹' A) = 0 := by rwa [← Measure.map_apply hT_m hAm]
      have hv_pre : (volume : Measure E) (T ⁻¹' A) = 0 := hvol_Q hQA
      have heq_pre : T ⁻¹' A = s⁻¹ • A := by
        ext x
        rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hs_pos.ne'), inv_inv]
      rw [heq_pre, Measure.addHaar_smul] at hv_pre
      have hc_pos : 0 < ENNReal.ofReal |(s⁻¹) ^ Module.finrank ℝ E| :=
        ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero _ (inv_ne_zero hs_pos.ne')))
      exact (mul_eq_zero.mp hv_pre).resolve_left hc_pos.ne'
  obtain ⟨φ₁, ψ₁, hφ₁_cd, hψ₁_m, hψ₁_int, hrow₁, hcol₁⟩ :=
    exists_unit_schroedinger_euclidean hP'2 (hQ.map_smul hs_pos) hvol_Q'
  let φ : E → ℝ := fun x ↦ ε * φ₁ (T x)
  let ψ : E → ℝ := fun y ↦ ε * ψ₁ (T y)
  have hexp_eq : ∀ x y : E,
      (⟪x, y⟫ - φ x - ψ y) / ε = ⟪T x, T y⟫ - φ₁ (T x) - ψ₁ (T y) := fun x y ↦ by
    have hs2 : s * (s * ⟪x, y⟫) = ⟪x, y⟫ / ε := by
      dsimp only [s]
      field_simp [(Real.sqrt_pos.mpr hε).ne', hε.ne']
      rw [Real.sq_sqrt hε.le]; ring
    dsimp only [φ, ψ, T]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hs2]
    field_simp [hε.ne']
  refine ⟨φ, ψ, (hφ₁_cd.comp (contDiff_id.const_smul s)).const_smul ε,
    (hψ₁_m.comp hT_m).const_mul ε,
    ((integrable_map_measure hψ₁_m.aestronglyMeasurable hT_m.aemeasurable).mp hψ₁_int).const_mul ε,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · have hm : Measurable fun z : E ↦ Real.exp (⟪T x, z⟫ - φ₁ (T x) - ψ₁ z) :=
      (((continuous_const.inner continuous_id).measurable.sub measurable_const).sub hψ₁_m).exp
    rw [show (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun y : E ↦ Real.exp (⟪T x, T y⟫ - φ₁ (T x) - ψ₁ (T y)) from
      funext fun y ↦ congr_arg Real.exp (hexp_eq x y)]
    exact (integral_map hT_m.aemeasurable hm.aestronglyMeasurable).symm.trans (hrow₁ (T x))
  · have hm : Measurable fun z : E ↦ Real.exp (⟪z, T y⟫ - φ₁ z - ψ₁ (T y)) :=
      (((continuous_id.inner continuous_const).measurable.sub
        hφ₁_cd.continuous.measurable).sub measurable_const).exp
    rw [show (fun x : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun x : E ↦ Real.exp (⟪T x, T y⟫ - φ₁ (T x) - ψ₁ (T y)) from
      funext fun x ↦ congr_arg Real.exp (hexp_eq x y)]
    exact (integral_map hT_m.aemeasurable hm.aestronglyMeasurable).symm.trans (hcol₁ (T y))

/-- **Smooth and integrable Schrödinger potentials under strongly convex target** (standard Lean
axioms): if `μ` has finite second moment and `ν = e^(-W) dvol` has `StrongConvexOn Set.univ β W`
(`0 < β`), then at every temperature `ε > 0` there exist `φ ∈ C^∞(E; ℝ)` and measurable
`ψ ∈ L¹(ν)` solving both Schrödinger marginal equations everywhere on `E`. -/
theorem exists_schroedinger_of_strongConvex_target {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : E → ℝ} {μ ν : Measure E} {β ε : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hW_sc : StrongConvexOn Set.univ β W) (hβ : 0 < β) (hε : 0 < ε)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ∃ φ ψ : E → ℝ, ContDiff ℝ ∞ φ ∧ Measurable ψ ∧ Integrable ψ ν ∧
      (∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) ∧
      (∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · refine ⟨0, 0, contDiff_const, measurable_const, integrable_zero _ _ _, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [show (fun y : E ↦ Real.exp ((⟪x, y⟫ - (0 : E → ℝ) x - (0 : E → ℝ) y) / ε)) =
          fun _ ↦ (1 : ℝ) from funext fun y ↦ by
        rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp]
      simp
    · rw [show (fun x : E ↦ Real.exp ((⟪x, y⟫ - (0 : E → ℝ) x - (0 : E → ℝ) y) / ε)) =
          fun _ ↦ (1 : ℝ) from funext fun x ↦ by
        rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp]
      simp
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  let Ed := EuclideanSpace ℝ (Fin d)
  let L : E ≃ₗᵢ[ℝ] Ed := (stdOrthonormalBasis ℝ E).repr
  have hL_m : Measurable L := L.continuous.measurable
  let μ_d : Measure Ed := μ.map L
  let ν_d : Measure Ed := ν.map L
  let W_d : Ed → ℝ := W ∘ L.symm
  have hμd_prob : IsProbabilityMeasure μ_d :=
    (Measure.isProbabilityMeasure_map_iff hL_m.aemeasurable).mpr inferInstance
  have hνd_prob : IsProbabilityMeasure ν_d :=
    (Measure.isProbabilityMeasure_map_iff hL_m.aemeasurable).mpr inferInstance
  have hW_cont : Continuous W := hW_sc.continuous_of_univ
  have hWd_sc : StrongConvexOn Set.univ β W_d := by
    rw [strongConvexOn_iff_convex] at hW_sc ⊢
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have h := hW_sc.2 (mem_univ (L.symm y₁)) (mem_univ (L.symm y₂)) ha hb hab
    have hcomb : a • L.symm y₁ + b • L.symm y₂ = L.symm (a • y₁ + b • y₂) := by
      rw [map_add, map_smul, map_smul]
    dsimp only [W_d, Function.comp_apply] at h ⊢
    rwa [hcomb, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map] at h
  have hνd_dens : ν_d = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W_d y)) := by
    refine Measure.ext fun s hs ↦ ?_
    have hmWd : Measurable fun y : Ed ↦ ENNReal.ofReal (Real.exp (-W_d y)) :=
      (Real.continuous_exp.comp (hW_cont.comp L.symm.continuous).neg).measurable.ennreal_ofReal
    rw [Measure.map_apply hL_m hs, hν, withDensity_apply _ (hL_m hs), withDensity_apply _ hs,
      ← L.measurePreserving.map_eq, setLIntegral_map hs hmWd hL_m]
    refine setLIntegral_congr_fun (hL_m hs) fun z _ ↦ ?_
    simp [W_d]
  obtain ⟨σ, hνd_sub⟩ := isEuclideanSubgaussian_of_strongConvex_withDensity hβ hWd_sc hνd_dens
  have hvol_νd : (volume : Measure Ed) ≪ ν_d := by
    rw [hνd_dens]
    exact withDensity_absolutelyContinuous'
      ((Real.continuous_exp.comp
        (hW_cont.comp L.symm.continuous).neg).measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hμ_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using (hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have hμd_sq : Integrable (fun x : Ed ↦ ‖x‖ ^ 2) μ_d := by
    rw [integrable_map_measure (by fun_prop) hL_m.aemeasurable]
    exact hμ_sq.congr (ae_of_all _ fun x ↦ by simp)
  obtain ⟨φ_d, ψ_d, hφd_cd, hψd_m, hψd_int, hrow_d, hcol_d⟩ :=
    exists_schroedinger_euclidean hε hμd_sq hνd_sub hvol_νd
  let φ : E → ℝ := φ_d ∘ L
  let ψ : E → ℝ := ψ_d ∘ L
  have hφ_cd : ContDiff ℝ ∞ φ := hφd_cd.comp L.contDiff
  have hψ_m : Measurable ψ := hψd_m.comp hL_m
  have hψ_int : Integrable ψ ν :=
    (integrable_map_measure hψd_m.aestronglyMeasurable hL_m.aemeasurable).mp hψd_int
  have hrow : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1 := fun x ↦ by
    have hm : Measurable fun z : Ed ↦ Real.exp ((⟪L x, z⟫ - φ_d (L x) - ψ_d z) / ε) :=
      ((((continuous_const.inner continuous_id).measurable.sub measurable_const).sub
        hψd_m).div_const ε).exp
    have heq : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun y : E ↦ Real.exp ((⟪L x, L y⟫ - φ_d (L x) - ψ_d (L y)) / ε) := by
      ext y; dsimp only [φ, ψ, Function.comp_apply]; rw [L.inner_map_map]
    rw [heq]
    exact (integral_map hL_m.aemeasurable hm.aestronglyMeasurable).symm.trans (hrow_d (L x))
  have hcol : ∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1 := fun y ↦ by
    have hm : Measurable fun z : Ed ↦ Real.exp ((⟪z, L y⟫ - φ_d z - ψ_d (L y)) / ε) :=
      ((((continuous_id.inner continuous_const).measurable.sub
        hφd_cd.continuous.measurable).sub measurable_const).div_const ε).exp
    have heq : (fun x : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun x : E ↦ Real.exp ((⟪L x, L y⟫ - φ_d (L x) - ψ_d (L y)) / ε) := by
      ext x; dsimp only [φ, ψ, Function.comp_apply]; rw [L.inner_map_map]
    rw [heq]
    exact (integral_map hL_m.aemeasurable hm.aestronglyMeasurable).symm.trans (hcol_d (L y))
  exact ⟨φ, ψ, hφ_cd, hψ_m, hψ_int, hrow, hcol⟩

end ExistenceProof

end MeasureTheory
