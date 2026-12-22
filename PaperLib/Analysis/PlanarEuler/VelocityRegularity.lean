/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PlanarEuler.DiskBiotSavart
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Classical $C^1$ Velocity Regularity and Vorticity Recovery on the Unit Disk

Classical $C^1$ regularity, exact incompressibility (`TauCeti.PDE.IsClassicalDivergenceFreeOn`),
exact vorticity recovery (`-planarCurl u = ω`), and joint space-time continuity of
`fderiv ℝ (diskBiotSavart (ω t)) x` for bounded locally Hölder continuous vorticities on
`diskUnit = B₁(i) ⊂ ℂ`.

## Main declarations

* `PlanarEuler.planarCurl`, `PlanarEuler.pointwiseDiv_eq_re_add_im`,
  `PlanarEuler.planarCurl_rot_mul_const`: planar curl `∇ × u = ∂₁ u₂ - ∂₂ u₁` and divergence bridge.
* `PlanarEuler.integral_inv_star_sub_ball`, `PlanarEuler.integral_directKernel_ball`: exact
  Gauss–Newton disk potential identity `∫ y in ball x₀ r, (star (x - y))⁻¹ = π * (x - x₀)`.
* `PlanarEuler.diskBiotSavartDeriv`, `PlanarEuler.hasFDerivAt_diskBiotSavart_of_holder`: explicit
  singular-integral Fréchet derivative, `div u = 0`, and `-planarCurl u = ω`.
* `PlanarEuler.continuousOn_fderiv_diskBiotSavart_time`,
  `PlanarEuler.contDiffOn_one_diskBiotSavart_of_locallyHolder`: joint space-time Jacobian
  continuity and global $C^1$ regularity on `diskUnit`.
-/

public section

noncomputable section

namespace PlanarEuler

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real ENNReal

/-! ### 1. Planar curl and divergence coordinate bridge -/

/-- Planar scalar curl `∇ × u(x) = ∂₁ u₂(x) - ∂₂ u₁(x)` of a vector field `u : ℂ → ℂ` at `x : ℂ`.
With this convention, the Biot–Savart vorticity is `-planarCurl u = ω`. -/
def planarCurl (u : ℂ → ℂ) (x : ℂ) : ℝ :=
  (fderiv ℝ u x 1).im - (fderiv ℝ u x Complex.I).re

/-- Evaluation formula for `planarCurl`. -/
lemma planarCurl_def (u : ℂ → ℂ) (x : ℂ) :
    planarCurl u x = (fderiv ℝ u x 1).im - (fderiv ℝ u x Complex.I).re := by rfl

/-- Coordinate bridge for `TauCeti.PDE.pointwiseDiv` on `ℂ`:
`div u(x) = ∂₁ u₁(x) + ∂₂ u₂(x) = (D u(x) 1).re + (D u(x) i).im`. -/
theorem pointwiseDiv_eq_re_add_im (u : ℂ → ℂ) (x : ℂ) :
    TauCeti.PDE.pointwiseDiv u x = (fderiv ℝ u x 1).re + (fderiv ℝ u x Complex.I).im := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI (fderiv ℝ u x : ℂ →ₗ[ℝ] ℂ),
    Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

@[simp, grind =] lemma planarCurl_zero (x : ℂ) : planarCurl (0 : ℂ → ℂ) x = 0 := by
  simp [planarCurl_def]

@[simp] lemma planarCurl_const (c x : ℂ) : planarCurl (fun _ : ℂ ↦ c) x = 0 := by
  simp [planarCurl_def]

/-- Additivity of `planarCurl` for differentiable vector fields. -/
theorem planarCurl_add {u v : ℂ → ℂ} {x : ℂ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    planarCurl (fun y ↦ u y + v y) x = planarCurl u x + planarCurl v x := by
  rw [planarCurl_def, planarCurl_def, planarCurl_def, fderiv_fun_add hu hv]
  simp only [FunLike.coe_add, Pi.add_apply, Complex.add_im, Complex.add_re]; ring

/-- Scalar homogeneity of `planarCurl` for differentiable vector fields. -/
theorem planarCurl_smul {u : ℂ → ℂ} {x : ℂ} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    planarCurl (fun y ↦ c • u y) x = c * planarCurl u x := by
  rw [planarCurl_def, planarCurl_def, fderiv_fun_const_smul hu c]
  simp only [FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]; ring

private def mulCLM (a : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a

private def mulConjCLM (a : ℂ) : ℂ →L[ℝ] ℂ := (mulCLM a).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private def mulConjHom : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := mulConjCLM
      map_add' := fun _ _ ↦ by ext; simp [mulConjCLM, mulCLM]
      map_smul' := fun _ _ ↦ by ext; simp [mulConjCLM, mulCLM, mul_assoc] } 1 fun a ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun _ ↦ by
      simp [mulConjCLM, mulCLM]

private lemma mulCLM_apply (a h : ℂ) : mulCLM a h = a * h := rfl

private lemma mulConjCLM_apply (a h : ℂ) : mulConjCLM a h = a * starRingEnd ℂ h := rfl

/-- The rigid-rotation vector field `x ↦ -((I / 2) * (x - x₀))` is divergence-free and satisfies
`-planarCurl u x = 1` at every point `x : ℂ`. -/
theorem planarCurl_rot_mul_const (x₀ x : ℂ) :
    TauCeti.PDE.pointwiseDiv (fun y : ℂ ↦ -((Complex.I / 2 : ℂ) * (y - x₀))) x = 0 ∧
      -planarCurl (fun y : ℂ ↦ -((Complex.I / 2 : ℂ) * (y - x₀))) x = 1 := by
  have hf : HasFDerivAt (fun y : ℂ ↦ -((Complex.I / 2 : ℂ) * (y - x₀)))
      (mulCLM (-(Complex.I / 2 : ℂ))) x :=
    ((mulCLM (-(Complex.I / 2 : ℂ))).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [mulCLM_apply])
  rw [pointwiseDiv_eq_re_add_im, planarCurl_def, hf.fderiv]
  simp only [mulCLM_apply, mul_one, neg_mul, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im]; norm_num

/-! ### 2. Radial power integrals and exact Gauss–Newton disk potential identity -/

private lemma ae_ne_restrict (s : Set ℂ) (x : ℂ) : ∀ᵐ y ∂volume.restrict s, y ≠ x := by
  rw [ae_iff]; exact measure_mono_null (t := {x}) (fun _ hy ↦ by simpa using hy) (by simp)

private lemma volume_diskUnit_lt_top : volume diskUnit < ⊤ := by
  rw [diskUnit_def]; exact Metric.isBounded_ball.measure_lt_top

private lemma norm_sub_tri (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)

private lemma rpow_norm_sub_radial_spec (x : ℂ) {A B : Set ℂ} {s : Set ℝ} {a b p C : ℝ}
    (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0) (hab : a ≤ b) (ha0 : 0 ≤ a)
    (hs_ae : s =ᵐ[volume] Set.Ioc a b) (hA_ae : A =ᵐ[volume] {z : ℂ | ‖z‖ ∈ s})
    (hpre : (fun y : ℂ ↦ x - y) ⁻¹' A = B)
    (hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (p + 1)) volume a b)
    (hC : 0 ≤ C) (hval : 2 * Real.pi * (∫ t in a..b, t ^ (p + 1)) = C) :
    IntegrableOn (fun y : ℂ ↦ ‖x - y‖ ^ p) B volume ∧ ∫ y in B, ‖x - y‖ ^ p = C := by
  have hm : Measurable (fun z : ℂ ↦ ‖z‖ ^ p) := continuous_norm.measurable.pow_const p
  have hnn : ∀ z : ℂ, 0 ≤ ‖z‖ ^ p := fun z ↦ Real.rpow_nonneg (norm_nonneg z) p
  have hlint : ∫⁻ z in A, ENNReal.ofReal (‖z‖ ^ p) = ENNReal.ofReal C := by
    have hmeas1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p + 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    have hS : s ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := Set.prod_mono hpos Subset.rfl
    have hns : MeasurableSet {z : ℂ | ‖z‖ ∈ s} := continuous_norm.measurable hs
    rw [setLIntegral_congr hA_ae, ← lintegral_indicator hns,
      ← Complex.lintegral_comp_polarCoord_symm]
    have hcongr : ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 •
        {z : ℂ | ‖z‖ ∈ s}.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ p)) (Complex.polarCoord.symm q) =
        ∫⁻ q in polarCoord.target, (s ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q ↦ ENNReal.ofReal (q.1 ^ (p + 1))) q :=
      setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ by
        have hn : ‖Complex.polarCoord.symm q‖ = q.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hq.1]
        by_cases hmem : q.1 ∈ s
        · rw [Set.indicator_of_mem (show Complex.polarCoord.symm q ∈ {z : ℂ | ‖z‖ ∈ s} by
                change ‖Complex.polarCoord.symm q‖ ∈ s; rwa [hn]),
            Set.indicator_of_mem (⟨hmem, hq.2⟩ : q ∈ s ×ˢ _), hn, smul_eq_mul,
            ← ENNReal.ofReal_mul hq.1.le, show q.1 * q.1 ^ p = q.1 ^ (1 : ℝ) * q.1 ^ p by simp,
            ← Real.rpow_add hq.1, add_comm]
        · rw [Set.indicator_of_notMem (show Complex.polarCoord.symm q ∉ {z : ℂ | ‖z‖ ∈ s} by
                change ‖Complex.polarCoord.symm q‖ ∉ s; rwa [hn]),
            Set.indicator_of_notMem (fun h : q ∈ s ×ˢ _ ↦ hmem h.1), smul_zero]
    rw [hcongr, lintegral_indicator (hs.prod measurableSet_Ioo),
      Measure.restrict_restrict (hs.prod measurableSet_Ioo), Set.inter_eq_left.mpr hS,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (p + 1)))
        (hmeas1.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
      ← two_mul]
    rw [lintegral_mul_const _ hmeas1, mul_comm, setLIntegral_congr hs_ae,
      ← ofReal_integral_eq_lintegral_ofReal hint.1 (ae_restrict_of_forall_mem measurableSet_Ioc
        fun t ht ↦ Real.rpow_nonneg (le_trans ha0 ht.1.le) _),
      ← intervalIntegral.integral_of_le hab, ← ENNReal.ofReal_mul (by positivity), hval]
  have h0 : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ p) A volume := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlint]; exact ENNReal.ofReal_lt_top⟩
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℂ) x
  have h1 := (hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft x)
    (f := fun z : ℂ ↦ ‖z‖ ^ p) (s := A)).mpr h0
  have h2 := hmp.setIntegral_preimage_emb (measurableEmbedding_subLeft x) (fun z : ℂ ↦ ‖z‖ ^ p) A
  rw [hpre] at h1 h2
  exact ⟨h1, h2.trans <| by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable, hlint,
      ENNReal.toReal_ofReal hC]⟩

private lemma rpow_norm_sub_ball_spec (x : ℂ) {R p : ℝ} (hR : 0 < R) (hp : -2 < p) :
    IntegrableOn (fun y : ℂ ↦ ‖x - y‖ ^ p) (Metric.ball x R) volume ∧
      ∫ y in Metric.ball x R, ‖x - y‖ ^ p = 2 * Real.pi * R ^ (p + 2) / (p + 2) := by
  have hp2 : 0 < p + 2 := by linarith
  refine rpow_norm_sub_radial_spec x (A := Metric.ball (0 : ℂ) R) (B := Metric.ball x R)
    (s := Set.Ioo 0 R) measurableSet_Ioo Set.Ioo_subset_Ioi_self hR.le le_rfl Ioo_ae_eq_Ioc ?_
    (by ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev])
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)) (by positivity)
    (by rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
          show p + 1 + 1 = p + 2 by ring]; ring)
  rw [ae_eq_set]
  exact ⟨measure_mono_null (t := {0}) (fun z ⟨h1, h2⟩ ↦ by
      by_contra hz; exact h2 ⟨norm_pos_iff.mpr hz, by simpa [Metric.mem_ball] using h1⟩) (by simp),
    measure_mono_null (t := ∅) (fun _ ⟨h1, h2⟩ ↦ h2 (by simpa [Metric.mem_ball] using h1.2))
      (by simp)⟩

private lemma rpow_norm_sub_ball_le {S : Set ℂ} {x : ℂ} {R p : ℝ} (hR : 0 < R) (hp : -2 < p)
    (hS : S ⊆ Metric.ball x R) :
    ∫ y in S, ‖x - y‖ ^ p ≤ 2 * Real.pi * R ^ (p + 2) / (p + 2) :=
  (setIntegral_mono_set (rpow_norm_sub_ball_spec x hR hp).1
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hS.eventuallySubset).trans_eq
    (rpow_norm_sub_ball_spec x hR hp).2

private lemma circle_integral_inv_star {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hne : ρ ≠ ‖x‖) :
    ∫ φ in (-Real.pi)..Real.pi,
      (starRingEnd ℂ x - (ρ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))))⁻¹ =
        if ρ < ‖x‖ then (2 * Real.pi : ℂ) / starRingEnd ℂ x else 0 := by
  have hexp0 : ∀ (m : ℤ), m ≠ 0 →
      ∫ φ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ)) = 0 := fun m hm ↦ by
    rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero),
      show (m : ℂ) * Complex.I * (Real.pi : ℂ) =
        (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      sub_self, zero_div]
  have hexp1 : ∀ (m : ℤ) (φ : ℝ), ‖Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ))‖ = 1 :=
    fun m φ ↦ by
      rw [show (m : ℂ) * Complex.I * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hgeom : ∀ {q : ℂ} {s : ℤ} {g : ℝ → ℂ}, ‖q‖ < 1 → (s = 1 ∨ s = -1) →
      (∀ φ : ℝ, Complex.exp ((if s = 1 then (1 : ℂ) else 0) * Complex.I * (φ : ℂ)) *
        (1 - q * Complex.exp ((s : ℂ) * Complex.I * (φ : ℂ)))⁻¹ = g φ) →
      ∫ φ in (-Real.pi)..Real.pi, g φ = if s = 1 then 0 else (2 * Real.pi : ℂ) := by
    intro q s g hq hs hval
    let k : ℕ → ℤ := fun n ↦ if s = 1 then (n + 1 : ℤ) else -(n : ℤ)
    let F : ℕ → ℝ → ℂ := fun n φ ↦ q ^ n * Complex.exp ((k n : ℂ) * Complex.I * (φ : ℂ))
    have hF_int : HasSum (fun n ↦ ∫ φ in (-Real.pi)..Real.pi, F n φ)
        (∫ φ in (-Real.pi)..Real.pi, g φ) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ ‖q‖ ^ n)
        (fun n ↦ Continuous.aestronglyMeasurable (by fun_prop))
        (fun n ↦ ae_of_all _ fun φ _ ↦ by simp [F, hexp1])
        (ae_of_all _ fun _ _ ↦ summable_geometric_of_lt_one (norm_nonneg q) hq)
        intervalIntegrable_const (ae_of_all _ fun φ _ ↦ by
          have hr : ‖q * Complex.exp ((s : ℂ) * Complex.I * (φ : ℂ))‖ < 1 := by
            rw [norm_mul, hexp1, mul_one]; exact hq
          have hmul := (hasSum_geometric_of_norm_lt_one hr).mul_left
            (Complex.exp ((if s = 1 then (1 : ℂ) else 0) * Complex.I * (φ : ℂ)))
          have hfun : (fun n ↦ Complex.exp ((if s = 1 then (1 : ℂ) else 0) * Complex.I * (φ : ℂ)) *
              (q * Complex.exp ((s : ℂ) * Complex.I * (φ : ℂ))) ^ n) = fun n ↦ F n φ := by
            ext n; simp only [F, mul_pow, ← exp_natCast_mul]
            rw [show Complex.exp ((if s = 1 then (1 : ℂ) else 0) * Complex.I * (φ : ℂ)) *
                (q ^ n * Complex.exp ((n : ℂ) * ((s : ℂ) * Complex.I * (φ : ℂ)))) =
                q ^ n * (Complex.exp ((if s = 1 then (1 : ℂ) else 0) * Complex.I * (φ : ℂ)) *
                  Complex.exp ((n : ℂ) * ((s : ℂ) * Complex.I * (φ : ℂ)))) by ring,
              ← Complex.exp_add]
            congr 2; rcases hs with rfl | rfl <;> simp [k] <;> ring
          rwa [hfun, hval φ] at hmul)
    rcases hs with rfl | rfl
    · simp only [↓reduceIte]
      have hz : ∀ n, ∫ φ in (-Real.pi)..Real.pi, F n φ = 0 := fun n ↦ by
        simp only [F, k, ↓reduceIte, intervalIntegral.integral_const_mul]
        rw [hexp0 (n + 1 : ℤ) (by omega), mul_zero]
      simp_rw [hz] at hF_int; exact hF_int.unique hasSum_zero
    · have hterm : ∀ n, ∫ φ in (-Real.pi)..Real.pi, F n φ =
          if n = 0 then (2 * Real.pi : ℂ) else 0 := fun n ↦ by
        cases n with
        | zero =>
          simp only [F, k, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, pow_zero, Nat.cast_zero,
            neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
            Complex.real_smul, mul_one]
          rw [show (Real.pi - -Real.pi : ℝ) = 2 * Real.pi by ring]; push_cast; rfl
        | succ m =>
          simp only [F, k, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Nat.succ_ne_zero,
            intervalIntegral.integral_const_mul]
          rw [hexp0 (-(↑(m + 1) : ℤ)) (by omega), mul_zero]
      simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
      simp_rw [hterm] at hF_int; exact hF_int.unique (hasSum_ite_eq 0 _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hxne : x ≠ 0 := fun h ↦ by simp [h] at hlt; linarith
    have hcx : starRingEnd ℂ x ≠ 0 := (map_ne_zero _).mpr hxne
    have hq : ‖(ρ : ℂ) / starRingEnd ℂ x‖ < 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        div_lt_one (norm_pos_iff.mpr hxne)]; exact hlt
    have h := hgeom (q := (ρ : ℂ) / starRingEnd ℂ x) (s := -1)
      (g := fun φ ↦ (1 - (ρ : ℂ) / starRingEnd ℂ x * Complex.exp (-(Complex.I * (φ : ℂ))))⁻¹)
      hq (Or.inr rfl) fun _ ↦ by simp [neg_mul]
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at h
    rw [show (fun φ : ℝ ↦ (starRingEnd ℂ x - (ρ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))))⁻¹) =
        fun φ : ℝ ↦ (starRingEnd ℂ x)⁻¹ *
          (1 - (ρ : ℂ) / starRingEnd ℂ x * Complex.exp (-(Complex.I * (φ : ℂ))))⁻¹ by
      ext φ; rw [← mul_inv, mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ hcx],
      intervalIntegral.integral_const_mul, h, div_eq_mul_inv, mul_comm]
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hq : ‖starRingEnd ℂ x / (ρ : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
      exact hgt
    have h := hgeom (q := starRingEnd ℂ x / (ρ : ℂ)) (s := 1)
      (g := fun φ ↦ Complex.exp (Complex.I * (φ : ℂ)) *
        (1 - starRingEnd ℂ x / (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))⁻¹)
      hq (Or.inl rfl) fun _ ↦ by simp
    simp only [↓reduceIte] at h
    rw [show (fun φ : ℝ ↦ (starRingEnd ℂ x - (ρ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))))⁻¹) =
        fun φ : ℝ ↦ -(ρ : ℂ)⁻¹ * (Complex.exp (Complex.I * (φ : ℂ)) *
          (1 - starRingEnd ℂ x / (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))⁻¹) by
      ext φ
      have hden : starRingEnd ℂ x - (ρ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) =
          -(ρ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
            (1 - starRingEnd ℂ x / (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
        rw [mul_sub, mul_one, neg_mul, neg_mul, sub_neg_eq_add,
          show (ρ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
              (starRingEnd ℂ x / (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
            ((ρ : ℂ) * (starRingEnd ℂ x / (ρ : ℂ))) *
              (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) by ring,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ.ne'), ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero, mul_one]; ring
      rw [hden, mul_inv, mul_inv, Complex.exp_neg, inv_inv]; ring,
      intervalIntegral.integral_const_mul, h, mul_zero]

private lemma integrableOn_inv_star_sub_ball (x x₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℂ ↦ (starRingEnd ℂ (x - y))⁻¹) (Metric.ball x₀ r) volume := by
  have hsub : Metric.ball x₀ r ⊆ Metric.ball x (‖x - x₀‖ + r) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; linarith [norm_sub_tri y x₀ x, norm_sub_rev x x₀]
  refine ((rpow_norm_sub_ball_spec x (by positivity : (0 : ℝ) < ‖x - x₀‖ + r)
      (p := -1) (by norm_num)).1.mono_set hsub).mono'
    (show Measurable (fun y : ℂ ↦ (starRingEnd ℂ (x - y))⁻¹) by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by rw [norm_inv, Complex.norm_conj, Real.rpow_neg_one])

/-- **Exact Gauss–Newton disk potential identity**: for any `x₀ : ℂ`, `0 < r`, and
`x ∈ Metric.ball x₀ r`,
`∫ y in Metric.ball x₀ r, (starRingEnd ℂ (x - y))⁻¹ = (Real.pi : ℂ) * (x - x₀)`. -/
theorem integral_inv_star_sub_ball (x₀ : ℂ) {r : ℝ} (hr : 0 < r)
    {x : ℂ} (hx : x ∈ Metric.ball x₀ r) :
    ∫ y in Metric.ball x₀ r, (starRingEnd ℂ (x - y))⁻¹ = (Real.pi : ℂ) * (x - x₀) := by
  set z := x - x₀
  have hz : ‖z‖ < r := by simpa [z, Metric.mem_ball, dist_eq_norm] using hx
  have hstar : ∀ p : ℝ × ℝ, starRingEnd ℂ (z - Complex.polarCoord.symm p) =
      starRingEnd ℂ z - (p.1 : ℂ) * Complex.exp (-(Complex.I * (p.2 : ℂ))) := fun p ↦ by
    rw [map_sub, Complex.polarCoord_symm_apply, map_mul, Complex.conj_ofReal, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      show -(Complex.I * (p.2 : ℂ)) = ((-p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  have htr : ∫ y in Metric.ball x₀ r, (starRingEnd ℂ (x - y))⁻¹ =
      ∫ w in Metric.ball (0 : ℂ) r, (starRingEnd ℂ (z - w))⁻¹ := by
    have hchg := (measurePreserving_add_right (volume : Measure ℂ) x₀).setIntegral_preimage_emb
      (measurableEmbedding_addRight x₀) (fun y : ℂ ↦ (starRingEnd ℂ (x - y))⁻¹) (Metric.ball x₀ r)
    rw [show (fun w : ℂ ↦ w + x₀) ⁻¹' Metric.ball x₀ r = Metric.ball (0 : ℂ) r by
      ext w; simp [Metric.mem_ball, dist_eq_norm]] at hchg
    rw [← hchg]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ ↦ by
      simp only [z, show x - (w + x₀) = x - x₀ - w by ring]
  rw [htr, ← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  set S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hS : S ⊆ polarCoord.target := Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl
  have hint := (integrableOn_inv_star_sub_ball z 0 hr).integrable_indicator
    Metric.isOpen_ball.measurableSet
  have hcongr : ∫ p in polarCoord.target,
      p.1 • (Metric.ball (0 : ℂ) r).indicator (fun w : ℂ ↦ (starRingEnd ℂ (z - w))⁻¹)
        (Complex.polarCoord.symm p) =
      ∫ p in S, (p.1 : ℂ) *
        (starRingEnd ℂ z - (p.1 : ℂ) * Complex.exp (-(Complex.I * (p.2 : ℂ))))⁻¹ := by
    rw [← Set.inter_eq_left.mpr hS, ← Measure.restrict_restrict hSm, ← integral_indicator hSm]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    by_cases hmem : p.1 < r
    · rw [Set.indicator_of_mem (show Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r by
            rw [Metric.mem_ball, dist_zero_right, hn]; exact hmem),
        Set.indicator_of_mem (show p ∈ S from ⟨⟨hp.1, hmem⟩, hp.2⟩), Complex.real_smul, hstar]
    · rw [Set.indicator_of_notMem (show Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) r by
            rw [Metric.mem_ball, dist_zero_right, hn]; exact hmem),
        Set.indicator_of_notMem (fun h : p ∈ S ↦ hmem h.1.2), smul_zero]
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) *
        (starRingEnd ℂ z - (p.1 : ℂ) * Complex.exp (-(Complex.I * (p.2 : ℂ))))⁻¹)
      ((volume.restrict (Set.Ioo (0 : ℝ) r)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ⟨(show Measurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (starRingEnd ℂ z - (p.1 : ℂ) *
      Complex.exp (-(Complex.I * (p.2 : ℂ))))⁻¹) by fun_prop).aestronglyMeasurable, ?_⟩
    let G : ℂ → ℝ≥0∞ := fun w ↦
      ‖(Metric.ball (0 : ℂ) r).indicator (fun w : ℂ ↦ (starRingEnd ℂ (z - w))⁻¹) w‖ₑ
    have heq : ∫⁻ p in S,
        ‖(p.1 : ℂ) * (starRingEnd ℂ z - (p.1 : ℂ) * Complex.exp (-(Complex.I * (p.2 : ℂ))))⁻¹‖ₑ =
        ∫⁻ p in S, ENNReal.ofReal p.1 • G (Complex.polarCoord.symm p) :=
      setLIntegral_congr_fun hSm fun p hp ↦ by
        have hb : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
          exact hp.1.2
        simp only [G, Set.indicator_of_mem hb]
        rw [hstar, ← Complex.real_smul, eNorm_smul, Real.eNorm_eq_ofReal hp.1.1.le, smul_eq_mul]
    exact lt_of_le_of_lt ((heq.le.trans (lintegral_mono_set hS)).trans_eq
      (Complex.lintegral_comp_polarCoord_symm G)) hint.2
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod_int]
  have hae_ne : ∀ᵐ ρ ∂volume, ρ ≠ ‖z‖ := by
    rw [ae_iff]; exact measure_mono_null (t := {‖z‖}) (fun _ h ↦ by simpa using h) (by simp)
  have hinner : ∫ ρ in Set.Ioo (0 : ℝ) r,
      ∫ φ in Set.Ioo (-Real.pi) Real.pi, (ρ : ℂ) *
        (starRingEnd ℂ z - (ρ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))))⁻¹ =
      ∫ ρ in Set.Ioo (0 : ℝ) r, (Set.Ioo (0 : ℝ) ‖z‖).indicator
        (fun ρ : ℝ ↦ (ρ : ℂ) * ((2 * Real.pi : ℂ) / starRingEnd ℂ z)) ρ := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hae_ne] with ρ hne hρ
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      circle_integral_inv_star hρ.1 hne]
    by_cases hlt : ρ < ‖z‖
    · simp only [hlt, ↓reduceIte]
      exact (Set.indicator_of_mem (⟨hρ.1, hlt⟩ : ρ ∈ Set.Ioo (0 : ℝ) ‖z‖)
        (fun ρ : ℝ ↦ (ρ : ℂ) * ((2 * Real.pi : ℂ) / starRingEnd ℂ z))).symm
    · simp only [hlt, ↓reduceIte, mul_zero]
      exact (Set.indicator_of_notMem (show ρ ∉ Set.Ioo (0 : ℝ) ‖z‖ from fun h ↦ hlt h.2)
        (fun ρ : ℝ ↦ (ρ : ℂ) * ((2 * Real.pi : ℂ) / starRingEnd ℂ z))).symm
  rw [hinner, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hz.le)]
  by_cases hz0 : z = 0
  · simp [hz0]
  · rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (norm_nonneg z),
      intervalIntegral.integral_ofReal, integral_id, zero_pow two_ne_zero, sub_zero,
      Complex.ofReal_div, Complex.ofReal_ofNat, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj z]
    field_simp [(map_ne_zero _).mpr hz0]

/-- Scaled disk potential integral: for `x ∈ Metric.ball x₀ r`,
`∫ y in Metric.ball x₀ r, -((I / (2π)) * (star (x - y))⁻¹) = -((I / 2) * (x - x₀))`. -/
theorem integral_directKernel_ball (x₀ : ℂ) {r : ℝ} (hr : 0 < r)
    {x : ℂ} (hx : x ∈ Metric.ball x₀ r) :
    ∫ y in Metric.ball x₀ r, -((Complex.I / (2 * Real.pi : ℂ)) * (starRingEnd ℂ (x - y))⁻¹) =
      -((Complex.I / 2 : ℂ) * (x - x₀)) := by
  simp_rw [← neg_mul]; rw [integral_const_mul, integral_inv_star_sub_ball x₀ hr hx]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-! ### 3. Explicit singular-integral derivative, `HasFDerivAt`, divergence, and curl -/

private def directKernel (x y : ℂ) : ℂ :=
  -((Complex.I / (2 * Real.pi : ℂ)) * (starRingEnd ℂ (x - y))⁻¹)

private def reflKernel (x y : ℂ) : ℂ :=
  (Complex.I / (2 * Real.pi : ℂ)) *
    ((y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1))

private def directDerivCoeff (x y : ℂ) : ℂ :=
  (Complex.I / (2 * Real.pi : ℂ)) * ((starRingEnd ℂ (x - y)) ^ 2)⁻¹

private def reflDerivCoeff (x y : ℂ) : ℂ :=
  -((Complex.I / (2 * Real.pi : ℂ)) *
    ((y - Complex.I) ^ 2 / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) ^ 2))

private lemma norm_I_div_two_pi : ‖Complex.I / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, one_div]

private lemma norm_directKernel_eq (x y : ℂ) :
    ‖directKernel x y‖ = (2 * Real.pi)⁻¹ * ‖x - y‖⁻¹ := by
  rw [directKernel, norm_neg, norm_mul, norm_I_div_two_pi, norm_inv, Complex.norm_conj]

private lemma norm_holder_mul_directDeriv_le {a H α : ℝ} {x y : ℂ} (hne : y ≠ x)
    (ha : |a| ≤ H * ‖y - x‖ ^ α) :
    ‖(a : ℂ) * directDerivCoeff x y‖ ≤ H * (2 * Real.pi)⁻¹ * ‖x - y‖ ^ (α - 2) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, directDerivCoeff, norm_mul, norm_I_div_two_pi,
    norm_inv, norm_pow, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq <| by
    rw [norm_sub_rev y x, Real.rpow_sub hpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_eq_mul_inv]; ring

/-- Explicit singular-integral Fréchet derivative of `diskBiotSavart ω` at `x ∈ Metric.ball x₀ r`,
splitting the direct kernel across the fixed interior ball `Metric.ball x₀ r`. -/
def diskBiotSavartDeriv (ω : ℂ → ℝ) (x₀ : ℂ) (r : ℝ) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (-((ω x : ℂ) * (Complex.I / 2 : ℂ))) +
    (ContinuousLinearMap.mul ℝ ℂ
      ((∫ y in diskUnit, (ω y : ℂ) * reflDerivCoeff x y) +
        (∫ y in diskUnit \ Metric.ball x₀ r, (ω y : ℂ) * directDerivCoeff x y) +
        (∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * directDerivCoeff x y))).comp
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Evaluation formula for `diskBiotSavartDeriv`. -/
lemma diskBiotSavartDeriv_apply (ω : ℂ → ℝ) (x₀ : ℂ) (r : ℝ) (x h : ℂ) :
    diskBiotSavartDeriv ω x₀ r x h =
      -((ω x : ℂ) * (Complex.I / 2 : ℂ)) * h +
        ((∫ y in diskUnit, (ω y : ℂ) *
            (-((Complex.I / (2 * Real.pi : ℂ)) *
              ((y - Complex.I) ^ 2 /
                ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) ^ 2)))) +
          (∫ y in diskUnit \ Metric.ball x₀ r, (ω y : ℂ) *
            ((Complex.I / (2 * Real.pi : ℂ)) * ((starRingEnd ℂ (x - y)) ^ 2)⁻¹)) +
          (∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) *
            ((Complex.I / (2 * Real.pi : ℂ)) * ((starRingEnd ℂ (x - y)) ^ 2)⁻¹))) *
          starRingEnd ℂ h := by rfl

private lemma diskBiotSavartDeriv_eq (ω : ℂ → ℝ) (x₀ : ℂ) (r : ℝ) (x : ℂ) :
    diskBiotSavartDeriv ω x₀ r x =
      mulCLM (-((ω x : ℂ) * (Complex.I / 2 : ℂ))) +
        mulConjCLM ((∫ y in diskUnit, (ω y : ℂ) * reflDerivCoeff x y) +
          (∫ y in diskUnit \ Metric.ball x₀ r, (ω y : ℂ) * directDerivCoeff x y) +
          (∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * directDerivCoeff x y)) := rfl

private lemma norm_kelvinDenom_ge {x₀ x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall x₀ (2 * r) ⊆ diskUnit)
    (hx : x ∈ Metric.closedBall x₀ r) (hy : y ∈ diskUnitClosed) :
    r ≤ ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ := by
  have hlt : ‖x₀ - Complex.I‖ + 2 * r < 1 := by
    by_cases h0 : x₀ = Complex.I
    · subst h0; simpa [mem_diskUnit_iff, abs_of_pos hr] using hsub
        (show Complex.I + (2 * r : ℝ) ∈ Metric.closedBall Complex.I (2 * r) by
          simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr])
    · have hp : 0 < ‖x₀ - Complex.I‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
      have hw : x₀ + (2 * r / ‖x₀ - Complex.I‖) • (x₀ - Complex.I) ∈ diskUnit := hsub <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
      have hwn : ‖x₀ + (2 * r / ‖x₀ - Complex.I‖) • (x₀ - Complex.I) - Complex.I‖ =
          ‖x₀ - Complex.I‖ + 2 * r := by
        rw [show x₀ + (2 * r / ‖x₀ - Complex.I‖) • (x₀ - Complex.I) - Complex.I =
            (1 + 2 * r / ‖x₀ - Complex.I‖) • (x₀ - Complex.I) by rw [add_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
          div_mul_cancel₀ _ hp.ne']
      linarith [mem_diskUnit_iff.mp hw]
  have hx1 : ‖x - Complex.I‖ ≤ 1 - r := by
    linarith [norm_sub_tri x x₀ Complex.I,
      show ‖x - x₀‖ ≤ r by simpa [Metric.mem_closedBall, dist_eq_norm] using hx]
  have h1 : (1 : ℝ) ≤ ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I)‖ +
      ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ := by
    simpa [sub_sub_cancel] using norm_sub_le ((y - Complex.I) * starRingEnd ℂ (x - Complex.I))
      ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1)
  have hprod : ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I)‖ ≤ ‖x - Complex.I‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_diskUnitClosed_iff.mp hy)
  linarith

private lemma norm_reflDerivCoeff_le {x₀ x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall x₀ (2 * r) ⊆ diskUnit)
    (hx : x ∈ Metric.closedBall x₀ r) (hy : y ∈ diskUnit) :
    ‖reflDerivCoeff x y‖ ≤ (2 * Real.pi)⁻¹ * (r ^ 2)⁻¹ := by
  have hden := norm_kelvinDenom_ge hr hsub hx (diskUnit_subset_diskUnitClosed hy)
  rw [reflDerivCoeff, norm_neg, norm_mul, norm_I_div_two_pi, norm_div, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (by
    rw [inv_eq_one_div]
    exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) (mem_diskUnit_iff.mp hy).le)
      (pow_pos hr 2) (pow_le_pow_left₀ hr.le hden 2)) (by positivity)

private lemma norm_directDerivCoeff_le {x y : ℂ} {d : ℝ} (hd : 0 < d) (hge : d ≤ ‖x - y‖) :
    ‖directDerivCoeff x y‖ ≤ (2 * Real.pi)⁻¹ * (d ^ 2)⁻¹ := by
  rw [directDerivCoeff, norm_mul, norm_I_div_two_pi, norm_inv, norm_pow, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hd 2) (pow_le_pow_left₀ hd.le hge 2))
    (by positivity)

private lemma hasFDerivAt_smooth_kernel_integral {S U : Set ℂ} {K K' : ℂ → ℂ → ℂ} {ω : ℂ → ℝ}
    {M B₁ B₂ : ℝ} {x : ℂ} (hSm : MeasurableSet S) (hvol : volume S < ⊤) (hU : U ∈ 𝓝 x)
    (hM : 0 ≤ M) (hxU : x ∈ U) (hωm : Measurable ω) (hωb : ∀ y ∈ S, |ω y| ≤ M)
    (hKm : ∀ z, Measurable (fun y ↦ K z y)) (hK'm : Measurable (fun y ↦ K' x y))
    (hKb : ∀ y ∈ S, ‖K x y‖ ≤ B₁) (hK'b : ∀ y ∈ S, ∀ z ∈ U, ‖K' z y‖ ≤ B₂)
    (hdiff : ∀ y ∈ S, ∀ z ∈ U, HasFDerivAt (fun w ↦ K w y) (mulConjCLM (K' z y)) z) :
    HasFDerivAt (fun z ↦ ∫ y in S, (ω y : ℂ) * K z y)
      (mulConjCLM (∫ y in S, (ω y : ℂ) * K' x y)) x := by
  have hωmc := Complex.continuous_ofReal.measurable.comp hωm
  have hbd : ∀ {F : ℂ → ℂ} {B : ℝ}, Measurable F → (∀ y ∈ S, ‖F y‖ ≤ B) →
      IntegrableOn (fun y ↦ (ω y : ℂ) * F y) S volume := fun {F B} hFm hFb ↦
    (integrableOn_const (C := M * B) hvol.ne).mono' (hωmc.mul hFm).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hSm] with y hy
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hωb y hy) (hFb y hy) (norm_nonneg _) hM)
  have hint_dc := hbd hK'm (fun y hy ↦ hK'b y hy x hxU)
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict S)
    (F := fun z y ↦ (ω y : ℂ) * K z y) (F' := fun z y ↦ mulConjCLM ((ω y : ℂ) * K' z y))
    (bound := fun _ ↦ M * B₂) hU
    (Eventually.of_forall fun z ↦ (hωmc.mul (hKm z)).aestronglyMeasurable)
    (hbd (hKm x) hKb) (mulConjHom.continuous.measurable.comp (hωmc.mul hK'm)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hSm] with y hy z hz
        refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun _ ↦ by
          rw [mulConjCLM_apply, norm_mul, Complex.norm_conj]).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hωb y hy) (hK'b y hy z hz) (norm_nonneg _) hM)
    (integrableOn_const hvol.ne)
    (by filter_upwards [ae_restrict_mem hSm] with y hy z hz
        exact (((mulCLM (ω y : ℂ)).hasFDerivAt.comp z (hdiff y hy z hz)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp [mulCLM_apply])).congr_fderiv
          (by ext h; simp [mulCLM_apply, mulConjCLM_apply, mul_assoc]))
  rwa [show (∫ y in S, mulConjCLM ((ω y : ℂ) * K' x y)) =
      mulConjCLM (∫ y in S, (ω y : ℂ) * K' x y) from mulConjHom.integral_comp_comm hint_dc] at hder

private lemma integrableOn_holder_directDeriv {ω : ℂ → ℝ} {x₀ x : ℂ} {r α H : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hωm : Measurable ω) (hx : x ∈ Metric.ball x₀ r)
    (hhold : ∀ y ∈ Metric.ball x₀ r, |ω y - ω x| ≤ H * ‖y - x‖ ^ α) :
    IntegrableOn (fun y ↦ ((ω y - ω x : ℝ) : ℂ) * directDerivCoeff x y)
      (Metric.ball x₀ r) volume := by
  have hsub : Metric.ball x₀ r ⊆ Metric.ball x (2 * r) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢; linarith [norm_sub_tri y x₀ x, norm_sub_rev x x₀]
  refine (((rpow_norm_sub_ball_spec x (by linarith : 0 < 2 * r) (p := α - 2)
      (by linarith)).1.mono_set hsub).const_mul (H * (2 * Real.pi)⁻¹)).mono'
    (show Measurable (fun y ↦ ((ω y - ω x : ℝ) : ℂ) * directDerivCoeff x y) by
      unfold directDerivCoeff; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
    ae_ne_restrict (Metric.ball x₀ r) x] with y hy hne
  exact norm_holder_mul_directDeriv_le hne (hhold y hy)

private lemma hasFDerivAt_ball_holder_part {ω : ℂ → ℝ} {x₀ x : ℂ} {r α H : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hH : 0 ≤ H) (hωm : Measurable ω) (hx : x ∈ Metric.ball x₀ r)
    (hhold : ∀ y ∈ Metric.ball x₀ r, |ω y - ω x| ≤ H * ‖y - x‖ ^ α) :
    HasFDerivAt (fun z ↦ ∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * directKernel z y)
      (mulConjCLM (∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * directDerivCoeff x y)) x := by
  set β : ℝ := min α (1 / 2)
  have hβ_pos : 0 < β := lt_min hα (by norm_num)
  have hβ_lt_one : β < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1β : 0 < 1 - β := by linarith
  set H' : ℝ := H * (2 * r) ^ (α - β)
  have hH' : 0 ≤ H' := by positivity
  have hB_sub : Metric.ball x₀ r ⊆ Metric.ball x (2 * r) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢; linarith [norm_sub_tri y x₀ x, norm_sub_rev x x₀]
  have hhold' : ∀ y ∈ Metric.ball x₀ r, |ω y - ω x| ≤ H' * ‖y - x‖ ^ β := fun y hy ↦ by
    have hlt : ‖y - x‖ ≤ 2 * r :=
      (by simpa [Metric.mem_ball, dist_eq_norm] using hB_sub hy : ‖y - x‖ < 2 * r).le
    have hpow : ‖y - x‖ ^ α ≤ (2 * r) ^ (α - β) * ‖y - x‖ ^ β := by
      rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα.ne', Real.zero_rpow hβ_pos.ne', mul_zero]
      · conv_lhs => rw [show α = (α - β) + β by ring]
        rw [Real.rpow_add hpos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le hlt (sub_nonneg.mpr (min_le_left _ _)))
          (Real.rpow_nonneg hpos.le _)
    exact ((hhold y hy).trans (mul_le_mul_of_nonneg_left hpow hH)).trans_eq (by ring)
  have hint_z : ∀ z : ℂ, IntegrableOn (fun y ↦ ((ω y - ω x : ℝ) : ℂ) * directKernel z y)
      (Metric.ball x₀ r) volume := fun z ↦
    ((integrableOn_inv_star_sub_ball z x₀ hr).norm.const_mul
        (H' * (2 * r) ^ β * (2 * Real.pi)⁻¹)).mono'
      (show Measurable (fun y ↦ ((ω y - ω x : ℝ) : ℂ) * directKernel z y) by
        unfold directKernel; fun_prop).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
          have h1 : |ω y - ω x| ≤ H' * (2 * r) ^ β :=
            (hhold' y hy).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hB_sub hy : ‖y - x‖ < 2 * r).le
              hβ_pos.le) hH')
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_directKernel_eq,
            ← Complex.norm_conj, ← norm_inv]
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring))
  have hint_dc := integrableOn_holder_directDeriv hr hα hωm hx hhold
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  set C : ℝ := (5 + β⁻¹ + 1 / (1 - β)) * H' * (2 : ℝ) ^ β
  have hlim : Tendsto (fun h : ℂ ↦ C * ‖h‖ ^ β) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hβ_pos.ne'] using
      (((continuous_norm.rpow_const fun _ ↦ Or.inr hβ_pos.le).const_mul C).continuousAt
        (x := (0 : ℂ))).tendsto
  have hrad : ∀ᶠ h : ℂ in 𝓝 (0 : ℂ), ‖h‖ < r / 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < r / 2))]
      with h hh; simpa [Metric.mem_ball] using hh
  filter_upwards [hlim.eventually (ge_mem_nhds hc), hrad] with h hCh hhr
  by_cases hh0 : h = 0
  · simp [hh0]
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  let ev : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ h
  have hev : ∀ z : ℂ, (ev.comp mulConjHom) z = mulConjCLM z h := fun _ ↦ rfl
  have hmul_eq : mulConjCLM (∫ y in Metric.ball x₀ r,
        ((ω y - ω x : ℝ) : ℂ) * directDerivCoeff x y) h =
      ∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * mulConjCLM (directDerivCoeff x y) h := by
    simpa only [hev, mulConjCLM_apply, mul_assoc] using
      ((ev.comp mulConjHom).integral_comp_comm hint_dc).symm
  have hint_lin : IntegrableOn (fun y ↦
        ((ω y - ω x : ℝ) : ℂ) * mulConjCLM (directDerivCoeff x y) h) (Metric.ball x₀ r) volume :=
    ((ev.comp mulConjHom).integrable_comp hint_dc).congr
      (ae_of_all _ fun y ↦ by simp only [hev, mulConjCLM_apply, mul_assoc])
  let Rfun : ℂ → ℂ := fun y ↦ ((ω y - ω x : ℝ) : ℂ) *
    (directKernel (x + h) y - directKernel x y - mulConjCLM (directDerivCoeff x y) h)
  have hint_sub : IntegrableOn (fun y ↦ ((ω y - ω x : ℝ) : ℂ) * directKernel (x + h) y -
      ((ω y - ω x : ℝ) : ℂ) * directKernel x y) (Metric.ball x₀ r) volume :=
    (hint_z (x + h)).sub (hint_z x)
  have hint_R : IntegrableOn Rfun (Metric.ball x₀ r) volume :=
    (hint_sub.sub hint_lin).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply, Rfun]; ring) Metric.isOpen_ball.measurableSet
  set B₁ := Metric.ball x₀ r ∩ Metric.ball x (2 * ‖h‖)
  set B₂ := Metric.ball x₀ r \ Metric.ball x (2 * ‖h‖)
  have hrem_eq : (∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * directKernel (x + h) y) -
      (∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * directKernel x y) -
      mulConjCLM (∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * directDerivCoeff x y) h =
      (∫ y in B₁, Rfun y) + (∫ y in B₂, Rfun y) := by
    rw [hmul_eq, ← integral_sub (hint_z (x + h)) (hint_z x), ← integral_sub hint_sub hint_lin,
      show ∫ y in Metric.ball x₀ r, _ = ∫ y in Metric.ball x₀ r, Rfun y from
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ ↦ by simp only [Rfun]; ring]
    conv_lhs => rw [← Set.inter_union_sdiff (Metric.ball x₀ r) (Metric.ball x (2 * ‖h‖))]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
      (hint_R.mono_set Set.inter_subset_left) (hint_R.mono_set Set.sdiff_subset)
  have hnear : ‖∫ y in B₁, Rfun y‖ ≤ (5 + β⁻¹) * H' * (2 * ‖h‖) ^ β * ‖h‖ := by
    have hsub1 : B₁ ⊆ Metric.ball (x + h) (3 * ‖h‖) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hyx : ‖y - x‖ < 2 * ‖h‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
      linarith [show ‖y - (x + h)‖ ≤ ‖y - x‖ + ‖h‖ by
        simpa only [sub_add_eq_sub_sub] using norm_sub_le (y - x) h]
    have hsub2 : B₁ ⊆ Metric.ball x (2 * ‖h‖) := Set.inter_subset_right
    set c₁ := H' * (2 * ‖h‖) ^ β * (2 * Real.pi)⁻¹
    have hi1 := ((rpow_norm_sub_ball_spec (x + h) (by positivity : 0 < 3 * ‖h‖) (p := -1)
      (by norm_num)).1.mono_set hsub1).const_mul c₁
    have hi2 := ((rpow_norm_sub_ball_spec x (by positivity : 0 < 2 * ‖h‖) (p := -1)
      (by norm_num)).1.mono_set hsub2).const_mul c₁
    have hi3 := ((rpow_norm_sub_ball_spec x (by positivity : 0 < 2 * ‖h‖) (p := β - 2)
      (by linarith)).1.mono_set hsub2).const_mul (H' * (2 * Real.pi)⁻¹ * ‖h‖)
    have hi12 : IntegrableOn (fun y ↦ c₁ * ‖x + h - y‖ ^ (-1 : ℝ) + c₁ * ‖x - y‖ ^ (-1 : ℝ))
        B₁ volume := hi1.add hi2
    have hle : ∫ y in B₁, ‖Rfun y‖ ≤ ∫ y in B₁, (c₁ * ‖x + h - y‖ ^ (-1 : ℝ) +
        c₁ * ‖x - y‖ ^ (-1 : ℝ) + H' * (2 * Real.pi)⁻¹ * ‖h‖ * ‖x - y‖ ^ (β - 2)) := by
      refine integral_mono_ae (hint_R.mono_set Set.inter_subset_left).norm (hi12.add hi3) ?_
      filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.inter
        Metric.isOpen_ball.measurableSet), ae_ne_restrict B₁ x] with y hy hne
      have hωyδ : |ω y - ω x| ≤ H' * (2 * ‖h‖) ^ β :=
        (hhold' y hy.1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
          (by simpa [Metric.mem_ball, dist_eq_norm] using hy.2 : ‖y - x‖ < 2 * ‖h‖).le hβ_pos.le)
          hH')
      have hdk : ∀ w : ℂ, |ω y - ω x| * ‖directKernel w y‖ ≤ c₁ * ‖w - y‖ ^ (-1 : ℝ) := fun w ↦ by
        rw [norm_directKernel_eq, Real.rpow_neg_one]
        exact (mul_le_mul_of_nonneg_right hωyδ (by positivity)).trans_eq (by simp only [c₁]; ring)
      have ht3 : |ω y - ω x| * ‖mulConjCLM (directDerivCoeff x y) h‖ ≤
          H' * (2 * Real.pi)⁻¹ * ‖h‖ * ‖x - y‖ ^ (β - 2) := by
        have h0 := norm_holder_mul_directDeriv_le hne (hhold' y hy.1)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h0
        rw [mulConjCLM_apply, norm_mul, Complex.norm_conj]
        exact ((mul_le_mul_of_nonneg_right h0 (norm_nonneg h)).trans_eq' (by ring)).trans_eq
          (by ring)
      have htri : ‖directKernel (x + h) y - directKernel x y - mulConjCLM (directDerivCoeff x y) h‖
          ≤ ‖directKernel (x + h) y‖ + ‖directKernel x y‖ + ‖mulConjCLM (directDerivCoeff x y) h‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      simp only [Rfun, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith [mul_le_mul_of_nonneg_left htri (abs_nonneg (ω y - ω x)), hdk (x + h), hdk x]
    have hm1 := rpow_norm_sub_ball_le (by positivity : 0 < 3 * ‖h‖) (p := -1) (by norm_num) hsub1
    have hm2 := rpow_norm_sub_ball_le (by positivity : 0 < 2 * ‖h‖) (p := -1) (by norm_num) hsub2
    have hm3 := rpow_norm_sub_ball_le (by positivity : 0 < 2 * ‖h‖) (p := β - 2) (by linarith) hsub2
    calc ‖∫ y in B₁, Rfun y‖ ≤ ∫ y in B₁, _ := (norm_integral_le_integral_norm _).trans hle
      _ = c₁ * (∫ y in B₁, ‖x + h - y‖ ^ (-1 : ℝ)) + c₁ * (∫ y in B₁, ‖x - y‖ ^ (-1 : ℝ)) +
            (H' * (2 * Real.pi)⁻¹ * ‖h‖) * (∫ y in B₁, ‖x - y‖ ^ (β - 2)) := by
          rw [integral_add hi12 hi3, integral_add hi1 hi2,
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ c₁ * (2 * Real.pi * (3 * ‖h‖) ^ (-1 + 2 : ℝ) / (-1 + 2)) +
            c₁ * (2 * Real.pi * (2 * ‖h‖) ^ (-1 + 2 : ℝ) / (-1 + 2)) +
            (H' * (2 * Real.pi)⁻¹ * ‖h‖) * (2 * Real.pi * (2 * ‖h‖) ^ (β - 2 + 2) / (β - 2 + 2)) :=
          by gcongr
      _ = (5 + β⁻¹) * H' * (2 * ‖h‖) ^ β * ‖h‖ := by
          rw [show (-1 + 2 : ℝ) = 1 by norm_num, show β - 2 + 2 = β by ring, Real.rpow_one,
            Real.rpow_one]; simp only [c₁]; field_simp [Real.pi_ne_zero, hβ_pos.ne']; ring
  have hfar : ‖∫ y in B₂, Rfun y‖ ≤ (1 / (1 - β)) * H' * (2 * ‖h‖) ^ β * ‖h‖ := by
    have hB₂_sub : B₂ ⊆ Metric.ball x (2 * r) \ Metric.ball x (2 * ‖h‖) :=
      fun _ hy ↦ ⟨hB_sub hy.1, hy.2⟩
    have hhr2 : 2 * ‖h‖ ≤ 2 * r := by linarith
    have hspec := rpow_norm_sub_radial_spec x
      (A := Metric.ball (0 : ℂ) (2 * r) \ Metric.ball (0 : ℂ) (2 * ‖h‖))
      (B := Metric.ball x (2 * r) \ Metric.ball x (2 * ‖h‖)) (s := Set.Ico (2 * ‖h‖) (2 * r))
      (a := 2 * ‖h‖) (b := 2 * r) (p := β - 3)
      (C := 2 * Real.pi * (((2 * r) ^ (β - 1) - (2 * ‖h‖) ^ (β - 1)) / (β - 1)))
      measurableSet_Ico (fun _ ht ↦ lt_of_lt_of_le (by positivity) ht.1) hhr2 (by positivity)
      Ico_ae_eq_Ioc
      (EventuallyEqSet.of_eq (by ext z; simp [Metric.mem_ball, dist_eq_norm, and_comm]))
      (by ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev])
      (ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ by
        rw [Set.uIcc_of_le hhr2] at ht; exact Or.inl (lt_of_lt_of_le (by positivity) ht.1).ne'))
      (mul_nonneg (by positivity) (div_nonneg_of_nonpos (sub_nonpos.mpr
        (Real.rpow_le_rpow_of_nonpos (by positivity) hhr2 (by linarith))) (by linarith)))
      (by rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
              rw [Set.uIcc_of_le hhr2] at h0; linarith [h0.1]⟩),
            show β - 3 + 1 + 1 = β - 1 by ring])
    have hann_le : ∫ y in B₂, ‖x - y‖ ^ (β - 3) ≤
        2 * Real.pi * ((2 * ‖h‖) ^ (β - 1) / (1 - β)) := by
      refine ((setIntegral_mono_set hspec.1
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hB₂_sub.eventuallySubset).trans_eq hspec.2).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [show β - 1 = -(1 - β) by ring, div_neg, neg_div', neg_sub]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * r) (-(1 - β))]) h1β.le
    calc ‖∫ y in B₂, Rfun y‖ ≤ ∫ y in B₂, ‖Rfun y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in B₂, H' * Real.pi⁻¹ * ‖h‖ ^ 2 * ‖x - y‖ ^ (β - 3) := by
          refine integral_mono_ae (hint_R.mono_set Set.sdiff_subset).norm
            ((hspec.1.mono_set hB₂_sub).const_mul _) ?_
          filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff
            Metric.isOpen_ball.measurableSet)] with y hy
          have hge : 2 * ‖h‖ ≤ ‖x - y‖ := by
            rw [norm_sub_rev]
            exact le_of_not_gt (by simpa [Metric.mem_ball, dist_eq_norm] using hy.2)
          have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hge
          have hxhy_ge : ‖x - y‖ / 2 ≤ ‖x + h - y‖ := by
            have := norm_add_le (x + h - y) (-h)
            rw [show (x + h - y) + -h = x - y by ring, norm_neg] at this; linarith
          have hxhy_pos : 0 < ‖x + h - y‖ := lt_of_lt_of_le (by linarith) hxhy_ge
          have hrem : directKernel (x + h) y - directKernel x y -
              mulConjCLM (directDerivCoeff x y) h = -((Complex.I / (2 * Real.pi : ℂ)) *
                ((starRingEnd ℂ h) ^ 2 /
                  ((starRingEnd ℂ (x - y)) ^ 2 * starRingEnd ℂ (x + h - y)))) := by
            have h1 : starRingEnd ℂ (x - y) ≠ 0 := (map_ne_zero _).mpr (norm_pos_iff.mp hxy_pos)
            have h2 : starRingEnd ℂ (x + h - y) ≠ 0 :=
              (map_ne_zero _).mpr (norm_pos_iff.mp hxhy_pos)
            have hsum : starRingEnd ℂ (x + h - y) = starRingEnd ℂ (x - y) + starRingEnd ℂ h := by
              rw [← map_add]; congr 1; ring
            simp only [directKernel, directDerivCoeff, mulConjCLM_apply]
            field_simp [h1, h2]; rw [hsum]; ring
          rw [show Rfun y = ((ω y - ω x : ℝ) : ℂ) * _ from rfl, hrem, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, norm_neg, norm_mul, norm_I_div_two_pi, norm_div, norm_pow, norm_mul,
            norm_pow, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj]
          have hfrac : ‖h‖ ^ 2 / (‖x - y‖ ^ 2 * ‖x + h - y‖) ≤ 2 * ‖h‖ ^ 2 / ‖x - y‖ ^ 3 :=
            (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left hxhy_ge (sq_nonneg _))).trans_eq
              (by field_simp [hxy_pos.ne'])
          exact (mul_le_mul (hhold' y hy.1) (mul_le_mul_of_nonneg_left hfrac (by positivity))
            (by positivity) (by positivity)).trans_eq <| by
              rw [norm_sub_rev y x, Real.rpow_sub hxy_pos,
                show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              field_simp [Real.pi_ne_zero, hxy_pos.ne']
      _ = (H' * Real.pi⁻¹ * ‖h‖ ^ 2) * ∫ y in B₂, ‖x - y‖ ^ (β - 3) := integral_const_mul _ _
      _ ≤ (H' * Real.pi⁻¹ * ‖h‖ ^ 2) * (2 * Real.pi * ((2 * ‖h‖) ^ (β - 1) / (1 - β))) :=
          mul_le_mul_of_nonneg_left hann_le (by positivity)
      _ = (1 / (1 - β)) * H' * (2 * ‖h‖) ^ β * ‖h‖ := by
          have hpow : (2 * ‖h‖) * (2 * ‖h‖) ^ (β - 1) = (2 * ‖h‖) ^ β := by
            have h1 := (Real.rpow_add (by positivity : (0 : ℝ) < 2 * ‖h‖) 1 (β - 1)).symm
            rwa [Real.rpow_one, show 1 + (β - 1) = β by ring] at h1
          have hpow' : ‖h‖ ^ 2 * (2 * ‖h‖) ^ (β - 1) = (1 / 2) * (2 * ‖h‖) ^ β * ‖h‖ := by nlinarith
          rw [show (H' * Real.pi⁻¹ * ‖h‖ ^ 2) * (2 * Real.pi * ((2 * ‖h‖) ^ (β - 1) / (1 - β))) =
            (2 / (1 - β)) * H' * (‖h‖ ^ 2 * (2 * ‖h‖) ^ (β - 1)) by
              field_simp [Real.pi_ne_zero, h1β.ne'], hpow']; ring
  rw [hrem_eq]
  have hδpow : (2 * ‖h‖) ^ β = (2 : ℝ) ^ β * ‖h‖ ^ β := Real.mul_rpow zero_le_two (norm_nonneg h)
  calc ‖(∫ y in B₁, Rfun y) + (∫ y in B₂, Rfun y)‖
      ≤ (5 + β⁻¹) * H' * (2 * ‖h‖) ^ β * ‖h‖ + (1 / (1 - β)) * H' * (2 * ‖h‖) ^ β * ‖h‖ :=
        (norm_add_le _ _).trans (add_le_add hnear hfar)
    _ = (C * ‖h‖ ^ β) * ‖h‖ := by simp only [C, hδpow]; ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

private lemma hasFDerivAt_diskBiotSavart_ball {ω : ℂ → ℝ} {M r α H : ℝ} {x₀ x : ℂ}
    (hM : 0 ≤ M) (hr : 0 < r) (hα : 0 < α) (hH : 0 ≤ H)
    (hsub : Metric.closedBall x₀ (2 * r) ⊆ diskUnit)
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M) (hx : x ∈ Metric.ball x₀ r)
    (hhold : ∀ y ∈ Metric.ball x₀ r, |ω y - ω x| ≤ H * ‖y - x‖ ^ α) :
    HasFDerivAt (diskBiotSavart ω) (diskBiotSavartDeriv ω x₀ r x) x := by
  have hBsub : Metric.ball x₀ r ⊆ diskUnit :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hsub
  have hconj : ∀ a b : ℂ, HasFDerivAt (fun z : ℂ ↦ starRingEnd ℂ (z - b))
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) a := fun a b ↦ by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.comp_id, id_eq] using
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const b)
  have hrefl_le : ∀ {z y : ℂ}, z ∈ Metric.closedBall x₀ r → y ∈ diskUnit →
      ‖reflKernel z y‖ ≤ (2 * Real.pi)⁻¹ * r⁻¹ := fun {z y} hz hy ↦ by
    have hden := norm_kelvinDenom_ge hr hsub hz (diskUnit_subset_diskUnitClosed hy)
    rw [reflKernel, norm_mul, norm_I_div_two_pi, norm_div]
    exact mul_le_mul_of_nonneg_left (by
      rw [inv_eq_one_div]; exact div_le_div₀ zero_le_one (mem_diskUnit_iff.mp hy).le hr hden)
      (by positivity)
  have h1 := hasFDerivAt_smooth_kernel_integral (K := reflKernel) (K' := reflDerivCoeff)
    (B₁ := (2 * Real.pi)⁻¹ * r⁻¹) (B₂ := (2 * Real.pi)⁻¹ * (r ^ 2)⁻¹)
    measurableSet_diskUnit volume_diskUnit_lt_top (Metric.isOpen_ball.mem_nhds hx) hM hx hωm hωb
    (fun _ ↦ by unfold reflKernel; fun_prop) (by unfold reflDerivCoeff; fun_prop)
    (fun _ hy ↦ hrefl_le (Metric.ball_subset_closedBall hx) hy)
    (fun _ hy _ hz ↦ norm_reflDerivCoeff_le hr hsub (Metric.ball_subset_closedBall hz) hy)
    (fun y hy z hz ↦ by
      have hden : (y - Complex.I) * starRingEnd ℂ (z - Complex.I) - 1 ≠ 0 := norm_pos_iff.mp <|
        lt_of_lt_of_le hr <| norm_kelvinDenom_ge hr hsub (Metric.ball_subset_closedBall hz)
          (diskUnit_subset_diskUnitClosed hy)
      have hD : HasFDerivAt (fun w : ℂ ↦ (y - Complex.I) * starRingEnd ℂ (w - Complex.I) - 1)
          (mulConjCLM (y - Complex.I)) z := by
        have h' := ((mulCLM (y - Complex.I)).hasFDerivAt.comp z (hconj z Complex.I)).sub_const 1
        exact (h'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [mulCLM_apply]))
          |>.congr_fderiv (by ext; simp [mulCLM_apply, mulConjCLM_apply])
      have hinv := ((hasDerivAt_inv hden).hasFDerivAt.restrictScalars ℝ).comp z hD
      refine (((mulCLM ((Complex.I / (2 * Real.pi : ℂ)) * (y - Complex.I))).hasFDerivAt.comp z
        hinv).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
          simp [reflKernel, mulCLM_apply, div_eq_mul_inv, mul_assoc])).congr_fderiv ?_
      ext; simp [mulCLM_apply, mulConjCLM_apply, reflDerivCoeff]; ring)
  have h2 : HasFDerivAt (fun z ↦ ∫ y in diskUnit \ Metric.ball x₀ r, (ω y : ℂ) * directKernel z y)
      (mulConjCLM (∫ y in diskUnit \ Metric.ball x₀ r, (ω y : ℂ) * directDerivCoeff x y)) x := by
    let d : ℝ := (r - ‖x - x₀‖) / 2
    have hd : 0 < d := by
      dsimp [d]; linarith [show ‖x - x₀‖ < r by simpa [Metric.mem_ball, dist_eq_norm] using hx]
    have hdist : ∀ z ∈ Metric.ball x d, ∀ y ∈ diskUnit \ Metric.ball x₀ r, d ≤ ‖z - y‖ := by
      intro z hz y hy
      have hz' : ‖z - x‖ < d := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hy' : r ≤ ‖y - x₀‖ := le_of_not_gt (by simpa [Metric.mem_ball, dist_eq_norm] using hy.2)
      rw [norm_sub_rev]; dsimp [d] at hz' ⊢; linarith [norm_sub_tri y z x₀, norm_sub_tri z x x₀]
    exact hasFDerivAt_smooth_kernel_integral (B₁ := (2 * Real.pi)⁻¹ * d⁻¹)
      (B₂ := (2 * Real.pi)⁻¹ * (d ^ 2)⁻¹)
      (measurableSet_diskUnit.diff Metric.isOpen_ball.measurableSet)
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) volume_diskUnit_lt_top)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hd))
      hM (Metric.mem_ball_self hd) hωm (fun y hy ↦ hωb y hy.1)
      (fun _ ↦ by unfold directKernel; fun_prop) (by unfold directDerivCoeff; fun_prop)
      (fun y hy ↦ by
        rw [norm_directKernel_eq]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hd (hdist x (Metric.mem_ball_self hd) y hy))
          (by positivity))
      (fun y hy z hz ↦ norm_directDerivCoeff_le hd (hdist z hz y hy))
      (fun y hy z hz ↦ by
        have hne : starRingEnd ℂ (z - y) ≠ 0 := (map_ne_zero _).mpr <|
          norm_pos_iff.mp (lt_of_lt_of_le hd (hdist z hz y hy))
        have hinv := ((hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ).comp z (hconj z y)
        refine (((mulCLM (-(Complex.I / (2 * Real.pi : ℂ)))).hasFDerivAt.comp z
          hinv).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
            simp [directKernel, mulCLM_apply])).congr_fderiv ?_
        ext; simp [mulCLM_apply, mulConjCLM_apply, directDerivCoeff]; ring)
  have h3 : HasFDerivAt (fun z : ℂ ↦ (ω x : ℂ) * (-((Complex.I / 2 : ℂ) * (z - x₀))))
      (mulCLM (-((ω x : ℂ) * (Complex.I / 2 : ℂ)))) x :=
    ((mulCLM (-((ω x : ℂ) * (Complex.I / 2 : ℂ)))).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [mulCLM_apply]; ring)
  have h4 := hasFDerivAt_ball_holder_part hr hα hH hωm hx hhold
  refine ((((h1.add h2).add h3).add h4).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    have hint_refl : IntegrableOn (fun y ↦ (ω y : ℂ) * reflKernel z y) diskUnit volume :=
      (integrableOn_const (C := M * ((2 * Real.pi)⁻¹ * r⁻¹)) volume_diskUnit_lt_top.ne).mono'
        (show Measurable (fun y ↦ (ω y : ℂ) * reflKernel z y) by
          unfold reflKernel; fun_prop).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_diskUnit] with y hy
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hωb y hy) (hrefl_le (Metric.ball_subset_closedBall hz) hy)
              (norm_nonneg _) hM)
    have hint_dir : IntegrableOn (fun y ↦ (ω y : ℂ) * directKernel z y) diskUnit volume :=
      ((integrableOn_inv_norm_sub_diskUnit z).const_mul (M * (2 * Real.pi)⁻¹)).mono'
        (show Measurable (fun y ↦ (ω y : ℂ) * directKernel z y) by
          unfold directKernel; fun_prop).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_diskUnit] with y hy
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_directKernel_eq]
            exact (mul_le_mul_of_nonneg_right (hωb y hy) (by positivity)).trans_eq (by ring))
    have hint_const : IntegrableOn (fun y ↦ (ω x : ℂ) * directKernel z y)
        (Metric.ball x₀ r) volume :=
      ((integrableOn_inv_star_sub_ball z x₀ hr).const_mul
        (-((ω x : ℂ) * (Complex.I / (2 * Real.pi : ℂ))))).congr
        (ae_of_all _ fun _ ↦ by simp only [directKernel]; ring)
    have hsplit_D : ∫ y in diskUnit, (ω y : ℂ) * directKernel z y =
        (∫ y in diskUnit \ Metric.ball x₀ r, (ω y : ℂ) * directKernel z y) +
        (∫ y in Metric.ball x₀ r, (ω y : ℂ) * directKernel z y) := by
      conv_lhs => rw [← Set.sdiff_union_of_subset hBsub]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2)
        Metric.isOpen_ball.measurableSet (hint_dir.mono_set Set.sdiff_subset)
        (hint_dir.mono_set hBsub)
    have hsplit_B : ∫ y in Metric.ball x₀ r, (ω y : ℂ) * directKernel z y =
        ((ω x : ℂ) * (-((Complex.I / 2 : ℂ) * (z - x₀)))) +
        (∫ y in Metric.ball x₀ r, ((ω y - ω x : ℝ) : ℂ) * directKernel z y) := by
      have hdiff : IntegrableOn (fun y ↦ ((ω y - ω x : ℝ) : ℂ) * directKernel z y)
          (Metric.ball x₀ r) volume :=
        ((hint_dir.mono_set hBsub).sub hint_const).congr_fun
          (fun _ _ ↦ by simp only [Pi.sub_apply]; push_cast; ring) Metric.isOpen_ball.measurableSet
      rw [show (ω x : ℂ) * (-((Complex.I / 2 : ℂ) * (z - x₀))) =
          ∫ y in Metric.ball x₀ r, (ω x : ℂ) * directKernel z y by
            rw [← integral_directKernel_ball x₀ hr hz, ← integral_const_mul]; rfl,
        ← integral_add hint_const hdiff]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ ↦ by push_cast; ring
    have hsplit_K : ∫ y in diskUnit, (ω y : ℂ) * diskBiotSavartKernel z y =
        ∫ y in diskUnit, ((ω y : ℂ) * directKernel z y + (ω y : ℂ) * reflKernel z y) :=
      setIntegral_congr_fun measurableSet_diskUnit fun _ _ ↦ by
        rw [diskBiotSavartKernel_def, directKernel, reflKernel]; ring
    simp only [Pi.add_apply]
    rw [diskBiotSavart_def, hsplit_K, integral_add hint_dir hint_refl, hsplit_D, hsplit_B]; ring
  · ext; rw [diskBiotSavartDeriv_eq]
    simp only [FunLike.coe_add, Pi.add_apply, mulCLM_apply, mulConjCLM_apply]; ring

/-- **Pointwise $C^1$ regularity, incompressibility, and vorticity recovery**:
if `ω` is measurable and bounded by `M` on `diskUnit` and locally `α`-Hölder at `x₀ ∈ diskUnit`
on `Metric.ball x₀ (2 * r)` (with `Metric.closedBall x₀ (2 * r) ⊆ diskUnit`), then
`diskBiotSavart ω` has Fréchet derivative `diskBiotSavartDeriv ω x₀ r x₀` at `x₀`, satisfies
`TauCeti.PDE.pointwiseDiv (diskBiotSavart ω) x₀ = 0`, and recovers
`-planarCurl (diskBiotSavart ω) x₀ = ω x₀`. -/
theorem hasFDerivAt_diskBiotSavart_of_holder {ω : ℂ → ℝ} {M r α H : ℝ} {x₀ : ℂ}
    (hM : 0 ≤ M) (hr : 0 < r) (hα : 0 < α) (hH : 0 ≤ H)
    (hsub : Metric.closedBall x₀ (2 * r) ⊆ diskUnit)
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hhold : ∀ y ∈ Metric.ball x₀ (2 * r), |ω y - ω x₀| ≤ H * ‖y - x₀‖ ^ α) :
    HasFDerivAt (diskBiotSavart ω) (diskBiotSavartDeriv ω x₀ r x₀) x₀ ∧
      DifferentiableAt ℝ (diskBiotSavart ω) x₀ ∧
      TauCeti.PDE.pointwiseDiv (diskBiotSavart ω) x₀ = 0 ∧
      -planarCurl (diskBiotSavart ω) x₀ = ω x₀ := by
  have hd := hasFDerivAt_diskBiotSavart_ball hM hr hα hH hsub hωm hωb (Metric.mem_ball_self hr)
    (fun y hy ↦ hhold y (Metric.ball_subset_ball (by linarith) hy))
  refine ⟨hd, hd.differentiableAt, ?_⟩
  rw [pointwiseDiv_eq_re_add_im, planarCurl_def, hd.fderiv]
  simp only [diskBiotSavartDeriv_apply, mul_one, map_one, Complex.conj_I, neg_mul,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.I_re, Complex.I_im]
  constructor <;> ring

/-! ### 4. Joint space-time continuity and global $C^1$ regularity on `diskUnit` -/

private lemma continuousWithinAt_directDeriv_away {I : Set ℝ} {S : Set ℂ} {f : ℝ × ℂ → ℂ → ℝ}
    {B ρ : ℝ} {t₀ : ℝ} {x₀ : ℂ} (hSm : MeasurableSet S) (hSsub : S ⊆ diskUnit)
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hfar : ∀ y ∈ S, 2 * ρ ≤ ‖y - x₀‖)
    (hfm : ∀ p ∈ I ×ˢ diskUnit, Measurable (f p))
    (hfb : ∀ p ∈ I ×ˢ diskUnit, ∀ y ∈ S, |f p y| ≤ B)
    (hfc : ∀ y ∈ S, ContinuousWithinAt (fun p : ℝ × ℂ ↦ f p y) (I ×ˢ diskUnit) (t₀, x₀)) :
    ContinuousWithinAt (fun p : ℝ × ℂ ↦ ∫ y in S, (f p y : ℂ) * directDerivCoeff p.2 y)
      (I ×ˢ diskUnit) (t₀, x₀) := by
  have hU : (Set.univ ×ˢ Metric.ball x₀ ρ) ∈ 𝓝 (t₀, x₀) :=
    (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, Metric.mem_ball_self hρ⟩
  have hvol : volume S < ⊤ := lt_of_le_of_lt (measure_mono hSsub) volume_diskUnit_lt_top
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ B * ((2 * Real.pi)⁻¹ * (ρ ^ 2)⁻¹))
    ?_ ?_ (integrableOn_const hvol.ne) ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have := hfm p hp
    exact (show Measurable (fun y ↦ (f p y : ℂ) * directDerivCoeff p.2 y) by
      unfold directDerivCoeff; fun_prop).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with p hp hI
    filter_upwards [ae_restrict_mem hSm] with y hy
    have hge : ρ ≤ ‖p.2 - y‖ := by
      have h1 : ‖p.2 - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
      rw [norm_sub_rev]; linarith [norm_sub_tri y p.2 x₀, hfar y hy]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hfb p hI y hy) (norm_directDerivCoeff_le hρ hge) (norm_nonneg _) hB
  · filter_upwards [ae_restrict_mem hSm] with y hy
    have hne : starRingEnd ℂ (x₀ - y) ^ 2 ≠ 0 := pow_ne_zero 2 ((map_ne_zero _).mpr
      (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (norm_pos_iff.mp (by linarith [hfar y hy]))))))
    have hdc : ContinuousAt (fun p : ℝ × ℂ ↦ directDerivCoeff p.2 y) (t₀, x₀) := by
      unfold directDerivCoeff
      exact continuousAt_const.mul (((Complex.continuous_conj.continuousAt.comp
        (continuousAt_snd.sub continuousAt_const)).pow 2).inv₀ hne)
    exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hfc y hy)).mul
      hdc.continuousWithinAt

/-- **Joint space-time continuity of the Biot–Savart Jacobian**:
if `ω : ℝ → ℂ → ℝ` is measurable in `y`, uniformly bounded on `I ×ˢ diskUnit`, jointly continuous
on `I ×ˢ diskUnit`, and locally uniformly `α`-Hölder in `y` (`0 < α`), then
`(t, x) ↦ fderiv ℝ (diskBiotSavart (ω t)) x` is jointly continuous on `I ×ˢ diskUnit`. -/
theorem continuousOn_fderiv_diskBiotSavart_time {I : Set ℝ} {ω : ℝ → ℂ → ℝ} {M α : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hωm : ∀ t ∈ I, Measurable (ω t))
    (hωb : ∀ t ∈ I, ∀ y ∈ diskUnit, |ω t y| ≤ M)
    (hωc : ContinuousOn (fun p : ℝ × ℂ ↦ ω p.1 p.2) (I ×ˢ diskUnit))
    (hhold : ∀ x₀ ∈ diskUnit, ∃ r > 0, ∃ H ≥ 0,
      Metric.closedBall x₀ (2 * r) ⊆ diskUnit ∧
      ∀ t ∈ I, ∀ y₁ ∈ Metric.ball x₀ (2 * r), ∀ y₂ ∈ Metric.ball x₀ (2 * r),
        |ω t y₁ - ω t y₂| ≤ H * ‖y₁ - y₂‖ ^ α) :
    ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (diskBiotSavart (ω p.1)) p.2) (I ×ˢ diskUnit) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  obtain ⟨r, hr, H, hH, hsub, hloc⟩ := hhold x₀ hx₀
  have hBsub : Metric.ball x₀ r ⊆ diskUnit :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hsub
  have hU : (Set.univ ×ˢ Metric.ball x₀ (r / 2)) ∈ 𝓝 (t₀, x₀) :=
    (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, Metric.mem_ball_self (by positivity)⟩
  have hfix : ∀ y ∈ diskUnit, ContinuousWithinAt (fun p : ℝ × ℂ ↦ ω p.1 y)
      (I ×ˢ diskUnit) (t₀, x₀) := fun y hy ↦
    ContinuousWithinAt.comp (g := fun p : ℝ × ℂ ↦ ω p.1 p.2) (f := fun p : ℝ × ℂ ↦ (p.1, y))
      (hωc (t₀, y) ⟨ht₀, hy⟩) (continuousWithinAt_fst.prodMk continuousWithinAt_const)
      (fun _ hp ↦ ⟨hp.1, hy⟩)
  have hnhds_eq : (fun p : ℝ × ℂ ↦ fderiv ℝ (diskBiotSavart (ω p.1)) p.2)
      =ᶠ[𝓝[I ×ˢ diskUnit] (t₀, x₀)] fun p : ℝ × ℂ ↦ diskBiotSavartDeriv (ω p.1) x₀ r p.2 := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with p hp hI
    have hpx : p.2 ∈ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith) hp.2
    exact (hasFDerivAt_diskBiotSavart_ball hM hr hα hH hsub (hωm p.1 hI.1) (hωb p.1 hI.1) hpx
      (fun y hy ↦ hloc p.1 hI.1 y (Metric.ball_subset_ball (by linarith) hy)
        p.2 (Metric.ball_subset_ball (by linarith) hpx))).fderiv
  have hval0 : fderiv ℝ (diskBiotSavart (ω t₀)) x₀ = diskBiotSavartDeriv (ω t₀) x₀ r x₀ :=
    (hasFDerivAt_diskBiotSavart_ball hM hr hα hH hsub (hωm t₀ ht₀) (hωb t₀ ht₀)
      (Metric.mem_ball_self hr) (fun y hy ↦ hloc t₀ ht₀ y (Metric.ball_subset_ball (by linarith) hy)
        x₀ (Metric.mem_ball_self (by positivity)))).fderiv
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hnhds_eq hval0
  have hcont1 : ContinuousWithinAt
      (fun p : ℝ × ℂ ↦ mulCLM (-((ω p.1 p.2 : ℂ) * (Complex.I / 2 : ℂ))))
      (I ×ˢ diskUnit) (t₀, x₀) :=
    (ContinuousLinearMap.mul ℝ ℂ).continuous.continuousAt.comp_continuousWithinAt
      (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (hωc (t₀, x₀) ⟨ht₀, hx₀⟩)).mul continuousWithinAt_const).neg)
  have hcont2 : ContinuousWithinAt
      (fun p : ℝ × ℂ ↦ ∫ y in diskUnit, (ω p.1 y : ℂ) * reflDerivCoeff p.2 y)
      (I ×ˢ diskUnit) (t₀, x₀) := by
    refine continuousWithinAt_of_dominated (bound := fun _ ↦ M * ((2 * Real.pi)⁻¹ * (r ^ 2)⁻¹))
      ?_ ?_ (integrableOn_const volume_diskUnit_lt_top.ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have := hωm p.1 hp.1
      exact (show Measurable (fun y ↦ (ω p.1 y : ℂ) * reflDerivCoeff p.2 y) by
        unfold reflDerivCoeff; fun_prop).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with p hp hI
      filter_upwards [ae_restrict_mem measurableSet_diskUnit] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hωb p.1 hI.1 y hy) (norm_reflDerivCoeff_le hr hsub
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp.2)) hy)
        (norm_nonneg _) hM
    · filter_upwards [ae_restrict_mem measurableSet_diskUnit] with y hy
      have hden0 : ((y - Complex.I) * starRingEnd ℂ (x₀ - Complex.I) - 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le hr (norm_kelvinDenom_ge hr hsub
          (Metric.mem_closedBall_self hr.le) (diskUnit_subset_diskUnitClosed hy))))
      refine (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hfix y hy)).mul
        (ContinuousAt.continuousWithinAt ?_)
      unfold reflDerivCoeff
      exact (continuousAt_const.mul (continuousAt_const.div
        (((continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp
          (continuousAt_snd.sub continuousAt_const))).sub continuousAt_const).pow 2) hden0)).neg
  have hcont3 := continuousWithinAt_directDeriv_away (x₀ := x₀) (f := fun p y ↦ ω p.1 y)
    (S := diskUnit \ Metric.ball x₀ r)
    (measurableSet_diskUnit.diff Metric.isOpen_ball.measurableSet) Set.sdiff_subset hM
    (by positivity : 0 < r / 2)
    (fun y hy ↦ by
      linarith [show r ≤ ‖y - x₀‖ from
        le_of_not_gt (by simpa [Metric.mem_ball, dist_eq_norm] using hy.2)])
    (fun p hp ↦ hωm p.1 hp.1) (fun p hp y hy ↦ hωb p.1 hp.1 y hy.1) (fun y hy ↦ hfix y hy.1)
  have hcont4 : ContinuousWithinAt (fun p : ℝ × ℂ ↦ ∫ y in Metric.ball x₀ r,
      ((ω p.1 y - ω p.1 p.2 : ℝ) : ℂ) * directDerivCoeff p.2 y) (I ×ˢ diskUnit) (t₀, x₀) := by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hlimρ : Tendsto (fun ρ : ℝ ↦ (H / α) * (3 * ρ) ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using ((((continuous_id.const_mul (3 : ℝ)).rpow_const
        fun _ ↦ Or.inr hα.le).const_mul (H / α)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨ρ, hρ_small, hρ_pos, hρ_lt⟩ :
        ∃ ρ : ℝ, (H / α) * (3 * ρ) ^ α < ε / 4 ∧ 0 < ρ ∧ ρ < r / 4 :=
      ((hlimρ.eventually (gt_mem_nhds (by linarith))).and
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r / 4))).exists
    set Bρ := Metric.ball x₀ (2 * ρ); set Aρ := Metric.ball x₀ r \ Bρ
    have hBρ_sub : Bρ ⊆ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith)
    have hint_q : ∀ q ∈ I ×ˢ Metric.ball x₀ ρ, IntegrableOn
        (fun y ↦ ((ω q.1 y - ω q.1 q.2 : ℝ) : ℂ) * directDerivCoeff q.2 y)
        (Metric.ball x₀ r) volume := fun q ⟨hqI, hqx⟩ ↦
      integrableOn_holder_directDeriv hr hα (hωm q.1 hqI)
        (Metric.ball_subset_ball (by linarith) hqx)
        (fun y hy ↦ hloc q.1 hqI y (Metric.ball_subset_ball (by linarith) hy)
          q.2 (Metric.ball_subset_ball (by linarith) hqx))
    have hnear : ∀ p ∈ I ×ˢ Metric.ball x₀ ρ,
        ‖∫ y in Bρ, ((ω p.1 y - ω p.1 p.2 : ℝ) : ℂ) * directDerivCoeff p.2 y‖ < ε / 4 := by
      intro p hp
      have hBρ_sub_x : Bρ ⊆ Metric.ball p.2 (3 * ρ) := fun y hy ↦ by
        have hpx := hp.2; rw [Metric.mem_ball, dist_eq_norm] at hpx hy ⊢
        linarith [norm_sub_tri y x₀ p.2, norm_sub_rev p.2 x₀]
      have hb := rpow_norm_sub_ball_spec p.2 (by positivity : 0 < 3 * ρ) (p := α - 2) (by linarith)
      have hle : ∫ y in Bρ, ‖((ω p.1 y - ω p.1 p.2 : ℝ) : ℂ) * directDerivCoeff p.2 y‖ ≤
          (H / α) * (3 * ρ) ^ α := by
        calc ∫ y in Bρ, ‖((ω p.1 y - ω p.1 p.2 : ℝ) : ℂ) * directDerivCoeff p.2 y‖
            ≤ ∫ y in Bρ, (H * (2 * Real.pi)⁻¹) * ‖p.2 - y‖ ^ (α - 2) := by
              refine integral_mono_ae ((hint_q p hp).mono_set hBρ_sub).norm
                ((hb.1.mono_set hBρ_sub_x).const_mul _) ?_
              filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
                ae_ne_restrict Bρ p.2] with y hy hne
              exact norm_holder_mul_directDeriv_le hne
                (hloc p.1 hp.1 y (Metric.ball_subset_ball (by linarith) hy)
                  p.2 (Metric.ball_subset_ball (by linarith) hp.2))
          _ = (H * (2 * Real.pi)⁻¹) * ∫ y in Bρ, ‖p.2 - y‖ ^ (α - 2) := integral_const_mul _ _
          _ ≤ (H * (2 * Real.pi)⁻¹) * (2 * Real.pi * (3 * ρ) ^ (α - 2 + 2) / (α - 2 + 2)) :=
              mul_le_mul_of_nonneg_left
                (rpow_norm_sub_ball_le (by positivity) (by linarith) hBρ_sub_x) (by positivity)
          _ = (H / α) * (3 * ρ) ^ α := by
              rw [show α - 2 + 2 = α by ring]; field_simp [Real.pi_ne_zero, hα.ne']
      exact lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans hle) hρ_small
    have hcontA := continuousWithinAt_directDeriv_away (x₀ := x₀)
      (f := fun p y ↦ ω p.1 y - ω p.1 p.2) (S := Aρ)
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
      (Set.sdiff_subset.trans hBsub) (by positivity : 0 ≤ 2 * M) hρ_pos
      (fun y hy ↦ le_of_not_gt (by simpa [Bρ, Metric.mem_ball, dist_eq_norm] using hy.2))
      (fun p hp ↦ (hωm p.1 hp.1).sub measurable_const)
      (fun p hp y hy ↦ by
        linarith [abs_sub (ω p.1 y) (ω p.1 p.2), hωb p.1 hp.1 y (hBsub hy.1),
          hωb p.1 hp.1 p.2 hp.2])
      (fun y hy ↦ (hfix y (hBsub hy.1)).sub (hωc (t₀, x₀) ⟨ht₀, hx₀⟩))
    obtain ⟨δA, hδA_pos, hδA⟩ := Metric.continuousWithinAt_iff.mp hcontA (ε / 2) (by linarith)
    refine ⟨min ρ δA, lt_min hρ_pos hδA_pos, fun p hp hdist ↦ ?_⟩
    have hpx : p.2 ∈ Metric.ball x₀ ρ :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
    have hsplit_p : ∀ q ∈ I ×ˢ Metric.ball x₀ ρ,
        (∫ y in Metric.ball x₀ r, ((ω q.1 y - ω q.1 q.2 : ℝ) : ℂ) * directDerivCoeff q.2 y) =
          (∫ y in Aρ, ((ω q.1 y - ω q.1 q.2 : ℝ) : ℂ) * directDerivCoeff q.2 y) +
          (∫ y in Bρ, ((ω q.1 y - ω q.1 q.2 : ℝ) : ℂ) * directDerivCoeff q.2 y) := by
      intro q hq; conv_lhs => rw [← Set.sdiff_union_of_subset hBρ_sub]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2)
        Metric.isOpen_ball.measurableSet
        ((hint_q q hq).mono_set Set.sdiff_subset) ((hint_q q hq).mono_set hBρ_sub)
    rw [dist_eq_norm, hsplit_p p ⟨hp.1, hpx⟩,
      hsplit_p (t₀, x₀) ⟨ht₀, Metric.mem_ball_self hρ_pos⟩]
    have hA_small : ‖(∫ y in Aρ, ((ω p.1 y - ω p.1 p.2 : ℝ) : ℂ) * directDerivCoeff p.2 y) -
        (∫ y in Aρ, ((ω t₀ y - ω t₀ x₀ : ℝ) : ℂ) * directDerivCoeff x₀ y)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδA hp (lt_of_lt_of_le hdist (min_le_right _ _))
    have hn1 := hnear p ⟨hp.1, hpx⟩
    have hn0 := hnear (t₀, x₀) ⟨ht₀, Metric.mem_ball_self hρ_pos⟩
    set a₁ : ℂ := ∫ y in Aρ, ((ω p.1 y - ω p.1 p.2 : ℝ) : ℂ) * directDerivCoeff p.2 y
    set a₀ : ℂ := ∫ y in Aρ, ((ω t₀ y - ω t₀ x₀ : ℝ) : ℂ) * directDerivCoeff x₀ y
    set b₁ : ℂ := ∫ y in Bρ, ((ω p.1 y - ω p.1 p.2 : ℝ) : ℂ) * directDerivCoeff p.2 y
    set b₀ : ℂ := ∫ y in Bρ, ((ω t₀ y - ω t₀ x₀ : ℝ) : ℂ) * directDerivCoeff x₀ y
    rw [show (a₁ + b₁) - (a₀ + b₀) = (a₁ - a₀) + (b₁ - b₀) by ring]
    linarith [norm_add_le (a₁ - a₀) (b₁ - b₀), norm_sub_le b₁ b₀]
  exact hcont1.add (mulConjHom.continuous.continuousAt.comp_continuousWithinAt
    ((hcont2.add hcont3).add hcont4))

/-- **Classical $C^1$ regularity, incompressibility, and vorticity recovery on `diskUnit`**:
if `ω : ℂ → ℝ` is measurable, bounded on `diskUnit`, and locally `α`-Hölder on `diskUnit`
(`0 < α`), then `diskBiotSavart ω` is $C^1$ on `diskUnit`, classically divergence-free on
`diskUnit`, and satisfies `-planarCurl (diskBiotSavart ω) x = ω x` for every `x ∈ diskUnit`. -/
theorem contDiffOn_one_diskBiotSavart_of_locallyHolder {ω : ℂ → ℝ} {M α : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hhold : ∀ x₀ ∈ diskUnit, ∃ r > 0, ∃ H ≥ 0,
      Metric.closedBall x₀ (2 * r) ⊆ diskUnit ∧
      ∀ y₁ ∈ Metric.ball x₀ (2 * r), ∀ y₂ ∈ Metric.ball x₀ (2 * r),
        |ω y₁ - ω y₂| ≤ H * ‖y₁ - y₂‖ ^ α) :
    ContDiffOn ℝ 1 (diskBiotSavart ω) diskUnit ∧
      TauCeti.PDE.IsClassicalDivergenceFreeOn diskUnit (diskBiotSavart ω) ∧
      ∀ x ∈ diskUnit, -planarCurl (diskBiotSavart ω) x = ω x := by
  have hpt : ∀ x ∈ diskUnit, DifferentiableAt ℝ (diskBiotSavart ω) x ∧
      TauCeti.PDE.pointwiseDiv (diskBiotSavart ω) x = 0 ∧
      -planarCurl (diskBiotSavart ω) x = ω x := fun x hx ↦ by
    obtain ⟨r, hr, H, hH, hsub, hloc⟩ := hhold x hx
    have h := hasFDerivAt_diskBiotSavart_of_holder hM hr hα hH hsub hωm hωb
      (fun y hy ↦ hloc y hy x (Metric.mem_ball_self (by positivity)))
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hωc : ContinuousOn ω diskUnit := by
    rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
    obtain ⟨r, hr, H, _, _, hloc⟩ := hhold x₀ hx₀
    have hlim : Tendsto (fun t : ℝ ↦ H * t ^ α) (𝓝[≥] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using (((continuous_id.rpow_const
        fun _ ↦ Or.inr hα.le).const_mul H).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨min (2 * r) δ, lt_min (by positivity) hδ_pos, fun y _ hdist ↦ ?_⟩
    have hsmall : |H * ‖y - x₀‖ ^ α| < ε := by
      simpa [Real.dist_eq] using hδ (norm_nonneg (y - x₀))
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
            exact lt_of_lt_of_le (by simpa [dist_eq_norm] using hdist) (min_le_right _ _))
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hloc y (lt_of_lt_of_le hdist (min_le_left _ _)) x₀
      (Metric.mem_ball_self (by positivity))) (lt_of_le_of_lt (le_abs_self _) hsmall)
  have hjoint := continuousOn_fderiv_diskBiotSavart_time (I := Set.univ) (ω := fun _ ↦ ω)
    hM hα (fun _ _ ↦ hωm) (fun _ _ ↦ hωb) (hωc.comp continuousOn_snd (fun _ hp ↦ hp.2))
    (fun x₀ hx₀ ↦ by
      obtain ⟨r, hr, H, hH, hsub, hloc⟩ := hhold x₀ hx₀
      exact ⟨r, hr, H, hH, hsub, fun _ _ ↦ hloc⟩)
  have hdiffOn : DifferentiableOn ℝ (diskBiotSavart ω) diskUnit :=
    fun x hx ↦ (hpt x hx).1.differentiableWithinAt
  have hopen : IsOpen diskUnit := by rw [diskUnit_def]; exact Metric.isOpen_ball
  have hcd : ContDiffOn ℝ 1 (diskBiotSavart ω) diskUnit := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn]
    refine ⟨hdiffOn, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (hjoint.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      (fun x hx ↦ ⟨trivial, hx⟩)).congr fun x hx ↦ fderivWithin_of_isOpen hopen hx
  exact ⟨hcd, ⟨hdiffOn, fun x hx ↦ (hpt x hx).2.1⟩, fun x hx ↦ (hpt x hx).2.2⟩

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive witness: constant vorticity `ω ≡ 1` on `diskUnit` generates a $C^1$, classically
divergence-free Biot–Savart velocity field with `-planarCurl u Complex.I = 1`. -/
theorem diskBiotSavart_const_one_witness :
    ContDiffOn ℝ 1 (diskBiotSavart (fun _ : ℂ ↦ (1 : ℝ))) diskUnit ∧
      TauCeti.PDE.IsClassicalDivergenceFreeOn diskUnit (diskBiotSavart (fun _ : ℂ ↦ (1 : ℝ))) ∧
      -planarCurl (diskBiotSavart (fun _ : ℂ ↦ (1 : ℝ))) Complex.I = 1 := by
  have h := contDiffOn_one_diskBiotSavart_of_locallyHolder (ω := fun _ : ℂ ↦ (1 : ℝ))
    (M := 1) (α := 1 / 2) zero_le_one (by norm_num) measurable_const (fun _ _ ↦ by norm_num)
    (fun x₀ hx₀ ↦ by
      let r : ℝ := (1 - ‖x₀ - Complex.I‖) / 4
      have hr : 0 < r := by dsimp [r]; linarith [mem_diskUnit_iff.mp hx₀]
      refine ⟨r, hr, 0, le_rfl, fun y hy ↦ ?_, fun _ _ _ _ ↦ by simp⟩
      rw [mem_diskUnit_iff]
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      dsimp [r] at hy'; linarith [norm_sub_tri y x₀ Complex.I, mem_diskUnit_iff.mp hx₀])
  exact ⟨h.1, h.2.1, h.2.2 Complex.I I_mem_diskUnit⟩

/-- Negative / sharpness witness: the radial dilation field `id : ℂ → ℂ` is irrotational
(`planarCurl id x = 0`) with constant nonzero divergence `pointwiseDiv id x = 2`, hence is not
classically divergence-free on `diskUnit`. -/
theorem radial_field_div_ne_zero_witness (x : ℂ) :
    planarCurl (id : ℂ → ℂ) x = 0 ∧
      TauCeti.PDE.pointwiseDiv (id : ℂ → ℂ) x = 2 ∧
      ¬ TauCeti.PDE.IsClassicalDivergenceFreeOn diskUnit (id : ℂ → ℂ) := by
  have hcurl : planarCurl (id : ℂ → ℂ) x = 0 := by rw [planarCurl_def, fderiv_id]; simp
  have hdiv : ∀ z : ℂ, TauCeti.PDE.pointwiseDiv (id : ℂ → ℂ) z = 2 := fun z ↦ by
    rw [pointwiseDiv_eq_re_add_im, fderiv_id]; norm_num
  refine ⟨hcurl, hdiv x, fun h ↦ ?_⟩
  have h0 := h.pointwiseDiv_eq_zero I_mem_diskUnit
  rw [hdiv Complex.I] at h0; norm_num at h0

end PlanarEuler

end

end
