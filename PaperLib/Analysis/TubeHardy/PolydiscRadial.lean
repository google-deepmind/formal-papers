/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.DiskNontangential

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Polydisc Polynomial Approximation, Stolz Oscillation, and 1D Radial Limits

This module proves the one-dimensional and polynomial-approximation ingredients for
`PolydiscHardy p d` (`0 < p < ∞`):

1. **Monomial approximation and Stolz oscillation**:
   `PolydiscHardy.exists_monomial_sum_approx_radDil`, `PolydiscHardy.stolzOsc`, and
   `PolydiscHardy.ae_nontangential_of_mem_closure_span_monomial`.
2. **One-dimensional Parseval and Blaschke–Montel radial limits**:
   `PolydiscHardy.tendsto_radDil_two_oneD` and `PolydiscHardy.ae_tendsto_radial_oneD` for all
   `0 < p < ∞`.

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Uniformity

namespace PolydiscHardy

open PolydiscHardyCore PolydiscHardyMaximal

/-! ### 1. Monomial Approximation of Radial Dilations and Stolz Oscillation -/

section MonomialApproxAndStolzOsc

private lemma summable_prod_rpow_fin {d : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun α : Fin d → ℕ ↦ ∏ j : Fin d, q ^ α j) := by
  refine summable_of_sum_le (c := ((1 - q)⁻¹) ^ d)
    (fun α ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg hq0 _) fun S ↦ ?_
  let N : ℕ := 1 + S.sup fun α ↦ Finset.univ.sup α
  have hSsub : S ⊆ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N) := fun α hα ↦ by
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range]
    have h1 : α j ≤ Finset.univ.sup α := Finset.le_sup (f := α) (Finset.mem_univ j)
    have h2 : Finset.univ.sup α ≤ S.sup fun β ↦ Finset.univ.sup β :=
      Finset.le_sup (f := fun β : Fin d → ℕ ↦ Finset.univ.sup β) hα
    omega
  calc
    ∑ α ∈ S, ∏ j : Fin d, q ^ α j
        ≤ ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N), ∏ j : Fin d, q ^ α j :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ ↦
            Finset.prod_nonneg fun j _ ↦ pow_nonneg hq0 _
    _ = ∏ _j : Fin d, ∑ n ∈ Finset.range N, q ^ n := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _j : Fin d, (1 - q)⁻¹ := Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _)
          (fun _ _ ↦ (hasSum_geometric_of_lt_one hq0 hq1).summable.sum_le_tsum (Finset.range N)
            (fun _ _ ↦ pow_nonneg hq0 _) |>.trans_eq (hasSum_geometric_of_lt_one hq0 hq1).tsum_eq)
    _ = ((1 - q)⁻¹) ^ d := by simp

/-- Every radial dilation `radDil hr0 hr1 f` can be approximated arbitrarily closely in
`PolydiscHardy p d` (`0 < p < ∞`) by a finite linear combination of `monomial p d α`. -/
theorem exists_monomial_sum_approx_radDil {p : ℝ} {d : ℕ} [Fact (0 < p)] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (f : PolydiscHardy p d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
      ‖radDil hr0 hr1 f - ∑ α ∈ S, c α • monomial p d α‖ < ε := by
  classical
  have hp0 : 0 < p := Fact.out
  set ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  set q : ℝ := r / ρ
  have hq0 : 0 ≤ q := div_nonneg hr0 hρ0.le
  have hq1 : q < 1 := (div_lt_one hρ0).mpr hrρ
  set M : ℝ := (((1 + ρ) / (1 - ρ)) ^ d) ^ (1 / p) * ‖f‖
  have hM0 : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (pow_nonneg
    (div_nonneg (by linarith) (sub_pos.mpr hρ1).le) d) _) (norm_nonneg f)
  have hsub_ρ : (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) ρ) ⊆ unitPolydisc d :=
    fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hz i trivial : ‖z i‖ ≤ ρ).trans_lt hρ1
  have hbd_sphere : ∀ ζ ∈ Set.univ.pi (fun _ : Fin d ↦ Metric.sphere (0 : ℂ) ρ), ‖f ζ‖ ≤ M :=
    fun ζ hζ ↦ norm_eval_le_of_le f hρ0.le hρ1 fun i ↦ by
      have hi := hζ i trivial; rw [mem_sphere_zero_iff_norm] at hi; exact hi.le
  have hcauchy : ∀ α : Fin d → ℕ,
      ‖taylorCoeffCLM p d α (radDil hr0 hr1 f)‖ ≤ M * ∏ j : Fin d, q ^ α j := fun α ↦ by
    rw [taylorCoeffCLM_dilate hr0 hr1 f α, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    have hc := Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc d) f.differentiableOn
      (c := (0 : Fin d → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub_ρ hbd_sphere α
    rw [← taylorCoeffCLM_apply p d α f] at hc
    calc
      r ^ (∑ j : Fin d, α j) * ‖taylorCoeffCLM p d α f‖
          ≤ r ^ (∑ j : Fin d, α j) * (M * ∏ j : Fin d, (ρ⁻¹) ^ α j) :=
            mul_le_mul_of_nonneg_left hc (pow_nonneg hr0 _)
      _ = M * (∏ j : Fin d, r ^ α j * (ρ⁻¹) ^ α j) := by
            rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]; ring
      _ = M * ∏ j : Fin d, q ^ α j := by
            congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
            dsimp only [q]; rw [← mul_pow, div_eq_mul_inv]
  have hsumm_M : Summable (fun α : Fin d → ℕ ↦ M * ∏ j : Fin d, q ^ α j) :=
    (summable_prod_rpow_fin hq0 hq1).mul_left M
  set Tsum : ℝ := ∑' α : Fin d → ℕ, M * ∏ j : Fin d, q ^ α j
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (hsumm_M.hasSum.eventually (Metric.ball_mem_nhds Tsum (half_pos hε)))
  have htail : Tsum - ∑ α ∈ S, M * ∏ j : Fin d, q ^ α j < ε / 2 := by
    have h1 := Metric.mem_ball.mp (hS S le_rfl)
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact (le_abs_self _).trans_lt h1
  let c : (Fin d → ℕ) → ℂ := fun α ↦ taylorCoeffCLM p d α (radDil hr0 hr1 f)
  let P : PolydiscHardy p d := ∑ α ∈ S, c α • monomial p d α
  have hP_diff : ∀ z ∈ unitPolydisc d, ‖(radDil hr0 hr1 f - P) z‖ ≤ ε / 2 := by
    intro z hz
    have hzi : ∀ i : Fin d, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
    let w : Fin d → ℂ := fun i ↦ (r : ℂ) * z i
    have hw_ball : w ∈ Set.univ.pi fun _ : Fin d ↦ Metric.ball (0 : ℂ) ρ := fun i _ ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (hzi i).le).trans_lt hrρ
    have hhas := Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc d) f.differentiableOn
      (c := (0 : Fin d → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub_ρ hw_ball
    let g_z : (Fin d → ℕ) → ℂ := fun α ↦ c α * ∏ j : Fin d, z j ^ α j
    have hhas_g : HasSum g_z (radDil hr0 hr1 f z) := by
      rw [radDil_apply_of_mem hr0 hr1 f hz]
      refine hhas.congr_fun fun α ↦ ?_
      dsimp only [g_z, w, c]
      rw [taylorCoeffCLM_dilate hr0 hr1 f α, taylorCoeffCLM_apply]
      simp only [Pi.zero_apply, sub_zero, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      ring
    have hPz : P z = ∑ α ∈ S, g_z α := by
      have hgen : ∀ U : Finset (Fin d → ℕ),
          (∑ α ∈ U, c α • monomial p d α) z = ∑ α ∈ U, g_z α := fun U ↦ by
        induction U using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply,
            monomial_apply_of_mem a hz, ih]
      exact hgen S
    have hlim_norm : Tendsto (fun U : Finset (Fin d → ℕ) ↦ ‖(∑ α ∈ U, g_z α) - P z‖)
        atTop (𝓝 ‖(radDil hr0 hr1 f - P) z‖) := by
      rw [sub_apply]; exact (Filter.Tendsto.sub hhas_g tendsto_const_nhds).norm
    refine le_of_tendsto hlim_norm (Filter.eventually_atTop.mpr ⟨S, fun U hSU ↦ ?_⟩)
    rw [hPz, ← Finset.sum_sdiff hSU, add_sub_cancel_right]
    calc
      ‖∑ α ∈ U \ S, g_z α‖ ≤ ∑ α ∈ U \ S, ‖g_z α‖ := norm_sum_le _ _
      _ ≤ ∑ α ∈ U \ S, M * ∏ j : Fin d, q ^ α j := Finset.sum_le_sum fun α _ ↦ by
            dsimp only [g_z]
            rw [norm_mul, norm_prod]
            calc
              ‖c α‖ * ∏ j : Fin d, ‖z j ^ α j‖
                  ≤ ‖c α‖ * 1 := mul_le_mul_of_nonneg_left
                    (Finset.prod_le_one₀ (fun j _ ↦ _root_.norm_nonneg _) fun j _ ↦ by
                      rw [norm_pow]; exact pow_le_one₀ (_root_.norm_nonneg _) (hzi j).le)
                    (_root_.norm_nonneg _)
              _ ≤ M * ∏ j : Fin d, q ^ α j := by rw [mul_one]; exact hcauchy α
      _ = (∑ α ∈ U, M * ∏ j : Fin d, q ^ α j) - ∑ α ∈ S, M * ∏ j : Fin d, q ^ α j := by
            rw [← Finset.sum_sdiff hSU, add_sub_cancel_right]
      _ ≤ Tsum - ∑ α ∈ S, M * ∏ j : Fin d, q ^ α j :=
            sub_le_sub_right (hsumm_M.sum_le_tsum U fun α _ ↦
              mul_nonneg hM0 (Finset.prod_nonneg fun j _ ↦ pow_nonneg hq0 _)) _
      _ ≤ ε / 2 := htail.le
  have hnorm_le : ‖radDil hr0 hr1 f - P‖ ≤ ε / 2 := by
    have hrpow : ‖radDil hr0 hr1 f - P‖ ^ p ≤ (ε / 2) ^ p := by
      rw [norm_rpow_eq_iSup]
      have : Nonempty {s : Fin d → ℝ // ∀ i, s i ∈ Set.Ico (0 : ℝ) 1} :=
        ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
      refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
      rw [polydiscRadialMean_def]
      calc
        ∫ θ, ‖(radDil hr0 hr1 f - P) (polydiscRadialPoint s θ)‖ ^ p ∂polydiscTorusMeasure d
            ≤ ∫ _θ, (ε / 2) ^ p ∂polydiscTorusMeasure d := by
              refine integral_mono ?_ (integrable_const _) fun θ ↦
                Real.rpow_le_rpow (_root_.norm_nonneg _)
                  (hP_diff _ (polydiscRadialPoint_mem_unitPolydisc hs θ)) hp0.le
              exact (((radDil hr0 hr1 f - P).continuousOn.comp_continuous
                (continuous_polydiscRadialPoint s)
                (polydiscRadialPoint_mem_unitPolydisc hs)).norm.rpow_const fun _ ↦
                  Or.inr hp0.le).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
        _ = (ε / 2) ^ p := by simp
    calc
      ‖radDil hr0 hr1 f - P‖ = (‖radDil hr0 hr1 f - P‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ ((ε / 2) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
      _ = ε / 2 := by
            rw [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact ⟨S, c, hnorm_le.trans_lt (half_lt_self hε)⟩

/-- Extended-nonnegative product Stolz oscillation of `F : (Fin d → ℂ) → ℂ` at boundary angle
`θ : Fin d → AddCircle (1 : ℝ)` with aperture `β : Fin d → ℝ`. -/
noncomputable def stolzOsc {d : ℕ} (F : (Fin d → ℂ) → ℂ) (β : Fin d → ℝ)
    (θ : Fin d → AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨅ N : ℕ, ⨆ (w₁ : Fin d → ℂ) (_ : w₁ ∈ productStolzCone β θ)
    (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w₁ i‖)
    (w₂ : Fin d → ℂ) (_ : w₂ ∈ productStolzCone β θ)
    (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w₂ i‖), ‖F w₁ - F w₂‖ₑ

private lemma measurable_stolzOsc {d : ℕ} (F : (Fin d → ℂ) → ℂ) (β : Fin d → ℝ) :
    Measurable (stolzOsc F β) := by
  refine Measurable.iInf fun N ↦ measurable_of_Ioi fun lam ↦ IsOpen.measurableSet ?_
  have heq : (fun θ ↦ ⨆ (w₁ : Fin d → ℂ) (_ : w₁ ∈ productStolzCone β θ)
      (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w₁ i‖)
      (w₂ : Fin d → ℂ) (_ : w₂ ∈ productStolzCone β θ)
      (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w₂ i‖), ‖F w₁ - F w₂‖ₑ) ⁻¹' Set.Ioi lam =
      ⋃ (w₁ : Fin d → ℂ) (_ : w₁ ∈ unitPolydisc d) (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w₁ i‖)
        (w₂ : Fin d → ℂ) (_ : w₂ ∈ unitPolydisc d) (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w₂ i‖)
        (_ : lam < ‖F w₁ - F w₂‖ₑ),
        (⋂ i : Fin d, {θ : Fin d → AddCircle (1 : ℝ) |
          ‖w₁ i - circleChar (θ i)‖ < β i * (1 - ‖w₁ i‖)}) ∩
        (⋂ i : Fin d, {θ : Fin d → AddCircle (1 : ℝ) |
          ‖w₂ i - circleChar (θ i)‖ < β i * (1 - ‖w₂ i‖)}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_iSup_iff, mem_productStolzCone_iff, exists_prop,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w₁, ⟨hw₁, hc₁⟩, hr₁, w₂, ⟨hw₂, hc₂⟩, hr₂, hlt⟩
      exact ⟨w₁, hw₁, hr₁, w₂, hw₂, hr₂, hlt, hc₁, hc₂⟩
    · rintro ⟨w₁, hw₁, hr₁, w₂, hw₂, hr₂, hlt, hc₁, hc₂⟩
      exact ⟨w₁, ⟨hw₁, hc₁⟩, hr₁, w₂, ⟨hw₂, hc₂⟩, hr₂, hlt⟩
  rw [heq]
  refine isOpen_iUnion fun w₁ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_iUnion fun w₂ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_const.sub (continuous_circleChar.comp (continuous_apply i))).norm)
        continuous_const
  · exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_const.sub (continuous_circleChar.comp (continuous_apply i))).norm)
        continuous_const

private lemma stolzOsc_eq_zero_of_monomial_sum {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) (β : Fin d → ℝ)
    (θ : Fin d → AddCircle (1 : ℝ)) :
    stolzOsc (⇑(∑ α ∈ S, c α • monomial p d α)) β θ = 0 := by
  let Q : (Fin d → ℂ) → ℂ := fun z ↦ ∑ α ∈ S, c α * ∏ i : Fin d, z i ^ α i
  have hQ_cont : Continuous Q := by fun_prop
  have hQ_eq : ∀ z ∈ unitPolydisc d, (∑ α ∈ S, c α • monomial p d α) z = Q z := fun z hz ↦ by
    have hgen : ∀ U : Finset (Fin d → ℕ),
        (∑ α ∈ U, c α • monomial p d α) z = ∑ α ∈ U, c α * ∏ i : Fin d, z i ^ α i := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply,
          monomial_apply_of_mem a hz, ih]
    exact hgen S
  let ζ : Fin d → ℂ := fun i ↦ circleChar (θ i)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hQ_cont.continuousAt (x := ζ))
    ((ε : ℝ) / 2) (half_pos hε)
  set B : ℝ := 1 + ∑ i : Fin d, |β i|
  have hB_pos : 0 < B := by dsimp [B]; positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ_pos hB_pos)
  refine iInf_le_of_le N (iSup₂_le fun w₁ hw₁ ↦ iSup_le fun hw₁_rad ↦
    iSup₂_le fun w₂ hw₂ ↦ iSup_le fun hw₂_rad ↦ ?_)
  have hnear : ∀ w ∈ productStolzCone β θ, (∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w i‖) →
      dist w ζ < δ := fun w hw hw_rad ↦ by
    rw [dist_pi_lt_iff hδ_pos]
    intro i
    have h1w : 1 - ‖w i‖ < 1 / ((N : ℝ) + 2) := by linarith [hw_rad i]
    have hβi : ‖w i - ζ i‖ < β i * (1 - ‖w i‖) := hw.2 i
    have h1w_nn : 0 ≤ 1 - ‖w i‖ := sub_nonneg.mpr (mem_unitPolydisc_iff.mp hw.1 i).le
    calc
      dist (w i) (ζ i) = ‖w i - ζ i‖ := dist_eq_norm _ _
      _ < β i * (1 - ‖w i‖) := hβi
      _ ≤ B * (1 - ‖w i‖) := by
          refine mul_le_mul_of_nonneg_right ?_ h1w_nn
          have hle : |β i| ≤ ∑ j : Fin d, |β j| :=
            Finset.single_le_sum (f := fun j : Fin d ↦ |β j|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ i)
          dsimp [B]; linarith [le_abs_self (β i)]
      _ ≤ B * (1 / ((N : ℝ) + 2)) := mul_le_mul_of_nonneg_left h1w.le hB_pos.le
      _ < B * (δ / B) := by
          refine mul_lt_mul_of_pos_left ?_ hB_pos
          have hlt : (1 : ℝ) / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          exact hlt.trans (by simpa [one_div] using hN)
      _ = δ := mul_div_cancel₀ δ hB_pos.ne'
  rw [hQ_eq w₁ hw₁.1, hQ_eq w₂ hw₂.1]
  have h1 : dist (Q w₁) (Q ζ) < (ε : ℝ) / 2 := hδ (hnear w₁ hw₁ hw₁_rad)
  have h2 : dist (Q w₂) (Q ζ) < (ε : ℝ) / 2 := hδ (hnear w₂ hw₂ hw₂_rad)
  have htri : ‖Q w₁ - Q w₂‖ ≤ (ε : ℝ) := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ (Q ζ)).trans (by linarith)
  calc
    ‖Q w₁ - Q w₂‖ₑ = ENNReal.ofReal ‖Q w₁ - Q w₂‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal htri
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

private lemma stolzOsc_le_two_mul_maximal {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d) (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ)
    {β : Fin d → ℝ} (θ : Fin d → AddCircle (1 : ℝ)) :
    stolzOsc f β θ ≤ 2 * productStolzMaximalE β (f - ∑ α ∈ S, c α • monomial p d α) θ := by
  let P : PolydiscHardy p d := ∑ α ∈ S, c α • monomial p d α
  have hP0 : stolzOsc P β θ = 0 := stolzOsc_eq_zero_of_monomial_sum S c β θ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : stolzOsc P β θ < (ε : ℝ≥0∞) := by simp [hP0, hε]
  obtain ⟨N, hN⟩ := iInf_lt_iff.mp hlt
  refine iInf_le_of_le N (iSup₂_le fun w₁ hw₁ ↦ iSup_le fun hw₁_rad ↦
    iSup₂_le fun w₂ hw₂ ↦ iSup_le fun hw₂_rad ↦ ?_)
  have htri : ‖f w₁ - f w₂‖ₑ ≤ ‖(f - P) w₁‖ₑ + ‖(f - P) w₂‖ₑ + ‖P w₁ - P w₂‖ₑ := by
    have hsp : f w₁ - f w₂ = ((f - P) w₁ - (f - P) w₂) + (P w₁ - P w₂) := by
      simp only [sub_apply]; ring
    rw [hsp]
    exact (eNorm_add_le _ _).trans (add_le_add eNorm_sub_le le_rfl)
  have hm₁ : ‖(f - P) w₁‖ₑ ≤ productStolzMaximalE β (f - P) θ :=
    enorm_apply_le_productStolzMaximalE (f - P) hw₁
  have hm₂ : ‖(f - P) w₂‖ₑ ≤ productStolzMaximalE β (f - P) θ :=
    enorm_apply_le_productStolzMaximalE (f - P) hw₂
  have hP_le : ‖P w₁ - P w₂‖ₑ ≤ (ε : ℝ≥0∞) := by
    have hle : ‖P w₁ - P w₂‖ₑ ≤
        ⨆ (v₁ : Fin d → ℂ) (_ : v₁ ∈ productStolzCone β θ)
          (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖v₁ i‖)
          (v₂ : Fin d → ℂ) (_ : v₂ ∈ productStolzCone β θ)
          (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖v₂ i‖), ‖P v₁ - P v₂‖ₑ :=
      le_iSup₂_of_le w₁ hw₁ <| le_iSup_of_le hw₁_rad <|
        le_iSup₂_of_le w₂ hw₂ <| le_iSup_of_le hw₂_rad le_rfl
    exact hle.trans hN.le
  calc
    ‖f w₁ - f w₂‖ₑ ≤ ‖(f - P) w₁‖ₑ + ‖(f - P) w₂‖ₑ + ‖P w₁ - P w₂‖ₑ := htri
    _ ≤ productStolzMaximalE β (f - P) θ + productStolzMaximalE β (f - P) θ + (ε : ℝ≥0∞) := by
          gcongr
    _ = 2 * productStolzMaximalE β (f - P) θ + (ε : ℝ≥0∞) := by rw [two_mul]

private lemma ae_stolzOsc_eq_zero_of_mem_closure {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d)
    (hf : f ∈ closure (Submodule.span ℂ (Set.range (monomial p d)) : Set (PolydiscHardy p d)))
    {β : Fin d → ℝ} (hβ : ∀ i, 0 ≤ β i) :
    ∀ᵐ θ : Fin d → AddCircle (1 : ℝ) ∂polydiscTorusMeasure d, stolzOsc f β θ = 0 := by
  have hp0 : 0 < p := Fact.out
  set μ := polydiscTorusMeasure d
  have hmeas_zero : ∀ k : ℕ, μ {θ | (((k : ℝ≥0∞) + 1)⁻¹) ≤ stolzOsc f β θ} = 0 := by
    intro k
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    set δ : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
    have hδ_pos : 0 < δ := ENNReal.inv_pos.mpr (by simp)
    have hδ_ne_top : δ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
    set K : ℝ≥0∞ := ∏ i : Fin d, ENNReal.ofReal (131072 * (1 + 2 * β i) ^ 4)
    have hK_ne_top : K ≠ ⊤ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    set C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * K
    have hC_ne_top : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
      hK_ne_top
    have hδp_pos : 0 < δ ^ p := ENNReal.rpow_pos hδ_pos hδ_ne_top
    have hδp_ne_top : δ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hδ_ne_top
    set η : ℝ≥0∞ := (ε : ℝ≥0∞) / (C * (δ ^ p)⁻¹ + 1)
    have hη_pos : 0 < η := ENNReal.div_pos (by exact_mod_cast hε.ne')
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hC_ne_top (ENNReal.inv_ne_top.mpr hδp_pos.ne'),
        by simp⟩)
    have hη_ne_top : η ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    set r_err : ℝ := (η.toReal) ^ (1 / p)
    have hr_pos : 0 < r_err := Real.rpow_pos_of_pos (ENNReal.toReal_pos hη_pos.ne' hη_ne_top) _
    obtain ⟨P, hP_dist, hP_mem⟩ :=
      mem_closure_iff_nhds.mp hf {g | ‖f - g‖ < r_err} ((nhds_hasBasis f).mem_of_mem hr_pos)
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hP_mem
    obtain ⟨c_fin, hc_fin⟩ := hP_mem
    classical
    let S : Finset (Fin d → ℕ) := c_fin.support
    let c : (Fin d → ℕ) → ℂ := fun α ↦ c_fin α
    have hP_eq : P = ∑ α ∈ S, c α • monomial p d α := by rw [← hc_fin, Finsupp.sum]
    have hosc_le : ∀ θ, stolzOsc f β θ ^ p ≤
        (2 : ℝ≥0∞) ^ p * productStolzMaximalE β (f - P) θ ^ p := fun θ ↦ by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hP_eq]
      exact ENNReal.rpow_le_rpow (stolzOsc_le_two_mul_maximal f S c θ) hp0.le
    have hmax_int : ∫⁻ θ, productStolzMaximalE β (f - P) θ ^ p ∂μ ≤
        K * ENNReal.ofReal (‖f - P‖ ^ p) :=
      lintegral_productStolzMaximalE_rpow_le (f - P) hβ
    have hlint : ∫⁻ θ, stolzOsc f β θ ^ p ∂μ ≤ C * ENNReal.ofReal (‖f - P‖ ^ p) := calc
      ∫⁻ θ, stolzOsc f β θ ^ p ∂μ
          ≤ ∫⁻ θ, (2 : ℝ≥0∞) ^ p * productStolzMaximalE β (f - P) θ ^ p ∂μ :=
            lintegral_mono hosc_le
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ θ, productStolzMaximalE β (f - P) θ ^ p ∂μ :=
            lintegral_const_mul' ((2 : ℝ≥0∞) ^ p) (fun θ ↦ productStolzMaximalE β (f - P) θ ^ p)
              (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
      _ ≤ (2 : ℝ≥0∞) ^ p * (K * ENNReal.ofReal (‖f - P‖ ^ p)) :=
            mul_le_mul_right hmax_int ((2 : ℝ≥0∞) ^ p)
      _ = C * ENNReal.ofReal (‖f - P‖ ^ p) := by rw [← mul_assoc]
    have hmarkov : δ ^ p * μ {θ | δ ≤ stolzOsc f β θ} ≤ ∫⁻ θ, stolzOsc f β θ ^ p ∂μ := by
      have hset : {θ | δ ≤ stolzOsc f β θ} ⊆ {θ | δ ^ p ≤ stolzOsc f β θ ^ p} := fun θ hθ ↦
        ENNReal.rpow_le_rpow hθ hp0.le
      exact (mul_le_mul_right (measure_mono hset) _).trans
        (mul_meas_ge_le_lintegral₀ ((measurable_stolzOsc f β).pow_const p).aemeasurable (δ ^ p))
    have hdist_rpow : ENNReal.ofReal (‖f - P‖ ^ p) ≤ η := by
      have hlt : ‖f - P‖ < r_err := hP_dist
      have hpow : ‖f - P‖ ^ p ≤ r_err ^ p := Real.rpow_le_rpow (norm_nonneg _) hlt.le hp0.le
      have hrp : r_err ^ p = η.toReal := by
        dsimp [r_err]
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [hrp] at hpow
      calc
        ENNReal.ofReal (‖f - P‖ ^ p) ≤ ENNReal.ofReal η.toReal := ENNReal.ofReal_le_ofReal hpow
        _ = η := ENNReal.ofReal_toReal hη_ne_top
    calc
      μ {θ | δ ≤ stolzOsc f β θ}
          = (δ ^ p)⁻¹ * (δ ^ p * μ {θ | δ ≤ stolzOsc f β θ}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hδp_pos.ne' hδp_ne_top, one_mul]
      _ ≤ (δ ^ p)⁻¹ * (C * ENNReal.ofReal (‖f - P‖ ^ p)) := mul_le_mul_right (hmarkov.trans hlint) _
      _ = (C * (δ ^ p)⁻¹) * ENNReal.ofReal (‖f - P‖ ^ p) := by ring
      _ ≤ (C * (δ ^ p)⁻¹) * η := mul_le_mul_right hdist_rpow _
      _ ≤ (C * (δ ^ p)⁻¹ + 1) * η := mul_le_mul_of_nonneg_right (le_add_right le_rfl) bot_le
      _ ≤ (ε : ℝ≥0∞) := ENNReal.mul_div_le
  have hnull : μ {θ | stolzOsc f β θ ≠ 0} = 0 := by
    have hsub : {θ | stolzOsc f β θ ≠ 0} ⊆
        ⋃ k : ℕ, {θ | (((k : ℝ≥0∞) + 1)⁻¹) ≤ stolzOsc f β θ} := by
      intro θ hθ
      change stolzOsc f β θ ≠ 0 at hθ
      have hpos : 0 < stolzOsc f β θ := pos_iff_ne_zero.mpr hθ
      rcases eq_or_ne (stolzOsc f β θ) ⊤ with htop | hne
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩; simp [htop]
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hne)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        change (((k : ℝ≥0∞) + 1)⁻¹) ≤ stolzOsc f β θ
        rw [← ENNReal.ofReal_toReal hne, show (((k : ℝ≥0∞) + 1)⁻¹) =
          ENNReal.ofReal ((k : ℝ) + 1)⁻¹ by
            rw [ENNReal.ofReal_inv_of_pos (by positivity),
              ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]]
        exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hk.le)
    exact measure_mono_null hsub (measure_iUnion_null hmeas_zero)
  exact ae_iff.mpr (by simpa [Classical.not_not] using hnull)

/-- Any `f : PolydiscHardy p d` lying in the closure of the span of `monomial p d` admits a
simultaneous unrestricted product nontangential boundary limit a.e. on `Fin d → AddCircle 1`. -/
theorem ae_nontangential_of_mem_closure_span_monomial {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d)
    (hf : f ∈ closure (Submodule.span ℂ (Set.range (monomial p d)) : Set (PolydiscHardy p d))) :
    ∀ᵐ θ : Fin d → AddCircle (1 : ℝ) ∂polydiscTorusMeasure d,
      ∃ L : ℂ, ∀ β : Fin d → ℝ, (∀ i, 0 < β i) →
        Tendsto f (𝓝[productStolzCone β θ] (fun i ↦ circleChar (θ i))) (𝓝 L) := by
  have hall : ∀ k : ℕ, ∀ᵐ θ : Fin d → AddCircle (1 : ℝ) ∂polydiscTorusMeasure d,
      stolzOsc f (fun _ ↦ (k : ℝ) + 2) θ = 0 :=
    fun k ↦ ae_stolzOsc_eq_zero_of_mem_closure f hf (fun _ ↦ by positivity)
  filter_upwards [ae_all_iff.mpr hall] with θ hθ
  let ζ : Fin d → ℂ := fun i ↦ circleChar (θ i)
  have hneBot : ∀ k : ℕ, (𝓝[productStolzCone (fun _ ↦ (k : ℝ) + 2) θ] ζ).NeBot := by
    intro k
    refine _root_.mem_closure_iff_nhdsWithin_neBot.mp ?_
    refine mem_closure_iff_seq_limit.mpr ⟨fun m ↦ polydiscRadialPoint
      (fun _ ↦ 1 - 1 / ((m : ℝ) + 2)) θ, fun m ↦ ?_, ?_⟩
    · refine polydiscRadialPoint_mem_productStolzCone (fun _ ↦ by linarith) (fun _ ↦ ?_) θ
      have h1 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun m ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring)
      rw [sub_zero] at h1
      have hm :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const (circleChar (θ i))
      simpa [polydiscRadialPoint_apply, circleChar_def, ζ] using hm
  have hcauchy : ∀ k : ℕ,
      Cauchy (Filter.map f (𝓝[productStolzCone (fun _ ↦ (k : ℝ) + 2) θ] ζ)) := by
    intro k
    have hnb : (𝓝[productStolzCone (fun _ ↦ (k : ℝ) + 2) θ] ζ).NeBot := hneBot k
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hlt : stolzOsc f (fun _ ↦ (k : ℝ) + 2) θ < ENNReal.ofReal (ε / 2) := by
      simp [hθ k, hε]
    obtain ⟨N, hN⟩ := iInf_lt_iff.mp hlt
    let U : Set (Fin d → ℂ) := productStolzCone (fun _ ↦ (k : ℝ) + 2) θ ∩
      {w : Fin d → ℂ | ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w i‖}
    have hU : U ∈ 𝓝[productStolzCone (fun _ ↦ (k : ℝ) + 2) θ] ζ := by
      refine Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds ?_)
      have hopen : IsOpen {w : Fin d → ℂ | ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w i‖} := by
        have heq : {w : Fin d → ℂ | ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖w i‖} =
            ⋂ i : Fin d, {w : Fin d → ℂ | 1 - 1 / ((N : ℝ) + 2) < ‖w i‖} := by
          ext w; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i ↦
          isOpen_lt continuous_const (continuous_norm.comp (continuous_apply i))
      refine hopen.mem_nhds fun i ↦ ?_
      have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
      simpa [ζ, norm_circleChar] using h1
    refine ⟨f '' U, Filter.image_mem_map hU, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hle : ‖f x - f y‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
      have hsup : ‖f x - f y‖ₑ ≤
          ⨆ (v₁ : Fin d → ℂ) (_ : v₁ ∈ productStolzCone (fun _ ↦ (k : ℝ) + 2) θ)
            (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖v₁ i‖)
            (v₂ : Fin d → ℂ) (_ : v₂ ∈ productStolzCone (fun _ ↦ (k : ℝ) + 2) θ)
            (_ : ∀ i, 1 - 1 / ((N : ℝ) + 2) < ‖v₂ i‖), ‖f v₁ - f v₂‖ₑ :=
        le_iSup₂_of_le x hx.1 <| le_iSup_of_le hx.2 <|
          le_iSup₂_of_le y hy.1 <| le_iSup_of_le hy.2 le_rfl
      exact hsup.trans hN.le
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at hle
    rw [dist_eq_norm]
    exact hle.trans_lt (half_lt_self hε)
  have hex : ∀ k : ℕ, ∃ L : ℂ,
      Tendsto f (𝓝[productStolzCone (fun _ ↦ (k : ℝ) + 2) θ] ζ) (𝓝 L) := fun k ↦
    cauchy_map_iff_exists_tendsto.mp (hcauchy k)
  obtain ⟨L, hL0⟩ := hex 0
  refine ⟨L, fun β hβ ↦ ?_⟩
  have hbound : ∃ k : ℕ, ∀ i : Fin d, β i ≤ (k : ℝ) + 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨k, hk⟩ := exists_nat_gt (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ β)
      refine ⟨k, fun i ↦ ?_⟩
      have h1 : β i ≤ Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ β :=
        Finset.le_sup' β (Finset.mem_univ i)
      linarith
  obtain ⟨k, hk⟩ := hbound
  obtain ⟨Lk, hLk⟩ := hex k
  have hsub0 : productStolzCone (fun _ ↦ ((0 : ℕ) : ℝ) + 2) θ ⊆
      productStolzCone (fun _ ↦ (k : ℝ) + 2) θ := fun w hw ↦ ⟨hw.1, fun i ↦
    (hw.2 i).trans_le (mul_le_mul_of_nonneg_right (by
      dsimp only
      simp only [Nat.cast_zero, zero_add]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith)
      (sub_pos.mpr (mem_unitPolydisc_iff.mp hw.1 i)).le)⟩
  have hnb0 : (𝓝[productStolzCone (fun _ ↦ ((0 : ℕ) : ℝ) + 2) θ] ζ).NeBot := hneBot 0
  have heq_L : Lk = L := tendsto_nhds_unique (hLk.mono_left (nhdsWithin_mono ζ hsub0)) hL0
  subst heq_L
  have hsub_β : productStolzCone β θ ⊆ productStolzCone (fun _ ↦ (k : ℝ) + 2) θ := fun w hw ↦
    ⟨hw.1, fun i ↦ (hw.2 i).trans_le (mul_le_mul_of_nonneg_right (hk i)
      (sub_pos.mpr (mem_unitPolydisc_iff.mp hw.1 i)).le)⟩
  exact hLk.mono_left (nhdsWithin_mono ζ hsub_β)

end MonomialApproxAndStolzOsc

/-! ### 2. One-Dimensional Parseval and Blaschke–Montel Radial Limits -/

section OneDimRadialLimits

private lemma hasSum_integral_norm_sq_of_hasSum_pow {b : ℕ → ℂ} {f : AddCircle (1 : ℝ) → ℂ}
    (hb : Summable (fun n ↦ ‖b n‖))
    (hf : ∀ θ : AddCircle (1 : ℝ), HasSum (fun n : ℕ ↦ circleChar θ ^ n * b n) (f θ)) :
    HasSum (fun n : ℕ ↦ ‖b n‖ ^ 2)
      (∫ θ : AddCircle (1 : ℝ), ‖f θ‖ ^ 2 ∂unitCircleMeasure) := by
  let S : ℕ → AddCircle (1 : ℝ) → ℂ := fun N θ ↦ ∑ n ∈ Finset.range N, circleChar θ ^ n * b n
  have hSN_int : ∀ N : ℕ,
      ∫ θ : AddCircle (1 : ℝ), ‖S N θ‖ ^ 2 ∂unitCircleMeasure =
        ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 := by
    intro N
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        ‖S N θ‖ ^ 2 = (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
            (starRingEnd ℂ (b m) * b n)).re := fun θ ↦ by
      have hinner : ((‖S N θ‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (S N θ) * S N θ := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [← Complex.ofReal_re (‖S N θ‖ ^ 2), hinner]
      congr 1
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul]; ring
    simp_rw [hpt]
    have hint_c : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
            (starRingEnd ℂ (b m) * b n)) unitCircleMeasure :=
      (continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun n _ ↦
        ((continuous_circleChar.pow n).mul
          (Complex.continuous_conj.comp (continuous_circleChar.pow m))).mul
          continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm := Complex.reCLM.integral_comp_comm hint_c
    change ∫ θ : AddCircle (1 : ℝ), (Complex.reCLM _ ) ∂unitCircleMeasure = _
    rw [hcomm]
    have hsum_int :
        (∫ θ : AddCircle (1 : ℝ), ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
            (starRingEnd ℂ (b m) * b n) ∂unitCircleMeasure) =
        ∑ m ∈ Finset.range N, ((‖b m‖ ^ 2 : ℝ) : ℂ) := by
      have ho : ∀ m ∈ Finset.range N, Integrable (fun θ : AddCircle (1 : ℝ) ↦
          ∑ n ∈ Finset.range N, (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
            (starRingEnd ℂ (b m) * b n)) unitCircleMeasure := fun m _ ↦
        (continuous_finsetSum _ fun n _ ↦
          ((continuous_circleChar.pow n).mul
            (Complex.continuous_conj.comp (continuous_circleChar.pow m))).mul
            continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ ho]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hi : ∀ n ∈ Finset.range N, Integrable (fun θ : AddCircle (1 : ℝ) ↦
          (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
            (starRingEnd ℂ (b m) * b n)) unitCircleMeasure := fun n _ ↦
        (((continuous_circleChar.pow n).mul
          (Complex.continuous_conj.comp (continuous_circleChar.pow m))).mul
          continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ hi]
      have hterm : ∀ n ∈ Finset.range N,
          (∫ θ : AddCircle (1 : ℝ), (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
            (starRingEnd ℂ (b m) * b n) ∂unitCircleMeasure) =
          if n = m then ((‖b m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n _ ↦ by
        rw [integral_mul_const]
        have hchar : ∀ θ : AddCircle (1 : ℝ),
            circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m) =
              AddCircle.fourier (T := 1) ((n : ℤ) - m) θ := fun θ ↦ by
          rw [← Complex.star_def, star_pow, ← circleChar_inv, inv_pow, ← circleChar_zpow,
            sub_eq_add_neg, zpow_add₀ (circleChar_ne_zero θ), zpow_neg, zpow_natCast, zpow_natCast]
        have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        simp_rw [hchar]
        rw [unitCircleMeasure_def, AddCircle.integral_fourier_haarAddCircle]
        by_cases hnm : n = m
        · subst hnm
          simp only [sub_self, ↓reduceIte, one_mul]
          rw [Complex.conj_mul', Complex.ofReal_pow]
        · have hne : (n : ℤ) - m ≠ 0 := by omega
          simp [hne, hnm]
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_eq_single m (fun n _ hne ↦ by simp [hne]) (fun hnot ↦ absurd hm hnot)]
      simp
    rw [hsum_int, ← Complex.ofReal_sum]
    rfl
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
  simp_rw [← hSN_int]
  set B : ℝ := (∑' n : ℕ, ‖b n‖) ^ 2
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
  · intro N
    exact ((continuous_finsetSum _ fun n _ ↦
      (continuous_circleChar.pow n).mul continuous_const).norm.pow 2).aestronglyMeasurable
  · intro N
    refine Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖S N θ‖ ≤ ∑' n : ℕ, ‖b n‖ := by
      calc
        ‖S N θ‖ ≤ ∑ n ∈ Finset.range N, ‖circleChar θ ^ n * b n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖b n‖ := Finset.sum_congr rfl fun n _ ↦ by
              rw [norm_mul, norm_pow, norm_circleChar, one_pow, one_mul]
        _ ≤ ∑' n : ℕ, ‖b n‖ := hb.sum_le_tsum _ fun _ _ ↦ _root_.norm_nonneg _
    exact pow_le_pow_left₀ (_root_.norm_nonneg _) hle 2
  · refine Eventually.of_forall fun θ ↦ ((hf θ).tendsto_sum_nat.norm).pow 2

private lemma polydiscTorusMeasure_one_eq_map :
    polydiscTorusMeasure 1 =
      Measure.map (fun θ : AddCircle (1 : ℝ) ↦ (fun _ : Fin 1 ↦ θ)) unitCircleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [polydiscTorusMeasure_def, unitCircleMeasure_def]
  have hmp := (measurePreserving_piUnique
    (fun _ : Fin 1 ↦ (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))).symm
  have hmap_eq : (⇑(MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ AddCircle (1 : ℝ))).symm :
      AddCircle (1 : ℝ) → Fin 1 → AddCircle (1 : ℝ)) = fun θ _ ↦ θ := by
    ext θ i; simp [Unique.eq_default i]
  rw [← hmp.map_eq, hmap_eq]

private lemma polydiscRadialMean_oneD_eq_complex (p : ℝ) {F : ℂ → ℂ} {r : ℝ} (_hr0 : 0 ≤ r)
    (_hr1 : r < 1)
    (hcont : Continuous fun φ : AddCircle (1 : ℝ) ↦ ‖F ((r : ℂ) * circleChar φ)‖ ^ p) :
    polydiscRadialMean p (fun z : Fin 1 → ℂ ↦ F (z 0)) (fun _ ↦ r) =
      ∫ θ : AddCircle (1 : ℝ), ‖F ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure := by
  have hmeas : Measurable (fun θ : AddCircle (1 : ℝ) ↦ (fun _ : Fin 1 ↦ θ)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have heq : (fun φ : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖F (polydiscRadialPoint (fun _ ↦ r) φ 0)‖ ^ p) =
      fun φ ↦ ‖F ((r : ℂ) * circleChar (φ 0))‖ ^ p := by
    ext φ; simp [polydiscRadialPoint_apply, circleChar_def]
  have hcont_pi : Continuous fun φ : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖F ((r : ℂ) * circleChar (φ 0))‖ ^ p := hcont.comp (continuous_apply 0)
  rw [polydiscRadialMean_def, polydiscTorusMeasure_one_eq_map, heq,
    integral_map hmeas.aemeasurable hcont_pi.aestronglyMeasurable]

private lemma parseval_oneD (g : PolydiscHardy 2 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    have : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
    HasSum (fun n : ℕ ↦ s ^ (2 * n) * ‖taylorCoeffCLM 2 1 (fun _ ↦ n) g‖ ^ 2)
      (polydiscRadialMean 2 g (fun _ ↦ s)) := by
  have h2pos : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
  let a : ℕ → ℂ := fun n ↦ taylorCoeffCLM 2 1 (fun _ ↦ n) g
  set ρ : ℝ := (s + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hsρ : s < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  set M : ℝ := ((1 + ρ) / (1 - ρ)) ^ (1 / (2 : ℝ)) * ‖g‖
  have hsub_ρ : (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) ρ) ⊆ unitPolydisc 1 :=
    fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hz i trivial : ‖z i‖ ≤ ρ).trans_lt hρ1
  have hbd_sphere : ∀ ζ ∈ Set.univ.pi (fun _ : Fin 1 ↦ Metric.sphere (0 : ℂ) ρ), ‖g ζ‖ ≤ M :=
    fun ζ hζ ↦ by
      simpa [M] using norm_eval_le_of_le g hρ0.le hρ1 fun i ↦ by
        have hi := hζ i trivial; rw [mem_sphere_zero_iff_norm] at hi; exact hi.le
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ M * ρ⁻¹ ^ n := fun n ↦ by
    have hc := Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc 1) g.differentiableOn
      (c := (0 : Fin 1 → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub_ρ hbd_sphere (fun _ ↦ n)
    simpa [a] using hc
  have hb_sum : Summable (fun n : ℕ ↦ ‖((s ^ n : ℝ) : ℂ) * a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ _root_.norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg hs0 hρ0.le) ((div_lt_one hρ0).mpr hsρ)).mul_left M)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs0 n)]
    calc
      s ^ n * ‖a n‖ ≤ s ^ n * (M * ρ⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_left (ha_le n) (pow_nonneg hs0 n)
      _ = M * (s / ρ) ^ n := by rw [div_eq_mul_inv, mul_pow]; ring
  have hhas : ∀ θ : AddCircle (1 : ℝ),
      HasSum (fun n : ℕ ↦ circleChar θ ^ n * (((s ^ n : ℝ) : ℂ) * a n))
        (g (fun _ ↦ (s : ℂ) * circleChar θ)) := fun θ ↦ by
    have hz_ball : (fun _ : Fin 1 ↦ (s : ℂ) * circleChar θ) ∈
        Set.univ.pi fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) ρ := fun _ _ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0, norm_circleChar, mul_one]
      exact hsρ
    have hs_orig := Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc 1)
      g.differentiableOn (c := (0 : Fin 1 → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub_ρ hz_ball
    let e : ℕ ≃ (Fin 1 → ℕ) :=
      { toFun := fun n _ ↦ n
        invFun := fun α ↦ α 0
        left_inv := fun _ ↦ rfl
        right_inv := fun α ↦ funext fun i ↦ by fin_cases i; rfl }
    have he_apply : ∀ n : ℕ, e n = fun _ : Fin 1 ↦ n := fun _ ↦ rfl
    refine (e.hasSum_iff.mpr hs_orig).congr_fun fun n ↦ ?_
    simp only [he_apply, Function.comp_apply, Pi.zero_apply, sub_zero, smul_eq_mul, mul_pow,
      Complex.ofReal_pow, a, taylorCoeffCLM_apply, Fin.prod_univ_one]
    ring
  have hpars := hasSum_integral_norm_sq_of_hasSum_pow hb_sum hhas
  have hcont : Continuous fun φ : AddCircle (1 : ℝ) ↦ ‖g (fun _ ↦ (s : ℂ) * circleChar φ)‖ ^ 2 :=
    ((g.continuousOn.comp_continuous (continuous_pi fun _ ↦ continuous_circleChar.const_mul (s : ℂ))
      fun φ ↦ mem_unitPolydisc_iff.mpr fun _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_circleChar, mul_one]
        exact hs1).norm).pow 2
  have hmean_eq : polydiscRadialMean 2 g (fun _ ↦ s) =
      ∫ θ : AddCircle (1 : ℝ), ‖g (fun _ ↦ (s : ℂ) * circleChar θ)‖ ^ 2 ∂unitCircleMeasure := by
    have hg_eq : (fun z : Fin 1 → ℂ ↦ g (fun _ ↦ z 0)) = g := funext fun z ↦ by
      congr 1; ext i; fin_cases i; rfl
    have h := polydiscRadialMean_oneD_eq_complex 2 (F := fun w ↦ g (fun _ ↦ w)) hs0 hs1
      (by simpa only [Real.rpow_two] using hcont)
    simpa only [Real.rpow_two, hg_eq] using h
  rw [← hmean_eq] at hpars
  refine hpars.congr_fun fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs0 n), mul_pow, ← pow_mul,
    mul_comm n 2]

/-- Strong radial convergence in `PolydiscHardy 2 1`. -/
theorem tendsto_radDil_two_oneD (f : PolydiscHardy 2 1) :
    have : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil hr.1 hr.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  have h2pos : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
  let a : ℕ → ℂ := fun n ↦ taylorCoeffCLM 2 1 (fun _ ↦ n) f
  have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 ≤ ‖f‖ ^ 2 := fun N ↦ by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      simpa using ((by fun_prop : Continuous fun s : ℝ ↦
        ∑ n ∈ Finset.range N, s ^ (2 * n) * ‖a n‖ ^ 2).tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
    exact ((parseval_oneD f hs0.le hs1).summable.sum_le_tsum _ fun _ _ ↦ by positivity).trans
      ((parseval_oneD f hs0.le hs1).tsum_eq.symm ▸ by
        simpa only [Real.rpow_two] using
          polydiscRadialMean_le_norm_rpow f fun _ ↦ ⟨hs0.le, hs1⟩)
  have ha_sq_sum : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin_le
  have htsum_tend : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp ha_sq_sum.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε))
    have htail : ∑' n : ℕ, ‖a (n + N)‖ ^ 2 < ε / 2 := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm] at h1
      have hsub_eq : (∑' n : ℕ, ‖a n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 =
          ∑' n : ℕ, ‖a (n + N)‖ ^ 2 := by
        linarith [ha_sq_sum.sum_add_tsum_nat_add N]
      rw [hsub_eq] at h1
      exact (le_abs_self _).trans_lt h1
    have hfin_lim : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2 := by
        fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    filter_upwards [Ico_mem_nhdsLT zero_lt_one, hfin_lim (Iio_mem_nhds (half_pos hε))] with r
      ⟨hr0, hr1⟩ hfin_lt
    change ∑ n ∈ Finset.range N, (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2 < ε / 2 at hfin_lt
    have hsplit : ∑' n : ℕ, (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2 =
        ∑ n ∈ Finset.range N, (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2 +
          ∑' n : ℕ, (1 - r ^ (n + N)) ^ 2 * ‖a (n + N)‖ ^ 2 := by
      have hsumm_r : Summable fun n : ℕ ↦ (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2 :=
        ha_sq_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
          have h1 : (1 - r ^ n) ^ 2 ≤ 1 := by
            have h0 : 0 ≤ r ^ n := pow_nonneg hr0 n
            have hle : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1.le
            nlinarith
          exact mul_le_of_le_one_left (sq_nonneg _) h1
      exact (hsumm_r.sum_add_tsum_nat_add N).symm
    have htail_r : ∑' n : ℕ, (1 - r ^ (n + N)) ^ 2 * ‖a (n + N)‖ ^ 2 ≤
        ∑' n : ℕ, ‖a (n + N)‖ ^ 2 := by
      have hsumm_shift : Summable fun n : ℕ ↦ ‖a (n + N)‖ ^ 2 :=
        (summable_nat_add_iff N).mpr ha_sq_sum
      refine (hsumm_shift.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_).tsum_le_tsum
        (fun n ↦ ?_) hsumm_shift
      · have h0 : 0 ≤ r ^ (n + N) := pow_nonneg hr0 _
        have hle : r ^ (n + N) ≤ 1 := pow_le_one₀ hr0 hr1.le
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      · have h0 : 0 ≤ r ^ (n + N) := pow_nonneg hr0 _
        have hle : r ^ (n + N) ≤ 1 := pow_le_one₀ hr0 hr1.le
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity), hsplit]
    linarith
  rw [nhds_hasBasis f |>.tendsto_right_iff]
  intro ε hε
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, htsum_tend (Iio_mem_nhds (sq_pos_of_pos hε))] with r
    ⟨hr0, hr1⟩ hsum_lt
  change ‖f - if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil hr.1 hr.2 f else f‖ < ε
  rw [dite_eq_left ⟨hr0, hr1⟩, norm_sub_rev]
  have hsq_le : ‖radDil hr0 hr1 f - f‖ ^ (2 : ℝ) ≤ ∑' n : ℕ, (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2 := by
    rw [norm_rpow_eq_iSup]
    have : Nonempty {s : Fin 1 → ℝ // ∀ i, s i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    have hs_const : s = fun _ ↦ s 0 := funext fun i ↦ by fin_cases i; rfl
    change polydiscRadialMean 2 (radDil hr0 hr1 f - f) s ≤ _
    rw [hs_const]
    have hpars := parseval_oneD (radDil hr0 hr1 f - f) (hs 0).1 (hs 0).2
    have hcoeff : ∀ n : ℕ, ‖taylorCoeffCLM 2 1 (fun _ ↦ n) (radDil hr0 hr1 f - f)‖ ^ 2 =
        (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2 := fun n ↦ by
      rw [map_sub, taylorCoeffCLM_dilate hr0 hr1 f]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
        ← Complex.ofReal_pow]
      have heq : ((r ^ n : ℝ) : ℂ) * a n - a n = -(((1 - r ^ n : ℝ) : ℂ) * a n) := by
        push_cast; ring
      rw [show taylorCoeffCLM 2 1 (fun _ ↦ n) f = a n from rfl, heq, _root_.norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)),
        mul_pow]
    have hterm_le : ∀ n : ℕ,
        s 0 ^ (2 * n) * ‖taylorCoeffCLM 2 1 (fun _ ↦ n) (radDil hr0 hr1 f - f)‖ ^ 2 ≤
          (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2 := fun n ↦ by
      rw [hcoeff n]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hs 0).1 (hs 0).2.le)
    have hsum_rhs : Summable (fun n : ℕ ↦ (1 - r ^ n) ^ 2 * ‖a n‖ ^ 2) :=
      ha_sq_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
        have hpow1 : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1.le
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [pow_nonneg hr0 n])
    rw [← hpars.tsum_eq]
    exact hpars.summable.tsum_le_tsum hterm_le hsum_rhs
  have hnorm_sq : ‖radDil hr0 hr1 f - f‖ ^ (2 : ℝ) < ε ^ 2 := hsq_le.trans_lt hsum_lt
  rw [Real.rpow_two] at hnorm_sq
  nlinarith [norm_nonneg (radDil hr0 hr1 f - f)]

private lemma mem_closure_span_monomial_two_oneD (f : PolydiscHardy 2 1) :
    have : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
    f ∈ closure (Submodule.span ℂ (Set.range (monomial 2 1)) : Set (PolydiscHardy 2 1)) := by
  have h2pos : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := (nhds_hasBasis f).mem_iff.mp hU
  obtain ⟨r, hr_mem, hr_dist⟩ := Filter.nonempty_of_mem <| Filter.inter_mem
    (Ioo_mem_nhdsLT zero_lt_one)
    ((nhds_hasBasis f).tendsto_right_iff.mp (tendsto_radDil_two_oneD f) (ε / 4)
      (by positivity : 0 < ε / 4))
  change ‖f - if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil hr.1 hr.2 f else f‖ < ε / 4 at hr_dist
  rw [dite_eq_left ⟨hr_mem.1.le, hr_mem.2⟩] at hr_dist
  obtain ⟨S, c, hc_dist⟩ := exists_monomial_sum_approx_radDil hr_mem.1.le hr_mem.2 f
    (ε := ε / 4) (by positivity)
  refine ⟨∑ α ∈ S, c α • monomial 2 1 α, hεU ?_, Submodule.sum_mem _ fun α _ ↦
    Submodule.smul_mem _ (c α) (Submodule.subset_span ⟨α, rfl⟩)⟩
  change ‖f - ∑ α ∈ S, c α • monomial 2 1 α‖ < ε
  exact (norm_sub_le_general f (radDil hr_mem.1.le hr_mem.2 f) _).trans_lt (by
    have hK : max (2 : ℝ) ((2 : ℝ) ^ (1 / (2 : ℝ) - 1)) = 2 := by
      have h1 : (2 : ℝ) ^ (1 / (2 : ℝ) - 1) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      simpa using h1
    rw [hK] at *
    linarith [hr_dist, hc_dist])

private lemma ae_tendsto_radial_two_oneD (f : PolydiscHardy 2 1) :
    ∀ᵐ θ : Fin 1 → AddCircle (1 : ℝ) ∂polydiscTorusMeasure 1,
      ∃ L : ℂ, Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  have h2pos : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
  filter_upwards [ae_nontangential_of_mem_closure_span_monomial f
    (mem_closure_span_monomial_two_oneD f)] with θ ⟨L, hL⟩
  refine ⟨L, (hL (fun _ ↦ 2) (fun _ ↦ zero_lt_two)).comp ?_⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hc : Continuous fun r : ℝ ↦ (r : ℂ) * circleChar (θ i) := by fun_prop
    simpa [polydiscRadialPoint_apply, circleChar_def] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact polydiscRadialPoint_mem_productStolzCone (fun _ ↦ one_lt_two) (fun _ ↦ hr) θ

private lemma integral_sq_le_one_add_integral_rpow {q : ℝ} (hq : 2 ≤ q) {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F (Metric.ball (0 : ℂ) 1)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∫ θ : AddCircle (1 : ℝ), ‖F ((s : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ∂unitCircleMeasure ≤
      1 + ∫ θ : AddCircle (1 : ℝ), ‖F ((s : ℂ) * circleChar θ)‖ ^ q ∂unitCircleMeasure := by
  have hcont2 : Continuous fun θ : AddCircle (1 : ℝ) ↦ ‖F ((s : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
    ((hF_cont.comp_continuous (continuous_circleChar.const_mul (s : ℂ)) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0,
        norm_circleChar, mul_one]; exact hs1).norm).rpow_const fun _ ↦ Or.inr zero_le_two
  have hcontq : Continuous fun θ : AddCircle (1 : ℝ) ↦ ‖F ((s : ℂ) * circleChar θ)‖ ^ q :=
    ((hF_cont.comp_continuous (continuous_circleChar.const_mul (s : ℂ)) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0,
        norm_circleChar, mul_one]; exact hs1).norm).rpow_const fun _ ↦ Or.inr (by positivity)
  calc
    ∫ θ, ‖F ((s : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ∂unitCircleMeasure
        ≤ ∫ θ, (1 + ‖F ((s : ℂ) * circleChar θ)‖ ^ q) ∂unitCircleMeasure := by
          refine integral_mono
            (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((integrable_const _).add (hcontq.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))) fun θ ↦ ?_
          rcases le_or_gt ‖F ((s : ℂ) * circleChar θ)‖ 1 with hle | hgt
          · have h1 : ‖F ((s : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ≤ 1 := by
              rw [Real.rpow_two]; exact pow_le_one₀ (_root_.norm_nonneg _) hle
            linarith [Real.rpow_nonneg (_root_.norm_nonneg (F ((s : ℂ) * circleChar θ))) q]
          · have h1 : ‖F ((s : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ≤
                ‖F ((s : ℂ) * circleChar θ)‖ ^ q := Real.rpow_le_rpow_of_exponent_le hgt.le hq
            linarith
    _ = 1 + ∫ θ, ‖F ((s : ℂ) * circleChar θ)‖ ^ q ∂unitCircleMeasure := by
          rw [integral_add (integrable_const _) (hcontq.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)), integral_const, probReal_univ, one_smul]

/-- Almost-everywhere radial convergence for every `f : PolydiscHardy p 1` and `0 < p < ∞`. -/
theorem ae_tendsto_radial_oneD {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 1) :
    ∀ᵐ θ : Fin 1 → AddCircle (1 : ℝ) ∂polydiscTorusMeasure 1,
      ∃ L : ℂ, Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  have hp0 : 0 < p := Fact.out
  rcases le_or_gt 2 p with hp2 | hp2
  · have hf2 : SatisfiesPolydiscHardyBound 2 1 f := by
      refine (satisfiesPolydiscHardyBound_iff 2 1 f).mpr ⟨1 + ‖f‖ ^ p, fun r hr ↦ ?_⟩
      have hF_diff : DifferentiableOn ℂ (fun w : ℂ ↦ f (fun _ ↦ w)) (Metric.ball (0 : ℂ) 1) :=
        f.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
          fun w hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ by simpa using hw
      have hr0 : 0 ≤ r 0 := (hr 0).1
      have hr1 : r 0 < 1 := (hr 0).2
      have hcont2 : Continuous fun θ : AddCircle (1 : ℝ) ↦
          ‖f (fun _ ↦ (r 0 : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
        ((hF_diff.continuousOn.comp_continuous (continuous_circleChar.const_mul (r 0 : ℂ))
          fun θ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
              norm_circleChar, mul_one]; exact hr1).norm).rpow_const fun _ ↦ Or.inr zero_le_two
      have hcontp : Continuous fun θ : AddCircle (1 : ℝ) ↦
          ‖f (fun _ ↦ (r 0 : ℂ) * circleChar θ)‖ ^ p :=
        ((hF_diff.continuousOn.comp_continuous (continuous_circleChar.const_mul (r 0 : ℂ))
          fun θ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
              norm_circleChar, mul_one]; exact hr1).norm).rpow_const fun _ ↦ Or.inr hp0.le
      have hr_const : r = fun _ ↦ r 0 := funext fun i ↦ by fin_cases i; rfl
      have hfg_eq : (fun z : Fin 1 → ℂ ↦ f (fun _ ↦ z 0)) = f := funext fun z ↦ by
        congr 1; ext i; fin_cases i; rfl
      have h2eq := polydiscRadialMean_oneD_eq_complex 2 (F := fun w ↦ f (fun _ ↦ w)) hr0 hr1 hcont2
      have hpeq := polydiscRadialMean_oneD_eq_complex p (F := fun w ↦ f (fun _ ↦ w)) hr0 hr1 hcontp
      rw [hfg_eq] at h2eq hpeq
      rw [hr_const, h2eq]
      refine (integral_sq_le_one_add_integral_rpow hp2 hF_diff.continuousOn hr0 hr1).trans ?_
      rw [← hpeq, ← hr_const]
      exact add_le_add_right (polydiscRadialMean_le_norm_rpow f hr) 1
    let f₂ : PolydiscHardy 2 1 := mkOfDifferentiableOn f f.differentiableOn hf2
    filter_upwards [ae_tendsto_radial_two_oneD f₂] with θ ⟨L, hL⟩
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact mkOfDifferentiableOn_apply_of_mem _ _
      (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)
  · by_cases hf0 : f = 0
    · subst hf0; exact Eventually.of_forall fun θ ↦ ⟨0, by simp⟩
    · have hm_pos_real : (0 : ℝ) < 2 / p := div_pos zero_lt_two hp0
      let m : ℕ := Nat.ceil (2 / p)
      have hm_ne : m ≠ 0 := Nat.ne_of_gt (Nat.ceil_pos.mpr hm_pos_real)
      have hm_le : 2 ≤ (m : ℝ) * p := (div_le_iff₀ hp0).mp (Nat.le_ceil (2 / p))
      let F : ℂ → ℂ := fun z ↦ f (fun _ ↦ z)
      have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
        f.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
          fun z hz ↦ mem_unitPolydisc_iff.mpr fun _ ↦ by simpa using hz
      obtain ⟨z₀, hz₀_mem, hfz₀⟩ : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, F z₀ ≠ 0 := by
        by_contra! hall
        apply hf0; ext z hz
        have hzeq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
        rw [hzeq]
        exact hall (z 0) (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
      have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_mem
      let ρ : ℕ → ℝ := fun n ↦ 1 - (1 - ‖z₀‖) / ((n : ℝ) + 2)
      have hρ_gt : ∀ n : ℕ, ‖z₀‖ < ρ n := fun n ↦ by
        dsimp [ρ]; have : (1 - ‖z₀‖) / ((n : ℝ) + 2) < 1 - ‖z₀‖ :=
          div_lt_self (sub_pos.mpr hz₀_lt) (by linarith); linarith
      have hρ_lt : ∀ n : ℕ, ρ n < 1 := fun n ↦ by
        dsimp [ρ]
        have : 0 < (1 - ‖z₀‖) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hz₀_lt) (by positivity)
        linarith
      have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n ↦ (_root_.norm_nonneg z₀).trans_lt (hρ_gt n)
      have hρ_tend : Tendsto ρ atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 - ‖z₀‖) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa [ρ] using tendsto_const_nhds.sub h1
      have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
        have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
          Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
        exact SimplyConnectedSpace.ofContractible _
      have hF_eval_le : ∀ {w : ℂ}, ‖w‖ < 1 → ‖F w‖ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) * ‖f‖ :=
        fun {w} hw ↦ by
          simpa [F] using norm_apply_le f (z := fun _ : Fin 1 ↦ w)
            (mem_unitPolydisc_iff.mpr fun _ ↦ hw)
      have hstep : ∀ n : ℕ, ∃ B_n h_n : PolydiscHardy 2 1,
          (∀ z ∈ unitPolydisc 1, ‖B_n z‖ ≤ 1) ∧
          (have : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩; ‖h_n‖ ≤ Real.sqrt (1 + ‖f‖ ^ p)) ∧
          ∀ w ∈ Metric.ball (0 : ℂ) 1,
            F ((ρ n : ℂ) * w) = B_n (fun _ ↦ w) * (h_n (fun _ ↦ w)) ^ m :=
        fun n ↦ by
          have h2pos : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
          have hFn_diff : DifferentiableOn ℂ (fun w : ℂ ↦ F ((ρ n : ℂ) * w))
              (Metric.ball (0 : ℂ) 1) :=
            hF_diff.comp ((differentiable_const _).mul differentiable_id).differentiableOn
              fun w hw ↦ by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hρ_pos n).le]
                exact (mul_le_of_le_one_right (hρ_pos n).le (mem_ball_zero_iff.mp hw).le).trans_lt
                  (hρ_lt n)
          have hFn_bh : Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1)
              (fun w : ℂ ↦ F ((ρ n : ℂ) * w)) := by
            refine Complex.isBoundedHolomorphicOn_iff.mpr ⟨hFn_diff,
              ((1 + ρ n) / (1 - ρ n)) ^ (1 / p) * ‖f‖,
              mul_nonneg (Real.rpow_nonneg
                (div_nonneg (by linarith [hρ_pos n]) (sub_pos.mpr (hρ_lt n)).le) _) (norm_nonneg f),
              fun w hw ↦ ?_⟩
            have hmem : ‖(ρ n : ℂ) * w‖ ≤ ρ n := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
              exact mul_le_of_le_one_right (hρ_pos n).le (mem_ball_zero_iff.mp hw).le
            have hlt1 : ‖(ρ n : ℂ) * w‖ < 1 := hmem.trans_lt (hρ_lt n)
            refine (hF_eval_le hlt1).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
            exact Real.rpow_le_rpow (div_nonneg (by linarith [_root_.norm_nonneg ((ρ n : ℂ) * w)])
              (sub_pos.mpr hlt1).le) (div_le_div₀ (by linarith [hρ_pos n]) (by linarith)
              (sub_pos.mpr (hρ_lt n)) (by linarith)) (by positivity)
          let Fn : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
            Complex.toHInftyBanachAlg hFn_bh
          have hFn_ne : Fn ≠ 0 := fun h0 ↦ by
            have hw : z₀ / (ρ n : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
              exact (div_lt_one (hρ_pos n)).mpr (hρ_gt n)
            have hev : Fn.val ⟨z₀ / (ρ n : ℂ), hw⟩ = 0 := by rw [h0]; rfl
            rw [Complex.coe_toHInftyBanachAlg_apply,
              mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hρ_pos n).ne')] at hev
            exact hfz₀ hev
          obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ :=
            Complex.exists_blaschke_mul_nonvanishing hFn_ne
          have hBn_diff : DifferentiableOn ℂ (Complex.bcfZeroExtend Bn.val) (Metric.ball
              (0 : ℂ) 1) :=
            (Complex.isBoundedHolomorphicOn_bcfZeroExtend Bn).1
          have hGn_diff : DifferentiableOn ℂ (Complex.bcfZeroExtend Gn.val) (Metric.ball
              (0 : ℂ) 1) :=
            (Complex.isBoundedHolomorphicOn_bcfZeroExtend Gn).1
          have hGn_mean : ∀ r : ℝ, 0 ≤ r → r < 1 →
              ∫ θ : AddCircle (1 : ℝ), ‖Complex.bcfZeroExtend Gn.val ((r : ℂ) * circleChar θ)‖ ^ p
                ∂unitCircleMeasure ≤ ‖f‖ ^ p := fun r hr0 hr1 ↦ by
            have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
            have hae_G := Complex.fatouRadialLimitProperty Gn
            have hvol : (volume : Measure (AddCircle (1 : ℝ))) = unitCircleMeasure := by
              rw [unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one,
                one_smul]
            rw [hvol] at hae_B hae_G
            let sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
            have hs_gt : ∀ k : ℕ, r < sSeq k := fun k ↦ by
              dsimp [sSeq]; have : (1 - r) / ((k : ℝ) + 2) < 1 - r :=
                div_lt_self (sub_pos.mpr hr1) (by linarith); linarith
            have hs_lt : ∀ k : ℕ, sSeq k < 1 := fun k ↦ by
              dsimp [sSeq]; have : 0 < (1 - r) / ((k : ℝ) + 2) :=
                div_pos (sub_pos.mpr hr1) (by positivity); linarith
            have hs_tend : Tendsto sSeq atTop (𝓝[<] (1 : ℝ)) := by
              refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs_lt⟩
              have h1 : Tendsto (fun k : ℕ ↦ (1 - r) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
              simpa [sSeq] using tendsto_const_nhds.sub h1
            have hae_lim : ∀ᵐ t : AddCircle (1 : ℝ) ∂unitCircleMeasure, Tendsto (fun k : ℕ ↦
                ‖Complex.bcfZeroExtend Gn.val ((sSeq k : ℂ) * circleChar t)‖ ^ p) atTop
                (𝓝 (‖F ((ρ n : ℂ) * circleChar t)‖ ^ p)) := by
              filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
              have hch : circleChar t = (AddCircle.toCircle t : ℂ) := by
                rw [circleChar_def, AddCircle.fourier_one]
              have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
              have hprod_lim := (htB.comp hs_tend).mul htG'
              rw [one_mul] at hprod_lim
              have hFn_cont : ContinuousAt (fun w : ℂ ↦ F ((ρ n : ℂ) * w))
                  (AddCircle.toCircle t : ℂ) := by
                have hmem : (ρ n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
                  exact hρ_lt n
                exact (hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem)).comp
                  (continuous_const.mul continuous_id).continuousAt
              have htF := (continuous_norm.tendsto _).comp
                ((Complex.hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
                  hFn_bh hFn_cont).comp hs_tend)
              have hprod' : Tendsto (fun k ↦
                  ‖Complex.bcfZeroExtend Fn.val ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
                  atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
                have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (hr0.trans (hs_gt k).le), Circle.norm_coe, mul_one]
                  exact hs_lt k
                dsimp only [Function.comp_def]
                rw [← norm_mul, Complex.bcfZeroExtend_of_mem Bn.val hm,
                  Complex.bcfZeroExtend_of_mem Gn.val hm, Complex.bcfZeroExtend_of_mem Fn.val hm,
                  hFn_eq]
                rfl
              have hLG_eq : ‖LG‖ = ‖F ((ρ n : ℂ) * circleChar t)‖ := by
                rw [hch]; exact tendsto_nhds_unique hprod' htF
              simpa [Function.comp_def, ← hch, hLG_eq] using
                ((Real.continuous_rpow_const hp0.le).tendsto ‖LG‖).comp htG'
            have hdct : Tendsto (fun k : ℕ ↦ ∫ θ : AddCircle (1 : ℝ),
                ‖Complex.bcfZeroExtend Gn.val ((sSeq k : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure)
                atTop (𝓝 (∫ θ : AddCircle (1 : ℝ), ‖F ((ρ n : ℂ) * circleChar θ)‖ ^ p
                  ∂unitCircleMeasure)) := by
              refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ p)
                (fun k ↦ ?_) (integrable_const _) (fun k ↦ Eventually.of_forall fun θ ↦ ?_)
                hae_lim
              · refine ((hGn_diff.continuousOn.comp_continuous
                  (continuous_circleChar.const_mul (sSeq k : ℂ)) fun θ ↦ ?_).norm.rpow_const
                  fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hr0.trans (hs_gt k).le), norm_circleChar, mul_one]
                exact hs_lt k
              · rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
                exact Real.rpow_le_rpow (_root_.norm_nonneg _)
                  (Complex.norm_bcfZeroExtend_le_norm Gn _) hp0.le
            have hmono_k : ∀ k : ℕ,
                ∫ θ : AddCircle (1 : ℝ), ‖Complex.bcfZeroExtend Gn.val ((r : ℂ) * circleChar θ)‖ ^ p
                  ∂unitCircleMeasure ≤
                ∫ θ : AddCircle (1 : ℝ),
                    ‖Complex.bcfZeroExtend Gn.val ((sSeq k : ℂ) * circleChar θ)‖ ^ p
                  ∂unitCircleMeasure := fun k ↦ by
              have hGn_poly : DifferentiableOn ℂ
                  (fun z : Fin 1 → ℂ ↦ Complex.bcfZeroExtend Gn.val (z 0)) (unitPolydisc 1) :=
                hGn_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦
                  by simpa using mem_unitPolydisc_iff.mp hz 0
              have hm := polydiscRadialMean_mono hp0 hGn_poly (fun _ ↦ hr0)
                (fun _ ↦ (hs_gt k).le) (fun _ ↦ hs_lt k)
              have hcg1 : Continuous fun φ : AddCircle (1 : ℝ) ↦
                  ‖Complex.bcfZeroExtend Gn.val ((r : ℂ) * circleChar φ)‖ ^ p :=
                ((hGn_diff.continuousOn.comp_continuous (continuous_circleChar.const_mul (r : ℂ))
                  fun θ ↦ by
                    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
                      norm_circleChar, mul_one]; exact hr1).norm).rpow_const fun _ ↦ Or.inr hp0.le
              have hcg2 : Continuous fun φ : AddCircle (1 : ℝ) ↦
                  ‖Complex.bcfZeroExtend Gn.val ((sSeq k : ℂ) * circleChar φ)‖ ^ p :=
                ((hGn_diff.continuousOn.comp_continuous
                  (continuous_circleChar.const_mul (sSeq k : ℂ)) fun θ ↦ by
                    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (hr0.trans (hs_gt k).le),
                      norm_circleChar, mul_one]; exact hs_lt k).norm).rpow_const
                  fun _ ↦ Or.inr hp0.le
              rwa [polydiscRadialMean_oneD_eq_complex p hr0 hr1 hcg1,
                polydiscRadialMean_oneD_eq_complex p (hr0.trans (hs_gt k).le) (hs_lt k) hcg2] at hm
            have hcf : Continuous fun φ : AddCircle (1 : ℝ) ↦
                ‖F ((ρ n : ℂ) * circleChar φ)‖ ^ p :=
              ((hF_diff.continuousOn.comp_continuous (continuous_circleChar.const_mul (ρ n : ℂ))
                fun θ ↦ by
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (hρ_pos n).le, norm_circleChar, mul_one]
                  exact hρ_lt n).norm).rpow_const fun _ ↦ Or.inr hp0.le
            have hmean_F : (∫ θ : AddCircle (1 : ℝ), ‖F ((ρ n : ℂ) * circleChar θ)‖ ^ p
                ∂unitCircleMeasure) = polydiscRadialMean p f (fun _ ↦ ρ n) := by
              have hfg_eq : (fun z : Fin 1 → ℂ ↦ F (z 0)) = f := funext fun z ↦ by
                dsimp only [F]; congr 1; ext i; fin_cases i; rfl
              simpa [hfg_eq] using
                (polydiscRadialMean_oneD_eq_complex p (hρ_pos n).le (hρ_lt n) hcf).symm
            exact (ge_of_tendsto hdct (Eventually.of_forall hmono_k)).trans
              (hmean_F ▸ polydiscRadialMean_le_norm_rpow f fun _ ↦ ⟨(hρ_pos n).le, hρ_lt n⟩)
          obtain ⟨g_rt, hg_rt_diff, hg_rt_eq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc
            isOpen_ball hGn_diff (by
              rintro ⟨w, hw, hw0⟩
              rw [Complex.bcfZeroExtend_of_mem Gn.val hw] at hw0
              exact hGn_nz ⟨w, hw⟩ hw0) hm_ne
          have h_mean_rt : ∀ r : ℝ, 0 ≤ r → r < 1 →
              ∫ θ : AddCircle (1 : ℝ), ‖g_rt ((r : ℂ) * circleChar θ)‖ ^ ((m : ℝ) * p)
                ∂unitCircleMeasure ≤ ‖f‖ ^ p := fun r hr0 hr1 ↦ by
            have heq : (fun θ : AddCircle (1 : ℝ) ↦
                  ‖g_rt ((r : ℂ) * circleChar θ)‖ ^ ((m : ℝ) * p)) =
                fun θ ↦ ‖Complex.bcfZeroExtend Gn.val ((r : ℂ) * circleChar θ)‖ ^ p :=
              funext fun θ ↦ by
              have hm_ball : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
                  norm_circleChar, mul_one]; exact hr1
              rw [← hg_rt_eq hm_ball, norm_pow, ← Real.rpow_natCast,
                ← Real.rpow_mul (_root_.norm_nonneg _)]
            rw [heq]; exact hGn_mean r hr0 hr1
          have hB_bound : SatisfiesPolydiscHardyBound 2 1
              (fun z : Fin 1 → ℂ ↦ Complex.bcfZeroExtend Bn.val (z 0)) := by
            refine (satisfiesPolydiscHardyBound_iff 2 1 _).mpr ⟨1, fun s hs ↦ ?_⟩
            have hcont_B : Continuous fun θ : AddCircle (1 : ℝ) ↦
                ‖Complex.bcfZeroExtend Bn.val ((s 0 : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
              ((hBn_diff.continuousOn.comp_continuous (continuous_circleChar.const_mul (s 0 : ℂ))
                fun θ ↦ by
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs 0).1,
                    norm_circleChar, mul_one]; exact (hs 0).2).norm).rpow_const
                fun _ ↦ Or.inr zero_le_two
            have hs_const : s = fun _ ↦ s 0 := funext fun i ↦ by fin_cases i; rfl
            rw [hs_const, polydiscRadialMean_oneD_eq_complex 2 (hs 0).1 (hs 0).2 hcont_B]
            calc
              ∫ θ, ‖Complex.bcfZeroExtend Bn.val ((s 0 : ℂ) * circleChar θ)‖ ^ (2 : ℝ)
                  ∂unitCircleMeasure ≤ ∫ _θ : AddCircle (1 : ℝ), (1 : ℝ) ∂unitCircleMeasure := by
                    refine integral_mono
                      (hcont_B.integrable_of_hasCompactSupport
                        (HasCompactSupport.of_compactSpace _))
                      (integrable_const _) fun θ ↦ ?_
                    rw [Real.rpow_two]
                    exact pow_le_one₀ (_root_.norm_nonneg _)
                      ((Complex.norm_bcfZeroExtend_le_norm Bn _).trans
                        hBn_bl.isInnerElement.norm_le_one)
              _ = 1 := by simp
          have hh_int_le : ∀ {s : ℝ}, 0 ≤ s → s < 1 →
              ∫ θ : AddCircle (1 : ℝ), ‖g_rt ((s : ℂ) * circleChar θ)‖ ^ (2 : ℝ)
                ∂unitCircleMeasure ≤ 1 + ‖f‖ ^ p := fun {s} hs0 hs1 ↦
            (integral_sq_le_one_add_integral_rpow hm_le hg_rt_diff.continuousOn hs0 hs1).trans
              (add_le_add_right (h_mean_rt s hs0 hs1) 1)
          have hh_bound : SatisfiesPolydiscHardyBound 2 1 (fun z : Fin 1 → ℂ ↦ g_rt (z 0)) := by
            refine (satisfiesPolydiscHardyBound_iff 2 1 _).mpr ⟨1 + ‖f‖ ^ p, fun s hs ↦ ?_⟩
            have hcont2 : Continuous fun θ : AddCircle (1 : ℝ) ↦
                ‖g_rt ((s 0 : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
              ((hg_rt_diff.continuousOn.comp_continuous (continuous_circleChar.const_mul (s 0 : ℂ))
                fun θ ↦ by
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs 0).1,
                    norm_circleChar, mul_one]; exact (hs 0).2).norm).rpow_const
                fun _ ↦ Or.inr zero_le_two
            have hs_const : s = fun _ ↦ s 0 := funext fun i ↦ by fin_cases i; rfl
            rw [hs_const, polydiscRadialMean_oneD_eq_complex 2 (hs 0).1 (hs 0).2 hcont2]
            exact hh_int_le (hs 0).1 (hs 0).2
          let B_n : PolydiscHardy 2 1 := mkOfDifferentiableOn
            (fun z : Fin 1 → ℂ ↦ Complex.bcfZeroExtend Bn.val (z 0))
            (hBn_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦ by
              simpa using mem_unitPolydisc_iff.mp hz 0) hB_bound
          let h_n : PolydiscHardy 2 1 := mkOfDifferentiableOn
            (fun z : Fin 1 → ℂ ↦ g_rt (z 0))
            (hg_rt_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦ by
              simpa using mem_unitPolydisc_iff.mp hz 0) hh_bound
          refine ⟨B_n, h_n, fun z hz ↦ ?_, ?_, fun w hw ↦ ?_⟩
          · rw [mkOfDifferentiableOn_apply_of_mem _ _ hz]
            exact (Complex.norm_bcfZeroExtend_le_norm Bn _).trans hBn_bl.isInnerElement.norm_le_one
          · have hrp : ‖h_n‖ ^ (2 : ℝ) ≤ 1 + ‖f‖ ^ p := by
              rw [norm_rpow_eq_iSup]
              have : Nonempty {s : Fin 1 → ℝ // ∀ i, s i ∈ Set.Ico (0 : ℝ) 1} :=
                ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
              refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
              have hcongr : polydiscRadialMean 2 h_n s =
                  polydiscRadialMean 2 (fun z : Fin 1 → ℂ ↦ g_rt (z 0)) s := by
                simp only [polydiscRadialMean_def]
                exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
                  dsimp only; rw [mkOfDifferentiableOn_apply_of_mem _ _
                    (polydiscRadialPoint_mem_unitPolydisc hs θ)])
              have hs_const : s = fun _ ↦ s 0 := funext fun i ↦ by fin_cases i; rfl
              have hcont2 : Continuous fun θ : AddCircle (1 : ℝ) ↦
                  ‖g_rt ((s 0 : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
                ((hg_rt_diff.continuousOn.comp_continuous
                  (continuous_circleChar.const_mul (s 0 : ℂ)) fun θ ↦ by
                    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (hs 0).1,
                      norm_circleChar, mul_one]; exact (hs 0).2).norm).rpow_const
                  fun _ ↦ Or.inr zero_le_two
              rw [hcongr, hs_const, polydiscRadialMean_oneD_eq_complex 2 (hs 0).1 (hs 0).2 hcont2]
              exact hh_int_le (hs 0).1 (hs 0).2
            rw [Real.rpow_two] at hrp
            exact Real.le_sqrt_of_sq_le hrp
          · have hw_unit : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
              mem_unitPolydisc_iff.mpr fun _ ↦ by simpa using hw
            rw [mkOfDifferentiableOn_apply_of_mem _ _ hw_unit,
              mkOfDifferentiableOn_apply_of_mem _ _ hw_unit]
            dsimp only
            rw [show g_rt w ^ m = (fun z ↦ g_rt z ^ m) w from rfl, hg_rt_eq hw,
              Complex.bcfZeroExtend_of_mem Bn.val hw, Complex.bcfZeroExtend_of_mem Gn.val hw]
            have hmul : (Fn.val ⟨w, hw⟩ : ℂ) = Bn.val ⟨w, hw⟩ * Gn.val ⟨w, hw⟩ := by
                rw [hFn_eq]; rfl
            rw [← hmul, Complex.coe_toHInftyBanachAlg_apply]
      have h2pos : Fact (0 < (2 : ℝ)) := ⟨zero_lt_two⟩
      choose B_n h_n hB_bnd hh_bnd hh_prod using hstep
      have hlb : ∀ H : ℕ → PolydiscHardy 2 1, (∀ n, ‖H n‖ ≤ Real.sqrt (1 + ‖f‖ ^ p)) →
          TauCeti.IsLocallyBoundedOn (fun n w ↦ H n (fun _ ↦ w)) (Metric.ball (0 : ℂ) 1) :=
        fun H hH ↦ by
          rw [TauCeti.isLocallyBoundedOn_def]
          intro K hK hKc
          rcases K.eq_empty_or_nonempty with rfl | hKne
          · exact ⟨0, fun _ _ h ↦ h.elim⟩
          · obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
            have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
            refine ⟨((1 + ‖w₀‖) / (1 - ‖w₀‖)) ^ (1 / (2 : ℝ)) * Real.sqrt (1 + ‖f‖ ^ p),
              fun n w hw ↦ ?_⟩
            have hww : ‖w‖ ≤ ‖w₀‖ := hmax hw
            have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (hK hw)
            have hle := norm_apply_le (H n) (z := fun _ : Fin 1 ↦ w)
              (mem_unitPolydisc_iff.mpr fun _ ↦ hw_lt)
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hle
            refine hle.trans (mul_le_mul ?_ (hH n) (norm_nonneg _) ?_)
            · exact Real.rpow_le_rpow
                (div_nonneg (by linarith [_root_.norm_nonneg w]) (sub_pos.mpr hw_lt).le)
                (div_le_div₀ (by linarith [_root_.norm_nonneg w₀]) (by linarith)
                  (sub_pos.mpr hw₀_lt) (by linarith)) (by positivity)
            · exact Real.rpow_nonneg
                (div_nonneg (by linarith [_root_.norm_nonneg w₀]) (sub_pos.mpr hw₀_lt).le) _
      have hB_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦ B_n n (fun _ ↦ w))
          (Metric.ball (0 : ℂ) 1) := fun n ↦
        (B_n n).differentiableOn.comp
          (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
          fun w hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ by simpa using hw
      have hh_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦ h_n n (fun _ ↦ w))
          (Metric.ball (0 : ℂ) 1) := fun n ↦
        (h_n n).differentiableOn.comp
          (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
          fun w hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ by simpa using hw
      have hB_lb : TauCeti.IsLocallyBoundedOn (fun n w ↦ B_n n (fun _ ↦ w))
          (Metric.ball (0 : ℂ) 1) := by
        rw [TauCeti.isLocallyBoundedOn_def]; intro K hK _
        exact ⟨1, fun n w hw ↦ hB_bnd n (fun _ ↦ w) (mem_unitPolydisc_iff.mpr fun _ ↦ by
          simpa using hK hw)⟩
      obtain ⟨φ₁, g₁, hφ₁, hg₁_diff, hg₁_lim⟩ := TauCeti.montel isOpen_ball hB_diff hB_lb
      obtain ⟨φ₂, g₂, hφ₂, hg₂_diff, hg₂_lim⟩ :=
        TauCeti.montel isOpen_ball (fun n ↦ hh_diff (φ₁ n)) ((hlb h_n hh_bnd).comp φ₁)
      have hg₁_lim' : TendstoLocallyUniformlyOn (fun n w ↦ B_n (φ₁ (φ₂ n)) (fun _ ↦ w)) g₁
          atTop (Metric.ball (0 : ℂ) 1) := fun u hu x hx ↦
        let ⟨t, ht, hev⟩ := hg₁_lim u hu x hx
        ⟨t, ht, hφ₂.tendsto_atTop.eventually hev⟩
      have hB_lim_bnd : SatisfiesPolydiscHardyBound 2 1 (fun z : Fin 1 → ℂ ↦ g₁ (z 0)) := by
        refine (satisfiesPolydiscHardyBound_iff 2 1 _).mpr ⟨1, fun r hr ↦ ?_⟩
        have hr0 : 0 ≤ r 0 := (hr 0).1
        have hr1 : r 0 < 1 := (hr 0).2
        have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
            ‖g₁ ((r 0 : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
          ((hg₁_diff.continuousOn.comp_continuous (continuous_circleChar.const_mul (r 0 : ℂ))
            fun θ ↦ by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
                norm_circleChar, mul_one]; exact hr1).norm).rpow_const fun _ ↦ Or.inr zero_le_two
        have hr_const : r = fun _ ↦ r 0 := funext fun i ↦ by fin_cases i; rfl
        rw [hr_const, polydiscRadialMean_oneD_eq_complex 2 hr0 hr1 hcont]
        have hle1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g₁ w‖ ≤ 1 := fun w hw ↦
          le_of_tendsto (hg₁_lim'.tendsto_at hw).norm (Eventually.of_forall fun n ↦
            hB_bnd (φ₁ (φ₂ n)) (fun _ ↦ w) (mem_unitPolydisc_iff.mpr fun _ ↦ by simpa using hw))
        calc
          ∫ θ, ‖g₁ ((r 0 : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ∂unitCircleMeasure
              ≤ ∫ _θ : AddCircle (1 : ℝ), (1 : ℝ) ∂unitCircleMeasure := by
                refine integral_mono
                  (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                  (integrable_const _) fun θ ↦ ?_
                rw [Real.rpow_two]
                exact pow_le_one₀ (_root_.norm_nonneg _) (hle1 _ (by
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
                    norm_circleChar, mul_one]; exact hr1))
          _ = 1 := by simp
      have hh_lim_bnd : SatisfiesPolydiscHardyBound 2 1 (fun z : Fin 1 → ℂ ↦ g₂ (z 0)) := by
        refine (satisfiesPolydiscHardyBound_iff 2 1 _).mpr ⟨1 + ‖f‖ ^ p, fun r hr ↦ ?_⟩
        have hr0 : 0 ≤ r 0 := (hr 0).1
        have hr1 : r 0 < 1 := (hr 0).2
        set K : ℝ := (1 + r 0) / (1 - r 0) * (1 + ‖f‖ ^ p)
        have hlim : Tendsto (fun n : ℕ ↦ polydiscRadialMean 2 (h_n (φ₁ (φ₂ n))) r) atTop
            (𝓝 (polydiscRadialMean 2 (fun z : Fin 1 → ℂ ↦ g₂ (z 0)) r)) := by
          simp_rw [polydiscRadialMean_def]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun n ↦ ?_)
            (integrable_const K) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
            (Eventually.of_forall fun θ ↦ ?_)
          · exact (((h_n (φ₁ (φ₂ n))).continuousOn.comp_continuous
              (continuous_polydiscRadialPoint _)
              (polydiscRadialPoint_mem_unitPolydisc hr)).norm.rpow_const
              fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) 2)]
            have h1 := norm_apply_le (h_n (φ₁ (φ₂ n))) (z := polydiscRadialPoint r θ)
              (polydiscRadialPoint_mem_unitPolydisc hr θ)
            have hnorm_pt : ∀ i : Fin 1, ‖polydiscRadialPoint r θ i‖ = r 0 := fun i ↦ by
              fin_cases i; simp [abs_of_nonneg hr0]
            simp only [hnorm_pt, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              pow_one] at h1
            have hnn : 0 ≤ (1 + r 0) / (1 - r 0) :=
              div_nonneg (by linarith) (sub_pos.mpr hr1).le
            have hle_rhs : ‖h_n (φ₁ (φ₂ n)) (polydiscRadialPoint r θ)‖ ≤
                ((1 + r 0) / (1 - r 0)) ^ (1 / (2 : ℝ)) * Real.sqrt (1 + ‖f‖ ^ p) :=
              h1.trans (mul_le_mul_of_nonneg_left (hh_bnd _) (Real.rpow_nonneg hnn _))
            have h2 : (((1 + r 0) / (1 - r 0)) ^ (1 / (2 : ℝ)) * Real.sqrt (1 + ‖f‖ ^ p)) ^ 2 =
                K := by
              rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_ofNat,
                one_div_mul_cancel two_ne_zero, Real.rpow_one,
                Real.sq_sqrt (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg f) p))]
            simpa [Real.rpow_two] using
              (pow_le_pow_left₀ (_root_.norm_nonneg _) hle_rhs 2).trans_eq h2
          · have hm_pt : (r 0 : ℂ) * circleChar (θ 0) ∈ Metric.ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
                norm_circleChar, mul_one]; exact hr1
            have hpt : polydiscRadialPoint r θ = fun _ : Fin 1 ↦ (r 0 : ℂ) * circleChar (θ 0) :=
              funext fun i ↦ by fin_cases i; simp [polydiscRadialPoint_apply, circleChar_def]
            rw [hpt]
            dsimp only
            have ht := ((Real.continuous_rpow_const zero_le_two).tendsto _).comp
              ((hg₂_lim.tendsto_at hm_pt).norm)
            exact ht.congr fun _ ↦ rfl
        refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
        refine (polydiscRadialMean_le_norm_rpow (h_n (φ₁ (φ₂ n))) hr).trans ?_
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hh_bnd (φ₁ (φ₂ n))) 2
        rw [Real.sq_sqrt (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg f) p)),
          ← Real.rpow_two] at h2
        exact h2
      let B_lim : PolydiscHardy 2 1 := mkOfDifferentiableOn (fun z : Fin 1 → ℂ ↦ g₁ (z 0))
        (hg₁_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦ by
          simpa using mem_unitPolydisc_iff.mp hz 0) hB_lim_bnd
      let h_lim : PolydiscHardy 2 1 := mkOfDifferentiableOn (fun z : Fin 1 → ℂ ↦ g₂ (z 0))
        (hg₂_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦ by
          simpa using mem_unitPolydisc_iff.mp hz 0) hh_lim_bnd
      have hprod_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          F w = B_lim (fun _ ↦ w) * (h_lim (fun _ ↦ w)) ^ m := fun w hw ↦ by
        have hw_unit : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
          mem_unitPolydisc_iff.mpr fun _ ↦ by simpa using hw
        rw [mkOfDifferentiableOn_apply_of_mem _ _ hw_unit,
          mkOfDifferentiableOn_apply_of_mem _ _ hw_unit]
        have hc : ContinuousAt (fun t : ℝ ↦ F ((t : ℂ) * w)) 1 :=
          (hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).comp_of_eq
            (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * w).continuousAt (one_mul w)
        have hlim_lhs : Tendsto (fun n ↦ F ((ρ (φ₁ (φ₂ n)) : ℂ) * w)) atTop (𝓝 (F w)) := by
          simpa [Function.comp_def] using
            hc.tendsto.comp (hρ_tend.comp (hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop))
        have hlim_rhs : Tendsto (fun n ↦
            B_n (φ₁ (φ₂ n)) (fun _ ↦ w) * (h_n (φ₁ (φ₂ n)) (fun _ ↦ w)) ^ m) atTop
            (𝓝 (g₁ w * g₂ w ^ m)) :=
          (hg₁_lim'.tendsto_at hw).mul ((hg₂_lim.tendsto_at hw).pow m)
        exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hh_prod _ w hw) hlim_rhs
      filter_upwards [ae_tendsto_radial_two_oneD B_lim, ae_tendsto_radial_two_oneD h_lim]
        with θ ⟨LB, hLB⟩ ⟨Lh, hLh⟩
      refine ⟨LB * Lh ^ m, (hLB.mul (hLh.pow m)).congr' ?_⟩
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hm_ball : (r : ℂ) * circleChar (θ 0) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_circleChar, mul_one]; exact hr.2
      have hvec : polydiscRadialPoint (fun _ ↦ r) θ = fun _ : Fin 1 ↦ (r : ℂ) * circleChar (θ 0) :=
        funext fun i ↦ by fin_cases i; simp [polydiscRadialPoint_apply, circleChar_def]
      rw [hvec]
      exact (hprod_eq _ hm_ball).symm

end OneDimRadialLimits

end PolydiscHardy
