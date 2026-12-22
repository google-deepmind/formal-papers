module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Wirtinger.Weak

import PaperLib.Analysis.Complex.PlanarHormander.HormanderL2
import PaperLib.Analysis.Complex.PlanarHormander.Mollification
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Separated-Domain Smooth Cutoffs and Planar `∂̄`-Approximation Method

Establishes smooth `[0, 1]`-valued cutoffs on pairwise `4 * ε`-separated planar domains with a
universal gradient constant `C / ε` (`Complex.exists_contDiff_cutoff_of_separated`) and the
holomorphic gluing-and-correction approximation method (`Complex.exists_entire_dbar_approx`), all
proved in Lean with standard axioms.

## Main declarations

* `Complex.norm_le_inv_pi_radius_mul_sqrt_l2_of_differentiableOn_ball`:
  `L²`-Bergman mean-value inequality at the center of an open disc for holomorphic functions.
* `Complex.exists_contDiff_cutoff_of_separated`:
  smooth `[0, 1]`-valued cutoff equal to `1` on `Ω k`, vanishing outside
  `⋃ k, Metric.thickening ε (Ω k)`, with `tsupport (fderiv ℝ χ) ⊆ ⋃ k, thickening ε (Ω k) \ Ω k`
  and `‖fderiv ℝ χ z‖ ≤ C / ε` for a universal numerical constant `C > 0`.
* `Complex.exists_entire_dbar_approx`:
  gluing-and-correction `∂̄`-approximation method producing an entire function `f` satisfying
  quantitative interior error bounds and global growth bounds.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

public section

open ComplexConjugate Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal Real Topology

namespace Complex

private lemma continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  have h : Complex.polarCoord.symm =
      fun p : ℝ × ℝ ↦ ((p.1 * Real.cos p.2 : ℝ) : ℂ) + ((p.1 * Real.sin p.2 : ℝ) : ℂ) * I := by
    ext p
    simp [Complex.polarCoord_symm_apply, mul_add, mul_assoc]
  rw [h]
  fun_prop

private lemma memLp_two_norm_toLp_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have h_nn : 0 ≤ ∫ a, ‖f a‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hint : Integrable (fun a ↦ ‖f a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hlint : (∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ a, ‖f a‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1; ext a
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hlint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal h_nn, ← Real.rpow_natCast,
    ← Real.rpow_mul h_nn, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]

section SeparatedCutoff

/-- **Smooth cutoffs for pairwise `4 * ε`-separated planar domains.** Given `0 < ε` and a family
`Ω : ℕ → Set ℂ` with `∀ j k, j ≠ k → ∀ z ∈ Ω j, ∀ w ∈ Ω k, 4 * ε ≤ dist z w`, there exists a
universal numerical constant `C > 0` (independent of `Ω` and `ε`) and a smooth `C^∞` map
`χ : ℂ → ℝ` such that `χ z ∈ [0, 1]`, `χ z = 1` on `⋃ k, Ω k`, `χ z = 0` outside
`⋃ k, Metric.thickening ε (Ω k)`, `tsupport (fderiv ℝ χ) ⊆ ⋃ k, Metric.thickening ε (Ω k) \ Ω k`,
and `‖fderiv ℝ χ z‖ ≤ C / ε` for every `z : ℂ`. -/
theorem exists_contDiff_cutoff_of_separated :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : ℕ → Set ℂ) (ε : ℝ), 0 < ε →
      (∀ j k : ℕ, j ≠ k → ∀ z ∈ Ω j, ∀ w ∈ Ω k, 4 * ε ≤ dist z w) →
      ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z : ℂ, χ z ∈ Icc (0 : ℝ) 1) ∧
        (∀ k : ℕ, ∀ z ∈ Ω k, χ z = 1) ∧
        (∀ z : ℂ, z ∉ (⋃ k : ℕ, thickening ε (Ω k)) → χ z = 0) ∧
        tsupport (fderiv ℝ χ) ⊆ (⋃ k : ℕ, thickening ε (Ω k) \ Ω k) ∧
        ∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ C / ε := by
  refine ⟨4 * ((∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖) + 1), ?_, fun Ω ε hε _ ↦ ?_⟩
  · have hnn : 0 ≤ ∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  · let δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    let T : Set ℂ := ⋃ k : ℕ, thickening (ε / 2) (Ω k)
    have hT_open : IsOpen T := isOpen_iUnion fun k ↦ isOpen_thickening
    let g : ℂ → ℝ := T.indicator (fun _ ↦ (1 : ℝ))
    have hg_loc : LocallyIntegrable g volume := by
      have hg_meas : AEStronglyMeasurable g volume :=
        (aestronglyMeasurable_indicator_iff hT_open.measurableSet).2 aestronglyMeasurable_const
      refine fun z ↦ ⟨closedBall z 1, closedBall_mem_nhds z one_pos, ?_⟩
      refine (integrableOn_const (C := (1 : ℝ)) (by simp [Complex.volume_closedBall])).mono'
        (hg_meas.mono_measure Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with w _
      by_cases hw : w ∈ T <;> simp [g, hw]
    let χ : ℂ → ℝ := (planarRadialKernel δ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    have hχ_cinf : ContDiff ℝ ∞ χ :=
      (hasCompactSupport_planarRadialKernel hδ).contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_planarRadialKernel δ) hg_loc
    have hχ_def : ∀ z : ℂ, χ z = ∫ y : ℂ, planarRadialKernel δ y * g (z - y) := fun z ↦ by
      simp [χ, convolution_def]
    have h_int_ker_g : ∀ z : ℂ,
        Integrable (fun y : ℂ ↦ planarRadialKernel δ y * g (z - y)) volume :=
      fun z ↦ by
        have h1 : Integrable (planarRadialKernel δ) volume :=
          (contDiff_planarRadialKernel δ).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_planarRadialKernel hδ)
        refine h1.mono' ((contDiff_planarRadialKernel δ).continuous.aestronglyMeasurable.mul
          (((measurable_const.indicator hT_open.measurableSet).comp
            (continuous_const.sub continuous_id).measurable).aestronglyMeasurable))
          (ae_of_all _ fun y ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (planarRadialKernel_nonneg δ y)]
        have hg_le : ‖g (z - y)‖ ≤ 1 := by by_cases hz : z - y ∈ T <;> simp [g, hz]
        exact mul_le_of_le_one_right (planarRadialKernel_nonneg δ y) hg_le
    have hχ_mem : ∀ z : ℂ, χ z ∈ Icc (0 : ℝ) 1 := fun z ↦ by
      rw [hχ_def z]
      refine ⟨integral_nonneg fun y ↦ mul_nonneg (planarRadialKernel_nonneg δ y)
        (by by_cases hz : z - y ∈ T <;> simp [g, hz]), ?_⟩
      have hker : Integrable (planarRadialKernel δ) volume :=
        (contDiff_planarRadialKernel δ).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_planarRadialKernel hδ)
      calc ∫ y : ℂ, planarRadialKernel δ y * g (z - y)
          ≤ ∫ y : ℂ, planarRadialKernel δ y := by
            refine integral_mono (h_int_ker_g z) hker fun y ↦ ?_
            have hg_le : g (z - y) ≤ 1 := by by_cases hz : z - y ∈ T <;> simp [g, hz]
            exact mul_le_of_le_one_right (planarRadialKernel_nonneg δ y) hg_le
        _ = 1 := integral_planarRadialKernel hδ
    have hχ_eq_one_ball : ∀ k : ℕ, ∀ z ∈ Ω k, ∀ w ∈ ball z δ, χ w = 1 := fun k z hz w hw ↦ by
      rw [hχ_def w]
      have h_eq : ∀ y : ℂ, planarRadialKernel δ y * g (w - y) = planarRadialKernel δ y := fun y ↦ by
        by_cases hy : y ∈ closedBall (0 : ℂ) δ
        · have hwz : dist w z < δ := mem_ball.1 hw
          have hy_n : ‖y‖ ≤ δ := mem_closedBall_zero_iff.1 hy
          have hdist : dist (w - y) z < ε / 2 := by
            calc dist (w - y) z ≤ dist (w - y) w + dist w z := dist_triangle _ _ _
              _ = ‖y‖ + dist w z := by simp [dist_eq_norm]
              _ < δ + δ := add_lt_add_of_le_of_lt hy_n hwz
              _ = ε / 2 := by dsimp [δ]; ring
          have hmemT : w - y ∈ T := mem_iUnion.2 ⟨k, mem_thickening_iff.2 ⟨z, hz, hdist⟩⟩
          simp [g, indicator_of_mem hmemT]
        · have hnot : y ∉ tsupport (planarRadialKernel δ) := by
            rwa [tsupport_planarRadialKernel_eq hδ]
          simp [image_eq_zero_of_notMem_tsupport hnot]
      simp_rw [h_eq, integral_planarRadialKernel hδ]
    have hχ_eq_zero_ball : ∀ z : ℂ, z ∉ (⋃ k : ℕ, thickening ε (Ω k)) →
        ∀ w ∈ ball z δ, χ w = 0 := fun z hz w hw ↦ by
      rw [hχ_def w]
      have h_eq : ∀ y : ℂ, planarRadialKernel δ y * g (w - y) = 0 := fun y ↦ by
        by_cases hy : y ∈ closedBall (0 : ℂ) δ
        · have hnotT : w - y ∉ T := fun hT_mem ↦ by
            obtain ⟨k, hk⟩ := mem_iUnion.1 hT_mem
            obtain ⟨x, hx, hdist⟩ := mem_thickening_iff.1 hk
            have hwz : dist w z < δ := mem_ball.1 hw
            have hy_n : ‖y‖ ≤ δ := mem_closedBall_zero_iff.1 hy
            have hdxz : dist z x < ε := by
              calc dist z x ≤ dist z w + dist w (w - y) + dist (w - y) x :=
                    dist_triangle4 z w (w - y) x
                _ = dist w z + ‖y‖ + dist (w - y) x := by
                    rw [dist_comm z w]; simp [dist_eq_norm]
                _ < δ + δ + ε / 2 := add_lt_add (add_lt_add_of_lt_of_le hwz hy_n) hdist
                _ = ε := by dsimp [δ]; ring
            exact hz (mem_iUnion.2 ⟨k, mem_thickening_iff.2 ⟨x, hx, hdxz⟩⟩)
          simp [g, indicator_of_notMem hnotT]
        · have hnot : y ∉ tsupport (planarRadialKernel δ) := by
            rwa [tsupport_planarRadialKernel_eq hδ]
          simp [image_eq_zero_of_notMem_tsupport hnot]
      simp_rw [h_eq, integral_zero]
    refine ⟨χ, hχ_cinf, hχ_mem, fun k z hz ↦ hχ_eq_one_ball k z hz z (mem_ball_self hδ),
      fun z hz ↦ hχ_eq_zero_ball z hz z (mem_ball_self hδ), ?_, ?_⟩
    · intro z hz_tsupp
      by_contra hz_not
      have hz_notin_U : ∀ k : ℕ, z ∉ Ω k := fun k hzΩ ↦ by
        have hfd0 : ∀ w ∈ ball z δ, fderiv ℝ χ w = 0 := fun w hw ↦ by
          have hev_w : χ =ᶠ[𝓝 w] Function.const ℂ (1 : ℝ) :=
            Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun y hy ↦
              hχ_eq_one_ball k z hzΩ y hy
          rw [hev_w.fderiv_eq, fderiv_const]; rfl
        exact (notMem_tsupport_iff_eventuallyEq.2
          (Filter.mem_of_superset (ball_mem_nhds z hδ) hfd0)) hz_tsupp
      have hz_notin_th : z ∉ ⋃ k : ℕ, thickening ε (Ω k) := fun hzth ↦ by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hzth
        exact hz_not (mem_iUnion.2 ⟨k, hk, hz_notin_U k⟩)
      have hfd0 : ∀ w ∈ ball z δ, fderiv ℝ χ w = 0 := fun w hw ↦ by
        have hev_w : χ =ᶠ[𝓝 w] Function.const ℂ (0 : ℝ) :=
          Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun y hy ↦
            hχ_eq_zero_ball z hz_notin_th y hy
        rw [hev_w.fderiv_eq, fderiv_const]; rfl
      exact (notMem_tsupport_iff_eventuallyEq.2
        (Filter.mem_of_superset (ball_mem_nhds z hδ) hfd0)) hz_tsupp
    · intro z
      have hfd_at := (hasCompactSupport_planarRadialKernel hδ).hasFDerivAt_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((contDiff_planarRadialKernel δ).of_le (by simp)) hg_loc z
      rw [hfd_at.fderiv]
      change ‖((fderiv ℝ (planarRadialKernel δ)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ,
          volume] g) z‖ ≤ _
      let L0 : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
        (ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ
      have h_int_fd : Integrable (fun y : ℂ ↦
          L0 (fderiv ℝ (planarRadialKernel δ) y) (g (z - y))) volume := by
        have h_k : Integrable (fun y : ℂ ↦ ‖fderiv ℝ (planarRadialKernel δ) y‖) volume :=
          ((contDiff_planarRadialKernel δ).continuous_fderiv
            (by simp)).norm.integrable_of_hasCompactSupport
            ((hasCompactSupport_planarRadialKernel hδ).fderiv ℝ).norm
        have h_sm : AEStronglyMeasurable (fun y : ℂ ↦
            L0 (fderiv ℝ (planarRadialKernel δ) y) (g (z - y))) volume := by
          have h_eq : (fun y : ℂ ↦ L0 (fderiv ℝ (planarRadialKernel δ) y) (g (z - y))) =
              fun y ↦ g (z - y) • fderiv ℝ (planarRadialKernel δ) y := funext fun y ↦ by
            ext v; simp [L0, smul_eq_mul, mul_comm]
          rw [h_eq]
          have hf_m : AEStronglyMeasurable (fderiv ℝ (planarRadialKernel δ)) volume :=
            ((contDiff_planarRadialKernel δ).continuous_fderiv (by simp)).aestronglyMeasurable
          have hg_m : AEStronglyMeasurable (fun y : ℂ ↦ g (z - y)) volume :=
            ((measurable_const.indicator hT_open.measurableSet).comp
              (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
          exact hg_m.smul hf_m
        refine (h_k.const_mul ‖L0‖).mono' h_sm (ae_of_all _ fun y ↦ ?_)
        have hg_le : ‖g (z - y)‖ ≤ 1 := by by_cases hz : z - y ∈ T <;> simp [g, hz]
        calc ‖L0 (fderiv ℝ (planarRadialKernel δ) y) (g (z - y))‖
            ≤ ‖L0‖ * ‖fderiv ℝ (planarRadialKernel δ) y‖ * ‖g (z - y)‖ :=
              L0.le_opNorm₂ (fderiv ℝ (planarRadialKernel δ) y) (g (z - y))
          _ ≤ ‖L0‖ * ‖fderiv ℝ (planarRadialKernel δ) y‖ * 1 :=
              mul_le_mul_of_nonneg_left hg_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖L0‖ * ‖fderiv ℝ (planarRadialKernel δ) y‖ := mul_one _
      have h_op_le : ‖L0‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun r ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg r))
          fun v ↦ ?_
        simp only [L0, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
          smul_eq_mul, Real.norm_eq_abs, abs_mul]
        calc |A v| * |r| ≤ (‖A‖ * ‖v‖) * ‖r‖ :=
              mul_le_mul_of_nonneg_right (A.le_opNorm v) (abs_nonneg r)
          _ = ‖A‖ * ‖r‖ * ‖v‖ := by ring
      have h_ker_fd_int : Integrable (fun y : ℂ ↦ ‖fderiv ℝ (planarRadialKernel δ) y‖) volume :=
        ((contDiff_planarRadialKernel δ).continuous_fderiv
          (by simp)).norm.integrable_of_hasCompactSupport
          ((hasCompactSupport_planarRadialKernel hδ).fderiv ℝ).norm
      calc ‖((fderiv ℝ (planarRadialKernel δ)) ⋆[L0, volume] g) z‖
          = ‖∫ y : ℂ, L0 (fderiv ℝ (planarRadialKernel δ) y) (g (z - y))‖ := by
              simp [convolution_def]
        _ ≤ ∫ y : ℂ, ‖L0 (fderiv ℝ (planarRadialKernel δ) y) (g (z - y))‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℂ, ‖fderiv ℝ (planarRadialKernel δ) y‖ := by
            refine integral_mono h_int_fd.norm h_ker_fd_int fun y ↦ ?_
            have hg_le : ‖g (z - y)‖ ≤ 1 := by by_cases hz : z - y ∈ T <;> simp [g, hz]
            have h1 := L0.le_opNorm₂ (fderiv ℝ (planarRadialKernel δ) y) (g (z - y))
            have h2 : ‖L0‖ * ‖fderiv ℝ (planarRadialKernel δ) y‖ * ‖g (z - y)‖ ≤
                1 * ‖fderiv ℝ (planarRadialKernel δ) y‖ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h_op_le (norm_nonneg _)) hg_le
                (norm_nonneg _) (by positivity)
            linarith
        _ = δ⁻¹ * ∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖ :=
            integral_norm_fderiv_planarRadialKernel hδ
        _ ≤ 4 * ((∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖) + 1) / ε := by
            have h_eq : δ⁻¹ = 4 / ε := by dsimp [δ]; field_simp [hε.ne']
            rw [h_eq]
            have hnn : 0 ≤ ∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖ :=
              integral_nonneg fun _ ↦ norm_nonneg _
            have h1 : 0 ≤ 4 / ε := by positivity
            calc 4 / ε * ∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖
                ≤ 4 / ε * ((∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖) + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) h1
              _ = 4 * ((∫ w : ℂ, ‖fderiv ℝ (planarRadialKernel 1) w‖) + 1) / ε := by ring

end SeparatedCutoff

/-! ### 4. Holomorphic Gluing-and-Correction Approximation Method -/

section PlanarDbarApprox

/-- **Holomorphic `L²`-Bergman mean-value bound on discs.** If `F : ℂ → ℂ` is holomorphic on
`ball z r` (`0 < r`) and square-integrable on `ball z r`, then
`‖F z‖ ≤ (π * r ^ 2)⁻¹ * (√(π * r ^ 2) * √(∫ w in ball z r, ‖F w‖ ^ 2))`. -/
theorem norm_le_inv_pi_radius_mul_sqrt_l2_of_differentiableOn_ball {F : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : DifferentiableOn ℂ F (ball z r))
    (hF_l2 : IntegrableOn (fun w ↦ ‖F w‖ ^ 2) (ball z r) volume) :
    ‖F z‖ ≤ (Real.pi * r ^ 2)⁻¹ * (√(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖F w‖ ^ 2)) := by
  have h_vol : (volume (ball z r)).toReal = Real.pi * r ^ 2 := by
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  have hF_l1 : IntegrableOn F (ball z r) volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).add
      hF_l2).mono' (hF.continuousOn.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w _
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖F w‖ - 1), sq_nonneg ‖F w‖]
  have h_mv : (Real.pi * r ^ 2 : ℂ) * F z = ∫ w in ball z r, F w := by
    have h_trans : ∫ w in ball z r, F w = ∫ y in ball (0 : ℂ) r, F (z + y) := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← integral_add_left_eq_self (fun y ↦ (ball z r).indicator F y) z]
      congr 1; ext y
      by_cases hy : y ∈ ball (0 : ℂ) r
      · have hy' : z + y ∈ ball z r := by simpa [mem_ball, dist_eq_norm] using hy
        simp [hy, hy']
      · have hy' : z + y ∉ ball z r := by simpa [mem_ball, dist_eq_norm] using hy
        simp [hy, hy']
    rw [h_trans, ← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
    have htarget : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    have h_pc_int : IntegrableOn (fun p : ℝ × ℝ ↦
        p.1 • (ball (0 : ℂ) r).indicator (fun y ↦ F (z + y)) (Complex.polarCoord.symm p))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      have h_F_ball0 : IntegrableOn (fun y : ℂ ↦ F (z + y)) (ball (0 : ℂ) r) volume := by
        rw [← integrable_indicator_iff measurableSet_ball]
        have h_eq : (ball (0 : ℂ) r).indicator (fun w ↦ F (z + w)) =
            fun y : ℂ ↦ (ball z r).indicator F (z + y) := by
          ext y
          by_cases hy : y ∈ ball (0 : ℂ) r
          · have hy' : z + y ∈ ball z r := by simpa [mem_ball, dist_eq_norm] using hy
            simp [hy, hy']
          · have hy' : z + y ∉ ball z r := by simpa [mem_ball, dist_eq_norm] using hy
            simp [hy, hy']
        rw [h_eq]
        exact ((integrable_indicator_iff measurableSet_ball).2 hF_l1).comp_add_left z
      let G0 : ℂ → ℂ := (ball (0 : ℂ) r).indicator (fun w ↦ F (z + w))
      have hG0_int : Integrable G0 volume :=
        (integrable_indicator_iff measurableSet_ball).2 h_F_ball0
      have h_eq_G0 : (fun p : ℝ × ℝ ↦
          p.1 • (ball (0 : ℂ) r).indicator (fun y ↦ F (z + y)) (Complex.polarCoord.symm p)) =
          fun p : ℝ × ℝ ↦ p.1 • G0 (Complex.polarCoord.symm p) := rfl
      rw [h_eq_G0, ← Complex.polarCoord_target]
      have h_meas_pc : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          p.1 • G0 (Complex.polarCoord.symm p)) (volume.restrict Complex.polarCoord.target) := by
        have h_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F (z + Complex.polarCoord.symm p))
            (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi) :=
          hF.continuousOn.comp
            ((continuous_const (y := z)).add continuous_complex_polarCoord_symm).continuousOn
            fun p hp ↦ by
              simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
                abs_of_pos hp.1.1]
              exact hp.1.2
        have h_ind_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
            (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi).indicator
              (fun q ↦ F (z + Complex.polarCoord.symm q)) p)
            (volume.restrict Complex.polarCoord.target) :=
          ((aestronglyMeasurable_indicator_iff
            (measurableSet_Ioo.prod measurableSet_Ioo)).2
            (h_cont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo))).mono_measure
            Measure.restrict_le_self
        refine continuous_fst.aestronglyMeasurable.smul (h_ind_meas.congr ?_)
        filter_upwards [ae_restrict_mem Complex.polarCoord.open_target.measurableSet] with p hp
        have hp1 : 0 < p.1 := hp.1
        have h_mem_iff : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r ↔ p.1 < r := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp1]
        by_cases hrp : p.1 < r
        · have hp_s : p ∈ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hrp⟩, hp.2⟩
          rw [indicator_of_mem hp_s]
          dsimp only [G0]
          rw [indicator_of_mem (h_mem_iff.2 hrp)]
        · have hp_s : p ∉ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hrp h.1.2
          rw [indicator_of_notMem hp_s]
          dsimp only [G0]
          rw [indicator_of_notMem (mt h_mem_iff.1 hrp)]
      refine ⟨h_meas_pc, ?_⟩
      have hlin : (∫⁻ p in Complex.polarCoord.target, ‖p.1 • G0 (Complex.polarCoord.symm p)‖ₑ) =
          ∫⁻ p in Complex.polarCoord.target,
            ENNReal.ofReal p.1 • ‖G0 (Complex.polarCoord.symm p)‖ₑ :=
        setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp ↦ by
          rw [eNorm_smul, Real.eNorm_eq_ofReal hp.1.le, smul_eq_mul]
      change (∫⁻ p in Complex.polarCoord.target, ‖p.1 • G0 (Complex.polarCoord.symm p)‖ₑ) < ⊤
      rw [hlin]
      have h_eq_pc : (∫⁻ p in Complex.polarCoord.target,
          ENNReal.ofReal p.1 • ‖G0 (Complex.polarCoord.symm p)‖ₑ) =
          ∫⁻ y : ℂ, ‖G0 y‖ₑ :=
        Complex.lintegral_comp_polarCoord_symm (fun y ↦ ‖G0 y‖ₑ)
      rw [h_eq_pc]
      exact hG0_int.2
    rw [_root_.polarCoord_target]
    have hfub := integral_prod (fun p : ℝ × ℝ ↦
        p.1 • (ball (0 : ℂ) r).indicator (fun y ↦ F (z + y)) (Complex.polarCoord.symm p))
      (by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_pc_int
        exact h_pc_int)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hfub
    rw [hfub]
    have h_inner_eq : ∀ ρ ∈ Ioi (0 : ℝ),
        (∫ θ in Ioo (-Real.pi) Real.pi, ρ • (ball (0 : ℂ) r).indicator
          (fun y ↦ F (z + y)) (Complex.polarCoord.symm (ρ, θ))) =
        (Ioo (0 : ℝ) r).indicator (fun ρ ↦ (2 * Real.pi * ρ : ℂ) * F z) ρ := fun ρ hρ ↦ by
      by_cases hρr : ρ < r
      · rw [indicator_of_mem (⟨hρ, hρr⟩ : ρ ∈ Ioo (0 : ℝ) r)]
        have h_ind_eq : ∀ θ : ℝ,
            (ball (0 : ℂ) r).indicator (fun y ↦ F (z + y)) (Complex.polarCoord.symm (ρ, θ)) =
            F (circleMap z ρ θ) := fun θ ↦ by
          have hmem : Complex.polarCoord.symm (ρ, θ) ∈ ball (0 : ℂ) r := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ]; exact hρr
          have hcm : z + Complex.polarCoord.symm (ρ, θ) = circleMap z ρ θ := by
            simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I]
          rw [indicator_of_mem hmem, hcm]
        simp_rw [h_ind_eq, Complex.real_smul]
        rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc]
        have hper : Function.Periodic (fun θ ↦ F (circleMap z ρ θ)) (2 * Real.pi) := fun θ ↦ by
          dsimp only
          rw [periodic_circleMap]
        have heq_int : (∫ θ in Ioc (-Real.pi) Real.pi, F (circleMap z ρ θ)) =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap z ρ θ) := by
          rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
          simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
            hper.intervalIntegral_add_eq (-Real.pi) 0
        rw [heq_int]
        have h_dif : DifferentiableOn ℂ F (closedBall z ρ) :=
          hF.mono (closedBall_subset_ball hρr)
        have hcauchy := h_dif.circleIntegral_sub_inv_smul (mem_ball_self hρ)
        have h_c_eq : (∮ ζ in C(z, ρ), (ζ - z)⁻¹ • F ζ) =
            I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap z ρ θ) := by
          rw [circleIntegral]
          have h_simp : (fun θ : ℝ ↦ deriv (circleMap z ρ) θ • ((circleMap z ρ θ - z)⁻¹ •
              F (circleMap z ρ θ))) = fun θ : ℝ ↦ I • F (circleMap z ρ θ) := by
            ext θ
            rw [deriv_circleMap, circleMap_sub_center]
            have hne : circleMap 0 ρ θ ≠ 0 := by simp [circleMap, hρ.ne', Complex.exp_ne_zero]
            simp only [smul_eq_mul]
            field_simp [hne]
          rw [h_simp, intervalIntegral.integral_smul, smul_eq_mul]
        rw [h_c_eq] at hcauchy
        have h_div_I : (∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap z ρ θ)) =
            (2 * Real.pi : ℂ) * F z := by
          have hI : I ≠ 0 := I_ne_zero
          rw [smul_eq_mul] at hcauchy
          apply mul_left_cancel₀ hI
          calc I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap z ρ θ)
              = (2 * ↑Real.pi * I) * F z := hcauchy
            _ = I * ((2 * ↑Real.pi) * F z) := by ring
        rw [h_div_I]
        ring
      · rw [indicator_of_notMem (fun (h : ρ ∈ Ioo (0 : ℝ) r) ↦ hρr h.2)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
        have hnot : Complex.polarCoord.symm (ρ, θ) ∉ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ]; exact hρr
        rw [indicator_of_notMem hnot, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h_inner_eq,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 Ioo_subset_Ioi_self]
    have h_int_rad : ∫ ρ in Ioo (0 : ℝ) r, (2 * Real.pi * ρ : ℂ) * F z =
        (Real.pi * r ^ 2 : ℂ) * F z := by
      have h1 : (fun ρ : ℝ ↦ (2 * Real.pi * ρ : ℂ) * F z) =
          fun ρ : ℝ ↦ ((2 * Real.pi : ℂ) * F z) * (ρ : ℂ) := funext fun ρ ↦ by ring
      rw [h1, integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hr.le]
      have h_coe : ∫ ρ in (0 : ℝ)..r, (ρ : ℂ) = ((∫ ρ in (0 : ℝ)..r, ρ : ℝ) : ℂ) := by
        simpa only [ofRealCLM_apply, id_eq] using
          ofRealCLM.intervalIntegral_comp_comm
            (continuous_id.intervalIntegrable (μ := volume) 0 r)
      rw [h_coe, integral_id]
      push_cast
      ring
    exact h_int_rad.symm
  have h_norm_int :
      ‖∫ w in ball z r, F w‖ ≤ √(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖F w‖ ^ 2) := by
    have h1 : ‖∫ w in ball z r, F w‖ ≤ ∫ w in ball z r, ‖F w‖ := norm_integral_le_integral_norm _
    have h_l1_norm : IntegrableOn (fun w : ℂ ↦ ‖F w‖) (ball z r) volume := hF_l1.norm
    have h_cs_sq : (∫ w in ball z r, ‖F w‖) ^ 2 ≤
        (Real.pi * r ^ 2) * ∫ w in ball z r, ‖F w‖ ^ 2 := by
      have h_poly : ∀ t : ℝ, 0 ≤ t ^ 2 * (Real.pi * r ^ 2) - 2 * t * (∫ w in ball z r, ‖F w‖) +
          ∫ w in ball z r, ‖F w‖ ^ 2 := fun t ↦ by
        have h_int_poly : IntegrableOn (fun w : ℂ ↦ (t - ‖F w‖) ^ 2) (ball z r) volume := by
          have h1 : IntegrableOn (fun _ : ℂ ↦ t ^ 2) (ball z r) volume :=
            integrableOn_const measure_ball_lt_top.ne
          have h2 : IntegrableOn (fun w : ℂ ↦ 2 * t * ‖F w‖) (ball z r) volume :=
            h_l1_norm.const_mul (2 * t)
          exact ((h1.sub h2).add hF_l2).congr_fun (fun w _ ↦ by
            dsimp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_ball
        have hnn : 0 ≤ ∫ w in ball z r, (t - ‖F w‖) ^ 2 :=
          setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
        have hexp : ∫ w in ball z r, (t - ‖F w‖) ^ 2 =
            t ^ 2 * (Real.pi * r ^ 2) - 2 * t * (∫ w in ball z r, ‖F w‖) +
              ∫ w in ball z r, ‖F w‖ ^ 2 := by
          have h1 : IntegrableOn (fun _ : ℂ ↦ t ^ 2) (ball z r) volume :=
            integrableOn_const measure_ball_lt_top.ne
          have h2 : IntegrableOn (fun w : ℂ ↦ 2 * t * ‖F w‖) (ball z r) volume :=
            h_l1_norm.const_mul (2 * t)
          have h12 : IntegrableOn (fun w : ℂ ↦ t ^ 2 - 2 * t * ‖F w‖) (ball z r) volume :=
            h1.sub h2
          have hint_sub : ∫ w in ball z r, (t ^ 2 - 2 * t * ‖F w‖) =
              (∫ _ in ball z r, t ^ 2) - ∫ w in ball z r, 2 * t * ‖F w‖ :=
            integral_sub h1 h2
          have h_fun : (fun w : ℂ ↦ (t - ‖F w‖) ^ 2) =
              fun w : ℂ ↦ (t ^ 2 - 2 * t * ‖F w‖) + ‖F w‖ ^ 2 := by
            ext w; ring
          rw [h_fun, integral_add h12 hF_l2, hint_sub, setIntegral_const, Measure.real_def,
            h_vol, smul_eq_mul, mul_comm (Real.pi * r ^ 2), integral_const_mul]
        linarith
      have h_quad := h_poly ((∫ w in ball z r, ‖F w‖) / (Real.pi * r ^ 2))
      have hpos : 0 < Real.pi * r ^ 2 := by positivity
      have h_eq : ((∫ w in ball z r, ‖F w‖) / (Real.pi * r ^ 2)) ^ 2 * (Real.pi * r ^ 2) -
          2 * ((∫ w in ball z r, ‖F w‖) / (Real.pi * r ^ 2)) * (∫ w in ball z r, ‖F w‖) +
          ∫ w in ball z r, ‖F w‖ ^ 2 =
          -(∫ w in ball z r, ‖F w‖) ^ 2 / (Real.pi * r ^ 2) + ∫ w in ball z r, ‖F w‖ ^ 2 := by
        field_simp [hpos.ne']
        ring
      rw [h_eq, neg_div] at h_quad
      have h_le : (∫ w in ball z r, ‖F w‖) ^ 2 / (Real.pi * r ^ 2) ≤
          ∫ w in ball z r, ‖F w‖ ^ 2 := by linarith
      exact ((div_le_iff₀ hpos).1 h_le).trans_eq (mul_comm _ _)
    calc ‖∫ w in ball z r, F w‖
        ≤ ∫ w in ball z r, ‖F w‖ := h1
      _ = √((∫ w in ball z r, ‖F w‖) ^ 2) :=
          (Real.sqrt_sq (setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _)).symm
      _ ≤ √((Real.pi * r ^ 2) * ∫ w in ball z r, ‖F w‖ ^ 2) := Real.sqrt_le_sqrt h_cs_sq
      _ = √(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖F w‖ ^ 2) :=
          Real.sqrt_mul (by positivity) _
  have h_mul : Real.pi * r ^ 2 * ‖F z‖ ≤ √(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖F w‖ ^ 2) := by
    calc Real.pi * r ^ 2 * ‖F z‖
        = ‖(Real.pi * r ^ 2 : ℂ) * F z‖ := by
          rw [norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
      _ = ‖∫ w in ball z r, F w‖ := by rw [h_mv]
      _ ≤ √(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖F w‖ ^ 2) := h_norm_int
  calc ‖F z‖ = (Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2 * ‖F z‖) := by
        field_simp [(by positivity : Real.pi * r ^ 2 ≠ 0)]
    _ ≤ (Real.pi * r ^ 2)⁻¹ * (√(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖F w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h_mul (by positivity)

/-- **Hörmander gluing-and-correction `∂̄`-approximation method on `ℂ`.**
Given a `C¹` cutoff `χ : ℂ → ℝ` valued in `[0, 1]`, a model map `h : ℂ → ℂ` holomorphic on an
open set `U` containing `tsupport (fderiv ℝ χ)` outside which `χ` vanishes, a real-valued
subharmonic function `u : ℂ → ℝ`, and `0 ≤ I_err` with
`2⁻¹ * ∫ z, ‖conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 * Real.exp (-u z) ≤ I_err ^ 2`
(together with finite weighted `L²` integrability), there exists an entire function `f : ℂ → ℂ`
satisfying both the interior error bound on every disc where `χ = 1` and the global growth bound
on every unit disc `ball z 1`. Note: for `r ≤ max 1 (‖z‖ / 3)` (in particular when `‖z‖ ≤ 3` and
`r = 1`), `1 + (‖z‖ + r)^2 ≤ 3 + 2‖z‖^2` (whereas for `r ≤ ‖z‖ / 3`,
`1 + (‖z‖ + r)^2 ≤ 1 + 16/9 ‖z‖^2 ≤ 2 + 2‖z‖^2`). -/
theorem exists_entire_dbar_approx
    {χ : ℂ → ℝ} (hχ_smooth : ContDiff ℝ 1 χ) (hχ_mem : ∀ z : ℂ, χ z ∈ Icc (0 : ℝ) 1)
    {U : Set ℂ} (hU : IsOpen U) (hχ_zero : ∀ z : ℂ, z ∉ U → χ z = 0)
    (hU_supp : tsupport (fderiv ℝ χ) ⊆ U)
    {h : ℂ → ℂ} (hh_hol : DifferentiableOn ℂ h U)
    {u : ℂ → ℝ} (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {I_err : ℝ} (_hI_nonneg : 0 ≤ I_err)
    (hg_int : Integrable (fun z ↦
      ‖conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 * Real.exp (-u z)) volume)
    (hg_bound : 2⁻¹ * ∫ z,
      ‖conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 * Real.exp (-u z) ≤ I_err ^ 2) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
        (∀ w ∈ ball z r, χ w = 1) → (∀ w ∈ ball z r, w ∈ U) →
        ∀ M_u : ℝ, (∀ w ∈ ball z r, Real.exp ((2⁻¹ : ℝ) * u w) ≤ M_u) →
        ‖f z - h z‖ ≤ (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) * I_err * M_u) ∧
      (∀ z : ℂ, ∀ M_h M_u : ℝ,
        (∀ w ∈ ball z 1, ‖h w‖ ≤ M_h) →
        (∀ w ∈ ball z 1, Real.exp ((2⁻¹ : ℝ) * u w) ≤ M_u) →
        ‖f z‖ ≤ M_h + (3 + 2 * ‖z‖ ^ 2) / √Real.pi * I_err * M_u) := by
  let g : ℂ → ℂ := fun z ↦ conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z
  have hχ_c_smooth : ContDiff ℝ 1 (fun w ↦ (χ w : ℂ)) :=
    ofRealCLM.contDiff.comp hχ_smooth
  have hg_cont : Continuous fun z ↦ conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 :=
    continuous_iff_continuousAt.2 fun z ↦
      (hχ_c_smooth.contDiffAt.conjWirtingerDeriv_apply (m := 0) (by norm_num) 1).continuousAt
  have hg_supp_eq : ∀ z : ℂ, z ∉ tsupport (fderiv ℝ χ) →
      conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 = 0 := fun z hz ↦ by
    have hev : fderiv ℝ χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    have hf0 : fderiv ℝ χ z = 0 := hev.self_of_nhds
    have hfd_c : fderiv ℝ (fun w ↦ (χ w : ℂ)) z =
        ofRealCLM.comp (fderiv ℝ χ z) :=
      (ofRealCLM.hasFDerivAt.comp z (hχ_smooth.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [TauCeti.conjWirtingerDeriv_apply, hfd_c, hf0]
    simp
  have h_tsupp_chi : tsupport χ ⊆ U := by
    intro z hz
    by_contra hzU
    have hnot_fd : z ∉ tsupport (fderiv ℝ χ) := fun hm ↦ hzU (hU_supp hm)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 (notMem_tsupport_iff_eventuallyEq.1 hnot_fd)
    have hconst : ∀ w ∈ ball z δ, χ w = 0 := fun w hw ↦ by
      have hfd_ball : ∀ y ∈ ball z δ, fderiv ℝ χ y = 0 := fun y hy ↦ hδ_sub hy
      have hdiff : DifferentiableOn ℝ χ (ball z δ) :=
        (hχ_smooth.differentiable one_ne_zero).differentiableOn
      have h_eq := (convex_ball z δ).is_const_of_fderivWithin_eq_zero hdiff (fun y hy ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hy]; exact hfd_ball y hy) (mem_ball_self hδ) hw
      rw [← h_eq, hχ_zero z hzU]
    exact (notMem_tsupport_iff_eventuallyEq.2
      (Filter.mem_of_superset (ball_mem_nhds z hδ) hconst)) hz
  have hg_meas : AEStronglyMeasurable g volume := by
    have h_ind : g = U.indicator g := by
      ext z
      by_cases hz : z ∈ U
      · simp [indicator_of_mem hz]
      · simp [g, indicator_of_notMem hz, hg_supp_eq z fun hm ↦ hz (hU_supp hm)]
    rw [h_ind]
    exact (aestronglyMeasurable_indicator_iff hU.measurableSet).2
      ((hg_cont.continuousOn.mul hh_hol.continuousOn).aestronglyMeasurable hU.measurableSet)
  obtain ⟨β, hβ_meas, hβ_l2loc, hβ_weak, hβ_int, hβ_le⟩ :=
    exists_hasWeakConjWirtingerDerivOn_hormander_l2 hu hg_meas hg_int
  let χh : ℂ → ℂ := fun z ↦ (χ z : ℂ) * h z
  have hχh_c1 : ContDiff ℝ 1 χh := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U
    · exact (hχ_c_smooth.contDiffAt.mul
        ((hh_hol.contDiffOn hU).contDiffAt (hU.mem_nhds hzU) |>.restrict_scalars ℝ))
    · have hnot : z ∉ tsupport χ := fun hm ↦ hzU (h_tsupp_chi hm)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with w hw
      simp [χh, hw]
  have hχh_deriv : ∀ z : ℂ, conjWirtingerDeriv χh z 1 = g z := fun z ↦ by
    by_cases hzU : z ∈ U
    · have hc_hd : HasFDerivAt (fun w ↦ (χ w : ℂ)) (fderiv ℝ (fun w ↦ (χ w : ℂ)) z) z :=
        (hχ_c_smooth.differentiable one_ne_zero z).hasFDerivAt
      have hh_hd : HasFDerivAt h ((fderiv ℂ h z).restrictScalars ℝ) z :=
        ((hh_hol.differentiableAt (hU.mem_nhds hzU)).hasFDerivAt).restrictScalars ℝ
      have hmul_hd := hc_hd.mul hh_hd
      have hfd : fderiv ℝ χh z = (χ z : ℂ) • (fderiv ℂ h z).restrictScalars ℝ +
          h z • fderiv ℝ (fun w ↦ (χ w : ℂ)) z := hmul_hd.fderiv
      rw [TauCeti.conjWirtingerDeriv_apply, hfd]
      simp only [g, TauCeti.conjWirtingerDeriv_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
      have h_hol_c : (fderiv ℂ h z) (I * 1) = I * (fderiv ℂ h z) 1 := by
        simp
      rw [h_hol_c]
      ring_nf
      rw [Complex.I_sq]
      ring
    · have hnot_c : z ∉ tsupport χ := fun hm ↦ hzU (h_tsupp_chi hm)
      have hev : χh =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot_c] with w hw
        simp [χh, hw]
      have hfd0 : fderiv ℝ χh z = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      have hnot_fd : z ∉ tsupport (fderiv ℝ χ) := fun hm ↦ hzU (hU_supp hm)
      have hg0 : conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 = 0 := hg_supp_eq z hnot_fd
      rw [TauCeti.conjWirtingerDeriv_apply, hfd0]
      simp [g, hg0]
  have hχh_weak : HasWeakConjWirtingerDerivOn volume ⊤ χh g := by
    have h1 := TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := (volume : Measure ℂ))
      (Ω := (⊤ : Opens ℂ)) hχh_c1.contDiffOn
    convert h1 using 1
    ext z; exact (hχh_deriv z).symm
  have hf_weak : HasWeakConjWirtingerDerivOn volume ⊤ (fun z ↦ χh z - β z) 0 := by
    convert hχh_weak.sub hβ_weak using 1
    ext z; simp [g]
  obtain ⟨f, hf_hol, hf_ae⟩ := hf_weak.exists_differentiableOn_ae_eq
  have hf_entire : Differentiable ℂ f := fun z ↦
    (hf_hol z (mem_univ z)).differentiableAt Filter.univ_mem
  have h_weighted_I : ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) ≤ I_err ^ 2 :=
    hβ_le.trans hg_bound
  have h_ball_l2_bound : ∀ (z : ℂ) (r : ℝ) (_hr : 0 < r) (M_w : ℝ)
      (_hM_w : ∀ w ∈ ball z r, (1 + ‖w‖ ^ 2) * Real.exp ((2⁻¹ : ℝ) * u w) ≤ M_w),
      IntegrableOn (fun w ↦ ‖β w‖ ^ 2) (ball z r) volume ∧
      ∫ w in ball z r, ‖β w‖ ^ 2 ≤ M_w ^ 2 * I_err ^ 2 := fun z r _hr M_w hM_w ↦ by
    have hl2 :=
      (hβ_l2loc (closedBall z r) (isCompact_closedBall z r)).mono_set ball_subset_closedBall
    refine ⟨hl2, ?_⟩
    have h_int_rhs : IntegrableOn (fun w ↦ M_w ^ 2 *
        (‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-u w))) (ball z r) volume :=
      (hβ_int.integrableOn).const_mul (M_w ^ 2)
    have hmono := setIntegral_mono_on hl2 h_int_rhs measurableSet_ball fun w hw ↦ by
      have hbw := hM_w w hw
      have hbw_sq : (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w) ≤ M_w ^ 2 := by
        calc (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w)
            = ((1 + ‖w‖ ^ 2) * Real.exp ((2⁻¹ : ℝ) * u w)) ^ 2 := by
              rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
          _ ≤ M_w ^ 2 := pow_le_pow_left₀ (by positivity) hbw 2
      have h1 : 1 ≤ M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u w)) := by
        calc (1 : ℝ) = ((1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w)) *
              (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u w)) := by
                rw [Real.exp_neg]; field_simp [(by positivity : (1 + ‖w‖ ^ 2) ^ 2 ≠ 0),
                  (Real.exp_pos _).ne']
          _ ≤ M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u w)) :=
              mul_le_mul_of_nonneg_right hbw_sq (by positivity)
      calc ‖β w‖ ^ 2 = ‖β w‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖β w‖ ^ 2 * (M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-u w))) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = M_w ^ 2 * (‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-u w)) := by
            rw [div_eq_mul_inv]; ring
    rw [integral_const_mul] at hmono
    have h_sub_all : ∫ w in ball z r, ‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-u w) ≤
        ∫ w, ‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-u w) :=
      setIntegral_le_integral hβ_int (ae_of_all _ fun _ ↦ by positivity)
    exact hmono.trans (mul_le_mul_of_nonneg_left (h_sub_all.trans h_weighted_I) (sq_nonneg M_w))
  have h_rad_bound : ∀ z w : ℂ, ∀ r : ℝ, r ≤ max 1 (‖z‖ / 3) → w ∈ ball z r →
      1 + ‖w‖ ^ 2 ≤ 3 + 2 * ‖z‖ ^ 2 := fun z w r hr_max hw ↦ by
    have hwr : ‖w - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
    have hw_norm : ‖w‖ ≤ ‖z‖ + r := by
      calc ‖w‖ ≤ ‖z‖ + ‖w - z‖ := norm_le_norm_add_norm_sub' w z
        _ ≤ ‖z‖ + r := add_le_add_right hwr.le _ |> fun h ↦ by linarith
    rcases le_max_iff.1 hr_max with hr1 | hrz
    · have h1 : ‖w‖ ≤ ‖z‖ + 1 := hw_norm.trans (by linarith)
      have hsq : ‖w‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖z‖ - 1)]
    · have h1 : ‖w‖ ≤ 4 / 3 * ‖z‖ := hw_norm.trans (by linarith)
      have hsq : ‖w‖ ^ 2 ≤ (4 / 3 * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg ‖z‖]
  refine ⟨f, hf_entire, ?_, ?_⟩
  · intro z r hr hr_max hχ1 hU_ball M_u hM_u
    have hM_u_nn : 0 ≤ M_u := (Real.exp_nonneg _).trans (hM_u z (mem_ball_self hr))
    have hβ_hol : DifferentiableOn ℂ (fun w ↦ χh w - f w) (ball z r) := by
      have h1 : DifferentiableOn ℂ χh (ball z r) :=
        (hh_hol.mono hU_ball).congr fun w hw ↦ by simp [χh, hχ1 w hw]
      exact h1.sub (hf_entire.differentiableOn.mono (subset_univ _))
    have h_eq_ae : β =ᵐ[volume.restrict (ball z r)] fun w ↦ χh w - f w := by
      have hf_ae' : (fun w ↦ χh w - β w) =ᵐ[volume] f := by
        simpa [Measure.restrict_univ] using hf_ae
      filter_upwards [ae_restrict_of_ae hf_ae'] with w hw
      linear_combination -hw
    obtain ⟨_, h_int_eq⟩ := h_ball_l2_bound z r hr ((3 + 2 * ‖z‖ ^ 2) * M_u) fun w hw ↦
      mul_le_mul (h_rad_bound z w r hr_max hw) (hM_u w hw) (Real.exp_nonneg _) (by positivity)
    have h_l2_eq : IntegrableOn (fun w ↦ ‖χh w - f w‖ ^ 2) (ball z r) volume ∧
        ∫ w in ball z r, ‖χh w - f w‖ ^ 2 = ∫ w in ball z r, ‖β w‖ ^ 2 := by
      have hl2 :=
        (hβ_l2loc (closedBall z r) (isCompact_closedBall z r)).mono_set ball_subset_closedBall
      refine ⟨hl2.congr (h_eq_ae.mono fun w hw ↦ by dsimp only; rw [hw]), ?_⟩
      exact setIntegral_congr_ae measurableSet_ball
        (((ae_restrict_iff' measurableSet_ball).1 h_eq_ae.symm).mono fun w hw hw_mem ↦ by
          have hww := hw hw_mem
          dsimp only at hww
          rw [hww])
    have hmv := norm_le_inv_pi_radius_mul_sqrt_l2_of_differentiableOn_ball hr hβ_hol h_l2_eq.1
    rw [h_l2_eq.2] at hmv
    have h_f_sub_h : ‖f z - h z‖ = ‖χh z - f z‖ := by
      rw [← norm_neg (χh z - f z)]; simp [χh, hχ1 z (mem_ball_self hr)]
    have h_sqrt_pi : √(Real.pi * r ^ 2) = √Real.pi * r := by
      rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hr.le]
    have h_sqrt_int : √(∫ w in ball z r, ‖β w‖ ^ 2) ≤ (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := by
      calc √(∫ w in ball z r, ‖β w‖ ^ 2)
          ≤ √(((3 + 2 * ‖z‖ ^ 2) * M_u) ^ 2 * I_err ^ 2) := Real.sqrt_le_sqrt h_int_eq
        _ = √((((3 + 2 * ‖z‖ ^ 2) * M_u) * I_err) ^ 2) := by ring_nf
        _ = (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := Real.sqrt_sq (by positivity)
    calc ‖f z - h z‖ = ‖χh z - f z‖ := h_f_sub_h
      _ ≤ (Real.pi * r ^ 2)⁻¹ * (√(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖β w‖ ^ 2)) := hmv
      _ = (√Real.pi * r)⁻¹ * √(∫ w in ball z r, ‖β w‖ ^ 2) := by
            have hpi : Real.pi = √Real.pi * √Real.pi := (Real.mul_self_sqrt Real.pi_nonneg).symm
            conv_lhs => lhs; rw [hpi]
            rw [h_sqrt_pi]
            field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne', hr.ne']
      _ ≤ (√Real.pi * r)⁻¹ * ((3 + 2 * ‖z‖ ^ 2) * M_u * I_err) :=
            mul_le_mul_of_nonneg_left h_sqrt_int (by positivity)
      _ = (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) * I_err * M_u := by ring
  · intro z M_h M_u hM_h hM_u
    have hM_h_nn : 0 ≤ M_h := (norm_nonneg _).trans (hM_h z (mem_ball_self zero_lt_one))
    have hM_u_nn : 0 ≤ M_u := (Real.exp_nonneg _).trans (hM_u z (mem_ball_self zero_lt_one))
    have h_l2_f : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (ball z 1) volume :=
      (hf_entire.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall z 1) |>.mono_set ball_subset_closedBall
    have hmv := norm_le_inv_pi_radius_mul_sqrt_l2_of_differentiableOn_ball zero_lt_one
      (hf_entire.differentiableOn.mono (subset_univ _)) h_l2_f
    have h_f_ae : f =ᵐ[volume.restrict (ball z 1)] fun w ↦ χh w - β w := by
      have hf_ae' : f =ᵐ[volume] fun w ↦ χh w - β w := by
        simpa [Measure.restrict_univ] using hf_ae.symm
      exact ae_restrict_of_ae hf_ae'
    have h_f_norm_l2 : √(∫ w in ball z 1, ‖f w‖ ^ 2) ≤
        √Real.pi * M_h + (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := by
      have h_vol : (volume (ball z 1)).toReal = Real.pi := by
        rw [Complex.volume_ball]; simp [NNReal.coe_real_pi]
      have hf_mem : MemLp f 2 (volume.restrict (ball z 1)) :=
        (memLp_two_iff_integrable_sq_norm
          hf_entire.continuous.aestronglyMeasurable.restrict).2 h_l2_f
      have hχh_mem : MemLp χh 2 (volume.restrict (ball z 1)) :=
        (memLp_two_iff_integrable_sq_norm
          hχh_c1.continuous.aestronglyMeasurable.restrict).2
          ((hχh_c1.continuous.norm.pow 2).continuousOn.integrableOn_compact
            (isCompact_closedBall z 1) |>.mono_set ball_subset_closedBall)
      obtain ⟨hβ_l2_1, h_int_eq⟩ := h_ball_l2_bound z 1 zero_lt_one ((3 + 2 * ‖z‖ ^ 2) * M_u)
        fun w hw ↦ mul_le_mul (h_rad_bound z w 1 (le_max_left _ _) hw) (hM_u w hw)
          (Real.exp_nonneg _) (by positivity)
      have hβ_mem : MemLp β 2 (volume.restrict (ball z 1)) :=
        (memLp_two_iff_integrable_sq_norm
          (hβ_meas.mono_measure Measure.restrict_le_self)).2 hβ_l2_1
      have h_lp_le : ‖hf_mem.toLp f‖ ≤ ‖hχh_mem.toLp χh‖ + ‖hβ_mem.toLp β‖ := by
        have h_eq : hf_mem.toLp f = hχh_mem.toLp χh - hβ_mem.toLp β := by
          apply Lp.ext
          filter_upwards [hf_mem.coeFn_toLp, Lp.coeFn_sub (hχh_mem.toLp χh) (hβ_mem.toLp β),
            hχh_mem.coeFn_toLp, hβ_mem.coeFn_toLp, h_f_ae] with w h1 h2 h3 h4 h5
          rw [h1, h2, Pi.sub_apply, h3, h4, h5]
        rw [h_eq]
        exact norm_sub_le _ _
      have h_norm_f : ‖hf_mem.toLp f‖ = √(∫ w in ball z 1, ‖f w‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), memLp_two_norm_toLp_sq hf_mem]
      have h_norm_χh : ‖hχh_mem.toLp χh‖ ≤ √Real.pi * M_h := by
        rw [← Real.sqrt_sq (norm_nonneg _), memLp_two_norm_toLp_sq hχh_mem]
        have h_le : ∫ w in ball z 1, ‖χh w‖ ^ 2 ≤ ∫ _ in ball z 1, M_h ^ 2 := by
          refine setIntegral_mono_on
            ((hχh_c1.continuous.norm.pow 2).continuousOn.integrableOn_compact
              (isCompact_closedBall z 1) |>.mono_set ball_subset_closedBall)
            (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball fun w hw ↦ ?_
          have hχ_bd : ‖(χ w : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (hχ_mem w).1]
            exact (hχ_mem w).2
          have h1 : ‖χh w‖ ≤ M_h := by
            calc ‖(χ w : ℂ) * h w‖ = ‖(χ w : ℂ)‖ * ‖h w‖ := norm_mul _ _
              _ ≤ 1 * M_h := mul_le_mul hχ_bd (hM_h w hw) (norm_nonneg _) zero_le_one
              _ = M_h := one_mul M_h
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [setIntegral_const, Measure.real_def, h_vol, smul_eq_mul] at h_le
        calc √(∫ w in ball z 1, ‖χh w‖ ^ 2) ≤ √(Real.pi * M_h ^ 2) := Real.sqrt_le_sqrt h_le
          _ = √Real.pi * M_h := by
              rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hM_h_nn]
      have h_norm_β : ‖hβ_mem.toLp β‖ ≤ (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := by
        rw [← Real.sqrt_sq (norm_nonneg _), memLp_two_norm_toLp_sq hβ_mem]
        calc √(∫ w in ball z 1, ‖β w‖ ^ 2)
            ≤ √(((3 + 2 * ‖z‖ ^ 2) * M_u) ^ 2 * I_err ^ 2) := Real.sqrt_le_sqrt h_int_eq
          _ = √((((3 + 2 * ‖z‖ ^ 2) * M_u) * I_err) ^ 2) := by ring_nf
          _ = (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := Real.sqrt_sq (by positivity)
      linarith
    have h_sqrt_pi1 : √(Real.pi * (1 : ℝ) ^ 2) = √Real.pi := by simp
    calc ‖f z‖ ≤ (Real.pi * (1 : ℝ) ^ 2)⁻¹ * (√(Real.pi * (1 : ℝ) ^ 2) *
          √(∫ w in ball z 1, ‖f w‖ ^ 2)) := hmv
      _ = (√Real.pi)⁻¹ * √(∫ w in ball z 1, ‖f w‖ ^ 2) := by
            have hpi : Real.pi = √Real.pi * √Real.pi := (Real.mul_self_sqrt Real.pi_nonneg).symm
            conv_lhs => lhs; rw [hpi]
            rw [h_sqrt_pi1, one_pow, mul_one]
            field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
      _ ≤ (√Real.pi)⁻¹ * (√Real.pi * M_h + (3 + 2 * ‖z‖ ^ 2) * M_u * I_err) :=
            mul_le_mul_of_nonneg_left h_f_norm_l2 (by positivity)
      _ = M_h + (3 + 2 * ‖z‖ ^ 2) / √Real.pi * I_err * M_u := by
            field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']

end PlanarDbarApprox

end Complex
