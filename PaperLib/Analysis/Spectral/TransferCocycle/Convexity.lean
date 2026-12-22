module

public import PaperLib.Analysis.Spectral.TransferCocycle.Defs
import PaperLib.Analysis.Spectral.TransferCocycle.Lyapunov
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Convexity, Acceleration, Schwarz Reflection, and Global Regime Trichotomy

This module proves Avila's convexity and continuity theorems for the complexified Lyapunov
exponent $\varepsilon \mapsto L(\alpha, A_\varepsilon)$ on $(-\delta_0, \delta_0)$ via local
subharmonic circle-average bounds, establishes the existence and monotonicity of Avila's
acceleration $\omega(\alpha, A_\varepsilon)$, proves Schwarz reflection and even-monotonicity
symmetries under `HasRealSlice A`, and deduces Avila's global regime trichotomy (subcritical,
critical, or supercritical).

## Main declarations

- `TransferCocycle.IsAnalyticCocycle.convexOn_complexifiedLyapunov`,
  `TransferCocycle.IsAnalyticCocycle.continuousOn_complexifiedLyapunov`: convexity and continuity
  of $\varepsilon \mapsto L(\alpha, A_\varepsilon)$ on $(-\delta_0, \delta_0)$.
- `TransferCocycle.IsAnalyticCocycle.tendsto_acceleration`,
  `TransferCocycle.IsAnalyticCocycle.monotoneOn_acceleration`: existence and monotonicity of
  Avila's acceleration on $(-\delta_0, \delta_0)$.
- `TransferCocycle.IsAnalyticCocycle.conj_apply_eq`,
  `TransferCocycle.IsAnalyticCocycle.complexifiedLyapunov_neg`,
  `TransferCocycle.IsAnalyticCocycle.complexifiedLyapunov_zero_le`,
  `TransferCocycle.IsAnalyticCocycle.monotoneOn_complexifiedLyapunov`: Schwarz reflection,
  even symmetry, minimum at $0$, and monotonicity on $[0, \delta_0)$ under `HasRealSlice A`.
- `TransferCocycle.not_isSubcritical_and_isCritical`,
  `TransferCocycle.not_isSubcritical_and_isSupercritical`,
  `TransferCocycle.not_isCritical_and_isSupercritical`,
  `TransferCocycle.IsAnalyticCocycle.regime_trichotomy`: mutual exclusivity and global regime
  trichotomy for non-uniformly-hyperbolic analytic real-slice cocycles.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace TransferCocycle

/-! ### Convexity, Continuity, Schwarz Reflection, and Global Regime Trichotomy -/

section ConvexityAndRegimes

private lemma exists_clm_apply_eq_norm (M : Mat2ℂ) (hM : 1 ≤ ‖M‖) :
    ∃ L : Mat2ℂ →L[ℂ] ℂ, L M = (‖M‖ : ℂ) ∧ ∀ N : Mat2ℂ, ‖L N‖ ≤ ‖N‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  have hT_norm : ‖T‖ = ‖M‖ := Matrix.l2_opNorm_toEuclideanCLM M
  obtain ⟨v, hvS, hvmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).exists_isMaxOn
    ⟨EuclideanSpace.single 0 1, by simp⟩ (continuous_norm.comp T.continuous).continuousOn
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
  have hTv_eq : ‖T v‖ = ‖M‖ := by
    refine le_antisymm (by simpa [hT_norm, hv_norm] using T.le_opNorm v) ?_
    rw [← hT_norm]; refine T.opNorm_le_bound (norm_nonneg (T v)) fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hy'S : (((‖y‖ : ℂ)⁻¹) • y) ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
      have hle : ‖T (((‖y‖ : ℂ)⁻¹) • y)‖ ≤ ‖T v‖ := isMaxOn_iff.mp hvmax _ hy'S
      rw [T.map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy_pos.le] at hle
      rw [mul_comm]; exact (inv_mul_le_iff₀ hy_pos).mp hle
  have hTv_pos : 0 < ‖T v‖ := by linarith
  let u : EuclideanSpace ℂ (Fin 2) := ((‖T v‖ : ℂ)⁻¹) • (T v)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTv_pos.le,
      inv_mul_cancel₀ hTv_pos.ne']
  let E : Mat2ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap
  refine ⟨(innerSL ℂ u).comp ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) v).comp E),
    ?_, fun N ↦ ?_⟩
  · change ⟪((‖T v‖ : ℂ)⁻¹) • T v, T v⟫_ℂ = (‖M‖ : ℂ)
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
    have hne : (‖T v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTv_pos.ne'
    exact (by field_simp : (‖T v‖ : ℂ)⁻¹ * (‖T v‖ : ℂ) ^ 2 = (‖T v‖ : ℂ)).trans (by rw [hTv_eq])
  · change ‖⟪u, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) N v⟫_ℂ‖ ≤ ‖N‖
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hu_norm, one_mul, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) N]
    simpa [hv_norm] using (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) N).le_opNorm v

private lemma continuousOn_sliceLogIntegral {δ₀ α : ℝ} {A : ℂ → SL2ℂ} (hA : IsAnalyticCocycle δ₀ A)
    (n : ℕ) : ContinuousOn (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..1,
      Real.log ‖(complexIterate α A n ((x : ℂ) + (ε : ℂ) * Complex.I) : Mat2ℂ)‖)
      (Set.Ioo (-δ₀) δ₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun p : Set.Ioo (-δ₀) δ₀ × ℝ ↦ (p.2 : ℂ) + (p.1.val : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
        continuous_const)
  have hmat : Continuous (fun p : Set.Ioo (-δ₀) δ₀ × ℝ ↦
      (complexIterate α A n ((p.2 : ℂ) + (p.1.val : ℂ) * Complex.I) : Mat2ℂ)) :=
    (differentiableOn_complexIterate hA n).continuousOn.comp_continuous hmap fun p ↦
      slice_mem_horizontalStrip p.1.property p.2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (Continuous.log (continuous_norm.comp hmat) fun _ ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))) 0 1

private lemma pointwise_circleAverage_log_norm {F : ℂ → SL2ℂ} {z₀ : ℂ} {r₀ r : ℝ}
    (hr : r ∈ Set.Ioo 0 r₀)
    (hF_diff : DifferentiableOn ℂ (fun z ↦ (F (z₀ + z) : Mat2ℂ)) (Metric.ball 0 r₀))
    (hF_close : ∀ w ∈ Metric.ball (0 : ℂ) r₀, ‖(F (z₀ + w) : Mat2ℂ) - (F z₀ : Mat2ℂ)‖ < 1 / 2) :
    Real.log ‖(F z₀ : Mat2ℂ)‖ ≤
      Real.circleAverage (fun w ↦ Real.log ‖(F (z₀ + w) : Mat2ℂ)‖) 0 r := by
  have hM1 : 1 ≤ ‖(F z₀ : Mat2ℂ)‖ := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _
  obtain ⟨L, hLM, hLle⟩ := exists_clm_apply_eq_norm (F z₀ : Mat2ℂ) hM1
  let g : ℂ → ℂ := fun w ↦ L (F (z₀ + w))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r₀) := by
    refine (?_ : Differentiable ℂ fun M : Mat2ℂ ↦ L M).comp_differentiableOn hF_diff
    rw [show (fun M : Mat2ℂ ↦ L M) = fun M : Mat2ℂ ↦
        ∑ i : Fin 2, ∑ j : Fin 2, M i j * L (Matrix.single i j 1) by
      ext M; conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp_rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
        ext a b; simp [Matrix.single], L.map_smul, smul_eq_mul]]
    fun_prop
  have hg_re : ∀ w ∈ Metric.ball (0 : ℂ) r₀, 1 / 2 < (g w).re := fun w hw ↦ by
    have hgw : ‖g w - (‖(F z₀ : Mat2ℂ)‖ : ℂ)‖ < 1 / 2 := by
      rw [show g w - (‖(F z₀ : Mat2ℂ)‖ : ℂ) = L ((F (z₀ + w) : Mat2ℂ) - (F z₀ : Mat2ℂ)) by
        rw [map_sub, hLM]]
      exact (hLle _).trans_lt (hF_close w hw)
    have hre : |(g w).re - ‖(F z₀ : Mat2ℂ)‖| < 1 / 2 :=
      (by simp : |(g w).re - ‖(F z₀ : Mat2ℂ)‖| = |(g w - (‖(F z₀ : Mat2ℂ)‖ : ℂ)).re|) ▸
        (Complex.abs_re_le_norm _).trans_lt hgw
    linarith [(abs_lt.mp hre).1, hM1]
  have hlogg_diff : DifferentiableOn ℂ (Complex.log ∘ g) (Metric.ball 0 r₀) := fun w hw ↦
    (((hg_diff w hw).differentiableAt (isOpen_ball.mem_nhds hw)).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hg_re w hw])))).differentiableWithinAt
  have habs_r : |r| = r := abs_of_pos hr.1
  have hcl_sub : closure (Metric.ball (0 : ℂ) |r|) ⊆ Metric.ball 0 r₀ := by
    rw [habs_r]; exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)
  have hmval : Real.circleAverage (Complex.log ∘ g) 0 r = Complex.log (g 0) :=
    DiffContOnCl.circleAverage ⟨hlogg_diff.mono (ball_subset_ball (by linarith [habs_r, hr.2])),
      hlogg_diff.continuousOn.mono hcl_sub⟩
  have hsph_sub : Metric.sphere (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)
  have hcomm := Complex.reCLM.circleAverage_comp_comm
    ((hlogg_diff.continuousOn.mono hsph_sub).circleIntegrable hr.1.le)
  change Real.circleAverage (fun w ↦ (Complex.log (g w)).re) 0 r =
    (Real.circleAverage (Complex.log ∘ g) 0 r).re at hcomm
  rw [← (by rw [hcomm, hmval, show g 0 = (‖(F z₀ : Mat2ℂ)‖ : ℂ) by dsimp [g]; rw [add_zero, hLM],
    Complex.log_re, Complex.norm_real, Real.norm_of_nonneg (by linarith)] :
      Real.circleAverage (fun w ↦ (Complex.log (g w)).re) 0 r = Real.log ‖(F z₀ : Mat2ℂ)‖)]
  refine Real.circleAverage_mono
    ((Complex.reCLM.continuous.comp_continuousOn (hlogg_diff.continuousOn.mono hsph_sub))
      |>.circleIntegrable hr.1.le)
    ((ContinuousOn.log (continuous_norm.comp_continuousOn (hF_diff.continuousOn.mono hsph_sub))
      fun _ _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))).circleIntegrable hr.1.le) fun w hw ↦ ?_
  rw [habs_r] at hw; rw [Complex.log_re]
  exact Real.log_le_log (by linarith [hg_re w (hsph_sub hw), Complex.re_le_norm (g w)]) (hLle _)

private lemma local_sin_average_sliceLogIntegral {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (n : ℕ) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (-δ₀) δ₀) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(complexIterate α A n ((x : ℂ) + (ε₀ : ℂ) * Complex.I) : Mat2ℂ)‖) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          (∫ x in (0 : ℝ)..1, Real.log ‖(complexIterate α A n
            ((x : ℂ) + ((ε₀ + r * Real.sin θ : ℝ) : ℂ) * Complex.I) : Mat2ℂ)‖) := by
  have habs_ε₀ : |ε₀| < δ₀ := abs_lt.mpr ⟨hε₀.1, hε₀.2⟩
  set d : ℝ := (δ₀ - |ε₀|) / 2
  have hd_def : d = (δ₀ - |ε₀|) / 2 := rfl
  have hd_pos : 0 < d := by linarith
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) d
  let Φ : ℝ × ℂ → Mat2ℂ := fun p ↦ (complexIterate α A n ((p.1 : ℂ) + (ε₀ : ℂ) * Complex.I + p.2))
  have hΦ_mem : ∀ p ∈ K, (p.1 : ℂ) + (ε₀ : ℂ) * Complex.I + p.2 ∈ horizontalStrip δ₀ :=
    fun p hp ↦ by
      have hw : ‖p.2‖ ≤ d := mem_closedBall_zero_iff.mp hp.2
      have him : |((p.1 : ℂ) + (ε₀ : ℂ) * Complex.I + p.2).im| ≤ |ε₀| + ‖p.2‖ :=
        (by simp : ((p.1 : ℂ) + (ε₀ : ℂ) * Complex.I + p.2).im = ε₀ + p.2.im) ▸
          (abs_add_le ε₀ p.2.im).trans (by gcongr; exact Complex.abs_im_le_norm p.2)
      rw [mem_horizontalStrip]; linarith
  have hΦ_cont : ContinuousOn Φ K :=
    (differentiableOn_complexIterate hA n).continuousOn.comp
      (((Complex.continuous_ofReal.comp continuous_fst).add continuous_const).add
        continuous_snd).continuousOn hΦ_mem
  obtain ⟨δ_u, hδ_u_pos, hΦ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_closedBall 0 d)).uniformContinuousOn_of_continuous hΦ_cont)
    (1 / 2) (by norm_num)
  set r₀ : ℝ := min (d / 2) (δ_u / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hd_pos) (half_pos hδ_u_pos)
  have hr₀_le_d : r₀ ≤ d := (min_le_left _ _).trans (half_le_self hd_pos.le)
  have hr₀_lt_δu : r₀ < δ_u := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_u_pos)
  refine ⟨r₀, hr₀_pos, fun r hr ↦ ?_⟩
  have hr_lt_d : r < d := lt_of_lt_of_le hr.2 hr₀_le_d
  let Ψ : ℝ → ℝ → ℝ := fun x θ ↦ Real.log ‖(complexIterate α A n
    (((x + r * Real.cos θ : ℝ) : ℂ) + ((ε₀ + r * Real.sin θ : ℝ) : ℂ) * Complex.I) : Mat2ℂ)‖
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Real.log ‖(complexIterate α A n ((x : ℂ) + (ε₀ : ℂ) * Complex.I) : Mat2ℂ)‖ ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Ψ x θ := fun x hx ↦ by
    set z₀ : ℂ := (x : ℂ) + (ε₀ : ℂ) * Complex.I
    have hF_diff : DifferentiableOn ℂ (fun w ↦ (complexIterate α A n (z₀ + w) : Mat2ℂ))
        (Metric.ball 0 r₀) :=
      (differentiableOn_complexIterate hA n).comp
        ((differentiableOn_const z₀).add differentiableOn_id) fun w hw ↦
          hΦ_mem (x, w)
            ⟨hx, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hw).le.trans hr₀_le_d)⟩
    have hF_close : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
        ‖(complexIterate α A n (z₀ + w) : Mat2ℂ) - (complexIterate α A n z₀ : Mat2ℂ)‖ < 1 / 2 :=
      fun w hw ↦ by
        have hw_norm := mem_ball_zero_iff.mp hw
        have hd_xw : dist (x, w) (x, (0 : ℂ)) < δ_u := by
          rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg w)]
          exact hw_norm.trans hr₀_lt_δu
        simpa [Φ, z₀, dist_eq_norm] using hΦ_unif (x, w)
          ⟨hx, mem_closedBall_zero_iff.mpr (hw_norm.le.trans hr₀_le_d)⟩
          (x, 0) ⟨hx, by simp [hd_pos.le]⟩ hd_xw
    refine (pointwise_circleAverage_log_norm hr hF_diff hF_close).trans_eq ?_
    rw [Real.circleAverage_def, smul_eq_mul]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [Ψ]; rw [show z₀ + circleMap 0 r θ = ((x + r * Real.cos θ : ℝ) : ℂ) +
      ((ε₀ + r * Real.sin θ : ℝ) : ℂ) * Complex.I by
        rw [circleMap, zero_add, Complex.exp_mul_I]; dsimp [z₀]; push_cast; ring]
  have hε_θ : ∀ θ : ℝ, ε₀ + r * Real.sin θ ∈ Set.Ioo (-δ₀) δ₀ := fun θ ↦ by
    have hsin := abs_le.mp (show |r * Real.sin θ| ≤ r by
      rw [abs_mul, abs_of_pos hr.1]; exact mul_le_of_le_one_right hr.1.le (Real.abs_sin_le_one θ))
    exact ⟨by linarith [hd_def, hr_lt_d, neg_le_abs ε₀, hsin.1],
      by linarith [hd_def, hr_lt_d, le_abs_self ε₀, hsin.2]⟩
  have hΨ_cont : Continuous (Function.uncurry Ψ) :=
    Continuous.log (continuous_norm.comp
      ((differentiableOn_complexIterate hA n).continuousOn.comp_continuous (by fun_prop) fun p ↦
        slice_mem_horizontalStrip (hε_θ p.2) (p.1 + r * Real.cos p.2))) fun _ ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
  have hcont_lhs : Continuous (fun x : ℝ ↦
      Real.log ‖(complexIterate α A n ((x : ℂ) + (ε₀ : ℂ) * Complex.I) : Mat2ℂ)‖) :=
    Continuous.log (continuous_norm.comp
      ((differentiableOn_complexIterate hA n).continuousOn.comp_continuous
        (Complex.continuous_ofReal.add continuous_const) (slice_mem_horizontalStrip hε₀)))
      fun _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
  have hcont_rhs : Continuous (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Ψ x θ) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨ_cont
        0 (2 * Real.pi))
  refine (intervalIntegral.integral_mono_on zero_le_one (hcont_lhs.intervalIntegrable 0 1)
    (hcont_rhs.intervalIntegrable 0 1) hpt).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]; congr 1
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap <|
    (hΨ_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  let φ : ℝ → ℝ := fun x ↦ Real.log ‖(complexIterate α A n
    ((x : ℂ) + ((ε₀ + r * Real.sin θ : ℝ) : ℂ) * Complex.I) : Mat2ℂ)‖
  have hφ_per : Function.Periodic φ 1 := fun x ↦ by
    dsimp [φ]; rw [show (((x + 1 : ℝ) : ℂ) + ((ε₀ + r * Real.sin θ : ℝ) : ℂ) * Complex.I) =
        ((x : ℂ) + ((ε₀ + r * Real.sin θ : ℝ) : ℂ) * Complex.I) + 1 by push_cast; ring,
      periodic_complexIterate hA n _ (slice_mem_horizontalStrip (hε_θ θ) x)]
  change (∫ x in (0 : ℝ)..1, φ (x + r * Real.cos θ)) = ∫ x in (0 : ℝ)..1, φ x
  rw [intervalIntegral.integral_comp_add_right]
  simpa [zero_add, add_comm] using hφ_per.intervalIntegral_add_eq (r * Real.cos θ) 0

private lemma integral_lt_of_continuousOn_of_le_of_lt {u : ℝ → ℝ} {M : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 (2 * Real.pi)))
    (hu_le : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), u θ ≤ M)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (2 * Real.pi)) (hlt : u θ₀ < M) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, u θ) < 2 * Real.pi * M := by
  set m : ℝ := (u θ₀ + M) / 2
  have hm_lt : m < M := by linarith [show m = (u θ₀ + M) / 2 from rfl]
  have hm_gt : u θ₀ < m := by linarith [show m = (u θ₀ + M) / 2 from rfl]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hu_cont.continuousAt (Icc_mem_nhds hθ₀.1 hθ₀.2)).eventually (gt_mem_nhds hm_gt))
  set η : ℝ := min (δ / 2) (min (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))
  have hη_pos : 0 < η :=
    lt_min (half_pos hδ_pos) (lt_min (half_pos hθ₀.1) (half_pos (sub_pos.mpr hθ₀.2)))
  have hη_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hη_sub : η ≤ min (θ₀ / 2) ((2 * Real.pi - θ₀) / 2) := min_le_right _ _
  have h1 : 0 ≤ θ₀ - η := by
    linarith [hθ₀.1, hη_sub.trans (min_le_left (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))]
  have h2 : θ₀ + η ≤ 2 * Real.pi := by
    linarith [hθ₀.2, hη_sub.trans (min_le_right (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))]
  have hu_int : ∀ a b : ℝ, a ∈ Set.Icc 0 (2 * Real.pi) → b ∈ Set.Icc 0 (2 * Real.pi) →
      IntervalIntegrable u volume a b := fun a b ha hb ↦
    (hu_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have haM : θ₀ - η ∈ Set.Icc 0 (2 * Real.pi) := ⟨h1, by linarith⟩
  have hbM : θ₀ + η ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith, h2⟩
  have h0M : (0 : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have h2piM : 2 * Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hu_int 0 (θ₀ - η) h0M haM) (hu_int (θ₀ - η) (θ₀ + η) haM hbM)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hu_int 0 (θ₀ + η) h0M hbM) (hu_int (θ₀ + η) (2 * Real.pi) hbM h2piM)
  have hb1 : (∫ θ in (0 : ℝ)..(θ₀ - η), u θ) ≤ (θ₀ - η) * M := by
    rw [← (by simp : (∫ θ in (0 : ℝ)..(θ₀ - η), Function.const ℝ M θ) = (θ₀ - η) * M)]
    exact intervalIntegral.integral_mono_on h1 (hu_int 0 (θ₀ - η) h0M haM)
      intervalIntegrable_const fun θ hθ ↦ hu_le θ ⟨hθ.1, hθ.2.trans haM.2⟩
  have hb2 : (∫ θ in (θ₀ - η)..(θ₀ + η), u θ) ≤ 2 * η * m := by
    rw [← (by simp only [Function.const_apply, intervalIntegral.integral_const, smul_eq_mul]; ring :
      (∫ θ in (θ₀ - η)..(θ₀ + η), Function.const ℝ m θ) = 2 * η * m)]
    refine intervalIntegral.integral_mono_on (by linarith) (hu_int (θ₀ - η) (θ₀ + η) haM hbM)
      intervalIntegrable_const fun θ hθ ↦ (hδ_ball ?_).le
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
  have hb3 : (∫ θ in (θ₀ + η)..2 * Real.pi, u θ) ≤ (2 * Real.pi - (θ₀ + η)) * M := by
    rw [← (by simp : (∫ θ in (θ₀ + η)..2 * Real.pi, Function.const ℝ M θ) =
      (2 * Real.pi - (θ₀ + η)) * M)]
    exact intervalIntegral.integral_mono_on h2 (hu_int (θ₀ + η) (2 * Real.pi) hbM h2piM)
      intervalIntegrable_const fun θ hθ ↦ hu_le θ ⟨hbM.1.trans hθ.1, hθ.2⟩
  nlinarith

private lemma convexOn_Ioo_of_local_sin_average {δ₀ : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Ioo (-δ₀) δ₀))
    (havg : ∀ ε₀ ∈ Set.Ioo (-δ₀) δ₀, ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      h ε₀ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, h (ε₀ + r * Real.sin θ)) :
    ConvexOn ℝ (Set.Ioo (-δ₀) δ₀) h := by
  refine LinearOrder.convexOn_of_lt (convex_Ioo (-δ₀) δ₀)
    fun ε₁ hε₁ ε₂ hε₂ h12 a b ha hb hab ↦ ?_
  set εbar : ℝ := a * ε₁ + b * ε₂
  have hεbar_def : εbar = a * ε₁ + b * ε₂ := rfl
  have hεbar_gt : ε₁ < εbar := by linear_combination b * h12 - ε₁ * hab
  have hεbar_lt : εbar < ε₂ := by linear_combination a * h12 + ε₂ * hab
  let ℓ : ℝ → ℝ := fun t ↦ h ε₁ + (h ε₂ - h ε₁) / (ε₂ - ε₁) * (t - ε₁)
  have hne : ε₂ - ε₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
  have hℓ_1 : ℓ ε₁ = h ε₁ := by simp [ℓ]
  have hℓ_2 : ℓ ε₂ = h ε₂ := by dsimp [ℓ]; field_simp; ring
  have hℓ_bar : ℓ εbar = a * h ε₁ + b * h ε₂ := by
    dsimp [ℓ]; rw [hεbar_def, show a = 1 - b by linarith]; field_simp; ring
  let q : ℝ → ℝ := fun t ↦ h t - ℓ t
  suffices hq : q εbar ≤ 0 by
    dsimp [q] at hq; rw [hℓ_bar] at hq; simpa [smul_eq_mul] using sub_nonpos.mp hq
  by_contra! hq_pos
  have hIcc_sub : Set.Icc ε₁ ε₂ ⊆ Set.Ioo (-δ₀) δ₀ := Icc_subset_Ioo hε₁.1 hε₂.2
  have hq_cont : ContinuousOn q (Set.Icc ε₁ ε₂) := (hcont.mono hIcc_sub).sub (by fun_prop)
  obtain ⟨t₀, ht₀Icc, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨εbar, hεbar_gt.le, hεbar_lt.le⟩ hq_cont
  set M : ℝ := q t₀
  have hM_pos : 0 < M := hq_pos.trans_le (isMaxOn_iff.mp ht₀_max εbar ⟨hεbar_gt.le, hεbar_lt.le⟩)
  let S : Set ℝ := {t ∈ Set.Icc ε₁ ε₂ | q t = M}
  have hS_bdd : BddBelow S := ⟨ε₁, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := by
    rw [show S = (fun x : Set.Icc ε₁ ε₂ ↦ x.val) '' {x : Set.Icc ε₁ ε₂ | q x.val = M} by
      ext; simp [S]; tauto]
    exact ((isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hq_cont) continuous_const)
      |>.isCompact.image continuous_subtypeVal).isClosed
  set ε_star : ℝ := sInf S
  have hε_star_mem : ε_star ∈ S := hS_closed.csInf_mem ⟨t₀, ht₀Icc, rfl⟩ hS_bdd
  have hε_star_gt : ε₁ < ε_star := lt_of_le_of_ne hε_star_mem.1.1 fun heq ↦ by
    linarith [hε_star_mem.2, hM_pos, show q ε_star = 0 from heq ▸ (by simp [q, hℓ_1])]
  have hε_star_lt : ε_star < ε₂ := lt_of_le_of_ne hε_star_mem.1.2 fun heq ↦ by
    linarith [hε_star_mem.2, hM_pos, show q ε_star = 0 from heq ▸ (by simp [q, hℓ_2])]
  obtain ⟨r₀, hr₀_pos, hr₀_avg⟩ := havg ε_star (hIcc_sub hε_star_mem.1)
  set r : ℝ := min (r₀ / 2) (min ((ε_star - ε₁) / 2) ((ε₂ - ε_star) / 2))
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos)
    (lt_min (half_pos (sub_pos.mpr hε_star_gt)) (half_pos (sub_pos.mpr hε_star_lt)))
  have hr_lt_r₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  have hr_le1 : r ≤ (ε_star - ε₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le2 : r ≤ (ε₂ - ε_star) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hθ_mem : ∀ θ : ℝ, ε_star + r * Real.sin θ ∈ Set.Icc ε₁ ε₂ := fun θ ↦ by
    have hsin := abs_le.mp (show |r * Real.sin θ| ≤ r by
      rw [abs_mul, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one θ))
    exact ⟨by linarith [hsin.1], by linarith [hsin.2]⟩
  have hint_sin : (∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -Real.cos) (f' := Real.sin)
      (fun θ _ ↦ by simpa only [neg_neg] using (Real.hasDerivAt_cos θ).neg)
      (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi))]; simp
  have hℓ_avg : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, ℓ (ε_star + r * Real.sin θ)) =
      ℓ ε_star := by
    simp_rw [show ∀ θ : ℝ, ℓ (ε_star + r * Real.sin θ) =
      ℓ ε_star + ((h ε₂ - h ε₁) / (ε₂ - ε₁) * r) * Real.sin θ from fun _ ↦ by dsimp [ℓ]; ring]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hint_sin, mul_zero, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  have hh_cont_θ : Continuous (fun θ : ℝ ↦ h (ε_star + r * Real.sin θ)) :=
    (hcont.mono hIcc_sub).comp_continuous (by fun_prop) hθ_mem
  have hℓ_cont_θ : Continuous (fun θ : ℝ ↦ ℓ (ε_star + r * Real.sin θ)) := by fun_prop
  have hq_avg_ge : M ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, q (ε_star + r * Real.sin θ) := by
    rw [intervalIntegral.integral_sub (hh_cont_θ.intervalIntegrable _ _)
      (hℓ_cont_θ.intervalIntegrable _ _), mul_sub, hℓ_avg, ← hε_star_mem.2]
    linarith [hr₀_avg r ⟨hr_pos, hr_lt_r₀⟩]
  set θ₀ : ℝ := 3 * Real.pi / 2
  have hsin_θ₀ : Real.sin θ₀ = -1 := by
    rw [show θ₀ = Real.pi / 2 + Real.pi by dsimp [θ₀]; ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hq_lt_θ₀ : q (ε_star + r * Real.sin θ₀) < M := by
    rw [hsin_θ₀, mul_neg_one, ← sub_eq_add_neg]
    have hmem_Icc : ε_star - r ∈ Set.Icc ε₁ ε₂ := by
      simpa [hsin_θ₀, sub_eq_add_neg] using hθ_mem θ₀
    exact lt_of_le_of_ne (isMaxOn_iff.mp ht₀_max _ hmem_Icc) fun heq_M ↦ by
      linarith [csInf_le hS_bdd ⟨hmem_Icc, heq_M⟩]
  have hint_lt := integral_lt_of_continuousOn_of_le_of_lt (hh_cont_θ.sub hℓ_cont_θ).continuousOn
    (fun θ _ ↦ isMaxOn_iff.mp ht₀_max _ (hθ_mem θ))
    ⟨by positivity, by dsimp [θ₀]; linarith [Real.pi_pos]⟩ hq_lt_θ₀
  have hlt_M : (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..2 * Real.pi, q (ε_star + r * Real.sin θ)) < M :=
    (mul_lt_mul_of_pos_left hint_lt (inv_pos.mpr Real.two_pi_pos)).trans_eq
      (inv_mul_cancel_left₀ Real.two_pi_pos.ne' M)
  linarith

/-- Convexity of $\varepsilon \mapsto L(\alpha, A_\varepsilon)$ on $(-\delta_0, \delta_0)$ for any
analytic cocycle on $S_{\delta_0}$. -/
theorem IsAnalyticCocycle.convexOn_complexifiedLyapunov {δ₀ : ℝ} (α : ℝ) {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) : ConvexOn ℝ (Set.Ioo (-δ₀) δ₀) (complexifiedLyapunov α A) := by
  let a : ℕ → ℝ → ℝ := fun n ε ↦
    ∫ x in (0 : ℝ)..1, Real.log ‖(complexIterate α A n ((x : ℂ) + (ε : ℂ) * Complex.I) : Mat2ℂ)‖
  have ha_conv : ∀ n : ℕ, ConvexOn ℝ (Set.Ioo (-δ₀) δ₀) (fun ε ↦ a n ε / (n : ℝ)) := fun n ↦ by
    simpa [div_eq_inv_mul] using
      (convexOn_Ioo_of_local_sin_average (continuousOn_sliceLogIntegral hA n) fun ε₀ hε₀ ↦
        local_sin_average_sliceLogIntegral hA n hε₀).smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  have htend : ∀ ε ∈ Set.Ioo (-δ₀) δ₀,
      Tendsto (fun n : ℕ ↦ a n ε / (n : ℝ)) atTop (𝓝 (complexifiedLyapunov α A ε)) := fun ε hε ↦ by
    simpa only [a, qpIterate_complexifiedSlice_natCast, complexifiedLyapunov_apply] using
      tendsto_qpLyapunov α (hA.continuous_complexifiedSlice hε) (hA.periodic_complexifiedSlice hε)
  refine ⟨convex_Ioo (-δ₀) δ₀, fun ε₁ hε₁ ε₂ hε₂ c₁ c₂ hc₁ hc₂ hc12 ↦ ?_⟩
  exact le_of_tendsto_of_tendsto (htend _ ((convex_Ioo (-δ₀) δ₀) hε₁ hε₂ hc₁ hc₂ hc12))
    (((htend ε₁ hε₁).const_smul c₁).add ((htend ε₂ hε₂).const_smul c₂))
    (Eventually.of_forall fun n ↦ (ha_conv n).2 hε₁ hε₂ hc₁ hc₂ hc12)

/-- Continuity of $\varepsilon \mapsto L(\alpha, A_\varepsilon)$ on $(-\delta_0, \delta_0)$. -/
theorem IsAnalyticCocycle.continuousOn_complexifiedLyapunov {δ₀ : ℝ} (α : ℝ) {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) : ContinuousOn (complexifiedLyapunov α A) (Set.Ioo (-δ₀) δ₀) :=
  (hA.convexOn_complexifiedLyapunov α).continuousOn isOpen_Ioo

private lemma tendsto_rightSlope_of_convexOn_Ioo {δ₀ : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo (-δ₀) δ₀) f) {ε : ℝ} (hε : ε ∈ Set.Ioo (-δ₀) δ₀) :
    Tendsto (fun h : ℝ ↦ (f (ε + h) - f ε) / h) (𝓝[>] 0)
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ (f (ε + h) - f ε) / h))) := by
  set d : ℝ := δ₀ - ε
  have hd_pos : 0 < d := sub_pos.mpr hε.2
  let q : ℝ → ℝ := fun h ↦ (f (ε + h) - f ε) / h
  have hq_mono : MonotoneOn q (Set.Ioo 0 d) := fun h₁ hh₁ h₂ hh₂ hle ↦ by
    have hx : ε + h₁ ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1, hh₁.1], by linarith [hh₁.2]⟩
    have hy : ε + h₂ ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1, hh₂.1], by linarith [hh₂.2]⟩
    simpa [q] using
      hf.secant_mono hε hx hy (by linarith [hh₁.1]) (by linarith [hh₂.1]) (by linarith)
  set ε_lo : ℝ := (-δ₀ + ε) / 2
  have hε_lo_def : ε_lo = (-δ₀ + ε) / 2 := rfl
  have hε_lo_lt : ε_lo < ε := by linarith [hε.1, hε_lo_def]
  have hε_lo_mem : ε_lo ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1, hε_lo_def], hε_lo_lt.trans hε.2⟩
  have hq_bdd : BddBelow (q '' Set.Ioo 0 d) := ⟨(f ε - f ε_lo) / (ε - ε_lo), by
    rintro _ ⟨h, hh, rfl⟩
    have hz : ε + h ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε.1, hh.1], by linarith [hh.2]⟩
    simpa [q] using hf.slope_mono_adjacent hε_lo_mem hz hε_lo_lt (by linarith [hh.1])⟩
  have htend_s : Tendsto q (𝓝[>] 0) (𝓝 (sInf (q '' Set.Ioo 0 d))) := by
    refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun L hL ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hd_pos] with h hh
      exact hl.trans_le (csInf_le hq_bdd ⟨h, hh, rfl⟩)
    · have hne : (q '' Set.Ioo 0 d).Nonempty :=
        ⟨q (d / 2), d / 2, ⟨half_pos hd_pos, half_lt_self hd_pos⟩, rfl⟩
      obtain ⟨_, ⟨h₀, hh₀, rfl⟩, hq₀⟩ := exists_lt_of_csInf_lt hne hL
      filter_upwards [Ioo_mem_nhdsGT hh₀.1] with h hh
      exact (hq_mono ⟨hh.1, hh.2.trans hh₀.2⟩ hh₀ hh.2.le).trans_lt hq₀
  rwa [htend_s.limUnder_eq]

/-- Existence of Avila's acceleration as the finite normalized right-derivative
$\omega(\alpha, A_\varepsilon)$ as $h \to 0^+$ at every $\varepsilon \in (-\delta_0, \delta_0)$. -/
theorem IsAnalyticCocycle.tendsto_acceleration {δ₀ : ℝ} (α : ℝ) {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) {ε : ℝ} (hε : ε ∈ Set.Ioo (-δ₀) δ₀) :
    Tendsto (fun h : ℝ ↦
      (complexifiedLyapunov α A (ε + h) - complexifiedLyapunov α A ε) / (2 * Real.pi * h))
      (𝓝[>] 0) (𝓝 (acceleration α A ε)) := by
  have ht := (tendsto_rightSlope_of_convexOn_Ioo (hA.convexOn_complexifiedLyapunov α) hε).const_mul
    (2 * Real.pi)⁻¹
  rw [← acceleration_def] at ht; exact ht.congr fun _ ↦ by ring

/-- Monotonicity of acceleration $\varepsilon \mapsto \omega(\alpha, A_\varepsilon)$ on
$(-\delta_0, \delta_0)$. -/
theorem IsAnalyticCocycle.monotoneOn_acceleration {δ₀ : ℝ} (α : ℝ) {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) : MonotoneOn (acceleration α A) (Set.Ioo (-δ₀) δ₀) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hf := hA.convexOn_complexifiedLyapunov α
  set d₁ : ℝ := (ε₂ - ε₁) / 2
  have hd₁_def : d₁ = (ε₂ - ε₁) / 2 := rfl
  refine ge_of_tendsto (hA.tendsto_acceleration α hε₂) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hε₂.2)] with h₂ hh₂
  have hz₂ : ε₂ + h₂ ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε₂.1, hh₂.1], by linarith [hh₂.2]⟩
  refine le_of_tendsto (hA.tendsto_acceleration α hε₁) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hlt))] with h₁ hh₁
  have hy₁ : ε₁ + h₁ ∈ Set.Ioo (-δ₀) δ₀ :=
    ⟨by linarith [hε₁.1, hh₁.1], by linarith [hε₂.2, hh₁.2, hd₁_def]⟩
  have hlt_y₁ : ε₁ + h₁ < ε₂ := by linarith [hh₁.2, hd₁_def]
  have hsl : (complexifiedLyapunov α A (ε₁ + h₁) - complexifiedLyapunov α A ε₁) / h₁ ≤
      (complexifiedLyapunov α A (ε₂ + h₂) - complexifiedLyapunov α A ε₂) / h₂ := by
    simpa using (hf.slope_mono_adjacent hε₁ hε₂ (by linarith [hh₁.1]) hlt_y₁).trans
      (hf.slope_mono_adjacent hy₁ hz₂ hlt_y₁ (by linarith [hh₂.1]))
  exact (by ring : (complexifiedLyapunov α A (ε₁ + h₁) - complexifiedLyapunov α A ε₁) /
    (2 * Real.pi * h₁) = (2 * Real.pi)⁻¹ *
      ((complexifiedLyapunov α A (ε₁ + h₁) - complexifiedLyapunov α A ε₁) / h₁)).trans_le
    ((mul_le_mul_of_nonneg_left hsl (inv_pos.mpr Real.two_pi_pos).le).trans_eq (by ring))

private lemma differentiableOn_conj_comp_conj {δ₀ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (horizontalStrip δ₀)) :
    DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (g (starRingEnd ℂ z))) (horizontalStrip δ₀) := by
  intro z hz
  have hz_bar := conj_mem_horizontalStrip hz
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp <|
    ((hg _ hz_bar).differentiableAt ((isOpen_horizontalStrip δ₀).mem_nhds hz_bar)).hasDerivAt
  have hconj_nhds : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using Complex.continuous_conj.tendsto (0 : ℂ) :
          Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hw h0 ↦
          hw (by simpa using congrArg (starRingEnd ℂ) h0))⟩
  have hcomp := (Complex.continuous_conj.tendsto _).comp (hslope.comp hconj_nhds)
  refine (hasDerivAt_iff_tendsto_slope_zero.mpr (hcomp.congr fun _ ↦ ?_)).differentiableAt
    |>.differentiableWithinAt
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    Complex.conj_conj]

/-- Schwarz reflection identity $A(\bar{z}) = \overline{A(z)}$ on $S_{\delta_0}$ under
`HasRealSlice A`. -/
theorem IsAnalyticCocycle.conj_apply_eq {δ₀ : ℝ} {A : ℂ → SL2ℂ} (hA : IsAnalyticCocycle δ₀ A)
    (hreal : HasRealSlice A) {z : ℂ} (hz : z ∈ horizontalStrip δ₀) (i j : Fin 2) :
    ((A (starRingEnd ℂ z) : Mat2ℂ) i j) = starRingEnd ℂ ((A z : Mat2ℂ) i j) := by
  let f : ℂ → ℂ := fun w ↦ (A w : Mat2ℂ) i j
  let g : ℂ → ℂ := fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))
  have hf_ana := (differentiableOn_matrix_entry hA.2.1 i j).analyticOnNhd
    (isOpen_horizontalStrip δ₀)
  have hg_ana := (differentiableOn_conj_comp_conj (differentiableOn_matrix_entry hA.2.1 i j))
    |>.analyticOnNhd (isOpen_horizontalStrip δ₀)
  have hseq : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [Function.comp_def] using
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; positivity⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = g w := hseq.frequently <| Frequently.of_forall fun _ ↦ by
    dsimp [f, g]; rw [Complex.conj_ofReal]; exact (Complex.conj_eq_iff_im.mpr (hreal _ i j)).symm
  simpa [f, g, Complex.conj_conj] using hf_ana.eqOn_of_preconnected_of_frequently_eq hg_ana
    (isPreconnected_horizontalStrip δ₀) (by simp [hA.1]) hfreq (conj_mem_horizontalStrip hz)

/-- Even symmetry $L(\alpha, A_{-\varepsilon}) = L(\alpha, A_\varepsilon)$ on
$(-\delta_0, \delta_0)$ under `HasRealSlice A`. -/
theorem IsAnalyticCocycle.complexifiedLyapunov_neg {δ₀ : ℝ} (α : ℝ) {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (hreal : HasRealSlice A) {ε : ℝ} (hε : ε ∈ Set.Ioo (-δ₀) δ₀) :
    complexifiedLyapunov α A (-ε) = complexifiedLyapunov α A ε := by
  have hiter_conj : ∀ (n : ℕ) (x : ℝ),
      (qpIterate α (complexifiedSlice A (-ε)) (n : ℤ) x : Mat2ℂ) =
        ((qpIterate α (complexifiedSlice A ε) (n : ℤ) x : Mat2ℂ)).map (starRingEnd ℂ) := by
    intro n; induction n with
    | zero => intro _; ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      intro x
      rw [qpIterate_succ_natCast, qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, ih x]
      have hslice_conj : (complexifiedSlice A (-ε) (x + (n : ℝ) * α) : Mat2ℂ) =
          ((complexifiedSlice A ε (x + (n : ℝ) * α) : Mat2ℂ)).map (starRingEnd ℂ) := by
        ext i j
        rw [complexifiedSlice_apply, complexifiedSlice_apply, Matrix.map_apply,
          show (((x + (n : ℝ) * α : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) =
            starRingEnd ℂ (((x + (n : ℝ) * α : ℝ) : ℂ) + (ε : ℂ) * Complex.I) by simp]
        exact hA.conj_apply_eq hreal (slice_mem_horizontalStrip hε _) i j
      rw [hslice_conj]; ext i j; simp [Matrix.mul_apply, map_mul]
  have hnorm_eq : ∀ (n : ℕ) (x : ℝ),
      ‖(qpIterate α (complexifiedSlice A (-ε)) (n : ℤ) x : Mat2ℂ)‖ =
        ‖(qpIterate α (complexifiedSlice A ε) (n : ℤ) x : Mat2ℂ)‖ := fun n x ↦ by
    rw [hiter_conj n x, Matrix.SpecialLinearGroup.l2_opNorm_map_conj]
  simp only [complexifiedLyapunov_apply, qpLyapunov_def, hnorm_eq]

/-- Minimum property $L(\alpha, A_0) \le L(\alpha, A_\varepsilon)$ on $(-\delta_0, \delta_0)$ under
`HasRealSlice A`. -/
theorem IsAnalyticCocycle.complexifiedLyapunov_zero_le {δ₀ : ℝ} (α : ℝ) {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (hreal : HasRealSlice A) {ε : ℝ} (hε : ε ∈ Set.Ioo (-δ₀) δ₀) :
    complexifiedLyapunov α A 0 ≤ complexifiedLyapunov α A ε := by
  have hneg : -ε ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hconv := (hA.convexOn_complexifiedLyapunov α).2 hε hneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • ε + (1 / 2 : ℝ) • (-ε) = 0 by simp only [smul_eq_mul]; ring,
    hA.complexifiedLyapunov_neg α hreal hε] at hconv
  simp only [smul_eq_mul] at hconv; linarith

/-- Monotonicity of $\varepsilon \mapsto L(\alpha, A_\varepsilon)$ on $[0, \delta_0)$ under
`HasRealSlice A`. -/
theorem IsAnalyticCocycle.monotoneOn_complexifiedLyapunov {δ₀ : ℝ} (α : ℝ) {A : ℂ → SL2ℂ}
    (hA : IsAnalyticCocycle δ₀ A) (hreal : HasRealSlice A) :
    MonotoneOn (complexifiedLyapunov α A) (Set.Ico 0 δ₀) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hε₁.1.eq_or_lt with rfl | hε₁_pos
  · exact hA.complexifiedLyapunov_zero_le α hreal ⟨by linarith [hA.1], hε₂.2⟩
  have hε₂_pos : 0 < ε₂ := hε₁_pos.trans hlt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hA.1], hA.1⟩
  have hε₂_mem : ε₂ ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hA.1], hε₂.2⟩
  set t : ℝ := ε₁ / ε₂
  have ht_pos : 0 ≤ t := div_nonneg hε₁_pos.le hε₂_pos.le
  have ht1_pos : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hε₂_pos).mpr hlt.le)
  have hconv := (hA.convexOn_complexifiedLyapunov α).2 h0_mem hε₂_mem ht1_pos ht_pos (by ring)
  rw [show (1 - t) • (0 : ℝ) + t • ε₂ = ε₁ by
    simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ ε₁ hε₂_pos.ne'] at hconv
  simp only [smul_eq_mul] at hconv
  nlinarith [hA.complexifiedLyapunov_zero_le α hreal hε₂_mem]

/-- Mutual exclusivity of `IsSubcritical` and `IsCritical`. -/
theorem not_isSubcritical_and_isCritical {δ₀ α : ℝ} {A : ℂ → SL2ℂ} :
    ¬ (IsSubcritical δ₀ α A ∧ IsCritical δ₀ α A) := by
  rintro ⟨⟨_, _, _, η, hη, hzero⟩, ⟨_, _, _, _, hpos⟩⟩
  linarith [hzero (η / 2) ⟨by linarith [hη.1], half_lt_self hη.1⟩,
    hpos (η / 2) ⟨by linarith [hη.1, hη.2], (half_lt_self hη.1).trans hη.2⟩ (half_pos hη.1).ne']

/-- Mutual exclusivity of `IsSubcritical` and `IsSupercritical`. -/
theorem not_isSubcritical_and_isSupercritical {δ₀ α : ℝ} {A : ℂ → SL2ℂ} :
    ¬ (IsSubcritical δ₀ α A ∧ IsSupercritical δ₀ α A) := by
  rintro ⟨⟨_, _, _, η, hη, hzero⟩, ⟨_, _, _, hpos0⟩⟩; linarith [hzero 0 ⟨by linarith [hη.1], hη.1⟩]

/-- Mutual exclusivity of `IsCritical` and `IsSupercritical`. -/
theorem not_isCritical_and_isSupercritical {δ₀ α : ℝ} {A : ℂ → SL2ℂ} :
    ¬ (IsCritical δ₀ α A ∧ IsSupercritical δ₀ α A) := by
  rintro ⟨⟨_, _, _, hz0, _⟩, ⟨_, _, _, hpos0⟩⟩; linarith

/-- Avila's global regime trichotomy: every analytic cocycle on $S_{\delta_0}$ satisfying
`HasRealSlice A` that is not uniformly hyperbolic belongs to one and only one of the subcritical,
critical, or supercritical regimes. -/
theorem IsAnalyticCocycle.regime_trichotomy {δ₀ α : ℝ} {A : ℂ → SL2ℂ} (hA : IsAnalyticCocycle δ₀ A)
    (hreal : HasRealSlice A) (hnh : ¬ IsUniformlyHyperbolic α (complexifiedSlice A 0)) :
    (IsSubcritical δ₀ α A ∨ IsCritical δ₀ α A ∨ IsSupercritical δ₀ α A) ∧
      ¬ (IsSubcritical δ₀ α A ∧ IsCritical δ₀ α A) ∧
      ¬ (IsSubcritical δ₀ α A ∧ IsSupercritical δ₀ α A) ∧
      ¬ (IsCritical δ₀ α A ∧ IsSupercritical δ₀ α A) := by
  refine ⟨?_, not_isSubcritical_and_isCritical, not_isSubcritical_and_isSupercritical,
    not_isCritical_and_isSupercritical⟩
  rcases (qpLyapunov_nonneg α (complexifiedSlice A 0)).eq_or_lt with h0_eq | h0_pos
  · by_cases hsub : IsSubcritical δ₀ α A
    · exact Or.inl hsub
    · refine Or.inr (Or.inl ⟨hA, hreal, hnh, h0_eq.symm, fun ε hε hε_ne ↦ ?_⟩)
      rcases (qpLyapunov_nonneg α (complexifiedSlice A ε)).eq_or_lt with hε_eq | hε_pos
      · exfalso; apply hsub
        set η : ℝ := |ε|
        have hη_Ioo : η ∈ Set.Ioo 0 δ₀ := ⟨abs_pos.mpr hε_ne, abs_lt.mpr ⟨hε.1, hε.2⟩⟩
        have hf_η : complexifiedLyapunov α A η = 0 := by
          rcases le_or_gt 0 ε with hge | hlt
          · rw [show η = ε from abs_of_nonneg hge]; exact hε_eq.symm
          · rw [show η = -ε from abs_of_neg hlt, hA.complexifiedLyapunov_neg α hreal hε]
            exact hε_eq.symm
        refine ⟨hA, hreal, hnh, η, hη_Ioo, fun t ht ↦ ?_⟩
        have ht_Ioo : t ∈ Set.Ioo (-δ₀) δ₀ :=
          ⟨by linarith [hη_Ioo.2, ht.1], by linarith [hη_Ioo.2, ht.2]⟩
        have habs_t_lt : |t| < η := abs_lt.mpr ⟨ht.1, ht.2⟩
        have hf_abs : complexifiedLyapunov α A |t| = complexifiedLyapunov α A t := by
          rcases le_or_gt 0 t with hge | hlt
          · rw [abs_of_nonneg hge]
          · rw [abs_of_neg hlt, hA.complexifiedLyapunov_neg α hreal ht_Ioo]
        exact le_antisymm (by
          rw [← hf_abs, ← hf_η]
          exact hA.monotoneOn_complexifiedLyapunov α hreal
            ⟨abs_nonneg t, habs_t_lt.trans hη_Ioo.2⟩ ⟨hη_Ioo.1.le, hη_Ioo.2⟩ habs_t_lt.le)
          (qpLyapunov_nonneg α _)
      · exact hε_pos
  · exact Or.inr (Or.inr ⟨hA, hreal, hnh, h0_pos⟩)

end ConvexityAndRegimes

end TransferCocycle
