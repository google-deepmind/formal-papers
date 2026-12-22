module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import Mathlib.Analysis.Analytic.Uniqueness
import PaperLib.Analysis.Complex.HardySpace.Beurling
import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Innerness of the Schur–Nevanlinna Limit Family

This module proves that the unimodularly parametrized limit family
$I_\lambda = (d \lambda + c) / (b \lambda + 1)$ ($\lambda \in \mathbb{T}$) arising from the
finite-level Schur–Nevanlinna transfer matrices consists of inner functions in
$H^\infty_b(B(0, 1))$, using elementary $H^2(\mathbb{T})$ methods under standard Lean axioms.

## Main declarations

- `PaperLib.Complex.isInnerElement_of_schurNevanlinna_limit`: every member $I_\lambda$ ($\lambda \in
  \mathbb{T}$) of the Schur–Nevanlinna limit family is an inner element of $H^\infty_b(B(0, 1))$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology Complex
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace PaperLib.Complex

/-! ### Circle Haar measure and $H^\infty_b(B(0, 1)) \hookrightarrow H^2(\mathbb{T})$ embedding -/

section CircleEmbedding

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma cont_toC : Continuous toC := continuous_subtypeVal.comp AddCircle.continuous_toCircle

private lemma toC_sph (t : UnitAddCircle) : toC t ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, Circle.norm_coe]

private lemma toC_cb (t : UnitAddCircle) : toC t ∈ closedBall (0 : ℂ) 1 :=
  sphere_subset_closedBall (toC_sph t)

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]

private lemma tendsto_radial_toC (t : UnitAddCircle) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * toC t) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] (toC t)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((by fun_prop : Continuous fun r : ℝ ↦ (r : ℂ) * toC t).tendsto' 1 (toC t) (by simp)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact ball_subset_closedBall (mul_circle_mem_ball hr.1 hr.2 t)

private lemma cont_pk (z₀ : ball (0 : ℂ) 1) :
    Continuous (fun s : UnitAddCircle ↦ poissonKernel 0 z₀.val (toC s)) := by
  have heq : (fun s : UnitAddCircle ↦ poissonKernel 0 z₀.val (toC s)) =
      fun s ↦ (1 - ‖z₀.val‖ ^ 2) / ‖toC s - z₀.val‖ ^ 2 := funext fun s ↦ by
    rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
  rw [heq]
  exact continuous_const.div ((cont_toC.sub continuous_const).norm.pow 2) fun s ↦ by
    have htri := norm_sub_norm_le (toC s) z₀.val; rw [Circle.norm_coe] at htri
    exact pow_ne_zero 2 (by linarith [mem_ball_zero_iff.mp z₀.property])

private lemma isBH_of_diff_cont {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hc : ContinuousOn F (closedBall (0 : ℂ) 1)) : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) F := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  exact ⟨hd, max M 0, le_max_right _ _, fun z hz ↦
    (hM z (ball_subset_closedBall hz)).trans (le_max_left _ _)⟩

private lemma hasRadialLimit_of_contOn {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) F)
    (hc : ContinuousOn F (closedBall (0 : ℂ) 1)) (t : UnitAddCircle) :
    HasRadialBoundaryLimitAt (toHInftyBanachAlg hF) t (F (toC t)) := by
  rw [hasRadialBoundaryLimitAt_iff]
  refine ((hc (toC t) (toC_cb t)).tendsto.comp (tendsto_radial_toC t)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [Function.comp_apply, bcfZeroExtend_of_mem _ (mul_circle_mem_ball hr.1 hr.2 t),
    coe_toHInftyBanachAlg_apply]

private lemma memLp_rad (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    MemLp (radialBoundaryValue f) ∞ μT :=
  memLp_top_of_bound (haar_vol ▸ (integrable_radialBoundaryValue f).aestronglyMeasurable) ‖f‖
    (Eventually.of_forall (norm_radialBoundaryValue_le_norm f))

private def hToLinf (f : HInftyBanachAlg (ball (0 : ℂ) 1)) : LinfT :=
  (memLp_rad f).toLp (radialBoundaryValue f)

private lemma hToLinf_ae (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (hToLinf f : UnitAddCircle → ℂ) =ᵐ[μT] radialBoundaryValue f := (memLp_rad f).coeFn_toLp

private lemma hToLinf_spec (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hToLinf f ∈ TauCeti.hardyMultiplierAlgebra ∧ ∀ w ∈ ball (0 : ℂ) 1,
      (TauCeti.toeplitz (hToLinf f) (TauCeti.hardyBasis 0)).diskFunction w =
        bcfZeroExtend f.val w := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 (n : ℕ) : 0 < r n := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [r]; linarith
  have hr1 (n : ℕ) : r n < 1 := sub_lt_self 1 (by positivity)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  refine TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (isBoundedHolomorphicOn_bcfZeroExtend f).1 (fun w _ ↦ norm_bcfZeroExtend_le_norm f w)
    hr0 hr1 hr_lim ?_
  filter_upwards [haar_vol ▸ fatouRadialLimitProperty f, hToLinf_ae f] with t ⟨L, hL⟩ hEq
  rw [hEq, hL.radialBoundaryValue_eq]
  exact hL.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
    (Eventually.of_forall hr1))

private def hToH2 (f : HInftyBanachAlg (ball (0 : ℂ) 1)) : TauCeti.HardySpace :=
  TauCeti.toeplitz (hToLinf f) (TauCeti.hardyBasis 0)

private lemma hToH2_df (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (hToH2 f).diskFunction w = bcfZeroExtend f.val w := (hToLinf_spec f).2 w hw

private lemma hToH2_ae (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ((hToH2 f : TauCeti.HardySpace) : L2T) =ᵐ[μT] radialBoundaryValue f := by
  have h1 : ((hToH2 f : TauCeti.HardySpace) : L2T) =ᵐ[μT] (hToLinf f : UnitAddCircle → ℂ) := by
    rw [hToH2, TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (hToLinf_spec f).1]
    filter_upwards [Lp.multiplicationOperator_ae (hToLinf f)
        ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
      AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
    rw [ht, TauCeti.coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
        AddCircle.fourier_zero,
      smul_eq_mul, mul_one]
  exact h1.trans (hToLinf_ae f)

private lemma norm_l2_sq_eq_integral (x : L2T) : ‖x‖ ^ 2 = ∫ t : UnitAddCircle, ‖x t‖ ^ 2 ∂μT := by
  have h := congrArg Complex.re (L2.inner_def x x)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    show ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2 by norm_cast, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner x x)] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  norm_cast

private lemma hToH2_norm_sq (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖hToH2 f‖ ^ 2 = ∫ t : UnitAddCircle, ‖radialBoundaryValue f t‖ ^ 2 ∂μT := by
  rw [← Submodule.norm_coe, norm_l2_sq_eq_integral]
  exact integral_congr_ae ((hToH2_ae f).mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma hInfty_poisson_re (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (z₀ : ball (0 : ℂ) 1) :
    (f.val z₀).re =
      ∫ s : UnitAddCircle, poissonKernel 0 z₀.val (toC s) * (radialBoundaryValue f s).re ∂μT := by
  have hp := (hToH2 f).diskFunction_eq_integral_poissonKernel z₀.property
  rw [hToH2_df f z₀.property, bcfZeroExtend_of_mem _ z₀.property] at hp
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn (cont_pk z₀).continuousOn
  have hx_int : Integrable (((hToH2 f : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) μT :=
    (Lp.memLp _).integrable one_le_two
  have hint : Integrable (fun s : UnitAddCircle ↦
      poissonKernel 0 z₀.val (toC s) • ((hToH2 f : TauCeti.HardySpace) : L2T) s) μT :=
    (hx_int.norm.const_mul MK).mono'
      ((cont_pk z₀).aestronglyMeasurable.smul hx_int.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))
  rw [hp, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae ((hToH2_ae f).mono fun s hs ↦ ?_)
  dsimp only; rw [hs]; simp [Complex.reCLM_apply, Complex.real_smul]

private lemma ae_eq_mul_of_df_mul_eq (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {x y : TauCeti.HardySpace}
    (heq : ∀ z : ball (0 : ℂ) 1, f.val z * x.diskFunction z.val = y.diskFunction z.val) :
    ∀ᵐ t : UnitAddCircle ∂μT, (y : L2T) t = radialBoundaryValue f t * (x : L2T) t := by
  have hT : TauCeti.toeplitz (hToLinf f) x = y := by
    rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]; intro w hw
    rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hw),
      TauCeti.diskFunction_toeplitz_apply (hToLinf_spec f).1 x (mem_ball_zero_iff.mp hw),
      ← hToH2, hToH2_df f hw, bcfZeroExtend_of_mem _ hw, heq ⟨w, hw⟩, sub_self, Pi.zero_apply]
  rw [← hT, TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (hToLinf_spec f).1]
  filter_upwards [Lp.multiplicationOperator_ae (hToLinf f) (x : L2T), hToLinf_ae f] with t ht hfe
  rw [ht, hfe, smul_eq_mul]

end CircleEmbedding

/-! ### Weak $H^2$ compactness, strong unit-sphere convergence, and boundary identity limits -/

section WeakLimit

private lemma fourierCoeff_eq_half_integral (x : TauCeti.HardySpace) (n : ℕ) :
    AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) n =
      (2 : ℂ) ^ n * ∫ t : UnitAddCircle,
        AddCircle.fourier (T := 1) (-(n : ℤ)) t • x.diskFunction ((1 / 2 : ℂ) * toC t) ∂μT := by
  have hpt (t : UnitAddCircle) :
      AddCircle.fourier (T := 1) (-(n : ℤ)) t • x.diskFunction ((1 / 2 : ℂ) * toC t) =
        ∑' k : ℕ, AddCircle.fourier (T := 1) (-(n : ℤ)) t •
          ((AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) (k : ℤ) * (1 / 2 : ℂ) ^ k) *
            (AddCircle.fourier (T := 1) (k : ℤ) t : ℂ)) := by
    have hw : ‖(1 / 2 : ℂ) * toC t‖ < 1 := by
      simpa using mem_ball_zero_iff.mp
        (mul_circle_mem_ball (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) t)
    rw [← (x.hasSum_diskFunction hw).tsum_eq,
      ← tsum_const_smul'' (f := fun k : ℕ ↦
        AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) k * ((1 / 2 : ℂ) * toC t) ^ k)]
    refine tsum_congr fun k ↦ ?_
    rw [show (AddCircle.fourier (T := 1) (k : ℤ) t : ℂ) = toC t ^ k by
      rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow],
      mul_pow, mul_assoc]
  have hsum : Summable (fun k : ℕ ↦
      ‖AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) k‖ * (1 / 2 : ℝ) ^ k) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ‖x‖).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity))
      (fun k ↦ mul_le_mul_of_nonneg_right (x.norm_fourierCoeff_le k) (by positivity))
  have hint : ∫ t : UnitAddCircle,
      AddCircle.fourier (T := 1) (-(n : ℤ)) t • x.diskFunction ((1 / 2 : ℂ) * toC t) ∂μT =
        AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) n * (1 / 2 : ℂ) ^ n := by
    simp_rw [hpt]
    rw [integral_tsum (f := fun (k : ℕ) (t : UnitAddCircle) ↦ AddCircle.fourier (T :=
        1) (-(n : ℤ)) t •
        ((AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) (k : ℤ) * (1 / 2 : ℂ) ^ k) *
          (AddCircle.fourier (T := 1) (k : ℤ) t : ℂ)))
      (fun k ↦ ((AddCircle.fourier (-(n : ℤ))).continuous.smul
        (continuous_const.mul (AddCircle.fourier (k : ℤ)).continuous)).aestronglyMeasurable)]
    · have hterm (k : ℕ) :
          ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-(n : ℤ)) t •
            ((AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) (k : ℤ) * (1 / 2 : ℂ) ^ k) *
              (AddCircle.fourier (T := 1) (k : ℤ) t : ℂ)) ∂μT =
          (AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) (k : ℤ) * (1 / 2 : ℂ) ^ k) *
            AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (AddCircle.fourier (T :=
                1) (k : ℤ) t : ℂ)) n := by
        conv_rhs => arg 2; rw [AddCircle.fourierCoeff]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
      simp_rw [hterm, congrFun (AddCircle.fourierCoeff_fourier (T := 1) _) (n : ℤ), Pi.single_apply]
      rw [tsum_eq_single n (fun k hk ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Nat.cast_injective h).symm hk, mul_zero])]; simp
    · have hlt : (∑' k : ℕ, ∫⁻ t : UnitAddCircle, ‖AddCircle.fourier (T := 1) (-(n : ℤ)) t •
            ((AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) (k : ℤ) * (1 / 2 : ℂ) ^ k) *
              (AddCircle.fourier (T := 1) (k : ℤ) t : ℂ))‖ₑ ∂μT) =
          ENNReal.ofReal (∑' k : ℕ,
            ‖AddCircle.fourierCoeff ((x : TauCeti.HardySpace) : L2T) k‖ * (1 / 2 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity)) hsum]
        refine tsum_congr fun k ↦ ?_
        simp_rw [← ofReal_norm, smul_eq_mul, norm_mul, norm_pow, AddCircle.fourier_apply,
            Circle.norm_coe,
          one_mul, mul_one, norm_div, norm_one, Complex.norm_ofNat, lintegral_const, measure_univ,
          mul_one]
      rw [hlt]; exact ENNReal.ofReal_ne_top
  rw [hint, ← mul_assoc, mul_comm ((2 : ℂ) ^ n), mul_assoc, ← mul_pow]; norm_num

private lemma exists_hardySpace_weak_limit
    {xN : ℕ → TauCeti.HardySpace} {C : ℝ} (hC : ∀ N, ‖xN N‖ ≤ C) {F : ℂ → ℂ}
    (hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun N ↦ (xN N).diskFunction z) atTop (𝓝 (F z))) :
    ∃ x : TauCeti.HardySpace, ‖x‖ ≤ C ∧ (∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = F z) ∧
      (∀ g : L2T, Tendsto (fun N ↦ ⟪g, (xN N : L2T)⟫_ℂ) atTop (𝓝 ⟪g, (x : L2T)⟫_ℂ)) := by
  have hC_nn : 0 ≤ C := (norm_nonneg (xN 0)).trans (hC 0)
  have hhalf (t : UnitAddCircle) : (1 / 2 : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
    simpa using mul_circle_mem_ball (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) t
  let c : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n *
    ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-(n : ℤ)) t • F ((1 / 2 : ℂ) * toC t) ∂μT
  have hc_lim (n : ℕ) :
      Tendsto (fun N ↦ AddCircle.fourierCoeff ((xN N : TauCeti.HardySpace) : L2T) n) atTop (𝓝
          (c n)) := by
    simp_rw [fourierCoeff_eq_half_integral]
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun _ ↦ C / √(1 - (1 / 2 : ℝ) ^ 2))
      (fun N ↦ ((AddCircle.fourier (-(n : ℤ))).continuous.smul
        ((xN N).analyticOnNhd_diskFunction.continuousOn.comp_continuous
          (continuous_const.mul cont_toC) hhalf)).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun t ↦ tendsto_const_nhds.smul (hlim _ (hhalf t))))
    rw [smul_eq_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    have hnh : ‖(1 / 2 : ℂ) * toC t‖ = 1 / 2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, norm_div, norm_one, Complex.norm_ofNat]
    exact ((xN N).norm_diskFunction_le (by rw [hnh]; norm_num)).trans
      (by rw [hnh]; exact div_le_div_of_nonneg_right (hC N) (Real.sqrt_nonneg _))
  have hsum_le (M : ℕ) : ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 ≤ C ^ 2 := by
    have hls : Tendsto (fun N ↦ ∑ n ∈ Finset.range M,
        ‖AddCircle.fourierCoeff ((xN N : TauCeti.HardySpace) : L2T) n‖ ^ 2) atTop
        (𝓝 (∑ n ∈ Finset.range M, ‖c n‖ ^ 2)) := by
      induction M with
      | zero => simp
      | succ k ih => simpa [Finset.sum_range_succ] using ih.add (((hc_lim k).norm).pow 2)
    refine le_of_tendsto hls (Eventually.of_forall fun N ↦ ?_)
    have h1 := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (TauCeti.hardyBasis.repr (xN N))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h1
    have hsm : Summable (fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr (xN N) n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (TauCeti.hardyBasis.repr (xN N)).memℓp.summable (by norm_num)
    calc ∑ n ∈ Finset.range M, ‖AddCircle.fourierCoeff ((xN N : TauCeti.HardySpace) : L2T) n‖ ^ 2
        = ∑ n ∈ Finset.range M, ‖TauCeti.hardyBasis.repr (xN N) n‖ ^ 2 := by
          simp_rw [TauCeti.hardyBasis_repr]
      _ ≤ ∑' n : ℕ, ‖TauCeti.hardyBasis.repr (xN N) n‖ ^ 2 :=
        hsm.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ = ‖xN N‖ ^ 2 := h1.symm
      _ ≤ C ^ 2 := by nlinarith [norm_nonneg (xN N), hC N]
  have hc_summ : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le
  have hc_mem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hc_summ
  let c_lp : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨c, hc_mem⟩
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm c_lp
  have hx_norm : ‖x‖ ≤ C := by
    have h1 := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) c_lp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    have hsq : ‖x‖ ^ 2 ≤ C ^ 2 := by
      rw [show ‖x‖ = ‖c_lp‖ from LinearIsometryEquiv.norm_map _ _, h1]
      exact hc_summ.tsum_le_of_sum_range_le hsum_le
    nlinarith [norm_nonneg x, hC_nn]
  have hweak_span : ∀ g ∈ Submodule.span ℂ (Set.range (AddCircle.fourierBasis (T := 1))),
      Tendsto (fun N ↦ ⟪g, (xN N : L2T)⟫_ℂ) atTop (𝓝 ⟪g, (x : L2T)⟫_ℂ) := by
    intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by simpa only [inner_add_left] using hu.add hv)
      (fun _ _ _ hu ↦ by simpa only [inner_smul_left] using tendsto_const_nhds.mul hu) hg
    rintro _ ⟨m, rfl⟩
    simp_rw [← AddCircle.fourierBasis.repr_apply_apply, AddCircle.fourierBasis_repr]
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      rw [← TauCeti.hardyBasis_repr]; simp only [x, c_lp, LinearIsometryEquiv.apply_symm_apply]
      exact hc_lim m
    · push Not at hm; simp_rw [(xN _).fourierCoeff_eq_zero hm, x.fourierCoeff_eq_zero hm]
      exact tendsto_const_nhds
  have hweak (g : L2T) :
      Tendsto (fun N ↦ ⟪g, (xN N : L2T)⟫_ℂ) atTop (𝓝 ⟪g, (x : L2T)⟫_ℂ) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ :=
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr
          AddCircle.fourierBasis.dense_span).exists_dist_lt g
        (show 0 < ε / (2 * (2 * C + 1)) by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hweak_span g₀ hg₀_mem) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm, show ⟪g, (xN N : L2T)⟫_ℂ - ⟪g, (x : L2T)⟫_ℂ =
        ⟪g - g₀, (xN N : L2T) - (x : L2T)⟫_ℂ + (⟪g₀, (xN N : L2T)⟫_ℂ - ⟪g₀, (x : L2T)⟫_ℂ) by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring]
    have h1 : ‖⟪g - g₀, (xN N : L2T) - (x : L2T)⟫_ℂ‖ < ε / 2 := by
      have hdiff : ‖(xN N : L2T) - (x : L2T)‖ ≤ 2 * C + 1 :=
        (norm_sub_le _ _).trans (by rw [Submodule.norm_coe, Submodule.norm_coe]; linarith [hC N])
      have hpos : 0 < 2 * C + 1 := by linarith
      have hm := mul_lt_mul_of_pos_right (dist_eq_norm g g₀ ▸ hg₀_dist) hpos
      rw [show ε / (2 * (2 * C + 1)) * (2 * C + 1) = ε / 2 by field_simp [hpos.ne']] at hm
      exact (norm_inner_le_norm _ _).trans_lt
        ((mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)).trans_lt hm)
    have h2 : ‖⟪g₀, (xN N : L2T)⟫_ℂ - ⟪g₀, (x : L2T)⟫_ℂ‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₀ N hN
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨x, hx_norm, fun z hz ↦ ?_, hweak⟩
  have h1 := hweak (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩ : L2T)
  simp_rw [show ∀ y : TauCeti.HardySpace,
      ⟪(TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩ : L2T), (y : L2T)⟫_ℂ = y.diskFunction z from
    fun y ↦ TauCeti.HardySpace.inner_reproducingKernel ⟨z, hz⟩ y] at h1
  exact tendsto_nhds_unique h1 (hlim z hz)

private lemma strong_l2_of_weak_unit_norm {xN : ℕ → TauCeti.HardySpace} {x : TauCeti.HardySpace}
    (hxN : ∀ N, ‖xN N‖ = 1) (hx : ‖x‖ = 1)
    (hwk : ∀ g : L2T, Tendsto (fun N ↦ ⟪g, (xN N : L2T)⟫_ℂ) atTop (𝓝 ⟪g, (x : L2T)⟫_ℂ)) :
    Tendsto (fun N ↦ ‖(xN N : L2T) - (x : L2T)‖) atTop (𝓝 0) := by
  have hinner : Tendsto (fun N ↦ (⟪(x : L2T), (xN N : L2T)⟫_ℂ).re) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N ↦ (⟪(x : L2T), (xN N : L2T)⟫_ℂ).re) atTop
        (𝓝 (⟪(x : L2T), (x : L2T)⟫_ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp (hwk (x : L2T))
    rwa [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      show ((‖(x : L2T)‖ : ℂ) ^ 2).re = ‖(x : L2T)‖ ^ 2 by norm_cast,
      Submodule.norm_coe, hx, one_pow] at h1
  have hsq : Tendsto (fun N ↦ ‖(xN N : L2T) - (x : L2T)‖ ^ 2) atTop (𝓝 0) := by
    have hform (N : ℕ) : ‖(xN N : L2T) - (x : L2T)‖ ^ 2 =
      2 - 2 * (⟪(x : L2T), (xN N : L2T)⟫_ℂ).re := by
      rw [norm_sub_sq (𝕜 := ℂ), Submodule.norm_coe, Submodule.norm_coe, hxN N, hx, one_pow,
        RCLike.re_eq_complex_re, ← inner_conj_symm (x : L2T), Complex.conj_re]; ring
    simp_rw [hform]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinner)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma pass_conj_mul_eq_to_limit
    {wL bL : LinfT} (hw_le : ∀ᵐ t ∂μT, ‖wL t‖ ≤ 1) (hb_le : ∀ᵐ t ∂μT, ‖bL t‖ ≤ 1)
    {bN : ℕ → L2T} {b2 : L2T} (hb2_ae : (b2 : UnitAddCircle → ℂ) =ᵐ[μT] bL)
    (hb_conv : Tendsto (fun N ↦ ‖bN N - b2‖) atTop (𝓝 0))
    {yN zN : ℕ → L2T} {y z : L2T} {C : ℝ} (hC : ∀ N, ‖zN N‖ ≤ C)
    (hy : ∀ g : L2T, Tendsto (fun N ↦ ⟪g, yN N⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ))
    (hz : ∀ g : L2T, Tendsto (fun N ↦ ⟪g, zN N⟫_ℂ) atTop (𝓝 ⟪g, z⟫_ℂ))
    (hid : ∀ N, ∀ᵐ t ∂μT, conj (wL t) * yN N t = bN N t * wL t * conj (zN N t)) :
    ∀ᵐ t ∂μT, conj (wL t) * y t = bL t * wL t * conj (z t) := by
  have hbw_le : ∀ᵐ t ∂μT, ‖bL t‖ * ‖wL t‖ ≤ 1 := by
    filter_upwards [hb_le, hw_le] with t hbt hwt
    exact (mul_le_of_le_one_left (norm_nonneg _) hbt).trans hwt
  have hLHS_mem : MemLp (fun t ↦ conj (wL t) * y t) 2 μT :=
    (Lp.memLp y).norm.mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable wL)).mul
        (Lp.aestronglyMeasurable y))
      (hw_le.mono fun t ht ↦ by
        rw [norm_mul, norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) ht)
  have hRHS_mem : MemLp (fun t ↦ bL t * wL t * conj (z t)) 2 μT :=
    (Lp.memLp z).norm.mono'
      (((Lp.aestronglyMeasurable bL).mul (Lp.aestronglyMeasurable wL)).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable z)))
      (hbw_le.mono fun t ht ↦ by
        rw [norm_mul, norm_mul, norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) ht)
  let LHS_lp : L2T := hLHS_mem.toLp _
  let RHS_lp : L2T := hRHS_mem.toLp _
  have hEq_lp : LHS_lp = RHS_lp := by
    apply AddCircle.fourierBasis.repr.injective; ext m
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
      AddCircle.fourierCoeff, AddCircle.fourierCoeff]
    have hL_eq : ∫ t : UnitAddCircle,
        AddCircle.fourier (T := 1) (-m) t • (LHS_lp : UnitAddCircle → ℂ) t ∂μT =
        ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-m) t • (conj (wL t) * y t) ∂μT :=
      integral_congr_ae (hLHS_mem.coeFn_toLp.mono fun t ht ↦ by dsimp only [LHS_lp]; rw [ht])
    have hR_eq : ∫ t : UnitAddCircle,
        AddCircle.fourier (T := 1) (-m) t • (RHS_lp : UnitAddCircle → ℂ) t ∂μT =
        ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-m) t • (bL t * wL t * conj (z t)) ∂μT :=
      integral_congr_ae (hRHS_mem.coeFn_toLp.mono fun t ht ↦ by dsimp only [RHS_lp]; rw [ht])
    rw [hL_eq, hR_eq]
    have hg1_mem :
        MemLp (fun t : UnitAddCircle ↦ (AddCircle.fourier (T := 1) m t : ℂ) * wL t) 2 μT :=
      MemLp.of_bound
        ((AddCircle.fourier m).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable wL)) 1
        (hw_le.mono fun t ht ↦ by
          rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]; exact ht)
    have hg2_mem : MemLp (fun t : UnitAddCircle ↦
        (AddCircle.fourier (T := 1) (-m) t : ℂ) * bL t * wL t) 2 μT :=
      MemLp.of_bound
        (((AddCircle.fourier (-m)).continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable bL)).mul (Lp.aestronglyMeasurable wL)) 1
        (hbw_le.mono fun t ht ↦ by
          rw [norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]; exact ht)
    have hL_in (u : L2T) : ⟪hg1_mem.toLp _, u⟫_ℂ =
        ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-m) t • (conj (wL t) * u t) ∂μT := by
      rw [L2.inner_def]
      refine integral_congr_ae (hg1_mem.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only; rw [ht, RCLike.inner_apply', map_mul, smul_eq_mul,
        show conj (AddCircle.fourier (T := 1) m t : ℂ) = (AddCircle.fourier (T := 1) (-m) t : ℂ) by
          simp [AddCircle.fourier_apply]]; ring
    have hR_in (u : L2T) : conj ⟪hg2_mem.toLp _, u⟫_ℂ =
        ∫ t : UnitAddCircle,
          AddCircle.fourier (T := 1) (-m) t • (bL t * wL t * conj (u t)) ∂μT := by
      rw [L2.inner_def, ← integral_conj]
      refine integral_congr_ae (hg2_mem.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only; rw [ht, RCLike.inner_apply', map_mul, Complex.conj_conj, smul_eq_mul]; ring
    have hlimL : Tendsto (fun N ↦ ∫ t : UnitAddCircle,
        AddCircle.fourier (T := 1) (-m) t • (conj (wL t) * yN N t) ∂μT) atTop
        (𝓝 (∫ t : UnitAddCircle,
          AddCircle.fourier (T := 1) (-m) t • (conj (wL t) * y t) ∂μT)) := by
      simpa only [← hL_in] using hy (hg1_mem.toLp _)
    have hlimR_main : Tendsto (fun N ↦ ∫ t : UnitAddCircle,
        AddCircle.fourier (T := 1) (-m) t • (bL t * wL t * conj (zN N t)) ∂μT) atTop
        (𝓝 (∫ t : UnitAddCircle,
          AddCircle.fourier (T := 1) (-m) t • (bL t * wL t * conj (z t)) ∂μT)) := by
      simpa only [Function.comp_def, ← hR_in] using
        (Complex.continuous_conj.tendsto _).comp (hz (hg2_mem.toLp _))
    have h_err_bd (N : ℕ) : ∀ᵐ t ∂μT,
        ‖AddCircle.fourier (T := 1) (-m) t • ((bN N t - bL t) * wL t * conj (zN N t))‖ ≤
          ‖(bN N - b2) t‖ * ‖zN N t‖ := by
      filter_upwards [hw_le, Lp.coeFn_sub (bN N) b2, hb2_ae] with t hwt hsub hb2
      rw [smul_eq_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, norm_mul,
        norm_mul, norm_conj, hsub, Pi.sub_apply, hb2]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hwt) (norm_nonneg _)
    have h_err_int (N : ℕ) : Integrable (fun t : UnitAddCircle ↦
        AddCircle.fourier (T := 1) (-m) t • ((bN N t - bL t) * wL t * conj (zN N t))) μT :=
      ((Lp.memLp (bN N - b2)).norm.integrable_mul (Lp.memLp (zN N)).norm).mono'
        ((AddCircle.fourier (-m)).continuous.aestronglyMeasurable.smul
          ((((Lp.aestronglyMeasurable (bN N)).sub (Lp.aestronglyMeasurable bL)).mul
            (Lp.aestronglyMeasurable wL)).mul
            (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (zN N)))))
        (h_err_bd N)
    have hlimR_err : Tendsto (fun N ↦ ∫ t : UnitAddCircle,
        AddCircle.fourier (T := 1) (-m) t • ((bN N t - bL t) * wL t * conj (zN N t)) ∂μT)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using hb_conv.mul_const C)
      have hcs : ∫ t : UnitAddCircle, ‖(bN N - b2) t‖ * ‖zN N t‖ ∂μT ≤ ‖bN N - b2‖ * ‖zN N‖ := by
        have hp2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        have h1 : MemLp (fun t ↦ ‖(bN N - b2) t‖) (ENNReal.ofReal 2) μT := by
          simpa [← hp2] using (Lp.memLp (bN N - b2)).norm
        have h2 : MemLp (fun t ↦ ‖zN N t‖) (ENNReal.ofReal 2) μT := by
          simpa [← hp2] using (Lp.memLp (zN N)).norm
        have h3 := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 h2
        have hsq (u : L2T) : (∫ t : UnitAddCircle, ‖u t‖ ^ (2 : ℝ) ∂μT) ^ (1 / 2 : ℝ) = ‖u‖ := by
          simp_rw [Real.rpow_two]
          rw [← norm_l2_sq_eq_integral u, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u)]
        simp only [norm_norm] at h3
        rwa [hsq (bN N - b2), hsq (zN N)] at h3
      calc ‖∫ t : UnitAddCircle,
              AddCircle.fourier (T := 1) (-m) t • ((bN N t - bL t) * wL t * conj (zN N t)) ∂μT‖
          ≤ ∫ t : UnitAddCircle, ‖(bN N - b2) t‖ * ‖zN N t‖ ∂μT :=
            (norm_integral_le_integral_norm _).trans (integral_mono_ae (h_err_int N).norm
              ((Lp.memLp (bN N - b2)).norm.integrable_mul (Lp.memLp (zN N)).norm) (h_err_bd N))
        _ ≤ ‖bN N - b2‖ * C := hcs.trans (mul_le_mul_of_nonneg_left (hC N) (norm_nonneg _))
    have hlimR : Tendsto (fun N ↦ ∫ t : UnitAddCircle,
        AddCircle.fourier (T := 1) (-m) t • (bN N t * wL t * conj (zN N t)) ∂μT) atTop
        (𝓝 (∫ t : UnitAddCircle,
          AddCircle.fourier (T := 1) (-m) t • (bL t * wL t * conj (z t)) ∂μT)) := by
      have hadd := hlimR_err.add hlimR_main; rw [zero_add] at hadd
      refine hadd.congr fun N ↦ ?_
      have hi2 : Integrable (fun t : UnitAddCircle ↦
          AddCircle.fourier (T := 1) (-m) t • (bL t * wL t * conj (zN N t))) μT :=
        ((Lp.memLp (zN N)).integrable one_le_two).norm.mono'
          ((AddCircle.fourier (-m)).continuous.aestronglyMeasurable.smul
            (((Lp.aestronglyMeasurable bL).mul (Lp.aestronglyMeasurable wL)).mul
              (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (zN N)))))
          (hbw_le.mono fun t ht ↦ by
            rw [smul_eq_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, norm_mul,
              norm_mul, norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) ht)
      rw [← integral_add (h_err_int N) hi2]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
    exact tendsto_nhds_unique hlimL (hlimR.congr fun N ↦
      (integral_congr_ae ((hid N).mono fun _ ht ↦ by rw [ht])).symm)
  filter_upwards [hLHS_mem.coeFn_toLp, hRHS_mem.coeFn_toLp] with t hL hR
  exact hL.symm.trans ((congrFun (congrArg (fun u : L2T ↦ (u : UnitAddCircle →
    ℂ)) hEq_lp) t).trans hR)

end WeakLimit

/-! ### Uniform $L^2(\mathbb{T})$ bound on $w \cdot S_N$ -/

section UniformL2Bound

private lemma integral_inv_sq_le_of_schur_omega {z₀ : ball (0 : ℂ) 1} {RN SN : ℂ → ℂ}
    (hRN_diff : DifferentiableOn ℂ RN (ball (0 : ℂ) 1))
    (hSN_diff : DifferentiableOn ℂ SN (ball (0 : ℂ) 1))
    (hRN_cont : ContinuousOn RN (closedBall (0 : ℂ) 1))
    (hSN_cont : ContinuousOn SN (closedBall (0 : ℂ) 1))
    (hRN_z₀ : RN z₀.val = 0)
    (h_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖SN ζ‖ ^ 2 - ‖RN ζ‖ ^ 2 = 1)
    (h_jc : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖SN z‖ ^ 2 - ‖RN z‖ ^ 2)
    {ω : HInftyBanachAlg (ball (0 : ℂ) 1)} (hω : ‖ω‖ ≤ 1) :
    Integrable (fun t : UnitAddCircle ↦
      (‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ ^ 2)⁻¹) μT ∧
    ∫ t : UnitAddCircle,
      (‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ ^ 2)⁻¹ ∂μT ≤
        (1 + ‖z₀.val‖) / (1 - ‖z₀.val‖) := by
  have hSN_ne : ∀ z ∈ closedBall (0 : ℂ) 1, SN z ≠ 0 := fun z hz h0 ↦ by
    have h := h_jc z hz; rw [h0, norm_zero] at h; nlinarith [norm_nonneg (RN z)]
  obtain ⟨z_max, hz_max, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (hRN_cont.div hSN_cont hSN_ne).norm
  set ρ : ℝ := ‖RN z_max / SN z_max‖
  have hρ_lt : ρ < 1 := by
    have hSpos : 0 < ‖SN z_max‖ := norm_pos_iff.mpr (hSN_ne z_max hz_max)
    rw [show ρ = ‖RN z_max‖ / ‖SN z_max‖ from norm_div _ _, div_lt_one hSpos]
    nlinarith [norm_nonneg (RN z_max), h_jc z_max hz_max]
  have hden_lb : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ u : ℂ, ‖u‖ ≤ 1 →
      1 - ρ ≤ ‖1 + (RN z / SN z) * u‖ := fun z hz u hu ↦ by
    have h1 : ‖(RN z / SN z) * u‖ ≤ ρ := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (hmax hz)
    have htri := norm_sub_norm_le (1 : ℂ) (-((RN z / SN z) * u))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
  have hden_ne : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ u : ℂ, ‖u‖ ≤ 1 →
      SN z + RN z * u ≠ 0 := fun z hz u hu ↦ by
    rw [show SN z + RN z * u = SN z * (1 + (RN z / SN z) * u) by field_simp [hSN_ne z hz]]
    exact mul_ne_zero (hSN_ne z hz) (norm_ne_zero_iff.mp (by linarith [hden_lb z hz u hu]))
  let Φ_fun : ℂ → ℂ := fun z ↦
    (SN z - RN z * bcfZeroExtend ω.val z) / (SN z + RN z * bcfZeroExtend ω.val z)
  have hΦ_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) Φ_fun := by
    refine ⟨(hSN_diff.sub (hRN_diff.mul (isBoundedHolomorphicOn_bcfZeroExtend ω).1)).div
      (hSN_diff.add (hRN_diff.mul (isBoundedHolomorphicOn_bcfZeroExtend ω).1))
      (fun z hz ↦ hden_ne z (ball_subset_closedBall hz) _
        ((norm_bcfZeroExtend_le_norm ω z).trans hω)),
      (1 + ρ) / (1 - ρ), by have := norm_nonneg (RN z_max / SN z_max); positivity, fun z hz ↦ ?_⟩
    have hu : ‖bcfZeroExtend ω.val z‖ ≤ 1 := (norm_bcfZeroExtend_le_norm ω z).trans hω
    have hm : ‖RN z / SN z‖ ≤ ρ := hmax (ball_subset_closedBall hz)
    rw [show Φ_fun z = (1 - (RN z / SN z) * bcfZeroExtend ω.val z) /
        (1 + (RN z / SN z) * bcfZeroExtend ω.val z) by
      dsimp only [Φ_fun]; field_simp [hSN_ne z (ball_subset_closedBall hz)], norm_div]
    exact div_le_div₀ (by have := norm_nonneg (RN z_max / SN z_max); positivity)
      ((norm_sub_le _ _).trans (by
        rw [norm_one, norm_mul]; linarith [mul_le_of_le_one_right (norm_nonneg (RN z / SN z)) hu]))
      (sub_pos.mpr hρ_lt) (hden_lb z (ball_subset_closedBall hz) _ hu)
  let Φ := toHInftyBanachAlg hΦ_bh
  have hΦ_z₀ : (Φ.val z₀).re = 1 := by
    have h1 : Φ.val z₀ = 1 := by
      change Φ_fun z₀.val = 1
      dsimp only [Φ_fun]; rw [hRN_z₀, zero_mul, sub_zero, add_zero,
        div_self (hSN_ne z₀.val (ball_subset_closedBall z₀.property))]
    rw [h1, Complex.one_re]
  have hre_ge : ∀ᵐ t : UnitAddCircle ∂μT,
      (‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ ^ 2)⁻¹ ≤
        (radialBoundaryValue Φ t).re := by
    filter_upwards [haar_vol ▸ fatouRadialLimitProperty ω] with t ⟨L, hL⟩
    have hL_le : ‖L‖ ≤ 1 :=
      hL.radialBoundaryValue_eq ▸ (norm_radialBoundaryValue_le_norm ω t).trans hω
    have hΦ_rad : HasRadialBoundaryLimitAt Φ t ((SN (toC t) - RN (toC t) * L) /
        (SN (toC t) + RN (toC t) * L)) := by
      rw [hasRadialBoundaryLimitAt_iff]
      have hS := (hSN_cont (toC t) (toC_cb t)).tendsto.comp (tendsto_radial_toC t)
      have hR := (hRN_cont (toC t) (toC_cb t)).tendsto.comp (tendsto_radial_toC t)
      refine ((hS.sub (hR.mul hL)).div (hS.add (hR.mul hL))
        (hden_ne (toC t) (toC_cb t) L hL_le)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      dsimp only [Function.comp_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      rw [bcfZeroExtend_of_mem Φ.val (mul_circle_mem_ball hr.1 hr.2 t)]; rfl
    rw [hL.radialBoundaryValue_eq, hΦ_rad.radialBoundaryValue_eq]
    set ζ := toC t; set bN := RN ζ / SN ζ; set u := bN * L
    have hS_ne := hSN_ne ζ (toC_cb t)
    have hre_id : ((1 - u) / (1 + u)).re = (1 - ‖u‖ ^ 2) / ‖1 + u‖ ^ 2 := by
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
      congr 1
      simp only [map_add, map_one, sub_mul, one_mul, mul_add, mul_one, Complex.sub_re,
        Complex.add_re, Complex.one_re, Complex.conj_re, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]; ring
    rw [show (SN ζ - RN ζ * L) / (SN ζ + RN ζ * L) = (1 - u) / (1 + u) by
        dsimp only [u, bN]; field_simp [hS_ne],
      hre_id, show SN ζ + RN ζ * L = SN ζ * (1 + u) by dsimp only [u, bN]; field_simp [hS_ne],
      norm_mul, mul_pow, mul_inv, div_eq_mul_inv]
    have hS_sq : 1 - ‖bN‖ ^ 2 = (‖SN ζ‖ ^ 2)⁻¹ := by
      rw [show ‖bN‖ ^ 2 = ‖RN ζ‖ ^ 2 / ‖SN ζ‖ ^ 2 by rw [norm_div, div_pow],
        one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr hS_ne)).ne', h_sph ζ (toC_sph t), one_div]
    have h1_le : (‖SN ζ‖ ^ 2)⁻¹ ≤ 1 - ‖u‖ ^ 2 := by
      rw [← hS_sq, show ‖u‖ ^ 2 = ‖bN‖ ^ 2 * ‖L‖ ^ 2 by rw [norm_mul, mul_pow]]
      have hL2 : ‖L‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg L]
      nlinarith [sq_nonneg ‖bN‖]
    exact mul_le_mul_of_nonneg_right h1_le (inv_nonneg.mpr (sq_nonneg _))
  have hf_int : Integrable (fun t : UnitAddCircle ↦
      (‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ ^ 2)⁻¹) μT := by
    have hmeas : AEStronglyMeasurable (fun t : UnitAddCircle ↦
        (‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ ^ 2)⁻¹) μT :=
      ((((hSN_cont.comp_continuous cont_toC toC_cb).aestronglyMeasurable.add
        ((hRN_cont.comp_continuous cont_toC toC_cb).aestronglyMeasurable.mul
          (haar_vol ▸ (integrable_radialBoundaryValue ω).aestronglyMeasurable))).norm).pow
        2).aemeasurable.inv.aestronglyMeasurable
    refine (integrable_const ((1 - ρ) ^ 2)⁻¹).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hS_ge1 : 1 ≤ ‖SN (toC t)‖ := by
      nlinarith [h_jc (toC t) (toC_cb t), norm_nonneg (SN (toC t)), norm_nonneg (RN (toC t))]
    have hlb : 1 - ρ ≤ ‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ := by
      rw [show SN (toC t) + RN (toC t) * radialBoundaryValue ω t =
          SN (toC t) * (1 + (RN (toC t) / SN (toC t)) * radialBoundaryValue ω t) by
        field_simp [hSN_ne (toC t) (toC_cb t)], norm_mul]
      exact (one_mul _).symm.trans_le (mul_le_mul hS_ge1 (hden_lb (toC t) (toC_cb t) _
        ((norm_radialBoundaryValue_le_norm ω t).trans hω)) (sub_nonneg.mpr hρ_lt.le)
          (norm_nonneg _))
    exact inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hρ_lt))
      (pow_le_pow_left₀ (sub_nonneg.mpr hρ_lt.le) hlb 2)
  refine ⟨hf_int, ?_⟩
  set c₀ : ℝ := (1 - ‖z₀.val‖) / (1 + ‖z₀.val‖)
  have hc₀_pos : 0 < c₀ := div_pos (sub_pos.mpr (mem_ball_zero_iff.mp z₀.property))
    (by linarith [norm_nonneg z₀.val])
  have hpk_ge (t : UnitAddCircle) : c₀ ≤ poissonKernel 0 z₀.val (toC t) := by
    rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
    have hdist : ‖toC t - z₀.val‖ ≤ 1 + ‖z₀.val‖ :=
        (norm_sub_le _ _).trans (by rw [Circle.norm_coe])
    have hdp : 0 < ‖toC t - z₀.val‖ := by
      have htri := norm_sub_norm_le (toC t) z₀.val; rw [Circle.norm_coe] at htri
      linarith [mem_ball_zero_iff.mp z₀.property]
    calc (1 - ‖z₀.val‖) / (1 + ‖z₀.val‖)
        = (1 - ‖z₀.val‖ ^ 2) / (1 + ‖z₀.val‖) ^ 2 := by
          field_simp [show 1 + ‖z₀.val‖ ≠ 0 by linarith [norm_nonneg z₀.val]]; ring
      _ ≤ (1 - ‖z₀.val‖ ^ 2) / ‖toC t - z₀.val‖ ^ 2 :=
          div_le_div_of_nonneg_left
              (by nlinarith [mem_ball_zero_iff.mp z₀.property, norm_nonneg z₀.val])
            (sq_pos_of_pos hdp) (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
  have hpk_int : Integrable (fun t : UnitAddCircle ↦
      poissonKernel 0 z₀.val (toC t) * (radialBoundaryValue Φ t).re) μT := by
    obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn (cont_pk z₀).continuousOn
    have hΦ_int := Complex.reCLM.integrable_comp (haar_vol ▸ integrable_radialBoundaryValue Φ)
    exact (hΦ_int.norm.const_mul MK).mono'
      ((cont_pk z₀).aestronglyMeasurable.mul hΦ_int.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK t (mem_univ t)) (norm_nonneg _))
  have hmul_le : c₀ * ∫ t : UnitAddCircle,
      (‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ ^ 2)⁻¹ ∂μT ≤ 1 := by
    calc c₀ * ∫ t : UnitAddCircle,
            (‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ ^ 2)⁻¹ ∂μT
        = ∫ t : UnitAddCircle,
            c₀ * (‖SN (toC t) + RN (toC t) * radialBoundaryValue ω t‖ ^ 2)⁻¹ ∂μT :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ t : UnitAddCircle, poissonKernel 0 z₀.val (toC t) * (radialBoundaryValue Φ t).re ∂μT :=
          integral_mono_ae (hf_int.const_mul c₀) hpk_int (hre_ge.mono fun t ht ↦
            (mul_le_mul_of_nonneg_right (hpk_ge t) (inv_nonneg.mpr (sq_nonneg _))).trans
              (mul_le_mul_of_nonneg_left ht (hc₀_pos.le.trans (hpk_ge t))))
      _ = 1 := (hInfty_poisson_re Φ z₀).symm.trans hΦ_z₀
  rw [show (1 + ‖z₀.val‖) / (1 - ‖z₀.val‖) = c₀⁻¹ by simp [c₀], inv_eq_one_div, le_div_iff₀ hc₀_pos,
    mul_comm]
  exact hmul_le

private lemma uniform_l2_bound_step {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)} (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    {BN PN QN RN SN : ℂ → ℂ}
    (hBN_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖BN ζ‖ = 1)
    (hBN_tail : ∃ tail : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z : ball (0 : ℂ) 1,
      (blaschkeSeqHInfty 1 ha).val z = BN z.val * tail.val z)
    (hdiff : DifferentiableOn ℂ PN (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ QN (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ RN (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ SN (ball (0 : ℂ) 1))
    (hcont : ContinuousOn PN (closedBall (0 : ℂ) 1) ∧ ContinuousOn QN (closedBall (0 : ℂ) 1) ∧
      ContinuousOn RN (closedBall (0 : ℂ) 1) ∧ ContinuousOn SN (closedBall (0 : ℂ) 1))
    (hRN_z₀ : RN z₀.val = 0)
    (hsph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖SN ζ‖ ^ 2 - ‖RN ζ‖ ^ 2 = 1)
    (hjc : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖SN z‖ ^ 2 - ‖RN z‖ ^ 2)
    (hdet : ∀ z, PN z * SN z - QN z * RN z = BN z)
    (hfwd : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), ‖f‖ ≤ 1 →
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z : ball (0 : ℂ) 1, f.val z - G.val z =
        BN z.val * h.val z) →
      ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
        ∀ z : ball (0 : ℂ) 1, f.val z =
            (PN z.val * ω.val z + QN z.val) / (RN z.val * ω.val z + SN z.val)) :
    ∫ t : UnitAddCircle, ‖radialBoundaryValue w t * SN (toC t)‖ ^ 2 ∂μT ≤
      8 * ((1 + ‖z₀.val‖) / (1 - ‖z₀.val‖)) := by
  let B₀' := blaschkeSeqHInfty 1 ha
  have hB₀'_inner : IsInnerElement B₀' :=
    (isBlaschkeElement_iff.mpr (Or.inr ⟨1, a, ha, rfl⟩)).isInnerElement
  have hw_norm : ‖w‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
    change ‖w.val z‖ ≤ 1; linarith [hGw z, norm_nonneg (G.val z)]
  have hpm_le (s : ℂ) (hs : ‖s‖ = 1) : ‖G + s • (B₀' * w)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
      change ‖G.val z + s * (B₀'.val z * w.val z)‖ ≤ 1
      have hB1 : ‖B₀'.val z‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm B₀'.val z).trans
          (norm_blaschkeSeqHInfty_le_one 1 ha)
      calc ‖G.val z + s * (B₀'.val z * w.val z)‖
          ≤ ‖G.val z‖ + ‖B₀'.val z‖ * ‖w.val z‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, hs, one_mul])
        _ ≤ 1 := by nlinarith [hGw z, norm_nonneg (w.val z)]
  obtain ⟨tail, htail⟩ := hBN_tail
  obtain ⟨ωPos, hωPos_le, hωPos_eq⟩ := hfwd (G + (1 : ℂ) • (B₀' * w)) (hpm_le 1 norm_one)
    ⟨tail * w, fun z ↦ by
      change (G.val z + 1 * (B₀'.val z * w.val z)) - G.val z = BN z.val * (tail.val z * w.val z)
      rw [one_mul, add_sub_cancel_left, htail z, mul_assoc]⟩
  obtain ⟨ωNeg, hωNeg_le, hωNeg_eq⟩ := hfwd (G + (-1 : ℂ) • (B₀' * w)) (hpm_le (-1) (by simp))
    ⟨-(tail * w), fun z ↦ by
      change (G.val z + (-1) * (B₀'.val z * w.val z)) - G.val z =
          BN z.val * (-(tail.val z * w.val z))
      rw [htail z]; ring⟩
  let pH := toHInftyBanachAlg (isBH_of_diff_cont hdiff.1 hcont.1)
  let qH := toHInftyBanachAlg (isBH_of_diff_cont hdiff.2.1 hcont.2.1)
  let rH := toHInftyBanachAlg (isBH_of_diff_cont hdiff.2.2.1 hcont.2.2.1)
  let sH := toHInftyBanachAlg (isBH_of_diff_cont hdiff.2.2.2 hcont.2.2.2)
  have hden_ne : ∀ (ω : HInftyBanachAlg (ball (0 : ℂ) 1)), ‖ω‖ ≤ 1 →
      ∀ z : ball (0 : ℂ) 1, RN z.val * ω.val z + SN z.val ≠ 0 := fun ω hω z h0 ↦ by
    have hlt : ‖RN z.val‖ < ‖SN z.val‖ := by
      nlinarith [hjc z.val (ball_subset_closedBall z.property), norm_nonneg
          (RN z.val), norm_nonneg (SN z.val)]
    have hle : ‖SN z.val‖ ≤ ‖RN z.val‖ := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((BoundedContinuousFunction.norm_coe_le_norm ω.val z).trans hω)
    linarith
  have hAlg_eq : (2 : ℂ) • (tail * w * (rH * ωPos + sH) * (rH * ωNeg + sH)) = ωPos - ωNeg := by
    let ψ : ℂ → ℂ := fun z ↦
      bcfZeroExtend ((2 : ℂ) • (tail * w * (rH * ωPos + sH) * (rH * ωNeg +
          sH)) - (ωPos - ωNeg)).val z
    have hBN_an : AnalyticOnNhd ℂ BN (ball (0 : ℂ) 1) := by
      rw [show BN = fun z ↦ PN z * SN z - QN z * RN z from funext fun z ↦ (hdet z).symm]
      exact ((hdiff.1.mul hdiff.2.2.2).sub (hdiff.2.1.mul hdiff.2.2.1)).analyticOnNhd isOpen_ball
    have hprod_zero : ∀ z ∈ ball (0 : ℂ) 1, BN z * ψ z = 0 := fun z hz ↦ by
      let zp : ball (0 : ℂ) 1 := ⟨z, hz⟩
      have hdP := hden_ne ωPos hωPos_le zp; have hdN := hden_ne ωNeg hωNeg_le zp
      have hsub : 2 * BN z * tail.val zp * w.val zp = BN z * (ωPos.val zp - ωNeg.val zp) /
          ((RN z * ωPos.val zp + SN z) * (RN z * ωNeg.val zp + SN z)) := by
        have h1 : (G + (1 : ℂ) • (B₀' * w)).val zp - (G + (-1 : ℂ) • (B₀' * w)).val zp =
            2 * BN z * tail.val zp * w.val zp := by
          change (G.val zp + 1 * (B₀'.val zp * w.val zp)) - (G.val zp +
              (-1) * (B₀'.val zp * w.val zp)) = _
          rw [htail zp]; ring
        rw [← h1, hωPos_eq zp, hωNeg_eq zp, div_sub_div _ _ hdP hdN]; congr 1; rw [← hdet z]; ring
      have h1 := congrArg (· * ((RN z * ωPos.val zp + SN z) * (RN z * ωNeg.val zp + SN z))) hsub
      rw [div_mul_cancel₀ _ (mul_ne_zero hdP hdN)] at h1
      dsimp only [ψ]; rw [bcfZeroExtend_of_mem _ hz]
      change BN z * (2 * (tail.val zp * w.val zp * (RN z * ωPos.val zp + SN z) *
        (RN z * ωNeg.val zp + SN z)) - (ωPos.val zp - ωNeg.val zp)) = 0
      linear_combination h1
    ext z
    have hψ0 : ψ z.val = 0 := by
      by_contra hne
      have hev : ∀ᶠ y in 𝓝 z.val, BN y = 0 := by
        filter_upwards [isOpen_ball.mem_nhds z.property,
          ((isBoundedHolomorphicOn_bcfZeroExtend _).1.continuousOn.continuousAt
            (isOpen_ball.mem_nhds z.property)).eventually_ne hne] with y hy hψy
        exact (mul_eq_zero.mp (hprod_zero y hy)).resolve_right hψy
      have h0 := hBN_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected z.property hev z₀.property
      rw [Pi.zero_apply] at h0
      exact hB_z₀ (by rw [htail z₀, h0, zero_mul])
    dsimp only [ψ] at hψ0; rw [bcfZeroExtend_of_mem _ z.property] at hψ0; exact sub_eq_zero.mp hψ0
  have hBN_H : B₀' = (pH * sH - qH * rH) * tail := by
    ext z; change B₀'.val z =
        (PN z.val * SN z.val - QN z.val * RN z.val) * tail.val z; rw [hdet z.val, htail z]
  have hpt_bound : ∀ᵐ t : UnitAddCircle ∂μT,
      ‖radialBoundaryValue w t * SN (toC t)‖ ^ 2 ≤
        4 + 2 * ((‖SN (toC t) + RN (toC t) * radialBoundaryValue ωPos t‖ ^ 2)⁻¹ +
          (‖SN (toC t) + RN (toC t) * radialBoundaryValue ωNeg t‖ ^ 2)⁻¹) := by
    filter_upwards [haar_vol ▸ hB₀'_inner.2, haar_vol ▸ fatouRadialLimitProperty tail,
      haar_vol ▸ fatouRadialLimitProperty w, haar_vol ▸ fatouRadialLimitProperty ωPos,
      haar_vol ▸ fatouRadialLimitProperty ωNeg] with
      t ⟨LB, hLB, hLB1⟩ ⟨Lt, hLt⟩ ⟨Lw, hLw⟩ ⟨LP, hLP⟩ ⟨LN, hLN⟩
    rw [hLw.radialBoundaryValue_eq, hLP.radialBoundaryValue_eq, hLN.radialBoundaryValue_eq]
    set ζ := toC t
    have hP_rad := hasRadialLimit_of_contOn (isBH_of_diff_cont hdiff.1 hcont.1) hcont.1 t
    have hQ_rad := hasRadialLimit_of_contOn (isBH_of_diff_cont hdiff.2.1 hcont.2.1) hcont.2.1 t
    have hR_rad :=
      hasRadialLimit_of_contOn (isBH_of_diff_cont hdiff.2.2.1 hcont.2.2.1) hcont.2.2.1 t
    have hS_rad :=
      hasRadialLimit_of_contOn (isBH_of_diff_cont hdiff.2.2.2 hcont.2.2.2) hcont.2.2.2 t
    have hBN_rad : HasRadialBoundaryLimitAt (pH * sH - qH * rH) t (BN ζ) := by
      have h1 := (hP_rad.mul hS_rad).add ((hQ_rad.mul hR_rad).smul (-1 : ℂ))
      rw [neg_one_smul, ← sub_eq_add_neg,
        show PN ζ * SN ζ + (-1 : ℂ) * (QN ζ * RN ζ) = BN ζ by rw [← hdet ζ]; ring] at h1
      exact h1
    have hLt_norm : ‖Lt‖ = 1 := by
      have h1 := congrArg norm ((hBN_rad.mul hLt).unique (hBN_H ▸ hLB))
      rw [norm_mul, hBN_sph ζ (toC_sph t), one_mul, hLB1] at h1; exact h1
    have hbd_eq : 2 * Lt * Lw * (RN ζ * LP + SN ζ) * (RN ζ * LN + SN ζ) = LP - LN := by
      have hL := (((hLt.mul hLw).mul ((hR_rad.mul hLP).add hS_rad)).mul
        ((hR_rad.mul hLN).add hS_rad)).smul (2 : ℂ)
      have hR := hLP.add (hLN.smul (-1 : ℂ)); rw [neg_one_smul, ← sub_eq_add_neg] at hR
      linear_combination hL.unique (hAlg_eq ▸ hR)
    have hSR := hsph ζ (toC_sph t)
    have hS_pos : 0 < ‖SN ζ‖ := by nlinarith [norm_nonneg (SN ζ), norm_nonneg (RN ζ)]
    have hS_ne : SN ζ ≠ 0 := norm_ne_zero_iff.mp hS_pos.ne'
    set bN : ℂ := RN ζ / SN ζ
    have hbN_sq : 1 - ‖bN‖ ^ 2 = (‖SN ζ‖ ^ 2)⁻¹ := by
      rw [show ‖bN‖ ^ 2 = ‖RN ζ‖ ^ 2 / ‖SN ζ‖ ^ 2 by rw [norm_div, div_pow],
        one_sub_div (sq_pos_of_pos hS_pos).ne', hSR, one_div]
    have hbN_lt : ‖bN‖ < 1 := by nlinarith [norm_nonneg bN, show 0 < (‖SN ζ‖ ^ 2)⁻¹ by positivity]
    have hLw_le : ‖Lw‖ ≤ 1 :=
      hLw.radialBoundaryValue_eq ▸ (norm_radialBoundaryValue_le_norm w t).trans hw_norm
    have hLP_le : ‖LP‖ ≤ 1 :=
      hLP.radialBoundaryValue_eq ▸ (norm_radialBoundaryValue_le_norm ωPos t).trans hωPos_le
    have hLN_le : ‖LN‖ ≤ 1 :=
      hLN.radialBoundaryValue_eq ▸ (norm_radialBoundaryValue_le_norm ωNeg t).trans hωNeg_le
    by_cases hb_half : ‖bN‖ ≤ 1 / 2
    · have hS_sq_le : ‖SN ζ‖ ^ 2 ≤ 4 := by
        have h1 : (1 / 4 : ℝ) ≤ (‖SN ζ‖ ^ 2)⁻¹ := by rw [← hbN_sq]; nlinarith [norm_nonneg bN]
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖SN ζ‖)
        rw [mul_inv_cancel₀ (sq_pos_of_pos hS_pos).ne'] at h2; linarith
      have hnn : 0 ≤ 2 * ((‖SN ζ + RN ζ * LP‖ ^ 2)⁻¹ + (‖SN ζ + RN ζ * LN‖ ^ 2)⁻¹) := by positivity
      rw [norm_mul, mul_pow]; nlinarith [norm_nonneg Lw, sq_nonneg ‖SN ζ‖]
    · push Not at hb_half
      set uP : ℂ := 1 + bN * LP; set uN : ℂ := 1 + bN * LN
      have hu_pos (L : ℂ) (hL : ‖L‖ ≤ 1) : 0 < ‖1 + bN * L‖ := by
        have h1 := (mul_le_of_le_one_right (norm_nonneg bN) hL).trans_lt hbN_lt
        have htri := norm_sub_norm_le (1 : ℂ) (-(bN * L))
        rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul] at htri; linarith
      have huP_pos : 0 < ‖uP‖ := hu_pos LP hLP_le
      have huN_pos : 0 < ‖uN‖ := hu_pos LN hLN_le
      have hdiff_le : ‖LP - LN‖ ≤ 2 * (‖uP‖ + ‖uN‖) := by
        have h2 : ‖bN‖ * ‖LP - LN‖ ≤ ‖uP‖ + ‖uN‖ := by
          rw [← norm_mul, show bN * (LP - LN) = uP - uN by dsimp only [uP, uN]; ring]
          exact norm_sub_le uP uN
        nlinarith [norm_nonneg (LP - LN)]
      have hDP : RN ζ * LP + SN ζ = SN ζ * uP := by dsimp only [uP, bN]; field_simp [hS_ne]; ring
      have hDN : RN ζ * LN + SN ζ = SN ζ * uN := by dsimp only [uN, bN]; field_simp [hS_ne]; ring
      have hnorm_eq : 2 * ‖Lw * SN ζ‖ * (‖SN ζ‖ * ‖uP‖ * ‖uN‖) = ‖LP - LN‖ := by
        have h1 := congrArg norm hbd_eq; rw [hDP, hDN] at h1
        simp only [norm_mul, Complex.norm_ofNat, hLt_norm, mul_one] at h1
        rw [norm_mul, ← h1]; ring
      have hwS_le : ‖Lw * SN ζ‖ ≤ ‖SN ζ + RN ζ * LP‖⁻¹ + ‖SN ζ + RN ζ * LN‖⁻¹ := by
        rw [show SN ζ + RN ζ * LP = SN ζ * uP by rw [add_comm, hDP],
          show SN ζ + RN ζ * LN = SN ζ * uN by rw [add_comm, hDN],
          norm_mul (SN ζ) uP, norm_mul (SN ζ) uN,
          show (‖SN ζ‖ * ‖uP‖)⁻¹ + (‖SN ζ‖ * ‖uN‖)⁻¹ = (‖uP‖ + ‖uN‖) / (‖SN ζ‖ * ‖uP‖ * ‖uN‖) by
            field_simp [hS_pos.ne', huP_pos.ne', huN_pos.ne']; ring,
          le_div_iff₀ (by positivity)]
        linarith
      set A := ‖SN ζ + RN ζ * LP‖⁻¹; set B := ‖SN ζ + RN ζ * LN‖⁻¹
      have hsq : ‖Lw * SN ζ‖ ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) hwS_le 2).trans (by nlinarith [sq_nonneg (A - B)])
      simp only [A, B, inv_pow] at hsq; linarith
  obtain ⟨hiP, hleP⟩ := integral_inv_sq_le_of_schur_omega hdiff.2.2.1 hdiff.2.2.2 hcont.2.2.1
    hcont.2.2.2 hRN_z₀ hsph hjc hωPos_le
  obtain ⟨hiN, hleN⟩ := integral_inv_sq_le_of_schur_omega hdiff.2.2.1 hdiff.2.2.2 hcont.2.2.1
    hcont.2.2.2 hRN_z₀ hsph hjc hωNeg_le
  have hLHS_int :
      Integrable (fun t : UnitAddCircle ↦ ‖radialBoundaryValue w t * SN (toC t)‖ ^ 2) μT := by
    have hS_c := hcont.2.2.2.comp_continuous cont_toC toC_cb
    obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_c.continuousOn
    refine (integrable_const (max MS 0 ^ 2)).mono'
      (((haar_vol ▸ (integrable_radialBoundaryValue w).aestronglyMeasurable).mul
        hS_c.aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _)
      ((norm_radialBoundaryValue_le_norm w t).trans hw_norm)).trans
      ((hMS t (mem_univ t)).trans (le_max_left _ _))) 2
  have hiPN : Integrable (fun t : UnitAddCircle ↦
      (‖SN (toC t) + RN (toC t) * radialBoundaryValue ωPos t‖ ^ 2)⁻¹ +
      (‖SN (toC t) + RN (toC t) * radialBoundaryValue ωNeg t‖ ^ 2)⁻¹) μT := hiP.add hiN
  have hRHS_eq : ∫ t : UnitAddCircle,
      ((4 : ℝ) + 2 * ((‖SN (toC t) + RN (toC t) * radialBoundaryValue ωPos t‖ ^ 2)⁻¹ +
        (‖SN (toC t) + RN (toC t) * radialBoundaryValue ωNeg t‖ ^ 2)⁻¹)) ∂μT =
      4 + 2 * ((∫ t : UnitAddCircle,
          (‖SN (toC t) + RN (toC t) * radialBoundaryValue ωPos t‖ ^ 2)⁻¹ ∂μT) +
        ∫ t : UnitAddCircle,
          (‖SN (toC t) + RN (toC t) * radialBoundaryValue ωNeg t‖ ^ 2)⁻¹ ∂μT) := by
    rw [integral_add (integrable_const (4 : ℝ)) (hiPN.const_mul 2), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
      integral_add hiP hiN]
  have h1 := (integral_mono_ae hLHS_int
    ((integrable_const (4 : ℝ)).add (hiPN.const_mul 2)) hpt_bound).trans_eq hRHS_eq
  have hz_ge : 1 ≤ (1 + ‖z₀.val‖) / (1 - ‖z₀.val‖) := by
    rw [one_le_div (sub_pos.mpr (mem_ball_zero_iff.mp z₀.property))]; linarith [norm_nonneg z₀.val]
  linarith

end UniformL2Bound

/-! ### Main theorem: innerness of the Schur–Nevanlinna limit family -/

private lemma hInfty_mul_weak_limit {w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {XN : ℕ → ℂ → ℂ} {X : ℂ → ℂ} {XH : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {C : ℝ}
    (hbd : ∀ N, ‖hToH2 (w * XH N)‖ ≤ C) (hX_eq : ∀ N (z : ball (0 : ℂ) 1), (XH N).val z =
        XN N z.val)
    (hlim : TendstoLocallyUniformlyOn XN X atTop (ball (0 : ℂ) 1)) :
    ∃ x : TauCeti.HardySpace, (∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z =
        bcfZeroExtend w.val z * X z) ∧
      (∀ g : L2T, Tendsto (fun N ↦ ⟪g, ((hToH2 (w * XH N) : TauCeti.HardySpace) : L2T)⟫_ℂ)
        atTop (𝓝 ⟪g, (x : L2T)⟫_ℂ)) := by
  obtain ⟨x, _, h1, h2⟩ := exists_hardySpace_weak_limit hbd (F :=
      fun z ↦ bcfZeroExtend w.val z * X z)
    fun z hz ↦ by
      have heq (N : ℕ) : (hToH2 (w * XH N)).diskFunction z = bcfZeroExtend w.val z * XN N z := by
        rw [hToH2_df _ hz, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]
        exact congrArg (w.val ⟨z, hz⟩ * ·) (hX_eq N ⟨z, hz⟩)
      simp_rw [heq]; exact tendsto_const_nhds.mul (hlim.tendsto_at hz)
  exact ⟨x, h1, h2⟩

private lemma isInnerElement_of_boundary_ratios {z₀ : ball (0 : ℂ) 1}
    {bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb_lt : ∀ z : ball (0 : ℂ) 1, ‖bH.val z‖ < 1)
    (hd_c : ∀ᵐ t ∂μT, ‖radialBoundaryValue dH t‖ = 1 ∧
      radialBoundaryValue cH t = radialBoundaryValue dH t * conj (radialBoundaryValue bH t))
    {I : HInftyBanachAlg (ball (0 : ℂ) 1)} (hI_norm : ‖I‖ ≤ 1) (lam : Circle)
    (hI_eq : ∀ z : ball (0 : ℂ) 1, I.val z =
      (dH.val z * (lam : ℂ) + cH.val z) / (bH.val z * (lam : ℂ) + 1)) :
    IsInnerElement I := by
  refine ⟨hI_norm, ?_⟩; rw [haar_vol]
  let den : HInftyBanachAlg (ball (0 : ℂ) 1) := (lam : ℂ) • bH + 1
  have hden_ne : hToH2 den ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun x : TauCeti.HardySpace ↦ x.diskFunction z₀.val) h0
    rw [hToH2_df den z₀.property, bcfZeroExtend_of_mem _ z₀.property,
        TauCeti.HardySpace.diskFunction_zero] at h1
    change (lam : ℂ) * bH.val z₀ + 1 = 0 at h1
    have h2 : ‖(lam : ℂ) * bH.val z₀‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_left h1, norm_neg, norm_one]
    rw [norm_mul, Circle.norm_coe, one_mul] at h2; linarith [hb_lt z₀]
  have hI_mul : I * den = (lam : ℂ) • dH + cH := by
    ext z
    have hdz : bH.val z * (lam : ℂ) + 1 ≠ 0 := fun h0 ↦ by
      have h1 : ‖bH.val z * (lam : ℂ)‖ = 1 := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
      rw [norm_mul, Circle.norm_coe, mul_one] at h1; linarith [hb_lt z]
    change I.val z * ((lam : ℂ) * bH.val z + 1) = (lam : ℂ) * dH.val z + cH.val z
    rw [hI_eq z, show (lam : ℂ) * bH.val z + 1 = bH.val z * (lam : ℂ) + 1 by ring,
      div_mul_cancel₀ _ hdz]; ring
  filter_upwards [haar_vol ▸ fatouRadialLimitProperty I, haar_vol ▸ fatouRadialLimitProperty bH,
    haar_vol ▸ fatouRadialLimitProperty cH, haar_vol ▸ fatouRadialLimitProperty dH, hd_c,
    TauCeti.HardySpace.ae_ne_zero hden_ne, hToH2_ae den] with
    t ⟨LI, hLI⟩ ⟨Lb, hLb⟩ ⟨Lc, hLc⟩ ⟨Ld, hLd⟩ ⟨hd1, hc⟩ hden_t hden_ae
  refine ⟨LI, hLI, ?_⟩
  rw [hLd.radialBoundaryValue_eq] at hd1
  rw [hLb.radialBoundaryValue_eq, hLc.radialBoundaryValue_eq, hLd.radialBoundaryValue_eq] at hc
  have hden_rad : HasRadialBoundaryLimitAt den t ((lam : ℂ) * Lb + 1) :=
    (hLb.smul (lam : ℂ)).add (hasRadialBoundaryLimitAt_one t)
  have hden_t_ne : (lam : ℂ) * Lb + 1 ≠ 0 := by
    rw [← hden_rad.radialBoundaryValue_eq, ← hden_ae]; exact hden_t
  have hprod_eq : LI * ((lam : ℂ) * Lb + 1) = (lam : ℂ) * Ld + Lc :=
    (hLI.mul hden_rad).unique (hI_mul ▸ ((hLd.smul (lam : ℂ)).add hLc))
  have hlam1 : (lam : ℂ) * conj (lam : ℂ) = 1 := by
    rw [mul_comm, Complex.conj_mul', Circle.norm_coe]; norm_num
  have hfact : (lam : ℂ) * Ld + Lc = Ld * (lam : ℂ) * conj ((lam : ℂ) * Lb + 1) := by
    rw [hc, map_add, map_mul, map_one]; linear_combination -Ld * conj Lb * hlam1
  rw [hfact] at hprod_eq
  have hn := congrArg norm hprod_eq
  rw [norm_mul, norm_mul, norm_mul, hd1, Circle.norm_coe, one_mul, one_mul, norm_conj] at hn
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hden_t_ne) (by simpa using hn)

/-- If a sequence of finite-level Schur–Nevanlinna transfer matrices $(P_N, Q_N, R_N, S_N)$
associated to a Blaschke sequence $a$ and data $(G, w)$ with $\|G\| + \|w\| \le 1$ converges
locally uniformly on $B(0, 1)$ to $(P, Q, R, S)$ with bounded ratios
$(a_H, b_H, c_H, d_H) = (S^{-1}, R/S, Q/S, P/S)$, then every member
$I_\lambda = (d_H \lambda + c_H) / (b_H \lambda + 1)$ ($\lambda \in \mathbb{T}$) of the limit
family is an inner element of $H^\infty_b(B(0, 1))$. -/
theorem isInnerElement_of_schurNevanlinna_limit
    {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1}
    (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    (hw_z₀ : w.val z₀ ≠ 0)
    {u₀ : Circle} {b : ℕ → ℂ → ℂ}
    (hb_sph : ∀ k, ∀ ζ ∈ sphere (0 : ℂ) 1, ‖b k ζ‖ = 1)
    (hb_lim : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun N ↦ ∏ k ∈ Finset.range N, b k z) atTop
        (𝓝 ((u₀ : ℂ) * blaschkeSeqMap 1 a z)))
    (hb_tail : ∀ N, ∃ tail : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z : ball (0 : ℂ) 1,
      (blaschkeSeqHInfty 1 ha).val z = (∏ k ∈ Finset.range N, b k z.val) * tail.val z)
    {PN QN RN SN : ℕ → ℂ → ℂ} {P Q R S : ℂ → ℂ}
    (hWN_diff : ∀ N, DifferentiableOn ℂ (PN N) (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ (QN N) (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ (RN N) (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ (SN N) (ball (0 : ℂ) 1))
    (hWN_cont : ∀ N, ContinuousOn (PN N) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (QN N) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (RN N) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (SN N) (closedBall (0 : ℂ) 1))
    (hRN_z₀ : ∀ N, RN N z₀.val = 0)
    (hWN_sph : ∀ N, ∀ ζ ∈ sphere (0 : ℂ) 1,
      ‖SN N ζ‖ ^ 2 - ‖RN N ζ‖ ^ 2 = 1 ∧
      PN N ζ = (∏ k ∈ Finset.range N, b k ζ) * conj (SN N ζ) ∧
      QN N ζ = (∏ k ∈ Finset.range N, b k ζ) * conj (RN N ζ))
    (hWN_jc : ∀ N, ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖SN N z‖ ^ 2 - ‖RN N z‖ ^ 2)
    (hWN_det : ∀ N z, PN N z * SN N z - QN N z * RN N z = ∏ k ∈ Finset.range N, b k z)
    (hWN_fwd : ∀ N (f : HInftyBanachAlg (ball (0 : ℂ) 1)), ‖f‖ ≤ 1 →
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
        ∀ z : ball (0 : ℂ) 1, f.val z - G.val z = (∏ k ∈ Finset.range N, b k z.val) * h.val z) →
      ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
        ∀ z : ball (0 : ℂ) 1,
          f.val z = (PN N z.val * ω.val z + QN N z.val) / (RN N z.val * ω.val z + SN N z.val))
    (hW_lim : TendstoLocallyUniformlyOn PN P atTop (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn QN Q atTop (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn RN R atTop (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn SN S atTop (ball (0 : ℂ) 1))
    {aH bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {I : Circle → HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hABCD : ∀ z : ball (0 : ℂ) 1, S z.val ≠ 0 ∧ aH.val z = (S z.val)⁻¹ ∧
        bH.val z = R z.val / S z.val ∧
      cH.val z = Q z.val / S z.val ∧ dH.val z = P z.val / S z.val)
    (hb_lt : ∀ z : ball (0 : ℂ) 1, ‖bH.val z‖ < 1)
    (hI_norm : ∀ lam : Circle, ‖I lam‖ ≤ 1)
    (hI_eq : ∀ (lam : Circle) (z : ball (0 : ℂ) 1),
      (I lam).val z = (dH.val z * (lam : ℂ) + cH.val z) / (bH.val z * (lam : ℂ) + 1)) :
    ∀ lam : Circle, IsInnerElement (I lam) := by
  let pH N := toHInftyBanachAlg (isBH_of_diff_cont (hWN_diff N).1 (hWN_cont N).1)
  let qH N := toHInftyBanachAlg (isBH_of_diff_cont (hWN_diff N).2.1 (hWN_cont N).2.1)
  let rH N := toHInftyBanachAlg (isBH_of_diff_cont (hWN_diff N).2.2.1 (hWN_cont N).2.2.1)
  let sH N := toHInftyBanachAlg (isBH_of_diff_cont (hWN_diff N).2.2.2 (hWN_cont N).2.2.2)
  set M₀ : ℝ := 8 * ((1 + ‖z₀.val‖) / (1 - ‖z₀.val‖))
  have hrad_mul (X : ℕ → ℂ → ℂ) (XH : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1))
      (hX : ∀ N t, HasRadialBoundaryLimitAt (XH N) t (X N (toC t))) (N : ℕ) :
      ∀ᵐ t ∂μT, radialBoundaryValue (w * XH N) t = radialBoundaryValue w t * X N (toC t) := by
    filter_upwards [haar_vol ▸ fatouRadialLimitProperty w] with t ⟨Lw, hLw⟩
    rw [hLw.radialBoundaryValue_eq, (hLw.mul (hX N t)).radialBoundaryValue_eq]
  have hp_rad N t :=
    hasRadialLimit_of_contOn (isBH_of_diff_cont (hWN_diff N).1 (hWN_cont N).1) (hWN_cont N).1 t
  have hq_rad N t :=
    hasRadialLimit_of_contOn (isBH_of_diff_cont (hWN_diff N).2.1 (hWN_cont N).2.1)
      (hWN_cont N).2.1 t
  have hr_rad N t :=
    hasRadialLimit_of_contOn (isBH_of_diff_cont (hWN_diff N).2.2.1 (hWN_cont N).2.2.1)
      (hWN_cont N).2.2.1 t
  have hs_rad N t :=
    hasRadialLimit_of_contOn (isBH_of_diff_cont (hWN_diff N).2.2.2 (hWN_cont N).2.2.2)
      (hWN_cont N).2.2.2 t
  have hnorm_le (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
      (h : ∀ᵐ t ∂μT, ‖radialBoundaryValue f t‖ ≤ ‖radialBoundaryValue g t‖) : ‖hToH2 f‖ ≤
        ‖hToH2 g‖ := by
    have hi (u : HInftyBanachAlg (ball (0 : ℂ) 1))
      : Integrable (fun t ↦ ‖radialBoundaryValue u t‖ ^ 2) μT := by
      simpa using ((Lp.memLp ((hToH2 u : TauCeti.HardySpace) : L2T)).norm.integrable_sq).congr
        ((hToH2_ae u).mono fun _ ht ↦ by dsimp only; rw [ht])
    have hsq : ‖hToH2 f‖ ^ 2 ≤ ‖hToH2 g‖ ^ 2 := by
      rw [hToH2_norm_sq, hToH2_norm_sq]
      exact integral_mono_ae (hi f) (hi g) (h.mono fun _ ht ↦ pow_le_pow_left₀ (norm_nonneg _) ht 2)
    nlinarith [norm_nonneg (hToH2 f), norm_nonneg (hToH2 g)]
  have hBN_sph (N : ℕ) (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) : ‖∏ k ∈ Finset.range N, b k ζ‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun k _ ↦ hb_sph k ζ hζ
  have hS_bd (N : ℕ) : ‖hToH2 (w * sH N)‖ ≤ √M₀ := Real.le_sqrt_of_sq_le (by
    have heq : ∫ t : UnitAddCircle, ‖radialBoundaryValue (w * sH N) t‖ ^ 2 ∂μT =
        ∫ t : UnitAddCircle, ‖radialBoundaryValue w t * SN N (toC t)‖ ^ 2 ∂μT :=
      integral_congr_ae ((hrad_mul SN sH hs_rad N).mono fun _ ht ↦ by dsimp only; rw [ht])
    rw [hToH2_norm_sq, heq]
    exact uniform_l2_bound_step ha hGw hB_z₀ (hBN_sph N) (hb_tail N) (hWN_diff N) (hWN_cont N)
      (hRN_z₀ N) (fun ζ hζ ↦ (hWN_sph N ζ hζ).1) (hWN_jc N) (hWN_det N) (hWN_fwd N))
  have hP_bd (N : ℕ) : ‖hToH2 (w * pH N)‖ ≤ √M₀ := (hnorm_le _ _ (by
    filter_upwards [hrad_mul PN pH hp_rad N, hrad_mul SN sH hs_rad N] with t hPt hSt
    rw [hPt, hSt, (hWN_sph N (toC t) (toC_sph t)).2.1, norm_mul, norm_mul, norm_mul,
      hBN_sph N _ (toC_sph t), one_mul, norm_conj])).trans (hS_bd N)
  have hR_bd (N : ℕ) : ‖hToH2 (w * rH N)‖ ≤ √M₀ := (hnorm_le _ _ (by
    filter_upwards [hrad_mul RN rH hr_rad N, hrad_mul SN sH hs_rad N] with t hRt hSt
    have hRS : ‖RN N (toC t)‖ ≤ ‖SN N (toC t)‖ := by
      nlinarith [(hWN_sph N (toC t) (toC_sph t)).1, norm_nonneg (RN N (toC t)),
        norm_nonneg (SN N (toC t))]
    rw [hRt, hSt, norm_mul,
      norm_mul]; exact mul_le_mul_of_nonneg_left hRS (norm_nonneg _))).trans (hS_bd N)
  have hQ_bd (N : ℕ) : ‖hToH2 (w * qH N)‖ ≤ √M₀ := (hnorm_le _ _ (by
    filter_upwards [hrad_mul QN qH hq_rad N, hrad_mul RN rH hr_rad N] with t hQt hRt
    rw [hQt, hRt, (hWN_sph N (toC t) (toC_sph t)).2.2, norm_mul, norm_mul, norm_mul,
      hBN_sph N _ (toC_sph t), one_mul, norm_conj])).trans (hR_bd N)
  obtain ⟨xP, hxP_df, hxP_wk⟩ := hInfty_mul_weak_limit hP_bd (fun _ _ ↦ rfl) hW_lim.1
  obtain ⟨xQ, hxQ_df, hxQ_wk⟩ := hInfty_mul_weak_limit hQ_bd (fun _ _ ↦ rfl) hW_lim.2.1
  obtain ⟨xR, hxR_df, hxR_wk⟩ := hInfty_mul_weak_limit hR_bd (fun _ _ ↦ rfl) hW_lim.2.2.1
  obtain ⟨xS, hxS_df, hxS_wk⟩ := hInfty_mul_weak_limit hS_bd (fun _ _ ↦ rfl) hW_lim.2.2.2
  let BN_H N : HInftyBanachAlg (ball (0 : ℂ) 1) := pH N * sH N - qH N * rH N
  have hBN_rad N t : HasRadialBoundaryLimitAt (BN_H N) t (∏ k ∈ Finset.range N, b k (toC t)) := by
    have h1 := ((hp_rad N t).mul (hs_rad N t)).add (((hq_rad N t).mul (hr_rad N t)).smul (-1 : ℂ))
    rw [neg_one_smul, ← sub_eq_add_neg,
      show PN N (toC t) * SN N (toC t) + (-1 : ℂ) * (QN N (toC t) * RN N (toC t)) =
        ∏ k ∈ Finset.range N, b k (toC t) by rw [← hWN_det N (toC t)]; ring] at h1; exact h1
  have hBN_norm (N : ℕ) : ‖hToH2 (BN_H N)‖ = 1 := by
    have hsq : ‖hToH2 (BN_H N)‖ ^ 2 = 1 := by
      rw [hToH2_norm_sq, show (fun t : UnitAddCircle ↦ ‖radialBoundaryValue (BN_H N) t‖ ^ 2) =
        fun _ ↦ (1 : ℝ) from funext fun t ↦ by
          rw [(hBN_rad N t).radialBoundaryValue_eq, hBN_sph N _ (toC_sph t), one_pow]]
      simp [Measure.real]
    nlinarith [norm_nonneg (hToH2 (BN_H N))]
  let B₀_rot : HInftyBanachAlg (ball (0 : ℂ) 1) := (u₀ : ℂ) • blaschkeSeqHInfty 1 ha
  have hB₀_ae1 : ∀ᵐ t ∂μT, ‖radialBoundaryValue B₀_rot t‖ = 1 := by
    filter_upwards [haar_vol ▸ (isBlaschkeElement_iff.mpr (Or.inr ⟨1, a, ha,
      rfl⟩)).isInnerElement.2]
      with t ⟨L, hL, hL1⟩
    rw [(hL.smul (u₀ : ℂ)).radialBoundaryValue_eq, norm_mul, Circle.norm_coe, one_mul, hL1]
  have hB₀_norm : ‖hToH2 B₀_rot‖ = 1 := by
    have hsq : ‖hToH2 B₀_rot‖ ^ 2 = 1 := by
      rw [hToH2_norm_sq, integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (hB₀_ae1.mono fun _ ht ↦ by
        dsimp only; rw [ht, one_pow])]
      simp [Measure.real]
    nlinarith [norm_nonneg (hToH2 B₀_rot)]
  obtain ⟨xB, _, hxB_df, hxB_wk⟩ := exists_hardySpace_weak_limit (C := 1)
    (fun N ↦ (hBN_norm N).le) (F := fun z ↦ (u₀ : ℂ) * blaschkeSeqMap 1 a z) fun z hz ↦ by
      rw [show (fun N ↦ (hToH2 (BN_H N)).diskFunction z) = fun N ↦ ∏ k ∈ Finset.range N, b k z from
        funext fun N ↦ by rw [hToH2_df _ hz, bcfZeroExtend_of_mem _ hz]; exact hWN_det N z]
      exact hb_lim z hz
  have hxB_eq : xB = hToH2 B₀_rot := by
    rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]; intro z hz
    rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), hxB_df z hz,
      hToH2_df _ hz, bcfZeroExtend_of_mem _ hz]
    change (u₀ : ℂ) * blaschkeSeqMap 1 a z - (u₀ : ℂ) * blaschkeSeqMap 1 a z = 0; ring
  have hBN_strong := strong_l2_of_weak_unit_norm hBN_norm (hxB_eq ▸ hB₀_norm) hxB_wk
  have hw_norm : ‖w‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
    change ‖w.val z‖ ≤ 1; linarith [hGw z, norm_nonneg (G.val z)]
  have hwL_le : ∀ᵐ t ∂μT, ‖hToLinf w t‖ ≤ 1 :=
    (hToLinf_ae w).mono fun t ht ↦ by
      rw [ht]; exact (norm_radialBoundaryValue_le_norm w t).trans hw_norm
  have hbL_le : ∀ᵐ t ∂μT, ‖hToLinf B₀_rot t‖ ≤ 1 := by
    filter_upwards [hToLinf_ae B₀_rot, hB₀_ae1] with t ht h1; rw [ht, h1]
  have hxB_ae : ((xB : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] hToLinf B₀_rot :=
    hxB_eq ▸ (hToH2_ae B₀_rot).trans (hToLinf_ae B₀_rot).symm
  have hid_PS : ∀ᵐ t ∂μT, conj (hToLinf w t) * (xP : L2T) t =
      hToLinf B₀_rot t * hToLinf w t * conj ((xS : L2T) t) := by
    refine pass_conj_mul_eq_to_limit hwL_le hbL_le hxB_ae hBN_strong
      (fun N ↦ by rw [Submodule.norm_coe]; exact hS_bd N) hxP_wk hxS_wk fun N ↦ ?_
    filter_upwards [hToLinf_ae w, hToH2_ae (w * pH N), hToH2_ae (BN_H N), hToH2_ae (w * sH N),
      hrad_mul PN pH hp_rad N, hrad_mul SN sH hs_rad N] with t hwt hPt hBt hSt hPm hSm
    rw [hwt, hPt, hBt, hSt, hPm, hSm, (hBN_rad N t).radialBoundaryValue_eq,
      (hWN_sph N (toC t) (toC_sph t)).2.1, map_mul]; ring
  have hid_QR : ∀ᵐ t ∂μT, conj (hToLinf w t) * (xQ : L2T) t =
      hToLinf B₀_rot t * hToLinf w t * conj ((xR : L2T) t) := by
    refine pass_conj_mul_eq_to_limit hwL_le hbL_le hxB_ae hBN_strong
      (fun N ↦ by rw [Submodule.norm_coe]; exact hR_bd N) hxQ_wk hxR_wk fun N ↦ ?_
    filter_upwards [hToLinf_ae w, hToH2_ae (w * qH N), hToH2_ae (BN_H N), hToH2_ae (w * rH N),
      hrad_mul QN qH hq_rad N, hrad_mul RN rH hr_rad N] with t hwt hQt hBt hRt hQm hRm
    rw [hwt, hQt, hBt, hRt, hQm, hRm, (hBN_rad N t).radialBoundaryValue_eq,
      (hWN_sph N (toC t) (toC_sph t)).2.2, map_mul]; ring
  have hP_mul := ae_eq_mul_of_df_mul_eq dH (x := xS) (y := xP) fun z ↦ by
    rw [hxS_df z.val z.property, hxP_df z.val z.property, bcfZeroExtend_of_mem _ z.property,
      (hABCD z).2.2.2.2]; field_simp [(hABCD z).1]
  have hQ_mul := ae_eq_mul_of_df_mul_eq cH (x := xS) (y := xQ) fun z ↦ by
    rw [hxS_df z.val z.property, hxQ_df z.val z.property, bcfZeroExtend_of_mem _ z.property,
      (hABCD z).2.2.2.1]; field_simp [(hABCD z).1]
  have hR_mul := ae_eq_mul_of_df_mul_eq bH (x := xS) (y := xR) fun z ↦ by
    rw [hxS_df z.val z.property, hxR_df z.val z.property, bcfZeroExtend_of_mem _ z.property,
      (hABCD z).2.2.1]; field_simp [(hABCD z).1]
  have hw_mul := ae_eq_mul_of_df_mul_eq aH (x := xS) (y := hToH2 w) fun z ↦ by
    rw [hxS_df z.val z.property, hToH2_df w z.property, bcfZeroExtend_of_mem _ z.property,
      (hABCD z).2.1]; field_simp [(hABCD z).1]
  have hw_ne : hToH2 w ≠ 0 := fun h0 ↦ hw_z₀ <| by
    have h1 := congrArg (fun x : TauCeti.HardySpace ↦ x.diskFunction z₀.val) h0
    rwa [hToH2_df w z₀.property, bcfZeroExtend_of_mem _ z₀.property,
        TauCeti.HardySpace.diskFunction_zero] at h1
  have hd_c : ∀ᵐ t ∂μT, ‖radialBoundaryValue dH t‖ = 1 ∧
      radialBoundaryValue cH t = radialBoundaryValue dH t * conj (radialBoundaryValue bH t) := by
    filter_upwards [hid_PS, hid_QR, hP_mul, hQ_mul, hR_mul, hw_mul, hToLinf_ae w,
      hToLinf_ae B₀_rot, hB₀_ae1, TauCeti.HardySpace.ae_ne_zero hw_ne, hToH2_ae w] with
      t hPS hQR hPm hQm hRm hwm hwt hBt hB1 hw2 hwae
    have hw0 : radialBoundaryValue w t ≠ 0 := by rwa [← hwae]
    have hxS0 : (xS : L2T) t ≠ 0 := fun h0 ↦ hw2 (by rw [hwm, h0, mul_zero])
    rw [hwt, hBt, hPm] at hPS; rw [hwt, hBt, hQm, hRm, map_mul] at hQR
    refine ⟨?_, mul_left_cancel₀ (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hw0) hxS0)
      (by linear_combination hQR - conj (radialBoundaryValue bH t) * hPS)⟩
    have hn := congrArg norm hPS; simp only [norm_mul, norm_conj, hB1, one_mul] at hn
    nlinarith [mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hxS0)]
  exact fun lam ↦ isInnerElement_of_boundary_ratios (z₀ :=
    z₀) hb_lt hd_c (hI_norm lam) lam (hI_eq lam)

end PaperLib.Complex

end
