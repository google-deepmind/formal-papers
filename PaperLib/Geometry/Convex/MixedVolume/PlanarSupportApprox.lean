module

public import PaperLib.Geometry.Convex.MixedVolume.PlanarSmoothSupport

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Smooth Approximation of Planar Convex Bodies

This module proves Hausdorff-metric approximation of any planar convex body containing the origin
by `C²_+` smooth support bodies constructed via `ConvexBody.ofPlanarSupportFun`, under standard
Lean axioms.

## Main declarations

- `ConvexBody.exists_tendsto_ofPlanarSupportFun`: every `K : ConvexBody (EuclideanSpace ℝ (Fin 2))`
  with `0 ∈ K` is the Hausdorff limit of a sequence of smooth support bodies
  `ofPlanarSupportFun h_m ...` obtained by periodic convolution with a normalized cosine-power
  mollifier kernel plus `(m + 1)⁻¹`.

## References

* Daoji Huang, June Huh, Daniel Soskin, Botong Wang, *Bounded ratios for Lorentzian matrices*,
  arXiv:2510.25030 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace ConvexBody

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private lemma dist_le_of_forall_abs_innerSupportFun_planarDir_sub_le {K L : ConvexBody E₂}
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ θ : ℝ, |K.innerSupportFun (planarDir θ) - L.innerSupportFun (planarDir θ)| ≤ ε) :
    dist K L ≤ ε := by
  rw [← isometry_radstromEmbedding.dist_eq, BoundedContinuousFunction.dist_le hε]
  rintro ⟨f, hf⟩
  rw [Real.dist_eq, radstromEmbedding_apply, radstromEmbedding_apply]
  by_cases hf0 : f = 0
  · subst hf0
    dsimp only
    rw [supportFun_zero_right, supportFun_zero_right, sub_self, abs_zero]
    exact hε
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    let v : E₂ := (InnerProductSpace.toDual ℝ E₂).symm f
    have hv : ‖v‖ = ‖f‖ := (InnerProductSpace.toDual ℝ E₂).symm.norm_map f
    obtain ⟨θ, hθ⟩ := exists_planarDir_of_norm_eq_one (u := ‖v‖⁻¹ • v) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hv ▸ hfn.le)),
        inv_mul_cancel₀ (hv ▸ hfn.ne')])
    have hf_eq : f = ‖v‖ • InnerProductSpace.toDual ℝ E₂ (planarDir θ) := by
      rw [hθ, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ (hv ▸ hfn.ne'), one_smul]
    change |K.supportFun f - L.supportFun f| ≤ ε
    rw [hf_eq, K.supportFun_smul_of_nonneg _ (norm_nonneg v),
      L.supportFun_smul_of_nonneg _ (norm_nonneg v),
      ← K.innerSupportFun_eq_supportFun_toDual, ← L.innerSupportFun_eq_supportFun_toDual,
      ← mul_sub, abs_mul, abs_norm]
    calc ‖v‖ * |K.innerSupportFun (planarDir θ) - L.innerSupportFun (planarDir θ)|
        ≤ 1 * ε := mul_le_mul (hv ▸ hf1) (h θ) (abs_nonneg _) zero_le_one
      _ = ε := one_mul ε

private lemma hasDerivAt_integral_periodic_kernel {u k k' : ℝ → ℝ} (hu : Continuous u)
    (hk : Continuous k) (hk' : Continuous k') (hkd : ∀ t, HasDerivAt k (k' t) t) (θ₀ : ℝ) :
    HasDerivAt (fun θ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), u s * k (θ - s))
      (∫ s in (0 : ℝ)..(2 * Real.pi), u s * k' (θ₀ - s)) θ₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have heq : (fun θ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), u s * k (θ - s)) =
      fun θ ↦ ∫ s, u s * k (θ - s) ∂μ := funext fun θ ↦ intervalIntegral.integral_of_le h2pi
  have hval : ∫ s in (0 : ℝ)..(2 * Real.pi), u s * k' (θ₀ - s) =
      ∫ s, u s * k' (θ₀ - s) ∂μ := intervalIntegral.integral_of_le h2pi
  rw [heq, hval]
  let B : Set (ℝ × ℝ) := Set.Icc (θ₀ - 1) (θ₀ + 1) ×ˢ Set.Icc 0 (2 * Real.pi)
  have hB_ne : B.Nonempty := ⟨(θ₀, 0), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, h2pi⟩⟩⟩
  have hcont_d : Continuous (fun p : ℝ × ℝ ↦ u p.2 * k' (p.1 - p.2)) :=
    (hu.comp continuous_snd).mul (hk'.comp (continuous_fst.sub continuous_snd))
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hB_ne
    hcont_d.norm.continuousOn
  let C : ℝ := ‖u p₀.2 * k' (p₀.1 - p₀.2)‖
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun s ↦ u s * k (θ - s)) μ :=
    Filter.Eventually.of_forall fun θ ↦
      (hu.mul (hk.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (fun s ↦ u s * k (θ₀ - s)) μ :=
    (hu.mul (hk.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (fun s ↦ u s * k' (θ₀ - s)) μ :=
    (hu.mul (hk'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂μ, ∀ θ ∈ Metric.ball θ₀ 1, ‖u s * k' (θ - s)‖ ≤ C := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs θ hθ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
    have hmem : (θ, s) ∈ B := ⟨⟨by linarith, by linarith⟩, Set.Ioc_subset_Icc_self hs⟩
    exact hp₀ hmem
  have hb_int : Integrable (fun _ : ℝ ↦ C) μ :=
    (continuous_const : Continuous fun _ : ℝ ↦ C).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have h_diff : ∀ᵐ s ∂μ, ∀ θ ∈ Metric.ball θ₀ 1,
      HasDerivAt (fun x ↦ u s * k (x - s)) (u s * k' (θ - s)) θ :=
    Filter.Eventually.of_forall fun s θ _ ↦
      ((hkd (θ - s)).comp θ ((hasDerivAt_id θ).sub_const s)).const_mul (u s) |>.congr_deriv
        (by simp)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hb_int h_diff).2

private def fejerKernel (m : ℕ) (t : ℝ) : ℝ := ((1 + Real.cos t) / 2) ^ m

private lemma fejerKernel_nonneg (m : ℕ) (t : ℝ) : 0 ≤ fejerKernel m t :=
  pow_nonneg (div_nonneg (by linarith [Real.neg_one_le_cos t]) (by norm_num)) m

private lemma contDiff_fejerKernel (m : ℕ) : ContDiff ℝ 2 (fejerKernel m) :=
  ((contDiff_const.add Real.contDiff_cos).div_const 2).pow m

private lemma fejerKernel_integral_pos (m : ℕ) :
    0 < ∫ t in (-Real.pi)..Real.pi, fejerKernel m t := by
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    (contDiff_fejerKernel m).continuous.continuousOn (fun t _ ↦ fejerKernel_nonneg m t)
    ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  simp [fejerKernel]

private def normKernel (m : ℕ) (t : ℝ) : ℝ :=
  (∫ s in (-Real.pi)..Real.pi, fejerKernel m s)⁻¹ * fejerKernel m t

private lemma normKernel_nonneg (m : ℕ) (t : ℝ) : 0 ≤ normKernel m t :=
  mul_nonneg (inv_nonneg.mpr (fejerKernel_integral_pos m).le) (fejerKernel_nonneg m t)

private lemma normKernel_periodic (m : ℕ) (t : ℝ) :
    normKernel m (t + 2 * Real.pi) = normKernel m t := by
  simp only [normKernel, fejerKernel, Real.cos_add_two_pi]

private lemma normKernel_neg (m : ℕ) (t : ℝ) : normKernel m (-t) = normKernel m t := by
  simp only [normKernel, fejerKernel, Real.cos_neg]

private lemma contDiff_normKernel (m : ℕ) : ContDiff ℝ 2 (normKernel m) :=
  contDiff_const.mul (contDiff_fejerKernel m)

private lemma integral_normKernel_neg_pi_pi (m : ℕ) :
    ∫ t in (-Real.pi)..Real.pi, normKernel m t = 1 := by
  rw [show (normKernel m) = fun t ↦ (∫ s in (-Real.pi)..Real.pi, fejerKernel m s)⁻¹ *
      fejerKernel m t from rfl,
    intervalIntegral.integral_const_mul, inv_mul_cancel₀ (fejerKernel_integral_pos m).ne']

private def smoothConv (K : ConvexBody E₂) (m : ℕ) (θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(2 * Real.pi), K.innerSupportFun (planarDir s) * normKernel m (θ - s)

private lemma smoothConv_periodic (K : ConvexBody E₂) (m : ℕ) (θ : ℝ) :
    smoothConv K m (θ + 2 * Real.pi) = smoothConv K m θ := by
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show θ + 2 * Real.pi - s = (θ - s) + 2 * Real.pi by ring, normKernel_periodic]

private lemma smoothConv_contDiff (K : ConvexBody E₂) (m : ℕ) : ContDiff ℝ 2 (smoothConv K m) := by
  let u : ℝ → ℝ := fun s ↦ K.innerSupportFun (planarDir s)
  have hu : Continuous u := (continuous_innerSupportFun_planar K).comp continuous_planarDir
  have hk2 : ContDiff ℝ 2 (normKernel m) := contDiff_normKernel m
  have hd1k : Differentiable ℝ (normKernel m) := hk2.differentiable (by norm_num)
  have hc1k : ContDiff ℝ 1 (deriv (normKernel m)) := hk2.deriv' (n := 1)
  have hd2k : Differentiable ℝ (deriv (normKernel m)) := hc1k.differentiable (by norm_num)
  have hc2k : Continuous (deriv (deriv (normKernel m))) := hc1k.continuous_deriv le_rfl
  let g' : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), u s * deriv (normKernel m) (θ - s)
  let g'' : ℝ → ℝ :=
    fun θ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), u s * deriv (deriv (normKernel m)) (θ - s)
  have hg1 : ∀ θ, HasDerivAt (smoothConv K m) (g' θ) θ := fun θ ↦
    hasDerivAt_integral_periodic_kernel hu hk2.continuous hc1k.continuous
      (fun t ↦ (hd1k t).hasDerivAt) θ
  have hg2 : ∀ θ, HasDerivAt g' (g'' θ) θ := fun θ ↦
    hasDerivAt_integral_periodic_kernel hu hc1k.continuous hc2k (fun t ↦ (hd2k t).hasDerivAt) θ
  have hg1_eq : deriv (smoothConv K m) = g' := funext fun θ ↦ (hg1 θ).deriv
  have hg2_eq : deriv g' = g'' := funext fun θ ↦ (hg2 θ).deriv
  have hcg2 : Continuous g'' :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hu.comp continuous_snd).mul (hc2k.comp (continuous_fst.sub continuous_snd))) 0 _
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun θ ↦ (hg1 θ).differentiableAt, by simp, ?_⟩
  rw [hg1_eq, contDiff_one_iff_deriv]
  exact ⟨fun θ ↦ (hg2 θ).differentiableAt, hg2_eq ▸ hcg2⟩

private lemma smoothConv_eq_centered (K : ConvexBody E₂) (m : ℕ) (θ : ℝ) :
    smoothConv K m θ =
      ∫ t in (-Real.pi)..Real.pi, K.innerSupportFun (planarDir (θ + t)) * normKernel m t := by
  let u : ℝ → ℝ := fun s ↦ K.innerSupportFun (planarDir s)
  have h1 : ∫ t in (-Real.pi)..Real.pi, u (θ + t) * normKernel m t =
      ∫ t in (-Real.pi)..Real.pi, u (θ - t) * normKernel m t := by
    have h := intervalIntegral.integral_comp_neg
      (fun t ↦ u (θ - t) * normKernel m t) (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg, sub_neg_eq_add, normKernel_neg] at h
    exact h
  have h2 : ∫ t in (-Real.pi)..Real.pi, u (θ - t) * normKernel m t =
      ∫ s in (θ - Real.pi)..(θ + Real.pi), u s * normKernel m (θ - s) := by
    have h := intervalIntegral.integral_comp_sub_left (fun s ↦ u s * normKernel m (θ - s)) θ
      (a := -Real.pi) (b := Real.pi)
    simp only [sub_neg_eq_add, sub_sub_cancel] at h
    exact h
  have hp : Function.Periodic (fun s ↦ u s * normKernel m (θ - s)) (2 * Real.pi) := fun s ↦ by
    have hpu : u (s + 2 * Real.pi) = u s := by simp only [u, planarDir_add_two_pi]
    have hpk : normKernel m (θ - (s + 2 * Real.pi)) = normKernel m (θ - s) := by
      have hp0 : Function.Periodic (normKernel m) (2 * Real.pi) := normKernel_periodic m
      have h := hp0.int_mul (-1) (θ - s)
      rw [show (θ - s) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) = θ - (s + 2 * Real.pi) by ring] at h
      exact h
    dsimp only; rw [hpu, hpk]
  have h3 := hp.intervalIntegral_add_eq (θ - Real.pi) 0
  rw [show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring, zero_add] at h3
  rw [h1, h2, h3]; rfl

private lemma innerSupportFun_planarDir_cos_ineq {K : ConvexBody E₂} (h0 : (0 : E₂) ∈ K) (θ δ : ℝ) :
    2 * Real.cos δ * K.innerSupportFun (planarDir θ) ≤
      K.innerSupportFun (planarDir (θ + δ)) + K.innerSupportFun (planarDir (θ - δ)) := by
  have hu0 : ∀ α : ℝ, 0 ≤ K.innerSupportFun (planarDir α) := fun α ↦ by
    simpa using K.inner_le_innerSupportFun (planarDir α) h0
  rcases le_total 0 (Real.cos δ) with hcos | hcos
  · have hvec : planarDir (θ + δ) + planarDir (θ - δ) = (2 * Real.cos δ) • planarDir θ := by
      ext i
      fin_cases i
      · simp [Real.cos_add, Real.cos_sub]; ring
      · simp [Real.sin_add, Real.sin_sub]; ring
    have hadd : K.innerSupportFun (planarDir (θ + δ) + planarDir (θ - δ)) ≤
        K.innerSupportFun (planarDir (θ + δ)) + K.innerSupportFun (planarDir (θ - δ)) := by
      simp only [innerSupportFun_eq_supportFun_toDual, map_add]
      exact K.supportFun_add_le _ _
    rw [hvec, K.innerSupportFun_smul_of_nonneg _ (by linarith)] at hadd
    exact hadd
  · nlinarith [hu0 θ, hu0 (θ + δ), hu0 (θ - δ)]

private lemma smoothConv_add_deriv2_nonneg {K : ConvexBody E₂} (h0 : (0 : E₂) ∈ K) (m : ℕ)
    (θ : ℝ) : 0 ≤ smoothConv K m θ + deriv (deriv (smoothConv K m)) θ := by
  let g := smoothConv K m
  have hc2 : ContDiff ℝ 2 g := smoothConv_contDiff K m
  have hd1 : Differentiable ℝ g := hc2.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv g) := hc2.deriv' (n := 1)
  have hd2 : Differentiable ℝ (deriv g) := hc1.differentiable (by norm_num)
  let Φ : ℝ → ℝ := fun δ ↦ g (θ + δ) + g (θ - δ) - 2 * Real.cos δ * g θ
  let Φ' : ℝ → ℝ := fun δ ↦ deriv g (θ + δ) - deriv g (θ - δ) + 2 * Real.sin δ * g θ
  have hΦ0 : Φ 0 = 0 := by simp [Φ]; ring
  have hΦ_nonneg : ∀ δ : ℝ, 0 ≤ Φ δ := fun δ ↦ by
    let u : ℝ → ℝ := fun s ↦ K.innerSupportFun (planarDir s)
    have hu_cont : Continuous u := (continuous_innerSupportFun_planar K).comp continuous_planarDir
    have hk_cont : Continuous (normKernel m) := (contDiff_normKernel m).continuous
    have hi : ∀ α : ℝ, IntervalIntegrable (fun t ↦ u (α + t) * normKernel m t) volume
        (-Real.pi) Real.pi := fun α ↦
      ((hu_cont.comp (continuous_const.add continuous_id)).mul hk_cont).intervalIntegrable _ _
    have hΦ_int : Φ δ = ∫ t in (-Real.pi)..Real.pi,
        (u (θ + t + δ) + u (θ + t - δ) - 2 * Real.cos δ * u (θ + t)) * normKernel m t := by
      simp only [Φ, g, smoothConv_eq_centered]
      rw [← intervalIntegral.integral_const_mul (2 * Real.cos δ),
        ← intervalIntegral.integral_add (hi (θ + δ)) (hi (θ - δ)),
        ← intervalIntegral.integral_sub ((hi (θ + δ)).add (hi (θ - δ)))
          ((hi θ).const_mul (2 * Real.cos δ))]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change (u (θ + δ + t) * normKernel m t + u (θ - δ + t) * normKernel m t -
        2 * Real.cos δ * (u (θ + t) * normKernel m t)) = _
      rw [show θ + δ + t = θ + t + δ by ring, show θ - δ + t = θ + t - δ by ring]
      ring
    rw [hΦ_int]
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ ↦
      mul_nonneg (sub_nonneg.mpr (innerSupportFun_planarDir_cos_ineq h0 (θ + t) δ))
        (normKernel_nonneg m t)
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (Φ' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ g (θ + t)) (deriv g (θ + x)) x :=
      ((hd1 (θ + x)).hasDerivAt.comp x ((hasDerivAt_id x).const_add θ)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t ↦ g (θ - t)) (-deriv g (θ - x)) x :=
      ((hd1 (θ - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub θ)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t ↦ 2 * Real.cos t * g θ) (-2 * Real.sin x * g θ) x :=
      (((Real.hasDerivAt_cos x).const_mul 2).mul_const (g θ)).congr_deriv (by ring)
    exact ((h1.add h2).sub h3).congr_deriv (by dsimp [Φ']; ring)
  have ht_sum : Tendsto (fun c : ℝ ↦ Φ' c / c) (𝓝[>] 0)
      (𝓝 (2 * (g θ + deriv (deriv g) θ))) := by
    have hdg : HasDerivAt (deriv g) (deriv (deriv g) θ) θ := (hd2 θ).hasDerivAt
    have hcomp1 : Tendsto (fun c : ℝ ↦ θ + c) (𝓝[>] 0) (𝓝[Ioi θ] θ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_const.add continuous_id).tendsto' 0 θ (add_zero θ)).mono_left
            nhdsWithin_le_nhds,
         by filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c); simp [hc]⟩
    have hcomp2 : Tendsto (fun c : ℝ ↦ θ - c) (𝓝[>] 0) (𝓝[Iio θ] θ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_const.sub continuous_id).tendsto' 0 θ (sub_zero θ)).mono_left
            nhdsWithin_le_nhds,
         by filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c); simp [hc]⟩
    have ht1 : Tendsto (fun c : ℝ ↦ (deriv g (θ + c) - deriv g θ) / c) (𝓝[>] 0)
        (𝓝 (deriv (deriv g) θ)) := by
      have hd := hdg.hasDerivWithinAt (s := Ioi θ)
      rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ)] at hd
      have hs : (fun c : ℝ ↦ slope (deriv g) θ (θ + c)) =
          fun c ↦ (deriv g (θ + c) - deriv g θ) / c := by ext c; simp [slope_def_field]
      simpa [Function.comp_def, hs] using hd.comp hcomp1
    have ht2 : Tendsto (fun c : ℝ ↦ (deriv g (θ - c) - deriv g θ) / c) (𝓝[>] 0)
        (𝓝 (-deriv (deriv g) θ)) := by
      have hd := hdg.hasDerivWithinAt (s := Iio θ)
      rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ)] at hd
      have hs : (fun c : ℝ ↦ -slope (deriv g) θ (θ - c)) =
          fun c ↦ (deriv g (θ - c) - deriv g θ) / c := by
        ext c; simp [slope_def_field, div_neg]
      simpa [Function.comp_def, hs] using (hd.comp hcomp2).neg
    have hts : Tendsto (fun c : ℝ ↦ Real.sin c / c) (𝓝[>] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_sin 0).hasDerivWithinAt (s := Ioi 0)
      rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ)), Real.cos_zero] at hd
      have hs : slope Real.sin 0 = fun c ↦ Real.sin c / c := by ext c; simp [slope_def_field]
      rwa [hs] at hd
    have hcomb := ((ht1.sub ht2).add (hts.const_mul (2 * g θ)))
    have hlim : deriv (deriv g) θ - -deriv (deriv g) θ + 2 * g θ * 1 =
        2 * (g θ + deriv (deriv g) θ) := by ring
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    dsimp [Φ']; field_simp [hc.ne']; ring
  by_contra hneg
  push Not at hneg
  have hev : ∀ᶠ c in 𝓝[>] 0, Φ' c / c < 0 := ht_sum (Iio_mem_nhds (by linarith))
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope Φ Φ' hδ0
    (fun x _ ↦ (hΦ_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hΦ_deriv x)
    (fun x ↦ x * x) (fun x ↦ 2 * x) (continuous_id.mul continuous_id).continuousOn
    (fun x _ ↦ ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv (by ring))
  have hpos_c : 0 ≤ Φ' c / c := by
    have h1 : 0 ≤ δ * δ * Φ' c := by
      have hsq : δ * δ * Φ' c = Φ δ * (2 * c) := by simpa [hΦ0] using hcmvt
      rw [hsq]; exact mul_nonneg (hΦ_nonneg δ) (by linarith [hc.1])
    exact div_nonneg (nonneg_of_mul_nonneg_right h1 (mul_pos hδ0 hδ0)) hc.1.le
  linarith [show Φ' c / c < 0 from hδ hc]

private def smoothSupportFun (K : ConvexBody E₂) (m : ℕ) (θ : ℝ) : ℝ :=
  smoothConv K m θ + ((m : ℝ) + 1)⁻¹

private lemma smoothSupportFun_periodic (K : ConvexBody E₂) (m : ℕ) (θ : ℝ) :
    smoothSupportFun K m (θ + 2 * Real.pi) = smoothSupportFun K m θ := by
  simp [smoothSupportFun, smoothConv_periodic]

private lemma smoothSupportFun_contDiff (K : ConvexBody E₂) (m : ℕ) :
    ContDiff ℝ 2 (smoothSupportFun K m) :=
  (smoothConv_contDiff K m).add contDiff_const

private lemma smoothSupportFun_pos {K : ConvexBody E₂} (h0 : (0 : E₂) ∈ K) (m : ℕ) (θ : ℝ) :
    0 < smoothSupportFun K m θ := by
  have hconv0 : 0 ≤ smoothConv K m θ := intervalIntegral.integral_nonneg (by positivity) fun s _ ↦
    mul_nonneg (by simpa using K.inner_le_innerSupportFun (planarDir s) h0)
      (normKernel_nonneg m (θ - s))
  dsimp [smoothSupportFun]; positivity

private lemma smoothSupportFun_curv {K : ConvexBody E₂} (h0 : (0 : E₂) ∈ K) (m : ℕ) (θ : ℝ) :
    0 < smoothSupportFun K m θ + deriv (deriv (smoothSupportFun K m)) θ := by
  have hd1 : deriv (smoothSupportFun K m) = deriv (smoothConv K m) := by
    ext x; exact deriv_add_const _
  rw [hd1]
  have h1 := smoothConv_add_deriv2_nonneg h0 m θ
  dsimp [smoothSupportFun]
  linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]

private lemma smoothSupportFun_tendsto (K : ConvexBody E₂) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ θ : ℝ,
      |smoothSupportFun K m θ - K.innerSupportFun (planarDir θ)| ≤ ε := by
  intro ε hε
  let u : ℝ → ℝ := fun s ↦ K.innerSupportFun (planarDir s)
  have hu_cont : Continuous u := (continuous_innerSupportFun_planar K).comp continuous_planarDir
  let M : ℝ := sSup ((‖·‖) '' (K : Set E₂))
  have hM0 : 0 ≤ M := K.sSup_norm_image_nonneg
  have hu_bdd : ∀ α : ℝ, |u α| ≤ M := fun α ↦ by
    have h := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E₂ (planarDir α)) 0
    rw [supportFun_zero_right, sub_zero, sub_zero, LinearIsometryEquiv.norm_map,
      norm_planarDir, mul_one] at h
    simpa [u, innerSupportFun_eq_supportFun_toDual] using h
  have hu_lip : ∀ α β : ℝ, |u α - u β| ≤ (2 * M + 1) * |α - β| := fun α β ↦ by
    have h1 := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E₂ (planarDir α))
      (InnerProductSpace.toDual ℝ E₂ (planarDir β))
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← innerSupportFun_eq_supportFun_toDual,
      ← innerSupportFun_eq_supportFun_toDual] at h1
    have hsq : ‖planarDir α - planarDir β‖ ^ 2 =
        |Real.cos α - Real.cos β| ^ 2 + |Real.sin α - Real.sin β| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hsum : ‖planarDir α - planarDir β‖ ≤
        |Real.cos α - Real.cos β| + |Real.sin α - Real.sin β| := by
      nlinarith [norm_nonneg (planarDir α - planarDir β),
        abs_nonneg (Real.cos α - Real.cos β), abs_nonneg (Real.sin α - Real.sin β)]
    have hnorm : ‖planarDir α - planarDir β‖ ≤ 2 * |α - β| := by
      linarith [Real.abs_cos_sub_cos_le α β, Real.abs_sin_sub_sin_le α β]
    calc |u α - u β| ≤ M * ‖planarDir α - planarDir β‖ := h1
      _ ≤ M * (2 * |α - β|) := mul_le_mul_of_nonneg_left hnorm hM0
      _ ≤ (2 * M + 1) * |α - β| := by nlinarith [abs_nonneg (α - β)]
  let δ : ℝ := min (Real.pi / 2) (ε / (4 * (2 * M + 1)))
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
  have hδpi : δ < Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  let η : ℝ := δ / 2
  have hη0 : 0 < η := half_pos hδ0
  have hηδ : η < δ := half_lt_self hδ0
  let r : ℝ := (1 + Real.cos δ) / (1 + Real.cos η)
  have hcos_lt : Real.cos δ < Real.cos η :=
    Real.strictAntiOn_cos ⟨hη0.le, hηδ.le.trans hδpi.le⟩ ⟨hδ0.le, hδpi.le⟩ hηδ
  have hcos_pos : 0 < 1 + Real.cos δ := by
    have h := Real.strictAntiOn_cos ⟨hδ0.le, hδpi.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hδpi
    rw [Real.cos_pi] at h; linarith
  have hr0 : 0 ≤ r := div_nonneg hcos_pos.le (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht_tail : Tendsto (fun m : ℕ ↦ (2 * M + 1) * ((Real.pi / η) * r ^ m)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (Real.pi / η)).const_mul
      (2 * M + 1)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht_tail (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
  refine ⟨max N₁ N₂, fun m hm θ ↦ ?_⟩
  have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : N₂ ≤ m := le_trans (le_max_right _ _) hm
  have hk_cont : Continuous (normKernel m) := (contDiff_normKernel m).continuous
  have hlow : (2 * η) * fejerKernel m η ≤ ∫ t in (-Real.pi)..Real.pi, fejerKernel m t := by
    have h1 : (2 * η) * fejerKernel m η ≤ ∫ t in (-η)..η, fejerKernel m t := by
      calc (2 * η) * fejerKernel m η
          = ∫ _ in (-η)..η, fejerKernel m η := by rw [intervalIntegral.integral_const]; ring
        _ ≤ ∫ t in (-η)..η, fejerKernel m t :=
          intervalIntegral.integral_mono_on (by linarith) continuousOn_const.intervalIntegrable
            ((contDiff_fejerKernel m).continuous.intervalIntegrable _ _) fun t ht ↦ by
              have hle : Real.cos η ≤ Real.cos t := by
                rw [← Real.cos_abs t]
                exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith)
                  (abs_le.mpr ⟨ht.1, ht.2⟩)
              exact pow_le_pow_left₀ (div_nonneg (by linarith) (by norm_num))
                (div_le_div_of_nonneg_right (by linarith) (by norm_num)) m
    have h2 : ∫ t in (-η)..η, fejerKernel m t ≤ ∫ t in (-Real.pi)..Real.pi, fejerKernel m t :=
      intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) (by linarith)
        (by linarith) (Filter.Eventually.of_forall fun t ↦ fejerKernel_nonneg m t)
        ((contDiff_fejerKernel m).continuous.intervalIntegrable _ _)
    exact h1.trans h2
  have htail_piece : ∫ t in δ..Real.pi, normKernel m t ≤ (Real.pi / (2 * η)) * r ^ m := by
    have hle : ∫ t in δ..Real.pi, fejerKernel m t ≤ Real.pi * fejerKernel m δ := by
      calc ∫ t in δ..Real.pi, fejerKernel m t
          ≤ ∫ _ in δ..Real.pi, fejerKernel m δ :=
            intervalIntegral.integral_mono_on hδpi.le
              ((contDiff_fejerKernel m).continuous.intervalIntegrable _ _)
              continuousOn_const.intervalIntegrable fun t ht ↦ by
                have hcos : Real.cos t ≤ Real.cos δ :=
                  Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le ht.2 ht.1
                exact pow_le_pow_left₀ (div_nonneg (by linarith [Real.neg_one_le_cos t])
                  (by norm_num)) (div_le_div_of_nonneg_right (by linarith) (by norm_num)) m
        _ = (Real.pi - δ) * fejerKernel m δ := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ Real.pi * fejerKernel m δ :=
            mul_le_mul_of_nonneg_right (by linarith) (fejerKernel_nonneg m δ)
    have hpow : (fejerKernel m η)⁻¹ * fejerKernel m δ = r ^ m := by
      dsimp [fejerKernel, r]; rw [← inv_pow, ← mul_pow]; congr 1; field_simp
    have hfk_pos : 0 < fejerKernel m η := by
      dsimp [fejerKernel]; exact pow_pos (div_pos (by linarith) (by norm_num)) m
    calc ∫ t in δ..Real.pi, normKernel m t
        = (∫ s in (-Real.pi)..Real.pi, fejerKernel m s)⁻¹ *
            ∫ t in δ..Real.pi, fejerKernel m t := by
          simp only [normKernel, intervalIntegral.integral_const_mul]
      _ ≤ ((2 * η) * fejerKernel m η)⁻¹ * (Real.pi * fejerKernel m δ) :=
          mul_le_mul ((inv_le_inv₀ (fejerKernel_integral_pos m)
            (mul_pos (by positivity) hfk_pos)).mpr hlow)
            hle (intervalIntegral.integral_nonneg hδpi.le fun t _ ↦ fejerKernel_nonneg m t)
            (by positivity)
      _ = (Real.pi / (2 * η)) * r ^ m := by rw [← hpow, mul_inv]; ring
  have hneg_piece : ∫ t in (-Real.pi)..(-δ), normKernel m t = ∫ t in δ..Real.pi, normKernel m t :=
    by simpa only [normKernel_neg] using
      (intervalIntegral.integral_comp_neg (normKernel m) (a := δ) (b := Real.pi)).symm
  have huθ : u θ = ∫ t in (-Real.pi)..Real.pi, u θ * normKernel m t := by
    rw [intervalIntegral.integral_const_mul, integral_normKernel_neg_pi_pi, mul_one]
  have hdiff_conv : |smoothConv K m θ - u θ| ≤
      ∫ t in (-Real.pi)..Real.pi, |u (θ + t) - u θ| * normKernel m t := by
    have hi1 : IntervalIntegrable (fun t ↦ u (θ + t) * normKernel m t) volume (-Real.pi) Real.pi :=
      ((hu_cont.comp (continuous_const.add continuous_id)).mul hk_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t ↦ u θ * normKernel m t) volume (-Real.pi) Real.pi :=
      (hk_cont.const_mul (u θ)).intervalIntegrable _ _
    have h1 : smoothConv K m θ - u θ =
        ∫ t in (-Real.pi)..Real.pi, (u (θ + t) - u θ) * normKernel m t := by
      have hsub : smoothConv K m θ - u θ =
        (∫ t in (-Real.pi)..Real.pi, u (θ + t) * normKernel m t) -
          ∫ t in (-Real.pi)..Real.pi, u θ * normKernel m t := by
        rw [smoothConv_eq_centered, ← huθ]
      rw [hsub, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [h1, ← Real.norm_eq_abs]
    calc ‖∫ t in (-Real.pi)..Real.pi, (u (θ + t) - u θ) * normKernel m t‖
        ≤ ∫ t in (-Real.pi)..Real.pi, ‖(u (θ + t) - u θ) * normKernel m t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
      _ = ∫ t in (-Real.pi)..Real.pi, |u (θ + t) - u θ| * normKernel m t :=
          intervalIntegral.integral_congr fun t _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (normKernel_nonneg m t)]
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun t ↦ |u (θ + t) - u θ| * normKernel m t) volume a b := fun a b ↦
    ((((hu_cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs).mul
      hk_cont).intervalIntegrable a b
  have hsplit : ∫ t in (-Real.pi)..Real.pi, |u (θ + t) - u θ| * normKernel m t =
      (∫ t in (-Real.pi)..(-δ), |u (θ + t) - u θ| * normKernel m t) +
        (∫ t in (-δ)..δ, |u (θ + t) - u θ| * normKernel m t) +
        (∫ t in δ..Real.pi, |u (θ + t) - u θ| * normKernel m t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hint (-Real.pi) (-δ)).trans (hint (-δ) δ)) (hint δ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) (-δ)) (hint (-δ) δ)]
  have hmid : ∫ t in (-δ)..δ, |u (θ + t) - u θ| * normKernel m t ≤ ε / 4 := by
    have hle1 : ∫ t in (-δ)..δ, |u (θ + t) - u θ| * normKernel m t ≤
        (ε / 4) * ∫ t in (-δ)..δ, normKernel m t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hint (-δ) δ)
        ((hk_cont.const_mul (ε / 4)).intervalIntegrable _ _) fun t ht ↦
        mul_le_mul_of_nonneg_right ?_ (normKernel_nonneg m t)
      have hlip := hu_lip (θ + t) θ; rw [add_sub_cancel_left] at hlip
      calc |u (θ + t) - u θ| ≤ (2 * M + 1) * |t| := hlip
        _ ≤ (2 * M + 1) * δ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨ht.1, ht.2⟩) (by positivity)
        _ ≤ (2 * M + 1) * (ε / (4 * (2 * M + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / 4 := by field_simp
    have hle2 : ∫ t in (-δ)..δ, normKernel m t ≤ 1 := by
      rw [← integral_normKernel_neg_pi_pi m]
      exact intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) (by linarith)
        (by linarith) (Filter.Eventually.of_forall (normKernel_nonneg m))
        (hk_cont.intervalIntegrable _ _)
    nlinarith
  have houter : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, |u (θ + t) - u θ| * normKernel m t ≤
      (2 * M + 1) * ∫ t in a..b, normKernel m t := fun a b hab ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hint a b)
      ((hk_cont.const_mul (2 * M + 1)).intervalIntegrable a b) fun t _ ↦
      mul_le_mul_of_nonneg_right ?_ (normKernel_nonneg m t)
    calc |u (θ + t) - u θ| ≤ |u (θ + t)| + |u θ| := abs_sub _ _
      _ ≤ M + M := add_le_add (hu_bdd _) (hu_bdd _)
      _ ≤ 2 * M + 1 := by linarith
  have hm_tail : (2 * M + 1) * ((Real.pi / η) * r ^ m) < ε / 4 := by
    have h0 := hN₁ m hm1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
  have houter1 := (houter δ Real.pi hδpi.le).trans
    (mul_le_mul_of_nonneg_left htail_piece (by positivity))
  have houter2 := (houter (-Real.pi) (-δ) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (hneg_piece ▸ htail_piece) (by positivity))
  have hm_inv : ((m : ℝ) + 1)⁻¹ < ε / 4 := by
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by gcongr
    linarith [show ((m : ℝ) + 1)⁻¹ = 1 / ((m : ℝ) + 1) by ring]
  have htri : |smoothSupportFun K m θ - u θ| ≤ |smoothConv K m θ - u θ| + ((m : ℝ) + 1)⁻¹ := by
    calc |smoothSupportFun K m θ - u θ|
        = |(smoothConv K m θ - u θ) + ((m : ℝ) + 1)⁻¹| := by
          dsimp [smoothSupportFun]; ring_nf
      _ ≤ |smoothConv K m θ - u θ| + |((m : ℝ) + 1)⁻¹| := abs_add_le _ _
      _ = |smoothConv K m θ - u θ| + ((m : ℝ) + 1)⁻¹ := by
          rw [abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)]
  have h2_eq : (2 * M + 1) * (Real.pi / (2 * η) * r ^ m) +
      (2 * M + 1) * (Real.pi / (2 * η) * r ^ m) = (2 * M + 1) * ((Real.pi / η) * r ^ m) := by
    ring
  linarith

/-- Every planar convex body `K` containing the origin is the Hausdorff limit of `C²_+` smooth
support bodies `ofPlanarSupportFun h_m ...`. -/
theorem exists_tendsto_ofPlanarSupportFun (K : ConvexBody E₂) (h0 : (0 : E₂) ∈ K) :
    ∃ Kseq : ℕ → ConvexBody E₂,
      (∀ m, ∃ h hper hc2 hpos hcurv, Kseq m = ofPlanarSupportFun h hper hc2 hpos hcurv) ∧
      Tendsto Kseq atTop (𝓝 K) := by
  let Kseq : ℕ → ConvexBody E₂ := fun m ↦
    ofPlanarSupportFun (smoothSupportFun K m) (smoothSupportFun_periodic K m)
      (smoothSupportFun_contDiff K m) (smoothSupportFun_pos h0 m) (smoothSupportFun_curv h0 m)
  refine ⟨Kseq, fun m ↦ ⟨_, _, _, _, _, rfl⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := smoothSupportFun_tendsto K (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hdist : dist (Kseq m) K ≤ ε / 2 :=
    dist_le_of_forall_abs_innerSupportFun_planarDir_sub_le (half_pos hε).le fun θ ↦ by
      rw [innerSupportFun_ofPlanarSupportFun_planarDir]
      exact hN m hm θ
  linarith

end ConvexBody
