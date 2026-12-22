module

public import PaperLib.Analysis.Quasiconformal.CurveFamily
public import PaperLib.Geometry.Complex.CRManifold.Heisenberg

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Analytic Legendrian Curves and Korányi Arc-Length Integration on `CRHeisenberg 1`

This module defines analytic Legendrian curves on `CRHeisenberg 1` ($C^1$ curves
$\gamma = (\gamma_1, \gamma_2)$ satisfying the horizontal tangency equation
$\dot{\gamma}_2 = -2\,\mathrm{Im}(\overline{\gamma_1}\,\dot{\gamma}_1)$) and proves that their
Korányi–Cygan metric variation on $[a, b]$ ($a \le b$) equals the Euclidean horizontal speed
integral $\int_a^b |\dot{\gamma}_1(s)|\,ds$, establishing rectifiability and the exact Korányi
arc-length line-integral formulas on $[0, 1]$ and along interior-regular affine subcurves on
$(a, b)$.

## Main declarations

- `CRHeisenberg.IsAnalyticLegendrianOn`: $C^1$ Legendrian curve predicate on `CRHeisenberg 1`.
- `CRHeisenberg.IsAnalyticLegendrianOn.eVariationOn_Icc`,
  `CRHeisenberg.IsAnalyticLegendrianOn.toReal_eVariationOn_Icc`: exact Korányi metric variation
  formulas on $[a, b]$.
- `CRHeisenberg.IsAnalyticLegendrianOn.isRectifiableCurve`,
  `CRHeisenberg.IsAnalyticLegendrianOn.curveELIntegral_eq`,
  `CRHeisenberg.IsAnalyticLegendrianOn.curveLIntegral_eq`: rectifiability and Korányi arc-length
  line-integral formulas on $[0, 1]$.
- `CRHeisenberg.isRectifiableCurve_affineSubcurve_of_isAnalyticLegendrianOn_Ioo`,
  `CRHeisenberg.curveELIntegral_affineSubcurve_eq_of_isAnalyticLegendrianOn_Ioo`,
  `CRHeisenberg.curveLIntegral_affineSubcurve_eq_of_isAnalyticLegendrianOn_Ioo`: interior-regular
  affine-subcurve rectifiability and line-integral formulas on $(a, b)$.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace CRHeisenberg

section LegendrianArcLength

/-- A curve `γ : ℝ → CRHeisenberg 1` is **analytic Legendrian** on `s ⊆ ℝ` if `zCoord ∘ γ` and
`vert ∘ γ` are $C^1$ on `s` and
`deriv (vert ∘ γ) t = -2 * (star (γ t).zCoord * deriv (zCoord ∘ γ) t).im` for every `t ∈ s`. -/
def IsAnalyticLegendrianOn (s : Set ℝ) (γ : ℝ → CRHeisenberg 1) : Prop :=
  ContDiffOn ℝ 1 (zCoord ∘ γ) s ∧ ContDiffOn ℝ 1 (CRHeisenberg.vert ∘ γ) s ∧
    ∀ t ∈ s, deriv (CRHeisenberg.vert ∘ γ) t = -2 * (star (γ t).zCoord * deriv (zCoord ∘ γ) t).im

/-- Definitional unfolding of `CRHeisenberg.IsAnalyticLegendrianOn`. -/
theorem isAnalyticLegendrianOn_def (s : Set ℝ) (γ : ℝ → CRHeisenberg 1) :
    IsAnalyticLegendrianOn s γ = (ContDiffOn ℝ 1 (zCoord ∘ γ) s ∧
      ContDiffOn ℝ 1 (CRHeisenberg.vert ∘ γ) s ∧
      ∀ t ∈ s, deriv (CRHeisenberg.vert ∘ γ) t =
        -2 * (star (γ t).zCoord * deriv (zCoord ∘ γ) t).im) := rfl

@[simp, grind =] theorem isAnalyticLegendrianOn_iff {s : Set ℝ} {γ : ℝ → CRHeisenberg 1} :
    IsAnalyticLegendrianOn s γ ↔ ContDiffOn ℝ 1 (zCoord ∘ γ) s ∧
      ContDiffOn ℝ 1 (CRHeisenberg.vert ∘ γ) s ∧
      ∀ t ∈ s, deriv (CRHeisenberg.vert ∘ γ) t =
        -2 * (star (γ t).zCoord * deriv (zCoord ∘ γ) t).im := Iff.rfl

/-- Restriction of `IsAnalyticLegendrianOn` to a subset `t ⊆ s`. -/
theorem IsAnalyticLegendrianOn.mono {s t : Set ℝ} {γ : ℝ → CRHeisenberg 1}
    (hγ : IsAnalyticLegendrianOn s γ) (hts : t ⊆ s) : IsAnalyticLegendrianOn t γ :=
  ⟨hγ.1.mono hts, hγ.2.1.mono hts, fun x hx ↦ hγ.2.2 x (hts hx)⟩

/-- Every curve satisfying `IsAnalyticLegendrianOn s γ` is continuous on `s`. -/
theorem IsAnalyticLegendrianOn.continuousOn {s : Set ℝ} {γ : ℝ → CRHeisenberg 1}
    (hγ : IsAnalyticLegendrianOn s γ) : ContinuousOn γ s := by
  rw [show γ = (complexProdDiffeomorph 1).symm ∘ fun t ↦ ((zCoord ∘ γ) t, (vert ∘ γ) t) from
    funext fun t ↦ (mk1_zCoord_vert (γ t)).symm]
  exact (complexProdDiffeomorph 1).symm.continuous.comp_continuousOn
    (hγ.1.continuousOn.prodMk hγ.2.1.continuousOn)

private lemma koranyiNorm_le_add_sqrt (p : CRHeisenberg 1) :
    koranyiNorm p ≤ ‖p.zCoord‖ + √|p.vert| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [koranyiNorm_eq_zCoord, Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : √|p.vert| ^ 2 = |p.vert| := Real.sq_sqrt (abs_nonneg _)
  have habs : |p.vert| ^ 2 = p.vert ^ 2 := sq_abs p.vert
  nlinarith [sq_nonneg ‖p.zCoord‖, hsq, habs,
    mul_nonneg (norm_nonneg p.zCoord) (Real.sqrt_nonneg |p.vert|),
    mul_nonneg (sq_nonneg ‖p.zCoord‖) (abs_nonneg p.vert)]

private lemma inv_mul_vert_legendrian_integral {U : Set ℝ} {γ : ℝ → CRHeisenberg 1}
    (hU : IsOpen U) (hγ : IsAnalyticLegendrianOn U γ) {u v : ℝ} (hsub : uIcc u v ⊆ U) :
    ((γ u)⁻¹ * γ v).vert =
      -2 * ∫ τ in u..v, (star ((zCoord ∘ γ) τ - (zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ).im := by
  have hcz := hγ.1.continuousOn_deriv_of_isOpen hU (le_refl 1)
  have hcv := hγ.2.1.continuousOn_deriv_of_isOpen hU (le_refl 1)
  have hd_z : ∀ τ ∈ uIcc u v, HasDerivAt (zCoord ∘ γ) (deriv (zCoord ∘ γ) τ) τ := fun τ hτ ↦
    ((hγ.1.contDiffAt (hU.mem_nhds (hsub hτ))).differentiableAt one_ne_zero).hasDerivAt
  have hd_v : ∀ τ ∈ uIcc u v,
      HasDerivAt (CRHeisenberg.vert ∘ γ) (deriv (CRHeisenberg.vert ∘ γ) τ) τ := fun τ hτ ↦
    ((hγ.2.1.contDiffAt (hU.mem_nhds (hsub hτ))).differentiableAt one_ne_zero).hasDerivAt
  have hint_z : IntervalIntegrable (deriv (zCoord ∘ γ)) volume u v :=
    (hcz.mono hsub).intervalIntegrable
  have hint_v : IntervalIntegrable (deriv (CRHeisenberg.vert ∘ γ)) volume u v :=
    (hcv.mono hsub).intervalIntegrable
  have hftc_z := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_z hint_z
  have hftc_v := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
  have hmul_eq : ((γ u)⁻¹ * γ v).vert = (CRHeisenberg.vert ∘ γ) v - (CRHeisenberg.vert ∘ γ) u +
      2 * (star ((zCoord ∘ γ) u) * ((zCoord ∘ γ) v - (zCoord ∘ γ) u)).im := by
    rw [vert_mul_eq_zCoord, inv_vert, zCoord_inv]
    simp only [Function.comp_apply, Complex.star_def, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]; ring
  let hclm : ℂ →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star ((zCoord ∘ γ) u)))
  have hconst_int : (star ((zCoord ∘ γ) u) * ((zCoord ∘ γ) v - (zCoord ∘ γ) u)).im =
      ∫ τ in u..v, (star ((zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ).im := by
    rw [← hftc_z]; exact (hclm.intervalIntegral_comp_comm hint_z).symm
  have hode_int : ∫ τ in u..v, deriv (CRHeisenberg.vert ∘ γ) τ =
      -2 * ∫ τ in u..v, (star ((zCoord ∘ γ) τ) * deriv (zCoord ∘ γ) τ).im := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ hτ ↦ hγ.2.2 τ (hsub hτ)
  have hint1 : IntervalIntegrable (fun τ ↦ (star ((zCoord ∘ γ) τ) * deriv (zCoord ∘ γ) τ).im)
      volume u v :=
    (Complex.continuous_im.comp_continuousOn
      ((continuous_star.comp_continuousOn (hγ.1.continuousOn.mono hsub)).mul
        (hcz.mono hsub))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun τ ↦ (star ((zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ).im)
      volume u v :=
    (Complex.continuous_im.comp_continuousOn
      (continuousOn_const.mul (hcz.mono hsub))).intervalIntegrable
  rw [hmul_eq, ← hftc_v, hode_int, hconst_int]
  have hsub_int := intervalIntegral.integral_sub hint1 hint2
  have him_sub : ∀ τ, (star ((zCoord ∘ γ) τ - (zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ).im =
      (star ((zCoord ∘ γ) τ) * deriv (zCoord ∘ γ) τ).im -
        (star ((zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ).im := fun τ ↦ by
    rw [star_sub, sub_mul, Complex.sub_im]
  simp_rw [him_sub]; linarith [hsub_int]

private lemma metricDerivative_eq_of_isAnalyticLegendrianOn_isOpen {U : Set ℝ}
    {γ : ℝ → CRHeisenberg 1} (hU : IsOpen U) (hγ : IsAnalyticLegendrianOn U γ) {t : ℝ}
    (ht : t ∈ U) :
    TauCeti.metricDerivative γ t = ENNReal.ofReal ‖deriv (zCoord ∘ γ) t‖ := by
  have hcz := hγ.1.continuousOn_deriv_of_isOpen hU (le_refl 1)
  have hdz : HasDerivAt (zCoord ∘ γ) (deriv (zCoord ∘ γ) t) t :=
    ((hγ.1.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU t ht
  set A := deriv (zCoord ∘ γ) t
  have hvert_lim : Tendsto (fun s ↦ |((γ t)⁻¹ * γ s).vert| / (s - t) ^ 2) (𝓝[≠] t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let B : ℝ := 2 * ‖A‖ + 1
    have hB : 0 < B := by positivity
    let ε : ℝ := min 1 (η / (4 * B))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos hη (by positivity))
    have hrem : ∀ᶠ τ in 𝓝 t, ‖(zCoord ∘ γ) τ - (zCoord ∘ γ) t - (τ - t) • A‖ ≤ ε * |τ - t| := by
      simpa [Real.norm_eq_abs] using hdz.isLittleO.bound hε
    have herr : ∀ᶠ τ in 𝓝 t, ‖deriv (zCoord ∘ γ) τ - A‖ ≤ ε :=
      (Metric.tendsto_nhds.mp (hcz.continuousAt (hU.mem_nhds ht)) ε hε).mono fun τ hτ ↦
        dist_eq_norm (deriv (zCoord ∘ γ) τ) A ▸ hτ.le
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.mp (hrem.and herr)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t (lt_min (half_pos hr) hδ₁)),
      self_mem_nhdsWithin] with s hs hst
    have hst_sq_pos : 0 < (s - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hst)
    have hτ_le_of_mem : ∀ {τ}, τ ∈ uIcc t s → |τ - t| ≤ |s - t| := fun {τ} hτ ↦ by
      rcases le_total t s with hts | hts
      · rw [uIcc_of_le hts] at hτ
        rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hts)]
        linarith [hτ.2]
      · rw [uIcc_of_ge hts] at hτ
        rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), abs_of_nonpos (sub_nonpos.mpr hts)]
        linarith [hτ.1]
    have hsub_U : uIcc t s ⊆ U := fun τ hτ ↦ hr_sub <| by
      rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
      linarith [hτ_le_of_mem hτ, min_le_left (r / 2) δ₁]
    rw [inv_mul_vert_legendrian_integral hU hγ hsub_U]
    have hbound : ∀ τ ∈ uIoc t s,
        ‖(star ((zCoord ∘ γ) τ - (zCoord ∘ γ) t) * deriv (zCoord ∘ γ) τ).im‖ ≤
          ε * B * |s - t| := fun τ hτ ↦ by
      have hτ_le : |τ - t| ≤ |s - t| := hτ_le_of_mem (uIoc_subset_uIcc hτ)
      have hτ_ball : τ ∈ Metric.ball t δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq] at hs ⊢; linarith [min_le_right (r / 2) δ₁]
      obtain ⟨hτ_rem, hτ_err⟩ := hb₁ τ hτ_ball
      set rem := (zCoord ∘ γ) τ - (zCoord ∘ γ) t - (τ - t) • A
      set err := deriv (zCoord ∘ γ) τ - A
      have him_eq : (star ((τ - t) • A + rem) * (A + err)).im =
          (star ((τ - t) • A) * err + star rem * (A + err)).im := by
        have hreal : (star ((τ - t) • A) * A).im = 0 := by
          simp [Complex.real_smul, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        rw [star_add, add_mul, mul_add, add_assoc, Complex.add_im, hreal, zero_add]
      rw [Real.norm_eq_abs, show (zCoord ∘ γ) τ - (zCoord ∘ γ) t = (τ - t) • A + rem by simp [rem],
        show deriv (zCoord ∘ γ) τ = A + err by simp [err], him_eq]
      have h1 : |τ - t| * ‖A‖ * ‖err‖ ≤ |s - t| * ‖A‖ * ε :=
        mul_le_mul (mul_le_mul_of_nonneg_right hτ_le (norm_nonneg A)) hτ_err (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      have h2 : ‖A + err‖ ≤ ‖A‖ + 1 :=
        (norm_add_le A err).trans (by linarith [min_le_left 1 (η / (4 * B))])
      have h4 : ‖rem‖ * ‖A + err‖ ≤ (ε * |s - t|) * (‖A‖ + 1) :=
        mul_le_mul (hτ_rem.trans (mul_le_mul_of_nonneg_left hτ_le hε.le)) h2 (norm_nonneg _)
          (mul_nonneg hε.le (abs_nonneg _))
      calc |(star ((τ - t) • A) * err + star rem * (A + err)).im|
        _ ≤ ‖star ((τ - t) • A) * err + star rem * (A + err)‖ := Complex.abs_im_le_norm _
        _ ≤ ‖star ((τ - t) • A) * err‖ + ‖star rem * (A + err)‖ := norm_add_le _ _
        _ = |τ - t| * ‖A‖ * ‖err‖ + ‖rem‖ * ‖A + err‖ := by
            rw [norm_mul, norm_star, norm_smul, Real.norm_eq_abs, norm_mul, norm_star]
        _ ≤ |s - t| * ‖A‖ * ε + (ε * |s - t|) * (‖A‖ + 1) := add_le_add h1 h4
        _ = ε * B * |s - t| := by dsimp [B]; ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hint_le
    have hsq_abs : |s - t| * |s - t| = (s - t) ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
    have htot : |-2 * ∫ τ in t..s,
        (star ((zCoord ∘ γ) τ - (zCoord ∘ γ) t) * deriv (zCoord ∘ γ) τ).im| ≤
        2 * ε * B * (s - t) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
      have h2i := mul_le_mul_of_nonneg_left hint_le zero_le_two
      rwa [show 2 * (ε * B * |s - t| * |s - t|) = 2 * ε * B * (|s - t| * |s - t|) by ring,
        hsq_abs] at h2i
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hst_sq_pos.le)]
    have hdiv_le := (div_le_iff₀ hst_sq_pos).mpr htot
    have hm' := mul_le_mul_of_nonneg_right (min_le_right 1 (η / (4 * B)))
      (by positivity : 0 ≤ 4 * B)
    rw [div_mul_cancel₀ _ (by positivity)] at hm'; linarith
  have hz_lim : Tendsto (fun s ↦ ‖(zCoord ∘ γ) s - (zCoord ∘ γ) t‖ / |s - t|) (𝓝[≠] t)
      (𝓝 ‖A‖) := by
    refine ((continuous_norm.tendsto A).comp hdz.tendsto_slope).congr'
      (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div]; rfl
  have hdist_lim : Tendsto (fun s ↦ dist (γ s) (γ t) / |s - t|) (𝓝[≠] t) (𝓝 ‖A‖) := by
    have hlow : ∀ᶠ s in 𝓝[≠] t, ‖(zCoord ∘ γ) s - (zCoord ∘ γ) t‖ / |s - t| ≤
        dist (γ s) (γ t) / |s - t| := Eventually.of_forall fun s ↦ by
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      rw [dist_comm, dist_def,
        show (zCoord ∘ γ) s - (zCoord ∘ γ) t = ((γ t)⁻¹ * γ s).zCoord by
          simp [sub_eq_add_neg, add_comm],
        show ‖((γ t)⁻¹ * γ s).zCoord‖ = ‖((γ t)⁻¹ * γ s).horiz‖ by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), zCoord_def]]
      exact norm_horiz_le_koranyiNorm _
    have hupp : ∀ᶠ s in 𝓝[≠] t, dist (γ s) (γ t) / |s - t| ≤
        ‖(zCoord ∘ γ) s - (zCoord ∘ γ) t‖ / |s - t| +
          √(|((γ t)⁻¹ * γ s).vert| / (s - t) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with s hst
      have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      rw [dist_comm, dist_def]
      have h1 := koranyiNorm_le_add_sqrt ((γ t)⁻¹ * γ s)
      rw [show ‖((γ t)⁻¹ * γ s).zCoord‖ = ‖(zCoord ∘ γ) s - (zCoord ∘ γ) t‖ by
        congr 1; simp [sub_eq_add_neg, add_comm]] at h1
      have hsqrt_div : √|((γ t)⁻¹ * γ s).vert| / |s - t| =
          √(|((γ t)⁻¹ * γ s).vert| / (s - t) ^ 2) := by
        rw [Real.sqrt_div (abs_nonneg _), Real.sqrt_sq_eq_abs]
      linarith [div_le_div_of_nonneg_right h1 hpos.le, add_div ‖(zCoord ∘ γ) s - (zCoord ∘ γ) t‖
        √|((γ t)⁻¹ * γ s).vert| |s - t|]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hz_lim
      (by simpa using hz_lim.add ((Real.continuous_sqrt.tendsto 0).comp hvert_lim)) hlow hupp
  refine TauCeti.metricDerivative_eq_of_tendsto ?_
  have hed : (fun s ↦ edist (γ s) (γ t) / edist s t) =ᶠ[𝓝[≠] t]
      fun s ↦ ENNReal.ofReal (dist (γ s) (γ t) / |s - t|) := by
    filter_upwards [self_mem_nhdsWithin] with s hst
    rw [edist_dist, edist_dist, Real.dist_eq,
      ENNReal.ofReal_div_of_pos (abs_pos.mpr (sub_ne_zero.mpr hst))]
  exact ((ENNReal.continuous_ofReal.tendsto ‖A‖).comp hdist_lim).congr' hed.symm

private lemma lipschitzOnWith_of_isAnalyticLegendrianOn_subinterval {U : Set ℝ}
    {γ : ℝ → CRHeisenberg 1} (hU : IsOpen U) (hγ : IsAnalyticLegendrianOn U γ) {c d : ℝ}
    (hsub : Icc c d ⊆ U) : ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc c d) := by
  have hcz := continuous_norm.comp_continuousOn
    ((hγ.1.continuousOn_deriv_of_isOpen hU (le_refl 1)).mono hsub)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcz).bddAbove
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hM'_bd : ∀ τ ∈ Icc c d, ‖deriv (zCoord ∘ γ) τ‖ ≤ M' := fun τ hτ ↦
    (hM ⟨τ, hτ, rfl⟩).trans (le_max_left M 0)
  let K : ℝ≥0 := ⟨(1 + √2) * M', by positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, Real.dist_eq, abs_sub_comm, ← Real.dist_eq]
    exact this v hv u hu (le_of_not_ge huv)
  have hsub_uv : Icc u v ⊆ Icc c d := Icc_subset_Icc hu.1 hv.2
  have hmvt : ∀ τ ∈ Icc u v, ‖(zCoord ∘ γ) τ - (zCoord ∘ γ) u‖ ≤ M' * (v - u) := fun τ hτ ↦ by
    have hsub_τ : Icc u τ ⊆ Icc u v := Icc_subset_Icc_right hτ.2
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ ((hγ.1.contDiffAt (hU.mem_nhds (hsub (hsub_uv (hsub_τ hx))))).differentiableAt
        one_ne_zero))
      (fun x hx ↦ hM'_bd x (hsub_uv (hsub_τ hx))) (convex_Icc u τ)
      (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hM'_nn)
  have hdt := inv_mul_vert_legendrian_integral hU hγ ((uIcc_of_le huv).symm ▸ hsub_uv.trans hsub)
  have hint_le : |((γ u)⁻¹ * γ v).vert| ≤ 2 * M' ^ 2 * (v - u) ^ 2 := by
    rw [hdt, abs_mul, abs_neg, abs_of_pos zero_lt_two]
    have hbd : ∀ τ ∈ uIoc u v,
        ‖(star ((zCoord ∘ γ) τ - (zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ).im‖ ≤
          M' ^ 2 * (v - u) := fun τ hτ ↦ by
      have hτ_cc : τ ∈ Icc u v := uIcc_of_le huv ▸ uIoc_subset_uIcc hτ
      calc ‖(star ((zCoord ∘ γ) τ - (zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ).im‖
        _ = |(star ((zCoord ∘ γ) τ - (zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ).im| :=
            Real.norm_eq_abs _
        _ ≤ ‖star ((zCoord ∘ γ) τ - (zCoord ∘ γ) u) * deriv (zCoord ∘ γ) τ‖ :=
            Complex.abs_im_le_norm _
        _ = ‖(zCoord ∘ γ) τ - (zCoord ∘ γ) u‖ * ‖deriv (zCoord ∘ γ) τ‖ := by
            rw [norm_mul, norm_star]
        _ ≤ (M' * (v - u)) * M' :=
            mul_le_mul (hmvt τ hτ_cc) (hM'_bd τ (hsub_uv hτ_cc)) (norm_nonneg _)
              (mul_nonneg hM'_nn (sub_nonneg.mpr huv))
        _ = M' ^ 2 * (v - u) := by ring
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hi; nlinarith
  have hsqrt_le : √|((γ u)⁻¹ * γ v).vert| ≤ √2 * M' * (v - u) := by
    refine (Real.sqrt_le_sqrt hint_le).trans ?_
    rw [show 2 * M' ^ 2 * (v - u) ^ 2 = 2 * (M' * (v - u)) ^ 2 by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq (mul_nonneg hM'_nn (sub_nonneg.mpr huv)), mul_assoc]
  have hz_uv : ‖((γ u)⁻¹ * γ v).zCoord‖ ≤ M' * (v - u) := by
    rw [show ((γ u)⁻¹ * γ v).zCoord = (zCoord ∘ γ) v - (zCoord ∘ γ) u by
      simp [sub_eq_add_neg, add_comm]]
    exact hmvt v (right_mem_Icc.mpr huv)
  rw [dist_def, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
  calc koranyiNorm ((γ u)⁻¹ * γ v)
    _ ≤ ‖((γ u)⁻¹ * γ v).zCoord‖ + √|((γ u)⁻¹ * γ v).vert| := koranyiNorm_le_add_sqrt _
    _ ≤ M' * (v - u) + √2 * M' * (v - u) := add_le_add hz_uv hsqrt_le
    _ = ((1 + √2) * M') * (v - u) := by ring

private lemma absolutelyContinuousOnInterval_of_isAnalyticLegendrianOn_Ioo {a b : ℝ}
    {γ : ℝ → CRHeisenberg 1} (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hleg : IsAnalyticLegendrianOn (Ioo a b) γ)
    (hlen : (∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖) < ⊤) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hfin : (∫⁻ r in uIoc a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) r‖) ≠ ⊤ := by
    rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hlen.ne
  refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral hfin fun s hs u hu ↦ ?_
  rw [uIcc_of_le hab.le] at hs hu
  wlog hsu : s ≤ u generalizing s u
  · rw [edist_comm, uIoc_comm]; exact this u hu s hs (le_of_not_ge hsu)
  rcases hsu.eq_or_lt with rfl | hsu'
  · simp
  · rw [uIoc_of_le hsu]
    let c : ℕ → ℝ := fun k ↦ s + (u - s) / ((k : ℝ) + 3)
    let d : ℕ → ℝ := fun k ↦ u - (u - s) / ((k : ℝ) + 3)
    have hcd_mem : ∀ k : ℕ, c k ≤ d k ∧ Icc (c k) (d k) ⊆ Ioo a b ∧ Ioc (c k) (d k) ⊆ Ioc s u :=
      fun k ↦ by
        have hkpos : 0 < (k : ℝ) + 3 := by positivity
        have hpos : 0 < (u - s) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hsu') hkpos
        have hlt_half : 2 * ((u - s) / ((k : ℝ) + 3)) < u - s := by
          rw [mul_div_assoc', div_lt_iff₀ hkpos]
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith [sub_pos.mpr hsu']
        refine ⟨by dsimp [c, d]; linarith, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · dsimp [c, d] at hx; exact ⟨by linarith [hs.1, hx.1], by linarith [hu.2, hx.2]⟩
        · dsimp [c, d] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hed_k : ∀ k : ℕ, edist (γ (c k)) (γ (d k)) ≤
        ∫⁻ τ in Ioc s u, ENNReal.ofReal ‖deriv (zCoord ∘ γ) τ‖ := fun k ↦ by
      obtain ⟨hcd, hsub_Ioo, hsub_Ioc⟩ := hcd_mem k
      obtain ⟨K, hK⟩ :=
        lipschitzOnWith_of_isAnalyticLegendrianOn_subinterval isOpen_Ioo hleg hsub_Ioo
      have hac : AbsolutelyContinuousOnInterval γ (c k) (d k) :=
        ((uIcc_of_le hcd).symm ▸ hK).absolutelyContinuousOnInterval
      have hed := hac.edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc
      rw [uIoc_of_le hcd] at hed
      exact hed.trans ((setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
        metricDerivative_eq_of_isAnalyticLegendrianOn_isOpen isOpen_Ioo hleg
          (hsub_Ioo ⟨hτ.1.le, hτ.2⟩)).le.trans (lintegral_mono_set hsub_Ioc))
    have hlim_div : Tendsto (fun k : ℕ ↦ (u - s) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hc_tend : Tendsto c atTop (𝓝[Icc a b] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa [c] using tendsto_const_nhds.add hlim_div,
        Eventually.of_forall fun k ↦ Ioo_subset_Icc_self
          ((hcd_mem k).2.1 (left_mem_Icc.mpr (hcd_mem k).1))⟩
    have hd_tend : Tendsto d atTop (𝓝[Icc a b] u) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa [d] using tendsto_const_nhds.sub hlim_div,
        Eventually.of_forall fun k ↦ Ioo_subset_Icc_self
          ((hcd_mem k).2.1 (right_mem_Icc.mpr (hcd_mem k).1))⟩
    exact le_of_tendsto'
      (((hcont s hs).tendsto.comp hc_tend).edist ((hcont u hu).tendsto.comp hd_tend)) hed_k

private lemma eVariationOn_Icc_eq_of_isAnalyticLegendrianOn_Ioo {a b : ℝ}
    {γ : ℝ → CRHeisenberg 1} (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hleg : IsAnalyticLegendrianOn (Ioo a b) γ)
    (hlen : (∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖) < ⊤) :
    eVariationOn γ (Icc a b) = ∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖ := by
  have hac := absolutelyContinuousOnInterval_of_isAnalyticLegendrianOn_Ioo hab hcont hleg hlen
  have hev := hac.eVariationOn_eq_lintegral_metricDerivative
  rw [uIcc_of_le hab.le, uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hev
  exact hev.trans (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    metricDerivative_eq_of_isAnalyticLegendrianOn_isOpen isOpen_Ioo hleg ht)

private lemma integrableOn_norm_deriv_of_isAnalyticLegendrianOn_Icc {a b : ℝ}
    {γ : ℝ → CRHeisenberg 1} (hab : a < b) (hγ : IsAnalyticLegendrianOn (Icc a b) γ) :
    IntegrableOn (fun s ↦ ‖deriv (zCoord ∘ γ) s‖) (Icc a b) := by
  have hdw_int : IntegrableOn (fun s ↦ ‖derivWithin (zCoord ∘ γ) (Icc a b) s‖) (Icc a b) :=
    (continuous_norm.comp_continuousOn
      (hγ.1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (le_refl 1))).integrableOn_Icc
  refine hdw_int.congr_fun_ae ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun s hs ↦ by rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

/-- **Korányi metric variation of a $C^1$ Legendrian curve** on $[a, b]$ ($a \le b$):
`eVariationOn γ (Icc a b) = ENNReal.ofReal (∫ s in a..b, ‖deriv (zCoord ∘ γ) s‖)`. -/
theorem IsAnalyticLegendrianOn.eVariationOn_Icc {a b : ℝ} {γ : ℝ → CRHeisenberg 1}
    (hab : a ≤ b) (hγ : IsAnalyticLegendrianOn (Icc a b) γ) :
    eVariationOn γ (Icc a b) = ENNReal.ofReal (∫ s in a..b, ‖deriv (zCoord ∘ γ) s‖) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp [Icc_self]
  · have hd_int := integrableOn_norm_deriv_of_isAnalyticLegendrianOn_Icc hab' hγ
    have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun s ↦ ‖deriv (zCoord ∘ γ) s‖ :=
      ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ norm_nonneg _
    have hl_eq : ∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖ =
        ENNReal.ofReal (∫ s in a..b, ‖deriv (zCoord ∘ γ) s‖) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
        ← ofReal_integral_eq_lintegral_ofReal hd_int hnn,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab'.le]
    rw [eVariationOn_Icc_eq_of_isAnalyticLegendrianOn_Ioo hab' hγ.continuousOn
      (hγ.mono Ioo_subset_Icc_self) (hl_eq ▸ ENNReal.ofReal_lt_top), hl_eq]

/-- Real-valued Korányi metric variation `(eVariationOn γ (Icc a b)).toReal` along a $C^1$
Legendrian curve on $[a, b]$ ($a \le b$). -/
theorem IsAnalyticLegendrianOn.toReal_eVariationOn_Icc {a b : ℝ} {γ : ℝ → CRHeisenberg 1}
    (hab : a ≤ b) (hγ : IsAnalyticLegendrianOn (Icc a b) γ) :
    (eVariationOn γ (Icc a b)).toReal = ∫ s in a..b, ‖deriv (zCoord ∘ γ) s‖ := by
  rw [hγ.eVariationOn_Icc hab, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)]

private lemma variationOnFromTo_eq_integral_of_isAnalyticLegendrianOn_Ioo {a b : ℝ}
    {γ : ℝ → CRHeisenberg 1} (hcont : ContinuousOn γ (Icc a b))
    (hleg : IsAnalyticLegendrianOn (Ioo a b) γ)
    (hlen : (∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖) < ⊤) :
    EqOn (variationOnFromTo γ (Icc a b) a)
      (fun u ↦ ∫ τ in a..u, ‖deriv (zCoord ∘ γ) τ‖) (Icc a b) := fun u hu ↦ by
  have hv_cont : ContinuousOn (fun t ↦ ‖deriv (zCoord ∘ γ) t‖) (Ioo a b) :=
    continuous_norm.comp_continuousOn (hleg.1.continuousOn_deriv_of_isOpen isOpen_Ioo (le_refl 1))
  have hv_int_Ioo : IntegrableOn (fun t ↦ ‖deriv (zCoord ∘ γ) t‖) (Ioo a b) :=
    ⟨hv_cont.aestronglyMeasurable measurableSet_Ioo, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (norm_nonneg _)] using hlen⟩
  rw [variationOnFromTo.eq_of_le _ _ hu.1,
    inter_eq_self_of_subset_right (Icc_subset_Icc_right hu.2)]
  rcases hu.1.eq_or_lt with rfl | hau
  · simp [Icc_self]
  · have hsub_oo : Ioo a u ⊆ Ioo a b := Ioo_subset_Ioo_right hu.2
    have hlen_u : (∫⁻ τ in Ioo a u, ENNReal.ofReal ‖deriv (zCoord ∘ γ) τ‖) < ⊤ :=
      (lintegral_mono_set hsub_oo).trans_lt hlen
    have hnn_u : 0 ≤ᵐ[volume.restrict (Ioo a u)] fun t ↦ ‖deriv (zCoord ∘ γ) t‖ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ norm_nonneg _
    rw [eVariationOn_Icc_eq_of_isAnalyticLegendrianOn_Ioo hau
      (hcont.mono (Icc_subset_Icc_right hu.2)) (hleg.mono hsub_oo) hlen_u,
      ← ofReal_integral_eq_lintegral_ofReal (hv_int_Ioo.mono_set hsub_oo) hnn_u,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hau.le]

private lemma lintegral_naturalParameterization_of_variation_eq_integral {X : Type*}
    [MetricSpace X] {a b : ℝ} {γ : ℝ → X} {v : ℝ → ℝ} (hab : a ≤ b)
    (hbv : BoundedVariationOn γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b))
    (hs_ac : AbsolutelyContinuousOnInterval (variationOnFromTo γ (Icc a b) a) a b)
    (hv_nn : ∀ t ∈ Ioo a b, 0 ≤ v t) (hv_iint : IntervalIntegrable v volume a b)
    (hs_eq : EqOn (variationOnFromTo γ (Icc a b) a) (fun u ↦ ∫ τ in a..u, v τ) (Icc a b))
    (ρ : X → ℝ≥0∞) :
    ∫⁻ r in Icc (0 : ℝ) (eVariationOn γ (Icc a b)).toReal,
        ρ (naturalParameterization γ (Icc a b) a r) =
      ∫⁻ t in Ioo a b, ρ (γ t) * ENNReal.ofReal (v t) := by
  let s := variationOnFromTo γ (Icc a b) a
  let L := (eVariationOn γ (Icc a b)).toReal
  have hmono := variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn (left_mem_Icc.mpr hab)
  have hnull : volume {t ∈ Ioo a b | ¬ HasDerivAt s (v t) t} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hv_iint.ae_hasDerivAt_integral] with t ht ⟨hm, hn⟩
    exact hn ((ht (uIcc_of_le hab ▸ ⟨hm.1.le, hm.2.le⟩) a left_mem_uIcc).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hm.1 hm.2) hs_eq))
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let D : Set ℝ := Ioo a b \ N
  have hD_meas : MeasurableSet D := measurableSet_Ioo.diff hN_meas
  have hD_sub : D ⊆ Icc a b := sdiff_subset.trans Ioo_subset_Icc_self
  have hD_ae_oo : (D : Set ℝ) =ᵐ[volume] Ioo a b :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hN_zero)
  have hD_ae : (D : Set ℝ) =ᵐ[volume] Icc a b := hD_ae_oo.trans Ioo_ae_eq_Icc
  have hD_has : ∀ t ∈ D, HasDerivAt s (v t) t := fun t ht ↦
    not_not.mp fun h ↦ ht.2 (hN_sub ⟨ht.1, h⟩)
  have hD_diff : ∀ t ∈ D, HasDerivWithinAt s (deriv s t) D t := fun t ht ↦
    (hD_has t ht).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hD_eq : ∀ t ∈ D, deriv s t = v t := fun t ht ↦ (hD_has t ht).deriv
  have hs_ftc : ∫ t in a..b, deriv s t = L := by
    simpa [s, L, variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ hab] using
      hs_ac.integral_deriv_eq_sub
  have hs_int : IntegrableOn (deriv s) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hs_ac.intervalIntegrable_deriv
  have hs_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv s := by
    rw [← Measure.restrict_congr_set hD_ae, EventuallyLE, ae_restrict_iff' hD_meas]
    exact .of_forall fun t ht ↦ (hD_eq t ht).symm ▸ hv_nn t ht.1
  have hvol_D : volume (s '' D) = ENNReal.ofReal L := by
    rw [← lintegral_deriv_eq_volume_image_of_monotoneOn hD_meas hD_diff (hmono.mono hD_sub),
      Measure.restrict_congr_set hD_ae, ← ofReal_integral_eq_lintegral_ofReal hs_int hs_nn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hs_ftc]
  have himg_sub : s '' D ⊆ Icc 0 L :=
    (image_mono hD_sub).trans (hbv.image_variationOnFromTo_Icc hcont hab).le
  have himg_ae : (s '' D : Set ℝ) =ᵐ[volume] Icc 0 L :=
    ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ hx.2 (himg_sub hx.1)) measure_empty, by
      rw [measure_sdiff himg_sub (hD_meas.image_of_monotoneOn (hmono.mono hD_sub)).nullMeasurableSet
        (hvol_D ▸ ENNReal.ofReal_ne_top), Real.volume_Icc, sub_zero, hvol_D, tsub_self]⟩
  rw [← Measure.restrict_congr_set himg_ae,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hD_meas hD_diff (hmono.mono hD_sub),
    ← Measure.restrict_congr_set hD_ae_oo]
  exact setLIntegral_congr_fun hD_meas fun t ht ↦ by
    rw [hD_eq t ht, hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hab) (hD_sub ht), mul_comm]

private lemma lintegral_naturalParameterization_of_isAnalyticLegendrianOn_Ioo {a b : ℝ}
    {γ : ℝ → CRHeisenberg 1} (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hleg : IsAnalyticLegendrianOn (Ioo a b) γ)
    (hlen : (∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖) < ⊤)
    (ρ : CRHeisenberg 1 → ℝ≥0∞) :
    ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc a b)).toReal,
        ρ (naturalParameterization γ (Icc a b) a s) =
      ∫⁻ t in Ioo a b, ρ (γ t) * ENNReal.ofReal ‖deriv (zCoord ∘ γ) t‖ := by
  have hac := absolutelyContinuousOnInterval_of_isAnalyticLegendrianOn_Ioo hab hcont hleg hlen
  have hv_cont : ContinuousOn (fun t ↦ ‖deriv (zCoord ∘ γ) t‖) (Ioo a b) :=
    continuous_norm.comp_continuousOn (hleg.1.continuousOn_deriv_of_isOpen isOpen_Ioo (le_refl 1))
  have hv_iint : IntervalIntegrable (fun t ↦ ‖deriv (zCoord ∘ γ) t‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp
        ⟨hv_cont.aestronglyMeasurable measurableSet_Ioo, by
          simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (norm_nonneg _)] using hlen⟩
  have hbv : BoundedVariationOn γ (Icc a b) := by
    rw [← uIcc_of_le hab.le]; exact hac.boundedVariationOn'
  have hs_ac : AbsolutelyContinuousOnInterval (variationOnFromTo γ (Icc a b) a) a b := by
    rw [← uIcc_of_le hab.le]; exact hac.absolutelyContinuousOnInterval_variationOnFromTo
  exact lintegral_naturalParameterization_of_variation_eq_integral hab.le hbv hcont hs_ac
    (fun _ _ ↦ norm_nonneg _) hv_iint
    (variationOnFromTo_eq_integral_of_isAnalyticLegendrianOn_Ioo hcont hleg hlen) ρ

/-- Every $C^1$ Legendrian curve on $[0, 1]$ is rectifiable with respect to the Korányi metric. -/
theorem IsAnalyticLegendrianOn.isRectifiableCurve {γ : ℝ → CRHeisenberg 1}
    (hγ : IsAnalyticLegendrianOn (Icc 0 1) γ) : Metric.IsRectifiableCurve γ := by
  rw [Metric.isRectifiableCurve_iff]
  exact ⟨hγ.continuousOn, by rw [BoundedVariationOn, hγ.eVariationOn_Icc zero_le_one]; simp⟩

/-- **Korányi arc-length line-integral formula** (`curveELIntegral`) on $[0, 1]$. -/
theorem IsAnalyticLegendrianOn.curveELIntegral_eq {γ : ℝ → CRHeisenberg 1}
    (hγ : IsAnalyticLegendrianOn (Icc 0 1) γ) (ρ : CRHeisenberg 1 → ℝ≥0∞) :
    MeasureTheory.curveELIntegral ρ γ =
      ∫⁻ t in Icc (0 : ℝ) 1, ρ (γ t) * ENNReal.ofReal ‖deriv (zCoord ∘ γ) t‖ := by
  have hd_int := integrableOn_norm_deriv_of_isAnalyticLegendrianOn_Icc zero_lt_one hγ
  have hlen : (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖) < ⊤ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (norm_nonneg _)] using hd_int.2
  rw [hγ.isRectifiableCurve.curveELIntegral_eq,
    lintegral_naturalParameterization_of_isAnalyticLegendrianOn_Ioo zero_lt_one hγ.continuousOn
      (hγ.mono Ioo_subset_Icc_self) hlen ρ, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- **Korányi arc-length line-integral formula** (`curveLIntegral`) on $[0, 1]$. -/
theorem IsAnalyticLegendrianOn.curveLIntegral_eq {γ : ℝ → CRHeisenberg 1}
    (hγ : IsAnalyticLegendrianOn (Icc 0 1) γ) (ρ : CRHeisenberg 1 → ℝ) :
    MeasureTheory.curveLIntegral ρ γ =
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (ρ (γ t)) * ENNReal.ofReal ‖deriv (zCoord ∘ γ) t‖ :=
  hγ.curveELIntegral_eq (fun x ↦ ENNReal.ofReal (ρ x))

/-- Interior-regularity Korányi rectifiability of `Metric.affineSubcurve γ a b` ($a < b$). -/
theorem isRectifiableCurve_affineSubcurve_of_isAnalyticLegendrianOn_Ioo {a b : ℝ}
    {γ : ℝ → CRHeisenberg 1} (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hleg : IsAnalyticLegendrianOn (Ioo a b) γ)
    (hlen : (∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖) < ⊤) :
    Metric.IsRectifiableCurve (Metric.affineSubcurve γ a b) := by
  rw [Metric.isRectifiableCurve_iff]
  refine ⟨hcont.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
      ((convex_Icc a b).mapsTo_lineMap (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)), ?_⟩
  rw [BoundedVariationOn, Metric.eVariationOn_affineSubcurve_eq, uIcc_of_le hab.le,
    eVariationOn_Icc_eq_of_isAnalyticLegendrianOn_Ioo hab hcont hleg hlen]; exact hlen.ne

/-- Interior-regularity Korányi `curveELIntegral` formula on $(a, b)$ ($a < b$). -/
theorem curveELIntegral_affineSubcurve_eq_of_isAnalyticLegendrianOn_Ioo {a b : ℝ}
    {γ : ℝ → CRHeisenberg 1} (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hleg : IsAnalyticLegendrianOn (Ioo a b) γ)
    (hlen : (∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖) < ⊤)
    (ρ : CRHeisenberg 1 → ℝ≥0∞) :
    MeasureTheory.curveELIntegral ρ (Metric.affineSubcurve γ a b) =
      ∫⁻ s in Ioo a b, ρ (γ s) * ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖ := by
  have hbv : BoundedVariationOn γ (Icc a b) := by
    rw [BoundedVariationOn, eVariationOn_Icc_eq_of_isAnalyticLegendrianOn_Ioo hab hcont hleg hlen]
    exact hlen.ne
  change MeasureTheory.curveELIntegral ρ (γ ∘ AffineMap.lineMap (k := ℝ) a b) = _
  rw [MeasureTheory.curveELIntegral_comp_of_monotoneOn hbv hcont
    (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
    (fun _ _ _ _ _ ↦ by simp only [AffineMap.lineMap_apply_ring']; nlinarith) (by simp) (by simp)]
  exact lintegral_naturalParameterization_of_isAnalyticLegendrianOn_Ioo hab hcont hleg hlen ρ

/-- Interior-regularity Korányi `curveLIntegral` formula on $(a, b)$ ($a < b$). -/
theorem curveLIntegral_affineSubcurve_eq_of_isAnalyticLegendrianOn_Ioo {a b : ℝ}
    {γ : ℝ → CRHeisenberg 1} (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hleg : IsAnalyticLegendrianOn (Ioo a b) γ)
    (hlen : (∫⁻ s in Ioo a b, ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖) < ⊤)
    (ρ : CRHeisenberg 1 → ℝ) :
    MeasureTheory.curveLIntegral ρ (Metric.affineSubcurve γ a b) =
      ∫⁻ s in Ioo a b, ENNReal.ofReal (ρ (γ s)) * ENNReal.ofReal ‖deriv (zCoord ∘ γ) s‖ :=
  curveELIntegral_affineSubcurve_eq_of_isAnalyticLegendrianOn_Ioo hab hcont hleg hlen
    (fun x ↦ ENNReal.ofReal (ρ x))

end LegendrianArcLength

end CRHeisenberg
