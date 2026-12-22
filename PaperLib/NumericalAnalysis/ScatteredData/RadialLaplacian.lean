module

public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Regularity, Exact Laplacian Formulas, Analyticity, and Decay of Radial Profiles

This module develops the general calculus and Laplacian theory for radial functions
`x ↦ φ ‖x‖` and shifted-scaled radial profiles `P ↦ φ (ε * ‖P - A‖)` on real inner product spaces
`E`, without finite-dimensionality assumptions wherever they are not required by `Δ`.

## Main declarations

* `ContDiffOn.derivWithin_eq_zero_of_tendsto_add_div`,
  `ContDiffOn.tendsto_deriv_div_self_of_contDiffOn`,
  `ContDiffOn.eq_two_mul_derivWithin_derivWithin_of_tendsto_add_div`: 1D radial-profile derivative
  and L'Hôpital-type limit identities at the origin `r = 0`.
* `ContDiffOn.contDiff_comp_norm`, `ContDiffOn.contDiff_comp_mul_norm_sub`: global `C^2` regularity
  of `x ↦ φ ‖x‖` and `P ↦ φ (ε * ‖P - A‖)` on arbitrary real inner product spaces when
  `derivWithin φ (Ici 0) 0 = 0`.
* `ContDiffOn.laplacian_comp_norm_zero`,
  `ContDiffOn.laplacian_comp_mul_norm_sub_self`,
  `ContDiffOn.laplacian_comp_mul_norm_sub_self_of_tendsto_add_div`,
  `ContDiffOn.laplacian_comp_mul_norm_sub_ne`, `ContDiffOn.laplacian_comp_mul_norm_sub_comm`:
  exact radial Laplacian formulas (at and off the center) and center-evaluation symmetry on
  finite-dimensional real inner product spaces.
* `AnalyticAt.sqrt_of_pos`, `AnalyticAt.norm_of_ne_zero`, `AnalyticOnNhd.comp_mul_norm_sub`,
  `AnalyticOnNhd.laplacian_comp_mul_norm_sub`: off-center real-analyticity of `P ↦ φ (ε * ‖P - A‖)`
  and its Laplacian on `{A}ᶜ`.
* `ContDiffOn.tendsto_deriv_div_self_atTop_of_tendsto_add_div`,
  `ContDiffOn.tendsto_comp_mul_norm_sub_cocompact`,
  `ContDiffOn.tendsto_laplacian_comp_mul_norm_sub_cocompact`: decay at infinity along
  `Filter.cocompact E`.

## References

* Alvise Sommariva, Marco Vianello, *Unisolvence of unsymmetric random Kansa collocation by
  Gaussians and other analytic RBF vanishing at infinity*, arXiv:2405.18550 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff InnerProductSpace Laplacian

/-! ### 1. Univariate Radial-Profile Limits at the Origin -/

namespace ContDiffOn

private lemma derivWithin_Ici_zero_eq_deriv {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    derivWithin φ (Ici 0) r = deriv φ r :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hr)

private lemma derivWithin_derivWithin_Ici_zero_eq {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    derivWithin (derivWithin φ (Ici 0)) (Ici 0) r = deriv (deriv φ) r := by
  have h_eq : derivWithin φ (Ici 0) =ᶠ[𝓝 r] deriv φ :=
    eventually_of_mem (Ioi_mem_nhds hr) fun _ ht ↦ derivWithin_Ici_zero_eq_deriv ht
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr), h_eq.deriv_eq]

private lemma contDiffOn_Ici_zero_derivWithin {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) :
    ContDiffOn ℝ 1 (derivWithin φ (Ici 0)) (Ici 0) :=
  hφ.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

private lemma continuousOn_Ici_zero_derivWithin₂ {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) :
    ContinuousOn (derivWithin (derivWithin φ (Ici 0)) (Ici 0)) (Ici 0) :=
  ((contDiffOn_Ici_zero_derivWithin hφ).derivWithin (uniqueDiffOn_Ici 0)
    (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn

private lemma tendsto_deriv_nhdsGT_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) :
    Tendsto (deriv φ) (𝓝[>] 0) (𝓝 (derivWithin φ (Ici 0) 0)) := by
  have hc : Tendsto (derivWithin φ (Ici 0)) (𝓝[>] 0) (𝓝 (derivWithin φ (Ici 0) 0)) :=
    ((contDiffOn_Ici_zero_derivWithin hφ).continuousOn 0 self_mem_Ici).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact hc.congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ derivWithin_Ici_zero_eq_deriv hr)

private lemma tendsto_deriv_deriv_nhdsGT_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) :
    Tendsto (deriv (deriv φ)) (𝓝[>] 0)
      (𝓝 (derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0)) := by
  have hc : Tendsto (derivWithin (derivWithin φ (Ici 0)) (Ici 0)) (𝓝[>] 0)
      (𝓝 (derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0)) :=
    (continuousOn_Ici_zero_derivWithin₂ hφ 0 self_mem_Ici).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact hc.congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ derivWithin_derivWithin_Ici_zero_eq hr)

/-- If `φ` is `C²` on `[0, ∞)` and `φ''(r) + φ'(r)/r` converges as `r → 0⁺`, then the right
derivative of `φ` at `0` vanishes. -/
theorem derivWithin_eq_zero_of_tendsto_add_div {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L)) :
    derivWithin φ (Ici 0) 0 = 0 := by
  have h2 := tendsto_deriv_deriv_nhdsGT_zero hφ
  have hdiv : Tendsto (fun r : ℝ ↦ deriv φ r / r) (𝓝[>] 0)
      (𝓝 (L - derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0)) := by
    simpa only [add_sub_cancel_left] using hL.sub h2
  have hmul : Tendsto (fun r : ℝ ↦ deriv φ r) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ (deriv φ r / r) * r) (𝓝[>] 0)
        (𝓝 ((L - derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0) * 0)) :=
      hdiv.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at h0
    refine h0.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    exact div_mul_cancel₀ _ hr.ne'
  exact tendsto_nhds_unique (tendsto_deriv_nhdsGT_zero hφ) hmul

/-- For a `C²` profile on `[0, ∞)` with `φ'₊(0) = 0`, the ratio `φ'(r) / r` converges as
`r → 0⁺` to the right second derivative `φ''₊(0)`. -/
theorem tendsto_deriv_div_self_of_contDiffOn {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    Tendsto (fun r : ℝ ↦ deriv φ r / r) (𝓝[>] 0)
      (𝓝 (derivWithin (fun t ↦ derivWithin φ (Ici 0) t) (Ici 0) 0)) := by
  have hd : HasDerivWithinAt (derivWithin φ (Ici 0))
      (derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0) (Ici 0) 0 :=
    ((contDiffOn_Ici_zero_derivWithin hφ).differentiableOn one_ne_zero 0
      self_mem_Ici).hasDerivWithinAt
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hs_eq : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext r
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hs_eq] at hslope
  refine hslope.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
  simp [slope_def_field, hφ0, derivWithin_Ici_zero_eq_deriv hr]

/-- If `φ` is `C²` on `[0, ∞)` and `φ''(r) + φ'(r)/r → L` as `r → 0⁺`, then `L = 2 * φ''₊(0)`. -/
theorem eq_two_mul_derivWithin_derivWithin_of_tendsto_add_div {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L)) :
    L = 2 * derivWithin (fun t ↦ derivWithin φ (Ici 0) t) (Ici 0) 0 := by
  have hφ0 := hφ.derivWithin_eq_zero_of_tendsto_add_div hL
  have hlim := (tendsto_deriv_deriv_nhdsGT_zero hφ).add
    (hφ.tendsto_deriv_div_self_of_contDiffOn hφ0)
  rw [← two_mul] at hlim
  exact tendsto_nhds_unique hL hlim

end ContDiffOn

/-! ### 2. Global `C²` Regularity on Arbitrary Real Inner Product Spaces -/

section GlobalRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_smulRight_le_mul (A B : E →L[ℝ] ℝ) : ‖A.smulRight B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |A u| * ‖B‖ ≤ (‖A‖ * ‖u‖) * ‖B‖ := by
        gcongr
        exact A.le_opNorm u
    _ = ‖A‖ * ‖B‖ * ‖u‖ := by ring

private lemma hasFDerivAt_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hsqrt
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y),
    Real.sqrt_sq (norm_nonneg x)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext u
  simp only [smul_apply, two_smul, add_apply, smul_eq_mul]
  field_simp [hnorm]
  ring

private lemma hasFDerivAt_comp_norm_of_ne_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ φ ‖y‖) ((deriv φ ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hφ_at : ContDiffAt ℝ 2 φ ‖x‖ := (hφ ‖x‖ hpos.le).contDiffAt (Ici_mem_nhds hpos)
  have hd : HasDerivAt φ (deriv φ ‖x‖) ‖x‖ :=
    (hφ_at.differentiableAt (by norm_num)).hasDerivAt
  refine (hd.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne_zero hx)).congr_fderiv ?_
  ext u
  simp only [smul_apply, smul_eq_mul]
  ring

private noncomputable def innerCLM : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ)

@[simp]
private lemma innerCLM_apply (x y : E) : innerCLM x y = ⟪x, y⟫_ℝ := rfl

private lemma hasFDerivAt_radialDeriv_of_ne_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ (deriv φ ‖y‖ / ‖y‖) • innerSL ℝ y)
      ((deriv φ ‖x‖ / ‖x‖) • (innerCLM (E := E)) +
        ((deriv (deriv φ) ‖x‖ - deriv φ ‖x‖ / ‖x‖) / ‖x‖ ^ 2) •
          (innerSL ℝ x).smulRight (innerSL ℝ x)) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖x‖ ≠ 0 := hpos.ne'
  have hφ_at : ContDiffAt ℝ 2 φ ‖x‖ := (hφ ‖x‖ hpos.le).contDiffAt (Ici_mem_nhds hpos)
  have hφ'_at : ContDiffAt ℝ 1 (deriv φ) ‖x‖ := hφ_at.derivWithin (m := 1) le_rfl
  have hd' : HasDerivAt (deriv φ) (deriv (deriv φ) ‖x‖) ‖x‖ :=
    (hφ'_at.differentiableAt one_ne_zero).hasDerivAt
  have hdiv : HasDerivAt (fun r : ℝ ↦ deriv φ r / r)
      ((deriv (deriv φ) ‖x‖ * ‖x‖ - deriv φ ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hd'.div (hasDerivAt_id ‖x‖) hnorm
  have hcomp : HasFDerivAt (fun y : E ↦ deriv φ ‖y‖ / ‖y‖)
      (((deriv (deriv φ) ‖x‖ - deriv φ ‖x‖ / ‖x‖) / ‖x‖ ^ 2) • innerSL ℝ x) x := by
    refine (hdiv.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne_zero hx)).congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul]
    field_simp [hnorm]
  have h_eq : (fun y : E ↦ (deriv φ ‖y‖ / ‖y‖) • innerSL ℝ y) =
      fun y : E ↦ (deriv φ ‖y‖ / ‖y‖) • (innerCLM (E := E)) y := rfl
  rw [h_eq]
  refine (hcomp.smul (((innerCLM (E := E))).hasFDerivAt (x := x))).congr_fderiv ?_
  ext u v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerCLM_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

private noncomputable def radialSlope {φ : ℝ → ℝ} (r : ℝ) : ℝ :=
  if 0 < r then derivWithin φ (Ici 0) r / r
  else derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0

private lemma radialSlope_pos {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialSlope (φ := φ) r = deriv φ r / r := by
  simp only [radialSlope, hr, ↓reduceIte, ContDiffOn.derivWithin_Ici_zero_eq_deriv hr]

private lemma radialSlope_zero (φ : ℝ → ℝ) :
    radialSlope (φ := φ) 0 = derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 := by
  simp [radialSlope]

omit [InnerProductSpace ℝ E] in
private lemma tendsto_radialSlope_norm_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    Tendsto (fun w : E ↦ radialSlope (φ := φ) ‖w‖) (𝓝 0)
      (𝓝 (derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0)) := by
  have hgt := hφ.tendsto_deriv_div_self_of_contDiffOn hφ0
  have h_ici : Tendsto (radialSlope (φ := φ)) (𝓝[Ici 0] 0)
      (𝓝 (derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0)) := by
    rw [Metric.tendsto_nhdsWithin_nhds] at hgt ⊢
    intro δ hδ
    obtain ⟨ρ, hρ, hball⟩ := hgt δ hδ
    refine ⟨ρ, hρ, fun {r} (hr : 0 ≤ r) hrρ ↦ ?_⟩
    rcases hr.eq_or_lt with rfl | hrpos
    · simpa [radialSlope_zero] using hδ
    · rw [radialSlope_pos hrpos]
      exact hball hrpos hrρ
  have hnorm : Tendsto (fun w : E ↦ ‖w‖) (𝓝 0) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using continuous_norm.tendsto (0 : E)) (Eventually.of_forall norm_nonneg)
  exact h_ici.comp hnorm

private noncomputable def radialFDeriv (φ : ℝ → ℝ) (w : E) : E →L[ℝ] ℝ :=
  radialSlope (φ := φ) ‖w‖ • innerSL ℝ w

private noncomputable def radialSecondFDeriv (φ : ℝ → ℝ) (w : E) :
    E →L[ℝ] (E →L[ℝ] ℝ) := by
  classical
  exact if w = 0 then
      derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 • (innerCLM (E := E))
    else radialSlope (φ := φ) ‖w‖ • (innerCLM (E := E)) +
      ((derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ - radialSlope (φ := φ) ‖w‖) / ‖w‖ ^ 2) •
        (innerSL ℝ w).smulRight (innerSL ℝ w)

private lemma hasFDerivAt_comp_norm_radialFDeriv {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) (x : E) :
    HasFDerivAt (fun w : E ↦ φ ‖w‖) (radialFDeriv (E := E) φ x) x := by
  by_cases hx : x = 0
  · subst hx
    have hrad0 : radialFDeriv (E := E) φ 0 = 0 := by simp [radialFDeriv]
    rw [hrad0, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hd0 : HasDerivWithinAt φ (derivWithin φ (Ici 0) 0) (Ici 0) 0 :=
      ((hφ.differentiableOn (by norm_num)) 0 self_mem_Ici).hasDerivWithinAt
    rw [hφ0] at hd0
    have ho : (fun t : ℝ ↦ φ t - φ 0) =o[𝓝[Ici 0] 0] (fun t : ℝ ↦ t) := by
      simpa using hd0.isLittleO
    have hnorm : Tendsto (fun w : E ↦ ‖w‖) (𝓝 0) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using continuous_norm.tendsto (0 : E)) (Eventually.of_forall norm_nonneg)
    exact ((ho.comp_tendsto hnorm).of_norm_right.congr'
      (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp))
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [radialFDeriv, radialSlope_pos hpos]
    exact hasFDerivAt_comp_norm_of_ne_zero hφ hx

private lemma hasFDerivAt_radialFDeriv {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) (x : E) :
    HasFDerivAt (radialFDeriv (E := E) φ) (radialSecondFDeriv (E := E) φ x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [radialSecondFDeriv, ↓reduceIte]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have htend := tendsto_radialSlope_norm_zero (E := E) hφ hφ0
    filter_upwards [Metric.tendsto_nhds.mp htend c hc] with w hw
    simp only [zero_add, radialFDeriv, norm_zero, map_zero, smul_zero, sub_zero]
    rw [show radialSlope (φ := φ) ‖w‖ • innerSL ℝ w -
        (derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 • (innerCLM (E := E))) w =
        (radialSlope (φ := φ) ‖w‖ - derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0) •
          innerSL ℝ w by
      simp only [smul_apply, sub_smul]
      rfl]
    rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm ℝ w]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using hw.le) (norm_nonneg w)
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h_eq : radialFDeriv (E := E) φ =ᶠ[𝓝 x]
        fun y : E ↦ (deriv φ ‖y‖ / ‖y‖) • innerSL ℝ y := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
      exact congrArg (· • innerSL ℝ y) (radialSlope_pos (norm_pos_iff.mpr hy))
    refine ((hasFDerivAt_radialDeriv_of_ne_zero hφ hx).congr_of_eventuallyEq h_eq).congr_fderiv ?_
    simp only [radialSecondFDeriv, hx, ↓reduceIte, radialSlope_pos hpos,
      ContDiffOn.derivWithin_derivWithin_Ici_zero_eq hpos]

private lemma continuous_radialSecondFDeriv {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    Continuous (radialSecondFDeriv (E := E) φ) := by
  classical
  have hφ' : ContinuousOn (derivWithin φ (Ici 0)) (Ici 0) :=
    (ContDiffOn.contDiffOn_Ici_zero_derivWithin hφ).continuousOn
  have hφ'' : ContinuousOn (derivWithin (derivWithin φ (Ici 0)) (Ici 0)) (Ici 0) :=
    ContDiffOn.continuousOn_Ici_zero_derivWithin₂ hφ
  have hφ'_comp : Continuous fun w : E ↦ derivWithin φ (Ici 0) ‖w‖ :=
    hφ'.comp_continuous continuous_norm norm_nonneg
  have hφ''_comp : Continuous fun w : E ↦ derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ :=
    hφ''.comp_continuous continuous_norm norm_nonneg
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx
    let φ''0 := derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0
    let R : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun w ↦
      if w = 0 then 0
      else ((derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ - radialSlope (φ := φ) ‖w‖) /
        ‖w‖ ^ 2) • (innerSL ℝ w).smulRight (innerSL ℝ w)
    have h_eq : radialSecondFDeriv (E := E) φ =
        fun w ↦ radialSlope (φ := φ) ‖w‖ • (innerCLM (E := E)) + R w := by
      ext w u v
      by_cases hw : w = 0
      · subst hw
        simp [radialSecondFDeriv, R, radialSlope_zero]
      · simp [radialSecondFDeriv, R, hw]
    have hq : Tendsto (fun w : E ↦ radialSlope (φ := φ) ‖w‖ • (innerCLM (E := E))) (𝓝 0)
        (𝓝 (φ''0 • (innerCLM (E := E)))) :=
      (tendsto_radialSlope_norm_zero (E := E) hφ hφ0).smul tendsto_const_nhds
    have hR : Tendsto R (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun w : E ↦ |derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ -
          radialSlope (φ := φ) ‖w‖|) (fun w ↦ ?_) ?_
      · by_cases hw : w = 0
        · subst hw
          simp [R]
        · have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
          simp only [R, hw, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (sq_pos_of_pos hnorm)]
          calc |derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ - radialSlope (φ := φ) ‖w‖| /
                ‖w‖ ^ 2 * ‖(innerSL ℝ w).smulRight (innerSL ℝ w)‖
              ≤ |derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ - radialSlope (φ := φ) ‖w‖| /
                ‖w‖ ^ 2 * (‖innerSL ℝ w‖ * ‖innerSL ℝ w‖) := by
                gcongr
                exact norm_smulRight_le_mul _ _
            _ = |derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ - radialSlope (φ := φ) ‖w‖| := by
                rw [innerSL_apply_norm ℝ w, ← sq]
                field_simp [hnorm.ne']
      · have h1 : Tendsto (fun w : E ↦ derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖)
            (𝓝 0) (𝓝 φ''0) := by
          simpa using hφ''_comp.tendsto 0
        have h2 := tendsto_radialSlope_norm_zero (E := E) hφ hφ0
        simpa [φ''0] using (h1.sub h2).abs
    rw [ContinuousAt, h_eq]
    simpa [radialSecondFDeriv, radialSlope_zero, R, φ''0] using hq.add hR
  · let g : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun w ↦
      (derivWithin φ (Ici 0) ‖w‖ / ‖w‖) • (innerCLM (E := E)) +
      ((derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ - derivWithin φ (Ici 0) ‖w‖ / ‖w‖) /
        ‖w‖ ^ 2) • (innerSL ℝ w).smulRight (innerSL ℝ w)
    have h_eq : radialSecondFDeriv (E := E) φ =ᶠ[𝓝 x] g := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with w (hw : w ≠ 0)
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      simp only [radialSecondFDeriv, hw, ↓reduceIte, radialSlope, hpos, g]
    refine ContinuousAt.congr_of_eventuallyEq ?_ h_eq
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hq_cont : ContinuousAt (fun w : E ↦ derivWithin φ (Ici 0) ‖w‖ / ‖w‖) x :=
      hφ'_comp.continuousAt.div continuous_norm.continuousAt hnorm
    have hc_cont : ContinuousAt (fun w : E ↦
        (derivWithin (derivWithin φ (Ici 0)) (Ici 0) ‖w‖ - derivWithin φ (Ici 0) ‖w‖ / ‖w‖) /
          ‖w‖ ^ 2) x :=
      (hφ''_comp.continuousAt.sub hq_cont).div
        (continuous_norm.continuousAt.pow 2) (pow_ne_zero 2 hnorm)
    have hsr_cont : Continuous fun w : E ↦ (innerSL ℝ w).smulRight (innerSL ℝ w) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] ℝ)).isBoundedBilinearMap.continuous.comp
        (((innerCLM (E := E))).continuous.prodMk ((innerCLM (E := E))).continuous)
    have hlin_cont : ContinuousAt
        (fun w : E ↦ (derivWithin φ (Ici 0) ‖w‖ / ‖w‖) • (innerCLM (E := E))) x :=
      hq_cont.smul continuousAt_const
    exact hlin_cont.add (hc_cont.smul hsr_cont.continuousAt)

end GlobalRegularity

namespace ContDiffOn

/-- **Global `C²` regularity of radial functions.** If `φ` is `C²` on `[0, ∞)` and
`derivWithin φ (Ici 0) 0 = 0`, then `x ↦ φ ‖x‖` is `C²` on any real inner product space `E`. -/
theorem contDiff_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    ContDiff ℝ 2 (fun x : E ↦ φ ‖x‖) := by
  have hf_deriv := hasFDerivAt_comp_norm_radialFDeriv (E := E) hφ hφ0
  have hH_deriv := hasFDerivAt_radialFDeriv (E := E) hφ hφ0
  have hH_cd1 : ContDiff ℝ 1 (radialFDeriv (E := E) φ) :=
    contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hH_deriv x).differentiableAt,
      (funext fun x ↦ (hH_deriv x).fderiv) ▸ continuous_radialSecondFDeriv (E := E) hφ hφ0⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hf_deriv x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x : E ↦ φ ‖x‖) = radialFDeriv (E := E) φ from
    funext fun x ↦ (hf_deriv x).fderiv]
  exact hH_cd1

/-- **Global `C²` regularity of shifted-scaled radial profiles.** If `φ` is `C²` on `[0, ∞)`,
`derivWithin φ (Ici 0) 0 = 0`, and `0 < ε`, then `P ↦ φ (ε * ‖P - A‖)` is `C²` on any real inner
product space `E`. -/
theorem contDiff_comp_mul_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0)
    {ε : ℝ} (hε : 0 < ε) (A : E) :
    ContDiff ℝ 2 (fun P : E ↦ φ (ε * ‖P - A‖)) := by
  have h_eq : (fun P : E ↦ φ (ε * ‖P - A‖)) =
      (fun x : E ↦ φ ‖x‖) ∘ fun P : E ↦ ε • (P - A) := by
    ext P
    simp [Function.comp_apply, norm_smul, Real.norm_of_nonneg hε.le]
  rw [h_eq]
  exact (hφ.contDiff_comp_norm hφ0).comp ((contDiff_id.sub contDiff_const).const_smul ε)

end ContDiffOn

/-! ### 3. Exact Laplacian Formulas and Symmetry -/

namespace ContDiffOn

section LaplacianFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Radial Laplacian at the origin.** For `φ` of class `C²` on `[0, ∞)` with
`derivWithin φ (Ici 0) 0 = 0`, the Laplacian of `x ↦ φ ‖x‖` at `0` is `(dim E) * φ''₊(0)`. -/
theorem laplacian_comp_norm_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    Δ (fun x : E ↦ φ ‖x‖) 0 =
      (Module.finrank ℝ E : ℝ) * derivWithin (fun t ↦ derivWithin φ (Ici 0) t) (Ici 0) 0 := by
  have hf : fderiv ℝ (fun x : E ↦ φ ‖x‖) = radialFDeriv (E := E) φ :=
    funext fun x ↦ (hasFDerivAt_comp_norm_radialFDeriv (E := E) hφ hφ0 x).fderiv
  have hsnd : fderiv ℝ (fderiv ℝ (fun x : E ↦ φ ‖x‖)) 0 =
      derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 • (innerCLM (E := E)) := by
    rw [hf, (hasFDerivAt_radialFDeriv (E := E) hφ hφ0 0).fderiv]
    simp [radialSecondFDeriv]
  rw [TauCeti.laplacian_eq_traceL, ContinuousLinearMap.traceL_apply, hsnd]
  set b := stdOrthonormalBasis ℝ E
  have hterm : ∀ i,
      (derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 • (innerCLM (E := E))) (b i) (b i) =
      derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 := fun i ↦ by
    simp [b.orthonormal.norm_eq_one i]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

private lemma laplacian_comp_mul_norm_sub_eq (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (A P : E) :
    Δ (fun Q : E ↦ φ (ε * ‖Q - A‖)) P = ε ^ 2 * Δ (fun x : E ↦ φ ‖x‖) (ε • (P - A)) := by
  have hfun : (fun Q : E ↦ φ (ε * ‖Q - A‖)) =
      fun Q : E ↦ (fun y : E ↦ (fun x : E ↦ φ ‖x‖) (ε • y)) (Q + (-A)) := by
    ext Q
    dsimp only
    rw [← sub_eq_add_neg, norm_smul, Real.norm_of_nonneg hε.le]
  rw [hfun, congrFun (TauCeti.laplacian_comp_add_right
      (fun y : E ↦ (fun x : E ↦ φ ‖x‖) (ε • y)) (-A)) P,
    congrFun (TauCeti.laplacian_comp_smul_right ε (fun x : E ↦ φ ‖x‖)) (P + (-A))]
  simp [sub_eq_add_neg]

/-- **Shifted-scaled radial Laplacian at the center.** For `φ` of class `C²` on `[0, ∞)` with
`derivWithin φ (Ici 0) 0 = 0` and `0 < ε`, the Laplacian of `P ↦ φ (ε * ‖P - A‖)` at `A` is
`ε ^ 2 * (dim E) * φ''₊(0)`. -/
theorem laplacian_comp_mul_norm_sub_self {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) {ε : ℝ} (hε : 0 < ε) (A : E) :
    Δ (fun P : E ↦ φ (ε * ‖P - A‖)) A =
      ε ^ 2 * (Module.finrank ℝ E : ℝ) *
        derivWithin (fun t ↦ derivWithin φ (Ici 0) t) (Ici 0) 0 := by
  rw [laplacian_comp_mul_norm_sub_eq φ hε A A, sub_self, smul_zero,
    hφ.laplacian_comp_norm_zero hφ0, mul_assoc]

/-- **Shifted-scaled radial Laplacian at the center from the radial limit.** If `φ` is `C²` on
`[0, ∞)` and `φ''(r) + φ'(r)/r → L` as `r → 0⁺`, then for `0 < ε` the Laplacian of
`P ↦ φ (ε * ‖P - A‖)` at `A` is `ε ^ 2 * ((dim E) / 2) * L`. -/
theorem laplacian_comp_mul_norm_sub_self_of_tendsto_add_div {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) (A : E) :
    Δ (fun P : E ↦ φ (ε * ‖P - A‖)) A = ε ^ 2 * ((Module.finrank ℝ E : ℝ) / 2) * L := by
  have hφ0 := hφ.derivWithin_eq_zero_of_tendsto_add_div hL
  have hL_eq := hφ.eq_two_mul_derivWithin_derivWithin_of_tendsto_add_div hL
  rw [hφ.laplacian_comp_mul_norm_sub_self hφ0 hε A, hL_eq]
  ring

/-- **Shifted-scaled radial Laplacian off the center.** For `φ` of class `C²` on `[0, ∞)`, `0 < ε`,
and `P ≠ A`, the Laplacian of `Q ↦ φ (ε * ‖Q - A‖)` at `P` is
`ε ^ 2 * (φ''(ε * ‖P - A‖) + (dim E - 1) * φ'(ε * ‖P - A‖) / (ε * ‖P - A‖))`. -/
theorem laplacian_comp_mul_norm_sub_ne {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    {ε : ℝ} (hε : 0 < ε) {P A : E} (hPA : P ≠ A) :
    Δ (fun Q : E ↦ φ (ε * ‖Q - A‖)) P =
      ε ^ 2 * (deriv (deriv φ) (ε * ‖P - A‖) +
        ((Module.finrank ℝ E : ℝ) - 1) * (deriv φ (ε * ‖P - A‖) / (ε * ‖P - A‖))) := by
  have hne : ε • (P - A) ≠ 0 := smul_ne_zero hε.ne' (sub_ne_zero.mpr hPA)
  have hcd : ContDiffAt ℝ 2 φ ‖ε • (P - A)‖ :=
    hφ.contDiffAt (Ici_mem_nhds (norm_pos_iff.mpr hne))
  rw [laplacian_comp_mul_norm_sub_eq φ hε A P, hcd.laplacian_comp_norm hne,
    norm_smul, Real.norm_of_nonneg hε.le, mul_div_assoc]

/-- **Center-evaluation symmetry of the radial Laplacian.** For every `φ : ℝ → ℝ`, `ε : ℝ`, and
`A, B : E`, `Δ (fun P ↦ φ (ε * ‖P - A‖)) B = Δ (fun P ↦ φ (ε * ‖P - B‖)) A`. -/
theorem laplacian_comp_mul_norm_sub_comm (φ : ℝ → ℝ) (ε : ℝ) (A B : E) :
    Δ (fun P : E ↦ φ (ε * ‖P - A‖)) B = Δ (fun P : E ↦ φ (ε * ‖P - B‖)) A := by
  let e : E ≃ᵃⁱ[ℝ] E :=
    (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ (A + B))
  have he : ∀ P : E, e P = (A + B) - P := fun P ↦ by
    simp [e, vadd_eq_add, sub_eq_add_neg]
    abel
  have hcomp : (fun P : E ↦ φ (ε * ‖P - A‖)) ∘ e = fun P : E ↦ φ (ε * ‖P - B‖) := by
    ext P
    have hnorm : ‖e P - A‖ = ‖P - B‖ := by
      rw [he P, show (A + B) - P - A = -(P - B) by abel, norm_neg]
    simp [Function.comp_apply, hnorm]
  have heA : e A = B := by
    rw [he A]
    abel
  calc Δ (fun P : E ↦ φ (ε * ‖P - A‖)) B
      = Δ (fun P : E ↦ φ (ε * ‖P - A‖)) (e A) := by rw [heA]
    _ = Δ ((fun P : E ↦ φ (ε * ‖P - A‖)) ∘ e) A := by
      rw [TauCeti.laplacian_comp_affineIsometryEquiv_right e]
      rfl
    _ = Δ (fun P : E ↦ φ (ε * ‖P - B‖)) A := by rw [hcomp]

end LaplacianFormulas

end ContDiffOn

/-! ### 4. Off-Center Real-Analyticity -/

section Analyticity

namespace AnalyticAt

/-- `Real.sqrt` is real-analytic at every strictly positive point. -/
theorem sqrt_of_pos {r : ℝ} (hr : 0 < r) : AnalyticAt ℝ Real.sqrt r := by
  have hcpow : AnalyticAt ℂ (fun z : ℂ ↦ z ^ ((1 / 2 : ℝ) : ℂ)) (r : ℂ) :=
    analyticAt_id.cpow analyticAt_const (by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inl hr)
  have hre : AnalyticAt ℝ (fun t : ℝ ↦ ((t : ℂ) ^ ((1 / 2 : ℝ) : ℂ)).re) r := hcpow.re_ofReal
  refine hre.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
  rw [← Complex.ofReal_cpow ht.le, Complex.ofReal_re, ← Real.sqrt_eq_rpow]

/-- The Euclidean norm `x ↦ ‖x‖` on a real inner product space is real-analytic away from `0`. -/
theorem norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : AnalyticAt ℝ (norm : E → ℝ) x := by
  have hdiag : AnalyticAt ℝ (fun y : E ↦ (y, y)) x :=
    ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)).analyticAt x
  have hinner : AnalyticAt ℝ (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) (x, x) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear (x, x)
  have hsq : AnalyticAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x := by
    have hcomp : AnalyticAt ℝ ((fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) ∘ (fun y : E ↦ (y, y))) x :=
      hinner.comp (g := fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) (f := fun y : E ↦ (y, y)) hdiag
    refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
    exact real_inner_self_eq_norm_sq y
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsqrt : AnalyticAt ℝ (Real.sqrt ∘ (fun y : E ↦ ‖y‖ ^ 2)) x :=
    (AnalyticAt.sqrt_of_pos hpos).comp (g := Real.sqrt) (f := fun y : E ↦ ‖y‖ ^ 2) hsq
  refine hsqrt.congr (Eventually.of_forall fun y ↦ ?_)
  exact Real.sqrt_sq (norm_nonneg y)

end AnalyticAt

namespace AnalyticOnNhd

/-- If `φ` is real-analytic on `(0, ∞)` and `0 < ε`, then `P ↦ φ (ε * ‖P - A‖)` is
real-analytic on `{A}ᶜ`. -/
theorem comp_mul_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : AnalyticOnNhd ℝ φ (Ioi 0)) {ε : ℝ} (hε : 0 < ε) (A : E) :
    AnalyticOnNhd ℝ (fun P : E ↦ φ (ε * ‖P - A‖)) {A}ᶜ := by
  intro P hP
  have hPA : P - A ≠ 0 := sub_ne_zero.mpr hP
  have hsub : AnalyticAt ℝ (fun Q : E ↦ Q - A) P := analyticAt_id.sub analyticAt_const
  have hnorm : AnalyticAt ℝ (fun Q : E ↦ ‖Q - A‖) P :=
    (AnalyticAt.norm_of_ne_zero hPA).comp (f := fun Q : E ↦ Q - A) hsub
  have hmul : AnalyticAt ℝ (fun Q : E ↦ ε * ‖Q - A‖) P := analyticAt_const.mul hnorm
  have hpos : ε * ‖P - A‖ ∈ Ioi 0 := mul_pos hε (norm_pos_iff.mpr hPA)
  exact (hφ _ hpos).comp (f := fun Q : E ↦ ε * ‖Q - A‖) hmul

/-- If `φ` is real-analytic on `(0, ∞)` and `0 < ε`, then the Laplacian of `P ↦ φ (ε * ‖P - A‖)`
is real-analytic on `{A}ᶜ`. -/
theorem laplacian_comp_mul_norm_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Ioi 0)) {ε : ℝ} (hε : 0 < ε) (A : E) :
    AnalyticOnNhd ℝ (Δ (fun P : E ↦ φ (ε * ‖P - A‖))) {A}ᶜ := by
  have hhess : AnalyticOnNhd ℝ (fderiv ℝ (fderiv ℝ fun P : E ↦ φ (ε * ‖P - A‖))) {A}ᶜ :=
    ((hφ.comp_mul_norm_sub hε A).fderiv).fderiv
  intro P hP
  have htr : AnalyticAt ℝ (TauCeti.traceL (E := E) (F := ℝ))
      (fderiv ℝ (fderiv ℝ fun P : E ↦ φ (ε * ‖P - A‖)) P) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (TauCeti.traceL (E := E) (F := ℝ)) _
  refine (htr.comp (hhess P hP)).congr (Eventually.of_forall fun Q ↦ ?_)
  exact (TauCeti.laplacian_eq_traceL (fun R : E ↦ φ (ε * ‖R - A‖)) Q).symm

end AnalyticOnNhd

end Analyticity

/-! ### 5. Decay at Infinity Along `Filter.cocompact` -/

namespace ContDiffOn

/-- If `φ` is `C²` on `[0, ∞)` and `φ''(r) + φ'(r)/r → 0` as `r → ∞`, then `φ'(r)/r → 0` as
`r → ∞`. -/
theorem tendsto_deriv_div_self_atTop_of_tendsto_add_div {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hlim : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ deriv φ r / r) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro δ hδ
  obtain ⟨R₀, hR₀⟩ := hlim (δ / 2) (half_pos hδ)
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have h_const : Tendsto (fun r : ℝ ↦ |R * deriv φ R| / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by simp)
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp h_const (δ / 2) (half_pos hδ)
  refine ⟨max R R₁, fun r hr ↦ ?_⟩
  have hrR : R ≤ r := (le_max_left R R₁).trans hr
  have hrR₁ : R₁ ≤ r := (le_max_right R R₁).trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hrR
  let g : ℝ → ℝ := fun t ↦ deriv (deriv φ) t + deriv φ t / t
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t * g t) (uIcc R r) := by
    intro t ht
    rw [uIcc_of_le hrR] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos ht.1
    have hφ_at : ContDiffAt ℝ 2 φ t := (hφ t ht_pos.le).contDiffAt (Ici_mem_nhds ht_pos)
    have hφ'_at : ContDiffAt ℝ 1 (deriv φ) t := hφ_at.derivWithin (m := 1) le_rfl
    have hφ''_at : ContDiffAt ℝ 0 (deriv (deriv φ)) t := hφ'_at.derivWithin (m := 0) le_rfl
    have h_mul : ContinuousAt (fun s : ℝ ↦ s * g s) t :=
      continuousAt_id.mul (hφ''_at.continuousAt.add
        (hφ'_at.continuousAt.div continuousAt_id ht_pos.ne'))
    exact h_mul.continuousWithinAt
  have h_deriv : ∀ t ∈ uIcc R r, HasDerivAt (fun s : ℝ ↦ s * deriv φ s) (t * g t) t := by
    intro t ht
    rw [uIcc_of_le hrR] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos ht.1
    have hφ_at : ContDiffAt ℝ 2 φ t := (hφ t ht_pos.le).contDiffAt (Ici_mem_nhds ht_pos)
    have hφ'_at : ContDiffAt ℝ 1 (deriv φ) t := hφ_at.derivWithin (m := 1) le_rfl
    have hd1 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
      (hφ'_at.differentiableAt one_ne_zero).hasDerivAt
    refine ((hasDerivAt_id t).mul hd1).congr_deriv ?_
    simp only [g, one_mul, id_eq]
    field_simp [ht_pos.ne']
    ring
  have hftc : ∫ t in R..r, t * g t = r * deriv φ r - R * deriv φ R :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hg_cont.intervalIntegrable
  have hbound : ‖∫ t in R..r, t * g t‖ ≤ r * (δ / 2) * |r - R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hrR] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos ht.1.le
    have htR₀ : R₀ ≤ t := (le_max_left R₀ 1).trans ht.1.le
    have hgt_le : |g t| ≤ δ / 2 := by simpa [Real.dist_eq] using (hR₀ t htR₀).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos]
    exact mul_le_mul ht.2 hgt_le (abs_nonneg _) hr_pos.le
  have h_int_div : |∫ t in R..r, t * g t| / r ^ 2 ≤ δ / 2 := by
    have h1 : |∫ t in R..r, t * g t| ≤ r ^ 2 * (δ / 2) := by
      calc |∫ t in R..r, t * g t| ≤ r * (δ / 2) * |r - R| := hbound
        _ = r * (δ / 2) * (r - R) := by rw [abs_of_nonneg (sub_nonneg.mpr hrR)]
        _ ≤ r * (δ / 2) * r := by
          gcongr
          linarith [hR_pos]
        _ = r ^ 2 * (δ / 2) := by ring
    exact (div_le_iff₀ (sq_pos_of_pos hr_pos)).mpr (by linarith)
  have h_split : deriv φ r / r = (R * deriv φ R + ∫ t in R..r, t * g t) / r ^ 2 := by
    rw [hftc]
    field_simp [hr_pos.ne']
    ring
  have hR₁_lt : |R * deriv φ R| / r ^ 2 < δ / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg r))] using hR₁ r hrR₁
  rw [Real.dist_eq, sub_zero, h_split, abs_div, abs_of_pos (sq_pos_of_pos hr_pos)]
  calc |R * deriv φ R + ∫ t in R..r, t * g t| / r ^ 2
      ≤ (|R * deriv φ R| + |∫ t in R..r, t * g t|) / r ^ 2 := by
        gcongr
        exact abs_add_le _ _
    _ = |R * deriv φ R| / r ^ 2 + |∫ t in R..r, t * g t| / r ^ 2 := add_div _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hR₁_lt h_int_div
    _ = δ := add_halves δ

private lemma tendsto_mul_norm_sub_cocompact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {ε : ℝ} (hε : 0 < ε) (A : E) :
    Tendsto (fun P : E ↦ ε * ‖P - A‖) (cocompact E) atTop := by
  have h_sub : Tendsto (fun P : E ↦ ‖P - A‖) (cocompact E) atTop := by
    refine tendsto_atTop_mono (fun P ↦ norm_sub_norm_le P A) ?_
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right (cocompact E) (-‖A‖) tendsto_norm_cocompact_atTop
  exact h_sub.const_mul_atTop hε

/-- **Decay at infinity of shifted-scaled radial functions.** If `φ(r) → 0` as `r → ∞` and
`0 < ε`, then `P ↦ φ (ε * ‖P - A‖)` tends to `0` along `Filter.cocompact E`. -/
theorem tendsto_comp_mul_norm_sub_cocompact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {φ : ℝ → ℝ} (hφ : Tendsto φ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) (A : E) :
    Tendsto (fun P : E ↦ φ (ε * ‖P - A‖)) (cocompact E) (𝓝 0) :=
  hφ.comp (tendsto_mul_norm_sub_cocompact hε A)

/-- **Decay at infinity of the radial Laplacian.** If `φ` is `C²` on `[0, ∞)` and
`φ''(r) + φ'(r)/r → 0` as `r → ∞`, then for `0 < ε` the Laplacian of `P ↦ φ (ε * ‖P - A‖)` tends
to `0` along `Filter.cocompact E`. -/
theorem tendsto_laplacian_comp_mul_norm_sub_cocompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hlim : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (A : E) :
    Tendsto (Δ (fun P : E ↦ φ (ε * ‖P - A‖))) (cocompact E) (𝓝 0) := by
  have hr : Tendsto (fun P : E ↦ ε * ‖P - A‖) (cocompact E) atTop :=
    tendsto_mul_norm_sub_cocompact hε A
  have h1 : Tendsto (fun P : E ↦ deriv (deriv φ) (ε * ‖P - A‖) +
      deriv φ (ε * ‖P - A‖) / (ε * ‖P - A‖)) (cocompact E) (𝓝 0) :=
    hlim.comp hr
  have h2 : Tendsto (fun P : E ↦ deriv φ (ε * ‖P - A‖) / (ε * ‖P - A‖)) (cocompact E) (𝓝 0) :=
    (hφ.tendsto_deriv_div_self_atTop_of_tendsto_add_div hlim).comp hr
  have h_formula : Tendsto (fun P : E ↦ ε ^ 2 * ((deriv (deriv φ) (ε * ‖P - A‖) +
      deriv φ (ε * ‖P - A‖) / (ε * ‖P - A‖)) +
        ((Module.finrank ℝ E : ℝ) - 2) * (deriv φ (ε * ‖P - A‖) / (ε * ‖P - A‖))))
      (cocompact E) (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := ε ^ 2)).mul
      (h1.add ((tendsto_const_nhds (x := (Module.finrank ℝ E : ℝ) - 2)).mul h2))
    simpa using h0
  refine h_formula.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with P hP
  have hPA : P ≠ A := by
    intro h
    rw [h, sub_self, norm_zero, mul_zero] at hP
    exact lt_irrefl 0 hP
  rw [hφ.laplacian_comp_mul_norm_sub_ne hε hPA]
  ring

end ContDiffOn
