module

public import PaperLib.Geometry.Convex.DualCurvature.Measure
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

import PaperLib.Geometry.Convex.DualCurvature.Variational
import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

/-!
# $L_p$ Surface Area Measure, Alexandrov's Lemma, and Classical Surface-Area Bridge

This module establishes the foundational variational and measure-theoretic infrastructure for
Lutwak's $L_p$ Brunn–Minkowski theory in finite-dimensional real inner product spaces $E$:

- **Radial function of Wulff shapes and origin symmetry**:
  attained spherical infimum formulas `Convex.radialFun_wulffShape_eq_sInf` and
  `Convex.radialFun_wulffShape_eq_ciInf`, together with origin symmetry
  `Convex.isOriginSymmetric_wulffShapeBody` of Wulff bodies of even continuous positive functions.
- **Alexandrov's volume variational lemma**:
  `Convex.hasDerivAt_volumeReal_wulffShape`, differentiating $\mathrm{vol}([h_K + t g])$ at $t = 0$
  against $S_1(K, \cdot) = \text{`Convex.lpSurfaceAreaMeasure 1 K`}$.
- **Radon–Nikodym calculus and classical bridge**:
  `Convex.lpSurfaceAreaMeasure_eq_withDensity_one` ($dS_p(K, u) = h_K(u)^{1 - p}\,dS_1(K, u)$),
  `Convex.inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self`
  ($\frac{1}{\dim E}\int h_K^p \, dS_p(K) = \mathrm{vol}(K)$),
  antipodal invariance `Convex.lpSurfaceAreaMeasure_map_neg_of_isOriginSymmetric`,
  identification `Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure` ($S_1(K) = S_{n-1}(K)$ on
  `EuclideanSpace ℝ (Fin n)`), Haar-transport `Convex.exists_pos_smul_euclidean_transport`,
  centroid balance `Convex.integral_coe_lpSurfaceAreaMeasure_one_eq_zero`, and great-subsphere
  positivity `Convex.lpSurfaceAreaMeasure_inner_ne_zero_ne_zero`.

## Main declarations

- `Convex.exists_pos_forall_exists_inner_ge_and_radialFun_wulffShape_eq`,
  `Convex.radialFun_wulffShape_eq_sInf`, `Convex.radialFun_wulffShape_eq_ciInf`,
  `Convex.isOriginSymmetric_wulffShapeBody`, `Convex.hasDerivAt_volumeReal_wulffShape`
- `Convex.lpSurfaceAreaMeasure_eq_withDensity_one`,
  `Convex.integral_lpSurfaceAreaMeasure_eq_integral_one`,
  `Convex.inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self`,
  `Convex.lpSurfaceAreaMeasure_map_neg_of_isOriginSymmetric`,
  `Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure`,
  `Convex.exists_pos_smul_euclidean_transport`,
  `Convex.integral_coe_lpSurfaceAreaMeasure_one_eq_zero`,
  `Convex.lpSurfaceAreaMeasure_inner_ne_zero_ne_zero`
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Module Real Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic and geometric helpers -/

private lemma ne_zero_of_sphere_unit {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma inner_sphere_self_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : sphere (0 : E) 1) : ⟪u.val, u.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]

private lemma innerSupportFun_pos_of_zero_mem_int {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (u : sphere (0 : E) 1) : 0 < K.innerSupportFun u.val := by
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : r • u.val ∈ (K : Set E) := hrK <| by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
      norm_eq_of_mem_sphere u, mul_one]
  have hle := K.inner_le_innerSupportFun u.val hmem
  rw [real_inner_smul_left, inner_sphere_self_eq_one u, mul_one] at hle
  exact hr.trans_le hle

private lemma continuous_innerSupportFun_sphere_rpow_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) (a : ℝ) :
    Continuous (fun u : sphere (0 : E) 1 ↦ K.innerSupportFun u.val ^ a) :=
  (continuous_innerSupportFun_sphere K).rpow_const fun u ↦
    Or.inl (innerSupportFun_pos_of_zero_mem_int K h0 u).ne'

private lemma zero_mem_interior_homeomorph_image_aux {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [Zero E] [Zero F] (h : E ≃ₜ F) (h0 : h 0 = 0) {S : Set E}
    (hs : (0 : E) ∈ interior S) : (0 : F) ∈ interior (h '' S) := by
  rw [← h.image_interior]
  exact ⟨0, hs, h0⟩

/-! ### Section 1: Radial function of Wulff shapes and Alexandrov's variational lemma -/

section WulffRadialAndVariation

section ProperSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- For a strictly positive continuous spherical function `f : sphere (0 : E) 1 → ℝ`, there
exists a uniform cap threshold `δ > 0` such that at every unit direction `u`,
`radialFun (wulffShape f) u.1` is attained as `f v / ⟪u.1, v.1⟫` at some `v : sphere (0 : E) 1`
with `δ ≤ ⟪u.1, v.1⟫`, minimizing `f w / ⟪u.1, w.1⟫` over all `w` with `0 < ⟪u.1, w.1⟫`. -/
theorem exists_pos_forall_exists_inner_ge_and_radialFun_wulffShape_eq
    {f : sphere (0 : E) 1 → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ v, 0 < f v) :
    ∃ δ > 0, ∀ u : sphere (0 : E) 1, ∃ v : sphere (0 : E) 1,
      δ ≤ ⟪u.val, v.val⟫ ∧ radialFun (wulffShape f) u.val = f v / ⟪u.val, v.val⟫ ∧
      ∀ w : sphere (0 : E) 1, 0 < ⟪u.val, w.val⟫ → f v / ⟪u.val, v.val⟫ ≤ f w / ⟪u.val, w.val⟫ := by
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hemp | hne
  · exact ⟨1, zero_lt_one, fun u ↦ hemp.elim u⟩
  · have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨v_min, _, hv_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf_cont.continuousOn
    obtain ⟨v_max, _, hv_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf_cont.continuousOn
    set r := f v_min
    set R := f v_max
    have hr_pos : 0 < r := hf_pos v_min
    have hr_le : ∀ w, r ≤ f w := fun w ↦ hv_min (mem_univ w)
    have hR_ge : ∀ w, f w ≤ R := fun w ↦ hv_max (mem_univ w)
    have hR_pos : 0 < R := hr_pos.trans_le (hR_ge v_min)
    set δ := r / R
    have hδ_pos : 0 < δ := div_pos hr_pos hR_pos
    have hδ_le_one : δ ≤ 1 := (div_le_one hR_pos).mpr (hr_le v_max)
    refine ⟨δ, hδ_pos, fun u ↦ ?_⟩
    let C : Set (sphere (0 : E) 1) := {w | δ ≤ ⟪u.val, w.val⟫}
    have huC : u ∈ C := by
      change δ ≤ ⟪u.val, u.val⟫
      rw [inner_sphere_self_eq_one]
      exact hδ_le_one
    have hC_cl : IsClosed C :=
      isClosed_le continuous_const (continuous_const.inner continuous_subtypeVal)
    have hq_cont : ContinuousOn (fun w : sphere (0 : E) 1 ↦ f w / ⟪u.val, w.val⟫) C :=
      hf_cont.continuousOn.div (continuous_const.inner continuous_subtypeVal).continuousOn
        fun w hw ↦ (hδ_pos.trans_le hw).ne'
    obtain ⟨v, hvC, hv_minC⟩ := hC_cl.isCompact.exists_isMinOn ⟨u, huC⟩ hq_cont
    have hv_inner_pos : 0 < ⟪u.val, v.val⟫ := hδ_pos.trans_le hvC
    have hv_le_all : ∀ w : sphere (0 : E) 1, 0 < ⟪u.val, w.val⟫ →
        f v / ⟪u.val, v.val⟫ ≤ f w / ⟪u.val, w.val⟫ := fun w hw ↦ by
      by_cases hwC : δ ≤ ⟪u.val, w.val⟫
      · exact hv_minC hwC
      · push Not at hwC
        have hvu : f v / ⟪u.val, v.val⟫ ≤ R := by
          have := hv_minC huC
          change f v / ⟪u.val, v.val⟫ ≤ f u / ⟪u.val, u.val⟫ at this
          rw [inner_sphere_self_eq_one u, div_one] at this
          exact this.trans (hR_ge u)
        have hR_lt : R < f w / ⟪u.val, w.val⟫ := by
          have h1 : R * ⟪u.val, w.val⟫ < r := by
            have := (lt_div_iff₀ hR_pos).mp (hwC : ⟪u.val, w.val⟫ < r / R)
            linarith [mul_comm ⟪u.val, w.val⟫ R]
          exact (lt_div_iff₀ hw).mpr (h1.trans_le (hr_le w))
        exact hvu.trans hR_lt.le
    set t₀ := f v / ⟪u.val, v.val⟫
    have ht₀_pos : 0 < t₀ := div_pos (hf_pos v) hv_inner_pos
    have ht₀_mem : t₀ • u.val ∈ wulffShape f := by
      rw [mem_wulffShape_iff]
      intro w
      rw [real_inner_smul_left]
      rcases le_or_gt ⟪u.val, w.val⟫ 0 with hle | hgt
      · exact (mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hle).trans (hf_pos w).le
      · exact (le_div_iff₀ hgt).mp (hv_le_all w hgt)
    have hrad_eq : radialFun (wulffShape f) u.val = t₀ := by
      have hW_cpt : IsCompact (wulffShape f) := isCompact_wulffShape hf_cont
      have hW_star : StarConvex ℝ (0 : E) (wulffShape f) :=
        (convex_wulffShape f).starConvex
          (mem_wulffShape_iff.mpr fun w ↦ by simpa using (hf_pos w).le)
      have h0W : (0 : E) ∈ wulffShape f :=
        mem_wulffShape_iff.mpr fun w ↦ by simpa using (hf_pos w).le
      refine le_antisymm ?_ ?_
      · have hrmem := radialFun_smul_mem hW_cpt h0W (ne_zero_of_sphere_unit u)
        have hinner := (mem_wulffShape_iff.mp hrmem) v
        rw [real_inner_smul_left] at hinner
        exact (le_div_iff₀ hv_inner_pos).mpr hinner
      · exact (smul_mem_iff_le_radialFun hW_cpt hW_star h0W
          (ne_zero_of_sphere_unit u) ht₀_pos.le).mp ht₀_mem
    exact ⟨v, hvC, hrad_eq, hv_le_all⟩

/-- Set-infimum formula for the radial function of a positive continuous Wulff shape:
`radialFun (wulffShape f) u.1 = sInf ((fun v ↦ f v / ⟪u.1, v.1⟫) '' {w | 0 < ⟪u.1, w.1⟫})`. -/
theorem radialFun_wulffShape_eq_sInf {f : sphere (0 : E) 1 → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ v, 0 < f v) (u : sphere (0 : E) 1) :
    radialFun (wulffShape f) u.val =
      sInf ((fun v : sphere (0 : E) 1 ↦ f v / ⟪u.val, v.val⟫) ''
        {w : sphere (0 : E) 1 | 0 < ⟪u.val, w.val⟫}) := by
  obtain ⟨δ, hδ_pos, h_att⟩ :=
    exists_pos_forall_exists_inner_ge_and_radialFun_wulffShape_eq hf_cont hf_pos
  obtain ⟨v, hv_ge, hrad, hv_min⟩ := h_att u
  have hv_pos : 0 < ⟪u.val, v.val⟫ := hδ_pos.trans_le hv_ge
  rw [hrad]
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨f v / ⟪u.val, v.val⟫, ⟨v, hv_pos, rfl⟩⟩ fun _ ⟨w, hw, hw_eq⟩ ↦
      hw_eq ▸ hv_min w hw
  · exact csInf_le ⟨0, fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ div_nonneg (hf_pos w).le hw.out.le⟩
      ⟨v, hv_pos, rfl⟩

/-- Subtype-indexed infimum formula for the radial function of a positive continuous Wulff shape:
`radialFun (wulffShape f) u.1 =
  ⨅ v : {w : sphere (0 : E) 1 // 0 < ⟪u.1, w.1⟫}, f v.1 / ⟪u.1, v.1.1⟫`. -/
theorem radialFun_wulffShape_eq_ciInf {f : sphere (0 : E) 1 → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ v, 0 < f v) (u : sphere (0 : E) 1) :
    radialFun (wulffShape f) u.val =
      ⨅ v : {w : sphere (0 : E) 1 // 0 < ⟪u.val, w.val⟫}, f v.val / ⟪u.val, v.val.val⟫ := by
  rw [radialFun_wulffShape_eq_sInf hf_cont hf_pos u, iInf]
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq, mem_range, Subtype.exists]
  exact ⟨fun ⟨a, ha, hpos, heq⟩ ↦ ⟨a, ha, hpos, heq⟩,
    fun ⟨a, ha, hpos, heq⟩ ↦ ⟨a, ha, hpos, heq⟩⟩

/-- When `f : C(sphere (0 : E) 1, ℝ)` is strictly positive and even (`f (-u) = f u`), its bundled
Wulff body `wulffShapeBody f hf` is origin-symmetric. -/
theorem isOriginSymmetric_wulffShapeBody (f : C(sphere (0 : E) 1, ℝ)) (hf : ∀ u, 0 < f u)
    (heven : ∀ u, f (-u) = f u) :
    (wulffShapeBody f hf).IsOriginSymmetric := by
  rw [ConvexBody.isOriginSymmetric_iff]
  intro x hx
  rw [mem_wulffShapeBody_iff] at hx ⊢
  intro u
  have h := hx (-u)
  rwa [coe_neg_sphere, inner_neg_right, ← inner_neg_left, heven u] at h

end ProperSpace

section AlexandrovVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Alexandrov's Variational Lemma for Volume**: for any convex body `K : ConvexBody E` with
`0 ∈ interior (K : Set E)` and any continuous function `g : sphere (0 : E) 1 → ℝ`,
$$\left.\frac{d}{dt}\right|_{t=0} \mathrm{vol}([h_K + t g]) = \int_{S_E} g(u)\, dS_1(K, u).$$ -/
theorem hasDerivAt_volumeReal_wulffShape (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {g : sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    HasDerivAt
      (fun t : ℝ ↦ volume.real (wulffShape (fun u ↦ K.innerSupportFun u.val + t * g u)))
      (∫ u, g u ∂lpSurfaceAreaMeasure 1 K) 0 := by
  by_cases hnt : Nontrivial E
  · set n := Module.finrank ℝ E
    have hK_orig : IsOriginConvexBody (K : Set E) := (isOriginConvexBody_toConvexBody_iff K).mpr h0
    have hB_star : IsStarBody (closedBall (0 : E) 1) := isStarBody_closedBall zero_lt_one
    have hderiv_dmv := hasDerivAt_dualMixedVolume_wulffPerturb K h0 hB_star hg (n : ℝ)
    have hev_eq : (fun t : ℝ ↦ dualMixedVolume (n : ℝ) (wulffPerturb (K : Set E) g t)
        (closedBall (0 : E) 1)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ volume.real (wulffShape (fun u ↦ K.innerSupportFun u.val + t * g u)) := by
      filter_upwards [eventually_isOriginConvexBody_wulffPerturb hK_orig hg] with t ht_orig
      rw [dualMixedVolume_finrank_eq_volumeReal ht_orig.isStarBody]
      congr 1
      rw [wulffPerturb_def]
      congr 1; ext u; rw [supportFun_eq_innerSupportFun]
    have hderiv_eq : ((n : ℝ) * ∫ v, g v / K.innerSupportFun v.val
        ∂dualCurvatureMeasure (n : ℝ) K (closedBall (0 : E) 1)) =
        ∫ u, g u ∂lpSurfaceAreaMeasure 1 K := by
      rw [lpSurfaceAreaMeasure_def, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
        lpDualCurvatureMeasure_def]
      have hd_meas : Measurable (fun v : sphere (0 : E) 1 ↦
          ENNReal.ofReal (K.innerSupportFun v.val ^ (-(1 : ℝ)))) :=
        (continuous_innerSupportFun_sphere_rpow_aux K h0 (-1)).measurable.ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul hd_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      have hpos := innerSupportFun_pos_of_zero_mem_int K h0 v
      simp only [smul_eq_mul, rpow_neg_one, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
        div_eq_mul_inv]
      ring
    rw [← hderiv_eq]
    exact hderiv_dmv.congr_of_eventuallyEq hev_eq.symm
  · have hemp : IsEmpty (sphere (0 : E) 1) := by
      rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨fun u ↦ by
        have h1 := norm_eq_of_mem_sphere u
        rw [Subsingleton.elim u.val 0, norm_zero] at h1
        norm_num at h1⟩
    have hfun : (fun t : ℝ ↦ volume.real (wulffShape (fun u ↦ K.innerSupportFun u.val + t * g u))) =
        fun _ : ℝ ↦ volume.real (univ : Set E) := by
      ext t; congr 1; ext x; simp only [mem_wulffShape_iff, mem_univ, iff_true]
      exact fun u ↦ hemp.elim u
    rw [hfun, integral_of_isEmpty]
    exact hasDerivAt_const 0 _

end AlexandrovVariation

end WulffRadialAndVariation

/-! ### Section 2: Radon–Nikodym calculus and bridge to classical surface area measure -/

section ClassicalSurfaceAreaBridge

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Radon–Nikodym relation between the $L_p$ surface area measure and the classical ($p = 1$)
surface area measure for a convex body containing `0` in its interior:
$$dS_p(K, u) = h_K(u)^{1 - p}\, dS_1(K, u).$$ -/
theorem lpSurfaceAreaMeasure_eq_withDensity_one (p : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    lpSurfaceAreaMeasure p K =
      (lpSurfaceAreaMeasure 1 K).withDensity
        (fun u ↦ ENNReal.ofReal (K.innerSupportFun u.val ^ (1 - p))) := by
  have hm1 : Measurable (fun v : sphere (0 : E) 1 ↦
      ENNReal.ofReal (K.innerSupportFun v.val ^ (-(1 : ℝ)))) :=
    (continuous_innerSupportFun_sphere_rpow_aux K h0 (-1)).measurable.ennreal_ofReal
  have hm2 : Measurable (fun u : sphere (0 : E) 1 ↦
      ENNReal.ofReal (K.innerSupportFun u.val ^ (1 - p))) :=
    (continuous_innerSupportFun_sphere_rpow_aux K h0 (1 - p)).measurable.ennreal_ofReal
  rw [lpSurfaceAreaMeasure_def, lpSurfaceAreaMeasure_def, withDensity_smul_measure,
    lpDualCurvatureMeasure_def, lpDualCurvatureMeasure_def,
    ← withDensity_mul _ hm1 hm2]
  congr 1
  refine withDensity_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hpos := innerSupportFun_pos_of_zero_mem_int K h0 u
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (rpow_nonneg hpos.le _), ← rpow_add hpos]
  congr 2; ring

/-- Integration against `lpSurfaceAreaMeasure p K` equals integration against
`lpSurfaceAreaMeasure 1 K` weighted by $h_K(u)^{1 - p}$. -/
theorem integral_lpSurfaceAreaMeasure_eq_integral_one (p : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (φ : sphere (0 : E) 1 → ℝ) :
    ∫ u, φ u ∂lpSurfaceAreaMeasure p K =
      ∫ u, φ u * K.innerSupportFun u.val ^ (1 - p) ∂lpSurfaceAreaMeasure 1 K := by
  rw [lpSurfaceAreaMeasure_eq_withDensity_one p K h0,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_innerSupportFun_sphere_rpow_aux K h0 (1 - p)).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hpos := innerSupportFun_pos_of_zero_mem_int K h0 u
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (rpow_nonneg hpos.le _), mul_comm]

/-- Volume identity for $S_p(K, \cdot)$:
$\frac{1}{\dim E} \int_{S_E} h_K(u)^p \, dS_p(K, u) = \mathrm{vol}(K)$ when `E` is nontrivial and
`0 ∈ interior K`. -/
theorem inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self [Nontrivial E] (p : ℝ)
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u, K.innerSupportFun u.val ^ p ∂lpSurfaceAreaMeasure p K =
      volume.real (K : Set E) := by
  set n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hB : IsStarBody (closedBall (0 : E) 1) := isStarBody_closedBall zero_lt_one
  have hK_star : IsStarBody (K : Set E) :=
    ((isOriginConvexBody_toConvexBody_iff K).mpr h0).isStarBody
  have hsupp_meas : AEStronglyMeasurable
      (fun v : sphere (0 : E) 1 ↦ K.innerSupportFun v.val ^ p)
      (lpDualCurvatureMeasure p (n : ℝ) K (closedBall (0 : E) 1)) :=
    (continuous_innerSupportFun_sphere_rpow_aux K h0 p).aestronglyMeasurable
  rw [lpSurfaceAreaMeasure_def, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul,
    integral_lpDualCurvatureMeasure p (n : ℝ) K h0 hB hsupp_meas]
  have hintegrand : (fun u : sphere (0 : E) 1 ↦
      K.innerSupportFun (radialGaussMap K u).val ^ p *
        K.innerSupportFun (radialGaussMap K u).val ^ (-p) *
        (radialFun (K : Set E) u.val ^ (n : ℝ) *
          radialFun (closedBall (0 : E) 1) u.val ^ ((n : ℝ) - (n : ℝ)))) =
      fun u ↦ radialFun (K : Set E) u.val ^ (n : ℝ) := funext fun u ↦ by
    have hpos := innerSupportFun_pos_of_zero_mem_int K h0 (radialGaussMap K u)
    rw [← rpow_add hpos, add_neg_cancel, rpow_zero, one_mul, sub_self, rpow_zero, mul_one]
  rw [hintegrand]
  have hdmv := dualMixedVolume_finrank_eq_volumeReal hK_star (closedBall (0 : E) 1)
  rw [dualMixedVolume_def] at hdmv
  simpa [n] using hdmv

/-- Antipodal invariance (evenness) of `lpSurfaceAreaMeasure p K` for any origin-symmetric convex
body `K`. -/
theorem lpSurfaceAreaMeasure_map_neg_of_isOriginSymmetric (p : ℝ) {K : ConvexBody E}
    (hK : K.IsOriginSymmetric) :
    (lpSurfaceAreaMeasure p K).map Neg.neg = lpSurfaceAreaMeasure p K := by
  by_cases h0 : (0 : E) ∈ interior (K : Set E)
  · let g : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hg_K : K.map g.toContinuousLinearMap = K := by
      ext x
      simp only [ConvexBody.coe_map, Set.mem_image, g]
      change (∃ y ∈ (K : Set E), -y = x) ↔ x ∈ (K : Set E)
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hK.neg_mem hy, fun hx ↦ ⟨-x, hK.neg_mem hx, neg_neg x⟩⟩
    have hg_B : g '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
      ext x; simp [g]
    have hg_sph : (toHomeomorphSphere g : sphere (0 : E) 1 → sphere (0 : E) 1) = Neg.neg := by
      ext u; rfl
    have hneg_meas : AEMeasurable (Neg.neg : sphere (0 : E) 1 → sphere (0 : E) 1)
        (lpDualCurvatureMeasure p (Module.finrank ℝ E : ℝ) K (closedBall (0 : E) 1)) :=
      (continuous_neg :
        Continuous (Neg.neg : sphere (0 : E) 1 → sphere (0 : E) 1)).measurable.aemeasurable
    rw [lpSurfaceAreaMeasure_def, Measure.map_smul _ hneg_meas, ← hg_sph,
      ← lpDualCurvatureMeasure_map_linearIsometryEquiv p (Module.finrank ℝ E : ℝ) K h0
        (closedBall (0 : E) 1) g, hg_K, hg_B, ← lpSurfaceAreaMeasure_def]
  · have hzero : lpSurfaceAreaMeasure p K = 0 := by
      rw [lpSurfaceAreaMeasure_def, lpDualCurvatureMeasure_def,
        dualCurvatureMeasure_of_notMem _ K h0]
      simp
    rw [hzero, Measure.map_zero]

end GeneralSpace

/-- **Identification of $S_1(K, \cdot)$ with classical top-degree area measure
$S_{n-1}(K, \cdot)$**: for `1 ≤ n` and any convex body `K` in `EuclideanSpace ℝ (Fin n)` with
`0 ∈ interior (K : Set _)`,
`Convex.lpSurfaceAreaMeasure 1 K = ConvexBody.areaMeasure (n - 1) K`. -/
theorem lpSurfaceAreaMeasure_one_eq_areaMeasure {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    lpSurfaceAreaMeasure 1 K = ConvexBody.areaMeasure (n - 1) K := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Fact (1 ≤ n) := ⟨hn⟩
  have : IsFiniteMeasure (lpSurfaceAreaMeasure 1 K) := isFiniteMeasure_lpSurfaceAreaMeasure 1 K
  refine ConvexBody.measure_eq_of_integral_innerSupportFun_eq fun L ↦ ?_
  have hd_wulff : HasDerivWithinAt
      (fun t : ℝ ↦
        volume.real (wulffShape (fun u ↦ K.innerSupportFun u.val + t * L.innerSupportFun u.val)))
      (∫ u, L.innerSupportFun u.val ∂lpSurfaceAreaMeasure 1 K) (Ici 0) 0 :=
    (hasDerivAt_volumeReal_wulffShape K h0 (continuous_innerSupportFun_sphere L)).hasDerivWithinAt
  have heq_Ici : ∀ t ∈ Ici (0 : ℝ),
      volume.real (wulffShape (fun u ↦ K.innerSupportFun u.val + t * L.innerSupportFun u.val)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * mixedVolumePair k (L : Set E) (K : Set E) * t ^ k := by
    intro t (ht : 0 ≤ t)
    have hw : wulffShape (fun u : sphere (0 : E) 1 ↦
        K.innerSupportFun u.val + t * L.innerSupportFun u.val) =
        (((t • L + (1 : ℝ) • K : ConvexBody E) : Set E)) := by
      rw [← wulffShape_innerSupportFun_eq (t • L + (1 : ℝ) • K)]
      congr 1; ext u
      rw [ConvexBody.innerSupportFun_add, ConvexBody.innerSupportFun_smul ht,
        ConvexBody.innerSupportFun_smul zero_le_one, one_mul, add_comm]
    rw [hw, volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair L K ht zero_le_one]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpoly_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * mixedVolumePair k (L : Set E) (K : Set E) * t ^ k)
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * mixedVolumePair k (L : Set E) (K : Set E) *
          ((k : ℝ) * (0 : ℝ) ^ (k - 1))) 0 := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    simpa using (hasDerivAt_pow k (0 : ℝ)).const_mul
      ((n.choose k : ℝ) * mixedVolumePair k (L : Set E) (K : Set E))
  have hsum_eval : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * mixedVolumePair k (L : Set E) (K : Set E) *
        ((k : ℝ) * (0 : ℝ) ^ (k - 1))) =
      (n : ℝ) * mixedVolumePair 1 (L : Set E) (K : Set E) := by
    have hsplit : Finset.range (n + 1) =
        insert 0 (insert 1 ((Finset.range (n + 1)).filter fun k ↦ 2 ≤ k)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : (∑ x ∈ (Finset.range (n + 1)).filter (fun k ↦ 2 ≤ k),
        (n.choose x : ℝ) * mixedVolumePair x (L : Set E) (K : Set E) *
          ((x : ℝ) * (0 : ℝ) ^ (x - 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      rw [zero_pow (by omega), mul_zero, mul_zero]
    rw [hrest]
    simp [Nat.choose_one_right]
  rw [hsum_eval] at hpoly_deriv
  have hd_poly : HasDerivWithinAt
      (fun t : ℝ ↦
        volume.real (wulffShape (fun u ↦ K.innerSupportFun u.val + t * L.innerSupportFun u.val)))
      ((n : ℝ) * mixedVolumePair 1 (L : Set E) (K : Set E)) (Ici 0) 0 :=
    hpoly_deriv.hasDerivWithinAt.congr heq_Ici (heq_Ici 0 self_mem_Ici)
  have heq_deriv := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hd_wulff hd_poly
  have hmq :
      mixedVolumePair 1 (L : Set E) (K : Set E) = ConvexBody.mixedQuermassintegral 0 K L := by
    rw [mixedVolumePair_def, ConvexBody.mixedQuermassintegral_def]
    let σ := Equiv.swap (⟨0, hn⟩ : Fin n) ⟨n - 1, by omega⟩
    let B : Fin n → ConvexBody E := fun r ↦
      if r.val + 0 + 1 < n then K else if r.val + 0 + 1 = n then L else ConvexBody.closedUnitBall E
    have hperm : (fun r : Fin n ↦ if (r : ℕ) < 1 then (L : Set E) else (K : Set E)) =
        fun r : Fin n ↦ ((B (σ r) : ConvexBody E) : Set E) := by
      funext r
      by_cases hr0 : r = ⟨0, hn⟩
      · subst hr0
        rw [show σ ⟨0, hn⟩ = ⟨n - 1, by omega⟩ from Equiv.swap_apply_left _ _]
        have h2 : (n - 1) + 0 + 1 = n := by omega
        simp [B, h2]
      · have hr_ne0 : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        have hval0 : ¬ (r.val < 1) := by omega
        by_cases hrn : r = ⟨n - 1, by omega⟩
        · rw [hrn, show σ ⟨n - 1, by omega⟩ = ⟨0, hn⟩ from Equiv.swap_apply_right _ _]
          by_cases hn1 : n = 1
          · exact False.elim (hr_ne0 (by omega))
          · have hlt : 0 + 0 + 1 < n := by omega
            have hrn_lt : ¬ ((n - 1) < 1) := by omega
            simp [B, hrn_lt, hlt]
        · have hr_ne_last : r.val ≠ n - 1 := fun h ↦ hrn (Fin.ext h)
          have hr_lt : r.val < n := r.isLt
          rw [show σ r = r from Equiv.swap_apply_of_ne_of_ne hr0 hrn]
          simp [B, hval0, show r.val + 0 + 1 < n from by omega]
    rw [hperm, ← ConvexBody.mixedVolume_eq_convex_mixedVolume (fun r ↦ B (σ r))]
    exact ConvexBody.mixedVolume_comp_perm B σ
  have harea := ConvexBody.mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n)
    hn le_rfl K L
  rw [Nat.sub_self] at harea
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [heq_deriv, hmq, harea, mul_inv_cancel_left₀ hn_ne]

section TransportFromEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Transport of Haar volume and `lpSurfaceAreaMeasure` along the standard orthonormal basis
isomorphism `Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
theorem exists_pos_smul_euclidean_transport :
    let n := Module.finrank ℝ E
    let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
    ∃ c : ℝ≥0, 0 < c ∧
      (∀ S : Set E, volume.real S = (c : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Φ '' S)) ∧
      (∀ (p : ℝ) (K : ConvexBody E), (0 : E) ∈ interior (K : Set E) →
        (lpSurfaceAreaMeasure p K).map
            (Subtype.map Φ fun x hx ↦ by simpa using hx :
              sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
          (c : ℝ≥0∞) • lpSurfaceAreaMeasure p (K.map Φ.toContinuousLinearMap)) := by
  let n := Module.finrank ℝ E
  let F := EuclideanSpace ℝ (Fin n)
  let Φ : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr
  let sΦ : sphere (0 : E) 1 → sphere (0 : F) 1 := Subtype.map Φ fun x hx ↦ by simpa using hx
  have hsΦ_meas : Measurable sΦ := Φ.continuous.measurable.subtype_map _
  let μF : Measure F := (volume : Measure E).map Φ
  have hμF_haar : μF.IsAddHaarMeasure :=
    (Φ.toLinearEquiv : E ≃+ F).isAddHaarMeasure_map volume Φ.continuous Φ.symm.continuous
  set c : ℝ≥0 := Measure.addHaarScalarFactor μF (volume : Measure F)
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μF (volume : Measure F)
  have hμF_eq : μF = c • (volume : Measure F) :=
    Measure.isAddLeftInvariant_eq_smul μF (volume : Measure F)
  refine ⟨c, hc_pos, ?_, ?_⟩
  · intro S
    have hpre : Φ ⁻¹' (Φ '' S) = S := Φ.injective.preimage_image S
    have hmap_S : (volume : Measure E) S = μF (Φ '' S) := by
      change (volume : Measure E) S =
        ((volume : Measure E).map Φ.toHomeomorph.toMeasurableEquiv) (Φ '' S)
      rw [Φ.toHomeomorph.toMeasurableEquiv.map_apply (Φ '' S)]
      exact congrArg (volume : Measure E) hpre.symm
    rw [Measure.real, hmap_S, hμF_eq, smul_apply, ENNReal.toReal_smul, NNReal.smul_def,
      ← Measure.real]
    rfl
  · intro p K h0
    have h0' : (0 : F) ∈ interior (K.map Φ.toContinuousLinearMap : Set F) := by
      rw [ConvexBody.coe_map]
      exact zero_mem_interior_homeomorph_image_aux Φ.toHomeomorph (map_zero Φ) h0
    have htoSph : ((volume : Measure E).toSphere).map sΦ =
        (c : ℝ≥0∞) • (volume : Measure F).toSphere := by
      have h1 : ((volume : Measure E).toSphere).map sΦ = μF.toSphere :=
        Φ.map_toSphere (volume : Measure E)
      rw [h1]
      ext s hs
      rw [Measure.toSphere_apply' μF hs, smul_apply,
        Measure.toSphere_apply' (volume : Measure F) hs, hμF_eq, smul_apply,
        smul_eq_mul, mul_left_comm]
      rfl
    let K' : ConvexBody F := K.map Φ.toContinuousLinearMap
    have hdim : Module.finrank ℝ F = n := finrank_euclideanSpace_fin
    have hsΦ_emb : MeasurableEmbedding sΦ := by
      let sΦ_homeo : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
        { toFun := sΦ
          invFun := Subtype.map Φ.symm fun y hy ↦ by simpa using hy
          left_inv := fun u ↦ Subtype.ext (Φ.symm_apply_apply u.val)
          right_inv := fun v ↦ Subtype.ext (Φ.apply_symm_apply v.val)
          continuous_toFun := Φ.continuous.subtype_map _
          continuous_invFun := Φ.symm.continuous.subtype_map _ }
      exact sΦ_homeo.measurableEmbedding
    have hdcm : (dualCurvatureMeasure (n : ℝ) K (closedBall (0 : E) 1)).map sΦ =
        (c : ℝ≥0∞) • dualCurvatureMeasure (n : ℝ) K' (closedBall (0 : F) 1) := by
      let wE : sphere (0 : E) 1 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((n : ℝ)⁻¹ *
        (radialFun (K : Set E) u.val ^ (n : ℝ) *
          radialFun (closedBall (0 : E) 1) u.val ^ ((n : ℝ) - (n : ℝ))))
      let wF : sphere (0 : F) 1 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((Module.finrank ℝ F : ℝ)⁻¹ *
        (radialFun (K' : Set F) u.val ^ (n : ℝ) *
          radialFun (closedBall (0 : F) 1) u.val ^ ((Module.finrank ℝ F : ℝ) - (n : ℝ))))
      have hw_comp : wF ∘ sΦ = wE := by
        ext u; simp only [Function.comp_apply, wF, wE, hdim, sub_self, rpow_zero, mul_one]
        have hrad : radialFun (K' : Set F) (Φ u.val) = radialFun (K : Set E) u.val := by
          rw [ConvexBody.coe_map]
          change radialFun (Φ '' (K : Set E)) (Φ u.val) = radialFun (K : Set E) u.val
          rw [radialFun_def, radialFun_def]
          congr 1; ext t; simp [← map_smul, Φ.injective.eq_iff]
        rw [show (sΦ u).val = Φ u.val from rfl, hrad]
      have hwd_map : (((volume : Measure E).toSphere).withDensity wE).map sΦ =
          (c : ℝ≥0∞) • ((volume : Measure F).toSphere).withDensity wF := by
        ext η hη
        rw [Measure.map_apply hsΦ_meas hη, withDensity_apply _ (hsΦ_meas hη), smul_apply,
          withDensity_apply _ hη, ← lintegral_indicator (hsΦ_meas hη), ← lintegral_indicator hη,
          ← lintegral_smul_measure, ← htoSph, hsΦ_emb.lintegral_map]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : sΦ u ∈ η
        · rw [indicator_of_mem hu, indicator_of_mem (mem_preimage.mpr hu)]
          exact (congrFun hw_comp u).symm
        · rw [indicator_of_notMem hu, indicator_of_notMem (fun h ↦ hu (mem_preimage.mp h))]
      have hae_rgm : ∀ᵐ u ∂(volume : Measure E).toSphere,
          sΦ (radialGaussMap K u) = radialGaussMap K' (sΦ u) := by
        filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
        have hnor_E : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) (radialGaussMap K u).val :=
          isOuterNormal_radialGaussMap K h0 u
        have hnor_F : K'.IsOuterNormal (radialBoundaryMap (K' : Set F) (sΦ u))
            (sΦ (radialGaussMap K u)).val := by
          rw [ConvexBody.isOuterNormal_iff] at hnor_E ⊢
          have hrb : radialBoundaryMap (K' : Set F) (sΦ u) =
              Φ (radialBoundaryMap (K : Set E) u) := by
            rw [radialBoundaryMap_def, radialBoundaryMap_def, ConvexBody.coe_map]
            change radialFun (Φ '' (K : Set E)) (Φ u.val) • Φ u.val = _
            have hrad : radialFun (Φ '' (K : Set E)) (Φ u.val) = radialFun (K : Set E) u.val := by
              rw [radialFun_def, radialFun_def]; congr 1; ext t
              simp [← map_smul, Φ.injective.eq_iff]
            rw [hrad, map_smul]
          refine ⟨?_, norm_eq_of_mem_sphere _, fun y hy ↦ ?_⟩
          · rw [hrb, ConvexBody.coe_map]
            change Φ (radialBoundaryMap (K : Set E) u) ∈ frontier (Φ.toHomeomorph '' (K : Set E))
            rw [← Φ.toHomeomorph.image_frontier]
            exact mem_image_of_mem _ hnor_E.1
          · rw [ConvexBody.coe_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            rw [hrb]
            change ⟪Φ (radialGaussMap K u).val, Φ x⟫ ≤
              ⟪Φ (radialGaussMap K u).val, Φ (radialBoundaryMap (K : Set E) u)⟫
            rw [Φ.inner_map_map, Φ.inner_map_map]
            exact hnor_E.2.2 x hx
        have hdiff_F : DifferentiableAt ℝ (radialExt (K' : Set F)) (sΦ u).val := by
          have hfun : radialExt (K' : Set F) = radialExt (K : Set E) ∘ Φ.symm := funext fun y ↦ by
            rw [Function.comp_apply, radialExt_def, radialExt_def, radialFun_def, radialFun_def,
              ConvexBody.coe_map]
            congr 1; ext t
            have hsm : t • (‖Φ.symm y‖⁻¹ • Φ.symm y) = Φ.symm (t • (‖y‖⁻¹ • y)) := by
              rw [map_smul, map_smul, Φ.symm.norm_map]
            change (0 ≤ t ∧ t • (‖y‖⁻¹ • y) ∈ Φ '' (K : Set E)) ↔
              (0 ≤ t ∧ t • (‖Φ.symm y‖⁻¹ • Φ.symm y) ∈ (K : Set E))
            rw [hsm]
            exact ⟨fun ⟨ht, ⟨z, hz, hzy⟩⟩ ↦ ⟨ht, by simpa [← hzy] using hz⟩,
              fun ⟨ht, hz⟩ ↦ ⟨ht, _, hz, Φ.apply_symm_apply _⟩⟩
          rw [hfun]
          change DifferentiableAt ℝ (radialExt (K : Set E) ∘ Φ.symm) (Φ u.val)
          exact (Φ.symm_apply_apply u.val ▸ hu).comp (Φ u.val)
            Φ.symm.toLinearEquiv.toContinuousLinearEquiv.differentiableAt
        exact (radialGaussMap_eq_of_isOuterNormal K' h0' hdiff_F hnor_F).symm
      have hm_E := aemeasurable_radialGaussMap K h0
      have hm_F := aemeasurable_radialGaussMap K' h0'
      rw [dualCurvatureMeasure_def (n : ℝ) K h0 (closedBall (0 : E) 1),
        dualCurvatureMeasure_def (n : ℝ) K' h0' (closedBall (0 : F) 1),
        Measure.map_map hsΦ_meas hm_E.measurable_mk]
      have hae_mk : (sΦ ∘ hm_E.mk (radialGaussMap K))
          =ᵐ[((volume : Measure E).toSphere).withDensity wE]
          (hm_F.mk (radialGaussMap K') ∘ sΦ) := by
        apply (withDensity_absolutelyContinuous _ _).ae_eq
        have hmk_F : ∀ᵐ w ∂((volume : Measure E).toSphere).map sΦ,
            radialGaussMap K' w = hm_F.mk (radialGaussMap K') w := by
          rw [htoSph, ae_iff, smul_apply, ae_iff.mp hm_F.ae_eq_mk, smul_zero]
        have hstep1 : (sΦ ∘ hm_E.mk (radialGaussMap K)) =ᵐ[(volume : Measure E).toSphere]
            (sΦ ∘ radialGaussMap K) :=
          hm_E.ae_eq_mk.symm.mono fun _ hu ↦ congrArg sΦ hu
        have hstep2 : (sΦ ∘ radialGaussMap K) =ᵐ[(volume : Measure E).toSphere]
            (radialGaussMap K' ∘ sΦ) := hae_rgm
        have hstep3 : (radialGaussMap K' ∘ sΦ) =ᵐ[(volume : Measure E).toSphere]
            (hm_F.mk (radialGaussMap K') ∘ sΦ) :=
          ae_of_ae_map hsΦ_meas.aemeasurable hmk_F
        exact hstep1.trans (hstep2.trans hstep3)
      rw [Measure.map_congr hae_mk, ← Measure.map_map hm_F.measurable_mk hsΦ_meas, hwd_map,
        Measure.map_smul _ hm_F.measurable_mk.aemeasurable]
    rw [lpSurfaceAreaMeasure_def, lpSurfaceAreaMeasure_def, hdim,
      Measure.map_smul _ hsΦ_meas.aemeasurable, lpDualCurvatureMeasure_def,
      lpDualCurvatureMeasure_def, smul_comm (c : ℝ≥0∞) (n : ℝ≥0∞)]
    congr 1
    ext η hη
    rw [Measure.map_apply hsΦ_meas hη, withDensity_apply _ (hsΦ_meas hη), smul_apply,
      withDensity_apply _ hη, ← lintegral_indicator (hsΦ_meas hη), ← lintegral_indicator hη,
      ← lintegral_smul_measure, ← hdcm, hsΦ_emb.lintegral_map]
    refine lintegral_congr fun v ↦ ?_
    have hsupp : K'.innerSupportFun (sΦ v).val = K.innerSupportFun v.val := by
      rw [← supportFun_eq_innerSupportFun, ← supportFun_eq_innerSupportFun, ConvexBody.coe_map,
        supportFun_def, supportFun_def]
      change sSup ((fun x ↦ ⟪x, Φ v.val⟫) '' (Φ '' (K : Set E))) =
        sSup ((fun x ↦ ⟪x, v.val⟫) '' (K : Set E))
      congr 1; ext r; simp only [mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by simpa [Φ.inner_map_map] using hr⟩,
        fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by simpa [Φ.inner_map_map] using hr⟩⟩
    by_cases hv : sΦ v ∈ η
    · rw [indicator_of_mem hv, indicator_of_mem (mem_preimage.mpr hv), hsupp]
    · rw [indicator_of_notMem hv, indicator_of_notMem (fun h ↦ hv (mem_preimage.mp h))]

/-- Centroid balance of `lpSurfaceAreaMeasure 1 K`:
$$\int_{S_E} u \, dS_1(K, u) = 0$$
for every convex body `K : ConvexBody E` (requiring no interior or dimension assumptions). -/
@[simp]
theorem integral_coe_lpSurfaceAreaMeasure_one_eq_zero (K : ConvexBody E) :
    ∫ u : sphere (0 : E) 1, (u : E) ∂lpSurfaceAreaMeasure 1 K = 0 := by
  by_cases hnt : Nontrivial E
  · by_cases h0 : (0 : E) ∈ interior (K : Set E)
    · set n := Module.finrank ℝ E
      have hn : 1 ≤ n := Module.finrank_pos
      let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
      let sΦ : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        Subtype.map Φ fun x hx ↦ by simpa using hx
      have hsΦ_meas : Measurable sΦ := Φ.continuous.measurable.subtype_map _
      have : IsFiniteMeasure (lpSurfaceAreaMeasure 1 K) := isFiniteMeasure_lpSurfaceAreaMeasure 1 K
      obtain ⟨c, _, _, hmap⟩ := exists_pos_smul_euclidean_transport (E := E)
      have hmap1 := hmap 1 K h0
      have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈
          interior (K.map Φ.toContinuousLinearMap : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [ConvexBody.coe_map]
        exact zero_mem_interior_homeomorph_image_aux Φ.toHomeomorph (map_zero Φ) h0
      rw [lpSurfaceAreaMeasure_one_eq_areaMeasure hn _ h0'] at hmap1
      apply Φ.injective
      rw [map_zero]
      have hlin : Φ (∫ u : sphere (0 : E) 1, (u : E) ∂lpSurfaceAreaMeasure 1 K) =
          ∫ u : sphere (0 : E) 1, (sΦ u : EuclideanSpace ℝ (Fin n))
            ∂lpSurfaceAreaMeasure 1 K := by
        have hcomp_int : Integrable (fun u : sphere (0 : E) 1 ↦ (u : E))
            (lpSurfaceAreaMeasure 1 K) := by
          have : CompactSpace (sphere (0 : E) 1) :=
            isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
          exact (continuous_subtypeVal : Continuous (fun u : sphere (0 : E) 1 ↦
            (u : E))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simpa [sΦ] using (Φ.toContinuousLinearMap.integral_comp_comm hcomp_int).symm
      rw [hlin, ← integral_map hsΦ_meas.aemeasurable
        (continuous_subtypeVal : Continuous (fun w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (w : EuclideanSpace ℝ (Fin n)))).aestronglyMeasurable,
        hmap1, integral_smul_measure, ConvexBody.integral_coe_areaMeasure_eq_zero, smul_zero]
    · have hzero : lpSurfaceAreaMeasure 1 K = 0 := by
        rw [lpSurfaceAreaMeasure_def, lpDualCurvatureMeasure_def,
          dualCurvatureMeasure_of_notMem _ K h0]
        simp
      rw [hzero, integral_zero_measure]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- For every `p : ℝ`, every convex body `K : ConvexBody E` with `0 ∈ interior (K : Set E)`, and
every unit direction `v : sphere (0 : E) 1`, `lpSurfaceAreaMeasure p K` assigns nonzero mass to the
complement `{u | ⟪u.1, v.1⟫ ≠ 0}` of the great subsphere orthogonal to `v`. -/
theorem lpSurfaceAreaMeasure_inner_ne_zero_ne_zero (p : ℝ) {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) (v : sphere (0 : E) 1) :
    lpSurfaceAreaMeasure p K {u : sphere (0 : E) 1 | ⟪u.val, v.val⟫ ≠ 0} ≠ 0 := by
  have : Nontrivial E := ⟨⟨v.val, 0, ne_zero_of_sphere_unit v⟩⟩
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  let sΦ : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map Φ fun x hx ↦ by simpa using hx
  have hsΦ_meas : Measurable sΦ := Φ.continuous.measurable.subtype_map _
  obtain ⟨c, hc_pos, _, hmap⟩ := exists_pos_smul_euclidean_transport (E := E)
  have hmap1 := hmap 1 K h0
  have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (K.map Φ.toContinuousLinearMap : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [ConvexBody.coe_map]
    exact zero_mem_interior_homeomorph_image_aux Φ.toHomeomorph (map_zero Φ) h0
  rw [lpSurfaceAreaMeasure_one_eq_areaMeasure hn _ h0'] at hmap1
  let sE : Set (sphere (0 : E) 1) := {u | ⟪u.val, v.val⟫ ≠ 0}
  let vF : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := sΦ v
  let sF : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := {w | ⟪w.val, vF.val⟫ ≠ 0}
  have hsF_meas : MeasurableSet sF :=
    (isOpen_ne_fun (continuous_subtypeVal.inner continuous_const) continuous_const).measurableSet
  have hpre : sΦ ⁻¹' sF = sE := by
    ext u
    simp only [mem_preimage, sF, sE, mem_ofPred_eq, vF, sΦ, Subtype.map, Φ.inner_map_map]
  have hsE_meas : MeasurableSet sE := hpre ▸ hsΦ_meas hsF_meas
  have hs1_ne : lpSurfaceAreaMeasure 1 K sE ≠ 0 := by
    rw [← hpre, ← Measure.map_apply hsΦ_meas hsF_meas, hmap1,
      smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hc_pos.ne')
      (ConvexBody.areaMeasure_inner_ne_zero_ne_zero_of_nonempty_interior hn ⟨0, h0'⟩ vF)
  intro hp_zero
  rw [lpSurfaceAreaMeasure_eq_withDensity_one p K h0, withDensity_apply _ hsE_meas,
    setLIntegral_eq_zero_iff hsE_meas
      (continuous_innerSupportFun_sphere_rpow_aux K h0 (1 - p)).measurable.ennreal_ofReal]
    at hp_zero
  have hae_false : ∀ᵐ u ∂(lpSurfaceAreaMeasure 1 K).restrict sE, False := by
    filter_upwards [ae_restrict_of_ae hp_zero, ae_restrict_mem hsE_meas] with u hu hmem
    have hpos := rpow_pos_of_pos (innerSupportFun_pos_of_zero_mem_int K h0 u) (1 - p)
    exact (ENNReal.ofReal_pos.mpr hpos).ne' (hu hmem)
  rw [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hae_false
  exact hs1_ne hae_false

end TransportFromEuclidean

end ClassicalSurfaceAreaBridge

end Convex

end
