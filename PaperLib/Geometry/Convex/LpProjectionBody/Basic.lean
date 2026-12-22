module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Convex.Tomography.CauchySurfaceArea
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lutwak--Yang--Zhang $L_p$-Projection Bodies

This module develops the foundational theory of Lutwak--Yang--Zhang $L_p$-projection bodies
$\Pi_p K$ for convex bodies $K$ in a finite-dimensional real inner product space $E$ with
$0 \in \mathrm{int}(K)$:

- **Support functional**: `ConvexBody.lpProjectionSupport`, defined for $p \in \mathbb{R}$ and
  $u \in E$ via the reduced-boundary integral
  $$h_{\Pi_p K}(u) = \left(\frac{1}{2} \int_{\partial^* K} |\langle u, \nu_K(x) \rangle|^p
    \, h_K(\nu_K(x))^{1 - p} \, \mathrm{d}|D\chi_K|(x)\right)^{1/p}.$$
- **Analytic and geometric properties**: nonnegativity (`lpProjectionSupport_nonneg`),
  $p$-th power identity (`lpProjectionSupport_rpow`), evenness (`lpProjectionSupport_neg`),
  positive homogeneity (`lpProjectionSupport_smul`), identification at $p = 1$ with the
  $(n - 1)$-dimensional projection area (`lpProjectionSupport_one_eq_projArea`), Minkowski
  subadditivity (`lpProjectionSupport_add_le`), continuity (`continuous_lpProjectionSupport`),
  and uniform norm comparability on nontrivial spaces (`exists_bounds_lpProjectionSupport`,
  `lpProjectionSupport_pos_of_ne_zero`).
- **Polar and primal $L_p$-projection bodies**: `ConvexBody.lpProjectionPolarBody`
  ($\Pi_p^* K = \{u \in E \mid h_{\Pi_p K}(u) \le 1\}$) and `ConvexBody.lpProjectionBody`
  ($\Pi_p K = (\Pi_p^* K)^\circ$), together with the gauge identity
  `gauge_lpProjectionPolarBody_eq`, support-function identification
  `innerSupportFun_lpProjectionBody`, and central symmetry `neg_mem_lpProjectionBody_iff`.

## Main declarations

- `ConvexBody.lpProjectionSupport`, `ConvexBody.lpProjectionPolarBody`,
  `ConvexBody.lpProjectionBody`: Lutwak--Yang--Zhang $L_p$-projection support functional, polar
  $L_p$-projection body, and $L_p$-projection body.
- `ConvexBody.lpProjectionSupport_one_eq_projArea`, `ConvexBody.lpProjectionSupport_add_le`,
  `ConvexBody.continuous_lpProjectionSupport`, `ConvexBody.lpProjectionSupport_pos_of_ne_zero`,
  `ConvexBody.innerSupportFun_lpProjectionBody`: analytic and geometric properties of $\Pi_p K$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Pointwise Topology

namespace ConvexBody

/-! ### Private BV and support-function helpers -/

section InnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_innerSupportFun [CompleteSpace E] (K : ConvexBody E) :
    Continuous K.innerSupportFun := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
      K.innerSupportFun :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.dist_eq, dist_eq_norm, K.innerSupportFun_eq_supportFun_toDual,
        K.innerSupportFun_eq_supportFun_toDual]
      have h := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E u)
        (InnerProductSpace.toDual ℝ E v)
      rwa [← map_sub, LinearIsometryEquiv.norm_map] at h
  exact hlip.continuous

private lemma innerSupportFun_pos_of_zero_mem_interior {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) {u : E} (hu : u ≠ 0) :
    0 < K.innerSupportFun u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hmem : ((r / 2) * ‖u‖⁻¹) • u ∈ (K : Set E) := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    linarith
  have hle := K.inner_le_innerSupportFun u hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < (r / 2) * ‖u‖⁻¹ * ‖u‖ ^ 2 := by positivity
  linarith

private lemma innerSupportFun_bounds_of_zero_mem_interior {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ u : E, ‖u‖ = 1 →
      r ≤ K.innerSupportFun u ∧ K.innerSupportFun u ≤ R := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  obtain ⟨R, hR, hKR⟩ := K.isBounded.exists_pos_norm_le
  refine ⟨r / 2, R, half_pos hr, hR, fun u hu ↦ ⟨?_, ?_⟩⟩
  · have hmem : (r / 2) • u ∈ (K : Set E) := by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
        hu, mul_one]
      linarith
    have hle := K.inner_le_innerSupportFun u hmem
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hle
  · refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    calc ⟪x, u⟫_ℝ ≤ |⟪x, u⟫_ℝ| := le_abs_self _
      _ ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      _ = ‖x‖ := by rw [hu, mul_one]
      _ ≤ R := hKR x hx

end InnerHelpers

section BVHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma locallyIntegrableOn_and_finite_variation (K : ConvexBody E) :
    LocallyIntegrableOn ((K : Set E).indicator (1 : E → ℝ)) (⊤ : Opens E) volume ∧
      (∀ C, IsCompact C → C ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, C ⊆ (U : Set E) ∧
          TauCeti.totalVariationOn volume U ((K : Set E).indicator 1) ≠ ∞) :=
  ⟨((integrableOn_const K.isCompact.measure_lt_top.ne).integrable_indicator
      K.isClosed.measurableSet).locallyIntegrable.locallyIntegrableOn _,
    fun C _ _ ↦ ⟨⊤, subset_univ C, by
      rw [← TauCeti.perimeter_def]; exact (K.convex.perimeter_lt_top K.isBounded).ne⟩⟩

private lemma isFiniteMeasure_variationMeasure (K : ConvexBody E) :
    IsFiniteMeasure (TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)) := by
  obtain ⟨hloc, hfin⟩ := locallyIntegrableOn_and_finite_variation K
  exact ⟨by
    rw [TauCeti.variationMeasure_univ hloc hfin, ← TauCeti.perimeter_def]
    exact K.convex.perimeter_lt_top K.isBounded⟩

private lemma ae_outerNormal_aestronglyMeasurable (K : ConvexBody E) :
    AEStronglyMeasurable (fun x : (⊤ : Opens E) ↦ TauCeti.outerNormal volume ⊤ (K : Set E) x)
      (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) :=
  TauCeti.measurable_polarDensity.neg.aestronglyMeasurable.congr
    (TauCeti.ae_outerNormal_eq.mono fun _ h ↦ h.symm)

private lemma integrable_lpProjectionIntegrand (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 0 ≤ p) (u : E) :
    Integrable
      (fun x : (⊤ : Opens E) ↦
        |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
          (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p))
      (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
  have := isFiniteMeasure_variationMeasure K
  obtain ⟨r, R, hr, hR, hbounds⟩ := innerSupportFun_bounds_of_zero_mem_interior hK
  have hmeas : AEStronglyMeasurable
      (fun x : (⊤ : Opens E) ↦
        |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
          (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p))
      (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
    have hν : Measurable (fun x : (⊤ : Opens E) ↦
        -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x) :=
      TauCeti.measurable_polarDensity.neg
    have h1 : Measurable (fun x : (⊤ : Opens E) ↦
        |⟪u, -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x⟫_ℝ| ^ p *
          (K.innerSupportFun (-TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x)) ^
            (1 - p)) :=
      (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp hν).pow_const
        p).mul ((((continuous_innerSupportFun K).measurable.comp hν).pow_const (1 - p)))
    exact h1.aestronglyMeasurable.congr (TauCeti.ae_outerNormal_eq.mono fun _ h ↦ by simp [h])
  set C_h : ℝ := max (r ^ (1 - p)) (R ^ (1 - p))
  refine Integrable.of_bound hmeas (‖u‖ ^ p * C_h) ?_
  filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
  have hν1 : ‖TauCeti.outerNormal volume ⊤ (K : Set E) x‖ = 1 := TauCeti.norm_outerNormal hx
  obtain ⟨hlow, hhigh⟩ := hbounds _ hν1
  have hinner_le : |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ≤ ‖u‖ := by
    simpa [hν1] using abs_real_inner_le_norm u (TauCeti.outerNormal volume ⊤ (K : Set E) x)
  have hpow_u : |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p ≤ ‖u‖ ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hinner_le hp
  have hpow_h : (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) ≤
      C_h := by
    rcases le_or_gt 0 (1 - p) with h1p | h1p
    · exact (Real.rpow_le_rpow (hr.le.trans hlow) hhigh h1p).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr hlow h1p.le).trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (hr.le.trans hlow) _))]
  exact mul_le_mul hpow_u hpow_h (Real.rpow_nonneg (hr.le.trans hlow) _)
    (Real.rpow_nonneg (norm_nonneg u) p)

/-- **Dilation scaling of the BV variation measure on `⊤`**: pushing forward the variation measure
of $r \cdot K$ along $x \mapsto r^{-1} x$ equals $r^{\dim E - 1}$ times the variation measure of
$K$. -/
theorem map_inv_smul_variationMeasure_smul [Nontrivial E] (K : ConvexBody E) {r : ℝ}
    (hr : 0 < r) :
    (TauCeti.variationMeasure volume (⊤ : Opens E)
      (((r • K : ConvexBody E) : Set E).indicator 1)).map
        (fun x : (⊤ : Opens E) ↦ (⟨r⁻¹ • (x : E), trivial⟩ : (⊤ : Opens E))) =
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) •
        TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1) := by
  let φ : (⊤ : Opens E) ≃ₜ (⊤ : Opens E) :=
    { toFun := fun x ↦ ⟨r⁻¹ • (x : E), trivial⟩
      invFun := fun x ↦ ⟨r • (x : E), trivial⟩
      left_inv := fun x ↦ by ext; simp [smul_inv_smul₀ hr.ne']
      right_inv := fun x ↦ by ext; simp [inv_smul_smul₀ hr.ne']
      continuous_toFun :=
        Continuous.subtype_mk ((continuous_const_smul r⁻¹).comp continuous_subtypeVal) _
      continuous_invFun :=
        Continuous.subtype_mk ((continuous_const_smul r).comp continuous_subtypeVal) _ }
  change (TauCeti.variationMeasure volume (⊤ : Opens E)
    (((r • K : ConvexBody E) : Set E).indicator 1)).map φ = _
  obtain ⟨hlocK, hfinK⟩ := locallyIntegrableOn_and_finite_variation K
  obtain ⟨hlocR, hfinR⟩ := locallyIntegrableOn_and_finite_variation (r • K)
  have := Measure.OuterRegular.map φ
    (TauCeti.variationMeasure volume (⊤ : Opens E)
      (((r • K : ConvexBody E) : Set E).indicator 1))
  have := Measure.OuterRegular.smul
    (TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1))
    (ENNReal.ofReal_ne_top (r := r ^ (finrank ℝ E - 1)))
  refine Measure.OuterRegular.ext_isOpen fun W hW ↦ ?_
  let U : Opens E := ⟨((↑) : (⊤ : Opens E) → E) '' W,
    (⊤ : Opens E).isOpen.isOpenMap_subtypeVal W hW⟩
  have hW_eq : W = ((↑) : (⊤ : Opens E) → E) ⁻¹' (U : Set E) := by
    ext x; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy⟩
  rw [hW_eq, Measure.map_apply φ.continuous.measurable
      (U.isOpen.measurableSet.preimage measurable_subtypeVal),
    smul_apply, smul_eq_mul, TauCeti.variationMeasure_preimage_coe hlocK hfinK le_top]
  let V : Opens E := ⟨(fun x : E ↦ r⁻¹ • x) ⁻¹' (U : Set E),
    U.isOpen.preimage (continuous_const_smul r⁻¹)⟩
  have hpre_eq : φ ⁻¹' (((↑) : (⊤ : Opens E) → E) ⁻¹' (U : Set E)) =
      ((↑) : (⊤ : Opens E) → E) ⁻¹' (V : Set E) := rfl
  rw [hpre_eq, TauCeti.variationMeasure_preimage_coe hlocR hfinR le_top,
    ← TauCeti.perimeter_def, ← TauCeti.perimeter_def, ConvexBody.coe_smul]
  have hVU : MapsTo (fun x : E ↦ r • x) (U : Set E) (V : Set E) := fun x hx ↦ by
    change r⁻¹ • (r • x) ∈ (U : Set E)
    rwa [inv_smul_smul₀ hr.ne']
  have hUV : MapsTo (fun y : E ↦ r⁻¹ • y) (V : Set E) (U : Set E) := fun y hy ↦ hy
  rw [TauCeti.perimeter_smul hr.ne' hVU hUV, abs_of_pos hr]

end BVHelpers

/-! ### $L_p$-projection support function and $L_p$-projection body -/

section LpProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The support functional $h_{\Pi_p K}(u)$ of the Lutwak--Yang--Zhang $L_p$-projection body of a
convex body $K \subseteq E$ (with $0 \in \mathrm{int}(K)$ and $p \ge 1$), defined via the reduced
boundary perimeter measure $|D\chi_K|$ and outer unit normal $\nu_K$ by
$$h_{\Pi_p K}(u) = \left(\frac{1}{2} \int_{\partial^* K} |\langle u, \nu_K(x) \rangle|^p
  \, h_K(\nu_K(x))^{1 - p} \, \mathrm{d}|D\chi_K|(x)\right)^{1/p}.$$ -/
def lpProjectionSupport (K : ConvexBody E) (p : ℝ) (u : E) : ℝ :=
  ((1 / 2 : ℝ) *
    ∫ x : (⊤ : Opens E),
      |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
        (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)
      ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1))) ^ p⁻¹

/-- Definitional unfolding of `ConvexBody.lpProjectionSupport`. -/
theorem lpProjectionSupport_def (K : ConvexBody E) (p : ℝ) (u : E) :
    K.lpProjectionSupport p u =
      ((1 / 2 : ℝ) *
        ∫ x : (⊤ : Opens E),
          |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)
          ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1))) ^ p⁻¹ :=
  (rfl)

private lemma lpProjectionIntegral_nonneg (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) (p : ℝ) (u : E) :
    0 ≤ (1 / 2 : ℝ) *
      ∫ x : (⊤ : Opens E),
        |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
          (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)
        ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
  have hν_ne : TauCeti.outerNormal volume ⊤ (K : Set E) x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [TauCeti.norm_outerNormal hx]; exact one_ne_zero)
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (innerSupportFun_pos_of_zero_mem_interior hK hν_ne).le _)

/-- The $L_p$-projection support functional is nonnegative whenever $0 \in \mathrm{int}(K)$. -/
theorem lpProjectionSupport_nonneg (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (p : ℝ) (u : E) : 0 ≤ K.lpProjectionSupport p u :=
  Real.rpow_nonneg (lpProjectionIntegral_nonneg K hK p u) _

/-- The $p$-th power of `K.lpProjectionSupport p u` recovers the $L_p$-surface-area integral
whenever $0 \in \mathrm{int}(K)$ and $p > 0$. -/
theorem lpProjectionSupport_rpow (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 0 < p) (u : E) :
    K.lpProjectionSupport p u ^ p =
      (1 / 2 : ℝ) *
        ∫ x : (⊤ : Opens E),
          |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)
          ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
  rw [lpProjectionSupport_def, ← Real.rpow_mul (lpProjectionIntegral_nonneg K hK p u),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Extended-nonnegative Lebesgue integral representation of `2 * K.lpProjectionSupport p u ^ p`
over the reduced-boundary variation measure $|D\chi_K|$. -/
theorem lintegral_lpProjectionIntegrand_eq (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 0 < p) (u : E) :
    (∫⁻ x : (⊤ : Opens E),
      ENNReal.ofReal (|⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
        (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p))
      ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1))) =
      ENNReal.ofReal (2 * K.lpProjectionSupport p u ^ p) := by
  have hnn : 0 ≤ᶠ[ae (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1))]
      fun x : (⊤ : Opens E) ↦
        |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
          (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) := by
    filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
    have hν_ne : TauCeti.outerNormal volume ⊤ (K : Set E) x ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [TauCeti.norm_outerNormal hx]; exact one_ne_zero)
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (innerSupportFun_pos_of_zero_mem_interior hK hν_ne).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_lpProjectionIntegrand K hK hp.le u) hnn,
    lpProjectionSupport_rpow K hK hp u]
  congr 1
  ring

/-- Evaluating `K.lpProjectionSupport p` at `0` yields `0` for every $p > 0$. -/
@[simp, grind =]
theorem lpProjectionSupport_zero_right (K : ConvexBody E) {p : ℝ} (hp : 0 < p) :
    K.lpProjectionSupport p 0 = 0 := by
  rw [lpProjectionSupport_def]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- The $L_p$-projection support functional is even: $h_{\Pi_p K}(-u) = h_{\Pi_p K}(u)$. -/
@[simp, grind =]
theorem lpProjectionSupport_neg (K : ConvexBody E) (p : ℝ) (u : E) :
    K.lpProjectionSupport p (-u) = K.lpProjectionSupport p u := by
  simp only [lpProjectionSupport_def, inner_neg_left, abs_neg]

/-- Absolute $1$-homogeneity of `ConvexBody.lpProjectionSupport`: for $0 \in \mathrm{int}(K)$ and
$p > 0$, $h_{\Pi_p K}(c u) = |c| \, h_{\Pi_p K}(u)$. -/
@[simp, grind =]
theorem lpProjectionSupport_smul (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 0 < p) (c : ℝ) (u : E) :
    K.lpProjectionSupport p (c • u) = |c| * K.lpProjectionSupport p u := by
  have hnn := lpProjectionIntegral_nonneg K hK p u
  rw [lpProjectionSupport_def, lpProjectionSupport_def]
  have hint :
      (∫ x : (⊤ : Opens E),
        |⟪c • u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
          (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)
        ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1))) =
      |c| ^ p *
        ∫ x : (⊤ : Opens E),
          |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)
          ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_left, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _), mul_assoc]
  rw [hint, ← mul_assoc, mul_comm (1 / 2 : ℝ) (|c| ^ p), mul_assoc,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hnn,
    ← Real.rpow_mul (abs_nonneg c), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- At $p = 1$, the $L_1$-projection support functional coincides with the classical hyperplane
projection area `ConvexBody.projArea`. -/
theorem lpProjectionSupport_one_eq_projArea (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) (u : E) :
    K.lpProjectionSupport 1 u = K.projArea u := by
  by_cases hu : u = 0
  · simp [hu]
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hu
  have hu_eq : ‖u‖ • e = u := smul_inv_smul₀ hnorm_pos.ne' u
  rw [← hu_eq, K.lpProjectionSupport_smul hK one_pos, K.projArea_smul]
  congr 1
  rw [lpProjectionSupport_def, inv_one, Real.rpow_one, sub_self]
  simp only [Real.rpow_one, Real.rpow_zero, mul_one]
  rw [K.integral_abs_inner_outerNormal_eq_two_mul_projArea ⟨0, hK⟩ he]
  ring

/-- **Minkowski subadditivity of `ConvexBody.lpProjectionSupport`**: for $0 \in \mathrm{int}(K)$
and $p \ge 1$, $h_{\Pi_p K}(u + v) \le h_{\Pi_p K}(u) + h_{\Pi_p K}(v)$. -/
theorem lpProjectionSupport_add_le (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 1 ≤ p) (u v : E) :
    K.lpProjectionSupport p (u + v) ≤ K.lpProjectionSupport p u + K.lpProjectionSupport p v := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set lam := TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)
  let σ (x : (⊤ : Opens E)) : E := -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x
  have hσ_meas : Measurable σ := TauCeti.measurable_polarDensity.neg
  have hσ_ae : ∀ᵐ x : (⊤ : Opens E) ∂lam, TauCeti.outerNormal volume ⊤ (K : Set E) x = σ x :=
    TauCeti.ae_outerNormal_eq
  let w (x : (⊤ : Opens E)) : ℝ := (1 / 2 : ℝ) * (K.innerSupportFun (σ x)) ^ (1 - p)
  have hw_meas : Measurable w :=
    measurable_const.mul (((continuous_innerSupportFun K).measurable.comp hσ_meas).pow_const _)
  have hw_nonneg : ∀ᵐ x : (⊤ : Opens E) ∂lam, 0 ≤ w x := by
    filter_upwards [TauCeti.ae_mem_reducedBoundary, hσ_ae] with x hx hσx
    have hν_ne : σ x ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [← hσx, TauCeti.norm_outerNormal hx]; exact one_ne_zero)
    exact mul_nonneg (by positivity)
      (Real.rpow_nonneg (innerSupportFun_pos_of_zero_mem_interior hK hν_ne).le _)
  let f (z : E) (x : (⊤ : Opens E)) : ℝ≥0∞ :=
    ENNReal.ofReal (|⟪z, σ x⟫_ℝ| * (w x) ^ p⁻¹)
  have hf_meas (z : E) : AEMeasurable (f z) lam :=
    ((((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp hσ_meas).mul
      (hw_meas.pow_const _)).ennreal_ofReal).aemeasurable
  have hrep (z : E) : ENNReal.ofReal (K.lpProjectionSupport p z) =
      (∫⁻ x, f z x ^ p ∂lam) ^ (1 / p) := by
    have hint := (integrable_lpProjectionIntegrand K hK hp_pos.le z).const_mul (1 / 2 : ℝ)
    have hnonneg : ∀ᵐ x : (⊤ : Opens E) ∂lam, 0 ≤ (1 / 2 : ℝ) *
        (|⟪z, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
          (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)) := by
      filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
      have hν_ne : TauCeti.outerNormal volume ⊤ (K : Set E) x ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [TauCeti.norm_outerNormal hx]; exact one_ne_zero)
      exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (innerSupportFun_pos_of_zero_mem_interior hK hν_ne).le _))
    have hlin : ENNReal.ofReal ((1 / 2 : ℝ) *
        ∫ x : (⊤ : Opens E),
          |⟪z, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) ∂lam) =
        ∫⁻ x, f z x ^ p ∂lam := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint hnonneg]
      refine lintegral_congr_ae ?_
      filter_upwards [hσ_ae, hw_nonneg] with x hσx hwx
      rw [hσx]
      dsimp only [f]
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg hwx _)) hp_pos.le]
      congr 1
      rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hwx _),
        ← Real.rpow_mul hwx, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      dsimp only [w]; ring
    rw [lpProjectionSupport_def,
      ← ENNReal.ofReal_rpow_of_nonneg (lpProjectionIntegral_nonneg K hK p z)
        (inv_nonneg.mpr hp_pos.le)]
    change (ENNReal.ofReal ((1 / 2 : ℝ) *
        ∫ x : (⊤ : Opens E),
          |⟪z, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) ∂lam)) ^
        p⁻¹ = _
    rw [hlin, one_div]
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (K.lpProjectionSupport_nonneg hK p u)
      (K.lpProjectionSupport_nonneg hK p v)),
    ENNReal.ofReal_add (K.lpProjectionSupport_nonneg hK p u)
      (K.lpProjectionSupport_nonneg hK p v),
    hrep (u + v), hrep u, hrep v]
  calc (∫⁻ x, f (u + v) x ^ p ∂lam) ^ (1 / p)
      ≤ (∫⁻ x, (f u x + f v x) ^ p ∂lam) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hw_nonneg] with x hwx
        refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hwx _))
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hwx _)), ← add_mul]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hwx _))
        rw [inner_add_left]
        exact abs_add_le _ _
    _ ≤ (∫⁻ x, f u x ^ p ∂lam) ^ (1 / p) + (∫⁻ x, f v x ^ p ∂lam) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le (hf_meas u) (hf_meas v) hp

/-- Two-sided norm comparison for `ConvexBody.lpProjectionSupport`: for a convex body $K$ with
$0 \in \mathrm{int}(K)$ and $p \ge 1$, there exist constants $0 < c \le C$ (explicitly controlled
by inner and outer ball radii of $K$) such that $c \|u\| \le h_{\Pi_p K}(u) \le C \|u\|$ for all
$u \in E$. -/
theorem exists_bounds_lpProjectionSupport (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 1 ≤ p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : E,
      c * ‖u‖ ≤ K.lpProjectionSupport p u ∧ K.lpProjectionSupport p u ≤ C * ‖u‖ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨r, R, hr, hR, hbounds⟩ := innerSupportFun_bounds_of_zero_mem_interior hK
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hcb : Metric.closedBall (0 : E) (r₀ / 2) ⊆ (K : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  obtain ⟨R₀, hR₀, hKR₀⟩ := K.isBounded.exists_pos_norm_le
  set ω : ℝ := Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
    Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1)
  have hω_pos : 0 < ω :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  set a₀ : ℝ := (r₀ / 2) ^ (finrank ℝ E - 1) * ω
  have ha₀_pos : 0 < a₀ := mul_pos (pow_pos (half_pos hr₀) _) hω_pos
  set lam := TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)
  have := isFiniteMeasure_variationMeasure K
  set M : ℝ := lam.real univ
  have hM_nonneg : 0 ≤ M := measureReal_nonneg
  have hR_le : ∀ x : (⊤ : Opens E),
      (x : E) ∈ TauCeti.reducedBoundary volume ⊤ (K : Set E) →
      R ^ (1 - p) ≤ (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) ∧
      (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) ≤ r ^ (1 - p) := by
    intro x hx
    obtain ⟨hl, hh⟩ := hbounds _ (TauCeti.norm_outerNormal hx)
    exact ⟨Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hr hl) hh (by linarith),
      Real.rpow_le_rpow_of_nonpos hr hl (by linarith)⟩
  set C : ℝ := ((1 / 2 : ℝ) * (r ^ (1 - p) * M) + 1) ^ p⁻¹
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hup_unit : ∀ e : E, ‖e‖ = 1 → K.lpProjectionSupport p e ≤ C := by
    intro e he
    rw [lpProjectionSupport_def]
    refine Real.rpow_le_rpow (lpProjectionIntegral_nonneg K hK p e) ?_ (inv_nonneg.mpr hp_pos.le)
    have hint_le : (∫ x : (⊤ : Opens E),
        |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
          (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) ∂lam) ≤
        r ^ (1 - p) * M := by
      calc _ ≤ ∫ _x : (⊤ : Opens E), r ^ (1 - p) ∂lam := by
            refine integral_mono_ae (integrable_lpProjectionIntegrand K hK hp_pos.le e)
              (integrable_const _) ?_
            filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
            have h1 : |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p ≤ 1 := by
              have hle1 : |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ≤ 1 := by
                simpa [he, TauCeti.norm_outerNormal hx] using
                  abs_real_inner_le_norm e (TauCeti.outerNormal volume ⊤ (K : Set E) x)
              exact Real.rpow_le_one (abs_nonneg _) hle1 hp_pos.le
            have h2 := (hR_le x hx).2
            calc _ ≤ 1 * r ^ (1 - p) := mul_le_mul h1 h2
                  (Real.rpow_nonneg (hr.le.trans (hbounds _ (TauCeti.norm_outerNormal hx)).1) _)
                  zero_le_one
              _ = r ^ (1 - p) := one_mul _
        _ = r ^ (1 - p) * M := by rw [integral_const, smul_eq_mul, mul_comm]
    linarith
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, C, one_pos, hC_pos, fun u ↦ ?_⟩
    rw [Subsingleton.elim u 0]
    simp [hp_pos]
  · obtain ⟨e₀, he₀_ne⟩ := exists_ne (0 : E)
    set u₀ : E := ‖e₀‖⁻¹ • e₀
    have hu₀ : ‖u₀‖ = 1 := norm_smul_inv_norm he₀_ne
    have hproj_pos (e : E) (he : ‖e‖ = 1) : a₀ ≤ K.projArea e := by
      have hb := (K.projArea_bounds_of_closedBall_subset_of_subset_closedBall
        (half_pos hr₀).le hR₀.le hcb (fun z hz ↦ mem_closedBall_zero_iff.mpr (hKR₀ z hz)) e).1
      rwa [he, one_mul] at hb
    have hM_pos : 0 < M := by
      have h1 := K.integral_abs_inner_outerNormal_eq_two_mul_projArea ⟨0, hK⟩ hu₀
      have h2 : 2 * a₀ ≤ ∫ x : (⊤ : Opens E),
          |⟪u₀, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ∂lam := by
        rw [h1]; linarith [hproj_pos u₀ hu₀]
      have h3 : ∫ x : (⊤ : Opens E),
          |⟪u₀, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ∂lam ≤ M := by
        calc _ ≤ ∫ _x : (⊤ : Opens E), (1 : ℝ) ∂lam := by
              refine integral_mono_ae ?_ (integrable_const 1) ?_
              · simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using
                  integrable_lpProjectionIntegrand K hK zero_le_one u₀
              · filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
                simpa [hu₀, TauCeti.norm_outerNormal hx] using
                  abs_real_inner_le_norm u₀ (TauCeti.outerNormal volume ⊤ (K : Set E) x)
          _ = M := by rw [integral_const, smul_eq_mul, mul_one]
      linarith
    set c : ℝ := ((1 / 2 : ℝ) * R ^ (1 - p) * (2 * a₀) ^ p * M ^ (1 - p)) ^ p⁻¹
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨c, C, hc_pos, hC_pos, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu, hp_pos]
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := norm_smul_inv_norm hu
    have hu_eq : ‖u‖ • e = u := smul_inv_smul₀ hnorm_pos.ne' u
    have hsm : K.lpProjectionSupport p u = K.lpProjectionSupport p e * ‖u‖ := by
      conv_lhs => rw [← hu_eq]
      rw [K.lpProjectionSupport_smul hK hp_pos, abs_of_pos hnorm_pos, mul_comm]
    rw [hsm]
    refine ⟨mul_le_mul_of_nonneg_right ?_ hnorm_pos.le,
      mul_le_mul_of_nonneg_right (hup_unit e he) hnorm_pos.le⟩
    -- Prove `c ≤ K.lpProjectionSupport p e` via Jensen's inequality for `t ↦ t^p` on `(lam / M)`
    rw [lpProjectionSupport_def]
    refine Real.rpow_le_rpow (by positivity) ?_ (inv_nonneg.mpr hp_pos.le)
    have h_intp : Integrable (fun x : (⊤ : Opens E) ↦
        |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p) lam := by
      refine Integrable.of_bound
        ((((continuous_abs.comp ((continuous_const (y := e)).inner continuous_id)).measurable.comp
          (TauCeti.measurable_polarDensity (μ := volume) (Ω := ⊤)
            (u := (K : Set E).indicator 1)).neg).pow_const p).aestronglyMeasurable.congr
          (TauCeti.ae_outerNormal_eq.mono fun _ h ↦ by simp [h])) 1 ?_
      filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _)
        (by simpa [he, TauCeti.norm_outerNormal hx] using
          abs_real_inner_le_norm e (TauCeti.outerNormal volume ⊤ (K : Set E) x)) hp_pos.le
    have h_jensen : (2 * a₀) ^ p * M ^ (1 - p) ≤
        ∫ x : (⊤ : Opens E), |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p ∂lam := by
      have h_int1 : Integrable (fun x : (⊤ : Opens E) ↦
          |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ|) lam := by
        simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using
          integrable_lpProjectionIntegrand K hK zero_le_one e
      -- Use Jensen on the probability measure `(ENNReal.ofReal M)⁻¹ • lam`
      let μp : Measure (⊤ : Opens E) := (ENNReal.ofReal M)⁻¹ • lam
      have hMinv_ne : (ENNReal.ofReal M)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hM_pos).ne'
      have : IsProbabilityMeasure μp := ⟨by
        rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top lam univ)]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top⟩
      have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_rpow hp
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Ici (0 : ℝ)) :=
        (Real.continuous_rpow_const hp_pos.le).continuousOn
      have hj := hconv.map_integral_le hcont isClosed_Ici (ae_of_all _ fun _ ↦ abs_nonneg _)
        (h_int1.smul_measure hMinv_ne) (h_intp.smul_measure hMinv_ne)
      simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hM_pos.le,
        smul_eq_mul] at hj
      have h2a : 2 * a₀ ≤ ∫ x : (⊤ : Opens E),
          |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ∂lam := by
        rw [K.integral_abs_inner_outerNormal_eq_two_mul_projArea ⟨0, hK⟩ he]
        linarith [hproj_pos e he]
      have hstep : (M⁻¹ * (2 * a₀)) ^ p ≤
          M⁻¹ * ∫ x : (⊤ : Opens E),
            |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p ∂lam :=
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left h2a (inv_nonneg.mpr hM_pos.le)) hp_pos.le).trans hj
      calc (2 * a₀) ^ p * M ^ (1 - p)
          = M * (M⁻¹ * (2 * a₀)) ^ p := by
            rw [Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (by positivity),
              Real.inv_rpow hM_pos.le, Real.rpow_sub hM_pos, Real.rpow_one, div_eq_mul_inv]
            ring
        _ ≤ M * (M⁻¹ * ∫ x : (⊤ : Opens E),
              |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p ∂lam) :=
            mul_le_mul_of_nonneg_left hstep hM_pos.le
        _ = ∫ x : (⊤ : Opens E),
              |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p ∂lam := by
            rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
    have hlow_int : R ^ (1 - p) *
        (∫ x : (⊤ : Opens E), |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p ∂lam) ≤
        ∫ x : (⊤ : Opens E),
          |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) ∂lam := by
      rw [← integral_const_mul]
      refine integral_mono_ae (h_intp.const_mul _)
        (integrable_lpProjectionIntegrand K hK hp_pos.le e) ?_
      filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
      rw [mul_comm (R ^ (1 - p))]
      exact mul_le_mul_of_nonneg_left (hR_le x hx).1 (Real.rpow_nonneg (abs_nonneg _) _)
    have hfinal : (1 / 2 : ℝ) * R ^ (1 - p) * ((2 * a₀) ^ p * M ^ (1 - p)) ≤
        (1 / 2 : ℝ) * ∫ x : (⊤ : Opens E),
          |⟪e, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) ∂lam := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h_jensen (Real.rpow_nonneg hR.le _)).trans hlow_int)
        (by positivity)
    linarith

/-- For $0 \in \mathrm{int}(K)$ and $p \ge 1$, `K.lpProjectionSupport p u` is strictly positive
for every nonzero vector $u \ne 0$. -/
theorem lpProjectionSupport_pos_of_ne_zero (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 1 ≤ p) {u : E} (hu : u ≠ 0) :
    0 < K.lpProjectionSupport p u := by
  obtain ⟨c, _, hc, _, hbounds⟩ := K.exists_bounds_lpProjectionSupport hK hp
  exact lt_of_lt_of_le (mul_pos hc (norm_pos_iff.mpr hu)) (hbounds u).1

/-- For $0 \in \mathrm{int}(K)$ and $p \ge 1$, `K.lpProjectionSupport p` is continuous on $E$. -/
theorem continuous_lpProjectionSupport (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 1 ≤ p) :
    Continuous (K.lpProjectionSupport p) := by
  obtain ⟨_, C, _, hC, hbounds⟩ := K.exists_bounds_lpProjectionSupport hK hp
  have hlip : LipschitzWith ⟨C, hC.le⟩ (K.lpProjectionSupport p) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
      have h1 : K.lpProjectionSupport p u - K.lpProjectionSupport p v ≤ C * ‖u - v‖ := by
        have htri := K.lpProjectionSupport_add_le hK hp v (u - v)
        rw [add_sub_cancel] at htri
        linarith [(hbounds (u - v)).2]
      have h2 : K.lpProjectionSupport p v - K.lpProjectionSupport p u ≤ C * ‖u - v‖ := by
        have htri := K.lpProjectionSupport_add_le hK hp u (v - u)
        rw [add_sub_cancel] at htri
        have hle := (hbounds (v - u)).2
        rw [norm_sub_rev] at hle
        linarith
      exact ⟨h1, h2⟩
  exact hlip.continuous

/-- The sublevel set $\{u \in E \mid h_{\Pi_p K}(u) \le 1\}$ is convex for $0 \in \mathrm{int}(K)$
and $p \ge 1$. -/
theorem convex_setOf_lpProjectionSupport_le_one (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 1 ≤ p) :
    Convex ℝ {u : E | K.lpProjectionSupport p u ≤ 1} := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  intro u hu v hv a b ha hb hab
  change K.lpProjectionSupport p (a • u + b • v) ≤ 1
  calc K.lpProjectionSupport p (a • u + b • v)
      ≤ K.lpProjectionSupport p (a • u) + K.lpProjectionSupport p (b • v) :=
        K.lpProjectionSupport_add_le hK hp _ _
    _ = a * K.lpProjectionSupport p u + b * K.lpProjectionSupport p v := by
        rw [K.lpProjectionSupport_smul hK hp_pos, K.lpProjectionSupport_smul hK hp_pos,
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
    _ = 1 := by linarith

/-- The sublevel set $\{u \in E \mid h_{\Pi_p K}(u) \le 1\}$ is compact for
$0 \in \mathrm{int}(K)$ and $p \ge 1$. -/
theorem isCompact_setOf_lpProjectionSupport_le_one (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 1 ≤ p) :
    IsCompact {u : E | K.lpProjectionSupport p u ≤ 1} := by
  obtain ⟨c, _, hc, _, hbounds⟩ := K.exists_bounds_lpProjectionSupport hK hp
  have hclosed : IsClosed {u : E | K.lpProjectionSupport p u ≤ 1} :=
    isClosed_le (K.continuous_lpProjectionSupport hK hp) continuous_const
  have hsub : {u : E | K.lpProjectionSupport p u ≤ 1} ⊆ Metric.closedBall (0 : E) c⁻¹ := by
    intro u hu
    rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀ hc, mul_comm]
    exact (hbounds u).1.trans hu
  exact (isCompact_closedBall (0 : E) c⁻¹).of_isClosed_subset hclosed hsub

/-- The **polar $L_p$-projection body** $\Pi_p^* K = \{u \in E \mid h_{\Pi_p K}(u) \le 1\}$ of a
convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$ and $p \ge 1$. -/
def lpProjectionPolarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 1 ≤ p) : ConvexBody E where
  carrier := {u : E | K.lpProjectionSupport p u ≤ 1}
  convex' := K.convex_setOf_lpProjectionSupport_le_one hK hp
  isCompact' := K.isCompact_setOf_lpProjectionSupport_le_one hK hp
  nonempty' := ⟨0, by simp [lt_of_lt_of_le zero_lt_one hp]⟩

/-- Definitional unfolding of `ConvexBody.lpProjectionPolarBody`. -/
theorem lpProjectionPolarBody_def (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 1 ≤ p) :
    K.lpProjectionPolarBody hK hp = ⟨{u : E | K.lpProjectionSupport p u ≤ 1},
      K.convex_setOf_lpProjectionSupport_le_one hK hp,
      K.isCompact_setOf_lpProjectionSupport_le_one hK hp,
      ⟨0, by simp [lt_of_lt_of_le zero_lt_one hp]⟩⟩ := (rfl)

/-- The underlying set of `K.lpProjectionPolarBody hK hp` is
`{u | K.lpProjectionSupport p u ≤ 1}`. -/
@[simp, grind =]
theorem coe_lpProjectionPolarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 1 ≤ p) :
    (K.lpProjectionPolarBody hK hp : Set E) = {u : E | K.lpProjectionSupport p u ≤ 1} := (rfl)

/-- Membership criterion for `ConvexBody.lpProjectionPolarBody`. -/
@[simp, grind =]
theorem mem_lpProjectionPolarBody {K : ConvexBody E} {hK : (0 : E) ∈ interior (K : Set E)}
    {p : ℝ} {hp : 1 ≤ p} {u : E} :
    u ∈ K.lpProjectionPolarBody hK hp ↔ K.lpProjectionSupport p u ≤ 1 := Iff.rfl

/-- The origin lies in the interior of the polar $L_p$-projection body $\Pi_p^* K$. -/
theorem zero_mem_interior_lpProjectionPolarBody (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 1 ≤ p) :
    (0 : E) ∈ interior (K.lpProjectionPolarBody hK hp : Set E) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hopen : IsOpen {u : E | K.lpProjectionSupport p u < 1} :=
    isOpen_lt (K.continuous_lpProjectionSupport hK hp) continuous_const
  have hsub : {u : E | K.lpProjectionSupport p u < 1} ⊆
      (K.lpProjectionPolarBody hK hp : Set E) := by
    rw [coe_lpProjectionPolarBody]
    intro u hu
    exact le_of_lt (mem_ofPred_eq.mp hu)
  exact interior_maximal hsub hopen (by simp [hp_pos])

/-- The Minkowski gauge of `K.lpProjectionPolarBody hK hp` equals `K.lpProjectionSupport p`. -/
theorem gauge_lpProjectionPolarBody_eq (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 1 ≤ p) (u : E) :
    gauge (K.lpProjectionPolarBody hK hp : Set E) u = K.lpProjectionSupport p u := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := K.lpProjectionSupport p u + ε
    have ht : 0 < t := add_pos_of_nonneg_of_pos (K.lpProjectionSupport_nonneg hK p u) hε
    rw [ConvexBody.gauge_le_iff_mem_smul (K.zero_mem_interior_lpProjectionPolarBody hK hp) ht,
      mem_smul_set_iff_inv_smul_mem₀ ht.ne', coe_lpProjectionPolarBody, mem_ofPred_eq,
      K.lpProjectionSupport_smul hK hp_pos, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht,
      mul_one]
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := gauge (K.lpProjectionPolarBody hK hp : Set E) u + ε
    have ht : 0 < t := add_pos_of_nonneg_of_pos (gauge_nonneg u) hε
    have hmem : u ∈ t • (K.lpProjectionPolarBody hK hp : Set E) :=
      (ConvexBody.gauge_le_iff_mem_smul (K.zero_mem_interior_lpProjectionPolarBody hK hp) ht).mp
        (by linarith)
    rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne', coe_lpProjectionPolarBody, mem_ofPred_eq,
      K.lpProjectionSupport_smul hK hp_pos, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht,
      mul_one] at hmem
    exact hmem

/-- The **$L_p$-projection body** $\Pi_p K = (\Pi_p^* K)^\circ$ of a convex body $K \subseteq E$
with $0 \in \mathrm{int}(K)$ and $p \ge 1$. Its inner support function equals
`K.lpProjectionSupport p` (`ConvexBody.innerSupportFun_lpProjectionBody`). -/
def lpProjectionBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 1 ≤ p) : ConvexBody E :=
  (K.lpProjectionPolarBody hK hp).polarBody (K.zero_mem_interior_lpProjectionPolarBody hK hp)

/-- Definitional unfolding of `ConvexBody.lpProjectionBody`. -/
theorem lpProjectionBody_def (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {p : ℝ} (hp : 1 ≤ p) :
    K.lpProjectionBody hK hp =
      (K.lpProjectionPolarBody hK hp).polarBody
        (K.zero_mem_interior_lpProjectionPolarBody hK hp) := (rfl)

/-- The origin lies in the interior of the $L_p$-projection body $\Pi_p K$. -/
theorem zero_mem_interior_lpProjectionBody (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 1 ≤ p) :
    (0 : E) ∈ interior (K.lpProjectionBody hK hp : Set E) :=
  (K.lpProjectionPolarBody hK hp).zero_mem_interior_polarBody
    (K.zero_mem_interior_lpProjectionPolarBody hK hp)

/-- **Support-function characterization of the $L_p$-projection body**:
$h_{\Pi_p K}(u) = \mathrm{lpProjectionSupport}(K, p, u)$ for every $u \in E$. -/
@[simp, grind =]
theorem innerSupportFun_lpProjectionBody (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {p : ℝ} (hp : 1 ≤ p) (u : E) :
    (K.lpProjectionBody hK hp).innerSupportFun u = K.lpProjectionSupport p u := by
  rw [lpProjectionBody_def, ← gauge_eq_innerSupportFun_polarBody,
    gauge_lpProjectionPolarBody_eq]

/-- The $L_p$-projection body is origin-symmetric: $-x \in \Pi_p K \iff x \in \Pi_p K$. -/
theorem neg_mem_lpProjectionBody_iff {K : ConvexBody E} {hK : (0 : E) ∈ interior (K : Set E)}
    {p : ℝ} {hp : 1 ≤ p} {x : E} :
    -x ∈ K.lpProjectionBody hK hp ↔ x ∈ K.lpProjectionBody hK hp := by
  simp only [lpProjectionBody_def, mem_polarBody, mem_lpProjectionPolarBody, inner_neg_right]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hneg : -y ∈ K.lpProjectionPolarBody hK hp := by
      rw [mem_lpProjectionPolarBody, lpProjectionSupport_neg]; exact hy
    simpa [inner_neg_left] using h (-y) hneg
  · have hneg : -y ∈ K.lpProjectionPolarBody hK hp := by
      rw [mem_lpProjectionPolarBody, lpProjectionSupport_neg]; exact hy
    simpa [inner_neg_left] using h (-y) hneg

end LpProjection

end ConvexBody

end
end
