module

public import PaperLib.Geometry.Convex.PseudoCone.Basic
public import PaperLib.Geometry.Convex.PseudoCone.BoundaryMeasure
public import PaperLib.Geometry.Convex.PseudoCone.SphericalMap
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Singular Measure Bounds and Hausdorff Dimension Estimates for $C$-Pseudo-Cones

This module establishes the Anderson–Klee Hausdorff dimension bound on the non-differentiability
locus of finite-dimensional convex functions together with Borel measurability, Hausdorff
dimension bounds, and nullity propagation for singular dual directions and boundary directions of
$C$-pseudo-cones:

- **Anderson–Klee theorem**: for a convex function `f : E → ℝ` on an open convex subset `U` of an
  `n`-dimensional real inner product space (`n ≥ 1`), `{x ∈ U | ¬ DifferentiableAt ℝ f x}` has
  Hausdorff dimension at most `n - 1`.
- **Dual singular and boundary sets**: `singularDualDirections C K` is Borel measurable and has
  Hausdorff dimension at most `n - 2` for `n ≥ 2`, as does
  `{u : sphere 0 1 | u.1 ∈ frontier (polarCone C : Set E)}`.
- **Nullity propagation and witnesses**: Borel measures on `sphere (0 : E) 1` vanishing on
  `(n - 2)`-dimensional Borel subsets of `closure (omegaDualCone C)` assign measure zero to
  `singularDualDirections C K` and the polar cone boundary; `volume.toSphere` satisfies this
  nullity hypothesis, and `ℝ²` witnesses demonstrate sharpness and joint non-vacuity.

## Main declarations

- `Convex.dimH_not_differentiableAt_le_of_convexOn`.
- `Convex.measurableSet_singularDualDirections`, `Convex.dimH_singularDualDirections_le`,
  `Convex.dimH_frontier_polarCone_sphere_le`.
- `Convex.measure_eq_zero_of_dimH_le_of_subset_closure_omegaDualCone`,
  `Convex.measure_singularDualDirections_eq_zero`,
  `Convex.measure_frontier_polarCone_sphere_eq_zero`,
  `Convex.measure_omegaDualCone_eq_measure_closure`,
  `Convex.measure_omegaDualCone_eq_univ`.
- `Convex.toSphere_eq_zero_of_dimH_eq_sub_two`,
  `Convex.dimH_not_differentiableAt_absCoordZero_eq_one`,
  `Convex.singularDualDirections_truncatedQuadrantFinTwo_witness`.

## References

* Rolf Schneider, *The Gauss image problem for pseudo-cones*, arXiv:2412.06005 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Measure Metric Module Set Topology TauCeti
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic and geometric helpers -/

private lemma unit_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), norm_smul, Real.norm_eq_abs,
    inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0)]
  have h1 : ‖x‖⁻¹ * ‖x - y‖ ≤ ‖x - y‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx)
  have h2 : |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ ≤ ‖x - y‖ := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hy0.ne', div_eq_mul_inv, mul_comm]
    exact (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y)
      (inv_nonneg.mpr hx0.le)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx))
  linarith

private lemma smul_mem_interior_cone_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c)
    (hx : x ∈ interior (C : Set E)) : c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma exists_mem_omegaCone_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty) :
    ∃ p₀ : Metric.sphere (0 : E) 1, p₀ ∈ omegaCone C := by
  obtain ⟨p, hp⟩ := hint
  have mk_unit : ∀ {x : E}, x ≠ 0 → x ∈ interior (C : Set E) →
      ∃ p₀ : Metric.sphere (0 : E) 1, p₀ ∈ omegaCone C := fun {x} hx hx_int ↦ by
    have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    exact ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr hnorm⟩,
      smul_mem_interior_cone_local (inv_pos.mpr (norm_pos_iff.mpr hx)) hx_int⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
    obtain ⟨w, hw0⟩ := exists_ne (0 : E)
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    refine mk_unit (smul_ne_zero (div_pos hr (mul_pos two_pos hnw)).ne' hw0) (hball ?_)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hnw.ne']
    linarith
  · exact mk_unit hp0 hp

private lemma finrank_orthogonal_span_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v₀ : E} (hv₀ : ‖v₀‖ = 1) :
    Module.finrank ℝ (ℝ ∙ v₀)ᗮ = Module.finrank ℝ E - 1 := by
  have h := (ℝ ∙ v₀).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (by rintro rfl; simp at hv₀)] at h
  omega

private lemma neg_inner_pos_of_mem_polarCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    {p₀ : Metric.sphere (0 : E) 1} (hp₀ : p₀ ∈ omegaCone C)
    {x : E} (hx : x ∈ polarCone C) (hx0 : x ≠ 0) : 0 < -⟪x, p₀.val⟫ := by
  have hp₀' : p₀.val ∈ interior (polarCone (polarCone C) : Set E) := by
    rw [polarCone_polarCone]; exact hp₀
  have hlt := (interior_polarCone_iff (polarCone C) p₀.val).mp hp₀' x hx hx0
  rw [real_inner_comm] at hlt
  exact neg_pos.mpr hlt

private noncomputable def gnomonicAffine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p₀ : Metric.sphere (0 : E) 1) : (ℝ ∙ p₀.val)ᗮ →ᵃ[ℝ] E where
  toFun := fun y ↦ -p₀.val + (y : E)
  linear := (ℝ ∙ p₀.val)ᗮ.subtype
  map_vadd' := fun _ _ ↦ by
    simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_subtype]; abel

private noncomputable def gnomonicPt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p₀ : Metric.sphere (0 : E) 1) (x : E)
    (ht : 0 < -⟪x, p₀.val⟫) : (ℝ ∙ p₀.val)ᗮ :=
  ⟨(-⟪x, p₀.val⟫)⁻¹ • x + p₀.val, by
    have hne : ⟪x, p₀.val⟫ ≠ 0 := fun h0 ↦ by rw [h0, neg_zero] at ht; exact lt_irrefl 0 ht
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p₀, one_pow,
      inv_neg, neg_mul, inv_mul_cancel₀ hne, neg_add_cancel]⟩

private lemma gnomonicAffine_gnomonicPt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p₀ : Metric.sphere (0 : E) 1) (x : E) (ht : 0 < -⟪x, p₀.val⟫) :
    gnomonicAffine p₀ (gnomonicPt p₀ x ht) = (-⟪x, p₀.val⟫)⁻¹ • x := by
  change -p₀.val + ((-⟪x, p₀.val⟫)⁻¹ • x + p₀.val) = (-⟪x, p₀.val⟫)⁻¹ • x; abel

private noncomputable def gnomonicInv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p₀ : Metric.sphere (0 : E) 1) (y : (ℝ ∙ p₀.val)ᗮ) :
    Metric.sphere (0 : E) 1 :=
  ⟨‖-p₀.val + (y : E)‖⁻¹ • (-p₀.val + (y : E)), by
    have hy0 : ⟪(y : E), p₀.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have hne : -p₀.val + (y : E) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (⟪·, p₀.val⟫) h0
      rw [inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p₀,
        hy0, inner_zero_left] at h1
      norm_num at h1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩

private lemma lipschitzWith_gnomonicInv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p₀ : Metric.sphere (0 : E) 1) :
    LipschitzWith 2 (gnomonicInv p₀) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  have hge : ∀ y : (ℝ ∙ p₀.val)ᗮ, 1 ≤ ‖-p₀.val + (y : E)‖ := fun y ↦ by
    have hy0 : ⟪p₀.val, (y : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    have hsq : ‖-p₀.val + (y : E)‖ ^ 2 = 1 + ‖(y : E)‖ ^ 2 := by
      rw [@norm_add_sq_real, norm_neg, norm_eq_of_mem_sphere p₀, one_pow, inner_neg_left, hy0,
        neg_zero, mul_zero, add_zero]
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(y : E)‖]) (norm_nonneg _)
  rw [Subtype.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
  refine (unit_inv_smul_sub_le (hge y₁) (hge y₂)).trans_eq ?_
  rw [show (-p₀.val + (y₁ : E)) - (-p₀.val + (y₂ : E)) = ((y₁ - y₂ : (ℝ ∙ p₀.val)ᗮ) : E) by
    rw [Submodule.coe_sub]; abel]
  change 2 * ‖y₁ - y₂‖ = 2 * dist y₁ y₂
  rw [dist_eq_norm]

private lemma gnomonicInv_gnomonicPt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p₀ u : Metric.sphere (0 : E) 1} (ht : 0 < -⟪u.val, p₀.val⟫) :
    gnomonicInv p₀ (gnomonicPt p₀ u.val ht) = u := by
  refine Subtype.ext ?_
  change ‖-p₀.val + ((-⟪u.val, p₀.val⟫)⁻¹ • u.val + p₀.val)‖⁻¹ •
    (-p₀.val + ((-⟪u.val, p₀.val⟫)⁻¹ • u.val + p₀.val)) = u.val
  have hsum : -p₀.val + ((-⟪u.val, p₀.val⟫)⁻¹ • u.val + p₀.val) =
      (-⟪u.val, p₀.val⟫)⁻¹ • u.val := by abel
  have hnorm : ‖(-⟪u.val, p₀.val⟫)⁻¹ • u.val‖ = (-⟪u.val, p₀.val⟫)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), norm_eq_of_mem_sphere u, mul_one]
  rw [hsum, hnorm, inv_inv, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-! ### Section 1: Hausdorff dimension of non-differentiability locus (Anderson–Klee) -/

section AndersonKlee

private lemma differentiableAt_of_subsingleton_subgradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU_open : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f)
    {x₀ : E} (hx₀ : x₀ ∈ U)
    (huniq : ∀ g₁ g₂ : E, (∀ y ∈ U, f x₀ + ⟪g₁, y - x₀⟫ ≤ f y) →
      (∀ y ∈ U, f x₀ + ⟪g₂, y - x₀⟫ ≤ f y) → g₁ = g₂) :
    DifferentiableAt ℝ f x₀ := by
  obtain ⟨g₀, hg₀_raw⟩ := hf.exists_forall_add_inner_le hU_open hx₀
  have hg₀ : ∀ y ∈ U, f x₀ + ⟪g₀, y - x₀⟫ ≤ f y := fun y hy ↦ by
    rw [real_inner_comm]; exact hg₀_raw y hy
  suffices hfd : HasFDerivAt f (innerSL ℝ g₀) x₀ from hfd.differentiableAt
  by_contra hnot
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hε_bad⟩ := hnot
  have hbad : ∀ δ > 0, ∃ h : E, ‖h‖ < δ ∧ ε * ‖h‖ < ‖f (x₀ + h) - f x₀ - ⟪g₀, h⟫‖ := fun δ hδ ↦ by
    rw [Filter.Frequently, Metric.eventually_nhds_iff] at hε_bad; push Not at hε_bad
    obtain ⟨h, hh_dist, hh_lt⟩ := hε_bad δ hδ
    exact ⟨h, by simpa [dist_zero_right] using hh_dist,
      by simpa [innerSL_apply_apply] using hh_lt⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hx₀)
  have hf_cont : ContinuousOn f U := hf.continuousOn hU_open
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (hf_cont.mono hr_sub)
  let M₀ : ℝ := max M 0
  have hM₀ : ∀ z ∈ closedBall x₀ r, |f z| ≤ M₀ := fun z hz ↦
    (Real.norm_eq_abs (f z) ▸ hM z hz).trans (le_max_left M 0)
  let rhalf : ℝ := r / 2
  have hrhalf_pos : 0 < rhalf := half_pos hr_pos
  choose h hh_norm hh_gt using fun k : ℕ ↦
    hbad (min rhalf (1 / ((k : ℝ) + 1))) (lt_min hrhalf_pos (by positivity))
  have hh_ne : ∀ k : ℕ, h k ≠ 0 := fun k h0 ↦ by have hgt := hh_gt k; simp [h0] at hgt
  have hxk_U : ∀ k : ℕ, x₀ + h k ∈ U := fun k ↦ hr_sub <|
    closedBall_subset_closedBall (half_le_self hr_pos.le) <| by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (hh_norm k).le.trans (min_le_left _ _)
  have hsub_gk : ∀ k : ℕ, ∃ g : E, ‖g‖ ≤ 2 * M₀ / rhalf ∧
      ∀ y ∈ U, f (x₀ + h k) + ⟪g, y - (x₀ + h k)⟫ ≤ f y := fun k ↦ by
    obtain ⟨g, hg_raw⟩ := hf.exists_forall_add_inner_le hU_open (hxk_U k)
    have hball_k : closedBall (x₀ + h k) rhalf ⊆ closedBall x₀ r := fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have hle := (norm_add_le (z - (x₀ + h k)) (h k)).trans
        (add_le_add hz ((hh_norm k).le.trans (min_le_left _ _)))
      rw [show z - (x₀ + h k) + h k = z - x₀ by abel] at hle
      linarith [show rhalf + rhalf = r by dsimp [rhalf]; ring]
    have hnorm_g := TauCeti.mul_norm_le_of_forall_add_inner_le hrhalf_pos.le
      (hball_k.trans hr_sub) (fun z hz ↦ hM₀ z (hball_k hz)) hg_raw
    exact ⟨g, (le_div_iff₀' hrhalf_pos).mpr hnorm_g, fun y hy ↦ by
      rw [real_inner_comm]; exact hg_raw y hy⟩
  choose g hg_norm hg_sub using hsub_gk
  let v : ℕ → E := fun k ↦ ‖h k‖⁻¹ • h k
  have hv_sph : ∀ k : ℕ, v k ∈ sphere (0 : E) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hh_ne k))]
  have hpair_gt : ∀ k : ℕ, ε < ⟪g k - g₀, v k⟫ := fun k ↦ by
    have hnonneg : 0 ≤ f (x₀ + h k) - f x₀ - ⟪g₀, h k⟫ := by
      have h1 := hg₀ (x₀ + h k) (hxk_U k); rw [add_sub_cancel_left] at h1; linarith
    have hgt' : ε * ‖h k‖ < f (x₀ + h k) - f x₀ - ⟪g₀, h k⟫ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hh_gt k
    have hgk_x₀ := hg_sub k x₀ hx₀
    rw [show x₀ - (x₀ + h k) = -h k by abel, inner_neg_right] at hgk_x₀
    have hdiff : ε * ‖h k‖ < ⟪g k - g₀, h k⟫ := by rw [inner_sub_left]; linarith
    have hnpos : 0 < ‖h k‖ := norm_pos_iff.mpr (hh_ne k)
    calc ε = (ε * ‖h k‖) * ‖h k‖⁻¹ := by field_simp [hnpos.ne']
      _ < ⟪g k - g₀, h k⟫ * ‖h k‖⁻¹ := mul_lt_mul_of_pos_right hdiff (inv_pos.mpr hnpos)
      _ = ⟪g k - g₀, v k⟫ := by dsimp [v]; rw [real_inner_smul_right, mul_comm]
  obtain ⟨⟨g', v'⟩, _, φ, hφ_mono, hφ_tend⟩ :=
    ((isCompact_closedBall (0 : E) (2 * M₀ / rhalf)).prod
      (isCompact_sphere (0 : E) 1)).tendsto_subseq
        (x := fun k ↦ (g k, v k)) fun k ↦ ⟨mem_closedBall_zero_iff.mpr (hg_norm k), hv_sph k⟩
  have hg_tend := continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hv_tend := continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hh_tend : Tendsto (fun l ↦ h (φ l)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun l hl ↦ (dist_zero_right _).trans_lt <| lt_trans (hh_norm (φ l)) <|
      (min_le_right _ _).trans_lt ((one_div_le_one_div_of_le (by positivity) ?_).trans_lt hN)⟩
    exact_mod_cast Nat.add_le_add_right (hl.trans (hφ_mono.id_le l)) 1
  have hxh_tend : Tendsto (fun l ↦ x₀ + h (φ l)) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add hh_tend
  have hg'_sub : ∀ y ∈ U, f x₀ + ⟪g', y - x₀⟫ ≤ f y := fun y hy ↦
    le_of_tendsto ((((hf_cont x₀ hx₀).continuousAt (hU_open.mem_nhds hx₀)).tendsto.comp
      hxh_tend).add (hg_tend.inner (tendsto_const_nhds.sub hxh_tend)))
      (Eventually.of_forall fun l ↦ hg_sub (φ l) y hy)
  have hg'_eq : g' = g₀ := huniq g' g₀ hg'_sub hg₀
  have hge_ε : ε ≤ ⟪g' - g₀, v'⟫ :=
    ge_of_tendsto ((hg_tend.sub tendsto_const_nhds).inner hv_tend)
      (Eventually.of_forall fun l ↦ (hpair_gt (φ l)).le)
  rw [hg'_eq, sub_self, inner_zero_left] at hge_ε
  linarith

private lemma dimH_subgradient_slice_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {f : E → ℝ} (c : E) (r : ℚ) (hr : 0 < r)
    (hball2 : closedBall c (2 * (r : ℝ)) ⊆ U)
    {M₀ : ℝ} (hM₀ : ∀ z ∈ closedBall c (2 * (r : ℝ)), |f z| ≤ M₀)
    (v : E) (hv : ‖v‖ = 1) {p q : ℚ} (hpq : p < q) :
    dimH {x ∈ closedBall c (r : ℝ) | ∃ g₁ g₂ : E,
      (∀ y ∈ U, f x + ⟪g₁, y - x⟫ ≤ f y) ∧ (∀ y ∈ U, f x + ⟪g₂, y - x⟫ ≤ f y) ∧
      ⟪g₁, v⟫ ≤ (p : ℝ) ∧ (q : ℝ) ≤ ⟪g₂, v⟫} ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  let S : Set E := {x ∈ closedBall c (r : ℝ) | ∃ g₁ g₂ : E,
    (∀ y ∈ U, f x + ⟪g₁, y - x⟫ ≤ f y) ∧ (∀ y ∈ U, f x + ⟪g₂, y - x⟫ ≤ f y) ∧
    ⟪g₁, v⟫ ≤ (p : ℝ) ∧ (q : ℝ) ≤ ⟪g₂, v⟫}
  let W := (ℝ ∙ v)ᗮ
  let proj : E → W := fun z ↦ ⟨z - ⟪z, v⟫ • v, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_self]⟩
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  let L : ℝ := 2 * M₀ / (r : ℝ)
  have hq_sub_p : (0 : ℝ) < (q : ℝ) - (p : ℝ) := sub_pos.mpr (by exact_mod_cast hpq)
  let C : ℝ := 2 * L / ((q : ℝ) - (p : ℝ))
  let K : ℝ≥0 := ⟨Real.sqrt (C ^ 2 + 1), Real.sqrt_nonneg _⟩
  have hdist_le : ∀ x ∈ S, ∀ x' ∈ S, dist x' x ≤ (K : ℝ) * dist (proj x') (proj x) := by
    intro x hx x' hx'
    obtain ⟨hx_ball, g₁, g₂, hg₁_sub, hg₂_sub, hg₁_le, hq_g₂⟩ := hx
    obtain ⟨hx'_ball, g₁', g₂', hg₁'_sub, hg₂'_sub, hg₁'_le, hq_g₂'⟩ := hx'
    have hx_U : x ∈ U := hball2 (closedBall_subset_closedBall (by linarith) hx_ball)
    have hx'_U : x' ∈ U := hball2 (closedBall_subset_closedBall (by linarith) hx'_ball)
    have hball_x : closedBall x (r : ℝ) ⊆ closedBall c (2 * (r : ℝ)) := fun z hz ↦ by
      rw [mem_closedBall] at hz hx_ball ⊢; linarith [dist_triangle z x c]
    have hball_x' : closedBall x' (r : ℝ) ⊆ closedBall c (2 * (r : ℝ)) := fun z hz ↦ by
      rw [mem_closedBall] at hz hx'_ball ⊢; linarith [dist_triangle z x' c]
    have hnorm_bnd : ∀ {z g : E}, closedBall z (r : ℝ) ⊆ closedBall c (2 * (r : ℝ)) →
        (∀ y ∈ U, f z + ⟪g, y - z⟫ ≤ f y) → ‖g‖ ≤ L := fun {z g} hbz hg ↦
      (le_div_iff₀' hr_pos).mpr <| TauCeti.mul_norm_le_of_forall_add_inner_le hr_pos.le
        (hbz.trans hball2) (fun w hw ↦ hM₀ w (hbz hw))
        fun y hy ↦ by rw [real_inner_comm]; exact hg y hy
    let t : ℝ := ⟪x' - x, v⟫; let w₀ : W := proj (x' - x)
    have hw₀_norm : ‖w₀‖ = dist (proj x') (proj x) := by
      rw [dist_eq_norm]; change ‖(w₀ : E)‖ = ‖(proj x' : E) - (proj x : E)‖
      congr 1; dsimp [w₀, proj]; rw [inner_sub_left, sub_smul]; abel
    have hdecomp : x' - x = t • v + (w₀ : E) := by dsimp [t, w₀, proj]; abel
    have hnorm_sq : ‖x' - x‖ ^ 2 = t ^ 2 + ‖w₀‖ ^ 2 := by
      have horth : ⟪v, (w₀ : E)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₀.property
      rw [hdecomp, @norm_add_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_left, horth, mul_zero, mul_zero, add_zero]; rfl
    have hmono : ∀ {ga gb : E}, (∀ y ∈ U, f x + ⟪ga, y - x⟫ ≤ f y) →
        (∀ y ∈ U, f x' + ⟪gb, y - x'⟫ ≤ f y) → 0 ≤ ⟪gb - ga, x' - x⟫ := fun hga hgb ↦ by
      have h1 := hga x' hx'_U; have h2 := hgb x hx_U
      rw [show x - x' = -(x' - x) by abel, inner_neg_right] at h2
      rw [inner_sub_left]; linarith
    have hcs_bnd : ∀ (a b : E), ‖a‖ ≤ L → ‖b‖ ≤ L → ⟪a - b, (w₀ : E)⟫ ≤ 2 * L * ‖w₀‖ :=
      fun a b ha hb ↦ ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right ((norm_sub_le a b).trans (by linarith)) (norm_nonneg _))
    have habs_t : ((q : ℝ) - (p : ℝ)) * |t| ≤ 2 * L * ‖w₀‖ := by
      rcases le_total 0 t with ht_nonneg | ht_nonpos
      · rw [abs_of_nonneg ht_nonneg]
        have hm := hmono hg₂_sub hg₁'_sub
        rw [hdecomp, inner_add_right, real_inner_smul_right, inner_sub_left] at hm
        have hv_le : ⟪g₁', v⟫ - ⟪g₂, v⟫ ≤ -((q : ℝ) - (p : ℝ)) := by linarith
        have hmul1 : t * (⟪g₁', v⟫ - ⟪g₂, v⟫) ≤ -(((q : ℝ) - (p : ℝ)) * t) := by nlinarith
        linarith [hcs_bnd _ _ (hnorm_bnd hball_x' hg₁'_sub) (hnorm_bnd hball_x hg₂_sub)]
      · rw [abs_of_nonpos ht_nonpos]
        have hm := hmono hg₁_sub hg₂'_sub
        rw [hdecomp, inner_add_right, real_inner_smul_right, inner_sub_left] at hm
        have hv_ge : (q : ℝ) - (p : ℝ) ≤ ⟪g₂', v⟫ - ⟪g₁, v⟫ := by linarith
        have hmul1 : t * (⟪g₂', v⟫ - ⟪g₁, v⟫) ≤ -(((q : ℝ) - (p : ℝ)) * -t) := by nlinarith
        linarith [hcs_bnd _ _ (hnorm_bnd hball_x' hg₂'_sub) (hnorm_bnd hball_x hg₁_sub)]
    have ht_le : |t| ≤ C * ‖w₀‖ :=
      ((le_div_iff₀' hq_sub_p).mpr habs_t).trans_eq (by dsimp [C]; ring)
    have hsq_le : ‖x' - x‖ ^ 2 ≤ (K : ℝ) ^ 2 * dist (proj x') (proj x) ^ 2 := by
      have ht_bnd := abs_le.mp ht_le
      have ht_sq : t ^ 2 ≤ C ^ 2 * ‖w₀‖ ^ 2 := (sq_le_sq' ht_bnd.1 ht_bnd.2).trans_eq (by ring)
      rw [hw₀_norm] at ht_sq
      have hK_sq : (K : ℝ) ^ 2 = C ^ 2 + 1 := Real.sq_sqrt (by positivity)
      rw [hnorm_sq, hw₀_norm, hK_sq]; linarith
    rw [dist_eq_norm]; refine le_of_sq_le_sq ?_ (mul_nonneg K.val_nonneg dist_nonneg)
    rw [mul_pow]; exact hsq_le
  classical
  let φ : W → E := Function.invFunOn proj S
  have hS_sub : S ⊆ φ '' (proj '' S) := fun x hx ↦ by
    refine ⟨proj x, ⟨x, hx, rfl⟩, ?_⟩
    have hex : ∃ z ∈ S, proj z = proj x := ⟨x, hx, rfl⟩
    have h0 := hdist_le x hx (φ (proj x)) (Function.invFunOn_mem hex)
    rw [Function.invFunOn_eq hex, dist_self, mul_zero] at h0; exact dist_le_zero.mp h0
  have hφ_lip : LipschitzOnWith K φ (proj '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have hd := hdist_le (φ (proj x₂)) (Function.invFunOn_mem (f := proj) ⟨x₂, hx₂, rfl⟩)
      (φ (proj x₁)) (Function.invFunOn_mem (f := proj) ⟨x₁, hx₁, rfl⟩)
    rwa [Function.invFunOn_eq (f := proj) ⟨x₁, hx₁, rfl⟩,
      Function.invFunOn_eq (f := proj) ⟨x₂, hx₂, rfl⟩] at hd
  calc dimH S ≤ dimH (φ '' (proj '' S)) := dimH_mono hS_sub
    _ ≤ dimH (proj '' S) := hφ_lip.dimH_image_le
    _ ≤ dimH (Set.univ : Set W) := dimH_mono (subset_univ _)
    _ = ((Module.finrank ℝ W : ℕ) : ℝ≥0∞) := Real.dimH_univ_eq_finrank W
    _ = ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by rw [finrank_orthogonal_span_sub_one hv]

/-- **Anderson–Klee theorem**: for a real convex function `f` on an open convex subset `U` of an
`n`-dimensional real inner product space (`1 ≤ n`), the set of points in `U` where `f` fails to
be differentiable has Hausdorff dimension at most `n - 1`. -/
theorem dimH_not_differentiableAt_le_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_hdim : 1 ≤ Module.finrank ℝ E) {U : Set E} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f : E → ℝ} (hf : ConvexOn ℝ U f) :
    dimH {x ∈ U | ¬ DifferentiableAt ℝ f x} ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let hf' : ConvexOn ℝ U f := ⟨hU_conv, hf.2⟩
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hD_cnt.to_subtype
  let Idx := D × {r : ℚ // 0 < r} × Fin (Module.finrank ℝ E) × {pq : ℚ × ℚ // pq.1 < pq.2}
  let S : Idx → Set E := fun idx ↦
    if closedBall idx.1.val (2 * (idx.2.1.val : ℝ)) ⊆ U then
      {x ∈ closedBall idx.1.val (idx.2.1.val : ℝ) | ∃ g₁ g₂ : E,
        (∀ y ∈ U, f x + ⟪g₁, y - x⟫ ≤ f y) ∧ (∀ y ∈ U, f x + ⟪g₂, y - x⟫ ≤ f y) ∧
        ⟪g₁, b idx.2.2.1⟫ ≤ (idx.2.2.2.val.1 : ℝ) ∧ (idx.2.2.2.val.2 : ℝ) ≤ ⟪g₂, b idx.2.2.1⟫}
    else ∅
  have hcover : {x ∈ U | ¬ DifferentiableAt ℝ f x} ⊆ ⋃ idx : Idx, S idx := by
    rintro x ⟨hxU, hndiff⟩
    have htwo : ∃ g₁ g₂ : E, (∀ y ∈ U, f x + ⟪g₁, y - x⟫ ≤ f y) ∧
        (∀ y ∈ U, f x + ⟪g₂, y - x⟫ ≤ f y) ∧ g₁ ≠ g₂ := by
      by_contra hnot; push Not at hnot
      exact hndiff (differentiableAt_of_subsingleton_subgradient hU_open hf' hxU hnot)
    obtain ⟨g₁, g₂, hg₁, hg₂, hne⟩ := htwo
    have hcoord : ∃ i : Fin (Module.finrank ℝ E), ⟪g₁, b i⟫ ≠ ⟪g₂, b i⟫ := by
      by_contra hall; push Not at hall
      refine hne (b.repr.injective (by
        ext i; rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
        nth_rw 1 [real_inner_comm]; nth_rw 2 [real_inner_comm]; exact hall i))
    obtain ⟨i, hi⟩ := hcoord
    obtain ⟨g₁', g₂', hg₁', hg₂', hlt⟩ : ∃ g₁' g₂' : E,
        (∀ y ∈ U, f x + ⟪g₁', y - x⟫ ≤ f y) ∧ (∀ y ∈ U, f x + ⟪g₂', y - x⟫ ≤ f y) ∧
        ⟪g₁', b i⟫ < ⟪g₂', b i⟫ := (lt_or_gt_of_ne hi).elim
      (fun h ↦ ⟨g₁, g₂, hg₁, hg₂, h⟩) (fun h ↦ ⟨g₂, g₁, hg₂, hg₁, h⟩)
    obtain ⟨p, hgp, hpg⟩ := exists_rat_btwn hlt
    obtain ⟨q, hpq, hqg⟩ := exists_rat_btwn hpg
    have hpq_rat : p < q := by exact_mod_cast hpq
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hxU)
    obtain ⟨r, hr_pos_rat, hr_lt⟩ := exists_rat_btwn (div_pos hδ_pos (by norm_num : (0 : ℝ) < 3))
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_rat
    have hr_rat : 0 < r := by exact_mod_cast hr_pos
    obtain ⟨c, hcx, hcD⟩ := Metric.dense_iff.mp hD_dense x r hr_pos
    have hcx_lt : dist c x < (r : ℝ) := Metric.mem_ball.mp hcx
    have hball2 : closedBall c (2 * (r : ℝ)) ⊆ U := fun z hz ↦ hδ_sub <| by
      rw [mem_closedBall] at hz ⊢; linarith [dist_triangle z c x]
    refine mem_iUnion.mpr ⟨⟨⟨c, hcD⟩, ⟨r, hr_rat⟩, i, ⟨(p, q), hpq_rat⟩⟩, ?_⟩
    simp only [S, hball2, ↓reduceIte]
    exact ⟨by rw [mem_closedBall, dist_comm]; exact hcx_lt.le,
      g₁', g₂', hg₁', hg₂', hgp.le, hqg.le⟩
  have hdim_S : ∀ idx : Idx, dimH (S idx) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
    intro idx; dsimp [S]
    split_ifs with hball2
    · obtain ⟨M, hM⟩ := (isCompact_closedBall idx.1.val
          (2 * (idx.2.1.val : ℝ))).exists_bound_of_continuousOn
        ((hf'.continuousOn hU_open).mono hball2)
      exact dimH_subgradient_slice_le idx.1.val idx.2.1.val idx.2.1.property hball2
        (fun z hz ↦ Real.norm_eq_abs (f z) ▸ hM z hz) (b idx.2.2.1)
        (b.orthonormal.1 idx.2.2.1) idx.2.2.2.property
    · simp
  exact (dimH_mono hcover).trans ((dimH_iUnion S).symm ▸ iSup_le hdim_S)

end AndersonKlee

/-! ### Section 2: Borel structure and Hausdorff dimension of dual singular sets -/

section DualSingularSets

private lemma mem_omegaDualCone_iff_exists_ball_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (u : Metric.sphere (0 : E) 1) :
    u ∈ omegaDualCone C ↔ ∃ k : ℕ, ∀ w ∈ (C : Set E) ∩ Metric.sphere (0 : E) 1,
      ⟪u.val, w⟫ ≤ -((1 : ℝ) / ((k : ℝ) + 1)) := by
  constructor
  · intro hu
    obtain ⟨a, ha, hbound⟩ := exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone
      isCompact_singleton (Set.singleton_subset_iff.mpr hu)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha
    refine ⟨k, fun w hw ↦ ?_⟩
    have h1 := hbound w hw.1 u rfl
    rw [mem_sphere_zero_iff_norm.mp hw.2, mul_one, real_inner_comm] at h1
    have hk' : (1 : ℝ) / ((k : ℝ) + 1) < a := by simpa [Nat.cast_add, Nat.cast_one] using hk
    linarith
  · rintro ⟨k, hk⟩
    rw [mem_omegaDualCone, interior_polarCone_iff]
    intro y hy hy0
    have hnw : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let w : E := ‖y‖⁻¹ • y
    have hw_mem : w ∈ (C : Set E) ∩ Metric.sphere (0 : E) 1 :=
      ⟨C.smul_mem hy (inv_nonneg.mpr hnw.le), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
          inv_mul_cancel₀ hnw.ne']⟩
    have hw_le := hk w hw_mem
    have hy_eq : ⟪u.val, y⟫ = ‖y‖ * ⟪u.val, w⟫ := by
      dsimp [w]; rw [real_inner_smul_right]; field_simp [hnw.ne']
    rw [hy_eq]
    exact mul_neg_of_pos_of_neg hnw (lt_of_le_of_lt hw_le (neg_lt_zero.mpr (by positivity)))

/-- **Borel measurability of `singularDualDirections`**: for any $C$-pseudo-cone `K` in a
finite-dimensional real inner product space, `singularDualDirections C K` is an $F_\sigma$ subset
of the unit sphere, hence Borel measurable. -/
theorem measurableSet_singularDualDirections {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    MeasurableSet (singularDualDirections C K) := by
  let A : ℕ → Set (Metric.sphere (0 : E) 1) := fun k ↦
    {u | ∀ w ∈ (C : Set E) ∩ Metric.sphere (0 : E) 1, ⟪u.val, w⟫ ≤ -((1 : ℝ) / ((k : ℝ) + 1))}
  have hA_closed : ∀ k : ℕ, IsClosed (A k) := fun k ↦ by
    have hset : A k = ⋂ w ∈ (C : Set E) ∩ Metric.sphere (0 : E) 1,
        {u : Metric.sphere (0 : E) 1 | ⟪u.val, w⟫ ≤ -((1 : ℝ) / ((k : ℝ) + 1))} := by
      ext u; simp [A]
    rw [hset]
    exact isClosed_biInter fun w _ ↦
      isClosed_le (continuous_subtypeVal.inner continuous_const) continuous_const
  have hA_sub : ∀ k : ℕ, A k ⊆ omegaDualCone C := fun k u hu ↦
    (mem_omegaDualCone_iff_exists_ball_bound C u).mpr ⟨k, hu⟩
  let F : ℕ → ℕ → Set (Metric.sphere (0 : E) 1) := fun k m ↦
    {u ∈ A k | ∃ y₁ ∈ revSphericalImage K {u}, ∃ y₂ ∈ revSphericalImage K {u},
      (1 : ℝ) / ((m : ℝ) + 1) ≤ dist y₁ y₂}
  have hunion : singularDualDirections C K = ⋃ k : ℕ, ⋃ m : ℕ, F k m := by
    ext u; rw [mem_singularDualDirections, mem_iUnion]
    constructor
    · rintro ⟨hu_om, hnot⟩
      obtain ⟨k, hk⟩ := (mem_omegaDualCone_iff_exists_ball_bound C u).mp hu_om
      obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ : ∃ y₁ ∈ revSphericalImage K {u},
          ∃ y₂ ∈ revSphericalImage K {u}, y₁ ≠ y₂ := by
        by_contra hsub; push Not at hsub; exact hnot fun y₁ hy₁ y₂ hy₂ ↦ hsub y₁ hy₁ y₂ hy₂
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      exact ⟨k, mem_iUnion.mpr ⟨m, hk, y₁, hy₁, y₂, hy₂,
        by simpa [Nat.cast_add, Nat.cast_one] using hm.le⟩⟩
    · rintro ⟨k, hk⟩
      rw [mem_iUnion] at hk; obtain ⟨m, hk_mem, y₁, hy₁, y₂, hy₂, hdist⟩ := hk
      refine ⟨hA_sub k hk_mem, fun hsub ↦ ?_⟩
      have h0 : dist y₁ y₂ = 0 := by rw [hsub hy₁ hy₂, dist_self]
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have hF_closed : ∀ k m : ℕ, IsClosed (F k m) := fun k m ↦ by
    have : CompactSpace (Metric.sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨a, ha, hbound⟩ := exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone
      (hA_closed k).isCompact (hA_sub k)
    obtain ⟨y₀, hy₀⟩ := hK.nonempty
    refine IsSeqClosed.isClosed fun u_seq u hu_seq hu_tend ↦ ?_
    have hu_A : u ∈ A k :=
      (hA_closed k).mem_of_tendsto hu_tend (Eventually.of_forall fun j ↦ (hu_seq j).1)
    have hpair : ∀ j : ℕ, ∃ y₁ y₂ : E, y₁ ∈ revSphericalImage K {u_seq j} ∧
        y₂ ∈ revSphericalImage K {u_seq j} ∧ (1 : ℝ) / ((m : ℝ) + 1) ≤ dist y₁ y₂ :=
      fun j ↦ by obtain ⟨y₁, hy₁, y₂, hy₂, hd⟩ := (hu_seq j).2; exact ⟨y₁, y₂, hy₁, hy₂, hd⟩
    choose y₁ y₂ hy₁_mem hy₂_mem hdist using hpair
    have hy_bdd : ∀ (y : ℕ → E), (∀ j, y j ∈ revSphericalImage K {u_seq j}) →
        ∀ j, y j ∈ closedBall (0 : E) (‖y₀‖ / a) := fun y hy_rev j ↦ by
      have hj := hy_rev j
      have hyK : y j ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hj.1
      have h1 := hbound (y j) (hK.subset hyK) (u_seq j) (hu_seq j).1
      obtain ⟨w, hw, hinner⟩ := hj.2; rw [mem_singleton_iff] at hw; rw [hw] at hinner
      have h3 := inner_le_pseudoSupportFun hK.subset (interior_subset (hA_sub k (hu_seq j).1)) hy₀
      have h4 : -⟪(u_seq j).val, y₀⟫ ≤ ‖y₀‖ := by
        have hcs := abs_real_inner_le_norm (u_seq j).val y₀
        rw [norm_eq_of_mem_sphere (u_seq j), one_mul] at hcs
        linarith [(neg_le_abs _).trans hcs]
      rw [mem_closedBall, dist_zero_right]; exact (le_div_iff₀' ha).mpr (by linarith)
    obtain ⟨⟨z₁, z₂⟩, _, φ, hφ_mono, hφ_tend⟩ :=
      ((isCompact_closedBall (0 : E) (‖y₀‖ / a)).prod
        (isCompact_closedBall (0 : E) (‖y₀‖ / a))).tendsto_subseq
          (x := fun j ↦ (y₁ j, y₂ j)) fun j ↦ ⟨hy_bdd y₁ hy₁_mem j, hy_bdd y₂ hy₂_mem j⟩
    have hz₁_tend := continuous_fst.continuousAt.tendsto.comp hφ_tend
    have hz₂_tend := continuous_snd.continuousAt.tendsto.comp hφ_tend
    have hu_φ_tend := continuous_subtypeVal.continuousAt.tendsto.comp
      (hu_tend.comp hφ_mono.tendsto_atTop)
    have hsupp_tend : Tendsto (fun l ↦ pseudoSupportFun K (u_seq (φ l)).val) atTop
        (𝓝 (pseudoSupportFun K u.val)) :=
      ((continuousOn_pseudoSupportFun hK.nonempty hK.subset).continuousWithinAt
        (mem_omegaDualCone.mp (hA_sub k hu_A))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_φ_tend
          (Eventually.of_forall fun l ↦ mem_omegaDualCone.mp (hA_sub k (hu_seq (φ l)).1)))
    have hmem_z : ∀ (y : ℕ → E) (z : E), (∀ j, y j ∈ revSphericalImage K {u_seq j}) →
        Tendsto (fun l ↦ y (φ l)) atTop (𝓝 z) → z ∈ revSphericalImage K {u} := fun y z hy_rev hz ↦
      ⟨isClosed_frontier.mem_of_tendsto hz (Eventually.of_forall fun l ↦ (hy_rev (φ l)).1),
        u, rfl, tendsto_nhds_unique (hz.inner hu_φ_tend) <| hsupp_tend.congr fun l ↦ by
          obtain ⟨w, hw, heq⟩ := (hy_rev (φ l)).2; rw [mem_singleton_iff] at hw
          exact (hw ▸ heq).symm⟩
    exact ⟨hu_A, z₁, hmem_z y₁ z₁ hy₁_mem hz₁_tend, z₂, hmem_z y₂ z₂ hy₂_mem hz₂_tend,
      ge_of_tendsto (hz₁_tend.dist hz₂_tend) (Eventually.of_forall fun l ↦ hdist (φ l))⟩
  rw [hunion]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun m ↦ (hF_closed k m).measurableSet

/-- **Hausdorff dimension of `singularDualDirections`**: in dimension `n ≥ 2`, if `interior C` is
nonempty and `K` is a $C$-pseudo-cone, then `dimH (singularDualDirections C K) ≤ n - 2`. -/
theorem dimH_singularDualDirections_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K) :
    dimH (singularDualDirections C K) ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨p₀, hp₀⟩ := exists_mem_omegaCone_local hint
  let W := (ℝ ∙ p₀.val)ᗮ
  have hW_rank : Module.finrank ℝ W = Module.finrank ℝ E - 1 :=
    finrank_orthogonal_span_sub_one (norm_eq_of_mem_sphere p₀)
  have hW_dim : 1 ≤ Module.finrank ℝ W := by omega
  let A := gnomonicAffine p₀
  let U₀ : Set W := A ⁻¹' interior (polarCone C : Set E)
  have hU₀_open : IsOpen U₀ :=
    isOpen_interior.preimage (continuous_const.add continuous_subtypeVal)
  have hU₀_conv : Convex ℝ U₀ := (polarCone C).convex.interior.affine_preimage A
  let g : W → ℝ := fun y ↦ pseudoSupportFun K (A y)
  have hg_conv : ConvexOn ℝ U₀ g :=
    ((convexOn_pseudoSupportFun hK.nonempty hK.subset).subset interior_subset
      (polarCone C).convex.interior).comp_affineMap A
  have hsub : singularDualDirections C K ⊆
      gnomonicInv p₀ '' {y ∈ U₀ | ¬ DifferentiableAt ℝ g y} := by
    intro u hu
    have ht : 0 < -⟪u.val, p₀.val⟫ := neg_inner_pos_of_mem_polarCone hp₀
      (interior_subset (mem_omegaDualCone.mp hu.1))
      (fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1)
    let y : W := gnomonicPt p₀ u.val ht
    have hAy : A y = (-⟪u.val, p₀.val⟫)⁻¹ • u.val := gnomonicAffine_gnomonicPt p₀ u.val ht
    have hyU : y ∈ U₀ := by
      change A y ∈ interior (polarCone C : Set E)
      rw [hAy]; exact smul_mem_interior_cone_local (inv_pos.mpr ht) (mem_omegaDualCone.mp hu.1)
    refine ⟨y, ⟨hyU, fun hdiff ↦ hu.2 ?_⟩, gnomonicInv_gnomonicPt ht⟩
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨w₁, hw₁, heq₁⟩ := hz₁.2; obtain ⟨w₂, hw₂, heq₂⟩ := hz₂.2
    rw [mem_singleton_iff] at hw₁ hw₂; rw [hw₁] at heq₁; rw [hw₂] at heq₂
    have hz₁_K : z₁ ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hz₁.1
    have hz₂_K : z₂ ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hz₂.1
    have hgz : ∀ z ∈ K, ⟪z, u.val⟫ = pseudoSupportFun K u.val → ⟪z, A y⟫ = g y := fun z _ hzeq ↦ by
      dsimp [g]; rw [hAy, real_inner_smul_right, pseudoSupportFun_smul_right K (inv_pos.mpr ht),
        hzeq]
    have hAz₁ := hgz z₁ hz₁_K heq₁
    have hAz₂ := hgz z₂ hz₂_K heq₂
    have hfderiv_eq : ∀ z ∈ K, ⟪z, A y⟫ = g y →
        ∀ w : W, ⟪(w : E), z⟫ = fderiv ℝ g y w := fun z hzK hzA w ↦ by
      have hdir : ∀ s : W, ⟪(s : E), z⟫ ≤ fderiv ℝ g y s := fun s ↦ by
        let γ : ℝ → W := fun r ↦ y + r • s
        have hγ0 : γ 0 = y := by simp [γ]
        have hmap : HasDerivAt γ s 0 := by
          simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add y
        have hdg : HasFDerivAt g (fderiv ℝ g y) (γ 0) := hγ0.symm ▸ hdiff.hasFDerivAt
        have hslope := (hdg.comp_hasDerivAt 0 hmap).tendsto_slope_zero_right
        simp only [Function.comp_apply, zero_add, hγ0, smul_eq_mul] at hslope
        obtain ⟨δ, hδ, hball⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp
          (hmap.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hU₀_open.mem_nhds hyU))
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hslope ?_
        rw [zero_sub, zero_add] at hball
        filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
        have hrU : y + r • s ∈ U₀ := hball ⟨by linarith [hr.1, hδ], hr.2⟩
        have hle := inner_le_pseudoSupportFun hK.subset (interior_subset hrU) hzK
        have hA_add : A (y + r • s) = A y + r • (s : E) := by
          change -p₀.val + ((y : E) + r • (s : E)) = (-p₀.val + (y : E)) + r • (s : E); abel
        rw [hA_add, inner_add_left, real_inner_smul_left] at hle
        nth_rw 1 [real_inner_comm] at hle
        rw [hzA, ← hA_add] at hle
        change ⟪(s : E), z⟫ ≤ r⁻¹ * (g (y + r • s) - g y)
        rw [le_inv_mul_iff₀ hr.1]
        dsimp only [g] at hle ⊢; linarith
      exact le_antisymm (hdir w)
        (by have h1 := hdir (-w); rw [Submodule.coe_neg, inner_neg_left, map_neg] at h1; linarith)
    have horth_diff : ∀ w : W, ⟪(w : E), z₁ - z₂⟫ = 0 := fun w ↦ by
      rw [inner_sub_right, hfderiv_eq z₁ hz₁_K hAz₁ w, hfderiv_eq z₂ hz₂_K hAz₂ w, sub_self]
    have hdiff_A : ⟪z₁ - z₂, A y⟫ = 0 := by rw [inner_sub_left, hAz₁, hAz₂, sub_self]
    have hp₀_diff : ⟪z₁ - z₂, p₀.val⟫ = 0 := by
      have hy_diff : ⟪z₁ - z₂, (y : E)⟫ = 0 := by rw [real_inner_comm]; exact horth_diff y
      change ⟪z₁ - z₂, -p₀.val + (y : E)⟫ = 0 at hdiff_A
      rw [inner_add_right, inner_neg_right, hy_diff] at hdiff_A; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      (horth_diff ⟨z₁ - z₂, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hp₀_diff⟩))
  calc dimH (singularDualDirections C K)
      ≤ dimH (gnomonicInv p₀ '' {y ∈ U₀ | ¬ DifferentiableAt ℝ g y}) := dimH_mono hsub
    _ ≤ dimH {y ∈ U₀ | ¬ DifferentiableAt ℝ g y} := (lipschitzWith_gnomonicInv p₀).dimH_image_le _
    _ ≤ ((Module.finrank ℝ W - 1 : ℕ) : ℝ≥0∞) :=
        dimH_not_differentiableAt_le_of_convexOn hW_dim hU₀_open hU₀_conv hg_conv
    _ = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by rw [hW_rank]; rfl

private lemma dimH_frontier_le_sub_one_of_subset_closedBall {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {D : Set W} (hD_conv : Convex ℝ D) (hD_cpt : IsCompact D) (hD_int : (interior D).Nonempty)
    {R : ℝ} (hR : 0 < R) (hD_sub : D ⊆ closedBall (0 : W) R) :
    dimH (frontier D) ≤ ((Module.finrank ℝ W - 1 : ℕ) : ℝ≥0∞) := by
  borelize W
  let A_body : ConvexBody W :=
    ⟨D, hD_conv, hD_cpt, ⟨hD_int.some, interior_subset hD_int.some_mem⟩⟩
  let B_body : ConvexBody W := ConvexBody.closedBall (0 : W) _ hR.le
  have hAB : (A_body : Set W) ⊆ B_body := fun y hy ↦ by
    rw [ConvexBody.coe_closedBall]; exact hD_sub hy
  have hmono := euclideanHausdorffMeasure_frontier_mono hAB hD_int
  have hsph_eq : frontier (B_body : Set W) = R • sphere (0 : W) 1 := by
    rw [ConvexBody.coe_closedBall, frontier_closedBall (0 : W) hR.ne']
    ext w
    rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_sphere_zero_iff_norm,
      mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact ⟨fun h ↦ by rw [h, inv_mul_cancel₀ hR.ne'],
      fun h ↦ by rw [← mul_one R, ← h, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]⟩
  rw [hsph_eq, euclideanHausdorffMeasure_smul_pos (Module.finrank ℝ W - 1) hR,
    TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal] at hmono
  have hfin : μHE[Module.finrank ℝ W - 1] (frontier D) < ∞ :=
    hmono.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top)
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_lt_top_iff] at hfin
  have htop : μH[(((Module.finrank ℝ W - 1 : ℕ) : ℝ≥0) : ℝ)] (frontier D) ≠ ∞ := by
    rw [NNReal.coe_natCast]; exact hfin.ne
  exact (dimH_le_of_hausdorffMeasure_ne_top htop).trans_eq (ENNReal.coe_natCast _)

/-- **Hausdorff dimension of polar cone boundary on the unit sphere**: in dimension `n ≥ 2`,
for a salient proper cone `C` with nonempty interior,
`{u : sphere 0 1 | u.1 ∈ frontier (polarCone C)}` has Hausdorff dimension at most `n - 2`. -/
theorem dimH_frontier_polarCone_sphere_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) :
    dimH {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (polarCone C : Set E)} ≤
      ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, hv₀_norm, hv₀_int, hv₀_pol⟩ :=
    exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  let p₀ : Metric.sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
  have hp₀ : p₀ ∈ omegaCone C := hv₀_int
  let W := (ℝ ∙ p₀.val)ᗮ
  have hW_rank : Module.finrank ℝ W = Module.finrank ℝ E - 1 :=
    finrank_orthogonal_span_sub_one (norm_eq_of_mem_sphere p₀)
  let A := gnomonicAffine p₀
  let D : Set W := A ⁻¹' (polarCone C : Set E)
  have hD_closed : IsClosed D :=
    (polarCone C).isClosed.preimage (continuous_const.add continuous_subtypeVal)
  have hD_conv : Convex ℝ D := (polarCone C).convex.affine_preimage A
  have hp₀_polar : -(-p₀.val) ∈ interior (polarCone (polarCone C) : Set E) := by
    rw [neg_neg, polarCone_polarCone]; exact hp₀
  obtain ⟨c₁, hc₁, hbound⟩ := exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone hp₀_polar
  have hD_sub_ball : D ⊆ closedBall (0 : W) c₁⁻¹ := fun y hy ↦ by
    have hinner : ⟪A y, -p₀.val⟫ = 1 := by
      have hy0 : ⟪(y : E), p₀.val⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      change ⟪-p₀.val + (y : E), -p₀.val⟫ = 1
      rw [inner_add_left, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere p₀, one_pow, inner_neg_right, hy0, neg_zero, add_zero]
    have hc₁_le : c₁ * ‖A y‖ ≤ 1 := (hbound (A y) hy).trans_eq hinner
    have hy_le_Ay : ‖y‖ ≤ ‖A y‖ := by
      have hy0 : ⟪p₀.val, (y : E)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
      have hsq : ‖A y‖ ^ 2 = 1 + ‖(y : E)‖ ^ 2 := by
        change ‖-p₀.val + (y : E)‖ ^ 2 = 1 + ‖(y : E)‖ ^ 2
        rw [@norm_add_sq_real, norm_neg, norm_eq_of_mem_sphere p₀, one_pow, inner_neg_left, hy0,
          neg_zero, mul_zero, add_zero]
      exact le_of_sq_le_sq (by change ‖(y : E)‖ ^ 2 ≤ ‖A y‖ ^ 2; rw [hsq]; linarith)
        (norm_nonneg _)
    rw [mem_closedBall, dist_zero_right, inv_eq_one_div, le_div_iff₀ hc₁]
    linarith [mul_le_mul_of_nonneg_right hy_le_Ay hc₁.le]
  have hD_cpt : IsCompact D := (isCompact_closedBall (0 : W) c₁⁻¹).of_isClosed_subset hD_closed
    hD_sub_ball
  have hy₀_int : (0 : W) ∈ interior D :=
    interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (continuous_const.add continuous_subtypeVal))
      (by change -p₀.val + (0 : E) ∈ interior (polarCone C : Set E); simpa using hv₀_pol)
  have hsub_fr : {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (polarCone C : Set E)} ⊆
      gnomonicInv p₀ '' frontier D := by
    intro u hu
    have hu_pol : u.val ∈ (polarCone C : Set E) :=
      (polarCone C).isClosed.closure_eq ▸ frontier_subset_closure hu
    have ht : 0 < -⟪u.val, p₀.val⟫ := neg_inner_pos_of_mem_polarCone hp₀ hu_pol
      (fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1)
    set t : ℝ := -⟪u.val, p₀.val⟫
    let y : W := gnomonicPt p₀ u.val ht
    have hy_mem : y ∈ D := by
      change A y ∈ (polarCone C : Set E)
      rw [gnomonicAffine_gnomonicPt]; exact (polarCone C).smul_mem hu_pol (inv_nonneg.mpr ht.le)
    have hy_not_int : y ∉ interior D := fun hy_int ↦ by
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy_int)
      let proj : E → W := fun z ↦ ⟨z - ⟪z, p₀.val⟫ • p₀.val, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p₀, one_pow,
          mul_one, sub_self]⟩
      let mapW : E → W := fun z ↦ proj ((-⟪z, p₀.val⟫)⁻¹ • z)
      have hup : ⟪u.val, p₀.val⟫ = -t := by simp [t]
      have hut_one : -⟪t⁻¹ • u.val, p₀.val⟫ = 1 := by
        rw [real_inner_smul_left, hup, mul_neg, neg_neg, inv_mul_cancel₀ ht.ne']
      have hcont_proj : Continuous proj := Continuous.subtype_mk
        ((continuous_id (X := E)).sub
          (((continuous_id (X := E)).inner continuous_const).smul continuous_const)) _
      have hcont_at : ContinuousAt mapW (t⁻¹ • u.val) := hcont_proj.continuousAt.comp
        ((((continuous_id (X := E)).inner continuous_const).neg.continuousAt.inv₀
          (by change -⟪t⁻¹ • u.val, p₀.val⟫ ≠ 0; rw [hut_one]; exact one_ne_zero)).smul
            continuousAt_id)
      have hmap_at : mapW (t⁻¹ • u.val) = y := by
        refine Subtype.ext ?_
        change ((-⟪t⁻¹ • u.val, p₀.val⟫)⁻¹ • (t⁻¹ • u.val)) -
          ⟪(-⟪t⁻¹ • u.val, p₀.val⟫)⁻¹ • (t⁻¹ • u.val), p₀.val⟫ • p₀.val = t⁻¹ • u.val + p₀.val
        rw [hut_one, inv_one, one_smul, real_inner_smul_left, hup, mul_neg,
          inv_mul_cancel₀ ht.ne', neg_one_smul, sub_neg_eq_add]
      have hpre := hcont_at.preimage_mem_nhds (by rw [hmap_at]; exact Metric.ball_mem_nhds y hδ)
      have hneg_lt : (fun z : E ↦ ⟪z, p₀.val⟫) ⁻¹' Iio 0 ∈ 𝓝 (t⁻¹ • u.val) :=
        (isOpen_Iio.preimage (continuous_id.inner continuous_const)).mem_nhds (by
          change ⟪t⁻¹ • u.val, p₀.val⟫ < 0
          rw [real_inner_smul_left, hup, mul_neg, inv_mul_cancel₀ ht.ne']; norm_num)
      obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre hneg_lt)
      have hsub_pol : ball (t⁻¹ • u.val) ε ⊆ (polarCone C : Set E) := fun z hz ↦ by
        obtain ⟨hz1, hz2⟩ := hε_ball hz
        have hz_pos : 0 < -⟪z, p₀.val⟫ := neg_pos.mpr hz2
        have hAz : A (mapW z) = (-⟪z, p₀.val⟫)⁻¹ • z := by
          have hinner_eq : ⟪(-⟪z, p₀.val⟫)⁻¹ • z, p₀.val⟫ = -1 := by
            rw [real_inner_smul_left, inv_neg, neg_mul,
              inv_mul_cancel₀ (neg_ne_zero.mp hz_pos.ne')]
          change -p₀.val + (((-⟪z, p₀.val⟫)⁻¹ • z) - ⟪(-⟪z, p₀.val⟫)⁻¹ • z, p₀.val⟫ • p₀.val) = _
          rw [hinner_eq, neg_one_smul, sub_neg_eq_add]; abel
        have hmap_D : A (mapW z) ∈ (polarCone C : Set E) :=
          interior_subset (s := D) (hδ_ball hz1)
        rw [hAz] at hmap_D
        have hz_mem := (polarCone C).smul_mem hmap_D hz_pos.le
        rwa [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul] at hz_mem
      have hu_int := smul_mem_interior_cone_local ht
        (mem_interior.mpr ⟨ball (t⁻¹ • u.val) ε, hsub_pol, isOpen_ball, mem_ball_self hε⟩)
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hu_int; exact hu.2 hu_int
    exact ⟨y, ⟨hD_closed.closure_eq.symm ▸ hy_mem, hy_not_int⟩, gnomonicInv_gnomonicPt ht⟩
  let R : ℝ := max 1 c₁⁻¹
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₁⁻¹)
  calc dimH {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (polarCone C : Set E)}
      ≤ dimH (gnomonicInv p₀ '' frontier D) := dimH_mono hsub_fr
    _ ≤ dimH (frontier D) := (lipschitzWith_gnomonicInv p₀).dimH_image_le _
    _ ≤ ((Module.finrank ℝ W - 1 : ℕ) : ℝ≥0∞) :=
        dimH_frontier_le_sub_one_of_subset_closedBall hD_conv hD_cpt ⟨0, hy₀_int⟩ hR
          (hD_sub_ball.trans (closedBall_subset_closedBall (le_max_right 1 c₁⁻¹)))
    _ = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by rw [hW_rank]; rfl

end DualSingularSets

/-! ### Section 3: Nullity propagation on `closure (omegaDualCone C)` -/

section NullityPropagation

/-- **Nullity propagation on `closure (omegaDualCone C)`**: if a measure `μ` on `sphere (0 : E) 1`
vanishes on every measurable subset of `closure (omegaDualCone C)` of Hausdorff dimension equal to
`finrank ℝ E - 2`, then it vanishes on every measurable subset of `closure (omegaDualCone C)` of
Hausdorff dimension at most `finrank ℝ E - 2`. -/
theorem measure_eq_zero_of_dimH_le_of_subset_closure_omegaDualCone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {μ : Measure (Metric.sphere (0 : E) 1)}
    (hnull : ∀ s : Set (Metric.sphere (0 : E) 1), MeasurableSet s →
      s ⊆ closure (omegaDualCone C) → dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) →
      μ s = 0)
    {s : Set (Metric.sphere (0 : E) 1)} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ closure (omegaDualCone C))
    (hs_dim : dimH s ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞)) :
    μ s = 0 := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, hv₀_norm, _, hv₀_pol⟩ :=
    exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  let u₀ : Metric.sphere (0 : E) 1 :=
    ⟨-v₀, mem_sphere_zero_iff_norm.mpr (by simpa using hv₀_norm)⟩
  have hu₀_om : u₀ ∈ omegaDualCone C := hv₀_pol
  let U := (ℝ ∙ u₀.val)ᗮ
  have hU_rank : Module.finrank ℝ U = Module.finrank ℝ E - 1 :=
    finrank_orthogonal_span_sub_one (norm_eq_of_mem_sphere u₀)
  have hU_nontriv : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₁_raw, hv₁_ne⟩ := exists_ne (0 : U)
  let v₁ : U := ‖v₁_raw‖⁻¹ • v₁_raw
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁_ne)]
  let W := (ℝ ∙ v₁)ᗮ
  have hW_rank : Module.finrank ℝ W = Module.finrank ℝ E - 2 := by
    have h1 := finrank_orthogonal_span_sub_one hv₁_norm; rw [hU_rank] at h1; omega
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hu₀_om)
  let r : ℝ := min (1 / 2 : ℝ) (δ / 3)
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  let B₀ : Set W := closedBall (0 : W) r
  have hB₀_dim : dimH B₀ = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
    rw [Real.dimH_of_nonempty_interior
      ⟨0, by rw [interior_closedBall 0 hr_pos.ne']; exact mem_ball_self hr_pos⟩, hW_rank]
  let toE : W → E := fun w ↦ ((w : U) : E)
  have htoE_orth : ∀ w : W, ⟪toE w, u₀.val⟫ = 0 := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (w : U).property
  have htoE_orth' : ∀ w : W, ⟪u₀.val, toE w⟫ = 0 := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w : U).property
  have htoE_ge : ∀ w : W, 1 ≤ ‖u₀.val + toE w‖ := fun w ↦ by
    have hsq : ‖u₀.val + toE w‖ ^ 2 = 1 + ‖toE w‖ ^ 2 := by
      rw [@norm_add_sq_real, norm_eq_of_mem_sphere u₀, one_pow, htoE_orth' w, mul_zero, add_zero]
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖toE w‖]) (norm_nonneg _)
  let φ : W → Metric.sphere (0 : E) 1 := fun w ↦
    ⟨‖u₀.val + toE w‖⁻¹ • (u₀.val + toE w), by
      have hne : u₀.val + toE w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (htoE_ge w))
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
  have hφ_lip : LipschitzWith 2 φ := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [Subtype.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
    refine (unit_inv_smul_sub_le (htoE_ge w₁) (htoE_ge w₂)).trans_eq ?_
    rw [show (u₀.val + toE w₁) - (u₀.val + toE w₂) = toE (w₁ - w₂) by
      simp only [toE, Submodule.coe_sub]; abel]
    change 2 * ‖w₁ - w₂‖ = 2 * dist w₁ w₂; rw [dist_eq_norm]
  let S₀ : Set (Metric.sphere (0 : E) 1) := φ '' B₀
  have hS₀_meas : MeasurableSet S₀ :=
    ((isCompact_closedBall 0 r).image hφ_lip.continuous).isClosed.measurableSet
  have hS₀_sub : S₀ ⊆ omegaDualCone C := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_omegaDualCone]; refine hδ_ball ?_; rw [mem_ball, dist_eq_norm]
    have h0 : φ 0 = u₀ := Subtype.ext <| by
      change ‖u₀.val + toE 0‖⁻¹ • (u₀.val + toE 0) = u₀.val
      rw [show toE 0 = 0 from rfl, add_zero, norm_eq_of_mem_sphere u₀, inv_one, one_smul]
    have hdist := hφ_lip.dist_le_mul w 0
    rw [h0, Subtype.dist_eq, dist_eq_norm, dist_zero_right, NNReal.coe_ofNat] at hdist
    have hw_le : ‖w‖ ≤ δ / 3 := (mem_closedBall_zero_iff.mp hw).trans (min_le_right _ _)
    linarith
  have hS₀_dim : dimH S₀ = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
    refine le_antisymm ((hφ_lip.dimH_image_le B₀).trans_eq hB₀_dim) ?_
    let invφ : Metric.sphere (0 : E) 1 → W := fun u ↦
      if h : (⟪u.val, u₀.val⟫)⁻¹ • u.val - u₀.val ∈ (toE '' B₀) then Classical.choose h else 0
    have hinner : ∀ w : W, ⟪(φ w).val, u₀.val⟫ = ‖u₀.val + toE w‖⁻¹ := fun w ↦ by
      change ⟪‖u₀.val + toE w‖⁻¹ • (u₀.val + toE w), u₀.val⟫ = _
      rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u₀, one_pow, htoE_orth w, add_zero, mul_one]
    have hrec : ∀ w : W, (⟪(φ w).val, u₀.val⟫)⁻¹ • (φ w).val - u₀.val = toE w := fun w ↦ by
      rw [hinner w, inv_inv]
      change ‖u₀.val + toE w‖ • (‖u₀.val + toE w‖⁻¹ • (u₀.val + toE w)) - u₀.val = toE w
      rw [smul_smul, mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (htoE_ge w)).ne',
        one_smul, add_sub_cancel_left]
    have hinvφ_left : ∀ w ∈ B₀, invφ (φ w) = w := fun w hw ↦ by
      have hex : (⟪(φ w).val, u₀.val⟫)⁻¹ • (φ w).val - u₀.val ∈ toE '' B₀ := ⟨w, hw, (hrec w).symm⟩
      have heq : invφ (φ w) = Classical.choose hex := by dsimp [invφ]; split_ifs; rfl
      exact Subtype.ext (Subtype.ext (heq ▸ (Classical.choose_spec hex).2.trans (hrec w)))
    have hinvφ_lip : LipschitzOnWith 6 invφ S₀ := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      rw [hinvφ_left w₁ hw₁, hinvφ_left w₂ hw₂]
      have ht_ge : ∀ w ∈ B₀, 1 / 2 ≤ ⟪(φ w).val, u₀.val⟫ := fun w hw ↦ by
        have hw_le : ‖w‖ ≤ 1 / 2 := (mem_closedBall_zero_iff.mp hw).trans (min_le_left _ _)
        have htri := norm_add_le u₀.val (toE w)
        rw [norm_eq_of_mem_sphere u₀] at htri; change ‖u₀.val + toE w‖ ≤ 1 + ‖w‖ at htri
        rw [hinner w]
        exact (one_div_le_one_div_of_le (by linarith [htoE_ge w]) (by linarith)).trans_eq
          (by norm_num)
      let t₁ := ⟪(φ w₁).val, u₀.val⟫
      let t₂ := ⟪(φ w₂).val, u₀.val⟫
      have ht₁_ge : 1 / 2 ≤ t₁ := ht_ge w₁ hw₁
      have ht₂_ge : 1 / 2 ≤ t₂ := ht_ge w₂ hw₂
      have ht₁_pos : 0 < t₁ := by linarith
      have ht₂_pos : 0 < t₂ := by linarith
      have hsplit : toE w₁ - toE w₂ =
          t₁⁻¹ • ((φ w₁).val - (φ w₂).val) + (t₁⁻¹ - t₂⁻¹) • (φ w₂).val := by
        rw [← hrec w₁, ← hrec w₂, smul_sub, sub_smul]; abel
      have h1 : ‖t₁⁻¹ • ((φ w₁).val - (φ w₂).val)‖ ≤ 2 * ‖(φ w₁).val - (φ w₂).val‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht₁_pos.le)]
        exact mul_le_mul_of_nonneg_right
          ((inv_anti₀ (by norm_num) ht₁_ge).trans_eq (by norm_num)) (norm_nonneg _)
      have h2 : ‖(t₁⁻¹ - t₂⁻¹) • (φ w₂).val‖ ≤ 4 * ‖(φ w₁).val - (φ w₂).val‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere (φ w₂), mul_one, Real.norm_eq_abs,
          inv_sub_inv ht₁_pos.ne' ht₂_pos.ne', abs_div, abs_of_pos (mul_pos ht₁_pos ht₂_pos)]
        have hnum : |t₂ - t₁| ≤ ‖(φ w₁).val - (φ w₂).val‖ := by
          dsimp [t₁, t₂]; rw [abs_sub_comm, ← inner_sub_left]
          simpa [norm_eq_of_mem_sphere u₀] using
            abs_real_inner_le_norm ((φ w₁).val - (φ w₂).val) u₀.val
        calc |t₂ - t₁| / (t₁ * t₂) ≤ |t₂ - t₁| / (1 / 4) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by nlinarith)
          _ = 4 * |t₂ - t₁| := by ring
          _ ≤ 4 * ‖(φ w₁).val - (φ w₂).val‖ := by linarith
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
      change ‖toE w₁ - toE w₂‖ ≤ 6 * ‖(φ w₁).val - (φ w₂).val‖
      exact (hsplit ▸ norm_add_le _ _).trans (by linarith)
    calc ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) = dimH B₀ := hB₀_dim.symm
      _ ≤ dimH (invφ '' S₀) := dimH_mono fun w hw ↦ ⟨φ w, ⟨w, hw, rfl⟩, hinvφ_left w hw⟩
      _ ≤ dimH S₀ := hinvφ_lip.dimH_image_le
  have hunion_dim : dimH (s ∪ S₀) = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
    rw [dimH_union, hS₀_dim, max_eq_right hs_dim]
  exact measure_mono_null subset_union_left
    (hnull (s ∪ S₀) (hs_meas.union hS₀_meas) (union_subset hs_sub (hS₀_sub.trans subset_closure))
      hunion_dim)

/-- **Nullity of `singularDualDirections` under `(n - 2)`-nullity**: any Borel measure on
`sphere (0 : E) 1` vanishing on `(n - 2)`-dimensional Borel subsets of `closure (omegaDualCone C)`
assigns measure zero to `singularDualDirections C K`. -/
theorem measure_singularDualDirections_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {μ : Measure (Metric.sphere (0 : E) 1)}
    (hnull : ∀ s : Set (Metric.sphere (0 : E) 1), MeasurableSet s →
      s ⊆ closure (omegaDualCone C) → dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) →
      μ s = 0) :
    μ (singularDualDirections C K) = 0 :=
  measure_eq_zero_of_dimH_le_of_subset_closure_omegaDualCone hdim hsal hint hnull
    (measurableSet_singularDualDirections hK) (fun _ hu ↦ subset_closure hu.1)
    (dimH_singularDualDirections_le hdim hint hK)

/-- **Nullity of the polar cone boundary under `(n - 2)`-nullity**: any Borel measure on
`sphere (0 : E) 1` vanishing on `(n - 2)`-dimensional Borel subsets of `closure (omegaDualCone C)`
assigns measure zero to `{u : sphere 0 1 | u.1 ∈ frontier (polarCone C : Set E)}`. -/
theorem measure_frontier_polarCone_sphere_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {μ : Measure (Metric.sphere (0 : E) 1)}
    (hnull : ∀ s : Set (Metric.sphere (0 : E) 1), MeasurableSet s →
      s ⊆ closure (omegaDualCone C) → dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) →
      μ s = 0) :
    μ {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (polarCone C : Set E)} = 0 := by
  have hmeas :
      MeasurableSet {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (polarCone C : Set E)} :=
    (isClosed_frontier.preimage continuous_subtypeVal).measurableSet
  have hsub : {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (polarCone C : Set E)} ⊆
      closure (omegaDualCone C) := fun u hu ↦ by
    rw [closure_omegaDualCone_eq hsal]
    have hcl : u.val ∈ closure (polarCone C : Set E) := frontier_subset_closure hu
    rwa [(polarCone C).isClosed.closure_eq] at hcl
  exact measure_eq_zero_of_dimH_le_of_subset_closure_omegaDualCone hdim hsal hint hnull
    hmeas hsub (dimH_frontier_polarCone_sphere_le hdim hsal hint)

/-- Under `(n - 2)`-dimensional nullity on `closure (omegaDualCone C)`, `μ` assigns the same
measure to `omegaDualCone C` and `closure (omegaDualCone C)`. -/
theorem measure_omegaDualCone_eq_measure_closure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {μ : Measure (Metric.sphere (0 : E) 1)}
    (hnull : ∀ s : Set (Metric.sphere (0 : E) 1), MeasurableSet s →
      s ⊆ closure (omegaDualCone C) → dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) →
      μ s = 0) :
    μ (omegaDualCone C) = μ (closure (omegaDualCone C)) := by
  have hdiff_sub : closure (omegaDualCone C) \ omegaDualCone C ⊆
      {u : Metric.sphere (0 : E) 1 | u.val ∈ frontier (polarCone C : Set E)} := fun u ⟨h1, h2⟩ ↦ by
    rw [closure_omegaDualCone_eq hsal] at h1; rw [mem_omegaDualCone] at h2
    exact (polarCone C).isClosed.frontier_eq.symm ▸ ⟨h1, h2⟩
  have hdiff_zero : μ (closure (omegaDualCone C) \ omegaDualCone C) = 0 :=
    measure_mono_null hdiff_sub (measure_frontier_polarCone_sphere_eq_zero hdim hsal hint hnull)
  refine le_antisymm (measure_mono subset_closure) ?_
  calc μ (closure (omegaDualCone C))
      ≤ μ (omegaDualCone C ∪ (closure (omegaDualCone C) \ omegaDualCone C)) :=
        measure_mono fun u hu ↦ by by_cases h : u ∈ omegaDualCone C <;> tauto
    _ ≤ μ (omegaDualCone C) + μ (closure (omegaDualCone C) \ omegaDualCone C) :=
        measure_union_le _ _
    _ = μ (omegaDualCone C) := by rw [hdiff_zero, add_zero]

/-- If in addition `μ` is supported on `closure (omegaDualCone C)`, then
`μ (omegaDualCone C) = μ Set.univ`. -/
theorem measure_omegaDualCone_eq_univ {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {μ : Measure (Metric.sphere (0 : E) 1)}
    (hnull : ∀ s : Set (Metric.sphere (0 : E) 1), MeasurableSet s →
      s ⊆ closure (omegaDualCone C) → dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) →
      μ s = 0)
    (hsupp : μ (closure (omegaDualCone C))ᶜ = 0) :
    μ (omegaDualCone C) = μ Set.univ := by
  rw [measure_omegaDualCone_eq_measure_closure hdim hsal hint hnull]
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  calc μ Set.univ
      ≤ μ (closure (omegaDualCone C) ∪ (closure (omegaDualCone C))ᶜ) := by rw [union_compl_self]
    _ ≤ μ (closure (omegaDualCone C)) + μ (closure (omegaDualCone C))ᶜ := measure_union_le _ _
    _ = μ (closure (omegaDualCone C)) := by rw [hsupp, add_zero]

end NullityPropagation

/-! ### Section 4: Canonical spherical measure compatibility and Euclidean witnesses -/

section Witnesses

/-- In dimension `n ≥ 2`, Mathlib's spherical measure `(volume : Measure E).toSphere` vanishes on
every subset of `sphere (0 : E) 1` of Hausdorff dimension `n - 2`. -/
theorem toSphere_eq_zero_of_dimH_eq_sub_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (hdim : 2 ≤ Module.finrank ℝ E) {s : Set (Metric.sphere (0 : E) 1)}
    (hs_dim : dimH s = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞)) :
    (volume : Measure E).toSphere s = 0 := by
  have hemb : MeasurableEmbedding ((↑) : Metric.sphere (0 : E) 1 → E) :=
    MeasurableEmbedding.subtypeVal (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet
  have hlt : dimH (((↑) : Metric.sphere (0 : E) 1 → E) '' s) <
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    rw [isometry_subtypeVal.dimH_image, hs_dim, ENNReal.coe_natCast]
    exact_mod_cast (by omega : Module.finrank ℝ E - 2 < Module.finrank ℝ E - 1)
  let vol₀ : Measure E := @volume E measureSpaceOfInnerProductSpace
  have hvol₀_s : vol₀.toSphere s = 0 := by
    rw [@TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure E _ _ _ _ _,
      hemb.comap_apply, MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff,
      ← NNReal.coe_natCast]
    exact hausdorffMeasure_of_dimH_lt hlt
  let t : Set (Metric.sphere (0 : E) 1) := toMeasurable vol₀.toSphere s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable vol₀.toSphere s
  have hcone_vol₀ : vol₀ (Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : E) 1 → E) '' t)) = 0 := by
    have ht_vol₀ : vol₀.toSphere t = 0 := (measure_toMeasurable s).trans hvol₀_s
    rw [Measure.toSphere_apply' vol₀ ht_meas] at ht_vol₀
    exact (mul_eq_zero.mp ht_vol₀).resolve_left
      (by exact_mod_cast (by omega : 0 < Module.finrank ℝ E).ne')
  have : vol₀.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar _
  have hac : (volume : Measure E) ≪ vol₀ :=
    Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure E) vol₀
  have ht_zero : (volume : Measure E).toSphere t = 0 := by
    rw [Measure.toSphere_apply' (volume : Measure E) ht_meas, hac hcone_vol₀, mul_zero]
  exact le_antisymm ((measure_mono (subset_toMeasurable vol₀.toSphere s)).trans_eq ht_zero) bot_le

/-- Sharpness witness for `dimH_not_differentiableAt_le_of_convexOn`: on
`EuclideanSpace ℝ (Fin 2)`, the non-differentiability locus of `absCoordZeroEuclideanFinTwo`
has Hausdorff dimension `1`. -/
theorem dimH_not_differentiableAt_absCoordZero_eq_one :
    dimH {x : EuclideanSpace ℝ (Fin 2) |
      ¬ DifferentiableAt ℝ absCoordZeroEuclideanFinTwo x} = 1 := by
  have hle : dimH {x : EuclideanSpace ℝ (Fin 2) |
      ¬ DifferentiableAt ℝ absCoordZeroEuclideanFinTwo x} ≤ 1 := by
    simpa [finrank_euclideanSpace_fin] using dimH_not_differentiableAt_le_of_convexOn
      (E := EuclideanSpace ℝ (Fin 2)) (by rw [finrank_euclideanSpace_fin]; omega)
      isOpen_univ convex_univ convexOn_absCoordZeroEuclideanFinTwo
  refine le_antisymm hle ?_
  let p₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hp_ne : p₀ ≠ p₁ := fun heq ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
    change (0 : ℝ) = 1 at h0; norm_num at h0
  have hseg_sub : segment ℝ p₀ p₁ ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ¬ DifferentiableAt ℝ absCoordZeroEuclideanFinTwo x} := by
    intro x hx hdiff
    rw [segment_eq_image] at hx; obtain ⟨t, _, rfl⟩ := hx
    have hx0 : ((1 - t) • p₀ + t • p₁) 0 = 0 := by change (1 - t) * 0 + t * 0 = 0; ring
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((1 - t) • p₀ + t • p₁) + s • e₀
    have hγ0 : γ 0 = (1 - t) • p₀ + t • p₁ := by simp [γ]
    have hdg : DifferentiableAt ℝ absCoordZeroEuclideanFinTwo (γ 0) := by rwa [hγ0]
    have hline : DifferentiableAt ℝ (absCoordZeroEuclideanFinTwo ∘ γ) 0 :=
      hdg.comp 0 ((differentiableAt_id.smul_const e₀).const_add _)
    have heq : absCoordZeroEuclideanFinTwo ∘ γ = (abs : ℝ → ℝ) := by
      ext s; simp only [Function.comp_apply, γ]; rw [absCoordZeroEuclideanFinTwo_def]
      change |((1 - t) • p₀ + t • p₁) 0 + s * 1| = |s|; rw [hx0, zero_add, mul_one]
    rw [heq] at hline
    have hline0 : DifferentiableAt ℝ (abs : ℝ → ℝ) (-0) := by simpa using hline
    have hneg_deriv : deriv (abs : ℝ → ℝ) 0 = -deriv (abs : ℝ → ℝ) 0 := by
      have hcomp : HasDerivAt (fun s : ℝ ↦ |(-s)|) (deriv (abs : ℝ → ℝ) (-0) * (-1)) 0 :=
        hline0.hasDerivAt.comp 0 (hasDerivAt_neg (0 : ℝ))
      have heq_neg : (fun s : ℝ ↦ |(-s)|) = (abs : ℝ → ℝ) := by ext s; exact abs_neg s
      rw [heq_neg, neg_zero] at hcomp; linarith [hcomp.deriv]
    have hpos_deriv : deriv (abs : ℝ → ℝ) 0 = 1 := by
      refine tendsto_nhds_unique (hline.hasDerivAt.tendsto_slope_zero_right.congr' ?_)
        tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [smul_eq_mul, abs_of_pos (mem_Ioi.mp hs), inv_mul_cancel₀ (mem_Ioi.mp hs).ne']
    linarith
  calc (1 : ℝ≥0∞) = dimH (segment ℝ p₀ p₁) := (Real.dimH_segment hp_ne).symm
    _ ≤ dimH {x : EuclideanSpace ℝ (Fin 2) |
          ¬ DifferentiableAt ℝ absCoordZeroEuclideanFinTwo x} := dimH_mono hseg_sub

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for `nonnegQuadrantFinTwo` and
`truncatedQuadrantFinTwo`, `singularDualDirections` is nonempty, measurable, has Hausdorff
dimension `0`, and has `toSphere`-measure `0`, while `omegaDualCone` and
`closure (omegaDualCone)` carry equal positive measure. -/
theorem singularDualDirections_truncatedQuadrantFinTwo_witness :
    (singularDualDirections nonnegQuadrantFinTwo truncatedQuadrantFinTwo).Nonempty ∧
    MeasurableSet (singularDualDirections nonnegQuadrantFinTwo truncatedQuadrantFinTwo) ∧
    dimH (singularDualDirections nonnegQuadrantFinTwo truncatedQuadrantFinTwo) = 0 ∧
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
      (singularDualDirections nonnegQuadrantFinTwo truncatedQuadrantFinTwo) = 0 ∧
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
      (omegaDualCone nonnegQuadrantFinTwo) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
        (closure (omegaDualCone nonnegQuadrantFinTwo)) := by
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  have hnull : ∀ s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      MeasurableSet s → s ⊆ closure (omegaDualCone nonnegQuadrantFinTwo) →
      dimH s = ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 2 : ℕ) : ℝ≥0∞) →
      μ s = 0 := fun s _ _ hdim_s ↦ toSphere_eq_zero_of_dimH_eq_sub_two hdim hdim_s
  have hdim_le :
      dimH (singularDualDirections nonnegQuadrantFinTwo truncatedQuadrantFinTwo) ≤ 0 := by
    simpa [finrank_euclideanSpace_fin] using dimH_singularDualDirections_le hdim
      interior_nonnegQuadrantFinTwo_nonempty isCPseudoCone_truncatedQuadrantFinTwo
  refine ⟨⟨_, mem_singularDualDirections_truncatedQuadrantFinTwo⟩,
    measurableSet_singularDualDirections isCPseudoCone_truncatedQuadrantFinTwo,
    le_antisymm hdim_le bot_le,
    measure_singularDualDirections_eq_zero hdim salient_nonnegQuadrantFinTwo
      interior_nonnegQuadrantFinTwo_nonempty isCPseudoCone_truncatedQuadrantFinTwo hnull,
    measure_omegaDualCone_eq_measure_closure hdim salient_nonnegQuadrantFinTwo
      interior_nonnegQuadrantFinTwo_nonempty hnull⟩

end Witnesses

end Convex
