module

public import PaperLib.Geometry.Convex.ConvexJoin
public import PaperLib.Geometry.Convex.InnerParallel.PlanarSteiner

import PaperLib.Geometry.Sphere.VoronoiComparison
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Nested Planar Convex Caps and Sharp Chord-Arc Hausdorff Excess

Planar Cauchy perimeter increments for point extensions and supporting half-disks on compact convex
subsets of $\mathbb{R}^2$, together with the sharp Euclidean Burago--Zalgaller Hausdorff--length
excess inequality
$L(D')^2 \ge L(D)^2 + 4\,d_{\mathrm{H}}(\gamma_{D'}, \gamma_D)^2$
for nested planar convex caps sharing a boundary chord and its isosceles-triangle sharpness
equality.

## Main declarations

- Planar width and Cauchy perimeter increments:
  `ConvexBody.two_mul_width_le_planarCauchyPerimeter`,
  `ConvexBody.planarCauchyPerimeter_convexHull_insert_sub_ge`,
  `ConvexBody.planarCauchyPerimeter_sub_ge_of_halfDisk_subset`.
- Complementary cap arcs and arc lengths:
  `Convex.capArc`, `Convex.capArc_def`, `Convex.capArc_segment`, `Convex.capArc_of_ne_segment`,
  `Convex.capLength`, `Convex.capLength_def`, `Convex.capLength_segment`, `Convex.capLength_mono`,
  `Convex.isCompact_capArc`, `Convex.nonempty_capArc`,
  `Convex.euclideanHausdorffMeasure_capArc_eq_capLength`.
- Sharp nested convex cap Hausdorff--length inequality and isosceles sharpness:
  `Convex.nested_convex_cap_hausdorff_excess`,
  `Convex.nested_convex_cap_isosceles_sharpness`,
  `Convex.not_exists_pos_mul_excess_nested_convex_cap`.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Planar Width Bound and Cauchy Perimeter Increments -/

namespace ConvexBody

section PlanarCauchyIncrement

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private lemma integral_toSphere_real (g : Metric.sphere (0 : ℝ) 1 → ℝ) :
    ∫ u : Metric.sphere (0 : ℝ) 1, g u ∂(volume : Measure ℝ).toSphere =
      g ⟨1, by simp⟩ + g ⟨-1, by simp⟩ := by
  set p₁ : Metric.sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  set p₂ : Metric.sphere (0 : ℝ) 1 := ⟨-1, by simp⟩
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have hval := congrArg Subtype.val h; norm_num [p₁, p₂] at hval
  have huniv : (Set.univ : Set (Metric.sphere (0 : ℝ) 1)) = {p₁} ∪ {p₂} := Set.ext fun u ↦ by
    simp only [mem_univ, mem_union, mem_singleton_iff, true_iff, Subtype.ext_iff]
    exact (abs_eq zero_le_one).mp (by rw [← Real.norm_eq_abs]; exact norm_eq_of_mem_sphere u)
  have hvol₁ : (volume : Measure ℝ).toSphere {p₁} = 1 := by
    rw [Measure.toSphere_apply' volume (measurableSet_singleton p₁), Module.finrank_self,
      Nat.cast_one, one_mul,
      show Ioo (0 : ℝ) 1 • (Subtype.val '' ({p₁} : Set _)) = Ioo 0 1 by ext x; simp [p₁],
      Real.volume_Ioo]; norm_num
  have hvol₂ : (volume : Measure ℝ).toSphere {p₂} = 1 := by
    rw [Measure.toSphere_apply' volume (measurableSet_singleton p₂), Module.finrank_self,
      Nat.cast_one, one_mul,
      show Ioo (0 : ℝ) 1 • (Subtype.val '' ({p₂} : Set _)) = Ioo (-1) 0 by
        ext x; rw [image_singleton]
        refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦
          ⟨-x, ⟨by linarith, by linarith⟩, -1, rfl, by change (-x) * (-1) = x; ring⟩⟩
        rw [mem_singleton_iff.mp hb] at h; change a * (-1) = x at h
        exact ⟨by linarith [ha.2], by linarith [ha.1]⟩,
      Real.volume_Ioo]; norm_num
  rw [← setIntegral_univ, huniv, setIntegral_union (disjoint_singleton.mpr hne)
    (measurableSet_singleton p₂) (integrableOn_singleton eNorm_lt_top.ne)
    (integrableOn_singleton eNorm_lt_top.ne)]
  simp [hvol₁, hvol₂]

private lemma integral_toSphere_linearIsometryEquiv {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [MeasurableSpace F₂] [BorelSpace F₂]
    (T : F₁ ≃ₗᵢ[ℝ] F₂) (h : Metric.sphere (0 : F₂) 1 → ℝ) :
    ∫ u : Metric.sphere (0 : F₁) 1,
        h ⟨T u.val, by simp [norm_eq_of_mem_sphere]⟩ ∂(volume : Measure F₁).toSphere =
      ∫ v : Metric.sphere (0 : F₂) 1, h v ∂(volume : Measure F₂).toSphere := by
  let g : Metric.sphere (0 : F₁) 1 → Metric.sphere (0 : F₂) 1 :=
    Subtype.map T fun _ hx ↦ by simpa using hx
  have hg_mp : MeasurePreserving g (volume : Measure F₁).toSphere (volume : Measure F₂).toSphere :=
    ⟨T.continuous.measurable.subtype_map _,
      by rw [T.map_toSphere volume, T.measurePreserving.map_eq]⟩
  let gH : Metric.sphere (0 : F₁) 1 ≃ₜ Metric.sphere (0 : F₂) 1 :=
    ⟨⟨g, Subtype.map T.symm fun _ hx ↦ by simpa using hx,
      fun u ↦ Subtype.ext (T.symm_apply_apply u.val),
      fun v ↦ Subtype.ext (T.apply_symm_apply v.val)⟩,
      (T.continuous.comp continuous_subtypeVal).subtype_mk _,
      (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  exact hg_mp.integral_comp gH.measurableEmbedding h

private lemma norm_cos_smul_add_sin_smul {e₁ v : E₂} (he₁ : ‖e₁‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪v, e₁⟫ = 0) (t : ℝ) :
    ‖Real.cos t • e₁ + Real.sin t • v‖ = 1 := by
  have he₁v : ⟪e₁, v⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hsq : ‖Real.cos t • e₁ + Real.sin t • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he₁, hv, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, he₁v,
      mul_zero, mul_zero, mul_zero, add_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (Real.cos t • e₁ + Real.sin t • v)]

private lemma integral_toSphere_ge_quadrants {g : E₂ → ℝ} (hg : Continuous g)
    (hnonneg : ∀ u : S₁, 0 ≤ g (u : E₂)) (e₁ : S₁) :
    (∫ t in (0 : ℝ)..(Real.pi / 2),
        g (Real.cos t • (e₁ : E₂) + Real.sin t • planarRot90 (e₁ : E₂))) +
      (∫ t in (0 : ℝ)..(Real.pi / 2),
        g (Real.cos t • (e₁ : E₂) + Real.sin t • (-planarRot90 (e₁ : E₂)))) ≤
      ∫ u : S₁, g (u : E₂) ∂(volume : Measure E₂).toSphere := by
  set e₂ : E₂ := planarRot90 (e₁ : E₂)
  have he₁_norm : ‖(e₁ : E₂)‖ = 1 := norm_eq_of_mem_sphere e₁
  have he₂_norm : ‖e₂‖ = 1 := by rw [norm_planarRot90]; exact he₁_norm
  have he₂_orth : ⟪e₂, (e₁ : E₂)⟫ = 0 := inner_planarRot90_self (e₁ : E₂)
  let f : S₁ → ℝ := fun u ↦ g (u : E₂)
  have : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₂) 1)
  have hf_int : Integrable f (volume : Measure E₂).toSphere :=
    (hg.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd : 2 ≤ Module.finrank ℝ E₂ := by rw [finrank_euclideanSpace_fin]
  rw [Metric.integral_toSphere_eq_integral_polar hd e₁ hf_int]
  let W : Submodule ℝ E₂ := (ℝ ∙ (e₁ : E₂))ᗮ
  let uW : W := ⟨e₂, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr he₂_orth⟩
  have huW : ‖uW‖ = 1 := he₂_norm
  have hfinW : Module.finrank ℝ W = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e₁ : E₂))
    have he₁_ne : (e₁ : E₂) ≠ 0 := by intro h; simp [h] at he₁_norm
    rw [finrank_euclideanSpace_fin, finrank_span_singleton he₁_ne] at hsum
    exact Nat.add_left_cancel hsum
  let T : ℝ ≃ₗᵢ[ℝ] W :=
    (LinearIsometryEquiv.toSpanUnitSingleton uW huW).trans
      (LinearIsometryEquiv.ofTop _ _
        (Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_singleton (by intro h; simp [h] at huW), hfinW])))
  have hpolar_eq :
      ∫ θ : Metric.sphere (0 : W) 1,
        (∫ t in Ioo (0 : ℝ) Real.pi,
          Real.sin t ^ (Module.finrank ℝ E₂ - 2) • f (Metric.polarSphere e₁ (θ, t)))
            ∂(volume : Measure W).toSphere =
      (∫ t in Ioo (0 : ℝ) Real.pi, g (Real.cos t • (e₁ : E₂) + Real.sin t • e₂)) +
        (∫ t in Ioo (0 : ℝ) Real.pi, g (Real.cos t • (e₁ : E₂) + Real.sin t • (-e₂))) := by
    rw [← integral_toSphere_linearIsometryEquiv T, integral_toSphere_real]
    have hT1 : ((T 1 : W) : E₂) = e₂ := by simp [T, uW]
    have hTm1 : ((T (-1) : W) : E₂) = -e₂ := by simp [T, uW]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [finrank_euclideanSpace_fin, show 2 - 2 = 0 by rfl, pow_zero, one_smul]
      change g (Metric.polarSphere e₁ (⟨T 1, _⟩, t) : E₂) = _
      rw [Metric.coe_polarSphere, hT1]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [finrank_euclideanSpace_fin, show 2 - 2 = 0 by rfl, pow_zero, one_smul]
      change g (Metric.polarSphere e₁ (⟨T (-1), _⟩, t) : E₂) = _
      rw [Metric.coe_polarSphere, hTm1]
  rw [hpolar_eq]
  have hquad : ∀ v : E₂, ‖v‖ = 1 → ⟪v, (e₁ : E₂)⟫ = 0 →
      (∫ t in (0 : ℝ)..(Real.pi / 2), g (Real.cos t • (e₁ : E₂) + Real.sin t • v)) ≤
        ∫ t in Ioo (0 : ℝ) Real.pi, g (Real.cos t • (e₁ : E₂) + Real.sin t • v) := by
    intro v hv horth
    let φ : ℝ → ℝ := fun t ↦ g (Real.cos t • (e₁ : E₂) + Real.sin t • v)
    have hφ_cont : Continuous φ :=
      hg.comp ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const))
    have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦
      hnonneg ⟨Real.cos t • (e₁ : E₂) + Real.sin t • v,
        (mem_sphere_zero_iff_norm).mpr (norm_cos_smul_add_sin_smul he₁_norm hv horth t)⟩
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set
      (hφ_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall hφ_nn)
      (Filter.Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩)
  exact add_le_add (hquad e₂ he₂_norm he₂_orth)
    (hquad (-e₂) (by rw [norm_neg]; exact he₂_norm) (by rw [inner_neg_left, he₂_orth, neg_zero]))

private lemma integral_posPart_cos_sub_sin {d W : ℝ} (hd : 0 ≤ d) (hW : 0 ≤ W) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), max 0 (d * Real.cos t - W * Real.sin t) =
      Real.sqrt (W ^ 2 + d ^ 2) - W := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hzero : ∫ t in (0 : ℝ)..(Real.pi / 2), max 0 (0 * Real.cos t - W * Real.sin t) =
        ∫ _ in (0 : ℝ)..(Real.pi / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
      exact max_eq_left (by nlinarith)
    rw [hzero, intervalIntegral.integral_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hW,
      sub_self]
  · set R : ℝ := Real.sqrt (W ^ 2 + d ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = W ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
    have hWR_nn : 0 ≤ W / R := div_nonneg hW hR_pos.le
    have hWR_le : W / R ≤ 1 := (div_le_one hR_pos).mpr (by nlinarith [sq_nonneg d])
    set α : ℝ := Real.arccos (W / R)
    have hα0 : 0 ≤ α := Real.arccos_nonneg _
    have hα_pi2 : α ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hWR_nn
    have hcosα : Real.cos α = W / R := Real.cos_arccos (by linarith) hWR_le
    have hsinα : Real.sin α = d / R := by
      rw [Real.sin_arccos,
        show 1 - (W / R) ^ 2 = (d / R) ^ 2 by field_simp [hR_pos.ne']; linarith [hR_sq],
        Real.sqrt_sq (div_nonneg hd_pos.le hR_pos.le)]
    have htrig : ∀ t : ℝ, d * Real.cos t - W * Real.sin t = R * Real.sin (α - t) := fun t ↦ by
      rw [Real.sin_sub, hsinα, hcosα]; field_simp [hR_pos.ne']
    have hcont : Continuous (fun t : ℝ ↦ max 0 (d * Real.cos t - W * Real.sin t)) :=
      continuous_const.max
        ((continuous_const.mul Real.continuous_cos).sub
          (continuous_const.mul Real.continuous_sin))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 α) (hcont.intervalIntegrable α (Real.pi / 2))]
    have hint1 : ∫ t in (0 : ℝ)..α, max 0 (d * Real.cos t - W * Real.sin t) = R - W := by
      have hcongr : ∫ t in (0 : ℝ)..α, max 0 (d * Real.cos t - W * Real.sin t) =
          ∫ t in (0 : ℝ)..α, (d * Real.cos t - W * Real.sin t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hα0] at ht
        have hsin : 0 ≤ Real.sin (α - t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
            (by linarith [ht.1, hα_pi2, Real.pi_pos])
        exact max_eq_right (by rw [htrig]; exact mul_nonneg hR_pos.le hsin)
      have hlin_cont : Continuous (fun t : ℝ ↦ d * Real.cos t - W * Real.sin t) :=
        (continuous_const.mul Real.continuous_cos).sub (continuous_const.mul Real.continuous_sin)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ d * Real.sin t + W * Real.cos t)
        (fun t _ ↦ (((Real.hasDerivAt_sin t).const_mul d).add
          ((Real.hasDerivAt_cos t).const_mul W)).congr_deriv (by ring))
        (hlin_cont.intervalIntegrable 0 α), hsinα, hcosα, Real.sin_zero, Real.cos_zero]
      field_simp [hR_pos.ne']; linarith [hR_sq]
    have hint2 : ∫ t in α..(Real.pi / 2), max 0 (d * Real.cos t - W * Real.sin t) = 0 := by
      have hcongr : ∫ t in α..(Real.pi / 2), max 0 (d * Real.cos t - W * Real.sin t) =
          ∫ _ in α..(Real.pi / 2), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hα_pi2] at ht
        have hsin : 0 ≤ Real.sin (t - α) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
            (by linarith [ht.2, hα0, Real.pi_pos])
        have hle : R * Real.sin (α - t) ≤ 0 := by
          rw [show α - t = -(t - α) by ring, Real.sin_neg, mul_neg]
          linarith [mul_nonneg hR_pos.le hsin]
        exact max_eq_left (htrig t ▸ hle)
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hint1, hint2, add_zero]

private lemma sqrt_excess_add_ge {a b d M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ M) :
    Real.sqrt (M ^ 2 + 4 * d ^ 2) - M ≤
      (Real.sqrt (a ^ 2 + d ^ 2) - a) + (Real.sqrt (b ^ 2 + d ^ 2) - b) := by
  set S : ℝ := a + b
  have hS_nn : 0 ≤ S := add_nonneg ha hb
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  have hstep1 : Real.sqrt (S ^ 2 + 4 * d ^ 2) ≤
      Real.sqrt (a ^ 2 + d ^ 2) + Real.sqrt (b ^ 2 + d ^ 2) := by
    have hprod : a * b + d ^ 2 ≤ Real.sqrt (a ^ 2 + d ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - b * d)])
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsqA : Real.sqrt (a ^ 2 + d ^ 2) ^ 2 = a ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
    have hsqB : Real.sqrt (b ^ 2 + d ^ 2) ^ 2 = b ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
    dsimp only [S]; nlinarith
  have hstep2 : Real.sqrt (M ^ 2 + 4 * d ^ 2) ≤ (M - S) + Real.sqrt (S ^ 2 + 4 * d ^ 2) := by
    have hS_le : S ≤ Real.sqrt (S ^ 2 + 4 * d ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hMS : 0 ≤ M - S := sub_nonneg.mpr hab
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsqS : Real.sqrt (S ^ 2 + 4 * d ^ 2) ^ 2 = S ^ 2 + 4 * d ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  dsimp only [S] at hstep1 hstep2; linarith

private lemma continuous_innerSupportFun_planar (A : ConvexBody E₂) :
    Continuous A.innerSupportFun := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (A : Set E₂)), A.sSup_norm_image_nonneg⟩
      A.supportFun := LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact A.abs_supportFun_sub_le f g
  exact (funext A.innerSupportFun_eq_supportFun_toDual) ▸
    hlip.continuous.comp (InnerProductSpace.toDual ℝ E₂).continuous

private lemma integrable_sphere_of_continuous_planar {f : E₂ → ℝ} (hf : Continuous f) :
    Integrable (fun u : S₁ ↦ f (u : E₂)) (volume : Measure E₂).toSphere := by
  have : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₂) 1)
  exact (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- For every nonempty compact convex set `D : ConvexBody ℝ²` and every unit vector `v ∈ S¹`,
twice the directional width `2 * D.width (toDual v)` is at most `D.planarCauchyPerimeter`. -/
theorem two_mul_width_le_planarCauchyPerimeter (D : ConvexBody E₂) {v : E₂}
    (hv : v ∈ Metric.sphere (0 : E₂) 1) :
    2 * D.width (InnerProductSpace.toDual ℝ E₂ v) ≤ D.planarCauchyPerimeter := by
  obtain ⟨z_pos, hz_pos, hmax⟩ := D.exists_mem_inner_eq_innerSupportFun v
  obtain ⟨z_neg, hz_neg, hmin⟩ := D.exists_mem_inner_eq_innerSupportFun (-v)
  have hv_norm : ‖v‖ = 1 := norm_eq_of_mem_sphere ⟨v, hv⟩
  have hw_eq : D.width (InnerProductSpace.toDual ℝ E₂ v) = ⟪z_pos - z_neg, v⟫ := by
    rw [width_def, ← map_neg, ← D.innerSupportFun_eq_supportFun_toDual,
      ← D.innerSupportFun_eq_supportFun_toDual, ← hmax, ← hmin, inner_neg_right, inner_sub_left]
    ring
  have hw_le : D.width (InnerProductSpace.toDual ℝ E₂ v) ≤ dist z_neg z_pos := by
    rw [hw_eq, dist_comm, dist_eq_norm]
    exact (real_inner_le_norm _ _).trans_eq (by rw [hv_norm, mul_one])
  have hseg_le : (segment z_neg z_pos).planarCauchyPerimeter ≤ D.planarCauchyPerimeter :=
    planarCauchyPerimeter_mono (by rw [coe_segment]; exact D.convex.segment_subset hz_neg hz_pos)
  rw [planarCauchyPerimeter_segment] at hseg_le
  linarith

private lemma planarCauchyPerimeter_sub_ge_core {D D' : ConvexBody E₂}
    (hDD' : (D : Set E₂) ⊆ D') {p₀ e₁ : E₂} (hp₀ : p₀ ∈ D) (he₁ : e₁ ∈ S₁)
    (houter : ∀ z ∈ D, ⟪z - p₀, e₁⟫ ≤ 0) {r : ℝ} (hr : 0 ≤ r)
    (hsupp : ∀ u : E₂, ‖u‖ = 1 → 0 ≤ ⟪u, e₁⟫ →
      ⟪p₀, u⟫ + r * ⟪u, e₁⟫ ≤ D'.innerSupportFun u) :
    Real.sqrt ((D.planarCauchyPerimeter / 2) ^ 2 + 4 * r ^ 2) - D.planarCauchyPerimeter / 2 ≤
      D'.planarCauchyPerimeter - D.planarCauchyPerimeter := by
  set e₂ : E₂ := planarRot90 e₁
  have he₁_norm : ‖e₁‖ = 1 := norm_eq_of_mem_sphere ⟨e₁, he₁⟩
  have he₂_norm : ‖e₂‖ = 1 := by rw [norm_planarRot90]; exact he₁_norm
  have he₂_mem : e₂ ∈ S₁ := (mem_sphere_zero_iff_norm).mpr he₂_norm
  have he₂_orth : ⟪e₂, e₁⟫ = 0 := inner_planarRot90_self e₁
  set W_pos : ℝ := D.innerSupportFun e₂ - ⟪p₀, e₂⟫
  set W_neg : ℝ := D.innerSupportFun (-e₂) - ⟪p₀, -e₂⟫
  have hW_pos_nn : 0 ≤ W_pos := sub_nonneg.mpr (D.inner_le_innerSupportFun e₂ hp₀)
  have hW_neg_nn : 0 ≤ W_neg := sub_nonneg.mpr (D.inner_le_innerSupportFun (-e₂) hp₀)
  have hW_sum : W_pos + W_neg ≤ D.planarCauchyPerimeter / 2 := by
    have hw : W_pos + W_neg = D.width (InnerProductSpace.toDual ℝ E₂ e₂) := by
      rw [width_def, ← map_neg, ← D.innerSupportFun_eq_supportFun_toDual,
        ← D.innerSupportFun_eq_supportFun_toDual]
      dsimp only [W_pos, W_neg]
      rw [inner_neg_right]; ring
    linarith [two_mul_width_le_planarCauchyPerimeter D he₂_mem]
  let g : E₂ → ℝ := fun u ↦ D'.innerSupportFun u - D.innerSupportFun u
  have hg_cont : Continuous g :=
    (continuous_innerSupportFun_planar D').sub (continuous_innerSupportFun_planar D)
  have hg_nn : ∀ u : S₁, 0 ≤ g (u : E₂) := fun u ↦ by
    dsimp only [g]
    rw [sub_nonneg, innerSupportFun_eq_supportFun_toDual, innerSupportFun_eq_supportFun_toDual]
    exact (coe_subset_iff_forall_supportFun_le.mp hDD') _
  have hdiff_eq : D'.planarCauchyPerimeter - D.planarCauchyPerimeter =
      ∫ u : S₁, g (u : E₂) ∂(volume : Measure E₂).toSphere := by
    rw [planarCauchyPerimeter_def, planarCauchyPerimeter_def,
      ← integral_sub (integrable_sphere_of_continuous_planar (continuous_innerSupportFun_planar D'))
        (integrable_sphere_of_continuous_planar (continuous_innerSupportFun_planar D))]
  have hquad_bound : ∀ v : E₂, ‖v‖ = 1 → ⟪v, e₁⟫ = 0 →
      Real.sqrt ((D.innerSupportFun v - ⟪p₀, v⟫) ^ 2 + r ^ 2) -
          (D.innerSupportFun v - ⟪p₀, v⟫) ≤
        ∫ t in (0 : ℝ)..(Real.pi / 2), g (Real.cos t • e₁ + Real.sin t • v) := by
    intro v hv horth
    have hWv_nn : 0 ≤ D.innerSupportFun v - ⟪p₀, v⟫ :=
      sub_nonneg.mpr (D.inner_le_innerSupportFun v hp₀)
    rw [← integral_posPart_cos_sub_sin hr hWv_nn]
    have hcont_lhs : Continuous (fun t : ℝ ↦
        max 0 (r * Real.cos t - (D.innerSupportFun v - ⟪p₀, v⟫) * Real.sin t)) :=
      continuous_const.max
        ((continuous_const.mul Real.continuous_cos).sub
          (continuous_const.mul Real.continuous_sin))
    have hcont_rhs : Continuous (fun t : ℝ ↦ g (Real.cos t • e₁ + Real.sin t • v)) :=
      hg_cont.comp ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const))
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont_lhs.intervalIntegrable 0 (Real.pi / 2))
      (hcont_rhs.intervalIntegrable 0 (Real.pi / 2)) fun t ht ↦ ?_
    set u : E₂ := Real.cos t • e₁ + Real.sin t • v
    have hu_norm : ‖u‖ = 1 := norm_cos_smul_add_sin_smul he₁_norm hv horth t
    have hcos_nn : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
    have hue₁ : ⟪u, e₁⟫ = Real.cos t := by
      dsimp only [u]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he₁_norm, one_pow, mul_one, horth, mul_zero, add_zero]
    have hlow : ⟪p₀, u⟫ + r * Real.cos t ≤ D'.innerSupportFun u :=
      hue₁ ▸ hsupp u hu_norm (hue₁ ▸ hcos_nn)
    have hhigh : D.innerSupportFun u ≤
        ⟪p₀, u⟫ + (D.innerSupportFun v - ⟪p₀, v⟫) * Real.sin t := by
      refine D.innerSupportFun_le_iff.mpr fun z hz ↦ ?_
      have hzu : ⟪z, u⟫ - ⟪p₀, u⟫ =
          Real.cos t * ⟪z - p₀, e₁⟫ + Real.sin t * ⟪z - p₀, v⟫ := by
        dsimp only [u]
        rw [← inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hzv : ⟪z - p₀, v⟫ ≤ D.innerSupportFun v - ⟪p₀, v⟫ := by
        rw [inner_sub_left]; linarith [D.inner_le_innerSupportFun v hz]
      have h1 : Real.cos t * ⟪z - p₀, e₁⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcos_nn (houter z hz)
      have h2 : Real.sin t * ⟪z - p₀, v⟫ ≤ (D.innerSupportFun v - ⟪p₀, v⟫) * Real.sin t := by
        nlinarith
      linarith
    exact max_le (hg_nn ⟨u, (mem_sphere_zero_iff_norm).mpr hu_norm⟩) (by dsimp only [g]; linarith)
  rw [hdiff_eq]
  have hq := integral_toSphere_ge_quadrants hg_cont hg_nn ⟨e₁, he₁⟩
  have hb_pos := hquad_bound e₂ he₂_norm he₂_orth
  have hb_neg := hquad_bound (-e₂) (by rw [norm_neg]; exact he₂_norm)
    (by rw [inner_neg_left, he₂_orth, neg_zero])
  linarith [sqrt_excess_add_ge hW_pos_nn hW_neg_nn hW_sum (d := r)]

private lemma inner_sub_le_zero_of_dist_le {C : Set E₂} (hC : Convex ℝ C) {p₀ q : E₂}
    (hp₀ : p₀ ∈ C) (hmin : ∀ z ∈ C, dist q p₀ ≤ dist q z) :
    ∀ z ∈ C, ⟪z - p₀, q - p₀⟫ ≤ 0 := by
  intro z hz
  by_contra hpos; push Not at hpos
  have hznz : 0 < ‖z - p₀‖ ^ 2 := by
    have hne : z - p₀ ≠ 0 := fun h ↦ by rw [h, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
    positivity
  set t : ℝ := min 1 (⟪z - p₀, q - p₀⟫ / ‖z - p₀‖ ^ 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hznz)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hcomb_mem : p₀ + t • (z - p₀) ∈ C := by
    have heq : (1 - t) • p₀ + t • z = p₀ + t • (z - p₀) := by module
    exact heq ▸ hC hp₀ hz (by linarith) ht_pos.le (by ring)
  set u : E₂ := q - p₀
  set w : E₂ := z - p₀
  have hsq_le : ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 - 2 * ⟪u, t • w⟫ + ‖t • w‖ ^ 2 := by
    have h1 : ‖u‖ ≤ ‖u - t • w‖ := by
      simpa [u, w, dist_eq_norm, show q - (p₀ + t • (z - p₀)) = (q - p₀) - t • (z - p₀) by abel]
        using hmin (p₀ + t • (z - p₀)) hcomb_mem
    linarith [norm_sub_sq_real u (t • w), mul_self_le_mul_self (norm_nonneg u) h1]
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
    mul_pow, real_inner_comm w u] at hsq_le
  have hmul : t * ‖w‖ ^ 2 ≤ ⟪w, u⟫ := (le_div_iff₀ hznz).mp (min_le_right _ _)
  nlinarith

/-- Point-extension Cauchy perimeter increment: for any `D : ConvexBody ℝ²` and `q : ℝ²` at
distance `d = Metric.infDist q D`, the convex hull `D.convexJoin (singleton q)` satisfies
`√((P_C(D) / 2)² + 4 d²) - P_C(D) / 2 ≤ P_C(conv(D ∪ {q})) - P_C(D)`. -/
theorem planarCauchyPerimeter_convexHull_insert_sub_ge (D : ConvexBody E₂) (q : E₂) :
    Real.sqrt ((D.planarCauchyPerimeter / 2) ^ 2 + 4 * Metric.infDist q (D : Set E₂) ^ 2) -
        D.planarCauchyPerimeter / 2 ≤
      (D.convexJoin (singleton q)).planarCauchyPerimeter - D.planarCauchyPerimeter := by
  set d : ℝ := Metric.infDist q (D : Set E₂)
  have hsub : (D : Set E₂) ⊆ D.convexJoin (singleton q) := le_convexJoin_left D (singleton q)
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · rw [← hd0, zero_pow two_ne_zero, mul_zero, add_zero,
      Real.sqrt_sq (div_nonneg D.planarCauchyPerimeter_nonneg zero_le_two), sub_self, sub_nonneg]
    exact planarCauchyPerimeter_mono hsub
  · obtain ⟨p₀, hp₀, hp₀_eq⟩ := D.isCompact.exists_infDist_eq_dist D.nonempty q
    set e₁ : E₂ := d⁻¹ • (q - p₀)
    have he₁_mem : e₁ ∈ S₁ := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        ← dist_eq_norm, ← hp₀_eq, inv_mul_cancel₀ hd_pos.ne']
    have houter : ∀ z ∈ D, ⟪z - p₀, e₁⟫ ≤ 0 := fun z hz ↦ by
      have h := inner_sub_le_zero_of_dist_le D.convex hp₀
        (fun w hw ↦ hp₀_eq ▸ Metric.infDist_le_dist_of_mem hw) z hz
      dsimp only [e₁]; rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd_pos.le) h
    have hq_mem : q ∈ D.convexJoin (singleton q) :=
      le_convexJoin_right D (singleton q) (mem_singleton.mpr rfl)
    refine planarCauchyPerimeter_sub_ge_core hsub hp₀ he₁_mem houter hd_pos.le fun u _ _ ↦ ?_
    have hq_eq : q = p₀ + d • e₁ := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
    have hqu : ⟪p₀, u⟫ + d * ⟪u, e₁⟫ = ⟪q, u⟫ := by
      rw [hq_eq, inner_add_left, real_inner_smul_left, real_inner_comm e₁ u]
    exact hqu ▸ (D.convexJoin (singleton q)).inner_le_innerSupportFun u hq_mem

/-- Supporting half-disk Cauchy perimeter increment: if `D ⊆ D'` are compact convex sets in `ℝ²`,
`p ∈ frontier D` has outer unit normal `n_p ∈ S¹`, `r ≥ 0`, and `D'` contains the closed half-disk
`{z ∈ closedBall p r | 0 ≤ ⟪z - p, n_p⟫}`, then
`√((P_C(D) / 2)² + 4 r²) - P_C(D) / 2 ≤ P_C(D') - P_C(D)`. -/
theorem planarCauchyPerimeter_sub_ge_of_halfDisk_subset {D D' : ConvexBody E₂}
    {p n_p : E₂} (hp : p ∈ frontier (D : Set E₂)) (hn_p : n_p ∈ S₁)
    (houter : ∀ z ∈ D, ⟪z - p, n_p⟫ ≤ 0) {r : ℝ} (hr : 0 ≤ r)
    (hDD' : (D : Set E₂) ⊆ D')
    (hdisk : {z ∈ Metric.closedBall p r | 0 ≤ ⟪z - p, n_p⟫} ⊆ (D' : Set E₂)) :
    Real.sqrt ((D.planarCauchyPerimeter / 2) ^ 2 + 4 * r ^ 2) - D.planarCauchyPerimeter / 2 ≤
      D'.planarCauchyPerimeter - D.planarCauchyPerimeter := by
  have hpD : p ∈ D := frontier_subset_iff_isClosed.mpr D.isCompact.isClosed hp
  have hn_norm : ‖n_p‖ = 1 := norm_eq_of_mem_sphere ⟨n_p, hn_p⟩
  refine planarCauchyPerimeter_sub_ge_core hDD' hpD hn_p houter hr fun u hu hun ↦ ?_
  have hz_mem : p + r • u ∈ (D' : Set E₂) := hdisk ⟨by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, hu, mul_one], by
    rw [add_sub_cancel_left, real_inner_smul_left]; exact mul_nonneg hr hun⟩
  have hle : ⟪u, n_p⟫ ≤ 1 := (real_inner_le_norm u n_p).trans (by rw [hu, hn_norm, mul_one])
  have hpu : ⟪p + r • u, u⟫ = ⟪p, u⟫ + r := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  linarith [D'.inner_le_innerSupportFun u hz_mem, mul_le_mul_of_nonneg_left hle hr]

end PlanarCauchyIncrement

end ConvexBody

/-! ### 2. Nested Convex Caps and Sharp Chord-Arc Hausdorff Excess -/

namespace Convex

section NestedConvexCap

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Complementary cap arc $\gamma_K$ of a planar set $K \subseteq \mathbb{R}^2$ across the chord
`[x, y]`: equals `_root_.segment ℝ x y` when `K = _root_.segment ℝ x y`, and
`frontier K \ _root_.openSegment ℝ x y` otherwise. -/
def capArc (x y : E₂) (K : Set E₂) : Set E₂ :=
  @ite _ (K = _root_.segment ℝ x y) (Classical.propDecidable _)
    (_root_.segment ℝ x y) (frontier K \ _root_.openSegment ℝ x y)

/-- Definitional unfolding of `Convex.capArc`. -/
theorem capArc_def (x y : E₂) (K : Set E₂) :
    capArc x y K =
      @ite _ (K = _root_.segment ℝ x y) (Classical.propDecidable _)
        (_root_.segment ℝ x y) (frontier K \ _root_.openSegment ℝ x y) := by rfl

@[simp, grind =]
theorem capArc_segment (x y : E₂) :
    capArc x y (_root_.segment ℝ x y) = _root_.segment ℝ x y := by
  rw [capArc_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `Convex.capArc` when `K ≠ _root_.segment ℝ x y`. -/
theorem capArc_of_ne_segment {x y : E₂} {K : Set E₂} (hK : K ≠ _root_.segment ℝ x y) :
    capArc x y K = frontier K \ _root_.openSegment ℝ x y := by
  rw [capArc_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hK

/-- Chord-complement arc length functional $L(K) = P_{\mathrm{C}}(K) - \|x - y\|$ of a planar
compact convex set `K : ConvexBody ℝ²` across the chord `[x, y]`. -/
def capLength (x y : E₂) (K : ConvexBody E₂) : ℝ :=
  K.planarCauchyPerimeter - dist x y

/-- Definitional unfolding of `Convex.capLength`. -/
theorem capLength_def (x y : E₂) (K : ConvexBody E₂) :
    capLength x y K = K.planarCauchyPerimeter - dist x y := by rfl

@[simp, grind =]
theorem capLength_segment (x y : E₂) :
    capLength x y (ConvexBody.segment x y) = dist x y := by
  rw [capLength_def, ConvexBody.planarCauchyPerimeter_segment]; ring

/-- Inclusion monotonicity of `Convex.capLength`. -/
theorem capLength_mono {x y : E₂} {D D' : ConvexBody E₂} (h : (D : Set E₂) ⊆ D') :
    capLength x y D ≤ capLength x y D' := by
  rw [capLength_def, capLength_def]
  exact sub_le_sub_right (ConvexBody.planarCauchyPerimeter_mono h) _

private lemma convex_halfplane_ge (x ν : E₂) : Convex ℝ {w : E₂ | 0 ≤ ⟪w - x, ν⟫} := by
  intro a ha b hb α β hα hβ hab
  simp only [mem_ofPred_eq] at ha hb ⊢
  have hlin : α • a + β • b - x = α • (a - x) + β • (b - x) := by
    calc α • a + β • b - x = α • a + β • b - (α + β) • x := by rw [hab, one_smul]
      _ = α • (a - x) + β • (b - x) := by module
  rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg hα ha) (mul_nonneg hβ hb)

private lemma expand_orthonormal_finTwo {u v : E₂} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪u, v⟫ = 0) (w : E₂) :
    ⟪w, u⟫ • u + ⟪w, v⟫ • v = w := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v; rw [hv, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have huv : u 0 * v 0 + u 1 * v 1 = 0 := by
    have h := horth
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h
    simpa [mul_comm] using h
  have hsign : u 0 * v 1 - u 1 * v 0 = 1 ∨ u 0 * v 1 - u 1 * v 0 = -1 :=
    sq_eq_one_iff.mp (by nlinarith)
  have hrel : (v 0 = -u 1 ∧ v 1 = u 0) ∨ (v 0 = u 1 ∧ v 1 = -u 0) := by
    rcases hsign with hs | hs
    · exact Or.inl ⟨by linear_combination u 0 * huv - u 1 * hs - v 0 * hu_sq,
        by linear_combination u 1 * huv + u 0 * hs - v 1 * hu_sq⟩
    · exact Or.inr ⟨by linear_combination u 0 * huv - u 1 * hs - v 0 * hu_sq,
        by linear_combination u 1 * huv + u 0 * hs - v 1 * hu_sq⟩
  have hwu : ⟪w, u⟫ = w 0 * u 0 + w 1 * u 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have hwv : ⟪w, v⟫ = w 0 * v 0 + w 1 * v 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  rw [hwu, hwv]; ext i
  rcases hrel with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hv0, hv1]
  · linear_combination w 0 * hu_sq
  · linear_combination w 1 * hu_sq
  · linear_combination w 0 * hu_sq
  · linear_combination w 1 * hu_sq

private lemma mem_openSegment_iff_coords {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {z : E₂} :
    z ∈ _root_.openSegment ℝ x y ↔
      ⟪z - x, ν⟫ = 0 ∧ ⟪z - x, ‖y - x‖⁻¹ • (y - x)⟫ ∈ Set.Ioo 0 ‖y - x‖ := by
  set L₀ : ℝ := ‖y - x‖
  have hL₀ : 0 < L₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  set τ : E₂ := L₀⁻¹ • (y - x)
  have hτ_norm : ‖τ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le), inv_mul_cancel₀ hL₀.ne']
  have hν_norm : ‖ν‖ = 1 := norm_eq_of_mem_sphere ⟨ν, hν⟩
  have hτν : ⟪τ, ν⟫ = 0 := by rw [real_inner_smul_left, horth, mul_zero]
  rw [openSegment_eq_image' ℝ x y]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hzx : x + θ • (y - x) - x = (θ * L₀) • τ := by
      dsimp only [τ]
      rw [add_sub_cancel_left, smul_smul, mul_assoc, mul_inv_cancel₀ hL₀.ne', mul_one]
    rw [hzx, real_inner_smul_left, hτν, mul_zero, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hτ_norm, one_pow, mul_one]
    exact ⟨rfl, mul_pos hθ0 hL₀, by nlinarith⟩
  · rintro ⟨hzν, hs0, hsL⟩
    set s : ℝ := ⟪z - x, τ⟫
    refine ⟨s / L₀, ⟨div_pos hs0 hL₀, (div_lt_one hL₀).mpr hsL⟩, ?_⟩
    dsimp only
    have hexp := expand_orthonormal_finTwo hτ_norm hν_norm hτν (z - x)
    rw [hzν, zero_smul, add_zero] at hexp
    have h1 : (s / L₀) • (y - x) = s • τ := by dsimp only [τ]; rw [smul_smul, div_eq_mul_inv]
    rw [h1, hexp, add_sub_cancel]

private lemma exists_interior_point_and_wedge {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {K : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (K : Set E₂))
    (hH : (K : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (K : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y)
    (hne : (K : Set E₂) ≠ _root_.segment ℝ x y) :
    (interior (K : Set E₂)).Nonempty ∧
      ∀ z ∈ _root_.openSegment ℝ x y, ∃ δ > 0, ∀ p ∈ Metric.ball z δ,
        (0 < ⟪p - x, ν⟫ → p ∈ interior (K : Set E₂)) ∧
          (⟪p - x, ν⟫ = 0 → p ∈ _root_.openSegment ℝ x y) := by
  obtain ⟨w, hwK, hw_nseg⟩ :=
    Set.not_subset.mp (fun h : (K : Set E₂) ⊆ _root_.segment ℝ x y ↦ hne (Subset.antisymm h hseg))
  have hw_pos : 0 < ⟪w - x, ν⟫ := lt_of_le_of_ne (hH hwK) fun h0 ↦ hw_nseg (hchord w hwK h0.symm)
  set L₀ : ℝ := ‖y - x‖
  have hL₀ : 0 < L₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  set τ : E₂ := L₀⁻¹ • (y - x)
  have hτ_norm : ‖τ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le), inv_mul_cancel₀ hL₀.ne']
  have hν_norm : ‖ν‖ = 1 := norm_eq_of_mem_sphere ⟨ν, hν⟩
  have hτν : ⟪τ, ν⟫ = 0 := by rw [real_inner_smul_left, horth, mul_zero]
  set h₀ : ℝ := ⟪w - x, ν⟫
  set sw : ℝ := ⟪w - x, τ⟫
  let uFn : E₂ → ℝ := fun p ↦ ⟪p - x, ν⟫
  let sFn : E₂ → ℝ := fun p ↦ ⟪p - x, τ⟫
  have hu_cont : Continuous uFn := (continuous_id.sub continuous_const).inner continuous_const
  have hs_cont : Continuous sFn := (continuous_id.sub continuous_const).inner continuous_const
  let V : Set E₂ :=
    {p : E₂ | 0 < uFn p ∧ uFn p < h₀ ∧
      (uFn p / h₀) * sw < sFn p ∧ sFn p < (1 - uFn p / h₀) * L₀ + (uFn p / h₀) * sw}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const hu_cont).inter <|
      (isOpen_lt hu_cont continuous_const).inter <|
        (isOpen_lt ((hu_cont.div_const h₀).mul continuous_const) hs_cont).inter
          (isOpen_lt hs_cont
            (((continuous_const.sub (hu_cont.div_const h₀)).mul continuous_const).add
              ((hu_cont.div_const h₀).mul continuous_const)))
  have hV_sub_K : V ⊆ (K : Set E₂) := by
    intro p ⟨hu0, huh, hs_lo, hs_hi⟩
    set c : ℝ := uFn p / h₀
    have hc0 : 0 < c := div_pos hu0 hw_pos
    have hc1 : c < 1 := (div_lt_one hw_pos).mpr huh
    set b : ℝ := (sFn p - c * sw) / L₀
    have hb0 : 0 < b := div_pos (sub_pos.mpr hs_lo) hL₀
    have hb_lt : b < 1 - c := (div_lt_iff₀ hL₀).mpr (by linarith)
    set a : ℝ := 1 - b - c
    have ha0 : 0 < a := by linarith
    have hab_pos : a + b ≠ 0 := by positivity
    have hmem_bc : (a / (a + b)) • x + (b / (a + b)) • y ∈ (K : Set E₂) :=
      K.convex (hseg (left_mem_segment ℝ x y)) (hseg (right_mem_segment ℝ x y))
        (by positivity) (by positivity) (by field_simp [hab_pos])
    have hmem_abc : (a + b) • ((a / (a + b)) • x + (b / (a + b)) • y) + c • w ∈ (K : Set E₂) :=
      K.convex hmem_bc hwK (by positivity) hc0.le (by dsimp only [a]; ring)
    have hcomb_eq : (a + b) • ((a / (a + b)) • x + (b / (a + b)) • y) + c • w = p := by
      have h1 : (a + b) • ((a / (a + b)) • x + (b / (a + b)) • y) + c • w =
          x + b • (y - x) + c • (w - x) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos, mul_div_cancel₀ _ hab_pos]
        have habc : a + b + c = 1 := by dsimp only [a]; ring
        calc a • x + b • y + c • w = (a + b + c) • x + b • (y - x) + c • (w - x) := by module
          _ = x + b • (y - x) + c • (w - x) := by rw [habc, one_smul]
      have hyx : y - x = L₀ • τ := by
        dsimp only [τ]; rw [smul_smul, mul_inv_cancel₀ hL₀.ne', one_smul]
      have hwx := (expand_orthonormal_finTwo hτ_norm hν_norm hτν (w - x)).symm
      have hpx := (expand_orthonormal_finTwo hτ_norm hν_norm hτν (p - x)).symm
      have hbc_τ : b * L₀ + c * sw = sFn p := by dsimp only [b]; field_simp [hL₀.ne']; ring
      have hc_ν : c * h₀ = uFn p := div_mul_cancel₀ _ hw_pos.ne'
      rw [h1]
      calc x + b • (y - x) + c • (w - x)
          = x + ((b * L₀ + c * sw) • τ + (c * h₀) • ν) := by rw [hyx, hwx]; module
        _ = x + (p - x) := by rw [hbc_τ, hc_ν, ← hpx]
        _ = p := add_sub_cancel x p
    exact hcomb_eq ▸ hmem_abc
  have hV_int : V ⊆ interior (K : Set E₂) := hV_open.subset_interior_iff.mpr hV_sub_K
  refine ⟨?_, ?_⟩
  · let p₀ : E₂ := x + (((L₀ + sw) / 3) • τ + (h₀ / 3) • ν)
    have hp₀_sub : p₀ - x = ((L₀ + sw) / 3) • τ + (h₀ / 3) • ν := add_sub_cancel_left x _
    have hu_p₀ : uFn p₀ = h₀ / 3 := by
      change ⟪p₀ - x, ν⟫ = h₀ / 3
      rw [hp₀_sub, inner_add_left, real_inner_smul_left (x := τ), real_inner_smul_left (x := ν),
        hτν, mul_zero, zero_add, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
    have hs_p₀ : sFn p₀ = (L₀ + sw) / 3 := by
      change ⟪p₀ - x, τ⟫ = (L₀ + sw) / 3
      have hντ : ⟪ν, τ⟫ = 0 := by rw [real_inner_comm]; exact hτν
      rw [hp₀_sub, inner_add_left, real_inner_smul_left (x := τ), real_inner_smul_left (x := ν),
        hντ, mul_zero, add_zero, real_inner_self_eq_norm_sq, hτ_norm, one_pow, mul_one]
    refine ⟨p₀, hV_int ⟨by rw [hu_p₀]; positivity, by rw [hu_p₀]; linarith, ?_, ?_⟩⟩ <;>
      · rw [hu_p₀, hs_p₀, show h₀ / 3 / h₀ = 1 / 3 by field_simp [hw_pos.ne']]; linarith
  · intro z hz
    obtain ⟨hz_ν, hz_s0, hz_sL⟩ := (mem_openSegment_iff_coords hxy hν horth).mp hz
    let W₀ : Set E₂ :=
      {p : E₂ | uFn p < h₀ ∧
        (uFn p / h₀) * sw < sFn p ∧ sFn p < (1 - uFn p / h₀) * L₀ + (uFn p / h₀) * sw ∧
        0 < sFn p ∧ sFn p < L₀}
    have hW₀_open : IsOpen W₀ :=
      (isOpen_lt hu_cont continuous_const).inter <|
        (isOpen_lt ((hu_cont.div_const h₀).mul continuous_const) hs_cont).inter <|
          (isOpen_lt hs_cont
            (((continuous_const.sub (hu_cont.div_const h₀)).mul continuous_const).add
              ((hu_cont.div_const h₀).mul continuous_const))).inter <|
            (isOpen_lt continuous_const hs_cont).inter (isOpen_lt hs_cont continuous_const)
    have hzW₀ : z ∈ W₀ := by
      dsimp only [W₀, uFn, sFn]
      rw [Set.mem_ofPred_eq, hz_ν, zero_div, zero_mul, sub_zero, one_mul, add_zero]
      exact ⟨hw_pos, hz_s0, hz_sL, hz_s0, hz_sL⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW₀_open z hzW₀
    refine ⟨δ, hδ, fun p hp ↦ ⟨fun hup ↦ ?_, fun hup0 ↦ ?_⟩⟩
    · obtain ⟨h1, h2, h3, _, _⟩ := hball hp; exact hV_int ⟨hup, h1, h2, h3⟩
    · obtain ⟨_, _, _, hs1, hs2⟩ := hball hp
      exact (mem_openSegment_iff_coords hxy hν horth).mpr ⟨hup0, hs1, hs2⟩

private lemma segment_subset_frontier_of_halfplane {x y ν : E₂} (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {K : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (K : Set E₂))
    (hH : (K : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫}) :
    _root_.segment ℝ x y ⊆ frontier (K : Set E₂) := by
  have hν_norm : ‖ν‖ = 1 := norm_eq_of_mem_sphere ⟨ν, hν⟩
  intro z hz
  refine ⟨subset_closure (hseg hz), fun hz_int ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
  obtain ⟨t, _, rfl⟩ := segment_eq_image' ℝ x y ▸ hz
  have hz_ν : ⟪x + t • (y - x) - x, ν⟫ = 0 := by
    rw [add_sub_cancel_left, real_inner_smul_left, horth, mul_zero]
  set p : E₂ := x + t • (y - x) - (ε / 2) • ν
  have hp_ball : p ∈ Metric.ball (x + t • (y - x)) ε := by
    rw [mem_ball, dist_eq_norm, show p - (x + t • (y - x)) = -((ε / 2) • ν) by simp [p],
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hν_norm, mul_one]; linarith
  have hp_H : 0 ≤ ⟪p - x, ν⟫ := hH (hball hp_ball)
  rw [show p - x = (x + t • (y - x) - x) - (ε / 2) • ν by simp [p]; abel, inner_sub_left, hz_ν,
    zero_sub, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one] at hp_H
  linarith

private lemma endpoints_mem_capArc {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {K : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (K : Set E₂))
    (hH : (K : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫}) :
    x ∈ capArc x y (K : Set E₂) ∧ y ∈ capArc x y (K : Set E₂) := by
  by_cases hK : (K : Set E₂) = _root_.segment ℝ x y
  · rw [hK, capArc_segment]; exact ⟨left_mem_segment ℝ x y, right_mem_segment ℝ x y⟩
  · rw [capArc_of_ne_segment hK]
    have hfr := segment_subset_frontier_of_halfplane hν horth hseg hH
    have hx_not : x ∉ _root_.openSegment ℝ x y := fun hx ↦ by
      have h := ((mem_openSegment_iff_coords hxy hν horth).mp hx).2.1
      rw [sub_self, inner_zero_left] at h; exact lt_irrefl 0 h
    have hy_not : y ∉ _root_.openSegment ℝ x y := fun hy ↦ by
      have h := ((mem_openSegment_iff_coords hxy hν horth).mp hy).2.2
      have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ hnorm.ne'] at h
      exact lt_irrefl _ h
    exact ⟨⟨hfr (left_mem_segment ℝ x y), hx_not⟩, ⟨hfr (right_mem_segment ℝ x y), hy_not⟩⟩

/-- For any planar convex cap `K` across `[x, y]` in the half-plane `H⁺`, its complementary arc
`capArc x y K` is compact. -/
theorem isCompact_capArc {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {K : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (K : Set E₂))
    (hH : (K : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (K : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) :
    IsCompact (capArc x y (K : Set E₂)) := by
  by_cases hK : (K : Set E₂) = _root_.segment ℝ x y
  · rw [hK, capArc_segment, ← ConvexBody.coe_segment x y]; exact (ConvexBody.segment x y).isCompact
  · rw [capArc_of_ne_segment hK]
    obtain ⟨_, hwedge⟩ := exists_interior_point_and_wedge hxy hν horth hseg hH hchord hK
    have hfr_cpt : IsCompact (frontier (K : Set E₂)) :=
      K.isCompact.of_isClosed_subset isClosed_frontier
        (frontier_subset_iff_isClosed.mpr K.isCompact.isClosed)
    refine hfr_cpt.of_isClosed_subset ?_ sdiff_subset
    rw [← isOpen_compl_iff]
    refine Metric.isOpen_iff.mpr fun z hz ↦ ?_
    rw [mem_compl_iff, Set.mem_sdiff, not_and_or, Classical.not_not] at hz
    rcases hz with hnot_fr | hz_open
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl z hnot_fr
      exact ⟨δ, hδ, fun p hp hp_mem ↦ hball hp hp_mem.1⟩
    · obtain ⟨δ, hδ, hball⟩ := hwedge z hz_open
      refine ⟨δ, hδ, fun p hp ⟨hp_fr, hp_nopen⟩ ↦ ?_⟩
      have hpK : p ∈ (K : Set E₂) := frontier_subset_iff_isClosed.mpr K.isCompact.isClosed hp_fr
      have hp_nn : 0 ≤ ⟪p - x, ν⟫ := hH hpK
      rcases lt_or_eq_of_le hp_nn with hpos | hzero
      · exact hp_fr.2 ((hball p hp).1 hpos)
      · exact hp_nopen ((hball p hp).2 hzero.symm)

/-- For any planar convex cap `K` across `[x, y]` in `H⁺`, `capArc x y K` is nonempty. -/
theorem nonempty_capArc {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {K : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (K : Set E₂))
    (hH : (K : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫}) :
    (capArc x y (K : Set E₂)).Nonempty :=
  ⟨x, (endpoints_mem_capArc hxy hν horth hseg hH).1⟩

private lemma euclideanHausdorffMeasure_segment_of_ne {x y : E₂} (hxy : x ≠ y) :
    μHE[1] (_root_.segment ℝ x y) = ENNReal.ofReal (dist x y) ∧
      μHE[1] (_root_.openSegment ℝ x y) = ENNReal.ofReal (dist x y) := by
  set L₀ : ℝ := dist y x
  have hL₀ : 0 < L₀ := dist_pos.mpr hxy.symm
  set ξ : E₂ := L₀⁻¹ • (y - x)
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le), ← dist_eq_norm,
      inv_mul_cancel₀ hL₀.ne']
  let φ : ℝ → E₂ := fun t ↦ x + t • ξ
  have hiso : Isometry φ := Isometry.of_dist_eq fun s t ↦ by
    dsimp only [φ]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hξ, mul_one,
      Real.norm_eq_abs, Real.dist_eq]
  have himg_cl : φ '' Set.Icc 0 L₀ = _root_.segment ℝ x y := by
    rw [segment_eq_image' ℝ x y]; ext z; simp only [mem_image]; constructor
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      exact ⟨t / L₀, ⟨div_nonneg ht0 hL₀.le, (div_le_one hL₀).mpr htL⟩,
        by dsimp only [φ, ξ]; rw [smul_smul, div_eq_mul_inv]⟩
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      exact ⟨θ * L₀, ⟨mul_nonneg hθ0 hL₀.le, by nlinarith⟩,
        by dsimp only [φ, ξ]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hL₀.ne', mul_one]⟩
  have himg_op : φ '' Set.Ioo 0 L₀ = _root_.openSegment ℝ x y := by
    rw [openSegment_eq_image' ℝ x y]; ext z; simp only [mem_image]; constructor
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      exact ⟨t / L₀, ⟨div_pos ht0 hL₀, (div_lt_one hL₀).mpr htL⟩,
        by dsimp only [φ, ξ]; rw [smul_smul, div_eq_mul_inv]⟩
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      exact ⟨θ * L₀, ⟨mul_pos hθ0 hL₀, by nlinarith⟩,
        by dsimp only [φ, ξ]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hL₀.ne', mul_one]⟩
  constructor
  · rw [← himg_cl, hiso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
      hausdorffMeasure_real, Real.volume_Icc, sub_zero, dist_comm x y]
  · rw [← himg_op, hiso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
      hausdorffMeasure_real, Real.volume_Ioo, sub_zero, dist_comm x y]

/-- For every planar convex cap `K` across `[x, y]` in `H⁺`, its 1-dimensional Euclidean Hausdorff
measure `(μHE[1] (capArc x y K)).toReal` equals `capLength x y K`. -/
theorem euclideanHausdorffMeasure_capArc_eq_capLength {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {K : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (K : Set E₂))
    (hH : (K : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (K : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) :
    (μHE[1] (capArc x y (K : Set E₂))).toReal = capLength x y K := by
  obtain ⟨hseg_mu, hopen_mu⟩ := euclideanHausdorffMeasure_segment_of_ne hxy
  by_cases hK : (K : Set E₂) = _root_.segment ℝ x y
  · have hK_eq : K = ConvexBody.segment x y :=
      ConvexBody.ext (hK.trans (ConvexBody.coe_segment x y).symm)
    rw [hK_eq, ConvexBody.coe_segment, capArc_segment, capLength_segment, hseg_mu,
      ENNReal.toReal_ofReal dist_nonneg]
  · obtain ⟨hKi, _⟩ := exists_interior_point_and_wedge hxy hν horth hseg hH hchord hK
    have hcpt_arc := isCompact_capArc hxy hν horth hseg hH hchord
    have hopen_sub : _root_.openSegment ℝ x y ⊆ frontier (K : Set E₂) :=
      (openSegment_subset_segment ℝ x y).trans
        (segment_subset_frontier_of_halfplane hν horth hseg hH)
    have hpart : frontier (K : Set E₂) = capArc x y (K : Set E₂) ∪ _root_.openSegment ℝ x y := by
      rw [capArc_of_ne_segment hK, sdiff_union_of_subset hopen_sub]
    have hdisj : Disjoint (capArc x y (K : Set E₂)) (_root_.openSegment ℝ x y) := by
      rw [capArc_of_ne_segment hK]; exact disjoint_sdiff_left
    have hmeas_open : MeasurableSet (_root_.openSegment ℝ x y) := by
      rw [← sdiff_sdiff_cancel_left hopen_sub, ← capArc_of_ne_segment hK]
      exact isClosed_frontier.measurableSet.diff hcpt_arc.isClosed.measurableSet
    have hmu_union : μHE[1] (frontier (K : Set E₂)) =
        μHE[1] (capArc x y (K : Set E₂)) + μHE[1] (_root_.openSegment ℝ x y) := by
      rw [hpart, measure_union hdisj hmeas_open]
    have hopen_ne_top : μHE[1] (_root_.openSegment ℝ x y) ≠ ⊤ := hopen_mu ▸ ENNReal.ofReal_ne_top
    have harc_ne_top : μHE[1] (capArc x y (K : Set E₂)) ≠ ⊤ := by
      have hfin_fr : μHE[1] (frontier (K : Set E₂)) < ⊤ := by
        have hper := K.convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior
          hKi
        rw [finrank_euclideanSpace_fin, show 2 - 1 = 1 by rfl] at hper
        rw [← hper]
        exact K.convex.perimeter_lt_top (μ := volume) K.isCompact.isBounded
      rw [hmu_union] at hfin_fr
      exact (lt_of_le_of_lt le_self_add hfin_fr).ne
    rw [capLength_def, K.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hKi, hmu_union,
      ENNReal.toReal_add harc_ne_top hopen_ne_top, hopen_mu, ENNReal.toReal_ofReal dist_nonneg,
      add_sub_cancel_right]

private lemma exists_outer_unit_normal {D : ConvexBody E₂} (hDi : (interior (D : Set E₂)).Nonempty)
    {p : E₂} (hp : p ∈ frontier (D : Set E₂)) :
    ∃ n_p ∈ S₁, ∀ z ∈ D, ⟪z - p, n_p⟫ ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open D.convex.interior isOpen_interior hp.2
  obtain ⟨b₀, hb₀⟩ := hDi
  have hfb₀ : 0 < f (b₀ - p) := by rw [map_sub]; linarith [hf b₀ hb₀]
  set v : E₂ := (InnerProductSpace.toDual ℝ E₂).symm f
  have hv_apply : ∀ z : E₂, f z = ⟪z, v⟫ := fun z ↦ by
    dsimp only [v]; rw [real_inner_comm]; exact (InnerProductSpace.toDual_symm_apply).symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
    rw [hv_apply, hv0, inner_zero_right] at hfb₀; exact lt_irrefl 0 hfb₀
  set n_p : E₂ := -(‖v‖⁻¹ • v)
  have hn_mem : n_p ∈ S₁ := by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hint_le : interior (D : Set E₂) ⊆ {z : E₂ | ⟪z - p, n_p⟫ ≤ 0} := fun b hb ↦ by
    have hlt : 0 < ⟪b - p, v⟫ := by rw [← hv_apply, map_sub]; linarith [hf b hb]
    dsimp only [n_p]; rw [mem_ofPred_eq, inner_neg_right, real_inner_smul_right]
    linarith [mul_pos (inv_pos.mpr hv_pos) hlt]
  have hcl_eq : closure (interior (D : Set E₂)) = (D : Set E₂) :=
    (D.convex.closure_interior_eq_closure_of_nonempty_interior ⟨b₀, hb₀⟩).trans
      D.isCompact.isClosed.closure_eq
  have hclosed : IsClosed {z : E₂ | ⟪z - p, n_p⟫ ≤ 0} :=
    isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
  exact ⟨n_p, hn_mem, fun z (hz : z ∈ (D : Set E₂)) ↦
    closure_minimal hint_le hclosed (hcl_eq.symm ▸ hz)⟩

private lemma step_toward_mem_ball_and_dist {p₀ q : E₂} (hd : 0 < dist q p₀) {r : ℝ}
    (hr : 0 < r) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      p₀ + t • (q - p₀) ∈ Metric.ball p₀ r ∧
        dist q (p₀ + t • (q - p₀)) = (1 - t) * dist q p₀ := by
  set t : ℝ := min (1 / 2) (r / (2 * dist q p₀))
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
      ← dist_eq_norm]
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (r / (2 * dist q p₀))) hd.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hd.ne'] at hmul
    linarith
  · rw [dist_eq_norm, show q - (p₀ + t • (q - p₀)) = (1 - t) • (q - p₀) by module, norm_smul,
      Real.norm_of_nonneg (by linarith), ← dist_eq_norm]

private lemma infDist_capArc_eq_infDist_coe {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {D D' : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (D : Set E₂))
    (hDD' : (D : Set E₂) ⊆ D')
    (hH : (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y)
    {q : E₂} (hq : q ∈ capArc x y (D' : Set E₂)) :
    Metric.infDist q (capArc x y (D : Set E₂)) = Metric.infDist q (D : Set E₂) := by
  have hH_D : (D : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} := hDD'.trans hH
  have hchord_D : ∀ z ∈ (D : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y :=
    fun z hz ↦ hchord z (hDD' hz)
  by_cases hD : (D : Set E₂) = _root_.segment ℝ x y
  · rw [hD, capArc_segment]
  · obtain ⟨_, hwedge⟩ := exists_interior_point_and_wedge hxy hν horth hseg hH_D hchord_D hD
    have hD'_ne : (D' : Set E₂) ≠ _root_.segment ℝ x y := fun hEq ↦
      hD (Subset.antisymm (hEq ▸ hDD') hseg)
    rw [capArc_of_ne_segment hD'_ne] at hq
    have hqD' : q ∈ (D' : Set E₂) :=
      frontier_subset_iff_isClosed.mpr D'.isCompact.isClosed hq.1
    have harc_sub : capArc x y (D : Set E₂) ⊆ (D : Set E₂) :=
      (capArc_of_ne_segment hD ▸ sdiff_subset).trans
        (frontier_subset_iff_isClosed.mpr D.isCompact.isClosed)
    refine le_antisymm ?_
      (Metric.infDist_le_infDist_of_subset harc_sub (nonempty_capArc hxy hν horth hseg hH_D))
    by_cases hqD : q ∈ (D : Set E₂)
    · have hq_arc : q ∈ capArc x y (D : Set E₂) := by
        rw [capArc_of_ne_segment hD]
        exact ⟨⟨subset_closure hqD, fun hi ↦ hq.1.2 (interior_mono hDD' hi)⟩, hq.2⟩
      exact (Metric.infDist_zero_of_mem hq_arc).trans_le Metric.infDist_nonneg
    · obtain ⟨p₀, hp₀D, hp₀_eq⟩ := D.isCompact.exists_infDist_eq_dist D.nonempty q
      have hd_pos : 0 < dist q p₀ := dist_pos.mpr fun hEq ↦ hqD (hEq ▸ hp₀D)
      have hp₀_nint : p₀ ∉ interior (D : Set E₂) := fun hp₀_i ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀_i)
        obtain ⟨t, ⟨ht0, _⟩, hz_ball, hqz⟩ := step_toward_mem_ball_and_dist hd_pos hε
        have hmin := hp₀_eq ▸ Metric.infDist_le_dist_of_mem (hball hz_ball)
        nlinarith
      have hp₀_nopen : p₀ ∉ _root_.openSegment ℝ x y := fun hp₀_open ↦ by
        obtain ⟨δ, hδ, hball⟩ := hwedge p₀ hp₀_open
        obtain ⟨t, ⟨ht0, ht1⟩, hz_ball, hqz⟩ := step_toward_mem_ball_and_dist hd_pos hδ
        set z : E₂ := p₀ + t • (q - p₀)
        have hz_H : 0 ≤ ⟪z - x, ν⟫ := by
          have hz_eq : z = (1 - t) • p₀ + t • q := by dsimp only [z]; module
          exact hz_eq ▸ convex_halfplane_ge x ν (hH_D hp₀D) (hH hqD') (by linarith) ht0.le (by ring)
        have hzD : z ∈ (D : Set E₂) := by
          rcases lt_or_eq_of_le hz_H with hpos | hzero
          · exact interior_subset ((hball z hz_ball).1 hpos)
          · exact hseg (openSegment_subset_segment ℝ x y ((hball z hz_ball).2 hzero.symm))
        have hmin := hp₀_eq ▸ Metric.infDist_le_dist_of_mem hzD
        nlinarith
      have hp₀_arc : p₀ ∈ capArc x y (D : Set E₂) := by
        rw [capArc_of_ne_segment hD]
        exact ⟨⟨subset_closure hp₀D, hp₀_nint⟩, hp₀_nopen⟩
      exact (Metric.infDist_le_dist_of_mem hp₀_arc).trans_eq hp₀_eq.symm

private lemma exists_supporting_halfDisk_of_mem_capArc {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {D D' : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (D : Set E₂))
    (hDD' : (D : Set E₂) ⊆ D')
    (hH : (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y)
    {p : E₂} (hp : p ∈ capArc x y (D : Set E₂))
    (hr_pos : 0 < Metric.infDist p (capArc x y (D' : Set E₂))) :
    p ∈ frontier (D : Set E₂) ∧
      ∃ n_p ∈ S₁, (∀ z ∈ D, ⟪z - p, n_p⟫ ≤ 0) ∧
        {z ∈ Metric.closedBall p (Metric.infDist p (capArc x y (D' : Set E₂))) |
          0 ≤ ⟪z - p, n_p⟫} ⊆ (D' : Set E₂) := by
  set r : ℝ := Metric.infDist p (capArc x y (D' : Set E₂))
  have hH_D : (D : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} := hDD'.trans hH
  have hchord_D : ∀ z ∈ (D : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y :=
    fun z hz ↦ hchord z (hDD' hz)
  have hD'_ne : (D' : Set E₂) ≠ _root_.segment ℝ x y := fun hEq ↦ by
    have hD_eq : (D : Set E₂) = _root_.segment ℝ x y := Subset.antisymm (hEq ▸ hDD') hseg
    have hp' : p ∈ capArc x y (D' : Set E₂) := by rw [hEq, ← hD_eq]; exact hp
    exact hr_pos.ne' (Metric.infDist_zero_of_mem hp')
  obtain ⟨_, hwedge'⟩ := exists_interior_point_and_wedge hxy hν horth (hseg.trans hDD')
    hH hchord hD'_ne
  have hp_fr : p ∈ frontier (D : Set E₂) := by
    by_cases hD : (D : Set E₂) = _root_.segment ℝ x y
    · rw [hD, capArc_segment] at hp
      exact segment_subset_frontier_of_halfplane hν horth hseg hH_D hp
    · rw [capArc_of_ne_segment hD] at hp; exact hp.1
  have hexists_normal_and_meet :
      ∃ n_p ∈ S₁, (∀ z ∈ D, ⟪z - p, n_p⟫ ≤ 0) ∧
        ∃ w₀ ∈ interior (D' : Set E₂), w₀ ∈ Metric.ball p r ∧ 0 < ⟪w₀ - p, n_p⟫ := by
    by_cases hD : (D : Set E₂) = _root_.segment ℝ x y
    · rw [hD, capArc_segment] at hp
      have houter : ∀ z ∈ D, ⟪z - p, ν⟫ ≤ 0 := fun z (hz : z ∈ (D : Set E₂)) ↦ by
        obtain ⟨t, _, rfl⟩ := segment_eq_image' ℝ x y ▸ (hD ▸ hz)
        obtain ⟨s, _, rfl⟩ := segment_eq_image' ℝ x y ▸ hp
        rw [show x + t • (y - x) - (x + s • (y - x)) = (t - s) • (y - x) by module,
          real_inner_smul_left, horth, mul_zero]
      obtain ⟨hx_arc', hy_arc'⟩ := endpoints_mem_capArc hxy hν horth (hseg.trans hDD') hH
      have hpx : p ≠ x := fun h ↦ hr_pos.ne' (Metric.infDist_zero_of_mem (h ▸ hx_arc'))
      have hpy : p ≠ y := fun h ↦ hr_pos.ne' (Metric.infDist_zero_of_mem (h ▸ hy_arc'))
      have hp_open : p ∈ _root_.openSegment ℝ x y := by
        obtain ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩ := segment_eq_image ℝ x y ▸ hp
        exact (openSegment_eq_image ℝ x y).symm ▸ ⟨θ,
          ⟨lt_of_le_of_ne hθ0 fun h0 ↦ hpx (by rw [← hθeq, ← h0]; simp),
           lt_of_le_of_ne hθ1 fun h1 ↦ hpy (by rw [← hθeq, h1]; simp)⟩, hθeq⟩
      obtain ⟨δ, hδ, hball'⟩ := hwedge' p hp_open
      set ε : ℝ := min r δ / 2
      have hε : 0 < ε := by positivity
      have hν_norm : ‖ν‖ = 1 := norm_eq_of_mem_sphere ⟨ν, hν⟩
      set w₀ : E₂ := p + ε • ν
      have hw₀_dist : dist w₀ p = ε := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le, hν_norm,
          mul_one]
      have hp_ν0 : ⟪p - x, ν⟫ = 0 := ((mem_openSegment_iff_coords hxy hν horth).mp hp_open).1
      have hw₀_ν : 0 < ⟪w₀ - x, ν⟫ := by
        rw [show w₀ - x = (p - x) + ε • ν by simp [w₀]; abel, inner_add_left, hp_ν0, zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]; exact hε
      have hw₀_p : 0 < ⟪w₀ - p, ν⟫ := by
        rw [show w₀ - p = ε • ν by simp [w₀], real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]; exact hε
      exact ⟨ν, hν, houter, w₀,
        (hball' w₀ (mem_ball.mpr (by rw [hw₀_dist]; dsimp only [ε]; linarith [min_le_right r δ]))).1
          hw₀_ν,
        mem_ball.mpr (by rw [hw₀_dist]; dsimp only [ε]; linarith [min_le_left r δ]), hw₀_p⟩
    · obtain ⟨hDi, _⟩ := exists_interior_point_and_wedge hxy hν horth hseg hH_D hchord_D hD
      obtain ⟨n_p, hn_p, houter⟩ := exists_outer_unit_normal hDi hp_fr
      rw [capArc_of_ne_segment hD] at hp
      have hpD' : p ∈ (D' : Set E₂) :=
        hDD' (frontier_subset_iff_isClosed.mpr D.isCompact.isClosed hp.1)
      have hp_int' : p ∈ interior (D' : Set E₂) := by
        by_contra hp_ni
        exact hr_pos.ne' (Metric.infDist_zero_of_mem
          (by rw [capArc_of_ne_segment hD'_ne]; exact ⟨⟨subset_closure hpD', hp_ni⟩, hp.2⟩))
      obtain ⟨δ, hδ, hball'⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int'
      set ε : ℝ := min r δ / 2
      have hε : 0 < ε := by positivity
      have hn_norm : ‖n_p‖ = 1 := norm_eq_of_mem_sphere ⟨n_p, hn_p⟩
      set w₀ : E₂ := p + ε • n_p
      have hw₀_dist : dist w₀ p = ε := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le, hn_norm,
          mul_one]
      have hw₀_p : 0 < ⟪w₀ - p, n_p⟫ := by
        rw [show w₀ - p = ε • n_p by simp [w₀], real_inner_smul_left,
          real_inner_self_eq_norm_sq, hn_norm, one_pow, mul_one]; exact hε
      exact ⟨n_p, hn_p, houter, w₀,
        hball' (mem_ball.mpr (by rw [hw₀_dist]; dsimp only [ε]; linarith [min_le_right r δ])),
        mem_ball.mpr (by rw [hw₀_dist]; dsimp only [ε]; linarith [min_le_left r δ]), hw₀_p⟩
  obtain ⟨n_p, hn_p, houter, w₀, hw₀_int, hw₀_ball, hw₀_pos⟩ := hexists_normal_and_meet
  refine ⟨hp_fr, n_p, hn_p, houter, ?_⟩
  let U : Set E₂ := Metric.ball p r ∩ {z : E₂ | 0 < ⟪z - p, n_p⟫}
  have hU_conv : Convex ℝ U :=
    (convex_ball p r).inter fun a (ha : 0 < ⟪a - p, n_p⟫) b (hb : 0 < ⟪b - p, n_p⟫)
        α β hα hβ hab ↦ by
      change 0 < ⟪α • a + β • b - p, n_p⟫
      have hlin : α • a + β • b - p = α • (a - p) + β • (b - p) := by
        calc α • a + β • b - p = α • a + β • b - (α + β) • p := by rw [hab, one_smul]
          _ = α • (a - p) + β • (b - p) := by module
      rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp only [zero_add] at hab; subst hab; simp [hb]
      · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos ha) (mul_nonneg hβ hb.le)
  have hU_disj_fr : Disjoint U (frontier (D' : Set E₂)) :=
    Set.disjoint_left.mpr fun z ⟨hz_ball, (hz_pos : 0 < ⟪z - p, n_p⟫)⟩ hz_fr ↦ by
      by_cases hz_open : z ∈ _root_.openSegment ℝ x y
      · linarith [houter z (hseg (openSegment_subset_segment ℝ x y hz_open))]
      · have hz_arc' : z ∈ capArc x y (D' : Set E₂) := by
          rw [capArc_of_ne_segment hD'_ne]; exact ⟨hz_fr, hz_open⟩
        have hle := Metric.infDist_le_dist_of_mem hz_arc' (x := p)
        rw [mem_ball, dist_comm] at hz_ball; linarith
  have hU_sub_int : U ⊆ interior (D' : Set E₂) := by
    classical
    have hcov : U ⊆ interior (D' : Set E₂) ∪ (closure (D' : Set E₂))ᶜ := fun z hz ↦
      if hz_int : z ∈ interior (D' : Set E₂) then Or.inl hz_int
      else Or.inr fun hz_cl ↦ Set.disjoint_left.mp hU_disj_fr hz ⟨hz_cl, hz_int⟩
    have hdisj_io : U ∩ (interior (D' : Set E₂) ∩ (closure (D' : Set E₂))ᶜ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hzi, (hzc : _ ∉ closure (D' : Set E₂))⟩ ↦
        hzc (subset_closure (interior_subset hzi))
    obtain h1 | h2 := isPreconnected_iff_subset_of_disjoint.mp hU_conv.isPreconnected _ _
      isOpen_interior isClosed_closure.isOpen_compl hcov hdisj_io
    · exact h1
    · exfalso; exact (h2 ⟨hw₀_ball, hw₀_pos⟩ : w₀ ∉ closure (D' : Set E₂))
        (subset_closure (interior_subset hw₀_int))
  intro z ⟨hz_ball, hz_nn⟩
  have hn_norm : ‖n_p‖ = 1 := norm_eq_of_mem_sphere ⟨n_p, hn_p⟩
  let γ : ℝ → E₂ := fun t ↦ p + (1 - t) • (z - p) + (t * r / 2) • n_p
  have hγ_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ (D' : Set E₂) := fun t ⟨ht0, ht1⟩ ↦ by
    refine interior_subset (hU_sub_int ⟨?_, ?_⟩)
    · rw [mem_ball, dist_eq_norm, show γ t - p = (1 - t) • (z - p) + (t * r / 2) • n_p by
        dsimp only [γ]; abel]
      have hzp : ‖z - p‖ ≤ r := by rwa [← dist_eq_norm, ← mem_closedBall]
      calc ‖(1 - t) • (z - p) + (t * r / 2) • n_p‖
          ≤ ‖(1 - t) • (z - p)‖ + ‖(t * r / 2) • n_p‖ := norm_add_le _ _
        _ = (1 - t) * ‖z - p‖ + (t * r / 2) * 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by positivity), hn_norm]
        _ ≤ (1 - t) * r + t * r / 2 := by nlinarith
        _ < r := by nlinarith
    · change 0 < ⟪γ t - p, n_p⟫
      rw [show γ t - p = (1 - t) • (z - p) + (t * r / 2) • n_p by dsimp only [γ]; abel,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn_norm, one_pow, mul_one]
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hz_nn, (by positivity : 0 < t * r / 2)]
  have hγ_cont : Continuous γ :=
    (continuous_const.add ((continuous_const.sub continuous_id).smul continuous_const)).add
      (((continuous_id.mul continuous_const).div_const 2).smul continuous_const)
  have hγ0 : γ 0 = z := by simp [γ]
  have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
  exact D'.isCompact.isClosed.mem_of_tendsto
    (hγ0 ▸ (hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hγ_mem))

private lemma sq_excess_of_cauchy_increment {L L' P δ : ℝ} (hL : 0 ≤ L) (hPL : P / 2 ≤ L)
    (hinc : Real.sqrt ((P / 2) ^ 2 + 4 * δ ^ 2) - P / 2 ≤ L' - L) :
    L ^ 2 + 4 * δ ^ 2 ≤ L' ^ 2 := by
  have hd2 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hanti :
      Real.sqrt (L ^ 2 + 4 * δ ^ 2) ≤ (L - P / 2) + Real.sqrt ((P / 2) ^ 2 + 4 * δ ^ 2) := by
    have h1 : P / 2 ≤ Real.sqrt ((P / 2) ^ 2 + 4 * δ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    refine Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg ((P / 2) ^ 2 + 4 * δ ^ 2)], ?_⟩
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (P / 2) ^ 2 + 4 * δ ^ 2)
    nlinarith
  have hsqrt_le : Real.sqrt (L ^ 2 + 4 * δ ^ 2) ≤ L' := by linarith
  have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rwa [Real.sq_sqrt (by positivity)] at hsq_le

/-- **Sharp Nested Convex Cap Hausdorff--Length Inequality.**
For nested planar convex caps `D ⊆ D' ⊆ H⁺` sharing the boundary chord `[x, y]`
(`x ≠ y`, `ν ∈ S¹`, `⟪y - x, ν⟫ = 0`, `D' ∩ ∂H⁺ = [x, y]`), their complementary cap arcs
`capArc x y D` and `capArc x y D'` and arc lengths `capLength x y D` and `capLength x y D'` satisfy
`capLength x y D ^ 2 + 4 * hausdorffDist (capArc x y D') (capArc x y D) ^ 2 ≤ capLength x y D' ^ 2`
and `hausdorffDist (capArc x y D') (capArc x y D) ≤ (1/2) * √(L(D')² - L(D)²)`. -/
theorem nested_convex_cap_hausdorff_excess {x y ν : E₂} (hxy : x ≠ y) (hν : ν ∈ S₁)
    (horth : ⟪y - x, ν⟫ = 0) {D D' : ConvexBody E₂}
    (hseg : _root_.segment ℝ x y ⊆ (D : Set E₂))
    (hDD' : (D : Set E₂) ⊆ D')
    (hH : (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫})
    (hchord : ∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) :
    capLength x y D ^ 2 +
        4 * Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) ^ 2 ≤
      capLength x y D' ^ 2 ∧
      Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) ≤
        (1 / 2 : ℝ) * Real.sqrt (capLength x y D' ^ 2 - capLength x y D ^ 2) := by
  set L : ℝ := capLength x y D
  set L' : ℝ := capLength x y D'
  set P : ℝ := D.planarCauchyPerimeter
  have hP_ge : 2 * dist x y ≤ P :=
    (ConvexBody.planarCauchyPerimeter_segment x y) ▸
      ConvexBody.planarCauchyPerimeter_mono (by rw [ConvexBody.coe_segment]; exact hseg)
  have hL_nn : 0 ≤ L :=
    (dist_pos.mpr hxy).le.trans (by dsimp only [L]; rw [capLength_def]; linarith)
  have hLL' : L ≤ L' := capLength_mono hDD'
  have hPL : P / 2 ≤ L := by dsimp only [L]; rw [capLength_def]; linarith
  have hdiff_eq : D'.planarCauchyPerimeter - P = L' - L := by
    dsimp only [L, L', P]; rw [capLength_def, capLength_def]; ring
  set B : ℝ := (1 / 2 : ℝ) * Real.sqrt (L' ^ 2 - L ^ 2)
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have h_dir1 : ∀ q ∈ capArc x y (D' : Set E₂),
      Metric.infDist q (capArc x y (D : Set E₂)) ≤ B := by
    intro q hq
    set d : ℝ := Metric.infDist q (capArc x y (D : Set E₂))
    have hd_eq : d = Metric.infDist q (D : Set E₂) :=
      infDist_capArc_eq_infDist_coe hxy hν horth hseg hDD' hH hchord hq
    have hqD' : q ∈ (D' : Set E₂) := by
      by_cases hEq : (D' : Set E₂) = _root_.segment ℝ x y
      · rw [hEq, capArc_segment] at hq; exact hseg.trans hDD' hq
      · rw [capArc_of_ne_segment hEq] at hq
        exact frontier_subset_iff_isClosed.mpr D'.isCompact.isClosed hq.1
    have hjoin_sub : ((D.convexJoin (ConvexBody.singleton q) : ConvexBody E₂) : Set E₂) ⊆ D' :=
      ConvexBody.convexJoin_le hDD' fun z hz ↦ by
        rw [ConvexBody.mem_singleton] at hz; exact hz ▸ hqD'
    have hjoin_le := ConvexBody.planarCauchyPerimeter_mono hjoin_sub
    have hinc := D.planarCauchyPerimeter_convexHull_insert_sub_ge q
    have hsq : L ^ 2 + 4 * d ^ 2 ≤ L' ^ 2 :=
      sq_excess_of_cauchy_increment hL_nn hPL (by rw [hd_eq]; linarith)
    have h2d : 2 * d ≤ Real.sqrt (L' ^ 2 - L ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    dsimp only [B]; linarith
  have h_dir2 : ∀ p ∈ capArc x y (D : Set E₂),
      Metric.infDist p (capArc x y (D' : Set E₂)) ≤ B := by
    intro p hp
    set r : ℝ := Metric.infDist p (capArc x y (D' : Set E₂))
    have hr_nn : 0 ≤ r := Metric.infDist_nonneg
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · rw [← hr0]; exact hB_nn
    · obtain ⟨hp_fr, n_p, hn_p, houter, hdisk⟩ :=
        exists_supporting_halfDisk_of_mem_capArc hxy hν horth hseg hDD' hH hchord hp hr_pos
      have hinc :=
        ConvexBody.planarCauchyPerimeter_sub_ge_of_halfDisk_subset hp_fr hn_p houter hr_pos.le
          hDD' hdisk
      have hsq : L ^ 2 + 4 * r ^ 2 ≤ L' ^ 2 :=
        sq_excess_of_cauchy_increment hL_nn hPL (by linarith)
      have h2r : 2 * r ≤ Real.sqrt (L' ^ 2 - L ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      dsimp only [B]; linarith
  have hdH_le : Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) ≤ B :=
    Metric.hausdorffDist_le_of_infDist hB_nn h_dir1 h_dir2
  refine ⟨?_, hdH_le⟩
  have hsq_dH := pow_le_pow_left₀ Metric.hausdorffDist_nonneg hdH_le 2
  have hB_sq : B ^ 2 = (1 / 4 : ℝ) * (L' ^ 2 - L ^ 2) := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  linarith

private lemma two_mul_max_sub_min_eq_sum_abs (α β γ : ℝ) :
    2 * (max (max α β) γ + max (max (-α) (-β)) (-γ)) =
      |β - α| + |γ - β| + |α - γ| := by
  rcases le_total α β with h1 | h1 <;> rcases le_total β γ with h2 | h2 <;>
    rcases le_total α γ with h3 | h3
  all_goals
    simp only [max_eq_left, max_eq_right, neg_le_neg_iff, h1, h2, h3,
      abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos]
    linarith

private lemma innerSupportFun_segment (a b u : E₂) :
    (ConvexBody.segment a b).innerSupportFun u = max ⟪a, u⟫ ⟪b, u⟫ := by
  have hseg : ConvexBody.segment a b =
      (ConvexBody.singleton a).convexJoin (ConvexBody.singleton b) := by
    apply ConvexBody.ext
    rw [ConvexBody.coe_segment, ConvexBody.coe_convexJoin, ConvexBody.coe_singleton,
      ConvexBody.coe_singleton, ← convexHull_pair]
    exact congrArg (convexHull ℝ)
      (Set.ext fun _ ↦ by simp only [mem_insert_iff, mem_singleton_iff, mem_union])
  have hsing : ∀ p : E₂, (ConvexBody.singleton p).innerSupportFun u = ⟪p, u⟫ := fun p ↦ by
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_singleton,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hseg, ConvexBody.innerSupportFun_convexJoin, hsing, hsing]

private lemma planarCauchyPerimeter_triangle (a b c : E₂) :
    ((ConvexBody.segment a b).convexJoin (ConvexBody.singleton c)).planarCauchyPerimeter =
      dist a b + dist b c + dist c a := by
  set T : ConvexBody E₂ := (ConvexBody.segment a b).convexJoin (ConvexBody.singleton c)
  have hsing : ∀ (p u : E₂), (ConvexBody.singleton p).innerSupportFun u = ⟪p, u⟫ := fun p u ↦ by
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_singleton,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hw_seg : ∀ (p q u : E₂),
      (ConvexBody.segment p q).width (InnerProductSpace.toDual ℝ E₂ u) = |⟪q - p, u⟫| := by
    intro p q u
    rw [ConvexBody.width_def, ← map_neg, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual, innerSupportFun_segment,
      innerSupportFun_segment, inner_neg_right, inner_neg_right, inner_sub_left]
    rcases le_total ⟪p, u⟫ ⟪q, u⟫ with h | h
    · rw [max_eq_right h, max_eq_left (neg_le_neg h), abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_le_neg h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have hw_sum : ∀ u : S₁,
      2 * T.width (InnerProductSpace.toDual ℝ E₂ (u : E₂)) =
        (ConvexBody.segment a b + ConvexBody.segment b c + ConvexBody.segment c a).width
          (InnerProductSpace.toDual ℝ E₂ (u : E₂)) := by
    intro u
    rw [ConvexBody.width_add, ConvexBody.width_add, hw_seg, hw_seg, hw_seg,
      ConvexBody.width_def, ← map_neg, ← T.innerSupportFun_eq_supportFun_toDual,
      ← T.innerSupportFun_eq_supportFun_toDual]
    dsimp only [T]
    rw [ConvexBody.innerSupportFun_convexJoin, ConvexBody.innerSupportFun_convexJoin,
      innerSupportFun_segment, innerSupportFun_segment, hsing, hsing,
      inner_neg_right, inner_neg_right, inner_neg_right, inner_sub_left, inner_sub_left,
      inner_sub_left]
    exact two_mul_max_sub_min_eq_sum_abs ⟪a, (u : E₂)⟫ ⟪b, (u : E₂)⟫ ⟪c, (u : E₂)⟫
  have hperim : 2 * T.planarCauchyPerimeter =
      (ConvexBody.segment a b + ConvexBody.segment b c +
        ConvexBody.segment c a).planarCauchyPerimeter := by
    rw [ConvexBody.planarCauchyPerimeter_eq_half_integral_width T,
      ConvexBody.planarCauchyPerimeter_eq_half_integral_width,
      (funext fun u ↦ (hw_sum u).symm), integral_const_mul]; ring
  rw [ConvexBody.planarCauchyPerimeter_add, ConvexBody.planarCauchyPerimeter_add,
    ConvexBody.planarCauchyPerimeter_segment, ConvexBody.planarCauchyPerimeter_segment,
    ConvexBody.planarCauchyPerimeter_segment] at hperim
  linarith

private lemma isoscelesCap_admissible {h : ℝ} (hh0 : 0 < h) :
    let x : E₂ := WithLp.toLp 2 ![0, 0]
    let y : E₂ := WithLp.toLp 2 ![1, 0]
    let ν : E₂ := WithLp.toLp 2 ![0, 1]
    let a_h : E₂ := WithLp.toLp 2 ![1 / 2, h]
    let D : ConvexBody E₂ := ConvexBody.segment x y
    let D' : ConvexBody E₂ := D.convexJoin (ConvexBody.singleton a_h)
    dist x y = 1 ∧ x ≠ y ∧ ν ∈ S₁ ∧ ⟪y - x, ν⟫ = 0 ∧
      (D' : Set E₂) = convexHull ℝ {x, y, a_h} ∧
      (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} ∧
      (∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) := by
  intro x y ν a_h D D'
  have hxy_dist : dist x y = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [x, y, Real.dist_eq]
  have hxy : x ≠ y := fun hEq ↦ by rw [hEq, dist_self] at hxy_dist; norm_num at hxy_dist
  have hν : ν ∈ S₁ := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [ν]
  have horth : ⟪y - x, ν⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [x, y, ν]
  have hD'_coe : (D' : Set E₂) = convexHull ℝ {x, y, a_h} := by
    dsimp only [D', D]
    rw [ConvexBody.coe_convexJoin, ConvexBody.coe_segment, ConvexBody.coe_singleton,
      ← convexHull_pair, convexHull_convexHull_union_left]
    exact congrArg (convexHull ℝ)
      (Set.ext fun _ ↦ by simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto)
  have hH : (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} := by
    rw [hD'_coe]; refine convexHull_min ?_ (convex_halfplane_ge x ν)
    rintro z (rfl | rfl | rfl) <;>
      simp [mem_ofPred_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, x, y, a_h, ν, hh0.le]
  have hchord : ∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y := by
    intro z hzD' hz0
    have hz_coord1 : z 1 = 0 := by
      have h1 : (z - x) 0 * ν 0 + (z - x) 1 * ν 1 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hz0
        simpa [mul_comm] using hz0
      simpa [x, ν] using h1
    have hz_in : z 0 ∈ Set.Icc (0 : ℝ) 1 := by
      refine convexHull_min (s := {x, y, a_h}) (t := {w : E₂ | w 0 ∈ Set.Icc (0 : ℝ) 1}) ?_ ?_
        (hD'_coe ▸ hzD')
      · rintro w (rfl | rfl | rfl) <;> simp [x, y, a_h]; norm_num
      · rintro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ α β hα hβ hab
        exact ⟨by simp; nlinarith, by simp; nlinarith⟩
    rw [segment_eq_image ℝ x y]; refine ⟨z 0, hz_in, ?_⟩
    ext i; fin_cases i <;> simp [x, y, hz_coord1]
  exact ⟨hxy_dist, hxy, hν, horth, hD'_coe, hH, hchord⟩

/-- **Isosceles-Triangle Sharpness of the Constant `4`.**
For `x = (0, 0)`, `y = (1, 0)`, `ν = (0, 1)`, `D = [x, y]`, and the isosceles cap
`D' = conv{x, y, (1/2, h)}` with `h ∈ (0, 1/2]`:
1. `(D' : Set ℝ²) = convexHull ℝ {x, y, (1/2, h)}`.
2. `capLength x y D = 1`, `capLength x y D' = √(1 + 4 * h ^ 2) ≤ √2`, and
   `Metric.hausdorffDist (capArc x y D') (capArc x y D) = h`.
3. Exact equality `capLength x y D' ^ 2 = capLength x y D ^ 2 + 4 * hausdorffDist ... ^ 2` holds. -/
theorem nested_convex_cap_isosceles_sharpness {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let x : E₂ := WithLp.toLp 2 ![0, 0]
    let y : E₂ := WithLp.toLp 2 ![1, 0]
    let a_h : E₂ := WithLp.toLp 2 ![1 / 2, h]
    let D : ConvexBody E₂ := ConvexBody.segment x y
    let D' : ConvexBody E₂ := D.convexJoin (ConvexBody.singleton a_h)
    (D' : Set E₂) = convexHull ℝ {x, y, a_h} ∧
      capLength x y D = 1 ∧
      capLength x y D' = Real.sqrt (1 + 4 * h ^ 2) ∧
      capLength x y D' ≤ Real.sqrt 2 ∧
      Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) = h ∧
      capLength x y D' ^ 2 =
        capLength x y D ^ 2 +
          4 * Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) ^ 2 := by
  intro x y a_h D D'
  obtain ⟨hh0, hh1⟩ := hh
  set ν : E₂ := WithLp.toLp 2 ![0, 1]
  obtain ⟨hxy_dist, hxy, hν, horth, hD'_coe, hH, hchord⟩ := isoscelesCap_admissible hh0
  have hseg : _root_.segment ℝ x y ⊆ (D : Set E₂) := by dsimp only [D]; rw [ConvexBody.coe_segment]
  have hDD' : (D : Set E₂) ⊆ D' := ConvexBody.le_convexJoin_left D (ConvexBody.singleton a_h)
  have hLD : capLength x y D = 1 := by dsimp only [D]; rw [capLength_segment, hxy_dist]
  have hside : ∀ p : E₂, p 0 = 0 ∨ p 0 = 1 → p 1 = 0 →
      dist p a_h = (1 / 2 : ℝ) * Real.sqrt (1 + 4 * h ^ 2) := fun p hp0 hp1 ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hval : dist (p 0) (a_h 0) ^ 2 + dist (p 1) (a_h 1) ^ 2 =
        ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * h ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rcases hp0 with h0 | h0 <;>
        · simp only [a_h, h0, hp1, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.dist_eq, sq_abs]; ring
    rw [hval, Real.sqrt_sq (by positivity)]
  have hLD' : capLength x y D' = Real.sqrt (1 + 4 * h ^ 2) := by
    rw [capLength_def]; dsimp only [D', D]
    rw [planarCauchyPerimeter_triangle, hxy_dist, hside y (Or.inr rfl) rfl,
      dist_comm a_h x, hside x (Or.inl rfl) rfl]; ring
  have hLD'_le : capLength x y D' ≤ Real.sqrt 2 := hLD' ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hexcess := nested_convex_cap_hausdorff_excess hxy hν horth hseg hDD' hH hchord
  have hdH_le : Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) ≤ h := by
    have h2 := hexcess.2
    rw [hLD', hLD, Real.sq_sqrt (by positivity), one_pow] at h2
    exact h2.trans_eq (by
      rw [show 1 + 4 * h ^ 2 - 1 = (2 * h) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring)
  have haD' : a_h ∈ (D' : Set E₂) :=
    ConvexBody.le_convexJoin_right D (ConvexBody.singleton a_h) (ConvexBody.mem_singleton.mpr rfl)
  have ha_mem_arc' : a_h ∈ capArc x y (D' : Set E₂) := by
    have hD'_ne : (D' : Set E₂) ≠ _root_.segment ℝ x y := fun hEq ↦ by
      have ha_seg : a_h ∈ _root_.segment ℝ x y := hEq ▸ haD'
      rw [segment_eq_image ℝ x y] at ha_seg
      obtain ⟨t, _, ht_eq⟩ := ha_seg
      have h1 := congrArg (fun v : E₂ ↦ v 1) ht_eq; simp [x, y, a_h] at h1; linarith
    rw [capArc_of_ne_segment hD'_ne]
    have ha_le : ∀ z ∈ (D' : Set E₂), z 1 ≤ h := fun z hz ↦
      convexHull_min (s := {x, y, a_h}) (t := {z : E₂ | z 1 ≤ h})
        (by rintro w (rfl | rfl | rfl) <;> simp [x, y, a_h, hh0.le])
        (fun a (ha : a 1 ≤ h) b (hb : b 1 ≤ h) α β hα hβ hab ↦ by
          change (α • a + β • b) 1 ≤ h; simp; nlinarith) (hD'_coe ▸ hz)
    have ha_nint : a_h ∉ interior (D' : Set E₂) := fun hint ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      set q : E₂ := a_h + (ε / 2) • ν
      have hq_ball : q ∈ Metric.ball a_h ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere ⟨ν, hν⟩, mul_one]; linarith
      have hle := ha_le q (hball hq_ball); simp [q, a_h, ν] at hle; linarith
    have ha_nopen : a_h ∉ _root_.openSegment ℝ x y := fun hopen ↦ by
      rw [openSegment_eq_image ℝ x y] at hopen
      obtain ⟨t, _, ht_eq⟩ := hopen
      have h1 := congrArg (fun v : E₂ ↦ v 1) ht_eq; simp [x, y, a_h] at h1; linarith
    exact ⟨⟨subset_closure haD', ha_nint⟩, ha_nopen⟩
  have hdH_ge : h ≤ Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) := by
    have hcpt' := isCompact_capArc hxy hν horth (hseg.trans hDD') hH hchord
    have hcpt := isCompact_capArc hxy hν horth hseg (hDD'.trans hH) fun z hz ↦ hchord z (hDD' hz)
    have hfin : Metric.hausdorffEDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (nonempty_capArc hxy hν horth (hseg.trans hDD') hH)
        (nonempty_capArc hxy hν horth hseg (hDD'.trans hH)) hcpt'.isBounded hcpt.isBounded
    have hh_le_inf : h ≤ Metric.infDist a_h (capArc x y (D : Set E₂)) := by
      dsimp only [D]; rw [ConvexBody.coe_segment, capArc_segment]
      refine (Metric.le_infDist ⟨x, left_mem_segment ℝ x y⟩).mpr fun z hz ↦ ?_
      obtain ⟨t, _, rfl⟩ := segment_eq_image ℝ x y ▸ hz
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : dist (a_h 1) (((1 - t) • x + t • y) 1) = h := by
        simp [a_h, x, y, abs_of_pos hh0]
      rw [h1]; nlinarith [sq_nonneg (dist (a_h 0) (((1 - t) • x + t • y) 0))]
    exact hh_le_inf.trans (Metric.infDist_le_hausdorffDist_of_mem ha_mem_arc' hfin)
  have hdH_eq : Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) = h :=
    le_antisymm hdH_le hdH_ge
  refine ⟨hD'_coe, hLD, hLD', hLD'_le, hdH_eq, ?_⟩
  rw [hLD', hLD, hdH_eq, Real.sq_sqrt (by positivity), one_pow]

/-- **Impossibility of Any Positive Multiplicative Chord-Length Factor.**
There is no constant `C > 0` such that every pair of nested planar convex caps `D ⊆ D' ⊆ H⁺`
sharing a boundary chord `[x, y]` satisfies
`L(D')² ≥ L(D)² * (1 + C * d_H(γ_{D'}, γ_D)²) + 4 * d_H(γ_{D'}, γ_D)²`. -/
theorem not_exists_pos_mul_excess_nested_convex_cap :
    ¬ ∃ C > 0, ∀ (x y ν : E₂) (D D' : ConvexBody E₂),
      x ≠ y → ν ∈ S₁ → ⟪y - x, ν⟫ = 0 →
      _root_.segment ℝ x y ⊆ (D : Set E₂) → (D : Set E₂) ⊆ D' →
      (D' : Set E₂) ⊆ {z : E₂ | 0 ≤ ⟪z - x, ν⟫} →
      (∀ z ∈ (D' : Set E₂), ⟪z - x, ν⟫ = 0 → z ∈ _root_.segment ℝ x y) →
      capLength x y D ^ 2 *
          (1 + C * Metric.hausdorffDist
            (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) ^ 2) +
        4 * Metric.hausdorffDist (capArc x y (D' : Set E₂)) (capArc x y (D : Set E₂)) ^ 2 ≤
      capLength x y D' ^ 2 := by
  rintro ⟨C, hC, hall⟩
  obtain ⟨_, hxy, hν, horth, _, hH, hchord⟩ :=
    isoscelesCap_admissible (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨_, hLD, _, _, hdH, hEq⟩ :=
    nested_convex_cap_isosceles_sharpness (h := 1 / 2) ⟨by norm_num, le_rfl⟩
  let x : E₂ := WithLp.toLp 2 ![0, 0]
  let y : E₂ := WithLp.toLp 2 ![1, 0]
  let ν : E₂ := WithLp.toLp 2 ![0, 1]
  let a : E₂ := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let D : ConvexBody E₂ := ConvexBody.segment x y
  let D' : ConvexBody E₂ := D.convexJoin (ConvexBody.singleton a)
  have hineq := hall x y ν D D' hxy hν horth (by dsimp only [D]; rw [ConvexBody.coe_segment])
    (ConvexBody.le_convexJoin_left D (ConvexBody.singleton a)) hH hchord
  change _ ≤ capLength x y D' ^ 2 at hineq
  rw [hEq, hLD, hdH] at hineq
  linarith

end NestedConvexCap

end Convex
