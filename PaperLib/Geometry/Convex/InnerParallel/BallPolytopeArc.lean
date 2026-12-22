module

public import PaperLib.Geometry.Convex.InnerParallel.PlanarSteiner

import PaperLib.Geometry.Convex.InnerParallel.LambdaLens
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Planar Ball-Intersection Boundary Arcs and Cauchy Perimeter

This module analyzes finite intersections of equal-radius closed disks in $\mathbb{R}^2$,
characterizes their boundary vertex normal cones and support-point arcs, proves the exclusion of
triple-circle boundary vertices for minimal center sets, and establishes the explicit planar
Cauchy perimeter formula in terms of pairwise center distances.

## Main declarations

- `Convex.planarBallInter`, `Convex.planarBallInterBody`, `Convex.planarDiskVertex`:
  finite equal-radius disk intersection in $\mathbb{R}^2$ and its pairwise circle-intersection
  vertices.
- `Convex.PlanarNoThreeCircles`, `Convex.planarNoThreeCircles_of_minimal`:
  exclusion of triple-circle boundary vertices for minimal center sets.
- `Convex.planarCauchyPerimeter_planarBallInter_eq`:
  exact Cauchy perimeter formula
  $r(2\pi - \sum_{p \in V} 2\arcsin(\|p_1 - p_2\| / (2r)))$.
- `Convex.planarCauchyPerimeter_planarBallInter_witness`:
  non-vacuity witness on a two-disk unit lens in $\mathbb{R}^2$.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Module Function
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Convex

section BallPolytopeArc
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private def e₀Vec : E₂ := EuclideanSpace.single 0 1

private def e₁Vec : E₂ := EuclideanSpace.single 1 1

private def perp₂ (x : E₂) : E₂ := -x 1 • e₀Vec + x 0 • e₁Vec

private lemma perp₂_apply_zero (x : E₂) : perp₂ x 0 = -x 1 := by simp [perp₂, e₀Vec, e₁Vec]

private lemma perp₂_apply_one (x : E₂) : perp₂ x 1 = x 0 := by simp [perp₂, e₀Vec, e₁Vec]

private lemma inner_eq_finTwo (x y : E₂) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

private lemma norm_sq_eq_finTwo (x : E₂) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_finTwo]; ring

private lemma inner_perp₂_self (x : E₂) : ⟪perp₂ x, x⟫ = 0 := by
  rw [inner_eq_finTwo, perp₂_apply_zero, perp₂_apply_one]; ring

private lemma inner_self_perp₂ (x : E₂) : ⟪x, perp₂ x⟫ = 0 := by
  rw [real_inner_comm, inner_perp₂_self]

private lemma norm_perp₂ (x : E₂) : ‖perp₂ x‖ = ‖x‖ :=
  sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp <| by
    rw [norm_sq_eq_finTwo, norm_sq_eq_finTwo, perp₂_apply_zero, perp₂_apply_one]; ring

private lemma perp₂_smul (c : ℝ) (x : E₂) : perp₂ (c • x) = c • perp₂ x := by
  ext i; fin_cases i <;> simp [perp₂_apply_zero, perp₂_apply_one]

private lemma perp₂_neg (x : E₂) : perp₂ (-x) = -perp₂ x := by simpa using perp₂_smul (-1) x

private lemma ortho_decomp_unit {e : E₂} (he : ‖e‖ = 1) (x : E₂) :
    x = ⟪x, e⟫ • e + ⟪x, perp₂ e⟫ • perp₂ e := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := norm_sq_eq_finTwo e; rw [he, one_pow] at h; exact h.symm
  ext i; fin_cases i
  · change x 0 = ⟪x, e⟫ * e 0 + ⟪x, perp₂ e⟫ * (perp₂ e) 0
    rw [inner_eq_finTwo, inner_eq_finTwo, perp₂_apply_zero, perp₂_apply_one]
    calc x 0 = x 0 * (e 0 ^ 2 + e 1 ^ 2) := by rw [h1, mul_one]
      _ = (x 0 * e 0 + x 1 * e 1) * e 0 + (x 0 * -e 1 + x 1 * e 0) * -e 1 := by ring
  · change x 1 = ⟪x, e⟫ * e 1 + ⟪x, perp₂ e⟫ * (perp₂ e) 1
    rw [inner_eq_finTwo, inner_eq_finTwo, perp₂_apply_zero, perp₂_apply_one]
    calc x 1 = x 1 * (e 0 ^ 2 + e 1 ^ 2) := by rw [h1, mul_one]
      _ = (x 0 * e 0 + x 1 * e 1) * e 1 + (x 0 * -e 1 + x 1 * e 0) * e 0 := by ring

private lemma norm_sq_ortho_unit {e : E₂} (he : ‖e‖ = 1) (x : E₂) :
    ‖x‖ ^ 2 = ⟪x, e⟫ ^ 2 + ⟪x, perp₂ e⟫ ^ 2 := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := norm_sq_eq_finTwo e; rw [he, one_pow] at h; exact h.symm
  rw [norm_sq_eq_finTwo, inner_eq_finTwo, inner_eq_finTwo, perp₂_apply_zero, perp₂_apply_one]
  calc x 0 ^ 2 + x 1 ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * (e 0 ^ 2 + e 1 ^ 2) := by rw [h1, mul_one]
    _ = (x 0 * e 0 + x 1 * e 1) ^ 2 + (x 0 * -e 1 + x 1 * e 0) ^ 2 := by ring

private def uVec (θ : ℝ) : E₂ := Real.cos θ • e₀Vec + Real.sin θ • e₁Vec

private def uPerp (θ : ℝ) : E₂ := -Real.sin θ • e₀Vec + Real.cos θ • e₁Vec

private lemma uVec_apply_zero (θ : ℝ) : uVec θ 0 = Real.cos θ := by simp [uVec, e₀Vec, e₁Vec]

private lemma uVec_apply_one (θ : ℝ) : uVec θ 1 = Real.sin θ := by simp [uVec, e₀Vec, e₁Vec]

private lemma norm_uVec (θ : ℝ) : ‖uVec θ‖ = 1 :=
  sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp <| by
  rw [norm_sq_eq_finTwo, uVec_apply_zero, uVec_apply_one, Real.cos_sq_add_sin_sq, one_pow]

private def uSphere (θ : ℝ) : S₁ := ⟨uVec θ, mem_sphere_zero_iff_norm.mpr (norm_uVec θ)⟩

private lemma continuous_uVec : Continuous uVec :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma continuous_uPerp : Continuous uPerp :=
  (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)

private lemma continuous_uSphere : Continuous uSphere := continuous_uVec.subtype_mk _

private lemma uVec_injOn_Ioo : Set.InjOn uVec (Ioo 0 (2 * Real.pi)) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
  have hc : Real.cos θ₁ = Real.cos θ₂ := by
    simpa [uVec_apply_zero] using congr_arg (fun v : E₂ ↦ v 0) heq
  have hs : Real.sin θ₁ = Real.sin θ₂ := by
    simpa [uVec_apply_one] using congr_arg (fun v : E₂ ↦ v 1) heq
  have hneg : ∀ {θ : ℝ}, Real.pi < θ → θ < 2 * Real.pi → Real.sin θ < 0 := fun {θ} hlo hhi ↦ by
    have hp := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩ (x := 2 * Real.pi - θ)
    rw [Real.sin_two_pi_sub] at hp; linarith
  rcases le_or_gt θ₁ Real.pi with h1pi | h1pi <;> rcases le_or_gt θ₂ Real.pi with h2pi | h2pi
  · exact Real.strictAntiOn_cos.injOn ⟨h₁.1.le, h1pi⟩ ⟨h₂.1.le, h2pi⟩ hc
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h₁.1.le h1pi, hneg h2pi h₂.2]
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h₂.1.le h2pi, hneg h1pi h₁.2]
  · have hsub : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hc]
    linarith [Real.strictAntiOn_cos.injOn ⟨by linarith [h₁.2], by linarith⟩
      ⟨by linarith [h₂.2], by linarith⟩ hsub]

private lemma isFiniteMeasure_toSphere_E₂ : IsFiniteMeasure (volume : Measure E₂).toSphere :=
  ⟨by rw [Measure.toSphere_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top⟩

private lemma toSphere_real_univ_finTwo :
    (volume : Measure E₂).toSphere.real Set.univ = 2 * Real.pi := by
  have h1 := ConvexBody.planarCauchyPerimeter_closedBall (0 : E₂) zero_le_one
  rw [ConvexBody.planarCauchyPerimeter_def, show (fun u : S₁ ↦
      (ConvexBody.closedBall (0 : E₂) 1 zero_le_one).innerSupportFun (u : E₂)) =
        fun _ ↦ (1 : ℝ) from
    funext fun u ↦ by rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.supportFun_closedBall, map_zero, zero_add, one_mul, LinearIsometryEquiv.norm_map,
      norm_eq_of_mem_sphere u], integral_const, smul_eq_mul, mul_one, mul_one] at h1; exact h1

private def polarUnitPoint (x₀ : S₁) (sgn : ℝ) (hsgn : |sgn| = 1) (t : ℝ) : S₁ :=
  ⟨Real.cos t • (x₀ : E₂) + (sgn * Real.sin t) • perp₂ (x₀ : E₂), by
    rw [mem_sphere_zero_iff_norm]; have hx₀ : ‖(x₀ : E₂)‖ = 1 := norm_eq_of_mem_sphere x₀
    have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [norm_sq_ortho_unit hx₀, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hx₀, norm_perp₂, hx₀, inner_perp₂_self, inner_self_perp₂]
    calc (Real.cos t * 1 ^ 2 + sgn * Real.sin t * 0) ^ 2 +
          (Real.cos t * 0 + sgn * Real.sin t * 1 ^ 2) ^ 2
        = Real.cos t ^ 2 + sgn ^ 2 * Real.sin t ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hsgn2, one_mul, Real.cos_sq_add_sin_sq, one_pow]⟩

private lemma integral_toSphere_finTwo_polar (x₀ : S₁) {f : S₁ → ℝ}
    (hf : Integrable f (volume : Measure E₂).toSphere) :
    ∫ ω : S₁, f ω ∂(volume : Measure E₂).toSphere =
      (∫ t in Ioo (0 : ℝ) Real.pi, f (polarUnitPoint x₀ 1 (by norm_num) t)) +
        (∫ t in Ioo (0 : ℝ) Real.pi, f (polarUnitPoint x₀ (-1) (by norm_num) t)) := by
  let W := (ℝ ∙ (x₀ : E₂))ᗮ
  have hd : 2 ≤ Module.finrank ℝ E₂ := by rw [finrank_euclideanSpace_fin]
  have hx₀_norm : ‖(x₀ : E₂)‖ = 1 := norm_eq_of_mem_sphere x₀
  let wSub : W := ⟨perp₂ (x₀ : E₂),
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (inner_perp₂_self _)⟩
  let w₀ : Metric.sphere (0 : W) 1 := ⟨wSub, by
    rw [mem_sphere_zero_iff_norm]; change ‖perp₂ (x₀ : E₂)‖ = 1; rw [norm_perp₂, hx₀_norm]⟩
  have hw_dichot : ∀ w : Metric.sphere (0 : W) 1, w = w₀ ∨ w = -w₀ := fun w ↦ by
    have hdec := ortho_decomp_unit hx₀_norm ((w : W) : E₂)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp (w : W).property,
      zero_smul, zero_add] at hdec
    have hn : ‖((w : W) : E₂)‖ = 1 :=
      (Submodule.norm_coe (w : W)).symm.trans (norm_eq_of_mem_sphere w)
    rw [hdec, norm_smul, Real.norm_eq_abs, norm_perp₂, hx₀_norm, mul_one] at hn
    rcases abs_eq zero_le_one |>.mp hn with hc1 | hcm1
    exacts [Or.inl (Subtype.ext (Subtype.ext (by simpa [w₀, wSub, hc1] using hdec))),
      Or.inr (Subtype.ext (Subtype.ext (by simpa [w₀, wSub, hcm1] using hdec)))]
  have hw_ne : w₀ ≠ -w₀ := fun h ↦ by
    have hn := congr_arg norm (show (2 : ℝ) • perp₂ (x₀ : E₂) = 0 by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr
        (congr_arg (fun v : Metric.sphere (0 : W) 1 ↦ ((v : W) : E₂)) h))
    rw [norm_smul, norm_perp₂, hx₀_norm, norm_zero] at hn; norm_num at hn
  let μW : Measure (Metric.sphere (0 : W) 1) := (volume : Measure W).toSphere
  have : IsFiniteMeasure μW := ⟨by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top⟩
  let T : W ≃ₗᵢ[ℝ] W := LinearIsometryEquiv.neg ℝ
  have hneg_mp : MeasurePreserving (Neg.neg : Metric.sphere (0 : W) 1 → _) μW μW :=
    ⟨T.continuous.measurable.subtype_map fun _ hx ↦ by simpa using hx, by
      rw [show (Neg.neg : Metric.sphere (0 : W) 1 → _) = Subtype.map T _ from rfl,
        T.map_toSphere volume, T.measurePreserving.map_eq]⟩
  have h_eval_μW : ∀ g : Metric.sphere (0 : W) 1 → ℝ,
      ∫ w, g w ∂μW = μW.real {w₀} * g w₀ + μW.real {-w₀} * g (-w₀) := fun g ↦ by
    rw [integral_congr_ae (ae_of_all _ fun w ↦ show g w =
        ({w₀} : Set _).indicator (fun _ ↦ g w₀) w + ({-w₀} : Set _).indicator (fun _ ↦ g (-w₀)) w
      by rcases hw_dichot w with rfl | rfl <;> simp [hw_ne, hw_ne.symm]),
      integral_add ((integrable_const _).indicator isClosed_singleton.measurableSet)
        ((integrable_const _).indicator isClosed_singleton.measurableSet),
      integral_indicator_const _ isClosed_singleton.measurableSet,
      integral_indicator_const _ isClosed_singleton.measurableSet, smul_eq_mul, smul_eq_mul]
  have hμ_symm : μW.real {-w₀} = μW.real {w₀} := by
    rw [measureReal_def, measureReal_def, ← hneg_mp.measure_preimage
      isClosed_singleton.measurableSet.nullMeasurableSet,
      show (Neg.neg : Metric.sphere (0 : W) 1 → _) ⁻¹' {-w₀} = {w₀} by ext w; simp]
  have hμ_one : μW.real {w₀} = 1 := by
    have h1 := Metric.integral_toSphere_eq_integral_polar hd x₀ (integrable_const (1 : ℝ))
    rw [integral_const, smul_eq_mul, mul_one, toSphere_real_univ_finTwo,
      finrank_euclideanSpace_fin,
      show 2 - 2 = 0 by rfl, integral_congr_ae (g := fun _ ↦ Real.pi) (ae_of_all _ fun _ ↦ by
        simp [measureReal_restrict_apply MeasurableSet.univ, Real.volume_real_Ioo,
          max_eq_left Real.pi_pos.le]), h_eval_μW (fun _ ↦ Real.pi), hμ_symm] at h1
    nlinarith [Real.pi_pos]
  rw [Metric.integral_toSphere_eq_integral_polar hd x₀ hf, finrank_euclideanSpace_fin,
    show 2 - 2 = 0 by rfl, h_eval_μW, hμ_symm, hμ_one, one_mul, one_mul]
  congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_ <;>
    simp only [pow_zero, one_smul] <;> congr 1 <;> ext1 <;>
    simp [Metric.coe_polarSphere, polarUnitPoint, w₀, wSub, neg_smul, smul_neg]

private lemma toSphere_real_cap_eq (x₀ : S₁) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi) :
    (volume : Measure E₂).toSphere.real {u : S₁ | Real.cos α ≤ ⟪(u : E₂), (x₀ : E₂)⟫} =
      2 * α := by
  set C : Set S₁ := {u : S₁ | Real.cos α ≤ ⟪(u : E₂), (x₀ : E₂)⟫}
  have hC_meas : MeasurableSet C := isClosed_le continuous_const
    (continuous_inner.comp (continuous_subtypeVal.prodMk continuous_const)) |>.measurableSet
  have := isFiniteMeasure_toSphere_E₂
  rw [show (volume : Measure E₂).toSphere.real C =
      ∫ ω : S₁, C.indicator (fun _ ↦ (1 : ℝ)) ω ∂(volume : Measure E₂).toSphere by
      rw [integral_indicator_const (1 : ℝ) hC_meas, smul_eq_mul, mul_one],
    integral_toSphere_finTwo_polar x₀ ((integrable_const (1 : ℝ)).indicator hC_meas)]
  have h_half : ∀ (sgn : ℝ) (hsgn : |sgn| = 1),
      ∫ t in Ioo (0 : ℝ) Real.pi,
        C.indicator (fun _ ↦ (1 : ℝ)) (polarUnitPoint x₀ sgn hsgn t) = α := fun sgn hsgn ↦ by
    have hcongr : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
        C.indicator (fun _ ↦ (1 : ℝ)) (polarUnitPoint x₀ sgn hsgn t) =
          (Iic α).indicator (fun _ ↦ (1 : ℝ)) t := fun t ht ↦ by
      have hinn : ⟪(polarUnitPoint x₀ sgn hsgn t : E₂), (x₀ : E₂)⟫ = Real.cos t := by
        simp only [polarUnitPoint, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere x₀, one_pow, mul_one, inner_perp₂_self, mul_zero, add_zero]
      have hiff : polarUnitPoint x₀ sgn hsgn t ∈ C ↔ t ≤ α := by
        simp only [C, mem_ofPred_eq, hinn]
        exact ⟨fun hle ↦
          Real.strictAntiOn_cos.le_iff_ge ⟨hα0, hα.le⟩ ⟨ht.1.le, ht.2.le⟩ |>.mp hle,
          fun hle ↦ Real.strictAntiOn_cos.antitoneOn ⟨ht.1.le, ht.2.le⟩ ⟨hα0, hα.le⟩ hle⟩
      by_cases htα : t ≤ α
      exacts [by rw [indicator_of_mem (hiff.mpr htα), indicator_of_mem htα],
        by rw [indicator_of_notMem (mt hiff.mp htα), indicator_of_notMem htα]]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Iic,
      show Iic α ∩ Ioo 0 Real.pi = Ioc 0 α from Set.ext fun s ↦
        ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_of_le_of_lt h2 hα⟩⟩,
      Real.volume_real_Ioc_of_le hα0, sub_zero]
  rw [h_half 1 (by norm_num), h_half (-1) (by norm_num)]; ring

private lemma integral_toSphere_eq_zero_two_pi {f : S₁ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ u : S₁, |f u| ≤ M) :
    ∫ u : S₁, f u ∂(volume : Measure E₂).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (uSphere θ) := by
  have := isFiniteMeasure_toSphere_E₂; let x₀ : S₁ := ⟨e₀Vec, by simp [e₀Vec]⟩
  have hperp_x₀ : perp₂ (x₀ : E₂) = e₁Vec := by
    ext i; fin_cases i <;> simp [x₀, e₀Vec, e₁Vec, perp₂_apply_zero, perp₂_apply_one]
  have hp1 : ∀ t : ℝ, polarUnitPoint x₀ 1 (by norm_num) t = uSphere t := fun t ↦ by
    ext1; simp [polarUnitPoint, uSphere, uVec, x₀, hperp_x₀]
  have hp2 : ∀ t : ℝ, polarUnitPoint x₀ (-1) (by norm_num) t = uSphere (2 * Real.pi - t) :=
    fun t ↦ by ext1; simp [polarUnitPoint, uSphere, uVec, x₀, hperp_x₀, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, neg_smul]
  rw [integral_toSphere_finTwo_polar x₀ (Integrable.of_bound hf_meas.aestronglyMeasurable M
    (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hf_bdd u))]; simp_rw [hp1, hp2]
  have h_io : ∀ a b : ℝ, IntegrableOn (fun θ ↦ f (uSphere θ)) (Ioc a b) volume := fun _ _ ↦
    IntegrableOn.of_bound measure_Ioc_lt_top
      (hf_meas.comp continuous_uSphere.measurable).aestronglyMeasurable M
      (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd (uSphere θ))
  rw [show ∫ t in Ioo (0 : ℝ) Real.pi, f (uSphere t) = ∫ t in (0 : ℝ)..Real.pi, f (uSphere t) by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo],
    show ∫ t in Ioo (0 : ℝ) Real.pi, f (uSphere (2 * Real.pi - t)) =
        ∫ θ in Real.pi..(2 * Real.pi), f (uSphere θ) by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      simpa [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun θ ↦ f (uSphere θ)) (2 * Real.pi)
          (a := 0) (b := Real.pi),
    intervalIntegral.integral_add_adjacent_intervals ⟨h_io 0 Real.pi, h_io Real.pi 0⟩
      ⟨h_io Real.pi (2 * Real.pi), h_io (2 * Real.pi) Real.pi⟩]

/-- Finite intersection $\bigcap_{z \in T} \overline{B}(z, r)$ of closed disks of radius $r$ in
$\mathbb{R}^2$. -/
def planarBallInter (T : Finset E₂) (r : ℝ) : Set E₂ := ⋂ z ∈ T, Metric.closedBall z r

/-- Unfolded definition of `planarBallInter`. -/
theorem planarBallInter_def (T : Finset E₂) (r : ℝ) :
    planarBallInter T r = ⋂ z ∈ T, Metric.closedBall z r := by rfl

/-- Membership in `planarBallInter T r` holds iff distance to every center in `T` is at most
`r`. -/
@[simp, grind =]
theorem mem_planarBallInter {T : Finset E₂} {r : ℝ} {x : E₂} :
    x ∈ planarBallInter T r ↔ ∀ z ∈ T, dist x z ≤ r := by simp [planarBallInter]

/-- For nonempty `T`, `planarBallInter T r` is compact. -/
theorem isCompact_planarBallInter {T : Finset E₂} (hT : T.Nonempty) (r : ℝ) :
    IsCompact (planarBallInter T r) := by
  rcases hT with ⟨z₀, hz₀⟩; exact (isCompact_closedBall z₀ r).of_isClosed_subset
    (isClosed_biInter fun _ _ ↦ isClosed_closedBall) fun x hx ↦ mem_planarBallInter.mp hx z₀ hz₀

/-- For any finite set `T`, `planarBallInter T r` is convex. -/
theorem convex_planarBallInter (T : Finset E₂) (r : ℝ) : Convex ℝ (planarBallInter T r) :=
  convex_iInter₂ fun _ _ ↦ convex_closedBall _ _

/-- The nonempty finite disk intersection `planarBallInter T r` packaged as a planar
`ConvexBody`. -/
def planarBallInterBody {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) : ConvexBody E₂ :=
  ⟨planarBallInter T r, convex_planarBallInter T r, isCompact_planarBallInter hT r, hne⟩

/-- Unfolded definition of `planarBallInterBody`. -/
theorem planarBallInterBody_def {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) :
    planarBallInterBody hT hne = ⟨planarBallInter T r,
      convex_planarBallInter T r, isCompact_planarBallInter hT r, hne⟩ := by rfl

/-- Underlying carrier set of `planarBallInterBody`. -/
@[simp, grind =]
theorem coe_planarBallInterBody {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) :
    ((planarBallInterBody hT hne : ConvexBody E₂) : Set E₂) = planarBallInter T r := by rfl

private lemma exists_dist_eq_of_inner_eq_innerSupportFun {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) (u : S₁) {m : E₂} (hm : m ∈ planarBallInter T r)
    (hmu : ⟪m, (u : E₂)⟫ = (planarBallInterBody hT hne).innerSupportFun (u : E₂)) :
    ∃ z ∈ T, dist m z = r := by
  by_contra! hne_r; let δ : ℝ := T.inf' hT fun z ↦ r - dist m z
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hT).mpr fun z hz ↦
    sub_pos.mpr (lt_of_le_of_ne (mem_planarBallInter.mp hm z hz) (hne_r z hz))
  have hm_add : m + (δ / 2) • (u : E₂) ∈ planarBallInter T r :=
    mem_planarBallInter.mpr fun z hz ↦ by
    have hδz : δ ≤ r - dist m z := Finset.inf'_le _ hz
    refine (dist_triangle _ m z).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_eq_of_mem_sphere u, mul_one]; linarith
  have hle := (planarBallInterBody hT hne).inner_le_innerSupportFun (u : E₂) hm_add
  rw [inner_add_left, hmu, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere u, one_pow, mul_one] at hle; linarith

private lemma eq_of_mem_ballInter_inner_eq {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) (u : S₁) {x y : E₂} (hx : x ∈ planarBallInter T r)
    (hy : y ∈ planarBallInter T r)
    (hxu : ⟪x, (u : E₂)⟫ = (planarBallInterBody hT hne).innerSupportFun (u : E₂))
    (hyu : ⟪y, (u : E₂)⟫ =
      (planarBallInterBody hT hne).innerSupportFun (u : E₂)) : x = y := by
  let m : E₂ := (1 / 2 : ℝ) • (x + y)
  have hm_mem : m ∈ planarBallInter T r := by
    simpa [m, smul_add] using
      convex_planarBallInter T r hx hy (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hzT, hmz⟩ := exists_dist_eq_of_inner_eq_innerSupportFun hT hne u hm_mem
    (by simp only [m, smul_add, inner_add_left, real_inner_smul_left, hxu, hyu]; ring)
  have hxz : ‖x - z‖ ≤ r := dist_eq_norm x z ▸ mem_planarBallInter.mp hx z hzT
  have hyz : ‖y - z‖ ≤ r := dist_eq_norm y z ▸ mem_planarBallInter.mp hy z hzT
  have hpar := parallelogram_law_with_norm ℝ (x - z) (y - z)
  rw [show ‖(x - z) + (y - z)‖ = 2 * r by
      rw [show (x - z) + (y - z) = (2 : ℝ) • (m - z) by simp only [m]; module, norm_smul,
        Real.norm_of_nonneg two_pos.le, ← dist_eq_norm, hmz],
    show (x - z) - (y - z) = x - y by abel] at hpar
  have hxy0 : ‖x - y‖ * ‖x - y‖ ≤ 0 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (x - z)) hxz,
      mul_self_le_mul_self (norm_nonneg (y - z)) hyz]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))

private def suppPt {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty)
    (u : S₁) : E₂ :=
  Classical.choose ((planarBallInterBody hT hne).exists_mem_inner_eq_innerSupportFun (u : E₂))

private lemma suppPt_mem {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) (u : S₁) : suppPt hT hne u ∈ planarBallInter T r :=
  (Classical.choose_spec
    ((planarBallInterBody hT hne).exists_mem_inner_eq_innerSupportFun (u : E₂))).1

private lemma inner_suppPt_eq {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) (u : S₁) :
    ⟪suppPt hT hne u, (u : E₂)⟫ = (planarBallInterBody hT hne).innerSupportFun (u : E₂) :=
  (Classical.choose_spec
    ((planarBallInterBody hT hne).exists_mem_inner_eq_innerSupportFun (u : E₂))).2

private lemma suppPt_eq_of_forall_inner_le {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) (u : S₁) {x : E₂} (hx : x ∈ planarBallInter T r)
    (hle : ∀ y ∈ planarBallInter T r, ⟪y, (u : E₂)⟫ ≤ ⟪x, (u : E₂)⟫) : suppPt hT hne u = x :=
  eq_of_mem_ballInter_inner_eq hT hne u (suppPt_mem hT hne u) hx (inner_suppPt_eq hT hne u)
    (le_antisymm ((planarBallInterBody hT hne).inner_le_innerSupportFun (u : E₂) hx)
      ((planarBallInterBody hT hne).innerSupportFun_le_iff.mpr hle))

private lemma abs_innerSupportFun_sub_le_of_norm_le {B : ConvexBody E₂} {M : ℝ}
    (hM : ∀ x ∈ (B : Set E₂), ‖x‖ ≤ M) (v w : E₂) :
    |B.innerSupportFun v - B.innerSupportFun w| ≤ M * ‖v - w‖ := by
  have h_one : ∀ a b : E₂, B.innerSupportFun a - B.innerSupportFun b ≤ M * ‖a - b‖ := fun a b ↦ by
    obtain ⟨x, hx, hxa⟩ := B.exists_mem_inner_eq_innerSupportFun a
    exact (show B.innerSupportFun a - B.innerSupportFun b ≤ ⟪x, a - b⟫ by
      rw [inner_sub_right]; linarith [B.inner_le_innerSupportFun b hx]).trans
      ((real_inner_le_norm x (a - b)).trans
        (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)))
  exact abs_sub_le_iff.mpr ⟨h_one v w, norm_sub_rev v w ▸ h_one w v⟩

private lemma continuous_suppPt {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) : Continuous (suppPt hT hne) := by
  rw [Metric.continuous_iff]; intro u ε hε
  let B := planarBallInterBody hT hne
  let Kε : Set E₂ := planarBallInter T r ∩ (Metric.ball (suppPt hT hne u) ε)ᶜ
  rcases Kε.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun u' _ ↦ ?_⟩; by_contra hge
    have hmem : suppPt hT hne u' ∈ Kε :=
      ⟨suppPt_mem hT hne u', by simpa [mem_ball] using not_lt.mp hge⟩
    rw [hK_emp] at hmem; exact hmem
  · let φ : E₂ → ℝ := fun x ↦ B.innerSupportFun (u : E₂) - ⟪x, (u : E₂)⟫
    obtain ⟨xm, hxm_mem, hxm_min⟩ :=
      ((isCompact_planarBallInter hT r).inter_right isOpen_ball.isClosed_compl).exists_isMinOn
        hK_ne (show Continuous φ from
          continuous_const.sub (continuous_id.inner (𝕜 := ℝ) continuous_const)).continuousOn
    have hφ_pos : 0 < φ xm := lt_of_le_of_ne
      (sub_nonneg.mpr (B.inner_le_innerSupportFun (u : E₂) hxm_mem.1)) fun heq ↦
        hxm_mem.2 ((eq_of_mem_ballInter_inner_eq hT hne u hxm_mem.1 (suppPt_mem hT hne u)
          (by dsimp only [φ] at heq; linarith) (inner_suppPt_eq hT hne u)) ▸ mem_ball_self hε)
    obtain ⟨M, _, hM_le⟩ := (isCompact_planarBallInter hT r).isBounded.exists_pos_norm_le
    refine ⟨φ xm / (2 * M + 1), by positivity, fun u' hu' ↦ ?_⟩
    have hdu : ‖(u' : E₂) - (u : E₂)‖ < φ xm / (2 * M + 1) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hu'
    let y := suppPt hT hne u'
    have h1 : B.innerSupportFun (u : E₂) - B.innerSupportFun (u' : E₂) ≤
        M * ‖(u' : E₂) - (u : E₂)‖ := norm_sub_rev (u : E₂) (u' : E₂) ▸
      (le_abs_self _).trans
        (abs_innerSupportFun_sub_le_of_norm_le (B := B) hM_le (u : E₂) (u' : E₂))
    have h2 : ⟪y, (u' : E₂) - (u : E₂)⟫ ≤ M * ‖(u' : E₂) - (u : E₂)‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM_le y (suppPt_mem hT hne u')) (norm_nonneg _))
    have h3 : φ y = (B.innerSupportFun (u : E₂) - B.innerSupportFun (u' : E₂)) +
        ⟪y, (u' : E₂) - (u : E₂)⟫ := by
      dsimp only [φ, y]; rw [← inner_suppPt_eq hT hne u', inner_sub_right]; ring
    have h4 : (2 * M) * ‖(u' : E₂) - (u : E₂)‖ < (2 * M + 1) * (φ xm / (2 * M + 1)) :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hdu (by positivity))
    rw [mul_div_cancel₀ _ (by positivity)] at h4; by_contra hge
    have hmin_y : φ xm ≤ φ y :=
      hxm_min ⟨suppPt_mem hT hne u', by simpa [mem_ball] using not_lt.mp hge⟩
    linarith

private def dPair (z₁ z₂ : E₂) : ℝ := dist z₁ z₂ / 2

private def ePair (z₁ z₂ : E₂) : E₂ := (dist z₁ z₂)⁻¹ • (z₂ - z₁)

private def nPair (z₁ z₂ : E₂) : E₂ := perp₂ (ePair z₁ z₂)

private def mPair (z₁ z₂ : E₂) : E₂ := (1 / 2 : ℝ) • (z₁ + z₂)

/-- The intersection point of the circles $\partial B(z_1, r)$ and $\partial B(z_2, r)$ in
$\mathbb{R}^2$ lying on the positive oriented normal side of $z_2 - z_1$. -/
def planarDiskVertex (z₁ z₂ : E₂) (r : ℝ) : E₂ :=
  mPair z₁ z₂ + Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) • nPair z₁ z₂

/-- Unfolded coordinate formula for `planarDiskVertex`. -/
theorem planarDiskVertex_def (z₁ z₂ : E₂) (r : ℝ) :
    planarDiskVertex z₁ z₂ r = (1 / 2 : ℝ) • (z₁ + z₂) +
      Real.sqrt (r ^ 2 - (dist z₁ z₂ / 2) ^ 2) •
        (-((dist z₁ z₂)⁻¹ • (z₂ - z₁)) 1 • EuclideanSpace.single 0 1 +
          ((dist z₁ z₂)⁻¹ • (z₂ - z₁)) 0 • EuclideanSpace.single 1 1) := by rfl

/-- Continuity of `r ↦ planarDiskVertex z₁ z₂ r`. -/
theorem continuousAt_planarDiskVertex (z₁ z₂ : E₂) (r₀ : ℝ) :
    ContinuousAt (planarDiskVertex z₁ z₂) r₀ :=
  (continuous_const.add ((Real.continuous_sqrt.comp
    ((continuous_pow 2).sub continuous_const)).smul continuous_const)).continuousAt

private def vertCap (z₁ z₂ : E₂) (r : ℝ) : Set S₁ :=
  {u : S₁ | Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) / r ≤ ⟪(u : E₂), nPair z₁ z₂⟫}

private lemma norm_ePair {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) : ‖ePair z₁ z₂‖ = 1 := by
  have hd : 0 < dist z₁ z₂ := dist_pos.mpr hz
  rw [ePair, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
    dist_comm z₂ z₁, inv_mul_cancel₀ hd.ne']

private lemma norm_nPair {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) : ‖nPair z₁ z₂‖ = 1 := by
  rw [nPair, norm_perp₂, norm_ePair hz]

private lemma norm_sq_comb_ePair_nPair {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) (a b : ℝ) :
    ‖a • ePair z₁ z₂ + b • nPair z₁ z₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have he := norm_ePair hz
  rw [norm_sq_ortho_unit he, nPair, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, he, norm_perp₂, he, inner_perp₂_self, inner_self_perp₂]; ring

private lemma inner_comb_ePair_nPair {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • ePair z₁ z₂ + b₁ • nPair z₁ z₂, a₂ • ePair z₁ z₂ + b₂ • nPair z₁ z₂⟫ =
      a₁ * a₂ + b₁ * b₂ := by
  have he := norm_ePair hz
  rw [nPair, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_perp₂, he, inner_perp₂_self, inner_self_perp₂]; ring

private lemma vPair_sub_left {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) (r : ℝ) :
    planarDiskVertex z₁ z₂ r - z₁ =
      dPair z₁ z₂ • ePair z₁ z₂ + Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) • nPair z₁ z₂ := by
  have hd : dist z₁ z₂ ≠ 0 := (dist_pos.mpr hz).ne'
  rw [planarDiskVertex, add_sub_right_comm, show mPair z₁ z₂ - z₁ = dPair z₁ z₂ • ePair z₁ z₂ by
    simp only [mPair, dPair, ePair, smul_smul]
    rw [show (dist z₁ z₂ / 2) * (dist z₁ z₂)⁻¹ = (1 / 2 : ℝ) by field_simp [hd]]; module]

private lemma vPair_sub_right {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) (r : ℝ) :
    planarDiskVertex z₁ z₂ r - z₂ =
      (-dPair z₁ z₂) • ePair z₁ z₂ + Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) • nPair z₁ z₂ := by
  have hd : dist z₁ z₂ ≠ 0 := (dist_pos.mpr hz).ne'
  rw [planarDiskVertex, add_sub_right_comm,
    show mPair z₁ z₂ - z₂ = (-dPair z₁ z₂) • ePair z₁ z₂ by
    simp only [mPair, dPair, ePair, smul_smul]
    rw [show -(dist z₁ z₂ / 2) * (dist z₁ z₂)⁻¹ = -(1 / 2 : ℝ) by field_simp [hd]]; module]

/-- Distance from `planarDiskVertex z₁ z₂ r` to the first center `z₁` equals `r`. -/
theorem dist_planarDiskVertex_left {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) {r : ℝ}
    (hd : dist z₁ z₂ / 2 < r) : dist (planarDiskVertex z₁ z₂ r) z₁ = r := by
  have hd' : dPair z₁ z₂ < r := hd
  have hd0 : 0 < dPair z₁ z₂ := div_pos (dist_pos.mpr hz) two_pos
  rw [dist_eq_norm]; refine sq_eq_sq₀ (norm_nonneg _) (hd0.trans hd').le |>.mp ?_
  rw [vPair_sub_left hz, norm_sq_comb_ePair_nPair hz]
  nlinarith [Real.sq_sqrt (show 0 ≤ r ^ 2 - dPair z₁ z₂ ^ 2 by nlinarith)]

/-- Distance from `planarDiskVertex z₁ z₂ r` to the second center `z₂` equals `r`. -/
theorem dist_planarDiskVertex_right {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) {r : ℝ}
    (hd : dist z₁ z₂ / 2 < r) : dist (planarDiskVertex z₁ z₂ r) z₂ = r := by
  have hd' : dPair z₁ z₂ < r := hd
  have hd0 : 0 < dPair z₁ z₂ := div_pos (dist_pos.mpr hz) two_pos
  rw [dist_eq_norm]; refine sq_eq_sq₀ (norm_nonneg _) (hd0.trans hd').le |>.mp ?_
  rw [vPair_sub_right hz, norm_sq_comb_ePair_nPair hz]
  nlinarith [Real.sq_sqrt (show 0 ≤ r ^ 2 - dPair z₁ z₂ ^ 2 by nlinarith)]

private lemma nPair_swap (z₁ z₂ : E₂) : nPair z₂ z₁ = -nPair z₁ z₂ := by
  rw [nPair, show ePair z₂ z₁ = -ePair z₁ z₂ by
    simp only [ePair, dist_comm z₂ z₁, ← smul_neg, neg_sub], perp₂_neg, ← nPair]

private lemma vPair_ne_swap {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) {r : ℝ} (hd : dPair z₁ z₂ < r) :
    planarDiskVertex z₁ z₂ r ≠ planarDiskVertex z₂ z₁ r := fun heq ↦ by
  have hd0 : 0 < dPair z₁ z₂ := div_pos (dist_pos.mpr hz) two_pos
  have hrt : 0 < Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsub : planarDiskVertex z₁ z₂ r - planarDiskVertex z₂ z₁ r = 0 := sub_eq_zero.mpr heq
  rw [planarDiskVertex, planarDiskVertex,
    show mPair z₂ z₁ = mPair z₁ z₂ by simp [mPair, add_comm],
    show dPair z₂ z₁ = dPair z₁ z₂ by simp [dPair, dist_comm], nPair_swap z₁ z₂, smul_neg,
    show mPair z₁ z₂ + Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) • nPair z₁ z₂ -
      (mPair z₁ z₂ + -(Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) • nPair z₁ z₂)) =
      (2 * Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2)) • nPair z₁ z₂ by module] at hsub
  have hn := congr_arg norm hsub
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_nPair hz, mul_one, norm_zero] at hn
  linarith

/-- Any point at distance `r` from two distinct centers `z₁, z₂` with `dist z₁ z₂ / 2 < r` is one
of the two circle-intersection points `planarDiskVertex z₁ z₂ r` or `planarDiskVertex z₂ z₁ r`. -/
theorem eq_planarDiskVertex_or_swap_of_dist_eq {z₁ z₂ x : E₂} (hz : z₁ ≠ z₂) {r : ℝ}
    (hd : dist z₁ z₂ / 2 < r) (hx₁ : dist x z₁ = r) (hx₂ : dist x z₂ = r) :
    x = planarDiskVertex z₁ z₂ r ∨ x = planarDiskVertex z₂ z₁ r := by
  have hd : dPair z₁ z₂ < r := hd
  have hd0 : 0 < dPair z₁ z₂ := div_pos (dist_pos.mpr hz) two_pos
  have hd_ne : dist z₁ z₂ ≠ 0 := (dist_pos.mpr hz).ne'
  have hm1 : x - z₁ = (x - mPair z₁ z₂) + dPair z₁ z₂ • ePair z₁ z₂ := by
    simp only [mPair, dPair, ePair, smul_smul]
    rw [show (dist z₁ z₂ / 2) * (dist z₁ z₂)⁻¹ = (1 / 2 : ℝ) by field_simp [hd_ne]]; module
  have hm2 : x - z₂ = (x - mPair z₁ z₂) - dPair z₁ z₂ • ePair z₁ z₂ := by
    simp only [mPair, dPair, ePair, smul_smul]
    rw [show (dist z₁ z₂ / 2) * (dist z₁ z₂)⁻¹ = (1 / 2 : ℝ) by field_simp [hd_ne]]; module
  have hsq1 : ‖x - z₁‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hx₁]
  have hsq2 : ‖x - z₂‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hx₂]
  have horth : ⟪x - mPair z₁ z₂, ePair z₁ z₂⟫ = 0 := by
    rw [hm1, norm_add_sq_real, real_inner_smul_right] at hsq1
    rw [hm2, norm_sub_sq_real, real_inner_smul_right] at hsq2; nlinarith
  have hdec := ortho_decomp_unit (norm_ePair hz) (x - mPair z₁ z₂)
  rw [horth, zero_smul, zero_add, ← nPair] at hdec
  set c : ℝ := ⟪x - mPair z₁ z₂, nPair z₁ z₂⟫
  have hc_sq : c ^ 2 = Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]
    rw [hm1, hdec, add_comm, norm_sq_comb_ePair_nPair hz] at hsq1; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hc | hc
  · left; calc x = mPair z₁ z₂ + (x - mPair z₁ z₂) := by abel
      _ = planarDiskVertex z₁ z₂ r := by rw [hdec, hc, planarDiskVertex]
  · right; calc x = mPair z₁ z₂ + (x - mPair z₁ z₂) := by abel
      _ = planarDiskVertex z₂ z₁ r := by
        rw [hdec, hc, planarDiskVertex, show mPair z₂ z₁ = mPair z₁ z₂ by simp [mPair, add_comm],
          show dPair z₂ z₁ = dPair z₁ z₂ by simp [dPair, dist_comm], nPair_swap z₂ z₁]; module

private lemma exists_cone_of_mem_vertCap {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) {r : ℝ}
    (hd : dPair z₁ z₂ < r) {u : S₁} (hu : u ∈ vertCap z₁ z₂ r) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ b : ℝ, 0 ≤ b ∧
      (u : E₂) = a • (r⁻¹ • (planarDiskVertex z₁ z₂ r - z₁)) +
        b • (r⁻¹ • (planarDiskVertex z₁ z₂ r - z₂)) := by
  let d := dPair z₁ z₂; have hd0 : 0 < d := div_pos (dist_pos.mpr hz) two_pos
  have hr0 : 0 < r := hd0.trans hd; let h := Real.sqrt (r ^ 2 - d ^ 2)
  have hh0 : 0 < h := Real.sqrt_pos.mpr (by nlinarith)
  have hh_sq : h ^ 2 = r ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  have he : ‖ePair z₁ z₂‖ = 1 := norm_ePair hz
  let x : ℝ := ⟪(u : E₂), nPair z₁ z₂⟫; let y : ℝ := ⟪(u : E₂), ePair z₁ z₂⟫
  have hxy_sq : y ^ 2 + x ^ 2 = 1 := by
    have hn1 := norm_sq_ortho_unit he (u : E₂)
    rw [norm_eq_of_mem_sphere u, one_pow, ← nPair] at hn1; exact hn1.symm
  have habs : |h * y| ≤ d * x := by
    have hx_le : h ≤ x * r := (div_le_iff₀ hr0).mp hu
    have hx0 : 0 ≤ x := le_trans (by positivity) hu
    have hsq := Real.sqrt_le_sqrt (show (h * y) ^ 2 ≤ (d * x) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hsq
  rw [abs_le] at habs
  let a : ℝ := r * (d * x + h * y) / (2 * h * d); let b : ℝ := r * (d * x - h * y) / (2 * h * d)
  refine ⟨a, div_nonneg (mul_nonneg hr0.le (by linarith)) (by positivity),
    b, div_nonneg (mul_nonneg hr0.le (by linarith)) (by positivity), ?_⟩
  have ha_sub : (a - b) * (r⁻¹ * d) = y := by
    dsimp only [a, b]; field_simp [hr0.ne', hh0.ne', hd0.ne']; ring
  have ha_add : (a + b) * (r⁻¹ * h) = x := by
    dsimp only [a, b]; field_simp [hr0.ne', hh0.ne', hd0.ne']; ring
  rw [ortho_decomp_unit he (u : E₂), vPair_sub_left hz, vPair_sub_right hz]
  change y • ePair z₁ z₂ + x • nPair z₁ z₂ =
    a • (r⁻¹ • (d • ePair z₁ z₂ + h • nPair z₁ z₂)) +
      b • (r⁻¹ • ((-d) • ePair z₁ z₂ + h • nPair z₁ z₂))
  rw [← ha_sub, ← ha_add]; module

private lemma lt_inner_nPair_of_mem_vertCap_of_ne {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) {r : ℝ}
    (hd : dPair z₁ z₂ < r) {u : S₁} (hu : u ∈ vertCap z₁ z₂ r)
    (hne₁ : (u : E₂) ≠ r⁻¹ • (planarDiskVertex z₁ z₂ r - z₁))
    (hne₂ : (u : E₂) ≠ r⁻¹ • (planarDiskVertex z₁ z₂ r - z₂)) :
    Real.sqrt (r ^ 2 - dPair z₁ z₂ ^ 2) / r < ⟪(u : E₂), nPair z₁ z₂⟫ := by
  let d := dPair z₁ z₂; have hd0 : 0 < d := div_pos (dist_pos.mpr hz) two_pos
  have hr0 : 0 < r := hd0.trans hd; let h := Real.sqrt (r ^ 2 - d ^ 2)
  have hh_sq : h ^ 2 = r ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  have he : ‖ePair z₁ z₂‖ = 1 := norm_ePair hz
  let x : ℝ := ⟪(u : E₂), nPair z₁ z₂⟫; let y : ℝ := ⟪(u : E₂), ePair z₁ z₂⟫
  refine lt_of_le_of_ne hu fun hx_eq ↦ ?_; have hx_val : x = h / r := hx_eq.symm
  have hxy_sq : y ^ 2 + x ^ 2 = 1 := by
    have hn1 := norm_sq_ortho_unit he (u : E₂)
    rw [norm_eq_of_mem_sphere u, one_pow, ← nPair] at hn1; exact hn1.symm
  have hy_sq : y ^ 2 = (d / r) ^ 2 := by
    rw [hx_val] at hxy_sq; field_simp [hr0.ne'] at hxy_sq ⊢; linarith
  have hdec : (u : E₂) = y • ePair z₁ z₂ + x • nPair z₁ z₂ := ortho_decomp_unit he (u : E₂)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_val | hy_val
  · apply hne₁; rw [hdec, hy_val, hx_val, vPair_sub_left hz]
    change (d / r) • ePair z₁ z₂ + (h / r) • nPair z₁ z₂ =
      r⁻¹ • (d • ePair z₁ z₂ + h • nPair z₁ z₂)
    rw [div_eq_inv_mul, div_eq_inv_mul]; module
  · apply hne₂; rw [hdec, hy_val, hx_val, vPair_sub_right hz]
    change -(d / r) • ePair z₁ z₂ + (h / r) • nPair z₁ z₂ =
      r⁻¹ • ((-d) • ePair z₁ z₂ + h • nPair z₁ z₂)
    rw [div_eq_inv_mul, div_eq_inv_mul]; module

private lemma suppPt_eq_vPair_of_mem_vertCap {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) {z₁ z₂ : E₂} (hz₁ : z₁ ∈ T) (hz₂ : z₂ ∈ T)
    (hz : z₁ ≠ z₂)
    (hd : dPair z₁ z₂ < r) (hv : planarDiskVertex z₁ z₂ r ∈ planarBallInter T r) {u : S₁}
    (hu : u ∈ vertCap z₁ z₂ r) : suppPt hT hne u = planarDiskVertex z₁ z₂ r := by
  have hr0 : 0 < r := (div_pos (dist_pos.mpr hz) two_pos).trans hd
  obtain ⟨a, ha0, b, hb0, hu_eq⟩ := exists_cone_of_mem_vertCap hz hd hu
  refine suppPt_eq_of_forall_inner_le hT hne u hv fun y hy ↦ ?_
  let v := planarDiskVertex z₁ z₂ r
  have hy_sub : ∀ z ∈ T, dist v z = r → ⟪y - v, r⁻¹ • (v - z)⟫ ≤ 0 := fun z hzT hvz ↦ by
    let w := r⁻¹ • (v - z)
    have hwn : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), ← dist_eq_norm, hvz,
        inv_mul_cancel₀ hr0.ne']
    rw [show y - v = (y - z) - r • w by
        simp only [w, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hwn, one_pow, mul_one]
    have h2 := real_inner_le_norm (y - z) w
    have h3 : ‖y - z‖ ≤ r := dist_eq_norm y z ▸ mem_planarBallInter.mp hy z hzT
    rw [hwn, mul_one] at h2; linarith
  have hdiff : ⟪y - v, (u : E₂)⟫ ≤ 0 := by
    rw [hu_eq, inner_add_right]
    linarith [
      mul_nonpos_of_nonneg_of_nonpos ha0 (hy_sub z₁ hz₁ (dist_planarDiskVertex_left hz hd)),
      mul_nonpos_of_nonneg_of_nonpos hb0 (hy_sub z₂ hz₂ (dist_planarDiskVertex_right hz hd)),
      real_inner_smul_right (x := y - v) (y := r⁻¹ • (v - z₁)) (r := a),
      real_inner_smul_right (x := y - v) (y := r⁻¹ • (v - z₂)) (r := b)]
  rw [inner_sub_left] at hdiff; linarith

private lemma mem_vertCap_of_suppPt_eq_vPair {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hne : (planarBallInter T r).Nonempty) {z₁ z₂ : E₂} (_hz₁ : z₁ ∈ T) (_hz₂ : z₂ ∈ T)
    (hz : z₁ ≠ z₂)
    (hd : dPair z₁ z₂ < r)
    (hstrict : ∀ w ∈ T, w ≠ z₁ → w ≠ z₂ → dist (planarDiskVertex z₁ z₂ r) w < r)
    {u : S₁} (hsupp : suppPt hT hne u = planarDiskVertex z₁ z₂ r) : u ∈ vertCap z₁ z₂ r := by
  let d := dPair z₁ z₂; have hd0 : 0 < d := div_pos (dist_pos.mpr hz) two_pos
  have hr0 : 0 < r := hd0.trans hd; let h := Real.sqrt (r ^ 2 - d ^ 2)
  have hh0 : 0 < h := Real.sqrt_pos.mpr (by nlinarith)
  have hh_sq : h ^ 2 = r ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  let v := planarDiskVertex z₁ z₂ r; let x := ⟪(u : E₂), nPair z₁ z₂⟫
  let y := ⟪(u : E₂), ePair z₁ z₂⟫
  have h_ray : ∀ ξ : E₂, ⟪v - z₁, ξ⟫ < 0 → ⟪v - z₂, ξ⟫ < 0 → ⟪ξ, (u : E₂)⟫ ≤ 0 :=
    fun ξ hξ₁ hξ₂ ↦ by
      have h_on_sphere : ∀ z : E₂, dist v z = r → ⟪v - z, ξ⟫ < 0 →
          ∀ᶠ ε in nhds (0 : ℝ), 0 < ε → dist (v + ε • ξ) z ≤ r := fun z hvz hξz ↦
        (ContinuousAt.eventually_lt (f := fun ε : ℝ ↦ 2 * ⟪v - z, ξ⟫ + ε * ‖ξ‖ ^ 2)
          (g := fun _ ↦ (0 : ℝ))
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) continuousAt_const
          (by simpa using mul_neg_of_pos_of_neg two_pos hξz)).mono fun ε hlt hε0 ↦ by
          have hsq : ‖(v - z) + ε • ξ‖ ^ 2 ≤ r ^ 2 := by
            rw [norm_add_sq_real, ← dist_eq_norm, hvz, real_inner_smul_right, norm_smul,
              Real.norm_of_nonneg hε0.le, mul_pow]; nlinarith [mul_neg_of_pos_of_neg hε0 hlt]
          rw [dist_eq_norm, show v + ε • ξ - z = (v - z) + ε • ξ by abel]
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr0.le] at hrt
      obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp
        ((Filter.eventually_all_finset T).mpr fun w hw ↦ by
          by_cases hw1 : w = z₁
          · exact hw1 ▸ h_on_sphere z₁ (dist_planarDiskVertex_left hz hd) hξ₁
          · by_cases hw2 : w = z₂
            · exact hw2 ▸ h_on_sphere z₂ (dist_planarDiskVertex_right hz hd) hξ₂
            · exact (ContinuousAt.eventually_lt (f := fun ε : ℝ ↦ dist (v + ε • ξ) w)
                (g := fun _ ↦ r)
                ((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).dist
                  continuousAt_const) continuousAt_const
                (by simpa using hstrict w hw hw1 hw2)).mono fun _ hlt _ ↦ hlt.le)
      have hmem : v + (δ / 2) • ξ ∈ planarBallInter T r := mem_planarBallInter.mpr fun w hw ↦
        hP (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith) w hw (half_pos hδ)
      have hle := (planarBallInterBody hT hne).inner_le_innerSupportFun (u : E₂) hmem
      rw [← inner_suppPt_eq hT hne u, hsupp, inner_add_left, real_inner_smul_left] at hle
      exact nonpos_of_mul_nonpos_right (by linarith) (half_pos hδ)
  have h_sgn : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → sgn * h * y ≤ d * x := fun sgn hsgn ↦ by
    by_contra! hgt; let δ := (sgn * h * y - d * x) / (2 * (|x| + 1))
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    let ξ : E₂ := (sgn * h) • ePair z₁ z₂ + (-(d + δ)) • nPair z₁ z₂
    have hξ₁ : ⟪v - z₁, ξ⟫ < 0 := by
      rw [vPair_sub_left hz, inner_comb_ePair_nPair hz]
      rcases hsgn with rfl | rfl <;> nlinarith [mul_pos hd0 hh0, mul_pos hh0 hδ]
    have hξ₂ : ⟪v - z₂, ξ⟫ < 0 := by
      rw [vPair_sub_right hz, inner_comb_ePair_nPair hz]
      rcases hsgn with rfl | rfl <;> nlinarith [mul_pos hd0 hh0, mul_pos hh0 hδ]
    have hle := h_ray ξ hξ₁ hξ₂
    rw [show ⟪ξ, (u : E₂)⟫ = sgn * h * y - (d + δ) * x by
      simp only [ξ, inner_add_left, real_inner_smul_left]
      rw [real_inner_comm (u : E₂) (ePair z₁ z₂), real_inner_comm (u : E₂) (nPair z₁ z₂)]
      ring] at hle
    have h1 : δ * (2 * (|x| + 1)) = sgn * h * y - d * x := div_mul_cancel₀ _ (by positivity)
    nlinarith [abs_nonneg x, hδ, le_abs_self x, neg_abs_le x]
  have hb1 := h_sgn 1 (Or.inl rfl); have hb2 := h_sgn (-1) (Or.inr rfl)
  have hxy_sq : y ^ 2 + x ^ 2 = 1 := by
    have hn1 := norm_sq_ortho_unit (norm_ePair hz) (u : E₂)
    rw [norm_eq_of_mem_sphere u, one_pow, ← nPair] at hn1; exact hn1.symm
  have hrt := Real.sqrt_le_sqrt (show h ^ 2 ≤ (x * r) ^ 2 by nlinarith [hh_sq])
  rw [Real.sqrt_sq hh0.le, Real.sqrt_sq (by nlinarith)] at hrt; exact (div_le_iff₀ hr0).mpr hrt

private lemma vertCap_measureReal_eq {z₁ z₂ : E₂} (hz : z₁ ≠ z₂) {r : ℝ} (hd : dPair z₁ z₂ < r) :
    (volume : Measure E₂).toSphere.real (vertCap z₁ z₂ r) =
      2 * Real.arcsin (dPair z₁ z₂ / r) := by
  let d := dPair z₁ z₂; have hd0 : 0 < d := div_pos (dist_pos.mpr hz) two_pos
  have hr0 : 0 < r := hd0.trans hd; let α := Real.arcsin (d / r)
  have hα0 : 0 ≤ α := (Real.arcsin_pos.mpr (div_pos hd0 hr0)).le
  have hα_lt : α < Real.pi :=
    (Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hr0).mpr hd)).trans (by linarith [Real.pi_pos])
  have hcos : Real.cos α = Real.sqrt (r ^ 2 - d ^ 2) / r := by
    rw [Real.cos_arcsin, show 1 - (d / r) ^ 2 = (r ^ 2 - d ^ 2) / r ^ 2 by field_simp [hr0.ne'],
      Real.sqrt_div (by nlinarith), Real.sqrt_sq hr0.le]
  let n₀ : S₁ := ⟨nPair z₁ z₂, mem_sphere_zero_iff_norm.mpr (norm_nPair hz)⟩
  rw [show vertCap z₁ z₂ r = {u : S₁ | Real.cos α ≤ ⟪(u : E₂), (n₀ : E₂)⟫} by
    ext u; simp [vertCap, d, hcos, n₀], toSphere_real_cap_eq n₀ hα0 hα_lt]

private lemma dist_lt_of_mem_interior_ballInter {T : Finset E₂} {r : ℝ} {p₀ : E₂}
    (hp₀ : p₀ ∈ interior (planarBallInter T r)) {z : E₂} (hz : z ∈ T) : dist p₀ z < r := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  let u : E₂ := if p₀ = z then e₀Vec else (dist p₀ z)⁻¹ • (p₀ - z)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; split_ifs with hpz
    · simp [e₀Vec]
    · have hd : 0 < dist p₀ z := dist_pos.mpr hpz
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
        inv_mul_cancel₀ hd.ne']
  have hle := mem_planarBallInter.mp (hball (show p₀ + (ε / 2 : ℝ) • u ∈ ball p₀ ε by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hu, mul_one]; linarith)) z hz
  have h_eq : p₀ + (ε / 2 : ℝ) • u - z = (dist p₀ z + ε / 2) • u := by
    rw [add_smul]; dsimp only [u]; split_ifs with hpz
    · subst hpz; simp
    · simp only [smul_smul, mul_inv_cancel₀ (dist_pos.mpr hpz).ne', one_smul]; abel
  rw [dist_eq_norm, h_eq, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one] at hle
  linarith

/-- If `planarBallInter T r` has nonempty interior, any two centers in `T` have half-distance
strictly less than `r`. -/
theorem half_dist_lt_of_nonempty_interior_planarBallInter {T : Finset E₂} {r : ℝ}
    (hint : (interior (planarBallInter T r)).Nonempty)
    {z₁ z₂ : E₂} (hz₁ : z₁ ∈ T) (hz₂ : z₂ ∈ T) : dist z₁ z₂ / 2 < r := by
  obtain ⟨p₀, hp₀⟩ := hint; have htri := dist_comm z₁ p₀ ▸ dist_triangle z₁ p₀ z₂
  linarith [dist_lt_of_mem_interior_ballInter hp₀ hz₁, dist_lt_of_mem_interior_ballInter hp₀ hz₂]

private lemma hasDerivAt_inner_const_uPerp (c : E₂) (θ : ℝ) :
    HasDerivAt (fun s ↦ ⟪c, uPerp s⟫) (-⟪c, uVec θ⟫) θ := by
  rw [show (fun s ↦ ⟪c, uPerp s⟫) = fun s ↦ c 0 * (-Real.sin s) + c 1 * Real.cos s by
    ext s; rw [inner_eq_finTwo]; simp [uPerp, e₀Vec, e₁Vec]]
  refine (((Real.hasDerivAt_sin θ).neg.const_mul (c 0)).add
    ((Real.hasDerivAt_cos θ).const_mul (c 1))).congr_deriv ?_
  rw [inner_eq_finTwo, uVec_apply_zero, uVec_apply_one]; ring

/-- Predicate asserting that no point of `planarBallInter T r` lies simultaneously on three
distinct boundary circles $\partial B(z_i, r)$ with $z_1, z_2, z_3 \in T$. -/
def PlanarNoThreeCircles (T : Finset E₂) (r : ℝ) : Prop :=
  ∀ z₁ ∈ T, ∀ z₂ ∈ T, ∀ z₃ ∈ T, z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
    ∀ x ∈ planarBallInter T r, ¬ (dist x z₁ = r ∧ dist x z₂ = r ∧ dist x z₃ = r)

/-- Unfolded definition of `PlanarNoThreeCircles`. -/
theorem planarNoThreeCircles_def (T : Finset E₂) (r : ℝ) :
    PlanarNoThreeCircles T r =
      (∀ z₁ ∈ T, ∀ z₂ ∈ T, ∀ z₃ ∈ T, z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
        ∀ x ∈ planarBallInter T r, ¬ (dist x z₁ = r ∧ dist x z₂ = r ∧ dist x z₃ = r)) := by rfl

/-- Characterization of `PlanarNoThreeCircles`. -/
@[simp, grind =]
theorem planarNoThreeCircles_iff {T : Finset E₂} {r : ℝ} :
    PlanarNoThreeCircles T r ↔
      ∀ z₁ ∈ T, ∀ z₂ ∈ T, ∀ z₃ ∈ T, z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
        ∀ x ∈ planarBallInter T r, ¬ (dist x z₁ = r ∧ dist x z₂ = r ∧ dist x z₃ = r) := by rfl

/-- **Planar Cauchy Perimeter of Finite Disk Intersections**: when `planarBallInter T r` has
nonempty interior and satisfies `PlanarNoThreeCircles T r`, its planar Cauchy perimeter equals
$r(2\pi - \sum_{p \in V} 2\arcsin(\|p_1 - p_2\| / (2r)))$ over the active ordered center pairs
`V`. -/
theorem planarCauchyPerimeter_planarBallInter_eq {T : Finset E₂} (hT : T.Nonempty) {r : ℝ}
    (hint : (interior (planarBallInter T r)).Nonempty) (hno3 : PlanarNoThreeCircles T r)
    {V : Finset (E₂ × E₂)}
    (hV : ∀ p, p ∈ V ↔ p ∈ T.offDiag ∧ planarDiskVertex p.1 p.2 r ∈ planarBallInter T r) :
    (planarBallInterBody hT (hint.mono interior_subset)).planarCauchyPerimeter =
      r * (2 * Real.pi - ∑ p ∈ V, 2 * Real.arcsin ((dist p.1 p.2 / 2) / r)) := by
  let hne : (planarBallInter T r).Nonempty := hint.mono interior_subset
  let B := planarBallInterBody hT hne; have ⟨z₀, hz₀⟩ := hT
  have hr0 : 0 < r := by
    simpa using half_dist_lt_of_nonempty_interior_planarBallInter hint hz₀ hz₀
  have hV_prop : ∀ p ∈ V, p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ dPair p.1 p.2 < r ∧
      planarDiskVertex p.1 p.2 r ∈ planarBallInter T r ∧
      ∀ w ∈ T, w ≠ p.1 → w ≠ p.2 → dist (planarDiskVertex p.1 p.2 r) w < r := fun p hp ↦ by
    obtain ⟨hoff, hv⟩ := (hV p).mp hp; obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hoff
    have hd := half_dist_lt_of_nonempty_interior_planarBallInter hint h1 h2
    refine ⟨h1, h2, h12, hd, hv, fun w hw hw1 hw2 ↦
      lt_of_le_of_ne (mem_planarBallInter.mp hv w hw)
      fun heq ↦ hno3 p.1 h1 p.2 h2 w hw h12 hw1.symm hw2.symm _ hv
        ⟨dist_planarDiskVertex_left h12 hd, dist_planarDiskVertex_right h12 hd, heq⟩⟩
  have hdisj : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (vertCap p.1 p.2 r) (vertCap q.1 q.2 r) :=
    fun p hp q hq hpq ↦ Set.disjoint_left.mpr fun u hup huq ↦ by
      obtain ⟨hp1, hp2, hp12, hdp, hvp, hsp⟩ := hV_prop p hp
      obtain ⟨hq1, hq2, hq12, hdq, hvq, -⟩ := hV_prop q hq
      have hv_eq : planarDiskVertex p.1 p.2 r = planarDiskVertex q.1 q.2 r :=
        (suppPt_eq_vPair_of_mem_vertCap hT hne hp1 hp2 hp12 hdp hvp hup).symm.trans
          (suppPt_eq_vPair_of_mem_vertCap hT hne hq1 hq2 hq12 hdq hvq huq)
      have hq1_eq : q.1 = p.1 ∨ q.1 = p.2 := by
        by_contra! h; exact (hsp q.1 hq1 h.1 h.2).ne (hv_eq ▸ dist_planarDiskVertex_left hq12 hdq)
      have hq2_eq : q.2 = p.1 ∨ q.2 = p.2 := by
        by_contra! h
        exact (hsp q.2 hq2 h.1 h.2).ne (hv_eq ▸ dist_planarDiskVertex_right hq12 hdq)
      rcases hq1_eq with h1 | h1 <;> rcases hq2_eq with h2 | h2
      · exact hq12 (h1.trans h2.symm)
      · exact hpq (Prod.ext h1 h2).symm
      · rw [h1, h2] at hv_eq; exact vPair_ne_swap hp12 hdp hv_eq
      · exact hq12 (h1.trans h2.symm)
  let indSum : S₁ → ℝ := fun u ↦ ∑ p ∈ V, (vertCap p.1 p.2 r).indicator (fun _ ↦ (1 : ℝ)) u
  let g₁ : S₁ → ℝ := fun u ↦ r * (1 - indSum u)
  let g₂ : S₁ → ℝ := fun u ↦ B.innerSupportFun (u : E₂)
  let F : ℝ → ℝ := fun θ ↦ ⟪suppPt hT hne (uSphere θ), uPerp θ⟫
  let F' : ℝ → ℝ := fun θ ↦ g₁ (uSphere θ) - g₂ (uSphere θ)
  let S_bad : Set ℝ := ⋃ p ∈ (V : Set (E₂ × E₂)),
    ({θ ∈ Ioo 0 (2 * Real.pi) | uVec θ = r⁻¹ • (planarDiskVertex p.1 p.2 r - p.1)} ∪
     {θ ∈ Ioo 0 (2 * Real.pi) | uVec θ = r⁻¹ • (planarDiskVertex p.1 p.2 r - p.2)})
  have h_sub_cnt : ∀ w : E₂, {θ ∈ Ioo 0 (2 * Real.pi) | uVec θ = w}.Countable := fun w ↦
    (show {θ ∈ Ioo 0 (2 * Real.pi) | uVec θ = w}.Subsingleton from
      fun _ h1 _ h2 ↦ uVec_injOn_Ioo h1.1 h2.1 (h1.2.trans h2.2.symm)).countable
  have hS_cnt : S_bad.Countable :=
    V.countable_toSet.biUnion fun _ _ ↦ (h_sub_cnt _).union (h_sub_cnt _)
  have hF_cont : Continuous F :=
    continuous_inner.comp (((continuous_suppPt hT hne).comp continuous_uSphere).prodMk
      continuous_uPerp)
  have hF_deriv : ∀ θ₀ ∈ Ioo 0 (2 * Real.pi) \ S_bad, HasDerivAt F (F' θ₀) θ₀ := by
    rintro θ₀ ⟨hθ₀_mem, hθ₀_not⟩; classical
    let u₀ := uSphere θ₀; let x₀ := suppPt hT hne u₀
    obtain ⟨z₁, hz₁, hx₀₁⟩ := exists_dist_eq_of_inner_eq_innerSupportFun hT hne u₀
      (suppPt_mem hT hne u₀) (inner_suppPt_eq hT hne u₀)
    by_cases h2 : ∃ z₂ ∈ T, z₂ ≠ z₁ ∧ dist x₀ z₂ = r
    · obtain ⟨z₂, hz₂, hz₂₁, hx₀₂⟩ := h2
      have hd12 := half_dist_lt_of_nonempty_interior_planarBallInter hint hz₁ hz₂
      have hp_ex : ∃ p ∈ V, x₀ = planarDiskVertex p.1 p.2 r := by
        rcases eq_planarDiskVertex_or_swap_of_dist_eq hz₂₁.symm hd12 hx₀₁ hx₀₂ with hx | hx
        · exact ⟨(z₁, z₂), (hV _).mpr ⟨Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hz₂₁.symm⟩,
            hx ▸ suppPt_mem hT hne u₀⟩, hx⟩
        · exact ⟨(z₂, z₁), (hV _).mpr ⟨Finset.mem_offDiag.mpr ⟨hz₂, hz₁, hz₂₁⟩,
            hx ▸ suppPt_mem hT hne u₀⟩, hx⟩
      obtain ⟨p, hpV, hx₀_eq⟩ := hp_ex
      obtain ⟨hp1, hp2, hp12, hdp, hvp, hsp⟩ := hV_prop p hpV
      have hu₀_cap : u₀ ∈ vertCap p.1 p.2 r :=
        mem_vertCap_of_suppPt_eq_vPair hT hne hp1 hp2 hp12 hdp hsp hx₀_eq
      have hlt : Real.sqrt (r ^ 2 - dPair p.1 p.2 ^ 2) / r < ⟪uVec θ₀, nPair p.1 p.2⟫ :=
        lt_inner_nPair_of_mem_vertCap_of_ne hp12 hdp hu₀_cap
          (fun h ↦ hθ₀_not (mem_biUnion hpV (Or.inl ⟨hθ₀_mem, h⟩)))
          (fun h ↦ hθ₀_not (mem_biUnion hpV (Or.inr ⟨hθ₀_mem, h⟩)))
      have hev_F : F =ᶠ[nhds θ₀] fun θ ↦ ⟪planarDiskVertex p.1 p.2 r, uPerp θ⟫ :=
        ((ContinuousAt.eventually_lt (f := fun _ ↦ Real.sqrt (r ^ 2 - dPair p.1 p.2 ^ 2) / r)
          (g := fun θ ↦ ⟪uVec θ, nPair p.1 p.2⟫) continuousAt_const
          (continuous_uVec.inner (𝕜 := ℝ) continuous_const).continuousAt hlt).mono
            fun _ h ↦ h.le).mono fun θ hθ ↦ by
          dsimp only [F]; rw [suppPt_eq_vPair_of_mem_vertCap hT hne hp1 hp2 hp12 hdp hvp hθ]
      have hind_eq : indSum u₀ = 1 := by
        dsimp only [indSum]
        rw [Finset.sum_eq_single p (fun q hq hqp ↦ indicator_of_notMem
          (Set.disjoint_left.mp (hdisj p hpV q hq hqp.symm) hu₀_cap) _)
          (fun hnp ↦ absurd hpV hnp), indicator_of_mem hu₀_cap]
      refine ((hasDerivAt_inner_const_uPerp (planarDiskVertex p.1 p.2 r) θ₀).congr_of_eventuallyEq
        hev_F).congr_deriv ?_
      have hx₀_inn : ⟪planarDiskVertex p.1 p.2 r, uVec θ₀⟫ =
          B.innerSupportFun (uSphere θ₀ : E₂) := by
        rw [← hx₀_eq]; exact inner_suppPt_eq hT hne u₀
      dsimp only [F', g₁, g₂]; rw [show uSphere θ₀ = u₀ from rfl, hind_eq, hx₀_inn]; ring
    · push Not at h2
      have hstrict₁ : ∀ w ∈ T, w ≠ z₁ → dist x₀ w < r := fun w hw hwz ↦
        lt_of_le_of_ne (mem_planarBallInter.mp (suppPt_mem hT hne u₀) w hw) (h2 w hw hwz)
      let y₀ : E₂ := z₁ + r • uVec θ₀
      have hx₀_eq : x₀ = y₀ := by
        have hy₀z₁ : dist y₀ z₁ ≤ r := by
          rw [dist_eq_norm, add_sub_cancel_left z₁ (r • uVec θ₀), norm_smul,
            Real.norm_of_nonneg hr0.le, norm_uVec, mul_one]
        have hseg_cont : ∀ w : E₂, Continuous fun ε : ℝ ↦ dist ((1 - ε) • x₀ + ε • y₀) w :=
          fun w ↦ ((((continuous_const (y := (1 : ℝ))).sub continuous_id).smul
            (continuous_const (y := x₀))).add
            (continuous_id.smul (continuous_const (y := y₀)))).dist (continuous_const (y := w))
        obtain ⟨δ, hδ, hseg⟩ := Metric.eventually_nhds_iff.mp
          ((Filter.eventually_all_finset (T.erase z₁)).mpr fun w hw ↦
            ContinuousAt.eventually_lt (hseg_cont w).continuousAt continuousAt_const
              (by change dist ((1 - (0 : ℝ)) • x₀ + (0 : ℝ) • y₀) w < r
                  rw [sub_zero, one_smul, zero_smul, add_zero]
                  exact hstrict₁ w (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1))
        let ε := min (δ / 2) (1 / 2)
        have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
        have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
        have hmem : (1 - ε) • x₀ + ε • y₀ ∈ planarBallInter T r :=
          mem_planarBallInter.mpr fun w hw ↦ by
          by_cases hw1 : w = z₁
          · exact hw1 ▸ convex_closedBall z₁ r (mem_closedBall.mpr hx₀₁.le)
              (mem_closedBall.mpr hy₀z₁) (by linarith) hε0.le (by ring)
          · exact (hseg (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
                            linarith [min_le_left (δ / 2) (1 / 2)])
              w (Finset.mem_erase.mpr ⟨hw1, hw⟩)).le
        have hle := B.inner_le_innerSupportFun (u₀ : E₂) hmem
        rw [(inner_suppPt_eq hT hne u₀).symm, show (u₀ : E₂) = uVec θ₀ from rfl, inner_add_left,
          real_inner_smul_left, real_inner_smul_left] at hle
        have hyx : ⟪y₀ - x₀, uVec θ₀⟫ ≤ 0 := nonpos_of_mul_nonpos_right
          (by rw [inner_sub_left]; linarith : ε * ⟪y₀ - x₀, uVec θ₀⟫ ≤ 0) hε0
        have hr_le : r ≤ ⟪x₀ - z₁, uVec θ₀⟫ := by
          have : ⟪y₀ - x₀, uVec θ₀⟫ = r - ⟪x₀ - z₁, uVec θ₀⟫ := by
            rw [show y₀ - x₀ = r • uVec θ₀ - (x₀ - z₁) by dsimp only [y₀]; abel, inner_sub_left,
              real_inner_smul_left, real_inner_self_eq_norm_sq, norm_uVec, one_pow, mul_one]
          linarith
        have hsq0 : ‖(x₀ - z₁) - r • uVec θ₀‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, ← dist_eq_norm, hx₀₁, real_inner_smul_right, norm_smul,
            Real.norm_of_nonneg hr0.le, norm_uVec, mul_one]; nlinarith
        have h0 := norm_eq_zero.mp (by nlinarith [norm_nonneg ((x₀ - z₁) - r • uVec θ₀)])
        calc x₀ = z₁ + (r • uVec θ₀ + ((x₀ - z₁) - r • uVec θ₀)) := by abel
          _ = y₀ := by rw [h0, add_zero]
      have hev_mem : ∀ᶠ θ in nhds θ₀, z₁ + r • uVec θ ∈ planarBallInter T r :=
        ((Filter.eventually_all_finset (T.erase z₁)).mpr fun w hw ↦
          ContinuousAt.eventually_lt (f := fun θ : ℝ ↦ dist (z₁ + r • uVec θ) w) (g := fun _ ↦ r)
            (((continuous_const (y := z₁)).add (continuous_uVec.const_smul r)).dist
              (continuous_const (y := w))).continuousAt continuousAt_const
            (by change dist y₀ w < r; rw [← hx₀_eq]
                exact hstrict₁ w (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1)).mono
          fun θ hθ ↦ mem_planarBallInter.mpr fun w hw ↦ by
            by_cases hw1 : w = z₁
            · rw [hw1, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le,
                norm_uVec, mul_one]
            · exact (hθ w (Finset.mem_erase.mpr ⟨hw1, hw⟩)).le
      have hev_F : F =ᶠ[nhds θ₀] fun θ ↦ ⟪z₁, uPerp θ⟫ := hev_mem.mono fun θ hθ ↦ by
        have hsupp_θ : suppPt hT hne (uSphere θ) = z₁ + r • uVec θ :=
          suppPt_eq_of_forall_inner_le hT hne (uSphere θ) hθ fun q hq ↦ by
            have hqz : ‖q - z₁‖ ≤ r := dist_eq_norm q z₁ ▸ mem_planarBallInter.mp hq z₁ hz₁
            have hcs := real_inner_le_norm (q - z₁) (uVec θ); rw [norm_uVec, mul_one] at hcs
            dsimp only [uSphere]
            rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_uVec]
            linarith [inner_sub_left (𝕜 := ℝ) q z₁ (uVec θ)]
        dsimp only [F]; rw [hsupp_θ, inner_add_left, real_inner_smul_left,
          show ⟪uVec θ, uPerp θ⟫ =
          0 by rw [inner_eq_finTwo]; simp [uVec, uPerp, e₀Vec, e₁Vec]; ring, mul_zero, add_zero]
      have hind_eq : indSum u₀ = 0 := Finset.sum_eq_zero fun p hpV ↦ indicator_of_notMem
        (fun hcap ↦ by
          obtain ⟨hp1, hp2, hp12, hdp, hvp, -⟩ := hV_prop p hpV
          have hxeq : x₀ = planarDiskVertex p.1 p.2 r :=
            suppPt_eq_vPair_of_mem_vertCap hT hne hp1 hp2 hp12 hdp hvp hcap
          by_cases hpz1 : p.1 = z₁
          · exact (hstrict₁ p.2 hp2 (hpz1 ▸ hp12.symm)).ne
              (hxeq ▸ dist_planarDiskVertex_right hp12 hdp)
          · exact (hstrict₁ p.1 hp1 hpz1).ne (hxeq ▸ dist_planarDiskVertex_left hp12 hdp)) _
      refine ((hasDerivAt_inner_const_uPerp z₁ θ₀).congr_of_eventuallyEq hev_F).congr_deriv ?_
      have hx₀_inn : B.innerSupportFun (uVec θ₀) = ⟪z₁, uVec θ₀⟫ + r := by
        change (planarBallInterBody hT hne).innerSupportFun (u₀ : E₂) = _
        rw [← inner_suppPt_eq hT hne u₀]; change ⟪x₀, uVec θ₀⟫ = _; rw [hx₀_eq, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_uVec]; ring
      dsimp only [F', g₁, g₂]
      rw [show uSphere θ₀ = u₀ from rfl, hind_eq, show (u₀ : E₂) = uVec θ₀ from rfl, hx₀_inn]
      ring
  have hcap_meas : ∀ p : E₂ × E₂, MeasurableSet (vertCap p.1 p.2 r) := fun _ ↦
    isClosed_le continuous_const
      (continuous_inner.comp (continuous_subtypeVal.prodMk continuous_const)) |>.measurableSet
  have hg₁_meas : Measurable g₁ := measurable_const.mul (measurable_const.sub
    (Finset.measurable_sum V fun p _ ↦ measurable_const.indicator (hcap_meas p)))
  have hg₁_bdd : ∀ u : S₁, |g₁ u| ≤ r * (1 + V.card) := fun u ↦ by
    have hsum_nn : 0 ≤ indSum u := Finset.sum_nonneg fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
    have hsum_le : indSum u ≤ V.card := by
      simpa using Finset.sum_le_sum fun p (_ : p ∈ V) ↦
        (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) u :
          (vertCap p.1 p.2 r).indicator (fun _ ↦ (1 : ℝ)) u ≤ 1)
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hr0.le
  obtain ⟨M₂, _, hM₂_le⟩ := (isCompact_planarBallInter hT r).isBounded.exists_pos_norm_le
  have hg₂_cont : Continuous g₂ := Metric.continuous_iff.mpr fun u ε hε ↦
    ⟨ε / (M₂ + 1), by positivity, fun u' hu' ↦ by
      have hd : ‖(u' : E₂) - (u : E₂)‖ < ε / (M₂ + 1) := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hu'
      have hle := abs_innerSupportFun_sub_le_of_norm_le (B := B) hM₂_le (u' : E₂) (u : E₂)
      have hlt : M₂ * ‖(u' : E₂) - (u : E₂)‖ < (M₂ + 1) * (ε / (M₂ + 1)) :=
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hd (by positivity))
      rw [mul_div_cancel₀ _ (by positivity)] at hlt; rw [Real.dist_eq]; linarith⟩
  have hg₂_bdd : ∀ u : S₁, |g₂ u| ≤ M₂ := fun u ↦ by
    simpa [g₂, ConvexBody.innerSupportFun_eq_supportFun_toDual, norm_eq_of_mem_sphere u] using
      abs_innerSupportFun_sub_le_of_norm_le (B := B) hM₂_le (u : E₂) 0
  have hivl₁ : IntervalIntegrable (fun θ ↦ g₁ (uSphere θ)) volume 0 (2 * Real.pi) :=
    have h_io : ∀ a b : ℝ, IntegrableOn (fun θ ↦ g₁ (uSphere θ)) (Ioc a b) volume := fun _ _ ↦
      IntegrableOn.of_bound measure_Ioc_lt_top
        (hg₁_meas.comp continuous_uSphere.measurable).aestronglyMeasurable (r * (1 + V.card))
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hg₁_bdd _)
    ⟨h_io 0 (2 * Real.pi), h_io (2 * Real.pi) 0⟩
  have hivl₂ : IntervalIntegrable (fun θ ↦ g₂ (uSphere θ)) volume 0 (2 * Real.pi) :=
    (hg₂_cont.comp continuous_uSphere).intervalIntegrable _ _
  have hF_ends : F (2 * Real.pi) - F 0 = 0 := by
    dsimp only [F]; rw [show uSphere (2 * Real.pi) = uSphere 0 by ext1; simp [uSphere, uVec],
      show uPerp (2 * Real.pi) = uPerp 0 by simp [uPerp], sub_self]
  have hint_zero := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le F F'
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hS_cnt hF_cont.continuousOn hF_deriv (hivl₁.sub hivl₂)
  rw [hF_ends, intervalIntegral.integral_sub hivl₁ hivl₂, sub_eq_zero] at hint_zero
  have := isFiniteMeasure_toSphere_E₂
  rw [ConvexBody.planarCauchyPerimeter_def,
    show (fun u : S₁ ↦ B.innerSupportFun (u : E₂)) = g₂ from rfl,
    integral_toSphere_eq_zero_two_pi hg₂_cont.measurable hg₂_bdd, ← hint_zero,
    ← integral_toSphere_eq_zero_two_pi hg₁_meas hg₁_bdd]
  have hind_int : ∀ s ⊆ V,
      Integrable (fun u : S₁ ↦ ∑ p ∈ s, (vertCap p.1 p.2 r).indicator (fun _ ↦ (1 : ℝ)) u)
        (volume : Measure E₂).toSphere ∧
      ∫ u : S₁, (∑ p ∈ s, (vertCap p.1 p.2 r).indicator (fun _ ↦ (1 : ℝ)) u)
        ∂(volume : Measure E₂).toSphere = ∑ p ∈ s, 2 * Real.arcsin (dPair p.1 p.2 / r) := by
    intro s; classical
    refine Finset.induction_on s (fun _ ↦ ⟨integrable_zero _ _ _, by simp⟩)
      fun p s' hps ih hsub ↦ ?_
    obtain ⟨hs_int, hs_eq⟩ := ih ((Finset.subset_insert p s').trans hsub)
    obtain ⟨_, _, hp12, hdp, -, -⟩ := hV_prop p (hsub (Finset.mem_insert_self p s'))
    have hp1 := (integrable_const (1 : ℝ) (μ := (volume : Measure E₂).toSphere)).indicator
      (hcap_meas p)
    simp_rw [Finset.sum_insert hps]
    refine ⟨hp1.add hs_int, ?_⟩
    rw [integral_add hp1 hs_int, hs_eq, integral_indicator_const (1 : ℝ) (hcap_meas p),
      smul_eq_mul, mul_one, vertCap_measureReal_eq hp12 hdp]
  obtain ⟨hsum_int, hsum_eq⟩ := hind_int V Subset.rfl
  change ∫ u : S₁, r * (1 - indSum u) ∂(volume : Measure E₂).toSphere = _
  rw [integral_const_mul, integral_sub (integrable_const 1) hsum_int,
    integral_const, smul_eq_mul, mul_one, toSphere_real_univ_finTwo, hsum_eq]
  rfl

/-- **Three-Circle Exclusion for Minimal Center Sets**: if `planarBallInter T R` has nonempty
interior and no center in `T` is redundant, then `PlanarNoThreeCircles T R` holds. -/
theorem planarNoThreeCircles_of_minimal {T : Finset E₂} {R : ℝ}
    (hint : (interior (planarBallInter T R)).Nonempty)
    (hmin : ∀ z ∈ T, ¬ (planarBallInter (T.erase z) R ⊆ Metric.closedBall z R)) :
    PlanarNoThreeCircles T R := by
  intro z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h13 h23 v hv ⟨hv1, hv2, hv3⟩; classical
  have ⟨p₀, hp₀⟩ := hint
  have hR0 : 0 < R := by
    simpa using half_dist_lt_of_nonempty_interior_planarBallInter hint hz₁ hz₁
  let uOf : E₂ → E₂ := fun z ↦ R⁻¹ • (v - z); let w₀ : E₂ := v - p₀
  have hu_prop : ∀ z ∈ T, dist v z = R → ‖uOf z‖ = 1 ∧ 0 < ⟪uOf z, w₀⟫ := fun z hz hvz ↦ by
    have hu : ‖uOf z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), ← dist_eq_norm, hvz,
        inv_mul_cancel₀ hR0.ne']
    have hsq : ‖p₀ - z‖ ^ 2 < R ^ 2 := sq_lt_sq₀ (norm_nonneg _) hR0.le |>.mpr
      (dist_eq_norm p₀ z ▸ dist_lt_of_mem_interior_ballInter hp₀ hz)
    rw [show p₀ - z = R • uOf z - w₀ by
        simp only [uOf, w₀, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hR0.le, hu, mul_one,
      real_inner_smul_left] at hsq
    exact ⟨hu, pos_of_mul_pos_right (by nlinarith [norm_nonneg w₀] : 0 < (2 * R) * ⟪uOf z, w₀⟫)
      (by positivity)⟩
  let det₂ : E₂ → E₂ → ℝ := fun p q ↦ p 0 * q 1 - p 1 * q 0
  have hdet_ne : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist v a = R → dist v b = R →
      det₂ (uOf a) (uOf b) ≠ 0 := fun a ha b hb hab hva hvb h0 ↦ by
    obtain ⟨hua, hwa⟩ := hu_prop a ha hva; obtain ⟨hub, hwb⟩ := hu_prop b hb hvb
    have hlag : ‖uOf a‖ ^ 2 * ‖uOf b‖ ^ 2 = ⟪uOf a, uOf b⟫ ^ 2 + det₂ (uOf a) (uOf b) ^ 2 := by
      rw [norm_sq_eq_finTwo, norm_sq_eq_finTwo, inner_eq_finTwo]; dsimp [det₂]; ring
    rw [hua, hub, h0] at hlag
    rcases sq_eq_one_iff.mp (by linarith : ⟪uOf a, uOf b⟫ ^ 2 = 1) with hinn | hinn
    · have hsub : ‖uOf a - uOf b‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hua, hub, hinn]; ring
      have heq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
      exact hab (sub_right_inj.mp (by
        calc v - a = R • uOf a := by simp [uOf, smul_smul, mul_inv_cancel₀ hR0.ne']
          _ = R • uOf b := by rw [heq]
          _ = v - b := by simp [uOf, smul_smul, mul_inv_cancel₀ hR0.ne']))
    · have hadd : ‖uOf a + uOf b‖ ^ 2 = 0 := by rw [norm_add_sq_real, hua, hub, hinn]; ring
      have hsum0 : ⟪uOf a, w₀⟫ + ⟪uOf b, w₀⟫ = 0 := by
        rw [← inner_add_left, norm_eq_zero.mp (sq_eq_zero_iff.mp hadd), inner_zero_left]
      linarith
  have hstep : ∀ za ∈ T, ∀ zb ∈ T, ∀ zc ∈ T, za ≠ zb → zb ≠ zc → za ≠ zc →
      dist v za = R → dist v zb = R → dist v zc = R →
      0 < det₂ (uOf zb) (uOf zc) / det₂ (uOf za) (uOf zc) →
      0 < det₂ (uOf za) (uOf zb) / det₂ (uOf za) (uOf zc) → False := by
    intro za hza zb hzb zc hzc hab hbc hac hva hvb hvc hα hγ
    obtain ⟨hua, -⟩ := hu_prop za hza hva; obtain ⟨hub, -⟩ := hu_prop zb hzb hvb
    obtain ⟨huc, -⟩ := hu_prop zc hzc hvc
    have hdac := hdet_ne za hza zc hzc hac hva hvc
    let α := det₂ (uOf zb) (uOf zc) / det₂ (uOf za) (uOf zc)
    let γ := det₂ (uOf za) (uOf zb) / det₂ (uOf za) (uOf zc)
    have hcramer : det₂ (uOf za) (uOf zc) • uOf zb =
        det₂ (uOf zb) (uOf zc) • uOf za + det₂ (uOf za) (uOf zb) • uOf zc := by
      ext i; fin_cases i <;> (simp [det₂]; ring)
    have hub_comb : uOf zb = α • uOf za + γ • uOf zc := by
      simpa [α, γ, smul_add, smul_smul, inv_mul_cancel₀ hdac, div_eq_inv_mul] using
        congr_arg ((det₂ (uOf za) (uOf zc))⁻¹ • ·) hcramer
    have hu_ne : uOf za ≠ uOf zc := fun heq ↦ hac <| sub_right_inj.mp <| by
      calc v - za = R • uOf za := by simp [uOf, smul_smul, mul_inv_cancel₀ hR0.ne']
        _ = R • uOf zc := by rw [heq]
        _ = v - zc := by simp [uOf, smul_smul, mul_inv_cancel₀ hR0.ne']
    have hinn_lt : ⟪uOf za, uOf zc⟫ < 1 := by
      have hpos : 0 < ‖uOf za - uOf zc‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))
      rw [norm_sub_sq_real, hua, huc] at hpos; linarith
    have hna : ‖α • uOf za‖ = α := by rw [norm_smul, Real.norm_of_nonneg hα.le, hua, mul_one]
    have hnc : ‖γ • uOf zc‖ = γ := by rw [norm_smul, Real.norm_of_nonneg hγ.le, huc, mul_one]
    have hsum_gt : 1 < α + γ := by
      have h1 : 1 = ‖α • uOf za + γ • uOf zc‖ ^ 2 := by rw [← hub_comb, hub, one_pow]
      rw [norm_add_sq_real, hna, hnc, real_inner_smul_left, real_inner_smul_right] at h1
      have hrt := Real.sqrt_lt_sqrt zero_le_one
        (show 1 < (α + γ) ^ 2 by nlinarith [mul_pos hα hγ])
      rwa [Real.sqrt_one, Real.sqrt_sq (by positivity)] at hrt
    refine hmin zb hzb fun y hy ↦ mem_closedBall.mpr ?_
    have hsq_eq : ∀ z ∈ T, dist v z = R →
        ‖y - z‖ ^ 2 - R ^ 2 = ‖y - v‖ ^ 2 + 2 * R * ⟪y - v, uOf z⟫ := fun z hzT hvz ↦ by
      rw [show y - z = (y - v) + R • uOf z by
          simp only [uOf, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]; abel,
        norm_add_sq_real, show ‖R • uOf z‖ = R by
          rw [norm_smul, Real.norm_of_nonneg hR0.le, (hu_prop z hzT hvz).1, mul_one],
        real_inner_smul_right]; ring
    have hball_ineq : ∀ z ∈ T.erase zb, dist v z = R →
        ‖y - v‖ ^ 2 + 2 * R * ⟪y - v, uOf z⟫ ≤ 0 := fun z hzE hvz ↦ by
      linarith [hsq_eq z (Finset.mem_of_mem_erase hzE) hvz,
        sq_le_sq₀ (norm_nonneg _) hR0.le |>.mpr
          (dist_eq_norm y z ▸ mem_planarBallInter.mp hy z hzE)]
    have hia := hball_ineq za (Finset.mem_erase.mpr ⟨hab, hza⟩) hva
    have hic := hball_ineq zc (Finset.mem_erase.mpr ⟨hbc.symm, hzc⟩) hvc
    have hib : ‖y - v‖ ^ 2 + 2 * R * ⟪y - v, uOf zb⟫ ≤ 0 := by
      rw [hub_comb, inner_add_right]
      nlinarith [sq_nonneg ‖y - v‖, real_inner_smul_right (x := y - v) (y := uOf za) (r := α),
        real_inner_smul_right (x := y - v) (y := uOf zc) (r := γ)]
    rw [dist_eq_norm]
    have hrt := Real.sqrt_le_sqrt (by linarith [hsq_eq zb hzb hvb] : ‖y - zb‖ ^ 2 ≤ R ^ 2)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR0.le] at hrt
  let c₁ := det₂ (uOf z₂) (uOf z₃); let c₂ := det₂ (uOf z₃) (uOf z₁)
  let c₃ := det₂ (uOf z₁) (uOf z₂)
  have hrel0 : c₁ • uOf z₁ + c₂ • uOf z₂ + c₃ • uOf z₃ = 0 := by
    ext i; fin_cases i <;> (simp [c₁, c₂, c₃, det₂]; ring)
  have hw_sum : c₁ * ⟪uOf z₁, w₀⟫ + c₂ * ⟪uOf z₂, w₀⟫ + c₃ * ⟪uOf z₃, w₀⟫ = 0 := by
    simpa [inner_add_left, real_inner_smul_left] using congr_arg (⟪·, w₀⟫) hrel0
  have hw1 := (hu_prop z₁ hz₁ hv1).2; have hw2 := (hu_prop z₂ hz₂ hv2).2
  have hw3 := (hu_prop z₃ hz₃ hv3).2
  have hskew : ∀ p q : E₂, det₂ p q = -det₂ q p := fun p q ↦ by dsimp [det₂]; ring
  rcases lt_or_gt_of_ne (hdet_ne z₂ hz₂ z₃ hz₃ h23 hv2 hv3) with hc1 | hc1 <;>
    rcases lt_or_gt_of_ne (hdet_ne z₃ hz₃ z₁ hz₁ h13.symm hv3 hv1) with hc2 | hc2 <;>
    rcases lt_or_gt_of_ne (hdet_ne z₁ hz₁ z₂ hz₂ h12 hv1 hv2) with hc3 | hc3
  · nlinarith
  · exact hstep z₁ hz₁ z₃ hz₃ z₂ hz₂ h13 h23.symm h12 hv1 hv3 hv2
      (by rw [hskew (uOf z₃)]; exact div_pos (neg_pos.mpr hc1) hc3)
      (by rw [hskew (uOf z₁)]; exact div_pos (neg_pos.mpr hc2) hc3)
  · exact hstep z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h23 h13 hv1 hv2 hv3
      (by rw [hskew (uOf z₁) (uOf z₃)]; exact div_pos_of_neg_of_neg hc1 (neg_neg_of_pos hc2))
      (by rw [hskew (uOf z₁) (uOf z₃)]; exact div_pos_of_neg_of_neg hc3 (neg_neg_of_pos hc2))
  · exact hstep z₂ hz₂ z₁ hz₁ z₃ hz₃ h12.symm h13 h23 hv2 hv1 hv3
      (by rw [hskew (uOf z₁) (uOf z₃)]; exact div_pos_of_neg_of_neg (neg_neg_of_pos hc2) hc1)
      (by rw [hskew (uOf z₂) (uOf z₁)]; exact div_pos_of_neg_of_neg (neg_neg_of_pos hc3) hc1)
  · exact hstep z₂ hz₂ z₁ hz₁ z₃ hz₃ h12.symm h13 h23 hv2 hv1 hv3
      (by rw [hskew (uOf z₁) (uOf z₃)]; exact div_pos (neg_pos.mpr hc2) hc1)
      (by rw [hskew (uOf z₂) (uOf z₁)]; exact div_pos (neg_pos.mpr hc3) hc1)
  · exact hstep z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h23 h13 hv1 hv2 hv3
      (by rw [hskew (uOf z₁) (uOf z₃)]; exact div_pos hc1 (neg_pos.mpr hc2))
      (by rw [hskew (uOf z₁) (uOf z₃)]; exact div_pos hc3 (neg_pos.mpr hc2))
  · exact hstep z₁ hz₁ z₃ hz₃ z₂ hz₂ h13 h23.symm h12 hv1 hv3 hv2
      (by rw [hskew (uOf z₃)]; exact div_pos_of_neg_of_neg (neg_neg_of_pos hc1) hc3)
      (by rw [hskew (uOf z₁)]; exact div_pos_of_neg_of_neg (neg_neg_of_pos hc2) hc3)
  · nlinarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the two-center unit-disk intersection with
centers $0$ and $e_0 = (1, 0)$ has nonempty interior, satisfies `PlanarNoThreeCircles`, and has
planar Cauchy perimeter $4\pi / 3$. -/
theorem planarCauchyPerimeter_planarBallInter_witness :
    let T : Finset E₂ := {0, EuclideanSpace.single 0 1}
    ∃ hint : (interior (planarBallInter T 1)).Nonempty,
      PlanarNoThreeCircles T 1 ∧
        (planarBallInterBody ⟨0, by simp [T]⟩ (hint.mono interior_subset)).planarCauchyPerimeter =
          4 * Real.pi / 3 := by
  classical
  let z₂ : E₂ := EuclideanSpace.single 0 1
  let T : Finset E₂ := {0, z₂}
  have hz : (0 : E₂) ≠ z₂ := fun h ↦ by
    have h0 := congr_arg (fun v : E₂ ↦ v 0) h; simp [z₂] at h0
  have hdist : dist (0 : E₂) z₂ = 1 := by simp [z₂, dist_zero_left]
  have hint : (interior (planarBallInter T 1)).Nonempty := ⟨(1 / 2 : ℝ) • z₂,
    mem_interior_iff_mem_nhds.mpr <| Metric.mem_nhds_iff.mpr ⟨1 / 4, by norm_num, fun x hx ↦
      mem_planarBallInter.mpr fun w hw ↦ by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
        have hxm : ‖x - (1 / 2 : ℝ) • z₂‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hx
        rcases hw with rfl | rfl
        · rw [dist_zero_right, show x = (x - (1 / 2 : ℝ) • z₂) + (1 / 2 : ℝ) • z₂ by abel]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), show ‖z₂‖ = 1 by simp [z₂]]; linarith
        · rw [dist_eq_norm, show x - z₂ = (x - (1 / 2 : ℝ) • z₂) - (1 / 2 : ℝ) • z₂ by module]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), show ‖z₂‖ = 1 by simp [z₂]]
          linarith⟩⟩
  have hno3 : PlanarNoThreeCircles T 1 := planarNoThreeCircles_iff.mpr
    fun a ha b hb c hc hab hac hbc ↦ by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hc with rfl | rfl <;> contradiction
  have hd_pair : ∀ {q : E₂ × E₂}, q ∈ T.offDiag → q = (0, z₂) ∨ q = (z₂, 0) := fun {q} hq ↦ by
    obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hq
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
    rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
    exacts [absurd (h1.trans h2.symm) hqne, Or.inl (Prod.ext h1 h2),
      Or.inr (Prod.ext h1 h2), absurd (h1.trans h2.symm) hqne]
  have hV : ∀ q, q ∈ T.offDiag ↔
      q ∈ T.offDiag ∧ planarDiskVertex q.1 q.2 1 ∈ planarBallInter T 1 := fun q ↦
    ⟨fun hq ↦ by
      obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hq
      have hdq := half_dist_lt_of_nonempty_interior_planarBallInter hint hq1 hq2
      refine ⟨hq, mem_planarBallInter.mpr fun w hw ↦ ?_⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hd_pair hq with rfl | rfl <;> rcases hw with rfl | rfl
      exacts [(dist_planarDiskVertex_left hqne hdq).le,
        (dist_planarDiskVertex_right hqne hdq).le,
        (dist_planarDiskVertex_right hqne hdq).le,
        (dist_planarDiskVertex_left hqne hdq).le], And.left⟩
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨hint, hno3, ?_⟩
  rw [planarCauchyPerimeter_planarBallInter_eq ⟨0, by simp [T]⟩ hint hno3 hV,
    Finset.sum_congr rfl (g := fun _ ↦ Real.pi / 3) fun q hq ↦ by
      rcases hd_pair hq with rfl | rfl <;>
        (simp only [hdist, dist_comm z₂ 0, div_one]; rw [harcsin]; ring),
    Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_pair hz]
  norm_num; ring

end BallPolytopeArc

end Convex

end
