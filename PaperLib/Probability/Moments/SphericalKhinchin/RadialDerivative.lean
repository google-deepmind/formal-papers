/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Radial Derivatives of Shifted Spherical Averages and Biharmonic Power Bounds

This module proves first and second radial derivative formulas for shifted spherical integrals via
the Euclidean ball Gauss--Green divergence theorem, and computes the exact Laplacian and biharmonic
formulas and pointwise sign/lower bounds for regularized radial power norms
$\Psi_{p,\delta}(x) = (\|x\|^2 + \delta)^{p/2}$.

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_toSphere_shift_sqrt_of_contDiffOn`,
  `ProbabilityTheory.deriv_integral_toSphere_shift_sqrt_of_contDiffOn`,
  `ProbabilityTheory.hasDerivAt_deriv_integral_toSphere_shift_sqrt_of_contDiffOn`,
  `ProbabilityTheory.iteratedDeriv_two_integral_toSphere_shift_sqrt_of_contDiffOn`,
  `ProbabilityTheory.deriv_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn`,
  `ProbabilityTheory.iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn`:
  first and second radial derivatives of unnormalized and normalized shifted spherical averages.
* `ProbabilityTheory.regRadialPow`, `ProbabilityTheory.contDiff_regRadialPow`,
  `ProbabilityTheory.laplacian_regRadialPow`,
  `ProbabilityTheory.laplacian_laplacian_regRadialPow`,
  `ProbabilityTheory.biharmonic_regRadialPow_ge_of_le_four`,
  `ProbabilityTheory.biharmonic_regRadialPow_ge_of_four_le`,
  `ProbabilityTheory.biharmonic_regRadialPow_nonneg`,
  `ProbabilityTheory.biharmonic_regRadialPow_nonpos`,
  `ProbabilityTheory.laplacian_regRadialPow_nonneg`:
  smooth regularized radial powers and their exact Laplacian/biharmonic bounds.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 3. First and Second Radial Derivatives of Shifted Spherical Integrals -/

section RadialDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Green's identity on the unit ball of `E`: for `Φ ∈ C²(E)`, the surface integral of the radial
derivative `fderiv ℝ Φ u u` over `sphere 0 1` equals the ball integral of `Δ Φ`. -/
private lemma integral_toSphere_fderiv_self_eq_ball_laplacian {Φ : E → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) :
    ∫ u : sphere (0 : E) 1, fderiv ℝ Φ (u : E) (u : E) ∂(volume : Measure E).toSphere =
      ∫ x in ball (0 : E) 1, (Δ Φ) x := by
  set n := finrank ℝ E
  have hn : 1 ≤ n := finrank_pos
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := Φ ∘ e
  have hψ : ContDiff ℝ 2 ψ := hΦ.comp e.contDiff
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ ψ x)
  have hF1 : ContDiff ℝ 1 F :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hψ.fderiv_right (m := 1) (by norm_num))
  have hF_inner : ∀ y z : EuclideanSpace ℝ (Fin n), ⟪F y, z⟫ = fderiv ℝ ψ y z := fun y z ↦
    InnerProductSpace.toDual_symm_apply
  have hF_coord : ∀ j : Fin n, (fun y ↦ F y j) =
      fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1) := fun j ↦ by
    funext y
    rw [← hF_inner y (EuclideanSpace.single j 1)]
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hdiv : ∀ x : EuclideanSpace ℝ (Fin n), fderivDivergence F x = (Δ ψ) x := fun x ↦ by
    rw [fderivDivergence_apply]
    simp_rw [hF_coord]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
    simp [EuclideanSpace.basisFun_apply]
  have hdiv_cont : Continuous (fderivDivergence F) := by
    simpa only [show fderivDivergence F = Δ ψ from funext hdiv] using hψ.continuous_laplacian
  have hgg := PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere hn
    (0 : EuclideanSpace ℝ (Fin n)) one_pos hF1.continuous.continuousOn hF1.contDiffOn
    ((hdiv_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall)
  have hball : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, fderivDivergence F x =
      ∫ y in ball (0 : E) 1, (Δ Φ) y := by
    simp_rw [hdiv, show Δ ψ = (Δ Φ) ∘ e from TauCeti.laplacian_comp_linearIsometryEquiv_right e Φ]
    have hpre : e ⁻¹' ball (0 : E) 1 = ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext x; simp
    have hmp := e.measurePreserving.restrict_preimage (s := ball (0 : E) 1) measurableSet_ball
    rw [hpre] at hmp
    exact hmp.integral_comp e.toHomeomorph.measurableEmbedding (Δ Φ)
  have hsph : ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪F y, ‖y - 0‖⁻¹ • (y - 0)⟫ ∂μHE[n - 1] =
      ∫ u : sphere (0 : E) 1, fderiv ℝ Φ (u : E) (u : E) ∂(volume : Measure E).toSphere := by
    have hrestr : (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere 0 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val := by
      simpa [finrank_euclideanSpace_fin] using
        TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin n))
    have h1 : ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪F y, ‖y - 0‖⁻¹ • (y - 0)⟫ ∂μHE[n - 1] =
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fderiv ℝ Φ (e u) (e u) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      rw [hrestr, integral_map measurable_subtypeVal.aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hu1 : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere u
        rw [sub_zero, hu1, inv_one, one_smul, hF_inner]
        have hcomp : HasFDerivAt ψ ((fderiv ℝ Φ (e u)).comp
            (e : EuclideanSpace ℝ (Fin n) →L[ℝ] E)) (u : EuclideanSpace ℝ (Fin n)) :=
          (hΦ.differentiable (by norm_num) (e u)).hasFDerivAt.comp (u : EuclideanSpace ℝ (Fin n))
            e.hasFDerivAt
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
        rfl
      · have hmeas : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
            ⟪F y, ‖y - 0‖⁻¹ • (y - 0)⟫ :=
          (continuous_inner (𝕜 := ℝ)).measurable.comp
            (hF1.continuous.measurable.prodMk
              ((measurable_id.sub measurable_const).norm.inv.smul
                (measurable_id.sub measurable_const)))
        exact hmeas.aestronglyMeasurable
    rw [h1]
    let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : E) 1 :=
      Subtype.map e fun x hx ↦ by simpa using hx
    have hg : Measurable g := e.continuous.measurable.subtype_map _
    have hmap_sph : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map g =
        (volume : Measure E).toSphere := by
      simpa [g, e.measurePreserving.map_eq] using
        e.map_toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
    rw [← hmap_sph, integral_map hg.aemeasurable]
    · rfl
    · exact ((hΦ.continuous_fderiv (by norm_num)).comp continuous_subtypeVal |>.clm_apply
        continuous_subtypeVal).aestronglyMeasurable
  linarith

/-- **First radial derivative of an unnormalized shifted spherical integral** (global $C^2$). -/
theorem hasDerivAt_integral_toSphere_shift_sqrt {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (v : E)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere)
      ((1 / 2) * ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x)) t := by
  have ht2 : 0 < t / 2 := half_pos ht
  set K := closedBall v (Real.sqrt (2 * t))
  obtain ⟨M, hM⟩ := (isCompact_closedBall v (Real.sqrt (2 * t))).exists_bound_of_continuousOn
    (hΨ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall v (Real.sqrt (2 * t))).exists_bound_of_continuousOn
    hΨ.continuous.continuousOn
  have hmemK : ∀ s ∈ Ioo (t / 2) (2 * t), ∀ u : sphere (0 : E) 1,
      v + Real.sqrt s • (u : E) ∈ K := fun s hs u ↦ by
    rw [mem_closedBall, dist_self_add_left, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hs.2.le
  set B := (1 / (2 * Real.sqrt (t / 2))) * |M|
  have hderiv_pt : ∀ u : sphere (0 : E) 1, ∀ s ∈ Ioo (t / 2) (2 * t),
      HasDerivAt (fun s ↦ Ψ (v + Real.sqrt s • (u : E)))
        ((1 / (2 * Real.sqrt s)) * fderiv ℝ Ψ (v + Real.sqrt s • (u : E)) (u : E)) s := by
    intro u s hs
    have hs_pos : 0 < s := ht2.trans hs.1
    have h1 : HasDerivAt (fun s ↦ v + Real.sqrt s • (u : E))
        ((1 / (2 * Real.sqrt s)) • (u : E)) s :=
      ((Real.hasDerivAt_sqrt hs_pos.ne').smul_const (u : E)).const_add v
    have h2 : HasDerivAt (fun s ↦ Ψ (v + Real.sqrt s • (u : E)))
        (fderiv ℝ Ψ (v + Real.sqrt s • (u : E)) ((1 / (2 * Real.sqrt s)) • (u : E))) s :=
      ((hΨ.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s h1
    exact h2.congr_deriv (by simp [map_smul, smul_eq_mul])
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (t / 2) (2 * t)) (x₀ := t) (μ := (volume : Measure E).toSphere)
    (F := fun s (u : sphere (0 : E) 1) ↦ Ψ (v + Real.sqrt s • (u : E)))
    (F' := fun s (u : sphere (0 : E) 1) ↦
      (1 / (2 * Real.sqrt s)) * fderiv ℝ Ψ (v + Real.sqrt s • (u : E)) (u : E))
    (bound := fun _ ↦ B)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s ↦
      (hΨ.continuous.comp (continuous_const.add (continuous_const.smul continuous_subtypeVal)))
        |>.aestronglyMeasurable)
    (Integrable.of_bound
      ((hΨ.continuous.comp (continuous_const.add (continuous_const.smul continuous_subtypeVal)))
        |>.aestronglyMeasurable)
      M₀
      (ae_of_all _ fun u ↦ hM₀ _ (hmemK t ⟨by linarith, by linarith⟩ u)))
    (((continuous_const.mul
      (((hΨ.continuous_fderiv (by norm_num)).comp
        (continuous_const.add (continuous_const.smul continuous_subtypeVal))).clm_apply
          continuous_subtypeVal))).aestronglyMeasurable)
    (ae_of_all _ fun u s hs ↦ by
      have hs_pos : 0 < s := ht2.trans hs.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have h1 : 1 / (2 * Real.sqrt s) ≤ 1 / (2 * Real.sqrt (t / 2)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.1.le) zero_le_two)
      have h2 : |fderiv ℝ Ψ (v + Real.sqrt s • (u : E)) (u : E)| ≤ |M| := by
        calc |fderiv ℝ Ψ (v + Real.sqrt s • (u : E)) (u : E)|
            = ‖fderiv ℝ Ψ (v + Real.sqrt s • (u : E)) (u : E)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ Ψ (v + Real.sqrt s • (u : E))‖ * ‖(u : E)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ Ψ (v + Real.sqrt s • (u : E))‖ := by
              rw [norm_eq_of_mem_sphere u, mul_one]
          _ ≤ M := hM _ (hmemK s hs u)
          _ ≤ |M| := le_abs_self M
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
    (integrable_const B)
    (ae_of_all _ hderiv_pt)
  let Φ : E → ℝ := fun x ↦ Ψ (v + Real.sqrt t • x)
  have hΦ : ContDiff ℝ 2 Φ :=
    hΨ.comp (contDiff_const.add (contDiff_const.smul contDiff_id))
  have hgreen := integral_toSphere_fderiv_self_eq_ball_laplacian hΦ
  have hfderivΦ : ∀ u : sphere (0 : E) 1,
      fderiv ℝ Φ (u : E) (u : E) =
        Real.sqrt t * fderiv ℝ Ψ (v + Real.sqrt t • (u : E)) (u : E) := fun u ↦ by
    have hinner : HasFDerivAt (fun x : E ↦ v + Real.sqrt t • x)
        (Real.sqrt t • ContinuousLinearMap.id ℝ E) (u : E) :=
      (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul (Real.sqrt t) |>.const_add v
    have hcomp : HasFDerivAt Φ ((fderiv ℝ Ψ (v + Real.sqrt t • (u : E))).comp
        (Real.sqrt t • ContinuousLinearMap.id ℝ E)) (u : E) :=
      (hΨ.differentiable (by norm_num) _).hasFDerivAt.comp (u : E) hinner
    rw [hcomp.fderiv]
    simp [smul_eq_mul]
  have hlapΦ : ∀ x : E, (Δ Φ) x = t * (Δ Ψ) (v + Real.sqrt t • x) := fun x ↦ by
    have hshift : Φ = fun y ↦ (fun z ↦ Ψ (z + v)) (Real.sqrt t • y) := by
      funext y; simp [Φ, add_comm]
    rw [hshift, congrFun (TauCeti.laplacian_comp_smul_right (Real.sqrt t) (fun z ↦ Ψ (z + v))) x,
      congrFun (TauCeti.laplacian_comp_add_right Ψ v) (Real.sqrt t • x),
      Real.sq_sqrt ht.le, smul_eq_mul, add_comm]
  simp_rw [hfderivΦ, integral_const_mul, hlapΦ, integral_const_mul] at hgreen
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  refine hleib.2.congr_deriv ?_
  rw [integral_const_mul]
  have hdiv : ∫ u : sphere (0 : E) 1, fderiv ℝ Ψ (v + Real.sqrt t • (u : E)) (u : E)
        ∂(volume : Measure E).toSphere =
      Real.sqrt t * ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x) := by
    apply mul_left_cancel₀ hrt.ne'
    rw [hgreen, ← mul_assoc, Real.mul_self_sqrt ht.le]
  rw [hdiv]
  field_simp

/-- **First radial derivative of an unnormalized shifted spherical integral** (`deriv` form,
global $C^2$). -/
theorem deriv_integral_toSphere_shift_sqrt {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (v : E)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) t =
      (1 / 2) * ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x) :=
  (hasDerivAt_integral_toSphere_shift_sqrt hΨ v ht).deriv

omit [Nontrivial E] in
private lemma continuous_integral_toSphere_shift_sqrt {g : E → ℝ} (hg : Continuous g) (v : E) :
    Continuous fun w : ℝ ↦
      ∫ u : sphere (0 : E) 1, g (v + Real.sqrt w • (u : E)) ∂(volume : Measure E).toSphere := by
  rw [continuous_iff_continuousAt]
  intro w₀
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall v (Real.sqrt (|w₀| + 1)))
    |>.exists_bound_of_continuousOn hg.continuousOn
  refine continuousAt_of_dominated (bound := fun _ ↦ C₀)
    (Eventually.of_forall fun w ↦
      (hg.comp (continuous_const.add (continuous_const.smul continuous_subtypeVal)))
        |>.aestronglyMeasurable)
    (eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun w hw ↦ ae_of_all _ fun u ↦ hC₀ _ (by
      rw [mem_closedBall, dist_self_add_left, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [mem_ball, Real.dist_eq] at hw
      exact Real.sqrt_le_sqrt (by linarith [le_abs_self w₀, (abs_sub_lt_iff.mp hw).1]))⟩)
    (integrable_const C₀)
    (ae_of_all _ fun u ↦ (hg.comp
      (continuous_const.add (Real.continuous_sqrt.smul continuous_const))).continuousAt)

omit [Nontrivial E] in
private lemma continuous_integral_ball_shift_mul_sqrt {g : E → ℝ} (hg : Continuous g) (v : E)
    {t : ℝ} (ht : 0 < t) :
    Continuous fun r : ℝ ↦ ∫ x in ball (0 : E) 1, g (v + (r * Real.sqrt t) • x) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall v ((|r₀| + 1) * Real.sqrt t + 1))
    |>.exists_bound_of_continuousOn hg.continuousOn
  refine continuousAt_of_dominated (bound := fun _ ↦ C₀)
    (Eventually.of_forall fun r ↦
      (hg.comp (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable)
    (eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun r hr ↦
      ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ hC₀ _ (by
        rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.sqrt_pos.mpr ht)]
        have hr_lt : |r| ≤ |r₀| + 1 := by
          have := abs_sub_abs_le_abs_sub r r₀
          rw [mem_ball, Real.dist_eq] at hr
          linarith
        have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
        calc |r| * Real.sqrt t * ‖x‖ ≤ (|r₀| + 1) * Real.sqrt t * 1 := by gcongr
          _ ≤ (|r₀| + 1) * Real.sqrt t + 1 := by linarith)⟩)
    (integrableOn_const measure_ball_lt_top.ne)
    (ae_of_all _ fun x ↦ hg.comp
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
      |>.continuousAt)

/-- **Second radial derivative of an unnormalized shifted spherical integral** (global $C^4$). -/
theorem hasDerivAt_deriv_integral_toSphere_shift_sqrt {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ) (v : E)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere)
      ((1 / 4) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x)) t := by
  set d := finrank ℝ E
  have hd1 : 1 ≤ d := finrank_pos
  have hΨ2 : ContDiff ℝ 2 Ψ := hΨ.of_le (by norm_num)
  have hΔΨ2 : ContDiff ℝ 2 (Δ Ψ) := hΨ.laplacian (m := 2) (by norm_num)
  have hΔ2Ψ_cont : Continuous (Δ (Δ Ψ)) := hΔΨ2.continuous_laplacian
  let f : ℝ → ℝ := fun s ↦
    ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E)) ∂(volume : Measure E).toSphere
  let fΔ : ℝ → ℝ := fun w ↦
    ∫ u : sphere (0 : E) 1, (Δ Ψ) (v + Real.sqrt w • (u : E)) ∂(volume : Measure E).toSphere
  have hpolar : ∀ s ∈ Ioo (t / 2) (2 * t),
      deriv f s = ∫ r in Ioo (0 : ℝ) 1, (1 / 2) * r ^ (d - 1) * fΔ (r ^ 2 * s) := by
    intro s hs
    have hs_pos : 0 < s := (half_pos ht).trans hs.1
    rw [deriv_integral_toSphere_shift_sqrt hΨ2 v hs_pos]
    have hint_ball : IntegrableOn (fun x : E ↦ (Δ Ψ) (v + Real.sqrt s • x)) (ball (0 : E) 1) :=
      ((hΔΨ2.continuous.comp
        (continuous_const.add (continuous_const.smul continuous_id))).continuousOn
          |>.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set
            ball_subset_closedBall
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    simp only [smul_eq_mul, fΔ]
    have hr_sqrt : ∀ u : sphere (0 : E) 1,
        Real.sqrt s • (r • (u : E)) = Real.sqrt (r ^ 2 * s) • (u : E) := fun u ↦ by
      rw [smul_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.1.le, mul_comm]
    simp_rw [hr_sqrt]
    ring
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall v (Real.sqrt (2 * t))).exists_bound_of_continuousOn
    hΔ2Ψ_cont.continuousOn
  have hmemK : ∀ s ∈ Ioo (t / 2) (2 * t), ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball (0 : E) 1,
      v + (r * Real.sqrt s) • x ∈ closedBall v (Real.sqrt (2 * t)) := by
    intro s hs r hr x hx
    rw [mem_closedBall, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.sqrt_nonneg _))]
    have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
    calc r * Real.sqrt s * ‖x‖ ≤ 1 * Real.sqrt (2 * t) * 1 := by
          gcongr
          · exact hr.2.le
          · exact hs.2.le
      _ = Real.sqrt (2 * t) := by ring
  set B₂ := (1 / 4) * |M₂| * volume.real (ball (0 : E) 1)
  have hderiv_r : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (t / 2) (2 * t),
      HasDerivAt (fun s ↦ (1 / 2) * r ^ (d - 1) * fΔ (r ^ 2 * s))
        ((1 / 4) * (r ^ (d + 1) *
          ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt s) • x))) s := by
    intro r hr s hs
    have hs_pos : 0 < s := (half_pos ht).trans hs.1
    have hrs_pos : 0 < r ^ 2 * s := mul_pos (sq_pos_of_pos hr.1) hs_pos
    have h1 : HasDerivAt (fun s ↦ r ^ 2 * s) (r ^ 2) s := by
      simpa using (hasDerivAt_id s).const_mul (r ^ 2)
    have h2 := (hasDerivAt_integral_toSphere_shift_sqrt hΔΨ2 v hrs_pos).comp s h1
    have h3 := h2.const_mul ((1 / 2) * r ^ (d - 1))
    refine h3.congr_deriv ?_
    have hsqrt_rs : Real.sqrt (r ^ 2 * s) = r * Real.sqrt s := by
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.1.le]
    have hpow : r ^ (d - 1) * r ^ 2 = r ^ (d + 1) := by
      rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
    rw [hsqrt_rs]
    calc (1 / 2) * r ^ (d - 1) *
          ((1 / 2) * (∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt s) • x)) * r ^ 2)
        = (1 / 4) * ((r ^ (d - 1) * r ^ 2) *
            ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt s) • x)) := by ring
      _ = (1 / 4) * (r ^ (d + 1) *
            ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt s) • x)) := by rw [hpow]
  have hfΔ_cont : Continuous fΔ := continuous_integral_toSphere_shift_sqrt hΔΨ2.continuous v
  have hinner_cont : Continuous fun r : ℝ ↦
      ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) :=
    continuous_integral_ball_shift_mul_sqrt hΔ2Ψ_cont v ht
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable
      (fun r : ℝ ↦ (1 / 2) * r ^ (d - 1) * fΔ (r ^ 2 * s))
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun s ↦
    ((continuous_const.mul (continuous_id.pow (d - 1))).mul
      (hfΔ_cont.comp ((continuous_id.pow 2).mul continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (fun r : ℝ ↦ (1 / 2) * r ^ (d - 1) * fΔ (r ^ 2 * t))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuous_const.mul (continuous_id.pow (d - 1))).mul
      (hfΔ_cont.comp ((continuous_id.pow 2).mul continuous_const))).continuousOn.integrableOn_Icc
        |>.mono_set Ioo_subset_Icc_self
  have hbound_r : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (t / 2) (2 * t),
      ‖(1 / 4) * (r ^ (d + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt s) • x))‖ ≤ B₂ := by
    intro r hr s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (pow_pos hr.1 _)]
    have hr1 : r ^ (d + 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    have hint_le : |∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt s) • x)| ≤
        |M₂| * volume.real (ball (0 : E) 1) := by
      rw [← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun x hx ↦ ?_
      exact (hM₂ _ (hmemK s hs r hr x hx)).trans (le_abs_self M₂)
    calc (1 / 4) * (r ^ (d + 1) *
          |∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt s) • x)|)
        ≤ (1 / 4) * (1 * (|M₂| * volume.real (ball (0 : E) 1))) := by gcongr
      _ = B₂ := by ring
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (t / 2) (2 * t)) (x₀ := t) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun s r ↦ (1 / 2) * r ^ (d - 1) * fΔ (r ^ 2 * s))
    (F' := fun s r ↦ (1 / 4) * (r ^ (d + 1) *
      ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt s) • x)))
    (bound := fun _ ↦ B₂)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall hF_meas)
    hF_int
    ((continuous_const.mul ((continuous_id.pow (d + 1)).mul hinner_cont)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo hbound_r)
    (integrableOn_const measure_Ioo_lt_top.ne)
    (ae_restrict_of_forall_mem measurableSet_Ioo hderiv_r)
  have heq : deriv f =ᶠ[𝓝 t]
      fun s ↦ ∫ r in Ioo (0 : ℝ) 1, (1 / 2) * r ^ (d - 1) * fΔ (r ^ 2 * s) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hpolar
  rw [← integral_const_mul]
  exact hleib.2.congr_of_eventuallyEq heq

/-- **Second radial derivative of an unnormalized shifted spherical integral** (`iteratedDeriv 2`
form, global $C^4$). -/
theorem iteratedDeriv_two_integral_toSphere_shift_sqrt {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ) (v : E)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) t =
      (1 / 4) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_integral_toSphere_shift_sqrt hΨ v ht).deriv

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Local-to-global neighborhood helper: if `closedBall v (√t) ⊆ V` with `IsOpen V` and `0 < t`,
then for `s` sufficiently close to `t`, `closedBall v (√s) ⊆ V`. -/
private lemma eventually_closedBall_sqrt_subset {v : E} {t : ℝ} {V : Set E}
    (ht : 0 < t) (hV : IsOpen V) (hsub : closedBall v (Real.sqrt t) ⊆ V) :
    ∀ᶠ s in 𝓝 t, 0 < s ∧ closedBall v (Real.sqrt s) ⊆ V := by
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_closedBall v (Real.sqrt t)).exists_thickening_subset_open hV hsub
  have hcont : ContinuousAt Real.sqrt t := Real.continuous_sqrt.continuousAt
  have hev : ∀ᶠ s in 𝓝 t, 0 < s ∧ |Real.sqrt s - Real.sqrt t| < ε :=
    Filter.Eventually.and (Ioi_mem_nhds ht) (Metric.tendsto_nhds.mp hcont ε hε)
  filter_upwards [hev] with s ⟨hs_pos, hs_dist⟩
  refine ⟨hs_pos, fun y hy ↦ hthick ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hy
  by_cases hle : ‖y - v‖ ≤ Real.sqrt t
  · exact self_subset_thickening hε _ (mem_closedBall.mpr (by rwa [dist_eq_norm]))
  · push Not at hle
    have hy_pos : 0 < ‖y - v‖ := (Real.sqrt_pos.mpr ht).trans hle
    let x₀ : E := v + (Real.sqrt t / ‖y - v‖) • (y - v)
    have hx₀_mem : x₀ ∈ closedBall v (Real.sqrt t) := by
      rw [mem_closedBall, dist_eq_norm]
      simp only [x₀, add_sub_cancel_left, norm_smul]
      rw [Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy_pos.ne']
    rw [mem_thickening_iff]
    refine ⟨x₀, hx₀_mem, ?_⟩
    have hdiff : y - x₀ = (1 - Real.sqrt t / ‖y - v‖) • (y - v) := by
      simp [x₀, sub_smul, one_smul, sub_add_eq_sub_sub]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by
      rw [sub_nonneg, div_le_one hy_pos]; exact hle.le)]
    have hcalc : (1 - Real.sqrt t / ‖y - v‖) * ‖y - v‖ = ‖y - v‖ - Real.sqrt t := by
      field_simp
    rw [hcalc]
    have habs : Real.sqrt s - Real.sqrt t < ε := (le_abs_self _).trans_lt hs_dist
    linarith

/-- **First radial derivative of an unnormalized shifted spherical integral** (local $C^2$ on an
open neighborhood $U \supseteq \overline{B}(v, \sqrt{t})$). -/
theorem hasDerivAt_integral_toSphere_shift_sqrt_of_contDiffOn {Ψ : E → ℝ} {U : Set E} {v : E}
    {t : ℝ} (ht : 0 < t) (hU : IsOpen U) (hsub : closedBall v (Real.sqrt t) ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) :
    HasDerivAt (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere)
      ((1 / 2) * ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x)) t := by
  obtain ⟨Φ, hΦ, -, -, V, hV_open, hKV, -, hEqV⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact
      (isCompact_closedBall v (Real.sqrt t)) hU hsub (k := (2 : ℕ)) hΨ
  have hglobal := hasDerivAt_integral_toSphere_shift_sqrt hΦ v ht
  have heq_fn : (fun s ↦ ∫ u : sphere (0 : E) 1, Φ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) =ᶠ[𝓝 t]
      fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere := by
    filter_upwards [eventually_closedBall_sqrt_subset ht hV_open hKV] with s ⟨_, hsV⟩
    refine integral_congr_ae (ae_of_all _ fun u ↦ hEqV (hsV ?_))
    rw [mem_closedBall, dist_self_add_left, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have heq_rhs : (∫ x in ball (0 : E) 1, (Δ Φ) (v + Real.sqrt t • x)) =
      ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxV : v + Real.sqrt t • x ∈ V := hKV (by
      rw [mem_closedBall, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (mem_ball_zero_iff.mp hx).le)
    have hnhds : Φ =ᶠ[𝓝 (v + Real.sqrt t • x)] Ψ :=
      Filter.eventually_of_mem (hV_open.mem_nhds hxV) fun y hy ↦ hEqV hy
    exact (laplacian_congr_nhds hnhds).eq_of_nhds
  rw [← heq_rhs]
  exact hglobal.congr_of_eventuallyEq heq_fn.symm

/-- **First radial derivative of an unnormalized shifted spherical integral** (`deriv` form, local
$C^2$). -/
theorem deriv_integral_toSphere_shift_sqrt_of_contDiffOn {Ψ : E → ℝ} {U : Set E} {v : E}
    {t : ℝ} (ht : 0 < t) (hU : IsOpen U) (hsub : closedBall v (Real.sqrt t) ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) :
    deriv (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) t =
      (1 / 2) * ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x) :=
  (hasDerivAt_integral_toSphere_shift_sqrt_of_contDiffOn ht hU hsub hΨ).deriv

/-- **Second radial derivative of an unnormalized shifted spherical integral** (local $C^4$ on an
open neighborhood $U \supseteq \overline{B}(v, \sqrt{t})$). -/
theorem hasDerivAt_deriv_integral_toSphere_shift_sqrt_of_contDiffOn {Ψ : E → ℝ} {U : Set E}
    {v : E} {t : ℝ} (ht : 0 < t) (hU : IsOpen U) (hsub : closedBall v (Real.sqrt t) ⊆ U)
    (hΨ : ContDiffOn ℝ 4 Ψ U) :
    HasDerivAt (deriv fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere)
      ((1 / 4) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x)) t := by
  obtain ⟨Φ, hΦ, -, -, V, hV_open, hKV, -, hEqV⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact
      (isCompact_closedBall v (Real.sqrt t)) hU hsub (k := (4 : ℕ)) hΨ
  have hglobal := hasDerivAt_deriv_integral_toSphere_shift_sqrt hΦ v ht
  have heq_fn : (fun s ↦ ∫ u : sphere (0 : E) 1, Φ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) =ᶠ[𝓝 t]
      fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere := by
    filter_upwards [eventually_closedBall_sqrt_subset ht hV_open hKV] with s ⟨_, hsV⟩
    refine integral_congr_ae (ae_of_all _ fun u ↦ hEqV (hsV ?_))
    rw [mem_closedBall, dist_self_add_left, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have heq_deriv : (deriv fun s ↦ ∫ u : sphere (0 : E) 1, Φ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) =ᶠ[𝓝 t]
      deriv fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere := heq_fn.deriv
  have hΔEqV : EqOn (Δ Φ) (Δ Ψ) V := fun y hy ↦
    (laplacian_congr_nhds (Filter.eventually_of_mem (hV_open.mem_nhds hy) fun z hz ↦ hEqV hz))
      |>.eq_of_nhds
  have hΔ2EqV : EqOn (Δ (Δ Φ)) (Δ (Δ Ψ)) V := fun y hy ↦
    (laplacian_congr_nhds (Filter.eventually_of_mem (hV_open.mem_nhds hy) fun z hz ↦ hΔEqV hz))
      |>.eq_of_nhds
  have heq_rhs : (∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Φ)) (v + (r * Real.sqrt t) • x)) =
      ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ hΔ2EqV (hKV ?_)
    rw [mem_closedBall, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.sqrt_nonneg _))]
    calc r * Real.sqrt t * ‖x‖ ≤ 1 * Real.sqrt t * 1 := by
          gcongr
          · exact hr.2.le
          · exact (mem_ball_zero_iff.mp hx).le
      _ = Real.sqrt t := by ring
  rw [← heq_rhs]
  exact hglobal.congr_of_eventuallyEq heq_deriv.symm

/-- **Second radial derivative of an unnormalized shifted spherical integral** (`iteratedDeriv 2`
form, local $C^4$). -/
theorem iteratedDeriv_two_integral_toSphere_shift_sqrt_of_contDiffOn {Ψ : E → ℝ} {U : Set E}
    {v : E} {t : ℝ} (ht : 0 < t) (hU : IsOpen U) (hsub : closedBall v (Real.sqrt t) ⊆ U)
    (hΨ : ContDiffOn ℝ 4 Ψ U) :
    iteratedDeriv 2 (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) t =
      (1 / 4) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_integral_toSphere_shift_sqrt_of_contDiffOn ht hU hsub hΨ).deriv

omit [Nontrivial E] in
/-- Normalization relation between `uniformSphereMeasure E` and `(volume : Measure E).toSphere`. -/
private lemma integral_uniformSphereMeasure_eq_div (f : sphere (0 : E) 1 → ℝ) :
    ∫ u, f u ∂uniformSphereMeasure E =
      ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1))⁻¹ *
        ∫ u, f u ∂(volume : Measure E).toSphere := by
  rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, Measure.toSphere_real_apply_univ]

omit [Nontrivial E] in
/-- Normalization relation between `uniformBallMeasure (0 : E) 1` and `ball (0 : E) 1`. -/
private lemma integral_uniformBallMeasure_unit_eq_div (g : E → ℝ) :
    ∫ x, g x ∂uniformBallMeasure (0 : E) 1 =
      (volume.real (ball (0 : E) 1))⁻¹ * ∫ x in ball (0 : E) 1, g x := by
  rw [uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def]

/-- **First radial derivative of a normalized shifted spherical integral** (local $C^2$). -/
theorem hasDerivAt_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn {Ψ : E → ℝ} {U : Set E}
    {v : E} {t : ℝ} (ht : 0 < t) (hU : IsOpen U) (hsub : closedBall v (Real.sqrt t) ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) :
    HasDerivAt (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂uniformSphereMeasure E)
      ((1 / (2 * (finrank ℝ E : ℝ))) *
        ∫ x, (Δ Ψ) (v + Real.sqrt t • x) ∂uniformBallMeasure (0 : E) 1) t := by
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have hvol : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  simp_rw [integral_uniformSphereMeasure_eq_div, integral_uniformBallMeasure_unit_eq_div]
  have h := (hasDerivAt_integral_toSphere_shift_sqrt_of_contDiffOn ht hU hsub hΨ).const_mul
    (((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1))⁻¹)
  refine h.congr_deriv ?_
  set I := ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x)
  field_simp

/-- **First radial derivative of a normalized shifted spherical integral** (`deriv` form, local
$C^2$). -/
theorem deriv_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn {Ψ : E → ℝ} {U : Set E}
    {v : E} {t : ℝ} (ht : 0 < t) (hU : IsOpen U) (hsub : closedBall v (Real.sqrt t) ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) :
    deriv (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂uniformSphereMeasure E) t =
      (1 / (2 * (finrank ℝ E : ℝ))) *
        ∫ x, (Δ Ψ) (v + Real.sqrt t • x) ∂uniformBallMeasure (0 : E) 1 :=
  (hasDerivAt_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn ht hU hsub hΨ).deriv

/-- **First radial derivative of a normalized shifted spherical integral** (global $C^2$). -/
theorem hasDerivAt_integral_uniformSphereMeasure_shift_sqrt {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (v : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂uniformSphereMeasure E)
      ((1 / (2 * (finrank ℝ E : ℝ))) *
        ∫ x, (Δ Ψ) (v + Real.sqrt t • x) ∂uniformBallMeasure (0 : E) 1) t :=
  hasDerivAt_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn ht isOpen_univ
    (subset_univ _) hΨ.contDiffOn

/-- **First radial derivative of a normalized shifted spherical integral** (`deriv` form, global
$C^2$). -/
theorem deriv_integral_uniformSphereMeasure_shift_sqrt {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (v : E) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂uniformSphereMeasure E) t =
      (1 / (2 * (finrank ℝ E : ℝ))) *
        ∫ x, (Δ Ψ) (v + Real.sqrt t • x) ∂uniformBallMeasure (0 : E) 1 :=
  (hasDerivAt_integral_uniformSphereMeasure_shift_sqrt hΨ v ht).deriv

/-- **Second radial derivative of a normalized shifted spherical integral** (local $C^4$). -/
theorem hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn {Ψ : E → ℝ}
    {U : Set E} {v : E} {t : ℝ} (ht : 0 < t) (hU : IsOpen U)
    (hsub : closedBall v (Real.sqrt t) ⊆ U) (hΨ : ContDiffOn ℝ 4 Ψ U) :
    HasDerivAt (deriv fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂uniformSphereMeasure E)
      ((1 / (4 * (finrank ℝ E : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) ∂uniformBallMeasure (0 : E) 1) t := by
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have hvol : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  simp_rw [integral_uniformSphereMeasure_eq_div, integral_uniformBallMeasure_unit_eq_div]
  have hderiv_mul : (deriv fun s ↦ ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1))⁻¹ *
        ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
          ∂(volume : Measure E).toSphere) =ᶠ[𝓝 t]
      fun s ↦ ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1))⁻¹ *
        deriv (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
          ∂(volume : Measure E).toSphere) s := by
    filter_upwards [eventually_closedBall_sqrt_subset ht hU hsub] with s ⟨hs_pos, hs_sub⟩
    exact deriv_const_mul _
      (hasDerivAt_integral_toSphere_shift_sqrt_of_contDiffOn hs_pos hU hs_sub
        (hΨ.of_le (by norm_num))).differentiableAt
  have h := (hasDerivAt_deriv_integral_toSphere_shift_sqrt_of_contDiffOn ht hU hsub hΨ).const_mul
    (((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1))⁻¹)
  refine (h.congr_of_eventuallyEq hderiv_mul).congr_deriv ?_
  have pull_out : (∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ((volume.real (ball (0 : E) 1))⁻¹ *
          ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x))) =
      (volume.real (ball (0 : E) 1))⁻¹ *
        ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
          ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    ring
  rw [pull_out]
  set I := ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
    ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x)
  field_simp

/-- **Second radial derivative of a normalized shifted spherical integral** (`iteratedDeriv 2`
form, local $C^4$). -/
theorem iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn {Ψ : E → ℝ}
    {U : Set E} {v : E} {t : ℝ} (ht : 0 < t) (hU : IsOpen U)
    (hsub : closedBall v (Real.sqrt t) ⊆ U) (hΨ : ContDiffOn ℝ 4 Ψ U) :
    iteratedDeriv 2 (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂uniformSphereMeasure E) t =
      (1 / (4 * (finrank ℝ E : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) ∂uniformBallMeasure (0 : E) 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn
    ht hU hsub hΨ).deriv

/-- **Second radial derivative of a normalized shifted spherical integral** (global $C^4$). -/
theorem hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt {Ψ : E → ℝ} (hΨ : ContDiff ℝ 4 Ψ)
    (v : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂uniformSphereMeasure E)
      ((1 / (4 * (finrank ℝ E : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) ∂uniformBallMeasure (0 : E) 1) t :=
  hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt_of_contDiffOn ht isOpen_univ
    (subset_univ _) hΨ.contDiffOn

/-- **Second radial derivative of a normalized shifted spherical integral** (`iteratedDeriv 2`
form, global $C^4$). -/
theorem iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt {Ψ : E → ℝ}
    (hΨ : ContDiff ℝ 4 Ψ) (v : E) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂uniformSphereMeasure E) t =
      (1 / (4 * (finrank ℝ E : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) ∂uniformBallMeasure (0 : E) 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt hΨ v ht).deriv

end RadialDerivatives

/-! ### 4. Regularized Power Norms, Biharmonic Bounds, Convexity/Concavity, and Monotonicity -/

section BiharmonicAndConvexity

/-- The **smooth regularized radial power** $\Psi_{p,\delta}(x) = (\|x\|^2 + \delta)^{p/2}$. -/
def regRadialPow {E : Type*} [SeminormedAddCommGroup E] (p δ : ℝ) (x : E) : ℝ :=
  (‖x‖ ^ 2 + δ) ^ (p / 2)

/-- Unfolding formula for `regRadialPow`. -/
theorem regRadialPow_def {E : Type*} [SeminormedAddCommGroup E] (p δ : ℝ) (x : E) :
    regRadialPow p δ x = (‖x‖ ^ 2 + δ) ^ (p / 2) := by
  rw [regRadialPow]

/-- At exponent `0`, `regRadialPow 0 δ` is identically `1`. -/
@[simp, grind =]
theorem regRadialPow_zero_left {E : Type*} [SeminormedAddCommGroup E] (δ : ℝ) (x : E) :
    regRadialPow 0 δ x = 1 := by
  simp [regRadialPow_def]

/-- At the origin, `regRadialPow p δ 0 = δ ^ (p / 2)`. -/
@[simp, grind =]
theorem regRadialPow_zero_arg {E : Type*} [SeminormedAddCommGroup E] (p δ : ℝ) :
    regRadialPow p δ (0 : E) = δ ^ (p / 2) := by
  simp [regRadialPow_def]

/-- At regularization parameter `0`, `regRadialPow p 0 x = ‖x‖ ^ p` for every real `p`. -/
@[simp, grind =]
theorem regRadialPow_zero_delta {E : Type*} [SeminormedAddCommGroup E] (p : ℝ) (x : E) :
    regRadialPow p 0 x = ‖x‖ ^ p := by
  rw [regRadialPow_def, add_zero, ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_mul (norm_nonneg x), show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ContDiff in
/-- For $\delta > 0$, `regRadialPow p δ` is $C^\infty$ on $E$. -/
theorem contDiff_regRadialPow (p : ℝ) {δ : ℝ} (hδ : 0 < δ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (regRadialPow p δ : E → ℝ) := by
  have hq : ContDiff ℝ n (fun x : E ↦ ‖x‖ ^ 2 + δ) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact hq.rpow_const_of_ne fun x ↦ (by positivity : 0 < ‖x‖ ^ 2 + δ).ne'

variable [FiniteDimensional ℝ E]

/-- Exact **Laplacian of `regRadialPow`**: for $\delta > 0$,
$\Delta \Psi_{p,\delta}(x) = p (\|x\|^2 + \delta)^{(p-4)/2} ((p + d - 2)\|x\|^2 + d\delta)$. -/
theorem laplacian_regRadialPow (p : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    Δ (regRadialPow p δ : E → ℝ) x =
      p * (‖x‖ ^ 2 + δ) ^ ((p - 4) / 2) *
        ((p + (finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + (finrank ℝ E : ℝ) * δ) := by
  let q : E → ℝ := fun y ↦ ‖y‖ ^ 2 + δ
  let F : ℝ → ℝ := fun w ↦ w ^ (p / 2)
  have hqx_pos : 0 < q x := by dsimp [q]; positivity
  have hq2 : ContDiffAt ℝ 2 q x :=
    ((contDiff_norm_sq ℝ).add contDiff_const).contDiffAt
  have hF2 : ContDiffAt ℝ 2 F (q x) :=
    contDiffAt_id.rpow_const_of_ne hqx_pos.ne'
  have hcomp : (regRadialPow p δ : E → ℝ) = F ∘ q := by
    funext y; exact regRadialPow_def p δ y
  rw [hcomp, hF2.laplacian_comp hq2]
  have hgrad : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hfq : HasFDerivAt q (2 • innerSL ℝ x) x := by
      simpa [q] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const δ
    have hgrad_eq : gradient q x = (2 : ℝ) • x := by
      apply ext_inner_right ℝ
      intro z
      rw [inner_gradient_left, hfq.fderiv, smul_apply,
        innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, nsmul_eq_mul]
      norm_cast
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]
    ring
  have hlapq : Δ q x = 2 * (finrank ℝ E : ℝ) := by
    have hq_add : q = (fun y : E ↦ ‖y‖ ^ 2) + (fun _ : E ↦ δ) := rfl
    rw [hq_add, (contDiff_norm_sq ℝ).contDiffAt.laplacian_add contDiffAt_const,
      TauCeti.laplacian_norm_sq, laplacian_const, Pi.zero_apply, add_zero]
  have hF' : deriv F =ᶠ[𝓝 (q x)] fun w ↦ (p / 2) * w ^ (p / 2 - 1) := by
    filter_upwards [Ioi_mem_nhds hqx_pos] with w hw
    have hd : HasDerivAt F ((p / 2) * w ^ (p / 2 - 1)) w := by
      simpa [F] using (hasDerivAt_id w).rpow_const (p := p / 2) (Or.inl hw.ne')
    exact hd.deriv
  have hF'_at : deriv F (q x) = (p / 2) * (q x) ^ (p / 2 - 1) := hF'.eq_of_nhds
  have hF''_at : deriv (deriv F) (q x) =
      (p / 2) * (p / 2 - 1) * (q x) ^ (p / 2 - 2) := by
    rw [hF'.deriv_eq]
    have hd : HasDerivAt (fun w : ℝ ↦ (p / 2) * w ^ (p / 2 - 1))
        ((p / 2) * ((p / 2 - 1) * (q x) ^ (p / 2 - 1 - 1))) (q x) := by
      simpa using ((hasDerivAt_id (q x)).rpow_const (Or.inl hqx_pos.ne')).const_mul (p / 2)
    rw [hd.deriv]
    ring_nf
  rw [hgrad, hlapq, hF'_at, hF''_at]
  have hexp2 : p / 2 - 2 = (p - 4) / 2 := by ring
  have hexp1 : (q x) ^ (p / 2 - 1) = (q x) ^ ((p - 4) / 2) * q x := by
    rw [← Real.rpow_add_one hqx_pos.ne']
    congr 1; ring
  rw [hexp2, hexp1]
  dsimp only [q]
  ring

/-- Algebraic decomposition of `Δ (regRadialPow p δ)` into two shifted regularized powers. -/
private lemma laplacian_regRadialPow_eq_sub (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (Δ (regRadialPow p δ : E → ℝ)) =
      fun y ↦ p * (p + (finrank ℝ E : ℝ) - 2) * regRadialPow (p - 2) δ y -
        p * (p - 2) * δ * regRadialPow (p - 4) δ y := by
  funext y
  rw [laplacian_regRadialPow p hδ y, regRadialPow_def, regRadialPow_def]
  have hw : 0 < ‖y‖ ^ 2 + δ := by positivity
  have hexp : (‖y‖ ^ 2 + δ) ^ ((p - 2) / 2) =
      (‖y‖ ^ 2 + δ) ^ ((p - 4) / 2) * (‖y‖ ^ 2 + δ) := by
    rw [← Real.rpow_add_one hw.ne']
    congr 1; ring
  rw [hexp]
  ring

/-- Exact **biharmonic formula for `regRadialPow`**: for $\delta > 0$,
$\Delta^2 \Psi_{p,\delta}(x) = p(p - 2)(\|x\|^2 + \delta)^{(p-8)/2}
\big[(p + d - 2)(p + d - 4)\|x\|^4 + 2(d + 2)(p + d - 4)\delta\|x\|^2 + d(d + 2)\delta^2\big]$. -/
theorem laplacian_laplacian_regRadialPow (p : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    Δ (Δ (regRadialPow p δ : E → ℝ)) x =
      p * (p - 2) * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2) *
        ((p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) * ‖x‖ ^ 4 +
          2 * ((finrank ℝ E : ℝ) + 2) * (p + (finrank ℝ E : ℝ) - 4) * δ * ‖x‖ ^ 2 +
          (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * δ ^ 2) := by
  rw [laplacian_regRadialPow_eq_sub p hδ]
  have h1 : ContDiffAt ℝ 2
      (fun y : E ↦ p * (p + (finrank ℝ E : ℝ) - 2) * regRadialPow (p - 2) δ y) x :=
    contDiffAt_const.mul (contDiff_regRadialPow (p - 2) hδ).contDiffAt
  have h2 : ContDiffAt ℝ 2
      (fun y : E ↦ p * (p - 2) * δ * regRadialPow (p - 4) δ y) x :=
    contDiffAt_const.mul (contDiff_regRadialPow (p - 4) hδ).contDiffAt
  have hneg2 : ContDiffAt ℝ 2
      (fun y : E ↦ -(p * (p - 2) * δ * regRadialPow (p - 4) δ y)) x :=
    h2.neg
  have hsub : (fun y : E ↦ p * (p + (finrank ℝ E : ℝ) - 2) * regRadialPow (p - 2) δ y -
        p * (p - 2) * δ * regRadialPow (p - 4) δ y) =
      (fun y : E ↦ p * (p + (finrank ℝ E : ℝ) - 2) * regRadialPow (p - 2) δ y) +
      (fun y : E ↦ -(p * (p - 2) * δ * regRadialPow (p - 4) δ y)) := by
    funext y; exact sub_eq_add_neg _ _
  rw [hsub, h1.laplacian_add hneg2]
  have hsmul1 : Δ (fun y : E ↦ p * (p + (finrank ℝ E : ℝ) - 2) * regRadialPow (p - 2) δ y) x =
      p * (p + (finrank ℝ E : ℝ) - 2) * Δ (regRadialPow (p - 2) δ : E → ℝ) x := by
    simpa [Pi.smul_def, smul_eq_mul] using
      laplacian_smul (p * (p + (finrank ℝ E : ℝ) - 2))
        (contDiff_regRadialPow (E := E) (p - 2) hδ (n := 2)).contDiffAt (x := x)
  have hsmul2 : Δ (fun y : E ↦ -(p * (p - 2) * δ * regRadialPow (p - 4) δ y)) x =
      -(p * (p - 2) * δ) * Δ (regRadialPow (p - 4) δ : E → ℝ) x := by
    have heq : (fun y : E ↦ -(p * (p - 2) * δ * regRadialPow (p - 4) δ y)) =
        (-(p * (p - 2) * δ)) • (regRadialPow (p - 4) δ : E → ℝ) := by
      funext y; simp [smul_eq_mul, neg_mul]
    rw [heq, laplacian_smul (-(p * (p - 2) * δ))
      (contDiff_regRadialPow (E := E) (p - 4) hδ (n := 2)).contDiffAt (x := x), smul_eq_mul]
  rw [hsmul1, hsmul2, laplacian_regRadialPow (p - 2) hδ x,
    laplacian_regRadialPow (p - 4) hδ x]
  have hw : 0 < ‖x‖ ^ 2 + δ := by positivity
  have hexp : (‖x‖ ^ 2 + δ) ^ ((p - 2 - 4) / 2) =
      (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2) * (‖x‖ ^ 2 + δ) := by
    rw [← Real.rpow_add_one hw.ne']
    congr 1; ring
  have hexp4 : p - 4 - 4 = p - 8 := by ring
  rw [hexp, hexp4]
  ring

/-- **Pointwise biharmonic lower bound for $2 \le p \le 4$, $d \ge 2$.** -/
theorem biharmonic_regRadialPow_ge_of_le_four (hd : 2 ≤ finrank ℝ E) {p δ : ℝ}
    (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (hδ : 0 < δ) (x : E) :
    p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) *
        (‖x‖ ^ 2 + δ) ^ ((p - 4) / 2) ≤
      Δ (Δ (regRadialPow p δ : E → ℝ)) x := by
  have hd_r : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hw : 0 < ‖x‖ ^ 2 + δ := by positivity
  have hexp : (‖x‖ ^ 2 + δ) ^ ((p - 4) / 2) =
      (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2) * (‖x‖ ^ 2 + δ) ^ 2 := by
    rw [← Real.rpow_natCast (‖x‖ ^ 2 + δ) 2, ← Real.rpow_add hw]
    congr 1; push_cast; ring
  rw [laplacian_laplacian_regRadialPow p hδ x, hexp]
  have hfac_nonneg : 0 ≤ p * (p - 2) * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hw.le _)
  have hquad : (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) *
        (‖x‖ ^ 2 + δ) ^ 2 ≤
      (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) * ‖x‖ ^ 4 +
        2 * ((finrank ℝ E : ℝ) + 2) * (p + (finrank ℝ E : ℝ) - 4) * δ * ‖x‖ ^ 2 +
        (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * δ ^ 2 := by
    have hu : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    have h1 : 0 ≤ (4 - p) * (p + (finrank ℝ E : ℝ) - 4) * (2 * δ * ‖x‖ ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h2 : (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) ≤
        ((finrank ℝ E : ℝ) + 2) * (finrank ℝ E : ℝ) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h3 : 0 ≤ (((finrank ℝ E : ℝ) + 2) * (finrank ℝ E : ℝ) -
        (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4)) * δ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg δ)
    nlinarith
  calc p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) *
          ((‖x‖ ^ 2 + δ) ^ ((p - 8) / 2) * (‖x‖ ^ 2 + δ) ^ 2)
      = (p * (p - 2) * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2)) *
          ((p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) *
            (‖x‖ ^ 2 + δ) ^ 2) := by ring
    _ ≤ (p * (p - 2) * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2)) *
          ((p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) * ‖x‖ ^ 4 +
            2 * ((finrank ℝ E : ℝ) + 2) * (p + (finrank ℝ E : ℝ) - 4) * δ * ‖x‖ ^ 2 +
            (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hquad hfac_nonneg

/-- **Pointwise biharmonic lower bound for $p \ge 4$, $d \ge 2$.** -/
theorem biharmonic_regRadialPow_ge_of_four_le (hd : 2 ≤ finrank ℝ E) {p δ : ℝ}
    (hp4 : 4 ≤ p) (hδ : 0 < δ) (x : E) :
    p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) *
        ‖x‖ ^ 4 * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2) ≤
      Δ (Δ (regRadialPow p δ : E → ℝ)) x := by
  have hd_r : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hw : 0 < ‖x‖ ^ 2 + δ := by positivity
  rw [laplacian_laplacian_regRadialPow p hδ x]
  have hfac_nonneg : 0 ≤ p * (p - 2) * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hw.le _)
  have hextra : 0 ≤ 2 * ((finrank ℝ E : ℝ) + 2) * (p + (finrank ℝ E : ℝ) - 4) * δ * ‖x‖ ^ 2 +
      (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * δ ^ 2 := by
    have hp_d : 0 ≤ p + (finrank ℝ E : ℝ) - 4 := by linarith
    positivity
  calc p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) *
          ‖x‖ ^ 4 * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2)
      = (p * (p - 2) * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2)) *
          ((p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) * ‖x‖ ^ 4) := by ring
    _ ≤ (p * (p - 2) * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2)) *
          ((p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) * ‖x‖ ^ 4 +
            2 * ((finrank ℝ E : ℝ) + 2) * (p + (finrank ℝ E : ℝ) - 4) * δ * ‖x‖ ^ 2 +
            (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * δ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hfac_nonneg

/-- **Pointwise biharmonic nonnegativity for $p \ge 2$, $d \ge 2$.** -/
theorem biharmonic_regRadialPow_nonneg (hd : 2 ≤ finrank ℝ E) {p δ : ℝ}
    (hp2 : 2 ≤ p) (hδ : 0 < δ) (x : E) :
    0 ≤ Δ (Δ (regRadialPow p δ : E → ℝ)) x := by
  rcases le_or_gt p 4 with hp4 | hp4
  · have hd_r : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
    have hpd4 : 0 ≤ p + (finrank ℝ E : ℝ) - 4 := by linarith
    have hpd2 : 0 ≤ p + (finrank ℝ E : ℝ) - 2 := by linarith
    have hlo : 0 ≤ p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) *
        (‖x‖ ^ 2 + δ) ^ ((p - 4) / 2) := by positivity
    exact hlo.trans (biharmonic_regRadialPow_ge_of_le_four hd hp2 hp4 hδ x)
  · have hd_r : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
    have hpd4 : 0 ≤ p + (finrank ℝ E : ℝ) - 4 := by linarith
    have hpd2 : 0 ≤ p + (finrank ℝ E : ℝ) - 2 := by linarith
    have hlo : 0 ≤ p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) *
        ‖x‖ ^ 4 * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2) := by positivity
    exact hlo.trans (biharmonic_regRadialPow_ge_of_four_le hd hp4.le hδ x)

/-- **Pointwise biharmonic nonpositivity for $1 \le q \le 2$, $d \ge 3$.** -/
theorem biharmonic_regRadialPow_nonpos (hd : 3 ≤ finrank ℝ E) {q δ : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hδ : 0 < δ) (x : E) :
    Δ (Δ (regRadialPow q δ : E → ℝ)) x ≤ 0 := by
  have hd_r : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hw : 0 < ‖x‖ ^ 2 + δ := by positivity
  rw [laplacian_laplacian_regRadialPow q hδ x]
  have hfac_nonpos : q * (q - 2) * (‖x‖ ^ 2 + δ) ^ ((q - 8) / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (Real.rpow_nonneg hw.le _)
  have hbrack_nonneg : 0 ≤
      (q + (finrank ℝ E : ℝ) - 2) * (q + (finrank ℝ E : ℝ) - 4) * ‖x‖ ^ 4 +
        2 * ((finrank ℝ E : ℝ) + 2) * (q + (finrank ℝ E : ℝ) - 4) * δ * ‖x‖ ^ 2 +
        (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * δ ^ 2 := by
    have hqd4 : 0 ≤ q + (finrank ℝ E : ℝ) - 4 := by linarith
    have hqd2 : 0 ≤ q + (finrank ℝ E : ℝ) - 2 := by linarith
    positivity
  exact mul_nonpos_of_nonpos_of_nonneg hfac_nonpos hbrack_nonneg

/-- Pointwise subharmonicity of `regRadialPow` for $q \ge 0$, $d \ge 2$, $\delta > 0$. -/
theorem laplacian_regRadialPow_nonneg (hd : 2 ≤ finrank ℝ E) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (x : E) :
    0 ≤ Δ (regRadialPow q δ : E → ℝ) x := by
  have hd_r : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hqd2 : 0 ≤ q + (finrank ℝ E : ℝ) - 2 := by linarith
  rw [laplacian_regRadialPow q hδ x]
  positivity

end BiharmonicAndConvexity

end ProbabilityTheory
