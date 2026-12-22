module

public import PaperLib.Geometry.FractionalPerimeter.Basic
public import PaperLib.Geometry.SmoothBoundary.FirstVariation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Principal-Value Nonlocal Mean Curvature and Smooth-Domain Continuity

This module develops (under standard Lean axioms) the signed principal-value nonlocal `s`-mean
curvature, its symmetries, and its uniform boundary convergence, continuity, and `surfaceMeasure`
integrability on smooth bounded Euclidean domains in `TauCeti.PDE`.

## Main declarations

* `TauCeti.PDE.fractionalMeanCurvatureTrunc`, `TauCeti.PDE.HasFractionalMeanCurvatureAt`,
  `TauCeti.PDE.fractionalMeanCurvature`: truncated and principal-value nonlocal `s`-mean curvature
  with rigid-motion invariance, radial sphere constancy, complement negation, and dilation scaling.
* `TauCeti.PDE.hasFractionalMeanCurvatureAt_halfSpace_zero`,
  `TauCeti.PDE.fractionalMeanCurvature_halfSpace`: vanishing of nonlocal mean curvature on boundary
  hyperplanes of Euclidean half-spaces.
* `TauCeti.PDE.hasFractionalMeanCurvatureAt_of_isSmoothBoundedDomain`,
  `TauCeti.PDE.tendstoUniformlyOn_fractionalMeanCurvatureTrunc`,
  `TauCeti.PDE.tendstoUniformlyOn_integral_regularizedKernel_fractionalMeanCurvature`,
  `TauCeti.PDE.continuousOn_fractionalMeanCurvature`,
  `TauCeti.PDE.integrable_fractionalMeanCurvature`: principal-value existence, uniform boundary
  convergence (for both hard ball truncations and smooth regularized kernels), continuity along
  `frontier Ω`, and `surfaceMeasure` integrability on smooth bounded domains (`2 ≤ n`, `0 < s < 1`).

## References

* Vesa Julin, Giampiero Palatucci, *A counterexample to the fractional Michael-Simon
  inequality*, arXiv:2610.27973 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix NNReal Pointwise Real

namespace TauCeti.PDE

section DefinitionsAndSymmetries

variable {n : ℕ}

/-- Signed principal-value integrand truncated outside `Metric.ball x ε` for the nonlocal `s`-mean
curvature of `Ω ⊆ ℝⁿ` at `x`, with sign `+1` on `Ωᶜ` and `-1` on `Ω` so that Euclidean balls have
strictly positive nonlocal mean curvature. -/
def fractionalMeanCurvatureTrunc (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y in (Metric.ball x ε)ᶜ,
    (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) /
      ‖x - y‖ ^ ((n : ℝ) + s)

/-- Unfolding lemma for `fractionalMeanCurvatureTrunc`. -/
theorem fractionalMeanCurvatureTrunc_def (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fractionalMeanCurvatureTrunc s Ω ε x =
      ∫ y in (Metric.ball x ε)ᶜ,
        (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) /
          ‖x - y‖ ^ ((n : ℝ) + s) := by
  rw [fractionalMeanCurvatureTrunc]

/-- Predicate asserting that the principal-value nonlocal `s`-mean curvature of `Ω` at `x`
converges to `H` as `ε → 0⁺`. -/
def HasFractionalMeanCurvatureAt (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Filter.Tendsto (fun ε ↦ fractionalMeanCurvatureTrunc s Ω ε x) (𝓝[>] 0) (𝓝 H)

/-- Unfolding lemma for `HasFractionalMeanCurvatureAt`. -/
theorem hasFractionalMeanCurvatureAt_def (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFractionalMeanCurvatureAt s Ω H x ↔
      Filter.Tendsto (fun ε ↦ fractionalMeanCurvatureTrunc s Ω ε x) (𝓝[>] 0) (𝓝 H) := by
  rw [HasFractionalMeanCurvatureAt]

/-- Characterization of `HasFractionalMeanCurvatureAt` as a right-hand limit. -/
theorem hasFractionalMeanCurvatureAt_iff (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (H : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFractionalMeanCurvatureAt s Ω H x ↔
      Filter.Tendsto (fun ε ↦ fractionalMeanCurvatureTrunc s Ω ε x) (𝓝[>] 0) (𝓝 H) :=
  hasFractionalMeanCurvatureAt_def s Ω H x

/-- Principal-value nonlocal `s`-mean curvature of `Ω ⊆ ℝⁿ` at `x`, defined as the right-hand
limit of `fractionalMeanCurvatureTrunc s Ω ε x` as `ε → 0⁺`. -/
def fractionalMeanCurvature (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ fractionalMeanCurvatureTrunc s Ω ε x)

/-- Unfolding lemma for `fractionalMeanCurvature`. -/
theorem fractionalMeanCurvature_def (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    fractionalMeanCurvature s Ω x =
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ fractionalMeanCurvatureTrunc s Ω ε x) := by
  rw [fractionalMeanCurvature]

/-- When the principal-value limit `H` exists at `x`, `fractionalMeanCurvature s Ω x = H`. -/
theorem HasFractionalMeanCurvatureAt.fractionalMeanCurvature_eq {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasFractionalMeanCurvatureAt s Ω H x) :
    fractionalMeanCurvature s Ω x = H := by
  rw [fractionalMeanCurvature_def]
  exact Filter.Tendsto.limUnder_eq h

/-- Almost-everywhere set congruence for `fractionalMeanCurvatureTrunc`. -/
theorem fractionalMeanCurvatureTrunc_congr_ae (s : ℝ) {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω₁ =ᵐ[volume] Ω₂) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalMeanCurvatureTrunc s Ω₁ ε x = fractionalMeanCurvatureTrunc s Ω₂ ε x := by
  rw [fractionalMeanCurvatureTrunc_def, fractionalMeanCurvatureTrunc_def]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ (1 : ℝ)) hΩ,
    indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ (1 : ℝ)) hΩ.compl] with y hy₁ hy₂
  rw [hy₁, hy₂]

/-- Almost-everywhere set congruence for `HasFractionalMeanCurvatureAt`. -/
theorem hasFractionalMeanCurvatureAt_congr_ae {s : ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω₁ =ᵐ[volume] Ω₂) {H : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    HasFractionalMeanCurvatureAt s Ω₁ H x ↔ HasFractionalMeanCurvatureAt s Ω₂ H x := by
  simp_rw [hasFractionalMeanCurvatureAt_iff, fractionalMeanCurvatureTrunc_congr_ae s hΩ]

/-- Almost-everywhere set congruence for `fractionalMeanCurvature`. -/
theorem fractionalMeanCurvature_congr_ae (s : ℝ) {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω₁ =ᵐ[volume] Ω₂) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalMeanCurvature s Ω₁ x = fractionalMeanCurvature s Ω₂ x := by
  simp_rw [fractionalMeanCurvature_def, fractionalMeanCurvatureTrunc_congr_ae s hΩ]

/-- Complementing `Ω` negates `fractionalMeanCurvatureTrunc`. -/
@[simp, grind =]
theorem fractionalMeanCurvatureTrunc_compl (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fractionalMeanCurvatureTrunc s Ωᶜ ε x = -fractionalMeanCurvatureTrunc s Ω ε x := by
  rw [fractionalMeanCurvatureTrunc_def, fractionalMeanCurvatureTrunc_def, compl_compl,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
  ring

/-- Complementing `Ω` negates `HasFractionalMeanCurvatureAt`. -/
theorem HasFractionalMeanCurvatureAt.compl {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : HasFractionalMeanCurvatureAt s Ω H x) :
    HasFractionalMeanCurvatureAt s Ωᶜ (-H) x := by
  rw [hasFractionalMeanCurvatureAt_iff]
  simp_rw [fractionalMeanCurvatureTrunc_compl]
  exact h.neg

/-- Complementing `Ω` negates `fractionalMeanCurvature` when the principal-value limit exists. -/
theorem fractionalMeanCurvature_compl {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : HasFractionalMeanCurvatureAt s Ω H x) :
    fractionalMeanCurvature s Ωᶜ x = -fractionalMeanCurvature s Ω x := by
  rw [h.compl.fractionalMeanCurvature_eq, h.fractionalMeanCurvature_eq]

/-- Rigid-motion invariance of `fractionalMeanCurvatureTrunc` under `ℝⁿ ≃ᵃⁱ[ℝ] ℝⁿ`. -/
@[simp, grind =]
theorem fractionalMeanCurvatureTrunc_affineIsometryEquiv_image (s : ℝ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalMeanCurvatureTrunc s (e '' Ω) ε (e x) = fractionalMeanCurvatureTrunc s Ω ε x := by
  have hpres : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hpre_ball : e ⁻¹' (Metric.ball (e x) ε)ᶜ = (Metric.ball x ε)ᶜ := by
    ext y; simp [e.dist_map]
  have hcompl_img : (e '' Ω)ᶜ = e '' Ωᶜ := (Set.image_compl_eq e.bijective).symm
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ((e '' Ω)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y - (e '' Ω).indicator (fun _ ↦ (1 : ℝ)) y) /
      ‖e x - y‖ ^ ((n : ℝ) + s)
  have hchg : ∫ y in (Metric.ball (e x) ε)ᶜ, g y = ∫ y in e ⁻¹' (Metric.ball (e x) ε)ᶜ, g (e y) :=
    (hpres.setIntegral_preimage_emb hemb g (Metric.ball (e x) ε)ᶜ).symm
  rw [fractionalMeanCurvatureTrunc_def, fractionalMeanCurvatureTrunc_def]
  change ∫ y in (Metric.ball (e x) ε)ᶜ, g y = _
  rw [hchg, hpre_ball]
  refine setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
  dsimp only [g]
  have hind1 : (e '' Ω)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (e y) = Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y := by
    rw [hcompl_img]; by_cases hy : y ∈ Ωᶜ <;> simp [hy, e.injective.mem_set_image]
  have hind2 : (e '' Ω).indicator (fun _ ↦ (1 : ℝ)) (e y) = Ω.indicator (fun _ ↦ (1 : ℝ)) y := by
    by_cases hy : y ∈ Ω <;> simp [hy, e.injective.mem_set_image]
  have hnorm : ‖e x - e y‖ = ‖x - y‖ := by rw [← dist_eq_norm, ← dist_eq_norm, e.dist_map]
  rw [hind1, hind2, hnorm]

/-- Rigid-motion invariance of `HasFractionalMeanCurvatureAt` under `ℝⁿ ≃ᵃⁱ[ℝ] ℝⁿ`. -/
@[grind =]
theorem hasFractionalMeanCurvatureAt_affineIsometryEquiv_image_iff (s : ℝ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (H : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFractionalMeanCurvatureAt s (e '' Ω) H (e x) ↔ HasFractionalMeanCurvatureAt s Ω H x := by
  simp_rw [hasFractionalMeanCurvatureAt_iff, fractionalMeanCurvatureTrunc_affineIsometryEquiv_image]

/-- Rigid-motion invariance of `fractionalMeanCurvature` under `ℝⁿ ≃ᵃⁱ[ℝ] ℝⁿ`. -/
@[simp, grind =]
theorem fractionalMeanCurvature_affineIsometryEquiv_image (s : ℝ)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalMeanCurvature s (e '' Ω) (e x) = fractionalMeanCurvature s Ω x := by
  simp_rw [fractionalMeanCurvature_def, fractionalMeanCurvatureTrunc_affineIsometryEquiv_image]

/-- On any radially symmetric set `Ω ⊆ ℝⁿ`, `fractionalMeanCurvature s Ω` is constant along every
centered sphere `Metric.sphere 0 r`. -/
theorem fractionalMeanCurvature_eq_on_sphere_of_radial (s : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hrad : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = ‖y‖ → (x ∈ Ω ↔ y ∈ Ω)) {r : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r) :
    fractionalMeanCurvature s Ω x = fractionalMeanCurvature s Ω y := by
  have hnorm : ‖x‖ = ‖y‖ := by
    rw [mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hy]
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (x - y))ᗮ
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) := R.toAffineIsometryEquiv
  have hex : e x = y := Submodule.reflection_sub hnorm
  have himg : e '' Ω = Ω := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hrad w (R w) (R.norm_map w).symm).mp hw
    · intro hz
      exact ⟨R.symm z, (hrad z (R.symm z) (R.symm.norm_map z).symm).mp hz, R.apply_symm_apply z⟩
  calc
    fractionalMeanCurvature s Ω x = fractionalMeanCurvature s (e '' Ω) (e x) :=
      (fractionalMeanCurvature_affineIsometryEquiv_image s e Ω x).symm
    _ = fractionalMeanCurvature s Ω y := by rw [himg, hex]

/-- Positive dilation scaling for `fractionalMeanCurvatureTrunc`:
`fractionalMeanCurvatureTrunc s (r • Ω) (r * ε) (r • x) =
  r ^ (-s) * fractionalMeanCurvatureTrunc s Ω ε x` for `0 < r`. -/
theorem fractionalMeanCurvatureTrunc_smul (s : ℝ) {r : ℝ} (hr : 0 < r)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalMeanCurvatureTrunc s (r • Ω) (r * ε) (r • x) =
      r ^ (-s) * fractionalMeanCurvatureTrunc s Ω ε x := by
  let f : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have hf_apply : ∀ z, f z = r • z := fun _ ↦ rfl
  have hemb : MeasurableEmbedding f := f.measurableEmbedding
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hmap : Measure.map f (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal ((r ^ n)⁻¹) • volume := by
    change Measure.map (r • ·) volume = _
    rw [Measure.map_addHaar_smul _ hr.ne', hfin, abs_inv, abs_pow, abs_of_nonneg hr.le]
  have hpre : f ⁻¹' (Metric.ball (r • x) (r * ε))ᶜ = (Metric.ball x ε)ᶜ := by
    ext y
    simp only [hf_apply, mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]
  have hpos_rn : 0 < r ^ n := pow_pos hr n
  have hrestrict : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Metric.ball (r • x) (r * ε))ᶜ =
      ENNReal.ofReal (r ^ n) • ((volume.restrict (Metric.ball x ε)ᶜ).map f) := by
    have hmapS : ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball x ε)ᶜ).map f =
        ENNReal.ofReal ((r ^ n)⁻¹) • (volume.restrict (Metric.ball (r • x) (r * ε))ᶜ) := by
      calc
        (volume.restrict (Metric.ball x ε)ᶜ).map f
            = (volume.restrict (f ⁻¹' (Metric.ball (r • x) (r * ε))ᶜ)).map f := by rw [hpre]
        _ = (Measure.map f volume).restrict (Metric.ball (r • x) (r * ε))ᶜ :=
              (hemb.restrict_map _ _).symm
        _ = ENNReal.ofReal ((r ^ n)⁻¹) • (volume.restrict (Metric.ball (r • x) (r * ε))ᶜ) := by
            rw [hmap, Measure.restrict_smul]
    rw [hmapS, smul_smul, ← ENNReal.ofReal_mul hpos_rn.le, mul_inv_cancel₀ hpos_rn.ne',
      ENNReal.ofReal_one, one_smul]
  have hcompl_smul : (r • Ω)ᶜ = r • Ωᶜ := by
    ext y
    refine ⟨fun hy ↦ Set.mem_smul_set.mpr ⟨r⁻¹ • y,
        fun h ↦ hy (Set.mem_smul_set.mpr ⟨r⁻¹ • y, h, smul_inv_smul₀ hr.ne' y⟩),
        smul_inv_smul₀ hr.ne' y⟩, ?_⟩
    rintro hy ⟨w, hw, hwz⟩
    rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
    exact hz ((smul_right_injective _ hr.ne' hwz.symm) ▸ hw)
  rw [fractionalMeanCurvatureTrunc_def, hrestrict, integral_smul_measure, hemb.integral_map,
    ENNReal.toReal_ofReal hpos_rn.le, smul_eq_mul, ← integral_const_mul,
    fractionalMeanCurvatureTrunc_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
  have hind1 : (r • Ω)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (r • y) = Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y := by
    rw [hcompl_smul]
    by_cases hy : y ∈ Ωᶜ
    · rw [indicator_of_mem (Set.smul_mem_smul_set hy), indicator_of_mem hy]
    · have hnot : r • y ∉ r • Ωᶜ := fun hmem ↦ by
        rcases Set.mem_smul_set.mp hmem with ⟨z, hz, hzy⟩
        exact hy ((smul_right_injective _ hr.ne' hzy) ▸ hz)
      rw [indicator_of_notMem hnot, indicator_of_notMem hy]
  have hind2 : (r • Ω).indicator (fun _ ↦ (1 : ℝ)) (r • y) = Ω.indicator (fun _ ↦ (1 : ℝ)) y := by
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem (Set.smul_mem_smul_set hy), indicator_of_mem hy]
    · have hnot : r • y ∉ r • Ω := fun hmem ↦ by
        rcases Set.mem_smul_set.mp hmem with ⟨z, hz, hzy⟩
        exact hy ((smul_right_injective _ hr.ne' hzy) ▸ hz)
      rw [indicator_of_notMem hnot, indicator_of_notMem hy]
  simp only [hf_apply, hind1, hind2, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  by_cases hxy : ‖x - y‖ = 0
  · rcases eq_or_ne ((n : ℝ) + s) 0 with h0 | hne
    · have hs_eq : -s = (n : ℝ) := by linarith
      rw [h0, Real.rpow_zero, Real.rpow_zero, hs_eq, Real.rpow_natCast]
    · simp [hxy, Real.zero_rpow hne]
  · have hpos_xy : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    rw [Real.mul_rpow hr.le hpos_xy.le, ← Real.rpow_natCast r n]
    have hpow : r ^ (n : ℝ) * (r ^ ((n : ℝ) + s))⁻¹ = r ^ (-s) := by
      rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]; congr 1; ring
    calc
      r ^ (n : ℝ) * ((Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) /
          (r ^ ((n : ℝ) + s) * ‖x - y‖ ^ ((n : ℝ) + s)))
        = (r ^ (n : ℝ) * (r ^ ((n : ℝ) + s))⁻¹) *
            ((Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) /
              ‖x - y‖ ^ ((n : ℝ) + s)) := by ring
      _ = r ^ (-s) * ((Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) /
            ‖x - y‖ ^ ((n : ℝ) + s)) := by rw [hpow]

/-- Positive dilation scaling for `HasFractionalMeanCurvatureAt`. -/
theorem HasFractionalMeanCurvatureAt.smul {s r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasFractionalMeanCurvatureAt s Ω H x) :
    HasFractionalMeanCurvatureAt s (r • Ω) (r ^ (-s) * H) (r • x) := by
  rw [hasFractionalMeanCurvatureAt_iff]
  have hcomp : Filter.Tendsto (fun δ : ℝ ↦ r⁻¹ * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun δ : ℝ ↦ r⁻¹ * δ) := continuous_const.mul continuous_id
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos (inv_pos.mpr hr) hδ
  refine ((h.const_mul (r ^ (-s))).comp hcomp).congr fun δ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← fractionalMeanCurvatureTrunc_smul s hr Ω (r⁻¹ * δ) x, mul_inv_cancel_left₀ hr.ne']

/-- Positive dilation scaling for `fractionalMeanCurvature` when the principal-value limit exists:
`fractionalMeanCurvature s (r • Ω) (r • x) = r ^ (-s) * fractionalMeanCurvature s Ω x`
for `0 < r`. -/
theorem fractionalMeanCurvature_smul {s r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {H : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasFractionalMeanCurvatureAt s Ω H x) :
    fractionalMeanCurvature s (r • Ω) (r • x) = r ^ (-s) * fractionalMeanCurvature s Ω x := by
  rw [h.fractionalMeanCurvature_eq, (h.smul hr).fractionalMeanCurvature_eq]

end DefinitionsAndSymmetries

/-! ### Half-Space Cancellation and Smooth-Domain Principal-Value Convergence -/

section SmoothDomainCurvature

variable {n : ℕ}

/-- Signed indicator `Ωᶜ.indicator 1 - Ω.indicator 1` (`+1` outside `Ω`, `-1` inside `Ω`). -/
private def signedExtIndicator {α : Type*} (Ω : Set α) (y : α) : ℝ :=
  Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y

private lemma signedExtIndicator_of_mem {α : Type*} {Ω : Set α} {y : α} (hy : y ∈ Ω) :
    signedExtIndicator Ω y = -1 := by simp [signedExtIndicator, hy]

private lemma signedExtIndicator_of_notMem {α : Type*} {Ω : Set α} {y : α} (hy : y ∉ Ω) :
    signedExtIndicator Ω y = 1 := by simp [signedExtIndicator, hy]

private lemma abs_signedExtIndicator_eq_one {α : Type*} (Ω : Set α) (y : α) :
    |signedExtIndicator Ω y| = 1 := by
  by_cases hy : y ∈ Ω <;> simp [signedExtIndicator, hy]

private lemma measurable_signedExtIndicator {α : Type*} [MeasurableSpace α] {Ω : Set α}
    (hΩ : MeasurableSet Ω) : Measurable (signedExtIndicator Ω) :=
  (measurable_const.indicator hΩ.compl).sub (measurable_const.indicator hΩ)

/-- Point reflection `y ↦ 2 • p - y` about `p` as an affine isometry equivalence of `ℝⁿ`. -/
private def pointReflectionEquiv (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (AffineIsometryEquiv.vaddConst ℝ (-p)).trans
    ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ p))

private lemma pointReflectionEquiv_apply (p y : EuclideanSpace ℝ (Fin n)) :
    pointReflectionEquiv p y = (2 : ℝ) • p - y := by
  change -(y + -p) + p = (2 : ℝ) • p - y
  rw [two_smul]; abel

private lemma signedExtIndicator_halfSpace_pointReflection {u p : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      signedExtIndicator {z | 0 < ⟪u, z - p⟫_ℝ} (pointReflectionEquiv p y) =
        -signedExtIndicator {z | 0 < ⟪u, z - p⟫_ℝ} y := by
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))) {y | ⟪y, u⟫_ℝ = ⟪p, u⟫_ℝ} = 0 :=
    Measure.addHaar_setOf_inner_eq volume hu ⟪p, u⟫_ℝ
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  have hne : ⟪u, y - p⟫_ℝ ≠ 0 := by
    intro h0
    apply hy
    have h1 : ⟪y - p, u⟫_ℝ = 0 := by rwa [real_inner_comm]
    rw [inner_sub_left] at h1
    change ⟪y, u⟫_ℝ = ⟪p, u⟫_ℝ
    linarith
  have hrefl_inner : ⟪u, pointReflectionEquiv p y - p⟫_ℝ = -⟪u, y - p⟫_ℝ := by
    rw [pointReflectionEquiv_apply, show (2 : ℝ) • p - y - p = -(y - p) by rw [two_smul]; abel,
      inner_neg_right]
  rcases lt_trichotomy 0 ⟪u, y - p⟫_ℝ with hpos | hzero | hneg
  · have hnot : pointReflectionEquiv p y ∉ {z | 0 < ⟪u, z - p⟫_ℝ} := by
      simp only [mem_ofPred_eq, hrefl_inner, not_lt]; linarith
    rw [signedExtIndicator_of_notMem hnot, signedExtIndicator_of_mem hpos]; ring
  · exact absurd hzero.symm hne
  · have hmem : pointReflectionEquiv p y ∈ {z | 0 < ⟪u, z - p⟫_ℝ} := by
      simp only [mem_ofPred_eq, hrefl_inner]; linarith
    have hnot : y ∉ {z | 0 < ⟪u, z - p⟫_ℝ} := by
      simp only [mem_ofPred_eq, not_lt]; exact hneg.le
    rw [signedExtIndicator_of_mem hmem, signedExtIndicator_of_notMem hnot]

/-- Antisymmetric cancellation of any radially symmetric weight against the half-space signed
indicator on any set invariant under point reflection about `p`. -/
private theorem setIntegral_halfSpace_radial_eq_zero {u p : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_inv : (pointReflectionEquiv p) ⁻¹' S = S) (k : ℝ → ℝ) :
    ∫ y in S, signedExtIndicator {z | 0 < ⟪u, z - p⟫_ℝ} y * k ‖p - y‖ = 0 := by
  let R := pointReflectionEquiv p
  have hpres : MeasurePreserving R volume volume := R.measurePreserving
  have hemb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ signedExtIndicator {z | 0 < ⟪u, z - p⟫_ℝ} y * k ‖p - y‖
  have hchg : ∫ y in S, g y = ∫ y in R ⁻¹' S, g (R y) :=
    (hpres.setIntegral_preimage_emb hemb g S).symm
  rw [hS_inv] at hchg
  have hae : (fun y ↦ g (R y)) =ᵐ[volume.restrict S] fun y ↦ -g y := by
    filter_upwards [ae_restrict_of_ae (signedExtIndicator_halfSpace_pointReflection hu)] with y hy
    have hnorm : ‖p - R y‖ = ‖p - y‖ := by
      rw [pointReflectionEquiv_apply,
        show p - ((2 : ℝ) • p - y) = y - p by rw [two_smul]; abel, norm_sub_rev]
    dsimp only [g]
    rw [hy, hnorm, neg_mul]
  have hneg : ∫ y in S, g y = -∫ y in S, g y := by
    calc
      ∫ y in S, g y = ∫ y in S, g (R y) := hchg
      _ = ∫ y in S, -g y := integral_congr_ae hae
      _ = -∫ y in S, g y := integral_neg g
  linarith

/-- Pointwise principal-value vanishing on boundary hyperplanes: for every unit vector `u`
(`‖u‖ = 1`), `0 < s`, and `x` with `⟪u, x⟫_ℝ = c`, the open half-space `{y | ⟪u, y⟫_ℝ < c}` has
principal-value nonlocal `s`-mean curvature `0` at `x`. -/
theorem hasFractionalMeanCurvatureAt_halfSpace_zero {s : ℝ} (hs : 0 < s)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {c : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ⟪u, x⟫_ℝ = c) :
    HasFractionalMeanCurvatureAt s {y | ⟪u, y⟫_ℝ < c} 0 x := by
  have _ := hs
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  rw [hasFractionalMeanCurvatureAt_iff]
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hset : {y | ⟪u, y⟫_ℝ < c} = {y | 0 < ⟪-u, y - x⟫_ℝ} := by
    ext y
    simp only [mem_ofPred_eq, inner_neg_left, inner_sub_right, hx]
    constructor <;> intro h <;> linarith
  have hinv : (pointReflectionEquiv x) ⁻¹' (Metric.ball x ε)ᶜ = (Metric.ball x ε)ᶜ := by
    ext y
    simp only [mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm, pointReflectionEquiv_apply,
      show (2 : ℝ) • x - y - x = -(y - x) by rw [two_smul]; abel, norm_neg]
  symm
  rw [fractionalMeanCurvatureTrunc_def, hset]
  have h0 := setIntegral_halfSpace_radial_eq_zero (neg_ne_zero.mpr hu0) hinv
    (fun r ↦ (r ^ ((n : ℝ) + s))⁻¹)
  simpa only [signedExtIndicator, div_eq_mul_inv] using h0

/-- Evaluation of `fractionalMeanCurvature` on the boundary hyperplane `{y | ⟪u, y⟫_ℝ = c}` of an
open half-space `{y | ⟪u, y⟫_ℝ < c}` (`0 < s`, `‖u‖ = 1`). -/
theorem fractionalMeanCurvature_halfSpace {s : ℝ} (hs : 0 < s)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {c : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ⟪u, x⟫_ℝ = c) :
    fractionalMeanCurvature s {y | ⟪u, y⟫_ℝ < c} x = 0 :=
  (hasFractionalMeanCurvatureAt_halfSpace_zero hs hu hx).fractionalMeanCurvature_eq

private lemma nontrivial_euclid_of_pos (hn : 1 ≤ n) : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h⟩

private lemma integrableOn_norm_sub_rpow_compl_ball (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (-((n : ℝ) + s)))
      (Metric.ball x R)ᶜ volume := by
  have := nontrivial_euclid_of_pos hn
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x
  have hemb := (MeasurableEquiv.addRight x :
    EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
  have hsub : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 2))ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right, not_lt, not_le] at hz ⊢
    linarith
  have hint0 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-((n : ℝ) + s)))
      (Metric.ball 0 R)ᶜ volume := by
    refine IntegrableOn.mono_set ?_ hsub
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (half_pos hR), hfin]
    linarith
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ z + x) ⁻¹' (Metric.ball x R)ᶜ =
      (Metric.ball 0 R)ᶜ := by ext z; simp [mem_ball]
  rw [← hpres.integrableOn_comp_preimage hemb, hpre]
  exact hint0.congr_fun (fun z _ ↦ by simp [norm_neg]) measurableSet_ball.compl

private lemma volume_frontier_eq_zero_of_isSmoothBoundedDomain (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    volume (frontier Ω) = 0 := by
  have hlt : μHE[n - 1] (frontier Ω) < ⊤ := by
    simpa [surfaceMeasure_def] using surfaceMeasure_lt_top hn hΩ
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 1 < n) (frontier Ω))
    |>.resolve_right hlt.ne

/-- Continuity of `x ↦ fractionalMeanCurvatureTrunc s Ω ε x` on `ℝⁿ` for every fixed `ε > 0`
(`n ≥ 1`, `s > 0`, measurable `Ω`). -/
private theorem continuous_fractionalMeanCurvatureTrunc (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fractionalMeanCurvatureTrunc s Ω ε) := by
  classical
  have := nontrivial_euclid_of_pos hn
  rw [continuous_iff_continuousAt]
  intro x₀
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun x y ↦
    (Metric.ball x ε)ᶜ.indicator
      (fun z ↦ signedExtIndicator Ω z / ‖x - z‖ ^ ((n : ℝ) + s)) y
  have hF_eq : ∀ x, fractionalMeanCurvatureTrunc s Ω ε x = ∫ y, F x y := fun x ↦ by
    rw [fractionalMeanCurvatureTrunc_def, ← integral_indicator measurableSet_ball.compl]; rfl
  rw [funext hF_eq]
  let c₂ : ℝ := 2 ^ ((n : ℝ) + s)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (Metric.ball x₀ (3 * ε / 4)).indicator (fun _ ↦ (ε / 2) ^ (-((n : ℝ) + s))) y +
      (Metric.ball x₀ (3 * ε / 4))ᶜ.indicator (fun z ↦ c₂ * ‖x₀ - z‖ ^ (-((n : ℝ) + s))) y
  have hbound_int : Integrable bound volume := by
    have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (ε / 2) ^ (-((n : ℝ) + s)))
        (Metric.ball x₀ (3 * ε / 4)) volume :=
      integrableOn_const (hs := measure_ball_ne_top)
    have h2 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ c₂ * ‖x₀ - z‖ ^ (-((n : ℝ) + s)))
        (Metric.ball x₀ (3 * ε / 4))ᶜ volume :=
      (integrableOn_norm_sub_rpow_compl_ball hn hs x₀ (by positivity)).const_mul c₂
    exact (integrable_indicator_iff measurableSet_ball |>.mpr h1).add
      (integrable_indicator_iff measurableSet_ball.compl |>.mpr h2)
  refine continuousAt_of_dominated ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    refine (Measurable.indicator ?_ measurableSet_ball.compl).aestronglyMeasurable
    exact (measurable_signedExtIndicator hΩ).div
      (((continuous_const.sub continuous_id).norm.measurable).pow_const _)
  · filter_upwards [Metric.ball_mem_nhds x₀ (by positivity : 0 < ε / 4)] with x hx
    refine Filter.Eventually.of_forall fun y ↦ ?_
    dsimp only [F, bound]
    by_cases hy : y ∈ (Metric.ball x ε)ᶜ
    · rw [indicator_of_mem hy]
      have hxy_ge : ε ≤ ‖x - y‖ := by
        rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hε hxy_ge
      rw [norm_div, Real.norm_eq_abs (signedExtIndicator Ω y), abs_signedExtIndicator_eq_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hxy_pos.le _), one_div,
        ← Real.rpow_neg hxy_pos.le]
      by_cases hyb : y ∈ Metric.ball x₀ (3 * ε / 4)
      · rw [indicator_of_mem hyb, indicator_of_notMem (notMem_compl_iff.mpr hyb), add_zero]
        exact Real.rpow_le_rpow_of_nonpos (half_pos hε) (by linarith) (by linarith)
      · rw [indicator_of_notMem hyb, indicator_of_mem (mem_compl hyb), zero_add]
        have hx0y : 3 * ε / 4 ≤ ‖x₀ - y‖ := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hyb; exact hyb
        have hx0y_pos : 0 < ‖x₀ - y‖ := by linarith
        have hdx : ‖x - x₀‖ < ε / 4 := by simpa [mem_ball, dist_eq_norm] using hx
        have hcmp : ‖x₀ - y‖ / 2 ≤ ‖x - y‖ := by
          have htri := norm_sub_le_norm_sub_add_norm_sub x₀ x y
          rw [norm_sub_rev x₀ x] at htri; linarith
        calc
          ‖x - y‖ ^ (-((n : ℝ) + s))
              ≤ (‖x₀ - y‖ / 2) ^ (-((n : ℝ) + s)) :=
                Real.rpow_le_rpow_of_nonpos (half_pos hx0y_pos) hcmp (by linarith)
          _ = c₂ * ‖x₀ - y‖ ^ (-((n : ℝ) + s)) := by
                dsimp only [c₂]
                rw [Real.div_rpow hx0y_pos.le zero_le_two, Real.rpow_neg hx0y_pos.le,
                  Real.rpow_neg zero_le_two, div_eq_mul_inv, inv_inv, mul_comm]
    · rw [indicator_of_notMem hy, norm_zero]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) y)
        (indicator_nonneg (fun _ _ ↦ mul_nonneg (by positivity)
          (Real.rpow_nonneg (norm_nonneg _) _)) y)
  · have hsphere_null : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.sphere x₀ ε) = 0 :=
      Measure.addHaar_sphere volume x₀ ε
    filter_upwards [compl_mem_ae_iff.mpr hsphere_null] with y hy
    rcases lt_trichotomy (dist y x₀) ε with hlt | heq | hgt
    · have hev : (fun x ↦ F x y) =ᶠ[𝓝 x₀] 0 := by
        have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ dist y x) :=
          continuous_const.dist continuous_id
        filter_upwards [hcont.tendsto x₀ (Iio_mem_nhds hlt)] with x hx
        exact indicator_of_notMem (by simpa [mem_compl_iff, mem_ball, dist_comm] using hx) _
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
    · exact absurd heq hy
    · have hyx₀ : x₀ - y ≠ 0 := sub_ne_zero.mpr (by
        intro h; subst h; simp only [dist_self] at hgt; linarith)
      have hev : (fun x ↦ F x y) =ᶠ[𝓝 x₀]
          fun x ↦ signedExtIndicator Ω y / ‖x - y‖ ^ ((n : ℝ) + s) := by
        have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ dist y x) :=
          continuous_const.dist continuous_id
        filter_upwards [hcont.tendsto x₀ (Ioi_mem_nhds hgt)] with x hx
        have hgt_x : ε < dist y x := hx
        have hmem : y ∈ (Metric.ball x ε)ᶜ := by
          rw [mem_compl_iff, mem_ball, not_lt]; exact hgt_x.le
        exact indicator_of_mem hmem _
      have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦
          signedExtIndicator Ω y / ‖x - y‖ ^ ((n : ℝ) + s)) x₀ := by
        refine continuousAt_const.div ?_
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr hyx₀) _).ne'
        exact ((continuous_id.sub continuous_const).norm.continuousAt).rpow_const
          (Or.inl (norm_ne_zero_iff.mpr hyx₀))
      exact hc.congr hev.symm

/-- Cusp integral estimate in normal coordinates `WithLp 2 (ℝ × ℝ^{n-1})`: for `2 ≤ n`, `0 < s < 1`,
`M > 0`, and `0 < δ ≤ (4 * (M + 1))⁻¹`, the singular weight `‖z‖ ^ (-(n + s))` over the quadratic
cusp `{z ∈ ball 0 δ | |z.1| ≤ M * ‖z‖ ^ 2}` is integrable and bounded by `C * δ ^ (1 - s)`. -/
private theorem setLIntegral_cusp_norm_rpow_le (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {M δ : ℝ} (hM : 0 < M) (hδ0 : 0 < δ) (hδM : δ ≤ (4 * (M + 1))⁻¹) :
    ∫⁻ z in {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) |
        ‖z‖ < δ ∧ |(WithLp.ofLp z).1| ≤ M * ‖z‖ ^ 2},
        ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + s))) ≤
      ENNReal.ofReal (4 * M * ((n - 1 : ℕ) : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) / (1 - s) *
        δ ^ (1 - s)) := by
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  have : Nontrivial E' := nontrivial_euclid_of_pos (by omega)
  have hfinE' : Module.finrank ℝ E' = n - 1 := finrank_euclideanSpace_fin
  let cusp : Set (ℝ × E') :=
    {q : ℝ × E' | q.1 ^ 2 + ‖q.2‖ ^ 2 < δ ^ 2 ∧ |q.1| ≤ M * (q.1 ^ 2 + ‖q.2‖ ^ 2)}
  let cusp2 : Set (ℝ × E') :=
    {q : ℝ × E' | ‖q.2‖ < δ ∧ |q.1| ≤ 2 * M * ‖q.2‖ ^ 2}
  have hcusp_sub : cusp ⊆ cusp2 := by
    rintro ⟨t, w⟩ ⟨hnorm, ht⟩
    have hw_lt : ‖w‖ < δ := by
      have : ‖w‖ ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith [norm_nonneg w]
    have ht_lt : |t| < δ := by
      have : |t| ^ 2 < δ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ‖w‖]
      nlinarith [abs_nonneg t]
    have hMδ : M * δ ≤ 1 / 2 := by
      have h1 : 4 * (M + 1) * δ ≤ 1 := (mul_le_mul_of_nonneg_left hδM (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))
      nlinarith
    have ht2 : M * t ^ 2 ≤ |t| / 2 := by
      rw [← sq_abs, sq]
      calc
        M * (|t| * |t|) = (M * |t|) * |t| := by ring
        _ ≤ (M * δ) * |t| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_lt.le hM.le) (abs_nonneg t)
        _ ≤ (1 / 2) * |t| := mul_le_mul_of_nonneg_right hMδ (abs_nonneg t)
        _ = |t| / 2 := by ring
    exact ⟨hw_lt, by linarith⟩
  have hpres : MeasurePreserving (@WithLp.ofLp 2 (ℝ × E')) volume volume :=
    WithLp.volume_preserving_ofLp ℝ E'
  have hemb : MeasurableEmbedding (@WithLp.ofLp 2 (ℝ × E')) :=
    (WithLp.homeomorphProd 2 ℝ E').measurableEmbedding
  have hnsq_lem : ∀ z : WithLp 2 (ℝ × E'),
      ‖z‖ ^ 2 = (WithLp.ofLp z).1 ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 := fun z ↦ by
    have h := WithLp.prod_norm_sq_eq_of_L2 (x := z)
    rw [Real.norm_eq_abs, sq_abs] at h
    exact h
  have hpre : (@WithLp.ofLp 2 (ℝ × E')) ⁻¹' cusp =
      {z : WithLp 2 (ℝ × E') | ‖z‖ < δ ∧ |(WithLp.ofLp z).1| ≤ M * ‖z‖ ^ 2} := by
    ext z
    simp only [cusp, mem_preimage, mem_ofPred_eq, ← hnsq_lem z]
    refine and_congr ?_ Iff.rfl
    exact ⟨fun h ↦ by nlinarith [norm_nonneg z],
      fun h ↦ pow_lt_pow_left₀ h (norm_nonneg z) two_ne_zero⟩
  have hmeas_fn : Measurable (fun q : ℝ × E' ↦
      ENNReal.ofReal ((Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2)) ^ (-((n : ℝ) + s)))) :=
    ((((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)).sqrt.measurable).pow_const _
      |>.ennreal_ofReal)
  have hmeas_cusp2 : MeasurableSet cusp2 :=
    (measurableSet_lt measurable_snd.norm measurable_const).inter
      (measurableSet_le (continuous_abs.comp continuous_fst).measurable
        ((continuous_const.mul (continuous_snd.norm.pow 2)).measurable))
  have htrans :
      ∫⁻ z in {z : WithLp 2 (ℝ × E') | ‖z‖ < δ ∧ |(WithLp.ofLp z).1| ≤ M * ‖z‖ ^ 2},
          ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + s))) =
        ∫⁻ q in cusp, ENNReal.ofReal ((Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2)) ^ (-((n : ℝ) + s))) := by
    rw [← hpre, ← hpres.setLIntegral_comp_preimage_emb hemb]
    refine lintegral_congr fun z ↦ ?_
    have hnorm : ‖z‖ = Real.sqrt ((WithLp.ofLp z).1 ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg z), hnsq_lem z]
    rw [hnorm]
  rw [htrans]
  have hdom :
      ∫⁻ q in cusp, ENNReal.ofReal ((Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2)) ^ (-((n : ℝ) + s))) ≤
        ∫⁻ q in cusp2, ENNReal.ofReal (‖q.2‖ ^ (-((n : ℝ) + s))) := by
    refine (lintegral_mono_set hcusp_sub).trans ?_
    have hw0 : (volume : Measure E') ({0} : Set E') = 0 := measure_singleton 0
    have hprod0 : (volume : Measure (ℝ × E')) (Set.univ ×ˢ ({0} : Set E')) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hw0, mul_zero]
    have hmeas_rhs : Measurable (fun q : ℝ × E' ↦ ENNReal.ofReal (‖q.2‖ ^ (-((n : ℝ) + s)))) :=
      ((measurable_snd.norm).pow_const _).ennreal_ofReal
    refine setLIntegral_mono_ae hmeas_rhs.aemeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr hprod0] with q hq _
    have hw_ne : q.2 ≠ 0 := fun h ↦ hq ⟨trivial, h⟩
    have hw_pos : 0 < ‖q.2‖ := norm_pos_iff.mpr hw_ne
    have hle : ‖q.2‖ ≤ Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) :=
      calc
        ‖q.2‖ = Real.sqrt (‖q.2‖ ^ 2) := (Real.sqrt_sq hw_pos.le).symm
        _ ≤ Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg q.1))
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hw_pos hle (by linarith))
  refine hdom.trans ?_
  rw [← lintegral_indicator hmeas_cusp2, Measure.volume_eq_prod, lintegral_prod_symm]
  · have hslice : ∀ w : E', w ≠ 0 →
        (∫⁻ t : ℝ, cusp2.indicator (fun q ↦ ENNReal.ofReal (‖q.2‖ ^ (-((n : ℝ) + s)))) (t, w)) =
          (Metric.ball (0 : E') δ).indicator
            (fun u ↦ ENNReal.ofReal (4 * M * ‖u‖ ^ (2 - (n : ℝ) - s))) w := by
      intro w hw
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      by_cases hwb : ‖w‖ < δ
      · have hwb_mem : w ∈ Metric.ball (0 : E') δ := by rwa [mem_ball_zero_iff]
        have hind_eq : (fun t : ℝ ↦ cusp2.indicator
            (fun q ↦ ENNReal.ofReal (‖q.2‖ ^ (-((n : ℝ) + s)))) (t, w)) =
            (Icc (-(2 * M * ‖w‖ ^ 2)) (2 * M * ‖w‖ ^ 2)).indicator
              (fun _ ↦ ENNReal.ofReal (‖w‖ ^ (-((n : ℝ) + s)))) := by
          ext t
          by_cases ht : |t| ≤ 2 * M * ‖w‖ ^ 2
          · have h1 : (t, w) ∈ cusp2 := ⟨hwb, ht⟩
            have h2 : t ∈ Icc (-(2 * M * ‖w‖ ^ 2)) (2 * M * ‖w‖ ^ 2) := abs_le.mp ht
            rw [indicator_of_mem h1, indicator_of_mem h2]
          · have h1 : (t, w) ∉ cusp2 := fun h ↦ ht h.2
            have h2 : t ∉ Icc (-(2 * M * ‖w‖ ^ 2)) (2 * M * ‖w‖ ^ 2) := fun h ↦ ht (abs_le.mpr h)
            rw [indicator_of_notMem h1, indicator_of_notMem h2]
        rw [hind_eq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
          indicator_of_mem hwb_mem,
          show 2 * M * ‖w‖ ^ 2 - -(2 * M * ‖w‖ ^ 2) = 4 * M * ‖w‖ ^ 2 by ring,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hw_pos.le _)]
        congr 1
        rw [← Real.rpow_natCast ‖w‖ 2, Nat.cast_ofNat]
        calc
          ‖w‖ ^ (-((n : ℝ) + s)) * (4 * M * ‖w‖ ^ (2 : ℝ))
              = 4 * M * (‖w‖ ^ (-((n : ℝ) + s)) * ‖w‖ ^ (2 : ℝ)) := by ring
          _ = 4 * M * ‖w‖ ^ (2 - (n : ℝ) - s) := by
              rw [← Real.rpow_add hw_pos]; congr 2; ring
      · have hwb_not : w ∉ Metric.ball (0 : E') δ := by rw [mem_ball_zero_iff]; exact hwb
        have hind0 : (fun t : ℝ ↦ cusp2.indicator
            (fun q ↦ ENNReal.ofReal (‖q.2‖ ^ (-((n : ℝ) + s)))) (t, w)) = 0 := by
          ext t
          exact indicator_of_notMem (fun h : (t, w) ∈ cusp2 ↦ hwb h.1) _
        rw [hind0, lintegral_zero_fun, indicator_of_notMem hwb_not]
    have hae_w : (fun w : E' ↦
        ∫⁻ t : ℝ, cusp2.indicator (fun q ↦ ENNReal.ofReal (‖q.2‖ ^ (-((n : ℝ) + s)))) (t, w))
        =ᵐ[volume]
        (Metric.ball (0 : E') δ).indicator
          (fun u ↦ ENNReal.ofReal (4 * M * ‖u‖ ^ (2 - (n : ℝ) - s))) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E')) 0)] with
        w hw using hslice w hw
    rw [lintegral_congr_ae hae_w, lintegral_indicator measurableSet_ball]
    have hexp : -(Module.finrank ℝ E' : ℝ) < 2 - (n : ℝ) - s := by
      rw [hfinE', Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
    have hint_ball : IntegrableOn (fun u : E' ↦ 4 * M * ‖u‖ ^ (2 - (n : ℝ) - s))
        (Metric.ball 0 δ) volume :=
      (TauCeti.integrableOn_norm_rpow_ball hexp).const_mul (4 * M)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ball
      (ae_of_all _ fun u ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg u) _))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [integral_const_mul, TauCeti.integral_norm_rpow_ball hexp hδ0.le, hfinE']
    have hsum_exp : ((n - 1 : ℕ) : ℝ) + (2 - (n : ℝ) - s) = 1 - s := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    rw [hsum_exp]; ring
  · exact ((measurable_norm.comp measurable_snd).pow_const _
      |>.ennreal_ofReal.indicator hmeas_cusp2).aemeasurable

/-- Global defining-function Taylor and cusp package on `IsSmoothBoundedDomain Ω`: yields `M > 0`,
`r₀ > 0`, and `ρ ∈ C^∞(ℝⁿ)` with `|ρ y - ⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2` on `ball p r₀`
and uniform cusp `L¹` bound `≤ C_cusp * δ ^ (1 - s)` for every `0 < δ ≤ r₀` and `p ∈ frontier Ω`. -/
private theorem exists_smoothDomain_cusp_package (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (M r₀ C_cusp : ℝ),
      ContDiff ℝ ∞ ρ ∧ 0 < M ∧ 0 < r₀ ∧ 0 ≤ C_cusp ∧
      (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
      (∀ x ∈ (closure Ω)ᶜ, ρ x < 0) ∧ (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧
      (∀ p ∈ frontier Ω, ∀ y ∈ Metric.ball p r₀,
        |ρ y - ⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2) ∧
      (∀ p ∈ frontier Ω, ∀ δ : ℝ, 0 < δ → δ ≤ r₀ →
        (∫⁻ y in {y : EuclideanSpace ℝ (Fin n) |
            y ∈ Metric.ball p δ ∧ |⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2},
            ENNReal.ofReal (‖p - y‖ ^ (-((n : ℝ) + s)))) ≤
          ENNReal.ofReal (C_cusp * δ ^ (1 - s))) := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_neg, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  obtain ⟨R_Ω, hR_Ω⟩ := hΩ.isBounded.closure.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R₁ : ℝ := max R_Ω 0 + 2
  have hgrad_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hhess_cont : Continuous (fun z ↦ ‖fderiv ℝ (gradient ρ) z‖) :=
    (hgrad_cd.continuous_fderiv (by simp)).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)
    |>.exists_bound_of_continuousOn hhess_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let r₀ : ℝ := min (1 / 2) ((4 * (M + 1))⁻¹)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  let C_cusp : ℝ := 4 * M * ((n - 1 : ℕ) : ℝ) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) / (1 - s)
  have hC_cusp_nn : 0 ≤ C_cusp := div_nonneg (by positivity) (sub_nonneg.mpr hs1.le)
  have hball_sub_R₁ : ∀ p ∈ frontier Ω, Metric.ball p r₀ ⊆ Metric.closedBall 0 R₁ := by
    intro p hp y hy
    have hp_lt : ‖p‖ < R_Ω := by simpa [mem_ball_zero_iff] using hR_Ω hp.1
    have hyp : ‖y - p‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hy
    have hr₀_le : r₀ ≤ 1 / 2 := min_le_left _ _
    rw [mem_closedBall_zero_iff]
    have htri : ‖y‖ ≤ ‖y - p‖ + ‖p‖ := by simpa using norm_add_le (y - p) p
    linarith [le_max_left R_Ω 0]
  have htaylor : ∀ p ∈ frontier Ω, ∀ y ∈ Metric.ball p r₀,
      |ρ y - ⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2 := by
    intro p hp y hy
    let g : ℝ → ℝ := fun t ↦ ρ (p + t • (y - p)) - t * ⟪gradient ρ p, y - p⟫_ℝ
    have hg_deriv : ∀ t, HasDerivAt g
        (⟪gradient ρ (p + t • (y - p)) - gradient ρ p, y - p⟫_ℝ) t := fun t ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ p + τ • (y - p)) (y - p) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - p)).const_add p
      have hρ_at : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ (gradient ρ (p + t • (y - p))))
          (p + t • (y - p)) :=
        hasGradientAt_iff_hasFDerivAt.mp
          (hρ_cd.differentiable (by simp) (p + t • (y - p))).hasGradientAt
      have h1 : HasDerivAt (fun τ : ℝ ↦ ρ (p + τ • (y - p)))
          ((InnerProductSpace.toDual ℝ _ (gradient ρ (p + t • (y - p)))) (y - p)) t :=
        hρ_at.comp_hasDerivAt t hline
      have h1' : HasDerivAt (fun τ : ℝ ↦ ρ (p + τ • (y - p)))
          ⟪gradient ρ (p + t • (y - p)), y - p⟫_ℝ t := by
        simpa only [InnerProductSpace.toDual_apply_apply] using h1
      have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient ρ p, y - p⟫_ℝ)
          ⟪gradient ρ p, y - p⟫_ℝ t := by
        simpa using (hasDerivAt_id t).mul_const ⟪gradient ρ p, y - p⟫_ℝ
      exact (h1'.sub h2).congr_deriv (by rw [inner_sub_left])
    have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖⟪gradient ρ (p + t • (y - p)) - gradient ρ p, y - p⟫_ℝ‖ ≤ M * ‖y - p‖ ^ 2 := by
      intro t ht
      have hseg_sub : segment ℝ p (p + t • (y - p)) ⊆ Metric.closedBall 0 R₁ :=
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁).segment_subset
          (hball_sub_R₁ p hp (mem_ball_self hr₀_pos))
          (hball_sub_R₁ p hp (by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
            have hyp : ‖y - p‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hy
            calc t * ‖y - p‖ ≤ 1 * ‖y - p‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
              _ < r₀ := by simpa using hyp))
      have hlip_grad : ‖gradient ρ (p + t • (y - p)) - gradient ρ p‖ ≤
          M * ‖p + t • (y - p) - p‖ :=
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hgrad_cd.differentiable (by simp) z)
          (fun z hz ↦ (by simpa using hM₀ z hz : ‖fderiv ℝ (gradient ρ) z‖ ≤ M₀).trans
            (le_max_left M₀ 1))
          (hseg_sub (left_mem_segment ℝ _ _)) (hseg_sub (right_mem_segment ℝ _ _))
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hlip_grad
      calc
        ‖⟪gradient ρ (p + t • (y - p)) - gradient ρ p, y - p⟫_ℝ‖
            ≤ ‖gradient ρ (p + t • (y - p)) - gradient ρ p‖ * ‖y - p‖ := norm_inner_le_norm _ _
        _ ≤ (M * (t * ‖y - p‖)) * ‖y - p‖ :=
            mul_le_mul_of_nonneg_right hlip_grad (norm_nonneg _)
        _ ≤ (M * (1 * ‖y - p‖)) * ‖y - p‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) hM_pos.le)
              (norm_nonneg _)
        _ = M * ‖y - p‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) hg_bound
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [g, hρ_zero p hp, Real.norm_eq_abs] using hmvt
  refine ⟨ρ, M, r₀, C_cusp, hρ_cd, hM_pos, hr₀_pos, hC_cusp_nn, hρ_pos, hρ_zero, hρ_neg,
    fun x hx ↦ (hρ_grad x hx).1, htaylor, fun p hp δ hδ0 hδr ↦ ?_⟩
  obtain ⟨e, hep0, helin⟩ := exists_unitNormal_affineIsometryEquiv hn p (gradient ρ p)
    (hρ_grad p hp).1
  have hpres : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let S_euc : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | y ∈ Metric.ball p δ ∧ |⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2}
  let S_prod : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    {z | ‖z‖ < δ ∧ |(WithLp.ofLp z).1| ≤ M * ‖z‖ ^ 2}
  have hpre : e ⁻¹' S_prod = S_euc := by
    ext y
    have hey : e y = e.linearIsometryEquiv (y - p) := by
      have hv := e.map_vadd p (y - p)
      rw [vadd_eq_add, sub_add_cancel, vadd_eq_add, hep0, add_zero] at hv
      exact hv
    have hnorm_ey : ‖e y‖ = ‖y - p‖ := by rw [hey, e.linearIsometryEquiv.norm_map]
    have hfst_ey : (WithLp.ofLp (e y)).1 = ⟪gradient ρ p, y - p⟫_ℝ := by
      have hinner := e.linearIsometryEquiv.inner_map_map (gradient ρ p) (y - p)
      have helin' : e.linearIsometryEquiv (gradient ρ p) =
          WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))) := helin
      rw [← hey, helin', WithLp.prod_inner_apply] at hinner
      simpa using hinner
    simp only [S_prod, S_euc, mem_preimage, mem_ofPred_eq, mem_ball, dist_eq_norm, hnorm_ey,
      hfst_ey]
  have hchg : ∫⁻ y in e ⁻¹' S_prod, ENNReal.ofReal (‖e y‖ ^ (-((n : ℝ) + s))) =
      ∫⁻ z in S_prod, ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + s))) :=
    hpres.setLIntegral_comp_preimage_emb hemb
      (fun z ↦ ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + s)))) S_prod
  have hfn_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖p - y‖ ^ (-((n : ℝ) + s)))) =
      fun y ↦ ENNReal.ofReal (‖e y‖ ^ (-((n : ℝ) + s))) := by
    ext y
    have hdist : ‖p - y‖ = ‖e y‖ := by
      rw [← dist_eq_norm, dist_comm, ← e.dist_map, hep0, dist_zero_right]
    rw [hdist]
  change ∫⁻ y in S_euc, ENNReal.ofReal (‖p - y‖ ^ (-((n : ℝ) + s))) ≤ _
  rw [← hpre, hfn_eq, hchg]
  exact setLIntegral_cusp_norm_rpow_le hn hs0 hs1 hM_pos hδ0 (hδr.trans (min_le_right _ _))

/-- Pointwise a.e. comparison outside `frontier Ω`: on `ball p r₀`, the difference of signed
indicators between `Ω` and its tangent half-space `{y | 0 < ⟪gradient ρ p, y - p⟫_ℝ}` has absolute
value at most `2` and vanishes a.e. outside the quadratic cusp
`|⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2`. -/
private lemma ae_abs_signedExtIndicator_sub_halfSpace_le (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {M r₀ : ℝ} (hM : 0 < M)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0)
    (htaylor : ∀ p ∈ frontier Ω, ∀ y ∈ Metric.ball p r₀,
      |ρ y - ⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier Ω) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      y ∈ Metric.ball p r₀ →
        |signedExtIndicator Ω y - signedExtIndicator {z | 0 < ⟪gradient ρ p, z - p⟫_ℝ} y| ≤
          ({z : EuclideanSpace ℝ (Fin n) |
            z ∈ Metric.ball p r₀ ∧ |⟪gradient ρ p, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2}).indicator
            (fun _ ↦ (2 : ℝ)) y := by
  let CuspSet : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | z ∈ Metric.ball p r₀ ∧ |⟪gradient ρ p, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2}
  filter_upwards [compl_mem_ae_iff.mpr
    (volume_frontier_eq_zero_of_isSmoothBoundedDomain hn hΩ)] with y hy_nfr hy_ball
  change |signedExtIndicator Ω y - signedExtIndicator {z | 0 < ⟪gradient ρ p, z - p⟫_ℝ} y| ≤
    CuspSet.indicator (fun _ ↦ (2 : ℝ)) y
  by_cases hcusp : |⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2
  · have hmem : y ∈ CuspSet := ⟨hy_ball, hcusp⟩
    rw [indicator_of_mem hmem]
    calc
      |signedExtIndicator Ω y - signedExtIndicator {z | 0 < ⟪gradient ρ p, z - p⟫_ℝ} y|
          ≤ |signedExtIndicator Ω y| +
              |signedExtIndicator {z | 0 < ⟪gradient ρ p, z - p⟫_ℝ} y| := abs_sub _ _
      _ = 2 := by rw [abs_signedExtIndicator_eq_one, abs_signedExtIndicator_eq_one]; norm_num
  · have hnot : y ∉ CuspSet := fun h : y ∈ CuspSet ↦ hcusp h.2
    rw [indicator_of_notMem hnot]
    have ht := abs_le.mp (htaylor p hp y hy_ball)
    push Not at hcusp
    have hMnn : 0 ≤ M * ‖y - p‖ ^ 2 := mul_nonneg hM.le (sq_nonneg _)
    have hor : M * ‖y - p‖ ^ 2 < ⟪gradient ρ p, y - p⟫_ℝ ∨
        ⟪gradient ρ p, y - p⟫_ℝ < -(M * ‖y - p‖ ^ 2) := by
      rcases le_or_gt 0 ⟪gradient ρ p, y - p⟫_ℝ with h0 | h0
      · left; rwa [abs_of_nonneg h0] at hcusp
      · right; rw [abs_of_neg h0] at hcusp; linarith
    rcases hor with hpos_in | hneg_in
    · have hρy_pos : 0 < ρ y := by linarith [ht.1]
      have hyΩ : y ∈ Ω := by
        by_contra hnotΩ
        by_cases hycl : y ∈ closure Ω
        · exact hy_nfr ⟨hycl, by rwa [hΩ.isOpen.interior_eq]⟩
        · linarith [hρ_neg y hycl]
      have hyH : y ∈ {z | 0 < ⟪gradient ρ p, z - p⟫_ℝ} := lt_of_le_of_lt hMnn hpos_in
      rw [signedExtIndicator_of_mem hyΩ, signedExtIndicator_of_mem hyH, sub_self, abs_zero]
    · have hρy_neg : ρ y < 0 := by linarith [ht.2]
      have hnotΩ : y ∉ Ω := fun hyΩ ↦ by linarith [hρ_pos y hyΩ]
      have hnotH : y ∉ {z | 0 < ⟪gradient ρ p, z - p⟫_ℝ} := by
        simp only [mem_ofPred_eq, not_lt]; linarith
      rw [signedExtIndicator_of_notMem hnotΩ, signedExtIndicator_of_notMem hnotH, sub_self,
        abs_zero]

private lemma integrableOn_signedExtIndicator_div_compl_ball (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦ signedExtIndicator Ω y / ‖x - y‖ ^ ((n : ℝ) + s))
      (Metric.ball x R)ᶜ volume := by
  refine (integrableOn_norm_sub_rpow_compl_ball hn hs x hR).mono' ?_ ?_
  · exact ((measurable_signedExtIndicator hΩ).div
      (((continuous_const.sub continuous_id).norm.measurable).pow_const _)
      |>.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hxy_ge : R ≤ ‖x - y‖ := by
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy
    have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hR hxy_ge
    rw [norm_div, Real.norm_eq_abs (signedExtIndicator Ω y), abs_signedExtIndicator_eq_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hxy_pos.le _), one_div, ← Real.rpow_neg hxy_pos.le]

/-- Integrability and `L¹` bound for `‖p - y‖^{-(n+s)}` on a quadratic cusp
`{z ∈ ball p δ | |⟪u, z - p⟫_ℝ| ≤ M ‖z - p‖²}` when its lintegral is at most `ENNReal.ofReal K`. -/
private lemma integrableOn_and_integral_cusp_le {s M δ K : ℝ} (hK : 0 ≤ K)
    {p u : EuclideanSpace ℝ (Fin n)}
    (hl : (∫⁻ y in {z : EuclideanSpace ℝ (Fin n) |
        z ∈ Metric.ball p δ ∧ |⟪u, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2},
        ENNReal.ofReal (‖p - y‖ ^ (-((n : ℝ) + s)))) ≤ ENNReal.ofReal K) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin n) |
      z ∈ Metric.ball p δ ∧ |⟪u, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2} ∧
    IntegrableOn (fun y ↦ (2 : ℝ) * ‖p - y‖ ^ (-((n : ℝ) + s)))
      {z | z ∈ Metric.ball p δ ∧ |⟪u, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2} volume ∧
    (∫ y in {z | z ∈ Metric.ball p δ ∧ |⟪u, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2},
      (2 : ℝ) * ‖p - y‖ ^ (-((n : ℝ) + s))) ≤ 2 * K := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | z ∈ Metric.ball p δ ∧ |⟪u, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_ball.inter
      (measurableSet_le
        ((continuous_const.inner (continuous_id.sub continuous_const)).abs.measurable)
        ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).measurable))
  have hbase : IntegrableOn (fun y ↦ ‖p - y‖ ^ (-((n : ℝ) + s))) S volume := by
    refine ⟨(((continuous_const.sub continuous_id).norm.measurable).pow_const _
      |>.aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hS_meas, hbase.const_mul 2, ?_⟩
  rw [integral_const_mul]
  have hle : ∫ y in S, ‖p - y‖ ^ (-((n : ℝ) + s)) ≤ K := by
    rw [← ENNReal.ofReal_le_ofReal_iff hK,
      ofReal_integral_eq_lintegral_ofReal hbase
        (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact hl
  linarith

/-- Uniform Cauchy estimate for `fractionalMeanCurvatureTrunc s Ω ε` along `frontier Ω` on a smooth
bounded domain (`2 ≤ n`, `0 < s < 1`). -/
private theorem exists_uniform_cauchy_fractionalMeanCurvatureTrunc (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (r₀ C : ℝ), 0 < r₀ ∧ 0 ≤ C ∧
      ∀ p ∈ frontier Ω, ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ ≤ r₀ →
        |fractionalMeanCurvatureTrunc s Ω ε₁ p - fractionalMeanCurvatureTrunc s Ω ε₂ p| ≤
          C * ε₂ ^ (1 - s) := by
  obtain ⟨ρ, M, r₀, C_cusp, _, hM_pos, hr₀_pos, hC_cusp_nn, hρ_pos, _, hρ_neg, hρ_grad_norm,
    htaylor, hcusp_int⟩ := exists_smoothDomain_cusp_package hn hs0 hs1 hΩ
  refine ⟨r₀, 2 * C_cusp, hr₀_pos, mul_nonneg zero_le_two hC_cusp_nn,
    fun p hp ε₁ ε₂ hε₁ h12 hε₂ ↦ ?_⟩
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le h12
  have hΩ_meas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hsub_compl : (Metric.ball p ε₂)ᶜ ⊆ (Metric.ball p ε₁)ᶜ :=
    compl_subset_compl.mpr (Metric.ball_subset_ball h12)
  have hdiff_set : (Metric.ball p ε₁)ᶜ \ (Metric.ball p ε₂)ᶜ =
      Metric.ball p ε₂ \ Metric.ball p ε₁ := by
    ext y; simp only [Set.mem_sdiff, mem_compl_iff, not_not]; exact and_comm
  have hint₁ := integrableOn_signedExtIndicator_div_compl_ball (by omega) hs0 hΩ_meas p hε₁
  have htrunc_sub : fractionalMeanCurvatureTrunc s Ω ε₁ p - fractionalMeanCurvatureTrunc s Ω ε₂ p =
      ∫ y in Metric.ball p ε₂ \ Metric.ball p ε₁,
        signedExtIndicator Ω y / ‖p - y‖ ^ ((n : ℝ) + s) := by
    rw [fractionalMeanCurvatureTrunc_def, fractionalMeanCurvatureTrunc_def]
    change (∫ y in (Metric.ball p ε₁)ᶜ, signedExtIndicator Ω y / ‖p - y‖ ^ ((n : ℝ) + s)) -
      (∫ y in (Metric.ball p ε₂)ᶜ, signedExtIndicator Ω y / ‖p - y‖ ^ ((n : ℝ) + s)) = _
    rw [← setIntegral_sdiff measurableSet_ball.compl hint₁ hsub_compl, hdiff_set]
  let H_p : Set (EuclideanSpace ℝ (Fin n)) := {z | 0 < ⟪gradient ρ p, z - p⟫_ℝ}
  have hg_ne : gradient ρ p ≠ 0 := by
    intro h0; have := hρ_grad_norm p hp; rw [h0, norm_zero] at this; norm_num at this
  have hinv_ann : (pointReflectionEquiv p) ⁻¹' (Metric.ball p ε₂ \ Metric.ball p ε₁) =
      Metric.ball p ε₂ \ Metric.ball p ε₁ := by
    ext y
    simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, pointReflectionEquiv_apply,
      show (2 : ℝ) • p - y - p = -(y - p) by rw [two_smul]; abel, norm_neg]
  have hhalf_zero : ∫ y in Metric.ball p ε₂ \ Metric.ball p ε₁,
      signedExtIndicator H_p y / ‖p - y‖ ^ ((n : ℝ) + s) = 0 := by
    simpa only [div_eq_mul_inv] using
      setIntegral_halfSpace_radial_eq_zero hg_ne hinv_ann (fun r ↦ (r ^ ((n : ℝ) + s))⁻¹)
  have hH_meas : MeasurableSet H_p :=
    measurableSet_lt measurable_const
      ((continuous_const.inner (continuous_id.sub continuous_const)).measurable)
  have hint_H := (integrableOn_signedExtIndicator_div_compl_ball (by omega) hs0 hH_meas p hε₁)
    |>.mono_set (s := Metric.ball p ε₂ \ Metric.ball p ε₁) (fun _ hy ↦ hy.2)
  have hint_Ω_ann := hint₁.mono_set (s := Metric.ball p ε₂ \ Metric.ball p ε₁) (fun _ hy ↦ hy.2)
  rw [htrunc_sub, ← sub_zero (∫ y in Metric.ball p ε₂ \ Metric.ball p ε₁, _), ← hhalf_zero,
    ← integral_sub hint_Ω_ann hint_H, ← Real.norm_eq_abs]
  let cusp_r₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | z ∈ Metric.ball p r₀ ∧ |⟪gradient ρ p, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2}
  let cusp_ε₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | z ∈ Metric.ball p ε₂ ∧ |⟪gradient ρ p, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2}
  obtain ⟨hcusp_meas, hcusp_int_real, hcusp_val⟩ :=
    integrableOn_and_integral_cusp_le
      (mul_nonneg hC_cusp_nn (Real.rpow_nonneg hε₂_pos.le _)) (hcusp_int p hp ε₂ hε₂_pos hε₂)
  have hdom_int := (integrable_indicator_iff hcusp_meas |>.mpr hcusp_int_real).integrableOn
    (s := Metric.ball p ε₂ \ Metric.ball p ε₁)
  have hae_cmp := ae_abs_signedExtIndicator_sub_halfSpace_le hn hΩ hM_pos hρ_pos hρ_neg htaylor hp
  refine (norm_integral_le_of_norm_le hdom_int ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae hae_cmp,
      ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy ⟨hy_lt, hy_ge⟩
    have hpy_ge : ε₁ ≤ ‖p - y‖ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy_ge; exact hy_ge
    have hpy_pos : 0 < ‖p - y‖ := lt_of_lt_of_le hε₁ hpy_ge
    have hy_r₀ : y ∈ Metric.ball p r₀ := Metric.ball_subset_ball hε₂ hy_lt
    have h1 : |signedExtIndicator Ω y - signedExtIndicator H_p y| ≤
        cusp_r₀.indicator (fun _ ↦ (2 : ℝ)) y := hy hy_r₀
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hpy_pos _),
      div_eq_mul_inv, ← Real.rpow_neg hpy_pos.le]
    by_cases hcy : |⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2
    · have hm₀ : y ∈ cusp_r₀ := ⟨hy_r₀, hcy⟩
      have hm₂ : y ∈ cusp_ε₂ := ⟨hy_lt, hcy⟩
      rw [indicator_of_mem hm₀] at h1; rw [indicator_of_mem hm₂]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpy_pos.le _)
    · have hnm₀ : y ∉ cusp_r₀ := fun h : y ∈ cusp_r₀ ↦ hcy h.2
      have hnm₂ : y ∉ cusp_ε₂ := fun h : y ∈ cusp_ε₂ ↦ hcy h.2
      rw [indicator_of_notMem hnm₀] at h1; rw [indicator_of_notMem hnm₂]
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.rpow_nonneg hpy_pos.le _)
  · calc
      ∫ y in Metric.ball p ε₂ \ Metric.ball p ε₁,
          cusp_ε₂.indicator (fun z ↦ (2 : ℝ) * ‖p - z‖ ^ (-((n : ℝ) + s))) y
        ≤ ∫ y, cusp_ε₂.indicator (fun z ↦ (2 : ℝ) * ‖p - z‖ ^ (-((n : ℝ) + s))) y :=
          setIntegral_le_integral (integrable_indicator_iff hcusp_meas |>.mpr hcusp_int_real)
            (ae_of_all _ fun y ↦ indicator_nonneg
              (fun _ _ ↦ mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg _) _)) y)
      _ = ∫ y in cusp_ε₂, (2 : ℝ) * ‖p - y‖ ^ (-((n : ℝ) + s)) := integral_indicator hcusp_meas
      _ ≤ 2 * C_cusp * ε₂ ^ (1 - s) := by linarith

/-- Small-scale calibration for `C * δ ^ (1 - s) < η` (`0 < s < 1`, `0 ≤ C`, `0 < r₀`, `0 < η`). -/
private lemma exists_delta_rpow_lt {s r₀ C η : ℝ} (hs1 : s < 1) (hr₀ : 0 < r₀) (hC : 0 ≤ C)
    (hη : 0 < η) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ r₀ ∧ C * δ₀ ^ (1 - s) < η := by
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  let δ₁ : ℝ := ((η / 2) / (C + 1)) ^ (1 - s)⁻¹
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos (by positivity) _
  let δ₀ : ℝ := min r₀ δ₁
  have hδ₀_pos : 0 < δ₀ := lt_min hr₀ hδ₁_pos
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, ?_⟩
  calc
    C * δ₀ ^ (1 - s) ≤ (C + 1) * δ₁ ^ (1 - s) :=
      mul_le_mul (by linarith) (Real.rpow_le_rpow hδ₀_pos.le (min_le_right _ _) h1s_pos.le)
        (Real.rpow_nonneg hδ₀_pos.le _) (by positivity)
    _ = η / 2 := by
      dsimp only [δ₁]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1s_pos.ne', Real.rpow_one,
        mul_div_cancel₀ _ (by positivity)]
    _ < η := half_lt_self hη

/-- On any smooth bounded domain `Ω ⊆ ℝⁿ` (`2 ≤ n`, `0 < s < 1`), the principal-value nonlocal
`s`-mean curvature limit exists at every boundary point `x ∈ frontier Ω`. -/
theorem hasFractionalMeanCurvatureAt_of_isSmoothBoundedDomain (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    HasFractionalMeanCurvatureAt s Ω (fractionalMeanCurvature s Ω x) x := by
  obtain ⟨r₀, C, hr₀_pos, hC_nn, hcauchy⟩ :=
    exists_uniform_cauchy_fractionalMeanCurvatureTrunc hn hs0 hs1 hΩ
  rw [hasFractionalMeanCurvatureAt_iff, fractionalMeanCurvature_def]
  have hcauchy_pt :
      Cauchy (Filter.map (fun ε ↦ fractionalMeanCurvatureTrunc s Ω ε x) (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun η hη ↦ ?_⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀_r₀, hCδ₀⟩ := exists_delta_rpow_lt hs1 hr₀_pos hC_nn hη
    have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
    refine ⟨(fun ε ↦ fractionalMeanCurvatureTrunc s Ω ε x) '' Ioo 0 δ₀,
      image_mem_map (Ioo_mem_nhdsGT hδ₀_pos), ?_⟩
    rintro _ ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, rfl⟩ _ ⟨ε₂, ⟨hε₂_pos, hε₂_lt⟩, rfl⟩
    rw [Real.dist_eq]
    rcases le_total ε₁ ε₂ with hle | hge
    · exact (hcauchy x hx ε₁ ε₂ hε₁_pos hle (hε₂_lt.le.trans hδ₀_r₀)).trans_lt <|
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε₂_pos.le hε₂_lt.le h1s_nn)
          hC_nn).trans_lt hCδ₀
    · rw [abs_sub_comm]
      exact (hcauchy x hx ε₂ ε₁ hε₂_pos hge (hε₁_lt.le.trans hδ₀_r₀)).trans_lt <|
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε₁_pos.le hε₁_lt.le h1s_nn)
          hC_nn).trans_lt hCδ₀
  exact tendsto_nhds_limUnder (CompleteSpace.complete hcauchy_pt)

/-- Uniform convergence of `fractionalMeanCurvatureTrunc s Ω ε` to `fractionalMeanCurvature s Ω` on
`frontier Ω` as `ε → 0⁺` (`2 ≤ n`, `0 < s < 1`, `IsSmoothBoundedDomain Ω`). -/
theorem tendstoUniformlyOn_fractionalMeanCurvatureTrunc (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) :
    TendstoUniformlyOn (fractionalMeanCurvatureTrunc s Ω) (fractionalMeanCurvature s Ω)
      (𝓝[>] 0) (frontier Ω) := by
  obtain ⟨r₀, C, hr₀_pos, hC_nn, hcauchy⟩ :=
    exists_uniform_cauchy_fractionalMeanCurvatureTrunc hn hs0 hs1 hΩ
  have huc : UniformCauchySeqOn (fractionalMeanCurvatureTrunc s Ω) (𝓝[>] 0) (frontier Ω) := by
    intro u hu
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨δ₀, hδ₀_pos, hδ₀_r₀, hCδ₀⟩ := exists_delta_rpow_lt hs1 hr₀_pos hC_nn hη
    have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
    filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hδ₀_pos) (Ioo_mem_nhdsGT hδ₀_pos)] with
      ⟨ε₁, ε₂⟩ ⟨⟨hε₁_pos, hε₁_lt⟩, ⟨hε₂_pos, hε₂_lt⟩⟩ p hp
    refine hη_sub ?_
    rw [Real.dist_eq]
    rcases le_total ε₁ ε₂ with hle | hge
    · exact (hcauchy p hp ε₁ ε₂ hε₁_pos hle (hε₂_lt.le.trans hδ₀_r₀)).trans_lt <|
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε₂_pos.le hε₂_lt.le h1s_nn)
          hC_nn).trans_lt hCδ₀
    · rw [abs_sub_comm]
      exact (hcauchy p hp ε₂ ε₁ hε₂_pos hge (hε₁_lt.le.trans hδ₀_r₀)).trans_lt <|
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε₁_pos.le hε₁_lt.le h1s_nn)
          hC_nn).trans_lt hCδ₀
  exact huc.tendstoUniformlyOn_of_tendsto fun x hx ↦
    hasFractionalMeanCurvatureAt_of_isSmoothBoundedDomain hn hs0 hs1 hΩ hx

/-- Continuity of `fractionalMeanCurvature s Ω` along `frontier Ω` for any smooth bounded domain
`Ω ⊆ ℝⁿ` (`2 ≤ n`, `0 < s < 1`). -/
theorem continuousOn_fractionalMeanCurvature (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ContinuousOn (fractionalMeanCurvature s Ω) (frontier Ω) := by
  refine (tendstoUniformlyOn_fractionalMeanCurvatureTrunc hn hs0 hs1 hΩ).continuousOn ?_
  refine Filter.Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (continuous_fractionalMeanCurvatureTrunc (by omega) hs0 hΩ.isOpen.measurableSet hε)
    |>.continuousOn

/-- Integrability of `fractionalMeanCurvature s Ω` against `surfaceMeasure Ω` on any smooth bounded
domain `Ω ⊆ ℝⁿ` (`2 ≤ n`, `0 < s < 1`). -/
theorem integrable_fractionalMeanCurvature (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    Integrable (fractionalMeanCurvature s Ω) (surfaceMeasure Ω) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcont := continuousOn_fractionalMeanCurvature hn hs0 hs1 hΩ
  obtain ⟨M, hM⟩ := hfr_cpt.exists_bound_of_continuousOn hcont
  have haesm : AEStronglyMeasurable (fractionalMeanCurvature s Ω) (surfaceMeasure Ω) := by
    rw [surfaceMeasure_def]
    exact hcont.aestronglyMeasurable isClosed_frontier.measurableSet
  refine (integrable_const M).mono' haesm ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
  exact hM x hx

private lemma sq_rpow_neg_half (r a : ℝ) (hr : 0 ≤ r) : (r ^ 2) ^ (-a / 2) = r ^ (-a) := by
  rw [← Real.rpow_natCast r 2, Nat.cast_ofNat, ← Real.rpow_mul hr]; congr 1; ring

private lemma abs_rpow_add_sq_sub_le {δ r q : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) (ε : ℝ)
    (hq : 0 < q) :
    |(r ^ 2 + ε ^ 2) ^ (-q) - r ^ (-2 * q)| ≤ q * (δ ^ 2)⁻¹ * ε ^ 2 * r ^ (-2 * q) := by
  have hr_pos : 0 < r := hδ.trans_le hr
  let g : ℝ → ℝ := fun τ ↦ (r ^ 2 + τ) ^ (-q)
  have hg_deriv : ∀ τ ∈ Icc (0 : ℝ) (ε ^ 2),
      HasDerivAt g (-q * (r ^ 2 + τ) ^ (-q - 1)) τ := fun τ hτ ↦ by
    have hpos : 0 < r ^ 2 + τ := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr_pos) hτ.1
    exact (((hasDerivAt_id' τ).const_add (r ^ 2)).rpow_const (Or.inl hpos.ne')).congr_deriv
      (by ring)
  have hg_bnd : ∀ τ ∈ Icc (0 : ℝ) (ε ^ 2),
      ‖-q * (r ^ 2 + τ) ^ (-q - 1)‖ ≤ q * (δ ^ 2)⁻¹ * r ^ (-2 * q) := fun τ hτ ↦ by
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hpos : 0 < r ^ 2 + τ := add_pos_of_pos_of_nonneg hr2_pos hτ.1
    have hle1 : (r ^ 2 + τ) ^ (-q - 1) ≤ (r ^ 2) ^ (-q - 1) :=
      Real.rpow_le_rpow_of_nonpos hr2_pos (le_add_of_nonneg_right hτ.1) (by linarith)
    have hsplit : (r ^ 2) ^ (-q - 1) = r ^ (-2 * q) * (r ^ 2)⁻¹ := by
      rw [show -q - 1 = -q + (-1 : ℝ) by ring, Real.rpow_add hr2_pos, Real.rpow_neg_one,
        ← Real.rpow_natCast r 2, Nat.cast_ofNat, ← Real.rpow_mul hr_pos.le]
      congr 2; ring
    have hinv_le : (r ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le hr 2)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hq,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc q * (r ^ 2 + τ) ^ (-q - 1) ≤ q * (r ^ 2) ^ (-q - 1) := mul_le_mul_of_nonneg_left hle1 hq.le
      _ = q * (r ^ 2)⁻¹ * r ^ (-2 * q) := by rw [hsplit]; ring
      _ ≤ q * (δ ^ 2)⁻¹ * r ^ (-2 * q) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_le hq.le) (Real.rpow_nonneg hr_pos.le _)
  have hmvt := (convex_Icc (0 : ℝ) (ε ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ ↦ (hg_deriv τ hτ).hasDerivWithinAt) hg_bnd
    (left_mem_Icc.mpr (sq_nonneg ε)) (right_mem_Icc.mpr (sq_nonneg ε))
  have hg0 : g 0 = r ^ (-2 * q) := by
    dsimp only [g]
    rw [add_zero, ← Real.rpow_natCast r 2, Nat.cast_ofNat, ← Real.rpow_mul hr_pos.le]
    congr 1; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg (sq_nonneg ε), hg0] at hmvt
  exact hmvt.trans_eq (by ring)

/-- Whole-space integrability of the smooth regularized nonlocal kernel
`y ↦ (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)` for `1 ≤ n`, `0 < s`, and `0 < ε`. -/
theorem integrable_regularizedNonlocalKernel (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) volume := by
  have := nontrivial_euclid_of_pos hn
  let K : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
  have hK_meas : Measurable K :=
    ((((continuous_const.sub continuous_id).norm.pow 2).add continuous_const).measurable).pow_const
      _
  have hexp_np : -((n : ℝ) + s) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h_in : IntegrableOn K (Metric.ball x ε) volume := by
    refine (integrableOn_const (C := (ε ^ 2) ^ (-((n : ℝ) + s) / 2))
      (hs := measure_ball_ne_top)).mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε)
      (le_add_of_nonneg_left (sq_nonneg _)) hexp_np
  have h_out : IntegrableOn K (Metric.ball x ε)ᶜ volume := by
    refine (integrableOn_norm_sub_rpow_compl_ball hn hs0 x hε).mono'
      hK_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hxy_pos : 0 < ‖x - y‖ := hε.trans_le (by
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← sq_rpow_neg_half _ _ hxy_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxy_pos)
      (le_add_of_nonneg_right (sq_nonneg _)) hexp_np
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball x ε)]
  exact h_in.union h_out

/-- Translation independence of the whole-space integral of the regularized nonlocal kernel. -/
theorem integral_regularizedNonlocalKernel_eq_const (s ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ y : EuclideanSpace ℝ (Fin n), (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) =
      ∫ z : EuclideanSpace ℝ (Fin n), (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ x)
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y ↦ (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2))]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only [Function.comp_apply]; rw [show x - e z = z by change x - (-z + x) = z; abel])

/-- Uniform boundary convergence of the smooth regularized nonlocal mean curvature
`x ↦ ∫ y, (Ωᶜ.indicator 1 y - Ω.indicator 1 y) * (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)`
to `fractionalMeanCurvature s Ω` on `frontier Ω` as `ε → 0⁺` (`2 ≤ n`, `0 < s < 1`). -/
theorem tendstoUniformlyOn_integral_regularizedKernel_fractionalMeanCurvature (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) :
    TendstoUniformlyOn
      (fun ε x ↦ ∫ y,
        (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) *
          (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2))
      (fractionalMeanCurvature s Ω) (𝓝[>] 0) (frontier Ω) := by
  have := nontrivial_euclid_of_pos (by omega : 1 ≤ n)
  obtain ⟨ρ, M, r₀, C_cusp, _, hM_pos, hr₀_pos, hC_cusp_nn, hρ_pos, _, hρ_neg, hρ_grad_norm,
    htaylor, hcusp_int⟩ := exists_smoothDomain_cusp_package hn hs0 hs1 hΩ
  have hΩ_meas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  let Reg : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun ε x ↦
    ∫ y, signedExtIndicator Ω y * (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
  change TendstoUniformlyOn Reg (fractionalMeanCurvature s Ω) (𝓝[>] 0) (frontier Ω)
  have hcmp : ∀ p ∈ frontier Ω, ∀ δ : ℝ, 0 < δ → δ ≤ r₀ → ∀ ε : ℝ, 0 < ε →
      |Reg ε p - fractionalMeanCurvatureTrunc s Ω δ p| ≤ 2 * C_cusp * δ ^ (1 - s) +
        (((n : ℝ) + s) * (δ ^ 2)⁻¹ *
          ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ, ‖z‖ ^ (-((n : ℝ) + s))) *
          ε ^ 2 := by
    intro p hp δ hδ0 hδr ε hε
    let H_p : Set (EuclideanSpace ℝ (Fin n)) := {z | 0 < ⟪gradient ρ p, z - p⟫_ℝ}
    have hg_ne : gradient ρ p ≠ 0 := fun h0 ↦ by
      have := hρ_grad_norm p hp; rw [h0, norm_zero] at this; norm_num at this
    have hH_meas : MeasurableSet H_p := measurableSet_lt measurable_const
      ((continuous_const.inner (continuous_id.sub continuous_const)).measurable)
    let K_ε : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (‖p - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
    have hK_int := integrable_regularizedNonlocalKernel (by omega) hs0 hε p
    have hint_reg : ∀ {S : Set (EuclideanSpace ℝ (Fin n))}, MeasurableSet S →
        Integrable (fun y ↦ signedExtIndicator S y * K_ε y) volume := fun {S} hS ↦
      hK_int.mono' (((measurable_signedExtIndicator hS).mul
        ((((continuous_const.sub continuous_id).norm.pow 2).add continuous_const).measurable
          |>.pow_const _)).aestronglyMeasurable) <| ae_of_all _ fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs (signedExtIndicator S y), abs_signedExtIndicator_eq_one,
          one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hreg_H_zero : ∫ y, signedExtIndicator H_p y * K_ε y = 0 := by
      simpa only [Measure.restrict_univ] using setIntegral_halfSpace_radial_eq_zero hg_ne
        preimage_univ (fun r ↦ (r ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2))
    have hinv_compl : (pointReflectionEquiv p) ⁻¹' (Metric.ball p δ)ᶜ = (Metric.ball p δ)ᶜ := by
      ext y; simp only [mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm,
        pointReflectionEquiv_apply, show (2 : ℝ) • p - y - p = -(y - p) by rw [two_smul]; abel,
        norm_neg]
    have htrunc_H_zero : ∫ y in (Metric.ball p δ)ᶜ,
        signedExtIndicator H_p y / ‖p - y‖ ^ ((n : ℝ) + s) = 0 := by
      simpa only [div_eq_mul_inv] using
        setIntegral_halfSpace_radial_eq_zero hg_ne hinv_compl (fun r ↦ (r ^ ((n : ℝ) + s))⁻¹)
    let diffInd : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ signedExtIndicator Ω y - signedExtIndicator H_p y
    have hdiff_reg_int : Integrable (fun y ↦ diffInd y * K_ε y) volume :=
      ((hint_reg hΩ_meas).sub (hint_reg hH_meas)).congr
        (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply, diffInd]; ring)
    have hReg_eq : Reg ε p = (∫ y in Metric.ball p δ, diffInd y * K_ε y) +
        ∫ y in (Metric.ball p δ)ᶜ, diffInd y * K_ε y := by
      rw [← sub_zero (Reg ε p), ← hreg_H_zero,
        show Reg ε p - ∫ y, signedExtIndicator H_p y * K_ε y = ∫ y, diffInd y * K_ε y by
          dsimp only [Reg, diffInd]; rw [← integral_sub (hint_reg hΩ_meas) (hint_reg hH_meas)]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by ring),
        (integral_add_compl measurableSet_ball hdiff_reg_int).symm]
    have hintΩ := integrableOn_signedExtIndicator_div_compl_ball (by omega) hs0 hΩ_meas p hδ0
    have hintH := integrableOn_signedExtIndicator_div_compl_ball (by omega) hs0 hH_meas p hδ0
    have hTrunc_eq : fractionalMeanCurvatureTrunc s Ω δ p =
        ∫ y in (Metric.ball p δ)ᶜ, diffInd y * ‖p - y‖ ^ (-((n : ℝ) + s)) := by
      rw [← sub_zero (fractionalMeanCurvatureTrunc s Ω δ p), ← htrunc_H_zero,
        fractionalMeanCurvatureTrunc_def]
      change (∫ y in (Metric.ball p δ)ᶜ, signedExtIndicator Ω y / ‖p - y‖ ^ ((n : ℝ) + s)) - _ = _
      rw [← integral_sub hintΩ hintH]
      refine setIntegral_congr_fun measurableSet_ball.compl fun y hy ↦ ?_
      have hpy_pos : 0 < ‖p - y‖ := hδ0.trans_le (by
        rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy)
      rw [← sub_div, div_eq_mul_inv, ← Real.rpow_neg hpy_pos.le]
    have hdiff_trunc_int : IntegrableOn (fun y ↦ diffInd y * ‖p - y‖ ^ (-((n : ℝ) + s)))
        (Metric.ball p δ)ᶜ volume := by
      refine (hintΩ.sub hintH).congr_fun (fun y hy ↦ ?_) measurableSet_ball.compl
      have hpy_pos : 0 < ‖p - y‖ := hδ0.trans_le (by
        rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy)
      dsimp only [Pi.sub_apply, diffInd]
      rw [← sub_div, div_eq_mul_inv, ← Real.rpow_neg hpy_pos.le]
    let cusp_r₀ : Set (EuclideanSpace ℝ (Fin n)) :=
      {z | z ∈ Metric.ball p r₀ ∧ |⟪gradient ρ p, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2}
    let cusp_δ : Set (EuclideanSpace ℝ (Fin n)) :=
      {z | z ∈ Metric.ball p δ ∧ |⟪gradient ρ p, z - p⟫_ℝ| ≤ M * ‖z - p‖ ^ 2}
    obtain ⟨hcusp_meas, hcusp_int_real, hcusp_val⟩ := integrableOn_and_integral_cusp_le
      (mul_nonneg hC_cusp_nn (Real.rpow_nonneg hδ0.le _)) (hcusp_int p hp δ hδ0 hδr)
    have hball_le : |∫ y in Metric.ball p δ, diffInd y * K_ε y| ≤ 2 * C_cusp * δ ^ (1 - s) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le
        ((integrable_indicator_iff hcusp_meas |>.mpr hcusp_int_real).integrableOn) ?_).trans ?_
      · filter_upwards [ae_restrict_of_ae (ae_abs_signedExtIndicator_sub_halfSpace_le hn hΩ hM_pos
            hρ_pos hρ_neg htaylor hp),
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := volume) p)),
          ae_restrict_mem measurableSet_ball] with y hy hy_ne hy_ball
        have hpy_pos : 0 < ‖p - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy_ne))
        have hy_r₀ : y ∈ Metric.ball p r₀ := Metric.ball_subset_ball hδr hy_ball
        have h1 : |diffInd y| ≤ cusp_r₀.indicator (fun _ ↦ (2 : ℝ)) y := hy hy_r₀
        have hK_le : K_ε y ≤ ‖p - y‖ ^ (-((n : ℝ) + s)) := by
          dsimp only [K_ε]; rw [← sq_rpow_neg_half _ _ hpy_pos.le]
          exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpy_pos)
            (le_add_of_nonneg_right (sq_nonneg _)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        by_cases hcy : |⟪gradient ρ p, y - p⟫_ℝ| ≤ M * ‖y - p‖ ^ 2
        · rw [indicator_of_mem (⟨hy_r₀, hcy⟩ : y ∈ cusp_r₀)] at h1
          rw [indicator_of_mem (⟨hy_ball, hcy⟩ : y ∈ cusp_δ)]
          exact mul_le_mul h1 hK_le (Real.rpow_nonneg (by positivity) _) zero_le_two
        · rw [indicator_of_notMem (fun h : y ∈ cusp_r₀ ↦ hcy h.2)] at h1
          rw [indicator_of_notMem (fun h : y ∈ cusp_δ ↦ hcy h.2)]
          exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.rpow_nonneg (by positivity) _)
      · refine (setIntegral_le_integral (integrable_indicator_iff hcusp_meas |>.mpr hcusp_int_real)
          (ae_of_all _ fun y ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg zero_le_two
            (Real.rpow_nonneg (norm_nonneg _) _)) y)).trans ?_
        rw [integral_indicator hcusp_meas]; linarith
    have hcompl_le : |∫ y in (Metric.ball p δ)ᶜ,
        (diffInd y * K_ε y - diffInd y * ‖p - y‖ ^ (-((n : ℝ) + s)))| ≤
        (((n : ℝ) + s) * (δ ^ 2)⁻¹ *
          ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ, ‖z‖ ^ (-((n : ℝ) + s))) *
          ε ^ 2 := by
      let c_ε : ℝ := ((n : ℝ) + s) * (δ ^ 2)⁻¹ * ε ^ 2
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le
        ((integrableOn_norm_sub_rpow_compl_ball (by omega) hs0 p hδ0).const_mul c_ε) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hpy_ge : δ ≤ ‖p - y‖ := by
          rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy
        have hdiff_abs : |diffInd y| ≤ 2 := (abs_sub _ _).trans_eq (by
          rw [abs_signedExtIndicator_eq_one, abs_signedExtIndicator_eq_one]; norm_num)
        have hmvt := abs_rpow_add_sq_sub_le hδ0 hpy_ge ε (by positivity : 0 < ((n : ℝ) + s) / 2)
        rw [show -2 * (((n : ℝ) + s) / 2) = -((n : ℝ) + s) by ring,
          show -(((n : ℝ) + s) / 2) = -((n : ℝ) + s) / 2 by ring] at hmvt
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul hdiff_abs hmvt (abs_nonneg _) zero_le_two).trans_eq (by
          dsimp only [c_ε]; ring)
      · let e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
          (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toAffineIsometryEquiv.trans
            (AffineIsometryEquiv.vaddConst ℝ p)
        have hpre : e ⁻¹' (Metric.ball p δ)ᶜ = (Metric.ball 0 δ)ᶜ := by
          ext z; change ¬ dist (-z + p) p < δ ↔ ¬ dist z 0 < δ; simp [dist_eq_norm]
        rw [integral_const_mul,
          ← e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding _ _,
          hpre, setIntegral_congr_fun measurableSet_ball.compl fun z _ ↦ by
            rw [show p - e z = z by change p - (-z + p) = z; abel]]
        dsimp only [c_ε]; ring
    rw [hReg_eq, hTrunc_eq, add_sub_assoc,
      ← integral_sub hdiff_reg_int.integrableOn hdiff_trunc_int]
    exact (abs_add_le _ _).trans (add_le_add hball_le hcompl_le)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have htu := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_fractionalMeanCurvatureTrunc hn hs0 hs1 hΩ) (η / 3) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_r₀, hCδ₁⟩ := exists_delta_rpow_lt hs1 hr₀_pos
    (mul_nonneg zero_le_two hC_cusp_nn) (by positivity : 0 < η / 3)
  obtain ⟨δ, hδ_tu, hδ_pos, hδ_lt_δ₁⟩ := (htu.and (Ioo_mem_nhdsGT hδ₁_pos)).exists
  have hcusp_lt : 2 * C_cusp * δ ^ (1 - s) < η / 3 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ_pos.le hδ_lt_δ₁.le (sub_nonneg.mpr hs1.le))
      (mul_nonneg zero_le_two hC_cusp_nn)).trans_lt hCδ₁
  let A_δ : ℝ := ((n : ℝ) + s) * (δ ^ 2)⁻¹ *
    ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ, ‖z‖ ^ (-((n : ℝ) + s))
  have hA_nn : 0 ≤ A_δ := mul_nonneg (by positivity)
    (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)
  let ε₀ : ℝ := Real.sqrt ((η / 6) / (A_δ + 1))
  filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr (by positivity) : 0 < ε₀)] with
    ε ⟨hε_pos, hε_lt⟩ p hp
  have hAε_lt : A_δ * ε ^ 2 < η / 3 :=
    (mul_le_mul (b := A_δ + 1) (by linarith)
      (pow_lt_pow_left₀ hε_lt hε_pos.le two_ne_zero).le (sq_nonneg ε)
      (by positivity)).trans_lt (by
        rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]; linarith)
  have htrunc_close : |fractionalMeanCurvature s Ω p - fractionalMeanCurvatureTrunc s Ω δ p| <
      η / 3 := by simpa [Real.dist_eq] using hδ_tu p hp
  have hcmp_p := hcmp p hp δ hδ_pos (hδ_lt_δ₁.le.trans hδ₁_r₀) ε hε_pos
  have htri : |fractionalMeanCurvature s Ω p - Reg ε p| ≤
      |fractionalMeanCurvature s Ω p - fractionalMeanCurvatureTrunc s Ω δ p| +
        |Reg ε p - fractionalMeanCurvatureTrunc s Ω δ p| := by
    rw [abs_sub_comm (Reg ε p)]; exact abs_sub_le _ _ _
  rw [Real.dist_eq]; linarith

end SmoothDomainCurvature

end TauCeti.PDE
