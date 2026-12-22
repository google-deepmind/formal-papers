module

public import PaperLib.Geometry.Euclidean.BallIntersection
public import PaperLib.Geometry.Sphere.Cap
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Surface Area of Three-Dimensional Spheres, Spherical Caps, and Sphere--Ball Intersections

Exact $2$-dimensional normalized Euclidean Hausdorff measure (`μHE[2]`) formulas for spheres,
open and closed spherical caps, half-space slices, hyperplane slices, sphere--ball intersections,
and sphere--sphere intersections in `EuclideanSpace ℝ (Fin 3)`, together with general
finite-dimensional sphere--measure bridge lemmas in `Type*`:

1. **General sphere Hausdorff--uniform bridge (`Type*`)**: for any finite-dimensional real inner
   product space `E` and any subset `s : Set (Metric.sphere (0 : E) 1)`,
   `μHE[finrank ℝ E - 1] ((↑) '' s) = μHE[finrank ℝ E - 1] (sphere 0 1) * uniformSphereMeasure E s`,
   and under rescaling `u ↦ c + r • u` (`r > 0`),
   `μHE[finrank ℝ E - 1] ((fun u ↦ c + r • (u : E)) '' s)` scales by
   `ENNReal.ofReal r ^ (finrank ℝ E - 1)`. Consequently, in dimension at least `2`, every
   hyperplane slice `{x ∈ sphere c r | ⟪x - c, u⟫ = h}` (`u ≠ 0`) and every two-sphere
   intersection `sphere c₁ r₁ ∩ sphere c₂ r₂` (`c₁ ≠ c₂`) has `(dim E - 1)`-dimensional
   Hausdorff measure `0`.
2. **Three-dimensional sphere and unit spherical cap areas**: every sphere `Metric.sphere c r`
   (`r ≥ 0`) in `EuclideanSpace ℝ (Fin 3)` has `μHE[2]` measure `ENNReal.ofReal (4 * π * r ^ 2)`,
   and for any unit axis `u` and threshold `t ∈ [-1, 1]`, both `Metric.openSphericalCap u t` and
   `Metric.closedSphericalCap u t` have `μHE[2]` area `ENNReal.ofReal (2 * π * (1 - t))`, derived
   from `TauCeti.Probability.map_inner_uniformSphereMeasure` and the uniform law `betaMeasure 1 1`.
3. **Half-space slices, ball intersections, and special cases**: for `r > 0`, `‖u‖ = 1`, and
   `h ∈ [-r, r]`, both `{x ∈ sphere c r | h < ⟪x - c, u⟫}` and `{x ∈ sphere c r | h ≤ ⟪x - c, u⟫}`
   have `μHE[2]` area `ENNReal.ofReal (2 * π * r * (r - h))`. In the partial-overlap regime
   `|r₁ - r₂| < dist c₁ c₂ < r₁ + r₂`, `sphere c₁ r₁ ∩ ball c₂ r₂` and
   `sphere c₁ r₁ ∩ closedBall c₂ r₂` coincide with spherical caps cut at the radical signed
   distance `EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ (dist c₁ c₂)`. Specializations give the
   areas of open hemispheres and the Hausdorff nullity of equatorial slices.

## Main declarations

* `Metric.euclideanHausdorffMeasure_image_sphere_zero_one`,
  `Metric.euclideanHausdorffMeasure_image_sphere`: general bridge relating Hausdorff measure on
  spheres to `TauCeti.Probability.uniformSphereMeasure` in any finite-dimensional real inner
  product space.
* `Metric.euclideanHausdorffMeasure_sphere_hyperplane_eq_zero_of_finrank`,
  `Metric.euclideanHausdorffMeasure_sphere_inter_sphere_eq_zero_of_finrank`: general-dimension
  Hausdorff nullity of hyperplane slices and two-sphere intersections (`dim E ≥ 2`).
* `Metric.euclideanHausdorffMeasure_sphere_fin_three`: `μHE[2] (sphere c r) = 4 * π * r ^ 2` for
  `r ≥ 0` in `EuclideanSpace ℝ (Fin 3)`.
* `Metric.euclideanHausdorffMeasure_openSphericalCap_fin_three`,
  `Metric.euclideanHausdorffMeasure_closedSphericalCap_fin_three`: exact unit-sphere cap area
  `2 * π * (1 - t)` for `t ∈ [-1, 1]`.
* `Metric.euclideanHausdorffMeasure_sphere_inter_openHalfSpace_fin_three`,
  `Metric.euclideanHausdorffMeasure_sphere_hyperplane_eq_zero`,
  `Metric.euclideanHausdorffMeasure_sphere_inter_closedHalfSpace_fin_three`: exact area
  `2 * π * r * (r - h)` of open and closed half-space slices and nullity of hyperplane slices.
* `Metric.euclideanHausdorffMeasure_sphere_inter_ball_fin_three`,
  `Metric.euclideanHausdorffMeasure_sphere_inter_closedBall_fin_three`,
  `Metric.euclideanHausdorffMeasure_sphere_inter_sphere_eq_zero`: area of
  `sphere c₁ r₁ ∩ ball c₂ r₂` and `sphere c₁ r₁ ∩ closedBall c₂ r₂`, and nullity of
  `sphere c₁ r₁ ∩ sphere c₂ r₂`.
* `Metric.euclideanHausdorffMeasure_sphere_inter_openHalfSpace_zero_fin_three`,
  `Metric.euclideanHausdorffMeasure_openHemisphere_fin_three`,
  `Metric.euclideanHausdorffMeasure_sphereEquator_fin_three`: hemisphere area and equatorial
  slice nullity corollaries.

## References

* Daniel J. Cole, Stuart J. Hall, Rachael Pirie, *Riemannian Geometry and Molecular Surfaces I:
  Spectrum of the Laplacian*, arXiv:2201.04230 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Metric

/-! ### General Bridge Between Hausdorff Measure and Uniform Sphere Measure -/

section GeneralSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On the unit sphere of any finite-dimensional real inner product space `E`, the
`(dim E - 1)`-dimensional Euclidean Hausdorff measure of any subset `s` (pushed into `E`) equals
`μHE[dim E - 1] (sphere 0 1) * uniformSphereMeasure E s`, with no measurability assumption
on `s`. -/
theorem euclideanHausdorffMeasure_image_sphere_zero_one (s : Set (sphere (0 : E) 1)) :
    μHE[Module.finrank ℝ E - 1] (((↑) : sphere (0 : E) 1 → E) '' s) =
      μHE[Module.finrank ℝ E - 1] (sphere (0 : E) 1) *
        TauCeti.Probability.uniformSphereMeasure E s := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : E) 0] using x.property⟩
    have hs : s = ∅ := Set.eq_empty_of_isEmpty s
    simp [hs]
  · have hcoe_emb : MeasurableEmbedding ((↑) : sphere (0 : E) 1 → E) :=
      MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
    have hsub : (((↑) : sphere (0 : E) 1 → E) '' s) ⊆ sphere (0 : E) 1 := by
      rintro y ⟨x, _, rfl⟩
      exact x.property
    have htoSphere :
        μHE[Module.finrank ℝ E - 1] (((↑) : sphere (0 : E) 1 → E) '' s) =
          (volume : Measure E).toSphere s := by
      calc μHE[Module.finrank ℝ E - 1] (((↑) : sphere (0 : E) 1 → E) '' s)
          = ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (sphere (0 : E) 1))
              (((↑) : sphere (0 : E) 1 → E) '' s) := by
            rw [Measure.restrict_apply' isClosed_sphere.measurableSet,
              Set.inter_eq_left.mpr hsub]
        _ = ((volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E))
              (((↑) : sphere (0 : E) 1 → E) '' s) := by
            rw [TauCeti.euclideanHausdorffMeasure_restrict_sphere]
        _ = (volume : Measure E).toSphere s := by
            rw [hcoe_emb.map_apply, Subtype.coe_injective.preimage_image]
    have huniv :
        μHE[Module.finrank ℝ E - 1] (sphere (0 : E) 1) = (volume : Measure E).toSphere univ := by
      rw [Measure.toSphere_apply_univ, ← TauCeti.euclideanHausdorffMeasure_sphere_zero_one]
    have hne0 : (volume : Measure E).toSphere univ ≠ 0 :=
      Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
    have hnetop : (volume : Measure E).toSphere univ ≠ ⊤ := measure_ne_top _ _
    rw [htoSphere, huniv, TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply,
      smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

/-- Rescaled Hausdorff--uniform bridge: for `r > 0` and any `s : Set (sphere (0 : E) 1)`, the
`(dim E - 1)`-dimensional Euclidean Hausdorff measure of `(fun u ↦ c + r • u) '' s` equals
`ENNReal.ofReal r ^ (dim E - 1) * μHE[dim E - 1] (sphere 0 1) * uniformSphereMeasure E s`. -/
theorem euclideanHausdorffMeasure_image_sphere (c : E) {r : ℝ} (hr : 0 < r)
    (s : Set (sphere (0 : E) 1)) :
    μHE[Module.finrank ℝ E - 1] ((fun u : sphere (0 : E) 1 ↦ c + r • (u : E)) '' s) =
      ENNReal.ofReal r ^ (Module.finrank ℝ E - 1) *
        μHE[Module.finrank ℝ E - 1] (sphere (0 : E) 1) *
          TauCeti.Probability.uniformSphereMeasure E s := by
  let φ : E ≃ᵐ E :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c)).toMeasurableEquiv
  have hφ : ⇑φ = fun u : E ↦ c + r • u := rfl
  let A : Set E := ((↑) : sphere (0 : E) 1 → E) '' s
  have hA_sub : A ⊆ sphere (0 : E) 1 := by
    rintro y ⟨x, _, rfl⟩
    exact x.property
  have himage : (fun u : sphere (0 : E) 1 ↦ c + r • (u : E)) '' s = φ '' A := by
    ext y
    simp only [Set.mem_image, A, hφ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x : E), ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have himage_sub : φ '' A ⊆ sphere c r := by
    rintro y ⟨w, hw, rfl⟩
    have hw_norm : ‖w‖ = 1 := by
      have hw' : w ∈ sphere (0 : E) 1 := hA_sub hw
      simpa using hw'
    simp [hφ, mem_sphere_iff_norm, norm_smul, Real.norm_of_nonneg hr.le, hw_norm]
  rw [himage, ← Set.inter_eq_left.mpr himage_sub,
    ← Measure.restrict_apply' isClosed_sphere.measurableSet,
    TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (Module.finrank ℝ E - 1) c hr,
    _root_.smul_apply, smul_eq_mul, ← hφ, φ.map_apply,
    Measure.restrict_apply' isClosed_sphere.measurableSet, φ.preimage_image,
    Set.inter_eq_left.mpr hA_sub, euclideanHausdorffMeasure_image_sphere_zero_one, mul_assoc]

private lemma uniformSphereMeasure_inner_eq_const_zero (hd : 2 ≤ Module.finrank ℝ E)
    {u : E} (hu : u ≠ 0) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure E {x : sphere (0 : E) 1 | ⟪u, (x : E)⟫ = t} = 0 := by
  have hmeas : Measurable (fun x : sphere (0 : E) 1 ↦ ⟪u, (x : E)⟫) := by fun_prop
  have hset : {x : sphere (0 : E) 1 | ⟪u, (x : E)⟫ = t} =
      (fun x : sphere (0 : E) 1 ↦ ⟪u, (x : E)⟫) ⁻¹' {t} := rfl
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton t),
    TauCeti.Probability.map_inner_uniformSphereMeasure hd u,
    Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpre :
      (fun y : ℝ ↦ ‖u‖ * (-1 + 2 * y)) ⁻¹' {t} = {(t / ‖u‖ + 1) / 2} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      field_simp [hu_pos.ne']
      linarith
    · intro hy
      rw [hy]
      field_simp [hu_pos.ne']
      ring
  rw [hpre, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sphere_sep_eq_image_sphere {c : E} {r : ℝ} (hr : 0 < r) (P : ℝ → Prop)
    (u : E) :
    {x ∈ Metric.sphere c r | P ⟪x - c, u⟫} =
      (fun v : sphere (0 : E) 1 ↦ c + r • (v : E)) ''
        {v : sphere (0 : E) 1 | P (r * ⟪(v : E), u⟫)} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx_sph, hx_P⟩
    have hx_norm : ‖x - c‖ = r := by simpa [mem_sphere_iff_norm] using hx_sph
    have hv_mem : r⁻¹ • (x - c) ∈ sphere (0 : E) 1 := by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        hx_norm, inv_mul_cancel₀ hr.ne']
    refine ⟨⟨r⁻¹ • (x - c), hv_mem⟩, ?_, ?_⟩
    · change P (r * ⟪r⁻¹ • (x - c), u⟫)
      rwa [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    · simp [smul_smul, mul_inv_cancel₀ hr.ne']
  · rintro ⟨v, hv_P, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [mem_sphere_iff_norm, norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere v]
    · simpa [add_sub_cancel_left, real_inner_smul_left] using hv_P

/-- In any finite-dimensional real inner product space of dimension at least `2`, every affine
hyperplane slice `{x ∈ Metric.sphere c r | ⟪x - c, u⟫ = h}` (`r > 0`, `u ≠ 0`) has
`(dim E - 1)`-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_sphere_hyperplane_eq_zero_of_finrank
    (hd : 2 ≤ Module.finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) {u : E} (hu : u ≠ 0) (h : ℝ) :
    μHE[Module.finrank ℝ E - 1] {x ∈ Metric.sphere c r | ⟪x - c, u⟫ = h} = 0 := by
  have hset : {x ∈ Metric.sphere c r | ⟪x - c, u⟫ = h} =
      (fun v : sphere (0 : E) 1 ↦ c + r • (v : E)) ''
        {v : sphere (0 : E) 1 | ⟪u, (v : E)⟫ = h / r} := by
    rw [sphere_sep_eq_image_sphere hr (fun z ↦ z = h) u]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq]
    rw [real_inner_comm (v : E) u]
    constructor
    · intro hv
      field_simp [hr.ne']
      linarith
    · intro hv
      rw [hv]
      field_simp [hr.ne']
  rw [hset, euclideanHausdorffMeasure_image_sphere c hr,
    uniformSphereMeasure_inner_eq_const_zero hd hu (h / r), mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sphere_inter_sphere_subset_hyperplane (c₁ c₂ : E) (r₁ r₂ : ℝ) :
    Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ ⊆
      {x ∈ Metric.sphere c₁ r₁ |
        ⟪x - c₁, c₂ - c₁⟫ = (r₁ ^ 2 - r₂ ^ 2 + dist c₁ c₂ ^ 2) / 2} := by
  intro x ⟨hx₁, hx₂⟩
  refine ⟨hx₁, ?_⟩
  have h1 : ‖x - c₁‖ = r₁ := by simpa [mem_sphere_iff_norm] using hx₁
  have h2 : ‖x - c₂‖ = r₂ := by simpa [mem_sphere_iff_norm] using hx₂
  have hd : ‖c₂ - c₁‖ = dist c₁ c₂ := by rw [dist_comm, dist_eq_norm]
  have hsub : x - c₂ = (x - c₁) - (c₂ - c₁) := by abel
  have hsq : r₂ ^ 2 = r₁ ^ 2 - 2 * ⟪x - c₁, c₂ - c₁⟫ + dist c₁ c₂ ^ 2 := by
    calc r₂ ^ 2 = ‖x - c₂‖ ^ 2 := by rw [h2]
      _ = ‖(x - c₁) - (c₂ - c₁)‖ ^ 2 := by rw [hsub]
      _ = ‖x - c₁‖ ^ 2 - 2 * ⟪x - c₁, c₂ - c₁⟫ + ‖c₂ - c₁‖ ^ 2 := by
          rw [norm_sub_sq_real]
      _ = r₁ ^ 2 - 2 * ⟪x - c₁, c₂ - c₁⟫ + dist c₁ c₂ ^ 2 := by rw [h1, hd]
  linarith

/-- In any finite-dimensional real inner product space of dimension at least `2`, the
intersection of two spheres with distinct centers (`r₁ > 0`, `c₁ ≠ c₂`) has
`(dim E - 1)`-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_sphere_inter_sphere_eq_zero_of_finrank
    (hd : 2 ≤ Module.finrank ℝ E) (c₁ c₂ : E) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (r₂ : ℝ) (hc : c₁ ≠ c₂) :
    μHE[Module.finrank ℝ E - 1] (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂) = 0 :=
  measure_mono_null (sphere_inter_sphere_subset_hyperplane c₁ c₂ r₁ r₂)
    (euclideanHausdorffMeasure_sphere_hyperplane_eq_zero_of_finrank hd c₁ hr₁
      (sub_ne_zero.mpr hc.symm) ((r₁ ^ 2 - r₂ ^ 2 + dist c₁ c₂ ^ 2) / 2))

end GeneralSphere

/-! ### Surface Area of Three-Dimensional Spheres and Spherical Caps -/

private lemma four_mul_pi_eq_unit_sphere_fin_three :
    2 * Real.pi ^ ((3 : ℝ) / 2) / Real.Gamma ((3 : ℝ) / 2) = 4 * Real.pi := by
  have hG : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hG, hp]
  field_simp [hsqrt]
  ring

/-- Every sphere `Metric.sphere c r` (`r ≥ 0`) in `EuclideanSpace ℝ (Fin 3)` has normalized
`2`-dimensional Euclidean Hausdorff measure `4 * π * r ^ 2`. -/
theorem euclideanHausdorffMeasure_sphere_fin_three (c : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 ≤ r) :
    μHE[2] (Metric.sphere c r) = ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have := Measure.nullSingletonClass_hausdorff
      (EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) < 2)
    rw [Metric.sphere_zero, Measure.euclideanHausdorffMeasure_def, _root_.smul_apply,
      measure_singleton]
    simp
  · have h1 := TauCeti.euclideanHausdorffMeasure_sphere c hr_pos
    have h0 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin 3))
    have h0_val :=
      TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := EuclideanSpace ℝ (Fin 3))
    rw [finrank_euclideanSpace_fin] at h1 h0 h0_val
    norm_num at h1 h0 h0_val
    rw [h0] at h0_val
    rw [h1, h0_val, four_mul_pi_eq_unit_sphere_fin_three, ← ENNReal.ofReal_pow hr_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]

private lemma betaMeasure_one_one_Ioi {z : ℝ} (hz1 : 0 ≤ z) :
    ProbabilityTheory.betaMeasure 1 1 (Set.Ioi z) = ENNReal.ofReal (1 - z) := by
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul,
      show (1 : ℝ) + 1 = 1 + 1 by rfl, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one,
      div_one]
  have hdens :
      (fun x : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal 1 1 x)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := hx
      rw [Set.indicator_of_mem hx_mem, ProbabilityTheory.betaPDFReal,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)), hbeta]
      simp
    · have hx_nmem : x ∉ Set.Ioo (0 : ℝ) 1 := hx
      rw [Set.indicator_of_notMem hx_nmem, ProbabilityTheory.betaPDFReal,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]
      simp
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi z = Set.Ioo z 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    exact ⟨fun ⟨hx, hzx⟩ ↦ ⟨hzx, hx.2⟩, fun ⟨hzx, hx1⟩ ↦ ⟨⟨lt_of_le_of_lt hz1 hzx, hx1⟩, hzx⟩⟩
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ measurableSet_Ioi, hdens, setLIntegral_indicator measurableSet_Ioo,
    setLIntegral_const, one_mul, hinter, Real.volume_Ioo]

/-- Every open spherical cap `Metric.openSphericalCap u t` on the unit sphere of
`EuclideanSpace ℝ (Fin 3)` (`‖u‖ = 1`, `-1 ≤ t ≤ 1`) has `2`-dimensional normalized Euclidean
Hausdorff measure `2 * π * (1 - t)`. -/
theorem euclideanHausdorffMeasure_openSphericalCap_fin_three
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) {t : ℝ} (ht1 : -1 ≤ t) (_ht2 : t ≤ 1) :
    μHE[2] (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ''
        Metric.openSphericalCap u t) =
      ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  have hbridge :=
    euclideanHausdorffMeasure_image_sphere_zero_one (E := EuclideanSpace ℝ (Fin 3))
      (Metric.openSphericalCap u t)
  rw [finrank_euclideanSpace_fin] at hbridge
  norm_num at hbridge
  have hsph :
      μHE[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = ENNReal.ofReal (4 * Real.pi) := by
    simpa using
      euclideanHausdorffMeasure_sphere_fin_three (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one
  have hcap :
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
          (Metric.openSphericalCap u t) =
        ENNReal.ofReal ((1 - t) / 2) := by
    have hset :
        Metric.openSphericalCap u t =
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              ⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫) ⁻¹'
            Set.Ioi t := by
      ext x
      simp only [Metric.mem_openSphericalCap, Set.mem_preimage, Set.mem_Ioi, real_inner_comm]
    have hmeas :
        Measurable
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            ⟪u, (x : EuclideanSpace ℝ (Fin 3))⟫) := by
      fun_prop
    have hpre : (fun y : ℝ ↦ -1 + 2 * y) ⁻¹' Set.Ioi t = Set.Ioi ((1 + t) / 2) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ioi]
      constructor <;> intro hy <;> linarith
    have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    rw [hset, ← Measure.map_apply hmeas measurableSet_Ioi,
      TauCeti.Probability.map_inner_uniformSphereMeasure hd u,
      finrank_euclideanSpace_fin, hu]
    norm_num
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, hpre,
      betaMeasure_one_one_Ioi (by linarith)]
    congr 1
    ring
  rw [hbridge, hsph, hcap, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma measure_union_eq_left_of_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : μ t = 0) : μ (s ∪ t) = μ s :=
  le_antisymm ((measure_union_le s t).trans (by simp [ht])) (measure_mono Set.subset_union_left)

/-- Every closed spherical cap `Metric.closedSphericalCap u t` on the unit sphere of
`EuclideanSpace ℝ (Fin 3)` (`‖u‖ = 1`, `-1 ≤ t ≤ 1`) has `2`-dimensional normalized Euclidean
Hausdorff measure `2 * π * (1 - t)`. -/
theorem euclideanHausdorffMeasure_closedSphericalCap_fin_three
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    μHE[2] (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ''
        Metric.closedSphericalCap u t) =
      ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := (↑)
  have hunion :
      ι '' Metric.closedSphericalCap u t =
        (ι '' Metric.openSphericalCap u t) ∪
          {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | ⟪x - 0, u⟫ = t} := by
    ext x
    simp only [Set.mem_image, Metric.mem_closedSphericalCap, Metric.mem_openSphericalCap,
      Set.mem_union, Set.mem_sep_iff, sub_zero, Subtype.exists, exists_prop, ι]
    constructor
    · rintro ⟨v, hv, hvt, rfl⟩
      rcases lt_or_eq_of_le hvt with hlt | heq
      · exact Or.inl ⟨v, hv, hlt, rfl⟩
      · exact Or.inr ⟨hv, heq.symm⟩
    · rintro (⟨v, hv, hlt, rfl⟩ | ⟨hx, heq⟩)
      · exact ⟨v, hv, hlt.le, rfl⟩
      · exact ⟨x, hx, heq.ge, rfl⟩
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hnull :
      μHE[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | ⟪x - 0, u⟫ = t} = 0 := by
    have hgen :=
      euclideanHausdorffMeasure_sphere_hyperplane_eq_zero_of_finrank hd 0 zero_lt_one hu_ne t
    rwa [finrank_euclideanSpace_fin] at hgen
  rw [hunion, measure_union_eq_left_of_null hnull,
    euclideanHausdorffMeasure_openSphericalCap_fin_three u hu ht1 ht2]

/-! ### Half-Space Slices, Ball Intersections, and Sphere Intersections in `ℝ³` -/

/-- For any sphere `Metric.sphere c r` (`r > 0`) in `EuclideanSpace ℝ (Fin 3)`, unit vector `u`,
and threshold `h ∈ [-r, r]`, the open half-space slice `{x ∈ sphere c r | h < ⟪x - c, u⟫}` has
`2`-dimensional Euclidean Hausdorff measure `2 * π * r * (r - h)`. -/
theorem euclideanHausdorffMeasure_sphere_inter_openHalfSpace_fin_three
    (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) {h : ℝ} (hh1 : -r ≤ h) (hh2 : h ≤ r) :
    μHE[2] {x ∈ Metric.sphere c r | h < ⟪x - c, u⟫} =
      ENNReal.ofReal (2 * Real.pi * r * (r - h)) := by
  have hset :
      {x ∈ Metric.sphere c r | h < ⟪x - c, u⟫} =
        (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            c + r • (v : EuclideanSpace ℝ (Fin 3))) ''
          Metric.openSphericalCap u (h / r) := by
    rw [sphere_sep_eq_image_sphere hr (fun z ↦ h < z) u]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Metric.mem_openSphericalCap]
    exact (div_lt_iff₀' hr).symm
  let φ : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c)).toMeasurableEquiv
  have hφ : ⇑φ = fun v : EuclideanSpace ℝ (Fin 3) ↦ c + r • v := rfl
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ''
      Metric.openSphericalCap u (h / r)
  have hU_sub : U ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rintro y ⟨v, _, rfl⟩
    exact v.property
  have himage :
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ c + r • (v : EuclideanSpace ℝ (Fin 3))) ''
          Metric.openSphericalCap u (h / r) =
        φ '' U := by
    ext y
    simp only [Set.mem_image, U, hφ]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(v : EuclideanSpace ℝ (Fin 3)), ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
  have hφU_sub : φ '' U ⊆ Metric.sphere c r := by
    rintro y ⟨w, hw, rfl⟩
    have hw_norm : ‖w‖ = 1 := by
      have hw' : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := hU_sub hw
      simpa using hw'
    simp [hφ, mem_sphere_iff_norm, norm_smul, Real.norm_of_nonneg hr.le, hw_norm]
  rw [hset, himage, ← Set.inter_eq_left.mpr hφU_sub,
    ← Measure.restrict_apply' isClosed_sphere.measurableSet,
    TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map 2 c hr, _root_.smul_apply,
    smul_eq_mul, ← hφ, φ.map_apply, Measure.restrict_apply' isClosed_sphere.measurableSet,
    φ.preimage_image, Set.inter_eq_left.mpr hU_sub,
    euclideanHausdorffMeasure_openSphericalCap_fin_three u hu ((le_div_iff₀ hr).mpr (by linarith))
      ((div_le_iff₀ hr).mpr (by linarith)),
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le 2)]
  congr 1
  field_simp [hr.ne']

/-- For any sphere `Metric.sphere c r` (`r > 0`) in `EuclideanSpace ℝ (Fin 3)` and any unit vector
`u`, every hyperplane slice `{x ∈ sphere c r | ⟪x - c, u⟫ = h}` has `2`-dimensional Euclidean
Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_sphere_hyperplane_eq_zero
    (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (h : ℝ) :
    μHE[2] {x ∈ Metric.sphere c r | ⟪x - c, u⟫ = h} = 0 := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hgen := euclideanHausdorffMeasure_sphere_hyperplane_eq_zero_of_finrank hd c hr hu_ne h
  rwa [finrank_euclideanSpace_fin] at hgen

/-- For any sphere `Metric.sphere c r` (`r > 0`) in `EuclideanSpace ℝ (Fin 3)`, unit vector `u`,
and threshold `h ∈ [-r, r]`, the closed half-space slice `{x ∈ sphere c r | h ≤ ⟪x - c, u⟫}` has
`2`-dimensional Euclidean Hausdorff measure `2 * π * r * (r - h)`. -/
theorem euclideanHausdorffMeasure_sphere_inter_closedHalfSpace_fin_three
    (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) {h : ℝ} (hh1 : -r ≤ h) (hh2 : h ≤ r) :
    μHE[2] {x ∈ Metric.sphere c r | h ≤ ⟪x - c, u⟫} =
      ENNReal.ofReal (2 * Real.pi * r * (r - h)) := by
  have hunion :
      {x ∈ Metric.sphere c r | h ≤ ⟪x - c, u⟫} =
        {x ∈ Metric.sphere c r | h < ⟪x - c, u⟫} ∪
          {x ∈ Metric.sphere c r | ⟪x - c, u⟫ = h} := by
    ext x
    simp only [Set.mem_sep_iff, Set.mem_union]
    constructor
    · rintro ⟨hx, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, heq.symm⟩
    · rintro (⟨hx, hlt⟩ | ⟨hx, heq⟩)
      · exact ⟨hx, hlt.le⟩
      · exact ⟨hx, heq.ge⟩
  rw [hunion,
    measure_union_eq_left_of_null (euclideanHausdorffMeasure_sphere_hyperplane_eq_zero c hr hu h),
    euclideanHausdorffMeasure_sphere_inter_openHalfSpace_fin_three c hr hu hh1 hh2]

private lemma sphere_inter_ball_eq_sep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c₁ c₂ : V) {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hlo : |r₁ - r₂| < dist c₁ c₂) :
    let d := dist c₁ c₂
    let u := (1 / d) • (c₂ - c₁)
    Metric.sphere c₁ r₁ ∩ Metric.ball c₂ r₂ =
      {x ∈ Metric.sphere c₁ r₁ |
        EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ d < ⟪x - c₁, u⟫} := by
  intro d u
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hlo
  have hnorm_c : ‖c₂ - c₁‖ = d := by rw [← dist_eq_norm, dist_comm]
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hd_pos.le), hnorm_c,
      one_div_mul_cancel hd_pos.ne']
  have hdiff_c : c₂ - c₁ = d • u := by
    dsimp only [u]
    rw [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul]
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_sep_iff]
  refine and_congr_right fun hx₁ ↦ ?_
  have hx1_norm : ‖x - c₁‖ = r₁ := by simpa [mem_sphere_iff_norm] using hx₁
  have hx_sub : x - c₂ = (x - c₁) - d • u := by rw [← hdiff_c]; abel
  have hdist_sq : dist x c₂ ^ 2 = r₁ ^ 2 - 2 * d * ⟪x - c₁, u⟫ + d ^ 2 := by
    calc dist x c₂ ^ 2 = ‖x - c₂‖ ^ 2 := by rw [dist_eq_norm]
      _ = ‖(x - c₁) - d • u‖ ^ 2 := by rw [hx_sub]
      _ = ‖x - c₁‖ ^ 2 - 2 * ⟪x - c₁, d • u⟫ + ‖d • u‖ ^ 2 := by
          rw [norm_sub_sq_real]
      _ = r₁ ^ 2 - 2 * d * ⟪x - c₁, u⟫ + d ^ 2 := by
          rw [hx1_norm, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hd_pos.le,
            hu_norm, mul_one]
          ring
  rw [← sq_lt_sq₀ dist_nonneg hr₂.le, hdist_sq, EuclideanGeometry.ballOverlapSignedDist₁_def,
    div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

private lemma sphere_inter_closedBall_eq_sep {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (c₁ c₂ : V) {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hlo : |r₁ - r₂| < dist c₁ c₂) :
    let d := dist c₁ c₂
    let u := (1 / d) • (c₂ - c₁)
    Metric.sphere c₁ r₁ ∩ Metric.closedBall c₂ r₂ =
      {x ∈ Metric.sphere c₁ r₁ |
        EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ d ≤ ⟪x - c₁, u⟫} := by
  intro d u
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hlo
  have hnorm_c : ‖c₂ - c₁‖ = d := by rw [← dist_eq_norm, dist_comm]
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hd_pos.le), hnorm_c,
      one_div_mul_cancel hd_pos.ne']
  have hdiff_c : c₂ - c₁ = d • u := by
    dsimp only [u]
    rw [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul]
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_sep_iff]
  refine and_congr_right fun hx₁ ↦ ?_
  have hx1_norm : ‖x - c₁‖ = r₁ := by simpa [mem_sphere_iff_norm] using hx₁
  have hx_sub : x - c₂ = (x - c₁) - d • u := by rw [← hdiff_c]; abel
  have hdist_sq : dist x c₂ ^ 2 = r₁ ^ 2 - 2 * d * ⟪x - c₁, u⟫ + d ^ 2 := by
    calc dist x c₂ ^ 2 = ‖x - c₂‖ ^ 2 := by rw [dist_eq_norm]
      _ = ‖(x - c₁) - d • u‖ ^ 2 := by rw [hx_sub]
      _ = ‖x - c₁‖ ^ 2 - 2 * ⟪x - c₁, d • u⟫ + ‖d • u‖ ^ 2 := by
          rw [norm_sub_sq_real]
      _ = r₁ ^ 2 - 2 * d * ⟪x - c₁, u⟫ + d ^ 2 := by
          rw [hx1_norm, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hd_pos.le,
            hu_norm, mul_one]
          ring
  rw [← sq_le_sq₀ dist_nonneg hr₂.le, hdist_sq, EuclideanGeometry.ballOverlapSignedDist₁_def,
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- In `EuclideanSpace ℝ (Fin 3)`, if two spheres/balls satisfy `r₁ > 0`, `r₂ > 0`, and
`|r₁ - r₂| < dist c₁ c₂ < r₁ + r₂`, then `Metric.sphere c₁ r₁ ∩ Metric.ball c₂ r₂` has
`2`-dimensional Euclidean Hausdorff measure
`2 * π * r₁ * (r₁ - EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ (dist c₁ c₂))`. -/
theorem euclideanHausdorffMeasure_sphere_inter_ball_fin_three
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hlo : |r₁ - r₂| < dist c₁ c₂) (hhi : dist c₁ c₂ < r₁ + r₂) :
    μHE[2] (Metric.sphere c₁ r₁ ∩ Metric.ball c₂ r₂) =
      ENNReal.ofReal (2 * Real.pi * r₁ *
        (r₁ - EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ (dist c₁ c₂))) := by
  let d : ℝ := dist c₁ c₂
  let u : EuclideanSpace ℝ (Fin 3) := (1 / d) • (c₂ - c₁)
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hlo
  have hu_norm : ‖u‖ = 1 := by
    have hnorm_c : ‖c₂ - c₁‖ = d := by rw [← dist_eq_norm, dist_comm]
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hd_pos.le), hnorm_c,
      one_div_mul_cancel hd_pos.ne']
  have hh1 : -r₁ ≤ EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ d :=
    (EuclideanGeometry.neg_lt_ballOverlapSignedDist₁ hr₁ hr₂ hlo).le
  have hh2 : EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ d ≤ r₁ :=
    (EuclideanGeometry.ballOverlapSignedDist₁_lt hlo hhi).le
  rw [sphere_inter_ball_eq_sep c₁ c₂ hr₂ hlo]
  exact euclideanHausdorffMeasure_sphere_inter_openHalfSpace_fin_three c₁ hr₁ hu_norm hh1 hh2

/-- In `EuclideanSpace ℝ (Fin 3)`, if two balls satisfy `r₁ > 0`, `r₂ > 0`, and
`|r₁ - r₂| < dist c₁ c₂ < r₁ + r₂`, then `Metric.sphere c₁ r₁ ∩ Metric.closedBall c₂ r₂`
has the same `2`-dimensional Hausdorff measure as `Metric.sphere c₁ r₁ ∩ Metric.ball c₂ r₂`. -/
theorem euclideanHausdorffMeasure_sphere_inter_closedBall_fin_three
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hlo : |r₁ - r₂| < dist c₁ c₂) (hhi : dist c₁ c₂ < r₁ + r₂) :
    μHE[2] (Metric.sphere c₁ r₁ ∩ Metric.closedBall c₂ r₂) =
      ENNReal.ofReal (2 * Real.pi * r₁ *
        (r₁ - EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ (dist c₁ c₂))) := by
  let d : ℝ := dist c₁ c₂
  let u : EuclideanSpace ℝ (Fin 3) := (1 / d) • (c₂ - c₁)
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hlo
  have hu_norm : ‖u‖ = 1 := by
    have hnorm_c : ‖c₂ - c₁‖ = d := by rw [← dist_eq_norm, dist_comm]
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hd_pos.le), hnorm_c,
      one_div_mul_cancel hd_pos.ne']
  have hh1 : -r₁ ≤ EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ d :=
    (EuclideanGeometry.neg_lt_ballOverlapSignedDist₁ hr₁ hr₂ hlo).le
  have hh2 : EuclideanGeometry.ballOverlapSignedDist₁ r₁ r₂ d ≤ r₁ :=
    (EuclideanGeometry.ballOverlapSignedDist₁_lt hlo hhi).le
  rw [sphere_inter_closedBall_eq_sep c₁ c₂ hr₂ hlo]
  exact euclideanHausdorffMeasure_sphere_inter_closedHalfSpace_fin_three c₁ hr₁ hu_norm hh1 hh2

/-- In `EuclideanSpace ℝ (Fin 3)`, the intersection of two spheres with distinct centers
(`r₁ > 0`, `r₂ > 0`, `c₁ ≠ c₂`) has `2`-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_sphere_inter_sphere_eq_zero
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr₂ : 0 < r₂)
    (hc : c₁ ≠ c₂) :
    μHE[2] (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂) = 0 := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have h := euclideanHausdorffMeasure_sphere_inter_sphere_eq_zero_of_finrank hd c₁ c₂ hr₁ r₂ hc
  rwa [finrank_euclideanSpace_fin] at h

/-! ### Hemisphere and Equatorial Corollaries -/

/-- Every open hemisphere `{x ∈ sphere c r | 0 < ⟪x - c, u⟫}` (`r > 0`, `‖u‖ = 1`) in
`EuclideanSpace ℝ (Fin 3)` has `2`-dimensional Euclidean Hausdorff measure `2 * π * r ^ 2`. -/
theorem euclideanHausdorffMeasure_sphere_inter_openHalfSpace_zero_fin_three
    (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    μHE[2] {x ∈ Metric.sphere c r | 0 < ⟪x - c, u⟫} =
      ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
  have h := euclideanHausdorffMeasure_sphere_inter_openHalfSpace_fin_three c hr hu
    (neg_nonpos.mpr hr.le) hr.le
  rwa [sub_zero, show 2 * Real.pi * r * r = 2 * Real.pi * r ^ 2 by ring] at h

/-- Every open hemisphere `Metric.openHemisphere u` (`‖u‖ = 1`) on the unit sphere of
`EuclideanSpace ℝ (Fin 3)` has `2`-dimensional Euclidean Hausdorff measure `2 * π`. -/
theorem euclideanHausdorffMeasure_openHemisphere_fin_three
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    μHE[2] (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ''
        Metric.openHemisphere u) =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [Metric.openHemisphere_def]
  have h := euclideanHausdorffMeasure_openSphericalCap_fin_three u hu (t := 0) (by norm_num)
    (by norm_num)
  simpa using h

/-- Every equatorial slice `{x ∈ sphere c r | ⟪x - c, u⟫ = 0}` (`r > 0`, `‖u‖ = 1`) in
`EuclideanSpace ℝ (Fin 3)` has `2`-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_sphereEquator_fin_three
    (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    μHE[2] {x ∈ Metric.sphere c r | ⟪x - c, u⟫ = 0} = 0 :=
  euclideanHausdorffMeasure_sphere_hyperplane_eq_zero c hr hu 0

end Metric

end
