module

public import PaperLib.Geometry.Hyperbolic.TriangleExistence
public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.LinearIsometry
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Surface Area of the 2-Sphere, Spherical Lunes, Girard's Theorem, and Equilateral Median Ratio

This module develops classical intrinsic spherical area and equilateral geometry on unit spheres
`Metric.sphere (0 : E) 1` (especially `S² ⊆ EuclideanSpace ℝ (Fin 3)`), built directly on
Mathlib's `MeasureTheory.Measure.toSphere` and TauCeti's normalized Euclidean Hausdorff measure
`μHE[2]`:

1. **Orthogonal invariance, total area, and nullity of equators**: every `e : E ≃ₗᵢ[ℝ] F` induces
   a measure-preserving map `e.sphereEquiv 1` on `Measure.toSphere volume`; every equator
   `{x | ⟪x, n⟫ = 0}` (`n ≠ 0`) has measure `0`; on `S² ⊆ ℝ³`, total area is `4π`, open
   hemispheres have area `2π`, and radius-`R` spheres have `μHE[2]`-area `4π R²`.
2. **Spherical lunes (digons)**: `sphericalLune n₁ n₂ = {x | 0 < ⟪x, n₁⟫ ∧ 0 < ⟪x, n₂⟫}` has
   surface measure `2 * (π - angle n₁ n₂)` on `S²` for all unit (or nonzero) normals.
3. **Spherical triangles and Girard's theorem**: for linearly independent `a, b, c ∈ S²`,
   `sphericalTriangle a b c` has surface measure `sphericalTriangleExcess a b c > 0`, and its
   radial rescaling on the radius-`R` sphere has `μHE[2]`-area `R² * sphericalTriangleExcess a b c`.
4. **Spherical equilateral triangles and the median ratio**: `sphericalEquilateralSide` and
   `sphericalEquilateralAngle` form an order isomorphism `Ioo (π / 3) π ≃o Ioo 0 (2π / 3)`
   realized on `S²`, and every equilateral spherical triangle satisfies
   `tan(DF) = (1 / 2) * tan(BD)` and `(1 / 3) * AF < DF`.

## Main declarations

- `InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume`,
  `InnerProductGeometry.toSphere_volume_image_sphereEquiv`,
  `InnerProductGeometry.toSphere_volume_preimage_sphereEquiv`,
  `InnerProductGeometry.toSphere_volume_greatCircle_eq_zero`,
  `InnerProductGeometry.toSphere_volume_univ_fin3`,
  `InnerProductGeometry.toSphere_volume_univ_fin3_toReal`,
  `InnerProductGeometry.euclideanHausdorffMeasure_sphere_fin3`,
  `InnerProductGeometry.toSphere_volume_openHemisphere_fin3`.
- `InnerProductGeometry.sphericalLune`, `InnerProductGeometry.toSphere_volume_sphericalLune`,
  `InnerProductGeometry.toSphere_volume_sphericalLune_of_ne_zero`.
- `InnerProductGeometry.sphericalTriangleNormal`, `InnerProductGeometry.sphericalTriangle`,
  `InnerProductGeometry.sphericalTriangleExcess`,
  `InnerProductGeometry.toSphere_volume_sphericalTriangle`,
  `InnerProductGeometry.sphericalTriangleExcess_pos`,
  `InnerProductGeometry.pi_lt_sphericalAngle_sum`,
  `InnerProductGeometry.euclideanHausdorffMeasure_smul_sphericalTriangle`.
- `InnerProductGeometry.sphericalEquilateralSide`,
  `InnerProductGeometry.sphericalEquilateralAngle`,
  `InnerProductGeometry.sphericalEquilateralAngleSideOrderIso`,
  `InnerProductGeometry.sphericalAngle_eq_sphericalEquilateralAngle_of_equilateral`,
  `InnerProductGeometry.exists_equilateral_sphericalTriangle_of_angle`,
  `InnerProductGeometry.tan_half_lt_half_tan`,
  `InnerProductGeometry.spherical_equilateral_median_ratio`.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped Pointwise ENNReal RealInnerProductSpace Matrix

namespace InnerProductGeometry

private lemma measure_eq_of_subset_sdiff_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hsub : t ⊆ s) (hnull : μ (s \ t) = 0) : μ s = μ t := by
  refine le_antisymm ?_ (measure_mono hsub)
  calc μ s = μ (t ∪ (s \ t)) := by rw [Set.union_sdiff_cancel hsub]
    _ ≤ μ t + μ (s \ t) := measure_union_le _ _
    _ = μ t := by rw [hnull, add_zero]

private lemma eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

/-! ### Surface Area Measure, Orthogonal Invariance, and Great Circles -/

section SurfaceMeasure

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma measurableEmbedding_sphereEquiv (e : E ≃ₗᵢ[ℝ] F) :
    MeasurableEmbedding (e.sphereEquiv 1) := by
  have heq : (e.sphereEquiv 1 : sphere (0 : E) 1 → sphere (0 : F) 1) = e.sphereHomeomorph 1 :=
    funext fun x ↦ Subtype.ext (by simp)
  exact heq ▸ (e.sphereHomeomorph 1).measurableEmbedding

/-- Every linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` induces a measure-preserving equivalence
`e.sphereEquiv 1` between the unit-sphere surface measures `Measure.toSphere volume`. -/
theorem measurePreserving_sphereEquiv_toSphere_volume (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (e.sphereEquiv 1)
      (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  have hmeas : Measurable (e.sphereEquiv 1) := (measurableEmbedding_sphereEquiv e).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.toSphere_apply' _ (hmeas hs),
    Measure.toSphere_apply' _ hs, e.toLinearEquiv.finrank_eq]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' (e.sphereEquiv 1 ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : F) 1 → F) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨t, ht, (e.sphereEquiv 1 u : F), ⟨e.sphereEquiv 1 u, hu, rfl⟩, by simp [map_smul]⟩
    · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, hx⟩
      refine ⟨t, ht, (e.symm.sphereEquiv 1 v : E), ⟨e.symm.sphereEquiv 1 v, ?_, rfl⟩,
        e.injective (by simpa [map_smul] using hx)⟩
      rwa [show e.sphereEquiv 1 (e.symm.sphereEquiv 1 v) = v from Subtype.ext (by simp)]
  rw [hpre, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

/-- Orthogonal invariance of `Measure.toSphere volume` on images under `e.sphereEquiv 1`. -/
theorem toSphere_volume_image_sphereEquiv (e : E ≃ₗᵢ[ℝ] F) (s : Set (sphere (0 : E) 1)) :
    (volume : Measure F).toSphere (e.sphereEquiv 1 '' s) = (volume : Measure E).toSphere s := by
  have himg : e.sphereEquiv 1 '' s = (e.symm.sphereEquiv 1) ⁻¹' s := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm.sphereEquiv 1 y, hy, Subtype.ext (by simp)⟩⟩
    subst hxy; rwa [show e.symm.sphereEquiv 1 (e.sphereEquiv 1 x) = x from Subtype.ext (by simp)]
  rw [himg]
  exact (measurePreserving_sphereEquiv_toSphere_volume e.symm).measure_preimage_emb
    (measurableEmbedding_sphereEquiv e.symm) s

/-- Orthogonal invariance of `Measure.toSphere volume` on preimages under `e.sphereEquiv 1`. -/
theorem toSphere_volume_preimage_sphereEquiv (e : E ≃ₗᵢ[ℝ] F) (s : Set (sphere (0 : F) 1)) :
    (volume : Measure E).toSphere (e.sphereEquiv 1 ⁻¹' s) = (volume : Measure F).toSphere s :=
  (measurePreserving_sphereEquiv_toSphere_volume e).measure_preimage_emb
    (measurableEmbedding_sphereEquiv e) s

/-- Every great circle `{x : sphere (0 : E) 1 | ⟪(x : E), n⟫ = 0}` with `n ≠ 0` has surface
measure `0`. -/
theorem toSphere_volume_greatCircle_eq_zero {n : E} (hn : n ≠ 0) :
    (volume : Measure E).toSphere {x : sphere (0 : E) 1 | ⟪(x : E), n⟫ = 0} = 0 := by
  rw [Measure.toSphere_apply' _ (isClosed_eq (by fun_prop) continuous_const).measurableSet]
  have hsub : Ioo (0 : ℝ) 1 •
      (((↑) : sphere (0 : E) 1 → E) '' {x : sphere (0 : E) 1 | ⟪(x : E), n⟫ = 0}) ⊆
      ((ℝ ∙ n)ᗮ : Set E) := by
    rintro y ⟨t, _, _, ⟨x, hx, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left,
      show ⟪(x : E), n⟫ = 0 from hx, mul_zero]
  have hne : (ℝ ∙ n)ᗮ ≠ ⊤ := fun htop ↦ hn <| inner_self_eq_zero.mp <|
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (htop.symm ▸ Submodule.mem_top)
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume (ℝ ∙ n)ᗮ hne), mul_zero]

/-- Antipodal negation on `sphere (0 : E) 1` preserves `Measure.toSphere volume`. -/
theorem toSphere_volume_image_neg (s : Set (sphere (0 : E) 1)) :
    (volume : Measure E).toSphere ((fun x : sphere (0 : E) 1 ↦ -x) '' s) =
      (volume : Measure E).toSphere s := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  rw [show (fun x : sphere (0 : E) 1 ↦ -x) = e.sphereEquiv 1 from
    funext fun x ↦ Subtype.ext (by simp [e])]
  exact toSphere_volume_image_sphereEquiv e s

/-- Every open hemisphere has half the surface measure of the unit sphere. -/
theorem two_mul_toSphere_volume_openHemisphere {n : E} (hn : n ≠ 0) :
    2 * (volume : Measure E).toSphere (Metric.openHemisphere n) =
      (volume : Measure E).toSphere Set.univ := by
  have hdisj : Disjoint (Metric.openHemisphere n) (Metric.openHemisphere (-n)) :=
    (Metric.disjoint_openHemisphere_closedHemisphere_neg n).mono_right
      (by rw [Metric.openHemisphere_def, Metric.closedHemisphere_def]
          exact Metric.openSphericalCap_subset_closedSphericalCap (-n) 0)
  have hneg : (fun x : sphere (0 : E) 1 ↦ -x) '' Metric.openHemisphere n =
      Metric.openHemisphere (-n) := by
    ext x; simp only [Set.mem_image, Metric.mem_openHemisphere, inner_neg_right]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa [inner_neg_left] using hy,
      fun hx ↦ ⟨-x, by simpa [inner_neg_left] using hx, neg_neg x⟩⟩
  have hcov : Metric.openHemisphere n ∪ Metric.openHemisphere (-n) =
      Set.univ \ {x : sphere (0 : E) 1 | ⟪(x : E), n⟫ = 0} := by
    ext x
    simp only [Set.mem_union, Metric.mem_openHemisphere, inner_neg_right, Set.mem_sdiff,
      Set.mem_univ, true_and, Set.mem_ofPred_eq, neg_pos]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun hne ↦ (lt_or_gt_of_ne hne).symm⟩
  rw [← measure_sdiff_null (s := Set.univ) (toSphere_volume_greatCircle_eq_zero hn), ← hcov,
    measure_union hdisj (Metric.isOpen_openHemisphere (-n)).measurableSet, ← hneg,
    toSphere_volume_image_neg, two_mul]

end SurfaceMeasure

section Fin3Area

/-- The total surface measure of the unit 2-sphere `S² ⊆ EuclideanSpace ℝ (Fin 3)` is `4π`. -/
theorem toSphere_volume_univ_fin3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  congr 1
  have hG : Real.Gamma ((3 : ℝ) / 2) = √Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hG, hp]; field_simp; ring

/-- The real-valued total surface area of the unit 2-sphere `S² ⊆ ℝ³` is `4π`. -/
theorem toSphere_volume_univ_fin3_toReal :
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ).toReal = 4 * Real.pi := by
  rw [toSphere_volume_univ_fin3, ENNReal.toReal_ofReal (by positivity)]

/-- Every sphere of radius `R > 0` in `EuclideanSpace ℝ (Fin 3)` has `2`-dimensional normalized
Euclidean Hausdorff measure `4π R²`. -/
theorem euclideanHausdorffMeasure_sphere_fin3 (c : EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : 0 < R) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.sphere c R) =
      ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere c hR
  rw [finrank_euclideanSpace_fin] at h; norm_num at h
  rw [h, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Every open hemisphere on `S² ⊆ ℝ³` with nonzero normal `n` has surface area `2π`. -/
theorem toSphere_volume_openHemisphere_fin3 {n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Metric.openHemisphere n) =
      ENNReal.ofReal (2 * Real.pi) := by
  have h2 := congrArg ENNReal.toReal (two_mul_toSphere_volume_openHemisphere hn)
  rw [toSphere_volume_univ_fin3, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)] at h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact congrArg ENNReal.ofReal (by linarith)

end Fin3Area

/-! ### Spherical Lunes (Digons) and the Lune Area Formula -/

section SphericalLune

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open spherical lune (digon) on `sphere (0 : E) 1` cut out by inward normals `n₁, n₂`. -/
def sphericalLune (n₁ n₂ : E) : Set (sphere (0 : E) 1) :=
  {x | 0 < ⟪(x : E), n₁⟫ ∧ 0 < ⟪(x : E), n₂⟫}

/-- Definitional unfolding of `InnerProductGeometry.sphericalLune`. -/
theorem sphericalLune_def (n₁ n₂ : E) :
    sphericalLune n₁ n₂ = {x : sphere (0 : E) 1 | 0 < ⟪(x : E), n₁⟫ ∧ 0 < ⟪(x : E), n₂⟫} :=
  (rfl)

/-- Membership in `sphericalLune n₁ n₂` is `0 < ⟪x, n₁⟫ ∧ 0 < ⟪x, n₂⟫`. -/
@[simp, grind =]
theorem mem_sphericalLune_iff {n₁ n₂ : E} {x : sphere (0 : E) 1} :
    x ∈ sphericalLune n₁ n₂ ↔ 0 < ⟪(x : E), n₁⟫ ∧ 0 < ⟪(x : E), n₂⟫ :=
  Iff.rfl

/-- A spherical lune is the intersection of two open hemispheres. -/
theorem sphericalLune_eq_inter_openHemisphere (n₁ n₂ : E) :
    sphericalLune n₁ n₂ = Metric.openHemisphere n₁ ∩ Metric.openHemisphere n₂ := by
  ext x; simp

/-- Symmetry of `sphericalLune` in its two normals. -/
theorem sphericalLune_comm (n₁ n₂ : E) : sphericalLune n₁ n₂ = sphericalLune n₂ n₁ := by
  ext x; simp only [mem_sphericalLune_iff, and_comm]

/-- A spherical lune with equal normals coincides with the open hemisphere. -/
@[simp]
theorem sphericalLune_self (n : E) : sphericalLune n n = Metric.openHemisphere n := by
  ext x; simp

/-- A spherical lune with opposite normals is empty. -/
@[simp]
theorem sphericalLune_neg_right (n : E) : sphericalLune n (-n) = ∅ := by
  ext x
  simp only [mem_sphericalLune_iff, inner_neg_right, Set.mem_empty_iff_false, iff_false, not_and]
  intro h; linarith

/-- Positive scaling of the first normal leaves `sphericalLune` unchanged. -/
theorem sphericalLune_smul_left {c : ℝ} (hc : 0 < c) (n₁ n₂ : E) :
    sphericalLune (c • n₁) n₂ = sphericalLune n₁ n₂ := by
  ext x; simp only [mem_sphericalLune_iff, real_inner_smul_right, mul_pos_iff_of_pos_left hc]

/-- Positive scaling of the second normal leaves `sphericalLune` unchanged. -/
theorem sphericalLune_smul_right {c : ℝ} (hc : 0 < c) (n₁ n₂ : E) :
    sphericalLune n₁ (c • n₂) = sphericalLune n₁ n₂ := by
  rw [sphericalLune_comm, sphericalLune_smul_left hc, sphericalLune_comm]

/-- Every spherical lune is open in `sphere (0 : E) 1`. -/
theorem isOpen_sphericalLune (n₁ n₂ : E) : IsOpen (sphericalLune n₁ n₂) := by
  rw [sphericalLune_eq_inter_openHemisphere]
  exact (Metric.isOpen_openHemisphere n₁).inter (Metric.isOpen_openHemisphere n₂)

/-- Every spherical lune is Borel measurable in `sphere (0 : E) 1`. -/
theorem measurableSet_sphericalLune [MeasurableSpace E] [BorelSpace E] (n₁ n₂ : E) :
    MeasurableSet (sphericalLune n₁ n₂) :=
  (isOpen_sphericalLune n₁ n₂).measurableSet

/-- A linear isometric equivalence maps `sphericalLune n₁ n₂` to `sphericalLune (e n₁) (e n₂)`. -/
theorem image_sphereEquiv_sphericalLune {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (n₁ n₂ : E) :
    e.sphereEquiv 1 '' sphericalLune n₁ n₂ = sphericalLune (e n₁) (e n₂) := by
  ext y; simp only [Set.mem_image, mem_sphericalLune_iff]
  refine ⟨fun ⟨x, ⟨h1, h2⟩, hxy⟩ ↦ hxy ▸ by simpa using ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨e.symm.sphereEquiv 1 y, ⟨by simpa [LinearIsometryEquiv.inner_map_eq_flip]
      using h1, by simpa [LinearIsometryEquiv.inner_map_eq_flip] using h2⟩,
      Subtype.ext (by simp)⟩⟩

end SphericalLune

section LuneAreaFormula

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def rotZFun (θ : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2
    ![Real.cos θ * x.ofLp 0 - Real.sin θ * x.ofLp 1,
      Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1, x.ofLp 2]

private def rotZ (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotZFun θ
  map_add' x y := by ext i; fin_cases i <;> simp [rotZFun] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [rotZFun] <;> ring
  invFun := rotZFun (-θ)
  left_inv x := by
    ext i; fin_cases i
    · simp [rotZFun]; linear_combination x.ofLp 0 * Real.sin_sq_add_cos_sq θ
    · simp [rotZFun]; linear_combination x.ofLp 1 * Real.sin_sq_add_cos_sq θ
    · simp [rotZFun]
  right_inv x := by
    ext i; fin_cases i
    · simp [rotZFun]; linear_combination x.ofLp 0 * Real.sin_sq_add_cos_sq θ
    · simp [rotZFun]; linear_combination x.ofLp 1 * Real.sin_sq_add_cos_sq θ
    · simp [rotZFun]
  norm_map' x := by
    change ‖rotZFun θ x‖ = ‖x‖
    refine eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotZFun,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private def sectorNormal (φ : ℝ) : E3 := WithLp.toLp 2 ![Real.sin φ, -Real.cos φ, 0]

private lemma sectorNormal_ne_zero (φ : ℝ) : sectorNormal φ ≠ 0 := fun h ↦ by
  have h0 : Real.sin φ = 0 := by simpa [sectorNormal] using congrArg (fun v : E3 ↦ v.ofLp 0) h
  have h1 : Real.cos φ = 0 := by simpa [sectorNormal] using congrArg (fun v : E3 ↦ v.ofLp 1) h
  nlinarith [Real.sin_sq_add_cos_sq φ]

private def stdSector (a b : ℝ) : Set (sphere (0 : E3) 1) :=
  sphericalLune (-sectorNormal a) (sectorNormal b)

private lemma toSphere_volume_stdSector_add {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hac : c - a ≤ Real.pi) :
    (volume : Measure E3).toSphere (stdSector a c) =
      (volume : Measure E3).toSphere (stdSector a b) +
        (volume : Measure E3).toSphere (stdSector b c) := by
  have hsab : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsbc : 0 < Real.sin (c - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsac : 0 ≤ Real.sin (c - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hac
  have hrel : Real.sin (c - a) • sectorNormal b =
      Real.sin (c - b) • sectorNormal a + Real.sin (b - a) • sectorNormal c := by
    ext i; fin_cases i <;> simp [sectorNormal, Real.sin_sub] <;> ring
  have hinner : ∀ x : sphere (0 : E3) 1, Real.sin (c - a) * ⟪(x : E3), sectorNormal b⟫ =
      Real.sin (c - b) * ⟪(x : E3), sectorNormal a⟫ +
        Real.sin (b - a) * ⟪(x : E3), sectorNormal c⟫ := fun x ↦ by
    simpa [inner_add_right, real_inner_smul_right] using
      congrArg (fun v : E3 ↦ ⟪(x : E3), v⟫) hrel
  have hsub1 : stdSector a b ⊆ stdSector a c := fun x hx ↦ by
    simp only [stdSector, mem_sphericalLune_iff, inner_neg_right] at hx ⊢
    exact ⟨hx.1, by nlinarith [hinner x]⟩
  have hsub2 : stdSector b c ⊆ stdSector a c := fun x hx ↦ by
    simp only [stdSector, mem_sphericalLune_iff, inner_neg_right] at hx ⊢
    exact ⟨by nlinarith [hinner x], hx.2⟩
  have hdisj : Disjoint (stdSector a b) (stdSector b c) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [stdSector, mem_sphericalLune_iff, inner_neg_right] at h1 h2; linarith
  have hdiff : stdSector a c \ (stdSector a b ∪ stdSector b c) ⊆
      {x : sphere (0 : E3) 1 | ⟪(x : E3), sectorNormal b⟫ = 0} := fun x ⟨hac_x, hnot⟩ ↦ by
    simp only [Set.mem_union, not_or, stdSector, mem_sphericalLune_iff,
      inner_neg_right] at hac_x hnot
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot.2 ⟨by linarith, hac_x.2⟩
    · exact hnot.1 ⟨hac_x.1, hgt⟩
  rw [measure_eq_of_subset_sdiff_null (Set.union_subset hsub1 hsub2)
      (measure_mono_null hdiff (toSphere_volume_greatCircle_eq_zero (sectorNormal_ne_zero b))),
    measure_union hdisj (measurableSet_sphericalLune _ _)]

private lemma toSphere_volume_stdSector_zero (α : ℝ) (hα₀ : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    (volume : Measure E3).toSphere (stdSector 0 α) = ENNReal.ofReal (2 * α) := by
  let f : ℝ → ℝ := fun t ↦ ((volume : Measure E3).toSphere (stdSector 0 t)).toReal
  have hf0 : f 0 = 0 := by
    simp [f, stdSector, sphericalLune_comm (-sectorNormal 0), sphericalLune_neg_right]
  have hfpi : f Real.pi = 2 * Real.pi := by
    have hsec : sectorNormal Real.pi = -sectorNormal 0 := by
      ext i; fin_cases i <;> simp [sectorNormal]
    simp only [f, stdSector, hsec, sphericalLune_self,
      toSphere_volume_openHemisphere_fin3 (neg_ne_zero.mpr (sectorNormal_ne_zero 0)),
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hf_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → s + t ≤ Real.pi → f (s + t) = f s + f t := by
    intro s t hs ht hst
    rcases eq_or_lt_of_le hs with rfl | hs'; · simp [hf0]
    rcases eq_or_lt_of_le ht with rfl | ht'; · simp [hf0]
    have hrot : ∀ φ, rotZ s (sectorNormal φ) = sectorNormal (φ + s) := fun φ ↦ by
      ext i; fin_cases i <;> simp [rotZ, rotZFun, sectorNormal, Real.sin_add, Real.cos_add] <;> ring
    have himg : (rotZ s).sphereEquiv 1 '' stdSector 0 t = stdSector s (s + t) := by
      rw [stdSector, image_sphereEquiv_sphericalLune, map_neg, hrot 0, hrot t, zero_add, add_comm]
      rfl
    dsimp only [f]
    rw [toSphere_volume_stdSector_add hs' (by linarith : s < s + t) (by linarith), ← himg,
      toSphere_volume_image_sphereEquiv,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hf_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ Real.pi → f s ≤ f t := by
    intro s t hs hst ht
    have h := hf_add hs (sub_nonneg.mpr hst) (by linarith)
    rw [add_sub_cancel] at h
    linarith [ENNReal.toReal_nonneg (a := (volume : Measure E3).toSphere (stdSector 0 (t - s)))]
  have hf_nat : ∀ (n k : ℕ), 0 < n → k ≤ n →
      f ((k : ℝ) * (Real.pi / n)) = (k : ℝ) * f (Real.pi / n) := by
    intro n k hn hk
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      have hstep : ((k + 1 : ℕ) : ℝ) * (Real.pi / n) =
          (k : ℝ) * (Real.pi / n) + Real.pi / n := by push_cast; ring
      have hle_pi : (k : ℝ) * (Real.pi / n) + Real.pi / n ≤ Real.pi := by
        rw [← hstep, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hn)]
        nlinarith [Real.pi_pos, show ((k + 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr hk]
      rw [hstep, hf_add (by positivity) (by positivity) hle_pi, ih (Nat.le_of_succ_le hk)]
      push_cast; ring
  have hf_rat : ∀ (n k : ℕ), 0 < n → k ≤ n →
      f ((k : ℝ) * (Real.pi / n)) = 2 * ((k : ℝ) * (Real.pi / n)) := fun n k hn hk ↦ by
    have h := hf_nat n n hn le_rfl
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne', hfpi] at h
    rw [hf_nat n k hn hk, show f (Real.pi / n) = 2 * (Real.pi / n) by field_simp at h ⊢; linarith]
    ring
  have hf_eq : f α = 2 * α := by
    by_contra hne
    have hpos : 0 < |f α - 2 * α| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / |f α - 2 * α|)
    have hnR : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn_pos : 0 < n := Nat.cast_pos.mp hnR
    let k := ⌊(n : ℝ) * α / Real.pi⌋₊
    have hkn : k ≤ n :=
      Nat.floor_le_of_le <| (div_le_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_pos])
    have hk_le : (k : ℝ) * (Real.pi / n) ≤ α := by
      have := (le_div_iff₀ Real.pi_pos).mp
        (Nat.floor_le (a := (n : ℝ) * α / Real.pi) (by positivity))
      rw [← mul_div_assoc, div_le_iff₀ hnR]; linarith
    have hlt_k1 : α < ((k + 1 : ℕ) : ℝ) * (Real.pi / n) := by
      have := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one ((n : ℝ) * α / Real.pi))
      push_cast; rw [← mul_div_assoc, lt_div_iff₀ hnR]; linarith
    have hlo : 2 * ((k : ℝ) * (Real.pi / n)) ≤ f α :=
      hf_rat n k hn_pos hkn ▸ hf_mono (by positivity) hk_le hαπ
    have hhi : f α ≤ 2 * (((k + 1 : ℕ) : ℝ) * (Real.pi / n)) := by
      by_cases hk1 : k + 1 ≤ n
      · rw [← hf_rat n (k + 1) hn_pos hk1]
        refine hf_mono hα₀ hlt_k1.le ?_
        rw [← mul_div_assoc, div_le_iff₀ hnR]
        nlinarith [Real.pi_pos, show ((k + 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr hk1]
      · have hk1' : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_not_ge hk1
        have hpi_le : Real.pi ≤ ((k + 1 : ℕ) : ℝ) * (Real.pi / n) := by
          rw [← mul_div_assoc, le_div_iff₀ hnR]; nlinarith [Real.pi_pos]
        linarith [hfpi ▸ hf_mono hα₀ hαπ le_rfl]
    have hdiff : |f α - 2 * α| ≤ 2 * (Real.pi / n) := by
      rw [abs_le]; push_cast at hlt_k1 hhi; constructor <;> linarith
    have hlt : 2 * (Real.pi / n) < |f α - 2 * α| := by
      rw [div_lt_iff₀ hpos] at hn; rw [← mul_div_assoc, div_lt_iff₀ hnR]; linarith
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact congrArg ENNReal.ofReal hf_eq

/-- **Lune Area Formula on `S²`**: for any unit vectors `n₁, n₂ ∈ EuclideanSpace ℝ (Fin 3)`,
the surface measure of `sphericalLune n₁ n₂` is `2 * (π - angle n₁ n₂)`. -/
theorem toSphere_volume_sphericalLune {n₁ n₂ : EuclideanSpace ℝ (Fin 3)}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (sphericalLune n₁ n₂) =
      ENNReal.ofReal (2 * (Real.pi - InnerProductGeometry.angle n₁ n₂)) := by
  by_cases heq : n₁ = n₂
  · subst heq; have hne : n₁ ≠ 0 := fun h ↦ by simp [h] at hn₁
    rw [sphericalLune_self, angle_self hne, sub_zero, toSphere_volume_openHemisphere_fin3 hne]
  by_cases hneg : n₁ = -n₂
  · subst hneg; have hne : n₂ ≠ 0 := fun h ↦ by simp [h] at hn₂
    rw [sphericalLune_comm, sphericalLune_neg_right, measure_empty, angle_neg_left,
      angle_self hne, sub_zero, sub_self, mul_zero, ENNReal.ofReal_zero]
  set θ := angle n₁ n₂ with hθ_def
  have hinner : ⟪n₁, n₂⟫ = Real.cos θ := by
    have := cos_angle_mul_norm_mul_norm n₁ n₂
    rw [← hθ_def, hn₁, hn₂, mul_one, mul_one] at this; exact this.symm
  have hθ_pos : 0 < θ := lt_of_le_of_ne (angle_nonneg n₁ n₂) fun h0 ↦
    heq <| (inner_eq_one_iff_of_norm_eq_one hn₁ hn₂).mp (by rw [hinner, ← h0, Real.cos_zero])
  have hθ_lt : θ < Real.pi := lt_of_le_of_ne (angle_le_pi n₁ n₂) fun hpi ↦ by
    have hcos : ⟪n₁, -n₂⟫ = 1 := by rw [inner_neg_right, hinner, hpi, Real.cos_pi]; norm_num
    exact hneg ((inner_eq_one_iff_of_norm_eq_one hn₁ (by rw [norm_neg, hn₂])).mp hcos)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hinner' : ⟪n₂, n₁⟫ = Real.cos θ := by rw [real_inner_comm, hinner]
  let w : E3 := n₂ - Real.cos θ • n₁
  have hw_norm : ‖w‖ = Real.sin θ := eq_of_sq_eq_nonneg (norm_nonneg w) hsin_pos.le <| by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, hn₁, hn₂, hinner']
    nlinarith [sq_abs (Real.cos θ), Real.sin_sq_add_cos_sq θ]
  let u₀ : E3 := (Real.sin θ)⁻¹ • w
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hw_norm,
      inv_mul_cancel₀ hsin_pos.ne']
  have hu₀₁ : ⟪u₀, n₁⟫ = 0 := by
    simp only [u₀, w, real_inner_smul_left, inner_sub_left, hinner',
      real_inner_self_eq_norm_sq, hn₁]; ring
  let s : Set (Fin 3) := {0, 1}
  let v : Fin 3 → E3 := ![u₀, n₁, 0]
  have hon : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [v, hu₀_norm, hu₀₁, real_inner_comm n₁ u₀ ▸ hu₀₁, hn₁]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let e : E3 ≃ₗᵢ[ℝ] E3 := b.repr.symm
  have he0 : e (EuclideanSpace.single 0 1) = u₀ := by
    simpa [e, v] using (b.repr_symm_single 0).trans (hb 0 (by simp [s]))
  have he1 : e (EuclideanSpace.single 1 1) = n₁ := by
    simpa [e, v] using (b.repr_symm_single 1).trans (hb 1 (by simp [s]))
  have he_neg0 : e (-sectorNormal 0) = n₁ := by
    rw [show -sectorNormal 0 = EuclideanSpace.single 1 1 by
      ext i; fin_cases i <;> simp [sectorNormal, EuclideanSpace.single], he1]
  have he_pi_sub : e (sectorNormal (Real.pi - θ)) = n₂ := by
    rw [show sectorNormal (Real.pi - θ) =
        Real.sin θ • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1 by
      ext i; fin_cases i <;>
        simp [sectorNormal, Real.sin_pi_sub, Real.cos_pi_sub, EuclideanSpace.single],
      map_add, map_smul, map_smul, he0, he1]
    simp only [u₀, w, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, sub_add_cancel]
  have himg : e.sphereEquiv 1 '' stdSector 0 (Real.pi - θ) = sphericalLune n₁ n₂ := by
    rw [stdSector, image_sphereEquiv_sphericalLune, he_neg0, he_pi_sub]
  rw [← himg, toSphere_volume_image_sphereEquiv,
    toSphere_volume_stdSector_zero (Real.pi - θ) (by linarith) (by linarith)]

/-- **Lune Area Formula for nonzero normals on `S²`**: scaling invariance lifts the unit-vector
lune area formula to arbitrary nonzero normals `n₁, n₂ ∈ ℝ³`. -/
theorem toSphere_volume_sphericalLune_of_ne_zero {n₁ n₂ : EuclideanSpace ℝ (Fin 3)}
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (sphericalLune n₁ n₂) =
      ENNReal.ofReal (2 * (Real.pi - InnerProductGeometry.angle n₁ n₂)) := by
  have h1 : 0 < ‖n₁‖ := norm_pos_iff.mpr hn₁
  have h2 : 0 < ‖n₂‖ := norm_pos_iff.mpr hn₂
  have hnorm : ∀ {u : E3}, 0 < ‖u‖ → ‖‖u‖⁻¹ • u‖ = 1 := fun hu ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_cancel₀ hu.ne']
  rw [← sphericalLune_smul_left (inv_pos.mpr h1), ← sphericalLune_smul_right (inv_pos.mpr h2),
    toSphere_volume_sphericalLune (hnorm h1) (hnorm h2),
    angle_smul_left_of_pos _ _ (inv_pos.mpr h1), angle_smul_right_of_pos _ _ (inv_pos.mpr h2)]

end LuneAreaFormula

/-! ### Spherical Triangles and Girard's Theorem -/

section SphericalTriangle

/-- The oriented inward normal to the great circle through `b, c` facing `a` in `ℝ³`. -/
def sphericalTriangleNormal (a b c : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ⟪a, WithLp.toLp 2 (crossProduct b.ofLp c.ofLp)⟫ • WithLp.toLp 2 (crossProduct b.ofLp c.ofLp)

/-- Definitional unfolding of `InnerProductGeometry.sphericalTriangleNormal`. -/
theorem sphericalTriangleNormal_def (a b c : EuclideanSpace ℝ (Fin 3)) :
    sphericalTriangleNormal a b c =
      ⟪a, WithLp.toLp 2 (crossProduct b.ofLp c.ofLp)⟫ •
        WithLp.toLp 2 (crossProduct b.ofLp c.ofLp) :=
  (rfl)

/-- Swapping `b` and `c` leaves `sphericalTriangleNormal a b c` unchanged. -/
theorem sphericalTriangleNormal_swap (a b c : EuclideanSpace ℝ (Fin 3)) :
    sphericalTriangleNormal a c b = sphericalTriangleNormal a b c := by
  rw [sphericalTriangleNormal_def, sphericalTriangleNormal_def, ← cross_anticomm b.ofLp c.ofLp]
  change ⟪a, -WithLp.toLp 2 (b.ofLp ⨯₃ c.ofLp)⟫ • -WithLp.toLp 2 (b.ofLp ⨯₃ c.ofLp) = _
  rw [inner_neg_right, neg_smul, smul_neg, neg_neg]

/-- The open spherical triangle on `S² ⊆ ℝ³` with vertices `a, b, c`, defined as the intersection
of the three open hemispheres bounded by the great circles through pairs of vertices and facing
the opposite vertex. -/
def sphericalTriangle (a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Metric.openHemisphere (sphericalTriangleNormal a.val b.val c.val) ∩
    Metric.openHemisphere (sphericalTriangleNormal b.val c.val a.val) ∩
    Metric.openHemisphere (sphericalTriangleNormal c.val a.val b.val)

/-- Definitional unfolding of `InnerProductGeometry.sphericalTriangle`. -/
theorem sphericalTriangle_def (a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalTriangle a b c =
      Metric.openHemisphere (sphericalTriangleNormal a.val b.val c.val) ∩
        Metric.openHemisphere (sphericalTriangleNormal b.val c.val a.val) ∩
        Metric.openHemisphere (sphericalTriangleNormal c.val a.val b.val) :=
  (rfl)

/-- Membership in `sphericalTriangle a b c` is positivity against the three inward normals. -/
@[simp, grind =]
theorem mem_sphericalTriangle_iff {a b c x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ sphericalTriangle a b c ↔
      0 < ⟪(x : EuclideanSpace ℝ (Fin 3)), sphericalTriangleNormal a.val b.val c.val⟫ ∧
      0 < ⟪(x : EuclideanSpace ℝ (Fin 3)), sphericalTriangleNormal b.val c.val a.val⟫ ∧
      0 < ⟪(x : EuclideanSpace ℝ (Fin 3)), sphericalTriangleNormal c.val a.val b.val⟫ := by
  rw [sphericalTriangle_def]; simp only [Set.mem_inter_iff, Metric.mem_openHemisphere, and_assoc]

/-- Every open spherical triangle is open in `S²`. -/
theorem isOpen_sphericalTriangle (a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsOpen (sphericalTriangle a b c) := by
  rw [sphericalTriangle_def]
  exact ((Metric.isOpen_openHemisphere _).inter (Metric.isOpen_openHemisphere _)).inter
    (Metric.isOpen_openHemisphere _)

/-- Every open spherical triangle is Borel measurable in `S²`. -/
theorem measurableSet_sphericalTriangle (a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    MeasurableSet (sphericalTriangle a b c) :=
  (isOpen_sphericalTriangle a b c).measurableSet

/-- Cyclic permutation of vertices leaves `sphericalTriangle` unchanged. -/
theorem sphericalTriangle_cycle (a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalTriangle a b c = sphericalTriangle b c a := by
  ext x; simp only [mem_sphericalTriangle_iff]; tauto

/-- Swapping two vertices leaves `sphericalTriangle` unchanged. -/
theorem sphericalTriangle_swap (a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalTriangle a b c = sphericalTriangle a c b := by
  ext x; simp only [mem_sphericalTriangle_iff, sphericalTriangleNormal_swap]; tauto

/-- The spherical excess `∠ABC + ∠BCA + ∠CAB - π` of a spherical triangle on `sphere (0 : E) 1`. -/
def sphericalTriangleExcess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : sphere (0 : E) 1) : ℝ :=
  sphericalAngle a b c + sphericalAngle b c a + sphericalAngle c a b - Real.pi

/-- Definitional unfolding of `InnerProductGeometry.sphericalTriangleExcess`. -/
theorem sphericalTriangleExcess_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (sphericalTriangleExcess : sphere (0 : E) 1 → sphere (0 : E) 1 → sphere (0 : E) 1 → ℝ) =
      fun a b c ↦ sphericalAngle a b c + sphericalAngle b c a + sphericalAngle c a b - Real.pi :=
  (rfl)

/-- Evaluation formula for `InnerProductGeometry.sphericalTriangleExcess`. -/
@[simp, grind =]
theorem sphericalTriangleExcess_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : sphere (0 : E) 1) :
    sphericalTriangleExcess a b c =
      sphericalAngle a b c + sphericalAngle b c a + sphericalAngle c a b - Real.pi :=
  (rfl)

private lemma inner_toLp_eq_dotProduct (u v : E3) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma inner_cross_eq_triple (a b c : E3) :
    ⟪a, WithLp.toLp 2 (b.ofLp ⨯₃ c.ofLp)⟫ = ⟪b, WithLp.toLp 2 (c.ofLp ⨯₃ a.ofLp)⟫ := by
  rw [inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct]
  exact triple_product_permutation a.ofLp b.ofLp c.ofLp

private lemma cross_ne_zero_of_li {a b c : E3} (hli : LinearIndependent ℝ ![a, b, c]) :
    WithLp.toLp 2 (b.ofLp ⨯₃ c.ofLp) ≠ 0 := fun h0 ↦ by
  refine (crossProduct_ne_zero_iff_linearIndependent.mpr ?_) (congrArg WithLp.ofLp h0)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : ∑ j : Fin 3, ![0, g 0, g 1] j • ![a, b, c] j = 0 := by
    ext k
    simpa [Fin.sum_univ_three, Fin.sum_univ_two] using congrFun hg k
  have hfull := Fintype.linearIndependent_iff.mp hli ![0, g 0, g 1] hsum
  fin_cases i
  · exact hfull 1
  · exact hfull 2

private lemma triple_product_ne_zero_of_li {a b c : E3} (hli : LinearIndependent ℝ ![a, b, c]) :
    ⟪a, WithLp.toLp 2 (b.ofLp ⨯₃ c.ofLp)⟫ ≠ 0 := fun h0 ↦ by
  let w : E3 := WithLp.toLp 2 (b.ofLp ⨯₃ c.ofLp)
  have hw_orth : w ∈ (Submodule.span ℝ (Set.range ![a, b, c]))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (fun y ⟨i, hi⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    subst hi; fin_cases i
    · exact h0
    · rw [inner_toLp_eq_dotProduct]; exact dot_self_cross b.ofLp c.ofLp
    · rw [inner_toLp_eq_dotProduct]; exact dot_cross_self b.ofLp c.ofLp
  rw [hli.span_eq_top_of_card_eq_finrank (by simp), Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at hw_orth
  exact cross_ne_zero_of_li hli hw_orth

private lemma linearIndependent_cycle {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} (hli : LinearIndependent ℝ ![a, b, c]) : LinearIndependent ℝ ![b, c, a] := by
  let σ : Fin 3 ≃ Fin 3 :=
    ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  rw [show ![b, c, a] = ![a, b, c] ∘ σ by ext i; fin_cases i <;> rfl]
  exact hli.comp σ σ.injective

/-- For three linearly independent points on `S²`, the open spherical triangle is nonempty. -/
theorem sphericalTriangle_nonempty {a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![a.val, b.val, c.val]) : (sphericalTriangle a b c).Nonempty := by
  let m : E3 := a.val + b.val + c.val
  have hΔ := triple_product_ne_zero_of_li hli
  have hdot : ∀ u v w : E3, ⟪u + v + w, sphericalTriangleNormal u v w⟫ =
      ⟪u, WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp)⟫ ^ 2 := fun u v w ↦ by
    rw [sphericalTriangleNormal_def, real_inner_smul_right, inner_add_left, inner_add_left,
      inner_toLp_eq_dotProduct v, inner_toLp_eq_dotProduct w, dot_self_cross, dot_cross_self]; ring
  have hm_a : 0 < ⟪m, sphericalTriangleNormal a.val b.val c.val⟫ := by rw [hdot]; positivity
  have hm_b : 0 < ⟪m, sphericalTriangleNormal b.val c.val a.val⟫ := by
    rw [show m = b.val + c.val + a.val by dsimp only [m]; abel, hdot, ← inner_cross_eq_triple]
    positivity
  have hm_c : 0 < ⟪m, sphericalTriangleNormal c.val a.val b.val⟫ := by
    rw [show m = c.val + a.val + b.val by dsimp only [m]; abel, hdot, ← inner_cross_eq_triple,
      ← inner_cross_eq_triple]; positivity
  have hmn : 0 < ‖m‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hm_a
  refine ⟨⟨‖m‖⁻¹ • m, by rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hmn.le), inv_mul_cancel₀ hmn.ne']⟩, ?_⟩
  simp only [mem_sphericalTriangle_iff, real_inner_smul_left]
  exact ⟨mul_pos (inv_pos.mpr hmn) hm_a, mul_pos (inv_pos.mpr hmn) hm_b,
    mul_pos (inv_pos.mpr hmn) hm_c⟩

private lemma angle_sphericalTriangleNormal {a b c : sphere (0 : E3) 1}
    (hli : LinearIndependent ℝ ![a.val, b.val, c.val]) :
    angle (sphericalTriangleNormal b.val c.val a.val) (sphericalTriangleNormal c.val a.val b.val) =
      Real.pi - sphericalAngle b a c := by
  let Δ := ⟪a.val, WithLp.toLp 2 (b.val.ofLp ⨯₃ c.val.ofLp)⟫
  let u : E3 := WithLp.toLp 2 (c.val.ofLp ⨯₃ a.val.ofLp)
  let v : E3 := WithLp.toLp 2 (a.val.ofLp ⨯₃ b.val.ofLp)
  have hscale : angle (Δ • u) (Δ • v) = angle u v := by
    rcases lt_or_gt_of_ne (triple_product_ne_zero_of_li hli) with hneg | hpos
    · rw [show Δ • u = (-Δ) • (-u) by simp, show Δ • v = (-Δ) • (-v) by simp,
        angle_smul_left_of_pos _ _ (neg_pos.mpr hneg),
        angle_smul_right_of_pos _ _ (neg_pos.mpr hneg), angle_neg_neg]
    · rw [angle_smul_left_of_pos _ _ hpos, angle_smul_right_of_pos _ _ hpos]
  rw [sphericalTriangleNormal_def b.val, sphericalTriangleNormal_def c.val, ←
      inner_cross_eq_triple a.val,
    ← inner_cross_eq_triple b.val, ← inner_cross_eq_triple a.val, hscale]
  have h1 : ∀ z : sphere (0 : E3) 1, ⟪z.val, z.val⟫ = 1 := fun z ↦ by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.property, one_pow]
  let tb : E3 := b.val - ⟪a.val, b.val⟫ • a.val
  let tc : E3 := c.val - ⟪a.val, c.val⟫ • a.val
  have hcross_dot : ∀ p q r s : E3,
      ⟪WithLp.toLp 2 (p.ofLp ⨯₃ q.ofLp), WithLp.toLp 2 (r.ofLp ⨯₃ s.ofLp)⟫ =
        ⟪p, r⟫ * ⟪q, s⟫ - ⟪p, s⟫ * ⟪q, r⟫ := fun p q r s ↦ by
    rw [inner_toLp_eq_dotProduct]
    change (p.ofLp ⨯₃ q.ofLp) ⬝ᵥ (r.ofLp ⨯₃ s.ofLp) = _
    rw [cross_dot_cross, ← inner_toLp_eq_dotProduct, ← inner_toLp_eq_dotProduct,
      ← inner_toLp_eq_dotProduct, ← inner_toLp_eq_dotProduct]
  have huv : ⟪u, v⟫ = -⟪tb, tc⟫ := by
    rw [hcross_dot]
    simp only [tb, tc, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h1 a, real_inner_comm b.val a.val, real_inner_comm c.val a.val, real_inner_comm c.val
          b.val]; ring
  have hcross_norm : ∀ x y : sphere (0 : E3) 1,
      ‖WithLp.toLp 2 (x.val.ofLp ⨯₃ y.val.ofLp)‖ = ‖y.val - ⟪x.val, y.val⟫ • x.val‖ := fun x y ↦
    eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) <| by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hcross_dot]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        h1 x, h1 y, real_inner_comm y.val x.val]; ring
  have hu_norm : ‖u‖ = ‖tc‖ := by
    have hanti : WithLp.toLp 2 (a.val.ofLp ⨯₃ c.val.ofLp) = -u := by
      ext i; simp [u, ← cross_anticomm c.val.ofLp a.val.ofLp]
    simpa [hanti, norm_neg] using hcross_norm a c
  have hcos : Real.cos (angle u v) = Real.cos (Real.pi - sphericalAngle b a c) := by
    rw [Real.cos_pi_sub, sphericalAngle_def, cos_angle, cos_angle, huv, hu_norm, hcross_norm a b]
    ring
  rw [sphericalAngle_def] at hcos ⊢
  exact Real.injOn_cos ⟨angle_nonneg u v, angle_le_pi u v⟩
    ⟨by linarith [angle_le_pi tb tc], by linarith [angle_nonneg tb tc]⟩ hcos

private lemma toSphere_volume_split_by_normal {s : Set (sphere (0 : E3) 1)}
    (hs : MeasurableSet s) {n : E3} (hn : n ≠ 0) :
    ((volume : Measure E3).toSphere s).toReal =
      ((volume : Measure E3).toSphere (s ∩ Metric.openHemisphere n)).toReal +
        ((volume : Measure E3).toSphere (s ∩ Metric.openHemisphere (-n))).toReal := by
  have hdisj : Disjoint (s ∩ Metric.openHemisphere n) (s ∩ Metric.openHemisphere (-n)) :=
    ((Metric.disjoint_openHemisphere_closedHemisphere_neg n).mono_right (by
      rw [Metric.openHemisphere_def, Metric.closedHemisphere_def]
      exact Metric.openSphericalCap_subset_closedSphericalCap (-n) 0)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hdiff : s \ (s ∩ Metric.openHemisphere n ∪ s ∩ Metric.openHemisphere (-n)) ⊆
      {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0} := fun x ⟨hxs, hnot⟩ ↦ by
    simp only [Set.mem_union, Set.mem_inter_iff, Metric.mem_openHemisphere, inner_neg_right,
      not_or, not_and, neg_pos] at hnot
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot.2 hxs hlt
    · exact hnot.1 hxs hgt
  rw [measure_eq_of_subset_sdiff_null (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      (measure_mono_null hdiff (toSphere_volume_greatCircle_eq_zero hn)),
    measure_union hdisj (hs.inter (Metric.isOpen_openHemisphere (-n)).measurableSet),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- **Girard's Theorem on `S²`**: for any three linearly independent unit vectors
`a, b, c ∈ S² ⊆ EuclideanSpace ℝ (Fin 3)`, the surface measure of the open spherical triangle
`sphericalTriangle a b c` equals its spherical excess `∠ABC + ∠BCA + ∠CAB - π`. -/
theorem toSphere_volume_sphericalTriangle {a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![a.val, b.val, c.val]) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (sphericalTriangle a b c) =
      ENNReal.ofReal (sphericalTriangleExcess a b c) := by
  let n₁ := sphericalTriangleNormal a.val b.val c.val
  let n₂ := sphericalTriangleNormal b.val c.val a.val
  let n₃ := sphericalTriangleNormal c.val a.val b.val
  have hne_of : ∀ {u v w : E3}, LinearIndependent ℝ ![u, v, w] →
      sphericalTriangleNormal u v w ≠ 0 := fun h ↦
    smul_ne_zero (triple_product_ne_zero_of_li h) (cross_ne_zero_of_li h)
  have hli2 := linearIndependent_cycle hli
  have hli3 := linearIndependent_cycle hli2
  have hn₁ : n₁ ≠ 0 := hne_of hli
  have hn₂ : n₂ ≠ 0 := hne_of hli2
  have hn₃ : n₃ ≠ 0 := hne_of hli3
  let μ := (volume : Measure E3).toSphere
  have hH₁ : (μ (Metric.openHemisphere n₁)).toReal = 2 * Real.pi := by
    rw [toSphere_volume_openHemisphere_fin3 hn₁, ENNReal.toReal_ofReal (by positivity)]
  have hsp1 := toSphere_volume_split_by_normal (Metric.isOpen_openHemisphere n₁).measurableSet hn₂
  have hsp2 := toSphere_volume_split_by_normal
    ((Metric.isOpen_openHemisphere n₁).inter (Metric.isOpen_openHemisphere n₂)).measurableSet hn₃
  have hsp3 := toSphere_volume_split_by_normal
    ((Metric.isOpen_openHemisphere n₁).inter (Metric.isOpen_openHemisphere (-n₂))).measurableSet hn₃
  have hL₂₃ := toSphere_volume_split_by_normal (measurableSet_sphericalLune n₂ n₃) hn₁
  have hL₃₁ := toSphere_volume_split_by_normal (measurableSet_sphericalLune n₃ n₁) hn₂
  have hL₁₂ := toSphere_volume_split_by_normal (measurableSet_sphericalLune n₁ n₂) hn₃
  have hT_eq : sphericalTriangle a b c =
      Metric.openHemisphere n₁ ∩ Metric.openHemisphere n₂ ∩ Metric.openHemisphere n₃ :=
    sphericalTriangle_def a b c
  have hl23p : sphericalLune n₂ n₃ ∩ Metric.openHemisphere n₁ = sphericalTriangle a b c := by
    ext x; simp only [Set.mem_inter_iff, mem_sphericalLune_iff, Metric.mem_openHemisphere,
      mem_sphericalTriangle_iff]; tauto
  have hl31p : sphericalLune n₃ n₁ ∩ Metric.openHemisphere n₂ = sphericalTriangle a b c := by
    ext x; simp only [Set.mem_inter_iff, mem_sphericalLune_iff, Metric.mem_openHemisphere,
      mem_sphericalTriangle_iff]; tauto
  have hl12p : sphericalLune n₁ n₂ ∩ Metric.openHemisphere n₃ = sphericalTriangle a b c := by
    ext x; simp only [Set.mem_inter_iff, mem_sphericalLune_iff, Metric.mem_openHemisphere,
      mem_sphericalTriangle_iff]; tauto
  have hl31n : sphericalLune n₃ n₁ ∩ Metric.openHemisphere (-n₂) =
      Metric.openHemisphere n₁ ∩ Metric.openHemisphere (-n₂) ∩ Metric.openHemisphere n₃ := by
    ext x; simp only [Set.mem_inter_iff, mem_sphericalLune_iff, Metric.mem_openHemisphere]; tauto
  have hl12n : sphericalLune n₁ n₂ ∩ Metric.openHemisphere (-n₃) =
      Metric.openHemisphere n₁ ∩ Metric.openHemisphere n₂ ∩ Metric.openHemisphere (-n₃) := by
    ext x; simp only [Set.mem_inter_iff, mem_sphericalLune_iff, Metric.mem_openHemisphere]
  have hantip : μ (Metric.openHemisphere n₁ ∩ Metric.openHemisphere (-n₂) ∩
      Metric.openHemisphere (-n₃)) = μ (sphericalLune n₂ n₃ ∩ Metric.openHemisphere (-n₁)) := by
    have himg : (fun x : sphere (0 : E3) 1 ↦ -x) ''
        (sphericalLune n₂ n₃ ∩ Metric.openHemisphere (-n₁)) =
        Metric.openHemisphere n₁ ∩ Metric.openHemisphere (-n₂) ∩ Metric.openHemisphere (-n₃) := by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, mem_sphericalLune_iff, Metric.mem_openHemisphere,
        inner_neg_right]
      refine ⟨fun ⟨y, ⟨⟨h2, h3⟩, h1⟩, hy⟩ ↦ hy ▸ by
          simp only [coe_neg_sphere, inner_neg_left]
          exact ⟨⟨by linarith, by linarith⟩, by linarith⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨-x, by
          simp only [coe_neg_sphere, inner_neg_left]
          exact ⟨⟨by linarith, by linarith⟩, by linarith⟩, neg_neg x⟩⟩
    rw [← himg, toSphere_volume_image_neg]
  have hμL : ∀ {x y z : sphere (0 : E3) 1}, LinearIndependent ℝ ![x.val, y.val, z.val] →
      (μ (sphericalLune (sphericalTriangleNormal y.val z.val x.val)
        (sphericalTriangleNormal z.val x.val y.val))).toReal = 2 * sphericalAngle y x z :=
    fun {x y z} hx ↦ by
    have hnn : 0 ≤ sphericalAngle y x z := by rw [sphericalAngle_def]; exact angle_nonneg _ _
    rw [toSphere_volume_sphericalLune_of_ne_zero (hne_of (linearIndependent_cycle hx))
        (hne_of (linearIndependent_cycle (linearIndependent_cycle hx))),
      angle_sphericalTriangleNormal hx, sub_sub_cancel, ENNReal.toReal_ofReal (by linarith)]
  have hreal : (μ (sphericalTriangle a b c)).toReal = sphericalTriangleExcess a b c := by
    have h1 := hμL hli; have h2 := hμL hli2; have h3 := hμL hli3
    dsimp only [μ] at hH₁ hantip h1 h2 h3 ⊢
    rw [← hT_eq] at hsp2; rw [hl23p] at hL₂₃; rw [hl31p, hl31n] at hL₃₁; rw [hl12p, hl12n] at hL₁₂
    rw [hantip] at hsp3
    rw [sphericalTriangleExcess_apply, sphericalAngle_comm a b c, sphericalAngle_comm b c a,
      sphericalAngle_comm c a b]
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact congrArg ENNReal.ofReal hreal

/-- Every nondegenerate spherical triangle on `S² ⊆ ℝ³` has strictly positive spherical excess. -/
theorem sphericalTriangleExcess_pos {a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![a.val, b.val, c.val]) : 0 < sphericalTriangleExcess a b c := by
  have hpos :
      0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (sphericalTriangle a b c) :=
    (isOpen_sphericalTriangle a b c).measure_pos _ (sphericalTriangle_nonempty hli)
  rw [toSphere_volume_sphericalTriangle hli] at hpos
  exact ENNReal.ofReal_pos.mp hpos

/-- The interior angle sum of every nondegenerate spherical triangle on `S² ⊆ ℝ³` exceeds `π`. -/
theorem pi_lt_sphericalAngle_sum {a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![a.val, b.val, c.val]) :
    Real.pi < sphericalAngle a b c + sphericalAngle b c a + sphericalAngle c a b := by
  have h := sphericalTriangleExcess_pos hli; rw [sphericalTriangleExcess_apply] at h; linarith

/-- **Girard's Theorem at Radius `R > 0`**: the rescaled spherical triangle `R • ((↑) '' T)` on
the sphere of radius `R` has `2`-dimensional Hausdorff measure
`R² * sphericalTriangleExcess a b c`. -/
theorem euclideanHausdorffMeasure_smul_sphericalTriangle
    {a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![a.val, b.val, c.val]) {R : ℝ} (hR : 0 < R) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3)))
        (R • (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ''
          sphericalTriangle a b c)) =
      ENNReal.ofReal (R ^ 2 * sphericalTriangleExcess a b c) := by
  let A : Set E3 := ((↑) : sphere (0 : E3) 1 → E3) '' sphericalTriangle a b c
  have hA_sub : A ⊆ Metric.sphere (0 : E3) 1 := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hA_meas : MeasurableSet A :=
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).measurableSet_image.mpr
      (measurableSet_sphericalTriangle a b c)
  have hRA_sub : R • A ⊆ Metric.sphere (0 : E3) R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp (hA_sub hx), mul_one]
  have hRA_meas : MeasurableSet (R • A) := by
    rw [← Set.image_smul]
    exact (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding.measurableSet_image.mpr hA_meas
  have hpre : (fun u : E3 ↦ (0 : E3) + R • u) ⁻¹' (R • A) = A := by
    ext u; simp only [Set.mem_preimage, zero_add, Set.mem_smul_set]
    exact ⟨fun ⟨_, hv, hvu⟩ ↦ (smul_right_injective E3 hR.ne' hvu) ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hrescale := congrArg (fun ν : Measure E3 ↦ ν (R • A))
    (TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map 2 (0 : E3) hR)
  simp only [Measure.restrict_apply hRA_meas, Set.inter_eq_left.mpr hRA_sub, _root_.smul_apply,
    smul_eq_mul, Measure.map_apply (by fun_prop : Measurable fun u : E3 ↦ (0 : E3) + R • u)
      hRA_meas, hpre, Measure.restrict_apply hA_meas, Set.inter_eq_left.mpr hA_sub] at hrescale
  have hunit : (μHE[2] : Measure E3) A = ENNReal.ofReal (sphericalTriangleExcess a b c) := by
    have hcomp := congrArg (fun ν : Measure (sphere (0 : E3) 1) ↦ ν (sphericalTriangle a b c))
      (TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure (E := E3))
    rw [finrank_euclideanSpace_fin, toSphere_volume_sphericalTriangle hli,
      (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).comap_apply] at hcomp
    exact hcomp.symm
  rw [hrescale, hunit, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (sq_nonneg R)]

end SphericalTriangle

/-! ### Spherical Equilateral Triangles and the Median Ratio -/

section Equilateral

/-- The side length `arccos (cos α / (1 - cos α))` of an equilateral spherical triangle with
interior angle `α`. -/
def sphericalEquilateralSide (α : ℝ) : ℝ :=
  Real.arccos (Real.cos α / (1 - Real.cos α))

/-- Definitional unfolding of `InnerProductGeometry.sphericalEquilateralSide`. -/
theorem sphericalEquilateralSide_def (α : ℝ) :
    sphericalEquilateralSide α = Real.arccos (Real.cos α / (1 - Real.cos α)) := (rfl)

/-- The interior angle `arccos (cos a / (1 + cos a))` of an equilateral spherical triangle with
side length `a`. -/
def sphericalEquilateralAngle (a : ℝ) : ℝ :=
  Real.arccos (Real.cos a / (1 + Real.cos a))

/-- Definitional unfolding of `InnerProductGeometry.sphericalEquilateralAngle`. -/
theorem sphericalEquilateralAngle_def (a : ℝ) :
    sphericalEquilateralAngle a = Real.arccos (Real.cos a / (1 + Real.cos a)) := (rfl)

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_mem_Ioo_angle {α : ℝ} (hα : α ∈ Set.Ioo (Real.pi / 3) Real.pi) :
    -1 < Real.cos α ∧ Real.cos α < 1 / 2 :=
  ⟨Real.cos_pi ▸ Real.strictAntiOn_cos ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hα.2,
    Real.cos_pi_div_three ▸ Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩ hα.1⟩

private lemma cos_mem_Ioo_side {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3)) :
    -(1 / 2 : ℝ) < Real.cos a ∧ Real.cos a < 1 :=
  ⟨cos_two_pi_div_three ▸ Real.strictAntiOn_cos ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ha.2,
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩ ha.1⟩

/-- For `α ∈ (π / 3, π)`, `sphericalEquilateralSide α` lies in `(0, 2π / 3)`. -/
theorem sphericalEquilateralSide_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (Real.pi / 3) Real.pi) :
    sphericalEquilateralSide α ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3) := by
  obtain ⟨hlo, hhi⟩ := cos_mem_Ioo_angle hα
  have hden : 0 < 1 - Real.cos α := by linarith
  have hq_lo : -(1 / 2 : ℝ) < Real.cos α / (1 - Real.cos α) := (lt_div_iff₀ hden).mpr (by linarith)
  have hq_hi : Real.cos α / (1 - Real.cos α) < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  rw [sphericalEquilateralSide_def]
  refine ⟨Real.arccos_one ▸ Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩
    ⟨by norm_num, le_rfl⟩ hq_hi, ?_⟩
  rw [← show Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 by
    rw [← cos_two_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
  exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hq_lo

/-- For `a ∈ (0, 2π / 3)`, `sphericalEquilateralAngle a` lies in `(π / 3, π)`. -/
theorem sphericalEquilateralAngle_mem_Ioo {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3)) :
    sphericalEquilateralAngle a ∈ Set.Ioo (Real.pi / 3) Real.pi := by
  obtain ⟨hlo, hhi⟩ := cos_mem_Ioo_side ha
  have hden : 0 < 1 + Real.cos a := by linarith
  have hq_lo : -1 < Real.cos a / (1 + Real.cos a) := (lt_div_iff₀ hden).mpr (by linarith)
  have hq_hi : Real.cos a / (1 + Real.cos a) < 1 / 2 := (div_lt_iff₀ hden).mpr (by linarith)
  rw [sphericalEquilateralAngle_def]
  refine ⟨?_, Real.arccos_neg_one ▸ Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩
    ⟨by linarith, by linarith⟩ hq_lo⟩
  rw [← show Real.arccos (1 / 2 : ℝ) = Real.pi / 3 by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
  exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hq_hi

/-- Left-inverse identity `sphericalEquilateralAngle (sphericalEquilateralSide α) = α`. -/
theorem sphericalEquilateralAngle_sphericalEquilateralSide {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 3) Real.pi) :
    sphericalEquilateralAngle (sphericalEquilateralSide α) = α := by
  obtain ⟨hlo, hhi⟩ := cos_mem_Ioo_angle hα
  have hden : 0 < 1 - Real.cos α := by linarith
  rw [sphericalEquilateralAngle_def, sphericalEquilateralSide_def,
    Real.cos_arccos ((le_div_iff₀ hden).mpr (by linarith)) ((div_le_iff₀ hden).mpr (by linarith)),
    show (Real.cos α / (1 - Real.cos α)) / (1 + Real.cos α / (1 - Real.cos α)) = Real.cos α by
      have := hden.ne'; field_simp; ring,
    Real.arccos_cos (by linarith [hα.1, Real.pi_pos]) hα.2.le]

/-- Right-inverse identity `sphericalEquilateralSide (sphericalEquilateralAngle a) = a`. -/
theorem sphericalEquilateralSide_sphericalEquilateralAngle {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3)) :
    sphericalEquilateralSide (sphericalEquilateralAngle a) = a := by
  obtain ⟨hlo, hhi⟩ := cos_mem_Ioo_side ha
  have hden : 0 < 1 + Real.cos a := by linarith
  rw [sphericalEquilateralSide_def, sphericalEquilateralAngle_def,
    Real.cos_arccos ((le_div_iff₀ hden).mpr (by linarith)) ((div_le_iff₀ hden).mpr (by linarith)),
    show (Real.cos a / (1 + Real.cos a)) / (1 - Real.cos a / (1 + Real.cos a)) = Real.cos a by
      have := hden.ne'; field_simp; ring,
    Real.arccos_cos ha.1.le (by linarith [ha.2, Real.pi_pos])]

/-- `sphericalEquilateralSide` is strictly increasing on `(π / 3, π)`. -/
theorem strictMonoOn_sphericalEquilateralSide :
    StrictMonoOn sphericalEquilateralSide (Set.Ioo (Real.pi / 3) Real.pi) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hcos_lt : Real.cos α₂ < Real.cos α₁ :=
    Real.strictAntiOn_cos ⟨by linarith [hα₁.1, Real.pi_pos], hα₁.2.le⟩
      ⟨by linarith [hα₂.1, Real.pi_pos], hα₂.2.le⟩ hlt
  obtain ⟨h1lo, h1hi⟩ := cos_mem_Ioo_angle hα₁
  obtain ⟨h2lo, h2hi⟩ := cos_mem_Ioo_angle hα₂
  have hd1 : 0 < 1 - Real.cos α₁ := by linarith
  have hd2 : 0 < 1 - Real.cos α₂ := by linarith
  rw [sphericalEquilateralSide_def, sphericalEquilateralSide_def]
  exact Real.strictAntiOn_arccos
    ⟨(le_div_iff₀ hd2).mpr (by linarith), (div_le_iff₀ hd2).mpr (by linarith)⟩
    ⟨(le_div_iff₀ hd1).mpr (by linarith), (div_le_iff₀ hd1).mpr (by linarith)⟩
    ((div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith))

/-- Order isomorphism between the interior angle `α ∈ (π / 3, π)` and the geodesic side length
`a ∈ (0, 2π / 3)` of an equilateral spherical triangle on `S²`. -/
def sphericalEquilateralAngleSideOrderIso :
    Set.Ioo (Real.pi / 3) Real.pi ≃o Set.Ioo (0 : ℝ) (2 * Real.pi / 3) where
  toFun α := ⟨sphericalEquilateralSide α.val, sphericalEquilateralSide_mem_Ioo α.property⟩
  invFun a := ⟨sphericalEquilateralAngle a.val, sphericalEquilateralAngle_mem_Ioo a.property⟩
  left_inv α := Subtype.ext (sphericalEquilateralAngle_sphericalEquilateralSide α.property)
  right_inv a := Subtype.ext (sphericalEquilateralSide_sphericalEquilateralAngle a.property)
  map_rel_iff' {α₁ α₂} := strictMonoOn_sphericalEquilateralSide.le_iff_le α₁.property α₂.property

/-- Underlying value of `sphericalEquilateralAngleSideOrderIso` on an angle `α`. -/
@[simp, grind =]
theorem coe_sphericalEquilateralAngleSideOrderIso_apply (α : Set.Ioo (Real.pi / 3) Real.pi) :
    (sphericalEquilateralAngleSideOrderIso α : ℝ) = sphericalEquilateralSide α.val := (rfl)

/-- Underlying value of `sphericalEquilateralAngleSideOrderIso.symm` on a side length `a`. -/
@[simp, grind =]
theorem coe_sphericalEquilateralAngleSideOrderIso_symm_apply
    (a : Set.Ioo (0 : ℝ) (2 * Real.pi / 3)) :
    (sphericalEquilateralAngleSideOrderIso.symm a : ℝ) = sphericalEquilateralAngle a.val := (rfl)

/-- Any linearly independent equilateral triple of unit vectors in a real inner product space has
common side length `a ∈ (0, 2π / 3)` and all three interior spherical angles equal to
`sphericalEquilateralAngle a`. -/
theorem sphericalAngle_eq_sphericalEquilateralAngle_of_equilateral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C : sphere (0 : E) 1} (hli : LinearIndependent ℝ ![A.val, B.val, C.val])
    {a : ℝ} (hBC : angle B.val C.val = a) (hCA : angle C.val A.val =
        a) (hAB : angle A.val B.val = a) :
    a ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3) ∧
      sphericalAngle B A C = sphericalEquilateralAngle a ∧
      sphericalAngle C B A = sphericalEquilateralAngle a ∧
      sphericalAngle A C B = sphericalEquilateralAngle a := by
  have hperim := spherical_triangle_perimeter_lt_two_pi A.val B.val C.val hli
  have ha_pos : 0 < a := hBC ▸ lt_of_le_of_ne (angle_nonneg B.val C.val) fun h0 ↦ by
    have hBeqC : B.val = C.val := (inner_eq_one_iff_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp B.property) (mem_sphere_zero_iff_norm.mp C.property)).mp <| by
        have := cos_angle_mul_norm_mul_norm B.val C.val
        rw [← h0, Real.cos_zero, mem_sphere_zero_iff_norm.mp B.property,
          mem_sphere_zero_iff_norm.mp C.property, one_mul, mul_one] at this; exact this.symm
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![(0 : ℝ), 1, -1]
      (by simp [Fin.sum_univ_three, hBeqC]) 1)
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / 3) := ⟨ha_pos, by linarith⟩
  have hlaw := spherical_law_of_cosines A.val B.val C.val (mem_sphere_zero_iff_norm.mp A.property)
    (mem_sphere_zero_iff_norm.mp B.property) (mem_sphere_zero_iff_norm.mp C.property) hli
    a a a (sphericalAngle B A C) (sphericalAngle A B C) (sphericalAngle A C B)
    hBC.symm (by rw [angle_comm, hCA]) hAB.symm rfl rfl rfl
  obtain ⟨hlo, hhi⟩ := cos_mem_Ioo_side ha_mem
  have solve : ∀ x y z : sphere (0 : E) 1,
      Real.cos a = Real.cos a * Real.cos a +
        Real.sin a * Real.sin a * Real.cos (sphericalAngle x y z) →
      sphericalAngle x y z = sphericalEquilateralAngle a := fun x y z hEq ↦ by
    have hcos_eq : Real.cos (sphericalAngle x y z) = Real.cos a / (1 + Real.cos a) := by
      have hsq : Real.sin a * Real.sin a = (1 - Real.cos a) * (1 + Real.cos a) := by
        nlinarith [Real.sin_sq_add_cos_sq a]
      rw [hsq] at hEq; rw [eq_div_iff (by linarith : 1 + Real.cos a ≠ 0)]; nlinarith
    rw [sphericalEquilateralAngle_def, ← hcos_eq,
      Real.arccos_cos (by rw [sphericalAngle_def]; exact angle_nonneg _ _)
        (by rw [sphericalAngle_def]; exact angle_le_pi _ _)]
  exact ⟨ha_mem, solve B A C hlaw.1, sphericalAngle_comm C B A ▸ solve A B C hlaw.2.1,
    solve A C B hlaw.2.2.1⟩

/-- **Geometric realization of equilateral spherical triangles on `S²`**: every angle
`α ∈ (π / 3, π)` is realized by a linearly independent equilateral triple on `S² ⊆ ℝ³` with side
length `sphericalEquilateralSide α` and all interior angles equal to `α`. -/
theorem exists_equilateral_sphericalTriangle_of_angle {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.pi / 3) Real.pi) :
    ∃ A B C : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![A.val, B.val, C.val] ∧
      angle B.val C.val = sphericalEquilateralSide α ∧
      angle C.val A.val = sphericalEquilateralSide α ∧
      angle A.val B.val = sphericalEquilateralSide α ∧
      sphericalAngle B A C = α ∧ sphericalAngle C B A = α ∧ sphericalAngle A C B = α := by
  set a := sphericalEquilateralSide α
  have ha := sphericalEquilateralSide_mem_Ioo hα
  set c := Real.cos a
  obtain ⟨hc_gt, hc_lt1⟩ := cos_mem_Ioo_side ha
  let r : ℝ := √(2 * (1 - c) / 3); let z : ℝ := √((1 + 2 * c) / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = 2 * (1 - c) / 3 := Real.sq_sqrt (by linarith)
  have hz2 : z ^ 2 = (1 + 2 * c) / 3 := Real.sq_sqrt (by linarith)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let A₀ : E3 := WithLp.toLp 2 ![r, 0, z]
  let B₀ : E3 := WithLp.toLp 2 ![-r / 2, r * √3 / 2, z]
  let C₀ : E3 := WithLp.toLp 2 ![-r / 2, -(r * √3 / 2), z]
  have hnorm : ∀ v : E3, v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 = 1 →
      v ∈ sphere (0 : E3) 1 := fun v hv ↦ mem_sphere_zero_iff_norm.mpr <|
    eq_of_sq_eq_nonneg (norm_nonneg v) zero_le_one <| by
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hv
  let A : sphere (0 : E3) 1 := ⟨A₀, hnorm A₀ (by simp [A₀]; linarith)⟩
  let B : sphere (0 : E3) 1 := ⟨B₀, hnorm B₀ (by simp [B₀]; nlinarith)⟩
  let C : sphere (0 : E3) 1 := ⟨C₀, hnorm C₀ (by simp [C₀]; nlinarith)⟩
  have hli : LinearIndependent ℝ ![A.val, B.val, C.val] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 : g 0 * r + g 1 * (-r / 2) + g 2 * (-r / 2) = 0 := by
      simpa [A, B, C, A₀, B₀, C₀, Fin.sum_univ_three] using congrArg (fun v : E3 ↦ v.ofLp 0) hg
    have hc1 : g 1 * (r * √3 / 2) + g 2 * (-(r * √3 / 2)) = 0 := by
      simpa [A, B, C, A₀, B₀, C₀, Fin.sum_univ_three] using congrArg (fun v : E3 ↦ v.ofLp 1) hg
    have hc2 : g 0 * z + g 1 * z + g 2 * z = 0 := by
      simpa [A, B, C, A₀, B₀, C₀, Fin.sum_univ_three] using congrArg (fun v : E3 ↦ v.ofLp 2) hg
    have hr3_pos : 0 < r * √3 / 2 := by positivity
    have h12 : g 1 = g 2 := by nlinarith
    have h01 : g 0 = g 1 := by nlinarith
    have hsum0 : g 0 + g 1 + g 2 = 0 := by nlinarith
    intro i; fin_cases i <;> dsimp <;> linarith
  have hang : ∀ u v : sphere (0 : E3) 1, ⟪u.val, v.val⟫ = c → angle u.val v.val = a :=
      fun u v huv ↦ by
    rw [angle, mem_sphere_zero_iff_norm.mp u.property, mem_sphere_zero_iff_norm.mp v.property,
        mul_one,
      div_one, huv, Real.arccos_cos ha.1.le (by linarith [ha.2, Real.pi_pos])]
  have hBC : angle B.val C.val = a := hang B C <| by
    rw [inner_toLp_eq_dotProduct]; simp [B, C, B₀, C₀, dotProduct, Fin.sum_univ_three]; nlinarith
  have hCA : angle C.val A.val = a := hang C A <| by
    rw [inner_toLp_eq_dotProduct]; simp [C, A, C₀, A₀, dotProduct, Fin.sum_univ_three]; linarith
  have hAB : angle A.val B.val = a := hang A B <| by
    rw [inner_toLp_eq_dotProduct]; simp [A, B, A₀, B₀, dotProduct, Fin.sum_univ_three]; linarith
  obtain ⟨_, hαA, hαB, hαC⟩ :=
    sphericalAngle_eq_sphericalEquilateralAngle_of_equilateral hli hBC hCA hAB
  rw [sphericalEquilateralAngle_sphericalEquilateralSide hα] at hαA hαB hαC
  exact ⟨A, B, C, hli, hBC, hCA, hAB, hαA, hαB, hαC⟩

/-- Strict midpoint convexity of `Real.tan` at `0`: `tan (x / 2) < (1 / 2) * tan x` on
`(0, π / 2)`. -/
theorem tan_half_lt_half_tan {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    Real.tan (x / 2) < (1 / 2) * Real.tan x := by
  set t := x / 2 with ht_def
  have ht0 : 0 < t := by linarith
  have htpi4 : t < Real.pi / 4 := by linarith
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsc : Real.sin t < Real.cos t := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have ht_pos : 0 < Real.tan t := by rw [Real.tan_eq_sin_div_cos]; positivity
  have ht_lt1 : Real.tan t < 1 := by rw [Real.tan_eq_sin_div_cos, div_lt_one hc]; exact hsc
  have h1sub : 0 < 1 - Real.tan t ^ 2 := by nlinarith
  have htan2 : Real.tan x = 2 * Real.tan t / (1 - Real.tan t ^ 2) := by
    rw [show x = 2 * t by linarith, Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul',
      Real.tan_eq_sin_div_cos]
    have hne1 : 1 - (Real.sin t / Real.cos t) ^ 2 ≠ 0 := by
      rw [← Real.tan_eq_sin_div_cos]; exact h1sub.ne'
    have hc_ne : Real.cos t ≠ 0 := hc.ne'
    field_simp
  rw [htan2, show (1 / 2 : ℝ) * (2 * Real.tan t / (1 - Real.tan t ^ 2)) =
    Real.tan t / (1 - Real.tan t ^ 2) by ring, lt_div_iff₀ h1sub]
  nlinarith [sq_pos_of_pos ht_pos]

private lemma equilateral_median_alg {c : ℝ} (hc_gt : -(1 / 2 : ℝ) < c) (hc_lt1 : c < 1) :
    √((1 - c) / (3 * (1 + c))) / √(2 * (1 + 2 * c) / (3 * (1 + c))) =
      (1 / 2 : ℝ) * (√(2 * (1 - c) / 3) / √((1 + 2 * c) / 3)) ∧
    √((1 + 2 * c) / 3) * √(2 * (1 + 2 * c) / (3 * (1 + c))) -
      √(2 * (1 - c) / 3) * √((1 - c) / (3 * (1 + c))) = 2 * c / √(2 * (1 + c)) := by
  have h1c : 0 < 1 - c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  have h12c : 0 < 1 + 2 * c := by linarith
  refine ⟨eq_of_sq_eq_nonneg (by positivity) (by positivity) ?_, ?_⟩
  · rw [div_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  · have hmul : ∀ u v : ℝ, 0 ≤ u → 0 < v →
        √(u / 3) * √(2 * u / (3 * v)) = u * √2 / (3 * √v) := fun u v hu hv ↦
      eq_of_sq_eq_nonneg (by positivity) (by positivity) <| by
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), Real.sq_sqrt hv.le]; field_simp
    have hp2 : √(2 * (1 - c) / 3) * √((1 - c) / (3 * (1 + c))) =
        (1 - c) * √2 / (3 * √(1 + c)) :=
      eq_of_sq_eq_nonneg (by positivity) (by positivity) <| by
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), Real.sq_sqrt h1pc.le]
        field_simp
    rw [hmul (1 + 2 * c) (1 + c) h12c.le h1pc, hp2, Real.sqrt_mul (by norm_num)]
    have h2ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1ne : √(1 + c) ≠ 0 := (Real.sqrt_pos.mpr h1pc).ne'
    field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Spherical Equilateral Median Ratio (`DF > (1 / 3) * AF`)**: for every linearly independent
equilateral spherical triangle `(A, B, C)` of side `a` on `sphere (0 : E) 1`, the circumcenter
`D` and opposite-side midpoint `F` satisfy `BD, DF ∈ (0, π / 2)`, `tan DF = (1 / 2) * tan BD`,
`AF = BD + DF`, `BD / 2 < DF`, and `(1 / 3) * AF < DF`. -/
theorem spherical_equilateral_median_ratio
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C : sphere (0 : E) 1} (hli : LinearIndependent ℝ ![A.val, B.val, C.val])
    {a : ℝ} (hBC : angle B.val C.val = a) (hCA : angle C.val A.val =
        a) (hAB : angle A.val B.val = a) :
    ∃ D F : sphere (0 : E) 1,
      angle A.val D.val = angle B.val D.val ∧ angle B.val D.val = angle C.val D.val ∧
      angle B.val F.val = a / 2 ∧ angle C.val F.val = a / 2 ∧
      angle B.val D.val ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
      angle D.val F.val ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
      Real.tan (angle D.val F.val) = (1 / 2) * Real.tan (angle B.val D.val) ∧
      angle A.val F.val = angle B.val D.val + angle D.val F.val ∧
      angle B.val D.val / 2 < angle D.val F.val ∧
      (1 / 3 : ℝ) * angle A.val F.val < angle D.val F.val := by
  have ha := (sphericalAngle_eq_sphericalEquilateralAngle_of_equilateral hli hBC hCA hAB).1
  set c := Real.cos a
  obtain ⟨hc_gt, hc_lt1⟩ := cos_mem_Ioo_side ha
  have h1c : 0 < 1 - c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  have h12c : 0 < 1 + 2 * c := by linarith
  have hunit : ∀ z : sphere (0 : E) 1, ⟪z.val, z.val⟫ = 1 := fun z ↦ by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.property, one_pow]
  have hcos_eq : ∀ u v : sphere (0 : E) 1, Real.cos (angle u.val v.val) = ⟪u.val, v.val⟫ :=
      fun u v ↦ by
    rw [cos_angle, mem_sphere_zero_iff_norm.mp u.property, mem_sphere_zero_iff_norm.mp v.property,
        mul_one,
      div_one]
  have hBCi : ⟪B.val, C.val⟫ = c := by rw [← hcos_eq B C, hBC]
  have hCAi : ⟪C.val, A.val⟫ = c := by rw [← hcos_eq C A, hCA]
  have hABi : ⟪A.val, B.val⟫ = c := by rw [← hcos_eq A B, hAB]
  have hCBi : ⟪C.val, B.val⟫ = c := by rw [real_inner_comm, hBCi]
  have hACi : ⟪A.val, C.val⟫ = c := by rw [real_inner_comm, hCAi]
  have hBAi : ⟪B.val, A.val⟫ = c := by rw [real_inner_comm, hABi]
  let sD : E := A.val + B.val + C.val; let sF : E := B.val + C.val
  have hsD_norm : ‖sD‖ = √(3 * (1 + 2 * c)) :=
    eq_of_sq_eq_nonneg (norm_nonneg sD) (Real.sqrt_nonneg _) <| by
      rw [← real_inner_self_eq_norm_sq, Real.sq_sqrt (by linarith)]
      simp only [sD, inner_add_left, inner_add_right, hunit A, hunit B, hunit C,
        hABi, hBAi, hACi, hCAi, hBCi, hCBi]; ring
  have hsF_norm : ‖sF‖ = √(2 * (1 + c)) :=
    eq_of_sq_eq_nonneg (norm_nonneg sF) (Real.sqrt_nonneg _) <| by
      rw [← real_inner_self_eq_norm_sq, Real.sq_sqrt (by linarith)]
      simp only [sF, inner_add_left, inner_add_right, hunit B, hunit C, hBCi, hCBi]; ring
  have hsD_pos : 0 < ‖sD‖ := hsD_norm ▸ Real.sqrt_pos.mpr (by linarith)
  have hsF_pos : 0 < ‖sF‖ := hsF_norm ▸ Real.sqrt_pos.mpr (by linarith)
  let D : sphere (0 : E) 1 := ⟨‖sD‖⁻¹ • sD, by rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hsD_pos.le), inv_mul_cancel₀ hsD_pos.ne']⟩
  let F : sphere (0 : E) 1 := ⟨‖sF‖⁻¹ • sF, by rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hsF_pos.le), inv_mul_cancel₀ hsF_pos.ne']⟩
  have hdiv_sqrt : ∀ x k : ℝ, 0 < x → 0 < k → (√(k * x))⁻¹ * x = √(x / k) := fun x k hx hk ↦
    eq_of_sq_eq_nonneg (by positivity) (Real.sqrt_nonneg _) <| by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp
  have hDi : ∀ u : sphere (0 : E) 1, ⟪u.val, sD⟫ = 1 + 2 * c →
      ⟪u.val, D.val⟫ = √((1 + 2 * c) / 3) :=
    fun u hu ↦ by
      simp only [D, real_inner_smul_right, hsD_norm, hu]
      exact hdiv_sqrt _ 3 h12c (by norm_num)
  have hADi := hDi A (by simp only [sD, inner_add_right, hunit A, hABi, hACi]; ring)
  have hBDi := hDi B (by simp only [sD, inner_add_right, hBAi, hunit B, hBCi]; ring)
  have hCDi := hDi C (by simp only [sD, inner_add_right, hCAi, hCBi, hunit C]; ring)
  have hcos_half : Real.cos (a / 2) = √((1 + c) / 2) :=
    eq_of_sq_eq_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2, Real.pi_pos]⟩) (Real.sqrt_nonneg _) <| by
        rw [Real.sq_sqrt (by linarith)]
        have := Real.cos_two_mul (a / 2); rw [mul_div_cancel₀ _ (by norm_num)] at this; linarith
  have hFi : ∀ u : sphere (0 : E) 1, ⟪u.val, sF⟫ = 1 + c → angle u.val F.val = a / 2 := fun u hu ↦
    Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨by linarith [ha.1], by linarith [ha.2, Real.pi_pos]⟩ <| by
        rw [hcos_eq, hcos_half]; simp only [F, real_inner_smul_right, hsF_norm, hu]
        exact hdiv_sqrt (1 + c) 2 h1pc (by norm_num)
  have hDFi : ⟪D.val, F.val⟫ = √(2 * (1 + 2 * c) / (3 * (1 + c))) := by
    rw [show ⟪D.val, F.val⟫ = 2 * (1 + 2 * c) / (√(2 * (1 + c)) * √(3 * (1 + 2 * c))) by
      simp only [D, F, real_inner_smul_left, real_inner_smul_right, sD, sF, inner_add_left,
        inner_add_right, hABi, hACi, hunit B, hBCi, hCBi, hunit C, hsD_norm, hsF_norm]; ring]
    refine eq_of_sq_eq_nonneg (by positivity) (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)]; field_simp
  have hBD_cos : Real.cos (angle B.val D.val) = √((1 + 2 * c) / 3) := (hcos_eq B D).trans hBDi
  have hDF_cos : Real.cos (angle D.val F.val) = √(2 * (1 + 2 * c) / (3 * (1 + c))) :=
    (hcos_eq D F).trans hDFi
  have hBD_sin : Real.sin (angle B.val D.val) = √(2 * (1 - c) / 3) :=
    eq_of_sq_eq_nonneg (sin_angle_nonneg _ _) (Real.sqrt_nonneg _) <| by
      rw [Real.sq_sqrt (by linarith), eq_sub_of_add_eq (Real.sin_sq_add_cos_sq _), hBD_cos,
        Real.sq_sqrt (by linarith)]; ring
  have hDF_sin : Real.sin (angle D.val F.val) = √((1 - c) / (3 * (1 + c))) :=
    eq_of_sq_eq_nonneg (sin_angle_nonneg _ _) (Real.sqrt_nonneg _) <| by
      rw [Real.sq_sqrt (by positivity), eq_sub_of_add_eq (Real.sin_sq_add_cos_sq _), hDF_cos,
        Real.sq_sqrt (by positivity)]
      have : 3 * (1 + c) ≠ 0 := by linarith
      field_simp; ring
  have hmem_Ioo : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 < Real.sin θ → 0 < Real.cos θ →
      θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := fun θ h0 _ hs hc ↦
    ⟨lt_of_le_of_ne h0 fun h ↦ by simp [← h] at hs,
      lt_of_not_ge fun hge ↦ not_le_of_gt hc (Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [Real.pi_pos]))⟩
  have hBD_Ioo := hmem_Ioo _ (angle_nonneg _ _) (angle_le_pi _ _)
    (hBD_sin ▸ Real.sqrt_pos.mpr (by linarith)) (hBD_cos ▸ Real.sqrt_pos.mpr (by linarith))
  have hDF_Ioo := hmem_Ioo _ (angle_nonneg _ _) (angle_le_pi _ _)
    (hDF_sin ▸ Real.sqrt_pos.mpr (by positivity)) (hDF_cos ▸ Real.sqrt_pos.mpr (by positivity))
  obtain ⟨htan_alg, hcos_alg⟩ := equilateral_median_alg hc_gt hc_lt1
  have htan_eq : Real.tan (angle D.val F.val) = (1 / 2) * Real.tan (angle B.val D.val) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hDF_sin, hDF_cos, hBD_sin, hBD_cos]
    exact htan_alg
  have hAF_eq : angle A.val F.val = angle B.val D.val + angle D.val F.val :=
    (Real.injOn_cos ⟨by linarith [hBD_Ioo.1, hDF_Ioo.1], by linarith [hBD_Ioo.2, hDF_Ioo.2]⟩
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩ <| by
        rw [Real.cos_add, hBD_cos, hDF_cos, hBD_sin, hDF_sin, hcos_eq,
          show ⟪A.val, F.val⟫ = 2 * c / √(2 * (1 + c)) by
            simp only [F, real_inner_smul_right, sF, inner_add_right, hABi, hACi, hsF_norm]
            rw [← div_eq_inv_mul]; ring]
        exact hcos_alg).symm
  have hhalf_lt : angle B.val D.val / 2 < angle D.val F.val :=
    (Real.strictMonoOn_tan.lt_iff_lt
      ⟨by linarith [hBD_Ioo.1, Real.pi_pos], by linarith [hBD_Ioo.2, Real.pi_pos]⟩
      ⟨by linarith [hDF_Ioo.1, Real.pi_pos], hDF_Ioo.2⟩).mp
      (htan_eq ▸ tan_half_lt_half_tan hBD_Ioo.1 hBD_Ioo.2)
  refine ⟨D, F,
    Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      (by rw [hcos_eq, hcos_eq, hADi, hBDi]),
    Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      (by rw [hcos_eq, hcos_eq, hBDi, hCDi]),
    hFi B (by simp [sF, inner_add_right, hBCi]),
    hFi C (by simp [sF, inner_add_right, hCBi, add_comm]),
    hBD_Ioo, hDF_Ioo, htan_eq, hAF_eq, hhalf_lt, by linarith⟩

end Equilateral

/-! ### Concrete Nontrivial Witnesses on `S²` -/

section Witnesses

private def eS2 (i : Fin 3) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- Concrete positive witness on `S² ⊆ ℝ³`: the standard octant spherical triangle `(e₀, e₁, e₂)`
is linearly independent, has all three interior angles `π / 2`, excess `π / 2`, area `π / 2`, and
is neither empty nor all of `S²`. -/
theorem exists_octant_sphericalTriangle_witness :
    ∃ a b c x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![a.val, b.val, c.val] ∧
      sphericalAngle a b c = Real.pi / 2 ∧
      sphericalAngle b c a = Real.pi / 2 ∧
      sphericalAngle c a b = Real.pi / 2 ∧
      sphericalTriangleExcess a b c = Real.pi / 2 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (sphericalTriangle a b c) =
        ENNReal.ofReal (Real.pi / 2) ∧
      x ∈ sphericalTriangle a b c ∧ y ∉ sphericalTriangle a b c := by
  have hli : LinearIndependent ℝ ![(eS2 0).val, (eS2 1).val, (eS2 2).val] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hi := congrArg (fun v : E3 ↦ v.ofLp i) hg
    fin_cases i <;> simpa [eS2, Fin.sum_univ_three, EuclideanSpace.single] using hi
  have horth : ∀ i j : Fin 3, i ≠ j → ⟪(eS2 i).val, (eS2 j).val⟫ = 0 := fun i j hij ↦ by
    simp [eS2, EuclideanSpace.inner_single_right, hij.symm]
  have hang : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      sphericalAngle (eS2 i) (eS2 j) (eS2 k) = Real.pi / 2 := fun i j k hij hjk hik ↦ by
    rw [sphericalAngle_def, horth j i hij.symm, horth j k hjk, zero_smul, sub_zero, sub_zero,
      angle, horth i k hik, zero_div, Real.arccos_zero]
  have h1 := hang 0 1 2 (by decide) (by decide) (by decide)
  have h2 := hang 1 2 0 (by decide) (by decide) (by decide)
  have h3 := hang 2 0 1 (by decide) (by decide) (by decide)
  have hex : sphericalTriangleExcess (eS2 0) (eS2 1) (eS2 2) = Real.pi / 2 := by
    rw [sphericalTriangleExcess_apply, h1, h2, h3]; ring
  obtain ⟨x, hx⟩ := sphericalTriangle_nonempty hli
  have hnot : -eS2 0 ∉ sphericalTriangle (eS2 0) (eS2 1) (eS2 2) := fun hmem ↦ by
    have hpos := (mem_sphericalTriangle_iff.mp hmem).1
    have hcross : WithLp.toLp 2 ((eS2 1).val.ofLp ⨯₃ (eS2 2).val.ofLp) = (eS2 0).val := by
      ext i; fin_cases i <;> simp [eS2, cross_apply, EuclideanSpace.single]
    rw [sphericalTriangleNormal_def, hcross, coe_neg_sphere, inner_neg_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (eS2 0).property] at hpos
    norm_num at hpos
  exact ⟨eS2 0, eS2 1, eS2 2, x, -eS2 0, hli, h1, h2, h3, hex,
    by rw [toSphere_volume_sphericalTriangle hli, hex], hx, hnot⟩

/-- Concrete negative witness on `S² ⊆ ℝ³`: there exists a nondegenerate spherical triangle that
is not equilateral (`(1, 0, 0)`, `(0, 1, 0)`, `(0, 3 / 5, 4 / 5)`). -/
theorem exists_nonEquilateral_sphericalTriangle :
    ∃ a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![a.val, b.val, c.val] ∧ angle a.val b.val ≠ angle b.val c.val := by
  let c₀ : E3 := WithLp.toLp 2 ![0, (3 : ℝ) / 5, (4 : ℝ) / 5]
  let cS : sphere (0 : E3) 1 := ⟨c₀, mem_sphere_zero_iff_norm.mpr <|
    eq_of_sq_eq_nonneg (norm_nonneg c₀) zero_le_one <| by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, c₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num⟩
  have hli : LinearIndependent ℝ ![(eS2 0).val, (eS2 1).val, cS.val] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 0 = 0 := by
      simpa [eS2, cS, c₀, Fin.sum_univ_three, EuclideanSpace.single] using
        congrArg (fun v : E3 ↦ v.ofLp 0) hg
    have h2 : g 2 * (4 / 5 : ℝ) = 0 := by
      simpa [eS2, cS, c₀, Fin.sum_univ_three, EuclideanSpace.single] using
        congrArg (fun v : E3 ↦ v.ofLp 2) hg
    have h1 : g 1 + g 2 * (3 / 5 : ℝ) = 0 := by
      simpa [eS2, cS, c₀, Fin.sum_univ_three, EuclideanSpace.single] using
        congrArg (fun v : E3 ↦ v.ofLp 1) hg
    intro i; fin_cases i <;> dsimp <;> linarith
  refine ⟨eS2 0, eS2 1, cS, hli, fun heq ↦ ?_⟩
  have hcos := congrArg Real.cos heq
  rw [cos_angle, cos_angle, mem_sphere_zero_iff_norm.mp (eS2 0).property,
    mem_sphere_zero_iff_norm.mp (eS2 1).property, mem_sphere_zero_iff_norm.mp cS.property,
    mul_one, div_one, div_one] at hcos
  have h01 : ⟪(eS2 0).val, (eS2 1).val⟫ = 0 := by simp [eS2, EuclideanSpace.inner_single_right]
  have h1c : ⟪(eS2 1).val, cS.val⟫ = 3 / 5 := by
    rw [inner_toLp_eq_dotProduct]; simp [eS2, cS, c₀, dotProduct, EuclideanSpace.single]
  linarith

end Witnesses

end InnerProductGeometry
