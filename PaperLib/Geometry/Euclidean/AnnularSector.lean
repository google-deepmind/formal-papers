module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import PaperLib.Geometry.Polygon.OrientedArea

import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Planar Annular Sectors, Four-Quadrant Angle Coordinates, Boundaries, and Polar Area

Planar annular sector geometry on `EuclideanSpace ℝ (Fin 2)` using `EuclideanGeometry.planarPoint`,
`EuclideanGeometry.planarRot`, `EuclideanGeometry.planeToComplexL2`, `Complex.polarCoord`, and the
four-quadrant arctangent `Real.arctan2`:

* **Four-quadrant arctangent**: `Real.arctan2` defined via `Complex.arg` with range `(-π, π]`,
  exact polar inversion, positive-half-plane reduction to `Real.arctan`, and boundary criteria.
* **Unit direction vectors and annular sectors**: `EuclideanGeometry.unitDir` and
  `EuclideanGeometry.annularSector` with `_def`/`@[simp, grind =]` APIs, closedness, measurability,
  compactness, translation equivariance, planar rotation invariance, and polar parameterization
  `EuclideanGeometry.mem_annularSector_iff_polar`.
* **Coordinate `Real.arctan2` sector and branch-cut behavior**:
  `EuclideanGeometry.atan2AnnularSector`, exact equality
  `EuclideanGeometry.annularSector_eq_atan2AnnularSector` on `(-π, π]`, and the branch-cut and
  apex separation witnesses.
* **Boundary equations and horizontal-line intersections**:
  `EuclideanGeometry.annularSectorSidelines` with its two-ray characterization, first-quadrant
  circular-arc bounding-box equivalence with outside-first-quadrant negative witness, and
  horizontal-line `y = h` intersections `EuclideanGeometry.outerArcInterLeft`,
  `EuclideanGeometry.outerArcInterRight`, and `EuclideanGeometry.sidelineHorizInter`.
* **Exact planar Lebesgue area**: `EuclideanGeometry.volume_annularSector` and
  `EuclideanGeometry.measureReal_annularSector` giving `θ / 2 * (R ^ 2 - r ^ 2)` via
  `EuclideanGeometry.planeToComplexL2` and `Complex.lintegral_comp_polarCoord_symm`, together with
  disk-sector, full-annulus, monotonicity/antitoneness corollaries, and a concrete area witness.

## Main declarations

* `Real.arctan2`, `Real.arctan2_def`, `Real.arctan2_mem_Ioc`, `Real.arctan2_mul_sin_cos`,
  `Real.arctan2_of_pos`.
* `EuclideanGeometry.unitDir`, `EuclideanGeometry.inner_unitDir_unitDir`,
  `EuclideanGeometry.unitDir_add`, `EuclideanGeometry.unitDir_periodic`,
  `EuclideanGeometry.planeToComplexL2_unitDir`.
* `EuclideanGeometry.annularSector`, `EuclideanGeometry.mem_annularSector_iff`,
  `EuclideanGeometry.isClosed_annularSector`, `EuclideanGeometry.measurableSet_annularSector`,
  `EuclideanGeometry.isCompact_annularSector`, `EuclideanGeometry.annularSector_eq_empty_of_lt`,
  `EuclideanGeometry.annularSector_vadd`, `EuclideanGeometry.planarRot_image_annularSector`,
  `EuclideanGeometry.mem_annularSector_iff_polar`.
* `EuclideanGeometry.atan2AnnularSector`, `EuclideanGeometry.annularSector_eq_atan2AnnularSector`,
  `EuclideanGeometry.exists_mem_annularSector_notMem_atan2AnnularSector`.
* `EuclideanGeometry.annularSectorSidelines`,
  `EuclideanGeometry.mem_annularSectorSidelines_iff_rays`,
  `EuclideanGeometry.mem_arc_iff_coords_of_first_quadrant`,
  `EuclideanGeometry.exists_mem_arc_not_coords_bounds`,
  `EuclideanGeometry.outerArcInterLeft`, `EuclideanGeometry.outerArcInterRight`,
  `EuclideanGeometry.outerArcInter_mem_annularSector`,
  `EuclideanGeometry.sidelineHorizInter`,
  `EuclideanGeometry.planarPoint_sidelineHorizInter_eq_add_smul_unitDir`.
* `EuclideanGeometry.volume_annularSector`, `EuclideanGeometry.measureReal_annularSector`,
  `EuclideanGeometry.measureReal_annularSector_zero`, `EuclideanGeometry.annularSector_two_pi`,
  `EuclideanGeometry.measureReal_annularSector_two_pi`,
  `EuclideanGeometry.measureReal_annularSector_witness`.

## References

* Vanshika Datta, C. Nahak, *Robust sensor coverage in the presence of spatial obstacles and
  exclusion zones*, arXiv:2607.11449 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Pointwise Real

/-! ### Four-Quadrant Arctangent -/

namespace Real

/-- Four-quadrant arctangent $\mathrm{arctan2}(y, x) \in (-\pi, \pi]$, defined via `Complex.arg`
as `Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)`. It evaluates to `0` at `(0, 0)` and `π` along
the negative horizontal ray `(-∞, 0) × {0}`. -/
noncomputable def arctan2 (y x : ℝ) : ℝ :=
  Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)

/-- Definitional unfolding of `Real.arctan2`. -/
theorem arctan2_def (y x : ℝ) :
    arctan2 y x = Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) :=
  rfl

/-- Values of `Real.arctan2` lie in the half-open interval `(-π, π]`. -/
theorem arctan2_mem_Ioc (y x : ℝ) : arctan2 y x ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc _

/-- Strict lower bound `-π < Real.arctan2 y x`. -/
theorem neg_pi_lt_arctan2 (y x : ℝ) : -Real.pi < arctan2 y x :=
  (arctan2_mem_Ioc y x).1

/-- Upper bound `Real.arctan2 y x ≤ π`. -/
theorem arctan2_le_pi (y x : ℝ) : arctan2 y x ≤ Real.pi :=
  (arctan2_mem_Ioc y x).2

/-- At the origin `(0, 0)`, `Real.arctan2 0 0 = 0`. -/
@[simp, grind =]
theorem arctan2_zero_zero : arctan2 0 0 = 0 := by
  simp [arctan2_def]

private lemma norm_complex_ofReal_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I]

/-- Radial--cosine recovery: `√(x ^ 2 + y ^ 2) * cos (arctan2 y x) = x`. -/
theorem norm_mul_cos_arctan2 (y x : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (arctan2 y x) = x := by
  rw [arctan2_def, ← norm_complex_ofReal_add_mul_I]
  simp

/-- Radial--sine recovery: `√(x ^ 2 + y ^ 2) * sin (arctan2 y x) = y`. -/
theorem norm_mul_sin_arctan2 (y x : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (arctan2 y x) = y := by
  rw [arctan2_def, ← norm_complex_ofReal_add_mul_I]
  simp

/-- Exact polar inversion for `Real.arctan2` on `(0, ∞) × (-π, π]`. -/
theorem arctan2_mul_sin_cos {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    arctan2 (r * Real.sin θ) (r * Real.cos θ) = θ := by
  rw [arctan2_def]
  convert Complex.arg_mul_cos_add_sin_mul_I hr hθ using 2
  push_cast
  ring

/-- Unit-circle inversion for `Real.arctan2` on `(-π, π]`. -/
theorem arctan2_sin_cos {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    arctan2 (Real.sin θ) (Real.cos θ) = θ := by
  simpa using arctan2_mul_sin_cos zero_lt_one hθ

/-- On the open right half-plane `0 < x`, `Real.arctan2 y x` agrees with `Real.arctan (y / x)`. -/
theorem arctan2_of_pos {y x : ℝ} (hx : 0 < x) : arctan2 y x = Real.arctan (y / x) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hre : 0 < z.re := by simpa [z] using hx
  have hlt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hbounds := abs_lt.mp hlt
  have htan : Real.tan (Complex.arg z) = y / x := by
    rw [Complex.tan_arg]
    simp [z]
  rw [arctan2_def, ← htan, Real.arctan_tan hbounds.1 hbounds.2]

/-- `Real.arctan2 y x = 0` if and only if `0 ≤ x` and `y = 0`. -/
theorem arctan2_eq_zero_iff {y x : ℝ} : arctan2 y x = 0 ↔ 0 ≤ x ∧ y = 0 := by
  rw [arctan2_def, Complex.arg_eq_zero_iff]
  simp

/-- `Real.arctan2 y x = π` if and only if `x < 0` and `y = 0`. -/
theorem arctan2_eq_pi_iff {y x : ℝ} : arctan2 y x = Real.pi ↔ x < 0 ∧ y = 0 := by
  rw [arctan2_def, Complex.arg_eq_pi_iff]
  simp

/-- `0 ≤ Real.arctan2 y x` if and only if `0 ≤ y`. -/
theorem arctan2_nonneg_iff {y x : ℝ} : 0 ≤ arctan2 y x ↔ 0 ≤ y := by
  rw [arctan2_def, Complex.arg_nonneg_iff]
  simp

end Real

namespace EuclideanGeometry

/-! ### Unit Direction Vectors -/

section UnitDir

/-- Unit direction vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)` at angle `θ : ℝ`. -/
noncomputable def unitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (Real.cos θ) (Real.sin θ)

/-- Definitional unfolding of `EuclideanGeometry.unitDir`. -/
theorem unitDir_def (θ : ℝ) : unitDir θ = planarPoint (Real.cos θ) (Real.sin θ) :=
  rfl

/-- First coordinate of `EuclideanGeometry.unitDir θ` is `Real.cos θ`. -/
@[simp, grind =]
theorem unitDir_apply_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ :=
  planarPoint_apply_zero _ _

/-- Second coordinate of `EuclideanGeometry.unitDir θ` is `Real.sin θ`. -/
@[simp, grind =]
theorem unitDir_apply_one (θ : ℝ) : unitDir θ 1 = Real.sin θ :=
  planarPoint_apply_one _ _

/-- Coordinate evaluation of `EuclideanGeometry.unitDir θ` at `i : Fin 2`. -/
theorem unitDir_apply (θ : ℝ) (i : Fin 2) :
    unitDir θ i = if i = 0 then Real.cos θ else Real.sin θ := by
  fin_cases i <;> simp

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]
  ring

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Every `EuclideanGeometry.unitDir θ` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  have hsq : ‖unitDir θ‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_fin_two, unitDir_apply_zero, unitDir_apply_one, Real.cos_sq_add_sin_sq, one_pow]
  nlinarith [norm_nonneg (unitDir θ)]

/-- Every `EuclideanGeometry.unitDir θ` lies at distance `1` from the origin. -/
@[grind =]
theorem dist_unitDir_zero (θ : ℝ) : dist (unitDir θ) 0 = 1 := by
  rw [dist_zero_right, norm_unitDir]

/-- Every `EuclideanGeometry.unitDir θ` is nonzero. -/
@[simp]
theorem unitDir_ne_zero (θ : ℝ) : unitDir θ ≠ 0 := by
  intro h
  have h1 := norm_unitDir θ
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Inner product of two unit direction vectors equals `Real.cos (θ₁ - θ₂)`. -/
theorem inner_unitDir_unitDir (θ₁ θ₂ : ℝ) :
    ⟪unitDir θ₁, unitDir θ₂⟫_ℝ = Real.cos (θ₁ - θ₂) := by
  rw [inner_fin_two, unitDir_apply_zero, unitDir_apply_zero, unitDir_apply_one,
    unitDir_apply_one, Real.cos_sub]

/-- Counterclockwise planar rotation `planarRot α` shifts the angle of `unitDir θ` by `α`. -/
@[simp]
theorem planarRot_unitDir (α θ : ℝ) : planarRot α (unitDir θ) = unitDir (α + θ) := by
  ext i
  fin_cases i <;> simp [planarRot_apply_zero, planarRot_apply_one, Real.cos_add, Real.sin_add]

/-- Angle-addition law for `unitDir`: `unitDir (θ₁ + θ₂) = planarRot θ₁ (unitDir θ₂)`. -/
theorem unitDir_add (θ₁ θ₂ : ℝ) : unitDir (θ₁ + θ₂) = planarRot θ₁ (unitDir θ₂) :=
  (planarRot_unitDir θ₁ θ₂).symm

/-- `EuclideanGeometry.unitDir` is `2 * π`-periodic. -/
theorem unitDir_periodic : Function.Periodic unitDir (2 * Real.pi) := fun θ ↦ by
  ext i
  fin_cases i <;> simp

/-- `unitDir (θ + 2 * π) = unitDir θ`. -/
@[simp]
theorem unitDir_add_two_pi (θ : ℝ) : unitDir (θ + 2 * Real.pi) = unitDir θ :=
  unitDir_periodic θ

/-- `unitDir (θ - 2 * π) = unitDir θ`. -/
@[simp]
theorem unitDir_sub_two_pi (θ : ℝ) : unitDir (θ - 2 * Real.pi) = unitDir θ :=
  unitDir_periodic.sub_eq θ

/-- `unitDir (-π) = unitDir π`. -/
theorem unitDir_neg_pi : unitDir (-Real.pi) = unitDir Real.pi := by
  ext i
  fin_cases i <;> simp

/-- `unitDir 0 = planarPoint 1 0`. -/
theorem unitDir_zero : unitDir 0 = planarPoint 1 0 := by
  ext i
  fin_cases i <;> simp

/-- `unitDir π = planarPoint (-1) 0`. -/
theorem unitDir_pi : unitDir Real.pi = planarPoint (-1) 0 := by
  ext i
  fin_cases i <;> simp

/-- `unitDir (π / 2) = planarPoint 0 1`. -/
theorem unitDir_pi_div_two : unitDir (Real.pi / 2) = planarPoint 0 1 := by
  ext i
  fin_cases i <;> simp

/-- Complex isometric image of `unitDir θ` equals `Complex.exp ((θ : ℂ) * Complex.I)`. -/
theorem planeToComplexL2_unitDir (θ : ℝ) :
    planeToComplexL2 (unitDir θ) = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [planeToComplexL2_apply, unitDir_apply_zero, unitDir_apply_one, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mk_eq_add_mul_I]

/-- Evaluation of `Real.arctan2` along `unitDir θ` for `θ ∈ (-π, π]`. -/
theorem arctan2_unitDir_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Real.arctan2 (unitDir θ 1) (unitDir θ 0) = θ := by
  rw [unitDir_apply_one, unitDir_apply_zero, Real.arctan2_sin_cos hθ]

private lemma exists_polar_angle_mem_Ioc (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ ∈ Set.Ioc (-Real.pi) Real.pi, v = ‖v‖ • unitDir φ := by
  by_cases hv : v = 0
  · refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ?_⟩
    simp [hv]
  · refine ⟨Real.arctan2 (v 1) (v 0), Real.arctan2_mem_Ioc (v 1) (v 0), ?_⟩
    have hnorm : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_fin_two]
    apply planar_ext
    · rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, hnorm, Real.norm_mul_cos_arctan2]
    · rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, hnorm, Real.norm_mul_sin_arctan2]

end UnitDir

/-! ### Rotation-Invariant Annular Sectors and Polar Parameterization -/

section AnnularSector

/-- Closed planar annular sector centered at `s : EuclideanSpace ℝ (Fin 2)` with inner radius `r`,
outer radius `R`, orientation angle `o`, and angular aperture `θ`: points at distance `[r, R]`
from `s` whose angle from `unitDir o` is at most `θ / 2` (encoded rotation-invariantly via
`‖p - s‖ * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ`). -/
def annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | r ≤ dist p s ∧ dist p s ≤ R ∧ ‖p - s‖ * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ}

/-- Definitional unfolding of `EuclideanGeometry.annularSector`. -/
theorem annularSector_def (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    annularSector s r R o θ =
      {p | r ≤ dist p s ∧ dist p s ≤ R ∧ ‖p - s‖ * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.annularSector`. -/
@[simp, grind =]
theorem mem_annularSector_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ} :
    p ∈ annularSector s r R o θ ↔
      r ≤ dist p s ∧ dist p s ≤ R ∧ ‖p - s‖ * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ :=
  Iff.rfl

/-- Every `EuclideanGeometry.annularSector` is closed in `ℝ²`. -/
theorem isClosed_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    IsClosed (annularSector s r R o θ) := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | r ≤ dist p s} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | dist p s ≤ R} :=
    isClosed_le (continuous_id.dist continuous_const) continuous_const
  have h3 : IsClosed
      {p : EuclideanSpace ℝ (Fin 2) | ‖p - s‖ * Real.cos (θ / 2) ≤ ⟪unitDir o, p - s⟫_ℝ} :=
    isClosed_le ((continuous_norm.comp (continuous_id.sub continuous_const)).mul continuous_const)
      (continuous_const.inner (continuous_id.sub continuous_const))
  exact h1.inter (h2.inter h3)

/-- Every `EuclideanGeometry.annularSector` is Borel measurable. -/
theorem measurableSet_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    MeasurableSet (annularSector s r R o θ) :=
  (isClosed_annularSector s r R o θ).measurableSet

/-- Every `EuclideanGeometry.annularSector` is contained in `Metric.closedBall s R`. -/
theorem annularSector_subset_closedBall (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    annularSector s r R o θ ⊆ Metric.closedBall s R := fun _ hp ↦ hp.2.1

/-- Every `EuclideanGeometry.annularSector` is compact in `ℝ²`. -/
theorem isCompact_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    IsCompact (annularSector s r R o θ) :=
  (isCompact_closedBall s R).of_isClosed_subset
    (isClosed_annularSector s r R o θ) (annularSector_subset_closedBall s r R o θ)

/-- When `R < r`, `EuclideanGeometry.annularSector` is empty. -/
theorem annularSector_eq_empty_of_lt {s : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ}
    (hrR : R < r) : annularSector s r R o θ = ∅ := by
  ext p
  simp only [mem_annularSector_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  intro hrp hpR
  linarith

/-- Translation equivariance of `EuclideanGeometry.annularSector`. -/
theorem annularSector_vadd (v s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    annularSector (v +ᵥ s) r R o θ = v +ᵥ annularSector s r R o θ := by
  ext p
  simp only [mem_annularSector_iff, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · intro hp
    refine ⟨p - v, ?_, add_sub_cancel v p⟩
    simpa [dist_eq_norm, show p - v - s = p - (v + s) by abel] using hp
  · rintro ⟨q, hq, rfl⟩
    simpa [dist_eq_norm, show v + q - (v + s) = q - s by abel] using hq

/-- Expressing `annularSector s r R o θ` as the `s`-translate of `annularSector 0 r R o θ`. -/
theorem annularSector_eq_vadd_zero (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    annularSector s r R o θ = s +ᵥ annularSector 0 r R o θ := by
  simpa using annularSector_vadd s 0 r R o θ

/-- Pointwise invariance of `annularSector` under planar rotation `planarRot α`. -/
theorem mem_annularSector_planarRot_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ α : ℝ} :
    planarRot α p ∈ annularSector (planarRot α s) r R (o + α) θ ↔
      p ∈ annularSector s r R o θ := by
  have hd : dist (planarRot α p) (planarRot α s) = dist p s := (planarRot α).isometry.dist_eq p s
  have hn : ‖planarRot α p - planarRot α s‖ = ‖p - s‖ := by
    rw [← map_sub, (planarRot α).norm_map]
  have hi : ⟪unitDir (o + α), planarRot α p - planarRot α s⟫_ℝ = ⟪unitDir o, p - s⟫_ℝ := by
    rw [add_comm o α, ← planarRot_unitDir, ← map_sub, (planarRot α).inner_map_map]
  rw [mem_annularSector_iff, mem_annularSector_iff, hd, hn, hi]

/-- Preimage of a rotated annular sector under `planarRot α`. -/
theorem planarRot_preimage_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ α : ℝ) :
    planarRot α ⁻¹' annularSector (planarRot α s) r R (o + α) θ = annularSector s r R o θ := by
  ext p
  rw [Set.mem_preimage]
  exact mem_annularSector_planarRot_iff

/-- Image of `annularSector` under planar rotation `planarRot α`. -/
theorem planarRot_image_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ α : ℝ) :
    planarRot α '' annularSector s r R o θ = annularSector (planarRot α s) r R (o + α) θ := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact mem_annularSector_planarRot_iff.mpr hp
  · intro hq
    refine ⟨(planarRot α).symm q, ?_, (planarRot α).apply_symm_apply q⟩
    rw [← mem_annularSector_planarRot_iff (α := α), (planarRot α).apply_symm_apply]
    exact hq

private lemma sub_mem_annularSector_zero_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ} :
    p - s ∈ annularSector 0 r R o θ ↔ p ∈ annularSector s r R o θ := by
  simp only [mem_annularSector_iff, dist_eq_norm, sub_zero]

/-- Rotation invariance of `annularSector` around its own center `s`. -/
theorem rotateAbout_image_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ α : ℝ) :
    (fun p ↦ s + planarRot α (p - s)) '' annularSector s r R o θ =
      annularSector s r R (o + α) θ := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [← sub_mem_annularSector_zero_iff, add_sub_cancel_left]
    have h0 : p - s ∈ annularSector 0 r R o θ := sub_mem_annularSector_zero_iff.mpr hp
    simpa using mem_annularSector_planarRot_iff (α := α) (s := 0) (p := p - s).mpr h0
  · intro hq
    refine ⟨s + (planarRot α).symm (q - s), ?_, ?_⟩
    · rw [← sub_mem_annularSector_zero_iff, add_sub_cancel_left]
      have h0 : q - s ∈ annularSector 0 r R (o + α) θ := sub_mem_annularSector_zero_iff.mpr hq
      have h1 : planarRot α ((planarRot α).symm (q - s)) ∈
          annularSector (planarRot α 0) r R (o + α) θ := by
        rw [(planarRot α).apply_symm_apply, map_zero]
        exact h0
      exact mem_annularSector_planarRot_iff.mp h1
    · dsimp only
      rw [add_sub_cancel_left, (planarRot α).apply_symm_apply, add_sub_cancel]

private lemma cos_half_le_cos_iff_mem_Icc {θ φ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Real.cos (θ / 2) ≤ Real.cos φ ↔ φ ∈ Set.Icc (-θ / 2) (θ / 2) := by
  have hhalf : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have habs : |φ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg φ, abs_le.mpr ⟨hφ.1.le, hφ.2⟩⟩
  rw [← Real.cos_abs φ, Real.strictAntiOn_cos.le_iff_ge hhalf habs, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma add_smul_unitDir_mem_annularSector {s : EuclideanSpace ℝ (Fin 2)}
    {r R o θ ρ φ : ℝ} (hrρ : r ≤ ρ) (hρR : ρ ≤ R) (hρ_nn : 0 ≤ ρ)
    (hθ2 : θ ≤ 2 * Real.pi) (hφ : φ ∈ Set.Icc (o - θ / 2) (o + θ / 2)) :
    s + ρ • unitDir φ ∈ annularSector s r R o θ := by
  have hdist : dist (s + ρ • unitDir φ) s = ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_nn,
      norm_unitDir, mul_one]
  have hθ0 : 0 ≤ θ := by linarith [hφ.1, hφ.2]
  have hdiff_abs : |φ - o| ≤ θ / 2 := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hcos_le : Real.cos (θ / 2) ≤ Real.cos (φ - o) := by
    have hhalf : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have habs : |φ - o| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg _, hdiff_abs.trans (by linarith)⟩
    rw [← Real.cos_abs (φ - o), Real.strictAntiOn_cos.le_iff_ge hhalf habs]
    exact hdiff_abs
  rw [mem_annularSector_iff]
  refine ⟨by rw [hdist]; exact hrρ, by rw [hdist]; exact hρR, ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_nn, norm_unitDir, mul_one,
    inner_smul_right, inner_unitDir_unitDir, show o - φ = -(φ - o) by ring, Real.cos_neg]
  exact mul_le_mul_of_nonneg_left hcos_le hρ_nn

/-- **Polar parameterization of `annularSector`**: for `0 ≤ r` and `0 ≤ θ ≤ 2 * π`,
`p ∈ annularSector s r R o θ` if and only if `p = s + ρ • unitDir φ` for some `ρ ∈ [r, R]` and
`φ ∈ [o - θ / 2, o + θ / 2]`. -/
theorem mem_annularSector_iff_polar {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    p ∈ annularSector s r R o θ ↔
      ∃ ρ ∈ Set.Icc r R, ∃ φ ∈ Set.Icc (o - θ / 2) (o + θ / 2), p = s + ρ • unitDir φ := by
  constructor
  · intro hp
    rcases mem_annularSector_iff.mp hp with ⟨hrp, hpR, hang⟩
    set ρ : ℝ := dist p s
    have hρ_mem : ρ ∈ Set.Icc r R := ⟨hrp, hpR⟩
    by_cases hρ0 : ρ = 0
    · have hps : p = s := dist_eq_zero.mp hρ0
      refine ⟨ρ, hρ_mem, o, ⟨by linarith, by linarith⟩, ?_⟩
      simp [hps, hρ0]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne dist_nonneg (Ne.symm hρ0)
      let w : EuclideanSpace ℝ (Fin 2) := planarRot (-o) (ρ⁻¹ • (p - s))
      obtain ⟨ψ, hψ_mem, hw_eq⟩ := exists_polar_angle_mem_Ioc w
      have hw_norm : ‖w‖ = 1 := by
        rw [(planarRot (-o)).norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
          ← dist_eq_norm, inv_mul_cancel₀ hρ_pos.ne']
      rw [hw_norm, one_smul] at hw_eq
      have hcos_eq : Real.cos ψ = ⟪unitDir o, ρ⁻¹ • (p - s)⟫_ℝ := by
        calc
          Real.cos ψ = ⟪unitDir 0, unitDir ψ⟫_ℝ := by
            rw [inner_unitDir_unitDir, zero_sub, Real.cos_neg]
          _ = ⟪unitDir 0, planarRot (-o) (ρ⁻¹ • (p - s))⟫_ℝ := by rw [← hw_eq]
          _ = ⟪planarRot (-o) (unitDir o), planarRot (-o) (ρ⁻¹ • (p - s))⟫_ℝ := by
            rw [planarRot_unitDir, neg_add_cancel]
          _ = ⟪unitDir o, ρ⁻¹ • (p - s)⟫_ℝ := (planarRot (-o)).inner_map_map _ _
      have hcos_le : Real.cos (θ / 2) ≤ Real.cos ψ := by
        rw [hcos_eq, inner_smul_right, le_inv_mul_iff₀ hρ_pos]
        simpa [ρ, dist_eq_norm, mul_comm] using hang
      have hψ_bounds := (cos_half_le_cos_iff_mem_Icc hθ0 hθ2 hψ_mem).mp hcos_le
      refine ⟨ρ, hρ_mem, o + ψ, ⟨by linarith [hψ_bounds.1], by linarith [hψ_bounds.2]⟩, ?_⟩
      have hunit : unitDir (o + ψ) = ρ⁻¹ • (p - s) := by
        rw [unitDir_add, ← hw_eq]
        change planarRot o (planarRot (-o) (ρ⁻¹ • (p - s))) = _
        rw [← planarRot_symm, (planarRot o).apply_symm_apply]
      rw [hunit, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]
  · rintro ⟨ρ, hρ, φ, hφ, rfl⟩
    exact add_smul_unitDir_mem_annularSector hρ.1 hρ.2 (hr.trans hρ.1) hθ2 hφ

end AnnularSector

/-! ### Coordinate `Real.arctan2` Representation and Branch-Cut Behavior -/

section Atan2Sector

/-- Coordinate `Real.arctan2` annular sector centered at `s : EuclideanSpace ℝ (Fin 2)` with
radii `[r, R]`, orientation `o`, and angular width `θ`. -/
def atan2AnnularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | r ≤ dist p s ∧ dist p s ≤ R ∧
    Real.arctan2 (p 1 - s 1) (p 0 - s 0) ∈ Set.Icc (o - θ / 2) (o + θ / 2)}

/-- Definitional unfolding of `EuclideanGeometry.atan2AnnularSector`. -/
theorem atan2AnnularSector_def (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    atan2AnnularSector s r R o θ =
      {p | r ≤ dist p s ∧ dist p s ≤ R ∧
        Real.arctan2 (p 1 - s 1) (p 0 - s 0) ∈ Set.Icc (o - θ / 2) (o + θ / 2)} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.atan2AnnularSector`. -/
@[simp, grind =]
theorem mem_atan2AnnularSector_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ} :
    p ∈ atan2AnnularSector s r R o θ ↔
      r ≤ dist p s ∧ dist p s ≤ R ∧
        Real.arctan2 (p 1 - s 1) (p 0 - s 0) ∈ Set.Icc (o - θ / 2) (o + θ / 2) :=
  Iff.rfl

/-- Equivalence between `annularSector` and `atan2AnnularSector` when `0 < r`, `0 ≤ θ`, and
`[o - θ / 2, o + θ / 2] ⊆ (-π, π]`. -/
theorem annularSector_eq_atan2AnnularSector {s : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 ≤ θ) (hlo : -Real.pi < o - θ / 2) (hhi : o + θ / 2 ≤ Real.pi) :
    annularSector s r R o θ = atan2AnnularSector s r R o θ := by
  have hθ2 : θ ≤ 2 * Real.pi := by linarith
  ext p
  constructor
  · intro hp
    obtain ⟨ρ, hρ, φ, hφ, rfl⟩ := (mem_annularSector_iff_polar hr.le hθ0 hθ2).mp hp
    have hρ_pos : 0 < ρ := hr.trans_le hρ.1
    have hdist : dist (s + ρ • unitDir φ) s = ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        norm_unitDir, mul_one]
    have hφ_ioc : φ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hatan : Real.arctan2 ((s + ρ • unitDir φ) 1 - s 1) ((s + ρ • unitDir φ) 0 - s 0) = φ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one,
        unitDir_apply_zero, add_sub_cancel_left]
      exact Real.arctan2_mul_sin_cos hρ_pos hφ_ioc
    rw [mem_atan2AnnularSector_iff]
    exact ⟨by rw [hdist]; exact hρ.1, by rw [hdist]; exact hρ.2, by rwa [hatan]⟩
  · intro hp
    rcases mem_atan2AnnularSector_iff.mp hp with ⟨hrp, hpR, harg⟩
    set ρ : ℝ := dist p s
    set φ : ℝ := Real.arctan2 (p 1 - s 1) (p 0 - s 0)
    have hnorm : ρ = Real.sqrt ((p 0 - s 0) ^ 2 + (p 1 - s 1) ^ 2) := by
      change dist p s = _
      rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq]
    have hp_eq : p = s + ρ • unitDir φ := by
      apply planar_ext
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, hnorm,
          Real.norm_mul_cos_arctan2]
        ring
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, hnorm,
          Real.norm_mul_sin_arctan2]
        ring
    exact (mem_annularSector_iff_polar hr.le hθ0 hθ2).mpr ⟨ρ, ⟨hrp, hpR⟩, φ, harg, hp_eq⟩

/-- Branch-cut witness: `unitDir (-3 * π / 4)` belongs to `annularSector 0 1 2 π (π / 2)`. -/
theorem unitDir_neg_three_pi_div_four_mem_annularSector :
    unitDir (-3 * Real.pi / 4) ∈ annularSector 0 1 2 Real.pi (Real.pi / 2) := by
  rw [mem_annularSector_iff_polar zero_le_one (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨1, ⟨le_rfl, by norm_num⟩, 5 * Real.pi / 4, ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩, ?_⟩
  rw [zero_add, one_smul]
  have hper : 5 * Real.pi / 4 = -3 * Real.pi / 4 + 2 * Real.pi := by ring
  rw [hper, unitDir_add_two_pi]

/-- Branch-cut witness: `unitDir (-3 * π / 4)` does not belong to
`atan2AnnularSector 0 1 2 π (π / 2)`. -/
theorem unitDir_neg_three_pi_div_four_notMem_atan2AnnularSector :
    unitDir (-3 * Real.pi / 4) ∉ atan2AnnularSector 0 1 2 Real.pi (Real.pi / 2) := by
  intro h
  rcases mem_atan2AnnularSector_iff.mp h with ⟨_, _, hmem⟩
  have harg : Real.arctan2 (unitDir (-3 * Real.pi / 4) 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (unitDir (-3 * Real.pi / 4) 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0) = -3 * Real.pi / 4 := by
    simp only [PiLp.zero_apply, sub_zero]
    exact arctan2_unitDir_of_mem_Ioc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [harg] at hmem
  linarith [hmem.1, Real.pi_pos]

/-- **Branch-cut separation witness**: there exist `0 < r ≤ R` and `0 ≤ θ ≤ 2 * π` such that
`annularSector s r R o θ` and `atan2AnnularSector s r R o θ` differ across the `-π / π` branch
cut. -/
theorem exists_mem_annularSector_notMem_atan2AnnularSector :
    ∃ (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
      0 < r ∧ r ≤ R ∧ 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧
        p ∈ annularSector s r R o θ ∧ p ∉ atan2AnnularSector s r R o θ :=
  ⟨0, 1, 2, Real.pi, Real.pi / 2, unitDir (-3 * Real.pi / 4),
    zero_lt_one, by norm_num, by positivity, by linarith [Real.pi_pos],
    unitDir_neg_three_pi_div_four_mem_annularSector,
    unitDir_neg_three_pi_div_four_notMem_atan2AnnularSector⟩

/-- Apex separation witness showing `0 < r` is necessary in
`EuclideanGeometry.annularSector_eq_atan2AnnularSector`: at `r = 0`, the center `0` lies in
`annularSector 0 0 1 (π / 2) (π / 2)` but not in `atan2AnnularSector 0 0 1 (π / 2) (π / 2)`. -/
theorem exists_mem_annularSector_zero_notMem_atan2AnnularSector :
    ∃ (s : EuclideanSpace ℝ (Fin 2)) (R o θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
      0 ≤ R ∧ 0 ≤ θ ∧ -Real.pi < o - θ / 2 ∧ o + θ / 2 ≤ Real.pi ∧
        p ∈ annularSector s 0 R o θ ∧ p ∉ atan2AnnularSector s 0 R o θ := by
  refine ⟨0, 1, Real.pi / 2, Real.pi / 2, 0, zero_le_one, by positivity,
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_⟩
  · simp
  · intro h
    rcases mem_atan2AnnularSector_iff.mp h with ⟨_, _, hmem⟩
    simp only [PiLp.zero_apply, sub_zero, Real.arctan2_zero_zero, Set.mem_Icc] at hmem
    linarith [hmem.1, Real.pi_pos]

end Atan2Sector

/-! ### Boundary Equations: Sidelines, Circular Arcs, and Horizontal-Line Intersections -/

section Boundaries

/-- The two radial sidelines of `annularSector s r R o θ`, given by equality in the angular
inner-product inequality `⟪unitDir o, p - s⟫_ℝ = ‖p - s‖ * Real.cos (θ / 2)`. -/
def annularSectorSidelines (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | r ≤ dist p s ∧ dist p s ≤ R ∧ ⟪unitDir o, p - s⟫_ℝ = ‖p - s‖ * Real.cos (θ / 2)}

/-- Definitional unfolding of `EuclideanGeometry.annularSectorSidelines`. -/
theorem annularSectorSidelines_def (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    annularSectorSidelines s r R o θ =
      {p | r ≤ dist p s ∧ dist p s ≤ R ∧ ⟪unitDir o, p - s⟫_ℝ = ‖p - s‖ * Real.cos (θ / 2)} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.annularSectorSidelines`. -/
@[simp, grind =]
theorem mem_annularSectorSidelines_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ} :
    p ∈ annularSectorSidelines s r R o θ ↔
      r ≤ dist p s ∧ dist p s ≤ R ∧ ⟪unitDir o, p - s⟫_ℝ = ‖p - s‖ * Real.cos (θ / 2) :=
  Iff.rfl

/-- The sidelines of an annular sector are contained in the sector. -/
theorem annularSectorSidelines_subset_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    annularSectorSidelines s r R o θ ⊆ annularSector s r R o θ := fun _ hp ↦
  ⟨hp.1, hp.2.1, le_of_eq hp.2.2.symm⟩

/-- Every `EuclideanGeometry.annularSectorSidelines` set is closed. -/
theorem isClosed_annularSectorSidelines (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    IsClosed (annularSectorSidelines s r R o θ) := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | r ≤ dist p s} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | dist p s ≤ R} :=
    isClosed_le (continuous_id.dist continuous_const) continuous_const
  have h3 : IsClosed
      {p : EuclideanSpace ℝ (Fin 2) | ⟪unitDir o, p - s⟫_ℝ = ‖p - s‖ * Real.cos (θ / 2)} :=
    isClosed_eq (continuous_const.inner (continuous_id.sub continuous_const))
      ((continuous_norm.comp (continuous_id.sub continuous_const)).mul continuous_const)
  exact h1.inter (h2.inter h3)

/-- Every `EuclideanGeometry.annularSectorSidelines` set is Borel measurable. -/
theorem measurableSet_annularSectorSidelines (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    MeasurableSet (annularSectorSidelines s r R o θ) :=
  (isClosed_annularSectorSidelines s r R o θ).measurableSet

/-- **Two-ray characterization of `annularSectorSidelines`**: for `0 ≤ r` and `0 ≤ θ ≤ 2 * π`,
`p ∈ annularSectorSidelines s r R o θ` if and only if `p` lies on one of the two boundary rays
`s + ρ • unitDir (o ± θ / 2)` with `ρ ∈ [r, R]`. -/
theorem mem_annularSectorSidelines_iff_rays {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    p ∈ annularSectorSidelines s r R o θ ↔
      ∃ ρ ∈ Set.Icc r R, p = s + ρ • unitDir (o - θ / 2) ∨ p = s + ρ • unitDir (o + θ / 2) := by
  constructor
  · intro hp
    rcases mem_annularSectorSidelines_iff.mp hp with ⟨hrp, hpR, hang⟩
    set ρ : ℝ := dist p s
    have hρ_mem : ρ ∈ Set.Icc r R := ⟨hrp, hpR⟩
    by_cases hρ0 : ρ = 0
    · have hps : p = s := dist_eq_zero.mp hρ0
      exact ⟨ρ, hρ_mem, Or.inl (by simp [hps, hρ0])⟩
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne dist_nonneg (Ne.symm hρ0)
      let w : EuclideanSpace ℝ (Fin 2) := planarRot (-o) (ρ⁻¹ • (p - s))
      obtain ⟨ψ, hψ_mem, hw_eq⟩ := exists_polar_angle_mem_Ioc w
      have hw_norm : ‖w‖ = 1 := by
        rw [(planarRot (-o)).norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
          ← dist_eq_norm, inv_mul_cancel₀ hρ_pos.ne']
      rw [hw_norm, one_smul] at hw_eq
      have hcos_eq : Real.cos ψ = Real.cos (θ / 2) := by
        calc
          Real.cos ψ = ⟪unitDir 0, unitDir ψ⟫_ℝ := by
            rw [inner_unitDir_unitDir, zero_sub, Real.cos_neg]
          _ = ⟪unitDir 0, planarRot (-o) (ρ⁻¹ • (p - s))⟫_ℝ := by rw [← hw_eq]
          _ = ⟪planarRot (-o) (unitDir o), planarRot (-o) (ρ⁻¹ • (p - s))⟫_ℝ := by
            rw [planarRot_unitDir, neg_add_cancel]
          _ = ⟪unitDir o, ρ⁻¹ • (p - s)⟫_ℝ := (planarRot (-o)).inner_map_map _ _
          _ = ρ⁻¹ * ⟪unitDir o, p - s⟫_ℝ := inner_smul_right _ _ _
          _ = Real.cos (θ / 2) := by
            rw [hang, ← dist_eq_norm]
            change ρ⁻¹ * (ρ * Real.cos (θ / 2)) = Real.cos (θ / 2)
            rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]
      have habs : |ψ| = θ / 2 := by
        have h1 : |ψ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg ψ, abs_le.mpr ⟨hψ_mem.1.le, hψ_mem.2⟩⟩
        have h2 : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
        exact Real.injOn_cos h1 h2 (by simpa [Real.cos_abs] using hcos_eq)
      have hunit (ψ' : ℝ) (hψ' : ψ' = ψ) : unitDir (o + ψ') = ρ⁻¹ • (p - s) := by
        rw [hψ', unitDir_add, ← hw_eq]
        change planarRot o (planarRot (-o) (ρ⁻¹ • (p - s))) = _
        rw [← planarRot_symm, (planarRot o).apply_symm_apply]
      rcases abs_eq (by linarith : 0 ≤ θ / 2) |>.mp habs with hpos | hneg
      · refine ⟨ρ, hρ_mem, Or.inr ?_⟩
        rw [hunit (θ / 2) hpos.symm, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul,
          add_sub_cancel]
      · refine ⟨ρ, hρ_mem, Or.inl ?_⟩
        rw [sub_eq_add_neg, hunit (-(θ / 2)) hneg.symm, smul_smul, mul_inv_cancel₀ hρ_pos.ne',
          one_smul, add_sub_cancel]
  · rintro ⟨ρ, hρ, rfl | rfl⟩
    · have hρ_nn : 0 ≤ ρ := hr.trans hρ.1
      have hdist : dist (s + ρ • unitDir (o - θ / 2)) s = ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_nn,
          norm_unitDir, mul_one]
      rw [mem_annularSectorSidelines_iff]
      refine ⟨by rw [hdist]; exact hρ.1, by rw [hdist]; exact hρ.2, ?_⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_nn, norm_unitDir, mul_one,
        inner_smul_right, inner_unitDir_unitDir, show o - (o - θ / 2) = θ / 2 by ring]
    · have hρ_nn : 0 ≤ ρ := hr.trans hρ.1
      have hdist : dist (s + ρ • unitDir (o + θ / 2)) s = ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_nn,
          norm_unitDir, mul_one]
      rw [mem_annularSectorSidelines_iff]
      refine ⟨by rw [hdist]; exact hρ.1, by rw [hdist]; exact hρ.2, ?_⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_nn, norm_unitDir, mul_one,
        inner_smul_right, inner_unitDir_unitDir, show o - (o + θ / 2) = -(θ / 2) by ring,
        Real.cos_neg]

/-- **First-quadrant circular-arc bounding-box equivalence**: when `0 ≤ ρ`, `0 ≤ θ`, and
`[o - θ / 2, o + θ / 2] ⊆ [0, π / 2]`, a point `p` lies on the sector arc of radius `ρ` if and
only if `dist p s = ρ` and its Cartesian coordinates lie in the bounding box spanned by the two
arc endpoints. -/
theorem mem_arc_iff_coords_of_first_quadrant {s p : EuclideanSpace ℝ (Fin 2)} {ρ o θ : ℝ}
    (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hlo : 0 ≤ o - θ / 2) (hhi : o + θ / 2 ≤ Real.pi / 2) :
    p ∈ annularSector s ρ ρ o θ ↔
      dist p s = ρ ∧
        p 0 ∈ Set.Icc (s 0 + ρ * Real.cos (o + θ / 2)) (s 0 + ρ * Real.cos (o - θ / 2)) ∧
        p 1 ∈ Set.Icc (s 1 + ρ * Real.sin (o - θ / 2)) (s 1 + ρ * Real.sin (o + θ / 2)) := by
  have hθ2 : θ ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  constructor
  · intro hp
    have hdist : dist p s = ρ := le_antisymm hp.2.1 hp.1
    obtain ⟨r', hr', φ, hφ, rfl⟩ := (mem_annularSector_iff_polar hρ hθ hθ2).mp hp
    have hr_eq : r' = ρ := le_antisymm hr'.2 hr'.1
    subst hr_eq
    have hφ_sub : φ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hlo.trans hφ.1, hφ.2.trans hhi⟩
    have hlo_sub : o - θ / 2 ∈ Set.Icc 0 Real.pi := ⟨hlo, by linarith⟩
    have hhi_sub : o + θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hφ_pi : φ ∈ Set.Icc 0 Real.pi := ⟨hφ_sub.1, hφ_sub.2.trans (by linarith [Real.pi_pos])⟩
    have hcos_hi : Real.cos φ ≤ Real.cos (o - θ / 2) :=
      Real.strictAntiOn_cos.antitoneOn hlo_sub hφ_pi hφ.1
    have hcos_lo : Real.cos (o + θ / 2) ≤ Real.cos φ :=
      Real.strictAntiOn_cos.antitoneOn hφ_pi hhi_sub hφ.2
    have hlo_sin : o - θ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have hhi_sin : o + θ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hhi⟩
    have hφ_sin : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, hφ_sub.1], hφ_sub.2⟩
    have hsin_lo : Real.sin (o - θ / 2) ≤ Real.sin φ :=
      Real.strictMonoOn_sin.monotoneOn hlo_sin hφ_sin hφ.1
    have hsin_hi : Real.sin φ ≤ Real.sin (o + θ / 2) :=
      Real.strictMonoOn_sin.monotoneOn hφ_sin hhi_sin hφ.2
    refine ⟨hdist, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero,
        unitDir_apply_one, add_le_add_iff_left]
    · exact mul_le_mul_of_nonneg_left hcos_lo hρ
    · exact mul_le_mul_of_nonneg_left hcos_hi hρ
    · exact mul_le_mul_of_nonneg_left hsin_lo hρ
    · exact mul_le_mul_of_nonneg_left hsin_hi hρ
  · rintro ⟨hdist, hx, hy⟩
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · have hps : p = s := dist_eq_zero.mp hdist
      simp [hps]
    · have hsin_nn : 0 ≤ Real.sin (o - θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos])
      have hp1_ge : 0 ≤ p 1 - s 1 := by linarith [hy.1, mul_nonneg hρ_pos.le hsin_nn]
      have hcos_nn : 0 ≤ Real.cos (o + θ / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩
      have hp0_ge : 0 ≤ p 0 - s 0 := by linarith [hx.1, mul_nonneg hρ_pos.le hcos_nn]
      have hcos_le_one : (p 0 - s 0) / ρ ≤ 1 := by
        rw [div_le_one hρ_pos]
        have hle1 : Real.cos (o - θ / 2) ≤ 1 := Real.cos_le_one _
        nlinarith [hx.2]
      have hcos_ge_neg_one : -1 ≤ (p 0 - s 0) / ρ := by
        have : 0 ≤ (p 0 - s 0) / ρ := div_nonneg hp0_ge hρ_pos.le
        linarith
      set φ : ℝ := Real.arccos ((p 0 - s 0) / ρ)
      have hφ_mem : φ ∈ Set.Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hcos_φ : Real.cos φ = (p 0 - s 0) / ρ :=
        Real.cos_arccos hcos_ge_neg_one hcos_le_one
      have hsin_φ : Real.sin φ = (p 1 - s 1) / ρ := by
        have hsq : ((p 0 - s 0) / ρ) ^ 2 + ((p 1 - s 1) / ρ) ^ 2 = 1 := by
          have hd2 : (p 0 - s 0) ^ 2 + (p 1 - s 1) ^ 2 = ρ ^ 2 := by
            rw [← dist_sq_eq, hdist]
          field_simp [hρ_pos.ne']
          exact hd2
        rw [Real.sin_arccos]
        have h1 : 1 - ((p 0 - s 0) / ρ) ^ 2 = ((p 1 - s 1) / ρ) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (div_nonneg hp1_ge hρ_pos.le)]
      have hφ_bounds : φ ∈ Set.Icc (o - θ / 2) (o + θ / 2) := by
        have hcos_lo : Real.cos (o + θ / 2) ≤ Real.cos φ := by
          rw [hcos_φ, le_div_iff₀ hρ_pos]
          linarith [hx.1]
        have hcos_hi : Real.cos φ ≤ Real.cos (o - θ / 2) := by
          rw [hcos_φ, div_le_iff₀ hρ_pos]
          linarith [hx.2]
        have hlo_sub : o - θ / 2 ∈ Set.Icc 0 Real.pi := ⟨hlo, by linarith⟩
        have hhi_sub : o + θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
        exact ⟨(Real.strictAntiOn_cos.le_iff_ge hφ_mem hlo_sub).mp hcos_hi,
          (Real.strictAntiOn_cos.le_iff_ge hhi_sub hφ_mem).mp hcos_lo⟩
      have hp_eq : p = s + ρ • unitDir φ := by
        apply planar_ext
        · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, hcos_φ,
            mul_div_cancel₀ _ hρ_pos.ne']
          ring
        · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, hsin_φ,
            mul_div_cancel₀ _ hρ_pos.ne']
          ring
      exact (mem_annularSector_iff_polar hρ hθ hθ2).mpr ⟨ρ, ⟨le_rfl, le_rfl⟩, φ, hφ_bounds, hp_eq⟩

/-- Negative witness outside the first quadrant: at `o = π / 2, θ = π / 2`, the midpoint
`unitDir (π / 2) = (0, 1)` lies on the unit arc `annularSector 0 1 1 (π / 2) (π / 2)` yet violates
the Cartesian coordinate bounding box. -/
theorem unitDir_pi_div_two_mem_arc_not_coords_bounds :
    unitDir (Real.pi / 2) ∈ annularSector 0 1 1 (Real.pi / 2) (Real.pi / 2) ∧
      ¬ (unitDir (Real.pi / 2) 0 ∈
            Set.Icc (1 * Real.cos (Real.pi / 2 + Real.pi / 2 / 2))
              (1 * Real.cos (Real.pi / 2 - Real.pi / 2 / 2)) ∧
         unitDir (Real.pi / 2) 1 ∈
            Set.Icc (1 * Real.sin (Real.pi / 2 - Real.pi / 2 / 2))
              (1 * Real.sin (Real.pi / 2 + Real.pi / 2 / 2))) := by
  refine ⟨?_, ?_⟩
  · rw [mem_annularSector_iff_polar zero_le_one (by positivity) (by linarith [Real.pi_pos])]
    exact ⟨1, ⟨le_rfl, le_rfl⟩, Real.pi / 2,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
  · rintro ⟨_, hy⟩
    have hhi : Real.sin (Real.pi / 2 + Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
      rw [show Real.pi / 2 + Real.pi / 2 / 2 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 / 2 := by
      simpa [hhi] using hy.2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Existential witness that the Cartesian bounding-box arc characterization fails outside the
first quadrant (`o = π / 2, θ = π / 2`). -/
theorem exists_mem_arc_not_coords_bounds :
    ∃ (s : EuclideanSpace ℝ (Fin 2)) (ρ o θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
      0 < ρ ∧ 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧
      p ∈ annularSector s ρ ρ o θ ∧
      ¬ (p 0 ∈ Set.Icc (s 0 + ρ * Real.cos (o + θ / 2)) (s 0 + ρ * Real.cos (o - θ / 2)) ∧
         p 1 ∈ Set.Icc (s 1 + ρ * Real.sin (o - θ / 2)) (s 1 + ρ * Real.sin (o + θ / 2))) := by
  refine ⟨0, 1, Real.pi / 2, Real.pi / 2, unitDir (Real.pi / 2),
    zero_lt_one, by positivity, by linarith [Real.pi_pos],
    unitDir_pi_div_two_mem_arc_not_coords_bounds.1, ?_⟩
  simpa using unitDir_pi_div_two_mem_arc_not_coords_bounds.2

/-- Left $x$-coordinate of the intersection of the horizontal line `y = h` with the circle of
radius `R_s` centered at `planarPoint x_s 0`. -/
noncomputable def outerArcInterLeft (x_s R_s h : ℝ) : ℝ :=
  x_s - R_s * Real.cos (Real.arcsin (h / R_s))

/-- Definitional unfolding of `EuclideanGeometry.outerArcInterLeft`. -/
theorem outerArcInterLeft_def (x_s R_s h : ℝ) :
    outerArcInterLeft x_s R_s h = x_s - R_s * Real.cos (Real.arcsin (h / R_s)) :=
  rfl

/-- Right $x$-coordinate of the intersection of the horizontal line `y = h` with the circle of
radius `R_s` centered at `planarPoint x_s 0`. -/
noncomputable def outerArcInterRight (x_s R_s h : ℝ) : ℝ :=
  x_s + R_s * Real.cos (Real.arcsin (h / R_s))

/-- Definitional unfolding of `EuclideanGeometry.outerArcInterRight`. -/
theorem outerArcInterRight_def (x_s R_s h : ℝ) :
    outerArcInterRight x_s R_s h = x_s + R_s * Real.cos (Real.arcsin (h / R_s)) :=
  rfl

/-- Polar representation of `planarPoint (outerArcInterRight x_s R_s h) h` relative to
`planarPoint x_s 0` when `0 < h ≤ R_s`. -/
theorem planarPoint_outerArcInterRight_eq_add_smul_unitDir (x_s : ℝ) {R_s h : ℝ}
    (hh : 0 < h) (hhR : h ≤ R_s) :
    planarPoint (outerArcInterRight x_s R_s h) h =
      planarPoint x_s 0 + R_s • unitDir (Real.arcsin (h / R_s)) := by
  have hR_pos : 0 < R_s := hh.trans_le hhR
  have hsin : Real.sin (Real.arcsin (h / R_s)) = h / R_s :=
    Real.sin_arcsin (by linarith [div_nonneg hh.le hR_pos.le]) ((div_le_one hR_pos).mpr hhR)
  apply planar_ext
  · rw [planarPoint_apply_zero, outerArcInterRight_def, PiLp.add_apply, planarPoint_apply_zero,
      PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero]
  · rw [planarPoint_apply_one, PiLp.add_apply, planarPoint_apply_one, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_one, hsin, zero_add, mul_div_cancel₀ _ hR_pos.ne']

/-- Polar representation of `planarPoint (outerArcInterLeft x_s R_s h) h` relative to
`planarPoint x_s 0` when `0 < h ≤ R_s`. -/
theorem planarPoint_outerArcInterLeft_eq_add_smul_unitDir (x_s : ℝ) {R_s h : ℝ}
    (hh : 0 < h) (hhR : h ≤ R_s) :
    planarPoint (outerArcInterLeft x_s R_s h) h =
      planarPoint x_s 0 + R_s • unitDir (Real.pi - Real.arcsin (h / R_s)) := by
  have hR_pos : 0 < R_s := hh.trans_le hhR
  have hsin : Real.sin (Real.arcsin (h / R_s)) = h / R_s :=
    Real.sin_arcsin (by linarith [div_nonneg hh.le hR_pos.le]) ((div_le_one hR_pos).mpr hhR)
  apply planar_ext
  · rw [planarPoint_apply_zero, outerArcInterLeft_def, PiLp.add_apply, planarPoint_apply_zero,
      PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, Real.cos_pi_sub]
    ring
  · rw [planarPoint_apply_one, PiLp.add_apply, planarPoint_apply_one, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_one, Real.sin_pi_sub, hsin, zero_add,
      mul_div_cancel₀ _ hR_pos.ne']

/-- Distance from `planarPoint (outerArcInterLeft x_s R_s h) h` to `planarPoint x_s 0` is `R_s`
when `0 < h ≤ R_s`. -/
theorem dist_planarPoint_outerArcInterLeft (x_s : ℝ) {R_s h : ℝ} (hh : 0 < h) (hhR : h ≤ R_s) :
    dist (planarPoint (outerArcInterLeft x_s R_s h) h) (planarPoint x_s 0) = R_s := by
  have hR_pos : 0 < R_s := hh.trans_le hhR
  rw [planarPoint_outerArcInterLeft_eq_add_smul_unitDir x_s hh hhR, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le, norm_unitDir, mul_one]

/-- Distance from `planarPoint (outerArcInterRight x_s R_s h) h` to `planarPoint x_s 0` is `R_s`
when `0 < h ≤ R_s`. -/
theorem dist_planarPoint_outerArcInterRight (x_s : ℝ) {R_s h : ℝ} (hh : 0 < h) (hhR : h ≤ R_s) :
    dist (planarPoint (outerArcInterRight x_s R_s h) h) (planarPoint x_s 0) = R_s := by
  have hR_pos : 0 < R_s := hh.trans_le hhR
  rw [planarPoint_outerArcInterRight_eq_add_smul_unitDir x_s hh hhR, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le, norm_unitDir, mul_one]

private lemma add_smul_unitDir_mem_annularSector_iff {s : EuclideanSpace ℝ (Fin 2)}
    {r R o θ φ : ℝ} (hR : 0 < R) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    (habs : |o - φ| ≤ Real.pi) :
    s + R • unitDir φ ∈ annularSector s r R o θ ↔ φ ∈ Set.Icc (o - θ / 2) (o + θ / 2) := by
  have habs_mem : |o - φ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg _, habs⟩
  have hhalf : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hdist : dist (s + R • unitDir φ) s = R := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      norm_unitDir, mul_one]
  rw [mem_annularSector_iff, hdist, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
    norm_unitDir, mul_one, inner_smul_right, inner_unitDir_unitDir,
    mul_le_mul_iff_right₀ hR, ← Real.cos_abs (o - φ),
    Real.strictAntiOn_cos.le_iff_ge hhalf habs_mem, abs_le]
  simp only [hrR, le_rfl, true_and, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Membership of `planarPoint (outerArcInterRight x_s R_s h) h` in `annularSector` when
`arcsin (h / R_s) ∈ [β_s - θ_s / 2, β_s + θ_s / 2]`. -/
theorem planarPoint_outerArcInterRight_mem_annularSector {x_s r_s R_s β_s θ_s h : ℝ}
    (hh : 0 < h) (hhR : h ≤ R_s) (hrR : r_s ≤ R_s) (hθ2 : θ_s ≤ 2 * Real.pi)
    (hα : Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (outerArcInterRight x_s R_s h) h ∈
      annularSector (planarPoint x_s 0) r_s R_s β_s θ_s := by
  rw [planarPoint_outerArcInterRight_eq_add_smul_unitDir x_s hh hhR]
  exact add_smul_unitDir_mem_annularSector hrR le_rfl (hh.trans_le hhR).le hθ2 hα

/-- Membership of `planarPoint (outerArcInterLeft x_s R_s h) h` in `annularSector` when
`π - arcsin (h / R_s) ∈ [β_s - θ_s / 2, β_s + θ_s / 2]`. -/
theorem planarPoint_outerArcInterLeft_mem_annularSector {x_s r_s R_s β_s θ_s h : ℝ}
    (hh : 0 < h) (hhR : h ≤ R_s) (hrR : r_s ≤ R_s) (hθ2 : θ_s ≤ 2 * Real.pi)
    (hα : Real.pi - Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (outerArcInterLeft x_s R_s h) h ∈
      annularSector (planarPoint x_s 0) r_s R_s β_s θ_s := by
  rw [planarPoint_outerArcInterLeft_eq_add_smul_unitDir x_s hh hhR]
  exact add_smul_unitDir_mem_annularSector hrR le_rfl (hh.trans_le hhR).le hθ2 hα

/-- Exact membership of both horizontal outer-arc intersection points in `annularSector` under
`arcsin (h / R_s), π - arcsin (h / R_s) ∈ [β_s - θ_s / 2, β_s + θ_s / 2]`, together with the
angle-span bound `π - 2 * arcsin (h / R_s) ≤ θ_s`. -/
theorem outerArcInter_mem_annularSector {x_s r_s R_s β_s θ_s h : ℝ}
    (hh : 0 < h) (hhR : h ≤ R_s) (hrR : r_s ≤ R_s) (hθ2 : θ_s ≤ 2 * Real.pi)
    (hα₁ : Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hα₂ : Real.pi - Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (outerArcInterLeft x_s R_s h) h ∈
        annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      planarPoint (outerArcInterRight x_s R_s h) h ∈
        annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      Real.pi - 2 * Real.arcsin (h / R_s) ≤ θ_s :=
  ⟨planarPoint_outerArcInterLeft_mem_annularSector hh hhR hrR hθ2 hα₂,
    planarPoint_outerArcInterRight_mem_annularSector hh hhR hrR hθ2 hα₁,
    by linarith [hα₁.1, hα₂.2]⟩

/-- Exact iff sector membership for `outerArcInterRight` when `β_s ∈ [0, π]`. -/
theorem planarPoint_outerArcInterRight_mem_annularSector_iff {x_s r_s R_s β_s θ_s h : ℝ}
    (hh : 0 < h) (hhR : h ≤ R_s) (hrR : r_s ≤ R_s) (hβ : β_s ∈ Set.Icc 0 Real.pi)
    (hθ0 : 0 ≤ θ_s) (hθ2 : θ_s ≤ 2 * Real.pi) :
    planarPoint (outerArcInterRight x_s R_s h) h ∈
        annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) := by
  have hR_pos : 0 < R_s := hh.trans_le hhR
  have hα_pos : 0 ≤ Real.arcsin (h / R_s) :=
    Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le)
  have hα_le : Real.arcsin (h / R_s) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  rw [planarPoint_outerArcInterRight_eq_add_smul_unitDir x_s hh hhR]
  exact add_smul_unitDir_mem_annularSector_iff hR_pos hrR hθ0 hθ2
    (abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)

/-- Exact iff sector membership for `outerArcInterLeft` when `β_s ∈ [0, π]`. -/
theorem planarPoint_outerArcInterLeft_mem_annularSector_iff {x_s r_s R_s β_s θ_s h : ℝ}
    (hh : 0 < h) (hhR : h ≤ R_s) (hrR : r_s ≤ R_s) (hβ : β_s ∈ Set.Icc 0 Real.pi)
    (hθ0 : 0 ≤ θ_s) (hθ2 : θ_s ≤ 2 * Real.pi) :
    planarPoint (outerArcInterLeft x_s R_s h) h ∈
        annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      Real.pi - Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) := by
  have hR_pos : 0 < R_s := hh.trans_le hhR
  have hα_pos : 0 ≤ Real.arcsin (h / R_s) :=
    Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le)
  have hα_le : Real.arcsin (h / R_s) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  rw [planarPoint_outerArcInterLeft_eq_add_smul_unitDir x_s hh hhR]
  exact add_smul_unitDir_mem_annularSector_iff hR_pos hrR hθ0 hθ2
    (abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)

/-- Any point on the horizontal line `y = h` at distance `R_s` from `planarPoint x_s 0` has
$x$-coordinate equal to either `outerArcInterLeft x_s R_s h` or `outerArcInterRight x_s R_s h`. -/
theorem eq_outerArcInterLeft_or_right_of_dist_eq {x_s R_s h : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hh : 0 < h) (hhR : h ≤ R_s)
    (hp1 : p 1 = h) (hdist : dist p (planarPoint x_s 0) = R_s) :
    p 0 = outerArcInterLeft x_s R_s h ∨ p 0 = outerArcInterRight x_s R_s h := by
  have hR_pos : 0 < R_s := hh.trans_le hhR
  have hsq : (p 0 - x_s) ^ 2 + h ^ 2 = R_s ^ 2 := by
    simpa [hp1, sub_zero] using (dist_sq_eq p (planarPoint x_s 0)).symm.trans
      (congrArg (· ^ 2) hdist)
  have hcos_sq : (R_s * Real.cos (Real.arcsin (h / R_s))) ^ 2 = R_s ^ 2 - h ^ 2 := by
    rw [mul_pow, Real.cos_arcsin, Real.sq_sqrt]
    · field_simp [hR_pos.ne']
    · rw [sub_nonneg, div_pow, div_le_one (sq_pos_of_pos hR_pos)]
      exact pow_le_pow_left₀ hh.le hhR 2
  have hdiff_sq : (p 0 - x_s) ^ 2 = (R_s * Real.cos (Real.arcsin (h / R_s))) ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with hpos | hneg
  · exact Or.inr (by rw [outerArcInterRight_def]; linarith)
  · exact Or.inl (by rw [outerArcInterLeft_def]; linarith)

/-- The $x$-coordinate `x_s + h / tan φ` where the ray from `planarPoint x_s 0` in direction
`unitDir φ` intersects the horizontal line `y = h`. -/
noncomputable def sidelineHorizInter (x_s h φ : ℝ) : ℝ :=
  x_s + h / Real.tan φ

/-- Definitional unfolding of `EuclideanGeometry.sidelineHorizInter`. -/
theorem sidelineHorizInter_def (x_s h φ : ℝ) :
    sidelineHorizInter x_s h φ = x_s + h / Real.tan φ :=
  rfl

/-- For `0 < φ < π`, the horizontal-line intersection point
`planarPoint (sidelineHorizInter x_s h φ) h` lies on the ray
`planarPoint x_s 0 + (h / Real.sin φ) • unitDir φ`. -/
theorem planarPoint_sidelineHorizInter_eq_add_smul_unitDir (x_s h : ℝ) {φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    planarPoint (sidelineHorizInter x_s h φ) h =
      planarPoint x_s 0 + (h / Real.sin φ) • unitDir φ := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  apply planar_ext
  · rw [planarPoint_apply_zero, sidelineHorizInter_def, PiLp.add_apply, planarPoint_apply_zero,
      PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, add_right_inj]
    by_cases hcos : Real.cos φ = 0
    · simp [Real.tan_eq_sin_div_cos, hcos]
    · rw [Real.tan_eq_sin_div_cos]
      field_simp [hsin_pos.ne', hcos]
  · rw [planarPoint_apply_one, PiLp.add_apply, planarPoint_apply_one, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_one, zero_add, div_mul_cancel₀ _ hsin_pos.ne']

/-- Distance from `planarPoint (sidelineHorizInter x_s h φ) h` to `planarPoint x_s 0` equals
`h / Real.sin φ` when `0 < h` and `0 < φ < π`. -/
theorem dist_planarPoint_sidelineHorizInter (x_s : ℝ) {h φ : ℝ}
    (hh : 0 < h) (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    dist (planarPoint (sidelineHorizInter x_s h φ) h) (planarPoint x_s 0) = h / Real.sin φ := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have ht_pos : 0 < h / Real.sin φ := div_pos hh hsin_pos
  rw [planarPoint_sidelineHorizInter_eq_add_smul_unitDir x_s h hφ0 hφπ, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_unitDir, mul_one]

/-- Radial-bounds characterization for `planarPoint (sidelineHorizInter x_s h φ) h` relative to
`[r_s, R_s]` when `0 < h` and `0 < φ < π`. -/
theorem dist_planarPoint_sidelineHorizInter_mem_Icc_iff (x_s r_s R_s : ℝ) {h φ : ℝ}
    (hh : 0 < h) (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    (r_s ≤ dist (planarPoint (sidelineHorizInter x_s h φ) h) (planarPoint x_s 0) ∧
        dist (planarPoint (sidelineHorizInter x_s h φ) h) (planarPoint x_s 0) ≤ R_s) ↔
      r_s * Real.sin φ ≤ h ∧ h ≤ R_s * Real.sin φ := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [dist_planarPoint_sidelineHorizInter x_s hh hφ0 hφπ, le_div_iff₀ hsin_pos,
    div_le_iff₀ hsin_pos]

/-- Exact sideline membership of `planarPoint (sidelineHorizInter x_s h φ) h` when `φ` equals
either boundary ray angle `β_s - θ_s / 2` or `β_s + θ_s / 2` in `(0, π)`. -/
theorem mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff
    {x_s r_s R_s β_s θ_s h φ : ℝ} (hh : 0 < h) (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (hray : φ = β_s - θ_s / 2 ∨ φ = β_s + θ_s / 2) :
    planarPoint (sidelineHorizInter x_s h φ) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin φ ≤ h ∧ h ≤ R_s * Real.sin φ := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have ht_pos : 0 < h / Real.sin φ := div_pos hh hsin_pos
  have heq := planarPoint_sidelineHorizInter_eq_add_smul_unitDir x_s h hφ0 hφπ
  have hdist := dist_planarPoint_sidelineHorizInter x_s hh hφ0 hφπ
  rw [mem_annularSectorSidelines_iff, hdist, le_div_iff₀ hsin_pos, div_le_iff₀ hsin_pos]
  have hang : ⟪unitDir β_s, planarPoint (sidelineHorizInter x_s h φ) h - planarPoint x_s 0⟫_ℝ =
      ‖planarPoint (sidelineHorizInter x_s h φ) h - planarPoint x_s 0‖ * Real.cos (θ_s / 2) := by
    rw [heq, add_sub_cancel_left, inner_smul_right, inner_unitDir_unitDir, norm_smul,
      Real.norm_of_nonneg ht_pos.le, norm_unitDir, mul_one]
    rcases hray with rfl | rfl
    · rw [show β_s - (β_s - θ_s / 2) = θ_s / 2 by ring]
    · rw [show β_s - (β_s + θ_s / 2) = -(θ_s / 2) by ring, Real.cos_neg]
  simp [hang]

end Boundaries

/-! ### Exact Lebesgue Area of Annular Sectors -/

section PolarArea

private lemma planeToComplexL2_symm_polarCoord_symm (p : ℝ × ℝ) :
    planeToComplexL2.symm (Complex.polarCoord.symm p) = p.1 • unitDir p.2 := by
  apply planar_ext
  · rw [planeToComplexL2_symm_apply_zero, Complex.polarCoord_symm_apply, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_zero, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [planeToComplexL2_symm_apply_one, Complex.polarCoord_symm_apply, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_one, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma mem_annularSector_zero_polar_iff {r R θ ρ φ : ℝ}
    (hρ : 0 < ρ) (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    ρ • unitDir φ ∈ annularSector 0 r R 0 θ ↔ ρ ∈ Set.Icc r R ∧ φ ∈ Set.Icc (-θ / 2) (θ / 2) := by
  have hdist : dist (ρ • unitDir φ) 0 = ρ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ.le, norm_unitDir, mul_one]
  rw [mem_annularSector_iff, hdist, sub_zero, norm_smul, Real.norm_of_nonneg hρ.le,
    norm_unitDir, mul_one, inner_smul_right, inner_unitDir_unitDir, zero_sub, Real.cos_neg,
    mul_le_mul_iff_right₀ hρ,
    cos_half_le_cos_iff_mem_Icc hθ0 hθ2 (Set.Ioo_subset_Ioc_self hφ)]
  exact and_assoc.symm

/-- Exact extended planar Lebesgue volume of an annular sector `annularSector s r R o θ`. -/
theorem volume_annularSector (s : EuclideanSpace ℝ (Fin 2)) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume (annularSector s r R o θ) = ENNReal.ofReal (θ / 2 * (R ^ 2 - r ^ 2)) := by
  have htrans : volume (annularSector s r R o θ) = volume (annularSector 0 r R o θ) := by
    rw [annularSector_eq_vadd_zero, measure_vadd]
  have hrot : volume (annularSector 0 r R o θ) = volume (annularSector 0 r R 0 θ) := by
    have hpre : planarRot o ⁻¹' annularSector 0 r R (0 + o) θ = annularSector 0 r R 0 θ := by
      simpa using planarRot_preimage_annularSector 0 r R 0 θ o
    rw [← show 0 + o = o from zero_add o, ← hpre,
      (planarRot o).measurePreserving.measure_preimage
        (measurableSet_annularSector _ _ _ _ _).nullMeasurableSet]
  rw [htrans, hrot]
  let A : Set (EuclideanSpace ℝ (Fin 2)) := annularSector 0 r R 0 θ
  let B : Set ℂ := planeToComplexL2.symm ⁻¹' A
  have hA_meas : MeasurableSet A := measurableSet_annularSector 0 r R 0 θ
  have hB_meas : MeasurableSet B := hA_meas.preimage planeToComplexL2.symm.continuous.measurable
  have hvolAB : volume A = volume B := by
    simpa [B] using
      (measurePreserving_planeToComplexL2_symm.measure_preimage hA_meas.nullMeasurableSet).symm
  rw [hvolAB, ← lintegral_indicator_one hB_meas, ← Complex.lintegral_comp_polarCoord_symm]
  let S₁ : Set ℝ := Set.Ioi 0 ∩ Set.Icc r R
  let S₂ : Set ℝ := Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-θ / 2) (θ / 2)
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioi.inter measurableSet_Icc
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Ioo.inter measurableSet_Icc
  let f₁ : ℝ → ENNReal := S₁.indicator fun ρ ↦ ENNReal.ofReal ρ
  let f₂ : ℝ → ENNReal := S₂.indicator fun _ ↦ 1
  have hf₁_meas : Measurable f₁ := ENNReal.measurable_ofReal.indicator hS₁_meas
  have hf₂_meas : Measurable f₂ := measurable_const.indicator hS₂_meas
  have htarget_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have hind_eq :
      polarCoord.target.indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • B.indicator (1 : ℂ → ENNReal)
            (Complex.polarCoord.symm p)) =
        fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 := by
    ext ⟨ρ, φ⟩
    by_cases hp : (ρ, φ) ∈ polarCoord.target
    · rw [Set.indicator_of_mem hp]
      rw [polarCoord_target, Set.mem_prod] at hp
      have hmemB : Complex.polarCoord.symm (ρ, φ) ∈ B ↔ ρ ∈ Set.Icc r R ∧
          φ ∈ Set.Icc (-θ / 2) (θ / 2) := by
        change planeToComplexL2.symm (Complex.polarCoord.symm (ρ, φ)) ∈ A ↔ _
        rw [planeToComplexL2_symm_polarCoord_symm]
        exact mem_annularSector_zero_polar_iff hp.1 hp.2 hθ0 hθ2
      by_cases hρ_mem : ρ ∈ Set.Icc r R <;> by_cases hφ_mem : φ ∈ Set.Icc (-θ / 2) (θ / 2)
      · have hB_true : Complex.polarCoord.symm (ρ, φ) ∈ B := hmemB.mpr ⟨hρ_mem, hφ_mem⟩
        have hS₁_true : ρ ∈ S₁ := ⟨hp.1, hρ_mem⟩
        have hS₂_true : φ ∈ S₂ := ⟨hp.2, hφ_mem⟩
        rw [Set.indicator_of_mem hB_true]
        simp [f₁, f₂, hS₁_true, hS₂_true]
      · have hB_false : Complex.polarCoord.symm (ρ, φ) ∉ B := fun h ↦ hφ_mem (hmemB.mp h).2
        have hS₂_false : φ ∉ S₂ := fun h ↦ hφ_mem h.2
        rw [Set.indicator_of_notMem hB_false]
        simp [f₁, f₂, hS₂_false]
      · have hB_false : Complex.polarCoord.symm (ρ, φ) ∉ B := fun h ↦ hρ_mem (hmemB.mp h).1
        have hS₁_false : ρ ∉ S₁ := fun h ↦ hρ_mem h.2
        rw [Set.indicator_of_notMem hB_false]
        simp [f₁, f₂, hS₁_false]
      · have hB_false : Complex.polarCoord.symm (ρ, φ) ∉ B := fun h ↦ hρ_mem (hmemB.mp h).1
        have hS₁_false : ρ ∉ S₁ := fun h ↦ hρ_mem h.2
        rw [Set.indicator_of_notMem hB_false]
        simp [f₁, f₂, hS₁_false]
    · rw [Set.indicator_of_notMem hp]
      rw [polarCoord_target, Set.mem_prod, not_and_or] at hp
      rcases hp with hρ_not | hφ_not
      · have hS₁_false : ρ ∉ S₁ := fun h ↦ hρ_not h.1
        simp [f₁, hS₁_false]
      · have hS₂_false : φ ∉ S₂ := fun h ↦ hφ_not h.1
        simp [f₂, hS₂_false]
  change (∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • B.indicator (1 : ℂ → ENNReal) (Complex.polarCoord.symm p)) = _
  rw [← lintegral_indicator htarget_meas, hind_eq]
  change (∫⁻ p : ℝ × ℝ, f₁ p.1 * f₂ p.2 ∂(volume.prod volume)) = _
  rw [lintegral_prod_mul hf₁_meas.aemeasurable hf₂_meas.aemeasurable]
  have hS₂_vol : ∫⁻ φ, f₂ φ = ENNReal.ofReal θ := by
    rw [show ∫⁻ φ, f₂ φ = volume S₂ from lintegral_indicator_one hS₂_meas]
    have hsub1 : Set.Ioo (-θ / 2) (θ / 2) ⊆ S₂ := fun φ hφ ↦
      ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ⟨hφ.1.le, hφ.2.le⟩⟩
    have hsub2 : S₂ ⊆ Set.Icc (-θ / 2) (θ / 2) := Set.inter_subset_right
    have hle1 : ENNReal.ofReal θ ≤ volume S₂ := by
      calc
        ENNReal.ofReal θ = ENNReal.ofReal (θ / 2 - (-θ / 2)) := by ring_nf
        _ = volume (Set.Ioo (-θ / 2) (θ / 2)) := Real.volume_Ioo.symm
        _ ≤ volume S₂ := measure_mono hsub1
    have hle2 : volume S₂ ≤ ENNReal.ofReal θ := by
      calc
        volume S₂ ≤ volume (Set.Icc (-θ / 2) (θ / 2)) := measure_mono hsub2
        _ = ENNReal.ofReal (θ / 2 - (-θ / 2)) := Real.volume_Icc
        _ = ENNReal.ofReal θ := by ring_nf
    exact le_antisymm hle2 hle1
  have hS₁_int : ∫⁻ ρ, f₁ ρ = ENNReal.ofReal ((R ^ 2 - r ^ 2) / 2) := by
    rw [show ∫⁻ ρ, f₁ ρ = ∫⁻ ρ in S₁, ENNReal.ofReal ρ from lintegral_indicator hS₁_meas _]
    have hsub1 : Set.Ioo r R ⊆ S₁ := fun ρ hρ ↦
      ⟨lt_of_le_of_lt hr hρ.1, ⟨hρ.1.le, hρ.2.le⟩⟩
    have hsub2 : S₁ ⊆ Set.Icc r R := Set.inter_subset_right
    have hle1 : ∫⁻ ρ in Set.Ioo r R, ENNReal.ofReal ρ ≤ ∫⁻ ρ in S₁, ENNReal.ofReal ρ :=
      lintegral_mono' (Measure.restrict_mono hsub1 le_rfl) le_rfl
    have hle2 : ∫⁻ ρ in S₁, ENNReal.ofReal ρ ≤ ∫⁻ ρ in Set.Icc r R, ENNReal.ofReal ρ :=
      lintegral_mono' (Measure.restrict_mono hsub2 le_rfl) le_rfl
    have heq_Ioo : ∫⁻ ρ in Set.Ioo r R, ENNReal.ofReal ρ =
        ∫⁻ ρ in Set.Icc r R, ENNReal.ofReal ρ := setLIntegral_congr Ioo_ae_eq_Icc
    have hS₁_eq : ∫⁻ ρ in S₁, ENNReal.ofReal ρ = ∫⁻ ρ in Set.Icc r R, ENNReal.ofReal ρ :=
      le_antisymm hle2 (heq_Ioo ▸ hle1)
    rw [hS₁_eq]
    have hnn : ∀ᵐ ρ ∂volume.restrict (Set.Icc r R), 0 ≤ ρ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun ρ hρ ↦ hr.trans hρ.1
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ ↦ x)
        continuous_id.integrableOn_Icc hnn,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrR,
      integral_id]
  rw [hS₁_int, hS₂_vol, ← ENNReal.ofReal_mul (by nlinarith [hr, hrR])]
  congr 1
  ring

/-- **Exact planar Lebesgue area of an annular sector**: for any `s : EuclideanSpace ℝ (Fin 2)` and
`0 ≤ r ≤ R`, `0 ≤ θ ≤ 2 * π`, `volume.real (annularSector s r R o θ) = θ / 2 * (R ^ 2 - r ^ 2)`. -/
theorem measureReal_annularSector (s : EuclideanSpace ℝ (Fin 2)) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume.real (annularSector s r R o θ) = θ / 2 * (R ^ 2 - r ^ 2) := by
  rw [measureReal_def, volume_annularSector s hr hrR hθ0 hθ2,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by nlinarith [hr, hrR]))]

/-- Disk-sector specialization (`r = 0`): `volume.real (annularSector s 0 R o θ) = θ / 2 * R ^ 2`
for `0 ≤ R` and `0 ≤ θ ≤ 2 * π`. -/
theorem measureReal_annularSector_zero (s : EuclideanSpace ℝ (Fin 2)) {R o θ : ℝ}
    (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume.real (annularSector s 0 R o θ) = θ / 2 * R ^ 2 := by
  simpa using measureReal_annularSector s le_rfl hR hθ0 hθ2

/-- At aperture `θ = 2 * π`, `annularSector s r R o (2 * π)` coincides with the full closed
annulus `{p | r ≤ dist p s ∧ dist p s ≤ R}`. -/
theorem annularSector_two_pi (s : EuclideanSpace ℝ (Fin 2)) (r R o : ℝ) :
    annularSector s r R o (2 * Real.pi) = {p | r ≤ dist p s ∧ dist p s ≤ R} := by
  ext p
  simp only [mem_annularSector_iff, Set.mem_ofPred_eq]
  have hcos : Real.cos (2 * Real.pi / 2) = -1 := by
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    rw [hcos, mul_neg_one]
    have hcs := abs_real_inner_le_norm (unitDir o) (p - s)
    rw [norm_unitDir, one_mul] at hcs
    linarith [(abs_le.mp hcs).1]

/-- Full-annulus area (`θ = 2 * π`):
`volume.real (annularSector s r R o (2 * π)) = π * (R ^ 2 - r ^ 2)` for `0 ≤ r ≤ R`. -/
theorem measureReal_annularSector_two_pi (s : EuclideanSpace ℝ (Fin 2)) {r R o : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) :
    volume.real (annularSector s r R o (2 * Real.pi)) = Real.pi * (R ^ 2 - r ^ 2) := by
  rw [measureReal_annularSector s hr hrR (by positivity) le_rfl]
  ring

/-- Set monotonicity of `annularSector` in the aperture `θ` on `[0, 2 * π]`. -/
theorem annularSector_mono_angle (s : EuclideanSpace ℝ (Fin 2)) (r R o : ℝ) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 2 * Real.pi) :
    annularSector s r R o θ₁ ⊆ annularSector s r R o θ₂ := by
  intro p hp
  rcases mem_annularSector_iff.mp hp with ⟨h1, h2, h3⟩
  have hcos : Real.cos (θ₂ / 2) ≤ Real.cos (θ₁ / 2) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  exact mem_annularSector_iff.mpr
    ⟨h1, h2, le_trans (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)) h3⟩

/-- Set monotonicity of `annularSector` in the outer radius `R`. -/
theorem annularSector_mono_outerRadius (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) : annularSector s r R₁ o θ ⊆ annularSector s r R₂ o θ := fun _ hp ↦
  ⟨hp.1, hp.2.1.trans hR, hp.2.2⟩

/-- Set antitoneness of `annularSector` in the inner radius `r`. -/
theorem annularSector_anti_innerRadius (s : EuclideanSpace ℝ (Fin 2)) (R o θ : ℝ) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : annularSector s r₂ R o θ ⊆ annularSector s r₁ R o θ := fun _ hp ↦
  ⟨hr.trans hp.1, hp.2.1, hp.2.2⟩

/-- Area monotonicity of `annularSector` in the aperture `θ` on `[0, 2 * π]`. -/
theorem measureReal_annularSector_mono_angle (s : EuclideanSpace ℝ (Fin 2)) {r R o θ₁ θ₂ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ₁ : 0 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 2 * Real.pi) :
    volume.real (annularSector s r R o θ₁) ≤ volume.real (annularSector s r R o θ₂) := by
  rw [measureReal_annularSector s hr hrR hθ₁ (hθ₁₂.trans hθ₂),
    measureReal_annularSector s hr hrR (hθ₁.trans hθ₁₂) hθ₂]
  exact mul_le_mul_of_nonneg_right (by linarith) (by nlinarith [hr, hrR])

/-- Area monotonicity of `annularSector` in the outer radius `R`. -/
theorem measureReal_annularSector_mono_outerRadius (s : EuclideanSpace ℝ (Fin 2))
    {r R₁ R₂ o θ : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ R₁) (hR : R₁ ≤ R₂)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume.real (annularSector s r R₁ o θ) ≤ volume.real (annularSector s r R₂ o θ) := by
  rw [measureReal_annularSector s hr hr₁ hθ0 hθ2,
    measureReal_annularSector s hr (hr₁.trans hR) hθ0 hθ2]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hr, hr₁, hR]) (by positivity)

/-- Area antitoneness of `annularSector` in the inner radius `r`. -/
theorem measureReal_annularSector_anti_innerRadius (s : EuclideanSpace ℝ (Fin 2))
    {r₁ r₂ R o θ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hr₂ : r₂ ≤ R)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume.real (annularSector s r₂ R o θ) ≤ volume.real (annularSector s r₁ R o θ) := by
  rw [measureReal_annularSector s (hr₁.trans hr) hr₂ hθ0 hθ2,
    measureReal_annularSector s hr₁ (hr.trans hr₂) hθ0 hθ2]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hr₁, hr, hr₂]) (by positivity)

/-- Concrete area witness: the quarter-annulus with `r = 1`, `R = 2`, and `θ = π / 2` has area
`3 * π / 4`. -/
theorem measureReal_annularSector_witness (s : EuclideanSpace ℝ (Fin 2)) (o : ℝ) :
    volume.real (annularSector s 1 2 o (Real.pi / 2)) = 3 * Real.pi / 4 := by
  rw [measureReal_annularSector s zero_le_one (by norm_num) (by positivity)
    (by linarith [Real.pi_pos])]
  ring

end PolarArea

end EuclideanGeometry
