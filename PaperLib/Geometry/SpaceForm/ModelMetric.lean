module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Sphere.Covering
public import TauCeti.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Constant-Curvature Space-Form Metric Models, Geodesic Convexity, and Isometries

Intrinsic constant-curvature metric models `SpaceForm.SphereSpace n c` ($\mathbb{S}^n(c)$, $c > 0$)
and `SpaceForm.HyperbolicSpace n c` ($\mathbb{H}^n(c)$, $c < 0$), their Hausdorff measure
identifications, geodesic convexity and convex bodies, and transitive isometries.

## Main declarations

* `SpaceForm.SphereSpace`, `SpaceForm.SphereSpace.scale`, `SpaceForm.SphereSpace.northPole`,
  `SpaceForm.SphereSpace.cos_sqrt_mul_dist`, `SpaceForm.SphereSpace.dist_le_pi_div_sqrt`,
  `SpaceForm.SphereSpace.toSphereHomeomorph`, `SpaceForm.SphereSpace.toScaledSphere`,
  `SpaceForm.euclideanHausdorffMeasure_sphereSpace_eq`.
* `SpaceForm.HyperbolicSpace`, `SpaceForm.HyperbolicSpace.scale`,
  `SpaceForm.HyperbolicSpace.origin`, `SpaceForm.HyperbolicSpace.toHyperboloid`,
  `SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist`,
  `SpaceForm.HyperbolicSpace.homeomorphEuclidean`,
  `SpaceForm.HyperbolicSpace.continuous_coe_toHyperboloid`,
  `SpaceForm.HyperbolicSpace.toUnitHyperbolic`,
  `SpaceForm.euclideanHausdorffMeasure_hyperbolicSpace_eq`.
* `SpaceForm.sphereGeodesicSegment`, `SpaceForm.IsSphereConvex`, `SpaceForm.IsSphereConvexBody`,
  `SpaceForm.sphereGnomonic`, `SpaceForm.isSphereConvex_iff_convex_gnomonic`,
  `SpaceForm.hyperbolicGeodesicSegment`, `SpaceForm.IsHyperbolicConvex`,
  `SpaceForm.isHyperbolicConvex_iff_convex_klein`, `SpaceForm.IsHyperbolicConvexBody`.
* `SpaceForm.SphereSpace.ofLinearIsometryEquiv`,
  `SpaceForm.SphereSpace.exists_isometry_to_northPole`,
  `SpaceForm.SphereSpace.isSphereConvex_ofLinearIsometryEquiv_image`,
  `SpaceForm.HyperbolicSpace.ofLorentz`, `SpaceForm.HyperbolicSpace.ofSpatialIsometry`,
  `SpaceForm.HyperbolicSpace.exists_isometry_to_origin`,
  `SpaceForm.HyperbolicSpace.isHyperbolicConvex_ofLorentz_image`.
* `SpaceForm.isSphereConvex_closedBall`, `SpaceForm.isSphereConvexBody_closedBall`,
  `SpaceForm.isHyperbolicConvex_closedBall`, `SpaceForm.isHyperbolicConvexBody_closedBall`,
  and non-vacuity witnesses on `SphereSpace 2 1` and `HyperbolicSpace 2 (-1)`.

## References

* Anastasios N. Zachos, *Isometric embedding of a weighted Fermat-Frechet multitree for
  isoperimetric deformations of the boundary of a simplex to a Frechet multisimplex in the
  $K$-Space*, arXiv:2209.09192 (2022) (source licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic.Hyperboloid
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### Constant-Curvature Spherical Model Space `SphereSpace n c` -/

/-- The constant-curvature spherical model space $\mathbb{S}^n(c)$ of dimension `n` and curvature
`c` (for `0 < c`), represented on the unit sphere in `EuclideanSpace ℝ (Fin (n + 1))` with the
intrinsic geodesic metric rescaled by `1 / √c`. -/
@[ext]
structure SphereSpace (n : ℕ) (c : ℝ) where
  /-- The underlying unit vector in `EuclideanSpace ℝ (Fin (n + 1))`. -/
  val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

namespace SphereSpace

variable {n : ℕ} {c : ℝ}

/-- Positive metric scaling factor `√c` for `0 < c` (totalized to `1` for `c ≤ 0`). -/
def scale (c : ℝ) : ℝ := if 0 < c then Real.sqrt c else 1

theorem scale_def (c : ℝ) : scale c = if 0 < c then Real.sqrt c else 1 := by rfl

@[simp, grind =] theorem scale_of_pos (hc : 0 < c) : scale c = Real.sqrt c := by
  simp [scale_def, hc]

/-- The spherical metric scaling factor `scale c` is strictly positive for all `c : ℝ`. -/
theorem scale_pos (c : ℝ) : 0 < scale c := by
  rw [scale_def]; split_ifs with h; exacts [Real.sqrt_pos.mpr h, zero_lt_one]

/-- The canonical north pole `(0, …, 0, 1)` of `SphereSpace n c`. -/
def northPole : SphereSpace n c := ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩⟩

theorem northPole_def :
    (northPole : SphereSpace n c) = ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩⟩ := by rfl

@[simp, grind =] theorem coe_val_northPole :
    ((northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1))) =
      EuclideanSpace.single (Fin.last n) 1 := by rfl

theorem norm_val (x : SphereSpace n c) :
    ‖(x.val : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := norm_eq_of_mem_sphere x.val

/-- The ambient unit vector of every point in `SphereSpace n c` is nonzero. -/
theorem val_ne_zero (x : SphereSpace n c) : (x.val : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
  fun h ↦ by have := x.norm_val; simp [h] at this

/-- Antipodal negation on `SphereSpace n c`. -/
instance instInvolutiveNeg (n : ℕ) (c : ℝ) : InvolutiveNeg (SphereSpace n c) where
  neg x := ⟨-x.val⟩; neg_neg x := SphereSpace.ext (neg_neg x.val)

@[simp, grind =] theorem coe_val_neg (x : SphereSpace n c) :
    ((-x).val : EuclideanSpace ℝ (Fin (n + 1))) =
      -(x.val : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

/-- Every `SphereSpace n c` is nontrivial. -/
instance instNontrivial (n : ℕ) (c : ℝ) : Nontrivial (SphereSpace n c) :=
  ⟨northPole, -northPole, fun h ↦ by
    have := congrArg (fun p : SphereSpace n c ↦
      (p.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) h; simp at this; linarith⟩

private lemma inner_val_mem_Icc (x y : SphereSpace n c) :
    ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), (y.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ ∈
      Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le]
  simpa only [x.norm_val, y.norm_val, mul_one] using
    abs_real_inner_le_norm (x.val : EuclideanSpace ℝ (Fin (n + 1)))
      (y.val : EuclideanSpace ℝ (Fin (n + 1)))

private lemma arccos_inner_eq_angle (x y : SphereSpace n c) :
    Real.arccos ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
        (y.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ =
      InnerProductGeometry.angle (x.val : EuclideanSpace ℝ (Fin (n + 1)))
        (y.val : EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [InnerProductGeometry.angle, x.norm_val, y.norm_val, mul_one, div_one]

/-- The intrinsic geodesic `MetricSpace` structure on `SphereSpace n c`. -/
instance instMetricSpace (n : ℕ) (c : ℝ) : MetricSpace (SphereSpace n c) where
  dist x y := Real.arccos ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      (y.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ / scale c
  dist_self x := by rw [real_inner_self_eq_norm_sq, x.norm_val, one_pow, Real.arccos_one, zero_div]
  dist_comm x y := by rw [real_inner_comm]
  dist_triangle x y z := by
    rw [arccos_inner_eq_angle, arccos_inner_eq_angle, arccos_inner_eq_angle, ← add_div]
    exact div_le_div_of_nonneg_right
      (InnerProductGeometry.angle_le_angle_add_angle _ _ _) (scale_pos c).le
  eq_of_dist_eq_zero {x y} h := by
    have hcos := congrArg Real.cos ((div_eq_zero_iff.mp h).resolve_right (scale_pos c).ne')
    rw [Real.cos_arccos (inner_val_mem_Icc x y).1 (inner_val_mem_Icc x y).2, Real.cos_zero] at hcos
    exact SphereSpace.ext (Subtype.ext
      ((inner_eq_one_iff_of_norm_eq_one x.norm_val y.norm_val).1 hcos))

theorem dist_eq (x y : SphereSpace n c) :
    dist x y = Real.arccos ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      (y.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ / scale c := by rfl

/-- For `0 < c`, the spherical distance is `arccos ⟪x, y⟫ / √c`. -/
theorem dist_eq_of_pos (hc : 0 < c) (x y : SphereSpace n c) :
    dist x y = Real.arccos ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      (y.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ / Real.sqrt c := by rw [dist_eq, scale_of_pos hc]

/-- For `0 < c`, `cos (√c * dist x y) = ⟪x, y⟫`. -/
@[simp, grind =] theorem cos_sqrt_mul_dist (hc : 0 < c) (x y : SphereSpace n c) :
    Real.cos (Real.sqrt c * dist x y) =
      ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), (y.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
  rw [dist_eq_of_pos hc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hc).ne',
    Real.cos_arccos (inner_val_mem_Icc x y).1 (inner_val_mem_Icc x y).2]

/-- For `0 < c`, the spherical distance between any two points is at most `π / √c`. -/
theorem dist_le_pi_div_sqrt (hc : 0 < c) (x y : SphereSpace n c) :
    dist x y ≤ Real.pi / Real.sqrt c := by
  rw [dist_eq_of_pos hc]
  exact div_le_div_of_nonneg_right (Real.arccos_le_pi _) (Real.sqrt_pos.mpr hc).le

/-- Chordal norm on `SphereSpace n c`: `‖x - y‖ = 2 * sin (scale c * dist x y / 2)`. -/
theorem norm_sub_val_eq_two_mul_sin (x y : SphereSpace n c) :
    ‖(x.val : EuclideanSpace ℝ (Fin (n + 1))) - (y.val : EuclideanSpace ℝ (Fin (n + 1)))‖ =
      2 * Real.sin (scale c * dist x y / 2) := by
  rw [dist_eq, arccos_inner_eq_angle, mul_div_cancel₀ _ (scale_pos c).ne']
  exact InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle x.norm_val y.norm_val

/-- The canonical homeomorphism between `SphereSpace n c` and the Euclidean unit sphere. -/
def toSphereHomeomorph (n : ℕ) (c : ℝ) :
    SphereSpace n c ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun := SphereSpace.val; invFun := SphereSpace.mk; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨scale c, (scale_pos c).le⟩) fun x y ↦ by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hθ : scale c * dist x y = InnerProductGeometry.angle
          (x.val : EuclideanSpace ℝ (Fin (n + 1))) (y.val : EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [dist_eq, arccos_inner_eq_angle, mul_div_cancel₀ _ (scale_pos c).ne']
      exact (InnerProductGeometry.norm_sub_le_angle x.norm_val y.norm_val).trans_eq
        hθ.symm).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul
      (K := ⟨Real.pi / (2 * scale c), by positivity [Real.pi_pos, scale_pos c]⟩) fun x y ↦ by
      change dist (⟨x⟩ : SphereSpace n c) ⟨y⟩ ≤ Real.pi / (2 * scale c) * dist x y
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_val_eq_two_mul_sin (⟨x⟩ : SphereSpace n c) ⟨y⟩]
      have hs := scale_pos c; have hpi := Real.pi_pos
      have hθ : scale c * dist (⟨x⟩ : SphereSpace n c) ⟨y⟩ =
          InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin (n + 1))) y := by
        rw [dist_eq, arccos_inner_eq_angle, mul_div_cancel₀ _ hs.ne']
      have hj := Real.mul_le_sin (div_nonneg (mul_nonneg hs.le dist_nonneg) zero_le_two)
        (hθ ▸ div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_pi _ _) zero_le_two)
      calc dist (⟨x⟩ : SphereSpace n c) ⟨y⟩
          = Real.pi / (2 * scale c) *
              (2 * (2 / Real.pi * (scale c * dist (⟨x⟩ : SphereSpace n c) ⟨y⟩ / 2))) := by
            field_simp [hpi.ne', hs.ne']
        _ ≤ Real.pi / (2 * scale c) *
              (2 * Real.sin (scale c * dist (⟨x⟩ : SphereSpace n c) ⟨y⟩ / 2)) := by
            gcongr).continuous

@[simp, grind =] theorem toSphereHomeomorph_apply (x : SphereSpace n c) :
    toSphereHomeomorph n c x = x.val := by rfl

@[simp, grind =] theorem toSphereHomeomorph_symm_apply
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (toSphereHomeomorph n c).symm u = ⟨u⟩ := by rfl

/-- `SphereSpace n c` is compact. -/
instance instCompactSpace (n : ℕ) (c : ℝ) : CompactSpace (SphereSpace n c) :=
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  (toSphereHomeomorph n c).symm.compactSpace

/-- `SphereSpace n c` has a second-countable topology. -/
instance instSecondCountableTopology (n : ℕ) (c : ℝ) :
    SecondCountableTopology (SphereSpace n c) :=
  (toSphereHomeomorph n c).isInducing.secondCountableTopology

/-- Borel measurable space on `SphereSpace n c`. -/
instance instMeasurableSpace (n : ℕ) (c : ℝ) : MeasurableSpace (SphereSpace n c) :=
  borel (SphereSpace n c)

/-- `SphereSpace n c` is a Borel space. -/
instance instBorelSpace (n : ℕ) (c : ℝ) : BorelSpace (SphereSpace n c) := ⟨rfl⟩

private lemma sqrt_smul_mem_unitSphere (hc : 0 < c)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / Real.sqrt c)) :
    Real.sqrt c • (u : EuclideanSpace ℝ (Fin (n + 1))) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (Real.sqrt_pos.mpr hc).le,
    mem_sphere_zero_iff_norm.mp u.property, mul_one_div_cancel (Real.sqrt_pos.mpr hc).ne']

/-- Canonical embedding `x ↦ (1 / √c) • x` of `SphereSpace n c` onto `sphere 0 (1 / √c)`. -/
def toScaledSphere (hc : 0 < c) :
    SphereSpace n c ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / Real.sqrt c) where
  toFun x := ⟨(1 / Real.sqrt c) • (x.val : EuclideanSpace ℝ (Fin (n + 1))), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity), x.norm_val,
      mul_one]⟩
  invFun u := ⟨⟨Real.sqrt c • (u : EuclideanSpace ℝ (Fin (n + 1))), sqrt_smul_mem_unitSphere hc u⟩⟩
  left_inv x := SphereSpace.ext <| Subtype.ext <| by
    simp [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne']
  right_inv u := Subtype.ext <| by simp [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne']
  continuous_toFun := by
    have hval : Continuous (fun x : SphereSpace n c ↦ (x.val : EuclideanSpace ℝ (Fin (n + 1)))) :=
      by simpa only [comp_def, toSphereHomeomorph_apply] using
        continuous_subtypeVal.comp (toSphereHomeomorph n c).continuous
    exact ((continuous_const_smul (1 / Real.sqrt c)).comp hval).subtype_mk _
  continuous_invFun := by
    simpa only [comp_def, toSphereHomeomorph_symm_apply] using
      (toSphereHomeomorph n c).symm.continuous.comp
        (((continuous_const_smul (Real.sqrt c)).comp continuous_subtypeVal).subtype_mk
          (sqrt_smul_mem_unitSphere hc))

@[simp, grind =] theorem coe_toScaledSphere_apply (hc : 0 < c) (x : SphereSpace n c) :
    (toScaledSphere hc x : EuclideanSpace ℝ (Fin (n + 1))) =
      (1 / Real.sqrt c) • (x.val : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

@[simp, grind =] theorem coe_val_toScaledSphere_symm_apply (hc : 0 < c)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / Real.sqrt c)) :
    (((toScaledSphere hc).symm u).val : EuclideanSpace ℝ (Fin (n + 1))) =
      Real.sqrt c • (u : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

private lemma dist_toScaledSphere_bounds (hc : 0 < c) (x y : SphereSpace n c) :
    dist (toScaledSphere hc x) (toScaledSphere hc y) =
      (2 / Real.sqrt c) * Real.sin (Real.sqrt c * dist x y / 2) := by
  rw [Subtype.dist_eq, dist_eq_norm, coe_toScaledSphere_apply, coe_toScaledSphere_apply,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_sub_val_eq_two_mul_sin, scale_of_pos hc]; ring

private lemma cos_mul_le_sin {a t : ℝ} (ht0 : 0 ≤ t) (hta : t ≤ a) (ha : a ≤ Real.pi / 2) :
    Real.cos a * t ≤ Real.sin t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos ht_pos
      Real.continuous_sin.continuousOn (fun u _ ↦ Real.hasDerivAt_sin u)
    rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hd
    nlinarith [Real.strictAntiOn_cos.antitoneOn
      ⟨hξ.1.le, (hξ.2.le.trans hta).trans (by linarith [Real.pi_pos])⟩
      ⟨ht0.trans hta, by linarith [Real.pi_pos]⟩ (hξ.2.le.trans hta)]

end SphereSpace

/-- **Exact Hausdorff measure equality on `SphereSpace n c`**: for `0 < c` and every `k : ℕ`,
`μHE[k]` on `SphereSpace n c` equals the pullback of `μHE[k]` on `sphere 0 (1 / √c)` under
`SphereSpace.toScaledSphere hc`. -/
theorem euclideanHausdorffMeasure_sphereSpace_eq {n : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    (s : Set (SphereSpace n c)) :
    μHE[k] (SphereSpace.toScaledSphere hc '' s) = μHE[k] s := by
  set f := SphereSpace.toScaledSphere (n := n) hc; have hs := Real.sqrt_pos.mpr hc
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def,
    smul_apply, smul_apply]; congr 1; refine le_antisymm ?_ ?_
  · refine ((LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).hausdorffMeasure_image_le
        (Nat.cast_nonneg k) s).trans_eq (by simp)
    have hd : 0 ≤ dist x y := dist_nonneg
    rw [NNReal.coe_one, one_mul, SphereSpace.dist_toScaledSphere_bounds hc]
    exact (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by positivity)).trans_eq
      (by field_simp [hs.ne'])
  · by_cases htop : μH[(k : ℝ)] (f '' s) = ∞
    · simp [htop]
    have hbound : ∀ δ ∈ Ioo (0 : ℝ) (Real.pi / Real.sqrt c), μH[(k : ℝ)] s ≤
        (ENNReal.ofReal (Real.cos (δ * Real.sqrt c / 2))⁻¹) ^ k * μH[(k : ℝ)] (f '' s) := by
      intro δ hδ
      have hδpi : δ * Real.sqrt c < Real.pi := (lt_div_iff₀ hs).mp hδ.2
      have hcos_pos : 0 < Real.cos (δ * Real.sqrt c / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos hδ.1 hs], by linarith⟩
      obtain ⟨F, hFcov⟩ := isCompact_univ.elim_nhds_subcover
        (fun x : SphereSpace n c ↦ Metric.ball x (δ / 2))
        (fun x _ ↦ Metric.ball_mem_nhds x (half_pos hδ.1))
      classical
      let B : ℕ → Set (SphereSpace n c) := fun i ↦
        if hi : i < F.card then Metric.ball (F.equivFin.symm ⟨i, hi⟩ : SphereSpace n c) (δ / 2)
        else ∅
      have hBmeas : ∀ i, MeasurableSet (B i) := fun i ↦ by
        dsimp only [B]; split_ifs; exacts [measurableSet_ball, MeasurableSet.empty]
      let U := disjointed B; let K : NNReal := ⟨(Real.cos (δ * Real.sqrt c / 2))⁻¹, by positivity⟩
      have hUcov : s ⊆ ⋃ i ∈ Finset.range F.card, s ∩ U i := fun x hx ↦ by
        rcases mem_iUnion₂.mp (hFcov.2 (mem_univ x)) with ⟨p, hp, hxp⟩
        have hmem : x ∈ ⋃ i, U i := by
          rw [iUnion_disjointed]; refine mem_iUnion.mpr ⟨(F.equivFin ⟨p, hp⟩).val, ?_⟩
          dsimp only [B]; rw [dite_eq_left (F.equivFin ⟨p, hp⟩).isLt]; simpa using hxp
        rcases mem_iUnion.mp hmem with ⟨i, hxi⟩
        refine mem_biUnion (Finset.mem_range.mpr (by_contra fun h ↦ ?_)) ⟨hx, hxi⟩
        have hsub := disjointed_subset B i hxi; dsimp only [B] at hsub
        rwa [dite_eq_right h] at hsub
      have hK_lip : ∀ i, LipschitzOnWith K f.symm (f '' (s ∩ U i)) := by
        rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [f.symm_apply_apply, f.symm_apply_apply, edist_dist, edist_dist]
        have hxy : dist x y ≤ δ := by
          have hxB := disjointed_subset B i hx.2; have hyB := disjointed_subset B i hy.2
          dsimp only [B] at hxB hyB; split_ifs at hxB hyB with hi
          · exact ((dist_triangle_right x y (F.equivFin.symm ⟨i, hi⟩)).trans_lt
              (add_lt_add (mem_ball.mp hxB) (mem_ball.mp hyB))).le.trans_eq (add_halves δ)
          · exact False.elim hxB
        have hdiv : dist x y ≤ (K : ℝ) * dist (f x) (f y) := by
          change dist x y ≤ (Real.cos (δ * Real.sqrt c / 2))⁻¹ * dist (f x) (f y)
          rw [inv_mul_eq_div, le_div_iff₀ hcos_pos, mul_comm,
            SphereSpace.dist_toScaledSphere_bounds hc]
          have hd : 0 ≤ dist x y := dist_nonneg
          have hsin := SphereSpace.cos_mul_le_sin (a := δ * Real.sqrt c / 2)
            (t := Real.sqrt c * dist x y / 2) (by positivity) (by nlinarith) (by linarith)
          exact (show Real.cos (δ * Real.sqrt c / 2) * dist x y = 2 / Real.sqrt c *
            (Real.cos (δ * Real.sqrt c / 2) * (Real.sqrt c * dist x y / 2)) by
              field_simp [hs.ne']).trans_le (by gcongr)
        exact (ENNReal.ofReal_le_ofReal hdiv).trans_eq
          (by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal])
      have hsum_f : ∑ i ∈ Finset.range F.card, μH[(k : ℝ)] (f '' (s ∩ U i)) ≤
          μH[(k : ℝ)] (f '' s) := by
        have hmeas : ∀ i, MeasurableSet (f '' U i) := fun i ↦
          f.toMeasurableEquiv.measurableSet_image.mpr (MeasurableSet.disjointed hBmeas i)
        have hrew : ∀ i, μH[(k : ℝ)] (f '' (s ∩ U i)) =
            ((μH[(k : ℝ)]).restrict (f '' s)) (f '' U i) := fun i ↦ by
          rw [Measure.restrict_apply (hmeas i), inter_comm, Set.image_inter f.injective]
        simp_rw [hrew]
        rw [← measure_biUnion_finset (fun i _ j _ hij ↦
          Set.disjoint_image_of_injective f.injective (disjoint_disjointed B hij))
          (fun i _ ↦ hmeas i)]
        exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)
      calc μH[(k : ℝ)] s
          ≤ ∑ i ∈ Finset.range F.card, μH[(k : ℝ)] (s ∩ U i) :=
            (measure_mono hUcov).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ i ∈ Finset.range F.card, (K : ℝ≥0∞) ^ k * μH[(k : ℝ)] (f '' (s ∩ U i)) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hstep := (hK_lip i).hausdorffMeasure_image_le (Nat.cast_nonneg k)
              have himg : f.symm '' (f '' (s ∩ U i)) = s ∩ U i := by ext x; simp
              rwa [himg, ENNReal.rpow_natCast] at hstep
        _ = (K : ℝ≥0∞) ^ k * ∑ i ∈ Finset.range F.card, μH[(k : ℝ)] (f '' (s ∩ U i)) := by
            rw [Finset.mul_sum]
        _ ≤ (K : ℝ≥0∞) ^ k * μH[(k : ℝ)] (f '' s) := mul_le_mul_right hsum_f _
        _ = (ENNReal.ofReal (Real.cos (δ * Real.sqrt c / 2))⁻¹) ^ k * μH[(k : ℝ)] (f '' s) := by
            rw [← ENNReal.ofReal_coe_nnreal]; rfl
    have htend : Tendsto (fun δ : ℝ ↦
        (ENNReal.ofReal (Real.cos (δ * Real.sqrt c / 2))⁻¹) ^ k * μH[(k : ℝ)] (f '' s))
        (𝓝[>] 0) (𝓝 (μH[(k : ℝ)] (f '' s))) := by
      have hc0 : Tendsto (fun δ : ℝ ↦ Real.cos (δ * Real.sqrt c / 2)) (𝓝[>] 0) (𝓝 1) := by
        simpa [comp_def] using
          ((Real.continuous_cos.comp
            ((continuous_id.mul continuous_const).div_const 2)).tendsto 0).mono_left
            nhdsWithin_le_nhds
      have henn : Tendsto (fun δ : ℝ ↦
          (ENNReal.ofReal (Real.cos (δ * Real.sqrt c / 2))⁻¹) ^ k) (𝓝[>] 0) (𝓝 1) := by
        simpa [comp_def] using ((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal
          |>.tendsto 1).comp (by simpa using hc0.inv₀ one_ne_zero)
      simpa using ENNReal.Tendsto.mul_const henn (Or.inr htop)
    exact ge_of_tendsto htend
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (div_pos Real.pi_pos hs)) hbound)

/-! ### Constant-Curvature Hyperbolic Model Space `HyperbolicSpace n c` -/

/-- The constant-curvature hyperbolic model space $\mathbb{H}^n(c)$ of dimension `n` and
curvature `c` (for `c < 0`), represented on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  (EuclideanSpace ℝ (Fin n))`
with intrinsic geodesic metric rescaled by `1 / √(-c)`. -/
@[ext]
structure HyperbolicSpace (n : ℕ) (c : ℝ) where
  /-- The underlying point of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace`. -/
  val : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin n))

namespace HyperbolicSpace

variable {n : ℕ} {c : ℝ}

/-- Positive metric scaling factor `√(-c)` for `c < 0` (totalized to `1` for `0 ≤ c`). -/
def scale (c : ℝ) : ℝ := if c < 0 then Real.sqrt (-c) else 1

theorem scale_def (c : ℝ) : scale c = if c < 0 then Real.sqrt (-c) else 1 := by rfl

@[simp, grind =] theorem scale_of_neg (hc : c < 0) : scale c = Real.sqrt (-c) := by
  simp [scale_def, hc]

/-- The hyperbolic metric scaling factor `scale c` is strictly positive for all `c : ℝ`. -/
theorem scale_pos (c : ℝ) : 0 < scale c := by
  rw [scale_def]; split_ifs with h; exacts [Real.sqrt_pos.mpr (neg_pos.mpr h), zero_lt_one]

/-- The canonical origin `(1, 0)` of `HyperbolicSpace n c`. -/
def origin : HyperbolicSpace n c := ⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin⟩

theorem origin_def : (origin : HyperbolicSpace n c) =
  ⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin⟩ := by rfl

/-- Underlying point on `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))`. -/
def toHyperboloid (p : HyperbolicSpace n c) :
    TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) := p.val.toHyperboloid

theorem toHyperboloid_def (p : HyperbolicSpace n c) :
    p.toHyperboloid = p.val.toHyperboloid := by rfl

@[simp, grind =] theorem coe_toHyperboloid_origin :
    ((origin : HyperbolicSpace n c).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) = (1, 0) :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin

/-- Every positive-dimensional `HyperbolicSpace n c` is nontrivial. -/
instance instNontrivial (n : ℕ) (c : ℝ) [NeZero n] : Nontrivial (HyperbolicSpace n c) :=
  let ⟨p, q, hpq⟩ := (inferInstance :
    Nontrivial (PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin n))))
  ⟨⟨p⟩, ⟨q⟩, fun h ↦ hpq (congrArg HyperbolicSpace.val h)⟩

/-- The intrinsic geodesic `MetricSpace` structure on `HyperbolicSpace n c`. -/
instance instMetricSpace (n : ℕ) (c : ℝ) : MetricSpace (HyperbolicSpace n c) where
  dist p q := dist p.val q.val / scale c
  dist_self p := by simp
  dist_comm p q := by rw [dist_comm]
  dist_triangle p q r := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle p.val q.val r.val) (scale_pos c).le
  eq_of_dist_eq_zero {p q} h := HyperbolicSpace.ext
    (eq_of_dist_eq_zero ((div_eq_zero_iff.mp h).resolve_right (scale_pos c).ne'))

theorem dist_eq (p q : HyperbolicSpace n c) : dist p q = dist p.val q.val / scale c := by rfl

/-- For `c < 0`, `dist p q = dist p.val q.val / √(-c)`. -/
theorem dist_eq_of_neg (hc : c < 0) (p q : HyperbolicSpace n c) :
    dist p q = dist p.val q.val / Real.sqrt (-c) := by rw [dist_eq, scale_of_neg hc]

/-- For `c < 0`, `cosh (√(-c) * dist p q) = -lorentzForm p q`. -/
@[simp, grind =] theorem cosh_sqrt_neg_mul_dist (hc : c < 0) (p q : HyperbolicSpace n c) :
    Real.cosh (Real.sqrt (-c) * dist p q) =
      -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) q.toHyperboloid := by
  rw [dist_eq_of_neg hc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (neg_pos.mpr hc)).ne',
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist, toHyperboloid_def, toHyperboloid_def]

private lemma hyperboloid_chord_eq (p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  (EuclideanSpace ℝ (Fin n))) :
    ‖(p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 -
        (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2‖ ^ 2 =
      ((p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 -
        (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1) ^ 2 +
        2 * (Real.cosh (dist p q) - 1) := by
  have hcosh := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist p q
  rw [TauCeti.lorentzForm_apply] at hcosh; rw [norm_sub_sq_real]; linarith [p.time_sq, q.time_sq]

/-- Global homeomorphism `HyperbolicSpace n c ≃ₜ EuclideanSpace ℝ (Fin n)` via spatial
projection `(t, x) ↦ x`. -/
def homeomorphEuclidean (n : ℕ) (c : ℝ) :
    HyperbolicSpace n c ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun p := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2
  invFun x := ⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
    (TauCeti.Hyperboloid.parametrization x)⟩
  left_inv p := HyperbolicSpace.ext <| PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
    simpa [toHyperboloid_def] using
      congrArg Subtype.val (TauCeti.Hyperboloid.parametrization.apply_symm_apply p.toHyperboloid)
  right_inv x := by simp [toHyperboloid_def]
  continuous_toFun := by
    rw [Metric.continuous_iff]; intro p ε hε
    have hlip : Continuous (fun q : HyperbolicSpace n c ↦
        dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q.val) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨scale c, (scale_pos c).le⟩) fun q₁ q₂ ↦ by
        change |dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q₁.val -
          dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q₂.val| ≤ scale c * dist q₁ q₂
        rw [dist_eq, mul_div_cancel₀ _ (scale_pos c).ne',
          dist_comm PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q₁.val,
          dist_comm PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q₂.val]
        exact abs_dist_sub_le q₁.val q₂.val
          PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin).continuous
    have hcont : Continuous (fun q : HyperbolicSpace n c ↦
        (Real.cosh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q.val) -
          Real.cosh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin p.val)) ^ 2 +
        2 * (Real.cosh (scale c * dist q p) - 1)) := by fun_prop
    have htend : Tendsto (fun q : HyperbolicSpace n c ↦
        (Real.cosh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin q.val) -
          Real.cosh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin p.val)) ^ 2 +
        2 * (Real.cosh (scale c * dist q p) - 1)) (𝓝 p) (𝓝 0) := by
      simpa using hcont.tendsto p
    rcases Metric.tendsto_nhds_nhds.mp htend (ε ^ 2) (sq_pos_of_pos hε) with ⟨δ, hδ, hspec⟩
    refine ⟨δ, hδ, fun q hqp ↦ ?_⟩
    have hlt := hspec hqp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      nlinarith [sq_nonneg (Real.cosh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin
        q.val) -
        Real.cosh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin p.val)),
        Real.one_le_cosh (scale c * dist q p)])] at hlt
    rw [dist_eq_norm]; refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
    have hch := hyperboloid_chord_eq q.val p.val
    rw [← PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist_origin_left,
      ← PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist_origin_left,
      show dist q.val p.val = scale c * dist q p by
        rw [dist_eq, mul_div_cancel₀ _ (scale_pos c).ne']] at hch
    exact hch.le.trans_lt hlt
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨(scale c)⁻¹, (inv_pos.mpr (scale_pos c)).le⟩) fun x y ↦ by
      change dist _ _ ≤ (scale c)⁻¹ * dist x y; rw [dist_eq, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (scale_pos c)).le
      set p := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
        (TauCeti.Hyperboloid.parametrization x)
      set q := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
        (TauCeti.Hyperboloid.parametrization y)
      have hch := hyperboloid_chord_eq p q
      have hs_ge : dist p q / 2 ≤ Real.sinh (dist p q / 2) := by
        rcases eq_or_lt_of_le (div_nonneg dist_nonneg zero_le_two : 0 ≤ dist p q / 2) with h0 | hp
        · rw [← h0, Real.sinh_zero]
        · obtain ⟨ξ, _, hd⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hp
            Real.continuous_sinh.continuousOn (fun u _ ↦ Real.hasDerivAt_sinh u)
          rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hp.ne'] at hd
          nlinarith [Real.one_le_cosh ξ]
      have h2 : dist p q ^ 2 / 2 ≤ Real.cosh (dist p q) - 1 := by
        have h2c := Real.cosh_two_mul (dist p q / 2)
        rw [mul_div_cancel₀ _ two_ne_zero] at h2c
        nlinarith [Real.cosh_sq_sub_sinh_sq (dist p q / 2),
          pow_le_pow_left₀ (div_nonneg dist_nonneg zero_le_two) hs_ge 2]
      rw [show (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 = x by simp [p],
        show (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 = y by simp [q]] at hch
      rw [dist_eq_norm]; exact (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mp
        (by nlinarith [sq_nonneg ((p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 -
          (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1)])).continuous

@[simp, grind =] theorem homeomorphEuclidean_apply (p : HyperbolicSpace n c) :
    homeomorphEuclidean n c p = (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 := by rfl

@[simp, grind =] theorem coe_homeomorphEuclidean_symm_apply (x : EuclideanSpace ℝ (Fin n)) :
    (((homeomorphEuclidean n c).symm x).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 + ‖x‖ ^ 2), x) := by simp [homeomorphEuclidean, toHyperboloid_def]

/-- The ambient Minkowski embedding `HyperbolicSpace n c → ℝ × EuclideanSpace ℝ (Fin n)` is
continuous. -/
theorem continuous_coe_toHyperboloid (n : ℕ) (c : ℝ) :
    Continuous (fun p : HyperbolicSpace n c ↦
      (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))) := by
  have h1 : (fun p : HyperbolicSpace n c ↦ (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))) =
      fun p ↦ (Real.sqrt (1 + ‖homeomorphEuclidean n c p‖ ^ 2), homeomorphEuclidean n c p) := by
    ext p; · rw [homeomorphEuclidean_apply, toHyperboloid_def, ← p.val.time_sq,
      Real.sqrt_sq p.val.time_pos.le]
    · rfl
  rw [h1]; fun_prop

/-- `HyperbolicSpace n c` is a proper metric space. -/
instance instProperSpace (n : ℕ) (c : ℝ) : ProperSpace (HyperbolicSpace n c) where
  isCompact_closedBall p r := by
    let R := Real.cosh (dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin p.val + max r 0
      * scale c)
    have hsub : homeomorphEuclidean n c '' Metric.closedBall p r ⊆ Metric.closedBall 0 R := by
      rintro _ ⟨q, hq, rfl⟩; rw [mem_closedBall_zero_iff, homeomorphEuclidean_apply]
      have hqp : dist q.val p.val ≤ max r 0 * scale c :=
        (div_le_iff₀ (scale_pos c)).mp ((mem_closedBall.mp hq).trans (le_max_left _ _))
      refine (TauCeti.mem_futureCone.mp q.val.mem_futureCone).le.trans ?_
      rw [← PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist_origin_left]
      have h0 : 0 ≤ dist PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin p.val := dist_nonneg
      have h1 : 0 ≤ max r 0 := le_max_right _ _; have h2 := (scale_pos c).le
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
        exact (dist_triangle _ p.val _).trans (by rw [dist_comm p.val q.val]; linarith))
    rw [← (homeomorphEuclidean n c).toEquiv.symm_image_image (Metric.closedBall p r)]
    exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
      ((homeomorphEuclidean n c).isClosed_image.mpr isClosed_closedBall) hsub).image
      (homeomorphEuclidean n c).symm.continuous

/-- `HyperbolicSpace n c` has a second-countable topology. -/
instance instSecondCountableTopology (n : ℕ) (c : ℝ) :
    SecondCountableTopology (HyperbolicSpace n c) :=
  (homeomorphEuclidean n c).isInducing.secondCountableTopology

/-- Borel measurable space on `HyperbolicSpace n c`. -/
instance instMeasurableSpace (n : ℕ) (c : ℝ) : MeasurableSpace (HyperbolicSpace n c) :=
  borel (HyperbolicSpace n c)

/-- `HyperbolicSpace n c` is a Borel space. -/
instance instBorelSpace (n : ℕ) (c : ℝ) : BorelSpace (HyperbolicSpace n c) := ⟨rfl⟩

/-- The curvature-rescaling homeomorphism `HyperbolicSpace n c ≃ₜ HyperbolicSpace n (-1)`. -/
def toUnitHyperbolic (n : ℕ) (c : ℝ) : HyperbolicSpace n c ≃ₜ HyperbolicSpace n (-1) where
  toFun p := ⟨p.val⟩; invFun p := ⟨p.val⟩; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨scale c, (scale_pos c).le⟩) fun p q ↦ by
      change dist (⟨p.val⟩ : HyperbolicSpace n (-1)) ⟨q.val⟩ ≤ scale c * dist p q
      rw [dist_eq, dist_eq, scale_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.sqrt_one,
        div_one, mul_div_cancel₀ _ (scale_pos c).ne']).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨(scale c)⁻¹, (inv_pos.mpr (scale_pos c)).le⟩) fun p q ↦ by
      change dist (⟨p.val⟩ : HyperbolicSpace n c) ⟨q.val⟩ ≤ (scale c)⁻¹ * dist p q
      rw [dist_eq, dist_eq, scale_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.sqrt_one,
        div_one, div_eq_inv_mul]).continuous

@[simp, grind =] theorem val_toUnitHyperbolic (p : HyperbolicSpace n c) :
    (toUnitHyperbolic n c p).val = p.val := by rfl

@[simp, grind =] theorem val_toUnitHyperbolic_symm (p : HyperbolicSpace n (-1)) :
    ((toUnitHyperbolic n c).symm p).val = p.val := by rfl

end HyperbolicSpace

/-- **Hausdorff measure scaling on `HyperbolicSpace n c`**: for `c < 0` and every `k : ℕ`,
`μHE[k]` of `toUnitHyperbolic n c '' s` equals `(√(-c)) ^ k * μHE[k] s`. -/
theorem euclideanHausdorffMeasure_hyperbolicSpace_eq {n : ℕ} {c : ℝ} (hc : c < 0) (k : ℕ)
    (s : Set (HyperbolicSpace n c)) :
    μHE[k] (HyperbolicSpace.toUnitHyperbolic n c '' s) =
      ENNReal.ofReal (Real.sqrt (-c)) ^ k * μHE[k] s := by
  set f := HyperbolicSpace.toUnitHyperbolic n c; have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hdist : ∀ p q : HyperbolicSpace n c, dist (f p) (f q) = Real.sqrt (-c) * dist p q :=
    fun p q ↦ by
      rw [HyperbolicSpace.dist_eq_of_neg hc,
        HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.sqrt_one,
        div_one, HyperbolicSpace.val_toUnitHyperbolic, HyperbolicSpace.val_toUnitHyperbolic,
        mul_div_cancel₀ _ hs.ne']
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def, smul_apply,
    smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
  congr 1; let K : NNReal := ⟨Real.sqrt (-c), hs.le⟩
  have hK0 : K ≠ 0 := fun h ↦ hs.ne' (congrArg NNReal.toReal h)
  have hK : ENNReal.ofReal (Real.sqrt (-c)) = (K : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := K)
  rw [hK]
  refine le_antisymm ?_ ?_
  · simpa [ENNReal.rpow_natCast] using
      (LipschitzWith.of_dist_le_mul (K := K) fun p q ↦ (hdist p q).le).hausdorffMeasure_image_le
        (Nat.cast_nonneg k) s
  · have hstep := (AntilipschitzWith.of_le_mul_dist (K := K⁻¹) fun p q ↦ by
      change dist p q ≤ (Real.sqrt (-c))⁻¹ * dist (f p) (f q)
      rw [hdist p q, inv_mul_cancel_left₀ hs.ne']).le_hausdorffMeasure_image (Nat.cast_nonneg k) s
    rw [ENNReal.rpow_natCast] at hstep
    exact (mul_le_mul_right hstep _).trans_eq (by
      rw [← mul_assoc, ← mul_pow, ENNReal.coe_inv hK0,
        ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hK0) ENNReal.coe_ne_top, one_pow, one_mul])

/-! ### Geodesic Convexity and Convex Bodies in `SphereSpace` and `HyperbolicSpace` -/

section GeodesicConvexity

variable {n : ℕ} {c : ℝ}

/-- The shortest spherical geodesic segment joining `x` and `y` in `SphereSpace n c`. -/
def sphereGeodesicSegment (x y : SphereSpace n c) : Set (SphereSpace n c) :=
  {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    (z.val : EuclideanSpace ℝ (Fin (n + 1))) =
      a • (x.val : EuclideanSpace ℝ (Fin (n + 1))) + b • (y.val : EuclideanSpace ℝ (Fin (n + 1)))}

@[simp, grind =] theorem mem_sphereGeodesicSegment {x y z : SphereSpace n c} :
    z ∈ sphereGeodesicSegment x y ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (z.val : EuclideanSpace ℝ (Fin (n + 1))) =
        a • (x.val : EuclideanSpace ℝ (Fin (n + 1))) +
          b • (y.val : EuclideanSpace ℝ (Fin (n + 1))) := Iff.rfl

/-- A subset `K` of `SphereSpace n c` is geodesically convex if it contains
`sphereGeodesicSegment x y` for all `x, y ∈ K`. -/
def IsSphereConvex (K : Set (SphereSpace n c)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, sphereGeodesicSegment x y ⊆ K

theorem isSphereConvex_iff {K : Set (SphereSpace n c)} :
    IsSphereConvex K ↔ ∀ x ∈ K, ∀ y ∈ K, sphereGeodesicSegment x y ⊆ K := Iff.rfl

/-- A convex body in `SphereSpace n c` is a compact, geodesically convex set with nonempty
interior contained in an open hemisphere. -/
def IsSphereConvexBody (K : Set (SphereSpace n c)) : Prop :=
  IsCompact K ∧ IsSphereConvex K ∧ (interior K).Nonempty ∧ ∃ u : SphereSpace n c, ∀ x ∈ K,
    0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫

theorem isSphereConvexBody_iff {K : Set (SphereSpace n c)} :
    IsSphereConvexBody K ↔ IsCompact K ∧ IsSphereConvex K ∧ (interior K).Nonempty ∧
      ∃ u : SphereSpace n c, ∀ x ∈ K,
        0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
          (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ := Iff.rfl

/-- Gnomonic projection from the open hemisphere around `u` in `SphereSpace n c`. -/
def sphereGnomonic (u x : SphereSpace n c) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
    (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫)⁻¹ • (x.val : EuclideanSpace ℝ (Fin (n + 1)))

theorem sphereGnomonic_def (u x : SphereSpace n c) :
    sphereGnomonic u x = (⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫)⁻¹ •
      (x.val : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

/-- **Gnomonic convexity equivalence on `SphereSpace n c`**: a subset `K` contained in the open
hemisphere around `u` is geodesically convex if and only if its gnomonic image is convex in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isSphereConvex_iff_convex_gnomonic {u : SphereSpace n c} {K : Set (SphereSpace n c)}
    (hK : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
      (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫) :
    IsSphereConvex K ↔ Convex ℝ (sphereGnomonic u '' K) := by
  constructor
  · intro hconv; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    have hxu := hK x hx; have hyu := hK y hy
    set w := s • sphereGnomonic u x + t • sphereGnomonic u y
    have hwu : ⟪w, (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 1 := by
      simp only [w, sphereGnomonic_def, inner_add_left, real_inner_smul_left,
        inv_mul_cancel₀ hxu.ne', inv_mul_cancel₀ hyu.ne', mul_one]; exact hst
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hwu
    refine ⟨⟨⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']⟩⟩,
      hconv x hx y hy ⟨‖w‖⁻¹ * (s * ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
          (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫⁻¹),
        ‖w‖⁻¹ * (t * ⟪(y.val : EuclideanSpace ℝ (Fin (n + 1))),
          (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫⁻¹), by positivity, by positivity,
        by simp only [w, sphereGnomonic_def, smul_add, smul_smul]⟩, ?_⟩
    rw [sphereGnomonic_def]
    change (⟪‖w‖⁻¹ • w, (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫)⁻¹ • (‖w‖⁻¹ • w) = w
    rw [real_inner_smul_left, hwu, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
  · intro hconv x hx y hy z hz
    rcases mem_sphereGeodesicSegment.mp hz with ⟨a, b, ha, hb, hzeq⟩
    have hxu := hK x hx; have hyu := hK y hy
    set xu := ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫
    set yu := ⟪(y.val : EuclideanSpace ℝ (Fin (n + 1))), (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫
    set D := ⟪(z.val : EuclideanSpace ℝ (Fin (n + 1))), (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫
    have hD : D = a * xu + b * yu := by
      dsimp only [D, xu, yu]; rw [hzeq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hzu : 0 < D := by
      rw [hD]; rcases (show a ≠ 0 ∨ b ≠ 0 by
        by_contra h; push Not at h; exact z.val_ne_zero (by simp [hzeq, h.1, h.2])) with h0 | h0
      · linarith [mul_pos (lt_of_le_of_ne ha h0.symm) hxu, mul_nonneg hb hyu.le]
      · linarith [mul_pos (lt_of_le_of_ne hb h0.symm) hyu, mul_nonneg ha hxu.le]
    have hcomb : sphereGnomonic u z =
        (a * xu / D) • sphereGnomonic u x + (b * yu / D) • sphereGnomonic u y := by
      rw [sphereGnomonic_def, sphereGnomonic_def, sphereGnomonic_def, hzeq, smul_add, smul_smul,
        smul_smul, smul_smul, smul_smul, ← hzeq]
      dsimp only [D, xu, yu] at hxu hyu hzu ⊢
      congr 1 <;> congr 1 <;> field_simp [hxu.ne', hyu.ne', hzu.ne']
    rcases (hcomb ▸ hconv (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (by positivity)
      (by positivity) (by rw [← add_div, ← hD, div_self hzu.ne'])) with ⟨z', hz'K, hz'eq⟩
    have hz'u := hK z' hz'K
    set z'u := ⟪(z'.val : EuclideanSpace ℝ (Fin (n + 1))), (u.val : EuclideanSpace ℝ (Fin (n + 1)))⟫
    have hsc : (z'.val : EuclideanSpace ℝ (Fin (n + 1))) =
        (z'u * D⁻¹) • (z.val : EuclideanSpace ℝ (Fin (n + 1))) := by
      have h1 := congrArg (z'u • ·) hz'eq
      rw [sphereGnomonic_def, sphereGnomonic_def, smul_smul, smul_smul] at h1
      change (z'u * z'u⁻¹) • (z'.val : EuclideanSpace ℝ (Fin (n + 1))) =
        (z'u * D⁻¹) • (z.val : EuclideanSpace ℝ (Fin (n + 1))) at h1
      rwa [mul_inv_cancel₀ hz'u.ne', one_smul] at h1
    have hn := congrArg norm hsc
    rw [z'.norm_val, norm_smul, Real.norm_of_nonneg (by positivity), z.norm_val, mul_one] at hn
    rw [← hn, one_smul] at hsc; rwa [← SphereSpace.ext (Subtype.ext hsc)]

/-- The unique hyperbolic geodesic segment joining `p` and `q` in `HyperbolicSpace n c`. -/
def hyperbolicGeodesicSegment (p q : HyperbolicSpace n c) : Set (HyperbolicSpace n c) :=
  {r | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      a • (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) +
        b • (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))}

@[simp, grind =] theorem mem_hyperbolicGeodesicSegment {p q r : HyperbolicSpace n c} :
    r ∈ hyperbolicGeodesicSegment p q ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
        a • (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) +
          b • (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) := Iff.rfl

/-- A subset `K` of `HyperbolicSpace n c` is geodesically convex if it contains
`hyperbolicGeodesicSegment p q` for all `p, q ∈ K`. -/
def IsHyperbolicConvex (K : Set (HyperbolicSpace n c)) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, hyperbolicGeodesicSegment p q ⊆ K

theorem isHyperbolicConvex_iff {K : Set (HyperbolicSpace n c)} :
    IsHyperbolicConvex K ↔ ∀ p ∈ K, ∀ q ∈ K, hyperbolicGeodesicSegment p q ⊆ K := Iff.rfl

/-- **Beltrami–Klein convexity equivalence on `HyperbolicSpace n c`**: a subset `K` is geodesically
convex if and only if its Beltrami–Klein image is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem isHyperbolicConvex_iff_convex_klein {K : Set (HyperbolicSpace n c)} :
    IsHyperbolicConvex K ↔ Convex ℝ
      ((fun p : HyperbolicSpace n c ↦ (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein
        p.val).toBall.val) '' K) := by
  constructor
  · intro hconv; rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ s t hs ht hst
    have hp1 : 0 < (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := p.val.time_pos
    have hq1 : 0 < (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := q.val.time_pos
    set v : ℝ × EuclideanSpace ℝ (Fin n) :=
      (s * (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1⁻¹) •
        (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) +
      (t * (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1⁻¹) •
        (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))
    have hv1 : v.1 = 1 := by
      simp only [v, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ hp1.ne', inv_mul_cancel₀ hq1.ne', mul_one]; exact hst
    have hv2 : v.2 = s • (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein p.val).toBall.val +
        t • (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein q.val).toBall.val := by
      simp only [v, Prod.snd_add, Prod.smul_snd,
        PaperLib.Geometry.Hyperbolic.val_hyperboloidToKlein,
        HyperbolicSpace.toHyperboloid_def, mul_smul]
    have hv_cone : v ∈ TauCeti.futureCone (EuclideanSpace ℝ (Fin n)) := by
      rw [TauCeti.mem_futureCone, hv1, hv2]
      have htri := norm_add_le (s • (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein
        p.val).toBall.val)
        (t • (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein q.val).toBall.val)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at htri
      have hkp := (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein p.val).norm_lt_one
      have hkq := (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein q.val).norm_lt_one
      rcases eq_or_lt_of_le hs with rfl | _
      · obtain rfl : t = 1 := by linarith
        linarith
      · nlinarith
    have hmq := Real.sqrt_pos.mpr (TauCeti.minkowskiNormSq_pos hv_cone)
    refine ⟨⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
        ⟨TauCeti.hyperboloidNormalize v, TauCeti.hyperboloidNormalize_mem hv_cone⟩⟩,
      hconv p hp q hq ⟨(Real.sqrt (TauCeti.minkowskiNormSq v))⁻¹ *
          (s * (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1⁻¹),
        (Real.sqrt (TauCeti.minkowskiNormSq v))⁻¹ *
          (t * (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1⁻¹),
        by positivity, by positivity, by
          change TauCeti.hyperboloidNormalize v = _
          rw [TauCeti.hyperboloidNormalize_def]; simp only [v, smul_add, smul_smul]⟩, ?_⟩
    dsimp only; rw [PaperLib.Geometry.Hyperbolic.val_hyperboloidToKlein]
    change ((TauCeti.hyperboloidNormalize v).1)⁻¹ • (TauCeti.hyperboloidNormalize v).2 = _
    rw [TauCeti.hyperboloidNormalize_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hv1,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hmq.ne', one_smul, hv2]
  · intro hconv p hp q hq r hr
    rcases mem_hyperbolicGeodesicSegment.mp hr with ⟨a, b, ha, hb, hreq⟩
    have hp1 : 0 < (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := p.val.time_pos
    have hq1 : 0 < (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := q.val.time_pos
    have hr1 : 0 < (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := r.val.time_pos
    have hr1_eq : (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 =
        a * (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 +
        b * (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := by
      simpa using congrArg Prod.fst hreq
    have hkr : (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein r.val).toBall.val =
        (a * (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 /
          (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1) •
            (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein p.val).toBall.val +
        (b * (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 /
          (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1) •
            (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein q.val).toBall.val := by
      simp only [PaperLib.Geometry.Hyperbolic.val_hyperboloidToKlein, ←
        HyperbolicSpace.toHyperboloid_def]
      have hr2 := congrArg Prod.snd hreq; simp only [Prod.snd_add, Prod.smul_snd] at hr2
      rw [hr2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [hp1.ne', hq1.ne', hr1.ne']
    rcases (hkr ▸ hconv (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (by positivity)
      (by positivity) (by rw [← add_div, ← hr1_eq, div_self hr1.ne'])) with ⟨r', hr'K, hr'eq⟩
    rwa [← HyperbolicSpace.ext (PaperLib.Geometry.Hyperbolic.hyperboloidToKlein.injective
      (PaperLib.Geometry.Hyperbolic.KleinBall.ext hr'eq))]

/-- A convex body in `HyperbolicSpace n c` is a compact, geodesically convex set with nonempty
interior. -/
def IsHyperbolicConvexBody (K : Set (HyperbolicSpace n c)) : Prop :=
  IsCompact K ∧ IsHyperbolicConvex K ∧ (interior K).Nonempty

theorem isHyperbolicConvexBody_iff {K : Set (HyperbolicSpace n c)} :
    IsHyperbolicConvexBody K ↔ IsCompact K ∧ IsHyperbolicConvex K ∧ (interior K).Nonempty :=
  Iff.rfl

end GeodesicConvexity

/-! ### Space-Form Isometries and Point Transitivity -/

namespace SphereSpace

variable {n : ℕ} {c : ℝ}

/-- Every ambient linear isometric equivalence `E ≃ₗᵢ[ℝ] E` induces an isometry of
`SphereSpace n c`. -/
def ofLinearIsometryEquiv
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    SphereSpace n c ≃ᵢ SphereSpace n c where
  toFun x := ⟨⟨e (x.val : EuclideanSpace ℝ (Fin (n + 1))), by
    rw [mem_sphere_zero_iff_norm, e.norm_map, x.norm_val]⟩⟩
  invFun x := ⟨⟨e.symm (x.val : EuclideanSpace ℝ (Fin (n + 1))), by
    rw [mem_sphere_zero_iff_norm, e.symm.norm_map, x.norm_val]⟩⟩
  left_inv x := SphereSpace.ext (Subtype.ext (e.symm_apply_apply _))
  right_inv x := SphereSpace.ext (Subtype.ext (e.apply_symm_apply _))
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change Real.arccos ⟪e (x.val : EuclideanSpace ℝ (Fin (n + 1))),
        e (y.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ / scale c =
      Real.arccos ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
        (y.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ / scale c
    rw [e.inner_map_map]

@[simp, grind =] theorem coe_val_ofLinearIsometryEquiv
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : SphereSpace n c) :
    ((ofLinearIsometryEquiv e x).val : EuclideanSpace ℝ (Fin (n + 1))) =
      e (x.val : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

@[simp, grind =] theorem coe_val_ofLinearIsometryEquiv_symm
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : SphereSpace n c) :
    (((ofLinearIsometryEquiv e).symm x).val : EuclideanSpace ℝ (Fin (n + 1))) =
      e.symm (x.val : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

/-- **Transitivity on `SphereSpace n c`**: every point maps to `northPole` via an isometry. -/
theorem exists_isometry_to_northPole (p : SphereSpace n c) :
    ∃ e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ofLinearIsometryEquiv e p = northPole := by
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq
    (v := fun _ : Unit ↦ (p.val : EuclideanSpace ℝ (Fin (n + 1))))
    (w := fun _ : Unit ↦ ((northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1))))
    (fun _ _ ↦ by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, p.norm_val,
        (northPole : SphereSpace n c).norm_val])
  exact ⟨e, SphereSpace.ext (Subtype.ext (he ()))⟩

/-- `SphereSpace.ofLinearIsometryEquiv e` preserves geodesic convexity. -/
theorem isSphereConvex_ofLinearIsometryEquiv_image
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {K : Set (SphereSpace n c)} (hK : IsSphereConvex K) :
    IsSphereConvex (ofLinearIsometryEquiv e '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
  rcases mem_sphereGeodesicSegment.mp hz with ⟨a, b, ha, hb, hzeq⟩
  refine ⟨(ofLinearIsometryEquiv e).symm z, hK x hx y hy ⟨a, b, ha, hb, ?_⟩,
    (ofLinearIsometryEquiv e).apply_symm_apply z⟩
  rw [coe_val_ofLinearIsometryEquiv_symm, hzeq, map_add, map_smul, map_smul,
    coe_val_ofLinearIsometryEquiv, coe_val_ofLinearIsometryEquiv, e.symm_apply_apply,
    e.symm_apply_apply]

end SphereSpace

namespace HyperbolicSpace

variable {n : ℕ} {c : ℝ}

private lemma mapsTo_symm_futureCone
    (L : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))
    (hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
    (hL : MapsTo L (TauCeti.futureCone (EuclideanSpace ℝ (Fin n)))
      (TauCeti.futureCone (EuclideanSpace ℝ (Fin n)))) :
    MapsTo L.symm (TauCeti.futureCone (EuclideanSpace ℝ (Fin n)))
      (TauCeti.futureCone (EuclideanSpace ℝ (Fin n))) := fun v hv ↦ by
  have hpos : 0 < TauCeti.minkowskiNormSq (L.symm v) := by
    rw [← hq (L.symm v), L.apply_symm_apply]; exact TauCeti.minkowskiNormSq_pos hv
  rw [TauCeti.minkowskiNormSq_def, sub_pos] at hpos
  have hlt : ‖(L.symm v).2‖ < |(L.symm v).1| :=
    (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by simpa [sq_abs] using hpos)
  rcases lt_or_ge 0 (L.symm v).1 with h1 | h1
  · rw [TauCeti.mem_futureCone]; rwa [abs_of_pos h1] at hlt
  · have hbad := hL (show -(L.symm v) ∈ TauCeti.futureCone _ by
      rw [TauCeti.mem_futureCone, Prod.snd_neg, Prod.fst_neg, norm_neg]
      rwa [abs_of_nonpos h1] at hlt)
    rw [map_neg, L.apply_symm_apply, TauCeti.mem_futureCone, Prod.snd_neg, Prod.fst_neg,
      norm_neg] at hbad
    linarith [TauCeti.mem_futureCone.mp hv, norm_nonneg v.2]

section Lorentz

variable (L : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))
  (hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
  (hL : MapsTo L (TauCeti.futureCone (EuclideanSpace ℝ (Fin n)))
    (TauCeti.futureCone (EuclideanSpace ℝ (Fin n))))

/-- Every orthochronous Lorentz linear equivalence induces an isometry of `HyperbolicSpace n c`. -/
def ofLorentz : HyperbolicSpace n c ≃ᵢ HyperbolicSpace n c where
  toFun p := ⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry (L :=
    L.toContinuousLinearMap)
    (fun v ↦ hq v) (fun _ hv ↦ hL hv) p.val⟩
  invFun p := ⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry (L :=
    L.symm.toContinuousLinearMap)
    (fun v ↦ (hq (L.symm v)).symm.trans (congrArg TauCeti.minkowskiNormSq (L.apply_symm_apply v)))
    (fun _ hv ↦ mapsTo_symm_futureCone L hq hL hv) p.val⟩
  left_inv _ := HyperbolicSpace.ext <| PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <|
    (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry ..).trans
      ((congrArg L.symm (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry
        ..)).trans
        (L.symm_apply_apply _))
  right_inv _ := HyperbolicSpace.ext <| PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <|
    (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry ..).trans
      ((congrArg L (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry ..)).trans
        (L.apply_symm_apply _))
  isometry_toFun := Isometry.of_dist_eq fun p q ↦
    congrArg (· / scale c) (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_lorentzIsometry
      (L := L.toContinuousLinearMap) (fun v ↦ hq v) (fun _ hv ↦ hL hv) p.val q.val)

@[simp, grind =] theorem coe_toHyperboloid_ofLorentz (p : HyperbolicSpace n c) :
    ((ofLorentz L hq hL p).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      L (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry (L := L.toContinuousLinearMap)
    (fun v ↦ hq v) (fun _ hv ↦ hL hv) p.val

@[simp, grind =] theorem coe_toHyperboloid_ofLorentz_symm (p : HyperbolicSpace n c) :
    (((ofLorentz L hq hL).symm p).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      L.symm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) := by
  have h1 := coe_toHyperboloid_ofLorentz L hq hL ((ofLorentz L hq hL).symm p)
  rw [(ofLorentz L hq hL).apply_symm_apply p] at h1
  exact (L.symm_apply_apply _).symm.trans (congrArg L.symm h1.symm)

/-- `HyperbolicSpace.ofLorentz` preserves geodesic convexity. -/
theorem isHyperbolicConvex_ofLorentz_image {K : Set (HyperbolicSpace n c)}
    (hK : IsHyperbolicConvex K) : IsHyperbolicConvex (ofLorentz L hq hL '' K) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq', rfl⟩ r hr
  rcases mem_hyperbolicGeodesicSegment.mp hr with ⟨a, b, ha, hb, hreq⟩
  refine ⟨(ofLorentz L hq hL).symm r, hK p hp q hq' ⟨a, b, ha, hb, ?_⟩,
    (ofLorentz L hq hL).apply_symm_apply r⟩
  rw [coe_toHyperboloid_ofLorentz_symm, hreq, map_add, map_smul, map_smul,
    coe_toHyperboloid_ofLorentz, coe_toHyperboloid_ofLorentz, L.symm_apply_apply,
    L.symm_apply_apply]

end Lorentz

/-- Every ambient spatial linear isometry induces an isometry of `HyperbolicSpace n c` fixing
`origin`. -/
def ofSpatialIsometry (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    HyperbolicSpace n c ≃ᵢ HyperbolicSpace n c :=
  ofLorentz
    { toFun := fun v ↦ (v.1, e v.2), invFun := fun v ↦ (v.1, e.symm v.2),
      left_inv := fun v ↦ by simp, right_inv := fun v ↦ by simp,
      map_add' := fun u v ↦ by simp, map_smul' := fun r v ↦ by simp,
      continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd),
      continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) }
    (fun v ↦ by simp [TauCeti.minkowskiNormSq_def, e.norm_map])
    (fun v hv ↦ by rw [TauCeti.mem_futureCone] at hv ⊢; change ‖e v.2‖ < v.1; rwa [e.norm_map])

@[simp, grind =] theorem coe_toHyperboloid_ofSpatialIsometry
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (p : HyperbolicSpace n c) :
    ((ofSpatialIsometry e p).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      ((p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1,
        e (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2) :=
  coe_toHyperboloid_ofLorentz _ _ _ p

@[simp, grind =] theorem ofSpatialIsometry_origin
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ofSpatialIsometry e (origin : HyperbolicSpace n c) = origin :=
  HyperbolicSpace.ext <| PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
    rw [← toHyperboloid_def, ← toHyperboloid_def, coe_toHyperboloid_ofSpatialIsometry]
    simp [coe_toHyperboloid_origin]

/-- **Transitivity on `HyperbolicSpace n c`**: every point `p` maps to `origin` via a Lorentz
boost `HyperbolicSpace.ofLorentz`. -/
theorem exists_isometry_to_origin (p : HyperbolicSpace n c) :
    ∃ (L : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))
      (hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
      (hL : MapsTo L (TauCeti.futureCone (EuclideanSpace ℝ (Fin n)))
        (TauCeti.futureCone (EuclideanSpace ℝ (Fin n)))),
      ofLorentz L hq hL p = origin := by
  set t := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1
  set x := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2
  have ht0 : 0 < t := p.val.time_pos; have htsq : t ^ 2 = 1 + ‖x‖ ^ 2 := p.val.time_sq
  by_cases hx : x = 0
  · refine ⟨ContinuousLinearEquiv.refl ℝ _, fun _ ↦ rfl, fun _ h ↦ h,
      HyperbolicSpace.ext <| PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext ?_⟩
    rw [← toHyperboloid_def, ← toHyperboloid_def,
      coe_toHyperboloid_ofLorentz (ContinuousLinearEquiv.refl ℝ _) (fun _ ↦ rfl) (fun _ h ↦ h) p,
      ContinuousLinearEquiv.refl_apply, coe_toHyperboloid_origin]
    rw [hx, norm_zero, zero_pow two_ne_zero, add_zero] at htsq; exact Prod.ext (by nlinarith) hx
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set s₀ := ‖x‖; set u := s₀⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    have hts : t ^ 2 - s₀ ^ 2 = 1 := by linarith
    let boost (s : ℝ) : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
      { toFun := fun v ↦
          (t * v.1 - s * ⟪v.2, u⟫, v.2 + ((t - 1) * ⟪v.2, u⟫) • u - (s * v.1) • u)
        map_add' := fun a b ↦ Prod.ext (by simp [inner_add_left]; ring)
          (by simp only [Prod.snd_add, Prod.fst_add, inner_add_left, mul_add, add_smul]; module)
        map_smul' := fun r a ↦ Prod.ext (by simp [real_inner_smul_left]; ring)
          (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, real_inner_smul_left,
            RingHom.id_apply, smul_sub, smul_add, smul_smul]; module)
        cont := by fun_prop }
    have hcomp : ∀ s (v : ℝ × EuclideanSpace ℝ (Fin n)), t ^ 2 - s ^ 2 = 1 →
        boost (-s) (boost s v) = v := fun s ⟨τ, y⟩ h1 ↦ by
      have hinner : ⟪y + ((t - 1) * ⟪y, u⟫) • u - (s * τ) • u, u⟫ = t * ⟪y, u⟫ - s * τ := by
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; ring
      refine Prod.ext (by dsimp [boost]; rw [hinner]; linear_combination τ * h1) ?_
      dsimp [boost]; rw [hinner]
      have hsm : ((t - 1) * ⟪y, u⟫) • u - (s * τ) • u +
          ((t - 1) * (t * ⟪y, u⟫ - s * τ)) • u - (-s * (t * τ - s * ⟪y, u⟫)) • u = 0 := by
        simp only [← sub_smul, ← add_smul, show (t - 1) * ⟪y, u⟫ - s * τ +
          (t - 1) * (t * ⟪y, u⟫ - s * τ) - -s * (t * τ - s * ⟪y, u⟫) =
          (t ^ 2 - s ^ 2 - 1) * ⟪y, u⟫ by ring, h1, sub_self, zero_mul, zero_smul]
      calc y + ((t - 1) * ⟪y, u⟫) • u - (s * τ) • u +
              ((t - 1) * (t * ⟪y, u⟫ - s * τ)) • u - (-s * (t * τ - s * ⟪y, u⟫)) • u
          = y + (((t - 1) * ⟪y, u⟫) • u - (s * τ) • u +
              ((t - 1) * (t * ⟪y, u⟫ - s * τ)) • u - (-s * (t * τ - s * ⟪y, u⟫)) • u) := by module
        _ = y := by rw [hsm, add_zero]
    let L : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
      { toFun := boost s₀, invFun := boost (-s₀),
        map_add' := (boost s₀).map_add, map_smul' := (boost s₀).map_smul,
        continuous_toFun := (boost s₀).continuous, continuous_invFun := (boost (-s₀)).continuous,
        left_inv := fun v ↦ hcomp s₀ v hts,
        right_inv := fun v ↦ by simpa using hcomp (-s₀) v (by rwa [neg_sq]) }
    have hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v := fun v ↦ by
      have hy : ‖v.2 + ((t - 1) * ⟪v.2, u⟫) • u - (s₀ * v.1) • u‖ ^ 2 =
          ‖v.2‖ ^ 2 + ((t * ⟪v.2, u⟫ - s₀ * v.1) ^ 2 - ⟪v.2, u⟫ ^ 2) := by
        have horth : ⟪v.2 - ⟪v.2, u⟫ • u, (t * ⟪v.2, u⟫ - s₀ * v.1) • u⟫ = 0 := by
          simp [inner_sub_left, real_inner_smul_left, real_inner_smul_right, hu]
        rw [show v.2 + ((t - 1) * ⟪v.2, u⟫) • u - (s₀ * v.1) • u =
          (v.2 - ⟪v.2, u⟫ • u) + (t * ⟪v.2, u⟫ - s₀ * v.1) • u by module,
          norm_add_sq_real, horth, mul_zero, add_zero, norm_sub_sq_real, norm_smul,
          Real.norm_eq_abs, hu, mul_one, sq_abs, norm_smul, Real.norm_eq_abs, hu, mul_one,
          sq_abs, real_inner_smul_right]; ring
      rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def]
      change (t * v.1 - s₀ * ⟪v.2, u⟫) ^ 2 -
        ‖v.2 + ((t - 1) * ⟪v.2, u⟫) • u - (s₀ * v.1) • u‖ ^ 2 = v.1 ^ 2 - ‖v.2‖ ^ 2
      rw [hy]; linear_combination (v.1 ^ 2 - ⟪v.2, u⟫ ^ 2) * hts
    have hL : MapsTo L (TauCeti.futureCone (EuclideanSpace ℝ (Fin n)))
        (TauCeti.futureCone (EuclideanSpace ℝ (Fin n))) := fun v hv ↦ by
      have hpos : 0 < TauCeti.minkowskiNormSq (L v) := (hq v) ▸ TauCeti.minkowskiNormSq_pos hv
      rw [TauCeti.minkowskiNormSq_def, sub_pos] at hpos
      have hcs : |⟪v.2, u⟫| ≤ ‖v.2‖ := by simpa [hu] using abs_real_inner_le_norm v.2 u
      have h_pos1 : 0 < (L v).1 := by
        have hts1 : s₀ < t := (sq_lt_sq₀ hxn.le ht0.le).mp (by linarith)
        have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) hxn.le
        change 0 < t * v.1 - s₀ * ⟪v.2, u⟫
        nlinarith [TauCeti.mem_futureCone.mp hv, norm_nonneg v.2]
      rw [TauCeti.mem_futureCone]; exact (sq_lt_sq₀ (norm_nonneg _) h_pos1.le).mp hpos
    refine ⟨L, hq, hL, HyperbolicSpace.ext <| PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext ?_⟩
    rw [← toHyperboloid_def, ← toHyperboloid_def, coe_toHyperboloid_ofLorentz,
      coe_toHyperboloid_origin]
    have hxu : ⟪x, u⟫ = s₀ := by
      dsimp only [u]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      change s₀⁻¹ * s₀ ^ 2 = s₀; field_simp [hxn.ne']
    have hx_eq : x = s₀ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    change (t * t - s₀ * ⟪x, u⟫, x + ((t - 1) * ⟪x, u⟫) • u - (s₀ * t) • u) = (1, 0)
    exact Prod.ext (by rw [hxu]; linarith) (by rw [hxu, hx_eq]; module)

end HyperbolicSpace

/-! ### Metric Balls as Convex Bodies and Non-Vacuity Witnesses -/

section ConvexBalls

variable {n : ℕ} {c r : ℝ}

private lemma mem_closedBall_sphere_iff (hc : 0 < c) (hr0 : 0 ≤ r)
    (hr : r ≤ Real.pi / Real.sqrt c) (z w : SphereSpace n c) :
    w ∈ Metric.closedBall z r ↔ Real.cos (Real.sqrt c * r) ≤
      ⟪(w.val : EuclideanSpace ℝ (Fin (n + 1))), (z.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
  have hs := Real.sqrt_pos.mpr hc
  rw [mem_closedBall, ← SphereSpace.cos_sqrt_mul_dist hc w z,
    Real.strictAntiOn_cos.le_iff_ge ⟨mul_nonneg hs.le hr0, by rwa [le_div_iff₀ hs, mul_comm] at hr⟩
      ⟨mul_nonneg hs.le dist_nonneg,
        by have := SphereSpace.dist_le_pi_div_sqrt hc w z; rwa [le_div_iff₀ hs, mul_comm] at this⟩]
  exact (mul_le_mul_iff_right₀ hs).symm

/-- Every closed metric ball of radius `0 ≤ r < π / (2 √c)` in `SphereSpace n c` (`0 < c`) is
geodesically convex. -/
theorem isSphereConvex_closedBall (hc : 0 < c) (hr0 : 0 ≤ r)
    (hr : r < Real.pi / (2 * Real.sqrt c)) (z : SphereSpace n c) :
    IsSphereConvex (Metric.closedBall z r) := by
  have hs := Real.sqrt_pos.mpr hc
  have hsr : Real.sqrt c * r < Real.pi / 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt c)).mp hr]
  have hrpi : r ≤ Real.pi / Real.sqrt c := (le_div_iff₀ hs).mpr (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.sqrt c * r) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hs.le hr0], hsr⟩
  intro x hx y hy w hw; rcases mem_sphereGeodesicSegment.mp hw with ⟨a, b, ha, hb, hweq⟩
  have hab : 1 ≤ a + b := by
    have htri := norm_add_le (a • (x.val : EuclideanSpace ℝ (Fin (n + 1))))
      (b • (y.val : EuclideanSpace ℝ (Fin (n + 1))))
    rwa [← hweq, w.norm_val, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      x.norm_val, y.norm_val, mul_one, mul_one] at htri
  rw [mem_closedBall_sphere_iff hc hr0 hrpi, hweq, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  nlinarith [(mem_closedBall_sphere_iff hc hr0 hrpi z x).mp hx,
    (mem_closedBall_sphere_iff hc hr0 hrpi z y).mp hy]

/-- Every closed metric ball of radius `0 < r < π / (2 √c)` in `SphereSpace n c` (`0 < c`) is a
spherical convex body. -/
theorem isSphereConvexBody_closedBall (hc : 0 < c) (hr0 : 0 < r)
    (hr : r < Real.pi / (2 * Real.sqrt c)) (z : SphereSpace n c) :
    IsSphereConvexBody (Metric.closedBall z r) := by
  have hs := Real.sqrt_pos.mpr hc
  have hsr : Real.sqrt c * r < Real.pi / 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt c)).mp hr]
  have hrpi : r ≤ Real.pi / Real.sqrt c := (le_div_iff₀ hs).mpr (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.sqrt c * r) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos hs hr0], hsr⟩
  exact ⟨isClosed_closedBall.isCompact, isSphereConvex_closedBall hc hr0.le hr z,
    ⟨z, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr0)⟩, z,
    fun x hx ↦ hcos.trans_le ((mem_closedBall_sphere_iff hc hr0.le hrpi z x).mp hx)⟩

/-- Every closed metric ball of radius `0 ≤ r` in `HyperbolicSpace n c` (`c < 0`) is geodesically
convex. -/
theorem isHyperbolicConvex_closedBall (hc : c < 0) (hr0 : 0 ≤ r) (z : HyperbolicSpace n c) :
    IsHyperbolicConvex (Metric.closedBall z r) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hmem : ∀ w : HyperbolicSpace n c, w ∈ Metric.closedBall z r ↔
      -TauCeti.lorentzForm (w.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) z.toHyperboloid ≤
        Real.cosh (Real.sqrt (-c) * r) := fun w ↦ by
    rw [mem_closedBall, ← HyperbolicSpace.cosh_sqrt_neg_mul_dist hc w z, Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg hs.le dist_nonneg), abs_of_nonneg (mul_nonneg hs.le hr0)]
    exact (mul_le_mul_iff_right₀ hs).symm
  intro p hp q hq w hw; rcases mem_hyperbolicGeodesicSegment.mp hw with ⟨a, b, ha, hb, hweq⟩
  have hab : a + b ≤ 1 := by
    have hww := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one w.toHyperboloid
    rw [hweq] at hww
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one,
      TauCeti.lorentzForm_comm (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))
        p.toHyperboloid] at hww
    nlinarith [TauCeti.Hyperboloid.one_le_neg_lorentzForm p.toHyperboloid q.toHyperboloid,
      mul_nonneg ha hb, sq_nonneg (a + b - 1)]
  rw [hmem, hweq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, neg_add]
  nlinarith [(hmem p).mp hp, (hmem q).mp hq, Real.cosh_pos (Real.sqrt (-c) * r)]

/-- Every closed metric ball of positive radius in `HyperbolicSpace n c` (`c < 0`) is a hyperbolic
convex body. -/
theorem isHyperbolicConvexBody_closedBall (hc : c < 0) (hr0 : 0 < r) (z : HyperbolicSpace n c) :
    IsHyperbolicConvexBody (Metric.closedBall z r) :=
  ⟨isCompact_closedBall z r, isHyperbolicConvex_closedBall hc hr0.le z,
    ⟨z, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr0)⟩⟩

end ConvexBalls

/-- Non-vacuity witness (positive): in `SphereSpace 2 1`, the closed ball of radius `π / 4` around
`northPole` is a spherical convex body. -/
theorem exists_isSphereConvexBody_sphereSpace :
    ∃ K : Set (SphereSpace 2 1), IsSphereConvexBody K :=
  ⟨Metric.closedBall SphereSpace.northPole (Real.pi / 4),
    isSphereConvexBody_closedBall zero_lt_one (by positivity [Real.pi_pos])
      (by rw [Real.sqrt_one, mul_one]; linarith [Real.pi_pos]) SphereSpace.northPole⟩

/-- Non-vacuity witness (negative): in `SphereSpace 2 1`, a pair of distinct non-antipodal points
is not geodesically convex (and hence not a spherical convex body). -/
theorem exists_not_isSphereConvex_sphereSpace :
    ∃ K : Set (SphereSpace 2 1), ¬ IsSphereConvex K ∧ ¬ IsSphereConvexBody K := by
  let p : SphereSpace 2 1 := SphereSpace.northPole
  let q : SphereSpace 2 1 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let m : SphereSpace 2 1 := ⟨⟨(Real.sqrt 2)⁻¹ • ((p.val : EuclideanSpace ℝ (Fin 3)) + q.val), by
    have hpq : ⟪(p.val : EuclideanSpace ℝ (Fin 3)), (q.val : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
      simp [p, q, PiLp.inner_apply]
    have hn : ‖(p.val : EuclideanSpace ℝ (Fin 3)) + q.val‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, p.norm_val, q.norm_val, hpq]; norm_num
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity), hn,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']⟩⟩
  have hnot : ¬ IsSphereConvex ({p, q} : Set (SphereSpace 2 1)) := fun hconv ↦ by
    have hm : m ∈ ({p, q} : Set (SphereSpace 2 1)) :=
      hconv p (mem_insert p {q}) q (mem_insert_of_mem p rfl)
        ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, by positivity, by positivity, by simp only [m, smul_add]⟩
    rcases hm with h | h
    · have := congrArg (fun x : SphereSpace 2 1 ↦ (x.val : EuclideanSpace ℝ (Fin 3)) 0) h
      simp [m, p, q] at this
    · have := congrArg (fun x : SphereSpace 2 1 ↦ (x.val : EuclideanSpace ℝ (Fin 3)) 2) h
      simp [m, p, q] at this
  exact ⟨{p, q}, hnot, fun h ↦ hnot h.2.1⟩

/-- Non-vacuity witness (positive): in `HyperbolicSpace 2 (-1)`, the closed ball of radius `1`
around `origin` is a hyperbolic convex body. -/
theorem exists_isHyperbolicConvexBody_hyperbolicSpace :
    ∃ K : Set (HyperbolicSpace 2 (-1)), IsHyperbolicConvexBody K :=
  ⟨Metric.closedBall HyperbolicSpace.origin 1,
    isHyperbolicConvexBody_closedBall (by norm_num) zero_lt_one HyperbolicSpace.origin⟩

/-- Non-vacuity witness (negative): in `HyperbolicSpace 2 (-1)`, a two-point set is not
geodesically convex (and hence not a hyperbolic convex body). -/
theorem exists_not_isHyperbolicConvex_hyperbolicSpace :
    ∃ K : Set (HyperbolicSpace 2 (-1)), ¬ IsHyperbolicConvex K ∧ ¬ IsHyperbolicConvexBody K := by
  let p : HyperbolicSpace 2 (-1) := HyperbolicSpace.origin
  let q := (HyperbolicSpace.homeomorphEuclidean 2 (-1)).symm (EuclideanSpace.single 0 1)
  have hq : (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
      (Real.sqrt 2, EuclideanSpace.single 0 1) := by
    rw [HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]; norm_num
  have hnot : ¬ IsHyperbolicConvex ({p, q} : Set (HyperbolicSpace 2 (-1))) := fun hconv ↦ by
    have hkc := (isHyperbolicConvex_iff_convex_klein.mp hconv)
      (mem_image_of_mem _ (mem_insert p {q})) (mem_image_of_mem _ (mem_insert_of_mem p rfl))
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
    rcases hkc with ⟨r, hr, hreq⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hreq
    simp only [PaperLib.Geometry.Hyperbolic.val_hyperboloidToKlein, ←
      HyperbolicSpace.toHyperboloid_def, p,
      HyperbolicSpace.coe_toHyperboloid_origin, hq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, mul_zero, zero_add] at h0
    rcases hr with rfl | rfl
    · have hpos : (0 : ℝ) < 2⁻¹ * (Real.sqrt 2)⁻¹ := by positivity
      linarith [show (0 : ℝ) = 2⁻¹ * (Real.sqrt 2)⁻¹ by simpa [p] using h0.symm]
    · simp [hq] at h0
  exact ⟨{p, q}, hnot, fun h ↦ hnot h.2.1⟩

end SpaceForm
