module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Focus--Directrix Conics and Polar Arc Length

Metric, Cartesian, and polar differential geometry of non-degenerate conic sections in the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` and arc length of curves in normed spaces:

* **Orthogonal lines and focus--directrix loci**: `EuclideanGeometry.perpLine` and
  `EuclideanGeometry.focusDirectrixConic`, exact point-to-line distance
  `Metric.infDist Q (perpLine P₀ u) = |⟪u, Q - P₀⟫_ℝ|` for unit normals `‖u‖ = 1`, and
  affine-isometry covariance (`focusDirectrixConic_image_affineIsometry`).
* **Orthonormal-frame quadratic characterizations**: exact set-membership equivalences between
  focus--directrix conics and canonical quadratic equations in an arbitrary orthonormal frame
  `(u, rot90 u)` for ellipses (`0 < e < 1`), parabolas (`e = 1`), and hyperbolas (`e > 1`), together
  with reflection symmetries across the focal and non-focal axes.
* **Focus-centered polar parameterization and Euclidean arc length**: `polarConicCurve` and
  `polarCircleCurve`, focus--directrix incidence, exact speed norm
  `‖deriv (polarConicCurve F u v d e) θ‖ =`
  `d * e * √(1 + 2 * e * cos θ + e ^ 2) / (1 + e * cos θ) ^ 2`,
  and general curve arc length `curveArcLength` with isometry invariance, positive scaling
  homogeneity, and the polar conic arc-length integral.
* **Concrete witnesses**: positive and negative focus--directrix membership and exact circular
  arc-length evaluations.

## Main declarations

* `EuclideanGeometry.perpLine`, `EuclideanGeometry.mem_perpLine_iff`,
  `EuclideanGeometry.self_mem_perpLine`, `EuclideanGeometry.perpLine_neg`,
  `EuclideanGeometry.infDist_perpLine_eq`.
* `EuclideanGeometry.focusDirectrixConic`, `EuclideanGeometry.mem_focusDirectrixConic_iff`,
  `EuclideanGeometry.focusDirectrixConic_image_affineIsometry`.
* `EuclideanGeometry.mem_focusDirectrixConic_iff_ellipse`,
  `EuclideanGeometry.focusDirectrixConic_ellipse_neg`,
  `EuclideanGeometry.mem_focusDirectrixConic_iff_parabola`,
  `EuclideanGeometry.mem_focusDirectrixConic_iff_hyperbola`,
  `EuclideanGeometry.focusDirectrixConic_hyperbola_neg`.
* `EuclideanGeometry.polarConicCurve`, `EuclideanGeometry.polarCircleCurve`,
  `EuclideanGeometry.mem_focusDirectrixConic_polarConicCurve`,
  `EuclideanGeometry.mem_sphere_polarCircleCurve`, `EuclideanGeometry.hasDerivAt_polarConicCurve`,
  `EuclideanGeometry.norm_deriv_polarConicCurve_eq`,
  `EuclideanGeometry.hasDerivAt_polarCircleCurve`,
  `EuclideanGeometry.norm_deriv_polarCircleCurve_eq`.
* `EuclideanGeometry.curveArcLength`, `EuclideanGeometry.curveArcLength_nonneg`,
  `EuclideanGeometry.curveArcLength_const_add_linearIsometry`,
  `EuclideanGeometry.curveArcLength_smul`, `EuclideanGeometry.curveArcLength_comp_neg`,
  `EuclideanGeometry.curveArcLength_polarConicCurve`,
  `EuclideanGeometry.curveArcLength_polarCircleCurve`.

## References

* Antonio Alfonso Arcos Álvarez, Emilio González Abril, María-Jesús Vázquez-Gallo, *Pythagorean
  conics and homothetic triangles*, arXiv:2511.00007 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped Real InnerProductSpace

namespace EuclideanGeometry

section FocusDirectrix

/-- The affine line through `P₀` orthogonal to `u` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perpLine (P₀ u : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' P₀ (ℝ ∙ u)ᗮ

/-- Definitional unfolding of `EuclideanGeometry.perpLine`. -/
theorem perpLine_def (P₀ u : EuclideanSpace ℝ (Fin 2)) :
    perpLine P₀ u = AffineSubspace.mk' P₀ (ℝ ∙ u)ᗮ :=
  rfl

/-- Membership characterization of `EuclideanGeometry.perpLine`. -/
@[simp, grind =]
theorem mem_perpLine_iff {P₀ u P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ perpLine P₀ u ↔ ⟪u, P - P₀⟫_ℝ = 0 := by
  rw [perpLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact h u (Submodule.mem_span_singleton_self u)
  · intro h x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [real_inner_smul_left, h, mul_zero]

/-- `P₀` always lies on `perpLine P₀ u`. -/
theorem self_mem_perpLine (P₀ u : EuclideanSpace ℝ (Fin 2)) : P₀ ∈ perpLine P₀ u := by
  simp

/-- Negating the normal vector `u` leaves `perpLine P₀ u` unchanged. -/
@[simp, grind =]
theorem perpLine_neg (P₀ u : EuclideanSpace ℝ (Fin 2)) :
    perpLine P₀ (-u) = perpLine P₀ u := by
  ext Q
  simp [inner_neg_left]

/-- Exact Euclidean distance from `Q` to `perpLine P₀ u` when `‖u‖ = 1`. -/
theorem infDist_perpLine_eq {P₀ u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (Q : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist Q (perpLine P₀ u : Set (EuclideanSpace ℝ (Fin 2))) = |⟪u, Q - P₀⟫_ℝ| := by
  set c : ℝ := ⟪u, Q - P₀⟫_ℝ
  set Q₀ : EuclideanSpace ℝ (Fin 2) := Q - c • u
  have hu_sq : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hQ₀_mem : Q₀ ∈ (perpLine P₀ u : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, mem_perpLine_iff,
      show Q₀ - P₀ = (Q - P₀) - c • u by simp only [Q₀]; abel,
      inner_sub_right, real_inner_smul_right, hu_sq, mul_one, sub_self]
  have hdist_Q₀ : dist Q Q₀ = |c| := by
    rw [dist_eq_norm, show Q - Q₀ = c • u by simp only [Q₀]; abel, norm_smul,
      Real.norm_eq_abs, hu, mul_one]
  refine le_antisymm (hdist_Q₀ ▸ Metric.infDist_le_dist_of_mem hQ₀_mem) ?_
  refine (Metric.le_infDist ⟨P₀, self_mem_perpLine P₀ u⟩).mpr fun R hR ↦ ?_
  rw [SetLike.mem_coe, mem_perpLine_iff] at hR
  have horth : ⟪Q - Q₀, Q₀ - R⟫_ℝ = 0 := by
    have hsub : Q₀ - R = (Q - P₀) - c • u - (R - P₀) := by simp only [Q₀]; abel
    rw [show Q - Q₀ = c • u by simp only [Q₀]; abel, hsub, real_inner_smul_left,
      inner_sub_right, inner_sub_right, real_inner_smul_right, hu_sq, mul_one, hR, sub_self,
      sub_zero, mul_zero]
  have hsq : dist Q Q₀ ^ 2 ≤ dist Q R ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show Q - R = (Q - Q₀) + (Q₀ - R) by abel,
      norm_add_sq_real, horth]
    linarith [sq_nonneg ‖Q₀ - R‖]
  rw [← hdist_Q₀]
  exact le_of_sq_le_sq hsq dist_nonneg

/-- The focus--directrix conic locus with focus `F`, directrix `L`, and eccentricity `e`. -/
def focusDirectrixConic (F : EuclideanSpace ℝ (Fin 2))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (e : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {Q | dist Q F = e * Metric.infDist Q L}

/-- Definitional unfolding of `EuclideanGeometry.focusDirectrixConic`. -/
theorem focusDirectrixConic_def (F : EuclideanSpace ℝ (Fin 2))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (e : ℝ) :
    focusDirectrixConic F L e = {Q | dist Q F = e * Metric.infDist Q L} :=
  rfl

/-- Membership characterization of `EuclideanGeometry.focusDirectrixConic`. -/
@[simp, grind =]
theorem mem_focusDirectrixConic_iff {F Q : EuclideanSpace ℝ (Fin 2)}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {e : ℝ} :
    Q ∈ focusDirectrixConic F L e ↔ dist Q F = e * Metric.infDist Q L :=
  Iff.rfl

/-- Affine isometries map focus--directrix conics to focus--directrix conics with the same
eccentricity. -/
theorem focusDirectrixConic_image_affineIsometry
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2)) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (e : ℝ) :
    Φ '' focusDirectrixConic F L e = focusDirectrixConic (Φ F) (L.map Φ.toAffineMap) e := by
  have himg : ((L.map Φ.toAffineMap : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = Φ '' (L : Set (EuclideanSpace ℝ (Fin 2))) := rfl
  have hinf : ∀ Q : EuclideanSpace ℝ (Fin 2),
      Metric.infDist (Φ Q) (Φ '' (L : Set (EuclideanSpace ℝ (Fin 2)))) = Metric.infDist Q L := by
    intro Q
    by_cases hne : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
    · refine le_antisymm ?_ ?_
      · refine (Metric.le_infDist hne).mpr fun R hR ↦ ?_
        rw [← Φ.dist_map Q R]
        exact Metric.infDist_le_dist_of_mem ⟨R, hR, rfl⟩
      · refine (Metric.le_infDist (hne.image Φ)).mpr ?_
        rintro _ ⟨R, hR, rfl⟩
        rw [Φ.dist_map Q R]
        exact Metric.infDist_le_dist_of_mem hR
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  ext P
  simp only [mem_image, mem_focusDirectrixConic_iff]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rw [Φ.dist_map Q F, himg, hinf Q, hQ]
  · intro hP
    refine ⟨Φ.symm P, ?_, Φ.apply_symm_apply P⟩
    have hPQ : Φ (Φ.symm P) = P := Φ.apply_symm_apply P
    calc
      dist (Φ.symm P) F = dist (Φ (Φ.symm P)) (Φ F) := (Φ.dist_map _ _).symm
      _ = dist P (Φ F) := by rw [hPQ]
      _ = e * Metric.infDist P (L.map Φ.toAffineMap) := hP
      _ = e * Metric.infDist (Φ (Φ.symm P)) (Φ '' (L : Set (EuclideanSpace ℝ (Fin 2)))) := by
        rw [himg, hPQ]
      _ = e * Metric.infDist (Φ.symm P) L := by rw [hinf (Φ.symm P)]

private lemma focusDirectrixConic_perpLine_sq_iff {F P₀ u Q : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {e : ℝ} (he : 0 ≤ e) :
    Q ∈ focusDirectrixConic F (perpLine P₀ u) e ↔
      dist Q F ^ 2 = (e * ⟪u, Q - P₀⟫_ℝ) ^ 2 := by
  rw [mem_focusDirectrixConic_iff, infDist_perpLine_eq hu Q]
  have hrhs : 0 ≤ e * |⟪u, Q - P₀⟫_ℝ| := mul_nonneg he (abs_nonneg _)
  rw [← sq_eq_sq₀ dist_nonneg hrhs, mul_pow, sq_abs, mul_pow]

/-- Orthonormal-frame quadratic characterization of an ellipse (`0 < e < 1`). -/
theorem mem_focusDirectrixConic_iff_ellipse {C u Q : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {a e : ℝ} (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1) :
    Q ∈ focusDirectrixConic (C + (e * a) • u) (perpLine (C + (a / e) • u) u) e ↔
      ⟪Q - C, u⟫_ℝ ^ 2 / a ^ 2 +
        ⟪Q - C, rot90 u⟫_ℝ ^ 2 / (a ^ 2 * (1 - e ^ 2)) = 1 := by
  rw [focusDirectrixConic_perpLine_sq_iff hu he0.le]
  set x : ℝ := ⟪Q - C, u⟫_ℝ
  set y : ℝ := ⟪Q - C, rot90 u⟫_ℝ
  have hx : ⟪(Q - C) - (e * a) • u, u⟫_ℝ = x - e * a := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hy : ⟪(Q - C) - (e * a) • u, rot90 u⟫_ℝ = y := by
    rw [inner_sub_left, real_inner_smul_left, inner_self_rot90, mul_zero, sub_zero]
  have hF : dist Q (C + (e * a) • u) ^ 2 = (x - e * a) ^ 2 + y ^ 2 := by
    rw [dist_eq_norm, show Q - (C + (e * a) • u) = (Q - C) - (e * a) • u by abel,
      norm_sq_eq_inner_sq_add_inner_rot90_sq hu, hx, hy]
  have hL : (e * ⟪u, Q - (C + (a / e) • u)⟫_ℝ) ^ 2 = (e * x - a) ^ 2 := by
    have hux : ⟪u, Q - C⟫_ℝ = x := real_inner_comm (Q - C) u
    rw [show Q - (C + (a / e) • u) = (Q - C) - (a / e) • u by abel, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hux]
    have hmul : e * (x - a / e) = e * x - a := by field_simp [he0.ne']
    rw [hmul]
  rw [hF, hL]
  have h1e : 1 - e ^ 2 ≠ 0 := by nlinarith
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  constructor
  · intro h
    have hxy : (1 - e ^ 2) * x ^ 2 + y ^ 2 = a ^ 2 * (1 - e ^ 2) := by linarith
    field_simp [ha2, h1e]
    linarith
  · intro h
    have hxy : (1 - e ^ 2) * x ^ 2 + y ^ 2 = a ^ 2 * (1 - e ^ 2) := by
      field_simp [ha2, h1e] at h
      linarith
    linarith

/-- Reversing the focal-axis unit vector `u ↦ -u` yields the exact same focus--directrix ellipse
locus. -/
theorem focusDirectrixConic_ellipse_neg (C u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    {a e : ℝ} (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1) :
    focusDirectrixConic (C + (e * a) • (-u)) (perpLine (C + (a / e) • (-u)) (-u)) e =
      focusDirectrixConic (C + (e * a) • u) (perpLine (C + (a / e) • u) u) e := by
  ext Q
  have hnu : ‖-u‖ = 1 := by simpa using hu
  rw [mem_focusDirectrixConic_iff_ellipse hnu ha he0 he1,
    mem_focusDirectrixConic_iff_ellipse hu ha he0 he1]
  simp [inner_neg_right]

/-- Orthonormal-frame quadratic characterization of a parabola (`e = 1`). -/
theorem mem_focusDirectrixConic_iff_parabola {V u Q : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (p : ℝ) :
    Q ∈ focusDirectrixConic (V + p • u) (perpLine (V - p • u) u) 1 ↔
      ⟪Q - V, rot90 u⟫_ℝ ^ 2 = 4 * p * ⟪Q - V, u⟫_ℝ := by
  rw [focusDirectrixConic_perpLine_sq_iff hu zero_le_one]
  set x : ℝ := ⟪Q - V, u⟫_ℝ
  set y : ℝ := ⟪Q - V, rot90 u⟫_ℝ
  have hx : ⟪(Q - V) - p • u, u⟫_ℝ = x - p := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hy : ⟪(Q - V) - p • u, rot90 u⟫_ℝ = y := by
    rw [inner_sub_left, real_inner_smul_left, inner_self_rot90, mul_zero, sub_zero]
  have hF : dist Q (V + p • u) ^ 2 = (x - p) ^ 2 + y ^ 2 := by
    rw [dist_eq_norm, show Q - (V + p • u) = (Q - V) - p • u by abel,
      norm_sq_eq_inner_sq_add_inner_rot90_sq hu, hx, hy]
  have hL : (1 * ⟪u, Q - (V - p • u)⟫_ℝ) ^ 2 = (x + p) ^ 2 := by
    have hux : ⟪u, Q - V⟫_ℝ = x := real_inner_comm (Q - V) u
    rw [one_mul, show Q - (V - p • u) = (Q - V) + p • u by abel, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hux]
  rw [hF, hL]
  constructor <;> intro h <;> linarith

/-- Orthonormal-frame quadratic characterization of a hyperbola (`e > 1`). -/
theorem mem_focusDirectrixConic_iff_hyperbola {C u Q : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {a e : ℝ} (ha : 0 < a) (he1 : 1 < e) :
    Q ∈ focusDirectrixConic (C + (e * a) • u) (perpLine (C + (a / e) • u) u) e ↔
      ⟪Q - C, u⟫_ℝ ^ 2 / a ^ 2 -
        ⟪Q - C, rot90 u⟫_ℝ ^ 2 / (a ^ 2 * (e ^ 2 - 1)) = 1 := by
  have he0 : 0 < e := lt_trans zero_lt_one he1
  rw [focusDirectrixConic_perpLine_sq_iff hu he0.le]
  set x : ℝ := ⟪Q - C, u⟫_ℝ
  set y : ℝ := ⟪Q - C, rot90 u⟫_ℝ
  have hx : ⟪(Q - C) - (e * a) • u, u⟫_ℝ = x - e * a := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hy : ⟪(Q - C) - (e * a) • u, rot90 u⟫_ℝ = y := by
    rw [inner_sub_left, real_inner_smul_left, inner_self_rot90, mul_zero, sub_zero]
  have hF : dist Q (C + (e * a) • u) ^ 2 = (x - e * a) ^ 2 + y ^ 2 := by
    rw [dist_eq_norm, show Q - (C + (e * a) • u) = (Q - C) - (e * a) • u by abel,
      norm_sq_eq_inner_sq_add_inner_rot90_sq hu, hx, hy]
  have hL : (e * ⟪u, Q - (C + (a / e) • u)⟫_ℝ) ^ 2 = (e * x - a) ^ 2 := by
    have hux : ⟪u, Q - C⟫_ℝ = x := real_inner_comm (Q - C) u
    rw [show Q - (C + (a / e) • u) = (Q - C) - (a / e) • u by abel, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hux]
    have hmul : e * (x - a / e) = e * x - a := by field_simp [he0.ne']
    rw [hmul]
  rw [hF, hL]
  have he2 : e ^ 2 - 1 ≠ 0 := by nlinarith
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  constructor
  · intro h
    have hxy : (e ^ 2 - 1) * x ^ 2 - y ^ 2 = a ^ 2 * (e ^ 2 - 1) := by linarith
    field_simp [ha2, he2]
    linarith
  · intro h
    have hxy : (e ^ 2 - 1) * x ^ 2 - y ^ 2 = a ^ 2 * (e ^ 2 - 1) := by
      field_simp [ha2, he2] at h
      linarith
    linarith

/-- Reversing the transverse-axis unit vector `u ↦ -u` yields the exact same focus--directrix
hyperbola locus. -/
theorem focusDirectrixConic_hyperbola_neg (C u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    {a e : ℝ} (ha : 0 < a) (he1 : 1 < e) :
    focusDirectrixConic (C + (e * a) • (-u)) (perpLine (C + (a / e) • (-u)) (-u)) e =
      focusDirectrixConic (C + (e * a) • u) (perpLine (C + (a / e) • u) u) e := by
  ext Q
  have hnu : ‖-u‖ = 1 := by simpa using hu
  rw [mem_focusDirectrixConic_iff_hyperbola hnu ha he1,
    mem_focusDirectrixConic_iff_hyperbola hu ha he1]
  simp [inner_neg_right]

end FocusDirectrix

section PolarAndArcLength

private lemma hasDerivAt_frameVec (u v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.cos t • u + Real.sin t • v)
      ((-Real.sin θ) • u + Real.cos θ • v) θ :=
  ((Real.hasDerivAt_cos θ).smul_const u).add ((Real.hasDerivAt_sin θ).smul_const v)

private lemma norm_frameVec {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (θ : ℝ) :
    ‖Real.cos θ • u + Real.sin θ • v‖ = 1 := by
  have horth : ⟪Real.cos θ • u, Real.sin θ • v⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero]
  have hsq : ‖Real.cos θ • u + Real.sin θ • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu, hv, mul_one, mul_one, sq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • v)]

private lemma norm_frameVecDeriv {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (θ : ℝ) :
    ‖(-Real.sin θ) • u + Real.cos θ • v‖ = 1 := by
  have horth : ⟪(-Real.sin θ) • u, Real.cos θ • v⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero]
  have hsq : ‖(-Real.sin θ) • u + Real.cos θ • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu, hv, mul_one, mul_one, sq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg ((-Real.sin θ) • u + Real.cos θ • v)]

private lemma inner_frameVec_frameVecDeriv {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (θ : ℝ) :
    ⟪Real.cos θ • u + Real.sin θ • v, (-Real.sin θ) • u + Real.cos θ • v⟫_ℝ = 0 := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, huv, hvu]
  ring

private lemma norm_radial_vel_sq {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (r r' θ : ℝ) :
    ‖r' • (Real.cos θ • u + Real.sin θ • v) +
        r • ((-Real.sin θ) • u + Real.cos θ • v)‖ ^ 2 = r ^ 2 + r' ^ 2 := by
  have horth : ⟪r' • (Real.cos θ • u + Real.sin θ • v),
      r • ((-Real.sin θ) • u + Real.cos θ • v)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_frameVec_frameVecDeriv hu hv huv θ,
      mul_zero, mul_zero]
  rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_frameVec hu hv huv θ, norm_frameVecDeriv hu hv huv θ, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- Focus-centered polar conic curve `θ ↦ F + (d * e / (1 + e * cos θ)) • (cos θ • u + sin θ • v)`
in an orthonormal frame `(u, v)`. -/
noncomputable def polarConicCurve (F u v : EuclideanSpace ℝ (Fin 2)) (d e θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  F + (d * e / (1 + e * Real.cos θ)) • (Real.cos θ • u + Real.sin θ • v)

/-- Definitional unfolding of `EuclideanGeometry.polarConicCurve`. -/
theorem polarConicCurve_def (F u v : EuclideanSpace ℝ (Fin 2)) (d e θ : ℝ) :
    polarConicCurve F u v d e θ =
      F + (d * e / (1 + e * Real.cos θ)) • (Real.cos θ • u + Real.sin θ • v) :=
  rfl

/-- Polar circle curve `θ ↦ C + R • (cos θ • u + sin θ • v)` in an orthonormal frame `(u, v)`. -/
noncomputable def polarCircleCurve (C u v : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  C + R • (Real.cos θ • u + Real.sin θ • v)

/-- Definitional unfolding of `EuclideanGeometry.polarCircleCurve`. -/
theorem polarCircleCurve_def (C u v : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    polarCircleCurve C u v R θ = C + R • (Real.cos θ • u + Real.sin θ • v) :=
  rfl

/-- Every point on `polarConicCurve F u v d e` with `1 + e * cos θ > 0` lies on the
focus--directrix conic with focus `F` and directrix `perpLine (F + d • u) u`. -/
theorem mem_focusDirectrixConic_polarConicCurve {F u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) {d e θ : ℝ}
    (hd : 0 < d) (he : 0 < e) (hden : 0 < 1 + e * Real.cos θ) :
    polarConicCurve F u v d e θ ∈ focusDirectrixConic F (perpLine (F + d • u) u) e := by
  rw [polarConicCurve_def, mem_focusDirectrixConic_iff, infDist_perpLine_eq hu]
  set r : ℝ := d * e / (1 + e * Real.cos θ)
  have hr_pos : 0 < r := div_pos (mul_pos hd he) hden
  have hw_norm : ‖Real.cos θ • u + Real.sin θ • v‖ = 1 := norm_frameVec hu hv huv θ
  have hdist : dist (F + r • (Real.cos θ • u + Real.sin θ • v)) F = r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
      hw_norm, mul_one]
  have hu_sq : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hinner : ⟪u, (F + r • (Real.cos θ • u + Real.sin θ • v)) - (F + d • u)⟫_ℝ = -(r / e) := by
    rw [show (F + r • (Real.cos θ • u + Real.sin θ • v)) - (F + d • u) =
        (r * Real.cos θ - d) • u + (r * Real.sin θ) • v by
      rw [smul_add, smul_smul, smul_smul, sub_smul]; abel,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hu_sq, huv, mul_one,
      mul_zero, add_zero]
    dsimp only [r]
    field_simp [hden.ne', he.ne']
    ring
  rw [hdist, hinner, abs_neg, abs_of_pos (div_pos hr_pos he), mul_div_cancel₀ _ he.ne']

/-- Every point on `polarCircleCurve C u v R` with `0 ≤ R` lies on `Metric.sphere C R`. -/
theorem mem_sphere_polarCircleCurve {C u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    polarCircleCurve C u v R θ ∈ Metric.sphere C R := by
  rw [polarCircleCurve_def, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hR, norm_frameVec hu hv huv θ, mul_one]

/-- Derivative of `polarConicCurve F u v d e` at `θ` when `1 + e * cos θ ≠ 0`. -/
theorem hasDerivAt_polarConicCurve (F u v : EuclideanSpace ℝ (Fin 2)) (d e θ : ℝ)
    (hden : 1 + e * Real.cos θ ≠ 0) :
    HasDerivAt (polarConicCurve F u v d e)
      ((d * e ^ 2 * Real.sin θ / (1 + e * Real.cos θ) ^ 2) •
          (Real.cos θ • u + Real.sin θ • v) +
        (d * e / (1 + e * Real.cos θ)) • ((-Real.sin θ) • u + Real.cos θ • v)) θ := by
  have hrad : HasDerivAt (fun t : ℝ ↦ d * e / (1 + e * Real.cos t))
      (d * e ^ 2 * Real.sin θ / (1 + e * Real.cos θ) ^ 2) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + e * Real.cos t) (-(e * Real.sin θ)) θ := by
      simpa using ((Real.hasDerivAt_cos θ).const_mul e).const_add (1 : ℝ)
    convert (h1.inv hden).const_mul (d * e) using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp [hden]
  have hfn : (fun t : ℝ ↦ F + (d * e / (1 + e * Real.cos t)) •
      (Real.cos t • u + Real.sin t • v)) = polarConicCurve F u v d e := rfl
  rw [← hfn]
  convert (hrad.smul (hasDerivAt_frameVec u v θ)).const_add F using 1
  abel

/-- Velocity norm of `polarConicCurve F u v d e` when `1 + e * cos θ > 0`, `0 ≤ d`, and `0 ≤ e`. -/
theorem norm_deriv_polarConicCurve_eq {F u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) {d e θ : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hden : 0 < 1 + e * Real.cos θ) :
    ‖deriv (polarConicCurve F u v d e) θ‖ =
      d * e * Real.sqrt (1 + 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 2 := by
  rw [(hasDerivAt_polarConicCurve F u v d e θ hden.ne').deriv]
  set r : ℝ := d * e / (1 + e * Real.cos θ)
  set r' : ℝ := d * e ^ 2 * Real.sin θ / (1 + e * Real.cos θ) ^ 2
  set lhs := ‖r' • (Real.cos θ • u + Real.sin θ • v) +
    r • ((-Real.sin θ) • u + Real.cos θ • v)‖
  set rhs := d * e * Real.sqrt (1 + 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 2
  have hsq : lhs ^ 2 = rhs ^ 2 := by
    dsimp only [lhs]
    rw [norm_radial_vel_sq hu hv huv r r' θ]
    have hradicand : 0 ≤ 1 + 2 * e * Real.cos θ + e ^ 2 := by
      nlinarith [sq_nonneg (1 + e * Real.cos θ), sq_nonneg (e * Real.sin θ),
        Real.sin_sq_add_cos_sq θ]
    dsimp only [rhs]
    have hnum : (d * e * Real.sqrt (1 + 2 * e * Real.cos θ + e ^ 2)) ^ 2 =
        d ^ 2 * e ^ 2 * (1 + 2 * e * Real.cos θ + e ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hradicand, mul_pow]
    dsimp only [r, r']
    rw [div_pow, div_pow, div_pow, hnum]
    field_simp [hden.ne']
    linear_combination d ^ 2 * e ^ 4 * (Real.sin_sq_add_cos_sq θ)
  have hrhs_nonneg : 0 ≤ rhs := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq

/-- Derivative of `polarCircleCurve C u v R` at `θ`. -/
theorem hasDerivAt_polarCircleCurve (C u v : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    HasDerivAt (polarCircleCurve C u v R) (R • ((-Real.sin θ) • u + Real.cos θ • v)) θ := by
  have hfn : (fun t : ℝ ↦ C + R • (Real.cos t • u + Real.sin t • v)) =
      polarCircleCurve C u v R := rfl
  rw [← hfn]
  exact ((hasDerivAt_frameVec u v θ).const_smul R).const_add C

/-- Velocity norm of `polarCircleCurve C u v R` for `0 ≤ R`. -/
theorem norm_deriv_polarCircleCurve_eq {C u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖deriv (polarCircleCurve C u v R) θ‖ = R := by
  rw [(hasDerivAt_polarCircleCurve C u v R θ).deriv, norm_smul, Real.norm_of_nonneg hR,
    norm_frameVecDeriv hu hv huv θ, mul_one]

/-- Euclidean arc length of a curve `γ : ℝ → E` over `[t₁, t₂]`. -/
noncomputable def curveArcLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, ‖deriv γ t‖

/-- Definitional unfolding of `EuclideanGeometry.curveArcLength`. -/
theorem curveArcLength_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (t₁ t₂ : ℝ) :
    curveArcLength γ t₁ t₂ = ∫ t in t₁..t₂, ‖deriv γ t‖ :=
  rfl

/-- Arc length over `[t₁, t₂]` with `t₁ ≤ t₂` is nonnegative. -/
theorem curveArcLength_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    0 ≤ curveArcLength γ t₁ t₂ :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _

/-- Arc length is invariant under ambient translations and linear isometries. -/
theorem curveArcLength_const_add_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p₀ : F) (R : E ≃ₗᵢ[ℝ] F) (γ : ℝ → E) (t₁ t₂ : ℝ) :
    curveArcLength (fun t ↦ p₀ + R (γ t)) t₁ t₂ = curveArcLength γ t₁ t₂ := by
  rw [curveArcLength_def, curveArcLength_def]
  congr 1
  ext t
  let Rclm : E →L[ℝ] F := { toLinearMap := R.toLinearMap, cont := R.continuous }
  let RsymmClm : F →L[ℝ] E := { toLinearMap := R.symm.toLinearMap, cont := R.symm.continuous }
  by_cases hdiff : DifferentiableAt ℝ γ t
  · have hd : HasDerivAt (fun s ↦ p₀ + R (γ s)) (R (deriv γ t)) t :=
      (Rclm.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).const_add p₀
    rw [hd.deriv, R.norm_map]
  · have hndiff : ¬DifferentiableAt ℝ (fun s ↦ p₀ + R (γ s)) t := fun h ↦ hdiff <| by
      rw [show γ = fun s ↦ R.symm ((p₀ + R (γ s)) - p₀) from
        funext fun s ↦ by rw [add_sub_cancel_left, R.symm_apply_apply]]
      exact RsymmClm.differentiableAt.comp t (h.sub (differentiableAt_const p₀))
    rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff]
    simp only [norm_zero]

/-- Arc length scales homogeneously under nonnegative scalar dilation `s ≥ 0`. -/
theorem curveArcLength_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 ≤ s) (γ : ℝ → E) (t₁ t₂ : ℝ) :
    curveArcLength (fun t ↦ s • γ t) t₁ t₂ = s * curveArcLength γ t₁ t₂ := by
  rw [curveArcLength_def, curveArcLength_def, ← intervalIntegral.integral_const_mul]
  congr 1
  ext t
  by_cases hdiff : DifferentiableAt ℝ γ t
  · have hd : deriv (fun u ↦ s • γ u) t = s • deriv γ t :=
      (hdiff.hasDerivAt.const_smul s).deriv
    rw [hd, norm_smul, Real.norm_of_nonneg hs]
  · by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_smul, deriv_const', norm_zero, zero_mul]
    · have hndiff : ¬DifferentiableAt ℝ (fun u ↦ s • γ u) t := fun h ↦ hdiff <| by
        rw [show γ = fun u ↦ s⁻¹ • (s • γ u) from
          funext fun u ↦ by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]]
        exact h.const_smul s⁻¹
      rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff,
        norm_zero, mul_zero]

/-- Arc length is invariant under parameter reversal `t ↦ -t`. -/
theorem curveArcLength_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (t₁ t₂ : ℝ) :
    curveArcLength (fun t ↦ γ (-t)) (-t₂) (-t₁) = curveArcLength γ t₁ t₂ := by
  rw [curveArcLength_def, curveArcLength_def]
  have hint : ∫ t in (-t₂)..(-t₁), ‖deriv (fun s ↦ γ (-s)) t‖ =
      ∫ t in (-t₂)..(-t₁), ‖deriv γ (-t)‖ := by
    congr 1
    ext t
    rw [deriv_comp_neg, norm_neg]
  have hcomp : ∫ t in (-t₂)..(-t₁), ‖deriv γ (-t)‖ = ∫ t in t₁..t₂, ‖deriv γ t‖ := by
    simpa using intervalIntegral.integral_comp_neg (fun t ↦ ‖deriv γ t‖) (a := -t₂) (b := -t₁)
  rw [hint, hcomp]

/-- Exact polar arc-length integral for `polarConicCurve F u v d e` over `[t₁, t₂]`. -/
theorem curveArcLength_polarConicCurve {F u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) {d e t₁ t₂ : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (ht : t₁ ≤ t₂)
    (hden : ∀ θ ∈ Icc t₁ t₂, 0 < 1 + e * Real.cos θ) :
    curveArcLength (polarConicCurve F u v d e) t₁ t₂ =
      d * e * ∫ θ in t₁..t₂, Real.sqrt (1 + 2 * e * Real.cos θ + e ^ 2) /
        (1 + e * Real.cos θ) ^ 2 := by
  rw [curveArcLength_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le ht] at hθ
  rw [norm_deriv_polarConicCurve_eq hu hv huv hd he (hden θ hθ)]
  ring

/-- Exact Euclidean arc length of `polarCircleCurve C u v R` over `[t₁, t₂]` (`0 ≤ R`). -/
theorem curveArcLength_polarCircleCurve {C u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) {R : ℝ}
    (hR : 0 ≤ R) (t₁ t₂ : ℝ) :
    curveArcLength (polarCircleCurve C u v R) t₁ t₂ = R * (t₂ - t₁) := by
  rw [curveArcLength_def]
  have hcon : ∫ θ in t₁..t₂, ‖deriv (polarCircleCurve C u v R) θ‖ = ∫ _ in t₁..t₂, R :=
    intervalIntegral.integral_congr fun θ _ ↦ norm_deriv_polarCircleCurve_eq hu hv huv hR θ
  rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

end PolarAndArcLength

section Witnesses

private lemma norm_basisFun_zero :
    ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0

private lemma norm_basisFun_one :
    ‖EuclideanSpace.basisFun (Fin 2) ℝ 1‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1

private lemma inner_basisFun_zero_one :
    ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ = 0 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (by decide)

/-- Positive focus--directrix membership witness: the origin `(0, 0)` lies on the standard
parabola with focus `(1, 0)`, directrix `perpLine (-1, 0) (1, 0)`, and eccentricity `1`. -/
theorem mem_focusDirectrixConic_witness :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      focusDirectrixConic (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (perpLine (-(EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 := by
  have hpar := mem_focusDirectrixConic_iff_parabola (V := (0 : EuclideanSpace ℝ (Fin 2)))
    (Q := (0 : EuclideanSpace ℝ (Fin 2))) norm_basisFun_zero 1
  simp only [zero_add, one_smul, zero_sub] at hpar
  rw [hpar]
  simp

/-- Negative focus--directrix membership witness: `(-1, 0)` lies on `perpLine (-1, 0) (1, 0)`
at distance `2` from `(1, 0)` and hence does not lie on the parabola. -/
theorem not_mem_focusDirectrixConic_witness :
    -(EuclideanSpace.basisFun (Fin 2) ℝ 0) ∉
      focusDirectrixConic (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (perpLine (-(EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 := by
  set e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hdiff : (-e0) - e0 = (-2 : ℝ) • e0 := by
    ext i
    simp
    ring
  rw [mem_focusDirectrixConic_iff, infDist_perpLine_eq norm_basisFun_zero, sub_self,
    inner_zero_right, abs_zero, mul_zero, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
    norm_basisFun_zero]
  norm_num

/-- Concrete circular arc-length witness: a unit circle arc over `[0, π]` has length `π`. -/
theorem curveArcLength_polarCircleCurve_witness :
    curveArcLength
      (polarCircleCurve 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1) 0 π = π := by
  rw [curveArcLength_polarCircleCurve norm_basisFun_zero norm_basisFun_one
    inner_basisFun_zero_one zero_le_one 0 π]
  ring

end Witnesses

end EuclideanGeometry
