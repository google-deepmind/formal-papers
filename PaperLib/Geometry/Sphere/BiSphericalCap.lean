module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.LinearAlgebra.Projectivization.ChordalMetric
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel

/-!
# Projective Sine Distance, Bi-Spherical Caps, Optimal Coverings, and Haar Measure Bounds

Projective sine distance `Projectivization.sineDist` on `ℙ ℝ V`, sharp projective Lipschitz
constant `Projectivization.projLipschitzConst`, open bi-spherical caps `Metric.biSphericalCap`,
optimal `O_d(η^{-d})` covering of `S^d`, `SO(d)` Haar pushforward to `uniformSphereMeasure`,
and the exact constant-`1` cap measure upper bound `η ^ d`.

## Main declarations

- `InnerProductGeometry`: `two_mul_min_norm_mul_sin_half_angle_le_norm_sub`,
  `two_mul_min_norm_mul_sin_half_min_angle_le_norm_sub`.
- `Projectivization`: `sineDist`, `sineDist_def`, `sineDist_mk`, `sineDist_nonneg`,
  `sineDist_le_one`, `sineDist_self`, `sineDist_comm`, `sineDist_eq_zero_iff`,
  `sineDist_pos_of_ne`, `sineDist_eq_sqrt_one_sub_sq_inner`,
  `sineDist_eq_sqrt_one_sub_sq_inner_of_norm_eq_one`, `sineDist_eq_norm_sub_proj_div`,
  `sineDist_le_norm_sub_smul_div`, `sineDist_triangle`, `sineDist_linearIsometryEquiv`,
  `sineDist_le_chordalDist`, `norm_sub_le_sqrt_two_mul_sineDist`,
  `chordalDist_le_sqrt_two_mul_sineDist`, `min_norm_mul_sineDist_le_norm_sub`,
  `projLipschitzConst`, `projLipschitzConst_def`, `sineDist_map_le_opNorm_mul_opNorm_inv`,
  `projLipschitzConst_nonneg`, `projLipschitzConst_le_opNorm_mul_opNorm_inv`,
  `sineDist_map_le_projLipschitzConst_mul`,
  `projLipschitzConst_linearIsometryEquiv_eq_one_of_nontrivial`,
  `projLipschitzConst_linearIsometryEquiv_eq_one`, plus `ℝ²`/`ℝ³` examples.
- `Metric`: `biSphericalCap`, `biSphericalCap_def`, `mem_biSphericalCap_iff`, `biSphericalCap_neg`,
  `neg_mem_biSphericalCap_iff`, `isOpen_biSphericalCap`, `measurableSet_biSphericalCap`,
  `biSphericalCap_eq_union_openSphericalCap`, `biSphericalCap_subset_union_closedSphericalCap`,
  `exists_finset_biSphericalCap_cover`, plus `ℝ²`/`ℝ³` cap examples.
- `Matrix.SpecialOrthogonalGroup` & `MeasureTheory`: `map_actSphere_haarProbMeasure`,
  `uniformSphereMeasure_real_biSphericalCap_le`, `uniformSphereMeasure_biSphericalCap_le`,
  `haarProbMeasure_real_sineDist_actSphere_lt_le`, `haarProbMeasure_sineDist_actSphere_lt_le`,
  `haarProbMeasure_real_sineDist_actSphere_fin_three_le`.

## References

* Victor Shirandami, *Dense Forests Constructed from Grids*, arXiv:2303.14719 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization RealInnerProductSpace ENNReal

/-! ### Elementary Half-Angle Distance Bounds -/

namespace InnerProductGeometry

section HalfAngleBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Elementary half-angle lower bound: `2 * min ‖a‖ ‖b‖ * sin (angle a b / 2) ≤ ‖a - b‖`. -/
theorem two_mul_min_norm_mul_sin_half_angle_le_norm_sub (a b : V) :
    2 * min ‖a‖ ‖b‖ * Real.sin (angle a b / 2) ≤ ‖a - b‖ := by
  have hsin : 0 ≤ Real.sin (angle a b / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (angle_nonneg a b) zero_le_two)
      (by linarith [angle_le_pi a b, Real.pi_pos])
  have hmin : 0 ≤ min ‖a‖ ‖b‖ := le_min (norm_nonneg a) (norm_nonneg b)
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg (a - b)), norm_sub_sq_real,
    ← cos_angle_mul_norm_mul_norm a b]
  have hcos : Real.cos (angle a b) = 1 - 2 * Real.sin (angle a b / 2) ^ 2 := by
    conv_lhs => rw [show angle a b = 2 * (angle a b / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (angle a b / 2)]
  have hmin_sq : (min ‖a‖ ‖b‖) ^ 2 ≤ ‖a‖ * ‖b‖ := by
    rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin (norm_nonneg a)
  rw [hcos]; nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (Real.sin (angle a b / 2))]

/-- Projective half-angle lower bound:
`2 * min ‖a‖ ‖b‖ * sin (min (angle a b) (π - angle a b) / 2) ≤ ‖a - b‖`. -/
theorem two_mul_min_norm_mul_sin_half_min_angle_le_norm_sub (a b : V) :
    2 * min ‖a‖ ‖b‖ * Real.sin (min (angle a b) (Real.pi - angle a b) / 2) ≤ ‖a - b‖ := by
  have hmin : 0 ≤ min ‖a‖ ‖b‖ := le_min (norm_nonneg a) (norm_nonneg b)
  have hnonneg : 0 ≤ min (angle a b) (Real.pi - angle a b) / 2 :=
    div_nonneg (le_min (angle_nonneg a b) (sub_nonneg.mpr (angle_le_pi a b))) zero_le_two
  have hsin_le :
      Real.sin (min (angle a b) (Real.pi - angle a b) / 2) ≤ Real.sin (angle a b / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [angle_le_pi a b]) (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  exact (mul_le_mul_of_nonneg_left hsin_le (by positivity)).trans
    (two_mul_min_norm_mul_sin_half_angle_le_norm_sub a b)

end HalfAngleBounds

end InnerProductGeometry

/-! ### Projective Sine Distance on `ℙ ℝ V` -/

namespace Projectivization

section SineDist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma sin_angle_smul_left {t : ℝ} (ht : t ≠ 0) (u v : V) :
    Real.sin (InnerProductGeometry.angle (t • u) v) =
      Real.sin (InnerProductGeometry.angle u v) := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [InnerProductGeometry.angle_smul_left_of_neg u v h, InnerProductGeometry.angle_neg_left,
      Real.sin_pi_sub]
  · rw [InnerProductGeometry.angle_smul_left_of_pos u v h]

private lemma sin_angle_smul_right {t : ℝ} (ht : t ≠ 0) (u v : V) :
    Real.sin (InnerProductGeometry.angle u (t • v)) =
      Real.sin (InnerProductGeometry.angle u v) := by
  rw [InnerProductGeometry.angle_comm, sin_angle_smul_left ht, InnerProductGeometry.angle_comm]

/-- The projective sine distance `d_sin([u], [v]) = sin (angle u v)` on the real projectivization
`ℙ ℝ V` of a real inner product space `V`. -/
noncomputable def sineDist (x y : ℙ ℝ V) : ℝ :=
  Projectivization.lift
    (fun u ↦ Projectivization.lift
      (fun v ↦ Real.sin (InnerProductGeometry.angle (u : V) (v : V)))
      (fun v₁ _ t hv ↦ by
        have ht : t ≠ 0 := by rintro rfl; exact v₁.property (by simpa using hv)
        rw [hv, sin_angle_smul_right ht]) y)
    (fun u₁ _ t hu ↦ by
      have ht : t ≠ 0 := by rintro rfl; exact u₁.property (by simpa using hu)
      induction y using Projectivization.ind with | h v hv =>
      simp only [Projectivization.lift_mk, hu, sin_angle_smul_left ht]) x

/-- Unfolding equation for `Projectivization.sineDist` in terms of chosen representatives. -/
theorem sineDist_def (x y : ℙ ℝ V) :
    x.sineDist y = Real.sin (InnerProductGeometry.angle x.rep y.rep) := by
  conv_lhs => rw [← x.mk_rep, ← y.mk_rep]
  rfl

/-- Evaluation of `Projectivization.sineDist` on projective classes `mk ℝ u hu` and `mk ℝ v hv`. -/
@[simp, grind =]
theorem sineDist_mk (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    (mk ℝ u hu).sineDist (mk ℝ v hv) = Real.sin (InnerProductGeometry.angle u v) := by rfl

/-- The projective sine distance is nonnegative. -/
theorem sineDist_nonneg (x y : ℙ ℝ V) : 0 ≤ x.sineDist y :=
  sineDist_def x y ▸ InnerProductGeometry.sin_angle_nonneg x.rep y.rep

/-- The projective sine distance is at most `1`. -/
theorem sineDist_le_one (x y : ℙ ℝ V) : x.sineDist y ≤ 1 :=
  sineDist_def x y ▸ Real.sin_le_one _

/-- The projective sine distance from a point to itself is `0`. -/
@[simp]
theorem sineDist_self (x : ℙ ℝ V) : x.sineDist x = 0 := by
  rw [sineDist_def, InnerProductGeometry.angle_self x.rep_ne_zero, Real.sin_zero]

/-- The projective sine distance is symmetric. -/
theorem sineDist_comm (x y : ℙ ℝ V) : x.sineDist y = y.sineDist x := by
  rw [sineDist_def, sineDist_def, InnerProductGeometry.angle_comm]

/-- The projective sine distance vanishes if and only if the two projective points coincide. -/
@[simp, grind =]
theorem sineDist_eq_zero_iff (x y : ℙ ℝ V) : x.sineDist y = 0 ↔ x = y := by
  induction x using ind with | h u hu =>
  induction y using ind with | h v hv =>
  rw [sineDist_mk, InnerProductGeometry.sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi,
    InnerProductGeometry.angle_eq_zero_iff, InnerProductGeometry.angle_eq_pi_iff, mk_eq_mk_iff']
  refine ⟨?_, ?_⟩
  · rintro (⟨-, r, hr, rfl⟩ | ⟨-, r, hr, rfl⟩) <;>
      exact ⟨r⁻¹, by rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]⟩
  · rintro ⟨a, rfl⟩
    have ha : a ≠ 0 := by rintro rfl; exact hu (zero_smul ℝ v)
    rcases lt_or_gt_of_ne ha with h | h
    · exact Or.inr ⟨hu, a⁻¹, inv_lt_zero.mpr h, by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
    · exact Or.inl ⟨hu, a⁻¹, inv_pos.mpr h, by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]⟩

/-- Distinct points of `ℙ ℝ V` have strictly positive projective sine distance. -/
theorem sineDist_pos_of_ne {x y : ℙ ℝ V} (hxy : x ≠ y) : 0 < x.sineDist y :=
  lt_of_le_of_ne (sineDist_nonneg x y) (Ne.symm (mt (sineDist_eq_zero_iff x y).mp hxy))

/-- Inner-product square-root formula: `d_sin([u], [v]) = √(1 - ⟪u, v⟫^2 / (‖u‖^2 * ‖v‖^2))`. -/
theorem sineDist_eq_sqrt_one_sub_sq_inner {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    (mk ℝ u hu).sineDist (mk ℝ v hv) = Real.sqrt (1 - ⟪u, v⟫ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)) := by
  rw [sineDist_mk, ← Real.sqrt_sq (InnerProductGeometry.sin_angle_nonneg u v), Real.sin_sq,
    InnerProductGeometry.cos_angle, div_pow, mul_pow]

/-- Unit-vector square-root formula: `d_sin([u], [v]) = √(1 - ⟪u, v⟫^2)` for `‖u‖ = ‖v‖ = 1`. -/
theorem sineDist_eq_sqrt_one_sub_sq_inner_of_norm_eq_one {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) :
    (mk ℝ u hu).sineDist (mk ℝ v hv) = Real.sqrt (1 - ⟪u, v⟫ ^ 2) := by
  rw [sineDist_eq_sqrt_one_sub_sq_inner hu hv, hu1, hv1, one_pow, mul_one, div_one]

/-- Orthogonal projection formula: `d_sin([u], [v]) = ‖u - (⟪u, v⟫ / ‖v‖^2) • v‖ / ‖u‖`. -/
theorem sineDist_eq_norm_sub_proj_div {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    (mk ℝ u hu).sineDist (mk ℝ v hv) = ‖u - (⟪u, v⟫ / ‖v‖ ^ 2) • v‖ / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [← sq_eq_sq₀ (sineDist_nonneg _ _) (div_nonneg (norm_nonneg _) hu_pos.le),
    sineDist_eq_sqrt_one_sub_sq_inner hu hv, div_pow, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : 0 ≤ 1 - ⟪u, v⟫ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rw [Real.sq_sqrt h1]; field_simp [hu_pos.ne', hv_pos.ne']; ring

/-- Variational upper bound: for every `c : ℝ`, `d_sin([u], [v]) ≤ ‖u - c • v‖ / ‖u‖`. -/
theorem sineDist_le_norm_sub_smul_div {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (c : ℝ) :
    (mk ℝ u hu).sineDist (mk ℝ v hv) ≤ ‖u - c • v‖ / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [sineDist_eq_norm_sub_proj_div hu hv]
  refine div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_) hu_pos.le
  have hdecomp : u - c • v = (u - (⟪u, v⟫ / ‖v‖ ^ 2) • v) + ((⟪u, v⟫ / ‖v‖ ^ 2 - c) • v) := by
    rw [sub_smul]; abel
  have horth : ⟪u - (⟪u, v⟫ / ‖v‖ ^ 2) • v, (⟪u, v⟫ / ‖v‖ ^ 2 - c) • v⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; field_simp [hv_pos.ne']; ring
  rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖(⟪u, v⟫ / ‖v‖ ^ 2 - c) • v‖]

/-- The projective sine distance satisfies the triangle inequality. -/
theorem sineDist_triangle (x y z : ℙ ℝ V) : x.sineDist z ≤ x.sineDist y + y.sineDist z := by
  let u := x.unitRep; let v := y.unitRep; let w := z.unitRep
  have hu1 : ‖u‖ = 1 := x.norm_unitRep
  have hv1 : ‖v‖ = 1 := y.norm_unitRep
  have hw1 : ‖w‖ = 1 := z.norm_unitRep
  have hxy : x.sineDist y = ‖u - ⟪u, v⟫ • v‖ := by
    rw [← x.mk_unitRep, ← y.mk_unitRep, sineDist_eq_norm_sub_proj_div x.unitRep_ne_zero
      y.unitRep_ne_zero, hu1, hv1, one_pow, div_one, div_one]
  have hyz : y.sineDist z = ‖v - ⟪v, w⟫ • w‖ := by
    rw [← y.mk_unitRep, ← z.mk_unitRep, sineDist_eq_norm_sub_proj_div y.unitRep_ne_zero
      z.unitRep_ne_zero, hv1, hw1, one_pow, div_one, div_one]
  have huv_le : |⟪u, v⟫| ≤ 1 := by simpa only [hu1, hv1, mul_one] using abs_real_inner_le_norm u v
  have hdecomp : u - (⟪u, v⟫ * ⟪v, w⟫) • w = (u - ⟪u, v⟫ • v) + ⟪u, v⟫ • (v - ⟪v, w⟫ • w) := by
    rw [smul_sub, smul_smul]; abel
  calc x.sineDist z
      = (mk ℝ u x.unitRep_ne_zero).sineDist (mk ℝ w z.unitRep_ne_zero) := by
        rw [x.mk_unitRep, z.mk_unitRep]
    _ ≤ ‖u - (⟪u, v⟫ * ⟪v, w⟫) • w‖ / ‖u‖ :=
        sineDist_le_norm_sub_smul_div x.unitRep_ne_zero z.unitRep_ne_zero (⟪u, v⟫ * ⟪v, w⟫)
    _ = ‖(u - ⟪u, v⟫ • v) + ⟪u, v⟫ • (v - ⟪v, w⟫ • w)‖ := by rw [hdecomp, hu1, div_one]
    _ ≤ ‖u - ⟪u, v⟫ • v‖ + |⟪u, v⟫| * ‖v - ⟪v, w⟫ • w‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ‖u - ⟪u, v⟫ • v‖ + 1 * ‖v - ⟪v, w⟫ • w‖ := by gcongr
    _ = x.sineDist y + y.sineDist z := by rw [one_mul, hxy, hyz]

/-- Any real linear isometric equivalence `e : V ≃ₗᵢ[ℝ] W` preserves `Projectivization.sineDist`. -/
theorem sineDist_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (x y : ℙ ℝ V) :
    (map e.toLinearEquiv.toLinearMap e.injective x).sineDist
      (map e.toLinearEquiv.toLinearMap e.injective y) = x.sineDist y := by
  induction x using ind with | h u hu =>
  induction y using ind with | h v hv =>
  simp only [map_mk, sineDist_mk]; exact congrArg Real.sin (e.toLinearIsometry.angle_map u v)

/-- The projective sine distance is bounded above by the projective chordal distance. -/
theorem sineDist_le_chordalDist (x y : ℙ ℝ V) : x.sineDist y ≤ x.chordalDist y := by
  obtain ⟨ζ, hζ1, hchord⟩ := exists_unit_scalar_chordalDist_eq x y
  have hζu0 : ζ • x.unitRep ≠ 0 :=
    smul_ne_zero (norm_ne_zero_iff.mp (hζ1.symm ▸ one_ne_zero)) x.unitRep_ne_zero
  have hmk : mk ℝ (ζ • x.unitRep) hζu0 = x :=
    ((mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨ζ, rfl⟩).trans x.mk_unitRep
  calc x.sineDist y
      = (mk ℝ (ζ • x.unitRep) hζu0).sineDist (mk ℝ y.unitRep y.unitRep_ne_zero) := by
        rw [hmk, y.mk_unitRep]
    _ ≤ ‖ζ • x.unitRep - (1 : ℝ) • y.unitRep‖ / ‖ζ • x.unitRep‖ :=
        sineDist_le_norm_sub_smul_div hζu0 y.unitRep_ne_zero 1
    _ = x.chordalDist y := by
        rw [one_smul, norm_smul, hζ1, x.norm_unitRep, mul_one, div_one, hchord]

/-- For unit vectors `u, v` with `0 ≤ ⟪u, v⟫`, `‖u - v‖ ≤ √2 * d_sin([u], [v])`. -/
theorem norm_sub_le_sqrt_two_mul_sineDist {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) (hinn : 0 ≤ ⟪u, v⟫) :
    ‖u - v‖ ≤ Real.sqrt 2 * (mk ℝ u hu).sineDist (mk ℝ v hv) := by
  have hinn_le : ⟪u, v⟫ ≤ 1 := by simpa only [hu1, hv1, mul_one] using real_inner_le_norm u v
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (sineDist_nonneg _ _)),
    mul_pow, Real.sq_sqrt zero_le_two, sineDist_eq_sqrt_one_sub_sq_inner_of_norm_eq_one hu hv hu1
      hv1, Real.sq_sqrt (by nlinarith), norm_sub_sq_real, hu1, hv1]; nlinarith

/-- The projective chordal distance is bounded above by `√2` times the projective sine distance. -/
theorem chordalDist_le_sqrt_two_mul_sineDist (x y : ℙ ℝ V) :
    x.chordalDist y ≤ Real.sqrt 2 * x.sineDist y := by
  let u := x.unitRep; let v := y.unitRep; let s : ℝ := if 0 ≤ ⟪u, v⟫ then 1 else -1
  have hs1 : ‖s‖ = 1 := by dsimp only [s]; split_ifs <;> simp
  have hsu0 : s • u ≠ 0 :=
    smul_ne_zero (norm_ne_zero_iff.mp (hs1.symm ▸ one_ne_zero)) x.unitRep_ne_zero
  have hsu1 : ‖s • u‖ = 1 := by rw [norm_smul, hs1, x.norm_unitRep, mul_one]
  have hsinn : 0 ≤ ⟪s • u, v⟫ := by
    rw [real_inner_smul_left]; dsimp only [s]; split_ifs <;> linarith
  have hmk : mk ℝ (s • u) hsu0 = x := ((mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨s, rfl⟩).trans x.mk_unitRep
  calc x.chordalDist y
      = (mk ℝ (s • u) hsu0).chordalDist (mk ℝ v y.unitRep_ne_zero) := by rw [hmk, y.mk_unitRep]
    _ ≤ ‖s • u - v‖ := chordalDist_mk_le_of_norm_eq_one hsu0 y.unitRep_ne_zero hsu1 y.norm_unitRep
    _ ≤ Real.sqrt 2 * (mk ℝ (s • u) hsu0).sineDist (mk ℝ v y.unitRep_ne_zero) :=
        norm_sub_le_sqrt_two_mul_sineDist hsu0 y.unitRep_ne_zero hsu1 y.norm_unitRep hsinn
    _ = Real.sqrt 2 * x.sineDist y := by rw [hmk, y.mk_unitRep]

/-- Projective sine lower bound on vector differences: for nonzero `a, b : V`,
`min ‖a‖ ‖b‖ * d_sin([a], [b]) ≤ ‖a - b‖`. -/
theorem min_norm_mul_sineDist_le_norm_sub {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    min ‖a‖ ‖b‖ * (mk ℝ a ha).sineDist (mk ℝ b hb) ≤ ‖a - b‖ := by
  rcases le_total ‖a‖ ‖b‖ with hab | hba
  · rw [min_eq_left hab]
    simpa only [one_smul, mul_comm] using
      (le_div_iff₀ (norm_pos_iff.mpr ha)).mp (sineDist_le_norm_sub_smul_div ha hb 1)
  · rw [min_eq_right hba, sineDist_comm]
    simpa only [one_smul, mul_comm, norm_sub_rev] using
      (le_div_iff₀ (norm_pos_iff.mpr hb)).mp (sineDist_le_norm_sub_smul_div hb ha 1)

end SineDist

/-! ### Sharp Projective Lipschitz Constant -/

section ProjLipschitzConst

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The sharp projective Lipschitz constant of a continuous linear automorphism `L : V ≃L[ℝ] V`
with respect to `Projectivization.sineDist`, defined as the supremum of
`d_sin(L x, L y) / d_sin(x, y)` over distinct projective points `x ≠ y`. -/
noncomputable def projLipschitzConst (L : V ≃L[ℝ] V) : ℝ :=
  sSup {r : ℝ | ∃ x y : ℙ ℝ V, x ≠ y ∧
    r = (map L.toLinearMap L.injective x).sineDist (map L.toLinearMap L.injective y) /
      x.sineDist y}

/-- Unfolding equation for `Projectivization.projLipschitzConst`. -/
theorem projLipschitzConst_def (L : V ≃L[ℝ] V) :
    projLipschitzConst L =
      sSup {r : ℝ | ∃ x y : ℙ ℝ V, x ≠ y ∧
        r = (map L.toLinearMap L.injective x).sineDist (map L.toLinearMap L.injective y) /
          x.sineDist y} := by rfl

/-- Condition-number Lipschitz bound: every continuous linear automorphism `L : V ≃L[ℝ] V`
satisfies `d_sin(L x, L y) ≤ ‖L‖ * ‖L⁻¹‖ * d_sin(x, y)`. -/
theorem sineDist_map_le_opNorm_mul_opNorm_inv (L : V ≃L[ℝ] V) (x y : ℙ ℝ V) :
    (map L.toLinearMap L.injective x).sineDist (map L.toLinearMap L.injective y) ≤
      ‖(L : V →L[ℝ] V)‖ * ‖(L.symm : V →L[ℝ] V)‖ * x.sineDist y := by
  induction x using ind with | h u hu =>
  induction y using ind with | h v hv =>
  have hLu : L u ≠ 0 := map_zero L.toLinearMap ▸ L.injective.ne hu
  have hLv : L v ≠ 0 := map_zero L.toLinearMap ▸ L.injective.ne hv
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hLu_pos : 0 < ‖L u‖ := norm_pos_iff.mpr hLu
  let c : ℝ := ⟪u, v⟫ / ‖v‖ ^ 2
  have hinv : ‖u‖ / ‖L u‖ ≤ ‖(L.symm : V →L[ℝ] V)‖ := (div_le_iff₀ hLu_pos).mpr <|
    (show ‖u‖ = ‖L.symm (L u)‖ by simp).trans_le ((L.symm : V →L[ℝ] V).le_opNorm (L u))
  calc (map L.toLinearMap L.injective (mk ℝ u hu)).sineDist
        (map L.toLinearMap L.injective (mk ℝ v hv))
      = (mk ℝ (L u) hLu).sineDist (mk ℝ (L v) hLv) := by simp only [map_mk]; rfl
    _ ≤ ‖L u - c • L v‖ / ‖L u‖ := sineDist_le_norm_sub_smul_div hLu hLv c
    _ = ‖L (u - c • v)‖ / ‖L u‖ := by rw [map_sub, map_smul]
    _ ≤ (‖(L : V →L[ℝ] V)‖ * ‖u - c • v‖) / ‖L u‖ :=
        div_le_div_of_nonneg_right ((L : V →L[ℝ] V).le_opNorm (u - c • v)) hLu_pos.le
    _ = ‖(L : V →L[ℝ] V)‖ * (‖u‖ / ‖L u‖) * (‖u - c • v‖ / ‖u‖) := by
        field_simp [hu_pos.ne', hLu_pos.ne']
    _ ≤ ‖(L : V →L[ℝ] V)‖ * ‖(L.symm : V →L[ℝ] V)‖ * (‖u - c • v‖ / ‖u‖) := by gcongr
    _ = ‖(L : V →L[ℝ] V)‖ * ‖(L.symm : V →L[ℝ] V)‖ * (mk ℝ u hu).sineDist (mk ℝ v hv) := by
        rw [sineDist_eq_norm_sub_proj_div hu hv]

private lemma projLipschitzConst_bddAbove (L : V ≃L[ℝ] V) :
    BddAbove {r : ℝ | ∃ x y : ℙ ℝ V, x ≠ y ∧
      r = (map L.toLinearMap L.injective x).sineDist (map L.toLinearMap L.injective y) /
        x.sineDist y} :=
  ⟨‖(L : V →L[ℝ] V)‖ * ‖(L.symm : V →L[ℝ] V)‖, fun _ ⟨x, y, hxy, hr⟩ ↦
    hr ▸ (div_le_iff₀ (sineDist_pos_of_ne hxy)).mpr (sineDist_map_le_opNorm_mul_opNorm_inv L x y)⟩

/-- `Projectivization.projLipschitzConst L` is nonnegative. -/
theorem projLipschitzConst_nonneg (L : V ≃L[ℝ] V) : 0 ≤ projLipschitzConst L :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ div_nonneg (sineDist_nonneg _ _) (sineDist_nonneg _ _)

/-- The projective Lipschitz constant is bounded above by `‖L‖ * ‖L⁻¹‖`. -/
theorem projLipschitzConst_le_opNorm_mul_opNorm_inv (L : V ≃L[ℝ] V) :
    projLipschitzConst L ≤ ‖(L : V →L[ℝ] V)‖ * ‖(L.symm : V →L[ℝ] V)‖ :=
  Real.sSup_le (fun _ ⟨x, y, hxy, hr⟩ ↦
    hr ▸ (div_le_iff₀ (sineDist_pos_of_ne hxy)).mpr (sineDist_map_le_opNorm_mul_opNorm_inv L x y))
    (by positivity)

/-- For every `L : V ≃L[ℝ] V` and all `x, y : ℙ ℝ V`,
`d_sin(L x, L y) ≤ projLipschitzConst L * d_sin(x, y)`. -/
theorem sineDist_map_le_projLipschitzConst_mul (L : V ≃L[ℝ] V) (x y : ℙ ℝ V) :
    (map L.toLinearMap L.injective x).sineDist (map L.toLinearMap L.injective y) ≤
      projLipschitzConst L * x.sineDist y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [← div_le_iff₀ (sineDist_pos_of_ne hxy), projLipschitzConst_def]
    exact le_csSup (projLipschitzConst_bddAbove L) ⟨x, y, hxy, rfl⟩

/-- When `ℙ ℝ V` is nontrivial, every `e : V ≃ₗᵢ[ℝ] V` has `projLipschitzConst = 1`. -/
theorem projLipschitzConst_linearIsometryEquiv_eq_one_of_nontrivial (hnt : Nontrivial (ℙ ℝ V))
    (e : V ≃ₗᵢ[ℝ] V) : projLipschitzConst e.toContinuousLinearEquiv = 1 := by
  let L := e.toContinuousLinearEquiv
  have hratio : ∀ x y : ℙ ℝ V, x ≠ y →
      (map L.toLinearMap L.injective x).sineDist (map L.toLinearMap L.injective y) /
        x.sineDist y = 1 := fun x y hxy ↦ by
    rw [show (map L.toLinearMap L.injective x).sineDist (map L.toLinearMap L.injective y) =
      x.sineDist y from sineDist_linearIsometryEquiv e x y, div_self (sineDist_pos_of_ne hxy).ne']
  have hset : {r : ℝ | ∃ x y : ℙ ℝ V, x ≠ y ∧
      r = (map L.toLinearMap L.injective x).sineDist (map L.toLinearMap L.injective y) /
        x.sineDist y} = {1} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, y, hxy, hr⟩ ↦ hr ▸ hratio x y hxy, fun hr ↦
      let ⟨x, y, hxy⟩ := @exists_pair_ne (ℙ ℝ V) hnt; ⟨x, y, hxy, hr ▸ (hratio x y hxy).symm⟩⟩
  rw [projLipschitzConst_def]; exact hset ▸ csSup_singleton 1

/-- Whenever `2 ≤ Module.finrank ℝ V`, every `e : V ≃ₗᵢ[ℝ] V` has `projLipschitzConst = 1`. -/
theorem projLipschitzConst_linearIsometryEquiv_eq_one (hdim : 2 ≤ Module.finrank ℝ V)
    (e : V ≃ₗᵢ[ℝ] V) : projLipschitzConst e.toContinuousLinearEquiv = 1 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis ℝ V
  let i₀ : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ V) := ⟨1, by omega⟩
  have hne : mk ℝ (b i₀) (b.ne_zero i₀) ≠ mk ℝ (b i₁) (b.ne_zero i₁) := fun heq ↦ by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp heq
    have h0 := congrArg (fun v ↦ b.repr v i₀) ha
    simp [show i₁ ≠ i₀ by simp [i₀, i₁, Fin.ext_iff]] at h0
  exact projLipschitzConst_linearIsometryEquiv_eq_one_of_nontrivial
    ⟨⟨mk ℝ (b i₀) (b.ne_zero i₀), mk ℝ (b i₁) (b.ne_zero i₁), hne⟩⟩ e

end ProjLipschitzConst

end Projectivization

/-! ### Bi-Spherical Caps and Optimal `O_d(η^{-d})` Covering of `S^d` -/

namespace Metric

section BiSphericalCap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The open bi-spherical cap on `sphere (0 : V) 1` around a unit vector `v` of projective sine
radius `η`, consisting of all unit vectors `u` with `d_sin([u], [v]) < η`. -/
def biSphericalCap (v : sphere (0 : V) 1) (η : ℝ) : Set (sphere (0 : V) 1) :=
  {u : sphere (0 : V) 1 | Projectivization.sineDist
    (Projectivization.mk ℝ (u : V) (ne_zero_of_mem_unit_sphere u))
    (Projectivization.mk ℝ (v : V) (ne_zero_of_mem_unit_sphere v)) < η}

/-- Definitional unfolding of `Metric.biSphericalCap`. -/
theorem biSphericalCap_def (v : sphere (0 : V) 1) (η : ℝ) :
    biSphericalCap v η =
      {u : sphere (0 : V) 1 | Projectivization.sineDist
        (Projectivization.mk ℝ (u : V) (ne_zero_of_mem_unit_sphere u))
        (Projectivization.mk ℝ (v : V) (ne_zero_of_mem_unit_sphere v)) < η} := by rfl

/-- Membership in `Metric.biSphericalCap v η` is `d_sin([u], [v]) < η`. -/
@[simp, grind =]
theorem mem_biSphericalCap_iff {v u : sphere (0 : V) 1} {η : ℝ} :
    u ∈ biSphericalCap v η ↔
      Projectivization.sineDist
        (Projectivization.mk ℝ (u : V) (ne_zero_of_mem_unit_sphere u))
        (Projectivization.mk ℝ (v : V) (ne_zero_of_mem_unit_sphere v)) < η := by rfl

private lemma mk_neg_sphere (v : sphere (0 : V) 1) :
    Projectivization.mk ℝ ((-v : sphere (0 : V) 1) : V) (ne_zero_of_mem_unit_sphere (-v)) =
      Projectivization.mk ℝ (v : V) (ne_zero_of_mem_unit_sphere v) :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨-1, by simp⟩

/-- Negating the center `v` leaves `Metric.biSphericalCap v η` unchanged. -/
@[simp]
theorem biSphericalCap_neg (v : sphere (0 : V) 1) (η : ℝ) :
    biSphericalCap (-v) η = biSphericalCap v η := by
  ext u; simp only [mem_biSphericalCap_iff, mk_neg_sphere]

/-- `Metric.biSphericalCap v η` is symmetric under antipodal negation `u ↦ -u`. -/
theorem neg_mem_biSphericalCap_iff {v u : sphere (0 : V) 1} {η : ℝ} :
    -u ∈ biSphericalCap v η ↔ u ∈ biSphericalCap v η := by
  simp only [mem_biSphericalCap_iff, mk_neg_sphere]

/-- Every bi-spherical cap `Metric.biSphericalCap v η` is open in `sphere (0 : V) 1`. -/
theorem isOpen_biSphericalCap (v : sphere (0 : V) 1) (η : ℝ) : IsOpen (biSphericalCap v η) := by
  have heq : biSphericalCap v η =
      {u : sphere (0 : V) 1 | Real.sqrt (1 - ⟪(u : V), (v : V)⟫ ^ 2) < η} := by
    ext u
    rw [mem_biSphericalCap_iff, Projectivization.sineDist_eq_sqrt_one_sub_sq_inner_of_norm_eq_one
      _ _ (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
    rfl
  rw [heq]; exact isOpen_lt (by fun_prop) continuous_const

/-- Every bi-spherical cap `Metric.biSphericalCap v η` is Borel measurable in `sphere (0 : V) 1`. -/
theorem measurableSet_biSphericalCap [MeasurableSpace V] [OpensMeasurableSpace V]
    (v : sphere (0 : V) 1) (η : ℝ) : MeasurableSet (biSphericalCap v η) :=
  (isOpen_biSphericalCap v η).measurableSet

/-- For `0 < η ≤ 1`, `biSphericalCap v η` equals the union of the two antipodal open spherical
caps at height threshold `√(1 - η ^ 2)`. -/
theorem biSphericalCap_eq_union_openSphericalCap (v : sphere (0 : V) 1) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    biSphericalCap v η =
      openSphericalCap (v : V) (Real.sqrt (1 - η ^ 2)) ∪
        openSphericalCap (-(v : V)) (Real.sqrt (1 - η ^ 2)) := by
  ext u
  rw [mem_biSphericalCap_iff, Set.mem_union, mem_openSphericalCap, mem_openSphericalCap,
    inner_neg_right, Projectivization.sineDist_eq_sqrt_one_sub_sq_inner_of_norm_eq_one _ _
      (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
  have huv_abs : |⟪(u : V), (v : V)⟫| ≤ 1 := by
    simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (u : V) (v : V)
  have huv_sq : ⟪(u : V), (v : V)⟫ ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ⟪(u : V), (v : V)⟫]
  have h1η : 0 ≤ 1 - η ^ 2 := by nlinarith
  calc Real.sqrt (1 - ⟪(u : V), (v : V)⟫ ^ 2) < η
      ↔ 1 - ⟪(u : V), (v : V)⟫ ^ 2 < η ^ 2 := by
        rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) hη₀.le, Real.sq_sqrt (sub_nonneg.mpr huv_sq)]
    _ ↔ Real.sqrt (1 - η ^ 2) ^ 2 < |⟪(u : V), (v : V)⟫| ^ 2 := by
        rw [Real.sq_sqrt h1η, sq_abs]; constructor <;> intro h <;> linarith
    _ ↔ Real.sqrt (1 - η ^ 2) < |⟪(u : V), (v : V)⟫| :=
        sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)
    _ ↔ Real.sqrt (1 - η ^ 2) < ⟪(u : V), (v : V)⟫ ∨ Real.sqrt (1 - η ^ 2) < -⟪(u : V), (v : V)⟫ :=
        lt_abs

/-- For `0 ≤ η ≤ 1`, `biSphericalCap v η` is contained in the union of the two antipodal closed
spherical caps at height threshold `√(1 - η ^ 2)`. -/
theorem biSphericalCap_subset_union_closedSphericalCap (v : sphere (0 : V) 1) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    biSphericalCap v η ⊆
      closedSphericalCap (v : V) (Real.sqrt (1 - η ^ 2)) ∪
        closedSphericalCap (-(v : V)) (Real.sqrt (1 - η ^ 2)) := by
  rcases hη₀.eq_or_lt with rfl | hηpos
  · exact fun _ hu ↦ (not_lt_of_ge (Projectivization.sineDist_nonneg _ _)
      (mem_biSphericalCap_iff.mp hu)).elim
  · rw [biSphericalCap_eq_union_openSphericalCap v hηpos hη₁]
    exact Set.union_subset_union (openSphericalCap_subset_closedSphericalCap _ _)
      (openSphericalCap_subset_closedSphericalCap _ _)

end BiSphericalCap

section OptimalCover

private lemma exists_max_abs_coord_pos {d : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ j : Fin (d + 1), 0 < |(u : EuclideanSpace ℝ (Fin (d + 1))) j| ∧
      ∀ i : Fin (d + 1),
        |(u : EuclideanSpace ℝ (Fin (d + 1))) i| ≤ |(u : EuclideanSpace ℝ (Fin (d + 1))) j| := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
    (fun i ↦ |(u : EuclideanSpace ℝ (Fin (d + 1))) i|) Finset.univ_nonempty
  refine ⟨j, ?_, fun i ↦ hj i (Finset.mem_univ i)⟩
  by_contra h0
  exact ne_zero_of_mem_unit_sphere u <| WithLp.ofLp_injective 2 <| funext fun i ↦ abs_eq_zero.mp <|
    le_antisymm ((hj i (Finset.mem_univ i)).trans (not_lt.mp h0)) (abs_nonneg _)

private noncomputable def faceCell (N : ℕ) (hN : 0 < N) (t : ℝ) : Fin N :=
  ⟨min ⌊(N : ℝ) * (t + 1) / 2⌋₊ (N - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩

private lemma abs_sub_midpoint_faceCell_le {N : ℕ} (hN : 0 < N) {t : ℝ} (ht₁ : -1 ≤ t)
    (ht₂ : t ≤ 1) :
    |t - (-1 + (2 * ((faceCell N hN t : ℕ) : ℝ) + 1) / (N : ℝ))| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu0 : 0 ≤ (N : ℝ) * (t + 1) / 2 := by positivity [show 0 ≤ t + 1 by linarith]
  have hbounds : ((faceCell N hN t : ℕ) : ℝ) ≤ (N : ℝ) * (t + 1) / 2 ∧
      (N : ℝ) * (t + 1) / 2 ≤ ((faceCell N hN t : ℕ) : ℝ) + 1 := by
    dsimp only [faceCell]
    rcases le_or_gt ⌊(N : ℝ) * (t + 1) / 2⌋₊ (N - 1) with hle | hlt
    · rw [min_eq_left hle]; exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one _).le⟩
    · rw [min_eq_right hlt.le]
      have hNm1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
      exact ⟨(Nat.cast_le.2 (Nat.sub_le N 1)).trans
        ((Nat.cast_le (α := ℝ).2 (show N ≤ ⌊(N : ℝ) * (t + 1) / 2⌋₊ by omega)).trans
          (Nat.floor_le hu0)), by nlinarith⟩
  have hlo := (div_le_iff₀ hNpos).mpr (by linarith [hbounds.1] :
    2 * ((faceCell N hN t : ℕ) : ℝ) ≤ (t + 1) * N)
  have hhi := (le_div_iff₀ hNpos).mpr (by linarith [hbounds.2] :
    (t + 1) * N ≤ 2 * ((faceCell N hN t : ℕ) : ℝ) + 2)
  rw [abs_le]; constructor <;> linarith [
    show (-1 + (2 * ((faceCell N hN t : ℕ) : ℝ) + 1) / (N : ℝ)) - 1 / (N : ℝ) =
      -1 + 2 * ((faceCell N hN t : ℕ) : ℝ) / (N : ℝ) by ring,
    show (-1 + (2 * ((faceCell N hN t : ℕ) : ℝ) + 1) / (N : ℝ)) + 1 / (N : ℝ) =
      -1 + (2 * ((faceCell N hN t : ℕ) : ℝ) + 2) / (N : ℝ) by ring]

/-- **Optimal `O_d(η^{-d})` bi-spherical cap covering of `S^d`**: for every `d : ℕ` and
`0 < η ≤ 1`, `sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` is covered by a finite set `D` of
bi-spherical caps of radius `η` with `D.card ≤ (d + 1) * (3 * √(d + 1) / η) ^ d`. -/
theorem exists_finset_biSphericalCap_cover {d : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    ∃ D : Finset (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ⊆
        ⋃ v ∈ D, biSphericalCap v η ∧
      (D.card : ℝ) ≤ ((d : ℝ) + 1) * (3 * Real.sqrt ((d : ℝ) + 1) / η) ^ d := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1)); let N : ℕ := ⌊2 * Real.sqrt ((d : ℝ) + 1) / η⌋₊ + 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  let centerVec : Fin (d + 1) × (Fin d → Fin N) → E := fun p ↦ WithLp.toLp 2
    (Fin.insertNth p.1 (1 : ℝ) fun m : Fin d ↦ -1 + (2 * ((p.2 m : ℕ) : ℝ) + 1) / (N : ℝ))
  have hcenter_ne : ∀ p, centerVec p ≠ 0 := fun p h0 ↦ by
    have hval := congrArg (fun x : E ↦ x p.1) h0; simp [centerVec, Fin.insertNth_apply_same] at hval
  let centerSphere : Fin (d + 1) × (Fin d → Fin N) → sphere (0 : E) 1 := fun p ↦
    ⟨‖centerVec p‖⁻¹ • centerVec p, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hcenter_ne p))]⟩
  refine ⟨Finset.univ.image centerSphere, ?_, ?_⟩
  · intro u _
    obtain ⟨j, hj_pos, hj_max⟩ := exists_max_abs_coord_pos u
    have huj_ne : (u : E) j ≠ 0 := abs_pos.mp hj_pos
    let w : E := ((u : E) j)⁻¹ • (u : E)
    have hw_ne : w ≠ 0 := smul_ne_zero (inv_ne_zero huj_ne) (ne_zero_of_mem_unit_sphere u)
    have hwj : w j = 1 := by simp [w, inv_mul_cancel₀ huj_ne]
    have hw_norm_ge : 1 ≤ ‖w‖ :=
      (show (1 : ℝ) = ‖w j‖ by rw [Real.norm_eq_abs, hwj, abs_one]).trans_le
        (PiLp.norm_apply_le w j)
    have hw_coord : ∀ i : Fin (d + 1), -1 ≤ w i ∧ w i ≤ 1 := fun i ↦ abs_le.mp <|
      (show |w i| = |(u : E) i| / |(u : E) j| by
        simp [w, abs_mul, abs_inv, div_eq_inv_mul]).trans_le ((div_le_one hj_pos).mpr (hj_max i))
    let p : Fin (d + 1) × (Fin d → Fin N) :=
      (j, fun m ↦ faceCell N (Nat.succ_pos _) (w (j.succAbove m)))
    refine Set.mem_iUnion₂.mpr ⟨centerSphere p, Finset.mem_image_of_mem _ (Finset.mem_univ p), ?_⟩
    rw [mem_biSphericalCap_iff,
      ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨((u : E) j)⁻¹, rfl⟩ :
        Projectivization.mk ℝ w hw_ne = _).symm,
      ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖centerVec p‖⁻¹, rfl⟩ :
        Projectivization.mk ℝ (centerSphere p : E) (ne_zero_of_mem_unit_sphere _) =
          Projectivization.mk ℝ (centerVec p) (hcenter_ne p))]
    have hsq : ‖w - centerVec p‖ ^ 2 ≤ (d : ℝ) / (N : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq,
        show ∑ i : Fin (d + 1), (w - centerVec p) i ^ 2 =
            ∑ i : Fin (d + 1), (w i - centerVec p i) ^ 2 from rfl,
        Fin.sum_univ_succAbove (fun i ↦ (w i - centerVec p i) ^ 2) j,
        show (w j - centerVec p j) ^ 2 = 0 by simp [hwj, centerVec, p, Fin.insertNth_apply_same],
        zero_add]
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 / (N : ℝ)) ^ 2) fun m _ ↦ ?_).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
          mul_one_div]
      rw [← sq_abs]; have hc := hw_coord (j.succAbove m)
      simpa only [centerVec, p, Fin.insertNth_apply_succAbove] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_sub_midpoint_faceCell_le (Nat.succ_pos _) hc.1 hc.2) 2
    have hsqrt_lt : Real.sqrt ((d : ℝ) + 1) / (N : ℝ) < η / 2 := (div_lt_iff₀ hNpos).mpr <| by
      linarith [(div_lt_iff₀ hη₀).mp
        (show 2 * Real.sqrt ((d : ℝ) + 1) / η < (N : ℝ) by simpa [N] using Nat.lt_floor_add_one _)]
    have hdist_lt : ‖w - centerVec p‖ < η := (sq_lt_sq₀ (norm_nonneg _) hη₀.le).mp <|
      calc ‖w - centerVec p‖ ^ 2 ≤ (d : ℝ) / (N : ℝ) ^ 2 := hsq
        _ < ((d : ℝ) + 1) / (N : ℝ) ^ 2 := by gcongr; linarith
        _ = (Real.sqrt ((d : ℝ) + 1) / (N : ℝ)) ^ 2 := by rw [div_pow, Real.sq_sqrt (by positivity)]
        _ < (η / 2) ^ 2 := pow_lt_pow_left₀ hsqrt_lt (by positivity) two_ne_zero
        _ < η ^ 2 := by nlinarith
    calc (Projectivization.mk ℝ w hw_ne).sineDist
          (Projectivization.mk ℝ (centerVec p) (hcenter_ne p))
        ≤ ‖w - (1 : ℝ) • centerVec p‖ / ‖w‖ :=
          Projectivization.sineDist_le_norm_sub_smul_div hw_ne (hcenter_ne p) 1
      _ ≤ ‖w - centerVec p‖ / 1 := by
          rw [one_smul]; exact div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hw_norm_ge
      _ < η := by rwa [div_one]
  · have hcard : (Finset.univ.image centerSphere).card ≤ (d + 1) * N ^ d :=
      Finset.card_image_le.trans_eq <| by simp [Finset.card_univ, Fintype.card_prod]
    have hsqrt_ge : 1 ≤ Real.sqrt ((d : ℝ) + 1) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hN_le : (N : ℝ) ≤ 3 * Real.sqrt ((d : ℝ) + 1) / η := by
      have h1 : 1 ≤ Real.sqrt ((d : ℝ) + 1) / η := (le_div_iff₀ hη₀).mpr (by linarith)
      have hfl := Nat.floor_le (show 0 ≤ 2 * Real.sqrt ((d : ℝ) + 1) / η by positivity)
      have hcast : (N : ℝ) = (⌊2 * Real.sqrt ((d : ℝ) + 1) / η⌋₊ : ℝ) + 1 := by simp [N]
      have hsum : 2 * Real.sqrt ((d : ℝ) + 1) / η + Real.sqrt ((d : ℝ) + 1) / η =
          3 * Real.sqrt ((d : ℝ) + 1) / η := by ring
      linarith
    calc ((Finset.univ.image centerSphere).card : ℝ)
        ≤ ((d + 1 : ℕ) : ℝ) * (N : ℝ) ^ d := by exact_mod_cast hcard
      _ = ((d : ℝ) + 1) * (N : ℝ) ^ d := by push_cast; rfl
      _ ≤ ((d : ℝ) + 1) * (3 * Real.sqrt ((d : ℝ) + 1) / η) ^ d := by gcongr

end OptimalCover

end Metric

/-! ### Pushforward of `SO(d)` Haar Probability Measure to `uniformSphereMeasure` -/

namespace Matrix.SpecialOrthogonalGroup

open MeasureTheory

/-- **Pushforward of normalized `SO(d)` Haar measure to the unit sphere**: for `2 ≤ d` and every
unit vector `v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, the orbit map `g ↦ actSphere g v`
pushes `haarProbMeasure d` forward to `TauCeti.Probability.uniformSphereMeasure`. -/
theorem map_actSphere_haarProbMeasure {d : ℕ} (hd : 2 ≤ d)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (haarProbMeasure d).map (fun g ↦ actSphere g v) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : NeZero d := ⟨by omega⟩
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      Matrix.specialOrthogonalGroup (Fin (d - 1)) ℝ → Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    fun p ↦ sphereSection d hd p.1 * stabilizerEmb (Nat.sub_le d 1) p.2
  have hΦ : Measurable Φ := ((measurable_sphereSection d hd).comp measurable_fst).mul
    ((measurable_stabilizerEmb (Nat.sub_le d 1)).comp measurable_snd)
  have hnorth : (haarProbMeasure d).map (fun g ↦ actSphere g (northPole d)) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    rw [← map_sphereSection_mul_stabilizerEmb d hd,
      Measure.map_map (continuous_actSphere_left (northPole d)).measurable hΦ,
      show (fun g ↦ actSphere g (northPole d)) ∘ Φ = Prod.fst from funext fun p ↦ by
        dsimp only [Function.comp_apply, Φ]
        rw [actSphere_mul,
          stabilizerEmb_actSphere_northPole (Nat.sub_lt (by omega) zero_lt_one) p.2,
          actSphere_sphereSection_northPole], Measure.map_fst_prod]; simp
  obtain ⟨g₀, hg₀⟩ := exists_actSphere_northPole_eq hd v
  rw [show (fun g ↦ actSphere g v) = (fun g ↦ actSphere g (northPole d)) ∘ (· * g₀) from
      funext fun g ↦ by simp only [Function.comp_apply, actSphere_mul, hg₀],
    ← Measure.map_map (continuous_actSphere_left (northPole d)).measurable
      (measurable_mul_const g₀), map_mul_right_eq_self (haarProbMeasure d) g₀, hnorth]

end Matrix.SpecialOrthogonalGroup

/-! ### Exact Constant-`1` Bi-Spherical Cap Measure Bounds -/

namespace MeasureTheory

open Metric TauCeti.Probability

private lemma integral_sin_pow_pi_eq_two_mul_half {k : ℕ} :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ k =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ k := by
  have hint : ∀ a b, IntervalIntegrable (fun θ ↦ (Real.sin θ) ^ k) volume a b :=
    fun a b ↦ (Real.continuous_sin.pow k).intervalIntegrable a b
  have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ (Real.sin θ) ^ k) Real.pi
    (a := Real.pi / 2) (b := Real.pi)
  rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
      (hint (Real.pi / 2) Real.pi),
    show ∫ θ in (Real.pi / 2)..Real.pi, (Real.sin θ) ^ k =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ k by simpa only [Real.sin_pi_sub] using hsub]
  ring

private lemma integral_sin_pow_le_half_mul_sin_pow {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    ∫ θ in (0 : ℝ)..r, (Real.sin θ) ^ (d - 1) ≤
      (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (d - 1)) * (Real.sin r) ^ d := by
  let I : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (d - 1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : d ≠ 0 := by omega
  have hI_ge : 1 / (d : ℝ) ≤ I := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t ↦ (Real.sin t) ^ d / (d : ℝ))
          ((Real.sin θ) ^ (d - 1) * Real.cos θ) θ := fun θ _ ↦ by
      convert ((Real.hasDerivAt_sin θ).pow d).div_const (d : ℝ) using 1; field_simp [hd_pos.ne']
    have hftc : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (d - 1) * Real.cos θ = 1 / (d : ℝ) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_sin.pow (d - 1)).mul Real.continuous_cos).intervalIntegrable _ _)).trans
        (by simp [zero_pow hd_ne])
    rw [← hftc]
    refine intervalIntegral.integral_mono_on (by positivity)
      (((Real.continuous_sin.pow (d - 1)).mul Real.continuous_cos).intervalIntegrable _ _)
      ((Real.continuous_sin.pow (d - 1)).intervalIntegrable _ _) fun θ hθ ↦ ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one θ)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])) _)
  have hI_pos : 0 < I := lt_of_lt_of_le (by positivity) hI_ge
  have hdI_ge : 1 ≤ (d : ℝ) * I := by linarith [(div_le_iff₀ hd_pos).mp hI_ge]
  have hdI_pos : 0 < (d : ℝ) * I := lt_of_lt_of_le zero_lt_one hdI_ge
  let g : ℝ → ℝ := fun t ↦ (∫ θ in (0 : ℝ)..t, (Real.sin θ) ^ (d - 1)) - I * (Real.sin t) ^ d
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g ((Real.sin t) ^ (d - 1) * (1 - (d : ℝ) * I * Real.cos t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..s, (Real.sin θ) ^ (d - 1))
        ((Real.sin t) ^ (d - 1)) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((Real.continuous_sin.pow (d - 1)).intervalIntegrable 0 t)
        ((Real.continuous_sin.pow (d - 1)).stronglyMeasurableAtFilter volume (nhds t))
        (Real.continuous_sin.pow (d - 1)).continuousAt
    convert h1.sub (((Real.hasDerivAt_sin t).pow d).const_mul I) using 1; ring
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
  let r₀ : ℝ := Real.arccos (1 / ((d : ℝ) * I))
  have hr₀_cos : Real.cos r₀ = 1 / ((d : ℝ) * I) :=
    Real.cos_arccos (by linarith [div_pos zero_lt_one hdI_pos]) ((div_le_one hdI_pos).mpr hdI_ge)
  have hr₀_0 : 0 ≤ r₀ := Real.arccos_nonneg _
  have hr₀_le : r₀ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by positivity)
  have hcancel : (d : ℝ) * I * (1 / ((d : ℝ) * I)) = 1 := by field_simp [hd_pos.ne', hI_pos.ne']
  have hg_le_zero : g r ≤ 0 := by
    rcases le_total r r₀ with hle | hge
    · exact (antitoneOn_of_deriv_nonpos (convex_Icc 0 r₀) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn (fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hg_deriv x).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos
            (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le
              (by linarith [hx.2, hr₀_le, Real.pi_pos])) _)
            (sub_nonpos.mpr <| by
              rw [← hcancel, ← hr₀_cos]
              exact mul_le_mul_of_nonneg_left (Real.antitoneOn_cos
                ⟨hx.1.le, by linarith [hx.2, hr₀_le, Real.pi_pos]⟩
                ⟨hr₀_0, by linarith [hr₀_le, Real.pi_pos]⟩ hx.2.le) hdI_pos.le))
        ⟨le_rfl, hr₀_0⟩ ⟨hr.1, hle⟩ hr.1).trans_eq (by simp [g, zero_pow hd_ne])
    · exact (monotoneOn_of_deriv_nonneg (convex_Icc r₀ (Real.pi / 2))
        hg_diff.continuous.continuousOn hg_diff.differentiableOn (fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hg_deriv x).deriv]
          exact mul_nonneg
            (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hr₀_0.trans hx.1.le)
              (by linarith [hx.2, Real.pi_pos])) _)
            (sub_nonneg.mpr <| by
              rw [← hcancel, ← hr₀_cos]
              exact mul_le_mul_of_nonneg_left (Real.antitoneOn_cos
                ⟨hr₀_0, by linarith [hr₀_le, Real.pi_pos]⟩
                ⟨hr₀_0.trans hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ hx.1.le) hdI_pos.le))
        ⟨hge, hr.2⟩ ⟨hr₀_le, le_rfl⟩ hr.2).trans_eq (by simp [g, I])
  linarith [hg_le_zero]

/-- **Exact constant-`1` bi-spherical cap measure bound (real-valued)**: for `1 ≤ d`, every unit
vector `c ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`, and `0 ≤ η ≤ 1`,
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).real (biSphericalCap c η) ≤ η ^ d`. -/
theorem uniformSphereMeasure_real_biSphericalCap_le {d : ℕ} (hd : 1 ≤ d)
    (c : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).real (biSphericalCap c η) ≤ η ^ d := by
  let E := EuclideanSpace ℝ (Fin (d + 1)); let σ := uniformSphereMeasure E; let r := Real.arcsin η
  have hnorm : sphereZonalNormConst (d + 1) *
      (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (d - 1)) = 1 := by
    have hpi := uniformSphereMeasure_real_closedSphericalCap (d := d + 1) (by omega) c
      (r := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
    rw [Real.cos_pi, closedSphericalCap_eq_univ_of_le_neg_one c le_rfl, Measure.real_def,
      measure_univ, ENNReal.toReal_one, show d + 1 - 2 = d - 1 by omega,
      integral_sin_pow_pi_eq_two_mul_half] at hpi
    exact hpi.symm
  have hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.mpr hη₀, Real.arcsin_le_pi_div_two η⟩
  have hsub : biSphericalCap c η ⊆
      closedSphericalCap (c : E) (Real.cos r) ∪ closedSphericalCap (-(c : E)) (Real.cos r) := by
    rw [Real.cos_arcsin]; exact biSphericalCap_subset_union_closedSphericalCap c hη₀ hη₁
  have hcap_pos := uniformSphereMeasure_real_closedSphericalCap (d := d + 1) (by omega) c
    ⟨hr.1, by linarith [hr.2, Real.pi_pos]⟩
  have hcap_neg := uniformSphereMeasure_real_closedSphericalCap (d := d + 1) (by omega) (-c)
    ⟨hr.1, by linarith [hr.2, Real.pi_pos]⟩
  rw [coe_neg_sphere] at hcap_neg
  calc σ.real (biSphericalCap c η)
      ≤ σ.real (closedSphericalCap (c : E) (Real.cos r)) +
          σ.real (closedSphericalCap (-(c : E)) (Real.cos r)) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = 2 * sphereZonalNormConst (d + 1) * ∫ θ in (0 : ℝ)..r, (Real.sin θ) ^ (d - 1) := by
        rw [hcap_pos, hcap_neg, show d + 1 - 2 = d - 1 by omega]; ring
    _ ≤ 2 * sphereZonalNormConst (d + 1) *
          ((∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (d - 1)) * (Real.sin r) ^ d) :=
        mul_le_mul_of_nonneg_left (integral_sin_pow_le_half_mul_sin_pow hd hr)
          (mul_nonneg zero_le_two (sphereZonalNormConst_pos (d := d + 1) (by omega)).le)
    _ = (sphereZonalNormConst (d + 1) *
          (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (d - 1))) * η ^ d := by
        rw [Real.sin_arcsin (by linarith) hη₁]; ring
    _ = η ^ d := by rw [hnorm, one_mul]

/-- **Exact constant-`1` bi-spherical cap measure bound (`ℝ≥0∞`-valued)**: for `1 ≤ d`,
`c ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`, and `0 ≤ η ≤ 1`,
`uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) (biSphericalCap c η) ≤ ofReal (η ^ d)`. -/
theorem uniformSphereMeasure_biSphericalCap_le {d : ℕ} (hd : 1 ≤ d)
    (c : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) (biSphericalCap c η) ≤
      ENNReal.ofReal (η ^ d) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def]
  exact ENNReal.ofReal_le_ofReal (uniformSphereMeasure_real_biSphericalCap_le hd c hη₀ hη₁)

end MeasureTheory

namespace Matrix.SpecialOrthogonalGroup

open MeasureTheory

/-- **Real-valued `SO(d + 1)` Haar probability bound for projective sine proximity**: for `1 ≤ d`,
unit vectors `b, c ∈ S^d`, and `0 ≤ η ≤ 1`, the Haar probability of `d_sin([b], [R c]) < η` is
at most `η ^ d`. -/
theorem haarProbMeasure_real_sineDist_actSphere_lt_le {d : ℕ} (hd : 1 ≤ d)
    (b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη₁ : η ≤ 1) :
    (haarProbMeasure (d + 1)).real
      {R : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ |
        Projectivization.sineDist
          (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
            (ne_zero_of_mem_unit_sphere b))
          (Projectivization.mk ℝ (actSphere R c : EuclideanSpace ℝ (Fin (d + 1)))
            (ne_zero_of_mem_unit_sphere (actSphere R c))) < η} ≤ η ^ d := by
  refine (MeasureTheory.uniformSphereMeasure_real_biSphericalCap_le hd b hη₀ hη₁).trans_eq' ?_
  rw [← map_actSphere_haarProbMeasure (d := d + 1) (by omega) c, Measure.real_def, Measure.real_def,
    Measure.map_apply (continuous_actSphere_left c).measurable
      (Metric.measurableSet_biSphericalCap b η)]
  congr 2; ext R
  simp only [Set.mem_preimage, Metric.mem_biSphericalCap_iff, Set.mem_ofPred_eq,
    Projectivization.sineDist_comm]

/-- **`ℝ≥0∞`-valued `SO(d + 1)` Haar probability bound for projective sine proximity**: for
`1 ≤ d`, unit vectors `b, c ∈ S^d`, and `0 ≤ η ≤ 1`,
`haarProbMeasure (d + 1) {R | d_sin([b], [R c]) < η} ≤ ENNReal.ofReal (η ^ d)`. -/
theorem haarProbMeasure_sineDist_actSphere_lt_le {d : ℕ} (hd : 1 ≤ d)
    (b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη₁ : η ≤ 1) :
    haarProbMeasure (d + 1)
      {R : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ |
        Projectivization.sineDist
          (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
            (ne_zero_of_mem_unit_sphere b))
          (Projectivization.mk ℝ (actSphere R c : EuclideanSpace ℝ (Fin (d + 1)))
            (ne_zero_of_mem_unit_sphere (actSphere R c))) < η} ≤ ENNReal.ofReal (η ^ d) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def]
  exact ENNReal.ofReal_le_ofReal (haarProbMeasure_real_sineDist_actSphere_lt_le hd b c hη₀ hη₁)

end Matrix.SpecialOrthogonalGroup

/-! ### Examples on `ℝ²` and `ℝ³` -/

namespace Projectivization

/-- In `EuclideanSpace ℝ (Fin 2)`, the basis vectors `e₀` and `e₁` have `sineDist = 1`. -/
theorem sineDist_euclidean_basis_zero_one :
    (mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)).sineDist
      (mk ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp)) = 1 := by
  rw [sineDist_eq_sqrt_one_sub_sq_inner_of_norm_eq_one (by simp) (by simp) (by simp) (by simp)]
  norm_num [EuclideanSpace.inner_single_right]

/-- In `EuclideanSpace ℝ (Fin 2)`, `e₀` has `sineDist = 0` from itself. -/
theorem sineDist_euclidean_basis_zero_zero :
    (mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)).sineDist
      (mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)) = 0 := sineDist_self _

/-- In `EuclideanSpace ℝ (Fin 3)`, the basis vectors `e₀` and `e₂` have `sineDist = 1`. -/
theorem sineDist_euclideanFinThree_basis_zero_two :
    (mk ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)).sineDist
      (mk ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp)) = 1 := by
  rw [sineDist_eq_sqrt_one_sub_sq_inner_of_norm_eq_one (by simp) (by simp) (by simp) (by simp)]
  norm_num [EuclideanSpace.inner_single_right]

/-- On `EuclideanSpace ℝ (Fin 2)`, the identity map has `projLipschitzConst = 1`. -/
theorem projLipschitzConst_refl_euclideanFinTwo :
    projLipschitzConst (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) = 1 :=
  projLipschitzConst_linearIsometryEquiv_eq_one (by simp) (LinearIsometryEquiv.refl ℝ _)

/-- On `EuclideanSpace ℝ (Fin 3)`, the identity map has `projLipschitzConst = 1`. -/
theorem projLipschitzConst_refl_euclideanFinThree :
    projLipschitzConst (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) = 1 :=
  projLipschitzConst_linearIsometryEquiv_eq_one (by simp) (LinearIsometryEquiv.refl ℝ _)

/-- On `EuclideanSpace ℝ (Fin 2)`, the diagonal dilation `(x₀, x₁) ↦ (2 * x₀, x₁)` satisfies
`1 < projLipschitzConst L`. -/
theorem exists_one_lt_projLipschitzConst_euclideanFinTwo :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), 1 < projLipschitzConst L := by
  let f : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 * x i else x i
      map_add' := fun x y ↦ by ext i; by_cases hi : i = 0 <;> simp [hi, mul_add]
      map_smul' := fun c x ↦ by ext i; by_cases hi : i = 0 <;> simp [hi, mul_left_comm]
      invFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 / 2) * x i else x i
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := f.toContinuousLinearEquiv
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hLu : L u ≠ 0 := map_zero L.toLinearMap ▸ L.injective.ne hu
  have hLv : L v ≠ 0 := map_zero L.toLinearMap ▸ L.injective.ne hv
  have hsd_uv : (mk ℝ u hu).sineDist (mk ℝ v hv) = Real.sqrt (1 / 2) := by
    rw [sineDist_eq_sqrt_one_sub_sq_inner hu hv, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, v, dotProduct, Fin.sum_univ_two]; norm_num
  have hsd_Luv : (map L.toLinearMap L.injective (mk ℝ u hu)).sineDist
      (map L.toLinearMap L.injective (mk ℝ v hv)) = Real.sqrt (4 / 5) := by
    rw [show map L.toLinearMap L.injective (mk ℝ u hu) = mk ℝ (L u) hLu from rfl,
      show map L.toLinearMap L.injective (mk ℝ v hv) = mk ℝ (L v) hLv from rfl,
      sineDist_eq_sqrt_one_sub_sq_inner hLu hLv, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [L, f, u, v, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨L, ?_⟩
  have hle := sineDist_map_le_projLipschitzConst_mul L (mk ℝ u hu) (mk ℝ v hv)
  rw [hsd_uv, hsd_Luv] at hle
  nlinarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 4 / 5),
    Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)]

end Projectivization

namespace Metric

/-- On `EuclideanSpace ℝ (Fin 2)`, for the bi-spherical cap around `e₀` of radius `1 / 2`,
`-e₀` belongs to `biSphericalCap e₀ (1 / 2)` whereas `e₁` does not. -/
theorem exists_mem_and_notMem_biSphericalCap_euclideanFinTwo :
    ∃ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      x ∈ biSphericalCap ⟨EuclideanSpace.single 0 1, by simp⟩ (1 / 2) ∧
        y ∉ biSphericalCap ⟨EuclideanSpace.single 0 1, by simp⟩ (1 / 2) :=
  ⟨-⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 1 1, by simp⟩,
    by rw [neg_mem_biSphericalCap_iff, mem_biSphericalCap_iff, Projectivization.sineDist_self]
       norm_num,
    by rw [mem_biSphericalCap_iff, Projectivization.sineDist_comm,
        Projectivization.sineDist_euclidean_basis_zero_one]; norm_num⟩

/-- Concrete positive and negative bi-spherical cap witness on `EuclideanSpace ℝ (Fin 3)`: around
`e₀` at radius `1 / 2`, `-e₀` belongs to `biSphericalCap e₀ (1 / 2)` whereas `e₂` does not. -/
theorem exists_mem_and_notMem_biSphericalCap_euclideanFinThree :
    ∃ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      x ∈ biSphericalCap ⟨EuclideanSpace.single 0 1, by simp⟩ (1 / 2) ∧
        y ∉ biSphericalCap ⟨EuclideanSpace.single 0 1, by simp⟩ (1 / 2) :=
  ⟨-⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 2 1, by simp⟩,
    by rw [neg_mem_biSphericalCap_iff, mem_biSphericalCap_iff, Projectivization.sineDist_self]
       norm_num,
    by rw [mem_biSphericalCap_iff, Projectivization.sineDist_comm,
        Projectivization.sineDist_euclideanFinThree_basis_zero_two]; norm_num⟩

end Metric

namespace Matrix.SpecialOrthogonalGroup

/-- Concrete `SO(3)` Haar measure witness on `EuclideanSpace ℝ (Fin 3)`: for any two unit vectors
`b, c ∈ S²`, the normalized Haar probability that `d_sin([b], [R c]) < 1 / 2` is at most `1 / 4`. -/
theorem haarProbMeasure_real_sineDist_actSphere_fin_three_le
    (b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (haarProbMeasure 3).real
      {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ |
        Projectivization.sineDist
          (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin 3)) (ne_zero_of_mem_unit_sphere b))
          (Projectivization.mk ℝ (actSphere R c : EuclideanSpace ℝ (Fin 3))
            (ne_zero_of_mem_unit_sphere (actSphere R c))) < 1 / 2} ≤ 1 / 4 := by
  simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
    haarProbMeasure_real_sineDist_actSphere_lt_le (d := 2) (by omega) b c (η := 1 / 2)
      (by norm_num) (by norm_num)

end Matrix.SpecialOrthogonalGroup
