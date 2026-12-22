module

public import PaperLib.LinearAlgebra.Projectivization.ChordalMetric
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Projective Overlap and the Elliptic and Fubini–Study Angular Metric

This module defines the projective inner-product overlap `Projectivization.innerOverlap` and the
elliptic / Fubini–Study angular distance `Projectivization.angularDist` on `ℙ K V` over an
`RCLike` field `K` (`ℝ` or `ℂ`) and a `K`-inner-product space `V`. We establish the homogeneous
evaluation formula, Cauchy–Schwarz and orthogonality extremal characterizations, linear isometry
invariance, the exact conversion formulas between `Projectivization.chordalDist` and
`Projectivization.angularDist`, the triangle inequality via orthogonal remainder decomposition, the
scoped `MetricSpace (ℙ K V)` instance `Projectivization.Elliptic.instMetricSpace`, and the real
elliptic minimum-angle and unit-sphere quotient specializations.

## Main declarations

- `Projectivization.innerOverlap`, `Projectivization.innerOverlap_def`,
  `Projectivization.innerOverlap_self`, `Projectivization.innerOverlap_comm`,
  `Projectivization.innerOverlap_nonneg`, `Projectivization.innerOverlap_le_one`,
  `Projectivization.innerOverlap_mk`, `Projectivization.innerOverlap_mk_of_norm_eq_one`,
  `Projectivization.innerOverlap_eq_one_iff`, `Projectivization.innerOverlap_eq_zero_iff`,
  `Projectivization.innerOverlap_mk_of_inner_eq_zero`,
  `Projectivization.innerOverlap_linearIsometry`,
  `Projectivization.innerOverlap_linearIsometryEquiv`.
- `Projectivization.angularDist`, `Projectivization.angularDist_def`,
  `Projectivization.cos_angularDist`, `Projectivization.sin_angularDist`,
  `Projectivization.angularDist_self`, `Projectivization.angularDist_comm`,
  `Projectivization.angularDist_nonneg`, `Projectivization.angularDist_le_pi_div_two`,
  `Projectivization.angularDist_eq_zero_iff`, `Projectivization.angularDist_eq_pi_div_two_iff`,
  `Projectivization.angularDist_mk_of_inner_eq_zero`,
  `Projectivization.angularDist_linearIsometry`,
  `Projectivization.angularDist_linearIsometryEquiv`.
- `Projectivization.chordalDist_eq_sqrt_two_mul_one_sub_innerOverlap`,
  `Projectivization.chordalDist_eq_two_mul_sin_angularDist_div_two`.
- `Projectivization.angularDist_triangle`, `Projectivization.Elliptic.instMetricSpace`,
  `Projectivization.Elliptic.dist_eq_angularDist`.
- `Projectivization.angularDist_mk_real`, `Projectivization.angularDist_eq_min_angle_unitRep`,
  `Projectivization.angularDist_eq_sInf_sphere_angle`.

## References

* Michael Q. Rieck, *Related Problems in Spherical and Solid Geometry*, arXiv:2212.14017 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization InnerProductSpace

namespace Projectivization

/-! ### Projective inner-product overlap and angular distance -/

section Overlap

variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]

/-- The projective inner-product overlap `‖⟪x.unitRep, y.unitRep⟫_K‖ ∈ [0, 1]` between two points
`x, y : ℙ K V`. -/
noncomputable def innerOverlap (x y : ℙ K V) : ℝ :=
  ‖⟪x.unitRep, y.unitRep⟫_K‖

/-- Unfolding equation for `Projectivization.innerOverlap`. -/
theorem innerOverlap_def (x y : ℙ K V) :
    x.innerOverlap y = ‖⟪x.unitRep, y.unitRep⟫_K‖ := by rfl

/-- The projective inner-product overlap of a point with itself equals `1`. -/
@[simp]
theorem innerOverlap_self (x : ℙ K V) : x.innerOverlap x = 1 := by
  rw [innerOverlap_def, inner_self_eq_norm_sq_to_K, x.norm_unitRep]
  simp

/-- The projective inner-product overlap is symmetric. -/
theorem innerOverlap_comm (x y : ℙ K V) : x.innerOverlap y = y.innerOverlap x := by
  rw [innerOverlap_def, innerOverlap_def, norm_inner_symm]

/-- The projective inner-product overlap is nonnegative. -/
theorem innerOverlap_nonneg (x y : ℙ K V) : 0 ≤ x.innerOverlap y :=
  norm_nonneg _

/-- By Cauchy–Schwarz, the projective inner-product overlap is at most `1`. -/
theorem innerOverlap_le_one (x y : ℙ K V) : x.innerOverlap y ≤ 1 :=
  (norm_inner_le_norm x.unitRep y.unitRep).trans
    (by rw [x.norm_unitRep, y.norm_unitRep, mul_one])

/-- Homogeneous evaluation formula for `Projectivization.innerOverlap` on nonzero vectors. -/
@[simp]
theorem innerOverlap_mk {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    (mk K u hu).innerOverlap (mk K v hv) = ‖⟪u, v⟫_K‖ / (‖u‖ * ‖v‖) := by
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ u (unitRep_ne_zero _) hu).mp (mk_unitRep (mk K u hu))
  obtain ⟨b, hb⟩ := (mk_eq_mk_iff' K _ v (unitRep_ne_zero _) hv).mp (mk_unitRep (mk K v hv))
  have ha1 : ‖a‖ = ‖u‖⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← norm_smul, ha, norm_unitRep])
  have hb1 : ‖b‖ = ‖v‖⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← norm_smul, hb, norm_unitRep])
  rw [innerOverlap_def, ← ha, ← hb, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
    RCLike.norm_conj, ha1, hb1, div_eq_mul_inv, mul_inv]
  ring

/-- On unit-norm representatives `u, v : V`, `([u]).innerOverlap [v] = ‖⟪u, v⟫_K‖`. -/
theorem innerOverlap_mk_of_norm_eq_one {u v : V} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (mk K u hu0).innerOverlap (mk K v hv0) = ‖⟪u, v⟫_K‖ := by
  rw [innerOverlap_mk, hu, hv, mul_one, div_one]

/-- Cauchy–Schwarz equality characterization: `x.innerOverlap y = 1` if and only if `x = y`. -/
@[simp, grind =]
theorem innerOverlap_eq_one_iff (x y : ℙ K V) : x.innerOverlap y = 1 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ innerOverlap_self x⟩
  rw [innerOverlap_def] at h
  have hcs : ‖⟪x.unitRep, y.unitRep⟫_K‖ = ‖x.unitRep‖ * ‖y.unitRep‖ := by
    rw [h, x.norm_unitRep, y.norm_unitRep, mul_one]
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff x.unitRep_ne_zero y.unitRep_ne_zero).mp hcs
  rw [← x.mk_unitRep, ← y.mk_unitRep]
  exact ((mk_eq_mk_iff' K _ _ _ _).mpr ⟨r, hr.symm⟩).symm

/-- Orthogonality characterization: `x.innerOverlap y = 0` iff `⟪x.unitRep, y.unitRep⟫_K = 0`. -/
theorem innerOverlap_eq_zero_iff (x y : ℙ K V) :
    x.innerOverlap y = 0 ↔ ⟪x.unitRep, y.unitRep⟫_K = 0 := by
  rw [innerOverlap_def, norm_eq_zero]

/-- Orthogonal nonzero vectors `u, v : V` have projective inner-product overlap `0`. -/
theorem innerOverlap_mk_of_inner_eq_zero {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ⟪u, v⟫_K = 0) :
    (mk K u hu).innerOverlap (mk K v hv) = 0 := by
  rw [innerOverlap_mk, h, norm_zero, zero_div]

/-- Any linear isometry `f : V →ₗᵢ[K] W` preserves `Projectivization.innerOverlap`. -/
theorem innerOverlap_linearIsometry {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace K W] (f : V →ₗᵢ[K] W) (x y : ℙ K V) :
    (map f.toLinearMap f.injective x).innerOverlap
      (map f.toLinearMap f.injective y) = x.innerOverlap y := by
  induction x using Projectivization.ind with | h u hu =>
  induction y using Projectivization.ind with | h v hv =>
  rw [map_mk, map_mk, innerOverlap_mk, innerOverlap_mk]
  change ‖⟪f u, f v⟫_K‖ / (‖f u‖ * ‖f v‖) = ‖⟪u, v⟫_K‖ / (‖u‖ * ‖v‖)
  rw [f.inner_map_map, f.norm_map, f.norm_map]

/-- Any linear isometry equivalence `e : V ≃ₗᵢ[K] W` preserves `Projectivization.innerOverlap`. -/
theorem innerOverlap_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace K W] (e : V ≃ₗᵢ[K] W) (x y : ℙ K V) :
    (map e.toLinearEquiv.toLinearMap e.injective x).innerOverlap
      (map e.toLinearEquiv.toLinearMap e.injective y) = x.innerOverlap y :=
  innerOverlap_linearIsometry e.toLinearIsometry x y

/-- The elliptic / Fubini–Study projective angular distance `arccos (x.innerOverlap y) ∈ [0, π/2]`
between `x, y : ℙ K V`. -/
noncomputable def angularDist (x y : ℙ K V) : ℝ :=
  Real.arccos (x.innerOverlap y)

/-- Unfolding equation for `Projectivization.angularDist`. -/
theorem angularDist_def (x y : ℙ K V) :
    x.angularDist y = Real.arccos (x.innerOverlap y) := by rfl

/-- The cosine of `x.angularDist y` recovers `x.innerOverlap y`. -/
@[simp]
theorem cos_angularDist (x y : ℙ K V) :
    Real.cos (x.angularDist y) = x.innerOverlap y :=
  Real.cos_arccos (by linarith [innerOverlap_nonneg x y]) (innerOverlap_le_one x y)

/-- The sine of `x.angularDist y` equals `√(1 - x.innerOverlap y ^ 2)`. -/
theorem sin_angularDist (x y : ℙ K V) :
    Real.sin (x.angularDist y) = Real.sqrt (1 - x.innerOverlap y ^ 2) :=
  Real.sin_arccos (x.innerOverlap y)

/-- The angular distance from a point to itself is zero. -/
@[simp]
theorem angularDist_self (x : ℙ K V) : x.angularDist x = 0 := by
  rw [angularDist_def, innerOverlap_self, Real.arccos_one]

/-- The angular distance is symmetric. -/
theorem angularDist_comm (x y : ℙ K V) : x.angularDist y = y.angularDist x := by
  rw [angularDist_def, angularDist_def, innerOverlap_comm]

/-- The angular distance is nonnegative. -/
theorem angularDist_nonneg (x y : ℙ K V) : 0 ≤ x.angularDist y :=
  Real.arccos_nonneg _

/-- The angular distance between any two projective points is at most `π / 2`. -/
theorem angularDist_le_pi_div_two (x y : ℙ K V) : x.angularDist y ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (innerOverlap_nonneg x y)

/-- Definiteness of `Projectivization.angularDist`: `x.angularDist y = 0 ↔ x = y`. -/
@[simp, grind =]
theorem angularDist_eq_zero_iff (x y : ℙ K V) : x.angularDist y = 0 ↔ x = y := by
  rw [angularDist_def, Real.arccos_eq_zero, ← innerOverlap_eq_one_iff]
  exact ⟨fun h ↦ le_antisymm (innerOverlap_le_one x y) h, fun h ↦ h.ge⟩

/-- `x.angularDist y = π / 2` if and only if `x.unitRep` and `y.unitRep` are orthogonal. -/
theorem angularDist_eq_pi_div_two_iff (x y : ℙ K V) :
    x.angularDist y = Real.pi / 2 ↔ ⟪x.unitRep, y.unitRep⟫_K = 0 := by
  rw [angularDist_def, Real.arccos_eq_pi_div_two, innerOverlap_eq_zero_iff]

/-- Orthogonal nonzero vectors `u, v : V` have projective angular distance `π / 2`. -/
theorem angularDist_mk_of_inner_eq_zero {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ⟪u, v⟫_K = 0) :
    (mk K u hu).angularDist (mk K v hv) = Real.pi / 2 := by
  rw [angularDist_def, innerOverlap_mk_of_inner_eq_zero hu hv h, Real.arccos_zero]

/-- Any linear isometry `f : V →ₗᵢ[K] W` preserves `Projectivization.angularDist`. -/
theorem angularDist_linearIsometry {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace K W] (f : V →ₗᵢ[K] W) (x y : ℙ K V) :
    (map f.toLinearMap f.injective x).angularDist
      (map f.toLinearMap f.injective y) = x.angularDist y := by
  rw [angularDist_def, angularDist_def, innerOverlap_linearIsometry]

/-- Any linear isometry equivalence `e : V ≃ₗᵢ[K] W` preserves `Projectivization.angularDist`. -/
theorem angularDist_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace K W] (e : V ≃ₗᵢ[K] W) (x y : ℙ K V) :
    (map e.toLinearEquiv.toLinearMap e.injective x).angularDist
      (map e.toLinearEquiv.toLinearMap e.injective y) = x.angularDist y :=
  angularDist_linearIsometry e.toLinearIsometry x y

/-! ### Exact conversion between chordal distance and angular distance -/

/-- Exact formula expressing `Projectivization.chordalDist` in terms of `innerOverlap`:
`x.chordalDist y = √(2 * (1 - x.innerOverlap y))`. -/
theorem chordalDist_eq_sqrt_two_mul_one_sub_innerOverlap (x y : ℙ K V) :
    x.chordalDist y = Real.sqrt (2 * (1 - x.innerOverlap y)) := by
  let u : V := x.unitRep
  let v : V := y.unitRep
  have hu1 : ‖u‖ = 1 := x.norm_unitRep
  have hv1 : ‖v‖ = 1 := y.norm_unitRep
  rw [chordalDist_eq_sInf_unitScalar x y]
  change sInf {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • u - v‖} =
    Real.sqrt (2 * (1 - ‖⟪u, v⟫_K‖))
  have hne : {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • u - v‖}.Nonempty :=
    ⟨‖(1 : K) • u - v‖, 1, norm_one, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • u - v‖} :=
    ⟨0, by rintro r ⟨_, -, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ (le_csInf hne ?_)
  · by_cases huv : ⟪u, v⟫_K = 0
    · refine (csInf_le hbdd ⟨1, norm_one, rfl⟩).trans_eq ?_
      have hsq : ‖(1 : K) • u - v‖ ^ 2 = 2 * (1 - ‖⟪u, v⟫_K‖) := by
        rw [one_smul, norm_sub_sq (𝕜 := K) u v, hu1, hv1, huv, map_zero, norm_zero]
        ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    · have hnorm_ne : ‖⟪u, v⟫_K‖ ≠ 0 := norm_ne_zero_iff.mpr huv
      have hofReal_ne : ((‖⟪u, v⟫_K‖ : ℝ) : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnorm_ne
      let ζ₀ : K := ⟪u, v⟫_K / ((‖⟪u, v⟫_K‖ : ℝ) : K)
      have hζ₀_norm : ‖ζ₀‖ = 1 := by
        rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self hnorm_ne]
      refine (csInf_le hbdd ⟨ζ₀, hζ₀_norm, rfl⟩).trans_eq ?_
      have hre : RCLike.re ⟪ζ₀ • u, v⟫_K = ‖⟪u, v⟫_K‖ := by
        have hprod : starRingEnd K ζ₀ * ⟪u, v⟫_K = ((‖⟪u, v⟫_K‖ : ℝ) : K) := by
          simp only [ζ₀, map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul]
          rw [sq, mul_div_cancel_right₀ _ hofReal_ne]
        rw [inner_smul_left, hprod, RCLike.ofReal_re]
      have hsq : ‖ζ₀ • u - v‖ ^ 2 = 2 * (1 - ‖⟪u, v⟫_K‖) := by
        rw [norm_sub_sq (𝕜 := K) (ζ₀ • u) v, norm_smul, hζ₀_norm, one_mul, hu1, hv1, hre]
        ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  · rintro r ⟨ζ, hζ1, rfl⟩
    have hre : RCLike.re ⟪ζ • u, v⟫_K ≤ ‖⟪u, v⟫_K‖ := calc
      RCLike.re ⟪ζ • u, v⟫_K ≤ ‖⟪ζ • u, v⟫_K‖ := RCLike.re_le_norm _
      _ = ‖⟪u, v⟫_K‖ := by rw [inner_smul_left, norm_mul, RCLike.norm_conj, hζ1, one_mul]
    have hsq : 2 * (1 - ‖⟪u, v⟫_K‖) ≤ ‖ζ • u - v‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := K) (ζ • u) v, norm_smul, hζ1, one_mul, hu1, hv1]
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- Exact chordal-to-angular conversion formula:
`x.chordalDist y = 2 * Real.sin (x.angularDist y / 2)`. -/
theorem chordalDist_eq_two_mul_sin_angularDist_div_two (x y : ℙ K V) :
    x.chordalDist y = 2 * Real.sin (x.angularDist y / 2) := by
  have h0 : 0 ≤ x.angularDist y := angularDist_nonneg x y
  have h2pi : x.angularDist y ≤ 2 * Real.pi := by
    linarith [angularDist_le_pi_div_two x y, Real.pi_pos]
  rw [chordalDist_eq_sqrt_two_mul_one_sub_innerOverlap, Real.sin_half_eq_sqrt h0 h2pi,
    cos_angularDist]
  nth_rw 2 [← Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2)]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-! ### Triangle inequality and scoped `MetricSpace` structure -/

private lemma inner_unit_sub_proj {v u : V} (hv : ‖v‖ = 1) :
    ⟪v, u - ⟪v, u⟫_K • v⟫_K = 0 := by
  have hvv : ⟪v, v⟫_K = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]

private lemma norm_sub_proj_of_norm_eq_one {v u : V} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    ‖u - ⟪v, u⟫_K • v‖ = Real.sqrt (1 - ‖⟪v, u⟫_K‖ ^ 2) := by
  let u_perp : V := u - ⟪v, u⟫_K • v
  have horth : ⟪u_perp, ⟪v, u⟫_K • v⟫_K = 0 := by
    rw [inner_smul_right, ← inner_conj_symm u_perp v]
    dsimp only [u_perp]
    rw [inner_unit_sub_proj hv, map_zero, mul_zero]
  have hdecomp : u = u_perp + ⟪v, u⟫_K • v := (sub_add_cancel u _).symm
  have hpyth : 1 = ‖u_perp‖ ^ 2 + ‖⟪v, u⟫_K‖ ^ 2 := by
    calc (1 : ℝ) = ‖u‖ ^ 2 := by rw [hu, one_pow]
      _ = ‖u_perp + ⟪v, u⟫_K • v‖ ^ 2 := by rw [← hdecomp]
      _ = ‖u_perp‖ ^ 2 + ‖⟪v, u⟫_K • v‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := K), horth, map_zero, mul_zero, add_zero]
      _ = ‖u_perp‖ ^ 2 + ‖⟪v, u⟫_K‖ ^ 2 := by rw [norm_smul, hv, mul_one]
  have hsq : ‖u_perp‖ ^ 2 = 1 - ‖⟪v, u⟫_K‖ ^ 2 := by linarith
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The elliptic / Fubini–Study angular distance satisfies the triangle inequality. -/
theorem angularDist_triangle (x y z : ℙ K V) :
    x.angularDist z ≤ x.angularDist y + y.angularDist z := by
  let u : V := x.unitRep
  let v : V := y.unitRep
  let w : V := z.unitRep
  have hu : ‖u‖ = 1 := x.norm_unitRep
  have hv : ‖v‖ = 1 := y.norm_unitRep
  have hw : ‖w‖ = 1 := z.norm_unitRep
  set α : ℝ := x.angularDist y
  set β : ℝ := y.angularDist z
  let u_perp : V := u - ⟪v, u⟫_K • v
  let w_perp : V := w - ⟪v, w⟫_K • v
  have hu_perp_norm : ‖u_perp‖ = Real.sin α := by
    rw [norm_sub_proj_of_norm_eq_one hv hu, sin_angularDist, innerOverlap_def, norm_inner_symm]
  have hw_perp_norm : ‖w_perp‖ = Real.sin β := by
    rw [norm_sub_proj_of_norm_eq_one hv hw, sin_angularDist, innerOverlap_def]
  have hvu_norm : ‖⟪v, u⟫_K‖ = Real.cos α := by
    rw [cos_angularDist, innerOverlap_def, norm_inner_symm]
  have hvw_norm : ‖⟪v, w⟫_K‖ = Real.cos β := by
    rw [cos_angularDist, innerOverlap_def]
  have hvv : ⟪v, v⟫_K = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hu_orth : ⟪u_perp, v⟫_K = 0 := by
    rw [← inner_conj_symm u_perp v]
    dsimp only [u_perp]
    rw [inner_unit_sub_proj hv, map_zero]
  have hw_orth : ⟪v, w_perp⟫_K = 0 := inner_unit_sub_proj hv
  have hinner_uw : ⟪u, w⟫_K = starRingEnd K ⟪v, u⟫_K * ⟪v, w⟫_K + ⟪u_perp, w_perp⟫_K := by
    calc ⟪u, w⟫_K = ⟪⟪v, u⟫_K • v + u_perp, ⟪v, w⟫_K • v + w_perp⟫_K := by
          rw [add_sub_cancel, add_sub_cancel]
      _ = starRingEnd K ⟪v, u⟫_K * ⟪v, w⟫_K + ⟪u_perp, w_perp⟫_K := by
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            hvv, hu_orth, hw_orth, mul_one, mul_zero, add_zero, zero_add]
          ring
  have hrev : ‖starRingEnd K ⟪v, u⟫_K * ⟪v, w⟫_K‖ - ‖⟪u_perp, w_perp⟫_K‖ ≤ ‖⟪u, w⟫_K‖ := by
    have htri := norm_add_le (⟪u, w⟫_K) (-⟪u_perp, w_perp⟫_K)
    have hdiff : ⟪u, w⟫_K + -⟪u_perp, w_perp⟫_K = starRingEnd K ⟪v, u⟫_K * ⟪v, w⟫_K := by
      rw [hinner_uw, add_neg_cancel_right]
    rw [hdiff, norm_neg] at htri
    linarith
  have hcs_perp : ‖⟪u_perp, w_perp⟫_K‖ ≤ Real.sin α * Real.sin β :=
    (norm_inner_le_norm u_perp w_perp).trans (by rw [hu_perp_norm, hw_perp_norm])
  have hprod_norm : ‖starRingEnd K ⟪v, u⟫_K * ⟪v, w⟫_K‖ = Real.cos α * Real.cos β := by
    rw [norm_mul, RCLike.norm_conj, hvu_norm, hvw_norm]
  have hcos_le : Real.cos (α + β) ≤ Real.cos (x.angularDist z) := by
    rw [Real.cos_add, cos_angularDist x z, innerOverlap_def x z]
    change Real.cos α * Real.cos β - Real.sin α * Real.sin β ≤ ‖⟪u, w⟫_K‖
    linarith
  have hxz_mem : x.angularDist z ∈ Set.Icc 0 Real.pi :=
    ⟨angularDist_nonneg x z, (angularDist_le_pi_div_two x z).trans (by linarith [Real.pi_pos])⟩
  have hab_mem : α + β ∈ Set.Icc 0 Real.pi :=
    ⟨add_nonneg (angularDist_nonneg x y) (angularDist_nonneg y z),
      by linarith [angularDist_le_pi_div_two x y, angularDist_le_pi_div_two y z]⟩
  exact (Real.strictAntiOn_cos.le_iff_ge hab_mem hxz_mem).mp hcos_le

namespace Elliptic

/-- The elliptic / Fubini–Study angular `MetricSpace` structure on `ℙ K V` over an `RCLike`
field `K`, scoped inside `Projectivization.Elliptic`. -/
noncomputable scoped instance instMetricSpace : MetricSpace (ℙ K V) where
  dist := angularDist
  dist_self := angularDist_self
  dist_comm := angularDist_comm
  dist_triangle := angularDist_triangle
  eq_of_dist_eq_zero h := (angularDist_eq_zero_iff _ _).mp h

/-- The distance in the scoped elliptic / Fubini–Study metric space agrees definitionally with
`angularDist`. -/
@[simp, grind =]
theorem dist_eq_angularDist (x y : ℙ K V) :
    dist x y = x.angularDist y := rfl

end Elliptic

end Overlap

/-! ### Real elliptic specialization and unit-sphere quotient formula -/

section RealElliptic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Over `ℝ`, the angular distance between `[u]` and `[v]` equals the smaller of the unoriented
Euclidean angle `angle u v` and its supplement `π - angle u v`. -/
theorem angularDist_mk_real {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    (mk ℝ u hu).angularDist (mk ℝ v hv) =
      min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v) := by
  let t : ℝ := ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)
  have ht_angle : Real.arccos t = InnerProductGeometry.angle u v := by
    rw [show t = Real.cos (InnerProductGeometry.angle u v) from
      (InnerProductGeometry.cos_angle u v).symm,
      Real.arccos_cos (InnerProductGeometry.angle_nonneg u v)
        (InnerProductGeometry.angle_le_pi u v)]
  have hnorm_nonneg : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  have hoverlap : (mk ℝ u hu).innerOverlap (mk ℝ v hv) = |t| := by
    rw [innerOverlap_mk, Real.norm_eq_abs, ← abs_of_nonneg hnorm_nonneg, ← abs_div]
  rw [angularDist_def, hoverlap, abs_eq_max_neg, Real.antitone_arccos.map_max,
    Real.arccos_neg, ht_angle]

/-- Over `ℝ`, `x.angularDist y` equals the minimum of `angle x.unitRep y.unitRep` and its
supplement `π - angle x.unitRep y.unitRep`. -/
theorem angularDist_eq_min_angle_unitRep (x y : ℙ ℝ V) :
    x.angularDist y =
      min (InnerProductGeometry.angle x.unitRep y.unitRep)
        (Real.pi - InnerProductGeometry.angle x.unitRep y.unitRep) := by
  conv_lhs => rw [← x.mk_unitRep, ← y.mk_unitRep]
  exact angularDist_mk_real x.unitRep_ne_zero y.unitRep_ne_zero

/-- Over `ℝ`, `x.angularDist y` equals the infimum of the unoriented spherical angle `angle p q`
over all unit-sphere representatives `p, q ∈ Metric.sphere (0 : V) 1` of `x` and `y`. -/
theorem angularDist_eq_sInf_sphere_angle (x y : ℙ ℝ V) :
    x.angularDist y =
      sInf {θ : ℝ | ∃ (p q : Metric.sphere (0 : V) 1) (hp : (p : V) ≠ 0) (hq : (q : V) ≠ 0),
        mk ℝ (p : V) hp = x ∧ mk ℝ (q : V) hq = y ∧
          θ = InnerProductGeometry.angle (p : V) (q : V)} := by
  set S : Set ℝ := {θ : ℝ | ∃ (p q : Metric.sphere (0 : V) 1)
    (hp : (p : V) ≠ 0) (hq : (q : V) ≠ 0),
      mk ℝ (p : V) hp = x ∧ mk ℝ (q : V) hq = y ∧
        θ = InnerProductGeometry.angle (p : V) (q : V)}
  let p₀ : Metric.sphere (0 : V) 1 := ⟨x.unitRep, mem_sphere_zero_iff_norm.mpr x.norm_unitRep⟩
  let p₁ : Metric.sphere (0 : V) 1 :=
    ⟨-x.unitRep, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, x.norm_unitRep])⟩
  let q₀ : Metric.sphere (0 : V) 1 := ⟨y.unitRep, mem_sphere_zero_iff_norm.mpr y.norm_unitRep⟩
  have hp₁_ne : (p₁ : V) ≠ 0 := neg_ne_zero.mpr x.unitRep_ne_zero
  have hp₁_mk : mk ℝ (p₁ : V) hp₁_ne = x := by
    rw [← x.mk_unitRep]
    exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨-1, by simp [p₁]⟩
  have haS : InnerProductGeometry.angle x.unitRep y.unitRep ∈ S :=
    ⟨p₀, q₀, x.unitRep_ne_zero, y.unitRep_ne_zero, x.mk_unitRep, y.mk_unitRep, rfl⟩
  have hbS : Real.pi - InnerProductGeometry.angle x.unitRep y.unitRep ∈ S :=
    ⟨p₁, q₀, hp₁_ne, y.unitRep_ne_zero, hp₁_mk, y.mk_unitRep,
      (InnerProductGeometry.angle_neg_left x.unitRep y.unitRep).symm⟩
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨p, q, -, -, -, -, rfl⟩
    exact InnerProductGeometry.angle_nonneg _ _⟩
  refine le_antisymm (le_csInf ⟨_, haS⟩ ?_) ?_
  · rintro _ ⟨p, q, hp, hq, hpx, hqy, rfl⟩
    rw [← hpx, ← hqy, angularDist_mk_real hp hq]
    exact min_le_left _ _
  · rw [angularDist_eq_min_angle_unitRep]
    exact le_min (csInf_le hbdd haS) (csInf_le hbdd hbS)

end RealElliptic

end Projectivization
