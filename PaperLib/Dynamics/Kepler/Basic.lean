module

public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Planar Two-Body Orbital Kinematics and Laplace–Runge–Lenz Theory

Reusable planar two-body orbital kinematics and Laplace–Runge–Lenz eccentricity theory on
`EuclideanSpace ℝ (Fin 2)`. Establishes the counterclockwise quarter-turn rotation
`Dynamics.rot90`, the planar cross-area form `Dynamics.planarCross`, orthogonal frame
decomposition and polar-angle differentiation, specific angular momentum
`Dynamics.specificAngMom`, the Laplace–Runge–Lenz eccentricity vector `Dynamics.eccentricityVec`,
conic orbital identities, radial/transverse velocity decompositions, true-anomaly bridges, and
concrete circular, elliptic, and degenerate orbital witnesses.

## Main declarations

- `Dynamics.rot90`, `Dynamics.rot90_apply`, `Dynamics.rot90_apply_zero`,
  `Dynamics.rot90_apply_one`, `Dynamics.rot90_rot90`, `Dynamics.inner_rot90_self`,
  `Dynamics.inner_rot90_right`, `Dynamics.norm_rot90`, `Dynamics.hasDerivAt_rot90`:
  planar quarter-turn linear isometry on `EuclideanSpace ℝ (Fin 2)` and its properties.
- `Dynamics.planarCross`, `Dynamics.planarCross_apply`, `Dynamics.planarCross_self`,
  `Dynamics.planarCross_skew`, `Dynamics.planarCross_rot90_left`,
  `Dynamics.planarCross_rot90_right`, `Dynamics.planarCross_sq_add_inner_sq`,
  `Dynamics.abs_planarCross_le`, `Dynamics.hasDerivAt_planarCross`,
  `Dynamics.planar_ortho_decomp`, `Dynamics.planarCross_eq_zero_iff_exists_smul`:
  planar signed-area cross form, Lagrange identity, orthogonal decomposition, and collinearity.
- `Dynamics.hasDerivAt_norm_of_ne_zero`, `Dynamics.hasDerivAt_inv_norm_smul`,
  `Dynamics.hasDerivAt_polar_angle`, `Dynamics.exists_hasDerivAt_polar_angle_unitCircle`,
  `Dynamics.exists_hasDerivAt_polar_angle_near`:
  derivatives of radial distance, unit radial vector, and local polar-angle lifts.
- `Dynamics.specificAngMom`, `Dynamics.eccentricityVec`, `Dynamics.eccentricity`,
  `Dynamics.orbitalParameter`, `Dynamics.eccentricityCos`, `Dynamics.eccentricitySin`:
  angular momentum, Laplace–Runge–Lenz eccentricity vector, scalar eccentricity, semi-latus
  rectum, and projected eccentricity components.
- `Dynamics.eccentricityCos_eq`, `Dynamics.one_add_eccentricityCos_eq`,
  `Dynamics.one_add_eccentricityCos_pos`, `Dynamics.norm_mul_one_add_eccentricityCos`,
  `Dynamics.eccentricitySin_eq`, `Dynamics.eccentricityCos_sq_add_eccentricitySin_sq`,
  `Dynamics.radial_velocity_eq`, `Dynamics.transverse_velocity_eq`,
  `Dynamics.specificAngMom_eq_sqrt`, `Dynamics.norm_sq_velocity_eq_orbital`,
  `Dynamics.eccentricityCos_eq_mul_cos_of_trueAnomaly`,
  `Dynamics.eccentricitySin_eq_mul_sin_of_trueAnomaly`:
  conic equations, velocity decompositions, vis-viva norm identity, and true-anomaly bridges.
- `Dynamics.circularOrbit_kinematics_witness`, `Dynamics.ellipticOrbit_kinematics_witness`,
  `Dynamics.degenerateOrbit_kinematics_witness`:
  concrete circular, elliptic rational-conic, and collinear degeneracy witnesses.

## References

* Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo, *Characterization
  of Singular Arcs in Spacecraft Trajectory Optimization*, arXiv:2311.04123 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace Topology

/-! ### Planar quarter-turn rotation -/

section Rot90

/-- Counterclockwise quarter-turn rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ on
`EuclideanSpace ℝ (Fin 2)`, bundled as a linear isometry. -/
def rot90 : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[-x 1, x 0]
  map_add' x y := by
    ext i; fin_cases i
    · simp [add_comm]
    · simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [PiLp.toLp_apply]; ring

/-- Definitional formula for `Dynamics.rot90`. -/
lemma rot90_def (x : EuclideanSpace ℝ (Fin 2)) : rot90 x = !₂[-x 1, x 0] := by rfl

/-- Coordinate representation of `Dynamics.rot90 x`. -/
lemma rot90_apply (x : EuclideanSpace ℝ (Fin 2)) : rot90 x = !₂[-x 1, x 0] := by rfl

/-- Zeroth coordinate of `Dynamics.rot90 x`. -/
@[simp, grind =]
lemma rot90_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rot90 x 0 = -x 1 := by rfl

/-- First coordinate of `Dynamics.rot90 x`. -/
@[simp, grind =]
lemma rot90_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rot90 x 1 = x 0 := by rfl

/-- Applying `Dynamics.rot90` twice negates any vector in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
lemma rot90_rot90 (x : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 x) = -x := by
  ext i; fin_cases i <;> simp

/-- `Dynamics.rot90 x` is orthogonal to `x` on the left. -/
@[simp, grind =]
lemma inner_rot90_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 x, x⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    rot90_apply_zero, rot90_apply_one]
  ring

/-- `x` is orthogonal to `Dynamics.rot90 x` on the right. -/
@[simp, grind =]
lemma inner_self_rot90 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rot90 x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rot90_self]

/-- Skew-adjointness of `Dynamics.rot90` with respect to the real inner product. -/
lemma inner_rot90_right (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, rot90 y⟫_ℝ = -⟪rot90 x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    rot90_apply_zero, rot90_apply_one]
  ring

/-- `Dynamics.rot90` preserves inner products. -/
@[grind =]
lemma inner_rot90_rot90 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90 x, rot90 y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    rot90_apply_zero, rot90_apply_one]
  ring

/-- `Dynamics.rot90` preserves norms. -/
lemma norm_rot90 (x : EuclideanSpace ℝ (Fin 2)) : ‖rot90 x‖ = ‖x‖ := rot90.norm_map x

/-- `Dynamics.rot90 x` vanishes if and only if `x` vanishes. -/
@[simp, grind =]
lemma rot90_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) : rot90 x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_rot90, norm_eq_zero]

/-- Derivative of `s ↦ Dynamics.rot90 (u s)` along a differentiable curve. -/
theorem hasDerivAt_rot90 {u : ℝ → EuclideanSpace ℝ (Fin 2)} {u' : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ rot90 (u s)) (rot90 u') t :=
  rot90.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu

end Rot90

/-! ### Planar cross-area form and orthogonal decomposition -/

section PlanarCross

/-- Planar signed-area cross form
$\mathrm{cross}(u, w) = \langle J u, w \rangle = u_0 w_1 - u_1 w_0$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCross (u w : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪rot90 u, w⟫_ℝ

/-- Definitional formula for `Dynamics.planarCross`. -/
lemma planarCross_def (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross u w = ⟪rot90 u, w⟫_ℝ := by rfl

/-- Coordinate expansion `u 0 * w 1 - u 1 * w 0` of `Dynamics.planarCross`. -/
lemma planarCross_apply (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross u w = u 0 * w 1 - u 1 * w 0 := by
  simp only [planarCross_def, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, rot90_apply_zero, rot90_apply_one]
  ring

/-- Alternating property `Dynamics.planarCross u u = 0`. -/
@[simp, grind =]
lemma planarCross_self (u : EuclideanSpace ℝ (Fin 2)) :
    planarCross u u = 0 := by rw [planarCross_def, inner_rot90_self]

/-- Skew-symmetry `Dynamics.planarCross u w = -Dynamics.planarCross w u`. -/
lemma planarCross_skew (u w : EuclideanSpace ℝ (Fin 2)) : planarCross u w = -planarCross w u := by
  rw [planarCross_def, planarCross_def, ← inner_rot90_right, real_inner_comm]

/-- Left zero vanishing for `Dynamics.planarCross`. -/
@[simp, grind =]
lemma planarCross_zero_left (w : EuclideanSpace ℝ (Fin 2)) :
    planarCross 0 w = 0 := by rw [planarCross_def, map_zero, inner_zero_left]

/-- Right zero vanishing for `Dynamics.planarCross`. -/
@[simp, grind =]
lemma planarCross_zero_right (u : EuclideanSpace ℝ (Fin 2)) :
    planarCross u 0 = 0 := by rw [planarCross_def, inner_zero_right]

/-- Left negation for `Dynamics.planarCross`. -/
@[simp, grind =]
lemma planarCross_neg_left (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross (-u) w = -planarCross u w := by
  rw [planarCross_def, map_neg, inner_neg_left, planarCross_def]

/-- Right negation for `Dynamics.planarCross`. -/
@[simp, grind =]
lemma planarCross_neg_right (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (-w) = -planarCross u w := by
  rw [planarCross_def, inner_neg_right, planarCross_def]

/-- Left additivity of `Dynamics.planarCross`. -/
lemma planarCross_add_left (u₁ u₂ w : EuclideanSpace ℝ (Fin 2)) :
    planarCross (u₁ + u₂) w = planarCross u₁ w + planarCross u₂ w := by
  rw [planarCross_def, map_add, inner_add_left, planarCross_def, planarCross_def]

/-- Right additivity of `Dynamics.planarCross`. -/
lemma planarCross_add_right (u w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (w₁ + w₂) = planarCross u w₁ + planarCross u w₂ := by
  rw [planarCross_def, inner_add_right, planarCross_def, planarCross_def]

/-- Left subtractivity of `Dynamics.planarCross`. -/
lemma planarCross_sub_left (u₁ u₂ w : EuclideanSpace ℝ (Fin 2)) :
    planarCross (u₁ - u₂) w = planarCross u₁ w - planarCross u₂ w := by
  rw [planarCross_def, map_sub, inner_sub_left, planarCross_def, planarCross_def]

/-- Right subtractivity of `Dynamics.planarCross`. -/
lemma planarCross_sub_right (u w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (w₁ - w₂) = planarCross u w₁ - planarCross u w₂ := by
  rw [planarCross_def, inner_sub_right, planarCross_def, planarCross_def]

/-- Left homogeneity of `Dynamics.planarCross`. -/
@[simp, grind =]
lemma planarCross_smul_left (c : ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross (c • u) w = c * planarCross u w := by
  rw [planarCross_def, map_smul, real_inner_smul_left, planarCross_def]

/-- Right homogeneity of `Dynamics.planarCross`. -/
@[simp, grind =]
lemma planarCross_smul_right (c : ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (c • w) = c * planarCross u w := by
  rw [planarCross_def, real_inner_smul_right, planarCross_def]

/-- Applying `Dynamics.rot90` to the left argument of `Dynamics.planarCross` gives `-⟪u, w⟫_ℝ`. -/
@[simp, grind =]
lemma planarCross_rot90_left (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross (rot90 u) w = -⟪u, w⟫_ℝ := by rw [planarCross_def, rot90_rot90, inner_neg_left]

/-- Applying `Dynamics.rot90` to the right argument of `Dynamics.planarCross` gives `⟪u, w⟫_ℝ`. -/
@[simp, grind =]
lemma planarCross_rot90_right (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (rot90 w) = ⟪u, w⟫_ℝ := by rw [planarCross_def, inner_rot90_rot90]

/-- Planar Lagrange identity $(u \wedge w)^2 + \langle u, w \rangle^2 = \|u\|^2 \|w\|^2$. -/
theorem planarCross_sq_add_inner_sq (u w : EuclideanSpace ℝ (Fin 2)) :
    planarCross u w ^ 2 + ⟪u, w⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [planarCross_apply, PiLp.inner_apply, Fin.sum_univ_two,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Cauchy–Schwarz area bound $|u \wedge w| \le \|u\|\,\|w\|$ for `Dynamics.planarCross`. -/
theorem abs_planarCross_le (u w : EuclideanSpace ℝ (Fin 2)) :
    |planarCross u w| ≤ ‖u‖ * ‖w‖ := by
  have hsq : planarCross u w ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, ← planarCross_sq_add_inner_sq u w]
    linarith [sq_nonneg ⟪u, w⟫_ℝ]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg u) (norm_nonneg w)))

/-- Product rule for `Dynamics.planarCross` along differentiable planar curves. -/
theorem hasDerivAt_planarCross {u w : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u' w' : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ planarCross (u s) (w s))
      (planarCross (u t) w' + planarCross u' (w t)) t := by
  refine ((hasDerivAt_rot90 hu).inner ℝ hw).congr_deriv ?_
  rw [planarCross_def, planarCross_def]

/-- Orthogonal frame decomposition of any planar vector `w` along a nonzero vector `u` and its
quarter-turn `Dynamics.rot90 u`. -/
theorem planar_ortho_decomp {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = (⟪u, w⟫_ℝ / ‖u‖ ^ 2) • u + (planarCross u w / ‖u‖ ^ 2) • rot90 u := by
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm ⊢
  ext i
  match i with
  | 0 =>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, planarCross_apply,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    field_simp [hnorm]; ring
  | 1 =>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_apply_one, planarCross_apply,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    field_simp [hnorm]; ring

/-- For nonzero `u`, `Dynamics.planarCross u w = 0` holds if and only if `w` is a scalar multiple
of `u`. -/
theorem planarCross_eq_zero_iff_exists_smul {u w : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    planarCross u w = 0 ↔ ∃ c : ℝ, w = c • u := by
  refine ⟨fun h ↦ ⟨⟪u, w⟫_ℝ / ‖u‖ ^ 2, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · conv_lhs => rw [planar_ortho_decomp hu w, h, zero_div, zero_smul, add_zero]
  · rw [hc, planarCross_smul_right, planarCross_self, mul_zero]

end PlanarCross

/-! ### Radial norm, unit vector, and polar-angle differentiation -/

section PolarCalculus

/-- Derivative of the norm `s ↦ ‖u s‖` at a point where `u t ≠ 0`. -/
theorem hasDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → E} {u' : E} {t : ℝ} (hu : HasDerivAt u u' t) (hut : u t ≠ 0) :
    HasDerivAt (fun s ↦ ‖u s‖) (⟪u t, u'⟫_ℝ / ‖u t‖) t := by
  have hpos : ‖u t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hut)
  have hsqrt : HasDerivAt (fun s ↦ √(‖u s‖ ^ 2))
      ((1 / (2 * √(‖u t‖ ^ 2))) * (2 * ⟪u t, u'⟫_ℝ)) t :=
    (Real.hasDerivAt_sqrt hpos).comp t hu.norm_sq
  have hsqrt' : HasDerivAt (fun s ↦ ‖u s‖)
      ((1 / (2 * √(‖u t‖ ^ 2))) * (2 * ⟪u t, u'⟫_ℝ)) t :=
    hsqrt.congr_of_eventuallyEq (.of_forall fun s ↦ (Real.sqrt_sq (norm_nonneg (u s))).symm)
  refine hsqrt'.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg (u t))]
  have hrn : ‖u t‖ ≠ 0 := norm_ne_zero_iff.mpr hut
  field_simp [hrn]

/-- Derivative of the radial unit vector `s ↦ ‖u s‖⁻¹ • u s` at a point where `u t ≠ 0`. -/
theorem hasDerivAt_inv_norm_smul {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hu : HasDerivAt u u' t) (hut : u t ≠ 0) :
    HasDerivAt (fun s ↦ ‖u s‖⁻¹ • u s)
      ((planarCross (u t) u' / ‖u t‖ ^ 3) • rot90 (u t)) t := by
  have hrn : ‖u t‖ ≠ 0 := norm_ne_zero_iff.mpr hut
  refine ((hasDerivAt_norm_of_ne_zero hu hut).inv hrn |>.smul hu).congr_deriv ?_
  calc ‖u t‖⁻¹ • u' + (-(⟪u t, u'⟫_ℝ / ‖u t‖) / ‖u t‖ ^ 2) • u t
      = ‖u t‖⁻¹ • ((⟪u t, u'⟫_ℝ / ‖u t‖ ^ 2) • u t +
          (planarCross (u t) u' / ‖u t‖ ^ 2) • rot90 (u t)) +
          (-(⟪u t, u'⟫_ℝ / ‖u t‖) / ‖u t‖ ^ 2) • u t := by
        nth_rw 1 [planar_ortho_decomp hut u']
    _ = (‖u t‖⁻¹ * (⟪u t, u'⟫_ℝ / ‖u t‖ ^ 2) + -(⟪u t, u'⟫_ℝ / ‖u t‖) / ‖u t‖ ^ 2) • u t +
          (‖u t‖⁻¹ * (planarCross (u t) u' / ‖u t‖ ^ 2)) • rot90 (u t) := by
        rw [smul_add, smul_smul, smul_smul, add_right_comm, ← add_smul]
    _ = (planarCross (u t) u' / ‖u t‖ ^ 3) • rot90 (u t) := by
        have hzero : ‖u t‖⁻¹ * (⟪u t, u'⟫_ℝ / ‖u t‖ ^ 2) +
            -(⟪u t, u'⟫_ℝ / ‖u t‖) / ‖u t‖ ^ 2 = 0 := by field_simp [hrn]; ring
        have hcoeff : ‖u t‖⁻¹ * (planarCross (u t) u' / ‖u t‖ ^ 2) =
            planarCross (u t) u' / ‖u t‖ ^ 3 := by field_simp [hrn]
        rw [hzero, zero_smul, zero_add, hcoeff]

/-- Polar-angle derivative and radial-angular velocity decomposition along a differentiable planar
curve whose unit direction matches `s ↦ !₂[Real.cos (φ s), Real.sin (φ s)]` near `t`. -/
theorem hasDerivAt_polar_angle {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u' : EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {φ' t : ℝ}
    (hu : HasDerivAt u u' t) (hut : u t ≠ 0) (hφ : HasDerivAt φ φ' t)
    (hdir : ∀ᶠ s in 𝓝 t, ‖u s‖⁻¹ • u s = !₂[Real.cos (φ s), Real.sin (φ s)]) :
    φ' = planarCross (u t) u' / ‖u t‖ ^ 2 ∧
      u' = (⟪u t, u'⟫_ℝ / ‖u t‖ ^ 2) • u t + φ' • rot90 (u t) := by
  have hrn : ‖u t‖ ≠ 0 := norm_ne_zero_iff.mpr hut
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have heq : (fun s ↦ !₂[Real.cos (φ s), Real.sin (φ s)]) =
      fun s ↦ Real.cos (φ s) • e₀ + Real.sin (φ s) • e₁ := by
    funext s; ext i; fin_cases i <;> simp [e₀, e₁]
  have hc := (Real.hasDerivAt_cos (φ t)).comp t hφ
  have hs := (Real.hasDerivAt_sin (φ t)).comp t hφ
  have htrig : HasDerivAt (fun s ↦ !₂[Real.cos (φ s), Real.sin (φ s)])
      ((-Real.sin (φ t) * φ') • e₀ + (Real.cos (φ t) * φ') • e₁) t := by
    rw [heq]; exact (hc.smul_const e₀).add (hs.smul_const e₁)
  have huniq := ((hasDerivAt_inv_norm_smul hu hut).congr_of_eventuallyEq
    (hdir.mono fun _ h ↦ h.symm)).unique htrig
  have hrot_dir : (-Real.sin (φ t) * φ') • e₀ + (Real.cos (φ t) * φ') • e₁ =
      (φ' / ‖u t‖) • rot90 (u t) := by
    have hdir_t := hdir.self_of_nhds
    have hcos : Real.cos (φ t) = ‖u t‖⁻¹ * u t 0 := by
      simpa [PiLp.toLp_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hdir_t.symm
    have hsin : Real.sin (φ t) = ‖u t‖⁻¹ * u t 1 := by
      simpa [PiLp.toLp_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hdir_t.symm
    ext i; fin_cases i <;> simp [e₀, e₁, hcos, hsin, div_eq_mul_inv] <;> ring
  rw [hrot_dir] at huniq
  have hsub : (planarCross (u t) u' / ‖u t‖ ^ 3 - φ' / ‖u t‖) • rot90 (u t) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact huniq
  have hcoeff : planarCross (u t) u' / ‖u t‖ ^ 3 = φ' / ‖u t‖ :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (by simp [hut]))
  have hφ' : φ' = planarCross (u t) u' / ‖u t‖ ^ 2 := by
    have hmul := congrArg (· * ‖u t‖) hcoeff
    rw [div_mul_cancel₀ _ hrn] at hmul; rw [← hmul]; field_simp [hrn]
  exact ⟨hφ', hφ' ▸ planar_ortho_decomp hut u'⟩

private lemma cos_sin_arctan_div {a b : ℝ} (ha : 0 < a) (hab : a ^ 2 + b ^ 2 = 1) :
    Real.cos (Real.arctan (b / a)) = a ∧ Real.sin (Real.arctan (b / a)) = b := by
  have hsq : 1 + (b / a) ^ 2 = a⁻¹ ^ 2 := by field_simp [ha.ne']; linarith [hab]
  have hsqrt : √(1 + (b / a) ^ 2) = a⁻¹ := by rw [hsq, Real.sqrt_sq (inv_pos.mpr ha).le]
  exact ⟨by rw [Real.cos_arctan, hsqrt, one_div, inv_inv],
    by rw [Real.sin_arctan, hsqrt, div_inv_eq_mul, div_mul_cancel₀ _ ha.ne']⟩

private lemma exists_hasDerivAt_arctan_unit_of_pos {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hsq : ∀ᶠ s in 𝓝 t, f s ^ 2 + g s ^ 2 = 1) (hf0 : 0 < f t) :
    ∃ ψ : ℝ → ℝ, ∃ ψ' : ℝ, HasDerivAt ψ ψ' t ∧
      ∀ᶠ s in 𝓝 t, Real.cos (ψ s) = f s ∧ Real.sin (ψ s) = g s := by
  refine ⟨fun s ↦ Real.arctan (g s / f s), _, (hg.div hf hf0.ne').arctan, ?_⟩
  filter_upwards [hsq, hf.continuousAt.eventually (isOpen_Ioi.mem_nhds hf0)] with s hs hfs
  exact cos_sin_arctan_div hfs hs

private lemma toLp_eq_of_cos_sin {z : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hc : Real.cos α = z 0) (hs : Real.sin α = z 1) :
    z = !₂[Real.cos α, Real.sin α] := by
  ext i; fin_cases i <;> simp [hc, hs]

/-- Local differentiable polar-angle lift along any differentiable unit-circle curve
`z : ℝ → EuclideanSpace ℝ (Fin 2)` with `‖z s‖ = 1` near `t`. -/
theorem exists_hasDerivAt_polar_angle_unitCircle {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z' : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hz : HasDerivAt z z' t) (hnorm : ∀ᶠ s in 𝓝 t, ‖z s‖ = 1) :
    ∃ φ : ℝ → ℝ, ∃ φ' : ℝ, HasDerivAt φ φ' t ∧
      ∀ᶠ s in 𝓝 t, z s = !₂[Real.cos (φ s), Real.sin (φ s)] := by
  have hcoord : ∀ i : Fin 2, HasDerivAt (fun s ↦ z s i) (z' i) t := fun i ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hz
  have hz0 := hcoord 0
  have hz1 := hcoord 1
  have hsq_ev : ∀ᶠ s in 𝓝 t, z s 0 ^ 2 + z s 1 ^ 2 = 1 := by
    filter_upwards [hnorm] with s hs
    have h2 := congrArg (· ^ 2) hs
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h2
  have hsq_t : z t 0 ^ 2 + z t 1 ^ 2 = 1 := hsq_ev.self_of_nhds
  rcases lt_trichotomy (z t 0) 0 with h0_neg | h0_eq | h0_pos
  · obtain ⟨ψ, ψ', hψ, hev⟩ := exists_hasDerivAt_arctan_unit_of_pos hz0.fun_neg hz1.fun_neg
      (hsq_ev.mono fun s hs ↦ by dsimp only; linear_combination hs) (neg_pos.mpr h0_neg)
    refine ⟨fun s ↦ ψ s + Real.pi, ψ', hψ.add_const Real.pi, hev.mono fun s ⟨hc, hs⟩ ↦
      toLp_eq_of_cos_sin (by rw [Real.cos_add_pi, hc, neg_neg])
        (by rw [Real.sin_add_pi, hs, neg_neg])⟩
  · have h1_sq : z t 1 ^ 2 = 1 := by rwa [h0_eq, zero_pow two_ne_zero, zero_add] at hsq_t
    have h1_ne : z t 1 ≠ 0 := fun h ↦ by norm_num [h] at h1_sq
    rcases lt_or_gt_of_ne h1_ne with h1_neg | h1_pos
    · obtain ⟨ψ, ψ', hψ, hev⟩ := exists_hasDerivAt_arctan_unit_of_pos hz1.fun_neg hz0.fun_neg
        (hsq_ev.mono fun s hs ↦ by dsimp only; linear_combination hs) (neg_pos.mpr h1_neg)
      refine ⟨fun s ↦ -(ψ s + Real.pi / 2), -ψ', (hψ.add_const (Real.pi / 2)).neg,
        hev.mono fun s ⟨hc, hs⟩ ↦ toLp_eq_of_cos_sin
          (by rw [Real.cos_neg, Real.cos_add_pi_div_two, hs, neg_neg])
          (by rw [Real.sin_neg, Real.sin_add_pi_div_two, hc, neg_neg])⟩
    · obtain ⟨ψ, ψ', hψ, hev⟩ := exists_hasDerivAt_arctan_unit_of_pos hz1 hz0
        (hsq_ev.mono fun s hs ↦ by linear_combination hs) h1_pos
      refine ⟨fun s ↦ Real.pi / 2 - ψ s, -ψ', hψ.const_sub (Real.pi / 2),
        hev.mono fun s ⟨hc, hs⟩ ↦ toLp_eq_of_cos_sin
          (by rw [Real.cos_pi_div_two_sub, hs]) (by rw [Real.sin_pi_div_two_sub, hc])⟩
  · obtain ⟨ψ, ψ', hψ, hev⟩ := exists_hasDerivAt_arctan_unit_of_pos hz0 hz1 hsq_ev h0_pos
    exact ⟨ψ, ψ', hψ, hev.mono fun s ⟨hc, hs⟩ ↦ toLp_eq_of_cos_sin hc hs⟩

/-- Local differentiable polar-angle lift along any differentiable planar curve `u` with
`u t ≠ 0`, yielding `φ` with `HasDerivAt φ (planarCross (u t) u' / ‖u t‖ ^ 2) t`. -/
theorem exists_hasDerivAt_polar_angle_near {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hu : HasDerivAt u u' t) (hut : u t ≠ 0) :
    ∃ φ : ℝ → ℝ, HasDerivAt φ (planarCross (u t) u' / ‖u t‖ ^ 2) t ∧
      ∀ᶠ s in 𝓝 t, ‖u s‖⁻¹ • u s = !₂[Real.cos (φ s), Real.sin (φ s)] := by
  have hnorm : ∀ᶠ s in 𝓝 t, ‖‖u s‖⁻¹ • u s‖ = 1 := by
    filter_upwards [hu.continuousAt.eventually_ne hut] with s hs
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]
  obtain ⟨φ, φ', hφ, hdir⟩ :=
    exists_hasDerivAt_polar_angle_unitCircle (hasDerivAt_inv_norm_smul hu hut) hnorm
  obtain ⟨hφ', -⟩ := hasDerivAt_polar_angle hu hut hφ hdir
  exact ⟨φ, hφ' ▸ hφ, hdir⟩

end PolarCalculus

/-! ### Planar two-body orbital kinematics and Laplace–Runge–Lenz eccentricity -/

section EccentricityKinematics

/-- Specific planar angular momentum $h(r, v) = r \wedge v = r_0 v_1 - r_1 v_0$ of a relative
position-velocity pair `(r, v)`. -/
noncomputable def specificAngMom (r v : EuclideanSpace ℝ (Fin 2)) : ℝ := planarCross r v

/-- Definitional formula for `Dynamics.specificAngMom`. -/
lemma specificAngMom_def (r v : EuclideanSpace ℝ (Fin 2)) :
    specificAngMom r v = planarCross r v := by rfl

/-- Coordinate formula `r 0 * v 1 - r 1 * v 0` for `Dynamics.specificAngMom`. -/
lemma specificAngMom_apply (r v : EuclideanSpace ℝ (Fin 2)) :
    specificAngMom r v = r 0 * v 1 - r 1 * v 0 := planarCross_apply r v

/-- Specific angular momentum vanishes when position and velocity coincide. -/
@[simp, grind =]
lemma specificAngMom_self (r : EuclideanSpace ℝ (Fin 2)) :
    specificAngMom r r = 0 := planarCross_self r

/-- Left zero vanishing for `Dynamics.specificAngMom`. -/
@[simp, grind =]
lemma specificAngMom_zero_left (v : EuclideanSpace ℝ (Fin 2)) :
    specificAngMom 0 v = 0 := planarCross_zero_left v

/-- Right zero vanishing for `Dynamics.specificAngMom`. -/
@[simp, grind =]
lemma specificAngMom_zero_right (r : EuclideanSpace ℝ (Fin 2)) :
    specificAngMom r 0 = 0 := planarCross_zero_right r

/-- Left scalar homogeneity for `Dynamics.specificAngMom`. -/
@[simp, grind =]
lemma specificAngMom_smul_left (c : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    specificAngMom (c • r) v = c * specificAngMom r v := planarCross_smul_left c r v

/-- Right scalar homogeneity for `Dynamics.specificAngMom`. -/
@[simp, grind =]
lemma specificAngMom_smul_right (c : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    specificAngMom r (c • v) = c * specificAngMom r v := planarCross_smul_right c r v

/-- Time derivative of `Dynamics.specificAngMom` along differentiable trajectories. -/
theorem hasDerivAt_specificAngMom {r v : ℝ → EuclideanSpace ℝ (Fin 2)}
    {r' v' : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hr : HasDerivAt r r' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ specificAngMom (r s) (v s))
      (planarCross (r t) v' + planarCross r' (v t)) t := hasDerivAt_planarCross hr hv

/-- Planar Laplace–Runge–Lenz eccentricity vector
$e = \frac{h}{\mu} (-J v) - \frac{r}{\|r\|}$ for gravitational parameter $\mu$. -/
noncomputable def eccentricityVec (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (specificAngMom r v / μ) • (-rot90 v) - ‖r‖⁻¹ • r

/-- Definitional formula for `Dynamics.eccentricityVec`. -/
lemma eccentricityVec_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    eccentricityVec μ r v = (specificAngMom r v / μ) • (-rot90 v) - ‖r‖⁻¹ • r := by rfl

/-- At zero position, `Dynamics.eccentricityVec` reduces to `0`. -/
@[simp, grind =]
lemma eccentricityVec_zero_pos (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    eccentricityVec μ 0 v = 0 := by simp [eccentricityVec_def]

/-- At zero velocity, `Dynamics.eccentricityVec` reduces to `-‖r‖⁻¹ • r`. -/
@[simp, grind =]
lemma eccentricityVec_zero_vel (μ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    eccentricityVec μ r 0 = -(‖r‖⁻¹ • r) := by simp [eccentricityVec_def]

/-- Scalar orbital eccentricity $e = \|e_{\mathrm{LRL}}\|$. -/
noncomputable def eccentricity (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖eccentricityVec μ r v‖

/-- Definitional formula for `Dynamics.eccentricity`. -/
lemma eccentricity_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    eccentricity μ r v = ‖eccentricityVec μ r v‖ := by rfl

/-- Scalar orbital eccentricity is always nonnegative. -/
lemma eccentricity_nonneg (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ eccentricity μ r v := norm_nonneg _

/-- Scalar orbital eccentricity vanishes iff `Dynamics.eccentricityVec` vanishes. -/
lemma eccentricity_eq_zero_iff (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    eccentricity μ r v = 0 ↔ eccentricityVec μ r v = 0 := norm_eq_zero

/-- Semi-latus rectum (orbital parameter) $p = h^2 / \mu$ of a planar Kepler state. -/
noncomputable def orbitalParameter (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  specificAngMom r v ^ 2 / μ

/-- Definitional formula for `Dynamics.orbitalParameter`. -/
lemma orbitalParameter_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    orbitalParameter μ r v = specificAngMom r v ^ 2 / μ := by rfl

/-- At zero position, `Dynamics.orbitalParameter` is `0`. -/
@[simp, grind =]
lemma orbitalParameter_zero_pos (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    orbitalParameter μ 0 v = 0 := by simp [orbitalParameter_def]

/-- At zero velocity, `Dynamics.orbitalParameter` is `0`. -/
@[simp, grind =]
lemma orbitalParameter_zero_vel (μ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    orbitalParameter μ r 0 = 0 := by simp [orbitalParameter_def]

/-- Radial projection $e \cos \theta = \langle e_{\mathrm{LRL}}, r \rangle / \|r\|$ of the
eccentricity vector onto the unit radial direction. -/
noncomputable def eccentricityCos (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪eccentricityVec μ r v, r⟫_ℝ / ‖r‖

/-- Definitional formula for `Dynamics.eccentricityCos`. -/
lemma eccentricityCos_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    eccentricityCos μ r v = ⟪eccentricityVec μ r v, r⟫_ℝ / ‖r‖ := by rfl

/-- At zero position, `Dynamics.eccentricityCos` is `0`. -/
@[simp, grind =]
lemma eccentricityCos_zero_pos (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    eccentricityCos μ 0 v = 0 := by simp [eccentricityCos_def]

/-- Transverse projection $e \sin \theta = (e_{\mathrm{LRL}} \wedge r) / \|r\|$ of the
eccentricity vector onto the unit transverse direction (for $h > 0$). -/
noncomputable def eccentricitySin (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarCross (eccentricityVec μ r v) r / ‖r‖

/-- Definitional formula for `Dynamics.eccentricitySin`. -/
lemma eccentricitySin_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    eccentricitySin μ r v = planarCross (eccentricityVec μ r v) r / ‖r‖ := by rfl

/-- At zero position, `Dynamics.eccentricitySin` is `0`. -/
@[simp, grind =]
lemma eccentricitySin_zero_pos (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    eccentricitySin μ 0 v = 0 := by simp [eccentricitySin_def]

private lemma div_mul_div_eq {a b c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / c * b) / d = a * b / (c * d) := by
  rw [eq_div_iff (mul_ne_zero hc hd)]
  calc (a / c * b) / d * (c * d) = ((a / c * b) / d * d) * c := by ring
    _ = (a / c * c) * b := by rw [div_mul_cancel₀ _ hd]; ring
    _ = a * b := by rw [div_mul_cancel₀ _ hc]

/-- Conic projection formula `eccentricityCos μ r v = specificAngMom r v ^ 2 / (μ * ‖r‖) - 1`
for nonzero gravitational parameter `μ` and nonzero position `r`. -/
theorem eccentricityCos_eq {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) :
    eccentricityCos μ r v = specificAngMom r v ^ 2 / (μ * ‖r‖) - 1 := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hinner : ⟪-rot90 v, r⟫_ℝ = specificAngMom r v := by
    rw [inner_neg_left, ← planarCross_def, planarCross_skew, neg_neg, specificAngMom_def]
  have hnorm : (‖r‖⁻¹ * ‖r‖ ^ 2) / ‖r‖ = 1 := by field_simp [hrn]
  rw [eccentricityCos_def, eccentricityVec_def, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, hinner, real_inner_self_eq_norm_sq, sub_div, div_mul_div_eq hμ hrn,
    hnorm, sq]

/-- Polar conic equation `1 + eccentricityCos μ r v = specificAngMom r v ^ 2 / (μ * ‖r‖)`. -/
theorem one_add_eccentricityCos_eq {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) :
    1 + eccentricityCos μ r v = specificAngMom r v ^ 2 / (μ * ‖r‖) := by
  rw [eccentricityCos_eq hμ hr]; ring

/-- Conic section radius relation `‖r‖ * (1 + eccentricityCos μ r v) = orbitalParameter μ r v`. -/
theorem norm_mul_one_add_eccentricityCos {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) :
    ‖r‖ * (1 + eccentricityCos μ r v) = orbitalParameter μ r v := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [one_add_eccentricityCos_eq hμ hr, orbitalParameter_def]; field_simp [hμ, hrn]

/-- Strict positivity of `1 + eccentricityCos μ r v` when `0 < μ`, `r ≠ 0`, and
`specificAngMom r v ≠ 0`. -/
theorem one_add_eccentricityCos_pos {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 < μ) (hr : r ≠ 0) (hh : specificAngMom r v ≠ 0) :
    0 < 1 + eccentricityCos μ r v := by
  rw [one_add_eccentricityCos_eq hμ.ne' hr]
  exact div_pos (sq_pos_of_ne_zero hh) (mul_pos hμ (norm_pos_iff.mpr hr))

/-- Transverse eccentricity identity
`eccentricitySin μ r v = specificAngMom r v * ⟪r, v⟫_ℝ / (μ * ‖r‖)` for `μ ≠ 0` and `r ≠ 0`. -/
theorem eccentricitySin_eq {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) :
    eccentricitySin μ r v = specificAngMom r v * ⟪r, v⟫_ℝ / (μ * ‖r‖) := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [eccentricitySin_def, eccentricityVec_def, planarCross_sub_left, planarCross_smul_left,
    planarCross_neg_left, planarCross_rot90_left, neg_neg, real_inner_comm v r,
    planarCross_smul_left, planarCross_self, mul_zero, sub_zero]
  exact div_mul_div_eq hμ hrn

/-- Pythagorean eccentricity identity
`eccentricityCos μ r v ^ 2 + eccentricitySin μ r v ^ 2 = eccentricity μ r v ^ 2` for `r ≠ 0`. -/
theorem eccentricityCos_sq_add_eccentricitySin_sq {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hr : r ≠ 0) :
    eccentricityCos μ r v ^ 2 + eccentricitySin μ r v ^ 2 = eccentricity μ r v ^ 2 := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [eccentricityCos_def, eccentricitySin_def, eccentricity_def, div_pow, div_pow, ← add_div,
    add_comm, planarCross_sq_add_inner_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hrn)]

/-- Radial velocity formula `⟪r, v⟫_ℝ / ‖r‖ = (μ / specificAngMom r v) * eccentricitySin μ r v`.
-/
theorem radial_velocity_eq {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) (hh : specificAngMom r v ≠ 0) :
    ⟪r, v⟫_ℝ / ‖r‖ = (μ / specificAngMom r v) * eccentricitySin μ r v := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [eccentricitySin_eq hμ hr]; field_simp [hμ, hrn, hh]

/-- Transverse velocity formula
`specificAngMom r v / ‖r‖ = (μ / specificAngMom r v) * (1 + eccentricityCos μ r v)`. -/
theorem transverse_velocity_eq {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) (hh : specificAngMom r v ≠ 0) :
    specificAngMom r v / ‖r‖ = (μ / specificAngMom r v) * (1 + eccentricityCos μ r v) := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [one_add_eccentricityCos_eq hμ hr]; field_simp [hμ, hrn, hh]

/-- Square-root formula for positive specific angular momentum:
`specificAngMom r v = Real.sqrt (μ * ‖r‖ * (1 + eccentricityCos μ r v))`. -/
theorem specificAngMom_eq_sqrt {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 < μ) (hh : 0 < specificAngMom r v) (hr : r ≠ 0) :
    specificAngMom r v = Real.sqrt (μ * ‖r‖ * (1 + eccentricityCos μ r v)) := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [one_add_eccentricityCos_eq hμ.ne' hr]
  have hmul : μ * ‖r‖ * (specificAngMom r v ^ 2 / (μ * ‖r‖)) = specificAngMom r v ^ 2 := by
    field_simp [hμ.ne', hrn]
  rw [hmul, Real.sqrt_sq hh.le]

/-- Orbital squared-speed identity in terms of radial/transverse eccentricity projections. -/
theorem norm_sq_velocity_eq_orbital {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) (hh : specificAngMom r v ≠ 0) :
    ‖v‖ ^ 2 = (μ / ‖r‖) *
      (((1 + eccentricityCos μ r v) ^ 2 + eccentricitySin μ r v ^ 2) /
        (1 + eccentricityCos μ r v)) := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hpyth : specificAngMom r v ^ 2 + ⟪r, v⟫_ℝ ^ 2 = ‖r‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [specificAngMom_def]; exact planarCross_sq_add_inner_sq r v
  rw [one_add_eccentricityCos_eq hμ hr, eccentricitySin_eq hμ hr]
  field_simp [hμ, hrn, hh]; rw [mul_comm (‖v‖ ^ 2), ← hpyth]

/-- True-anomaly cosine bridge: if `‖e‖⁻¹ • e = !₂[cos ω, sin ω]` and
`‖r‖⁻¹ • r = !₂[cos α, sin α]`, then `eccentricityCos μ r v = eccentricity μ r v * cos (α - ω)`. -/
theorem eccentricityCos_eq_mul_cos_of_trueAnomaly {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    {ω α : ℝ} (he : eccentricityVec μ r v ≠ 0)
    (hω : ‖eccentricityVec μ r v‖⁻¹ • eccentricityVec μ r v = !₂[Real.cos ω, Real.sin ω])
    (hα : ‖r‖⁻¹ • r = !₂[Real.cos α, Real.sin α]) :
    eccentricityCos μ r v = eccentricity μ r v * Real.cos (α - ω) := by
  have he_eq : eccentricityVec μ r v =
      eccentricity μ r v • (‖eccentricityVec μ r v‖⁻¹ • eccentricityVec μ r v) := by
    rw [eccentricity_def, smul_inv_smul₀ (norm_ne_zero_iff.mpr he)]
  calc eccentricityCos μ r v
      = ⟪eccentricityVec μ r v, ‖r‖⁻¹ • r⟫_ℝ := by
        rw [eccentricityCos_def, real_inner_smul_right, inv_mul_eq_div]
    _ = eccentricity μ r v * ⟪!₂[Real.cos ω, Real.sin ω], !₂[Real.cos α, Real.sin α]⟫_ℝ := by
        conv_lhs => rw [he_eq, real_inner_smul_left, hω, hα]
    _ = eccentricity μ r v * Real.cos (α - ω) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.cos_sub]

/-- True-anomaly sine bridge: if `‖e‖⁻¹ • e = !₂[cos ω, sin ω]` and
`‖r‖⁻¹ • r = !₂[cos α, sin α]`, then `eccentricitySin μ r v = eccentricity μ r v * sin (α - ω)`. -/
theorem eccentricitySin_eq_mul_sin_of_trueAnomaly {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    {ω α : ℝ} (he : eccentricityVec μ r v ≠ 0)
    (hω : ‖eccentricityVec μ r v‖⁻¹ • eccentricityVec μ r v = !₂[Real.cos ω, Real.sin ω])
    (hα : ‖r‖⁻¹ • r = !₂[Real.cos α, Real.sin α]) :
    eccentricitySin μ r v = eccentricity μ r v * Real.sin (α - ω) := by
  have he_eq : eccentricityVec μ r v =
      eccentricity μ r v • (‖eccentricityVec μ r v‖⁻¹ • eccentricityVec μ r v) := by
    rw [eccentricity_def, smul_inv_smul₀ (norm_ne_zero_iff.mpr he)]
  calc eccentricitySin μ r v
      = planarCross (eccentricityVec μ r v) (‖r‖⁻¹ • r) := by
        rw [eccentricitySin_def, planarCross_smul_right, inv_mul_eq_div]
    _ = eccentricity μ r v *
          planarCross !₂[Real.cos ω, Real.sin ω] !₂[Real.cos α, Real.sin α] := by
        conv_lhs => rw [he_eq, planarCross_smul_left, hω, hα]
    _ = eccentricity μ r v * Real.sin (α - ω) := by
        rw [planarCross_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_sub]; ring

/-- Any collinear noncollision state (`specificAngMom r v = 0`, `r ≠ 0`) has unit eccentricity
`eccentricity μ r v = 1`. -/
theorem eccentricity_eq_one_of_specificAngMom_eq_zero (μ : ℝ)
    {r v : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0) (hh : specificAngMom r v = 0) :
    eccentricity μ r v = 1 := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [eccentricity_def, eccentricityVec_def, hh, zero_div, zero_smul, zero_sub, norm_neg,
    norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrn]

end EccentricityKinematics

/-! ### Concrete non-vacuity and degeneracy witnesses -/

section Witnesses

private lemma norm_lp2_xAxis {a : ℝ} (ha : 0 ≤ a) : ‖!₂[a, 0]‖ = a := by
  rw [← sq_eq_sq₀ (norm_nonneg _) ha, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Circular orbit witness at `r = (1, 0)`, `v = (0, 1)`, `μ = 1`:
`specificAngMom = 1`, `eccentricity = 0`, and `1 + eccentricityCos = 1`. -/
theorem circularOrbit_kinematics_witness :
    specificAngMom !₂[(1 : ℝ), 0] !₂[0, 1] = 1 ∧
      eccentricity 1 !₂[(1 : ℝ), 0] !₂[0, 1] = 0 ∧
      1 + eccentricityCos 1 !₂[(1 : ℝ), 0] !₂[0, 1] = 1 := by
  let r : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hnorm : ‖r‖ = 1 := norm_lp2_xAxis zero_le_one
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hang : specificAngMom r v = 1 := by
    rw [specificAngMom_def, planarCross_apply]; norm_num [r, v, PiLp.toLp_apply]
  have hevec : eccentricityVec 1 r v = 0 := by
    ext i; fin_cases i <;>
      simp [eccentricityVec_def, hang, hnorm, rot90_apply_zero, rot90_apply_one, r, v]
  refine ⟨hang, by rw [eccentricity_def, hevec, norm_zero], ?_⟩
  rw [one_add_eccentricityCos_eq one_ne_zero hr_ne, hang, hnorm]; norm_num

/-- Elliptic rational-conic witness at `r = (169 / 94, 0)`, `v = (120 / 169, 94 / 169)`, `μ = 1`:
`specificAngMom = 1`, `0 < eccentricity < 1`, `eccentricityCos = -75 / 169`, and
`eccentricitySin = 120 / 169`. -/
theorem ellipticOrbit_kinematics_witness :
    specificAngMom !₂[(169 / 94 : ℝ), 0] !₂[120 / 169, 94 / 169] = 1 ∧
      0 < eccentricity 1 !₂[(169 / 94 : ℝ), 0] !₂[120 / 169, 94 / 169] ∧
      eccentricity 1 !₂[(169 / 94 : ℝ), 0] !₂[120 / 169, 94 / 169] < 1 ∧
      eccentricityCos 1 !₂[(169 / 94 : ℝ), 0] !₂[120 / 169, 94 / 169] = -75 / 169 ∧
      eccentricitySin 1 !₂[(169 / 94 : ℝ), 0] !₂[120 / 169, 94 / 169] = 120 / 169 := by
  let r : EuclideanSpace ℝ (Fin 2) := !₂[(169 / 94 : ℝ), 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(120 / 169 : ℝ), 94 / 169]
  have hnorm : ‖r‖ = 169 / 94 := norm_lp2_xAxis (by norm_num)
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  have hang : specificAngMom r v = 1 := by
    rw [specificAngMom_def, planarCross_apply]; norm_num [r, v, PiLp.toLp_apply]
  have hinner : ⟪r, v⟫_ℝ = 120 / 94 := by
    simp only [r, v, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hcos : eccentricityCos 1 r v = -75 / 169 := by
    rw [eccentricityCos_eq one_ne_zero hr_ne, hang, hnorm]; norm_num
  have hsin : eccentricitySin 1 r v = 120 / 169 := by
    rw [eccentricitySin_eq one_ne_zero hr_ne, hang, hinner, hnorm]; norm_num
  have hesq : eccentricity 1 r v ^ 2 = 20025 / 28561 := by
    rw [← eccentricityCos_sq_add_eccentricitySin_sq hr_ne, hcos, hsin]; norm_num
  refine ⟨hang, lt_of_le_of_ne (eccentricity_nonneg 1 r v) fun he0 ↦ ?_, ?_, hcos, hsin⟩
  · rw [← he0, zero_pow two_ne_zero] at hesq; norm_num at hesq
  · rw [← abs_of_nonneg (eccentricity_nonneg 1 r v)]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (by rw [hesq]; norm_num) (zero_le_one' ℝ))

/-- Collinear degeneracy witness at `r = (1, 0)`, `v = (1, 0)`, `μ = 1`:
`specificAngMom = 0`, `1 + eccentricityCos = 0`, and `eccentricity = 1`. -/
theorem degenerateOrbit_kinematics_witness :
    specificAngMom !₂[(1 : ℝ), 0] !₂[1, 0] = 0 ∧
      1 + eccentricityCos 1 !₂[(1 : ℝ), 0] !₂[1, 0] = 0 ∧
      eccentricity 1 !₂[(1 : ℝ), 0] !₂[1, 0] = 1 := by
  let r : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hnorm : ‖r‖ = 1 := norm_lp2_xAxis zero_le_one
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hang : specificAngMom r r = 0 := specificAngMom_self r
  refine ⟨hang, ?_, eccentricity_eq_one_of_specificAngMom_eq_zero 1 hr_ne hang⟩
  rw [one_add_eccentricityCos_eq one_ne_zero hr_ne, hang]; norm_num

end Witnesses

end Dynamics
