module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cylindrical Coordinates, Orthonormal Frame, and Annular Volume Integration

Cylindrical coordinate geometry, orthonormal moving frames, three-dimensional Euclidean cross
products, Biot--Savart projection identities, and cylindrical volume integration over compact
three-dimensional annular rings in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `PaperLib.Magnetostatics.cylPoint`, `PaperLib.Magnetostatics.cylPoint_add_two_pi`,
  `PaperLib.Magnetostatics.continuous_cylPoint`, `PaperLib.Magnetostatics.norm_sq_cylPoint_sub`:
  cylindrical coordinate parameterization $(r, \varphi, z) \mapsto (r \cos \varphi, r \sin \varphi,
  z)$, $2\pi$-periodicity, continuity, and shifted squared distance formula.
* `PaperLib.Magnetostatics.cylRadius`, `PaperLib.Magnetostatics.continuous_cylRadius`,
  `PaperLib.Magnetostatics.cylRadius_cylPoint`,
  `PaperLib.Magnetostatics.cylRadius_cylPoint_of_nonneg`: radial coordinate
  $\rho(x) = \sqrt{x_0^2 + x_1^2}$ on `EuclideanSpace ℝ (Fin 3)`.
* `PaperLib.Magnetostatics.unitRadialVec`, `PaperLib.Magnetostatics.unitAzimuthalVec`,
  `PaperLib.Magnetostatics.unitAxialVec`,
  `PaperLib.Magnetostatics.eq_cylindrical_frame_decomp`: orthonormal cylindrical basis
  $(\hat{e}_r(\theta), \hat{e}_\varphi(\theta), \hat{e}_z)$, shifted-angle inner products, and
  vector expansion identity.
* `PaperLib.Magnetostatics.cross3D`,
  `PaperLib.Magnetostatics.inner_cross3D_azimuthal_sub_radial`,
  `PaperLib.Magnetostatics.inner_cross3D_azimuthal_sub_azimuthal`,
  `PaperLib.Magnetostatics.inner_cross3D_azimuthal_sub_axial`: three-dimensional Euclidean cross
  product and cylindrical Biot--Savart kernel projections.
* `PaperLib.Magnetostatics.annularRing`, `PaperLib.Magnetostatics.isCompact_annularRing`,
  `PaperLib.Magnetostatics.setIntegral_annularRing`,
  `PaperLib.Magnetostatics.setIntegral_annularRing_of_continuousOn`,
  `PaperLib.Magnetostatics.setIntegral_annularRing_shift`,
  `PaperLib.Magnetostatics.setIntegral_annularRing_shift_of_continuousOn`,
  `PaperLib.Magnetostatics.volume_real_annularRing`,
  `PaperLib.Magnetostatics.volume_real_annularRing_pos`: solid annular ring
  $\{y \in \mathbb{R}^3 : R_1 \le \rho(y) \le R_2,\ Z_1 \le y_2 \le Z_2\}$, cylindrical
  Fubini--polar
  change of variables, and exact volume $\pi (R_2^2 - R_1^2)(Z_2 - Z_1)$.

## References

* Pavel Karban, David Pánek, Tamás Orosz, Ivo Doležel, *Semi-Analytical Solution for a
  Multi-Objective TEAM Benchmark Problem*, arXiv:2008.06954 (2020) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal Real Topology

namespace PaperLib.Magnetostatics

/-! ### 1. Cylindrical Coordinates and Radial Norm -/

/-- Cylindrical coordinate parameterization
$(r, \varphi, z) \mapsto (r \cos \varphi, r \sin \varphi, z)$ into `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cylPoint (r φ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ, z]

theorem cylPoint_def (r φ z : ℝ) :
    cylPoint r φ z = WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ, z] := by rfl

@[simp, grind =]
theorem cylPoint_apply_zero (r φ z : ℝ) : cylPoint r φ z 0 = r * Real.cos φ := by rfl

@[simp, grind =]
theorem cylPoint_apply_one (r φ z : ℝ) : cylPoint r φ z 1 = r * Real.sin φ := by rfl

@[simp, grind =]
theorem cylPoint_apply_two (r φ z : ℝ) : cylPoint r φ z 2 = z := by rfl

/-- Azimuthal $2\pi$-periodicity of `cylPoint` on the right. -/
@[simp]
theorem cylPoint_add_two_pi (r φ z : ℝ) :
    cylPoint r (φ + 2 * Real.pi) z = cylPoint r φ z := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Azimuthal $2\pi$-periodicity of `cylPoint` on the left. -/
@[simp]
theorem cylPoint_two_pi_add (r φ z : ℝ) :
    cylPoint r (2 * Real.pi + φ) z = cylPoint r φ z := by
  rw [add_comm, cylPoint_add_two_pi]

/-- At zero radial coordinate $r = 0$, `cylPoint` lies on the $z$-axis. -/
@[simp]
theorem cylPoint_zero_radius (φ z : ℝ) :
    cylPoint 0 φ z = WithLp.toLp 2 ![0, 0, z] := by
  ext i
  fin_cases i <;> simp

/-- Joint continuity of the cylindrical parameterization
$(r, \varphi, z) \mapsto \mathrm{cylPoint}(r, \varphi, z)$. -/
@[fun_prop]
theorem continuous_cylPoint :
    Continuous fun p : ℝ × ℝ × ℝ ↦ cylPoint p.1 p.2.1 p.2.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

/-- Squared Euclidean distance between `cylPoint R θ Z` and `cylPoint r (θ + φ) z`,
reducing by rotational invariance to $r^2 + R^2 - 2 r R \cos \varphi + (Z - z)^2$. -/
theorem norm_sq_cylPoint_sub (R θ Z r φ z : ℝ) :
    ‖cylPoint R θ Z - cylPoint r (θ + φ) z‖ ^ 2 =
      r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z - z) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, cylPoint_apply_zero, cylPoint_apply_one, cylPoint_apply_two,
    Real.cos_add, Real.sin_add]
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  linear_combination R ^ 2 * hθ + r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * hθ +
    r ^ 2 * hφ - 2 * r * R * Real.cos φ * hθ

/-- Cylindrical radial coordinate $\rho(x) = \sqrt{x_0^2 + x_1^2}$ of a point
$x \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 3)$. -/
noncomputable def cylRadius (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

theorem cylRadius_def (x : EuclideanSpace ℝ (Fin 3)) :
    cylRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

/-- The cylindrical radius $\rho(x)$ is everywhere nonnegative. -/
theorem cylRadius_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cylRadius x :=
  Real.sqrt_nonneg _

/-- The square of the cylindrical radius equals $x_0^2 + x_1^2$. -/
@[simp, grind =]
theorem cylRadius_sq (x : EuclideanSpace ℝ (Fin 3)) :
    cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Continuity of the cylindrical radius map `cylRadius` on `EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop]
theorem continuous_cylRadius : Continuous cylRadius := by
  unfold cylRadius
  have : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  fun_prop

/-- Evaluating `cylRadius` at `cylPoint r φ z` yields $|r|$. -/
@[simp, grind =]
theorem cylRadius_cylPoint (r φ z : ℝ) : cylRadius (cylPoint r φ z) = |r| := by
  rw [cylRadius_def, cylPoint_apply_zero, cylPoint_apply_one,
    show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 =
      r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]

/-- For $r \ge 0$, `cylRadius (cylPoint r φ z) = r`. -/
theorem cylRadius_cylPoint_of_nonneg {r φ z : ℝ} (hr : 0 ≤ r) :
    cylRadius (cylPoint r φ z) = r := by
  rw [cylRadius_cylPoint, abs_of_nonneg hr]

/-! ### 2. Orthonormal Cylindrical Frame and 3D Cross Product -/

/-- Unit radial basis vector $\hat{e}_r(\theta) = (\cos \theta, \sin \theta, 0)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitRadialVec (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]

theorem unitRadialVec_def (θ : ℝ) :
    unitRadialVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] := by rfl

@[simp, grind =]
theorem unitRadialVec_apply_zero (θ : ℝ) : unitRadialVec θ 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem unitRadialVec_apply_one (θ : ℝ) : unitRadialVec θ 1 = Real.sin θ := by rfl

@[simp, grind =]
theorem unitRadialVec_apply_two (θ : ℝ) : unitRadialVec θ 2 = 0 := by rfl

/-- Unit azimuthal basis vector $\hat{e}_\varphi(\theta) = (-\sin \theta, \cos \theta, 0)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitAzimuthalVec (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0]

theorem unitAzimuthalVec_def (θ : ℝ) :
    unitAzimuthalVec θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0] := by rfl

@[simp, grind =]
theorem unitAzimuthalVec_apply_zero (θ : ℝ) : unitAzimuthalVec θ 0 = -Real.sin θ := by rfl

@[simp, grind =]
theorem unitAzimuthalVec_apply_one (θ : ℝ) : unitAzimuthalVec θ 1 = Real.cos θ := by rfl

@[simp, grind =]
theorem unitAzimuthalVec_apply_two (θ : ℝ) : unitAzimuthalVec θ 2 = 0 := by rfl

/-- Unit axial basis vector $\hat{e}_z = (0, 0, 1)$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitAxialVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

theorem unitAxialVec_def : unitAxialVec = WithLp.toLp 2 ![0, 0, 1] := by rfl

@[simp, grind =]
theorem unitAxialVec_apply_zero : unitAxialVec 0 = 0 := by rfl

@[simp, grind =]
theorem unitAxialVec_apply_one : unitAxialVec 1 = 0 := by rfl

@[simp, grind =]
theorem unitAxialVec_apply_two : unitAxialVec 2 = 1 := by rfl

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The radial basis vector $\hat{e}_r(\theta)$ has unit Euclidean norm. -/
@[simp]
theorem norm_unitRadialVec (θ : ℝ) : ‖unitRadialVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.cos_sq_add_sin_sq]

/-- The azimuthal basis vector $\hat{e}_\varphi(\theta)$ has unit Euclidean norm. -/
@[simp]
theorem norm_unitAzimuthalVec (θ : ℝ) : ‖unitAzimuthalVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.sin_sq_add_cos_sq]

/-- The axial basis vector $\hat{e}_z$ has unit Euclidean norm. -/
@[simp]
theorem norm_unitAxialVec : ‖unitAxialVec‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp

/-- Self inner product of $\hat{e}_r(\theta)$ equals $1$. -/
theorem inner_unitRadialVec_self (θ : ℝ) :
    inner ℝ (unitRadialVec θ) (unitRadialVec θ) = 1 := by
  simp

/-- Self inner product of $\hat{e}_\theta(\theta)$ equals $1$. -/
theorem inner_unitAzimuthalVec_self (θ : ℝ) :
    inner ℝ (unitAzimuthalVec θ) (unitAzimuthalVec θ) = 1 := by
  simp

/-- Self inner product of $\hat{e}_z$ equals $1$. -/
theorem inner_unitAxialVec_self : inner ℝ unitAxialVec unitAxialVec = 1 := by
  simp

@[simp]
theorem inner_unitRadialVec_unitAzimuthalVec (θ : ℝ) :
    inner ℝ (unitRadialVec θ) (unitAzimuthalVec θ) = 0 := by
  rw [inner_fin3_eq]
  simp only [unitRadialVec_apply_zero, unitRadialVec_apply_one, unitRadialVec_apply_two,
    unitAzimuthalVec_apply_zero, unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two]
  ring

@[simp]
theorem inner_unitAzimuthalVec_unitRadialVec (θ : ℝ) :
    inner ℝ (unitAzimuthalVec θ) (unitRadialVec θ) = 0 := by
  rw [real_inner_comm, inner_unitRadialVec_unitAzimuthalVec]

@[simp]
theorem inner_unitRadialVec_unitAxialVec (θ : ℝ) :
    inner ℝ (unitRadialVec θ) unitAxialVec = 0 := by
  rw [inner_fin3_eq]
  simp

@[simp]
theorem inner_unitAxialVec_unitRadialVec (θ : ℝ) :
    inner ℝ unitAxialVec (unitRadialVec θ) = 0 := by
  rw [real_inner_comm, inner_unitRadialVec_unitAxialVec]

@[simp]
theorem inner_unitAzimuthalVec_unitAxialVec (θ : ℝ) :
    inner ℝ (unitAzimuthalVec θ) unitAxialVec = 0 := by
  rw [inner_fin3_eq]
  simp

@[simp]
theorem inner_unitAxialVec_unitAzimuthalVec (θ : ℝ) :
    inner ℝ unitAxialVec (unitAzimuthalVec θ) = 0 := by
  rw [real_inner_comm, inner_unitAzimuthalVec_unitAxialVec]

/-- Inner product of the shifted azimuthal vector $\hat{e}_\varphi(\theta + \varphi)$ with
$\hat{e}_r(\theta)$ equals $-\sin \varphi$. -/
theorem inner_unitAzimuthalVec_add_unitRadialVec (θ φ : ℝ) :
    inner ℝ (unitAzimuthalVec (θ + φ)) (unitRadialVec θ) = -Real.sin φ := by
  rw [inner_fin3_eq]
  simp only [unitAzimuthalVec_apply_zero, unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two,
    unitRadialVec_apply_zero, unitRadialVec_apply_one, unitRadialVec_apply_two,
    Real.sin_add, Real.cos_add]
  linear_combination -Real.sin φ * Real.cos_sq_add_sin_sq θ

/-- Inner product of the shifted azimuthal vector $\hat{e}_\varphi(\theta + \varphi)$ with
$\hat{e}_\varphi(\theta)$ equals $\cos \varphi$. -/
theorem inner_unitAzimuthalVec_add_self (θ φ : ℝ) :
    inner ℝ (unitAzimuthalVec (θ + φ)) (unitAzimuthalVec θ) = Real.cos φ := by
  rw [inner_fin3_eq]
  simp only [unitAzimuthalVec_apply_zero, unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two,
    Real.sin_add, Real.cos_add]
  linear_combination Real.cos φ * Real.cos_sq_add_sin_sq θ

/-- Orthogonality of any azimuthal unit vector $\hat{e}_\varphi(\theta)$ with the axial unit vector
$\hat{e}_z$. -/
theorem inner_unitAzimuthalVec_unitAxialVec_eq_zero (θ : ℝ) :
    inner ℝ (unitAzimuthalVec θ) unitAxialVec = 0 :=
  inner_unitAzimuthalVec_unitAxialVec θ

/-- Orthonormal expansion of any vector
$v \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 3)$ in the cylindrical frame
$(\hat{e}_r(\theta), \hat{e}_\varphi(\theta), \hat{e}_z)$ at angle $\theta$. -/
theorem eq_cylindrical_frame_decomp (v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    v = inner ℝ v (unitRadialVec θ) • unitRadialVec θ +
      inner ℝ v (unitAzimuthalVec θ) • unitAzimuthalVec θ +
      inner ℝ v unitAxialVec • unitAxialVec := by
  rw [inner_fin3_eq v (unitRadialVec θ), inner_fin3_eq v (unitAzimuthalVec θ),
    inner_fin3_eq v unitAxialVec]
  have hθ := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitRadialVec_apply_zero, unitRadialVec_apply_one, unitRadialVec_apply_two,
      unitAzimuthalVec_apply_zero, unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two,
      unitAxialVec_apply_zero, unitAxialVec_apply_one, unitAxialVec_apply_two]
    linear_combination -v 0 * hθ
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitRadialVec_apply_zero, unitRadialVec_apply_one, unitRadialVec_apply_two,
      unitAzimuthalVec_apply_zero, unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two,
      unitAxialVec_apply_zero, unitAxialVec_apply_one, unitAxialVec_apply_two]
    linear_combination -v 1 * hθ
  · simp

/-- Three-dimensional Euclidean cross product $u \times v$ on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3D (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem cross3D_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v =
      WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  rfl

@[simp, grind =]
theorem cross3D_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp, grind =]
theorem cross3D_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp, grind =]
theorem cross3D_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Scalar homogeneity of `cross3D` in the first argument. -/
@[simp]
theorem cross3D_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D (c • u) v = c • cross3D u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Scalar homogeneity of `cross3D` in the second argument. -/
@[simp]
theorem cross3D_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u (c • v) = c • cross3D u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Additivity of `cross3D` in the first argument. -/
theorem cross3D_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3D (u₁ + u₂) v = cross3D u₁ v + cross3D u₂ v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Additivity of `cross3D` in the second argument. -/
theorem cross3D_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3D u (v₁ + v₂) = cross3D u v₁ + cross3D u v₂ := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Alternating property $u \times u = 0$ of `cross3D`. -/
@[simp]
theorem cross3D_self (u : EuclideanSpace ℝ (Fin 3)) : cross3D u u = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Anticommutativity $u \times v = -(v \times u)$ of `cross3D`. -/
theorem cross3D_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v = -cross3D v u := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Joint continuity of `cross3D` on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop]
theorem continuous_cross3D :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      cross3D p.1 p.2 := by
  have hc (j : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x j :=
    PiLp.continuous_apply 2 _ j
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp
  · exact ((hc 1).comp continuous_fst).mul ((hc 2).comp continuous_snd) |>.sub
      (((hc 2).comp continuous_fst).mul ((hc 1).comp continuous_snd))
  · exact ((hc 2).comp continuous_fst).mul ((hc 0).comp continuous_snd) |>.sub
      (((hc 0).comp continuous_fst).mul ((hc 2).comp continuous_snd))
  · exact ((hc 0).comp continuous_fst).mul ((hc 1).comp continuous_snd) |>.sub
      (((hc 1).comp continuous_fst).mul ((hc 0).comp continuous_snd))

/-- Radial Biot--Savart numerator projection:
$\langle \hat{e}_\varphi(\theta + \varphi) \times (\mathrm{cylPoint}(R,\theta,Z) -
\mathrm{cylPoint}(r,\theta+\varphi,z)),\, \hat{e}_r(\theta) \rangle = (Z - z) \cos \varphi$. -/
theorem inner_cross3D_azimuthal_sub_radial (R θ Z r φ z : ℝ) :
    inner ℝ (cross3D (unitAzimuthalVec (θ + φ)) (cylPoint R θ Z - cylPoint r (θ + φ) z))
        (unitRadialVec θ) = (Z - z) * Real.cos φ := by
  rw [inner_fin3_eq]
  simp only [cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
    unitAzimuthalVec_apply_zero, unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two,
    unitRadialVec_apply_zero, unitRadialVec_apply_one, unitRadialVec_apply_two,
    PiLp.sub_apply, cylPoint_apply_two, Real.cos_add, Real.sin_add]
  linear_combination (Z - z) * Real.cos φ * Real.cos_sq_add_sin_sq θ

/-- Azimuthal Biot--Savart numerator projection:
$\langle \hat{e}_\varphi(\theta + \varphi) \times (\mathrm{cylPoint}(R,\theta,Z) -
\mathrm{cylPoint}(r,\theta+\varphi,z)),\, \hat{e}_\varphi(\theta) \rangle
= (Z - z) \sin \varphi$. -/
theorem inner_cross3D_azimuthal_sub_azimuthal (R θ Z r φ z : ℝ) :
    inner ℝ (cross3D (unitAzimuthalVec (θ + φ)) (cylPoint R θ Z - cylPoint r (θ + φ) z))
        (unitAzimuthalVec θ) = (Z - z) * Real.sin φ := by
  rw [inner_fin3_eq]
  simp only [cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
    unitAzimuthalVec_apply_zero, unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two,
    PiLp.sub_apply, cylPoint_apply_two, Real.cos_add, Real.sin_add]
  linear_combination (Z - z) * Real.sin φ * Real.cos_sq_add_sin_sq θ

/-- Axial Biot--Savart numerator projection:
$\langle \hat{e}_\varphi(\theta + \varphi) \times (\mathrm{cylPoint}(R,\theta,Z) -
\mathrm{cylPoint}(r,\theta+\varphi,z)),\, \hat{e}_z \rangle = r - R \cos \varphi$. -/
theorem inner_cross3D_azimuthal_sub_axial (R θ Z r φ z : ℝ) :
    inner ℝ (cross3D (unitAzimuthalVec (θ + φ)) (cylPoint R θ Z - cylPoint r (θ + φ) z))
        unitAxialVec = r - R * Real.cos φ := by
  rw [inner_fin3_eq]
  simp only [cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
    unitAzimuthalVec_apply_zero, unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two,
    unitAxialVec_apply_zero, unitAxialVec_apply_one, unitAxialVec_apply_two,
    PiLp.sub_apply, cylPoint_apply_zero, cylPoint_apply_one, Real.cos_add, Real.sin_add]
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  linear_combination r * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * hθ + r * hφ -
    R * Real.cos φ * hθ

/-! ### 3. Solid Annular Ring and Cylindrical Volume Integration -/

/-- Solid three-dimensional cylindrical annular ring
$\{y \in \mathbb{R}^3 : R_1 \le \rho(y) \le R_2 \text{ and } Z_1 \le y_2 \le Z_2\}$. -/
@[expose] def annularRing (R₁ R₂ Z₁ Z₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | R₁ ≤ cylRadius y ∧ cylRadius y ≤ R₂ ∧ Z₁ ≤ y 2 ∧ y 2 ≤ Z₂}

theorem annularRing_def (R₁ R₂ Z₁ Z₂ : ℝ) :
    annularRing R₁ R₂ Z₁ Z₂ =
      {y | R₁ ≤ cylRadius y ∧ cylRadius y ≤ R₂ ∧ Z₁ ≤ y 2 ∧ y 2 ≤ Z₂} := rfl

@[grind =]
theorem mem_annularRing_iff {R₁ R₂ Z₁ Z₂ : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ annularRing R₁ R₂ Z₁ Z₂ ↔
      R₁ ≤ cylRadius y ∧ cylRadius y ≤ R₂ ∧ Z₁ ≤ y 2 ∧ y 2 ≤ Z₂ := Iff.rfl

/-- The solid annular ring is a closed subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_annularRing (R₁ R₂ Z₁ Z₂ : ℝ) : IsClosed (annularRing R₁ R₂ Z₁ Z₂) := by
  have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 := PiLp.continuous_apply 2 _ 2
  exact (isClosed_le continuous_const continuous_cylRadius).inter <|
    (isClosed_le continuous_cylRadius continuous_const).inter <|
      (isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const)

/-- The solid annular ring is Borel measurable. -/
theorem measurableSet_annularRing (R₁ R₂ Z₁ Z₂ : ℝ) :
    MeasurableSet (annularRing R₁ R₂ Z₁ Z₂) :=
  (isClosed_annularRing R₁ R₂ Z₁ Z₂).measurableSet

/-- The solid annular ring is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_annularRing (R₁ R₂ Z₁ Z₂ : ℝ) :
    IsCompact (annularRing R₁ R₂ Z₁ Z₂) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_annularRing R₁ R₂ Z₁ Z₂) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (max R₂ 0 ^ 2 + (|Z₁| + |Z₂|) ^ 2), fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hy with ⟨_, hR₂, hZ₁, hZ₂⟩
  have hρ : cylRadius y ≤ max R₂ 0 := hR₂.trans (le_max_left _ _)
  have hz : |y 2| ≤ |Z₁| + |Z₂| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le Z₁, abs_nonneg Z₂]
    · linarith [le_abs_self Z₂, abs_nonneg Z₁]
  rw [← Real.sqrt_sq (norm_nonneg y)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hsq1 : y 0 ^ 2 + y 1 ^ 2 ≤ max R₂ 0 ^ 2 := by
    rw [← cylRadius_sq]
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (cylRadius_nonneg y), abs_of_nonneg (le_max_right _ _)]
    exact hρ
  have hsq2 : y 2 ^ 2 ≤ (|Z₁| + |Z₂|) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (add_nonneg (abs_nonneg Z₁) (abs_nonneg Z₂))]
    exact hz
  linarith

/-- Any cylindrical point `cylPoint r φ z` with $0 \le R_1$, $r \in [R_1, R_2]$, and
$z \in [Z_1, Z_2]$ belongs to `annularRing R₁ R₂ Z₁ Z₂`. -/
theorem cylPoint_mem_annularRing {R₁ R₂ Z₁ Z₂ r φ z : ℝ}
    (hR₁ : 0 ≤ R₁) (hr : r ∈ Icc R₁ R₂) (hz : z ∈ Icc Z₁ Z₂) :
    cylPoint r φ z ∈ annularRing R₁ R₂ Z₁ Z₂ := by
  rw [mem_annularRing_iff, cylRadius_cylPoint_of_nonneg (hR₁.trans hr.1), cylPoint_apply_two]
  exact ⟨hr.1, hr.2, hz.1, hz.2⟩

/-- Measurable equivalence $(\mathbb{R} \times \mathbb{R}) \times \mathbb{R} \simeq_{\mathrm{m}}
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 3)$ sending $((x_0, x_1), z)$ to
$(x_0, x_1, z)$. -/
private noncomputable def prodProdEquivEuclideanFin3 :
    (ℝ × ℝ) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow.symm (MeasurableEquiv.refl ℝ)).trans <|
    MeasurableEquiv.prodComm.trans <|
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans <|
        MeasurableEquiv.toLp 2 (Fin 3 → ℝ)

private lemma prodProdEquivEuclideanFin3_apply (q : ℝ × ℝ) (z : ℝ) :
    prodProdEquivEuclideanFin3 (q, z) = WithLp.toLp 2 ![q.1, q.2, z] := by
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_prodProdEquivEuclideanFin3 :
    MeasurePreserving prodProdEquivEuclideanFin3 volume volume := by
  unfold prodProdEquivEuclideanFin3
  refine ((volume_preserving_finTwoArrow ℝ).symm.prod (MeasurePreserving.id volume)).trans ?_
  refine Measure.measurePreserving_swap.trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans ?_
  exact PiLp.volume_preserving_toLp (Fin 3)

private lemma prodProdEquivEuclideanFin3_polarCoord_symm (r φ z : ℝ) :
    prodProdEquivEuclideanFin3 (polarCoord.symm (r, φ), z) = cylPoint r φ z := by
  rw [prodProdEquivEuclideanFin3_apply, cylPoint_def]
  simp [polarCoord_symm_apply]

private lemma Ioi_zero_inter_Icc_ae_eq_Ioc {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) :
    (Ioi (0 : ℝ) ∩ Icc R₁ R₂ : Set ℝ) =ᵐ[volume] Ioc R₁ R₂ := by
  filter_upwards [Ioc_ae_eq_Icc] with r hr
  exact ⟨fun h ↦ hr.mpr h.2, fun h ↦ ⟨hR₁.trans_lt h.1, hr.mp h⟩⟩

/-- **Cylindrical Volume Integration on a 3D Annular Ring**:
For $0 \le R_1 \le R_2$, $Z_1 \le Z_2$, and any Bochner-integrable vector field
$F: \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 3) \to E$ on `annularRing R₁ R₂ Z₁ Z₂`,
the set integral equals the iterated cylindrical integral with Jacobian weight $r$. -/
theorem setIntegral_annularRing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R₁ R₂ Z₁ Z₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hZ : Z₁ ≤ Z₂)
    {F : EuclideanSpace ℝ (Fin 3) → E}
    (hF : IntegrableOn F (annularRing R₁ R₂ Z₁ Z₂) volume) :
    ∫ y in annularRing R₁ R₂ Z₁ Z₂, F y =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, r • F (cylPoint r φ z) := by
  set A := annularRing R₁ R₂ Z₁ Z₂
  have hA_meas : MeasurableSet A := measurableSet_annularRing R₁ R₂ Z₁ Z₂
  let G : EuclideanSpace ℝ (Fin 3) → E := A.indicator F
  have hG_int : Integrable G volume := (integrable_indicator_iff hA_meas).mpr hF
  have he3 := measurePreserving_prodProdEquivEuclideanFin3
  have hGe3_int : Integrable (G ∘ prodProdEquivEuclideanFin3) volume :=
    (he3.integrable_comp_emb prodProdEquivEuclideanFin3.measurableEmbedding).mpr hG_int
  let H : ℝ × ℝ → E := fun q ↦ ∫ z : ℝ, G (prodProdEquivEuclideanFin3 (q, z))
  have hH_int : Integrable H volume := hGe3_int.integral_prod_left
  have hstep1 : ∫ y in A, F y = ∫ q : ℝ × ℝ, H q := by
    calc
      ∫ y in A, F y = ∫ y, G y := (integral_indicator hA_meas).symm
      _ = ∫ w : (ℝ × ℝ) × ℝ, G (prodProdEquivEuclideanFin3 w) :=
          (he3.integral_comp prodProdEquivEuclideanFin3.measurableEmbedding G).symm
      _ = ∫ q : ℝ × ℝ, H q :=
          MeasureTheory.integral_prod (fun w ↦ G (prodProdEquivEuclideanFin3 w)) hGe3_int
  have hpolar_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • H (polarCoord.symm p)) polarCoord.target volume := by
    have hsrc : IntegrableOn H (polarCoord.symm '' polarCoord.target) volume := by
      rw [polarCoord.symm_image_target_eq_source]
      exact hH_int.integrableOn
    have habs := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn H).mp hsrc
    refine habs.congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
    dsimp only
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  have hstep2 : ∫ q : ℝ × ℝ, H q =
      ∫ φ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0 : ℝ), r • H (polarCoord.symm (r, φ)) := by
    rw [← integral_comp_polarCoord_symm H, polarCoord_target, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict]
    rw [IntegrableOn, polarCoord_target, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict] at hpolar_int
    exact integral_prod_symm (fun p : ℝ × ℝ ↦ p.1 • H (polarCoord.symm p)) hpolar_int
  have hinner (φ : ℝ) :
      (∫ r in Ioi (0 : ℝ), r • H (polarCoord.symm (r, φ))) =
        ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, r • F (cylPoint r φ z) := by
    have hpt : EqOn (fun r : ℝ ↦ r • H (polarCoord.symm (r, φ)))
        ((Icc R₁ R₂).indicator fun r ↦ ∫ z in Z₁..Z₂, r • F (cylPoint r φ z)) (Ioi (0 : ℝ)) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hmem_iff (z : ℝ) :
          cylPoint r φ z ∈ A ↔ r ∈ Icc R₁ R₂ ∧ z ∈ Icc Z₁ Z₂ := by
        rw [mem_annularRing_iff, cylRadius_cylPoint_of_nonneg hr0.le, cylPoint_apply_two]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
          fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
      by_cases hrI : r ∈ Icc R₁ R₂
      · rw [indicator_of_mem hrI]
        have hG_eq : (fun z : ℝ ↦ G (prodProdEquivEuclideanFin3 (polarCoord.symm (r, φ), z))) =
            (Icc Z₁ Z₂).indicator (fun z ↦ F (cylPoint r φ z)) := by
          ext z
          rw [prodProdEquivEuclideanFin3_polarCoord_symm]
          dsimp only [G]
          by_cases hz : z ∈ Icc Z₁ Z₂
          · rw [indicator_of_mem ((hmem_iff z).mpr ⟨hrI, hz⟩), indicator_of_mem hz]
          · rw [indicator_of_notMem (fun hA ↦ hz ((hmem_iff z).mp hA).2), indicator_of_notMem hz]
        change r • (∫ z : ℝ, G (prodProdEquivEuclideanFin3 (polarCoord.symm (r, φ), z))) = _
        rw [hG_eq, integral_indicator measurableSet_Icc,
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hZ,
          ← intervalIntegral.integral_smul]
      · rw [indicator_of_notMem hrI]
        have hG_zero : (fun z : ℝ ↦ G (prodProdEquivEuclideanFin3 (polarCoord.symm (r, φ), z))) =
            fun _ ↦ (0 : E) := by
          ext z
          rw [prodProdEquivEuclideanFin3_polarCoord_symm]
          dsimp only [G]
          exact indicator_of_notMem (fun hA ↦ hrI ((hmem_iff z).mp hA).1) F
        change r • (∫ z : ℝ, G (prodProdEquivEuclideanFin3 (polarCoord.symm (r, φ), z))) = 0
        rw [hG_zero, integral_zero, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Icc,
      setIntegral_congr_set (Ioi_zero_inter_Icc_ae_eq_Ioc hR₁),
      ← intervalIntegral.integral_of_le hR]
  let Φ : ℝ → E := fun φ ↦ ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, r • F (cylPoint r φ z)
  have hΦ_per : Function.Periodic Φ (2 * Real.pi) := fun φ ↦ by
    simp only [Φ, cylPoint_add_two_pi]
  rw [hstep1, hstep2]
  calc
    (∫ φ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0 : ℝ), r • H (polarCoord.symm (r, φ)))
      = ∫ φ in Ioo (-Real.pi) Real.pi, Φ φ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ hinner φ
    _ = ∫ φ in Ioc (-Real.pi) Real.pi, Φ φ := setIntegral_congr_set Ioo_ae_eq_Ioc
    _ = ∫ φ in (-Real.pi)..Real.pi, Φ φ :=
          (intervalIntegral.integral_of_le (by linarith [Real.pi_pos])).symm
    _ = ∫ φ in (-Real.pi)..(-Real.pi + 2 * Real.pi), Φ φ := by ring_nf
    _ = ∫ φ in (0 : ℝ)..(0 + 2 * Real.pi), Φ φ := hΦ_per.intervalIntegral_add_eq (-Real.pi) 0
    _ = ∫ φ in (0 : ℝ)..(2 * Real.pi), Φ φ := by rw [zero_add]

/-- Convenience specialization of `setIntegral_annularRing` for functions continuous on the
compact annular ring `annularRing R₁ R₂ Z₁ Z₂`. -/
theorem setIntegral_annularRing_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R₁ R₂ Z₁ Z₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hZ : Z₁ ≤ Z₂)
    {F : EuclideanSpace ℝ (Fin 3) → E}
    (hF : ContinuousOn F (annularRing R₁ R₂ Z₁ Z₂)) :
    ∫ y in annularRing R₁ R₂ Z₁ Z₂, F y =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, r • F (cylPoint r φ z) :=
  setIntegral_annularRing hR₁ hR hZ (hF.integrableOn_compact (isCompact_annularRing R₁ R₂ Z₁ Z₂))

/-- Shifted-angle corollary of `setIntegral_annularRing`: by $2\pi$-periodicity of the azimuthal
parameterization, the azimuthal variable may be shifted by any observation angle
$\theta \in \mathbb{R}$. -/
theorem setIntegral_annularRing_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R₁ R₂ Z₁ Z₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hZ : Z₁ ≤ Z₂)
    {F : EuclideanSpace ℝ (Fin 3) → E}
    (hF : IntegrableOn F (annularRing R₁ R₂ Z₁ Z₂) volume) (θ : ℝ) :
    ∫ y in annularRing R₁ R₂ Z₁ Z₂, F y =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in R₁..R₂, ∫ z in Z₁..Z₂,
        r • F (cylPoint r (θ + φ) z) := by
  let Φ : ℝ → E := fun ψ ↦ ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, r • F (cylPoint r ψ z)
  have hΦ_per : Function.Periodic Φ (2 * Real.pi) := fun ψ ↦ by
    simp only [Φ, cylPoint_add_two_pi]
  rw [setIntegral_annularRing hR₁ hR hZ hF]
  change (∫ φ in (0 : ℝ)..(2 * Real.pi), Φ φ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), Φ (θ + φ)
  rw [intervalIntegral.integral_comp_add_left Φ θ, add_zero,
    hΦ_per.intervalIntegral_add_eq θ 0, zero_add]

/-- Shifted-angle cylindrical volume integral for functions continuous on
`annularRing R₁ R₂ Z₁ Z₂`. -/
theorem setIntegral_annularRing_shift_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R₁ R₂ Z₁ Z₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hZ : Z₁ ≤ Z₂)
    {F : EuclideanSpace ℝ (Fin 3) → E}
    (hF : ContinuousOn F (annularRing R₁ R₂ Z₁ Z₂)) (θ : ℝ) :
    ∫ y in annularRing R₁ R₂ Z₁ Z₂, F y =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in R₁..R₂, ∫ z in Z₁..Z₂,
        r • F (cylPoint r (θ + φ) z) :=
  setIntegral_annularRing_shift hR₁ hR hZ
    (hF.integrableOn_compact (isCompact_annularRing R₁ R₂ Z₁ Z₂)) θ

/-- **Exact Real Lebesgue Volume of a 3D Solid Annular Ring**:
For $0 \le R_1 \le R_2$ and $Z_1 \le Z_2$, the Euclidean volume of `annularRing R₁ R₂ Z₁ Z₂` is
$\pi (R_2^2 - R_1^2)(Z_2 - Z_1)$. -/
theorem volume_real_annularRing {R₁ R₂ Z₁ Z₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hZ : Z₁ ≤ Z₂) :
    volume.real (annularRing R₁ R₂ Z₁ Z₂) = Real.pi * (R₂ ^ 2 - R₁ ^ 2) * (Z₂ - Z₁) := by
  rw [← setIntegral_one_eq_measureReal,
    setIntegral_annularRing_of_continuousOn hR₁ hR hZ continuousOn_const]
  simp_rw [smul_eq_mul, mul_one, intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul (Z₂ - Z₁) fun r : ℝ ↦ r, integral_id]
  ring

/-- Exact `ℝ≥0∞`-valued Lebesgue volume of `annularRing R₁ R₂ Z₁ Z₂` for $0 \le R_1 \le R_2$ and
$Z_1 \le Z_2$. -/
theorem volume_annularRing {R₁ R₂ Z₁ Z₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hZ : Z₁ ≤ Z₂) :
    volume (annularRing R₁ R₂ Z₁ Z₂) =
      ENNReal.ofReal (Real.pi * (R₂ ^ 2 - R₁ ^ 2) * (Z₂ - Z₁)) := by
  rw [← volume_real_annularRing hR₁ hR hZ, measureReal_def,
    ENNReal.ofReal_toReal (isCompact_annularRing R₁ R₂ Z₁ Z₂).measure_lt_top.ne]

/-! ### 4. Non-Vacuity, Positivity, and Boundary Sharpness Witnesses -/

/-- A non-degenerate annular ring with $0 \le R_1 < R_2$ and $Z_1 < Z_2$ has strictly positive
three-dimensional Lebesgue volume. -/
theorem volume_real_annularRing_pos {R₁ R₂ Z₁ Z₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) (hZ : Z₁ < Z₂) :
    0 < volume.real (annularRing R₁ R₂ Z₁ Z₂) := by
  rw [volume_real_annularRing hR₁ hR.le hZ.le]
  have hR_sq : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have : 0 < Z₂ - Z₁ := sub_pos.mpr hZ
  positivity

/-- For $0 \le R_1 \le R_2$ and $Z_1 \le Z_2$, the solid annular ring is nonempty. -/
theorem nonempty_annularRing {R₁ R₂ Z₁ Z₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hZ : Z₁ ≤ Z₂) :
    (annularRing R₁ R₂ Z₁ Z₂).Nonempty :=
  ⟨cylPoint R₁ 0 Z₁, cylPoint_mem_annularRing hR₁ ⟨le_rfl, hR⟩ ⟨le_rfl, hZ⟩⟩

/-- Positive membership witness: the mid-radius point $(3/2, 0, 0)$ belongs to the benchmark
annular ring `annularRing 1 2 (-1) 1`. -/
theorem midPoint_mem_annularRing_unit_two :
    WithLp.toLp 2 ![(3 / 2 : ℝ), 0, 0] ∈ annularRing 1 2 (-1) 1 := by
  have hpt : WithLp.toLp 2 ![(3 / 2 : ℝ), 0, 0] = cylPoint (3 / 2) 0 0 := by
    ext i
    fin_cases i <;> simp
  rw [hpt]
  exact cylPoint_mem_annularRing (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- Whenever the inner radius is strictly positive ($0 < R_1$), the origin lies strictly inside
the central bore and is excluded from `annularRing R₁ R₂ Z₁ Z₂`. -/
theorem zero_notMem_annularRing_of_pos {R₁ R₂ Z₁ Z₂ : ℝ} (hR₁ : 0 < R₁) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ annularRing R₁ R₂ Z₁ Z₂ := by
  rw [mem_annularRing_iff]
  rintro ⟨h, -, -, -⟩
  have h0 : cylRadius 0 = 0 := by simp [cylRadius_def]
  linarith

/-- Negative membership witness (inner bore exclusion): the origin does not belong to
`annularRing 1 2 (-1) 1`. -/
theorem zero_notMem_annularRing_unit_two :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ annularRing 1 2 (-1) 1 :=
  zero_notMem_annularRing_of_pos zero_lt_one

/-- Negative membership witness (axial bound exclusion): $(3/2, 0, 2)$ satisfies the radial
bounds of `annularRing 1 2 (-1) 1` but violates the upper axial bound $y_2 \le 1$. -/
theorem axialOutside_notMem_annularRing_unit_two :
    WithLp.toLp 2 ![(3 / 2 : ℝ), 0, 2] ∉ annularRing 1 2 (-1) 1 := by
  rw [mem_annularRing_iff]
  rintro ⟨-, -, -, hz⟩
  change (2 : ℝ) ≤ 1 at hz
  linarith

/-- Hypothesis-sharpness witness: if the outer radius is negative ($R_2 < 0$), then the annular
ring is empty regardless of $R_1, Z_1, Z_2$. -/
theorem annularRing_eq_empty_of_neg_outer {R₁ R₂ Z₁ Z₂ : ℝ} (hR₂ : R₂ < 0) :
    annularRing R₁ R₂ Z₁ Z₂ = ∅ := by
  ext y
  simp only [mem_annularRing_iff, mem_empty_iff_false, iff_false]
  rintro ⟨-, hle, -, -⟩
  linarith [cylRadius_nonneg y]

end PaperLib.Magnetostatics
