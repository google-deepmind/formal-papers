module

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Inversion.Basic

import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Involutive Real Unit-Ball Möbius Transformations

Stoll's involutive real unit-ball Möbius transformations $\varphi_x : E \to E$ on any real inner
product space $E$, together with their conformal Euclidean metric scaling, Poincaré ball isometry,
sphere-inversion factorization, Jacobian determinant, and second-order Euclidean Laplacian identity
at the origin.

## Main declarations

* `InnerProductSpace.realBallMobiusDenom`, `InnerProductSpace.realBallMobius`:
  denominator $[x, y]^2 = 1 - 2\langle x, y\rangle + \|x\|^2 \|y\|^2$ and involutive Möbius map
  $\varphi_x(y) = [x, y]^{-2}(\|y - x\|^2 x - (1 - \|x\|^2)(y - x))$.
* `InnerProductSpace.realBallMobius_eq_alt`, `InnerProductSpace.norm_realBallMobius_sq`,
  `InnerProductSpace.one_sub_norm_realBallMobius_sq`,
  `InnerProductSpace.norm_realBallMobius_sub_sq`:
  Ahlfors linear-numerator form, norm-squared, hyperbolic defect, and chordal-distance identities.
* `InnerProductSpace.realBallMobius_realBallMobius`, `InnerProductSpace.realBallMobiusSphere`,
  `InnerProductSpace.exists_linearIsometryEquiv_realBallMobius_comp`,
  `InnerProductSpace.poincareBallMobiusIso`:
  involutivity, boundary sphere homeomorphism, orthogonal composition factorization, and Poincaré
  unit-ball isometry.
* `InnerProductSpace.realBallMobius_eq_neg_reflection_inversion`,
  `InnerProductSpace.inner_fderiv_realBallMobius`,
  `InnerProductSpace.abs_det_fderiv_realBallMobius`,
  `InnerProductSpace.laplacian_comp_realBallMobius_zero`:
  sphere-inversion factorization, conformal Fréchet derivative, absolute Jacobian determinant, and
  second-order origin Laplacian identity.

## References

* Adel Khalfallah, Bojana Purtić, Miodrag Mateljević, *Schwarz-Pick Lemma for Harmonic and
  Hyperbolic Harmonic Functions*, arXiv:2111.02618 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open EuclideanGeometry Filter Function Laplacian Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. Definitions, Denominator Positivity, and Norm/Defect Identities -/

section DefsAndAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Denominator $1 - 2\langle x, y\rangle + \|x\|^2 \|y\|^2$ of the real unit-ball Möbius
transformation. -/
noncomputable def realBallMobiusDenom (x y : E) : ℝ :=
  1 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 * ‖y‖ ^ 2

/-- Explicit defining formula for `InnerProductSpace.realBallMobiusDenom`. -/
theorem realBallMobiusDenom_def (x y : E) :
    realBallMobiusDenom x y = 1 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 * ‖y‖ ^ 2 := rfl

/-- Stoll's involutive real unit-ball Möbius transformation sending $x$ to $0$ and $0$ to $x$:
$\varphi_x(y) = (1 - 2\langle x, y\rangle + \|x\|^2 \|y\|^2)^{-1}
(\|y - x\|^2 x - (1 - \|x\|^2)(y - x))$. -/
noncomputable def realBallMobius (x y : E) : E :=
  (realBallMobiusDenom x y)⁻¹ • (‖y - x‖ ^ 2 • x - (1 - ‖x‖ ^ 2) • (y - x))

/-- Explicit defining formula for `InnerProductSpace.realBallMobius`. -/
theorem realBallMobius_def (x y : E) :
    realBallMobius x y =
      (realBallMobiusDenom x y)⁻¹ • (‖y - x‖ ^ 2 • x - (1 - ‖x‖ ^ 2) • (y - x)) := rfl

/-- Ahlfors linear-numerator representation of `InnerProductSpace.realBallMobius`. -/
theorem realBallMobius_eq_alt (x y : E) :
    realBallMobius x y =
      (realBallMobiusDenom x y)⁻¹ • ((1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) • x - (1 - ‖x‖ ^ 2) • y) := by
  rw [realBallMobius_def]
  congr 1
  rw [norm_sub_sq_real, real_inner_comm x y]
  module

/-- Symmetry of `InnerProductSpace.realBallMobiusDenom` in its two vector arguments. -/
theorem realBallMobiusDenom_symm (x y : E) :
    realBallMobiusDenom x y = realBallMobiusDenom y x := by
  rw [realBallMobiusDenom_def, realBallMobiusDenom_def, real_inner_comm y x, mul_comm (‖x‖ ^ 2)]

/-- Decomposition of `InnerProductSpace.realBallMobiusDenom` into hyperbolic defects plus squared
Euclidean distance. -/
theorem realBallMobiusDenom_eq_add_norm_sub_sq (x y : E) :
    realBallMobiusDenom x y = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) + ‖x - y‖ ^ 2 := by
  rw [realBallMobiusDenom_def, norm_sub_sq_real]
  ring

/-- By Cauchy–Schwarz, `realBallMobiusDenom x y` is bounded below by $(1 - \|x\|\|y\|)^2 \ge 0$. -/
theorem realBallMobiusDenom_nonneg (x y : E) : 0 ≤ realBallMobiusDenom x y := by
  have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  rw [realBallMobiusDenom_def]
  nlinarith [sq_nonneg (1 - ‖x‖ * ‖y‖)]

@[simp, grind =]
theorem realBallMobiusDenom_zero_left (y : E) : realBallMobiusDenom 0 y = 1 := by
  simp [realBallMobiusDenom_def]

@[simp, grind =]
theorem realBallMobiusDenom_zero_right (x : E) : realBallMobiusDenom x 0 = 1 := by
  simp [realBallMobiusDenom_def]

/-- Along the diagonal $y = x$, `realBallMobiusDenom x x = (1 - ‖x‖ ^ 2) ^ 2`. -/
theorem realBallMobiusDenom_self (x : E) :
    realBallMobiusDenom x x = (1 - ‖x‖ ^ 2) ^ 2 := by
  rw [realBallMobiusDenom_eq_add_norm_sub_sq, sub_self, norm_zero]
  ring

/-- `realBallMobiusDenom x y` is strictly positive whenever `x ∈ ball 0 1` and
`y ∈ closedBall 0 1`. -/
theorem realBallMobiusDenom_pos_of_mem_ball_closedBall {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    0 < realBallMobiusDenom x y := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  have hx_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy_nn : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  rw [realBallMobiusDenom_eq_add_norm_sub_sq]
  rcases hy_nn.eq_or_lt with hy_eq | hy_pos
  · have hxy : x ≠ y := by
      intro h
      subst h
      linarith
    have hnorm : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    linarith [mul_nonneg hx_pos.le hy_nn]
  · have hprod : 0 < (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := mul_pos hx_pos hy_pos
    linarith [sq_nonneg ‖x - y‖]

/-- `realBallMobiusDenom x y` is strictly positive whenever `x ∈ closedBall 0 1` and
`y ∈ ball 0 1`. -/
theorem realBallMobiusDenom_pos_of_mem_closedBall_ball {x y : E}
    (hx : x ∈ closedBall (0 : E) 1) (hy : y ∈ ball (0 : E) 1) :
    0 < realBallMobiusDenom x y := by
  rw [realBallMobiusDenom_symm]
  exact realBallMobiusDenom_pos_of_mem_ball_closedBall hy hx

/-- `realBallMobiusDenom x y` is nonzero whenever `x ∈ ball 0 1` and `y ∈ closedBall 0 1`. -/
theorem realBallMobiusDenom_ne_zero_of_mem_ball_closedBall {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    realBallMobiusDenom x y ≠ 0 :=
  (realBallMobiusDenom_pos_of_mem_ball_closedBall hx hy).ne'

/-- `realBallMobiusDenom x y` is nonzero whenever `x ∈ closedBall 0 1` and `y ∈ ball 0 1`. -/
theorem realBallMobiusDenom_ne_zero_of_mem_closedBall_ball {x y : E}
    (hx : x ∈ closedBall (0 : E) 1) (hy : y ∈ ball (0 : E) 1) :
    realBallMobiusDenom x y ≠ 0 :=
  (realBallMobiusDenom_pos_of_mem_closedBall_ball hx hy).ne'

@[simp, grind =]
theorem realBallMobius_zero_left (y : E) : realBallMobius 0 y = -y := by
  simp [realBallMobius_def]

@[simp, grind =]
theorem realBallMobius_zero_right (x : E) : realBallMobius x 0 = x := by
  rw [realBallMobius_eq_alt, realBallMobiusDenom_zero_right, inv_one, one_smul]
  simp

@[simp, grind =]
theorem realBallMobius_self (x : E) : realBallMobius x x = 0 := by
  rw [realBallMobius_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_smul, smul_zero,
    sub_zero, smul_zero]

private lemma norm_realBallMobiusNumer_sq (x y : E) :
    ‖(1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) • x - (1 - ‖x‖ ^ 2) • y‖ ^ 2 =
      ‖y - x‖ ^ 2 * realBallMobiusDenom x y := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real,
    real_inner_comm x y, realBallMobiusDenom_def]
  ring

/-- Exact squared-norm identity for `InnerProductSpace.realBallMobius` whenever the denominator is
nonzero. -/
theorem norm_realBallMobius_sq {x y : E} (h : realBallMobiusDenom x y ≠ 0) :
    ‖realBallMobius x y‖ ^ 2 = ‖y - x‖ ^ 2 / realBallMobiusDenom x y := by
  rw [realBallMobius_eq_alt, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_realBallMobiusNumer_sq, inv_pow, ← div_eq_inv_mul, sq (realBallMobiusDenom x y),
    mul_div_mul_right _ _ h]

/-- Specialization of `InnerProductSpace.norm_realBallMobius_sq` to `x ∈ ball 0 1` and
`y ∈ closedBall 0 1`. -/
theorem norm_realBallMobius_sq_of_mem_ball_closedBall {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    ‖realBallMobius x y‖ ^ 2 = ‖y - x‖ ^ 2 / realBallMobiusDenom x y :=
  norm_realBallMobius_sq (realBallMobiusDenom_ne_zero_of_mem_ball_closedBall hx hy)

/-- Exact hyperbolic-defect identity for `InnerProductSpace.realBallMobius` whenever the
denominator is nonzero. -/
theorem one_sub_norm_realBallMobius_sq {x y : E} (h : realBallMobiusDenom x y ≠ 0) :
    1 - ‖realBallMobius x y‖ ^ 2 =
      (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / realBallMobiusDenom x y := by
  rw [norm_realBallMobius_sq h, one_sub_div h, realBallMobiusDenom_eq_add_norm_sub_sq,
    norm_sub_rev y x, add_sub_cancel_right]

/-- Specialization of `InnerProductSpace.one_sub_norm_realBallMobius_sq` to `x ∈ ball 0 1` and
`y ∈ closedBall 0 1`. -/
theorem one_sub_norm_realBallMobius_sq_of_mem_ball_closedBall {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    1 - ‖realBallMobius x y‖ ^ 2 =
      (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / realBallMobiusDenom x y :=
  one_sub_norm_realBallMobius_sq (realBallMobiusDenom_ne_zero_of_mem_ball_closedBall hx hy)

/-- For `x ∈ ball 0 1`, `realBallMobius x` maps the open unit ball into itself. -/
theorem mapsTo_ball_realBallMobius {x : E} (hx : x ∈ ball (0 : E) 1) :
    MapsTo (realBallMobius x) (ball (0 : E) 1) (ball (0 : E) 1) := by
  intro y hy
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hx_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy_pos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hden := realBallMobiusDenom_pos_of_mem_ball_closedBall hx (ball_subset_closedBall hy)
  have hdef := one_sub_norm_realBallMobius_sq hden.ne'
  have hpos : 0 < 1 - ‖realBallMobius x y‖ ^ 2 := by
    rw [hdef]
    positivity
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (realBallMobius x y)]

/-- For `x ∈ ball 0 1`, `realBallMobius x` maps the closed unit ball into itself. -/
theorem mapsTo_closedBall_realBallMobius {x : E} (hx : x ∈ ball (0 : E) 1) :
    MapsTo (realBallMobius x) (closedBall (0 : E) 1) (closedBall (0 : E) 1) := by
  intro y hy
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  have hx_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy_nn : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hden := realBallMobiusDenom_pos_of_mem_ball_closedBall hx hy
  have hdef := one_sub_norm_realBallMobius_sq hden.ne'
  have hnn : 0 ≤ 1 - ‖realBallMobius x y‖ ^ 2 := by
    rw [hdef]
    positivity
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg (realBallMobius x y)]

/-- For `x ∈ ball 0 1`, `realBallMobius x` maps the unit sphere into itself. -/
theorem mapsTo_sphere_realBallMobius {x : E} (hx : x ∈ ball (0 : E) 1) :
    MapsTo (realBallMobius x) (sphere (0 : E) 1) (sphere (0 : E) 1) := by
  intro y hy
  have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hden := realBallMobiusDenom_pos_of_mem_ball_closedBall hx (sphere_subset_closedBall hy)
  have hdef := one_sub_norm_realBallMobius_sq hden.ne'
  rw [hy_norm, one_pow, sub_self, mul_zero, zero_div] at hdef
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (realBallMobius x y)]

end DefsAndAlgebra

/-! ### 2. Sphere-Inversion Factorization, Chordal Distance, Involution, and Equivariance -/

section InversionAndInvariance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma dist_sub_inv_norm_sq_smul_sq {x : E} (hx0 : x ≠ 0) (y : E) :
    dist y ((‖x‖ ^ 2)⁻¹ • x) ^ 2 = realBallMobiusDenom x y / ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm x y, realBallMobiusDenom_def]
  field_simp [hnorm]
  ring

private lemma ne_inv_norm_sq_smul_of_denom_ne_zero {x y : E} (hx0 : x ≠ 0)
    (hden : realBallMobiusDenom x y ≠ 0) :
    y ≠ (‖x‖ ^ 2)⁻¹ • x := by
  intro h
  have hsq := (dist_sub_inv_norm_sq_smul_sq hx0 y).symm
  rw [h, dist_self, zero_pow two_ne_zero, div_eq_zero_iff] at hsq
  rcases hsq with h0 | h0
  · rw [← h] at h0
    exact hden h0
  · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0) h0

private lemma realBallMobius_eq_neg_reflection_inversion_of_denom_ne_zero {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hx0 : x ≠ 0) (hden : realBallMobiusDenom x y ≠ 0) :
    realBallMobius x y =
      - (ℝ ∙ x)ᗮ.reflection
        (inversion ((‖x‖ ^ 2)⁻¹ • x) (Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖) y) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx_pos : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  set c : E := (‖x‖ ^ 2)⁻¹ • x
  set R : ℝ := Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖
  have hdist_sq : dist y c ^ 2 = realBallMobiusDenom x y / ‖x‖ ^ 2 :=
    dist_sub_inv_norm_sq_smul_sq hx0 y
  have hR2 : R ^ 2 = (1 - ‖x‖ ^ 2) / ‖x‖ ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hx_pos]
  have hR_div : (R / dist y c) ^ 2 = (1 - ‖x‖ ^ 2) / realBallMobiusDenom x y := by
    rw [div_pow, hdist_sq, hR2, div_div_div_cancel_right₀ (pow_ne_zero 2 hnorm)]
  rw [Submodule.reflection_orthogonal_apply, neg_neg]
  simp only [inversion, vsub_eq_sub, vadd_eq_add, hR_div, map_add, map_smul, map_sub]
  have hrefl_x : (ℝ ∙ x).reflection x = x :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self x)
  have hrefl_c : (ℝ ∙ x).reflection c = c := by
    simp only [c, map_smul, hrefl_x]
  rw [hrefl_c, Submodule.reflection_singleton_apply x y, realBallMobius_eq_alt]
  dsimp only [c]
  have hscalar :
      (1 - ‖x‖ ^ 2) / realBallMobiusDenom x y * (2 * (⟪x, y⟫ / ‖x‖ ^ 2) - (‖x‖ ^ 2)⁻¹) +
        (‖x‖ ^ 2)⁻¹ =
        (realBallMobiusDenom x y)⁻¹ * (1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) := by
    rw [realBallMobiusDenom_def]
    have hden' : 1 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 * ‖y‖ ^ 2 ≠ 0 := hden
    field_simp [hnorm, hden']
    ring
  symm
  calc
    ((1 - ‖x‖ ^ 2) / realBallMobiusDenom x y) •
        (2 • (⟪x, y⟫ / (‖x‖ : ℝ) ^ 2) • x - y - (‖x‖ ^ 2)⁻¹ • x) + (‖x‖ ^ 2)⁻¹ • x
      = ((1 - ‖x‖ ^ 2) / realBallMobiusDenom x y *
            (2 * (⟪x, y⟫ / ‖x‖ ^ 2) - (‖x‖ ^ 2)⁻¹) + (‖x‖ ^ 2)⁻¹) • x -
          ((1 - ‖x‖ ^ 2) / realBallMobiusDenom x y) • y := by
        module
    _ = ((realBallMobiusDenom x y)⁻¹ * (1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2)) • x -
          ((realBallMobiusDenom x y)⁻¹ * (1 - ‖x‖ ^ 2)) • y := by
        rw [hscalar, div_eq_inv_mul (1 - ‖x‖ ^ 2)]
    _ = (realBallMobiusDenom x y)⁻¹ •
          ((1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) • x - (1 - ‖x‖ ^ 2) • y) := by
        rw [smul_sub, smul_smul, smul_smul]

/-- **Sphere-inversion factorization of `realBallMobius`**: for every nonzero $x \in B(0, 1)$ and
every $y \in \overline{B}(0, 1)$, $\varphi_x(y)$ is the composition of inversion in the sphere of
center $\|x\|^{-2} x$ and radius $\sqrt{1 - \|x\|^2} / \|x\|$ followed by negated reflection in
$(\mathbb{R} \cdot x)^\perp$ (equivalently reflection in $\mathbb{R} \cdot x$). -/
theorem realBallMobius_eq_neg_reflection_inversion {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hx0 : x ≠ 0) (hy : y ∈ closedBall (0 : E) 1) :
    realBallMobius x y =
      - (ℝ ∙ x)ᗮ.reflection
        (inversion ((‖x‖ ^ 2)⁻¹ • x) (Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖) y) :=
  realBallMobius_eq_neg_reflection_inversion_of_denom_ne_zero hx hx0
    (realBallMobiusDenom_ne_zero_of_mem_ball_closedBall hx hy)

/-- Exact chordal-distance identity for `InnerProductSpace.realBallMobius` on the closed unit
ball. -/
theorem norm_realBallMobius_sub_sq {x y z : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) (hz : z ∈ closedBall (0 : E) 1) :
    ‖realBallMobius x y - realBallMobius x z‖ ^ 2 =
      (1 - ‖x‖ ^ 2) ^ 2 * ‖y - z‖ ^ 2 /
        (realBallMobiusDenom x y * realBallMobiusDenom x z) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [realBallMobius_zero_left, realBallMobiusDenom_zero_left, norm_zero, neg_sub_neg,
      norm_sub_rev]
    ring
  · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hx_pos : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hdy := realBallMobiusDenom_ne_zero_of_mem_ball_closedBall hx hy
    have hdz := realBallMobiusDenom_ne_zero_of_mem_ball_closedBall hx hz
    set c : E := (‖x‖ ^ 2)⁻¹ • x
    set R : ℝ := Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖
    have hyc : y ≠ c := ne_inv_norm_sq_smul_of_denom_ne_zero hx0 hdy
    have hzc : z ≠ c := ne_inv_norm_sq_smul_of_denom_ne_zero hx0 hdz
    rw [realBallMobius_eq_neg_reflection_inversion hx hx0 hy,
      realBallMobius_eq_neg_reflection_inversion hx hx0 hz, neg_sub_neg, ← map_sub,
      LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm (inversion c R z),
      dist_inversion_inversion hyc hzc R, mul_pow, div_pow, mul_pow (dist y c),
      dist_sub_inv_norm_sq_smul_sq hx0 y, dist_sub_inv_norm_sq_smul_sq hx0 z]
    have hR2 : R ^ 2 = (1 - ‖x‖ ^ 2) / ‖x‖ ^ 2 := by
      dsimp only [R]
      rw [div_pow, Real.sq_sqrt hx_pos]
    rw [hR2, dist_eq_norm y z]
    field_simp [hnorm, hdy, hdz]

/-- **Involution identity**: for `x ∈ ball 0 1` and `y ∈ closedBall 0 1`, applying
`realBallMobius x` twice returns `y`. -/
theorem realBallMobius_realBallMobius {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    realBallMobius x (realBallMobius x y) = y := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hx_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hφy : realBallMobius x y ∈ closedBall (0 : E) 1 :=
      mapsTo_closedBall_realBallMobius hx hy
    set c : E := (‖x‖ ^ 2)⁻¹ • x
    set R : ℝ := Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖
    have hR : R ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hx_pos).ne' hnorm_pos.ne'
    have hrefl_c : (ℝ ∙ x).reflection c = c := by
      simp only [c, map_smul,
        Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self x)]
    have hcomm : inversion c R ((ℝ ∙ x).reflection (inversion c R y)) =
        (ℝ ∙ x).reflection (inversion c R (inversion c R y)) := by
      have hm := (ℝ ∙ x).reflection.toLinearIsometry.map_inversion c R (inversion c R y)
      simp only [LinearIsometryEquiv.coe_toLinearIsometry, hrefl_c] at hm
      exact hm.symm
    rw [realBallMobius_eq_neg_reflection_inversion hx hx0 hφy,
      realBallMobius_eq_neg_reflection_inversion hx hx0 hy,
      Submodule.reflection_orthogonal_apply, neg_neg,
      Submodule.reflection_orthogonal_apply, neg_neg, hcomm,
      Submodule.reflection_reflection, inversion_inversion c hR y]

/-- Linear isometry invariance of `InnerProductSpace.realBallMobiusDenom`. -/
@[simp, grind =]
theorem realBallMobiusDenom_linearIsometry (L : E →ₗᵢ[ℝ] F) (x y : E) :
    realBallMobiusDenom (L x) (L y) = realBallMobiusDenom x y := by
  simp [realBallMobiusDenom_def]

/-- Linear isometry equivariance of `InnerProductSpace.realBallMobius`. -/
@[simp, grind =]
theorem realBallMobius_linearIsometry (L : E →ₗᵢ[ℝ] F) (x y : E) :
    L (realBallMobius x y) = realBallMobius (L x) (L y) := by
  rw [realBallMobius_def, realBallMobius_def, realBallMobiusDenom_linearIsometry L x y, map_smul,
    map_sub, map_smul, map_smul, map_sub, ← map_sub L y x, L.norm_map, L.norm_map]

/-- Linear isometric equivalence equivariance of `InnerProductSpace.realBallMobius`. -/
@[simp, grind =]
theorem realBallMobius_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (x y : E) :
    U (realBallMobius x y) = realBallMobius (U x) (U y) :=
  realBallMobius_linearIsometry U.toLinearIsometry x y

end InversionAndInvariance

/-! ### 3. Smoothness, Conformal Derivative, Sphere Homeomorphism, Composition & Poincaré Ball -/

section SmoothnessAndGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma realBallMobius_eventuallyEq_inversion {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hx0 : x ≠ 0) (hy : y ∈ closedBall (0 : E) 1) :
    realBallMobius x =ᶠ[𝓝 y] fun z ↦
      - (ℝ ∙ x)ᗮ.reflection
        (inversion ((‖x‖ ^ 2)⁻¹ • x) (Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖) z) := by
  have hden0 := realBallMobiusDenom_pos_of_mem_ball_closedBall hx hy
  have hcont : Continuous (realBallMobiusDenom x) := by
    unfold realBallMobiusDenom
    fun_prop
  filter_upwards [hcont.continuousAt.eventually (eventually_gt_nhds hden0)] with z hz
  exact realBallMobius_eq_neg_reflection_inversion_of_denom_ne_zero hx hx0 hz.ne'

/-- For `x ∈ ball 0 1` and `y ∈ closedBall 0 1`, `realBallMobius x` is `C^k` (including analytic)
at `y`. -/
theorem contDiffAt_realBallMobius {x y : E} {k : WithTop ℕ∞}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    ContDiffAt ℝ k (realBallMobius x) y := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have heq : realBallMobius (0 : E) = fun z : E ↦ -z := funext realBallMobius_zero_left
    rw [heq]
    exact contDiff_neg.contDiffAt
  · have hyc : y ≠ (‖x‖ ^ 2)⁻¹ • x :=
      ne_inv_norm_sq_smul_of_denom_ne_zero hx0
        (realBallMobiusDenom_ne_zero_of_mem_ball_closedBall hx hy)
    have hinv : ContDiffAt ℝ k
        (inversion ((‖x‖ ^ 2)⁻¹ • x) (Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖)) y :=
      EuclideanGeometry.contDiffAt_inversion hyc
    have hlin : ContDiff ℝ k (fun w : E ↦ - (ℝ ∙ x)ᗮ.reflection w) :=
      contDiff_neg.comp (ℝ ∙ x)ᗮ.reflection.contDiff
    exact (hlin.contDiffAt.comp y hinv).congr_of_eventuallyEq
      (realBallMobius_eventuallyEq_inversion hx hx0 hy)

/-- For `x ∈ ball 0 1`, `realBallMobius x` is `C^k` on `closedBall 0 1`. -/
theorem contDiffOn_realBallMobius_closedBall {x : E} {k : WithTop ℕ∞}
    (hx : x ∈ ball (0 : E) 1) :
    ContDiffOn ℝ k (realBallMobius x) (closedBall (0 : E) 1) :=
  fun _ hy ↦ (contDiffAt_realBallMobius hx hy).contDiffWithinAt

/-- For `x ∈ ball 0 1` and `y ∈ closedBall 0 1`, `realBallMobius x` is Fréchet differentiable at
`y`. -/
theorem differentiableAt_realBallMobius {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    DifferentiableAt ℝ (realBallMobius x) y :=
  (contDiffAt_realBallMobius (k := 1) hx hy).differentiableAt one_ne_zero

/-- **Conformality of `realBallMobius`**: at every `y ∈ closedBall 0 1` for `x ∈ ball 0 1`, the
Fréchet derivative `fderiv ℝ (realBallMobius x) y` scales inner products by
`((1 - ‖x‖ ^ 2) / realBallMobiusDenom x y) ^ 2`. -/
theorem inner_fderiv_realBallMobius {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) (u v : E) :
    ⟪fderiv ℝ (realBallMobius x) y u, fderiv ℝ (realBallMobius x) y v⟫ =
      ((1 - ‖x‖ ^ 2) / realBallMobiusDenom x y) ^ 2 * ⟪u, v⟫ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have heq : realBallMobius (0 : E) = fun z : E ↦ -z := funext realBallMobius_zero_left
    have hneg : HasFDerivAt (fun z : E ↦ -z) (-ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).neg
    rw [heq, hneg.fderiv]
    simp
  · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hx_pos : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hden := realBallMobiusDenom_ne_zero_of_mem_ball_closedBall hx hy
    have hyc : y ≠ (‖x‖ ^ 2)⁻¹ • x := ne_inv_norm_sq_smul_of_denom_ne_zero hx0 hden
    set c : E := (‖x‖ ^ 2)⁻¹ • x
    set R : ℝ := Real.sqrt (1 - ‖x‖ ^ 2) / ‖x‖
    have hev : realBallMobius x =ᶠ[𝓝 y]
        ((ℝ ∙ x).reflection.toLinearIsometry.toContinuousLinearMap ∘ inversion c R) := by
      refine (realBallMobius_eventuallyEq_inversion hx hx0 hy).mono fun z hz ↦ ?_
      rw [hz]
      change -(ℝ ∙ x)ᗮ.reflection (inversion c R z) = (ℝ ∙ x).reflection (inversion c R z)
      rw [Submodule.reflection_orthogonal_apply, neg_neg]
    have hd_inv : DifferentiableAt ℝ (inversion c R) y :=
      (differentiableAt_const c).inversion (differentiableAt_const R) differentiableAt_id hyc
    rw [hev.fderiv_eq, fderiv_comp y
      (ℝ ∙ x).reflection.toLinearIsometry.toContinuousLinearMap.differentiableAt hd_inv,
      ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.inner_map_map]
    rw [EuclideanGeometry.inner_fderiv_inversion]
    have hR2 : R ^ 2 = (1 - ‖x‖ ^ 2) / ‖x‖ ^ 2 := by
      dsimp only [R]
      rw [div_pow, Real.sq_sqrt hx_pos]
    have hR_div : (R / dist y c) ^ 2 = (1 - ‖x‖ ^ 2) / realBallMobiusDenom x y := by
      rw [div_pow, dist_sub_inv_norm_sq_smul_sq hx0 y, hR2,
        div_div_div_cancel_right₀ (pow_ne_zero 2 hnorm)]
    have hpow : (R / dist y c) ^ 4 = ((R / dist y c) ^ 2) ^ 2 := by ring
    rw [hpow, hR_div]

/-- **Absolute Jacobian determinant of `realBallMobius`**: on a finite-dimensional real inner
product space $E$, $|\det D(\varphi_x)(y)| = ((1 - \|x\|^2) / [x, y]^2)^{\dim_{\mathbb{R}} E}$. -/
theorem abs_det_fderiv_realBallMobius [FiniteDimensional ℝ E] {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    |LinearMap.det (fderiv ℝ (realBallMobius x) y : E →ₗ[ℝ] E)| =
      ((1 - ‖x‖ ^ 2) / realBallMobiusDenom x y) ^ Module.finrank ℝ E := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hden := realBallMobiusDenom_pos_of_mem_ball_closedBall hx hy
  set s : ℝ := (1 - ‖x‖ ^ 2) / realBallMobiusDenom x y
  have hs : 0 < s := div_pos hx_pos hden
  set A : E →ₗ[ℝ] E := (fderiv ℝ (realBallMobius x) y : E →ₗ[ℝ] E)
  let L : E →ₗᵢ[ℝ] E := (s⁻¹ • A).isometryOfInner fun u v ↦ by
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, A,
      ContinuousLinearMap.coe_coe]
    rw [inner_fderiv_realBallMobius hx hy u v]
    change s⁻¹ * (s⁻¹ * (s ^ 2 * ⟪u, v⟫)) = ⟪u, v⟫
    field_simp [hs.ne']
  have h1 : L.toLinearMap.normDet = 1 := L.normDet_eq_one
  rw [LinearMap.isometryOfInner_toLinearMap, LinearMap.normDet_smul, LinearMap.normDet_eq_norm_det,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_pow,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hs.ne'), mul_one] at h1
  exact h1

/-- Self-homeomorphism of the unit sphere `sphere (0 : E) 1` induced by `realBallMobius x` for
`x ∈ ball (0 : E) 1`. -/
noncomputable def realBallMobiusSphere {x : E} (hx : x ∈ ball (0 : E) 1) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun y := ⟨realBallMobius x y.val, mapsTo_sphere_realBallMobius hx y.property⟩
  invFun y := ⟨realBallMobius x y.val, mapsTo_sphere_realBallMobius hx y.property⟩
  left_inv y := Subtype.ext (realBallMobius_realBallMobius hx (sphere_subset_closedBall y.property))
  right_inv y := Subtype.ext (realBallMobius_realBallMobius hx
      (sphere_subset_closedBall y.property))
  continuous_toFun :=
    ((contDiffOn_realBallMobius_closedBall (k := 1) hx).continuousOn.mono
      sphere_subset_closedBall).domRestrict.subtype_mk _
  continuous_invFun :=
    ((contDiffOn_realBallMobius_closedBall (k := 1) hx).continuousOn.mono
      sphere_subset_closedBall).domRestrict.subtype_mk _

/-- Explicit defining formula for `InnerProductSpace.realBallMobiusSphere`. -/
theorem realBallMobiusSphere_def {x : E} (hx : x ∈ ball (0 : E) 1) (y : sphere (0 : E) 1) :
    realBallMobiusSphere hx y =
        ⟨realBallMobius x y.val, mapsTo_sphere_realBallMobius hx y.property⟩ := rfl

@[simp, grind =]
theorem realBallMobiusSphere_apply {x : E} (hx : x ∈ ball (0 : E) 1) (y : sphere (0 : E) 1) :
    (realBallMobiusSphere hx y : E) = realBallMobius x y.val := rfl

@[simp, grind =]
theorem realBallMobiusSphere_symm_apply {x : E} (hx : x ∈ ball (0 : E) 1)
    (y : sphere (0 : E) 1) :
    ((realBallMobiusSphere hx).symm y : E) = realBallMobius x y.val := rfl

/-- `realBallMobiusSphere hx` is involutive (equal to its own inverse homeomorphism). -/
theorem realBallMobiusSphere_symm {x : E} (hx : x ∈ ball (0 : E) 1) :
    (realBallMobiusSphere hx).symm = realBallMobiusSphere hx := rfl

private lemma chordalRatio_realBallMobius {x u v : E}
    (hx : x ∈ ball (0 : E) 1) (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) :
    ‖realBallMobius x u - realBallMobius x v‖ ^ 2 /
        ((1 - ‖realBallMobius x u‖ ^ 2) * (1 - ‖realBallMobius x v‖ ^ 2)) =
      ‖u - v‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hdu := realBallMobiusDenom_pos_of_mem_ball_closedBall hx (ball_subset_closedBall hu)
  have hdv := realBallMobiusDenom_pos_of_mem_ball_closedBall hx (ball_subset_closedBall hv)
  rw [norm_realBallMobius_sub_sq hx (ball_subset_closedBall hu) (ball_subset_closedBall hv),
    one_sub_norm_realBallMobius_sq hdu.ne', one_sub_norm_realBallMobius_sq hdv.ne',
    div_mul_div_comm, div_div_div_cancel_right₀ (mul_pos hdu hdv).ne']
  have hfactor : (1 - ‖x‖ ^ 2) * (1 - ‖u‖ ^ 2) * ((1 - ‖x‖ ^ 2) * (1 - ‖v‖ ^ 2)) =
      (1 - ‖x‖ ^ 2) ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by ring
  rw [hfactor, mul_div_mul_left _ _ (pow_ne_zero 2 hx_pos.ne')]

/-- **Poincaré unit-ball isometry**: for every `x ∈ ball (0 : E) 1`, `realBallMobius x` induces an
involutive self-isometry of `Metric.PoincareBall E`. -/
noncomputable def poincareBallMobiusIso {x : E} (hx : x ∈ ball (0 : E) 1) :
    PoincareBall E ≃ᵢ PoincareBall E where
  toFun u := PoincareBall.ofBall ⟨realBallMobius x u.val, mapsTo_ball_realBallMobius hx u.property⟩
  invFun u := PoincareBall.ofBall ⟨realBallMobius x u.val, mapsTo_ball_realBallMobius hx u.property⟩
  left_inv u := Subtype.ext (realBallMobius_realBallMobius hx (ball_subset_closedBall u.property))
  right_inv u := Subtype.ext (realBallMobius_realBallMobius hx (ball_subset_closedBall u.property))
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    rw [PoincareBall.dist_eq, PoincareBall.dist_eq, PoincareBall.val_ofBall,
      PoincareBall.val_ofBall, dist_eq_norm, dist_eq_norm]
    congr 1
    have hu_pos := u.one_sub_norm_sq_pos
    have hv_pos := v.one_sub_norm_sq_pos
    have hφu : realBallMobius x u.val ∈ ball (0 : E) 1 := mapsTo_ball_realBallMobius hx u.property
    have hφv : realBallMobius x v.val ∈ ball (0 : E) 1 := mapsTo_ball_realBallMobius hx v.property
    have hφu_pos : 0 < 1 - ‖realBallMobius x u.val‖ ^ 2 := by
      have h1 := mem_ball_zero_iff.mp hφu; nlinarith [norm_nonneg (realBallMobius x u.val)]
    have hφv_pos : 0 < 1 - ‖realBallMobius x v.val‖ ^ 2 := by
      have h1 := mem_ball_zero_iff.mp hφv; nlinarith [norm_nonneg (realBallMobius x v.val)]
    rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact chordalRatio_realBallMobius hx u.property v.property

/-- Explicit defining formula for `InnerProductSpace.poincareBallMobiusIso`. -/
theorem poincareBallMobiusIso_def {x : E} (hx : x ∈ ball (0 : E) 1) (u : PoincareBall E) :
    poincareBallMobiusIso hx u =
      PoincareBall.ofBall ⟨realBallMobius x u.val, mapsTo_ball_realBallMobius hx u.property⟩ := rfl

@[simp, grind =]
theorem val_poincareBallMobiusIso_apply {x : E} (hx : x ∈ ball (0 : E) 1) (u : PoincareBall E) :
    (poincareBallMobiusIso hx u).val = realBallMobius x u.val := rfl

@[simp, grind =]
theorem val_poincareBallMobiusIso_symm_apply {x : E} (hx : x ∈ ball (0 : E) 1)
    (u : PoincareBall E) :
    ((poincareBallMobiusIso hx).symm u).val = realBallMobius x u.val := rfl

/-- `poincareBallMobiusIso hx` is involutive (equal to its own inverse isometric equivalence). -/
theorem poincareBallMobiusIso_symm {x : E} (hx : x ∈ ball (0 : E) 1) :
    (poincareBallMobiusIso hx).symm = poincareBallMobiusIso hx := rfl

/-- Explicit Poincaré distance invariance under `poincareBallMobiusIso`. -/
theorem dist_poincareBallMobiusIso {x : E} (hx : x ∈ ball (0 : E) 1) (u v : PoincareBall E) :
    dist (poincareBallMobiusIso hx u) (poincareBallMobiusIso hx v) = dist u v :=
  (poincareBallMobiusIso hx).dist_eq u v

/-- **Orthogonal composition factorization**: for any `x, z ∈ ball (0 : E) 1`, there exists a
linear isometric equivalence `U : E ≃ₗᵢ[ℝ] E` such that
`realBallMobius x (realBallMobius z w) = realBallMobius (realBallMobius x z) (U w)` for all
`w ∈ closedBall (0 : E) 1`. -/
theorem exists_linearIsometryEquiv_realBallMobius_comp {x z : E}
    (hx : x ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ w ∈ closedBall (0 : E) 1,
      realBallMobius x (realBallMobius z w) = realBallMobius (realBallMobius x z) (U w) := by
  set b : E := realBallMobius x z
  have hb : b ∈ ball (0 : E) 1 := mapsTo_ball_realBallMobius hx hz
  set ψ : E → E := fun w ↦ realBallMobius b (realBallMobius x (realBallMobius z w))
  set ψinv : E → E := fun w ↦ realBallMobius z (realBallMobius x (realBallMobius b w))
  have h0_ball : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
  have hψ0 : ψ 0 = 0 := by simp [ψ, b]
  have hψ_ball : MapsTo ψ (ball (0 : E) 1) (ball (0 : E) 1) :=
    (mapsTo_ball_realBallMobius hb).comp
      ((mapsTo_ball_realBallMobius hx).comp (mapsTo_ball_realBallMobius hz))
  have hψinv_ψ : ∀ w ∈ ball (0 : E) 1, ψinv (ψ w) = w := fun w hw ↦ by
    have h1 : realBallMobius z w ∈ ball (0 : E) 1 := mapsTo_ball_realBallMobius hz hw
    have h2 : realBallMobius x (realBallMobius z w) ∈ ball (0 : E) 1 :=
      mapsTo_ball_realBallMobius hx h1
    dsimp only [ψ, ψinv]
    rw [realBallMobius_realBallMobius hb (ball_subset_closedBall h2),
      realBallMobius_realBallMobius hx (ball_subset_closedBall h1),
      realBallMobius_realBallMobius hz (ball_subset_closedBall hw)]
  have hψ_ψinv : ∀ w ∈ ball (0 : E) 1, ψ (ψinv w) = w := fun w hw ↦ by
    have h1 : realBallMobius b w ∈ ball (0 : E) 1 := mapsTo_ball_realBallMobius hb hw
    have h2 : realBallMobius x (realBallMobius b w) ∈ ball (0 : E) 1 :=
      mapsTo_ball_realBallMobius hx h1
    dsimp only [ψ, ψinv]
    rw [realBallMobius_realBallMobius hz (ball_subset_closedBall h2),
      realBallMobius_realBallMobius hx (ball_subset_closedBall h1),
      realBallMobius_realBallMobius hb (ball_subset_closedBall hw)]
  have hratio : ∀ u ∈ ball (0 : E) 1, ∀ v ∈ ball (0 : E) 1,
      ‖ψ u - ψ v‖ ^ 2 / ((1 - ‖ψ u‖ ^ 2) * (1 - ‖ψ v‖ ^ 2)) =
        ‖u - v‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := fun u hu v hv ↦ by
    dsimp only [ψ]
    rw [chordalRatio_realBallMobius hb
        (mapsTo_ball_realBallMobius hx (mapsTo_ball_realBallMobius hz hu))
        (mapsTo_ball_realBallMobius hx (mapsTo_ball_realBallMobius hz hv)),
      chordalRatio_realBallMobius hx (mapsTo_ball_realBallMobius hz hu)
        (mapsTo_ball_realBallMobius hz hv),
      chordalRatio_realBallMobius hz hu hv]
  have hnorm_sq : ∀ u ∈ ball (0 : E) 1, ‖ψ u‖ ^ 2 = ‖u‖ ^ 2 := fun u hu ↦ by
    have hr := hratio u hu 0 h0_ball
    rw [hψ0, sub_zero, sub_zero, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one, mul_one] at hr
    have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have hψu1 : ‖ψ u‖ < 1 := mem_ball_zero_iff.mp (hψ_ball hu)
    have hd1 : 1 - ‖ψ u‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (ψ u)]
    have hd2 : 1 - ‖u‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg u]
    rw [div_eq_div_iff hd1 hd2] at hr
    linarith
  have hinner_ball : ∀ u ∈ ball (0 : E) 1, ∀ v ∈ ball (0 : E) 1, ⟪ψ u, ψ v⟫ = ⟪u, v⟫ :=
    fun u hu v hv ↦ by
      have hr := hratio u hu v hv
      have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
      have hden : (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) ≠ 0 :=
        mul_ne_zero (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg v])
      rw [hnorm_sq u hu, hnorm_sq v hv, div_left_inj₀ hden, norm_sub_sq_real, norm_sub_sq_real,
        hnorm_sq u hu, hnorm_sq v hv] at hr
      linarith
  have hd_ψ : DifferentiableAt ℝ ψ 0 := by
    have hd1 : DifferentiableAt ℝ (realBallMobius z) 0 :=
      differentiableAt_realBallMobius hz (ball_subset_closedBall h0_ball)
    have hd2 : DifferentiableAt ℝ (realBallMobius x) (realBallMobius z 0) :=
      differentiableAt_realBallMobius hx (ball_subset_closedBall (by simpa using hz))
    have hd3 : DifferentiableAt ℝ (realBallMobius b) (realBallMobius x (realBallMobius z 0)) :=
      differentiableAt_realBallMobius hb
        (ball_subset_closedBall (mapsTo_ball_realBallMobius hx (by simpa using hz)))
    exact hd3.comp 0 (hd2.comp 0 hd1)
  have hd_ψinv : DifferentiableAt ℝ ψinv 0 := by
    have hd1 : DifferentiableAt ℝ (realBallMobius b) 0 :=
      differentiableAt_realBallMobius hb (ball_subset_closedBall h0_ball)
    have hd2 : DifferentiableAt ℝ (realBallMobius x) (realBallMobius b 0) :=
      differentiableAt_realBallMobius hx (ball_subset_closedBall (by simpa using hb))
    have hd3 : DifferentiableAt ℝ (realBallMobius z) (realBallMobius x (realBallMobius b 0)) :=
      differentiableAt_realBallMobius hz
        (ball_subset_closedBall (mapsTo_ball_realBallMobius hx (by simpa using hb)))
    exact hd3.comp 0 (hd2.comp 0 hd1)
  set L : E →L[ℝ] E := fderiv ℝ ψ 0
  set Linv : E →L[ℝ] E := fderiv ℝ ψinv 0
  have hLinv_L : Linv.comp L = ContinuousLinearMap.id ℝ E := by
    have hev : ψinv ∘ ψ =ᶠ[𝓝 0] fun w : E ↦ w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_ball) fun w hw ↦ hψinv_ψ w hw
    have hd_ψinv_at : DifferentiableAt ℝ ψinv (ψ 0) := by rwa [hψ0]
    have hf := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp 0 hd_ψinv_at hd_ψ, fderiv_fun_id, hψ0] at hf
    exact hf
  have hL_Linv : L.comp Linv = ContinuousLinearMap.id ℝ E := by
    have hev : ψ ∘ ψinv =ᶠ[𝓝 0] fun w : E ↦ w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_ball) fun w hw ↦ hψ_ψinv w hw
    have hψinv0 : ψinv 0 = 0 := by simpa [hψ0] using hψinv_ψ 0 h0_ball
    have hd_ψ_at : DifferentiableAt ℝ ψ (ψinv 0) := by rwa [hψinv0]
    have hf := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp 0 hd_ψ_at hd_ψinv, fderiv_fun_id, hψinv0] at hf
    exact hf
  have hray : ∀ v : E, HasDerivAt (fun t : ℝ ↦ ψ (t • v)) (L v) 0 := fun v ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h0v : (0 : ℝ) • v = 0 := zero_smul ℝ v
    have hf : HasFDerivAt ψ L ((0 : ℝ) • v) := h0v ▸ hd_ψ.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hlin
  have hsmul_mem : ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ ball (0 : E) 1 := fun v ↦ by
    have hcont : Continuous (fun t : ℝ ↦ t • v) := by fun_prop
    exact hcont.continuousAt.eventually (isOpen_ball.mem_nhds (by simp))
  have hinner_L_right : ∀ u ∈ ball (0 : E) 1, ∀ v : E, ⟪ψ u, L v⟫ = ⟪u, v⟫ := fun u hu v ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ ⟪ψ u, ψ (t • v)⟫) ⟪ψ u, L v⟫ 0 := by
      simpa [inner_zero_right, hψ0] using (hasDerivAt_const (0 : ℝ) (ψ u)).inner ℝ (hray v)
    have hev : (fun t : ℝ ↦ ⟪ψ u, ψ (t • v)⟫) =ᶠ[𝓝 0] fun t : ℝ ↦ t * ⟪u, v⟫ := by
      filter_upwards [hsmul_mem v] with t ht
      rw [hinner_ball u hu (t • v) ht, real_inner_smul_right]
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * ⟪u, v⟫) ⟪u, v⟫ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪u, v⟫
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hinner_L : ∀ u v : E, ⟪L u, L v⟫ = ⟪u, v⟫ := fun u v ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ ⟪ψ (t • u), L v⟫) ⟪L u, L v⟫ 0 := by
      simpa [inner_zero_left, hψ0] using (hray u).inner ℝ (hasDerivAt_const (0 : ℝ) (L v))
    have hev : (fun t : ℝ ↦ ⟪ψ (t • u), L v⟫) =ᶠ[𝓝 0] fun t : ℝ ↦ t * ⟪u, v⟫ := by
      filter_upwards [hsmul_mem u] with t ht
      rw [hinner_L_right (t • u) ht v, real_inner_smul_left]
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * ⟪u, v⟫) ⟪u, v⟫ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪u, v⟫
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hψ_eq_L_ball : EqOn ψ L (ball (0 : E) 1) := fun u hu ↦ by
    have hsq : ‖ψ u - L u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnorm_sq u hu, hinner_L_right u hu u, real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq (L u), hinner_L u u, real_inner_self_eq_norm_sq]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let U_lin : E ≃ₗ[ℝ] E :=
    { toFun := L
      invFun := Linv
      left_inv := fun v ↦ congrArg (fun T : E →L[ℝ] E ↦ T v) hLinv_L
      right_inv := fun v ↦ congrArg (fun T : E →L[ℝ] E ↦ T v) hL_Linv
      map_add' := L.map_add
      map_smul' := L.map_smul }
  let U : E ≃ₗᵢ[ℝ] E := U_lin.isometryOfInner hinner_L
  have hψ_cont : ContinuousOn ψ (closedBall (0 : E) 1) := by
    have hc_z := (contDiffOn_realBallMobius_closedBall (k := 1) hz).continuousOn
    have hc_x := (contDiffOn_realBallMobius_closedBall (k := 1) hx).continuousOn
    have hc_b := (contDiffOn_realBallMobius_closedBall (k := 1) hb).continuousOn
    exact hc_b.comp (hc_x.comp hc_z (mapsTo_closedBall_realBallMobius hz))
      ((mapsTo_closedBall_realBallMobius hx).comp (mapsTo_closedBall_realBallMobius hz))
  have hψ_eq_U : EqOn ψ U (closedBall (0 : E) 1) :=
    hψ_eq_L_ball.of_subset_closure hψ_cont U.continuous.continuousOn ball_subset_closedBall
      (closure_ball (0 : E) one_ne_zero).symm.subset
  refine ⟨U, fun w hw ↦ ?_⟩
  have hzw : realBallMobius x (realBallMobius z w) ∈ closedBall (0 : E) 1 :=
    mapsTo_closedBall_realBallMobius hx (mapsTo_closedBall_realBallMobius hz hw)
  have hUw : ψ w = U w := hψ_eq_U hw
  calc
    realBallMobius x (realBallMobius z w)
      = realBallMobius b (ψ w) := (realBallMobius_realBallMobius hb hzw).symm
    _ = realBallMobius b (U w) := by rw [hUw]

end SmoothnessAndGeometry

/-! ### 4. Origin Fréchet Derivative, Gradient Chain Rule, and Second-Order Origin Laplacian -/

section OriginCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasFDerivAt_quad_form (x : E) (c : ℝ) (y : E) :
    HasFDerivAt (fun z : E ↦ 1 - 2 * ⟪x, z⟫ + c * ‖z‖ ^ 2)
      ((2 * c) • innerSL ℝ y - (2 : ℝ) • innerSL ℝ x) y := by
  have h1 : HasFDerivAt (fun _ : E ↦ (1 : ℝ)) (0 : E →L[ℝ] ℝ) y := hasFDerivAt_const 1 y
  have h2 : HasFDerivAt (fun z : E ↦ ((2 : ℝ) • innerSL ℝ x) z) ((2 : ℝ) • innerSL ℝ x) y :=
    ((2 : ℝ) • innerSL ℝ x).hasFDerivAt
  have h3 : HasFDerivAt (fun z : E ↦ c * ‖z‖ ^ 2) ((2 * c) • innerSL ℝ y) y := by
    refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c).congr_fderiv ?_
    ext v
    simp [mul_assoc, mul_left_comm]
  refine ((h1.sub h2).add h3).congr_fderiv ?_
  ext v
  simp [sub_eq_add_neg, add_comm]

private lemma hasFDerivAt_realBallMobiusDenom (x y : E) :
    HasFDerivAt (realBallMobiusDenom x)
      ((2 * ‖x‖ ^ 2) • innerSL ℝ y - (2 : ℝ) • innerSL ℝ x) y :=
  hasFDerivAt_quad_form x (‖x‖ ^ 2) y

private lemma hasFDerivAt_realBallMobiusDenom_zero (x : E) :
    HasFDerivAt (realBallMobiusDenom x) (-((2 : ℝ) • innerSL ℝ x)) 0 := by
  refine (hasFDerivAt_realBallMobiusDenom x 0).congr_fderiv ?_
  ext v
  simp

/-- Exact Fréchet derivative of `realBallMobius x` at the origin:
`D(realBallMobius x)(0) = -(1 - ‖x‖ ^ 2) • id`. -/
theorem hasFDerivAt_realBallMobius_zero (x : E) :
    HasFDerivAt (realBallMobius x) (-(1 - ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E) 0 := by
  have hden : HasFDerivAt (fun y : E ↦ (realBallMobiusDenom x y)⁻¹)
      ((2 : ℝ) • innerSL ℝ x) 0 := by
    have hinv := (hasDerivAt_inv (by simp : realBallMobiusDenom x 0 ≠ 0)).comp_hasFDerivAt 0
      (hasFDerivAt_realBallMobiusDenom_zero x)
    refine hinv.congr_fderiv ?_
    ext v
    simp
  have hnum_sc : HasFDerivAt (fun y : E ↦ 1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ x)) 0 := by
    have h1x : HasFDerivAt (fun z : E ↦ 1 - 2 * ⟪x, z⟫ + 1 * ‖z‖ ^ 2)
        (-((2 : ℝ) • innerSL ℝ x)) 0 := by
      refine (hasFDerivAt_quad_form x 1 0).congr_fderiv ?_
      ext v
      simp
    exact h1x.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp)
  have hnum : HasFDerivAt
      (fun y : E ↦ (1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) • x - (1 - ‖x‖ ^ 2) • y)
      ((-((2 : ℝ) • innerSL ℝ x)).smulRight x -
        (1 - ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E) 0 :=
    (hnum_sc.smul_const x).sub ((hasFDerivAt_id (0 : E)).const_smul (1 - ‖x‖ ^ 2))
  have htot : HasFDerivAt
      (fun y : E ↦ (realBallMobiusDenom x y)⁻¹ •
        ((1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) • x - (1 - ‖x‖ ^ 2) • y))
      (-(1 - ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E) 0 := by
    refine (hden.smul hnum).congr_fderiv ?_
    ext v
    simp only [realBallMobiusDenom_zero_right, inv_one, one_smul, inner_zero_right, mul_zero,
      sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, smul_zero, add_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply]
    module
  exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall (realBallMobius_eq_alt x))

@[simp, grind =]
theorem fderiv_realBallMobius_zero (x : E) :
    fderiv ℝ (realBallMobius x) 0 = -(1 - ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E :=
  (hasFDerivAt_realBallMobius_zero x).fderiv

/-- Chain rule for `fderiv ℝ (u ∘ realBallMobius x) 0` at a point of differentiability `x`. -/
theorem fderiv_comp_realBallMobius_zero {x : E} {u : E → F} (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (u ∘ realBallMobius x) 0 = -((1 - ‖x‖ ^ 2) • fderiv ℝ u x) := by
  have hu0 : DifferentiableAt ℝ u (realBallMobius x 0) := by simpa using hu
  rw [fderiv_comp 0 hu0 (hasFDerivAt_realBallMobius_zero x).differentiableAt,
    fderiv_realBallMobius_zero, realBallMobius_zero_right]
  ext v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul]
  module

/-- Operator-norm scaling of `fderiv ℝ (u ∘ realBallMobius x) 0` for `x ∈ ball (0 : E) 1`. -/
theorem norm_fderiv_comp_realBallMobius_zero {x : E} (hx : x ∈ ball (0 : E) 1) {u : E → F}
    (hu : DifferentiableAt ℝ u x) :
    ‖fderiv ℝ (u ∘ realBallMobius x) 0‖ = (1 - ‖x‖ ^ 2) * ‖fderiv ℝ u x‖ := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx_pos : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [fderiv_comp_realBallMobius_zero hu, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hx_pos]

/-- Gradient chain rule for `u ∘ realBallMobius x` at the origin on a real Hilbert space. -/
theorem gradient_comp_realBallMobius_zero [CompleteSpace E] {x : E} {u : E → ℝ}
    (hu : DifferentiableAt ℝ u x) :
    gradient (u ∘ realBallMobius x) 0 = -((1 - ‖x‖ ^ 2) • gradient u x) := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, fderiv_comp_realBallMobius_zero hu, map_neg, map_smul, toDual_gradient]

/-- Gradient-norm identity `‖∇(u ∘ φ_x)(0)‖ = (1 - ‖x‖ ^ 2) * ‖∇u(x)‖` for `x ∈ ball (0 : E) 1`. -/
theorem norm_gradient_comp_realBallMobius_zero [CompleteSpace E] {x : E}
    (hx : x ∈ ball (0 : E) 1) {u : E → ℝ} (hu : DifferentiableAt ℝ u x) :
    ‖gradient (u ∘ realBallMobius x) 0‖ = (1 - ‖x‖ ^ 2) * ‖gradient u x‖ := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv,
    norm_fderiv_comp_realBallMobius_zero hx hu]

private lemma contDiffAt_realBallMobius_zero_any (x : E) :
    ContDiffAt ℝ 2 (realBallMobius x) 0 := by
  have hden : ContDiffAt ℝ 2 (realBallMobiusDenom x) 0 := by
    unfold realBallMobiusDenom
    exact (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))).add
      (contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ))
  have hinv : ContDiffAt ℝ 2 (fun y : E ↦ (realBallMobiusDenom x y)⁻¹) 0 :=
    hden.inv (by simp)
  have hnum_sc : ContDiffAt ℝ 2 (fun y : E ↦ 1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) 0 :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))).add
      (contDiffAt_id.norm_sq ℝ)
  have hnum : ContDiffAt ℝ 2
      (fun y : E ↦ (1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) • x - (1 - ‖x‖ ^ 2) • y) 0 :=
    (hnum_sc.smul contDiffAt_const).sub (contDiffAt_const.smul contDiffAt_id)
  have hfun : realBallMobius x = fun y : E ↦ (realBallMobiusDenom x y)⁻¹ •
      ((1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) • x - (1 - ‖x‖ ^ 2) • y) :=
    funext (realBallMobius_eq_alt x)
  rw [hfun]
  exact hinv.smul hnum

section OriginLaplacian

variable [FiniteDimensional ℝ E]

private lemma laplacian_quad_form_zero (x : E) (c : ℝ) :
    Δ (fun y : E ↦ (1 - 2 * ⟪x, y⟫ + c * ‖y‖ ^ 2 : ℝ)) 0 =
      2 * c * (Module.finrank ℝ E : ℝ) := by
  have hfd : fderiv ℝ (fun y : E ↦ (1 - 2 * ⟪x, y⟫ + c * ‖y‖ ^ 2 : ℝ)) =
      fun y : E ↦ ((2 * c) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y - (2 : ℝ) • innerSL ℝ x :=
    funext fun y ↦ (hasFDerivAt_quad_form x c y).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 - 2 * ⟪x, y⟫ + c * ‖y‖ ^ 2 : ℝ))) 0 =
      (2 * c) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
    rw [hfd]
    exact (((2 * c) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).hasFDerivAt.sub_const
      ((2 : ℝ) • innerSL ℝ x)).fderiv
  rw [TauCeti.laplacian_eq_traceL, hf2, ContinuousLinearMap.traceL_apply]
  have hterm : ∀ i, (((2 * c) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
      (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i) = 2 * c := by
    intro i
    simp [innerSL_apply_apply, (stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Pointwise Laplacian of `realBallMobius x` at the origin:
`Δ (realBallMobius x) 0 = (2 * (finrank ℝ E - 2) * (1 - ‖x‖ ^ 2)) • x`. -/
theorem laplacian_realBallMobius_zero (x : E) :
    Δ (realBallMobius x) 0 =
      (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) • x := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set q : E → ℝ := realBallMobiusDenom x
  set g : E → ℝ := (fun t : ℝ ↦ t⁻¹) ∘ q
  set h : E → ℝ := fun y ↦ 1 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2
  set N : E → E := fun y ↦ h y • x - (1 - ‖x‖ ^ 2) • y
  have hφ_eq : realBallMobius x = fun y ↦ g y • N y := funext (realBallMobius_eq_alt x)
  have hq2 : ContDiffAt ℝ 2 q 0 := by
    unfold q realBallMobiusDenom
    exact (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))).add
      (contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ))
  have hq0 : q 0 = 1 := realBallMobiusDenom_zero_right x
  have hΔq : Δ q 0 = 2 * ‖x‖ ^ 2 * n := laplacian_quad_form_zero x (‖x‖ ^ 2)
  have hgrad_q : ∇ q 0 = -((2 : ℝ) • x) := by
    rw [gradient, (hasFDerivAt_realBallMobiusDenom_zero x).fderiv, map_neg, map_smul,
      toDual_symm_innerSL]
  have hFinv : ContDiffAt ℝ 2 (fun t : ℝ ↦ t⁻¹) (q 0) :=
    contDiffAt_id.inv (by rw [hq0]; exact one_ne_zero)
  have hd1_inv : deriv (fun t : ℝ ↦ t⁻¹) 1 = -1 := by
    simp
  have hd2_inv : deriv (deriv fun t : ℝ ↦ t⁻¹) 1 = 2 := by
    have hev : deriv (fun t : ℝ ↦ t⁻¹) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ -(t ^ 2)⁻¹ := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
      exact (hasDerivAt_inv ht).deriv
    rw [hev.deriv_eq]
    have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (1 : ℝ) ^ (2 - 1)) 1 := hasDerivAt_pow 2 1
    have hd_inv2 := (hd_sq.inv (by norm_num)).neg
    have hfun_eq : -(fun t : ℝ ↦ t ^ 2)⁻¹ = fun t : ℝ ↦ -(t ^ 2)⁻¹ := rfl
    rw [hfun_eq] at hd_inv2
    rw [hd_inv2.deriv]
    norm_num
  have hΔg : Δ g 0 = (8 - 2 * n) * ‖x‖ ^ 2 := by
    rw [hFinv.laplacian_comp hq2, hq0, hd1_inv, hd2_inv, hgrad_q, hΔq, norm_neg, norm_smul,
      Real.norm_eq_abs]
    norm_num
    ring
  have hg2 : ContDiffAt ℝ 2 g 0 := hFinv.comp 0 hq2
  have hg0 : g 0 = 1 := by simp [g, q]
  have hgrad_g : ∇ g 0 = (2 : ℝ) • x := by
    have hgd : HasFDerivAt g ((2 : ℝ) • innerSL ℝ x) 0 := by
      have hq0_ne : q 0 ≠ 0 := by rw [hq0]; exact one_ne_zero
      have hinv := (hasDerivAt_inv hq0_ne).comp_hasFDerivAt 0
        (hasFDerivAt_realBallMobiusDenom_zero x)
      refine hinv.congr_fderiv ?_
      ext v
      simp [hq0]
    rw [gradient, hgd.fderiv, map_smul, toDual_symm_innerSL]
  have hh2 : ContDiffAt ℝ 2 h 0 := by
    unfold h
    exact (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))).add
      (contDiffAt_id.norm_sq ℝ)
  have hN2 : ContDiffAt ℝ 2 N 0 :=
    (hh2.smul contDiffAt_const).sub (contDiffAt_const.smul contDiffAt_id)
  have hN0 : N 0 = x := by simp [N, h]
  have hfderiv_N_all : ∀ y : E, fderiv ℝ N y =
      ((2 : ℝ) • innerSL ℝ y - (2 : ℝ) • innerSL ℝ x).smulRight x -
        (1 - ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E := fun y ↦ by
    have hsc : HasFDerivAt h ((2 : ℝ) • innerSL ℝ y - (2 : ℝ) • innerSL ℝ x) y := by
      have h1x : HasFDerivAt (fun z : E ↦ 1 - 2 * ⟪x, z⟫ + 1 * ‖z‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ y - (2 : ℝ) • innerSL ℝ x) y := by
        simpa using hasFDerivAt_quad_form x 1 y
      exact h1x.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp [h])
    exact ((hsc.smul_const x).sub
      ((hasFDerivAt_id y).const_smul (1 - ‖x‖ ^ 2))).fderiv
  have hfderiv_N : fderiv ℝ N 0 =
      (-((2 : ℝ) • innerSL ℝ x)).smulRight x - (1 - ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E := by
    rw [hfderiv_N_all 0]
    ext v
    simp
  have hΔN : Δ N 0 = (2 * n) • x := by
    let B : E →L[ℝ] E →L[ℝ] E :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).flip x).comp
        ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
    let C : E →L[ℝ] E :=
      (-((2 : ℝ) • innerSL ℝ x)).smulRight x - (1 - ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E
    have hfd_N : fderiv ℝ N = fun y : E ↦ B y + C := by
      ext y v
      rw [hfderiv_N_all y]
      simp only [B, C, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRightL_apply_apply,
        ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply]
      module
    have hf2_N : fderiv ℝ (fderiv ℝ N) 0 = B := by
      rw [hfd_N]
      exact (B.hasFDerivAt.add_const C).fderiv
    rw [TauCeti.laplacian_eq_traceL, hf2_N, ContinuousLinearMap.traceL_apply]
    have hterm : ∀ i, B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) = (2 : ℝ) • x := by
      intro i
      simp [B, innerSL_apply_apply, (stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_comm n 2]
  rw [hφ_eq, hg2.laplacian_fun_smul hN2, hg0, hΔN, hfderiv_N, hgrad_g, hΔg, hN0]
  simp only [one_smul, sub_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  module

/-- **Second-order origin Laplacian identity**: on a finite-dimensional real inner product space
$E$, for every $x \in E$ and every map $u : E \to F$ that is $C^2$ at $x$,
$\Delta(u \circ \varphi_x)(0) = (1 - \|x\|^2)^2 \bullet (\Delta u)(x) +
2(\dim_{\mathbb{R}} E - 2)(1 - \|x\|^2) \bullet Du(x)(x)$. -/
theorem laplacian_comp_realBallMobius_zero {x : E} {u : E → F} (hu : ContDiffAt ℝ 2 u x) :
    Δ (u ∘ realBallMobius x) 0 =
      (1 - ‖x‖ ^ 2) ^ 2 • Δ u x +
        (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) • fderiv ℝ u x x := by
  set φ := realBallMobius x
  have hφ0 : φ 0 = x := realBallMobius_zero_right x
  have hφ2 : ContDiffAt ℝ 2 φ 0 := contDiffAt_realBallMobius_zero_any x
  have huφ0 : ContDiffAt ℝ 2 u (φ 0) := hφ0.symm ▸ hu
  have hg2 : ContDiffAt ℝ 2 (u ∘ φ) 0 := huφ0.comp 0 hφ2
  have hg' : DifferentiableAt ℝ (fderiv ℝ (u ∘ φ)) 0 :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) (φ 0) :=
    (huφ0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφd : DifferentiableAt ℝ φ 0 := hφ2.differentiableAt (by norm_num)
  set b := stdOrthonormalBasis ℝ E
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hg']
  have hterm : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ (u ∘ φ) y (b i)) 0 (b i) =
      iteratedFDeriv ℝ 2 u x ![fderiv ℝ φ 0 (b i), fderiv ℝ φ 0 (b i)] +
        fderiv ℝ u x (iteratedFDeriv ℝ 2 φ 0 ![b i, b i]) := by
    intro i
    have hfd : (fun y ↦ fderiv ℝ (u ∘ φ) y (b i)) =ᶠ[𝓝 0]
        fun y ↦ fderiv ℝ u (φ y) (fderiv ℝ φ y (b i)) := by
      filter_upwards [(hφ2.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num),
        hφ2.continuousAt.eventually (huφ0.eventually (by simp))] with y hφy huy
      rw [fderiv_comp y (huy.differentiableAt (by norm_num)) hφy, ContinuousLinearMap.comp_apply]
    rw [hfd.fderiv_eq]
    have hd1 : DifferentiableAt ℝ ((fderiv ℝ u) ∘ φ) 0 := hu'.comp 0 hφd
    have hd2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (b i)) 0 :=
      hφ'.clm_apply (differentiableAt_const (b i))
    rw [show (fun y ↦ fderiv ℝ u (φ y) (fderiv ℝ φ y (b i))) =
      fun y ↦ ((fderiv ℝ u ∘ φ) y) (fderiv ℝ φ y (b i)) from rfl,
      fderiv_clm_apply hd1 hd2, fderiv_comp 0 hu' hφd,
      fderiv_clm_apply hφ' (differentiableAt_const (b i))]
    simp [iteratedFDeriv_two_apply, hφ0, add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← map_sum]
  have hsum2 : ∑ i, iteratedFDeriv ℝ 2 φ 0 ![b i, b i] = Δ φ 0 := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis φ b) 0]
  rw [hsum2, laplacian_realBallMobius_zero x, map_smul]
  congr 1
  have hd0 : ∀ i, fderiv ℝ φ 0 (b i) = (-(1 - ‖x‖ ^ 2)) • b i := by
    intro i
    simp [φ, fderiv_realBallMobius_zero]
  simp_rw [hd0]
  have hbilin : ∀ i,
      iteratedFDeriv ℝ 2 u x ![(-(1 - ‖x‖ ^ 2)) • b i, (-(1 - ‖x‖ ^ 2)) • b i] =
        (1 - ‖x‖ ^ 2) ^ 2 • iteratedFDeriv ℝ 2 u x ![b i, b i] := by
    intro i
    let M := iteratedFDeriv ℝ 2 u x
    let w : Fin 2 → E := ![b i, b i]
    have hsmul : ![(-(1 - ‖x‖ ^ 2)) • b i, (-(1 - ‖x‖ ^ 2)) • b i] =
        fun j ↦ (-(1 - ‖x‖ ^ 2)) • w j := by
      ext j; fin_cases j <;> rfl
    rw [hsmul]
    change M (fun j ↦ (-(1 - ‖x‖ ^ 2)) • w j) = _
    rw [M.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    ring
  simp_rw [hbilin, ← Finset.smul_sum,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]

end OriginLaplacian

end OriginCalculus

end InnerProductSpace
