module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Planar Radon Transform, Abel Projection, and Fourier Projection-Slice Duality

This module formalizes the planar Radon transform, the Abel--Radon radial projection, the 1D cosine
and sine Fourier transforms, the cylindrical strip projection and directional backprojection
operators, their linearity, antipodal symmetry, radial invariance, and parity properties, and the
1D/2D Fourier projection-slice theorem on separable boxes and tensor products.

## Main declarations

- `MeasureTheory.planarUnitNormal`, `MeasureTheory.planarUnitTangent`,
  `MeasureTheory.planarRadonLinePoint`, `MeasureTheory.planarRadonTransform`,
  `MeasureTheory.truncatedPlanarRadonTransform`: planar frame and full/truncated planar Radon
  transforms
- `MeasureTheory.abelRadonProjection`, `MeasureTheory.truncatedAbelRadonProjection`,
  `MeasureTheory.cosineFourierTransform1D`, `MeasureTheory.truncatedCosineFourierTransform1D`,
  `MeasureTheory.sineFourierTransform1D`: Abel--Radon projections and 1D trigonometric Fourier
  transforms
- `MeasureTheory.cylindricalProjection`, `MeasureTheory.truncatedCylindricalProjection`,
  `MeasureTheory.planarBackprojection`: vertical strip projections and directional planar
  backprojection operator
- `MeasureTheory.planarRadonTransform_add_pi_neg`,
  `MeasureTheory.truncatedPlanarRadonTransform_add_pi_neg`,
  `MeasureTheory.planarRadonTransform_radial_eq_abelRadonProjection`,
  `MeasureTheory.fourier_projection_slice_box`, `MeasureTheory.fourier_projection_slice_full`,
  `MeasureTheory.fourier_projection_slice_tensor`,
  `MeasureTheory.fourier_projection_slice_full_tensor`: antipodal symmetry, radial Abel reduction,
  and 1D/2D cosine Fourier projection-slice duality

## References

* Rahul Bhardwaj, *Tensor tomography for a set of generalized V-line transforms in
  $\mathbb{R}^2$*, arXiv:2502.05128 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PlanarRadonDefs

namespace MeasureTheory

/-- The planar unit normal vector $\omega(\theta) = (\cos\theta, \sin\theta)$ at angle $\theta$. -/
noncomputable def planarUnitNormal (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Function-level unfolding of `MeasureTheory.planarUnitNormal`. -/
lemma planarUnitNormal_def : planarUnitNormal = fun θ : ℝ ↦ (Real.cos θ, Real.sin θ) := rfl

/-- Equation lemma for `MeasureTheory.planarUnitNormal`. -/
lemma planarUnitNormal_eq (θ : ℝ) : planarUnitNormal θ = (Real.cos θ, Real.sin θ) := rfl

/-- First coordinate $\cos\theta$ of `MeasureTheory.planarUnitNormal`. -/
@[simp, grind =] theorem planarUnitNormal_fst (θ : ℝ) : (planarUnitNormal θ).1 = Real.cos θ := rfl

/-- Second coordinate $\sin\theta$ of `MeasureTheory.planarUnitNormal`. -/
@[simp, grind =] theorem planarUnitNormal_snd (θ : ℝ) : (planarUnitNormal θ).2 = Real.sin θ := rfl

/-- Coordinate sum of squares $\omega_1(\theta)^2 + \omega_2(\theta)^2 = 1$. -/
lemma planarUnitNormal_norm_sq (θ : ℝ) :
    (planarUnitNormal θ).1 ^ 2 + (planarUnitNormal θ).2 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ

/-- Squared $\ell^2$-norm of `planarUnitNormal` in $\ell^2(\mathbb{R} \times \mathbb{R})$. -/
lemma norm_sq_toLp_planarUnitNormal (θ : ℝ) : ‖WithLp.toLp 2 (planarUnitNormal θ)‖ ^ 2 = 1 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  exact planarUnitNormal_norm_sq θ

/-- Unit $\ell^2$-norm of `planarUnitNormal` in $\ell^2(\mathbb{R} \times \mathbb{R})$. -/
lemma norm_toLp_planarUnitNormal (θ : ℝ) : ‖WithLp.toLp 2 (planarUnitNormal θ)‖ = 1 := by
  have h := norm_sq_toLp_planarUnitNormal θ
  nlinarith [norm_nonneg (WithLp.toLp 2 (planarUnitNormal θ))]

/-- The planar unit tangent vector $\omega^\perp(\theta) = (-\sin\theta, \cos\theta)$. -/
noncomputable def planarUnitTangent (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

/-- Function-level unfolding of `MeasureTheory.planarUnitTangent`. -/
lemma planarUnitTangent_def : planarUnitTangent = fun θ : ℝ ↦ (-Real.sin θ, Real.cos θ) := rfl

/-- Equation lemma for `MeasureTheory.planarUnitTangent`. -/
lemma planarUnitTangent_eq (θ : ℝ) : planarUnitTangent θ = (-Real.sin θ, Real.cos θ) := rfl

/-- First coordinate $-\sin\theta$ of `MeasureTheory.planarUnitTangent`. -/
@[simp, grind =] theorem planarUnitTangent_fst (θ : ℝ) :
    (planarUnitTangent θ).1 = -Real.sin θ := rfl

/-- Second coordinate $\cos\theta$ of `MeasureTheory.planarUnitTangent`. -/
@[simp, grind =] theorem planarUnitTangent_snd (θ : ℝ) :
    (planarUnitTangent θ).2 = Real.cos θ := rfl

/-- Coordinate sum of squares $\omega_1^\perp(\theta)^2 + \omega_2^\perp(\theta)^2 = 1$. -/
lemma planarUnitTangent_norm_sq (θ : ℝ) :
    (planarUnitTangent θ).1 ^ 2 + (planarUnitTangent θ).2 ^ 2 = 1 := by
  simp only [planarUnitTangent_fst, planarUnitTangent_snd, neg_sq]
  exact Real.sin_sq_add_cos_sq θ

/-- Squared $\ell^2$-norm of `planarUnitTangent` in $\ell^2(\mathbb{R} \times \mathbb{R})$. -/
lemma norm_sq_toLp_planarUnitTangent (θ : ℝ) : ‖WithLp.toLp 2 (planarUnitTangent θ)‖ ^ 2 = 1 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  exact planarUnitTangent_norm_sq θ

/-- Unit $\ell^2$-norm of `planarUnitTangent` in $\ell^2(\mathbb{R} \times \mathbb{R})$. -/
lemma norm_toLp_planarUnitTangent (θ : ℝ) : ‖WithLp.toLp 2 (planarUnitTangent θ)‖ = 1 := by
  have h := norm_sq_toLp_planarUnitTangent θ
  nlinarith [norm_nonneg (WithLp.toLp 2 (planarUnitTangent θ))]

/-- Coordinate dot-product orthogonality of `planarUnitNormal` and `planarUnitTangent`. -/
lemma planarUnitNormal_dot_planarUnitTangent (θ : ℝ) :
    (planarUnitNormal θ).1 * (planarUnitTangent θ).1 +
      (planarUnitNormal θ).2 * (planarUnitTangent θ).2 = 0 := by
  simp only [planarUnitNormal_fst, planarUnitNormal_snd, planarUnitTangent_fst,
    planarUnitTangent_snd]
  ring

/-- Euclidean $\ell^2$-orthogonality of `planarUnitNormal` and `planarUnitTangent`. -/
lemma inner_toLp_planarUnitNormal_planarUnitTangent (θ : ℝ) :
    inner ℝ (WithLp.toLp 2 (planarUnitNormal θ)) (WithLp.toLp 2 (planarUnitTangent θ)) = 0 := by
  rw [WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm (planarUnitTangent θ).1, mul_comm (planarUnitTangent θ).2]
  exact planarUnitNormal_dot_planarUnitTangent θ

/-- The Radon line point $\gamma_{\theta, p}(s) = (p\cos\theta - s\sin\theta, p\sin\theta +
s\cos\theta)$. -/
noncomputable def planarRadonLinePoint (θ p s : ℝ) : ℝ × ℝ :=
  (p * Real.cos θ - s * Real.sin θ, p * Real.sin θ + s * Real.cos θ)

/-- Function-level unfolding of `MeasureTheory.planarRadonLinePoint`. -/
lemma planarRadonLinePoint_def (θ p : ℝ) : planarRadonLinePoint θ p =
      fun s ↦ (p * Real.cos θ - s * Real.sin θ, p * Real.sin θ + s * Real.cos θ) := rfl

/-- Equation lemma for `MeasureTheory.planarRadonLinePoint`. -/
lemma planarRadonLinePoint_eq (θ p s : ℝ) : planarRadonLinePoint θ p s =
      (p * Real.cos θ - s * Real.sin θ, p * Real.sin θ + s * Real.cos θ) := rfl

/-- First coordinate $p\cos\theta - s\sin\theta$ of `MeasureTheory.planarRadonLinePoint`. -/
@[simp, grind =] theorem planarRadonLinePoint_fst (θ p s : ℝ) :
    (planarRadonLinePoint θ p s).1 = p * Real.cos θ - s * Real.sin θ := rfl

/-- Second coordinate $p\sin\theta + s\cos\theta$ of `MeasureTheory.planarRadonLinePoint`. -/
@[simp, grind =] theorem planarRadonLinePoint_snd (θ p s : ℝ) :
    (planarRadonLinePoint θ p s).2 = p * Real.sin θ + s * Real.cos θ := rfl

/-- Vector decomposition $\gamma_{\theta, p}(s) = p\,\omega(\theta) + s\,\omega^\perp(\theta)$. -/
theorem planarRadonLinePoint_eq_smul_add_smul (θ p s : ℝ) :
    planarRadonLinePoint θ p s = p • planarUnitNormal θ + s • planarUnitTangent θ := by
  ext <;> simp [planarRadonLinePoint, planarUnitNormal, planarUnitTangent, sub_eq_add_neg]

/-- At angle $\theta = 0$, `planarRadonLinePoint` reduces to $(p, s)$. -/
@[simp, grind =] theorem planarRadonLinePoint_zero (p s : ℝ) :
    planarRadonLinePoint 0 p s = (p, s) := by ext <;> simp [planarRadonLinePoint]

/-- Antipodal shift identity $\gamma_{\theta + \pi, -p}(s) = \gamma_{\theta, p}(-s)$. -/
lemma planarRadonLinePoint_add_pi_neg (θ p s : ℝ) :
    planarRadonLinePoint (θ + Real.pi) (-p) s = planarRadonLinePoint θ p (-s) := by
  ext <;> simp only [planarRadonLinePoint_fst, planarRadonLinePoint_snd, Real.cos_add_pi,
    Real.sin_add_pi, mul_neg, neg_mul, neg_neg]

/-- Orthogonal sum-of-squares decomposition along a Radon line. -/
@[simp, grind =] theorem planarRadonLinePoint_norm_sq (θ p s : ℝ) :
    (p * Real.cos θ - s * Real.sin θ) ^ 2 + (p * Real.sin θ + s * Real.cos θ) ^ 2 =
      p ^ 2 + s ^ 2 := by linear_combination (p ^ 2 + s ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Squared $\ell^2$-norm $\lVert \gamma_{\theta, p}(s) \rVert_2^2 = p^2 + s^2$. -/
lemma norm_sq_toLp_planarRadonLinePoint (θ p s : ℝ) :
    ‖WithLp.toLp 2 (planarRadonLinePoint θ p s)‖ ^ 2 = p ^ 2 + s ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
    planarRadonLinePoint_fst, planarRadonLinePoint_snd]
  exact planarRadonLinePoint_norm_sq θ p s

/-- The planar Radon transform $\mathcal{R}f(\theta, p) = \int_{\mathbb{R}} f(\gamma_{\theta,
p}(s))\,ds$. -/
noncomputable def planarRadonTransform (f : ℝ × ℝ → ℝ) (θ p : ℝ) : ℝ :=
  ∫ s : ℝ, f (planarRadonLinePoint θ p s)

/-- Function-level unfolding of `MeasureTheory.planarRadonTransform`. -/
lemma planarRadonTransform_def (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    planarRadonTransform f θ = fun p ↦ ∫ s : ℝ, f (planarRadonLinePoint θ p s) := rfl

/-- Pointwise evaluation of `MeasureTheory.planarRadonTransform`. -/
@[simp low, grind =] theorem planarRadonTransform_apply (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    planarRadonTransform f θ p = ∫ s : ℝ, f (planarRadonLinePoint θ p s) := rfl

/-- Explicit coordinate integral formula for `MeasureTheory.planarRadonTransform`. -/
lemma planarRadonTransform_eq_integral_coord (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    planarRadonTransform f θ p =
      ∫ s : ℝ, f (p * Real.cos θ - s * Real.sin θ, p * Real.sin θ + s * Real.cos θ) := rfl

/-- The truncated planar Radon transform $(\mathcal{R}_R f)(\theta, p)$ on $[-R, R]$. -/
noncomputable def truncatedPlanarRadonTransform (R : ℝ) (f : ℝ × ℝ → ℝ) (θ p : ℝ) : ℝ :=
  ∫ s in -R..R, f (planarRadonLinePoint θ p s)

/-- Function-level unfolding of `MeasureTheory.truncatedPlanarRadonTransform`. -/
lemma truncatedPlanarRadonTransform_def (R : ℝ) (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    truncatedPlanarRadonTransform R f θ =
      fun p ↦ ∫ s in -R..R, f (planarRadonLinePoint θ p s) := rfl

/-- Pointwise evaluation of `MeasureTheory.truncatedPlanarRadonTransform`. -/
@[simp low, grind =] theorem truncatedPlanarRadonTransform_apply (R : ℝ) (f : ℝ × ℝ → ℝ)
    (θ p : ℝ) :
    truncatedPlanarRadonTransform R f θ p = ∫ s in -R..R, f (planarRadonLinePoint θ p s) := rfl

/-- Explicit coordinate integral formula for `MeasureTheory.truncatedPlanarRadonTransform`. -/
lemma truncatedPlanarRadonTransform_eq_integral_coord (R : ℝ) (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    truncatedPlanarRadonTransform R f θ p =
      ∫ s in -R..R, f (p * Real.cos θ - s * Real.sin θ, p * Real.sin θ + s * Real.cos θ) := rfl

/-- The Abel--Radon radial projection $\mathcal{A}g(p) = \int_{\mathbb{R}} g(p^2 + s^2)\,ds$. -/
noncomputable def abelRadonProjection (g : ℝ → ℝ) (p : ℝ) : ℝ := ∫ s : ℝ, g (p ^ 2 + s ^ 2)

/-- Function-level unfolding of `MeasureTheory.abelRadonProjection`. -/
lemma abelRadonProjection_def (g : ℝ → ℝ) :
    abelRadonProjection g = fun p ↦ ∫ s : ℝ, g (p ^ 2 + s ^ 2) := rfl

/-- Pointwise evaluation of `MeasureTheory.abelRadonProjection`. -/
@[simp low, grind =] theorem abelRadonProjection_apply (g : ℝ → ℝ) (p : ℝ) :
    abelRadonProjection g p = ∫ s : ℝ, g (p ^ 2 + s ^ 2) := rfl

/-- The truncated Abel--Radon radial projection $\int_{-R}^R g(p^2 + s^2)\,ds$ on $[-R, R]$. -/
noncomputable def truncatedAbelRadonProjection (R : ℝ) (g : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ s in -R..R, g (p ^ 2 + s ^ 2)

/-- Function-level unfolding of `MeasureTheory.truncatedAbelRadonProjection`. -/
lemma truncatedAbelRadonProjection_def (R : ℝ) (g : ℝ → ℝ) :
    truncatedAbelRadonProjection R g = fun p ↦ ∫ s in -R..R, g (p ^ 2 + s ^ 2) := rfl

/-- Pointwise evaluation of `MeasureTheory.truncatedAbelRadonProjection`. -/
@[simp low, grind =] theorem truncatedAbelRadonProjection_apply (R : ℝ) (g : ℝ → ℝ) (p : ℝ) :
    truncatedAbelRadonProjection R g p = ∫ s in -R..R, g (p ^ 2 + s ^ 2) := rfl

/-- The 1D cosine Fourier transform $\int_{\mathbb{R}} h(p)\cos(\xi p)\,dp$. -/
noncomputable def cosineFourierTransform1D (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ p : ℝ, h p * Real.cos (ξ * p)

/-- Function-level unfolding of `MeasureTheory.cosineFourierTransform1D`. -/
lemma cosineFourierTransform1D_def (h : ℝ → ℝ) :
    cosineFourierTransform1D h = fun ξ ↦ ∫ p : ℝ, h p * Real.cos (ξ * p) := rfl

/-- Pointwise evaluation of `MeasureTheory.cosineFourierTransform1D`. -/
@[simp low, grind =] theorem cosineFourierTransform1D_apply (h : ℝ → ℝ) (ξ : ℝ) :
    cosineFourierTransform1D h ξ = ∫ p : ℝ, h p * Real.cos (ξ * p) := rfl

/-- The truncated 1D cosine Fourier transform $\int_{-R}^R h(p)\cos(\xi p)\,dp$ on $[-R, R]$. -/
noncomputable def truncatedCosineFourierTransform1D (R : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ p in -R..R, h p * Real.cos (ξ * p)

/-- Function-level unfolding of `MeasureTheory.truncatedCosineFourierTransform1D`. -/
lemma truncatedCosineFourierTransform1D_def (R : ℝ) (h : ℝ → ℝ) :
    truncatedCosineFourierTransform1D R h = fun ξ ↦ ∫ p in -R..R, h p * Real.cos (ξ * p) := rfl

/-- Pointwise evaluation of `MeasureTheory.truncatedCosineFourierTransform1D`. -/
@[simp low, grind =] theorem truncatedCosineFourierTransform1D_apply (R : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    truncatedCosineFourierTransform1D R h ξ = ∫ p in -R..R, h p * Real.cos (ξ * p) := rfl

/-- The 1D sine Fourier transform $\int_{\mathbb{R}} h(p)\sin(\xi p)\,dp$. -/
noncomputable def sineFourierTransform1D (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ p : ℝ, h p * Real.sin (ξ * p)

/-- Function-level unfolding of `MeasureTheory.sineFourierTransform1D`. -/
lemma sineFourierTransform1D_def (h : ℝ → ℝ) :
    sineFourierTransform1D h = fun ξ ↦ ∫ p : ℝ, h p * Real.sin (ξ * p) := rfl

/-- Pointwise evaluation of `MeasureTheory.sineFourierTransform1D`. -/
@[simp low, grind =] theorem sineFourierTransform1D_apply (h : ℝ → ℝ) (ξ : ℝ) :
    sineFourierTransform1D h ξ = ∫ p : ℝ, h p * Real.sin (ξ * p) := rfl

/-- The vertical strip (cylindrical) projection $(\Pi_1 f)(x) = \int_{\mathbb{R}} f(x, y)\,dy$. -/
noncomputable def cylindricalProjection (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ y : ℝ, f (x, y)

/-- Function-level unfolding of `MeasureTheory.cylindricalProjection`. -/
lemma cylindricalProjection_def (f : ℝ × ℝ → ℝ) :
    cylindricalProjection f = fun x ↦ ∫ y : ℝ, f (x, y) := rfl

/-- Pointwise evaluation of `MeasureTheory.cylindricalProjection`. -/
@[simp low, grind =] theorem cylindricalProjection_apply (f : ℝ × ℝ → ℝ) (x : ℝ) :
    cylindricalProjection f x = ∫ y : ℝ, f (x, y) := rfl

/-- The truncated vertical strip projection $(\mathcal{R}_0 u)(p) = \int_{-R}^R u(p, s)\,ds$. -/
noncomputable def truncatedCylindricalProjection (R : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ s in -R..R, u (p, s)

/-- Function-level unfolding of `MeasureTheory.truncatedCylindricalProjection`. -/
lemma truncatedCylindricalProjection_def (R : ℝ) (u : ℝ × ℝ → ℝ) :
    truncatedCylindricalProjection R u = fun p ↦ ∫ s in -R..R, u (p, s) := rfl

/-- Pointwise evaluation of `MeasureTheory.truncatedCylindricalProjection`. -/
@[simp low, grind =] theorem truncatedCylindricalProjection_apply (R : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ) :
    truncatedCylindricalProjection R u p = ∫ s in -R..R, u (p, s) := rfl

/-- The directional planar backprojection $(\mathcal{R}_\theta^* \psi)(x, y) =
\psi(x\cos\theta + y\sin\theta)$. -/
noncomputable def planarBackprojection (θ : ℝ) (ψ : ℝ → ℝ) (xy : ℝ × ℝ) : ℝ :=
  ψ (xy.1 * Real.cos θ + xy.2 * Real.sin θ)

/-- Function-level unfolding of `MeasureTheory.planarBackprojection`. -/
lemma planarBackprojection_def (θ : ℝ) (ψ : ℝ → ℝ) :
    planarBackprojection θ ψ = fun xy : ℝ × ℝ ↦ ψ (xy.1 * Real.cos θ + xy.2 * Real.sin θ) := rfl

/-- Pointwise evaluation of `MeasureTheory.planarBackprojection` on an ordered pair. -/
@[simp, grind =] theorem planarBackprojection_apply (θ : ℝ) (ψ : ℝ → ℝ) (x y : ℝ) :
    planarBackprojection θ ψ (x, y) = ψ (x * Real.cos θ + y * Real.sin θ) := rfl

/-- At angle $\theta = 0$, `planarBackprojection` reduces to $(\mathcal{R}_0^* \psi)(x, y) =
\psi(x)$. -/
@[simp, grind =] theorem planarBackprojection_zero_angle (ψ : ℝ → ℝ) (xy : ℝ × ℝ) :
    planarBackprojection 0 ψ xy = ψ xy.1 := by simp [planarBackprojection]

/-- Along $\gamma_{\theta, p}(s)$, `planarBackprojection` equals $\psi(p)$. -/
@[simp, grind =] theorem planarBackprojection_planarRadonLinePoint (θ : ℝ) (ψ : ℝ → ℝ) (p s : ℝ) :
    planarBackprojection θ ψ (planarRadonLinePoint θ p s) = ψ p := by
  simp only [planarRadonLinePoint, planarBackprojection_apply]
  congr 1
  linear_combination p * Real.cos_sq_add_sin_sq θ

end MeasureTheory

end PlanarRadonDefs

section RadonLinearity

namespace MeasureTheory

/-- `planarRadonTransform` maps the zero function to $0$. -/
@[simp, grind =] theorem planarRadonTransform_zero (θ p : ℝ) :
    planarRadonTransform (fun _ ↦ 0) θ p = 0 := MeasureTheory.integral_zero ℝ ℝ

/-- Line integrability is preserved under scalar multiplication. -/
theorem integrable_planarRadonLinePoint_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (θ p : ℝ)
    (hf : Integrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s))) :
    Integrable (fun s : ℝ ↦ c * f (planarRadonLinePoint θ p s)) := hf.const_mul c

/-- Scalar homogeneity of `planarRadonTransform`. -/
theorem planarRadonTransform_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    planarRadonTransform (fun xy ↦ c * f xy) θ p = c * planarRadonTransform f θ p :=
  MeasureTheory.integral_const_mul c _

/-- Line integrability is preserved under negation. -/
theorem integrable_planarRadonLinePoint_neg {f : ℝ × ℝ → ℝ} (θ p : ℝ)
    (hf : Integrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s))) :
    Integrable (fun s : ℝ ↦ -f (planarRadonLinePoint θ p s)) := hf.neg

/-- Compatibility of `planarRadonTransform` with negation. -/
@[simp] theorem planarRadonTransform_neg (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    planarRadonTransform (fun xy ↦ -f xy) θ p = -planarRadonTransform f θ p :=
  MeasureTheory.integral_neg _

/-- Additivity of `planarRadonTransform` for line-integrable functions. -/
theorem planarRadonTransform_add {f₁ f₂ : ℝ × ℝ → ℝ} (θ p : ℝ)
    (hf₁ : Integrable (fun s : ℝ ↦ f₁ (planarRadonLinePoint θ p s)))
    (hf₂ : Integrable (fun s : ℝ ↦ f₂ (planarRadonLinePoint θ p s))) :
    planarRadonTransform (fun xy ↦ f₁ xy + f₂ xy) θ p =
      planarRadonTransform f₁ θ p + planarRadonTransform f₂ θ p :=
  MeasureTheory.integral_add hf₁ hf₂

/-- Subtraction preservation of `planarRadonTransform` for line-integrable functions. -/
theorem planarRadonTransform_sub {f₁ f₂ : ℝ × ℝ → ℝ} (θ p : ℝ)
    (hf₁ : Integrable (fun s : ℝ ↦ f₁ (planarRadonLinePoint θ p s)))
    (hf₂ : Integrable (fun s : ℝ ↦ f₂ (planarRadonLinePoint θ p s))) :
    planarRadonTransform (fun xy ↦ f₁ xy - f₂ xy) θ p =
      planarRadonTransform f₁ θ p - planarRadonTransform f₂ θ p :=
  MeasureTheory.integral_sub hf₁ hf₂

/-- `truncatedPlanarRadonTransform` maps the zero function to $0$. -/
@[simp, grind =] theorem truncatedPlanarRadonTransform_zero (R θ p : ℝ) :
    truncatedPlanarRadonTransform R (fun _ ↦ 0) θ p = 0 := intervalIntegral.integral_zero

/-- Interval integrability along a Radon line is preserved under scalar multiplication. -/
theorem intervalIntegrable_planarRadonLinePoint_const_mul (R c : ℝ) {f : ℝ × ℝ → ℝ} (θ p : ℝ)
    (hf : IntervalIntegrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume (-R) R) :
    IntervalIntegrable (fun s : ℝ ↦ c * f (planarRadonLinePoint θ p s)) volume (-R) R :=
  hf.const_mul c

/-- Scalar homogeneity of `truncatedPlanarRadonTransform`. -/
theorem truncatedPlanarRadonTransform_const_mul (R c : ℝ) (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    truncatedPlanarRadonTransform R (fun xy ↦ c * f xy) θ p =
      c * truncatedPlanarRadonTransform R f θ p := intervalIntegral.integral_const_mul c _

/-- Interval integrability along a Radon line is preserved under negation. -/
theorem intervalIntegrable_planarRadonLinePoint_neg (R : ℝ) {f : ℝ × ℝ → ℝ} (θ p : ℝ)
    (hf : IntervalIntegrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume (-R) R) :
    IntervalIntegrable (fun s : ℝ ↦ -f (planarRadonLinePoint θ p s)) volume (-R) R := hf.neg

/-- Compatibility of `truncatedPlanarRadonTransform` with negation. -/
@[simp] theorem truncatedPlanarRadonTransform_neg (R : ℝ) (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    truncatedPlanarRadonTransform R (fun xy ↦ -f xy) θ p =
      -truncatedPlanarRadonTransform R f θ p := intervalIntegral.integral_neg

/-- Additivity of `truncatedPlanarRadonTransform` on $[-R, R]$. -/
theorem truncatedPlanarRadonTransform_add (R : ℝ) {f₁ f₂ : ℝ × ℝ → ℝ} (θ p : ℝ)
    (hf₁ : IntervalIntegrable (fun s : ℝ ↦ f₁ (planarRadonLinePoint θ p s)) volume (-R) R)
    (hf₂ : IntervalIntegrable (fun s : ℝ ↦ f₂ (planarRadonLinePoint θ p s)) volume (-R) R) :
    truncatedPlanarRadonTransform R (fun xy ↦ f₁ xy + f₂ xy) θ p =
      truncatedPlanarRadonTransform R f₁ θ p + truncatedPlanarRadonTransform R f₂ θ p :=
  intervalIntegral.integral_add hf₁ hf₂

/-- Subtraction preservation of `truncatedPlanarRadonTransform` on $[-R, R]$. -/
theorem truncatedPlanarRadonTransform_sub (R : ℝ) {f₁ f₂ : ℝ × ℝ → ℝ} (θ p : ℝ)
    (hf₁ : IntervalIntegrable (fun s : ℝ ↦ f₁ (planarRadonLinePoint θ p s)) volume (-R) R)
    (hf₂ : IntervalIntegrable (fun s : ℝ ↦ f₂ (planarRadonLinePoint θ p s)) volume (-R) R) :
    truncatedPlanarRadonTransform R (fun xy ↦ f₁ xy - f₂ xy) θ p =
      truncatedPlanarRadonTransform R f₁ θ p - truncatedPlanarRadonTransform R f₂ θ p :=
  intervalIntegral.integral_sub hf₁ hf₂

/-- `abelRadonProjection` maps the zero profile to $0$. -/
@[simp, grind =] theorem abelRadonProjection_zero (p : ℝ) : abelRadonProjection (fun _ ↦ 0) p = 0 :=
  MeasureTheory.integral_zero ℝ ℝ

/-- Integrability of the Abel--Radon radial slice is preserved under scalar multiplication. -/
theorem integrable_abelRadonProjection_const_mul (c : ℝ) {g : ℝ → ℝ} (p : ℝ)
    (hg : Integrable (fun s : ℝ ↦ g (p ^ 2 + s ^ 2))) :
    Integrable (fun s : ℝ ↦ c * g (p ^ 2 + s ^ 2)) := hg.const_mul c

/-- Scalar homogeneity of `abelRadonProjection`. -/
theorem abelRadonProjection_const_mul (c : ℝ) (g : ℝ → ℝ) (p : ℝ) :
    abelRadonProjection (fun r ↦ c * g r) p = c * abelRadonProjection g p :=
  MeasureTheory.integral_const_mul c _

/-- Integrability of the Abel--Radon radial slice is preserved under negation. -/
theorem integrable_abelRadonProjection_neg {g : ℝ → ℝ} (p : ℝ)
    (hg : Integrable (fun s : ℝ ↦ g (p ^ 2 + s ^ 2))) :
    Integrable (fun s : ℝ ↦ -g (p ^ 2 + s ^ 2)) := hg.neg

/-- Compatibility of `abelRadonProjection` with negation. -/
@[simp] theorem abelRadonProjection_neg (g : ℝ → ℝ) (p : ℝ) :
    abelRadonProjection (fun r ↦ -g r) p = -abelRadonProjection g p := MeasureTheory.integral_neg _

/-- Additivity of `abelRadonProjection` for integrable radial slices. -/
theorem abelRadonProjection_add {g₁ g₂ : ℝ → ℝ} (p : ℝ)
    (hg₁ : Integrable (fun s : ℝ ↦ g₁ (p ^ 2 + s ^ 2)))
    (hg₂ : Integrable (fun s : ℝ ↦ g₂ (p ^ 2 + s ^ 2))) :
    abelRadonProjection (fun r ↦ g₁ r + g₂ r) p =
      abelRadonProjection g₁ p + abelRadonProjection g₂ p := MeasureTheory.integral_add hg₁ hg₂

/-- Subtraction preservation of `abelRadonProjection` for integrable radial slices. -/
theorem abelRadonProjection_sub {g₁ g₂ : ℝ → ℝ} (p : ℝ)
    (hg₁ : Integrable (fun s : ℝ ↦ g₁ (p ^ 2 + s ^ 2)))
    (hg₂ : Integrable (fun s : ℝ ↦ g₂ (p ^ 2 + s ^ 2))) :
    abelRadonProjection (fun r ↦ g₁ r - g₂ r) p =
      abelRadonProjection g₁ p - abelRadonProjection g₂ p := MeasureTheory.integral_sub hg₁ hg₂

/-- `truncatedAbelRadonProjection` maps the zero profile to $0$. -/
@[simp, grind =] theorem truncatedAbelRadonProjection_zero (R p : ℝ) :
    truncatedAbelRadonProjection R (fun _ ↦ 0) p = 0 := intervalIntegral.integral_zero

/-- Interval integrability of the Abel--Radon radial slice is preserved under scalar
multiplication. -/
theorem intervalIntegrable_truncatedAbelRadonProjection_const_mul (R c : ℝ) {g : ℝ → ℝ}
    (p : ℝ) (hg : IntervalIntegrable (fun s : ℝ ↦ g (p ^ 2 + s ^ 2)) volume (-R) R) :
    IntervalIntegrable (fun s : ℝ ↦ c * g (p ^ 2 + s ^ 2)) volume (-R) R := hg.const_mul c

/-- Scalar homogeneity of `truncatedAbelRadonProjection`. -/
theorem truncatedAbelRadonProjection_const_mul (R c : ℝ) (g : ℝ → ℝ) (p : ℝ) :
    truncatedAbelRadonProjection R (fun r ↦ c * g r) p =
      c * truncatedAbelRadonProjection R g p := intervalIntegral.integral_const_mul c _

/-- Interval integrability of the Abel--Radon radial slice is preserved under negation. -/
theorem intervalIntegrable_truncatedAbelRadonProjection_neg (R : ℝ) {g : ℝ → ℝ} (p : ℝ)
    (hg : IntervalIntegrable (fun s : ℝ ↦ g (p ^ 2 + s ^ 2)) volume (-R) R) :
    IntervalIntegrable (fun s : ℝ ↦ -g (p ^ 2 + s ^ 2)) volume (-R) R := hg.neg

/-- Compatibility of `truncatedAbelRadonProjection` with negation. -/
@[simp] theorem truncatedAbelRadonProjection_neg (R : ℝ) (g : ℝ → ℝ) (p : ℝ) :
    truncatedAbelRadonProjection R (fun r ↦ -g r) p = -truncatedAbelRadonProjection R g p :=
  intervalIntegral.integral_neg

/-- Additivity of `truncatedAbelRadonProjection` on $[-R, R]$. -/
theorem truncatedAbelRadonProjection_add (R : ℝ) {g₁ g₂ : ℝ → ℝ} (p : ℝ)
    (hg₁ : IntervalIntegrable (fun s : ℝ ↦ g₁ (p ^ 2 + s ^ 2)) volume (-R) R)
    (hg₂ : IntervalIntegrable (fun s : ℝ ↦ g₂ (p ^ 2 + s ^ 2)) volume (-R) R) :
    truncatedAbelRadonProjection R (fun r ↦ g₁ r + g₂ r) p =
      truncatedAbelRadonProjection R g₁ p + truncatedAbelRadonProjection R g₂ p :=
  intervalIntegral.integral_add hg₁ hg₂

/-- Subtraction preservation of `truncatedAbelRadonProjection` on $[-R, R]$. -/
theorem truncatedAbelRadonProjection_sub (R : ℝ) {g₁ g₂ : ℝ → ℝ} (p : ℝ)
    (hg₁ : IntervalIntegrable (fun s : ℝ ↦ g₁ (p ^ 2 + s ^ 2)) volume (-R) R)
    (hg₂ : IntervalIntegrable (fun s : ℝ ↦ g₂ (p ^ 2 + s ^ 2)) volume (-R) R) :
    truncatedAbelRadonProjection R (fun r ↦ g₁ r - g₂ r) p =
      truncatedAbelRadonProjection R g₁ p - truncatedAbelRadonProjection R g₂ p :=
  intervalIntegral.integral_sub hg₁ hg₂

/-- `cosineFourierTransform1D` maps the zero function to $0$. -/
@[simp, grind =] theorem cosineFourierTransform1D_zero (ξ : ℝ) :
    cosineFourierTransform1D (fun _ ↦ 0) ξ = 0 := by simp [cosineFourierTransform1D_apply]

/-- Integrability of the cosine-weighted integrand is preserved under scalar multiplication. -/
theorem integrable_cosineFourierTransform1D_const_mul (c : ℝ) {h : ℝ → ℝ} (ξ : ℝ)
    (hh : Integrable (fun p : ℝ ↦ h p * Real.cos (ξ * p))) :
    Integrable (fun p : ℝ ↦ c * h p * Real.cos (ξ * p)) := by
  simp_rw [mul_assoc]
  exact hh.const_mul c

/-- Scalar homogeneity of `cosineFourierTransform1D`. -/
theorem cosineFourierTransform1D_const_mul (c : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    cosineFourierTransform1D (fun p ↦ c * h p) ξ = c * cosineFourierTransform1D h ξ := by
  simp_rw [cosineFourierTransform1D_apply, mul_assoc]
  exact MeasureTheory.integral_const_mul c _

/-- Integrability of the cosine-weighted integrand is preserved under negation. -/
theorem integrable_cosineFourierTransform1D_neg {h : ℝ → ℝ} (ξ : ℝ)
    (hh : Integrable (fun p : ℝ ↦ h p * Real.cos (ξ * p))) :
    Integrable (fun p : ℝ ↦ -h p * Real.cos (ξ * p)) := by
  simp_rw [neg_mul]
  exact hh.neg

/-- Compatibility of `cosineFourierTransform1D` with negation. -/
@[simp] theorem cosineFourierTransform1D_neg (h : ℝ → ℝ) (ξ : ℝ) :
    cosineFourierTransform1D (fun p ↦ -h p) ξ = -cosineFourierTransform1D h ξ := by
  simp_rw [cosineFourierTransform1D_apply, neg_mul]
  exact MeasureTheory.integral_neg _

/-- Additivity of `cosineFourierTransform1D`. -/
theorem cosineFourierTransform1D_add {h₁ h₂ : ℝ → ℝ} (ξ : ℝ)
    (hh₁ : Integrable (fun p : ℝ ↦ h₁ p * Real.cos (ξ * p)))
    (hh₂ : Integrable (fun p : ℝ ↦ h₂ p * Real.cos (ξ * p))) :
    cosineFourierTransform1D (fun p ↦ h₁ p + h₂ p) ξ =
      cosineFourierTransform1D h₁ ξ + cosineFourierTransform1D h₂ ξ := by
  simp_rw [cosineFourierTransform1D_apply, add_mul]
  exact MeasureTheory.integral_add hh₁ hh₂

/-- Subtraction preservation of `cosineFourierTransform1D`. -/
theorem cosineFourierTransform1D_sub {h₁ h₂ : ℝ → ℝ} (ξ : ℝ)
    (hh₁ : Integrable (fun p : ℝ ↦ h₁ p * Real.cos (ξ * p)))
    (hh₂ : Integrable (fun p : ℝ ↦ h₂ p * Real.cos (ξ * p))) :
    cosineFourierTransform1D (fun p ↦ h₁ p - h₂ p) ξ =
      cosineFourierTransform1D h₁ ξ - cosineFourierTransform1D h₂ ξ := by
  simp_rw [cosineFourierTransform1D_apply, sub_mul]
  exact MeasureTheory.integral_sub hh₁ hh₂

/-- `truncatedCosineFourierTransform1D` maps the zero function to $0$. -/
@[simp, grind =] theorem truncatedCosineFourierTransform1D_zero (R ξ : ℝ) :
    truncatedCosineFourierTransform1D R (fun _ ↦ 0) ξ = 0 := by
  simp [truncatedCosineFourierTransform1D_apply]

/-- Interval integrability of the cosine-weighted integrand is preserved under scalar
multiplication. -/
theorem intervalIntegrable_truncatedCosineFourierTransform1D_const_mul (R c : ℝ) {h : ℝ → ℝ}
    (ξ : ℝ) (hh : IntervalIntegrable (fun p : ℝ ↦ h p * Real.cos (ξ * p)) volume (-R) R) :
    IntervalIntegrable (fun p : ℝ ↦ c * h p * Real.cos (ξ * p)) volume (-R) R := by
  simp_rw [mul_assoc]
  exact hh.const_mul c

/-- Scalar homogeneity of `truncatedCosineFourierTransform1D`. -/
theorem truncatedCosineFourierTransform1D_const_mul (R c : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    truncatedCosineFourierTransform1D R (fun p ↦ c * h p) ξ =
      c * truncatedCosineFourierTransform1D R h ξ := by
  simp_rw [truncatedCosineFourierTransform1D_apply, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Interval integrability of the cosine-weighted integrand is preserved under negation. -/
theorem intervalIntegrable_truncatedCosineFourierTransform1D_neg (R : ℝ) {h : ℝ → ℝ} (ξ : ℝ)
    (hh : IntervalIntegrable (fun p : ℝ ↦ h p * Real.cos (ξ * p)) volume (-R) R) :
    IntervalIntegrable (fun p : ℝ ↦ -h p * Real.cos (ξ * p)) volume (-R) R := by
  simp_rw [neg_mul]
  exact hh.neg

/-- Compatibility of `truncatedCosineFourierTransform1D` with negation. -/
@[simp] theorem truncatedCosineFourierTransform1D_neg (R : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    truncatedCosineFourierTransform1D R (fun p ↦ -h p) ξ =
      -truncatedCosineFourierTransform1D R h ξ := by
  simp_rw [truncatedCosineFourierTransform1D_apply, neg_mul]
  exact intervalIntegral.integral_neg

/-- Additivity of `truncatedCosineFourierTransform1D` on $[-R, R]$. -/
theorem truncatedCosineFourierTransform1D_add (R : ℝ) {h₁ h₂ : ℝ → ℝ} (ξ : ℝ)
    (hh₁ : IntervalIntegrable (fun p : ℝ ↦ h₁ p * Real.cos (ξ * p)) volume (-R) R)
    (hh₂ : IntervalIntegrable (fun p : ℝ ↦ h₂ p * Real.cos (ξ * p)) volume (-R) R) :
    truncatedCosineFourierTransform1D R (fun p ↦ h₁ p + h₂ p) ξ =
      truncatedCosineFourierTransform1D R h₁ ξ + truncatedCosineFourierTransform1D R h₂ ξ := by
  simp_rw [truncatedCosineFourierTransform1D_apply, add_mul]
  exact intervalIntegral.integral_add hh₁ hh₂

/-- Subtraction preservation of `truncatedCosineFourierTransform1D` on $[-R, R]$. -/
theorem truncatedCosineFourierTransform1D_sub (R : ℝ) {h₁ h₂ : ℝ → ℝ} (ξ : ℝ)
    (hh₁ : IntervalIntegrable (fun p : ℝ ↦ h₁ p * Real.cos (ξ * p)) volume (-R) R)
    (hh₂ : IntervalIntegrable (fun p : ℝ ↦ h₂ p * Real.cos (ξ * p)) volume (-R) R) :
    truncatedCosineFourierTransform1D R (fun p ↦ h₁ p - h₂ p) ξ =
      truncatedCosineFourierTransform1D R h₁ ξ - truncatedCosineFourierTransform1D R h₂ ξ := by
  simp_rw [truncatedCosineFourierTransform1D_apply, sub_mul]
  exact intervalIntegral.integral_sub hh₁ hh₂

/-- `sineFourierTransform1D` maps the zero function to $0$. -/
@[simp, grind =] theorem sineFourierTransform1D_zero (ξ : ℝ) :
    sineFourierTransform1D (fun _ ↦ 0) ξ = 0 := by simp [sineFourierTransform1D_apply]

/-- Integrability of the sine-weighted integrand is preserved under scalar multiplication. -/
theorem integrable_sineFourierTransform1D_const_mul (c : ℝ) {h : ℝ → ℝ} (ξ : ℝ)
    (hh : Integrable (fun p : ℝ ↦ h p * Real.sin (ξ * p))) :
    Integrable (fun p : ℝ ↦ c * h p * Real.sin (ξ * p)) := by
  simp_rw [mul_assoc]
  exact hh.const_mul c

/-- Scalar homogeneity of `sineFourierTransform1D`. -/
theorem sineFourierTransform1D_const_mul (c : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    sineFourierTransform1D (fun p ↦ c * h p) ξ = c * sineFourierTransform1D h ξ := by
  simp_rw [sineFourierTransform1D_apply, mul_assoc]
  exact MeasureTheory.integral_const_mul c _

/-- Integrability of the sine-weighted integrand is preserved under negation. -/
theorem integrable_sineFourierTransform1D_neg {h : ℝ → ℝ} (ξ : ℝ)
    (hh : Integrable (fun p : ℝ ↦ h p * Real.sin (ξ * p))) :
    Integrable (fun p : ℝ ↦ -h p * Real.sin (ξ * p)) := by
  simp_rw [neg_mul]
  exact hh.neg

/-- Compatibility of `sineFourierTransform1D` with negation. -/
@[simp] theorem sineFourierTransform1D_neg (h : ℝ → ℝ) (ξ : ℝ) :
    sineFourierTransform1D (fun p ↦ -h p) ξ = -sineFourierTransform1D h ξ := by
  simp_rw [sineFourierTransform1D_apply, neg_mul]
  exact MeasureTheory.integral_neg _

/-- Additivity of `sineFourierTransform1D`. -/
theorem sineFourierTransform1D_add {h₁ h₂ : ℝ → ℝ} (ξ : ℝ)
    (hh₁ : Integrable (fun p : ℝ ↦ h₁ p * Real.sin (ξ * p)))
    (hh₂ : Integrable (fun p : ℝ ↦ h₂ p * Real.sin (ξ * p))) :
    sineFourierTransform1D (fun p ↦ h₁ p + h₂ p) ξ =
      sineFourierTransform1D h₁ ξ + sineFourierTransform1D h₂ ξ := by
  simp_rw [sineFourierTransform1D_apply, add_mul]
  exact MeasureTheory.integral_add hh₁ hh₂

/-- Subtraction preservation of `sineFourierTransform1D`. -/
theorem sineFourierTransform1D_sub {h₁ h₂ : ℝ → ℝ} (ξ : ℝ)
    (hh₁ : Integrable (fun p : ℝ ↦ h₁ p * Real.sin (ξ * p)))
    (hh₂ : Integrable (fun p : ℝ ↦ h₂ p * Real.sin (ξ * p))) :
    sineFourierTransform1D (fun p ↦ h₁ p - h₂ p) ξ =
      sineFourierTransform1D h₁ ξ - sineFourierTransform1D h₂ ξ := by
  simp_rw [sineFourierTransform1D_apply, sub_mul]
  exact MeasureTheory.integral_sub hh₁ hh₂

/-- `cylindricalProjection` maps the zero function to $0$. -/
@[simp, grind =] theorem cylindricalProjection_zero (x : ℝ) :
    cylindricalProjection (fun _ ↦ 0) x = 0 := MeasureTheory.integral_zero ℝ ℝ

/-- Integrability of the vertical slice is preserved under scalar multiplication. -/
theorem integrable_cylindricalProjection_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (x : ℝ)
    (hf : Integrable (fun y : ℝ ↦ f (x, y))) :
    Integrable (fun y : ℝ ↦ c * f (x, y)) := hf.const_mul c

/-- Scalar homogeneity of `cylindricalProjection`. -/
theorem cylindricalProjection_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    cylindricalProjection (fun xy ↦ c * f xy) x = c * cylindricalProjection f x :=
  MeasureTheory.integral_const_mul c _

/-- Integrability of the vertical slice is preserved under negation. -/
theorem integrable_cylindricalProjection_neg {f : ℝ × ℝ → ℝ} (x : ℝ)
    (hf : Integrable (fun y : ℝ ↦ f (x, y))) :
    Integrable (fun y : ℝ ↦ -f (x, y)) := hf.neg

/-- Compatibility of `cylindricalProjection` with negation. -/
@[simp] theorem cylindricalProjection_neg (f : ℝ × ℝ → ℝ) (x : ℝ) :
    cylindricalProjection (fun xy ↦ -f xy) x = -cylindricalProjection f x :=
  MeasureTheory.integral_neg _

/-- Additivity of `cylindricalProjection` for integrable vertical slices. -/
theorem cylindricalProjection_add {f₁ f₂ : ℝ × ℝ → ℝ} (x : ℝ)
    (hf₁ : Integrable (fun y : ℝ ↦ f₁ (x, y))) (hf₂ : Integrable (fun y : ℝ ↦ f₂ (x, y))) :
    cylindricalProjection (fun xy ↦ f₁ xy + f₂ xy) x =
      cylindricalProjection f₁ x + cylindricalProjection f₂ x := MeasureTheory.integral_add hf₁ hf₂

/-- Subtraction preservation of `cylindricalProjection` for integrable vertical slices. -/
theorem cylindricalProjection_sub {f₁ f₂ : ℝ × ℝ → ℝ} (x : ℝ)
    (hf₁ : Integrable (fun y : ℝ ↦ f₁ (x, y))) (hf₂ : Integrable (fun y : ℝ ↦ f₂ (x, y))) :
    cylindricalProjection (fun xy ↦ f₁ xy - f₂ xy) x =
      cylindricalProjection f₁ x - cylindricalProjection f₂ x := MeasureTheory.integral_sub hf₁ hf₂

/-- `truncatedCylindricalProjection` maps the zero function to $0$. -/
@[simp, grind =] theorem truncatedCylindricalProjection_zero (R p : ℝ) :
    truncatedCylindricalProjection R (fun _ ↦ 0) p = 0 := intervalIntegral.integral_zero

/-- Interval integrability of the vertical slice is preserved under scalar multiplication. -/
theorem intervalIntegrable_truncatedCylindricalProjection_const_mul (R c : ℝ) {u : ℝ × ℝ → ℝ}
    (p : ℝ) (hu : IntervalIntegrable (fun s : ℝ ↦ u (p, s)) volume (-R) R) :
    IntervalIntegrable (fun s : ℝ ↦ c * u (p, s)) volume (-R) R := hu.const_mul c

/-- Scalar homogeneity of `truncatedCylindricalProjection`. -/
theorem truncatedCylindricalProjection_const_mul (R c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ) :
    truncatedCylindricalProjection R (fun xy ↦ c * u xy) p =
      c * truncatedCylindricalProjection R u p := intervalIntegral.integral_const_mul c _

/-- Interval integrability of the vertical slice is preserved under negation. -/
theorem intervalIntegrable_truncatedCylindricalProjection_neg (R : ℝ) {u : ℝ × ℝ → ℝ} (p : ℝ)
    (hu : IntervalIntegrable (fun s : ℝ ↦ u (p, s)) volume (-R) R) :
    IntervalIntegrable (fun s : ℝ ↦ -u (p, s)) volume (-R) R := hu.neg

/-- Compatibility of `truncatedCylindricalProjection` with negation. -/
@[simp] theorem truncatedCylindricalProjection_neg (R : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ) :
    truncatedCylindricalProjection R (fun xy ↦ -u xy) p =
      -truncatedCylindricalProjection R u p := intervalIntegral.integral_neg

/-- Additivity of `truncatedCylindricalProjection` on $[-R, R]$. -/
theorem truncatedCylindricalProjection_add (R : ℝ) {u₁ u₂ : ℝ × ℝ → ℝ} (p : ℝ)
    (hu₁ : IntervalIntegrable (fun s : ℝ ↦ u₁ (p, s)) volume (-R) R)
    (hu₂ : IntervalIntegrable (fun s : ℝ ↦ u₂ (p, s)) volume (-R) R) :
    truncatedCylindricalProjection R (fun xy ↦ u₁ xy + u₂ xy) p =
      truncatedCylindricalProjection R u₁ p + truncatedCylindricalProjection R u₂ p :=
  intervalIntegral.integral_add hu₁ hu₂

/-- Subtraction preservation of `truncatedCylindricalProjection` on $[-R, R]$. -/
theorem truncatedCylindricalProjection_sub (R : ℝ) {u₁ u₂ : ℝ × ℝ → ℝ} (p : ℝ)
    (hu₁ : IntervalIntegrable (fun s : ℝ ↦ u₁ (p, s)) volume (-R) R)
    (hu₂ : IntervalIntegrable (fun s : ℝ ↦ u₂ (p, s)) volume (-R) R) :
    truncatedCylindricalProjection R (fun xy ↦ u₁ xy - u₂ xy) p =
      truncatedCylindricalProjection R u₁ p - truncatedCylindricalProjection R u₂ p :=
  intervalIntegral.integral_sub hu₁ hu₂

/-- `planarBackprojection` maps the zero function to $0$. -/
@[simp, grind =] theorem planarBackprojection_zero (θ : ℝ) (xy : ℝ × ℝ) :
    planarBackprojection θ (fun _ ↦ 0) xy = 0 := rfl

/-- Scalar homogeneity of `planarBackprojection`. -/
theorem planarBackprojection_const_mul (θ c : ℝ) (ψ : ℝ → ℝ) (xy : ℝ × ℝ) :
    planarBackprojection θ (fun p ↦ c * ψ p) xy = c * planarBackprojection θ ψ xy := rfl

/-- Compatibility of `planarBackprojection` with negation. -/
@[simp] theorem planarBackprojection_neg (θ : ℝ) (ψ : ℝ → ℝ) (xy : ℝ × ℝ) :
    planarBackprojection θ (fun p ↦ -ψ p) xy = -planarBackprojection θ ψ xy := rfl

/-- Unconditional additivity of `planarBackprojection`. -/
theorem planarBackprojection_add (θ : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (xy : ℝ × ℝ) :
    planarBackprojection θ (fun p ↦ ψ₁ p + ψ₂ p) xy =
      planarBackprojection θ ψ₁ xy + planarBackprojection θ ψ₂ xy := rfl

/-- Unconditional subtraction preservation of `planarBackprojection`. -/
theorem planarBackprojection_sub (θ : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (xy : ℝ × ℝ) :
    planarBackprojection θ (fun p ↦ ψ₁ p - ψ₂ p) xy =
      planarBackprojection θ ψ₁ xy - planarBackprojection θ ψ₂ xy := rfl

end MeasureTheory

end RadonLinearity


section RadonSymmetryAndRadialInvariance

namespace MeasureTheory

/-- Reflection invariance of Lebesgue integrability along a Radon line under
$(\theta, p) \mapsto (\theta + \pi, -p)$. -/
theorem integrable_planarRadonLinePoint_add_pi_neg_iff (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    Integrable (fun s : ℝ ↦ f (planarRadonLinePoint (θ + Real.pi) (-p) s)) ↔
      Integrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) := by
  simp_rw [planarRadonLinePoint_add_pi_neg]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (g := fun s : ℝ ↦ f (planarRadonLinePoint θ p s))

/-- Reflection invariance of interval integrability on $[-R, R]$ along a Radon line under
$(\theta, p) \mapsto (\theta + \pi, -p)$. -/
theorem intervalIntegrable_planarRadonLinePoint_add_pi_neg_iff (R : ℝ) (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f (planarRadonLinePoint (θ + Real.pi) (-p) s))
        volume (-R) R ↔
      IntervalIntegrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume (-R) R := by
  simp_rw [planarRadonLinePoint_add_pi_neg]
  exact ⟨fun h ↦ by simpa [div_neg] using (h.comp_mul_left (c := -1)).symm,
    fun h ↦ by simpa [div_neg] using (h.comp_mul_left (c := -1)).symm⟩

/-- Antipodal symmetry $\mathcal{R}f(\theta + \pi, -p) = \mathcal{R}f(\theta, p)$. -/
theorem planarRadonTransform_add_pi_neg (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    planarRadonTransform f (θ + Real.pi) (-p) = planarRadonTransform f θ p := by
  simp_rw [planarRadonTransform_apply, planarRadonLinePoint_add_pi_neg]
  exact MeasureTheory.integral_neg_eq_self (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume

/-- Pointwise antipodal equality when the line profile is even in $s$. -/
theorem planarRadonLinePoint_apply_add_pi_neg_of_even_line (f : ℝ × ℝ → ℝ) (θ p : ℝ)
    (heven : ∀ s : ℝ, f (planarRadonLinePoint θ p (-s)) = f (planarRadonLinePoint θ p s))
    (s : ℝ) :
    f (planarRadonLinePoint (θ + Real.pi) (-p) s) = f (planarRadonLinePoint θ p s) := by
  rw [planarRadonLinePoint_add_pi_neg, heven s]

/-- Antipodal symmetry $(\mathcal{R}_R f)(\theta + \pi, -p) = (\mathcal{R}_R f)(\theta, p)$ on
$[-R, R]$. -/
theorem truncatedPlanarRadonTransform_add_pi_neg (R : ℝ) (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    truncatedPlanarRadonTransform R f (θ + Real.pi) (-p) =
      truncatedPlanarRadonTransform R f θ p := by
  simp_rw [truncatedPlanarRadonTransform_apply, planarRadonLinePoint_add_pi_neg]
  rw [intervalIntegral.integral_comp_neg (f := fun s : ℝ ↦ f (planarRadonLinePoint θ p s)),
    neg_neg]

/-- Evaluation along a Radon line for a radial function $f(x, y) = g(x^2 + y^2)$. -/
theorem planarRadonLinePoint_apply_radial {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x, y) = g (x ^ 2 + y ^ 2)) (θ p s : ℝ) :
    f (planarRadonLinePoint θ p s) = g (p ^ 2 + s ^ 2) := by
  rw [planarRadonLinePoint, hf, planarRadonLinePoint_norm_sq]

/-- Equivalence of Lebesgue line integrability for a radial function $f(x, y) = g(x^2 + y^2)$. -/
theorem integrable_planarRadonLinePoint_radial_iff {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x, y) = g (x ^ 2 + y ^ 2)) (θ p : ℝ) :
    Integrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) ↔
      Integrable (fun s : ℝ ↦ g (p ^ 2 + s ^ 2)) := by
  simp_rw [planarRadonLinePoint_apply_radial hf]

/-- Equivalence of interval integrability on $[-R, R]$ for a radial function
$f(x, y) = g(x^2 + y^2)$. -/
theorem intervalIntegrable_planarRadonLinePoint_radial_iff (R : ℝ) {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x, y) = g (x ^ 2 + y ^ 2)) (θ p : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume (-R) R ↔
      IntervalIntegrable (fun s : ℝ ↦ g (p ^ 2 + s ^ 2)) volume (-R) R := by
  simp_rw [planarRadonLinePoint_apply_radial hf]

/-- Radial reduction $\mathcal{R}f(\theta, p) = \mathcal{A}g(p)$ when $f(x, y) = g(x^2 + y^2)$. -/
theorem planarRadonTransform_radial_eq_abelRadonProjection {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x, y) = g (x ^ 2 + y ^ 2)) (θ p : ℝ) :
    planarRadonTransform f θ p = abelRadonProjection g p := by
  simp_rw [planarRadonTransform_apply, abelRadonProjection_apply,
    planarRadonLinePoint_apply_radial hf]

/-- Angle independence of `planarRadonTransform` on radial profiles. -/
theorem planarRadonTransform_radial_indep_angle {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x, y) = g (x ^ 2 + y ^ 2)) (θ₁ θ₂ p : ℝ) :
    planarRadonTransform f θ₁ p = planarRadonTransform f θ₂ p := by
  rw [planarRadonTransform_radial_eq_abelRadonProjection hf θ₁ p,
    planarRadonTransform_radial_eq_abelRadonProjection hf θ₂ p]

/-- Radial reduction $(\mathcal{R}_R f)(\theta, p) = (\mathcal{A}_R g)(p)$ on $[-R, R]$. -/
theorem truncatedPlanarRadonTransform_radial_eq_truncatedAbelRadonProjection
    (R : ℝ) {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f (x, y) = g (x ^ 2 + y ^ 2)) (θ p : ℝ) :
    truncatedPlanarRadonTransform R f θ p = truncatedAbelRadonProjection R g p := by
  simp_rw [truncatedPlanarRadonTransform_apply, truncatedAbelRadonProjection_apply,
    planarRadonLinePoint_apply_radial hf]

/-- Vanishing of the 1D sine Fourier transform for an even profile $h$. -/
theorem sineFourierTransform1D_of_even {h : ℝ → ℝ} (heven : Function.Even h) (ξ : ℝ) :
    sineFourierTransform1D h ξ = 0 := by
  rw [sineFourierTransform1D_apply]
  have hodd : ∀ p : ℝ, h (-p) * Real.sin (ξ * -p) = -(h p * Real.sin (ξ * p)) := fun p ↦ by
    rw [heven p, mul_neg, Real.sin_neg, mul_neg]
  have hneg := MeasureTheory.integral_neg_eq_self (fun p : ℝ ↦ h p * Real.sin (ξ * p)) volume
  simp_rw [hodd, integral_neg] at hneg
  linarith

/-- Vanishing of the 1D cosine Fourier transform for an odd profile $h$. -/
theorem cosineFourierTransform1D_of_odd {h : ℝ → ℝ} (hodd : Function.Odd h) (ξ : ℝ) :
    cosineFourierTransform1D h ξ = 0 := by
  rw [cosineFourierTransform1D_apply]
  have hneg_fn : ∀ p : ℝ, h (-p) * Real.cos (ξ * -p) = -(h p * Real.cos (ξ * p)) := fun p ↦ by
    rw [hodd p, mul_neg, Real.cos_neg, neg_mul]
  have hneg := MeasureTheory.integral_neg_eq_self (fun p : ℝ ↦ h p * Real.cos (ξ * p)) volume
  simp_rw [hneg_fn, integral_neg] at hneg
  linarith

end MeasureTheory

end RadonSymmetryAndRadialInvariance

section FourierProjectionSlice

namespace MeasureTheory

/-- At angle $\theta = 0$, `planarRadonTransform` reduces to `cylindricalProjection`. -/
@[simp, grind =] theorem planarRadonTransform_zero_angle (f : ℝ × ℝ → ℝ) (p : ℝ) :
    planarRadonTransform f 0 p = cylindricalProjection f p := by
  simp [planarRadonTransform_apply, cylindricalProjection_apply]

/-- At angle $\theta = 0$, `truncatedPlanarRadonTransform` reduces to
`truncatedCylindricalProjection`. -/
@[simp, grind =] theorem truncatedPlanarRadonTransform_zero_angle (R : ℝ) (f : ℝ × ℝ → ℝ)
    (p : ℝ) :
    truncatedPlanarRadonTransform R f 0 p = truncatedCylindricalProjection R f p := by
  simp [truncatedPlanarRadonTransform_apply, truncatedCylindricalProjection_apply]

/-- Pointwise slice-cosine identity on $[-R, R]$ at $\theta = 0$. -/
theorem truncatedPlanarRadonTransform_zero_mul_cos_eq (R : ℝ) {f : ℝ × ℝ → ℝ} (ξ x : ℝ)
    (hslice : IntervalIntegrable (fun y : ℝ ↦ f (x, y)) volume (-R) R) :
    truncatedPlanarRadonTransform R f 0 x * Real.cos (ξ * x) =
      ∫ y in -R..R, f (x, y) * Real.cos (ξ * x) := by
  rw [truncatedPlanarRadonTransform_zero_angle, truncatedCylindricalProjection_apply]
  exact (((ContinuousLinearMap.mul ℝ ℝ).flip (Real.cos (ξ * x))).intervalIntegral_comp_comm
    hslice).symm

/-- Pointwise slice-cosine identity over $\mathbb{R}$ at $\theta = 0$. -/
theorem planarRadonTransform_zero_mul_cos_eq {f : ℝ × ℝ → ℝ} (ξ x : ℝ)
    (hslice : Integrable (fun y : ℝ ↦ f (x, y))) :
    planarRadonTransform f 0 x * Real.cos (ξ * x) =
      ∫ y : ℝ, f (x, y) * Real.cos (ξ * x) := by
  rw [planarRadonTransform_zero_angle, cylindricalProjection_apply]
  exact (((ContinuousLinearMap.mul ℝ ℝ).flip (Real.cos (ξ * x))).integral_comp_comm
    hslice).symm

/-- Fourier projection-slice identity on $[-R, R] \times [-R, R]$ at $\theta = 0$. -/
theorem fourier_projection_slice_box (R : ℝ) {f : ℝ × ℝ → ℝ} (ξ : ℝ)
    (hslice : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ ↦ f (x, y)) volume (-R) R) :
    truncatedCosineFourierTransform1D R (truncatedPlanarRadonTransform R f 0) ξ =
      ∫ x in -R..R, ∫ y in -R..R, f (x, y) * Real.cos (ξ * x) := by
  rw [truncatedCosineFourierTransform1D_apply]
  congr 1
  ext x
  exact truncatedPlanarRadonTransform_zero_mul_cos_eq R ξ x (hslice x)

/-- Full-line 1D/2D cosine Fourier projection-slice identity at $\theta = 0$. -/
theorem fourier_projection_slice_full {f : ℝ × ℝ → ℝ} (ξ : ℝ)
    (hslice : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f (x, y))) :
    cosineFourierTransform1D (planarRadonTransform f 0) ξ =
      ∫ x : ℝ, ∫ y : ℝ, f (x, y) * Real.cos (ξ * x) := by
  rw [cosineFourierTransform1D_apply]
  congr 1
  ext x
  exact planarRadonTransform_zero_mul_cos_eq ξ x (hslice x)

/-- Equivalence of interval integrability for the $\theta = 0$ Radon-slice cosine integrand. -/
theorem intervalIntegrable_truncatedPlanarRadon_zero_mul_cos_iff (R : ℝ) {f : ℝ × ℝ → ℝ} (ξ : ℝ)
    (hslice : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ ↦ f (x, y)) volume (-R) R) :
    IntervalIntegrable (fun p : ℝ ↦ truncatedPlanarRadonTransform R f 0 p * Real.cos (ξ * p))
        volume (-R) R ↔
      IntervalIntegrable (fun x : ℝ ↦ ∫ y in -R..R, f (x, y) * Real.cos (ξ * x))
        volume (-R) R := by
  rw [funext fun x ↦ truncatedPlanarRadonTransform_zero_mul_cos_eq R ξ x (hslice x)]

/-- Equivalence of Lebesgue integrability for the $\theta = 0$ Radon-slice cosine integrand. -/
theorem integrable_planarRadonTransform_zero_mul_cos_iff {f : ℝ × ℝ → ℝ} (ξ : ℝ)
    (hslice : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f (x, y))) :
    Integrable (fun p : ℝ ↦ planarRadonTransform f 0 p * Real.cos (ξ * p)) ↔
      Integrable (fun x : ℝ ↦ ∫ y : ℝ, f (x, y) * Real.cos (ξ * x)) := by
  rw [funext fun x ↦ planarRadonTransform_zero_mul_cos_eq ξ x (hslice x)]

/-- Interval integrability of vertical slices for continuous $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$. -/
theorem intervalIntegrable_slice_of_continuous (R : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (x : ℝ) : IntervalIntegrable (fun y : ℝ ↦ f (x, y)) volume (-R) R :=
  (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-R) R

/-- Interval integrability of $p \mapsto (\mathcal{R}_R f)(0, p)\cos(\xi p)$ for continuous $f$. -/
theorem intervalIntegrable_truncatedPlanarRadon_zero_mul_cos_of_continuous
    (R : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (ξ : ℝ) :
    IntervalIntegrable (fun p : ℝ ↦ truncatedPlanarRadonTransform R f 0 p * Real.cos (ξ * p))
      volume (-R) R := by
  have hcont : Continuous (fun p : ℝ ↦ truncatedPlanarRadonTransform R f 0 p) := by
    rw [funext fun p ↦ (truncatedPlanarRadonTransform_zero_angle R f p).trans
      (truncatedCylindricalProjection_apply R f p)]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p s ↦ f (p, s)) hf (-R) R
  exact (hcont.mul (by fun_prop)).intervalIntegrable (-R) R

/-- Interval integrability of tensor vertical slices $y \mapsto u(x)v(y)$ on $[-R, R]$. -/
theorem intervalIntegrable_slice_tensor (R : ℝ) (u : ℝ → ℝ) {v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume (-R) R) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ u x * v y) volume (-R) R := hv.const_mul (u x)

/-- Lebesgue integrability of tensor vertical slices $y \mapsto u(x)v(y)$ over $\mathbb{R}$. -/
theorem integrable_slice_tensor (u : ℝ → ℝ) {v : ℝ → ℝ} (hv : Integrable v) (x : ℝ) :
    Integrable (fun y : ℝ ↦ u x * v y) := hv.const_mul (u x)

private lemma truncatedPlanarRadonTransform_tensor_zero_mul_cos (R : ℝ) (u : ℝ → ℝ) {v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume (-R) R) (ξ x : ℝ) :
    truncatedPlanarRadonTransform R (fun xy : ℝ × ℝ ↦ u xy.1 * v xy.2) 0 x * Real.cos (ξ * x) =
      (u x * Real.cos (ξ * x)) * ∫ y in -R..R, v y := by
  rw [truncatedPlanarRadonTransform_zero_angle, truncatedCylindricalProjection_apply]
  have hslice : ∫ s in -R..R, u x * v s = u x * ∫ y in -R..R, v y :=
    (ContinuousLinearMap.mul ℝ ℝ (u x)).intervalIntegral_comp_comm hv
  rw [hslice, mul_right_comm (u x) (∫ y in -R..R, v y) (Real.cos (ξ * x))]

private lemma planarRadonTransform_tensor_zero_mul_cos (u : ℝ → ℝ) {v : ℝ → ℝ}
    (hv : Integrable v) (ξ x : ℝ) :
    planarRadonTransform (fun xy : ℝ × ℝ ↦ u xy.1 * v xy.2) 0 x * Real.cos (ξ * x) =
      (u x * Real.cos (ξ * x)) * ∫ y : ℝ, v y := by
  rw [planarRadonTransform_zero_angle, cylindricalProjection_apply]
  have hslice : ∫ y : ℝ, u x * v y = u x * ∫ y : ℝ, v y :=
    (ContinuousLinearMap.mul ℝ ℝ (u x)).integral_comp_comm hv
  rw [hslice, mul_right_comm (u x) (∫ y : ℝ, v y) (Real.cos (ξ * x))]

/-- Factored Fourier projection-slice identity for $f(x, y) = u(x)v(y)$ on $[-R, R]^2$. -/
theorem fourier_projection_slice_tensor (R : ℝ) {u v : ℝ → ℝ} {ξ : ℝ}
    (hu : IntervalIntegrable (fun x : ℝ ↦ u x * Real.cos (ξ * x)) volume (-R) R)
    (hv : IntervalIntegrable v volume (-R) R) :
    ∫ p in -R..R,
        truncatedPlanarRadonTransform R (fun xy : ℝ × ℝ ↦ u xy.1 * v xy.2) 0 p *
          Real.cos (ξ * p) =
      (∫ x in -R..R, u x * Real.cos (ξ * x)) * (∫ y in -R..R, v y) := by
  simp_rw [truncatedPlanarRadonTransform_tensor_zero_mul_cos R u hv ξ]
  exact ((ContinuousLinearMap.mul ℝ ℝ).flip (∫ y in -R..R, v y)).intervalIntegral_comp_comm hu

/-- Factored Fourier projection-slice identity for $f$ satisfying $f(x, y) = u(x)v(y)$ on
$[-R, R]^2$. -/
theorem fourier_projection_slice_of_eq_mul (R : ℝ) {f : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {ξ : ℝ}
    (hf : ∀ x y : ℝ, f (x, y) = u x * v y)
    (hu : IntervalIntegrable (fun x : ℝ ↦ u x * Real.cos (ξ * x)) volume (-R) R)
    (hv : IntervalIntegrable v volume (-R) R) :
    ∫ p in -R..R, truncatedPlanarRadonTransform R f 0 p * Real.cos (ξ * p) =
      (∫ x in -R..R, u x * Real.cos (ξ * x)) * (∫ y in -R..R, v y) := by
  rw [show f = fun xy : ℝ × ℝ ↦ u xy.1 * v xy.2 from funext fun ⟨x, y⟩ ↦ hf x y]
  exact fourier_projection_slice_tensor R hu hv

/-- Full-line factored Fourier projection-slice identity for $f(x, y) = u(x)v(y)$ over
$\mathbb{R} \times \mathbb{R}$. -/
theorem fourier_projection_slice_full_tensor {u v : ℝ → ℝ} {ξ : ℝ}
    (hu : Integrable (fun x : ℝ ↦ u x * Real.cos (ξ * x))) (hv : Integrable v) :
    cosineFourierTransform1D (planarRadonTransform (fun xy : ℝ × ℝ ↦ u xy.1 * v xy.2) 0) ξ =
      (∫ x : ℝ, u x * Real.cos (ξ * x)) * (∫ y : ℝ, v y) := by
  rw [cosineFourierTransform1D_apply]
  simp_rw [planarRadonTransform_tensor_zero_mul_cos u hv ξ]
  exact ((ContinuousLinearMap.mul ℝ ℝ).flip (∫ y : ℝ, v y)).integral_comp_comm hu

/-- Interval integrability of the $\theta = 0$ Radon-slice cosine integrand for a tensor product
$f(x, y) = u(x)v(y)$ on $[-R, R]$. -/
theorem intervalIntegrable_truncatedPlanarRadon_zero_mul_cos_tensor (R : ℝ) {u v : ℝ → ℝ} {ξ : ℝ}
    (hu : IntervalIntegrable (fun x : ℝ ↦ u x * Real.cos (ξ * x)) volume (-R) R)
    (hv : IntervalIntegrable v volume (-R) R) :
    IntervalIntegrable
      (fun p : ℝ ↦ truncatedPlanarRadonTransform R (fun xy : ℝ × ℝ ↦ u xy.1 * v xy.2) 0 p *
        Real.cos (ξ * p))
      volume (-R) R := by
  simp_rw [truncatedPlanarRadonTransform_tensor_zero_mul_cos R u hv ξ]
  exact hu.mul_const (∫ y in -R..R, v y)

/-- Interval integrability of $p \mapsto (\mathcal{R}_R f)(0, p)\cos(\xi p)$ when
$f(x, y) = u(x)v(y)$ pointwise. -/
theorem intervalIntegrable_truncatedPlanarRadon_zero_mul_cos_of_eq_mul
    (R : ℝ) {f : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {ξ : ℝ}
    (hf : ∀ x y : ℝ, f (x, y) = u x * v y)
    (hu : IntervalIntegrable (fun x : ℝ ↦ u x * Real.cos (ξ * x)) volume (-R) R)
    (hv : IntervalIntegrable v volume (-R) R) :
    IntervalIntegrable (fun p : ℝ ↦ truncatedPlanarRadonTransform R f 0 p * Real.cos (ξ * p))
      volume (-R) R := by
  rw [show f = fun xy : ℝ × ℝ ↦ u xy.1 * v xy.2 from funext fun ⟨x, y⟩ ↦ hf x y]
  exact intervalIntegrable_truncatedPlanarRadon_zero_mul_cos_tensor R hu hv

/-- Lebesgue integrability of the $\theta = 0$ Radon-slice cosine integrand for a tensor product
$f(x, y) = u(x)v(y)$ over $\mathbb{R}$. -/
theorem integrable_planarRadonTransform_zero_mul_cos_tensor {u v : ℝ → ℝ} {ξ : ℝ}
    (hu : Integrable (fun x : ℝ ↦ u x * Real.cos (ξ * x))) (hv : Integrable v) :
    Integrable (fun p : ℝ ↦
      planarRadonTransform (fun xy : ℝ × ℝ ↦ u xy.1 * v xy.2) 0 p * Real.cos (ξ * p)) := by
  simp_rw [planarRadonTransform_tensor_zero_mul_cos u hv ξ]
  exact hu.mul_const (∫ y : ℝ, v y)

end MeasureTheory

end FourierProjectionSlice
