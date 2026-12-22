module

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import PaperLib.Analysis.RadonTransform.PlanarProjection

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian Planar Radon Inversion, Terzioğlu Duality, and Hyperplane Unification

This module establishes the closed-form planar Radon transform and Abel--Gaussian product inversion
of isotropic radial Gaussians $f_a(x, y) = e^{-a(x^2 + y^2)}$, Terzioğlu's bounded-interval
Radon--backprojection duality on $[-R, R]$, and the canonical measure-preserving continuous linear
equivalence $\mathbb{R} \times \mathbb{R} \simeq_L[\mathbb{R}] \mathbb{R}^2$ unifying the planar
and Euclidean hyperplane Radon and 1D/2D Fourier slice transforms.

## Main declarations

- `MeasureTheory.planarGaussian`, `MeasureTheory.planarRadonTransform_planarGaussian`,
  `MeasureTheory.planarGaussian_eq_planarRadonTransform_zero_mul`,
  `MeasureTheory.injOn_planarRadonTransform_zero_planarGaussian`: isotropic planar Gaussians, exact
  Gaussian Radon projections, Abel--Gaussian product reconstruction, and parameter injectivity
- `MeasureTheory.truncatedPlanarRadonTransform_mul_eq_intervalIntegral_planarBackprojection`,
  `MeasureTheory.intervalIntegral_truncatedPlanarRadonTransform_mul_eq`,
  `MeasureTheory.intervalIntegral_truncatedCylindricalProjection_mul_eq`: Terzioğlu bounded-interval
  Radon--backprojection duality and vertical-strip specializations
- `MeasureTheory.planarEuclideanEquiv`, `MeasureTheory.measurePreserving_planarEuclideanEquiv`,
  `MeasureTheory.radonTransform_comp_planarEuclideanEquiv_symm`,
  `MeasureTheory.angularFourier1D_ofReal_eq`, `MeasureTheory.integrable_planarRadonTransform`,
  `MeasureTheory.cosineFourierTransform1D_planarRadonTransform`,
  `MeasureTheory.sineFourierTransform1D_planarRadonTransform`: Euclidean plane identification,
  hyperplane Radon bridge, Euler trigonometric decomposition of `angularFourier1D`, and the
  general-angle $L^1(\mathbb{R} \times \mathbb{R})$ 2D Fourier projection-slice theorem

## References

* Rahul Bhardwaj, *Tensor tomography for a set of generalized V-line transforms in
  $\mathbb{R}^2$*, arXiv:2502.05128 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section GaussianRadonAndDuality

/-- The isotropic radial Gaussian $f_a(x, y) = e^{-a(x^2 + y^2)}$ on $\mathbb{R} \times
\mathbb{R}$. -/
noncomputable def planarGaussian (a : ℝ) (xy : ℝ × ℝ) : ℝ :=
  Real.exp (-a * (xy.1 ^ 2 + xy.2 ^ 2))

/-- Function-level unfolding of `MeasureTheory.planarGaussian`. -/
lemma planarGaussian_def (a : ℝ) :
    planarGaussian a = fun xy : ℝ × ℝ ↦ Real.exp (-a * (xy.1 ^ 2 + xy.2 ^ 2)) := rfl

/-- Pointwise evaluation $f_a(xy) = e^{-a(xy_1^2 + xy_2^2)}$ of `planarGaussian`. -/
@[simp, grind =]
theorem planarGaussian_apply (a : ℝ) (xy : ℝ × ℝ) :
    planarGaussian a xy = Real.exp (-a * (xy.1 ^ 2 + xy.2 ^ 2)) := rfl

/-- Ordered-pair evaluation $f_a(x, y) = e^{-a(x^2 + y^2)}$ of `planarGaussian`. -/
theorem planarGaussian_mk (a x y : ℝ) :
    planarGaussian a (x, y) = Real.exp (-a * (x ^ 2 + y ^ 2)) := rfl

/-- Strict positivity $f_a(x, y) > 0$ of `planarGaussian` for all $a \in \mathbb{R}$ and
$(x, y) \in \mathbb{R} \times \mathbb{R}$. -/
theorem planarGaussian_pos (a : ℝ) (xy : ℝ × ℝ) : 0 < planarGaussian a xy :=
  Real.exp_pos _

/-- Normalization $f_a(0, 0) = 1$ of `planarGaussian` at the origin. -/
theorem planarGaussian_origin (a : ℝ) : planarGaussian a (0, 0) = 1 := by
  simp [planarGaussian_apply]

/-- Orthogonal factorization $f_a(\gamma_{\theta, p}(s)) = e^{-ap^2} e^{-as^2}$ of `planarGaussian`
along any Radon line. -/
theorem planarGaussian_planarRadonLinePoint (a θ p s : ℝ) :
    planarGaussian a (planarRadonLinePoint θ p s) =
      Real.exp (-a * p ^ 2) * Real.exp (-a * s ^ 2) := by
  rw [planarRadonLinePoint_apply_radial (f := planarGaussian a)
    (g := fun r ↦ Real.exp (-a * r)) (fun _ _ ↦ rfl) θ p s, mul_add, Real.exp_add]

/-- For $a > 0$ and all $\theta, p \in \mathbb{R}$, the Gaussian line profile
$s \mapsto f_a(\gamma_{\theta, p}(s))$ is Lebesgue integrable over $\mathbb{R}$. -/
theorem integrable_planarGaussian_planarRadonLinePoint {a : ℝ} (ha : 0 < a) (θ p : ℝ) :
    Integrable (fun s : ℝ ↦ planarGaussian a (planarRadonLinePoint θ p s)) := by
  simp_rw [planarGaussian_planarRadonLinePoint]
  exact (integrable_exp_neg_mul_sq ha).const_mul (Real.exp (-a * p ^ 2))

/-- Exact parameter characterization: $s \mapsto f_a(\gamma_{\theta, p}(s))$ is Lebesgue integrable
over $\mathbb{R}$ if and only if $a > 0$. -/
theorem integrable_planarGaussian_planarRadonLinePoint_iff (a θ p : ℝ) :
    Integrable (fun s : ℝ ↦ planarGaussian a (planarRadonLinePoint θ p s)) ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ integrable_planarGaussian_planarRadonLinePoint ha θ p⟩
  simp_rw [planarGaussian_planarRadonLinePoint] at h
  have h1 : Integrable (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) :=
    (h.const_mul (Real.exp (-a * p ^ 2))⁻¹).congr (Filter.Eventually.of_forall fun s ↦
      inv_mul_cancel_left₀ (Real.exp_pos (-a * p ^ 2)).ne' (Real.exp (-a * s ^ 2)))
  exact integrable_exp_neg_mul_sq_iff.mp h1

/-- Non-integrability of the Gaussian line profile $s \mapsto f_a(\gamma_{\theta, p}(s))$ when
$a \le 0$. -/
theorem not_integrable_planarGaussian_planarRadonLinePoint_of_nonpos {a : ℝ} (ha : a ≤ 0)
    (θ p : ℝ) :
    ¬ Integrable (fun s : ℝ ↦ planarGaussian a (planarRadonLinePoint θ p s)) := by
  rw [integrable_planarGaussian_planarRadonLinePoint_iff]
  exact not_lt_of_ge ha

/-- Closed-form planar Radon transform $\mathcal{R}f_a(\theta, p) = \sqrt{\pi / a}\,e^{-ap^2}$ of
the isotropic Gaussian `planarGaussian`. -/
theorem planarRadonTransform_planarGaussian (a θ p : ℝ) :
    planarRadonTransform (planarGaussian a) θ p =
      Real.sqrt (Real.pi / a) * Real.exp (-a * p ^ 2) := by
  rw [planarRadonTransform_apply]
  simp_rw [planarGaussian_planarRadonLinePoint]
  rw [integral_const_mul, integral_gaussian, mul_comm]

/-- Central-line evaluation $\mathcal{R}f_a(\theta, 0) = \sqrt{\pi / a}$ of the Gaussian planar
Radon transform. -/
theorem planarRadonTransform_planarGaussian_zero (a θ : ℝ) :
    planarRadonTransform (planarGaussian a) θ 0 = Real.sqrt (Real.pi / a) := by
  rw [planarRadonTransform_planarGaussian]
  simp

/-- Combined integrability and closed-form evaluation of the Gaussian planar Radon transform for
$a > 0$. -/
theorem integrable_and_planarRadonTransform_planarGaussian {a : ℝ} (ha : 0 < a) (θ p : ℝ) :
    Integrable (fun s : ℝ ↦ planarGaussian a (planarRadonLinePoint θ p s)) ∧
      planarRadonTransform (planarGaussian a) θ p =
        Real.sqrt (Real.pi / a) * Real.exp (-a * p ^ 2) ∧
      planarRadonTransform (planarGaussian a) θ 0 = Real.sqrt (Real.pi / a) :=
  ⟨integrable_planarGaussian_planarRadonLinePoint ha θ p,
    planarRadonTransform_planarGaussian a θ p,
    planarRadonTransform_planarGaussian_zero a θ⟩

/-- Explicit Abel--Gaussian product reconstruction $f_a(x, y) =
\frac{a}{\pi}\,\mathcal{R}f_a(\theta_1, x)\,\mathcal{R}f_a(\theta_2, y)$ for $a > 0$ at any angles
$\theta_1, \theta_2 \in \mathbb{R}$. -/
theorem planarGaussian_eq_planarRadonTransform_mul {a : ℝ} (ha : 0 < a) (θ₁ θ₂ x y : ℝ) :
    planarGaussian a (x, y) =
      (a / Real.pi) * planarRadonTransform (planarGaussian a) θ₁ x *
        planarRadonTransform (planarGaussian a) θ₂ y := by
  have hpi_a_nonneg : 0 ≤ Real.pi / a := div_nonneg Real.pi_pos.le ha.le
  have hsq : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / a) = Real.pi / a :=
    Real.mul_self_sqrt hpi_a_nonneg
  have hcancel : (a / Real.pi) * (Real.pi / a) = 1 :=
    (div_mul_div_cancel₀ Real.pi_ne_zero).trans (div_self ha.ne')
  rw [planarGaussian_mk, planarRadonTransform_planarGaussian, planarRadonTransform_planarGaussian]
  calc
    Real.exp (-a * (x ^ 2 + y ^ 2)) =
        1 * (Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2)) := by
      rw [one_mul, ← Real.exp_add, mul_add]
    _ = ((a / Real.pi) * (Real.pi / a)) *
        (Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2)) := by rw [hcancel]
    _ = ((a / Real.pi) * (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / a))) *
        (Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2)) := by rw [hsq]
    _ = (a / Real.pi) * (Real.sqrt (Real.pi / a) * Real.exp (-a * x ^ 2)) *
        (Real.sqrt (Real.pi / a) * Real.exp (-a * y ^ 2)) := by ring

/-- Explicit Abel--Gaussian product reconstruction $f_a(x, y) =
\frac{a}{\pi}\,\mathcal{R}f_a(0, x)\,\mathcal{R}f_a(0, y)$ from the $\theta = 0$ Radon slice for
$a > 0$. -/
theorem planarGaussian_eq_planarRadonTransform_zero_mul {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    planarGaussian a (x, y) =
      (a / Real.pi) * planarRadonTransform (planarGaussian a) 0 x *
        planarRadonTransform (planarGaussian a) 0 y :=
  planarGaussian_eq_planarRadonTransform_mul ha 0 0 x y

/-- Parameter injectivity of the $\theta = 0$ Gaussian Radon slice: if $a, b > 0$ satisfy
$\mathcal{R}f_a(0, \cdot) = \mathcal{R}f_b(0, \cdot)$, then $a = b$. -/
theorem eq_of_planarRadonTransform_planarGaussian_zero_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : planarRadonTransform (planarGaussian a) 0 = planarRadonTransform (planarGaussian b) 0) :
    a = b := by
  have h0 : Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / b) := by
    simpa only [planarRadonTransform_planarGaussian_zero] using congr_fun h 0
  have hdiv : Real.pi / a = Real.pi / b := by
    calc
      Real.pi / a = Real.sqrt (Real.pi / a) ^ 2 :=
        (Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)).symm
      _ = Real.sqrt (Real.pi / b) ^ 2 := by rw [h0]
      _ = Real.pi / b := Real.sq_sqrt (div_nonneg Real.pi_pos.le hb.le)
  have hmul : Real.pi * b = Real.pi * a := (div_eq_div_iff ha.ne' hb.ne').mp hdiv
  exact (mul_right_inj' Real.pi_ne_zero).mp hmul.symm

/-- Function-level injectivity on positive Gaussians: if $a, b > 0$ satisfy
$\mathcal{R}f_a(0, \cdot) = \mathcal{R}f_b(0, \cdot)$, then $f_a = f_b$. -/
theorem planarGaussian_eq_of_planarRadonTransform_zero_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : planarRadonTransform (planarGaussian a) 0 = planarRadonTransform (planarGaussian b) 0) :
    planarGaussian a = planarGaussian b :=
  congrArg planarGaussian (eq_of_planarRadonTransform_planarGaussian_zero_eq ha hb h)

/-- The $\theta = 0$ planar Radon transform $f \mapsto \mathcal{R}f(0, \cdot)$ is injective on the
positive isotropic Gaussian family $\{f_a \mid a > 0\}$. -/
theorem injOn_planarRadonTransform_zero_planarGaussian :
    Set.InjOn (fun f : ℝ × ℝ → ℝ ↦ planarRadonTransform f 0)
      {f | ∃ a > 0, f = planarGaussian a} := by
  rintro f₁ ⟨a, ha, rfl⟩ f₂ ⟨b, hb, rfl⟩ h
  exact planarGaussian_eq_of_planarRadonTransform_zero_eq ha hb h

/-- Sharpness witness for $a > 0$: unrestricted over all $a \in \mathbb{R}$, the map
$a \mapsto \mathcal{R}f_a(0, \cdot)$ is not injective because nonpositive parameters yield trivial
totalized integrals. -/
theorem not_injective_planarRadonTransform_zero_planarGaussian :
    ¬ Function.Injective (fun a : ℝ ↦ planarRadonTransform (planarGaussian a) 0) := by
  intro hinj
  have hneg : planarRadonTransform (planarGaussian (-1)) 0 =
      planarRadonTransform (planarGaussian (-2)) 0 := by
    ext p
    rw [planarRadonTransform_planarGaussian, planarRadonTransform_planarGaussian,
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by norm_num)),
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by norm_num)),
      zero_mul, zero_mul]
  have heq := hinj hneg
  norm_num at heq

/-- Non-vacuity witness: at $a = 1 > 0$, the Gaussian line profile is integrable and its central
Radon projection is strictly positive. -/
theorem exists_planarGaussian_radon_pos :
    ∃ a > 0, Integrable (fun s : ℝ ↦ planarGaussian a (planarRadonLinePoint 0 0 s)) ∧
      0 < planarRadonTransform (planarGaussian a) 0 0 := by
  refine ⟨1, zero_lt_one, integrable_planarGaussian_planarRadonLinePoint zero_lt_one 0 0, ?_⟩
  rw [planarRadonTransform_planarGaussian_zero, div_one]
  exact Real.sqrt_pos.mpr Real.pi_pos

/-- Pointwise Terzioğlu Radon--backprojection identity on $[-R, R]$: whenever the line slice
$s \mapsto u(\gamma_{\theta, p}(s))$ is interval integrable on $[-R, R]$,
$(\mathcal{R}_R u)(\theta, p)\,\psi(p) =
\int_{-R}^R u(\gamma_{\theta, p}(s))\,(\mathcal{R}_\theta^* \psi)(\gamma_{\theta, p}(s))\,ds$. -/
theorem truncatedPlanarRadonTransform_mul_eq_intervalIntegral_planarBackprojection
    (R θ : ℝ) {u : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ) (p : ℝ)
    (hu : IntervalIntegrable (fun s : ℝ ↦ u (planarRadonLinePoint θ p s)) volume (-R) R) :
    truncatedPlanarRadonTransform R u θ p * ψ p =
      ∫ s in -R..R,
        u (planarRadonLinePoint θ p s) *
          planarBackprojection θ ψ (planarRadonLinePoint θ p s) := by
  rw [truncatedPlanarRadonTransform_apply]
  simp_rw [planarBackprojection_planarRadonLinePoint]
  exact (((ContinuousLinearMap.mul ℝ ℝ).flip (ψ p)).intervalIntegral_comp_comm hu).symm

/-- Interval integrability equivalence on $[-R, R]$ for Terzioğlu's Radon--backprojection
pairing at angle $\theta$. -/
theorem intervalIntegrable_truncatedPlanarRadonTransform_mul_iff
    (R θ : ℝ) {u : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ)
    (hu : ∀ p : ℝ, IntervalIntegrable (fun s : ℝ ↦ u (planarRadonLinePoint θ p s)) volume (-R) R) :
    IntervalIntegrable (fun p : ℝ ↦ truncatedPlanarRadonTransform R u θ p * ψ p) volume (-R) R ↔
      IntervalIntegrable
        (fun p : ℝ ↦
          ∫ s in -R..R,
            u (planarRadonLinePoint θ p s) *
              planarBackprojection θ ψ (planarRadonLinePoint θ p s))
        volume (-R) R := by
  rw [funext fun p ↦
    truncatedPlanarRadonTransform_mul_eq_intervalIntegral_planarBackprojection R θ ψ p (hu p)]

/-- Outer bounded-interval Terzioğlu Radon--backprojection duality identity on $[-R, R]$. -/
theorem intervalIntegral_truncatedPlanarRadonTransform_mul_eq
    (R θ : ℝ) {u : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ)
    (hu : ∀ p : ℝ, IntervalIntegrable (fun s : ℝ ↦ u (planarRadonLinePoint θ p s)) volume (-R) R) :
    (∫ p in -R..R, truncatedPlanarRadonTransform R u θ p * ψ p) =
      ∫ p in -R..R,
        ∫ s in -R..R,
          u (planarRadonLinePoint θ p s) *
            planarBackprojection θ ψ (planarRadonLinePoint θ p s) := by
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  exact truncatedPlanarRadonTransform_mul_eq_intervalIntegral_planarBackprojection R θ ψ p (hu p)

/-- Pointwise vertical-strip Terzioğlu identity at $\theta = 0$ for
`truncatedCylindricalProjection` and `planarBackprojection 0 ψ`. -/
theorem truncatedCylindricalProjection_mul_eq_intervalIntegral_planarBackprojection
    (R : ℝ) {u : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ) (x : ℝ)
    (hu : IntervalIntegrable (fun y : ℝ ↦ u (x, y)) volume (-R) R) :
    truncatedCylindricalProjection R u x * ψ x =
      ∫ y in -R..R, u (x, y) * planarBackprojection 0 ψ (x, y) := by
  have hu0 : IntervalIntegrable (fun s : ℝ ↦ u (planarRadonLinePoint 0 x s)) volume (-R) R := by
    simpa only [planarRadonLinePoint_zero] using hu
  simpa only [truncatedPlanarRadonTransform_zero_angle, planarRadonLinePoint_zero] using
    truncatedPlanarRadonTransform_mul_eq_intervalIntegral_planarBackprojection R 0 ψ x hu0

/-- Vertical-strip interval integrability equivalence at $\theta = 0$ on $[-R, R]$. -/
theorem intervalIntegrable_truncatedCylindricalProjection_mul_iff
    (R : ℝ) {u : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ)
    (hu : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ ↦ u (x, y)) volume (-R) R) :
    IntervalIntegrable (fun p : ℝ ↦ truncatedCylindricalProjection R u p * ψ p) volume (-R) R ↔
      IntervalIntegrable
        (fun x : ℝ ↦ ∫ y in -R..R, u (x, y) * planarBackprojection 0 ψ (x, y))
        volume (-R) R := by
  rw [funext fun x ↦
    truncatedCylindricalProjection_mul_eq_intervalIntegral_planarBackprojection R ψ x (hu x)]

/-- Vertical-strip Terzioğlu Radon--backprojection duality identity at $\theta = 0$ on
$[-R, R]$. -/
theorem intervalIntegral_truncatedCylindricalProjection_mul_eq
    (R : ℝ) {u : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ)
    (hu : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ ↦ u (x, y)) volume (-R) R) :
    (∫ p in -R..R, truncatedCylindricalProjection R u p * ψ p) =
      ∫ x in -R..R, ∫ y in -R..R, u (x, y) * planarBackprojection 0 ψ (x, y) := by
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  exact truncatedCylindricalProjection_mul_eq_intervalIntegral_planarBackprojection R ψ x (hu x)

/-- Continuity criterion for interval integrability of $p \mapsto (\mathcal{R}_0 u)(p)\,\psi(p)$ on
$[-R, R]$. -/
theorem intervalIntegrable_truncatedCylindricalProjection_mul_of_continuous
    (R : ℝ) {u : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} (hu : Continuous u) (hψ : Continuous ψ) :
    IntervalIntegrable (fun p : ℝ ↦ truncatedCylindricalProjection R u p * ψ p) volume (-R) R := by
  have hcont : Continuous (truncatedCylindricalProjection R u) := by
    rw [funext (truncatedCylindricalProjection_apply R u)]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p s ↦ u (p, s)) hu (-R) R
  exact (hcont.mul hψ).intervalIntegrable (-R) R

private lemma truncatedCylindricalProjection_mul_of_eq_mul_aux
    (R : ℝ) {u : ℝ × ℝ → ℝ} {u₁ u₂ ψ : ℝ → ℝ}
    (hu : ∀ x y : ℝ, u (x, y) = u₁ x * u₂ y)
    (hu₂ : IntervalIntegrable u₂ volume (-R) R) (p : ℝ) :
    truncatedCylindricalProjection R u p * ψ p =
      (∫ s in -R..R, u₂ s) * (u₁ p * ψ p) := by
  rw [truncatedCylindricalProjection_apply]
  simp_rw [hu p]
  have hslice : (∫ s in -R..R, u₁ p * u₂ s) = u₁ p * ∫ s in -R..R, u₂ s :=
    (ContinuousLinearMap.mul ℝ ℝ (u₁ p)).intervalIntegral_comp_comm hu₂
  rw [hslice]
  ring

/-- Separable product criterion for interval integrability of
$p \mapsto (\mathcal{R}_0 u)(p)\,\psi(p)$ on $[-R, R]$ when $u(x, y) = u_1(x) u_2(y)$. -/
theorem intervalIntegrable_truncatedCylindricalProjection_mul_of_eq_mul
    (R : ℝ) {u : ℝ × ℝ → ℝ} {u₁ u₂ ψ : ℝ → ℝ}
    (hu : ∀ x y : ℝ, u (x, y) = u₁ x * u₂ y)
    (hu₁ψ : IntervalIntegrable (fun p : ℝ ↦ u₁ p * ψ p) volume (-R) R)
    (hu₂ : IntervalIntegrable u₂ volume (-R) R) :
    IntervalIntegrable (fun p : ℝ ↦ truncatedCylindricalProjection R u p * ψ p) volume (-R) R := by
  simp_rw [truncatedCylindricalProjection_mul_of_eq_mul_aux R hu hu₂]
  exact hu₁ψ.const_mul (∫ s in -R..R, u₂ s)

/-- Factored outer integral formula for $p \mapsto (\mathcal{R}_0 u)(p)\,\psi(p)$ on $[-R, R]$ when
$u(x, y) = u_1(x) u_2(y)$. -/
theorem intervalIntegral_truncatedCylindricalProjection_mul_of_eq_mul
    (R : ℝ) {u : ℝ × ℝ → ℝ} {u₁ u₂ ψ : ℝ → ℝ}
    (hu : ∀ x y : ℝ, u (x, y) = u₁ x * u₂ y)
    (hu₁ψ : IntervalIntegrable (fun p : ℝ ↦ u₁ p * ψ p) volume (-R) R)
    (hu₂ : IntervalIntegrable u₂ volume (-R) R) :
    (∫ p in -R..R, truncatedCylindricalProjection R u p * ψ p) =
      (∫ s in -R..R, u₂ s) * ∫ p in -R..R, u₁ p * ψ p := by
  simp_rw [truncatedCylindricalProjection_mul_of_eq_mul_aux R hu hu₂]
  exact (ContinuousLinearMap.mul ℝ ℝ (∫ s in -R..R, u₂ s)).intervalIntegral_comp_comm hu₁ψ

end GaussianRadonAndDuality

section PlanarHyperplaneUnification

open InnerProductSpace

/-- Canonical continuous $\mathbb{R}$-linear equivalence
$J : (\mathbb{R} \times \mathbb{R}) \simeq_L[\mathbb{R}] \mathbb{R}^2$ identifying ordered pairs
$(x, y)$ (carrying the product sup norm) with two-dimensional Euclidean vectors in
`EuclideanSpace ℝ (Fin 2)` (carrying the Euclidean $L^2$ norm). -/
noncomputable def planarEuclideanEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm

/-- Definitional unfolding of `MeasureTheory.planarEuclideanEquiv`. -/
lemma planarEuclideanEquiv_def :
    planarEuclideanEquiv =
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm := rfl

/-- Pointwise evaluation $J(xy) = (xy_1, xy_2) \in \mathbb{R}^2$ of `planarEuclideanEquiv`. -/
@[simp low, grind =]
theorem planarEuclideanEquiv_apply (xy : ℝ × ℝ) :
    planarEuclideanEquiv xy = WithLp.toLp 2 ![xy.1, xy.2] := by
  ext i
  fin_cases i <;> rfl

/-- Ordered-pair evaluation $J(x, y) = (x, y) \in \mathbb{R}^2$ of `planarEuclideanEquiv`. -/
theorem planarEuclideanEquiv_mk (x y : ℝ) :
    planarEuclideanEquiv (x, y) = WithLp.toLp 2 ![x, y] :=
  planarEuclideanEquiv_apply (x, y)

/-- Inverse evaluation $J^{-1}(v) = (v_0, v_1)$ of `planarEuclideanEquiv`. -/
@[simp, grind =]
theorem planarEuclideanEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarEuclideanEquiv.symm v = (v 0, v 1) := rfl

/-- Zeroth Euclidean coordinate $(J(xy))_0 = xy_1$ of `planarEuclideanEquiv`. -/
@[simp, grind =]
theorem planarEuclideanEquiv_ofLp_zero (xy : ℝ × ℝ) :
    (planarEuclideanEquiv xy).ofLp 0 = xy.1 := rfl

/-- First Euclidean coordinate $(J(xy))_1 = xy_2$ of `planarEuclideanEquiv`. -/
@[simp, grind =]
theorem planarEuclideanEquiv_ofLp_one (xy : ℝ × ℝ) :
    (planarEuclideanEquiv xy).ofLp 1 = xy.2 := rfl

/-- Non-isometry witness: `ℝ × ℝ` carries the product sup norm $\|(1, 1)\|_\infty = 1$, whereas
`EuclideanSpace ℝ (Fin 2)` carries the Euclidean $L^2$ norm $\|J(1, 1)\|_2 = \sqrt{2} \neq 1$. -/
theorem exists_norm_planarEuclideanEquiv_ne :
    ∃ xy : ℝ × ℝ, ‖planarEuclideanEquiv xy‖ ≠ ‖xy‖ := by
  refine ⟨(1, 1), ?_⟩
  have hprod : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have heucl : ‖planarEuclideanEquiv (1, 1)‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num
  intro heq
  rw [heq, hprod] at heucl
  norm_num at heucl

/-- Inverse planar-Euclidean identification $J^{-1} : \mathbb{R}^2 \to \mathbb{R} \times
\mathbb{R}$ preserves two-dimensional Lebesgue measure. -/
theorem measurePreserving_planarEuclideanEquiv_symm :
    MeasurePreserving planarEuclideanEquiv.symm volume volume := by
  have hcomp : (planarEuclideanEquiv.symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ) ∘ (@WithLp.ofLp 2 (Fin 2 → ℝ)) := rfl
  rw [hcomp]
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Planar-Euclidean identification $J : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^2$ preserves
two-dimensional Lebesgue measure. -/
theorem measurePreserving_planarEuclideanEquiv :
    MeasurePreserving planarEuclideanEquiv volume volume := by
  have hcomp : (planarEuclideanEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      (@WithLp.toLp 2 (Fin 2 → ℝ)) ∘
        (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ → (Fin 2 → ℝ)) := by
    ext ⟨x, y⟩ i
    fin_cases i <;> rfl
  rw [hcomp]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- Squared Euclidean norm $\|J(x, y)\|^2 = x^2 + y^2$. -/
theorem norm_planarEuclideanEquiv_sq (x y : ℝ) :
    ‖planarEuclideanEquiv (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp

/-- Squared Euclidean norm $\|J(xy)\|^2 = xy_1^2 + xy_2^2$ on pairs. -/
theorem norm_planarEuclideanEquiv_pair_sq (xy : ℝ × ℝ) :
    ‖planarEuclideanEquiv xy‖ ^ 2 = xy.1 ^ 2 + xy.2 ^ 2 :=
  norm_planarEuclideanEquiv_sq xy.1 xy.2

/-- Euclidean inner product $\langle J(x, y), J(z, w) \rangle = xz + yw$. -/
theorem inner_planarEuclideanEquiv (x y z w : ℝ) :
    ⟪planarEuclideanEquiv (x, y), planarEuclideanEquiv (z, w)⟫_ℝ = x * z + y * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Euclidean inner product $\langle J(xy), J(zw) \rangle = xy_1 zw_1 + xy_2 zw_2$ on pairs. -/
theorem inner_planarEuclideanEquiv_pair (xy zw : ℝ × ℝ) :
    ⟪planarEuclideanEquiv xy, planarEuclideanEquiv zw⟫_ℝ = xy.1 * zw.1 + xy.2 * zw.2 :=
  inner_planarEuclideanEquiv xy.1 xy.2 zw.1 zw.2

/-- Unit Euclidean norm $\|J(\omega(\theta))\| = 1$ of the embedded planar unit normal. -/
theorem norm_planarEuclideanEquiv_planarUnitNormal (θ : ℝ) :
    ‖planarEuclideanEquiv (planarUnitNormal θ)‖ = 1 := by
  have hsq : ‖planarEuclideanEquiv (planarUnitNormal θ)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_planarEuclideanEquiv_pair_sq, one_pow, planarUnitNormal_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Compatibility $(J(\omega(\theta)))^\perp = J(\omega^\perp(\theta))$ between `perpUnit2` and
`planarUnitTangent`. -/
theorem perpUnit2_planarEuclideanEquiv_planarUnitNormal (θ : ℝ) :
    perpUnit2 (planarEuclideanEquiv (planarUnitNormal θ)) =
      planarEuclideanEquiv (planarUnitTangent θ) := by
  ext i
  fin_cases i <;> simp

/-- Euclidean line parameterization bridge $J(\gamma_{\theta, p}(s)) =
p\,J(\omega(\theta)) + s\,(J(\omega(\theta)))^\perp$. -/
theorem planarEuclideanEquiv_planarRadonLinePoint (θ p s : ℝ) :
    planarEuclideanEquiv (planarRadonLinePoint θ p s) =
      p • planarEuclideanEquiv (planarUnitNormal θ) +
        s • perpUnit2 (planarEuclideanEquiv (planarUnitNormal θ)) := by
  rw [planarRadonLinePoint_eq_smul_add_smul, map_add, map_smul, map_smul,
    perpUnit2_planarEuclideanEquiv_planarUnitNormal]

/-- Directional backprojection bridge $(\mathcal{R}_\theta^* \psi)(x, y) =
\psi(\langle J(x, y), J(\omega(\theta)) \rangle)$. -/
theorem planarBackprojection_eq_inner_planarEuclideanEquiv (θ : ℝ) (ψ : ℝ → ℝ) (x y : ℝ) :
    planarBackprojection θ ψ (x, y) =
      ψ ⟪planarEuclideanEquiv (x, y), planarEuclideanEquiv (planarUnitNormal θ)⟫_ℝ := by
  rw [planarBackprojection_apply, inner_planarEuclideanEquiv_pair, planarUnitNormal_fst,
    planarUnitNormal_snd]

/-- Pair-form directional backprojection bridge $(\mathcal{R}_\theta^* \psi)(xy) =
\psi(\langle J(xy), J(\omega(\theta)) \rangle)$. -/
theorem planarBackprojection_pair_eq_inner_planarEuclideanEquiv (θ : ℝ) (ψ : ℝ → ℝ) (xy : ℝ × ℝ) :
    planarBackprojection θ ψ xy =
      ψ ⟪planarEuclideanEquiv xy, planarEuclideanEquiv (planarUnitNormal θ)⟫_ℝ :=
  planarBackprojection_eq_inner_planarEuclideanEquiv θ ψ xy.1 xy.2

/-- Slice integrability equivalence between the Euclidean orthogonal hyperplane
$H_{J(\omega(\theta))}$ and the planar Radon line $s \mapsto F(J(\gamma_{\theta, p}(s)))$. -/
theorem integrable_orthogonalHyperplane_planarUnitNormal_iff
    (F : EuclideanSpace ℝ (Fin 2) → ℂ) (θ p : ℝ) :
    Integrable
        (fun y : ↥(orthogonalHyperplane (planarEuclideanEquiv (planarUnitNormal θ))) ↦
          F (p • planarEuclideanEquiv (planarUnitNormal θ) + (y : EuclideanSpace ℝ (Fin 2))))
        volume ↔
      Integrable (fun s : ℝ ↦ F (planarEuclideanEquiv (planarRadonLinePoint θ p s))) volume := by
  rw [integrable_orthogonalHyperplane_two_iff F (planarEuclideanEquiv (planarUnitNormal θ))
    (norm_planarEuclideanEquiv_planarUnitNormal θ) p]
  simp_rw [← planarEuclideanEquiv_planarRadonLinePoint]

/-- Line-integral formula $R F(J(\omega(\theta)), p) = \int_{\mathbb{R}}
F(J(\gamma_{\theta, p}(s)))\,ds$ for the two-dimensional hyperplane Radon transform. -/
theorem radonTransform_planarEuclideanEquiv_planarUnitNormal
    (F : EuclideanSpace ℝ (Fin 2) → ℂ) (θ p : ℝ) :
    radonTransform F (planarEuclideanEquiv (planarUnitNormal θ)) p =
      ∫ s : ℝ, F (planarEuclideanEquiv (planarRadonLinePoint θ p s)) := by
  rw [radonTransform_two_eq_integral F (planarEuclideanEquiv (planarUnitNormal θ))
    (norm_planarEuclideanEquiv_planarUnitNormal θ) p]
  simp_rw [← planarEuclideanEquiv_planarRadonLinePoint]

/-- Real-valued pushforward bridge $R(f \circ J^{-1})(J(\omega(\theta)), p) =
\mathcal{R}f(\theta, p)$ between `radonTransform` and `planarRadonTransform`. -/
theorem radonTransform_comp_planarEuclideanEquiv_symm (f : ℝ × ℝ → ℝ) (θ p : ℝ) :
    radonTransform (fun v : EuclideanSpace ℝ (Fin 2) ↦ (f (planarEuclideanEquiv.symm v) : ℂ))
        (planarEuclideanEquiv (planarUnitNormal θ)) p =
      (planarRadonTransform f θ p : ℂ) := by
  rw [radonTransform_planarEuclideanEquiv_planarUnitNormal, planarRadonTransform_apply]
  simp_rw [ContinuousLinearEquiv.symm_apply_apply]
  exact integral_ofReal

/-- Real-valued pullback bridge $\mathcal{R}(G \circ J)(\theta, p) = R G(J(\omega(\theta)), p)$
between `planarRadonTransform` and `radonTransform`. -/
theorem planarRadonTransform_comp_planarEuclideanEquiv
    (G : EuclideanSpace ℝ (Fin 2) → ℝ) (θ p : ℝ) :
    (planarRadonTransform (G ∘ planarEuclideanEquiv) θ p : ℂ) =
      radonTransform (fun v : EuclideanSpace ℝ (Fin 2) ↦ (G v : ℂ))
        (planarEuclideanEquiv (planarUnitNormal θ)) p := by
  rw [radonTransform_planarEuclideanEquiv_planarUnitNormal, planarRadonTransform_apply]
  exact (integral_ofReal (f := fun s : ℝ ↦ (G ∘ planarEuclideanEquiv)
    (planarRadonLinePoint θ p s))).symm

/-- Real part $\mathrm{Re}\,R F(J(\omega(\theta)), p) = \mathcal{R}(\mathrm{Re}(F \circ
J))(\theta, p)$ for line-integrable $F : \mathbb{R}^2 \to \mathbb{C}$. -/
theorem re_radonTransform_planarUnitNormal {F : EuclideanSpace ℝ (Fin 2) → ℂ} (θ p : ℝ)
    (hF : Integrable (fun s : ℝ ↦ F (planarEuclideanEquiv (planarRadonLinePoint θ p s))) volume) :
    (radonTransform F (planarEuclideanEquiv (planarUnitNormal θ)) p).re =
      planarRadonTransform (fun xy : ℝ × ℝ ↦ (F (planarEuclideanEquiv xy)).re) θ p := by
  rw [radonTransform_planarEuclideanEquiv_planarUnitNormal, planarRadonTransform_apply]
  exact (Complex.reCLM.integral_comp_comm hF).symm

/-- Imaginary part $\mathrm{Im}\,R F(J(\omega(\theta)), p) = \mathcal{R}(\mathrm{Im}(F \circ
J))(\theta, p)$ for line-integrable $F : \mathbb{R}^2 \to \mathbb{C}$. -/
theorem im_radonTransform_planarUnitNormal {F : EuclideanSpace ℝ (Fin 2) → ℂ} (θ p : ℝ)
    (hF : Integrable (fun s : ℝ ↦ F (planarEuclideanEquiv (planarRadonLinePoint θ p s))) volume) :
    (radonTransform F (planarEuclideanEquiv (planarUnitNormal θ)) p).im =
      planarRadonTransform (fun xy : ℝ × ℝ ↦ (F (planarEuclideanEquiv xy)).im) θ p := by
  rw [radonTransform_planarEuclideanEquiv_planarUnitNormal, planarRadonTransform_apply]
  exact (Complex.imCLM.integral_comp_comm hF).symm

/-- Complex decomposition $R F(J(\omega(\theta)), p) = \mathcal{R}(\mathrm{Re}(F \circ
J))(\theta, p) + i\,\mathcal{R}(\mathrm{Im}(F \circ J))(\theta, p)$ for line-integrable
$F : \mathbb{R}^2 \to \mathbb{C}$. -/
theorem radonTransform_planarUnitNormal_eq_re_add_im {F : EuclideanSpace ℝ (Fin 2) → ℂ} (θ p : ℝ)
    (hF : Integrable (fun s : ℝ ↦ F (planarEuclideanEquiv (planarRadonLinePoint θ p s))) volume) :
    radonTransform F (planarEuclideanEquiv (planarUnitNormal θ)) p =
      (planarRadonTransform (fun xy : ℝ × ℝ ↦ (F (planarEuclideanEquiv xy)).re) θ p : ℂ) +
        Complex.I *
          (planarRadonTransform (fun xy : ℝ × ℝ ↦ (F (planarEuclideanEquiv xy)).im) θ p : ℂ) := by
  have hre := re_radonTransform_planarUnitNormal θ p hF
  have him := im_radonTransform_planarUnitNormal θ p hF
  nth_rw 1 [← Complex.re_add_im (radonTransform F (planarEuclideanEquiv (planarUnitNormal θ)) p)]
  rw [hre, him, mul_comm Complex.I]

private lemma re_ofReal_mul_sub_I (a b c : ℝ) :
    ((a : ℂ) * ((b : ℂ) - Complex.I * (c : ℂ))).re = a * b := by
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma im_ofReal_mul_sub_I (a b c : ℝ) :
    ((a : ℂ) * ((b : ℂ) - Complex.I * (c : ℂ))).im = -(a * c) := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma exp_neg_I_mul_mul_eq (p ξ : ℝ) :
    Complex.exp (-Complex.I * (p : ℂ) * (ξ : ℂ)) =
      (Real.cos (ξ * p) : ℂ) - Complex.I * (Real.sin (ξ * p) : ℂ) := by
  have harg : -Complex.I * (p : ℂ) * (ξ : ℂ) = ((-(ξ * p) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma norm_exp_I_mul_le_one (c p ξ : ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * (p : ℂ) * (ξ : ℂ))‖ ≤ 1 := by
  have harg : (c : ℂ) * Complex.I * (p : ℂ) * (ξ : ℂ) = ((c * p * ξ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- For real-valued $h : \mathbb{R} \to \mathbb{R}$ and $\xi \in \mathbb{R}$, the oscillatory
integrand $p \mapsto h(p)\,e^{-ip\xi}$ is Lebesgue integrable over $\mathbb{R}$ if and only if
$h \in L^1(\mathbb{R})$. -/
theorem integrable_ofReal_mul_exp_neg_I_iff (h : ℝ → ℝ) (ξ : ℝ) :
    Integrable (fun p : ℝ ↦ (h p : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (ξ : ℂ))) volume ↔
      Integrable h volume := by
  constructor
  · intro hint
    have hpos_cont : Continuous fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (ξ : ℂ)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hpos_bdd : ∀ p : ℝ, ‖Complex.exp (Complex.I * (p : ℂ) * (ξ : ℂ))‖ ≤ 1 := fun p ↦ by
      simpa using norm_exp_I_mul_le_one 1 p ξ
    have hprod : Integrable (fun p : ℝ ↦ (h p : ℂ)) volume := by
      refine (hint.mul_bdd hpos_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall hpos_bdd)).congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [mul_assoc, ← Complex.exp_add]
      have hzero : -Complex.I * (p : ℂ) * (ξ : ℂ) + Complex.I * (p : ℂ) * (ξ : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero, mul_one]
    exact Complex.reCLM.integrable_comp hprod
  · intro hh
    have hneg_cont : Continuous fun p : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (ξ : ℂ)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hneg_bdd : ∀ p : ℝ, ‖Complex.exp (-Complex.I * (p : ℂ) * (ξ : ℂ))‖ ≤ 1 := fun p ↦ by
      simpa using norm_exp_I_mul_le_one (-1) p ξ
    exact (Complex.ofRealCLM.integrable_comp hh).mul_bdd hneg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hneg_bdd)

/-- If $h \in L^1(\mathbb{R})$, then $p \mapsto h(p)\cos(\xi p)$ is Lebesgue integrable over
$\mathbb{R}$ for every $\xi \in \mathbb{R}$. -/
theorem integrable_mul_cos_of_integrable {h : ℝ → ℝ} (hh : Integrable h volume) (ξ : ℝ) :
    Integrable (fun p : ℝ ↦ h p * Real.cos (ξ * p)) volume :=
  hh.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- If $h \in L^1(\mathbb{R})$, then $p \mapsto h(p)\sin(\xi p)$ is Lebesgue integrable over
$\mathbb{R}$ for every $\xi \in \mathbb{R}$. -/
theorem integrable_mul_sin_of_integrable {h : ℝ → ℝ} (hh : Integrable h volume) (ξ : ℝ) :
    Integrable (fun p : ℝ ↦ h p * Real.sin (ξ * p)) volume :=
  hh.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- Real part $\mathrm{Re}\,\widehat{h}_{\mathrm{ang}}(\xi) = \widehat{h}_{\cos}(\xi)$ for
$h \in L^1(\mathbb{R})$. -/
theorem re_angularFourier1D_ofReal {h : ℝ → ℝ} (hh : Integrable h volume) (ξ : ℝ) :
    (angularFourier1D (fun p : ℝ ↦ (h p : ℂ)) ξ).re = cosineFourierTransform1D h ξ := by
  have hint := (integrable_ofReal_mul_exp_neg_I_iff h ξ).mpr hh
  have hre : (∫ s : ℝ, (h s : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))).re =
      ∫ s : ℝ, ((h s : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [angularFourier1D_apply, cosineFourierTransform1D_apply, hre]
  congr 1 with p
  rw [exp_neg_I_mul_mul_eq, re_ofReal_mul_sub_I]

/-- Imaginary part $\mathrm{Im}\,\widehat{h}_{\mathrm{ang}}(\xi) = -\widehat{h}_{\sin}(\xi)$ for
$h \in L^1(\mathbb{R})$. -/
theorem im_angularFourier1D_ofReal {h : ℝ → ℝ} (hh : Integrable h volume) (ξ : ℝ) :
    (angularFourier1D (fun p : ℝ ↦ (h p : ℂ)) ξ).im = -sineFourierTransform1D h ξ := by
  have hint := (integrable_ofReal_mul_exp_neg_I_iff h ξ).mpr hh
  have him : (∫ s : ℝ, (h s : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))).im =
      ∫ s : ℝ, ((h s : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))).im :=
    (Complex.imCLM.integral_comp_comm hint).symm
  rw [angularFourier1D_apply, sineFourierTransform1D_apply, ← integral_neg, him]
  congr 1 with p
  rw [exp_neg_I_mul_mul_eq, im_ofReal_mul_sub_I]

/-- Euler trigonometric decomposition $\widehat{h}_{\mathrm{ang}}(\xi) =
\widehat{h}_{\cos}(\xi) - i\,\widehat{h}_{\sin}(\xi)$ of `angularFourier1D` for
$h \in L^1(\mathbb{R})$. -/
theorem angularFourier1D_ofReal_eq {h : ℝ → ℝ} (hh : Integrable h volume) (ξ : ℝ) :
    angularFourier1D (fun p : ℝ ↦ (h p : ℂ)) ξ =
      (cosineFourierTransform1D h ξ : ℂ) - Complex.I * (sineFourierTransform1D h ξ : ℂ) := by
  nth_rw 1 [← Complex.re_add_im (angularFourier1D (fun p : ℝ ↦ (h p : ℂ)) ξ)]
  rw [re_angularFourier1D_ofReal hh ξ, im_angularFourier1D_ofReal hh ξ]
  push_cast
  ring

/-- Even-parity specialization $\widehat{h}_{\mathrm{ang}}(\xi) = \widehat{h}_{\cos}(\xi)$ for
even $h \in L^1(\mathbb{R})$. -/
theorem angularFourier1D_ofReal_of_even {h : ℝ → ℝ} (hh : Integrable h volume)
    (heven : Function.Even h) (ξ : ℝ) :
    angularFourier1D (fun p : ℝ ↦ (h p : ℂ)) ξ = (cosineFourierTransform1D h ξ : ℂ) := by
  rw [angularFourier1D_ofReal_eq hh ξ, sineFourierTransform1D_of_even heven ξ]
  simp

/-- Odd-parity specialization $\widehat{h}_{\mathrm{ang}}(\xi) = -i\,\widehat{h}_{\sin}(\xi)$ for
odd $h \in L^1(\mathbb{R})$. -/
theorem angularFourier1D_ofReal_of_odd {h : ℝ → ℝ} (hh : Integrable h volume)
    (hodd : Function.Odd h) (ξ : ℝ) :
    angularFourier1D (fun p : ℝ ↦ (h p : ℂ)) ξ =
      -Complex.I * (sineFourierTransform1D h ξ : ℂ) := by
  rw [angularFourier1D_ofReal_eq hh ξ, cosineFourierTransform1D_of_odd hodd ξ]
  simp

private lemma integrable_ofReal_comp_planarEuclideanEquiv_symm {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ (f (planarEuclideanEquiv.symm v) : ℂ))
      volume := by
  have hf_eucl : Integrable (f ∘ planarEuclideanEquiv.symm) volume :=
    (measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hf
  exact Complex.ofRealCLM.integrable_comp hf_eucl

private lemma angularFourier1D_planarRadonTransform_eq {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (θ ξ : ℝ) :
    angularFourier1D (fun p : ℝ ↦ (planarRadonTransform f θ p : ℂ)) ξ =
      ∫ xy : ℝ × ℝ,
        (f xy : ℂ) *
          Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)) := by
  let ν := planarEuclideanEquiv (planarUnitNormal θ)
  have hν : ‖ν‖ = 1 := norm_planarEuclideanEquiv_planarUnitNormal θ
  have hF := integrable_ofReal_comp_planarEuclideanEquiv_symm hf
  have hbridge : (fun p : ℝ ↦ (planarRadonTransform f θ p : ℂ)) =
      radonTransform (fun v ↦ (f (planarEuclideanEquiv.symm v) : ℂ)) ν :=
    funext fun p ↦ (radonTransform_comp_planarEuclideanEquiv_symm f θ p).symm
  rw [hbridge, angularFourier1D_radonTransform ν hν hF ξ, angularFourierEuclidean_apply]
  let e := planarEuclideanEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_planarEuclideanEquiv
  rw [← hmp.integral_comp']
  congr 1 with xy
  have hsymm : planarEuclideanEquiv.symm (e xy) = xy :=
    planarEuclideanEquiv.symm_apply_apply xy
  have hinner : ⟪e xy, ξ • ν⟫_ℝ = ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) := by
    change ⟪planarEuclideanEquiv xy, ξ • planarEuclideanEquiv (planarUnitNormal θ)⟫_ℝ = _
    rw [inner_smul_right, inner_planarEuclideanEquiv_pair, planarUnitNormal_fst,
      planarUnitNormal_snd]
  rw [hsymm, hinner]

/-- For every $f \in L^1(\mathbb{R} \times \mathbb{R})$ and angle $\theta \in \mathbb{R}$, the
planar Radon profile $p \mapsto \mathcal{R}f(\theta, p)$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_planarRadonTransform {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) (θ : ℝ) :
    Integrable (planarRadonTransform f θ) volume := by
  have hrad := integrable_radonTransform (planarEuclideanEquiv (planarUnitNormal θ))
    (norm_planarEuclideanEquiv_planarUnitNormal θ)
    (integrable_ofReal_comp_planarEuclideanEquiv_symm hf)
  rw [funext (radonTransform_comp_planarEuclideanEquiv_symm f θ)] at hrad
  exact Complex.reCLM.integrable_comp hrad

private lemma integrable_ofReal_mul_exp_planar_inner {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (θ ξ : ℝ) :
    Integrable (fun xy : ℝ × ℝ ↦
      (f xy : ℂ) *
        Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)))
      volume := by
  have hcont : Continuous fun xy : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)) :=
    by fun_prop
  have hbdd : ∀ xy : ℝ × ℝ,
      ‖Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))‖ ≤
        1 := fun xy ↦ by
    have harg : -Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ) =
        ((-(ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  exact (Complex.ofRealCLM.integrable_comp hf).mul_bdd hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbdd)

private lemma exp_neg_I_planar_inner_eq (θ ξ : ℝ) (xy : ℝ × ℝ) :
    Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)) =
      (Real.cos (ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℂ) -
        Complex.I * (Real.sin (ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℂ) := by
  have harg : -Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ) =
      -Complex.I * ((xy.1 * Real.cos θ + xy.2 * Real.sin θ : ℝ) : ℂ) * (ξ : ℂ) := by
    push_cast
    ring
  rw [harg, exp_neg_I_mul_mul_eq]

/-- General-angle two-dimensional cosine Fourier projection-slice theorem: for
$f \in L^1(\mathbb{R} \times \mathbb{R})$,
$\widehat{(\mathcal{R}f(\theta, \cdot))}_{\cos}(\xi) =
\int_{\mathbb{R} \times \mathbb{R}} f(x, y)\cos(\xi(x\cos\theta + y\sin\theta))\,d(x, y)$. -/
theorem cosineFourierTransform1D_planarRadonTransform {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (θ ξ : ℝ) :
    cosineFourierTransform1D (planarRadonTransform f θ) ξ =
      ∫ xy : ℝ × ℝ, f xy * Real.cos (ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) := by
  have hre : (∫ xy : ℝ × ℝ,
      (f xy : ℂ) *
        Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))).re =
      ∫ xy : ℝ × ℝ,
        ((f xy : ℂ) *
          Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))).re :=
    (Complex.reCLM.integral_comp_comm (integrable_ofReal_mul_exp_planar_inner hf θ ξ)).symm
  rw [← re_angularFourier1D_ofReal (integrable_planarRadonTransform hf θ) ξ,
    angularFourier1D_planarRadonTransform_eq hf θ ξ, hre]
  congr 1 with xy
  rw [exp_neg_I_planar_inner_eq, re_ofReal_mul_sub_I]

/-- General-angle two-dimensional sine Fourier projection-slice theorem: for
$f \in L^1(\mathbb{R} \times \mathbb{R})$,
$\widehat{(\mathcal{R}f(\theta, \cdot))}_{\sin}(\xi) =
\int_{\mathbb{R} \times \mathbb{R}} f(x, y)\sin(\xi(x\cos\theta + y\sin\theta))\,d(x, y)$. -/
theorem sineFourierTransform1D_planarRadonTransform {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (θ ξ : ℝ) :
    sineFourierTransform1D (planarRadonTransform f θ) ξ =
      ∫ xy : ℝ × ℝ, f xy * Real.sin (ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) := by
  have him := im_angularFourier1D_ofReal (integrable_planarRadonTransform hf θ) ξ
  have him_int : (∫ xy : ℝ × ℝ,
      (f xy : ℂ) *
        Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))).im =
      ∫ xy : ℝ × ℝ,
        ((f xy : ℂ) *
          Complex.exp (-Complex.I * ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))).im :=
    (Complex.imCLM.integral_comp_comm (integrable_ofReal_mul_exp_planar_inner hf θ ξ)).symm
  rw [angularFourier1D_planarRadonTransform_eq hf θ ξ, him_int] at him
  have hneg : (∫ xy : ℝ × ℝ,
      ((f xy : ℂ) *
        Complex.exp (-Complex.I *
          ((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))).im) =
      -(∫ xy : ℝ × ℝ, f xy * Real.sin (ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ))) := by
    rw [← integral_neg]
    congr 1 with xy
    rw [exp_neg_I_planar_inner_eq, im_ofReal_mul_sub_I]
  linarith

end PlanarHyperplaneUnification

end MeasureTheory
