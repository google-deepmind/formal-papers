module

public import PaperLib.Geometry.Hyperbolic.TriangleExistence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import TauCeti.Geometry.Sphere.Equator

import Mathlib.Analysis.Convex.Deriv

/-!
# Spherical Lambert (Trirectangular) Quadrilaterals

Intrinsic spherical geometry and analytic meridian profiles of trirectangular (Ibn al-Haytham–
Lambert) quadrilaterals on unit spheres `Metric.sphere (0 : E) 1`, with explicit coordinate
realization on $S^2 \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) and radius-$R$ rescaling.

## Main declarations

- `InnerProductGeometry.IsSphericalLambertQuad`, `InnerProductGeometry.isSphericalLambertQuad_def`,
  `InnerProductGeometry.isSphericalLambertQuad_iff`,
  `InnerProductGeometry.IsSphericalLambertQuad.swap`,
  `InnerProductGeometry.sphericalAngle_eq_pi_div_two_iff`: trirectangular spherical quadrilateral
  predicate on `Metric.sphere (0 : E) 1` and its right-angle inner-product characterization.
- `InnerProductGeometry.sphericalLambertHeight`, `InnerProductGeometry.sphericalLambertSummitDist`,
  `InnerProductGeometry.sphericalLambertFourthAngle`,
  `InnerProductGeometry.sphericalSummitDroppedMeridian`: closed-form meridian height
  $h(a, x) = \arctan(\tan a \cos x)$, summit arc length, obtuse fourth angle
  $\varphi(a, x) = \arccos(-\sin a \sin x)$, and radius-$R$ rescaled meridian profile.
- `InnerProductGeometry.sphericalLambertHeight_lt`,
  `InnerProductGeometry.sphericalLambertSummitDist_lt`,
  `InnerProductGeometry.pi_div_two_lt_sphericalLambertFourthAngle`,
  `InnerProductGeometry.sphericalLambertFourthAngle_lt_pi`: strict opposite-side dominance
  ($h(a, x) < a$, $d(A, D) < x$) and strict obtuseness $\varphi(a, x) \in (\pi / 2, \pi)$.
- `InnerProductGeometry.strictAntiOn_sphericalLambertHeight`,
  `InnerProductGeometry.strictConcaveOn_sphericalLambertHeight`,
  `InnerProductGeometry.sphericalLambertHeight_sub_lt_sub_of_eq_step`,
  `InnerProductGeometry.strictAntiOn_sphericalSummitDroppedMeridian`,
  `InnerProductGeometry.strictConcaveOn_sphericalSummitDroppedMeridian`,
  `InnerProductGeometry.sphericalSummitDroppedMeridian_sub_lt_sub_of_eq_step`,
  `InnerProductGeometry.strictMonoOn_sphericalLambertFourthAngle`: strict meridian decrease,
  strict concavity ($h''(x) < 0$), strictly increasing equal-step drops, and strict monotonicity
  of the obtuse fourth angle on $[0, \pi / 2]$.
- `InnerProductGeometry.sphericalLambertVertexA`, `InnerProductGeometry.sphericalLambertVertexB`,
  `InnerProductGeometry.sphericalLambertVertexC`, `InnerProductGeometry.sphericalLambertVertexD`,
  `InnerProductGeometry.isSphericalLambertQuad_model`,
  `InnerProductGeometry.sphericalAngle_sphericalLambertModel_fourth`,
  `InnerProductGeometry.cos_sphericalAngle_sphericalLambertModel_fourth`: explicit 2-parameter
  spherical Lambert quadrilateral model on $S^2$ with exact side lengths and fourth-angle formula.
- `InnerProductGeometry.sphericalLambertBaseNormal`,
  `InnerProductGeometry.sphericalLambertSummitNormal`,
  `InnerProductGeometry.sphericalLambert_summit_equator_double_intersection`: quadrant meridian
  vanishing and antipodal double intersection of the summit great circle with the equator at
  $(0, 1, 0)$ and $(0, -1, 0)$.
- `InnerProductGeometry.isSphericalLambertQuad_pi_div_four`,
  `InnerProductGeometry.sphericalAngle_pi_div_four_fourth`,
  `InnerProductGeometry.exists_isSphericalLambertQuad_fourthAngle_two_pi_div_three`,
  `InnerProductGeometry.not_isSphericalLambertQuad_witness`: concrete positive ($a = x = \pi / 4$,
  fourth angle $2\pi / 3$) and nondegenerate negative witnesses on $S^2$.
-/

public section

open Real Set
open scoped InnerProductSpace

namespace InnerProductGeometry

/-! ### General spherical Lambert quadrilaterals on a unit sphere -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadruple `(A, B, C, D)` on `Metric.sphere (0 : E) 1` is a **spherical Lambert
(trirectangular) quadrilateral** if its four consecutive edges are nondegenerate (`|⟪u, v⟫| < 1`)
and the interior spherical angles at `A`, `B`, and `C` equal `π / 2`. -/
@[expose] def IsSphericalLambertQuad (A B C D : Metric.sphere (0 : E) 1) : Prop :=
  |inner ℝ A.val B.val| < 1 ∧ |inner ℝ B.val C.val| < 1 ∧
  |inner ℝ C.val D.val| < 1 ∧ |inner ℝ D.val A.val| < 1 ∧
  sphericalAngle D A B = π / 2 ∧
  sphericalAngle A B C = π / 2 ∧
  sphericalAngle B C D = π / 2

/-- Definitional unfolding of `InnerProductGeometry.IsSphericalLambertQuad`. -/
theorem isSphericalLambertQuad_def (A B C D : Metric.sphere (0 : E) 1) :
    IsSphericalLambertQuad A B C D =
      (|inner ℝ A.val B.val| < 1 ∧ |inner ℝ B.val C.val| < 1 ∧
        |inner ℝ C.val D.val| < 1 ∧ |inner ℝ D.val A.val| < 1 ∧
        sphericalAngle D A B = π / 2 ∧
        sphericalAngle A B C = π / 2 ∧
        sphericalAngle B C D = π / 2) := rfl

@[simp, grind =]
theorem isSphericalLambertQuad_iff {A B C D : Metric.sphere (0 : E) 1} :
    IsSphericalLambertQuad A B C D ↔
      |inner ℝ A.val B.val| < 1 ∧ |inner ℝ B.val C.val| < 1 ∧
      |inner ℝ C.val D.val| < 1 ∧ |inner ℝ D.val A.val| < 1 ∧
      sphericalAngle D A B = π / 2 ∧
      sphericalAngle A B C = π / 2 ∧
      sphericalAngle B C D = π / 2 := Iff.rfl

/-- Exchanging `A` and `C` preserves `InnerProductGeometry.IsSphericalLambertQuad`. -/
theorem IsSphericalLambertQuad.swap {A B C D : Metric.sphere (0 : E) 1}
    (h : IsSphericalLambertQuad A B C D) : IsSphericalLambertQuad C B A D := by
  obtain ⟨hab, hbc, hcd, hda, hA, hB, hC⟩ := isSphericalLambertQuad_iff.mp h
  refine isSphericalLambertQuad_iff.mpr
    ⟨by rwa [real_inner_comm], by rwa [real_inner_comm], by rwa [real_inner_comm],
      by rwa [real_inner_comm], by rwa [sphericalAngle_comm], by rwa [sphericalAngle_comm],
      by rwa [sphericalAngle_comm]⟩

private lemma norm_tangent_proj_sq {u v : Metric.sphere (0 : E) 1} :
    ‖v.val - inner ℝ u.val v.val • u.val‖ ^ 2 = 1 - inner ℝ u.val v.val ^ 2 := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, real_inner_comm v.val u.val,
    hu, hv, mul_one, sq_abs]
  ring

private lemma inner_tangent_proj {u v w : Metric.sphere (0 : E) 1} :
    inner ℝ (v.val - inner ℝ u.val v.val • u.val) (w.val - inner ℝ u.val w.val • u.val) =
      inner ℝ v.val w.val - inner ℝ u.val v.val * inner ℝ u.val w.val := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, real_inner_comm v.val u.val]
  ring

private lemma norm_tangent_proj_pos {u v : Metric.sphere (0 : E) 1}
    (huv : |inner ℝ u.val v.val| < 1) : 0 < ‖v.val - inner ℝ u.val v.val • u.val‖ := by
  have hsq : inner ℝ u.val v.val ^ 2 < 1 := by
    nlinarith [sq_abs (inner ℝ u.val v.val), abs_nonneg (inner ℝ u.val v.val)]
  have hpos : 0 < ‖v.val - inner ℝ u.val v.val • u.val‖ ^ 2 := by
      rw [norm_tangent_proj_sq]; linarith
  nlinarith [norm_nonneg (v.val - inner ℝ u.val v.val • u.val)]

/-- For nondegenerate spherical edges `uv` and `uw` on `Metric.sphere (0 : E) 1`, the spherical
angle at `u` is a right angle if and only if `⟪v, w⟫ = ⟪u, v⟫ * ⟪u, w⟫`. -/
theorem sphericalAngle_eq_pi_div_two_iff {u v w : Metric.sphere (0 : E) 1}
    (huv : |inner ℝ u.val v.val| < 1) (huw : |inner ℝ u.val w.val| < 1) :
    sphericalAngle v u w = π / 2 ↔
        inner ℝ v.val w.val = inner ℝ u.val v.val * inner ℝ u.val w.val := by
  have hpv := norm_tangent_proj_pos huv
  have hpw := norm_tangent_proj_pos huw
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg cos h
    rw [sphericalAngle_def, cos_angle, cos_pi_div_two, inner_tangent_proj] at hc
    linarith [(div_eq_zero_iff.mp hc).resolve_right (mul_pos hpv hpw).ne']
  · rw [sphericalAngle_def, InnerProductGeometry.angle, inner_tangent_proj, h, sub_self,
      zero_div, arccos_zero]

end General

/-! ### Analytic profiles, concavity, superlinear drops, and radius-$R$ rescaling -/

section Profiles

private lemma cos_lt_one_of_mem_Ioo {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < π / 2) : cos t < 1 := by
  rw [← cos_zero]
  exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨ht₀.le, by linarith⟩ ht₀

private lemma sub_lt_sub_of_strictConcaveOn {f : ℝ → ℝ} {b x₁ x₂ x₃ : ℝ}
    (hconc : StrictConcaveOn ℝ (Icc 0 b) f)
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hx₃ : x₃ ≤ b)
    (hstep : x₂ - x₁ = x₃ - x₂) : f x₁ - f x₂ < f x₂ - f x₃ := by
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₃ = x₂ := by simp only [smul_eq_mul]; linarith
  have h := hconc.2 ⟨hx₁, by linarith⟩ ⟨by linarith, hx₃⟩ (by linarith)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rw [hmid] at h
  simp only [smul_eq_mul] at h
  linarith

/-- Meridian height $h(a, x) = \arctan(\tan a \cos x)$ opposite side $a$ at equatorial base $x$
on the unit sphere. -/
@[expose] noncomputable def sphericalLambertHeight (a x : ℝ) : ℝ :=
  arctan (tan a * cos x)

/-- Definitional unfolding of `InnerProductGeometry.sphericalLambertHeight`. -/
theorem sphericalLambertHeight_def (a x : ℝ) :
    sphericalLambertHeight a x = arctan (tan a * cos x) := rfl

@[simp, grind =]
theorem sphericalLambertHeight_zero_left (x : ℝ) : sphericalLambertHeight 0 x = 0 := by
  simp [sphericalLambertHeight_def]

@[simp, grind =]
theorem sphericalLambertHeight_zero_right {a : ℝ} (ha₀ : -(π / 2) < a) (ha₁ : a < π / 2) :
    sphericalLambertHeight a 0 = a := by
  rw [sphericalLambertHeight_def, cos_zero, mul_one, arctan_tan ha₀ ha₁]

@[simp, grind =]
theorem sphericalLambertHeight_pi_div_two (a : ℝ) : sphericalLambertHeight a (π / 2) = 0 := by
  simp [sphericalLambertHeight_def]

@[simp, grind =]
theorem sphericalLambertHeight_neg_pi_div_two (a : ℝ) :
    sphericalLambertHeight a (-(π / 2)) = 0 := by
  simp [sphericalLambertHeight_def]

/-- Tangent identity $\tan(h(a, x)) = \tan a \cos x$. -/
theorem tan_sphericalLambertHeight (a x : ℝ) :
    tan (sphericalLambertHeight a x) = tan a * cos x := tan_arctan _

/-- Sine-cosine relation $\sin(h(a, x)) \cos a = \sin a \cos(h(a, x)) \cos x$ for
$\cos a \neq 0$. -/
theorem sin_sphericalLambertHeight_mul_cos {a : ℝ} (ha : cos a ≠ 0) (x : ℝ) :
    sin (sphericalLambertHeight a x) * cos a =
      sin a * cos (sphericalLambertHeight a x) * cos x := by
  have hch : cos (sphericalLambertHeight a x) ≠ 0 := (cos_arctan_pos _).ne'
  have htan := tan_sphericalLambertHeight a x
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos] at htan
  have hmul : sin (sphericalLambertHeight a x) / cos (sphericalLambertHeight a x) *
      (cos (sphericalLambertHeight a x) * cos a) =
      (sin a / cos a * cos x) * (cos (sphericalLambertHeight a x) * cos a) := by rw [htan]
  field_simp [ha, hch] at hmul
  linarith

/-- For $a, x \in (0, \pi / 2)$, the meridian height $h(a, x)$ is strictly positive. -/
theorem sphericalLambertHeight_pos {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    0 < sphericalLambertHeight a x := by
  have hta := tan_pos_of_pos_of_lt_pi_div_two ha₀ ha₁
  have hcx := cos_pos_of_mem_Ioo ⟨by linarith, hx₁⟩
  rw [sphericalLambertHeight_def, ← arctan_zero]
  exact arctan_strictMono (mul_pos hta hcx)

/-- **Opposite-Side Dominance (Meridian)**: for $a, x \in (0, \pi / 2)$, $h(a, x) < a$. -/
theorem sphericalLambertHeight_lt {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    sphericalLambertHeight a x < a := by
  have hta := tan_pos_of_pos_of_lt_pi_div_two ha₀ ha₁
  have hcx := cos_lt_one_of_mem_Ioo hx₀ hx₁
  rw [sphericalLambertHeight_def]
  calc arctan (tan a * cos x)
      < arctan (tan a) := arctan_strictMono (by nlinarith)
    _ = a := arctan_tan (by linarith) ha₁

/-- For $a, x \in (0, \pi / 2)$, the meridian height $h(a, x)$ lies in $(0, a)$. -/
theorem sphericalLambertHeight_mem_Ioo {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    sphericalLambertHeight a x ∈ Ioo 0 a :=
  ⟨sphericalLambertHeight_pos ha₀ ha₁ hx₀ hx₁, sphericalLambertHeight_lt ha₀ ha₁ hx₀ hx₁⟩

/-- Geodesic summit length $\arccos(\cos x / \sqrt{1 - \sin^2 a \sin^2 x})$ of a spherical
Lambert quadrilateral on the unit sphere with meridian $a$ and equatorial base $x$. -/
@[expose] noncomputable def sphericalLambertSummitDist (a x : ℝ) : ℝ :=
  arccos (cos x / √(1 - sin a ^ 2 * sin x ^ 2))

/-- Definitional unfolding of `InnerProductGeometry.sphericalLambertSummitDist`. -/
theorem sphericalLambertSummitDist_def (a x : ℝ) :
    sphericalLambertSummitDist a x = arccos (cos x / √(1 - sin a ^ 2 * sin x ^ 2)) := rfl

@[simp, grind =]
theorem sphericalLambertSummitDist_zero_right (a : ℝ) : sphericalLambertSummitDist a 0 = 0 := by
  simp [sphericalLambertSummitDist_def]

@[simp, grind =]
theorem sphericalLambertSummitDist_pi_div_two (a : ℝ) :
    sphericalLambertSummitDist a (π / 2) = π / 2 := by
  simp [sphericalLambertSummitDist_def]

private lemma one_sub_sin_sq_mul_sin_sq_pos {a : ℝ} (ha₀ : -(π / 2) < a) (ha₁ : a < π / 2)
    (x : ℝ) : 0 < 1 - sin a ^ 2 * sin x ^ 2 := by
  have hca := cos_pos_of_mem_Ioo ⟨ha₀, ha₁⟩
  have h1 : sin a ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq a]
  nlinarith [sin_sq_le_one x, sq_nonneg (sin a), sq_nonneg (sin x)]

private lemma cos_div_sqrt_mem_Ioo {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    cos x < cos x / √(1 - sin a ^ 2 * sin x ^ 2) ∧
      cos x / √(1 - sin a ^ 2 * sin x ^ 2) < 1 := by
  have hsa := sin_pos_of_pos_of_lt_pi ha₀ (by linarith)
  have hca := cos_pos_of_mem_Ioo ⟨by linarith, ha₁⟩
  have hsx := sin_pos_of_pos_of_lt_pi hx₀ (by linarith)
  have hcx := cos_pos_of_mem_Ioo ⟨by linarith, hx₁⟩
  have hrad := one_sub_sin_sq_mul_sin_sq_pos (by linarith) ha₁ x
  have hrad_lt : 1 - sin a ^ 2 * sin x ^ 2 < 1 := by
    have : 0 < sin a ^ 2 * sin x ^ 2 := mul_pos (sq_pos_of_pos hsa) (sq_pos_of_pos hsx)
    linarith
  have hsqrt_pos : 0 < √(1 - sin a ^ 2 * sin x ^ 2) := sqrt_pos.mpr hrad
  have hsqrt_lt : √(1 - sin a ^ 2 * sin x ^ 2) < 1 :=
    (sqrt_lt_sqrt hrad.le hrad_lt).trans_eq sqrt_one
  have hcx_lt_sqrt : cos x < √(1 - sin a ^ 2 * sin x ^ 2) := by
    have hsq : cos x ^ 2 < 1 - sin a ^ 2 * sin x ^ 2 := by
      have h1 : sin a ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq a]
      have h2 : cos x ^ 2 = 1 - sin x ^ 2 := by linarith [sin_sq_add_cos_sq x]
      nlinarith [sq_pos_of_pos hsx]
    rw [← sqrt_sq hcx.le]
    exact sqrt_lt_sqrt (sq_nonneg _) hsq
  exact ⟨(lt_div_iff₀ hsqrt_pos).mpr (by nlinarith), (div_lt_one hsqrt_pos).mpr hcx_lt_sqrt⟩

/-- For $a, x \in (0, \pi / 2)$, the geodesic summit length is strictly positive. -/
theorem sphericalLambertSummitDist_pos {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    0 < sphericalLambertSummitDist a x := by
  have hcx := cos_pos_of_mem_Ioo ⟨by linarith, hx₁⟩
  obtain ⟨h1, h2⟩ := cos_div_sqrt_mem_Ioo ha₀ ha₁ hx₀ hx₁
  rw [sphericalLambertSummitDist_def, ← arccos_one]
  exact arccos_lt_arccos (by linarith) h2 le_rfl

/-- **Opposite-Side Dominance (Summit)**: for $a, x \in (0, \pi / 2)$, the geodesic summit length
is strictly shorter than the equatorial base $x$. -/
theorem sphericalLambertSummitDist_lt {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    sphericalLambertSummitDist a x < x := by
  obtain ⟨h1, h2⟩ := cos_div_sqrt_mem_Ioo ha₀ ha₁ hx₀ hx₁
  rw [sphericalLambertSummitDist_def]
  calc arccos (cos x / √(1 - sin a ^ 2 * sin x ^ 2))
      < arccos (cos x) := arccos_lt_arccos (neg_one_le_cos x) h1 h2.le
    _ = x := arccos_cos hx₀.le (by linarith)

/-- Fourth (obtuse) interior angle $\varphi(a, x) = \arccos(-\sin a \sin x)$ of a spherical
Lambert quadrilateral with meridian $a$ and equatorial base $x$ on the unit sphere. -/
@[expose] noncomputable def sphericalLambertFourthAngle (a x : ℝ) : ℝ :=
  arccos (-sin a * sin x)

/-- Definitional unfolding of `InnerProductGeometry.sphericalLambertFourthAngle`. -/
theorem sphericalLambertFourthAngle_def (a x : ℝ) :
    sphericalLambertFourthAngle a x = arccos (-sin a * sin x) := rfl

@[simp, grind =]
theorem sphericalLambertFourthAngle_zero_left (x : ℝ) :
    sphericalLambertFourthAngle 0 x = π / 2 := by simp [sphericalLambertFourthAngle_def]

@[simp, grind =]
theorem sphericalLambertFourthAngle_zero_right (a : ℝ) :
    sphericalLambertFourthAngle a 0 = π / 2 := by simp [sphericalLambertFourthAngle_def]

private lemma neg_sin_mul_sin_mem_Icc (a x : ℝ) : -sin a * sin x ∈ Icc (-1) 1 := by
  have h1 : |sin a * sin x| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_sin_le_one a, abs_sin_le_one x, abs_nonneg (sin a), abs_nonneg (sin x)]
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  exact ⟨by linarith, by linarith⟩

/-- Cosine of the spherical Lambert fourth angle: $\cos(\varphi(a, x)) = -\sin a \sin x$. -/
theorem cos_sphericalLambertFourthAngle (a x : ℝ) :
    cos (sphericalLambertFourthAngle a x) = -sin a * sin x :=
  cos_arccos (neg_sin_mul_sin_mem_Icc a x).1 (neg_sin_mul_sin_mem_Icc a x).2

/-- **Strict Obtuseness of the Fourth Angle**: for $a, x \in (0, \pi / 2)$,
$\pi / 2 < \varphi(a, x)$. -/
theorem pi_div_two_lt_sphericalLambertFourthAngle {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    π / 2 < sphericalLambertFourthAngle a x := by
  have hsa := sin_pos_of_pos_of_lt_pi ha₀ (by linarith)
  have hsx := sin_pos_of_pos_of_lt_pi hx₀ (by linarith)
  rw [sphericalLambertFourthAngle_def, ← arccos_zero]
  exact arccos_lt_arccos (neg_sin_mul_sin_mem_Icc a x).1 (by nlinarith) (by norm_num)

/-- For $a, x \in (0, \pi / 2)$, the fourth angle strictly precedes $\pi$. -/
theorem sphericalLambertFourthAngle_lt_pi {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    sphericalLambertFourthAngle a x < π := by
  have hsa : sin a < 1 := by
    rw [← sin_pi_div_two]
    exact strictMonoOn_sin ⟨by linarith, ha₁.le⟩ ⟨by linarith, le_rfl⟩ ha₁
  have hsx := sin_pos_of_pos_of_lt_pi hx₀ (by linarith)
  have hsx1 := sin_le_one x
  rw [sphericalLambertFourthAngle_def, ← arccos_neg_one]
  exact arccos_lt_arccos le_rfl (by nlinarith) (neg_sin_mul_sin_mem_Icc a x).2

/-- **Strict Monotonicity of the Obtuse Fourth Angle**: for $a \in (0, \pi / 2)$,
$x \mapsto \arccos(-\sin a \sin x)$ is strictly increasing on $[0, \pi / 2]$. -/
theorem strictMonoOn_sphericalLambertFourthAngle {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < π / 2) :
    StrictMonoOn (sphericalLambertFourthAngle a) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have hsa := sin_pos_of_pos_of_lt_pi ha₀ (by linarith)
  have hsin := strictMonoOn_sin ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
  exact arccos_lt_arccos (neg_sin_mul_sin_mem_Icc a y).1 (by nlinarith)
    (neg_sin_mul_sin_mem_Icc a x).2

/-- **Strict Meridian Decrease**: for $a \in (0, \pi / 2)$, $x \mapsto h(a, x)$ is strictly
decreasing on $[0, \pi / 2]$. -/
theorem strictAntiOn_sphericalLambertHeight {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < π / 2) :
    StrictAntiOn (sphericalLambertHeight a) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have hta := tan_pos_of_pos_of_lt_pi_div_two ha₀ ha₁
  have hcos := strictAntiOn_cos ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy
  exact arctan_strictMono (mul_lt_mul_of_pos_left hcos hta)

/-- First derivative of $x \mapsto h(a, x) = \arctan(\tan a \cos x)$. -/
theorem hasDerivAt_sphericalLambertHeight (a x : ℝ) :
    HasDerivAt (sphericalLambertHeight a)
      (-(tan a * sin x) / (1 + (tan a * cos x) ^ 2)) x := by
  have h1 : HasDerivAt (fun t ↦ tan a * cos t) (tan a * (-sin x)) x :=
    (hasDerivAt_cos x).const_mul (tan a)
  have h2 : HasDerivAt (arctan ∘ fun t ↦ tan a * cos t)
      (1 / (1 + (tan a * cos x) ^ 2) * (tan a * (-sin x))) x :=
    (hasDerivAt_arctan (tan a * cos x)).comp x h1
  have hfun : sphericalLambertHeight a = arctan ∘ fun t ↦ tan a * cos t := rfl
  rw [hfun]
  convert h2 using 1
  ring

/-- Second derivative of $x \mapsto h(a, x) = \arctan(\tan a \cos x)$. -/
theorem hasDerivAt_deriv_sphericalLambertHeight (a x : ℝ) :
    HasDerivAt (deriv (sphericalLambertHeight a))
      (-(tan a * cos x * (1 + tan a ^ 2 * (1 + sin x ^ 2))) /
        (1 + (tan a * cos x) ^ 2) ^ 2) x := by
  have hderiv : deriv (sphericalLambertHeight a) =
      fun t ↦ -(tan a * sin t) / (1 + (tan a * cos t) ^ 2) :=
    funext fun t ↦ (hasDerivAt_sphericalLambertHeight a t).deriv
  rw [hderiv]
  have hden_pos : 0 < 1 + (tan a * cos x) ^ 2 := by positivity
  have hnum : HasDerivAt (fun t ↦ -(tan a * sin t)) (-(tan a * cos x)) x :=
    ((hasDerivAt_sin x).const_mul (tan a)).neg
  have hden : HasDerivAt (fun t ↦ 1 + (tan a * cos t) ^ 2)
      (2 * (tan a * cos x) * (tan a * (-sin x))) x := by
    have hsq := ((hasDerivAt_cos x).const_mul (tan a)).pow 2
    simpa [pow_one] using hsq.const_add 1
  convert hnum.div hden hden_pos.ne' using 1
  congr 1
  linear_combination (tan a ^ 3 * cos x) * sin_sq_add_cos_sq x

/-- **Strict Meridian Concavity**: for $a \in (0, \pi / 2)$, the meridian height
$x \mapsto \arctan(\tan a \cos x)$ is strictly concave on $[0, \pi / 2]$. -/
theorem strictConcaveOn_sphericalLambertHeight {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < π / 2) :
    StrictConcaveOn ℝ (Icc 0 (π / 2)) (sphericalLambertHeight a) := by
  have hta := tan_pos_of_pos_of_lt_pi_div_two ha₀ ha₁
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (π / 2))
    (continuous_arctan.comp (continuous_const.mul continuous_cos)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hcx := cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
  change deriv (deriv (sphericalLambertHeight a)) x < 0
  rw [(hasDerivAt_deriv_sphericalLambertHeight a x).deriv]
  have hnum : 0 < tan a * cos x * (1 + tan a ^ 2 * (1 + sin x ^ 2)) := by positivity
  have hden : 0 < (1 + (tan a * cos x) ^ 2) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- **Superlinear Meridian Drop**: for $a \in (0, \pi / 2)$ and equal steps
$0 \le x_1 < x_2 < x_3 \le \pi / 2$, $h(a, x_1) - h(a, x_2) < h(a, x_2) - h(a, x_3)$. -/
theorem sphericalLambertHeight_sub_lt_sub_of_eq_step {a x₁ x₂ x₃ : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2)
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hx₃ : x₃ ≤ π / 2)
    (hstep : x₂ - x₁ = x₃ - x₂) :
    sphericalLambertHeight a x₁ - sphericalLambertHeight a x₂ <
      sphericalLambertHeight a x₂ - sphericalLambertHeight a x₃ :=
  sub_lt_sub_of_strictConcaveOn (strictConcaveOn_sphericalLambertHeight ha₀ ha₁)
    hx₁ hx₁₂ hx₂₃ hx₃ hstep

/-- Radius-$R$ rescaled spherical Lambert meridian height $R \cdot h(a / R, x / R)$ on a sphere
of radius $R > 0$. -/
@[expose] noncomputable def sphericalSummitDroppedMeridian (R a x : ℝ) : ℝ :=
  R * sphericalLambertHeight (a / R) (x / R)

/-- Definitional unfolding of `InnerProductGeometry.sphericalSummitDroppedMeridian`. -/
theorem sphericalSummitDroppedMeridian_def (R a x : ℝ) :
    sphericalSummitDroppedMeridian R a x = R * sphericalLambertHeight (a / R) (x / R) := rfl

@[simp, grind =]
theorem sphericalSummitDroppedMeridian_zero_radius (a x : ℝ) :
    sphericalSummitDroppedMeridian 0 a x = 0 := by simp [sphericalSummitDroppedMeridian_def]

@[simp, grind =]
theorem sphericalSummitDroppedMeridian_one (a x : ℝ) :
    sphericalSummitDroppedMeridian 1 a x = sphericalLambertHeight a x := by
  simp [sphericalSummitDroppedMeridian_def]

@[simp, grind =]
theorem sphericalSummitDroppedMeridian_zero {R a : ℝ} (hR : 0 < R)
    (ha₀ : -(π * R / 2) < a) (ha₁ : a < π * R / 2) :
    sphericalSummitDroppedMeridian R a 0 = a := by
  rw [sphericalSummitDroppedMeridian_def, zero_div,
    sphericalLambertHeight_zero_right ((lt_div_iff₀ hR).mpr (by linarith))
      ((div_lt_iff₀ hR).mpr (by linarith)), mul_div_cancel₀ _ hR.ne']

@[simp, grind =]
theorem sphericalSummitDroppedMeridian_pi_mul_div_two {R : ℝ} (hR : 0 < R) (a : ℝ) :
    sphericalSummitDroppedMeridian R a (π * R / 2) = 0 := by
  have hdiv : π * R / 2 / R = π / 2 := by field_simp [hR.ne']
  rw [sphericalSummitDroppedMeridian_def, hdiv, sphericalLambertHeight_pi_div_two, mul_zero]

/-- Strict decrease of the radius-$R$ meridian profile on $[0, \pi R / 2]$. -/
theorem strictAntiOn_sphericalSummitDroppedMeridian {R a : ℝ} (hR : 0 < R)
    (ha₀ : 0 < a) (ha₁ : a < π * R / 2) :
    StrictAntiOn (sphericalSummitDroppedMeridian R a) (Icc 0 (π * R / 2)) := by
  intro x hx y hy hxy
  have hanti := strictAntiOn_sphericalLambertHeight (div_pos ha₀ hR)
    ((div_lt_iff₀ hR).mpr (by linarith))
    ⟨div_nonneg hx.1 hR.le, (div_le_iff₀ hR).mpr (by linarith [hx.2])⟩
    ⟨div_nonneg hy.1 hR.le, (div_le_iff₀ hR).mpr (by linarith [hy.2])⟩
    (div_lt_div_of_pos_right hxy hR)
  exact mul_lt_mul_of_pos_left hanti hR

/-- Strict concavity of the radius-$R$ meridian profile on $[0, \pi R / 2]$. -/
theorem strictConcaveOn_sphericalSummitDroppedMeridian {R a : ℝ} (hR : 0 < R)
    (ha₀ : 0 < a) (ha₁ : a < π * R / 2) :
    StrictConcaveOn ℝ (Icc 0 (π * R / 2)) (sphericalSummitDroppedMeridian R a) := by
  have hconc := strictConcaveOn_sphericalLambertHeight (div_pos ha₀ hR)
    ((div_lt_iff₀ hR).mpr (by linarith))
  refine ⟨convex_Icc 0 (π * R / 2), fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have h := hconc.2 ⟨div_nonneg hx.1 hR.le, (div_le_iff₀ hR).mpr (by linarith [hx.2])⟩
    ⟨div_nonneg hy.1 hR.le, (div_le_iff₀ hR).mpr (by linarith [hy.2])⟩
    (fun heq ↦ hxy ((div_left_inj₀ hR.ne').mp heq)) hu hv huv
  simp only [sphericalSummitDroppedMeridian_def, smul_eq_mul] at h ⊢
  rw [show (u * x + v * y) / R = u * (x / R) + v * (y / R) by ring]
  nlinarith

/-- Superlinear equal-step meridian drops on a sphere of radius $R > 0$. -/
theorem sphericalSummitDroppedMeridian_sub_lt_sub_of_eq_step {R a x₁ x₂ x₃ : ℝ}
    (hR : 0 < R) (ha₀ : 0 < a) (ha₁ : a < π * R / 2)
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hx₃ : x₃ ≤ π * R / 2)
    (hstep : x₂ - x₁ = x₃ - x₂) :
    sphericalSummitDroppedMeridian R a x₁ - sphericalSummitDroppedMeridian R a x₂ <
      sphericalSummitDroppedMeridian R a x₂ - sphericalSummitDroppedMeridian R a x₃ :=
  sub_lt_sub_of_strictConcaveOn (strictConcaveOn_sphericalSummitDroppedMeridian hR ha₀ ha₁)
    hx₁ hx₁₂ hx₂₃ hx₃ hstep

end Profiles

/-! ### Explicit 2-parameter spherical Lambert model on $S^2 \subset \mathbb{R}^3$ -/

section ModelS2

private lemma inner_toLp3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (WithLp.toLp 2 (![x₁, y₁, z₁] : Fin 3 → ℝ))
      (WithLp.toLp 2 (![x₂, y₂, z₂] : Fin 3 → ℝ)) =
      x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Base corner $B = (1, 0, 0) \in S^2$ of the canonical spherical Lambert quadrilateral model. -/
@[expose] noncomputable def sphericalLambertVertexB :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

/-- Left summit vertex $A(a) = (\cos a, 0, \sin a) \in S^2$ at meridian distance $a$ from $B$. -/
@[expose] noncomputable def sphericalLambertVertexA (a : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![cos a, 0, sin a], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, cos_sq_add_sin_sq]⟩

/-- Equatorial foot $C(x) = (\cos x, \sin x, 0) \in S^2$ at equatorial distance $x$ from $B$. -/
@[expose] noncomputable def sphericalLambertVertexC (x : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![cos x, sin x, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, cos_sq_add_sin_sq]⟩

/-- Fourth vertex $D(a, x) = (\cos h \cos x, \cos h \sin x, \sin h) \in S^2$ where $h = h(a, x)$. -/
@[expose] noncomputable def sphericalLambertVertexD (a x : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![cos (sphericalLambertHeight a x) * cos x,
      cos (sphericalLambertHeight a x) * sin x, sin (sphericalLambertHeight a x)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    have hsum : (cos (sphericalLambertHeight a x) * cos x) ^ 2 +
        (cos (sphericalLambertHeight a x) * sin x) ^ 2 +
        sin (sphericalLambertHeight a x) ^ 2 = 1 := by
      linear_combination cos (sphericalLambertHeight a x) ^ 2 * cos_sq_add_sin_sq x +
        cos_sq_add_sin_sq (sphericalLambertHeight a x)
    rw [hsum, sqrt_one]⟩

@[simp, grind =]
theorem sphericalLambertVertexB_coe :
    (sphericalLambertVertexB : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![1, 0, 0] := rfl

@[simp, grind =]
theorem sphericalLambertVertexA_coe (a : ℝ) :
    (sphericalLambertVertexA a : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![cos a, 0, sin a] := rfl

@[simp, grind =]
theorem sphericalLambertVertexC_coe (x : ℝ) :
    (sphericalLambertVertexC x : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![cos x, sin x, 0] := rfl

@[simp, grind =]
theorem sphericalLambertVertexD_coe (a x : ℝ) :
    (sphericalLambertVertexD a x : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![cos (sphericalLambertHeight a x) * cos x,
        cos (sphericalLambertHeight a x) * sin x, sin (sphericalLambertHeight a x)] := rfl

private lemma inner_vertexA_vertexB (a : ℝ) :
    inner ℝ (sphericalLambertVertexA a).val sphericalLambertVertexB.val = cos a := by
  rw [sphericalLambertVertexA_coe, sphericalLambertVertexB_coe, inner_toLp3]; ring

private lemma inner_vertexB_vertexC (x : ℝ) :
    inner ℝ sphericalLambertVertexB.val (sphericalLambertVertexC x).val = cos x := by
  rw [sphericalLambertVertexB_coe, sphericalLambertVertexC_coe, inner_toLp3]; ring

private lemma inner_vertexC_vertexD (a x : ℝ) :
    inner ℝ (sphericalLambertVertexC x).val (sphericalLambertVertexD a x).val =
      cos (sphericalLambertHeight a x) := by
  rw [sphericalLambertVertexC_coe, sphericalLambertVertexD_coe, inner_toLp3]
  linear_combination cos (sphericalLambertHeight a x) * cos_sq_add_sin_sq x

private lemma inner_vertexA_vertexC (a x : ℝ) :
    inner ℝ (sphericalLambertVertexA a).val (sphericalLambertVertexC x).val = cos a * cos x := by
  rw [sphericalLambertVertexA_coe, sphericalLambertVertexC_coe, inner_toLp3]; ring

private lemma inner_vertexB_vertexD (a x : ℝ) :
    inner ℝ sphericalLambertVertexB.val (sphericalLambertVertexD a x).val =
      cos (sphericalLambertHeight a x) * cos x := by
  rw [sphericalLambertVertexB_coe, sphericalLambertVertexD_coe, inner_toLp3]; ring

private lemma inner_vertexA_vertexD_eq (a x : ℝ) :
    inner ℝ (sphericalLambertVertexA a).val (sphericalLambertVertexD a x).val =
      cos a * cos (sphericalLambertHeight a x) * cos x +
        sin a * sin (sphericalLambertHeight a x) := by
  rw [sphericalLambertVertexA_coe, sphericalLambertVertexD_coe, inner_toLp3]; ring

private lemma inner_vertexA_vertexD_closed {a : ℝ} (ha₀ : -(π / 2) < a) (ha₁ : a < π / 2)
    (x : ℝ) :
    inner ℝ (sphericalLambertVertexA a).val (sphericalLambertVertexD a x).val =
      cos x / √(1 - sin a ^ 2 * sin x ^ 2) := by
  have hca := cos_pos_of_mem_Ioo ⟨ha₀, ha₁⟩
  have hrad := one_sub_sin_sq_mul_sin_sq_pos ha₀ ha₁ x
  have hsqrt : 0 < √(1 - sin a ^ 2 * sin x ^ 2) := sqrt_pos.mpr hrad
  have hsq : 1 + (tan a * cos x) ^ 2 = (1 - sin a ^ 2 * sin x ^ 2) / cos a ^ 2 := by
    rw [tan_eq_sin_div_cos]; field_simp [hca.ne']
    linear_combination cos_sq_add_sin_sq a + sin a ^ 2 * cos_sq_add_sin_sq x
  have hrt : √(1 + (tan a * cos x) ^ 2) = √(1 - sin a ^ 2 * sin x ^ 2) / cos a := by
    rw [hsq, sqrt_div hrad.le, sqrt_sq hca.le]
  rw [inner_vertexA_vertexD_eq, sphericalLambertHeight_def, cos_arctan, sin_arctan, hrt,
    tan_eq_sin_div_cos]
  field_simp [hca.ne', hsqrt.ne']
  linear_combination cos x * cos_sq_add_sin_sq a

private lemma angle_unit_eq_arccos {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    angle u.val v.val = arccos (inner ℝ u.val v.val) := by
  rw [InnerProductGeometry.angle, mem_sphere_zero_iff_norm.mp u.property,
    mem_sphere_zero_iff_norm.mp v.property, mul_one, div_one]

/-- Side length $d(B, A(a)) = a$ for $a \in [0, \pi]$. -/
theorem angle_sphericalLambertVertexB_vertexA {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ π) :
    angle sphericalLambertVertexB.val (sphericalLambertVertexA a).val = a := by
  rw [angle_unit_eq_arccos, real_inner_comm, inner_vertexA_vertexB, arccos_cos ha₀ ha₁]

/-- Side length $d(B, C(x)) = x$ for $x \in [0, \pi]$. -/
theorem angle_sphericalLambertVertexB_vertexC {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ π) :
    angle sphericalLambertVertexB.val (sphericalLambertVertexC x).val = x := by
  rw [angle_unit_eq_arccos, inner_vertexB_vertexC, arccos_cos hx₀ hx₁]

/-- Side length $d(C(x), D(a, x)) = h(a, x)$ for $a \in [0, \pi / 2)$ and $x \in [0, \pi / 2]$. -/
theorem angle_sphericalLambertVertexC_vertexD {a x : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < π / 2) (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) :
    angle (sphericalLambertVertexC x).val (sphericalLambertVertexD a x).val =
      sphericalLambertHeight a x := by
  have hta := tan_nonneg_of_nonneg_of_le_pi_div_two ha₀ ha₁.le
  have hcx := cos_nonneg_of_mem_Icc ⟨by linarith, hx₁⟩
  have hh₀ : 0 ≤ sphericalLambertHeight a x := by
    rw [sphericalLambertHeight_def, ← arctan_zero]; exact arctan_mono (mul_nonneg hta hcx)
  have hh₁ : sphericalLambertHeight a x ≤ π := by
    have hlt : sphericalLambertHeight a x < π / 2 := (arctan_mem_Ioo (tan a * cos x)).2
    linarith [pi_pos]
  rw [angle_unit_eq_arccos, inner_vertexC_vertexD, arccos_cos hh₀ hh₁]

/-- Summit geodesic distance $d(A(a), D(a, x))$ equals `sphericalLambertSummitDist a x` for all
$a \in (-\pi / 2, \pi / 2)$ and $x \in \mathbb{R}$. -/
theorem angle_sphericalLambertVertexA_vertexD {a : ℝ} (ha₀ : -(π / 2) < a) (ha₁ : a < π / 2)
    (x : ℝ) :
    angle (sphericalLambertVertexA a).val (sphericalLambertVertexD a x).val =
      sphericalLambertSummitDist a x := by
  rw [angle_unit_eq_arccos, inner_vertexA_vertexD_closed ha₀ ha₁ x, sphericalLambertSummitDist_def]

/-- **Spherical Lambert Quadrilateral Model on $S^2$**: for $a, x \in (0, \pi / 2)$, the vertices
`(A(a), B, C(x), D(a, x))` form an `IsSphericalLambertQuad` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem isSphericalLambertQuad_model {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    IsSphericalLambertQuad (sphericalLambertVertexA a) sphericalLambertVertexB
      (sphericalLambertVertexC x) (sphericalLambertVertexD a x) := by
  have hca_pos := cos_pos_of_mem_Ioo ⟨by linarith, ha₁⟩
  have hcx_pos := cos_pos_of_mem_Ioo ⟨by linarith, hx₁⟩
  have hh := sphericalLambertHeight_mem_Ioo ha₀ ha₁ hx₀ hx₁
  have hch_pos : 0 < cos (sphericalLambertHeight a x) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hab : |inner ℝ (sphericalLambertVertexA a).val sphericalLambertVertexB.val| < 1 := by
    rw [inner_vertexA_vertexB, abs_of_pos hca_pos]; exact cos_lt_one_of_mem_Ioo ha₀ ha₁
  have hbc : |inner ℝ sphericalLambertVertexB.val (sphericalLambertVertexC x).val| < 1 := by
    rw [inner_vertexB_vertexC, abs_of_pos hcx_pos]; exact cos_lt_one_of_mem_Ioo hx₀ hx₁
  have hcd : |inner ℝ (sphericalLambertVertexC x).val (sphericalLambertVertexD a x).val| < 1 := by
    rw [inner_vertexC_vertexD, abs_of_pos hch_pos]
    exact cos_lt_one_of_mem_Ioo hh.1 (hh.2.trans ha₁)
  have hda : |inner ℝ (sphericalLambertVertexD a x).val (sphericalLambertVertexA a).val| < 1 := by
    obtain ⟨h1, h2⟩ := cos_div_sqrt_mem_Ioo ha₀ ha₁ hx₀ hx₁
    rw [real_inner_comm, inner_vertexA_vertexD_closed (by linarith) ha₁ x,
      abs_of_pos (lt_trans hcx_pos h1)]
    exact h2
  have hA : sphericalAngle (sphericalLambertVertexD a x) (sphericalLambertVertexA a)
      sphericalLambertVertexB = π / 2 := by
    rw [sphericalAngle_eq_pi_div_two_iff (by rwa [real_inner_comm]) hab,
      real_inner_comm sphericalLambertVertexB.val (sphericalLambertVertexD a x).val,
      inner_vertexB_vertexD, inner_vertexA_vertexD_eq, inner_vertexA_vertexB]
    have hrel := sin_sphericalLambertHeight_mul_cos hca_pos.ne' x
    linear_combination -cos (sphericalLambertHeight a x) * cos x * cos_sq_add_sin_sq a -
      sin a * hrel
  have hB : sphericalAngle (sphericalLambertVertexA a) sphericalLambertVertexB
      (sphericalLambertVertexC x) = π / 2 := by
    rw [sphericalAngle_eq_pi_div_two_iff (by rwa [real_inner_comm]) hbc,
      inner_vertexA_vertexC, real_inner_comm, inner_vertexA_vertexB, inner_vertexB_vertexC]
  have hC : sphericalAngle sphericalLambertVertexB (sphericalLambertVertexC x)
      (sphericalLambertVertexD a x) = π / 2 := by
    rw [sphericalAngle_eq_pi_div_two_iff (by rwa [real_inner_comm]) hcd,
      inner_vertexB_vertexD,
      real_inner_comm sphericalLambertVertexB.val (sphericalLambertVertexC x).val,
      inner_vertexB_vertexC, inner_vertexC_vertexD]
    ring
  exact isSphericalLambertQuad_iff.mpr ⟨hab, hbc, hcd, hda, hA, hB, hC⟩

/-- **Exact Fourth Angle of the Spherical Lambert Model**: for $a, x \in (0, \pi / 2)$, the
spherical angle at $D(a, x)$ equals `sphericalLambertFourthAngle a x`. -/
theorem sphericalAngle_sphericalLambertModel_fourth {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    sphericalAngle (sphericalLambertVertexC x) (sphericalLambertVertexD a x)
      (sphericalLambertVertexA a) = sphericalLambertFourthAngle a x := by
  set h := sphericalLambertHeight a x
  have hh := sphericalLambertHeight_mem_Ioo ha₀ ha₁ hx₀ hx₁
  have hca := cos_pos_of_mem_Ioo ⟨by linarith, ha₁⟩
  have hsx := sin_pos_of_pos_of_lt_pi hx₀ (by linarith)
  have hsh : 0 < sin h := sin_pos_of_pos_of_lt_pi hh.1 (by linarith [hh.2])
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hrel : sin h * cos a = sin a * cos h * cos x :=
    sin_sphericalLambertHeight_mul_cos hca.ne' x
  have hDA : inner ℝ (sphericalLambertVertexD a x).val (sphericalLambertVertexA a).val =
      cos h * cos x / cos a := by
    rw [real_inner_comm, inner_vertexA_vertexD_eq]; field_simp [hca.ne']
    linear_combination cos h * cos x * cos_sq_add_sin_sq a + sin a * hrel
  have hDC : inner ℝ (sphericalLambertVertexD a x).val (sphericalLambertVertexC x).val = cos h := by
    rw [real_inner_comm, inner_vertexC_vertexD]
  have hcos_sq_id : cos a ^ 2 - cos h ^ 2 = -(cos h ^ 2 * sin a ^ 2 * sin x ^ 2) := by
    linear_combination (sin h * cos a + sin a * cos h * cos x) * hrel -
      cos a ^ 2 * sin_sq_add_cos_sq h + cos h ^ 2 * sin_sq_add_cos_sq a +
      cos h ^ 2 * sin a ^ 2 * sin_sq_add_cos_sq x
  let pC := (sphericalLambertVertexC x).val -
    inner ℝ (sphericalLambertVertexD a x).val (sphericalLambertVertexC x).val •
      (sphericalLambertVertexD a x).val
  let pA := (sphericalLambertVertexA a).val -
    inner ℝ (sphericalLambertVertexD a x).val (sphericalLambertVertexA a).val •
      (sphericalLambertVertexD a x).val
  have hnormC : ‖pC‖ = sin h := by
    have hsq : ‖pC‖ ^ 2 = sin h ^ 2 := by
      rw [norm_tangent_proj_sq, hDC]; linear_combination -sin_sq_add_cos_sq h
    nlinarith [norm_nonneg pC, hsh]
  have hnormA : ‖pA‖ = sin x * cos h := by
    have hsq : ‖pA‖ ^ 2 = (sin x * cos h) ^ 2 := by
      rw [norm_tangent_proj_sq, hDA]; field_simp [hca.ne']
      linear_combination hcos_sq_id - cos h ^ 2 * sin_sq_add_cos_sq x -
        cos h ^ 2 * sin x ^ 2 * sin_sq_add_cos_sq a
    nlinarith [norm_nonneg pA, mul_pos hsx hch]
  rw [sphericalAngle_def, InnerProductGeometry.angle, inner_tangent_proj, hnormC, hnormA,
    real_inner_comm (sphericalLambertVertexA a).val (sphericalLambertVertexC x).val,
    inner_vertexA_vertexC, hDC, hDA, sphericalLambertFourthAngle_def]
  congr 1
  field_simp [hca.ne', hsh.ne', hsx.ne', hch.ne']
  linear_combination cos x * hcos_sq_id + sin a * sin x ^ 2 * cos h * hrel

/-- **Cosine Formula for the Fourth Angle**: for $a, x \in (0, \pi / 2)$,
$\cos(\angle CDA) = -\sin a \sin x$. -/
theorem cos_sphericalAngle_sphericalLambertModel_fourth {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    cos (sphericalAngle (sphericalLambertVertexC x) (sphericalLambertVertexD a x)
      (sphericalLambertVertexA a)) = -sin a * sin x := by
  rw [sphericalAngle_sphericalLambertModel_fourth ha₀ ha₁ hx₀ hx₁, cos_sphericalLambertFourthAngle]

/-! ### Zero meridian height and antipodal double intersection -/

/-- Unit normal $(0, 0, 1) \in \mathbb{R}^3$ to the base equatorial great circle. -/
@[expose] noncomputable def sphericalLambertBaseNormal : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- Unit normal $(-\sin a, 0, \cos a) \in \mathbb{R}^3$ to the summit great circle through $A(a)$
perpendicular to the meridian $BA$. -/
@[expose] noncomputable def sphericalLambertSummitNormal (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-sin a, 0, cos a]

/-- Definitional unfolding of `InnerProductGeometry.sphericalLambertBaseNormal`. -/
theorem sphericalLambertBaseNormal_def :
    sphericalLambertBaseNormal = WithLp.toLp 2 ![0, 0, 1] := rfl

/-- Definitional unfolding of `InnerProductGeometry.sphericalLambertSummitNormal`. -/
theorem sphericalLambertSummitNormal_def (a : ℝ) :
    sphericalLambertSummitNormal a = WithLp.toLp 2 ![-sin a, 0, cos a] := rfl

/-- Vertex $B$ lies on the base equator `TauCeti.sphereEquator sphericalLambertBaseNormal`. -/
theorem sphericalLambertVertexB_mem_baseEquator :
    sphericalLambertVertexB ∈ TauCeti.sphereEquator sphericalLambertBaseNormal := by
  rw [TauCeti.mem_sphereEquator, sphericalLambertVertexB_coe, sphericalLambertBaseNormal_def,
    inner_toLp3]; ring

/-- Every equatorial foot $C(x)$ lies on the base equator. -/
theorem sphericalLambertVertexC_mem_baseEquator (x : ℝ) :
    sphericalLambertVertexC x ∈ TauCeti.sphereEquator sphericalLambertBaseNormal := by
  rw [TauCeti.mem_sphereEquator, sphericalLambertVertexC_coe, sphericalLambertBaseNormal_def,
    inner_toLp3]; ring

/-- Vertex $A(a)$ lies on the summit great circle. -/
theorem sphericalLambertVertexA_mem_summitGreatCircle (a : ℝ) :
    sphericalLambertVertexA a ∈ TauCeti.sphereEquator (sphericalLambertSummitNormal a) := by
  rw [TauCeti.mem_sphereEquator, sphericalLambertVertexA_coe, sphericalLambertSummitNormal_def,
    inner_toLp3]; ring

/-- Every opposite vertex $D(a, x)$ lies on the summit great circle whenever $\cos a \neq 0$. -/
theorem sphericalLambertVertexD_mem_summitGreatCircle {a : ℝ} (ha : cos a ≠ 0) (x : ℝ) :
    sphericalLambertVertexD a x ∈ TauCeti.sphereEquator (sphericalLambertSummitNormal a) := by
  rw [TauCeti.mem_sphereEquator, sphericalLambertVertexD_coe, sphericalLambertSummitNormal_def,
    inner_toLp3]
  linarith [sin_sphericalLambertHeight_mul_cos ha x]

/-- At $x = \pi / 2$, the summit vertex $D(a, \pi / 2)$ meets the equator at
$C(\pi / 2) = (0, 1, 0)$. -/
theorem sphericalLambertVertexD_pi_div_two (a : ℝ) :
    sphericalLambertVertexD a (π / 2) = sphericalLambertVertexC (π / 2) := by
  ext i; fin_cases i <;> simp

/-- At $x = -\pi / 2$, the summit vertex $D(a, -\pi / 2)$ meets the equator at
$C(-\pi / 2) = (0, -1, 0)$. -/
theorem sphericalLambertVertexD_neg_pi_div_two (a : ℝ) :
    sphericalLambertVertexD a (-(π / 2)) = sphericalLambertVertexC (-(π / 2)) := by
  ext i; fin_cases i <;> simp

/-- **Antipodal Double Intersection**: the summit great circle through $A(a)$
intersects the base equator at two distinct antipodal points $(0, 1, 0)$ and $(0, -1, 0)$. -/
theorem sphericalLambert_summit_equator_double_intersection (a : ℝ) :
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := sphericalLambertVertexC (π / 2)
    let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := sphericalLambertVertexC (-(π / 2))
    p.val = WithLp.toLp 2 ![0, 1, 0] ∧ q.val = WithLp.toLp 2 ![0, -1, 0] ∧
    p ≠ q ∧ q.val = -p.val ∧
    p ∈ TauCeti.sphereEquator sphericalLambertBaseNormal ∩
      TauCeti.sphereEquator (sphericalLambertSummitNormal a) ∧
    q ∈ TauCeti.sphereEquator sphericalLambertBaseNormal ∩
      TauCeti.sphereEquator (sphericalLambertSummitNormal a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · intro heq
    have h1 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v.val 1) heq
    simp at h1; linarith
  · ext i; fin_cases i <;> simp
  · refine ⟨sphericalLambertVertexC_mem_baseEquator (π / 2), ?_⟩
    rw [TauCeti.mem_sphereEquator, sphericalLambertVertexC_coe, sphericalLambertSummitNormal_def,
      inner_toLp3]; simp
  · refine ⟨sphericalLambertVertexC_mem_baseEquator (-(π / 2)), ?_⟩
    rw [TauCeti.mem_sphereEquator, sphericalLambertVertexC_coe, sphericalLambertSummitNormal_def,
      inner_toLp3]; simp

/-! ### Non-vacuity and negative witnesses on $S^2$ -/

/-- Concrete positive witness at $a = \pi / 4$ and $x = \pi / 4$. -/
theorem isSphericalLambertQuad_pi_div_four :
    IsSphericalLambertQuad (sphericalLambertVertexA (π / 4)) sphericalLambertVertexB
      (sphericalLambertVertexC (π / 4)) (sphericalLambertVertexD (π / 4) (π / 4)) :=
  isSphericalLambertQuad_model (by positivity) (by linarith [pi_pos])
    (by positivity) (by linarith [pi_pos])

/-- At $a = \pi / 4$ and $x = \pi / 4$, the fourth spherical angle equals $2\pi / 3$. -/
theorem sphericalAngle_pi_div_four_fourth :
    sphericalAngle (sphericalLambertVertexC (π / 4))
      (sphericalLambertVertexD (π / 4) (π / 4)) (sphericalLambertVertexA (π / 4)) =
      2 * π / 3 := by
  rw [sphericalAngle_sphericalLambertModel_fourth (by positivity) (by linarith [pi_pos])
    (by positivity) (by linarith [pi_pos]), sphericalLambertFourthAngle_def, sin_pi_div_four]
  have hval : -(√2 / 2) * (√2 / 2) = -(1 / 2) := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hval, show (-(1 / 2 : ℝ)) = cos (2 * π / 3) by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]]
  exact arccos_cos (by positivity) (by linarith [pi_pos])

/-- Non-vacuity witness: there exists a spherical Lambert quadrilateral on $S^2$ with fourth
angle $2\pi / 3$. -/
theorem exists_isSphericalLambertQuad_fourthAngle_two_pi_div_three :
    ∃ A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsSphericalLambertQuad A B C D ∧ sphericalAngle C D A = 2 * π / 3 :=
  ⟨sphericalLambertVertexA (π / 4), sphericalLambertVertexB, sphericalLambertVertexC (π / 4),
    sphericalLambertVertexD (π / 4) (π / 4), isSphericalLambertQuad_pi_div_four,
    sphericalAngle_pi_div_four_fourth⟩

/-- Nondegenerate negative witness: replacing the fourth vertex with $C(\pi / 2) = (0, 1, 0)$
fails the right-angle condition at $C(\pi / 4)$. -/
theorem not_isSphericalLambertQuad_witness :
    ¬ IsSphericalLambertQuad (sphericalLambertVertexA (π / 4)) sphericalLambertVertexB
      (sphericalLambertVertexC (π / 4)) (sphericalLambertVertexC (π / 2)) := by
  intro h
  obtain ⟨_, hbc, hcd, _, _, _, hC⟩ := isSphericalLambertQuad_iff.mp h
  rw [sphericalAngle_eq_pi_div_two_iff (by rwa [real_inner_comm]) hcd] at hC
  have h1 : inner ℝ sphericalLambertVertexB.val (sphericalLambertVertexC (π / 2)).val = 0 := by
    rw [inner_vertexB_vertexC, cos_pi_div_two]
  have h2 : inner ℝ (sphericalLambertVertexC (π / 4)).val sphericalLambertVertexB.val = √2 / 2 := by
    rw [real_inner_comm, inner_vertexB_vertexC, cos_pi_div_four]
  have h3 : inner ℝ (sphericalLambertVertexC (π / 4)).val
      (sphericalLambertVertexC (π / 2)).val = √2 / 2 := by
    rw [sphericalLambertVertexC_coe, sphericalLambertVertexC_coe, inner_toLp3]
    simp [sin_pi_div_four]
  rw [h1, h2, h3] at hC
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end ModelS2

end InnerProductGeometry
