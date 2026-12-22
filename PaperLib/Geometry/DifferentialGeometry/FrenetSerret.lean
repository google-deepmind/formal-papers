module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Frenet–Serret Apparatus of Space Curves

This module develops the extrinsic differential-geometric invariants and moving orthonormal frames
of parametrized curves $\gamma: \mathbb{R} \to E$ in real inner product spaces and in oriented
Euclidean $3$-space $\mathbb{R}^3$:

1. For curves in an arbitrary real inner product space $E$, we define the unit tangent vector
   $T_\gamma(t)$ (`InnerProductGeometry.curveTangent`), normal acceleration $(\gamma''(t))^\perp$
   (`InnerProductGeometry.curveNormalAccel`), Frenet curvature $\kappa_\gamma(t)$
   (`InnerProductGeometry.frenetCurvature`), and principal normal vector $N_\gamma(t)$
   (`InnerProductGeometry.principalNormal`), establishing orthogonality, unit-speed simplification,
   the first Frenet equation, rigid-motion invariance, and the vanishing-curvature characterization
   of affine straight lines.
2. In oriented Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)`, we define the binormal vector
   $B_\gamma(t)$ (`InnerProductGeometry.curveBinormal`), Frenet torsion $\tau_\gamma(t)$
   (`InnerProductGeometry.frenetTorsion`), and Darboux vector $\Omega_\gamma(t)$
   (`InnerProductGeometry.darbouxVector`), construct the orthonormal Frenet basis
   (`InnerProductGeometry.frenetOrthonormalBasis`), and establish the cross-product formulas for
   $\kappa_\gamma$ and $\tau_\gamma$, the arbitrary-speed Frenet–Serret equations, and the Darboux
   angular-velocity equations.

Planarity, generalized helices, Lancret's theorem, and explicit space-curve witnesses are developed
in `PaperLib.Geometry.DifferentialGeometry.Lancret`.

## Main declarations

- `InnerProductGeometry.curveTangent`, `InnerProductGeometry.curveNormalAccel`,
  `InnerProductGeometry.frenetCurvature`, `InnerProductGeometry.principalNormal`: unit tangent,
  normal acceleration, Frenet curvature, and principal normal of a curve in a real inner product
  space.
- `InnerProductGeometry.hasDerivAt_curveTangent`, `InnerProductGeometry.deriv_curveTangent`,
  `InnerProductGeometry.frenetCurvature_rigidMotion`,
  `InnerProductGeometry.frenetCurvature_eq_zero_on_Ioo_iff_eq_line`: first Frenet equation,
  rigid-motion invariance, and vanishing-curvature line characterization.
- `InnerProductGeometry.curveBinormal`, `InnerProductGeometry.frenetTorsion`,
  `InnerProductGeometry.darbouxVector`, `InnerProductGeometry.frenetOrthonormalBasis`: binormal
  vector, Frenet torsion, Darboux vector, and Frenet basis of `EuclideanSpace ℝ (Fin 3)`.
- `InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div`,
  `InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div`,
  `InnerProductGeometry.frenet_serret_equations`, `InnerProductGeometry.darboux_equations`:
  cross-product curvature and torsion formulas, arbitrary-speed Frenet–Serret system, and Darboux
  equations.

## Source correspondence

- `InnerProductGeometry.frenetCurvature`,
  `InnerProductGeometry.frenetTorsion`, `InnerProductGeometry.frenet_serret_equations`
- `InnerProductGeometry.curveTangent`,
  `InnerProductGeometry.curveTangent_def`, `InnerProductGeometry.curveTangent_const`,
  `InnerProductGeometry.curveNormalAccel`, `InnerProductGeometry.curveNormalAccel_def`,
  `InnerProductGeometry.curveNormalAccel_const`, `InnerProductGeometry.frenetCurvature`,
  `InnerProductGeometry.frenetCurvature_def`, `InnerProductGeometry.frenetCurvature_const`,
  `InnerProductGeometry.principalNormal`, `InnerProductGeometry.principalNormal_def`,
  `InnerProductGeometry.principalNormal_const`
- `InnerProductGeometry.frenetCurvature_nonneg`,
  `InnerProductGeometry.norm_curveTangent`, `InnerProductGeometry.norm_principalNormal`,
  `InnerProductGeometry.inner_curveNormalAccel_deriv`,
  `InnerProductGeometry.inner_deriv_curveNormalAccel`,
  `InnerProductGeometry.inner_curveTangent_principalNormal`,
  `InnerProductGeometry.inner_principalNormal_curveTangent`,
  `InnerProductGeometry.frenetCurvature_pos_iff`,
  `InnerProductGeometry.inner_deriv_deriv_of_unitSpeed`,
  `InnerProductGeometry.curveNormalAccel_of_unitSpeed`,
  `InnerProductGeometry.frenetCurvature_of_unitSpeed`,
  `InnerProductGeometry.hasDerivAt_curveTangent_eq_curveNormalAccel`,
  `InnerProductGeometry.deriv_curveTangent_eq_curveNormalAccel`,
  `InnerProductGeometry.hasDerivAt_curveTangent`, `InnerProductGeometry.deriv_curveTangent`,
  `InnerProductGeometry.curveTangent_rigidMotion`,
  `InnerProductGeometry.curveNormalAccel_rigidMotion`,
  `InnerProductGeometry.frenetCurvature_rigidMotion`,
  `InnerProductGeometry.principalNormal_rigidMotion`,
  `InnerProductGeometry.frenetCurvature_eq_zero_on_Ioo_iff_eq_line`
- `InnerProductGeometry.curveBinormal`,
  `InnerProductGeometry.curveBinormal_def`, `InnerProductGeometry.curveBinormal_const`,
  `InnerProductGeometry.frenetTorsion`, `InnerProductGeometry.frenetTorsion_def`,
  `InnerProductGeometry.frenetTorsion_const`, `InnerProductGeometry.darbouxVector`,
  `InnerProductGeometry.darbouxVector_def`, `InnerProductGeometry.darbouxVector_const`
-
  `InnerProductGeometry.inner_curveTangent_curveBinormal`,
  `InnerProductGeometry.inner_curveBinormal_curveTangent`,
  `InnerProductGeometry.inner_principalNormal_curveBinormal`,
  `InnerProductGeometry.inner_curveBinormal_principalNormal`,
  `InnerProductGeometry.norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel`,
  `InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero`,
  `InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div`,
  `InnerProductGeometry.norm_curveBinormal`, `InnerProductGeometry.orthonormal_frenetFrame`,
  `InnerProductGeometry.frenetOrthonormalBasis`,
  `InnerProductGeometry.frenetOrthonormalBasis_zero`,
  `InnerProductGeometry.frenetOrthonormalBasis_one`,
  `InnerProductGeometry.frenetOrthonormalBasis_two`,
  `InnerProductGeometry.curveBinormal_eq_crossProduct_deriv`,
  `InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div`,
  `InnerProductGeometry.hasDerivAt_curveBinormal`, `InnerProductGeometry.deriv_curveBinormal`,
  `InnerProductGeometry.hasDerivAt_principalNormal`, `InnerProductGeometry.deriv_principalNormal`,
  `InnerProductGeometry.frenet_serret_equations`,
  `InnerProductGeometry.deriv_curveTangent_eq_darboux`,
  `InnerProductGeometry.deriv_principalNormal_eq_darboux`,
  `InnerProductGeometry.deriv_curveBinormal_eq_darboux`, `InnerProductGeometry.darboux_equations`
-/

public section

open Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace InnerProductGeometry

private lemma eq_of_deriv_eq_zero_on_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hderiv : ∀ t ∈ Ioo a b, deriv f t = 0) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero hdiff (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [hderiv s hs]

private lemma eq_of_hasDerivAt_zero_on_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ :=
  eq_of_deriv_eq_zero_on_Ioo (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hf s hs).deriv) ht₁ ht₂

section InnerProductSpaceCurves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit tangent vector $T_\gamma(t) = \|\gamma'(t)\|^{-1} \gamma'(t)$ of a curve
$\gamma : \mathbb{R} \to E$ in a real inner product space $E$ at parameter $t \in \mathbb{R}$
(equal to $0$ when $\gamma'(t) = 0$). -/
noncomputable def curveTangent (γ : ℝ → E) (t : ℝ) : E :=
  ‖deriv γ t‖⁻¹ • deriv γ t

/-- Definitional unfolding of `InnerProductGeometry.curveTangent`. -/
lemma curveTangent_def (γ : ℝ → E) (t : ℝ) : curveTangent γ t = ‖deriv γ t‖⁻¹ • deriv γ t := by
  rfl

/-- The unit tangent vector of a constant curve vanishes at every parameter. -/
@[simp]
lemma curveTangent_const (x : E) (t : ℝ) : curveTangent (fun _ ↦ x) t = 0 := by
  simp [curveTangent_def]

/-- The normal acceleration
$(\gamma''(t))^\perp = \gamma''(t) - \|\gamma'(t)\|^{-2}\langle \gamma''(t), \gamma'(t)\rangle
\gamma'(t)$ of a curve $\gamma : \mathbb{R} \to E$ at parameter $t \in \mathbb{R}$. -/
noncomputable def curveNormalAccel (γ : ℝ → E) (t : ℝ) : E :=
  deriv (deriv γ) t - (‖deriv γ t‖ ^ 2)⁻¹ • ⟪deriv (deriv γ) t, deriv γ t⟫ • deriv γ t

/-- Definitional unfolding of `InnerProductGeometry.curveNormalAccel`. -/
lemma curveNormalAccel_def (γ : ℝ → E) (t : ℝ) :
    curveNormalAccel γ t =
      deriv (deriv γ) t - (‖deriv γ t‖ ^ 2)⁻¹ • ⟪deriv (deriv γ) t, deriv γ t⟫ • deriv γ t := by
  rfl

/-- The normal acceleration of a constant curve vanishes at every parameter. -/
@[simp]
lemma curveNormalAccel_const (x : E) (t : ℝ) : curveNormalAccel (fun _ ↦ x) t = 0 := by
  have hd : deriv (fun _ : ℝ ↦ x) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ x
  simp [curveNormalAccel_def, hd]

/-- The Frenet curvature $\kappa_\gamma(t) = \|\gamma'(t)\|^{-2} \|(\gamma''(t))^\perp\|$ of a
curve $\gamma : \mathbb{R} \to E$ at parameter $t \in \mathbb{R}$. -/
noncomputable def frenetCurvature (γ : ℝ → E) (t : ℝ) : ℝ :=
  (‖deriv γ t‖ ^ 2)⁻¹ * ‖curveNormalAccel γ t‖

/-- Definitional unfolding of `InnerProductGeometry.frenetCurvature`. -/
lemma frenetCurvature_def (γ : ℝ → E) (t : ℝ) :
    frenetCurvature γ t = (‖deriv γ t‖ ^ 2)⁻¹ * ‖curveNormalAccel γ t‖ := by
  rfl

/-- The Frenet curvature of a constant curve vanishes at every parameter. -/
@[simp]
lemma frenetCurvature_const (x : E) (t : ℝ) : frenetCurvature (fun _ ↦ x) t = 0 := by
  simp [frenetCurvature_def]

/-- The principal normal vector
$N_\gamma(t) = \|(\gamma''(t))^\perp\|^{-1} (\gamma''(t))^\perp$ of a curve
$\gamma : \mathbb{R} \to E$ at parameter $t \in \mathbb{R}$ (equal to $0$ when
$(\gamma''(t))^\perp = 0$). -/
noncomputable def principalNormal (γ : ℝ → E) (t : ℝ) : E :=
  ‖curveNormalAccel γ t‖⁻¹ • curveNormalAccel γ t

/-- Definitional unfolding of `InnerProductGeometry.principalNormal`. -/
lemma principalNormal_def (γ : ℝ → E) (t : ℝ) :
    principalNormal γ t = ‖curveNormalAccel γ t‖⁻¹ • curveNormalAccel γ t := by
  rfl

/-- The principal normal vector of a constant curve vanishes at every parameter. -/
@[simp]
lemma principalNormal_const (x : E) (t : ℝ) : principalNormal (fun _ ↦ x) t = 0 := by
  simp [principalNormal_def]

/-- The Frenet curvature of any curve $\gamma : \mathbb{R} \to E$ is nonnegative everywhere. -/
theorem frenetCurvature_nonneg (γ : ℝ → E) (t : ℝ) : 0 ≤ frenetCurvature γ t := by
  rw [frenetCurvature_def]; positivity

/-- At any regular parameter ($\gamma'(t) \neq 0$), the unit tangent vector has norm $1$. -/
theorem norm_curveTangent {γ : ℝ → E} {t : ℝ} (hreg : deriv γ t ≠ 0) :
    ‖curveTangent γ t‖ = 1 := by
  rw [curveTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hreg)

/-- At any parameter where the normal acceleration is nonzero, the principal normal has norm $1$. -/
theorem norm_principalNormal {γ : ℝ → E} {t : ℝ} (hacc : curveNormalAccel γ t ≠ 0) :
    ‖principalNormal γ t‖ = 1 := by
  rw [principalNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hacc)

/-- The normal acceleration $(\gamma''(t))^\perp$ is orthogonal to the velocity $\gamma'(t)$. -/
@[simp, grind =]
theorem inner_curveNormalAccel_deriv (γ : ℝ → E) (t : ℝ) :
    ⟪curveNormalAccel γ t, deriv γ t⟫ = 0 := by
  by_cases hreg : deriv γ t = 0
  · simp [hreg]
  · have hn0 : ‖deriv γ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
    rw [curveNormalAccel_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp [hn0]
    ring

/-- The velocity $\gamma'(t)$ is orthogonal to the normal acceleration $(\gamma''(t))^\perp$. -/
@[simp, grind =]
theorem inner_deriv_curveNormalAccel (γ : ℝ → E) (t : ℝ) :
    ⟪deriv γ t, curveNormalAccel γ t⟫ = 0 := by
  rw [real_inner_comm, inner_curveNormalAccel_deriv]

/-- The unit tangent $T_\gamma(t)$ and principal normal $N_\gamma(t)$ are orthogonal at every
parameter $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem inner_curveTangent_principalNormal (γ : ℝ → E) (t : ℝ) :
    ⟪curveTangent γ t, principalNormal γ t⟫ = 0 := by
  rw [curveTangent_def, principalNormal_def, real_inner_smul_left, real_inner_smul_right,
    inner_deriv_curveNormalAccel, mul_zero, mul_zero]

/-- The principal normal $N_\gamma(t)$ is orthogonal to the unit tangent $T_\gamma(t)$. -/
@[simp, grind =]
theorem inner_principalNormal_curveTangent (γ : ℝ → E) (t : ℝ) :
    ⟪principalNormal γ t, curveTangent γ t⟫ = 0 := by
  rw [real_inner_comm, inner_curveTangent_principalNormal]

/-- The Frenet curvature $\kappa_\gamma(t)$ is strictly positive if and only if $\gamma'(t) \neq 0$
and $(\gamma''(t))^\perp \neq 0$. -/
theorem frenetCurvature_pos_iff {γ : ℝ → E} {t : ℝ} :
    0 < frenetCurvature γ t ↔ deriv γ t ≠ 0 ∧ curveNormalAccel γ t ≠ 0 := by
  rw [frenetCurvature_def]
  refine ⟨fun h ↦ ⟨fun h0 ↦ by simp [h0] at h, fun h0 ↦ by simp [h0] at h⟩, fun ⟨hreg, hacc⟩ ↦ ?_⟩
  exact mul_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hreg) 2)) (norm_pos_iff.mpr hacc)

private lemma hasDerivAt_norm_of_ne_zero {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s ↦ ‖f s‖) (⟪f t, f'⟫ / ‖f t‖) t := by
  have hsq := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  have heq : (fun s ↦ √(‖f s‖ ^ 2)) = fun s ↦ ‖f s‖ := funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at hsq
  exact hsq

private lemma hasDerivAt_inv_norm_smul {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s ↦ ‖f s‖⁻¹ • f s)
      (‖f t‖⁻¹ • (f' - (‖f t‖ ^ 2)⁻¹ • ⟪f', f t⟫ • f t)) t := by
  have hn0 : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  refine (((hasDerivAt_norm_of_ne_zero hf h0).inv hn0).smul hf).congr_deriv ?_
  rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, real_inner_comm (f t)]
  congr 2
  field_simp [hn0]

/-- For a curve $\gamma : \mathbb{R} \to E$ that is $C^2$ at $t$ and has unit speed
$\|\gamma'(s)\| = 1$ near $t$, the acceleration $\gamma''(t)$ is orthogonal to $\gamma'(t)$. -/
theorem inner_deriv_deriv_of_unitSpeed {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in nhds t, ‖deriv γ s‖ = 1) :
    ⟪deriv (deriv γ) t, deriv γ t⟫ = 0 := by
  have hd' : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hsq : (fun s ↦ ‖deriv γ s‖ ^ 2) =ᶠ[nhds t] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun _ hs ↦ by simp [hs]
  have h2 := hd'.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hsq)
  rw [real_inner_comm]
  linarith

/-- For a curve $\gamma : \mathbb{R} \to E$ that is $C^2$ at $t$ and has unit speed
$\|\gamma'(s)\| = 1$ near $t$, the normal acceleration agrees with $\gamma''(t)$. -/
theorem curveNormalAccel_of_unitSpeed {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in nhds t, ‖deriv γ s‖ = 1) :
    curveNormalAccel γ t = deriv (deriv γ) t := by
  simp [curveNormalAccel_def, inner_deriv_deriv_of_unitSpeed hγ hunit]

/-- For a curve $\gamma : \mathbb{R} \to E$ that is $C^2$ at $t$ and has unit speed
$\|\gamma'(s)\| = 1$ near $t$, the Frenet curvature simplifies to
$\kappa_\gamma(t) = \|\gamma''(t)\|$. -/
theorem frenetCurvature_of_unitSpeed {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in nhds t, ‖deriv γ s‖ = 1) :
    frenetCurvature γ t = ‖deriv (deriv γ) t‖ := by
  rw [frenetCurvature_def, curveNormalAccel_of_unitSpeed hγ hunit, hunit.self_of_nhds,
    one_pow, inv_one, one_mul]

/-- **First Frenet equation in normal-acceleration form** (`HasDerivAt` version): for a curve
$\gamma : \mathbb{R} \to E$ that is $C^2$ at $t$ with $\gamma'(t) \neq 0$, the unit tangent
$T_\gamma$ has derivative $\|\gamma'(t)\|^{-1} (\gamma''(t))^\perp$ at $t$. -/
theorem hasDerivAt_curveTangent_eq_curveNormalAccel {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    HasDerivAt (curveTangent γ) (‖deriv γ t‖⁻¹ • curveNormalAccel γ t) t :=
  hasDerivAt_inv_norm_smul
    (((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt) hreg

/-- **First Frenet equation in normal-acceleration form**: for a curve $\gamma : \mathbb{R} \to E$
that is $C^2$ at $t$ with $\gamma'(t) \neq 0$,
$T'_\gamma(t) = \|\gamma'(t)\|^{-1} (\gamma''(t))^\perp$. -/
theorem deriv_curveTangent_eq_curveNormalAccel {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (curveTangent γ) t = ‖deriv γ t‖⁻¹ • curveNormalAccel γ t :=
  (hasDerivAt_curveTangent_eq_curveNormalAccel hγ hreg).deriv

/-- **First Frenet equation** (`HasDerivAt` form): for a curve $\gamma : \mathbb{R} \to E$ that is
$C^2$ at $t$ with $\gamma'(t) \neq 0$, the unit tangent $T_\gamma$ has derivative
$\|\gamma'(t)\| \kappa_\gamma(t) N_\gamma(t)$ at $t$. -/
theorem hasDerivAt_curveTangent {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    HasDerivAt (curveTangent γ)
      ((‖deriv γ t‖ * frenetCurvature γ t) • principalNormal γ t) t := by
  refine (hasDerivAt_curveTangent_eq_curveNormalAccel hγ hreg).congr_deriv ?_
  rw [frenetCurvature_def, principalNormal_def]
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  by_cases hacc : curveNormalAccel γ t = 0
  · simp [hacc]
  · have ha0 : ‖curveNormalAccel γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hacc
    rw [smul_smul]; congr 1; field_simp [hn0, ha0]

/-- **First Frenet equation**: for a curve $\gamma : \mathbb{R} \to E$ that is $C^2$ at $t$ with
$\gamma'(t) \neq 0$, $T'_\gamma(t) = \|\gamma'(t)\| \kappa_\gamma(t) N_\gamma(t)$. -/
theorem deriv_curveTangent {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (curveTangent γ) t =
      (‖deriv γ t‖ * frenetCurvature γ t) • principalNormal γ t :=
  (hasDerivAt_curveTangent hγ hreg).deriv

/-- **Vanishing-curvature characterization of lines**: for a $C^2$ unit-speed curve $\gamma$ on an
open interval $(a, b)$ containing $t_0$, $\kappa_\gamma(t) = 0$ for all $t \in (a, b)$ if and only
if $\gamma(t) = \gamma(t_0) + (t - t_0)\gamma'(t_0)$ for all $t \in (a, b)$. -/
theorem frenetCurvature_eq_zero_on_Ioo_iff_eq_line {γ : ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1) :
    (∀ t ∈ Ioo a b, frenetCurvature γ t = 0) ↔
      ∀ t ∈ Ioo a b, γ t = γ t₀ + (t - t₀) • deriv γ t₀ := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hlin_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ γ t₀ + (r - t₀) • deriv γ t₀) (deriv γ t₀) s := fun s ↦ by
    have h1 := ((hasDerivAt_id s).sub_const t₀).smul_const (deriv γ t₀)
    have h2 : HasDerivAt (fun r ↦ γ t₀ + (r - t₀) • deriv γ t₀) (0 + (1 : ℝ) • deriv γ t₀) s :=
      (hasDerivAt_const s (γ t₀)).add h1
    simpa using h2
  refine ⟨fun hκ t ht ↦ ?_, fun hline t ht ↦ ?_⟩
  · have hd1 : ContDiffOn ℝ 1 (deriv γ) (Ioo a b) := hγ.deriv_of_isOpen hopen (m := 1) (by norm_num)
    have hd_const : ∀ s ∈ Ioo a b, deriv γ s = deriv γ t₀ := fun s hs ↦
      eq_of_deriv_eq_zero_on_Ioo (hd1.differentiableOn one_ne_zero) (fun u hu ↦ by
        have hγu : ContDiffAt ℝ 2 γ u := hγ.contDiffAt (hopen.mem_nhds hu)
        have hu_unit : ∀ᶠ r in nhds u, ‖deriv γ r‖ = 1 :=
          Filter.eventually_of_mem (hopen.mem_nhds hu) hunit
        exact norm_eq_zero.mp ((frenetCurvature_of_unitSpeed hγu hu_unit).symm.trans (hκ u hu)))
        hs ht₀
    let g : ℝ → E := fun s ↦ γ s - (γ t₀ + (s - t₀) • deriv γ t₀)
    have hg_has : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs ↦ by
      have hγs := ((hγ.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      have hsub : HasDerivAt g (deriv γ s - deriv γ t₀) s := hγs.sub (hlin_deriv s)
      simpa [hd_const s hs] using hsub
    exact sub_eq_zero.mp ((eq_of_hasDerivAt_zero_on_Ioo hg_has ht ht₀).trans (by simp [g]))
  · have hd_eq : deriv γ =ᶠ[nhds t] fun _ ↦ deriv γ t₀ := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact ((hlin_deriv s).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hline)).deriv
    have hdd0 : deriv (deriv γ) t = 0 :=
      ((hasDerivAt_const t (deriv γ t₀)).congr_of_eventuallyEq hd_eq).deriv
    simp [frenetCurvature_def, curveNormalAccel_def, hdd0]

end InnerProductSpaceCurves

section RigidMotionInvariance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma deriv_rigidMotion_eq {f : ℝ → E} {s : ℝ} (Q : E →ₗᵢ[ℝ] F) (b : F)
    (hf : DifferentiableAt ℝ f s) :
    deriv (fun r ↦ Q (f r) + b) s = Q (deriv f s) :=
  ((Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).add_const b).deriv

private lemma deriv_deriv_rigidMotion_eq {γ : ℝ → E} {t : ℝ} (Q : E →ₗᵢ[ℝ] F) (b : F)
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv fun r ↦ Q (γ r) + b) t = Q (deriv (deriv γ) t) := by
  have h1 : deriv (fun r ↦ Q (γ r) + b) =ᶠ[nhds t] fun s ↦ Q (deriv γ s) := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_rigidMotion_eq Q b (hs.differentiableAt (by norm_num))
  have hd : DifferentiableAt ℝ (deriv γ) t :=
    (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).congr_of_eventuallyEq
    h1).deriv

/-- Rigid motions $x \mapsto Q(x) + b$ (with $Q : E \to_{\mathrm{li}} F$ a linear isometry) map the
unit tangent $T_\gamma(t)$ to $Q(T_\gamma(t))$ at any differentiable point $t$. -/
theorem curveTangent_rigidMotion {γ : ℝ → E} {t : ℝ} (Q : E →ₗᵢ[ℝ] F) (b : F)
    (hγ : DifferentiableAt ℝ γ t) :
    curveTangent (fun s ↦ Q (γ s) + b) t = Q (curveTangent γ t) := by
  rw [curveTangent_def, curveTangent_def, deriv_rigidMotion_eq Q b hγ, Q.norm_map, map_smul]

/-- Rigid motions $x \mapsto Q(x) + b$ map the normal acceleration $(\gamma''(t))^\perp$ to
$Q((\gamma''(t))^\perp)$ whenever $\gamma$ is $C^2$ at $t$. -/
theorem curveNormalAccel_rigidMotion {γ : ℝ → E} {t : ℝ} (Q : E →ₗᵢ[ℝ] F) (b : F)
    (hγ : ContDiffAt ℝ 2 γ t) :
    curveNormalAccel (fun s ↦ Q (γ s) + b) t = Q (curveNormalAccel γ t) := by
  rw [curveNormalAccel_def, curveNormalAccel_def,
    deriv_rigidMotion_eq Q b (hγ.differentiableAt (by norm_num)),
    deriv_deriv_rigidMotion_eq Q b hγ, Q.norm_map, Q.inner_map_map, map_sub, map_smul, map_smul]

/-- Frenet curvature $\kappa_\gamma(t)$ is invariant under ambient rigid motions
$x \mapsto Q(x) + b$ whenever $\gamma$ is $C^2$ at $t$. -/
theorem frenetCurvature_rigidMotion {γ : ℝ → E} {t : ℝ} (Q : E →ₗᵢ[ℝ] F) (b : F)
    (hγ : ContDiffAt ℝ 2 γ t) :
    frenetCurvature (fun s ↦ Q (γ s) + b) t = frenetCurvature γ t := by
  rw [frenetCurvature_def, frenetCurvature_def,
    deriv_rigidMotion_eq Q b (hγ.differentiableAt (by norm_num)),
    curveNormalAccel_rigidMotion Q b hγ, Q.norm_map, Q.norm_map]

/-- Rigid motions $x \mapsto Q(x) + b$ map the principal normal $N_\gamma(t)$ to
$Q(N_\gamma(t))$ whenever $\gamma$ is $C^2$ at $t$. -/
theorem principalNormal_rigidMotion {γ : ℝ → E} {t : ℝ} (Q : E →ₗᵢ[ℝ] F) (b : F)
    (hγ : ContDiffAt ℝ 2 γ t) :
    principalNormal (fun s ↦ Q (γ s) + b) t = Q (principalNormal γ t) := by
  rw [principalNormal_def, principalNormal_def, curveNormalAccel_rigidMotion Q b hγ,
    Q.norm_map, map_smul]

end RigidMotionInvariance

section SpaceCurves

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_dot (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dot_self (u : ℝ³) : ‖u‖ ^ 2 = ofLp u ⬝ᵥ ofLp u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]


private lemma hasDerivAt_euclidean_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma hasDerivAt_cross {f g : ℝ → ℝ³} {f' g' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ toLp 2 (ofLp (f s) ⨯₃ ofLp (g s)))
      (toLp 2 (ofLp f' ⨯₃ ofLp (g t)) + toLp 2 (ofLp (f t) ⨯₃ ofLp g')) t := by
  have hfi := hasDerivAt_euclidean_iff.mp hf
  have hgi := hasDerivAt_euclidean_iff.mp hg
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, cross_apply, Matrix.cons_val_zero]
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_deriv (by ring)
  · dsimp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, cross_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_deriv (by ring)
  · dsimp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, cross_apply, Matrix.cons_val]
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_deriv (by ring)

private lemma contDiffAt_cross {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ toLp 2 (ofLp (f s) ⨯₃ ofLp (g s))) t := by
  have hfi := contDiffAt_euclidean.mp hf
  have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, cross_apply, Matrix.cons_val_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · dsimp only [Fin.mk_one, Fin.isValue, cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · dsimp only [Fin.reduceFinMk, Fin.isValue, cross_apply, Matrix.cons_val]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma norm_sq_cross (u v : ℝ³) :
    ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [norm_sq_eq_dot_self, norm_sq_eq_dot_self u, norm_sq_eq_dot_self v, inner_eq_dot]
  simp only [cross_dot_cross, dotProduct_comm (ofLp v) (ofLp u), sq]

private lemma cross_deriv_curveNormalAccel (γ : ℝ → ℝ³) (t : ℝ) :
    toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (curveNormalAccel γ t)) =
      toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)) := by
  rw [curveNormalAccel_def]; ext i; simp [map_sub, map_smul, cross_self]

/-- The binormal vector $B_\gamma(t) = T_\gamma(t) \times N_\gamma(t)$ of a space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter $t \in \mathbb{R}$. -/
noncomputable def curveBinormal (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  toLp 2 (ofLp (curveTangent γ t) ⨯₃ ofLp (principalNormal γ t))

/-- Definitional unfolding of `InnerProductGeometry.curveBinormal`. -/
lemma curveBinormal_def (γ : ℝ → ℝ³) (t : ℝ) :
    curveBinormal γ t = toLp 2 (ofLp (curveTangent γ t) ⨯₃ ofLp (principalNormal γ t)) := by
  rfl

/-- The binormal vector of a constant space curve vanishes at every parameter. -/
@[simp]
lemma curveBinormal_const (x : ℝ³) (t : ℝ) : curveBinormal (fun _ ↦ x) t = 0 := by
  simp [curveBinormal_def]

/-- The unit tangent $T_\gamma(t)$ and binormal $B_\gamma(t)$ are orthogonal everywhere. -/
@[simp, grind =]
theorem inner_curveTangent_curveBinormal (γ : ℝ → ℝ³) (t : ℝ) :
    ⟪curveTangent γ t, curveBinormal γ t⟫ = 0 := by
  rw [curveBinormal_def, inner_eq_dot, ofLp_toLp, dot_self_cross]

/-- The binormal $B_\gamma(t)$ is orthogonal to the unit tangent $T_\gamma(t)$. -/
@[simp, grind =]
theorem inner_curveBinormal_curveTangent (γ : ℝ → ℝ³) (t : ℝ) :
    ⟪curveBinormal γ t, curveTangent γ t⟫ = 0 := by
  rw [real_inner_comm, inner_curveTangent_curveBinormal]

/-- The principal normal $N_\gamma(t)$ and binormal $B_\gamma(t)$ are orthogonal everywhere. -/
@[simp, grind =]
theorem inner_principalNormal_curveBinormal (γ : ℝ → ℝ³) (t : ℝ) :
    ⟪principalNormal γ t, curveBinormal γ t⟫ = 0 := by
  rw [curveBinormal_def, inner_eq_dot, ofLp_toLp, dot_cross_self]

/-- The binormal $B_\gamma(t)$ is orthogonal to the principal normal $N_\gamma(t)$. -/
@[simp, grind =]
theorem inner_curveBinormal_principalNormal (γ : ℝ → ℝ³) (t : ℝ) :
    ⟪curveBinormal γ t, principalNormal γ t⟫ = 0 := by
  rw [real_inner_comm, inner_principalNormal_curveBinormal]

/-- The Frenet torsion $\tau_\gamma(t) = -\|\gamma'(t)\|^{-1} \langle B'_\gamma(t),
N_\gamma(t)\rangle$ of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter
$t \in \mathbb{R}$. -/
noncomputable def frenetTorsion (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  -‖deriv γ t‖⁻¹ * ⟪deriv (curveBinormal γ) t, principalNormal γ t⟫

/-- Definitional unfolding of `InnerProductGeometry.frenetTorsion`. -/
lemma frenetTorsion_def (γ : ℝ → ℝ³) (t : ℝ) :
    frenetTorsion γ t = -‖deriv γ t‖⁻¹ * ⟪deriv (curveBinormal γ) t, principalNormal γ t⟫ := by
  rfl

/-- The Frenet torsion of a constant space curve vanishes at every parameter. -/
@[simp]
lemma frenetTorsion_const (x : ℝ³) (t : ℝ) : frenetTorsion (fun _ ↦ x) t = 0 := by
  simp [frenetTorsion_def]

/-- The Darboux angular-velocity vector
$\Omega_\gamma(t) = \tau_\gamma(t) T_\gamma(t) + \kappa_\gamma(t) B_\gamma(t)$ of a space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter $t \in \mathbb{R}$. -/
noncomputable def darbouxVector (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  frenetTorsion γ t • curveTangent γ t + frenetCurvature γ t • curveBinormal γ t

/-- Definitional unfolding of `InnerProductGeometry.darbouxVector`. -/
lemma darbouxVector_def (γ : ℝ → ℝ³) (t : ℝ) :
    darbouxVector γ t =
      frenetTorsion γ t • curveTangent γ t + frenetCurvature γ t • curveBinormal γ t := by
  rfl

/-- The Darboux vector of a constant space curve vanishes at every parameter. -/
@[simp]
lemma darbouxVector_const (x : ℝ³) (t : ℝ) : darbouxVector (fun _ ↦ x) t = 0 := by
  simp [darbouxVector_def]

/-- The Euclidean norm of $\gamma'(t) \times \gamma''(t)$ equals
$\|\gamma'(t)\| \cdot \|(\gamma''(t))^\perp\|$. -/
theorem norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel (γ : ℝ → ℝ³) (t : ℝ) :
    ‖toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))‖ =
      ‖deriv γ t‖ * ‖curveNormalAccel γ t‖ := by
  rw [← cross_deriv_curveNormalAccel]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_cross, inner_deriv_curveNormalAccel]; ring

/-- At a regular point ($\gamma'(t) \neq 0$), the normal acceleration $(\gamma''(t))^\perp$ is
nonzero if and only if $\gamma'(t) \times \gamma''(t) \neq 0$. -/
theorem curveNormalAccel_ne_zero_iff_crossProduct_ne_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) :
    curveNormalAccel γ t ≠ 0 ↔
      toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)) ≠ 0 := by
  rw [← norm_ne_zero_iff (a := curveNormalAccel γ t),
    ← norm_ne_zero_iff (a := toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))),
    norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel]
  exact ⟨fun ha ↦ mul_ne_zero (norm_ne_zero_iff.mpr hreg) ha, fun h ↦ right_ne_zero_of_mul h⟩

/-- Cross-product formula for the Frenet curvature of a space curve:
$\kappa_\gamma(t) = \|\gamma'(t) \times \gamma''(t)\| / \|\gamma'(t)\|^3$. -/
theorem frenetCurvature_eq_norm_crossProduct_div (γ : ℝ → ℝ³) (t : ℝ) :
    frenetCurvature γ t =
      ‖toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))‖ / ‖deriv γ t‖ ^ 3 := by
  rw [frenetCurvature_def, norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel]
  by_cases hreg : deriv γ t = 0
  · simp [hreg]
  · have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    field_simp [hn0]

/-- At any parameter where $\gamma'(t) \neq 0$ and $(\gamma''(t))^\perp \neq 0$, the binormal
vector $B_\gamma(t)$ has norm $1$. -/
theorem norm_curveBinormal {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ‖curveBinormal γ t‖ = 1 :=
  (TauCeti.cross_orthonormal (norm_curveTangent hreg) (norm_principalNormal hacc)
    (inner_curveTangent_principalNormal γ t)).1

/-- At any parameter where $\gamma'(t) \neq 0$ and $(\gamma''(t))^\perp \neq 0$, the Frenet frame
$(T_\gamma(t), N_\gamma(t), B_\gamma(t))$ is an orthonormal triple in $\mathbb{R}^3$. -/
theorem orthonormal_frenetFrame {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    Orthonormal ℝ ![curveTangent γ t, principalNormal γ t, curveBinormal γ t] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [norm_curveTangent hreg, norm_principalNormal hacc, norm_curveBinormal hreg hacc]

/-- The orthonormal Frenet basis $(T_\gamma(t), N_\gamma(t), B_\gamma(t))$ of
`EuclideanSpace ℝ (Fin 3)` at a point where $\gamma'(t) \neq 0$ and $(\gamma''(t))^\perp \neq 0$. -/
noncomputable def frenetOrthonormalBasis {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    OrthonormalBasis (Fin 3) ℝ ℝ³ :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_frenetFrame hreg hacc)
    (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_frenetFrame hreg hacc)

/-- Evaluating `InnerProductGeometry.frenetOrthonormalBasis` at index $0$ recovers $T_\gamma(t)$. -/
@[simp, grind =]
lemma frenetOrthonormalBasis_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    frenetOrthonormalBasis hreg hacc 0 = curveTangent γ t := by
  simp [frenetOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- Evaluating `InnerProductGeometry.frenetOrthonormalBasis` at index $1$ recovers $N_\gamma(t)$. -/
@[simp, grind =]
lemma frenetOrthonormalBasis_one {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    frenetOrthonormalBasis hreg hacc 1 = principalNormal γ t := by
  simp [frenetOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- Evaluating `InnerProductGeometry.frenetOrthonormalBasis` at index $2$ recovers $B_\gamma(t)$. -/
@[simp, grind =]
lemma frenetOrthonormalBasis_two {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    frenetOrthonormalBasis hreg hacc 2 = curveBinormal γ t := by
  simp [frenetOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- The binormal vector $B_\gamma(t)$ equals the normalized cross product
$\|\gamma'(t) \times \gamma''(t)\|^{-1} (\gamma'(t) \times \gamma''(t))$. -/
theorem curveBinormal_eq_crossProduct_deriv (γ : ℝ → ℝ³) (t : ℝ) :
    curveBinormal γ t =
      ‖toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))‖⁻¹ •
        toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)) := by
  rw [curveBinormal_def, curveTangent_def, principalNormal_def,
    norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel, _root_.mul_inv_rev, mul_comm,
    ofLp_smul, ofLp_smul, LinearMap.map_smul₂, map_smul, toLp_smul, toLp_smul, smul_smul,
    cross_deriv_curveNormalAccel]

private lemma binormal_cross_tangent {γ : ℝ → ℝ³} {t : ℝ} (hreg : deriv γ t ≠ 0) :
    toLp 2 (ofLp (curveBinormal γ t) ⨯₃ ofLp (curveTangent γ t)) = principalNormal γ t := by
  have hT : ofLp (curveTangent γ t) ⬝ᵥ ofLp (curveTangent γ t) = 1 := by
    rw [← norm_sq_eq_dot_self, norm_curveTangent hreg, one_pow]
  have hNT : ofLp (principalNormal γ t) ⬝ᵥ ofLp (curveTangent γ t) = 0 := by
    rw [← inner_eq_dot, inner_principalNormal_curveTangent]
  ext i
  simpa [curveBinormal_def, hT, hNT] using congrFun (cross_cross_eq_smul_sub_smul
    (ofLp (curveTangent γ t)) (ofLp (principalNormal γ t)) (ofLp (curveTangent γ t))) i

private lemma binormal_cross_normal {γ : ℝ → ℝ³} {t : ℝ} (hacc : curveNormalAccel γ t ≠ 0) :
    toLp 2 (ofLp (curveBinormal γ t) ⨯₃ ofLp (principalNormal γ t)) = -curveTangent γ t := by
  have hN : ofLp (principalNormal γ t) ⬝ᵥ ofLp (principalNormal γ t) = 1 := by
    rw [← norm_sq_eq_dot_self, norm_principalNormal hacc, one_pow]
  have hTN : ofLp (curveTangent γ t) ⬝ᵥ ofLp (principalNormal γ t) = 0 := by
    rw [← inner_eq_dot, inner_curveTangent_principalNormal]
  ext i
  simpa [curveBinormal_def, hN, hTN] using congrFun (cross_cross_eq_smul_sub_smul
    (ofLp (curveTangent γ t)) (ofLp (principalNormal γ t)) (ofLp (principalNormal γ t))) i

private lemma tangent_cross_binormal {γ : ℝ → ℝ³} {t : ℝ} (hreg : deriv γ t ≠ 0) :
    toLp 2 (ofLp (curveTangent γ t) ⨯₃ ofLp (curveBinormal γ t)) = -principalNormal γ t := by
  have hBT := binormal_cross_tangent hreg
  rw [← cross_anticomm, toLp_neg] at hBT
  exact neg_eq_iff_eq_neg.mp hBT

private lemma eventually_frenet_regular {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ∀ᶠ s in nhds t, ContDiffAt ℝ 3 γ s ∧ deriv γ s ≠ 0 ∧ curveNormalAccel γ s ≠ 0 := by
  have hd1 : ContDiffAt ℝ 2 (deriv γ) t := hγ.derivWithin (m := 2) (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv γ)) t := hd1.derivWithin (m := 1) (by norm_num)
  have hW := (contDiffAt_cross (hd1.of_le (by norm_num)) hd2).continuousAt
  have hW0 := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  filter_upwards [hγ.eventually (by simp), hd1.continuousAt.eventually_ne hreg,
    hW.eventually_ne hW0] with s hs3 hs_reg hs_W
  exact ⟨hs3, hs_reg, (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hs_reg).mpr hs_W⟩

private lemma hasDerivAt_curveBinormal_raw {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    let W := fun s ↦ toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp (deriv (deriv γ) s))
    let W' := toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv (deriv γ)) t))
    HasDerivAt (curveBinormal γ)
      (‖W t‖⁻¹ • (W' - (‖W t‖ ^ 2)⁻¹ • ⟪W', W t⟫ • W t)) t := by
  intro W W'
  have hd1 := ((hγ.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd2 := (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hW_deriv : HasDerivAt W W' t :=
    (hasDerivAt_cross hd1 hd2).congr_deriv (by simp [W', cross_self])
  have hW0 : W t ≠ 0 := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  exact (hasDerivAt_inv_norm_smul hW_deriv hW0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ curveBinormal_eq_crossProduct_deriv γ s)

/-- Cross-product and scalar-triple-product formula for the Frenet torsion of a $C^3$ space curve:
$\tau_\gamma(t) = \langle \gamma'(t) \times \gamma''(t), \gamma'''(t) \rangle /
\|\gamma'(t) \times \gamma''(t)\|^2$. -/
theorem frenetTorsion_eq_inner_crossProduct_div {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    frenetTorsion γ t =
      ⟪toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)), deriv (deriv (deriv γ)) t⟫ /
        ‖toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))‖ ^ 2 := by
  let W : ℝ → ℝ³ := fun s ↦ toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp (deriv (deriv γ) s))
  let W' : ℝ³ := toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv (deriv γ)) t))
  have hB' : deriv (curveBinormal γ) t =
      ‖W t‖⁻¹ • (W' - (‖W t‖ ^ 2)⁻¹ • ⟪W', W t⟫ • W t) :=
    (hasDerivAt_curveBinormal_raw hγ hreg hacc).deriv
  have hnW : ‖W t‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc)
  have hnv : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hBW_def : curveBinormal γ t = ‖W t‖⁻¹ • W t := curveBinormal_eq_crossProduct_deriv γ t
  have hWN : ⟪W t, principalNormal γ t⟫ = 0 := by
    have hBW : W t = ‖W t‖ • curveBinormal γ t := by
      rw [hBW_def, smul_smul, mul_inv_cancel₀ hnW, one_smul]
    rw [hBW, real_inner_smul_left, inner_curveBinormal_principalNormal, mul_zero]
  have hN_eq : principalNormal γ t =
      (‖W t‖⁻¹ * ‖deriv γ t‖⁻¹) • toLp 2 (ofLp (W t) ⨯₃ ofLp (deriv γ t)) := by
    rw [← binormal_cross_tangent hreg, hBW_def, curveTangent_def, ofLp_smul, ofLp_smul,
      LinearMap.map_smul₂, map_smul, toLp_smul, toLp_smul, smul_smul]
  have hquad : ⟪W', toLp 2 (ofLp (W t) ⨯₃ ofLp (deriv γ t))⟫ =
      -‖deriv γ t‖ ^ 2 * ⟪W t, deriv (deriv (deriv γ)) t⟫ := by
    have hdot : ofLp (deriv γ t) ⬝ᵥ ofLp (W t) = 0 := by simp [W, dot_self_cross]
    rw [inner_eq_dot, inner_eq_dot, norm_sq_eq_dot_self]; dsimp only [W']
    rw [cross_dot_cross, hdot, zero_mul, zero_sub,
      dotProduct_comm (ofLp (deriv (deriv (deriv γ)) t)) (ofLp (W t))]
    ring
  change _ = ⟪W t, deriv (deriv (deriv γ)) t⟫ / ‖W t‖ ^ 2
  rw [frenetTorsion_def, hB', real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, hWN, mul_zero, mul_zero, sub_zero, hN_eq, real_inner_smul_right, hquad]
  field_simp [hnW, hnv]

/-- **Third Frenet–Serret equation** (`HasDerivAt` form): at a point where $\gamma$ is $C^3$,
$\gamma'(t) \neq 0$, and $(\gamma''(t))^\perp \neq 0$, the binormal $B_\gamma$ has derivative
$-(\|\gamma'(t)\| \tau_\gamma(t)) N_\gamma(t)$. -/
theorem hasDerivAt_curveBinormal {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    HasDerivAt (curveBinormal γ)
      (-(‖deriv γ t‖ * frenetTorsion γ t) • principalNormal γ t) t := by
  have hB_diff := (hasDerivAt_curveBinormal_raw hγ hreg hacc).differentiableAt
  refine hB_diff.hasDerivAt.congr_deriv ?_
  have hBB_ev : (fun s ↦ ⟪curveBinormal γ s, curveBinormal γ s⟫) =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_frenet_regular hγ hreg hacc] with s ⟨_, hs_reg, hs_acc⟩
    rw [real_inner_self_eq_norm_sq, norm_curveBinormal hs_reg hs_acc, one_pow]
  have hBB' : ⟪curveBinormal γ t, deriv (curveBinormal γ) t⟫ = 0 := by
    have h1 := (hB_diff.hasDerivAt.inner ℝ hB_diff.hasDerivAt).unique
      ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hBB_ev)
    have hcomm := real_inner_comm (deriv (curveBinormal γ) t) (curveBinormal γ t)
    linarith
  have hT_has := hasDerivAt_curveTangent (hγ.of_le (by norm_num)) hreg
  have hTB' : ⟪curveTangent γ t, deriv (curveBinormal γ) t⟫ = 0 := by
    have h1 := (hT_has.inner ℝ hB_diff.hasDerivAt).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ inner_curveTangent_curveBinormal γ s))
    rw [real_inner_smul_left, inner_principalNormal_curveBinormal, mul_zero, add_zero] at h1
    exact h1
  have hbasis := ((TauCeti.cross_orthonormal (norm_curveTangent hreg) (norm_principalNormal hacc)
    (inner_curveTangent_principalNormal γ t)).2.2.2 (deriv (curveBinormal γ) t)).mp hTB'
  change deriv (curveBinormal γ) t = _
  rw [hbasis, ← curveBinormal_def, hBB', zero_smul, add_zero, frenetTorsion_def,
    real_inner_comm (principalNormal γ t)]
  have hnv : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  congr 1; field_simp [hnv]

/-- **Third Frenet–Serret equation**: $B'_\gamma(t) = -(\|\gamma'(t)\| \tau_\gamma(t))
N_\gamma(t)$. -/
theorem deriv_curveBinormal {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    deriv (curveBinormal γ) t = -(‖deriv γ t‖ * frenetTorsion γ t) • principalNormal γ t :=
  (hasDerivAt_curveBinormal hγ hreg hacc).deriv

/-- **Second Frenet–Serret equation** (`HasDerivAt` form): at a point where $\gamma$ is $C^3$,
$\gamma'(t) \neq 0$, and $(\gamma''(t))^\perp \neq 0$, the principal normal $N_\gamma$ has
derivative $-(\|\gamma'(t)\| \kappa_\gamma(t)) T_\gamma(t) +
(\|\gamma'(t)\| \tau_\gamma(t)) B_\gamma(t)$. -/
theorem hasDerivAt_principalNormal {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    HasDerivAt (principalNormal γ)
      (-(‖deriv γ t‖ * frenetCurvature γ t) • curveTangent γ t +
        (‖deriv γ t‖ * frenetTorsion γ t) • curveBinormal γ t) t := by
  have heq : (fun s ↦ toLp 2 (ofLp (curveBinormal γ s) ⨯₃ ofLp (curveTangent γ s)))
      =ᶠ[nhds t] principalNormal γ := by
    filter_upwards [eventually_frenet_regular hγ hreg hacc] with s ⟨_, hs_reg, _⟩
    exact binormal_cross_tangent hs_reg
  refine ((hasDerivAt_cross (hasDerivAt_curveBinormal hγ hreg hacc)
    (hasDerivAt_curveTangent (hγ.of_le (by norm_num)) hreg)).congr_of_eventuallyEq
    heq.symm).congr_deriv ?_
  rw [ofLp_smul, LinearMap.map_smul₂, ← cross_anticomm, smul_neg, neg_smul, neg_neg,
    toLp_smul, ← curveBinormal_def, ofLp_smul, map_smul, toLp_smul,
    binormal_cross_normal hacc, smul_neg, neg_smul, add_comm]

/-- **Second Frenet–Serret equation**:
$N'_\gamma(t) = -(\|\gamma'(t)\| \kappa_\gamma(t)) T_\gamma(t) +
(\|\gamma'(t)\| \tau_\gamma(t)) B_\gamma(t)$. -/
theorem deriv_principalNormal {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    deriv (principalNormal γ) t =
      -(‖deriv γ t‖ * frenetCurvature γ t) • curveTangent γ t +
        (‖deriv γ t‖ * frenetTorsion γ t) • curveBinormal γ t :=
  (hasDerivAt_principalNormal hγ hreg hacc).deriv

/-- **Arbitrary-speed Frenet–Serret system**: for a $C^3$ space curve $\gamma : \mathbb{R} \to
\mathbb{R}^3$ at $t$ with $\gamma'(t) \neq 0$ and $(\gamma''(t))^\perp \neq 0$, the moving frame
$(T_\gamma, N_\gamma, B_\gamma)$ satisfies all three Frenet–Serret differential equations with speed
factor $v = \|\gamma'(t)\|$. -/
theorem frenet_serret_equations {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    deriv (curveTangent γ) t = (‖deriv γ t‖ * frenetCurvature γ t) • principalNormal γ t ∧
      deriv (principalNormal γ) t =
        -(‖deriv γ t‖ * frenetCurvature γ t) • curveTangent γ t +
          (‖deriv γ t‖ * frenetTorsion γ t) • curveBinormal γ t ∧
      deriv (curveBinormal γ) t = -(‖deriv γ t‖ * frenetTorsion γ t) • principalNormal γ t :=
  ⟨deriv_curveTangent (hγ.of_le (by norm_num)) hreg,
    deriv_principalNormal hγ hreg hacc, deriv_curveBinormal hγ hreg hacc⟩

/-- First Darboux equation:
$T'_\gamma(t) = \|\gamma'(t)\| (\Omega_\gamma(t) \times T_\gamma(t))$. -/
theorem deriv_curveTangent_eq_darboux {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (curveTangent γ) t =
      ‖deriv γ t‖ • toLp 2 (ofLp (darbouxVector γ t) ⨯₃ ofLp (curveTangent γ t)) := by
  rw [deriv_curveTangent hγ hreg, darbouxVector_def, ofLp_add, ofLp_smul, ofLp_smul,
    LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, cross_self, smul_zero, zero_add,
    toLp_smul, binormal_cross_tangent hreg, smul_smul]

/-- Second Darboux equation:
$N'_\gamma(t) = \|\gamma'(t)\| (\Omega_\gamma(t) \times N_\gamma(t))$. -/
theorem deriv_principalNormal_eq_darboux {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    deriv (principalNormal γ) t =
      ‖deriv γ t‖ • toLp 2 (ofLp (darbouxVector γ t) ⨯₃ ofLp (principalNormal γ t)) := by
  rw [deriv_principalNormal hγ hreg hacc, darbouxVector_def, ofLp_add, ofLp_smul, ofLp_smul,
    LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, toLp_add, toLp_smul, toLp_smul,
    ← curveBinormal_def, binormal_cross_normal hacc, smul_add, smul_smul, smul_neg, smul_neg,
    smul_smul, ← neg_smul, add_comm]

/-- Third Darboux equation:
$B'_\gamma(t) = \|\gamma'(t)\| (\Omega_\gamma(t) \times B_\gamma(t))$. -/
theorem deriv_curveBinormal_eq_darboux {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    deriv (curveBinormal γ) t =
      ‖deriv γ t‖ • toLp 2 (ofLp (darbouxVector γ t) ⨯₃ ofLp (curveBinormal γ t)) := by
  rw [deriv_curveBinormal hγ hreg hacc, darbouxVector_def, ofLp_add, ofLp_smul, ofLp_smul,
    LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, cross_self, smul_zero, add_zero,
    toLp_smul, tangent_cross_binormal hreg, smul_neg, smul_neg, smul_smul, neg_smul]

/-- **Darboux angular-velocity system**: all three frame derivatives equal
$\|\gamma'(t)\| (\Omega_\gamma(t) \times \cdot)$. -/
theorem darboux_equations {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    deriv (curveTangent γ) t =
        ‖deriv γ t‖ • toLp 2 (ofLp (darbouxVector γ t) ⨯₃ ofLp (curveTangent γ t)) ∧
      deriv (principalNormal γ) t =
        ‖deriv γ t‖ • toLp 2 (ofLp (darbouxVector γ t) ⨯₃ ofLp (principalNormal γ t)) ∧
      deriv (curveBinormal γ) t =
        ‖deriv γ t‖ • toLp 2 (ofLp (darbouxVector γ t) ⨯₃ ofLp (curveBinormal γ t)) :=
  ⟨deriv_curveTangent_eq_darboux (hγ.of_le (by norm_num)) hreg,
    deriv_principalNormal_eq_darboux hγ hreg hacc, deriv_curveBinormal_eq_darboux hγ hreg hacc⟩

end SpaceCurves

end InnerProductGeometry
