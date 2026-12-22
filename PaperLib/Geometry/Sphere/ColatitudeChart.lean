module

public import PaperLib.Geometry.Sphere.GeographicChart

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Colatitude-Azimuthal Coordinates, Surface Calculus, and Stereographic Transform on S²

This module develops the colatitude-azimuthal coordinate chart on the unit `2`-sphere `S² ⊆ ℝ³`,
parametrized by colatitude `θ ∈ (0, π)` (measured from the North Pole `+e_z`) and azimuth `φ ∈ ℝ`,
together with its right-handed orthonormal frame `(e_r, e_θ, e_φ)`, surface gradient and skew
gradient, Laplace–Beltrami operator, stereographic change of variables `r = (tan (θ / 2))⁻¹`, and
polar-blowup identities for streamfunctions `ψ(θ, φ) = sin² θ * Ψ(θ, φ)`.

## Main declarations

* `Geometry.Sphere.colatUnitRadial`, `Geometry.Sphere.colatUnitTheta`,
  `Geometry.Sphere.colatUnitPhi`: colatitude-azimuthal orthonormal frame `(e_r, e_θ, e_φ)` on `S²`,
  bridged to `Geometry.Sphere.GeographicChart` via `colatUnitRadial_eq_unitNormal`,
  `colatUnitTheta_eq_neg_unitTangentTheta`, and `colatUnitPhi_eq_unitTangentPhi`.
* `Geometry.Sphere.hasDerivAt_colatUnitRadial_theta`,
  `Geometry.Sphere.hasDerivAt_colatUnitRadial_phi`, dot-product orthonormality, right-handed cyclic
  cross products, and `Geometry.Sphere.colat_eq_triad_expansion`.
* `Geometry.Sphere.colatGrad`, `Geometry.Sphere.colatSkewGrad`,
  `Geometry.Sphere.colatSkewGrad_eq`, `Geometry.Sphere.colatSkewGrad_dot_colatGrad`: surface
  gradient `(0, ∂_θ, (sin θ)⁻¹ ∂_φ)`, skew gradient `e_r ×₃ ∇_{S²} = (0, -(sin θ)⁻¹ ∂_φ, ∂_θ)`,
  and advection bracket.
* `Geometry.Sphere.colatLaplacian`, `Geometry.Sphere.planarPolarLaplacian`,
  `Geometry.Sphere.colatLaplacian_eq_of_hasDerivAt`, `Geometry.Sphere.colatLaplacian_eq`:
  spherical Laplace–Beltrami and planar polar Laplacian operators with explicit-partial formulas.
* `Geometry.Sphere.hasDerivAt_inv_tan_half`, `Geometry.Sphere.sin_eq_two_mul_div_one_add_sq`,
  `Geometry.Sphere.colatLaplacian_comp_inv_tan_half`: stereographic projection `r = cot(θ / 2)` and
  conformal Laplacian identity `Δ_{S²} ψ = ((1 + r²)² / 4) Δ_{ℝ²} Ψ`.
* `Geometry.Sphere.colatLaplacian_sin_sq_mul`,
  `Geometry.Sphere.colatSkewGrad_sin_sq_mul_dot_colatGrad`: exact polar-blowup identities for
  `ψ(θ, φ) = sin² θ * Ψ(θ, φ)`.
* `Geometry.Sphere.colatLaplacian_cos`, `Geometry.Sphere.colatUnitTheta_perturbed_dot_ne_zero`:
  spherical harmonic `cos θ` witness (`Δ_{S²}(cos θ) = -2 cos θ`) and frame/orthogonality witnesses.

## References

* Jinzi Mac Huang, Nicholas J. Moore, *A convective fluid pendulum revealing states of order and
  chaos*, arXiv:2307.13146 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Geometry.Sphere

/-! ### Colatitude-Azimuthal Frame and Bridge to Geographic Coordinates -/

/-- Outward radial unit vector `e_r` on `S²` at colatitude `θ` and azimuth `φ`. -/
noncomputable def colatUnitRadial (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

theorem colatUnitRadial_def (θ φ : ℝ) :
    colatUnitRadial θ φ = ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := rfl

/-- Southward colatitude unit tangent vector `e_θ = ∂_θ e_r` on `S²`. -/
noncomputable def colatUnitTheta (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -(Real.sin θ)]

theorem colatUnitTheta_def (θ φ : ℝ) :
    colatUnitTheta θ φ = ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -(Real.sin θ)] := rfl

/-- Eastward azimuthal unit tangent vector `e_φ` on `S²`. -/
noncomputable def colatUnitPhi (φ : ℝ) : Fin 3 → ℝ := ![-(Real.sin φ), Real.cos φ, 0]

theorem colatUnitPhi_def (φ : ℝ) : colatUnitPhi φ = ![-(Real.sin φ), Real.cos φ, 0] := rfl

/-- Identification of `colatUnitPhi` with `GeographicChart`'s `unitTangentPhi`. -/
@[simp, grind =] theorem colatUnitPhi_eq_unitTangentPhi (φ : ℝ) :
    colatUnitPhi φ = unitTangentPhi φ := by
  rw [colatUnitPhi_def, unitTangentPhi_def]

/-- Bridge between colatitude radial vector `e_r(θ, φ)` and geographic outward normal
`unitNormal (π / 2 - θ) φ`. -/
theorem colatUnitRadial_eq_unitNormal (θ φ : ℝ) :
    colatUnitRadial θ φ = unitNormal (Real.pi / 2 - θ) φ := by
  rw [colatUnitRadial_def, unitNormal_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Bridge between colatitude tangent vector `e_θ(θ, φ)` and negated geographic northward tangent
`-unitTangentTheta (π / 2 - θ) φ`. -/
theorem colatUnitTheta_eq_neg_unitTangentTheta (θ φ : ℝ) :
    colatUnitTheta θ φ = -unitTangentTheta (Real.pi / 2 - θ) φ := by
  rw [colatUnitTheta_def, unitTangentTheta_def, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  ext i; fin_cases i <;> simp

/-- The colatitude partial derivative of `colatUnitRadial θ φ` is `colatUnitTheta θ φ`. -/
theorem hasDerivAt_colatUnitRadial_theta (θ φ : ℝ) :
    HasDerivAt (fun θ' ↦ colatUnitRadial θ' φ) (colatUnitTheta θ φ) θ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [colatUnitRadial, colatUnitTheta] using (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
  · simpa [colatUnitRadial, colatUnitTheta] using (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
  · simpa [colatUnitRadial, colatUnitTheta] using Real.hasDerivAt_cos θ

/-- The azimuthal partial derivative of `colatUnitRadial θ φ` is `Real.sin θ • colatUnitPhi φ`. -/
theorem hasDerivAt_colatUnitRadial_phi (θ φ : ℝ) :
    HasDerivAt (fun φ' ↦ colatUnitRadial θ φ') (Real.sin θ • colatUnitPhi φ) φ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [colatUnitRadial, colatUnitPhi] using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
  · simpa [colatUnitRadial, colatUnitPhi] using (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  · simpa [colatUnitRadial, colatUnitPhi] using hasDerivAt_const φ (Real.cos θ)

/-- The colatitude partial derivative of `colatUnitTheta θ φ` is `-colatUnitRadial θ φ`. -/
theorem hasDerivAt_colatUnitTheta_theta (θ φ : ℝ) :
    HasDerivAt (fun θ' ↦ colatUnitTheta θ' φ) (-colatUnitRadial θ φ) θ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [colatUnitTheta, colatUnitRadial] using (Real.hasDerivAt_cos θ).mul_const (Real.cos φ)
  · simpa [colatUnitTheta, colatUnitRadial] using (Real.hasDerivAt_cos θ).mul_const (Real.sin φ)
  · simpa [colatUnitTheta, colatUnitRadial] using (Real.hasDerivAt_sin θ).fun_neg

/-- The azimuthal partial derivative of `colatUnitTheta θ φ` is `Real.cos θ • colatUnitPhi φ`. -/
theorem hasDerivAt_colatUnitTheta_phi (θ φ : ℝ) :
    HasDerivAt (fun φ' ↦ colatUnitTheta θ φ') (Real.cos θ • colatUnitPhi φ) φ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [colatUnitTheta, colatUnitPhi] using (Real.hasDerivAt_cos φ).const_mul (Real.cos θ)
  · simpa [colatUnitTheta, colatUnitPhi] using (Real.hasDerivAt_sin φ).const_mul (Real.cos θ)
  · simpa [colatUnitTheta, colatUnitPhi] using hasDerivAt_const φ (-(Real.sin θ))

@[simp, grind =] theorem colatUnitRadial_dot_self (θ φ : ℝ) :
    colatUnitRadial θ φ ⬝ᵥ colatUnitRadial θ φ = 1 := by
  rw [colatUnitRadial_eq_unitNormal, unitNormal_dot_self]

@[simp, grind =] theorem colatUnitTheta_dot_self (θ φ : ℝ) :
    colatUnitTheta θ φ ⬝ᵥ colatUnitTheta θ φ = 1 := by
  rw [colatUnitTheta_eq_neg_unitTangentTheta, neg_dotProduct, dotProduct_neg, neg_neg,
    unitTangentTheta_dot_self]

theorem colatUnitPhi_dot_self (φ : ℝ) : colatUnitPhi φ ⬝ᵥ colatUnitPhi φ = 1 := by simp

@[simp, grind =] theorem colatUnitRadial_dot_colatUnitTheta (θ φ : ℝ) :
    colatUnitRadial θ φ ⬝ᵥ colatUnitTheta θ φ = 0 := by
  rw [colatUnitRadial_eq_unitNormal, colatUnitTheta_eq_neg_unitTangentTheta, dotProduct_neg,
    unitNormal_dot_unitTangentTheta, neg_zero]

@[simp, grind =] theorem colatUnitTheta_dot_colatUnitRadial (θ φ : ℝ) :
    colatUnitTheta θ φ ⬝ᵥ colatUnitRadial θ φ = 0 := by
  rw [dotProduct_comm, colatUnitRadial_dot_colatUnitTheta]

@[simp, grind =] theorem colatUnitRadial_dot_unitTangentPhi (θ φ : ℝ) :
    colatUnitRadial θ φ ⬝ᵥ unitTangentPhi φ = 0 := by
  rw [colatUnitRadial_eq_unitNormal, unitNormal_dot_unitTangentPhi]

@[simp, grind =] theorem unitTangentPhi_dot_colatUnitRadial (θ φ : ℝ) :
    unitTangentPhi φ ⬝ᵥ colatUnitRadial θ φ = 0 := by
  rw [dotProduct_comm, colatUnitRadial_dot_unitTangentPhi]

theorem colatUnitRadial_dot_colatUnitPhi (θ φ : ℝ) :
    colatUnitRadial θ φ ⬝ᵥ colatUnitPhi φ = 0 := by simp

theorem colatUnitPhi_dot_colatUnitRadial (θ φ : ℝ) :
    colatUnitPhi φ ⬝ᵥ colatUnitRadial θ φ = 0 := by simp

@[simp, grind =] theorem colatUnitTheta_dot_unitTangentPhi (θ φ : ℝ) :
    colatUnitTheta θ φ ⬝ᵥ unitTangentPhi φ = 0 := by
  rw [colatUnitTheta_eq_neg_unitTangentTheta, neg_dotProduct, unitTangentTheta_dot_unitTangentPhi,
    neg_zero]

@[simp, grind =] theorem unitTangentPhi_dot_colatUnitTheta (θ φ : ℝ) :
    unitTangentPhi φ ⬝ᵥ colatUnitTheta θ φ = 0 := by
  rw [dotProduct_comm, colatUnitTheta_dot_unitTangentPhi]

theorem colatUnitTheta_dot_colatUnitPhi (θ φ : ℝ) :
    colatUnitTheta θ φ ⬝ᵥ colatUnitPhi φ = 0 := by simp

theorem colatUnitPhi_dot_colatUnitTheta (θ φ : ℝ) :
    colatUnitPhi φ ⬝ᵥ colatUnitTheta θ φ = 0 := by simp

/-- Right-handed cyclic cross product `e_r × e_θ = e_φ`. -/
@[simp, grind =] theorem colatUnitRadial_cross_colatUnitTheta (θ φ : ℝ) :
    colatUnitRadial θ φ ⨯₃ colatUnitTheta θ φ = colatUnitPhi φ := by
  rw [colatUnitRadial_eq_unitNormal, colatUnitTheta_eq_neg_unitTangentTheta, map_neg,
    unitNormal_cross_unitTangentTheta, neg_neg, colatUnitPhi_eq_unitTangentPhi]

/-- Right-handed cyclic cross product `e_θ × e_φ = e_r`. -/
@[simp, grind =] theorem colatUnitTheta_cross_unitTangentPhi (θ φ : ℝ) :
    colatUnitTheta θ φ ⨯₃ unitTangentPhi φ = colatUnitRadial θ φ := by
  rw [colatUnitTheta_eq_neg_unitTangentTheta, colatUnitRadial_eq_unitNormal,
    LinearMap.map_neg, LinearMap.neg_apply, unitTangentTheta_cross_unitTangentPhi, neg_neg]

theorem colatUnitTheta_cross_colatUnitPhi (θ φ : ℝ) :
    colatUnitTheta θ φ ⨯₃ colatUnitPhi φ = colatUnitRadial θ φ := by simp

/-- Right-handed cyclic cross product `e_φ × e_r = e_θ`. -/
@[simp, grind =] theorem unitTangentPhi_cross_colatUnitRadial (θ φ : ℝ) :
    unitTangentPhi φ ⨯₃ colatUnitRadial θ φ = colatUnitTheta θ φ := by
  rw [colatUnitRadial_eq_unitNormal, colatUnitTheta_eq_neg_unitTangentTheta,
    unitTangentPhi_cross_unitNormal]

theorem colatUnitPhi_cross_colatUnitRadial (θ φ : ℝ) :
    colatUnitPhi φ ⨯₃ colatUnitRadial θ φ = colatUnitTheta θ φ := by simp

/-- Reversed cross product `e_θ × e_r = -e_φ`. -/
@[simp, grind =] theorem colatUnitTheta_cross_colatUnitRadial (θ φ : ℝ) :
    colatUnitTheta θ φ ⨯₃ colatUnitRadial θ φ = -colatUnitPhi φ := by
  rw [← cross_anticomm, colatUnitRadial_cross_colatUnitTheta]

/-- Reversed cross product `e_φ × e_θ = -e_r`. -/
@[simp, grind =] theorem unitTangentPhi_cross_colatUnitTheta (θ φ : ℝ) :
    unitTangentPhi φ ⨯₃ colatUnitTheta θ φ = -colatUnitRadial θ φ := by
  rw [← cross_anticomm, colatUnitTheta_cross_unitTangentPhi]

theorem colatUnitPhi_cross_colatUnitTheta (θ φ : ℝ) :
    colatUnitPhi φ ⨯₃ colatUnitTheta θ φ = -colatUnitRadial θ φ := by simp

/-- Reversed cross product `e_r × e_φ = -e_θ`. -/
@[simp, grind =] theorem colatUnitRadial_cross_unitTangentPhi (θ φ : ℝ) :
    colatUnitRadial θ φ ⨯₃ unitTangentPhi φ = -colatUnitTheta θ φ := by
  rw [← cross_anticomm, unitTangentPhi_cross_colatUnitRadial]

theorem colatUnitRadial_cross_colatUnitPhi (θ φ : ℝ) :
    colatUnitRadial θ φ ⨯₃ colatUnitPhi φ = -colatUnitTheta θ φ := by simp

/-- Every vector in `ℝ³` expands in the orthonormal triad
`(colatUnitRadial θ φ, colatUnitTheta θ φ, colatUnitPhi φ)`. -/
theorem colat_eq_triad_expansion (θ φ : ℝ) (v : Fin 3 → ℝ) :
    v = (v ⬝ᵥ colatUnitRadial θ φ) • colatUnitRadial θ φ +
      (v ⬝ᵥ colatUnitTheta θ φ) • colatUnitTheta θ φ +
      (v ⬝ᵥ colatUnitPhi φ) • colatUnitPhi φ := by
  have h := eq_triad_expansion (Real.pi / 2 - θ) φ v
  rw [← colatUnitRadial_eq_unitNormal, ← colatUnitPhi_eq_unitTangentPhi] at h
  have hθ : (v ⬝ᵥ unitTangentTheta (Real.pi / 2 - θ) φ) • unitTangentTheta (Real.pi / 2 - θ) φ =
      (v ⬝ᵥ colatUnitTheta θ φ) • colatUnitTheta θ φ := by
    rw [colatUnitTheta_eq_neg_unitTangentTheta, dotProduct_neg, neg_smul, smul_neg, neg_neg]
  rw [hθ] at h
  conv_lhs => rw [h]
  abel

/-! ### Surface Gradient, Skew Gradient, and Laplace–Beltrami Operators -/

/-- Spherical surface gradient `∇_{S²} f = ∂_θ f e_θ + (sin θ)⁻¹ ∂_φ f e_φ` in colatitude
coordinates `(θ, φ)` on the unit `2`-sphere. -/
noncomputable def colatGrad (f : ℝ → ℝ → ℝ) (θ φ : ℝ) : Fin 3 → ℝ :=
  deriv (fun θ' ↦ f θ' φ) θ • colatUnitTheta θ φ +
    ((Real.sin θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ) • colatUnitPhi φ

theorem colatGrad_def (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatGrad f θ φ = deriv (fun θ' ↦ f θ' φ) θ • colatUnitTheta θ φ +
      ((Real.sin θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ) • colatUnitPhi φ := rfl

/-- Spherical skew gradient `∇^⊥_{S²} ψ = e_r × ∇_{S²} ψ` in colatitude coordinates `(θ, φ)`. -/
noncomputable def colatSkewGrad (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) : Fin 3 → ℝ :=
  colatUnitRadial θ φ ⨯₃ colatGrad ψ θ φ

theorem colatSkewGrad_def (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatSkewGrad ψ θ φ = colatUnitRadial θ φ ⨯₃ colatGrad ψ θ φ := rfl

/-- Laplace–Beltrami operator
`Δ_{S²} f = (sin θ)⁻¹ ∂_θ (sin θ ∂_θ f) + (sin θ)⁻² ∂_{φφ} f` on the unit `2`-sphere in
colatitude coordinates. -/
noncomputable def colatLaplacian (f : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  (Real.sin θ)⁻¹ * deriv (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ f s φ) θ') θ +
    ((Real.sin θ) ^ 2)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ f θ s) φ') φ

theorem colatLaplacian_def (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatLaplacian f θ φ =
      (Real.sin θ)⁻¹ * deriv (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ f s φ) θ') θ +
        ((Real.sin θ) ^ 2)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ f θ s) φ') φ := rfl

/-- Planar Laplacian in polar coordinates `(r, φ)`:
`Δ_{ℝ²} Ψ = r⁻¹ ∂_r (r ∂_r Ψ) + (r²)⁻¹ ∂_{φφ} Ψ`. -/
noncomputable def planarPolarLaplacian (Ψ : ℝ → ℝ → ℝ) (r φ : ℝ) : ℝ :=
  r⁻¹ * deriv (fun r' ↦ r' * deriv (fun s ↦ Ψ s φ) r') r +
    (r ^ 2)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Ψ r s) φ') φ

theorem planarPolarLaplacian_def (Ψ : ℝ → ℝ → ℝ) (r φ : ℝ) :
    planarPolarLaplacian Ψ r φ =
      r⁻¹ * deriv (fun r' ↦ r' * deriv (fun s ↦ Ψ s φ) r') r +
        (r ^ 2)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Ψ r s) φ') φ := rfl

private lemma deriv_comp_pi_div_two_sub {g : ℝ → ℝ} {θ : ℝ}
    (hg : DifferentiableAt ℝ g θ) :
    deriv (fun t ↦ g (Real.pi / 2 - t)) (Real.pi / 2 - θ) = -deriv g θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 - t) (-1) (Real.pi / 2 - θ) := by
    simpa using (hasDerivAt_id (Real.pi / 2 - θ)).const_sub (Real.pi / 2)
  have hg' : HasDerivAt g (deriv g θ) (Real.pi / 2 - (Real.pi / 2 - θ)) := by
    simpa using hg.hasDerivAt
  have hc : HasDerivAt (fun t ↦ g (Real.pi / 2 - t)) (deriv g θ * (-1)) (Real.pi / 2 - θ) := by
    simpa [Function.comp_def] using hg'.comp (Real.pi / 2 - θ) hlin
  simpa using hc.deriv

/-- Bridge between `colatGrad` and `GeographicChart`'s `sphericalGrad 1` under the latitude
reflection `t = π / 2 - θ`. -/
theorem colatGrad_eq_sphericalGrad {f : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hfθ : DifferentiableAt ℝ (fun θ' ↦ f θ' φ) θ) :
    colatGrad f θ φ =
      sphericalGrad 1 (fun t φ' ↦ f (Real.pi / 2 - t) φ') (Real.pi / 2 - θ) φ := by
  rw [colatGrad_def, sphericalGrad_def, deriv_comp_pi_div_two_sub hfθ,
    colatUnitTheta_eq_neg_unitTangentTheta, colatUnitPhi_eq_unitTangentPhi,
    Real.cos_pi_div_two_sub]
  simp [neg_smul, smul_neg]

/-- Bridge between `colatSkewGrad` and `GeographicChart`'s `sphericalSkewGrad 1` under the
latitude reflection `t = π / 2 - θ`. -/
theorem colatSkewGrad_eq_sphericalSkewGrad {ψ : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hψθ : DifferentiableAt ℝ (fun θ' ↦ ψ θ' φ) θ) :
    colatSkewGrad ψ θ φ =
      sphericalSkewGrad 1 (fun t φ' ↦ ψ (Real.pi / 2 - t) φ') (Real.pi / 2 - θ) φ := by
  rw [colatSkewGrad_def, sphericalSkewGrad_def, colatUnitRadial_eq_unitNormal,
    colatGrad_eq_sphericalGrad hψθ]

@[simp, grind =] theorem colatGrad_dot_colatUnitRadial (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatGrad f θ φ ⬝ᵥ colatUnitRadial θ φ = 0 := by
  simp [colatGrad_def, add_dotProduct, smul_dotProduct]

@[simp, grind =] theorem colatGrad_dot_colatUnitTheta (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatGrad f θ φ ⬝ᵥ colatUnitTheta θ φ = deriv (fun θ' ↦ f θ' φ) θ := by
  simp [colatGrad_def, add_dotProduct, smul_dotProduct]

@[simp, grind =] theorem colatGrad_dot_unitTangentPhi (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatGrad f θ φ ⬝ᵥ unitTangentPhi φ = (Real.sin θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ := by
  simp [colatGrad_def, add_dotProduct, smul_dotProduct]

theorem colatGrad_dot_colatUnitPhi (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatGrad f θ φ ⬝ᵥ colatUnitPhi φ = (Real.sin θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ := by
  simp

/-- The surface gradient of a constant function vanishes. -/
@[simp] theorem colatGrad_const (c θ φ : ℝ) : colatGrad (fun _ _ ↦ c) θ φ = 0 := by
  simp [colatGrad_def]

/-- Additivity of `colatGrad` at a point where partial derivatives exist. -/
theorem colatGrad_add {θ φ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hfθ : DifferentiableAt ℝ (fun θ' ↦ f θ' φ) θ)
    (hgθ : DifferentiableAt ℝ (fun θ' ↦ g θ' φ) θ)
    (hfφ : DifferentiableAt ℝ (fun φ' ↦ f θ φ') φ)
    (hgφ : DifferentiableAt ℝ (fun φ' ↦ g θ φ') φ) :
    colatGrad (fun θ' φ' ↦ f θ' φ' + g θ' φ') θ φ = colatGrad f θ φ + colatGrad g θ φ := by
  rw [colatGrad_def, colatGrad_def, colatGrad_def, deriv_fun_add hfθ hgθ, deriv_fun_add hfφ hgφ]
  simp only [mul_add, add_smul]; abel

/-- Scalar homogeneity of `colatGrad`. -/
theorem colatGrad_smul (c θ φ : ℝ) (f : ℝ → ℝ → ℝ) :
    colatGrad (fun θ' φ' ↦ c * f θ' φ') θ φ = c • colatGrad f θ φ := by
  rw [colatGrad_def, colatGrad_def, deriv_const_mul_field, deriv_const_mul_field, smul_add,
    smul_smul, smul_smul]; ring_nf

/-- Leibniz product rule for `colatGrad`. -/
theorem colatGrad_mul {θ φ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hfθ : DifferentiableAt ℝ (fun θ' ↦ f θ' φ) θ)
    (hgθ : DifferentiableAt ℝ (fun θ' ↦ g θ' φ) θ)
    (hfφ : DifferentiableAt ℝ (fun φ' ↦ f θ φ') φ)
    (hgφ : DifferentiableAt ℝ (fun φ' ↦ g θ φ') φ) :
    colatGrad (fun θ' φ' ↦ f θ' φ' * g θ' φ') θ φ =
      f θ φ • colatGrad g θ φ + g θ φ • colatGrad f θ φ := by
  rw [colatGrad_def, colatGrad_def, colatGrad_def, deriv_fun_mul hfθ hgθ, deriv_fun_mul hfφ hgφ]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Explicit frame expansion of `colatSkewGrad ψ θ φ = e_r × ∇_{S²} ψ` as
`(-(sin θ)⁻¹ ∂_φ ψ) e_θ + (∂_θ ψ) e_φ`. -/
theorem colatSkewGrad_eq (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatSkewGrad ψ θ φ =
      (-((Real.sin θ)⁻¹ * deriv (fun φ' ↦ ψ θ φ') φ)) • colatUnitTheta θ φ +
        deriv (fun θ' ↦ ψ θ' φ) θ • colatUnitPhi φ := by
  rw [colatSkewGrad_def, colatGrad_def, map_add, map_smul, map_smul,
    colatUnitRadial_cross_colatUnitTheta, colatUnitPhi_eq_unitTangentPhi,
    colatUnitRadial_cross_unitTangentPhi, smul_neg, ← neg_smul, add_comm]

@[simp, grind =] theorem colatSkewGrad_dot_colatUnitRadial (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatSkewGrad ψ θ φ ⬝ᵥ colatUnitRadial θ φ = 0 := by
  rw [colatSkewGrad_def, dotProduct_comm, dot_self_cross]

@[simp, grind =] theorem colatSkewGrad_dot_colatUnitTheta (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatSkewGrad ψ θ φ ⬝ᵥ colatUnitTheta θ φ =
      -((Real.sin θ)⁻¹ * deriv (fun φ' ↦ ψ θ φ') φ) := by
  rw [colatSkewGrad_eq]; simp [add_dotProduct, smul_dotProduct]

@[simp, grind =] theorem colatSkewGrad_dot_unitTangentPhi (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatSkewGrad ψ θ φ ⬝ᵥ unitTangentPhi φ = deriv (fun θ' ↦ ψ θ' φ) θ := by
  rw [colatSkewGrad_eq]; simp [add_dotProduct, smul_dotProduct]

theorem colatSkewGrad_dot_colatUnitPhi (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatSkewGrad ψ θ φ ⬝ᵥ colatUnitPhi φ = deriv (fun θ' ↦ ψ θ' φ) θ := by
  simp

@[simp] theorem colatSkewGrad_dot_colatGrad_self (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatSkewGrad ψ θ φ ⬝ᵥ colatGrad ψ θ φ = 0 := by
  rw [colatSkewGrad_def, dotProduct_comm, dot_cross_self]

/-- Exact advection bracket formula in colatitude coordinates:
`∇^⊥_{S²} ψ · ∇_{S²} ω = (sin θ)⁻¹ (∂_θ ψ ∂_φ ω - ∂_φ ψ ∂_θ ω)`. -/
theorem colatSkewGrad_dot_colatGrad (ψ ω : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    colatSkewGrad ψ θ φ ⬝ᵥ colatGrad ω θ φ =
      (Real.sin θ)⁻¹ * (deriv (fun θ' ↦ ψ θ' φ) θ * deriv (fun φ' ↦ ω θ φ') φ -
        deriv (fun φ' ↦ ψ θ φ') φ * deriv (fun θ' ↦ ω θ' φ) θ) := by
  rw [colatSkewGrad_eq, colatGrad_def, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul]
  simp [colatUnitPhi_eq_unitTangentPhi]; ring

private lemma contDiffAt_slice_fst {f : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (θ, φ)) :
    ContDiffAt ℝ 2 (fun θ' ↦ f θ' φ) θ :=
  hf.comp θ (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_slice_snd {f : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (θ, φ)) :
    ContDiffAt ℝ 2 (fun φ' ↦ f θ φ') φ :=
  hf.comp φ (contDiffAt_const.prodMk contDiffAt_id)

private lemma differentiableAt_deriv_of_contDiffAt {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) :
    (∀ᶠ t in nhds x, DifferentiableAt ℝ g t) ∧ DifferentiableAt ℝ (deriv g) x := by
  have hev : ∀ᶠ t in nhds x, DifferentiableAt ℝ g t := by
    filter_upwards [hg.eventually (by simp)] with t ht
    exact ht.differentiableAt two_ne_zero
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hderiv : DifferentiableAt ℝ (deriv g) x := by
    have hfun : deriv g = fun t ↦ fderiv ℝ g t 1 := rfl
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x hfderiv
  exact ⟨hev, hderiv⟩

/-- Explicit-partial algebraic formula for `colatLaplacian` given explicit first and second
partial derivatives near `(θ, φ)` away from the poles (`Real.sin θ ≠ 0`). -/
theorem colatLaplacian_eq_of_hasDerivAt {f : ℝ → ℝ → ℝ} {fθ fφ : ℝ → ℝ} {fθθ fφφ θ φ : ℝ}
    (hsin : Real.sin θ ≠ 0)
    (h1 : ∀ᶠ θ' in nhds θ, HasDerivAt (fun s ↦ f s φ) (fθ θ') θ')
    (h2 : HasDerivAt fθ fθθ θ)
    (h3 : ∀ᶠ φ' in nhds φ, HasDerivAt (fun s ↦ f θ s) (fφ φ') φ')
    (h4 : HasDerivAt fφ fφφ φ) :
    colatLaplacian f θ φ =
      fθθ + (Real.cos θ / Real.sin θ) * fθ θ + ((Real.sin θ) ^ 2)⁻¹ * fφφ := by
  have h_prod : (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ f s φ) θ') =ᶠ[nhds θ]
      fun θ' ↦ Real.sin θ' * fθ θ' := by
    filter_upwards [h1] with θ' hθ'; rw [hθ'.deriv]
  have h_phi : (fun φ' ↦ deriv (fun s ↦ f θ s) φ') =ᶠ[nhds φ] fφ := by
    filter_upwards [h3] with φ' hφ'; rw [hφ'.deriv]
  have hd_prod : HasDerivAt (fun θ' ↦ Real.sin θ' * fθ θ')
      (Real.cos θ * fθ θ + Real.sin θ * fθθ) θ :=
    (Real.hasDerivAt_sin θ).mul h2
  rw [colatLaplacian_def, h_prod.deriv_eq, hd_prod.deriv, h_phi.deriv_eq, h4.deriv]
  field_simp [hsin]; ring

/-- Expanded `deriv` formula for `colatLaplacian f θ φ` when `f` is `C²` near `(θ, φ)` and
`Real.sin θ ≠ 0`. -/
theorem colatLaplacian_eq {f : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hf : ContDiffAt ℝ 2 (Function.uncurry f) (θ, φ)) :
    colatLaplacian f θ φ =
      deriv (fun θ' ↦ deriv (fun s ↦ f s φ) θ') θ +
        (Real.cos θ / Real.sin θ) * deriv (fun s ↦ f s φ) θ +
        ((Real.sin θ) ^ 2)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ f θ s) φ') φ := by
  obtain ⟨hf1, hf2⟩ := differentiableAt_deriv_of_contDiffAt (contDiffAt_slice_fst hf)
  obtain ⟨hg1, hg2⟩ := differentiableAt_deriv_of_contDiffAt (contDiffAt_slice_snd hf)
  exact colatLaplacian_eq_of_hasDerivAt hsin
    (hf1.mono fun _ h ↦ h.hasDerivAt) hf2.hasDerivAt
    (hg1.mono fun _ h ↦ h.hasDerivAt) hg2.hasDerivAt

/-- Explicit-partial algebraic formula for `planarPolarLaplacian` given explicit radial and angular
derivatives for `r ≠ 0`. -/
theorem planarPolarLaplacian_eq_of_hasDerivAt {Ψ : ℝ → ℝ → ℝ} {Ψr Ψφ : ℝ → ℝ}
    {Ψrr Ψφφ r φ : ℝ} (hr : r ≠ 0)
    (h1 : ∀ᶠ r' in nhds r, HasDerivAt (fun s ↦ Ψ s φ) (Ψr r') r')
    (h2 : HasDerivAt Ψr Ψrr r)
    (h3 : ∀ᶠ φ' in nhds φ, HasDerivAt (fun s ↦ Ψ r s) (Ψφ φ') φ')
    (h4 : HasDerivAt Ψφ Ψφφ φ) :
    planarPolarLaplacian Ψ r φ = Ψrr + r⁻¹ * Ψr r + (r ^ 2)⁻¹ * Ψφφ := by
  have h_prod : (fun r' ↦ r' * deriv (fun s ↦ Ψ s φ) r') =ᶠ[nhds r] fun r' ↦ r' * Ψr r' := by
    filter_upwards [h1] with r' hr'; rw [hr'.deriv]
  have h_phi : (fun φ' ↦ deriv (fun s ↦ Ψ r s) φ') =ᶠ[nhds φ] Ψφ := by
    filter_upwards [h3] with φ' hφ'; rw [hφ'.deriv]
  have hd_prod : HasDerivAt (fun r' ↦ r' * Ψr r') (1 * Ψr r + r * Ψrr) r :=
    (hasDerivAt_id r).mul h2
  rw [planarPolarLaplacian_def, h_prod.deriv_eq, hd_prod.deriv, h_phi.deriv_eq, h4.deriv]
  field_simp [hr]; ring

/-- Expanded `deriv` formula for `planarPolarLaplacian Ψ r φ` when `Ψ` is `C²` near `(r, φ)` and
`r ≠ 0`. -/
theorem planarPolarLaplacian_eq {Ψ : ℝ → ℝ → ℝ} {r φ : ℝ}
    (hr : r ≠ 0) (hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) (r, φ)) :
    planarPolarLaplacian Ψ r φ =
      deriv (fun r' ↦ deriv (fun s ↦ Ψ s φ) r') r +
        r⁻¹ * deriv (fun s ↦ Ψ s φ) r +
        (r ^ 2)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Ψ r s) φ') φ := by
  obtain ⟨h1, h2⟩ := differentiableAt_deriv_of_contDiffAt (contDiffAt_slice_fst hΨ)
  obtain ⟨h3, h4⟩ := differentiableAt_deriv_of_contDiffAt (contDiffAt_slice_snd hΨ)
  exact planarPolarLaplacian_eq_of_hasDerivAt hr
    (h1.mono fun _ h ↦ h.hasDerivAt) h2.hasDerivAt
    (h3.mono fun _ h ↦ h.hasDerivAt) h4.hasDerivAt

/-! ### Stereographic Change of Variables -/

/-- Stereographic half-angle identity `sin θ = 2 r / (1 + r²)` for `r = (tan (θ / 2))⁻¹`. -/
theorem sin_eq_two_mul_div_one_add_sq (θ : ℝ) :
    let r := (Real.tan (θ / 2))⁻¹
    Real.sin θ = 2 * r / (1 + r ^ 2) := by
  dsimp only
  have htan_inv : (Real.tan (θ / 2))⁻¹ = Real.cos (θ / 2) / Real.sin (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos, inv_div]
  have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  rw [htan_inv, hsin_double]
  by_cases hs : Real.sin (θ / 2) = 0
  · simp [hs]
  · have h1 : (1 : ℝ) + (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 2 =
        1 / Real.sin (θ / 2) ^ 2 := by
      field_simp [hs]
      linear_combination Real.sin_sq_add_cos_sq (θ / 2)
    rw [h1]
    field_simp [hs]

/-- Derivative of the stereographic radial coordinate `t ↦ (tan (t / 2))⁻¹`:
`d/dt (tan (t / 2))⁻¹ = -(1 + r²) / 2` whenever `sin (θ / 2) ≠ 0`. -/
theorem hasDerivAt_inv_tan_half {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    HasDerivAt (fun t ↦ (Real.tan (t / 2))⁻¹)
      (-(1 + ((Real.tan (θ / 2))⁻¹) ^ 2) / 2) θ := by
  have h_eq : (fun t ↦ (Real.tan (t / 2))⁻¹) = fun t ↦ Real.cos (t / 2) / Real.sin (t / 2) := by
    ext t; rw [Real.tan_eq_sin_div_cos, inv_div]
  rw [h_eq]
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const (2 : ℝ)⁻¹
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-(Real.sin (θ / 2)) * (1 / 2)) θ :=
    hhalf.cos
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    hhalf.sin
  refine (hc.div hs hsin).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, inv_div]
  field_simp [hsin]; ring

/-- Conformal stereographic Laplace–Beltrami identity: for `ψ(θ, φ) = Ψ((tan (θ / 2))⁻¹, φ)`
with `Ψ` `C²` near `(r, φ)` where `r = (tan (θ / 2))⁻¹` and `θ ∈ (0, π)`,
`colatLaplacian ψ θ φ = ((1 + r²)² / 4) * planarPolarLaplacian Ψ r φ`. -/
theorem colatLaplacian_comp_inv_tan_half {Ψ : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hθ₀ : 0 < θ) (hθπ : θ < Real.pi)
    (hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) ((Real.tan (θ / 2))⁻¹, φ)) :
    let r := (Real.tan (θ / 2))⁻¹
    colatLaplacian (fun θ' φ' ↦ Ψ (Real.tan (θ' / 2))⁻¹ φ') θ φ =
      ((1 + r ^ 2) ^ 2 / 4) * planarPolarLaplacian Ψ r φ := by
  dsimp only
  let ρ : ℝ → ℝ := fun t ↦ (Real.tan (t / 2))⁻¹
  have hsin_half : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_half : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hr_ne : ρ θ ≠ 0 := by
    have htan : Real.tan (θ / 2) ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin_half hcos_half
    exact inv_ne_zero htan
  have hsin_eq : Real.sin θ = 2 * ρ θ / (1 + (ρ θ) ^ 2) := sin_eq_two_mul_div_one_add_sq θ
  have hρ_cont : ContinuousAt ρ θ := (hasDerivAt_inv_tan_half hsin_half).continuousAt
  obtain ⟨hΨ1, hΨ2⟩ := differentiableAt_deriv_of_contDiffAt (contDiffAt_slice_fst hΨ)
  have h_nhds_sin : ∀ᶠ t in nhds θ, Real.sin (t / 2) ≠ 0 :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt.eventually_ne hsin_half
  have h_nhds_diff : ∀ᶠ t in nhds θ, DifferentiableAt ℝ (fun u ↦ Ψ u φ) (ρ t) :=
    hρ_cont.eventually hΨ1
  have h_prod_ev :
      (fun t ↦ Real.sin t * deriv (fun s ↦ Ψ (ρ s) φ) t) =ᶠ[nhds θ]
        fun t ↦ -(ρ t * deriv (fun u ↦ Ψ u φ) (ρ t)) := by
    filter_upwards [h_nhds_sin, h_nhds_diff] with t hts htd
    have hdρ : HasDerivAt ρ (-(1 + (ρ t) ^ 2) / 2) t := hasDerivAt_inv_tan_half hts
    have hdc : HasDerivAt (fun s ↦ Ψ (ρ s) φ)
        (deriv (fun u ↦ Ψ u φ) (ρ t) * (-(1 + (ρ t) ^ 2) / 2)) t :=
      htd.hasDerivAt.comp t hdρ
    rw [hdc.deriv, sin_eq_two_mul_div_one_add_sq t]
    have hpos : (1 : ℝ) + (ρ t) ^ 2 ≠ 0 := by positivity
    calc
      (2 * ρ t / (1 + (ρ t) ^ 2)) * (deriv (fun u ↦ Ψ u φ) (ρ t) * (-(1 + (ρ t) ^ 2) / 2))
        = -(ρ t * deriv (fun u ↦ Ψ u φ) (ρ t)) * ((1 + (ρ t) ^ 2) / (1 + (ρ t) ^ 2)) := by
          ring
      _ = -(ρ t * deriv (fun u ↦ Ψ u φ) (ρ t)) := by rw [div_self hpos, mul_one]
  have h_mul_diff : DifferentiableAt ℝ (fun u ↦ u * deriv (fun s ↦ Ψ s φ) u) (ρ θ) :=
    differentiableAt_id.mul hΨ2
  have hd_outer :
      HasDerivAt (fun t ↦ -(ρ t * deriv (fun u ↦ Ψ u φ) (ρ t)))
        (-(deriv (fun u ↦ u * deriv (fun s ↦ Ψ s φ) u) (ρ θ) * (-(1 + (ρ θ) ^ 2) / 2))) θ :=
    (h_mul_diff.hasDerivAt.comp θ (hasDerivAt_inv_tan_half hsin_half)).fun_neg
  rw [colatLaplacian_def, planarPolarLaplacian_def, h_prod_ev.deriv_eq, hd_outer.deriv, hsin_eq]
  change (2 * ρ θ / (1 + ρ θ ^ 2))⁻¹ *
        -(deriv (fun u ↦ u * deriv (fun s ↦ Ψ s φ) u) (ρ θ) * (-(1 + ρ θ ^ 2) / 2)) +
      ((2 * ρ θ / (1 + ρ θ ^ 2)) ^ 2)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Ψ (ρ θ) s) φ') φ =
    ((1 + ρ θ ^ 2) ^ 2 / 4) *
      ((ρ θ)⁻¹ * deriv (fun r' ↦ r' * deriv (fun s ↦ Ψ s φ) r') (ρ θ) +
        (ρ θ ^ 2)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Ψ (ρ θ) s) φ') φ)
  field_simp [hr_ne]
  ring

/-! ### Polar-Blowup Identities for `ψ(θ, φ) = sin² θ * Ψ(θ, φ)` -/

/-- Explicit-partial polar-blowup Laplacian identity for `ψ(θ, φ) = sin² θ * Ψ(θ, φ)` away from
the poles (`Real.sin θ ≠ 0`): `Δ_{S²}(sin² θ * Ψ) =`
`sin² θ ∂_{θθ} Ψ + 5 sin θ cos θ ∂_θ Ψ + (4 cos² θ - 2 sin² θ) Ψ + ∂_{φφ} Ψ`. -/
theorem colatLaplacian_sin_sq_mul_of_hasDerivAt {Ψ : ℝ → ℝ → ℝ} {Ψθ Ψφ : ℝ → ℝ}
    {Ψθθ Ψφφ θ φ : ℝ} (hsin : Real.sin θ ≠ 0)
    (h1 : ∀ᶠ θ' in nhds θ, HasDerivAt (fun s ↦ Ψ s φ) (Ψθ θ') θ')
    (h2 : HasDerivAt Ψθ Ψθθ θ)
    (h3 : ∀ᶠ φ' in nhds φ, HasDerivAt (fun s ↦ Ψ θ s) (Ψφ φ') φ')
    (h4 : HasDerivAt Ψφ Ψφφ φ) :
    colatLaplacian (fun θ' φ' ↦ Real.sin θ' ^ 2 * Ψ θ' φ') θ φ =
      Real.sin θ ^ 2 * Ψθθ + 5 * Real.sin θ * Real.cos θ * Ψθ θ +
        (4 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2) * Ψ θ φ + Ψφφ := by
  let ψθ : ℝ → ℝ := fun θ' ↦
    2 * Real.sin θ' * Real.cos θ' * Ψ θ' φ + Real.sin θ' ^ 2 * Ψθ θ'
  let ψφ : ℝ → ℝ := fun φ' ↦ Real.sin θ ^ 2 * Ψφ φ'
  have h1' : ∀ᶠ θ' in nhds θ,
      HasDerivAt (fun s ↦ Real.sin s ^ 2 * Ψ s φ) (ψθ θ') θ' := by
    filter_upwards [h1] with θ' hθ'
    have hsin2 : HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin θ' * Real.cos θ') θ' := by
      simpa [pow_two] using ((Real.hasDerivAt_sin θ').fun_mul
        (Real.hasDerivAt_sin θ')).congr_deriv (by ring)
    exact hsin2.mul hθ'
  have h2' : HasDerivAt ψθ
      ((2 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2) * Ψ θ φ +
        4 * Real.sin θ * Real.cos θ * Ψθ θ + Real.sin θ ^ 2 * Ψθθ) θ := by
    have ha : HasDerivAt (fun θ' ↦ 2 * Real.sin θ' * Real.cos θ')
        (2 * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ)) θ := by
      have := ((Real.hasDerivAt_sin θ).const_mul 2).mul (Real.hasDerivAt_cos θ)
      exact this.congr_deriv (by ring)
    have hb : HasDerivAt (fun θ' ↦ Real.sin θ' ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      simpa [pow_two] using ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ)).congr_deriv
        (by ring)
    have hΨ0 : HasDerivAt (fun s ↦ Ψ s φ) (Ψθ θ) θ := h1.self_of_nhds
    exact ((ha.mul hΨ0).add (hb.mul h2)).congr_deriv (by ring)
  have h3' : ∀ᶠ φ' in nhds φ,
      HasDerivAt (fun s ↦ Real.sin θ ^ 2 * Ψ θ s) (ψφ φ') φ' := by
    filter_upwards [h3] with φ' hφ'
    exact hφ'.const_mul (Real.sin θ ^ 2)
  have h4' : HasDerivAt ψφ (Real.sin θ ^ 2 * Ψφφ) φ := h4.const_mul (Real.sin θ ^ 2)
  rw [colatLaplacian_eq_of_hasDerivAt hsin h1' h2' h3' h4']
  dsimp only [ψθ]
  field_simp [hsin]
  ring

/-- Polar-blowup Laplacian identity for `ψ(θ, φ) = sin² θ * Ψ(θ, φ)` when `Ψ` is `C²` near `(θ, φ)`
and `Real.sin θ ≠ 0`. -/
theorem colatLaplacian_sin_sq_mul {Ψ : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) (θ, φ)) :
    colatLaplacian (fun θ' φ' ↦ Real.sin θ' ^ 2 * Ψ θ' φ') θ φ =
      Real.sin θ ^ 2 * deriv (fun θ' ↦ deriv (fun s ↦ Ψ s φ) θ') θ +
        5 * Real.sin θ * Real.cos θ * deriv (fun s ↦ Ψ s φ) θ +
        (4 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2) * Ψ θ φ +
        deriv (fun φ' ↦ deriv (fun s ↦ Ψ θ s) φ') φ := by
  obtain ⟨h1, h2⟩ := differentiableAt_deriv_of_contDiffAt (contDiffAt_slice_fst hΨ)
  obtain ⟨h3, h4⟩ := differentiableAt_deriv_of_contDiffAt (contDiffAt_slice_snd hΨ)
  exact colatLaplacian_sin_sq_mul_of_hasDerivAt hsin
    (h1.mono fun _ h ↦ h.hasDerivAt) h2.hasDerivAt
    (h3.mono fun _ h ↦ h.hasDerivAt) h4.hasDerivAt

/-- Exact advection identity for `ψ(θ, φ) = sin² θ * Ψ(θ, φ)` away from the poles
(`Real.sin θ ≠ 0`):
`∇^⊥_{S²}(sin² θ * Ψ) · ∇_{S²} ω = 2 cos θ * Ψ * ∂_φ ω + sin θ * (∂_θ Ψ ∂_φ ω - ∂_φ Ψ ∂_θ ω)`. -/
theorem colatSkewGrad_sin_sq_mul_dot_colatGrad {Ψ ω : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hsin : Real.sin θ ≠ 0)
    (hΨθ : DifferentiableAt ℝ (fun θ' ↦ Ψ θ' φ) θ)
    (hΨφ : DifferentiableAt ℝ (fun φ' ↦ Ψ θ φ') φ) :
    colatSkewGrad (fun θ' φ' ↦ Real.sin θ' ^ 2 * Ψ θ' φ') θ φ ⬝ᵥ colatGrad ω θ φ =
      2 * Real.cos θ * Ψ θ φ * deriv (fun φ' ↦ ω θ φ') φ +
        Real.sin θ * (deriv (fun θ' ↦ Ψ θ' φ) θ * deriv (fun φ' ↦ ω θ φ') φ -
          deriv (fun φ' ↦ Ψ θ φ') φ * deriv (fun θ' ↦ ω θ' φ) θ) := by
  have hd_theta :
      deriv (fun θ' ↦ Real.sin θ' ^ 2 * Ψ θ' φ) θ =
        2 * Real.sin θ * Real.cos θ * Ψ θ φ +
          Real.sin θ ^ 2 * deriv (fun θ' ↦ Ψ θ' φ) θ := by
    have hsin2 : HasDerivAt (fun θ' ↦ Real.sin θ' ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      simpa [pow_two] using ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ)).congr_deriv
        (by ring)
    exact (hsin2.mul hΨθ.hasDerivAt).deriv
  have hd_phi :
      deriv (fun φ' ↦ Real.sin θ ^ 2 * Ψ θ φ') φ =
        Real.sin θ ^ 2 * deriv (fun φ' ↦ Ψ θ φ') φ := by
    exact (hΨφ.hasDerivAt.const_mul (Real.sin θ ^ 2)).deriv
  rw [colatSkewGrad_dot_colatGrad, hd_theta, hd_phi]
  field_simp [hsin]
  ring

/-! ### Nontrivial Witnesses -/

/-- The degree-`1` zonal spherical harmonic `cos θ` satisfies `Δ_{S²}(cos θ) = -2 cos θ` away
from the poles (`Real.sin θ ≠ 0`). -/
theorem colatLaplacian_cos {θ φ : ℝ} (hsin : Real.sin θ ≠ 0) :
    colatLaplacian (fun θ' _ ↦ Real.cos θ') θ φ = -2 * Real.cos θ := by
  have h1 : ∀ᶠ θ' in nhds θ, HasDerivAt (fun s ↦ Real.cos s) (-Real.sin θ') θ' :=
    Filter.Eventually.of_forall Real.hasDerivAt_cos
  have h2 : HasDerivAt (fun θ' ↦ -Real.sin θ') (-Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).fun_neg
  have h3 : ∀ᶠ φ' in nhds φ, HasDerivAt (fun _ : ℝ ↦ Real.cos θ) 0 φ' :=
    Filter.Eventually.of_forall fun φ' ↦ hasDerivAt_const φ' (Real.cos θ)
  have h4 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 φ := hasDerivAt_const φ 0
  rw [colatLaplacian_eq_of_hasDerivAt hsin h1 h2 h3 h4]
  field_simp [hsin]
  ring

/-- Concrete frame evaluation at `(π / 2, 0)`: `e_r = (1, 0, 0)`, `e_θ = (0, 0, -1)`,
`e_φ = (0, 1, 0)`. -/
theorem colatUnitRadial_pi_div_two_zero :
    colatUnitRadial (Real.pi / 2) 0 = ![1, 0, 0] := by
  simp [colatUnitRadial_def]

/-- Concrete frame evaluation at `(π / 2, 0)` for `e_θ`: `e_θ(π / 2, 0) = (0, 0, -1)`. -/
theorem colatUnitTheta_pi_div_two_zero :
    colatUnitTheta (Real.pi / 2) 0 = ![0, 0, -1] := by
  simp [colatUnitTheta_def]

/-- Concrete frame evaluation at `φ = 0` for `e_φ`: `e_φ(0) = (0, 1, 0)`. -/
theorem colatUnitPhi_zero : colatUnitPhi 0 = ![0, 1, 0] := by
  simp [unitTangentPhi_def]

/-- Perturbing `colatUnitTheta` by adding `colatUnitRadial` at `(π / 2, 0)` destroys
orthogonality to `colatUnitRadial (π / 2) 0`. -/
theorem colatUnitTheta_perturbed_dot_ne_zero :
    (colatUnitTheta (Real.pi / 2) 0 + colatUnitRadial (Real.pi / 2) 0) ⬝ᵥ
      colatUnitRadial (Real.pi / 2) 0 ≠ 0 := by
  rw [add_dotProduct, colatUnitTheta_dot_colatUnitRadial, colatUnitRadial_dot_self, zero_add]
  exact one_ne_zero

end Geometry.Sphere
