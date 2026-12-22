/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Geometry.Hyperbolic.PolarCalculus
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
public import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

import PaperLib.Geometry.Riemannian.SphereLaplacian
import PaperLib.Geometry.Riemannian.SphereMoments
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

/-!
# Spherical Harmonic Mode Decomposition on `HypSpace m`

Sphere Riemannian volume identification `riemannianVolume (𝓡 m) S^m = volume.toSphere`, spherical
eigenvalues `sphereEigenvalue m ℓ = ℓ (ℓ + m - 1)`, dimension bridges to `Nat.choose`, smooth
pure-degree orthonormal spherical harmonic basis `sphereHarmonicBasis m idx` on `S^m`, spherical
Parseval `HasSum` identities (for `L²`, gradient Dirichlet energy, and `Δ_{S^m}`), and hyperbolic
radial mode `hypPolarMode x₀ u idx r` with compact support, smoothness, radial ODE, and mode-wise
Parseval expansions.

## Main declarations

* `riemannianVolume_sphere_eq_toSphere`: `riemannianVolume (𝓡 m) S^m = volume.toSphere` for all `m`.
* `sphereEigenvalue`, `sphereEigenvalue_nonneg`, `le_sphereEigenvalue`,
  `sphereEigenvalue_eq_zero_or_le`, `finrank_sphericalHarmonicToSphereLpSubmodule`,
  `finrank_sphericalHarmonicToSphereLpSubmodule_zero`,
  `finrank_sphericalHarmonicToSphereLpSubmodule_one`,
  `finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le`.
* `SphereHarmonicIdx`, `sphereHarmonicBasis`, `sphereHarmonicBasis_mem`,
  `toLp_sphereHarmonicBasis`, `contMDiff_sphereHarmonicBasis`,
  `laplaceBeltrami_sphereHarmonicBasis`, `integral_sphereHarmonicBasis_mul`,
  `integral_inner_mgradient_sphereHarmonicBasis`.
* `sphereFourierCoeff`, `sphereFourierCoeff_laplaceBeltrami`, `hasSum_sphereFourierCoeff_sq`,
  `hasSum_sphereFourierCoeff_mul`, `hasSum_sphereEigenvalue_mul_sq_eq_integral_norm_mgradient_sq`,
  `hasSum_sphereEigenvalue_sq_mul_sq_eq_integral_laplaceBeltrami_sq`,
  `hasSum_neg_sphereEigenvalue_mul_eq_integral_mul_laplaceBeltrami`.
* `hypPolarMode`, `exists_Icc_support_hypPolarMode`, `tsupport_hypPolarMode_subset`,
  `hasCompactSupport_hypPolarMode`, `hasDerivAt_hypPolarMode`, `deriv_hypPolarMode`,
  `hasDerivAt_deriv_hypPolarMode`, `hypPolarMode_radialLaplace_eq`, `contDiff_hypPolarMode`,
  `hasSum_hypPolarMode_sq`, `hasSum_deriv_hypPolarMode_sq`, `hasSum_mgradient_hypPolarAt_sq`,
  `hasSum_hypRadialLaplace_hypPolarAt_sq`, `hasSum_laplaceBeltrami_hypPolarAt_sq`,
  `hasSum_integral_Ioi_of_nonneg`.
* `hypPolarMode_comp_hypDist_eq_zero`, `hypPolarMode_nonradial_sq_witness`.

## References

* Elvise Berchio, Debdip Ganguly, Prasun Roychowdhury, *Hardy-Rellich and second order
  Poincar\'e identities on the hyperbolic space via Bessel pairs*, arXiv:2106.03166 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Manifold MeasureTheory Metric Module MvPolynomial Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Probability
open PaperLib.Geometry.Riemannian (integral_coord_pow_four_uniformSphereMeasure
  integral_coord_sq_mul_coord_sq_uniformSphereMeasure)
open scoped ContDiff ENNReal InnerProductSpace Manifold Real

noncomputable section

namespace TauCeti.Mostow

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact
attribute [local instance] MvPolynomial.instIsOpenPosMeasureToSphereVolume

/-! ### Part 1: Riemannian Measure on `S^m` Equals `volume.toSphere` -/

section SphereMeasure

/-- On the unit round `m`-sphere `S^m ⊆ ℝ^{m+1}`, the Riemannian volume measure coincides with
Mathlib's Euclidean polar surface measure
`(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere` for every `m ≥ 0`. -/
theorem riemannianVolume_sphere_eq_toSphere (m : ℕ) :
    riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere :=
  TauCeti.riemannianVolume_sphere_eq_toSphere

end SphereMeasure

/-! ### Part 2: Spherical Eigenvalues and Dimension Bridges -/

section EigenvaluesAndFinrank

/-- Spherical Laplace–Beltrami eigenvalue `ℓ (ℓ + m - 1)` of degree-`ℓ` spherical harmonics on
`S^m ⊆ ℝ^{m+1}`. -/
def sphereEigenvalue (m ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 1)

/-- Definitional unfolding of `sphereEigenvalue`. -/
theorem sphereEigenvalue_def (m ℓ : ℕ) :
    sphereEigenvalue m ℓ = (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 1) := (rfl)

@[simp] theorem sphereEigenvalue_zero (m : ℕ) : sphereEigenvalue m 0 = 0 := by
  simp [sphereEigenvalue]

@[simp] theorem sphereEigenvalue_one (m : ℕ) : sphereEigenvalue m 1 = m := by
  simp [sphereEigenvalue]

/-- Every spherical eigenvalue `ℓ (ℓ + m - 1)` is nonnegative for all `m, ℓ : ℕ`. -/
theorem sphereEigenvalue_nonneg (m ℓ : ℕ) : 0 ≤ sphereEigenvalue m ℓ := by
  rcases ℓ with _ | k
  · simp
  · rw [sphereEigenvalue_def]
    have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

/-- For `m ≥ 1` and `ℓ ≥ 1`, `m ≤ sphereEigenvalue m ℓ`. -/
theorem le_sphereEigenvalue {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    (m : ℝ) ≤ sphereEigenvalue m ℓ := by
  rw [sphereEigenvalue_def]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  nlinarith

/-- Spectral gap on `S^m` for `m ≥ 1`: every eigenvalue is either `0` (`ℓ = 0`) or at least `m`. -/
theorem sphereEigenvalue_eq_zero_or_le {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    sphereEigenvalue m ℓ = 0 ∨ (m : ℝ) ≤ sphereEigenvalue m ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Or.inl (sphereEigenvalue_zero m)
  · exact Or.inr (le_sphereEigenvalue hm hℓ)

/-- Monotonicity of `sphereEigenvalue m` in the degree `ℓ`. -/
theorem sphereEigenvalue_mono (m : ℕ) {k ℓ : ℕ} (hkl : k ≤ ℓ) :
    sphereEigenvalue m k ≤ sphereEigenvalue m ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [Nat.eq_zero_of_le_zero hkl]
  · rw [sphereEigenvalue_def, sphereEigenvalue_def]
    have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hkl' : (k : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hkl
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]

/-- Dimension of `MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d` equals
`Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ d)`. -/
theorem finrank_sphericalHarmonicToSphereLpSubmodule (m d : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d) =
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ d) := by
  rw [MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def,
    ← (Submodule.equivMapOfInjective _
      (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) _).finrank_eq,
    MvPolynomial.finrank_sphericalHarmonicSubmodule]

/-- Degree-`0` spherical harmonics on `S^m` form a `1`-dimensional space. -/
@[simp] theorem finrank_sphericalHarmonicToSphereLpSubmodule_zero (m : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) 0) = 1 := by
  rw [finrank_sphericalHarmonicToSphereLpSubmodule,
    MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1), Fintype.card_fin,
    Nat.multichoose_eq, Nat.choose_zero_right]

/-- Degree-`1` spherical harmonics on `S^m ⊆ ℝ^{m+1}` have dimension `m + 1`. -/
@[simp] theorem finrank_sphericalHarmonicToSphereLpSubmodule_one (m : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) 1) =
      m + 1 := by
  rw [finrank_sphericalHarmonicToSphereLpSubmodule,
    MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin,
    Nat.multichoose_eq, show m + 1 + 1 - 1 = m + 1 by omega, Nat.choose_one_right]

/-- Binomial dimension formula for spherical harmonics of degree `d ≥ 2` on `S^m`:
`dim H_d(S^m) = C(m + d, d) - C(m + d - 2, d - 2)`. -/
theorem finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le (m : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d) =
      (m + d).choose d - (m + d - 2).choose (d - 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [finrank_sphericalHarmonicToSphereLpSubmodule,
    MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin,
    Nat.multichoose_eq, Nat.multichoose_eq,
    show m + 1 + (e + 2) - 1 = m + (e + 2) by omega,
    show m + 1 + e - 1 = m + (e + 2) - 2 by omega,
    show e + 2 - 2 = e by omega]

end EigenvaluesAndFinrank

/-! ### Part 3: Smooth Pure-Degree Orthonormal Spherical Harmonic Basis on `S^m` -/

section Basis

/-- Index type `Σ d, Fin (dim H_d(S^m))` for a pure-degree orthonormal spherical harmonic basis
on `S^m ⊆ ℝ^{m+1}`. -/
abbrev SphereHarmonicIdx (m : ℕ) : Type :=
  Σ d : ℕ,
    Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d))

/-- Canonical continuous (and smooth) representative of the `idx`-th orthonormal spherical harmonic
in `MvPolynomial.sphericalHarmonicToSphereHilbertBasis`. -/
def sphereHarmonicBasis (m : ℕ) (idx : SphereHarmonicIdx m) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ℝ) :=
  (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx)).choose

/-- Definitional unfolding of `sphereHarmonicBasis`. -/
theorem sphereHarmonicBasis_def (m : ℕ) (idx : SphereHarmonicIdx m) :
    sphereHarmonicBasis m idx = (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx)).choose :=
  (rfl)

/-- Every basis element `sphereHarmonicBasis m idx` belongs to `sphericalHarmonicSubmodule` of
pure degree `idx.1`. -/
theorem sphereHarmonicBasis_mem (m : ℕ) (idx : SphereHarmonicIdx m) :
    sphereHarmonicBasis m idx ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (m + 1)) idx.1 :=
  (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx)).choose_spec.1

/-- The `L²(volume.toSphere)` image of `sphereHarmonicBasis m idx` equals
`MvPolynomial.sphericalHarmonicToSphereHilbertBasis idx`. -/
@[simp]
theorem toLp_sphereHarmonicBasis (m : ℕ) (idx : SphereHarmonicIdx m) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
        (sphereHarmonicBasis m idx) =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1)) idx :=
  (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx)).choose_spec.2

/-- Every basis element `sphereHarmonicBasis m idx` is smooth (`C^∞`) on `S^m`. -/
theorem contMDiff_sphereHarmonicBasis (m : ℕ) (idx : SphereHarmonicIdx m) :
    ContMDiff (𝓡 m) 𝓘(ℝ) ∞
      (sphereHarmonicBasis m idx : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) :=
  MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule (sphereHarmonicBasis_mem m idx)

/-- Eigenvalue equation for `sphereHarmonicBasis m idx`:
`Δ_{S^m} Y_{idx} = -sphereEigenvalue m idx.1 · Y_{idx}`. -/
theorem laplaceBeltrami_sphereHarmonicBasis (m : ℕ) (idx : SphereHarmonicIdx m)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    laplaceBeltrami (𝓡 m)
        (sphereHarmonicBasis m idx : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) θ =
      -sphereEigenvalue m idx.1 * sphereHarmonicBasis m idx θ := by
  rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule
    (sphereHarmonicBasis_mem m idx) θ, sphereEigenvalue_def]

private lemma inner_toLp_toSphere_eq_integral (m : ℕ)
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ f,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ g⟫_ℝ =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, f θ * g θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere,
    g.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere] with θ h₁ h₂
  simp [h₁, h₂, mul_comm]

/-- `L²(volume.toSphere)` orthonormality of `sphereHarmonicBasis m`. -/
theorem integral_sphereHarmonicBasis_mul (m : ℕ) (i j : SphereHarmonicIdx m) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        sphereHarmonicBasis m i θ * sphereHarmonicBasis m j θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      if i = j then 1 else 0 := by
  classical
  rw [← inner_toLp_toSphere_eq_integral, toLp_sphereHarmonicBasis, toLp_sphereHarmonicBasis,
    orthonormal_iff_ite.mp
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))).orthonormal i j]

/-- Dirichlet gradient orthogonality of `sphereHarmonicBasis m` on `S^m`:
`∫ ⟪∇ Y_i, ∇ Y_j⟫ dμ_S = if i = j then sphereEigenvalue m i.1 else 0`. -/
theorem integral_inner_mgradient_sphereHarmonicBasis (m : ℕ) (i j : SphereHarmonicIdx m) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        inner ℝ
          (mgradient (𝓡 m) (sphereHarmonicBasis m i : _ → ℝ) θ)
          (mgradient (𝓡 m) (sphereHarmonicBasis m j : _ → ℝ) θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      if i = j then sphereEigenvalue m i.1 else 0 := by
  classical
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami
    ((contMDiff_sphereHarmonicBasis m i).of_le (by simp))
    (HasCompactSupport.of_compactSpace _)
    ((contMDiff_sphereHarmonicBasis m j).of_le (by simp))
  rw [riemannianVolume_sphere_eq_toSphere m] at hgreen
  simp_rw [laplaceBeltrami_sphereHarmonicBasis] at hgreen
  have hneg : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      sphereHarmonicBasis m i θ * (-sphereEigenvalue m j.1 * sphereHarmonicBasis m j θ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      -sphereEigenvalue m j.1 * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        sphereHarmonicBasis m i θ * sphereHarmonicBasis m j θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun θ ↦ by ring)
  rw [hneg, integral_sphereHarmonicBasis_mul] at hgreen
  have heq : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      inner ℝ (mgradient (𝓡 m) (sphereHarmonicBasis m i : _ → ℝ) θ)
        (mgradient (𝓡 m) (sphereHarmonicBasis m j : _ → ℝ) θ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      sphereEigenvalue m j.1 * (if i = j then (1 : ℝ) else 0) := by linarith
  rw [heq]
  split_ifs with hij
  · subst hij; ring
  · ring

end Basis

/-! ### Part 4: Spherical Parseval `HasSum` Identities on `S^m` -/

section Parseval

/-- Spherical Fourier coefficient `∫_{S^m} f(θ) Y_{idx}(θ) dθ` of `f : S^m → ℝ` with respect to
`volume.toSphere`. -/
def sphereFourierCoeff (m : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) (idx : SphereHarmonicIdx m) : ℝ :=
  ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
    f θ * sphereHarmonicBasis m idx θ ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere

/-- Definitional unfolding of `sphereFourierCoeff`. -/
theorem sphereFourierCoeff_def (m : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) (idx : SphereHarmonicIdx m) :
    sphereFourierCoeff m f idx = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      f θ * sphereHarmonicBasis m idx θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := (rfl)

/-- Spherical Fourier coefficient of the Laplace–Beltrami operator:
`sphereFourierCoeff m (Δ_{S^m} f) idx = -sphereEigenvalue m idx.1 * sphereFourierCoeff m f idx`. -/
theorem sphereFourierCoeff_laplaceBeltrami {m : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f) (idx : SphereHarmonicIdx m) :
    sphereFourierCoeff m (laplaceBeltrami (𝓡 m) f) idx =
      -sphereEigenvalue m idx.1 * sphereFourierCoeff m f idx := by
  rw [sphereFourierCoeff_def]
  have hsymm := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
    hf (HasCompactSupport.of_compactSpace _)
    ((contMDiff_sphereHarmonicBasis m idx).of_le (by simp))
  rw [riemannianVolume_sphere_eq_toSphere m] at hsymm
  rw [← hsymm]
  simp_rw [laplaceBeltrami_sphereHarmonicBasis, ← mul_assoc,
    mul_comm (f _) (-sphereEigenvalue m idx.1), mul_assoc, integral_const_mul,
    ← sphereFourierCoeff_def]

/-- **Spherical Parseval inner-product identity** on `S^m`: for any continuous `f, g : S^m → ℝ`,
`∑' idx, sphereFourierCoeff m f idx * sphereFourierCoeff m g idx = ∫_{S^m} f g dθ`. -/
theorem hasSum_sphereFourierCoeff_mul {m : ℕ}
    {f g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun idx : SphereHarmonicIdx m ↦
        sphereFourierCoeff m f idx * sphereFourierCoeff m g idx)
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        f θ * g θ ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let fC : C(S, ℝ) := ⟨f, hf⟩
  let gC : C(S, ℝ) := ⟨g, hg⟩
  let fL2 := ContinuousMap.toLp 2 μ ℝ fC
  let gL2 := ContinuousMap.toLp 2 μ ℝ gC
  have hsum := (MvPolynomial.sphericalHarmonicToSphereHilbertBasis
    (σ := Fin (m + 1))).hasSum_inner_mul_inner fL2 gL2
  rw [inner_toLp_toSphere_eq_integral] at hsum
  refine hsum.congr_fun fun idx ↦ ?_
  rw [← toLp_sphereHarmonicBasis m idx, inner_toLp_toSphere_eq_integral,
    inner_toLp_toSphere_eq_integral]
  simp only [sphereFourierCoeff_def, fC, gC, ContinuousMap.coe_mk,
    mul_comm (sphereHarmonicBasis m idx _)]

/-- **Spherical Parseval $L^2$ identity** on `S^m`: for any continuous `f : S^m → ℝ`,
`∑' idx, sphereFourierCoeff m f idx ^ 2 = ∫_{S^m} f² dθ`. -/
theorem hasSum_sphereFourierCoeff_sq {m : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ} (hf : Continuous f) :
    HasSum (fun idx : SphereHarmonicIdx m ↦ sphereFourierCoeff m f idx ^ 2)
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        f θ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  simpa only [sq] using hasSum_sphereFourierCoeff_mul hf hf

/-- **Spherical Dirichlet gradient Parseval identity** on `S^m`:
for any `C²` function `f : S^m → ℝ`,
`∑' idx, sphereEigenvalue m idx.1 * sphereFourierCoeff m f idx ^ 2 = ∫_{S^m} ‖∇_{S^m} f‖² dθ`. -/
theorem hasSum_sphereEigenvalue_mul_sq_eq_integral_norm_mgradient_sq {m : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f) :
    HasSum (fun idx : SphereHarmonicIdx m ↦
        sphereEigenvalue m idx.1 * sphereFourierCoeff m f idx ^ 2)
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ‖mgradient (𝓡 m) f θ‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami
    (hf.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hf
  rw [riemannianVolume_sphere_eq_toSphere m] at hgreen
  simp_rw [real_inner_self_eq_norm_sq] at hgreen
  have hint : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ‖mgradient (𝓡 m) f θ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        f θ * (-laplaceBeltrami (𝓡 m) f θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
    have hneg : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        f θ * (-laplaceBeltrami (𝓡 m) f θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
        -∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          f θ * laplaceBeltrami (𝓡 m) f θ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    linarith
  rw [hint]
  refine (hasSum_sphereFourierCoeff_mul hf.continuous
    (TauCeti.Manifold.continuous_laplaceBeltrami hf).neg).congr_fun fun idx ↦ ?_
  have hneg_coeff : sphereFourierCoeff m (-laplaceBeltrami (𝓡 m) f) idx =
      sphereEigenvalue m idx.1 * sphereFourierCoeff m f idx := by
    rw [sphereFourierCoeff_def]
    simp_rw [Pi.neg_apply, neg_mul, integral_neg, ← sphereFourierCoeff_def,
      sphereFourierCoeff_laplaceBeltrami hf idx, neg_mul, neg_neg]
  rw [hneg_coeff]; ring

/-- **Spherical Laplace–Beltrami Parseval identity** on `S^m`: for any `C²` function `f : S^m → ℝ`,
`∑' idx, sphereEigenvalue m idx.1 ^ 2 * sphereFourierCoeff m f idx ^ 2` equals
`∫_{S^m} (Δ_{S^m} f)² dθ`. -/
theorem hasSum_sphereEigenvalue_sq_mul_sq_eq_integral_laplaceBeltrami_sq {m : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f) :
    HasSum (fun idx : SphereHarmonicIdx m ↦
        sphereEigenvalue m idx.1 ^ 2 * sphereFourierCoeff m f idx ^ 2)
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        laplaceBeltrami (𝓡 m) f θ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  refine (hasSum_sphereFourierCoeff_sq
    (TauCeti.Manifold.continuous_laplaceBeltrami hf)).congr_fun fun idx ↦ ?_
  rw [sphereFourierCoeff_laplaceBeltrami hf idx]; ring

/-- **Spherical cross-Laplacian Parseval identity** on `S^m`: for `f` `C²` and `g` continuous,
`∑' idx, -sphereEigenvalue m idx.1 * (c_g(idx) * c_f(idx)) = ∫_{S^m} g (Δ_{S^m} f) dθ`. -/
theorem hasSum_neg_sphereEigenvalue_mul_eq_integral_mul_laplaceBeltrami {m : ℕ}
    {f g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f) (hg : Continuous g) :
    HasSum (fun idx : SphereHarmonicIdx m ↦
        -sphereEigenvalue m idx.1 * (sphereFourierCoeff m g idx * sphereFourierCoeff m f idx))
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        g θ * laplaceBeltrami (𝓡 m) f θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  refine (hasSum_sphereFourierCoeff_mul hg
    (TauCeti.Manifold.continuous_laplaceBeltrami hf)).congr_fun fun idx ↦ ?_
  rw [sphereFourierCoeff_laplaceBeltrami hf idx]; ring

end Parseval

/-! ### Part 5: Hyperbolic Radial Mode `hypPolarMode` and Polar Mode Calculus -/

section HypPolarMode

variable {m : ℕ}
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-- Spherical harmonic radial mode of `u : HypSpace m → ℝ` centered at pole `x₀`, defined for
`r > 0` by `∫_{S^m} u(hypPolarAt x₀ r θ) Y_{idx}(θ) dθ` and extended by `0` for `r ≤ 0`. -/
def hypPolarMode (x₀ : HypSpace m) (u : HypSpace m → ℝ) (idx : SphereHarmonicIdx m)
    (r : ℝ) : ℝ :=
  if 0 < r then
    ∫ θ : S, u (hypPolarAt x₀ r θ) * sphereHarmonicBasis m idx θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  else 0

/-- Definitional unfolding of `hypPolarMode`. -/
theorem hypPolarMode_def (x₀ : HypSpace m) (u : HypSpace m → ℝ) (idx : SphereHarmonicIdx m)
    (r : ℝ) :
    hypPolarMode x₀ u idx r =
      if 0 < r then
        ∫ θ : S, u (hypPolarAt x₀ r θ) * sphereHarmonicBasis m idx θ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
      else 0 := (rfl)

/-- For `r > 0`, `hypPolarMode x₀ u idx r` is the spherical Fourier coefficient of
`θ ↦ u (hypPolarAt x₀ r θ)`. -/
theorem hypPolarMode_of_pos (x₀ : HypSpace m) (u : HypSpace m → ℝ) (idx : SphereHarmonicIdx m)
    {r : ℝ} (hr : 0 < r) :
    hypPolarMode x₀ u idx r =
      ∫ θ : S, u (hypPolarAt x₀ r θ) * sphereHarmonicBasis m idx θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere :=
  ite_eq_left_iff.mpr fun h ↦ (h hr).elim

/-- For `r > 0`, `hypPolarMode x₀ u idx r` equals `sphereFourierCoeff` at radius `r`. -/
theorem hypPolarMode_eq_sphereFourierCoeff (x₀ : HypSpace m) (u : HypSpace m → ℝ)
    (idx : SphereHarmonicIdx m) {r : ℝ} (hr : 0 < r) :
    hypPolarMode x₀ u idx r = sphereFourierCoeff m (fun θ ↦ u (hypPolarAt x₀ r θ)) idx :=
  hypPolarMode_of_pos x₀ u idx hr

/-- For `r ≤ 0`, `hypPolarMode x₀ u idx r = 0`. -/
@[simp]
theorem hypPolarMode_of_nonpos (x₀ : HypSpace m) (u : HypSpace m → ℝ) (idx : SphereHarmonicIdx m)
    {r : ℝ} (hr : r ≤ 0) : hypPolarMode x₀ u idx r = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr h hr).elim

/-- If `u` has compact support away from `x₀`, all modes `hypPolarMode x₀ u idx` vanish outside a
common compact interval `[a, b] ⊂ (0, ∞)`. -/
theorem exists_Icc_support_hypPolarMode {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu_cpt : HasCompactSupport u) (hu_pole : tsupport u ⊆ {x₀}ᶜ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ (idx : SphereHarmonicIdx m) (r : ℝ), r ∉ Icc a b → hypPolarMode x₀ u idx r = 0 := by
  obtain ⟨a, b, ha, hab, _, hzero⟩ := exists_Icc_support_hypPolarAt hu_cpt hu_pole
  refine ⟨a, b, ha, hab, fun idx r hr ↦ ?_⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · exact hypPolarMode_of_nonpos x₀ u idx hr0
  · rw [hypPolarMode_of_pos x₀ u idx hr0]
    simp_rw [hzero r hr0.le hr]
    simp

/-- If `u` has compact support away from `x₀`, `tsupport (hypPolarMode x₀ u idx) ⊆ Ioi 0`. -/
theorem tsupport_hypPolarMode_subset {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu_cpt : HasCompactSupport u) (hu_pole : tsupport u ⊆ {x₀}ᶜ)
    (idx : SphereHarmonicIdx m) : tsupport (hypPolarMode x₀ u idx) ⊆ Ioi 0 := by
  obtain ⟨a, b, ha, _, hzero⟩ := exists_Icc_support_hypPolarMode hu_cpt hu_pole
  have hsub : Function.support (hypPolarMode x₀ u idx) ⊆ Icc a b := fun r hr ↦
    by_contra fun hnot ↦ hr (hzero idx r hnot)
  exact ((isClosed_Icc.closure_subset_iff.2 hsub).trans fun _ hx ↦ lt_of_lt_of_le ha hx.1)

/-- If `u` has compact support away from `x₀`, `hypPolarMode x₀ u idx` has compact support. -/
theorem hasCompactSupport_hypPolarMode {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu_cpt : HasCompactSupport u) (hu_pole : tsupport u ⊆ {x₀}ᶜ)
    (idx : SphereHarmonicIdx m) : HasCompactSupport (hypPolarMode x₀ u idx) := by
  obtain ⟨a, b, _, _, hzero⟩ := exists_Icc_support_hypPolarMode hu_cpt hu_pole
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun r hr ↦
    by_contra fun hnot ↦ hr (hzero idx r hnot)

private lemma hypPolarAt_ne {x₀ : HypSpace m} {r : ℝ} (hr : 0 < r) (θ : S) :
    hypPolarAt x₀ r θ ≠ x₀ := by
  rw [← hypDist_pos_iff, hypDist_comm, hypDist_hypPolarAt hr.le]; exact hr

private lemma contMDiff_hypPolarAt_snd (x₀ : HypSpace m) (r : ℝ) :
    ContMDiff (𝓡 m) (𝓡 (m + 1)) 2 (fun θ : S ↦ hypPolarAt x₀ r θ) :=
  ((contMDiff_hypPolarAt x₀).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
    (contMDiff_const.prodMk contMDiff_id)

private lemma contMDiffAt_hypRadialDeriv_of_ne (x₀ : HypSpace m) {x : HypSpace m}
    {g : HypSpace m → ℝ} {n : ℕ∞ω} (hn : n + 1 ≤ (∞ : ℕ∞ω))
    (hx : x ≠ x₀) (hg : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) (n + 1) g x) :
    ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) n (hypRadialDeriv x₀ g) x := by
  let _ : IsManifold (𝓡 (m + 1)) (n + 1) (HypSpace m) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) hn
  let _ : IsContMDiffRiemannianBundle (𝓡 (m + 1)) n (EuclideanSpace ℝ (Fin (m + 1)))
      (fun z : HypSpace m ↦ TangentSpace (𝓡 (m + 1)) z) :=
    IsContMDiffRiemannianBundle.of_le (le_trans (self_le_add_right n 1) hn)
  rw [show hypRadialDeriv x₀ g = fun z ↦
      inner ℝ (mgradient (𝓡 (m + 1)) g z) (hypRadialVec x₀ z) from
    funext (hypRadialDeriv_def x₀ g)]
  exact ContMDiffAt.inner_bundle (IB := 𝓡 (m + 1)) (F := EuclideanSpace ℝ (Fin (m + 1)))
    (E := fun z : HypSpace m ↦ TangentSpace (𝓡 (m + 1)) z) (b := id)
    (contMDiffAt_mgradient (n := n) hg)
    (contMDiffAt_hypRadialVec (le_trans (self_le_add_right n 1) hn) hx)

private lemma continuous_hypPolarAt_hypRadialDeriv (x₀ : HypSpace m) {g : HypSpace m → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hg : ∀ θ : S, ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 g (hypPolarAt x₀ r θ)) :
    Continuous (fun θ : S ↦ hypRadialDeriv x₀ g (hypPolarAt x₀ r θ)) := by
  rw [continuous_iff_continuousAt]; intro θ
  have hc := (contMDiffAt_hypRadialDeriv_of_ne x₀ (n := 1) (by simp) (hypPolarAt_ne hr θ)
    (by simpa only [one_add_one_eq_two] using hg θ)).continuousAt
  exact hc.comp (f := fun q : S ↦ hypPolarAt x₀ r q)
    (contMDiff_hypPolarAt_snd x₀ r).continuous.continuousAt

private lemma hasDerivAt_integral_hypPolarAt_mul (x₀ : HypSpace m) {g : HypSpace m → ℝ}
    (hg : ∀ {t : ℝ}, 0 < t → ∀ θ : S, ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 g (hypPolarAt x₀ t θ))
    (idx : SphereHarmonicIdx m) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun t ↦ ∫ θ : S, g (hypPolarAt x₀ t θ) * sphereHarmonicBasis m idx θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
      (hypPolarMode x₀ (hypRadialDeriv x₀ g) idx r) r := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let F : ℝ → S → ℝ := fun t θ ↦ g (hypPolarAt x₀ t θ) * sphereHarmonicBasis m idx θ
  let F' : ℝ → S → ℝ := fun t θ ↦
    hypRadialDeriv x₀ g (hypPolarAt x₀ t θ) * sphereHarmonicBasis m idx θ
  have hball_sub : ball r (r / 2) ⊆ Ioi (0 : ℝ) := fun t ht ↦ by
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht; change 0 < t; linarith [ht.2]
  have hF'cont : ContinuousOn (fun p : ℝ × S ↦ F' p.1 p.2) (closedBall r (r / 2) ×ˢ univ) := by
    intro p hp
    have ht_pos : 0 < p.1 := by
      have hmem := mem_closedBall.mp hp.1
      rw [Real.dist_eq, abs_sub_le_iff] at hmem; linarith [hmem.2]
    have hrad_c : ContinuousAt (hypRadialDeriv x₀ g) (hypPolarAt x₀ p.1 p.2) :=
      (contMDiffAt_hypRadialDeriv_of_ne x₀ (n := 1) (by simp)
        (hypPolarAt_ne ht_pos p.2)
        (by simpa only [one_add_one_eq_two] using hg ht_pos p.2)).continuousAt
    have hcomp_c : ContinuousAt (fun q : ℝ × S ↦ hypRadialDeriv x₀ g (hypPolarAt x₀ q.1 q.2)) p :=
      hrad_c.comp (f := fun q : ℝ × S ↦ hypPolarAt x₀ q.1 q.2)
        (contMDiff_hypPolarAt x₀).continuous.continuousAt
    exact (hcomp_c.mul
      ((sphereHarmonicBasis m idx).continuous.comp continuous_snd).continuousAt).continuousWithinAt
  have hK : IsCompact (closedBall r (r / 2) ×ˢ (univ : Set S)) :=
    (isCompact_closedBall r (r / 2)).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'cont
  have hF_cont : ∀ t ∈ ball r (r / 2), Continuous (F t) := fun t ht ↦ by
    rw [continuous_iff_continuousAt]; intro θ
    have hc := (hg (hball_sub ht) θ).continuousAt.comp
      (contMDiff_hypPolarAt_snd x₀ t).continuous.continuousAt
    exact hc.mul (sphereHarmonicBasis m idx).continuous.continuousAt
  have hF_meas : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.mono (ball_mem_nhds r (half_pos hr)) fun t ht ↦
      (hF_cont t ht).aestronglyMeasurable
  have hF_int : Integrable (F r) μ :=
    (hF_cont r (mem_ball_self (half_pos hr))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' r) μ := by
    have hcont : Continuous (F' r) := by
      rw [continuous_iff_continuousAt]; intro θ
      have hnh : closedBall r (r / 2) ×ˢ (univ : Set S) ∈ 𝓝 (r, θ) := by
        rw [nhds_prod_eq]; exact Filter.prod_mem_prod (closedBall_mem_nhds r (half_pos hr)) univ_mem
      exact ((hF'cont (r, θ) ⟨mem_closedBall_self (by positivity), mem_univ θ⟩).continuousAt
        hnh).comp (continuous_const.prodMk continuous_id).continuousAt
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂μ, ∀ t ∈ ball r (r / 2), ‖F' t θ‖ ≤ C :=
    Filter.Eventually.of_forall fun θ t ht ↦ hC (t, θ) ⟨ball_subset_closedBall ht, mem_univ θ⟩
  have h_diff : ∀ᵐ θ ∂μ, ∀ t ∈ ball r (r / 2), HasDerivAt (fun τ ↦ F τ θ) (F' t θ) t := by
    refine Filter.Eventually.of_forall fun θ t ht ↦ ?_
    have hg_md : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) g (hypPolarAt x₀ t θ) :=
      (hg (hball_sub ht) θ).mdifferentiableAt (by simp)
    have hcd : DifferentiableAt ℝ (fun τ ↦ g (hypPolarAt x₀ τ θ)) t :=
      (hg_md.comp t (((contMDiff_hypPolarAt x₀).comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) t)).differentiableAt
    have hd := hcd.hasDerivAt
    rw [← hypRadialDeriv_hypPolarAt (hball_sub ht) θ hg_md] at hd
    exact hd.mul_const (sphereHarmonicBasis m idx θ)
  rw [hypPolarMode_of_pos x₀ (hypRadialDeriv x₀ g) idx hr]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds r (half_pos hr))
    hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff).2

/-- Differentiating `hypPolarMode` under the sphere integral for `r > 0`:
`(d/dr) (hypPolarMode x₀ u idx)(r) = hypPolarMode x₀ (hypRadialDeriv x₀ u) idx r`. -/
theorem hasDerivAt_hypPolarMode {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 u) (idx : SphereHarmonicIdx m)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (hypPolarMode x₀ u idx) (hypPolarMode x₀ (hypRadialDeriv x₀ u) idx r) r := by
  have hmain := hasDerivAt_integral_hypPolarAt_mul x₀ (fun _ _ ↦ hu.contMDiffAt) idx hr
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds r (half_pos hr)] with t ht
  have ht_pos : 0 < t := by
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht; linarith [ht.2]
  exact hypPolarMode_of_pos x₀ u idx ht_pos

/-- For `u` `C²` and `r > 0`,
`deriv (hypPolarMode x₀ u idx) r = hypPolarMode x₀ (hypRadialDeriv x₀ u) idx r`. -/
theorem deriv_hypPolarMode {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 u) (idx : SphereHarmonicIdx m)
    {r : ℝ} (hr : 0 < r) :
    deriv (hypPolarMode x₀ u idx) r = hypPolarMode x₀ (hypRadialDeriv x₀ u) idx r :=
  (hasDerivAt_hypPolarMode hu idx hr).deriv

/-- Second derivative of `hypPolarMode` under the sphere integral for `r > 0` when `u` is `C³`
(or `C^∞`): `deriv (hypPolarMode x₀ u idx)` is differentiable at `r > 0` with derivative
`hypPolarMode x₀ (hypRadialDeriv x₀ (hypRadialDeriv x₀ u)) idx r`. -/
theorem hasDerivAt_deriv_hypPolarMode {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 3 u) (idx : SphereHarmonicIdx m)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (hypPolarMode x₀ u idx))
      (hypPolarMode x₀ (hypRadialDeriv x₀ (hypRadialDeriv x₀ u)) idx r) r := by
  have hv_cd2 : ∀ {t : ℝ}, 0 < t → ∀ θ : S,
      ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ) 2 (hypRadialDeriv x₀ u) (hypPolarAt x₀ t θ) := fun ht θ ↦
    contMDiffAt_hypRadialDeriv_of_ne x₀ (n := 2) (by simp) (hypPolarAt_ne ht θ)
      (by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hu.contMDiffAt)
  have hmain := hasDerivAt_integral_hypPolarAt_mul x₀ hv_cd2 idx hr
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds r (half_pos hr)] with t ht
  have ht_pos : 0 < t := by
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht; linarith [ht.2]
  rw [deriv_hypPolarMode (hu.of_le (by norm_num)) idx ht_pos,
    hypPolarMode_of_pos x₀ _ idx ht_pos]

/-- Radial Laplacian mode identity for `r > 0` and `C³` `u`:
`(hypPolarMode x₀ u idx)''(r) + m coth(r) (hypPolarMode x₀ u idx)'(r) =
  hypPolarMode x₀ (hypRadialLaplace x₀ u) idx r`. -/
theorem hypPolarMode_radialLaplace_eq {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 3 u) (idx : SphereHarmonicIdx m)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (hypPolarMode x₀ u idx)) r +
        (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv (hypPolarMode x₀ u idx) r =
      hypPolarMode x₀ (hypRadialLaplace x₀ u) idx r := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  rw [(hasDerivAt_deriv_hypPolarMode hu idx hr).deriv,
    deriv_hypPolarMode (hu.of_le (by norm_num)) idx hr,
    hypPolarMode_of_pos x₀ _ idx hr, hypPolarMode_of_pos x₀ _ idx hr,
    hypPolarMode_of_pos x₀ _ idx hr]
  have hc_rr : Continuous (fun θ : S ↦
      hypRadialDeriv x₀ (hypRadialDeriv x₀ u) (hypPolarAt x₀ r θ)) :=
    continuous_hypPolarAt_hypRadialDeriv x₀ hr fun θ ↦
      contMDiffAt_hypRadialDeriv_of_ne x₀ (n := 2) (by simp) (hypPolarAt_ne hr θ)
        (by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hu.contMDiffAt)
  have hc_r : Continuous (fun θ : S ↦ hypRadialDeriv x₀ u (hypPolarAt x₀ r θ)) :=
    continuous_hypPolarAt_hypRadialDeriv x₀ hr fun _ ↦ (hu.of_le (by norm_num)).contMDiffAt
  have hint1 : Integrable (fun θ : S ↦
      hypRadialDeriv x₀ (hypRadialDeriv x₀ u) (hypPolarAt x₀ r θ) *
        sphereHarmonicBasis m idx θ) μ :=
    (hc_rr.mul (sphereHarmonicBasis m idx).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun θ : S ↦
      ((m : ℝ) * (Real.cosh r / Real.sinh r)) *
        (hypRadialDeriv x₀ u (hypPolarAt x₀ r θ) * sphereHarmonicBasis m idx θ)) μ :=
    ((hc_r.mul (sphereHarmonicBasis m idx).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [← integral_const_mul, ← integral_add hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [hypRadialLaplace_of_ne (hypPolarAt_ne hr θ), hypDist_hypPolarAt hr.le]; ring

/-- Global `C^∞` smoothness of `hypPolarMode x₀ u idx` on `ℝ` when `u` is `C^∞` with compact
support away from `x₀`. -/
theorem contDiff_hypPolarMode {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ u) (hu_cpt : HasCompactSupport u)
    (hu_pole : tsupport u ⊆ {x₀}ᶜ) (idx : SphereHarmonicIdx m) :
    ContDiff ℝ ∞ (hypPolarMode x₀ u idx) := by
  have hderiv_all : ∀ (v : HypSpace m → ℝ), ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ v →
      HasCompactSupport v → tsupport v ⊆ {x₀}ᶜ →
      ∀ r : ℝ, HasDerivAt (hypPolarMode x₀ v idx)
        (hypPolarMode x₀ (hypRadialDeriv x₀ v) idx r) r := by
    intro v hv hv_cpt hv_pole r
    obtain ⟨a, _, ha, _, hzero⟩ := exists_Icc_support_hypPolarMode hv_cpt hv_pole
    rcases le_or_gt r 0 with hr | hr
    · have hev : hypPolarMode x₀ v idx =ᶠ[𝓝 r] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds (lt_of_le_of_lt hr ha)) fun t ht ↦
          hzero idx t fun hmem ↦ (not_le.mpr ht) hmem.1
      rw [hypPolarMode_of_nonpos x₀ _ idx hr]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    · exact hasDerivAt_hypPolarMode (hv.of_le (by simp)) idx hr
  suffices hfin : ∀ (n : ℕ) (v : HypSpace m → ℝ), ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ v →
      HasCompactSupport v → tsupport v ⊆ {x₀}ᶜ → ContDiff ℝ n (hypPolarMode x₀ v idx) from
    contDiff_infty.mpr fun n ↦ hfin n u hu hu_cpt hu_pole
  intro n
  induction n with
  | zero =>
    intro v hv hv_cpt hv_pole
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun r ↦
      (hderiv_all v hv hv_cpt hv_pole r).continuousAt)
  | succ n ih =>
    intro v hv hv_cpt hv_pole
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hderiv_all v hv hv_cpt hv_pole r).differentiableAt,
      ⟨fun h ↦ by simp at h, ?_⟩⟩
    rw [show deriv (hypPolarMode x₀ v idx) = hypPolarMode x₀ (hypRadialDeriv x₀ v) idx from
      funext fun r ↦ (hderiv_all v hv hv_cpt hv_pole r).deriv]
    exact ih (hypRadialDeriv x₀ v) (contMDiff_hypRadialDeriv hv hv_pole)
      (hasCompactSupport_hypRadialDeriv x₀ hv_cpt)
      ((tsupport_hypRadialDeriv_subset x₀ v).trans hv_pole)

/-- Mode-wise `L²(S^m)` Parseval expansion at radius `r > 0`:
`∑' idx, hypPolarMode x₀ u idx r ^ 2 = ∫_{S^m} u(hypPolarAt x₀ r θ)² dθ`. -/
theorem hasSum_hypPolarMode_sq {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : Continuous u) {r : ℝ} (hr : 0 < r) :
    HasSum (fun idx : SphereHarmonicIdx m ↦ hypPolarMode x₀ u idx r ^ 2)
      (∫ θ : S, u (hypPolarAt x₀ r θ) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  simp_rw [hypPolarMode_eq_sphereFourierCoeff x₀ u _ hr]
  exact hasSum_sphereFourierCoeff_sq
    (hu.comp ((contMDiff_hypPolarAt x₀).continuous.comp (continuous_const.prodMk continuous_id)))

/-- Mode-wise radial gradient Parseval expansion at radius `r > 0`:
`∑' idx, (hypPolarMode x₀ u idx)'(r)² = ∫_{S^m} ‖∇_{r, H} u(hypPolarAt x₀ r θ)‖² dθ`. -/
theorem hasSum_deriv_hypPolarMode_sq {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 u) {r : ℝ} (hr : 0 < r) :
    HasSum (fun idx : SphereHarmonicIdx m ↦ deriv (hypPolarMode x₀ u idx) r ^ 2)
      (∫ θ : S, ‖hypRadialGrad x₀ u (hypPolarAt x₀ r θ)‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  simp_rw [deriv_hypPolarMode hu _ hr, hypPolarMode_eq_sphereFourierCoeff x₀ _ _ hr,
    norm_hypRadialGrad_sq]
  exact hasSum_sphereFourierCoeff_sq
    (continuous_hypPolarAt_hypRadialDeriv x₀ hr fun _ ↦ hu.contMDiffAt)

private lemma continuous_norm_sq_mgradient_sphere {f : S → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f) :
    Continuous (fun θ : S ↦ ‖mgradient (𝓡 m) f θ‖ ^ 2) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  let _ : IsManifold (𝓡 m) ((1 : ℕ∞ω) + 1) S := inferInstance
  rw [continuous_iff_continuousAt]; intro θ
  exact (ContMDiffAt.inner_bundle (IB := 𝓡 m) (F := EuclideanSpace ℝ (Fin m))
    (E := fun z : S ↦ TangentSpace (𝓡 m) z) (b := id)
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf.contMDiffAt))
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf.contMDiffAt))
    ).continuousAt

/-- Mode-wise full gradient energy Parseval expansion at radius `r > 0`:
`∑' idx, ((hypPolarMode x₀ u idx)'(r)² + (sinh r)⁻² λ_{m, idx.1} hypPolarMode x₀ u idx r²) =
  ∫_{S^m} ‖∇_H u(hypPolarAt x₀ r θ)‖² dθ`. -/
theorem hasSum_mgradient_hypPolarAt_sq {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 u) {r : ℝ} (hr : 0 < r) :
    HasSum (fun idx : SphereHarmonicIdx m ↦
        deriv (hypPolarMode x₀ u idx) r ^ 2 +
          (Real.sinh r)⁻¹ ^ 2 * sphereEigenvalue m idx.1 * hypPolarMode x₀ u idx r ^ 2)
      (∫ θ : S, ‖mgradient (𝓡 (m + 1)) u (hypPolarAt x₀ r θ)‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let f : S → ℝ := fun θ ↦ u (hypPolarAt x₀ r θ)
  have hf_cd2 : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f := hu.comp (contMDiff_hypPolarAt_snd x₀ r)
  have h1 := hasSum_deriv_hypPolarMode_sq (x₀ := x₀) hu hr
  have h2 := (hasSum_sphereEigenvalue_mul_sq_eq_integral_norm_mgradient_sq hf_cd2).mul_left
    ((Real.sinh r)⁻¹ ^ 2)
  have hrad_int : Integrable (fun θ : S ↦ ‖hypRadialGrad x₀ u (hypPolarAt x₀ r θ)‖ ^ 2) μ := by
    simp_rw [norm_hypRadialGrad_sq]
    exact ((continuous_hypPolarAt_hypRadialDeriv x₀ hr fun _ ↦ hu.contMDiffAt).pow 2
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsph_int : Integrable
      (fun θ : S ↦ (Real.sinh r)⁻¹ ^ 2 * ‖mgradient (𝓡 m) f θ‖ ^ 2) μ :=
    ((continuous_norm_sq_mgradient_sphere hf_cd2).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum := h1.add h2
  have hpt : ∫ θ : S, ‖mgradient (𝓡 (m + 1)) u (hypPolarAt x₀ r θ)‖ ^ 2 ∂μ =
      ∫ θ : S, ‖hypRadialGrad x₀ u (hypPolarAt x₀ r θ)‖ ^ 2 ∂μ +
        (Real.sinh r)⁻¹ ^ 2 * ∫ θ : S, ‖mgradient (𝓡 m) f θ‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_add hrad_int hsph_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hu_md : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) u (hypPolarAt x₀ r θ) :=
      hu.mdifferentiable (by norm_num) _
    rw [norm_sq_mgradient_hypPolarAt hr θ hu_md, norm_hypRadialGrad_sq,
      hypRadialDeriv_hypPolarAt hr θ hu_md]
  rw [hpt]
  refine hsum.congr_fun fun idx ↦ ?_
  rw [hypPolarMode_eq_sphereFourierCoeff x₀ u idx hr]; ring

/-- Mode-wise radial Laplacian Parseval expansion at radius `r > 0`:
`∑' idx, hypPolarMode x₀ (hypRadialLaplace x₀ u) idx r ^ 2 =
  ∫_{S^m} (Δ_{r, H} u(hypPolarAt x₀ r θ))² dθ`. -/
theorem hasSum_hypRadialLaplace_hypPolarAt_sq {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 3 u) {r : ℝ} (hr : 0 < r) :
    HasSum (fun idx : SphereHarmonicIdx m ↦ hypPolarMode x₀ (hypRadialLaplace x₀ u) idx r ^ 2)
      (∫ θ : S, hypRadialLaplace x₀ u (hypPolarAt x₀ r θ) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  have hc_rr : Continuous (fun θ : S ↦
      hypRadialDeriv x₀ (hypRadialDeriv x₀ u) (hypPolarAt x₀ r θ)) :=
    continuous_hypPolarAt_hypRadialDeriv x₀ hr fun θ ↦
      contMDiffAt_hypRadialDeriv_of_ne x₀ (n := 2) (by simp) (hypPolarAt_ne hr θ)
        (by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hu.contMDiffAt)
  have hc_r : Continuous (fun θ : S ↦ hypRadialDeriv x₀ u (hypPolarAt x₀ r θ)) :=
    continuous_hypPolarAt_hypRadialDeriv x₀ hr fun _ ↦ (hu.of_le (by norm_num)).contMDiffAt
  have hc : Continuous (fun θ : S ↦ hypRadialLaplace x₀ u (hypPolarAt x₀ r θ)) := by
    rw [show (fun θ : S ↦ hypRadialLaplace x₀ u (hypPolarAt x₀ r θ)) = fun θ : S ↦
        hypRadialDeriv x₀ (hypRadialDeriv x₀ u) (hypPolarAt x₀ r θ) +
          (m : ℝ) * (Real.cosh r / Real.sinh r) * hypRadialDeriv x₀ u (hypPolarAt x₀ r θ) from
      funext fun θ ↦ by rw [hypRadialLaplace_of_ne (hypPolarAt_ne hr θ), hypDist_hypPolarAt hr.le]]
    exact hc_rr.add (continuous_const.mul hc_r)
  simp_rw [hypPolarMode_eq_sphereFourierCoeff x₀ _ _ hr]
  exact hasSum_sphereFourierCoeff_sq hc

/-- Mode-wise full Laplace–Beltrami Parseval expansion at radius `r > 0`:
`∑' idx, (hypPolarMode x₀ (hypRadialLaplace x₀ u) idx r -`
`  (sinh r)⁻² λ_{m, idx.1} hypPolarMode x₀ u idx r)² =`
`  ∫_{S^m} (Δ_H u(hypPolarAt x₀ r θ))² dθ`. -/
theorem hasSum_laplaceBeltrami_hypPolarAt_sq {x₀ : HypSpace m} {u : HypSpace m → ℝ}
    (hu : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 3 u) {r : ℝ} (hr : 0 < r) :
    HasSum (fun idx : SphereHarmonicIdx m ↦
        (hypPolarMode x₀ (hypRadialLaplace x₀ u) idx r -
          (Real.sinh r)⁻¹ ^ 2 * sphereEigenvalue m idx.1 * hypPolarMode x₀ u idx r) ^ 2)
      (∫ θ : S, laplaceBeltrami (𝓡 (m + 1)) u (hypPolarAt x₀ r θ) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let f : S → ℝ := fun θ ↦ u (hypPolarAt x₀ r θ)
  have hf_cd2 : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f :=
    (hu.of_le (by norm_num)).comp (contMDiff_hypPolarAt_snd x₀ r)
  have hΔ_cont : Continuous (fun θ : S ↦ laplaceBeltrami (𝓡 (m + 1)) u (hypPolarAt x₀ r θ)) :=
    (TauCeti.Manifold.continuous_laplaceBeltrami (hu.of_le (by norm_num))).comp
      (contMDiff_hypPolarAt_snd x₀ r).continuous
  refine (hasSum_sphereFourierCoeff_sq hΔ_cont).congr_fun fun idx ↦ ?_
  have hcoeff :
      sphereFourierCoeff m (fun θ ↦ laplaceBeltrami (𝓡 (m + 1)) u (hypPolarAt x₀ r θ)) idx =
        hypPolarMode x₀ (hypRadialLaplace x₀ u) idx r -
          (Real.sinh r)⁻¹ ^ 2 * sphereEigenvalue m idx.1 * hypPolarMode x₀ u idx r := by
    rw [sphereFourierCoeff_def, hypPolarMode_of_pos x₀ _ idx hr,
      hypPolarMode_eq_sphereFourierCoeff x₀ u idx hr]
    have hpt : ∀ θ : S, laplaceBeltrami (𝓡 (m + 1)) u (hypPolarAt x₀ r θ) =
        hypRadialLaplace x₀ u (hypPolarAt x₀ r θ) +
          (Real.sinh r)⁻¹ ^ 2 * laplaceBeltrami (𝓡 m) f θ := fun θ ↦ by
      rw [laplaceBeltrami_hypPolarAt hr θ (hu.of_le (by norm_num) |>.contMDiffAt),
        hypRadialLaplace_hypPolarAt hr θ (hu.of_le (by norm_num) |>.contMDiffAt)]
    simp_rw [hpt, add_mul]
    have hint1 : Integrable (fun θ : S ↦
        hypRadialLaplace x₀ u (hypPolarAt x₀ r θ) * sphereHarmonicBasis m idx θ) μ := by
      have hc : Continuous (fun θ : S ↦ hypRadialLaplace x₀ u (hypPolarAt x₀ r θ)) := by
        have hsub : (fun θ : S ↦ hypRadialLaplace x₀ u (hypPolarAt x₀ r θ)) =
            fun θ : S ↦ laplaceBeltrami (𝓡 (m + 1)) u (hypPolarAt x₀ r θ) -
              (Real.sinh r)⁻¹ ^ 2 * laplaceBeltrami (𝓡 m) f θ := funext fun θ ↦ by
          rw [laplaceBeltrami_hypPolarAt hr θ (hu.of_le (by norm_num) |>.contMDiffAt),
            hypRadialLaplace_hypPolarAt hr θ (hu.of_le (by norm_num) |>.contMDiffAt)]; ring
        rw [hsub]
        exact hΔ_cont.sub
          (continuous_const.mul (TauCeti.Manifold.continuous_laplaceBeltrami hf_cd2))
      exact (hc.mul (sphereHarmonicBasis m idx).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun θ : S ↦
        ((Real.sinh r)⁻¹ ^ 2 * laplaceBeltrami (𝓡 m) f θ) * sphereHarmonicBasis m idx θ) μ :=
      ((continuous_const.mul (TauCeti.Manifold.continuous_laplaceBeltrami hf_cd2)).mul
        (sphereHarmonicBasis m idx).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hint1 hint2]
    have h2 : ∫ θ : S, ((Real.sinh r)⁻¹ ^ 2 * laplaceBeltrami (𝓡 m) f θ) *
        sphereHarmonicBasis m idx θ ∂μ =
        (Real.sinh r)⁻¹ ^ 2 * sphereFourierCoeff m (laplaceBeltrami (𝓡 m) f) idx := by
      simp_rw [mul_assoc]; rw [integral_const_mul]; rfl
    rw [h2, sphereFourierCoeff_laplaceBeltrami hf_cd2 idx]; ring
  rw [hcoeff]

/-- Tonelli / monotone-convergence interchange for `HasSum` and `∫ r in Ioi 0, ...` of nonnegative
functions on `(0, ∞)`. -/
theorem hasSum_integral_Ioi_of_nonneg {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) ((volume : Measure ℝ).restrict (Ioi 0)))
    (hf_nonneg : ∀ i, ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f i r)
    (hsum : ∀ r ∈ Ioi (0 : ℝ), HasSum (fun i ↦ f i r) (g r))
    (hg_int : IntegrableOn g (Ioi 0) volume) :
    HasSum (fun i ↦ ∫ r in Ioi (0 : ℝ), f i r) (∫ r in Ioi (0 : ℝ), g r) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  have hf_ae_nonneg : ∀ i, 0 ≤ᵐ[μ] f i := fun i ↦
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (hf_nonneg i))
  have hg_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r := fun r hr ↦
    (hsum r hr).nonneg fun i ↦ hf_nonneg i r hr
  have hg_ae_nonneg : 0 ≤ᵐ[μ] g :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hg_nonneg)
  have hofReal_tsum : ∀ᵐ r ∂μ,
      ENNReal.ofReal (g r) = ∑' i, ENNReal.ofReal (f i r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hs : HasSum (fun i ↦ ENNReal.ofReal (f i r)) (ENNReal.ofReal (g r)) := by
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hsum r hr)).congr fun s ↦ ?_
      exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf_nonneg i r hr
    exact hs.tsum_eq.symm
  have hlint : ∫⁻ r, ENNReal.ofReal (g r) ∂μ = ∑' i, ∫⁻ r, ENNReal.ofReal (f i r) ∂μ := by
    rw [lintegral_congr_ae hofReal_tsum,
      lintegral_tsum fun i ↦ (hf_meas i).aemeasurable.ennreal_ofReal]
  have hne_top : (∑' i, ∫⁻ r, ENNReal.ofReal (f i r) ∂μ) ≠ ⊤ := by
    rw [← hlint]
    exact ((hasFiniteIntegral_iff_ofReal hg_ae_nonneg).mp hg_int.hasFiniteIntegral).ne
  have htsum_eq : ∑' i, (∫⁻ r, ENNReal.ofReal (f i r) ∂μ).toReal =
      (∫⁻ r, ENNReal.ofReal (g r) ∂μ).toReal := by
    rw [hlint]
    exact (ENNReal.tsum_toReal_eq fun i ↦
      ne_top_of_le_ne_top hne_top (CompleteLattice.summable.le_tsum i fun _ _ ↦ zero_le)).symm
  have hreal : HasSum (fun i ↦ (∫⁻ r, ENNReal.ofReal (f i r) ∂μ).toReal)
      (∫⁻ r, ENNReal.ofReal (g r) ∂μ).toReal := by
    rw [← htsum_eq]; exact (ENNReal.summable_toReal hne_top).hasSum
  rw [← integral_eq_lintegral_of_nonneg_ae hg_ae_nonneg hg_int.aestronglyMeasurable] at hreal
  refine hreal.congr_fun fun i ↦ ?_
  rw [← integral_eq_lintegral_of_nonneg_ae (hf_ae_nonneg i) (hf_meas i)]

/-! ### Concrete Mode Concentration and Non-Radial Witnesses -/

/-- **Radial mode concentration witness:** for any radial profile `u(x) = g(hypDist x₀ x)`, all
higher-degree modes `idx` with `idx.1 ≥ 1` vanish identically for all `r : ℝ`. -/
theorem hypPolarMode_comp_hypDist_eq_zero (x₀ : HypSpace m) (g : ℝ → ℝ)
    (idx : SphereHarmonicIdx m) (hdeg : 1 ≤ idx.1) (r : ℝ) :
    hypPolarMode x₀ (fun x ↦ g (hypDist x₀ x)) idx r = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · exact hypPolarMode_of_nonpos x₀ _ idx hr
  · rw [hypPolarMode_of_pos x₀ _ idx hr]
    conv_lhs => arg 2; ext θ; rw [hypDist_hypPolarAt hr.le x₀ θ]
    rw [integral_const_mul]
    obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      (sphereHarmonicBasis_mem m idx)
    have h1 : (1 : MvPolynomial (Fin (m + 1)) ℝ) ∈
        MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ 0 :=
      MvPolynomial.mem_harmonicSubmodule_iff.mpr
        ⟨MvPolynomial.isHomogeneous_one _ _, MvPolynomial.laplacian_C 1⟩
    have horth := MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne
      hP h1 (by omega : idx.1 ≠ 0)
    have heq : (fun θ : S ↦ sphereHarmonicBasis m idx θ) =
        fun θ : S ↦ MvPolynomial.sphereEval P θ * MvPolynomial.sphereEval 1 θ :=
      funext fun θ ↦ by rw [hPY, map_one, one_apply, mul_one]
    rw [heq, horth, mul_zero]

/-- **Degree-`2` non-radial mode witness on `HypSpace 1` (`H²`):** for `u(x) = (x.ofWithMetric 0)²`
centered at `hypOrigin 1` and `r > 0`, every mode `idx` with `idx.1 ∉ ({0, 2} : Set ℕ)` vanishes,
while the `L²(S¹)` norm squared is `3 * π / 4 * sinh r ^ 4` and the spherical Dirichlet energy is
`π * sinh r ^ 4`. -/
theorem hypPolarMode_nonradial_sq_witness {r : ℝ} (hr : 0 < r) :
    let u : HypSpace 1 → ℝ := fun x ↦ (x.ofWithMetric 0) ^ 2
    let S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let μ1 := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    (∀ idx : SphereHarmonicIdx 1, idx.1 ≠ 0 → idx.1 ≠ 2 →
      hypPolarMode (hypOrigin 1) u idx r = 0) ∧
    (∫ θ : S1, u (hypPolarAt (hypOrigin 1) r θ) ^ 2 ∂μ1 =
      (3 * Real.pi / 4) * Real.sinh r ^ 4) ∧
    (∫ θ : S1, ‖mgradient (𝓡 1) (fun q : S1 ↦ u (hypPolarAt (hypOrigin 1) r q)) θ‖ ^ 2 ∂μ1 =
      Real.pi * Real.sinh r ^ 4) := by
  intro u S1 μ1
  have hpol : ∀ θ : S1, u (hypPolarAt (hypOrigin 1) r θ) =
      Real.sinh r ^ 2 * (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 := fun θ ↦ by
    simp [u, hypPolarAt_hypOrigin, ofWithMetric_hypPolarOrigin, mul_pow]
  have hdecomp : ∀ θ : S1, (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 =
      (1 / 2 : ℝ) * MvPolynomial.sphereEval (1 : MvPolynomial (Fin 2) ℝ) θ +
        (1 / 2 : ℝ) * MvPolynomial.sphereEval
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) θ := fun θ ↦ by
    have hnorm : (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
        (θ : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere θ)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
      simpa using h
    simp only [map_one, one_apply, map_sub, map_pow, sub_apply, pow_apply,
      MvPolynomial.sphereEval_apply, MvPolynomial.eval_X, Algebra.algebraMap_self, RingHom.id_apply]
    linarith
  have hvol_S1 : μ1 Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    norm_num [Real.Gamma_one]
  have hint_unif : ∀ f : S1 → ℝ, ∫ θ : S1, f θ ∂μ1 =
      (2 * Real.pi) * ∫ θ : S1, f θ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := fun f ↦ by
    rw [uniformSphereMeasure_def, integral_smul_measure, hvol_S1, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro idx h0 h2
    rw [hypPolarMode_of_pos (hypOrigin 1) u idx hr]
    obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      (sphereHarmonicBasis_mem 1 idx)
    have hP0 : (1 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 2) ℝ 0 :=
      MvPolynomial.mem_harmonicSubmodule_iff.mpr
        ⟨MvPolynomial.isHomogeneous_one _ _, MvPolynomial.laplacian_C 1⟩
    have horth0 := MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hP0 hP h0.symm
    have horth2 := MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne
      MvPolynomial.sub_sq_mem_harmonicSubmodule_fin_two hP h2.symm
    have hzero_int : ∀ θ : S1, u (hypPolarAt (hypOrigin 1) r θ) * sphereHarmonicBasis 1 idx θ =
        (Real.sinh r ^ 2 / 2) * (MvPolynomial.sphereEval 1 θ * MvPolynomial.sphereEval P θ) +
          (Real.sinh r ^ 2 / 2) *
            (MvPolynomial.sphereEval (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) θ *
              MvPolynomial.sphereEval P θ) := fun θ ↦ by
      rw [hpol θ, hdecomp θ, hPY]; ring
    simp_rw [hzero_int]
    have hi0 : Integrable (fun θ : S1 ↦ (Real.sinh r ^ 2 / 2) *
        (MvPolynomial.sphereEval 1 θ * MvPolynomial.sphereEval P θ)) μ1 :=
      (continuous_const.mul ((MvPolynomial.sphereEval 1).continuous.mul
        (MvPolynomial.sphereEval P).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun θ : S1 ↦ (Real.sinh r ^ 2 / 2) *
        (MvPolynomial.sphereEval (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) θ *
          MvPolynomial.sphereEval P θ)) μ1 :=
      (continuous_const.mul ((MvPolynomial.sphereEval _).continuous.mul
        (MvPolynomial.sphereEval P).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi0 hi2, integral_const_mul, integral_const_mul, horth0, horth2]
    ring
  · simp_rw [hpol, mul_pow]
    rw [integral_const_mul, hint_unif]
    have h4 : (fun x : S1 ↦ ((x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2) ^ 2) =
        fun x : S1 ↦ (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 4 := funext fun _ ↦ by ring
    rw [h4, integral_coord_pow_four_uniformSphereMeasure (d := 1) 0]
    norm_num; ring
  · have hq_cd : ContMDiff (𝓡 1) 𝓘(ℝ) 2 (fun q : S1 ↦ u (hypPolarAt (hypOrigin 1) r q)) := by
      have hu_cd : ContMDiff (𝓡 2) 𝓘(ℝ) 2 u :=
        ((EuclideanSpace.proj 0).contDiff.pow 2).contMDiff.comp
          (WithMetric.contMDiff_ofWithMetric (g := hypMetric 1))
      exact hu_cd.comp (contMDiff_hypPolarAt_snd (hypOrigin 1) r)
    have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami
      (hq_cd.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _) hq_cd
    rw [riemannianVolume_sphere_eq_toSphere 1] at hgreen
    simp_rw [real_inner_self_eq_norm_sq] at hgreen
    have hse_cd2 : ContMDiff (𝓡 1) 𝓘(ℝ) 2
        (MvPolynomial.sphereEval (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 2) ℝ)) :=
      (MvPolynomial.contMDiff_sphereEval _).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hlap_pt : ∀ q : S1, laplaceBeltrami (𝓡 1)
        (fun θ : S1 ↦ u (hypPolarAt (hypOrigin 1) r θ)) q =
        -2 * Real.sinh r ^ 2 * MvPolynomial.sphereEval
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) q := by
      intro q
      have hsmul_cd2 : ContMDiff (𝓡 1) 𝓘(ℝ) 2
          ((Real.sinh r ^ 2 / 2 : ℝ) •
            (MvPolynomial.sphereEval
              (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) :
              S1 → ℝ)) := by
        simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using contMDiff_const.mul hse_cd2
      have hfn : (fun θ : S1 ↦ u (hypPolarAt (hypOrigin 1) r θ)) =
          (fun _ ↦ (Real.sinh r ^ 2 / 2 : ℝ)) +
            (Real.sinh r ^ 2 / 2 : ℝ) •
              (MvPolynomial.sphereEval
                (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) :
                S1 → ℝ) := by
        ext θ; rw [hpol θ, hdecomp θ]; simp [map_one, one_apply]; ring
      rw [hfn, laplaceBeltrami_add (I := 𝓡 1) contMDiff_const hsmul_cd2 q,
        laplaceBeltrami_const, zero_add, laplaceBeltrami_smul (I := 𝓡 1) _ hse_cd2 q,
        MvPolynomial.laplaceBeltrami_sphereEval_sub_sq_fin_two q]
      ring
    have hprod : ∀ q : S1, u (hypPolarAt (hypOrigin 1) r q) *
        laplaceBeltrami (𝓡 1) (fun θ : S1 ↦ u (hypPolarAt (hypOrigin 1) r θ)) q =
          (-2 * Real.sinh r ^ 4) * ((q : EuclideanSpace ℝ (Fin 2)) 0 ^ 4 -
            (q : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 *
              (q : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) := fun q ↦ by
      rw [hlap_pt q, hpol q]
      simp only [map_sub, map_pow, sub_apply, pow_apply, MvPolynomial.sphereEval_apply,
        MvPolynomial.eval_X, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    simp_rw [hprod, integral_const_mul] at hgreen
    rw [hint_unif] at hgreen
    have hi4 : Integrable (fun q : S1 ↦ (q : EuclideanSpace ℝ (Fin 2)) 0 ^ 4)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) :=
      (by fun_prop : Continuous fun q : S1 ↦ (q : EuclideanSpace ℝ (Fin 2)) 0 ^ 4
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi22 : Integrable (fun q : S1 ↦
        (q : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 * (q : EuclideanSpace ℝ (Fin 2)) 1 ^ 2)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) :=
      (by fun_prop : Continuous fun q : S1 ↦
        (q : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 * (q : EuclideanSpace ℝ (Fin 2)) 1 ^ 2
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi4 hi22,
      integral_coord_pow_four_uniformSphereMeasure (d := 1) 0,
      integral_coord_sq_mul_coord_sq_uniformSphereMeasure (d := 1) (by decide : (0 : Fin 2) ≠ 1)]
      at hgreen
    norm_num at hgreen
    simp_rw [hypPolarAt_hypOrigin]
    linarith

end HypPolarMode

end TauCeti.Mostow

end
