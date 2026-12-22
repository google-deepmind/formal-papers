/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.SphericalMean
public import PaperLib.Geometry.Riemannian.IsometryLaplacian

import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

/-!
# Hyperbolic Geodesic Spherical Means and the Hyperbolic Darboux Equation

On hyperbolic `(m + 1)`-space `HypSpace m` (`m : ℕ`) in global hyperboloid graph coordinates with
sectional curvature `-1`, geodesics from `p : HypSpace m` are transported from `hypOrigin m` by
`LorentzGroup.boostTo p.ofWithMetric`. This module defines `hypSphericalMean` and
`hypRadialDerivMean`, proves their frame-independent exponential characterizations, Lorentz
equivariance, evenness, joint `C^k` regularity, radial differentiation, Laplace–Beltrami
commutation, the hyperbolic Euler–Poisson–Darboux equation, the 3D conformal shift identity on
`HypSpace 2`, and a non-vacuity witness via `hypTime`.

## Main declarations

* `TauCeti.Mostow.hypOriginIso`, `hypOriginFrame`, `riemannianExp_hypOriginFrame`
* `TauCeti.Mostow.hypSphericalMean`, `hypRadialDerivMean`, `hypSphericalMean_def`,
  `hypRadialDerivMean_def`, `hypSphericalMean_eq_exp`, `hypRadialDerivMean_eq_deriv_exp`,
  `hypRadialDerivMean_eq_mfderiv_exp`
* `TauCeti.Mostow.hypSphericalMean_zero`, `hypRadialDerivMean_zero`, `hypSphericalMean_neg`,
  `hypSphericalMean_smul`, `hypSphericalMean_add`, `hypSphericalMean_sub`,
  `hypSphericalMean_zero_radius`, `hypSphericalMean_const`, `hypSphericalMean_hypOrigin`,
  `hypRadialDerivMean_hypOrigin`
* `TauCeti.Mostow.hypSphericalMean_comp_smul`, `hypSphericalMean_neg_radius`,
  `contDiff_hypSphericalMean_coords`, `contMDiff_hypSphericalMean`, `hasDerivAt_hypSphericalMean`,
  `deriv_hypSphericalMean`, `deriv_hypSphericalMean_zero`, `hypRadialDerivMean_neg_radius`,
  `hypRadialDerivMean_zero_radius`, `laplaceBeltrami_hypSphericalMean`
* `TauCeti.Mostow.deriv_deriv_hypSphericalMean_add`,
  `hasDerivAt_sinh_pow_mul_deriv_hypSphericalMean`, `deriv_sinh_pow_mul_deriv_hypSphericalMean`,
  `hasDerivAt_deriv_sinh_mul_hypSphericalMean_three`, `deriv_deriv_sinh_mul_hypSphericalMean_three`
* `TauCeti.Mostow.hypSphericalMean_hypTime`, `laplaceBeltrami_hypTime`,
  `hypDarboux_witness_hypTime_three`
-/

public section

open Bundle InnerProductSpace Laplacian Manifold MeasureTheory Metric Set Filter Topology
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Laplacian Manifold Real Topology

noncomputable section

namespace TauCeti.Mostow

open LorentzGroup WithMetric

private abbrev HypVec (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

private abbrev hypSphMeas (m : ℕ) : Measure (HypSphere m) :=
  (volume : Measure (HypVec m)).toSphere

/-! ### Canonical boost-transported orthonormal frame and geodesic exponentials -/

section Frame
variable {m : ℕ}

/-- Canonical linear isometry `ℝ^{m+1} ≃ₗᵢ[ℝ] T_{hypOrigin m} (HypSpace m)`. -/
def hypOriginIso (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (hypOrigin m) :=
  LinearEquiv.isometryOfInner
    (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm.toLinearEquiv
    fun _ _ ↦ by rw [hypSpace_inner_hypOrigin]; simp

@[simp] theorem hypOriginIso_apply (u : EuclideanSpace ℝ (Fin (m + 1))) :
    hypOriginIso m u = (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm u := by rfl

private def boostOriginFrame (z : HypVec m) :
    HypVec m ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) ((boostTo z).toIsom (hypOrigin m)) :=
  (hypOriginIso m).trans
    ((boostTo z).toIsom.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv
      (hypOrigin m)).choose

/-- Canonical orthonormal frame at `p : HypSpace m`, pushing `hypOriginIso` along `boostTo`. -/
def hypOriginFrame (p : HypSpace m) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) p :=
  (show (boostTo p.ofWithMetric).toIsom (hypOrigin m) = p by
    rw [toIsom_apply, boostTo_smul_hypOrigin, toWithMetric_ofWithMetric]) ▸
    boostOriginFrame p.ofWithMetric

private lemma riemannianExp_hypOrigin_smul_unit (r : ℝ) (θ : HypSphere m) :
    riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m) (r • hypOriginIso m ↑θ) =
      toWithMetric (hypMetric m) (Real.sinh r • (θ : HypVec m)) := by
  rw [riemannianExp_hypOrigin]; congr 1
  have hθ : ‖(θ : HypVec m)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hθne : (θ : HypVec m) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hθ; norm_num at hθ
  rw [map_smul, hypOriginIso_apply, ContinuousLinearEquiv.apply_symm_apply]
  by_cases hr : r = 0
  · simp [hr]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (smul_ne_zero hr hθne)), norm_smul, hθ, mul_one,
      Real.norm_eq_abs, smul_smul]; congr 1
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [abs_of_neg hlt, Real.sinh_neg]; field_simp [hr]
    · rw [abs_of_pos hgt]; field_simp [hr]

/-- Radial geodesic from `p` with initial direction `hypOriginFrame p θ` (`θ ∈ S^m`). -/
theorem riemannianExp_hypOriginFrame (p : HypSpace m) (r : ℝ) (θ : HypSphere m) :
    riemannianExp (𝓡 (m + 1)) (HypSpace m) p
        (r • hypOriginFrame p (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
      boostTo p.ofWithMetric •
        toWithMetric (hypMetric m) (Real.sinh r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
  set z := p.ofWithMetric
  have hgen : ∀ (q : HypSpace m) (hq : (boostTo z).toIsom (hypOrigin m) = q),
      riemannianExp (𝓡 (m + 1)) (HypSpace m) q (r • (hq ▸ boostOriginFrame z) ↑θ) =
        boostTo z • toWithMetric (hypMetric m) (Real.sinh r • ↑θ) := by
    rintro _ rfl
    have hmf := ((boostTo z).toIsom.isLocalRiemannianIsometry
      |>.exists_linearIsometryEquiv_eq_mfderiv (hypOrigin m)).choose_spec
    have hvec : r • boostOriginFrame z ↑θ =
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (boostTo z).toIsom (hypOrigin m)
          (r • hypOriginIso m ↑θ) := by rw [map_smul]; exact congrArg (r • ·) (hmf _)
    rw [hvec]
    simpa only [toIsom_apply, riemannianExp_hypOrigin_smul_unit] using
      (boostTo z).toIsom.riemannianExp_mfderiv (hypOrigin m) (r • hypOriginIso m ↑θ)
  exact hgen p _

private lemma riemannianExp_frame_eq (p : HypSpace m)
    (Φ : HypVec m ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) p) (r : ℝ) (θ : HypSphere m) :
    riemannianExp (𝓡 (m + 1)) (HypSpace m) p (r • Φ ↑θ) =
      boostTo p.ofWithMetric •
        toWithMetric (hypMetric m) (Real.sinh r • (Φ.trans (hypOriginFrame p).symm) ↑θ) := by
  let U := Φ.trans (hypOriginFrame p).symm
  let θU : HypSphere m := ⟨U ↑θ, by
    rw [mem_sphere_zero_iff_norm, U.norm_map]; exact mem_sphere_zero_iff_norm.mp θ.property⟩
  rw [show Φ ↑θ = hypOriginFrame p θU by simp [θU, U], riemannianExp_hypOriginFrame]

end Frame

/-! ### Definitions, frame independence, and basic algebraic API -/

section Basic
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Hyperbolic geodesic spherical mean of `f` at geodesic radius `r` centered at `p`. -/
def hypSphericalMean (f : HypSpace m → F) (r : ℝ) (p : HypSpace m) : F :=
  ⨍ θ : HypSphere m, f (boostTo p.ofWithMetric • toWithMetric (hypMetric m)
    (Real.sinh r • (θ : EuclideanSpace ℝ (Fin (m + 1)))))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere

/-- Geodesic radial derivative mean of `f` at geodesic radius `r` centered at `p`. -/
def hypRadialDerivMean (f : HypSpace m → F) (r : ℝ) (p : HypSpace m) : F :=
  ⨍ θ : HypSphere m, deriv (fun s ↦ f (boostTo p.ofWithMetric • toWithMetric (hypMetric m)
    (Real.sinh s • (θ : EuclideanSpace ℝ (Fin (m + 1)))))) r
    ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere

theorem hypSphericalMean_def (f : HypSpace m → F) (r : ℝ) (p : HypSpace m) :
    hypSphericalMean f r p = ⨍ θ : HypSphere m,
      f (boostTo p.ofWithMetric • toWithMetric (hypMetric m)
        (Real.sinh r • (θ : EuclideanSpace ℝ (Fin (m + 1)))))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by rfl

theorem hypRadialDerivMean_def (f : HypSpace m → F) (r : ℝ) (p : HypSpace m) :
    hypRadialDerivMean f r p = ⨍ θ : HypSphere m,
      deriv (fun s ↦ f (boostTo p.ofWithMetric • toWithMetric (hypMetric m)
        (Real.sinh s • (θ : EuclideanSpace ℝ (Fin (m + 1)))))) r
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by rfl

private lemma neZero_hypSphMeas (m : ℕ) : NeZero (hypSphMeas m) :=
  ⟨(volume : Measure (HypVec m)).toSphere_ne_zero⟩

private lemma average_sphere_comp_linearIsometryEquiv (U : HypVec m ≃ₗᵢ[ℝ] HypVec m)
    (g : HypVec m → F) :
    ⨍ θ : HypSphere m, g (U ↑θ) ∂hypSphMeas m =
      ⨍ θ : HypSphere m, g ↑θ ∂hypSphMeas m := by
  simpa [sphericalMean_def] using sphericalMean_comp_linearIsometryEquiv U g 1 0

/-- **Frame-independent geodesic exponential characterization of `hypSphericalMean`.** -/
theorem hypSphericalMean_eq_exp (f : HypSpace m → F) (r : ℝ) (p : HypSpace m)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) p) :
    hypSphericalMean f r p = ⨍ θ : HypSphere m,
      f (riemannianExp (𝓡 (m + 1)) (HypSpace m) p
        (r • Φ (θ : EuclideanSpace ℝ (Fin (m + 1)))))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  simp_rw [riemannianExp_frame_eq p Φ r]
  exact (average_sphere_comp_linearIsometryEquiv (Φ.trans (hypOriginFrame p).symm)
    (fun v ↦ f (boostTo p.ofWithMetric • toWithMetric (hypMetric m) (Real.sinh r • v)))).symm

/-- **Frame-independent radial-derivative characterization of `hypRadialDerivMean`.** -/
theorem hypRadialDerivMean_eq_deriv_exp (f : HypSpace m → F) (r : ℝ) (p : HypSpace m)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) p) :
    hypRadialDerivMean f r p = ⨍ θ : HypSphere m,
      deriv (fun s ↦ f (riemannianExp (𝓡 (m + 1)) (HypSpace m) p
        (s • Φ (θ : EuclideanSpace ℝ (Fin (m + 1)))))) r
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  simp_rw [riemannianExp_frame_eq p Φ]
  exact (average_sphere_comp_linearIsometryEquiv (Φ.trans (hypOriginFrame p).symm)
    (fun v ↦ deriv (fun s ↦ f (boostTo p.ofWithMetric • toWithMetric (hypMetric m)
      (Real.sinh s • v))) r)).symm

/-- **Manifold differential characterization of `hypRadialDerivMean`.** -/
theorem hypRadialDerivMean_eq_mfderiv_exp {f : HypSpace m → F}
    (hf : MDifferentiable (𝓡 (m + 1)) 𝓘(ℝ, F) f) (r : ℝ) (p : HypSpace m)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) p) :
    hypRadialDerivMean f r p = ⨍ θ : HypSphere m,
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, F) f
        (riemannianExp (𝓡 (m + 1)) (HypSpace m) p
          (r • Φ (θ : EuclideanSpace ℝ (Fin (m + 1)))))
        (curveVelocity (𝓡 (m + 1)) (fun s ↦ riemannianExp (𝓡 (m + 1)) (HypSpace m) p
          (s • Φ (θ : EuclideanSpace ℝ (Fin (m + 1))))) r)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  rw [hypRadialDerivMean_eq_deriv_exp f r p Φ]; congr 1; funext θ
  let γ : ℝ → HypSpace m :=
    fun s ↦ riemannianExp (𝓡 (m + 1)) (HypSpace m) p (s • Φ ↑θ)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ r := by
    rw [show γ = (boostTo p.ofWithMetric).toIsom ∘ toWithMetric (hypMetric m) ∘
        fun s ↦ Real.sinh s • (Φ.trans (hypOriginFrame p).symm) ↑θ from funext fun s ↦ by
      simp only [Function.comp_apply, toIsom_apply]; exact riemannianExp_frame_eq p Φ s θ]
    exact ((boostTo p.ofWithMetric).toIsom.contMDiff.comp (contMDiff_toWithMetric.comp
      (Real.contDiff_sinh.smul contDiff_const).contMDiff)).mdifferentiable (by simp) r
  let e1 : TangentSpace 𝓘(ℝ, ℝ) r := (NormedSpace.fromTangentSpace r).symm 1
  have hdiff := mdifferentiableAt_iff_differentiableAt.mp ((hf (γ r)).comp r hγ)
  rw [curveVelocity_apply]
  change deriv (f ∘ γ) r =
    mfderiv (𝓡 (m + 1)) 𝓘(ℝ, F) f (γ r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ r e1)
  rw [← mfderiv_comp_apply r (hf (γ r)) hγ e1,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, mvfderiv_eq_fderiv_apply,
    hdiff.hasDerivAt.hasFDerivAt.fderiv]
  simp [e1, NormedSpace.fromTangentSpace_symm_apply]

@[simp] theorem hypSphericalMean_zero (r : ℝ) (p : HypSpace m) :
    hypSphericalMean (0 : HypSpace m → F) r p = 0 := by simp [hypSphericalMean_def]

@[simp] theorem hypRadialDerivMean_zero (r : ℝ) (p : HypSpace m) :
    hypRadialDerivMean (0 : HypSpace m → F) r p = 0 := by simp [hypRadialDerivMean_def]

@[simp] theorem hypSphericalMean_neg (f : HypSpace m → F) (r : ℝ) (p : HypSpace m) :
    hypSphericalMean (-f) r p = -hypSphericalMean f r p := by simp [hypSphericalMean_def]

theorem hypSphericalMean_smul (c : ℝ) (f : HypSpace m → F) (r : ℝ) (p : HypSpace m) :
    hypSphericalMean (c • f) r p = c • hypSphericalMean f r p := by
  simp [hypSphericalMean_def, average_const_smul]

theorem hypSphericalMean_add {f g : HypSpace m → F} {r : ℝ} {p : HypSpace m}
    (hf : Integrable (fun θ : HypSphere m ↦ f (boostTo p.ofWithMetric •
      toWithMetric (hypMetric m) (Real.sinh r • ↑θ)))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (hg : Integrable (fun θ : HypSphere m ↦ g (boostTo p.ofWithMetric •
      toWithMetric (hypMetric m) (Real.sinh r • ↑θ)))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) :
    hypSphericalMean (f + g) r p = hypSphericalMean f r p + hypSphericalMean g r p := by
  simpa [hypSphericalMean_def, Pi.add_apply] using average_fun_add hf hg

theorem hypSphericalMean_sub {f g : HypSpace m → F} {r : ℝ} {p : HypSpace m}
    (hf : Integrable (fun θ : HypSphere m ↦ f (boostTo p.ofWithMetric •
      toWithMetric (hypMetric m) (Real.sinh r • ↑θ)))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (hg : Integrable (fun θ : HypSphere m ↦ g (boostTo p.ofWithMetric •
      toWithMetric (hypMetric m) (Real.sinh r • ↑θ)))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) :
    hypSphericalMean (f - g) r p = hypSphericalMean f r p - hypSphericalMean g r p := by
  simpa [hypSphericalMean_def, Pi.sub_apply] using average_fun_sub hf hg

/-- At geodesic radius `r = 0`, `M^H_f(0, p) = f p`. -/
@[simp] theorem hypSphericalMean_zero_radius [CompleteSpace F] (f : HypSpace m → F)
    (p : HypSpace m) : hypSphericalMean f 0 p = f p := by
  have := neZero_hypSphMeas m
  have hpt : boostTo p.ofWithMetric • toWithMetric (hypMetric m) 0 = p := by
    rw [show toWithMetric (hypMetric m) 0 = hypOrigin m from ofWithMetric_injective (by simp),
      boostTo_smul_hypOrigin, toWithMetric_ofWithMetric]
  simp [hypSphericalMean_def, hpt]

/-- The hyperbolic spherical mean of a constant function is that constant. -/
@[simp] theorem hypSphericalMean_const [CompleteSpace F] (c : F) (r : ℝ) (p : HypSpace m) :
    hypSphericalMean (fun _ : HypSpace m ↦ c) r p = c := by
  have := neZero_hypSphMeas m; simp [hypSphericalMean_def]

/-- At `hypOrigin m`, `M^H_f(r, o)` equals the Euclidean spherical mean of radius `sinh r`. -/
theorem hypSphericalMean_hypOrigin (f : HypSpace m → F) (r : ℝ) :
    hypSphericalMean f r (hypOrigin m) =
      sphericalMean (f ∘ toWithMetric (hypMetric m)) (Real.sinh r) 0 := by
  simp [hypSphericalMean_def, sphericalMean_def]

/-- At `hypOrigin m`, for `f ∈ C^1`, `R^H_f(r, o) = cosh r • R_{f ∘ ι}(sinh r, 0)`. -/
theorem hypRadialDerivMean_hypOrigin {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) 1 f) (r : ℝ) :
    hypRadialDerivMean f r (hypOrigin m) =
      Real.cosh r •
        radialDerivSphericalMean (f ∘ toWithMetric (hypMetric m)) (Real.sinh r) 0 := by
  set g : HypVec m → F := f ∘ toWithMetric (hypMetric m)
  have hg : ContDiff ℝ 1 g := contMDiff_iff_contDiff.mp (hf.comp contMDiff_toWithMetric)
  rw [hypRadialDerivMean_def, radialDerivSphericalMean_def, ← average_const_smul]
  congr 1; funext θ
  have hd : HasDerivAt (fun s ↦ g (Real.sinh s • (θ : HypVec m)))
      (fderiv ℝ g (Real.sinh r • ↑θ) (Real.cosh r • ↑θ)) r :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
      ((Real.hasDerivAt_sinh r).smul_const (θ : HypVec m))
  simpa [g, map_smul] using hd.deriv

end Basic

/-! ### Lorentz equivariance, evenness, regularity, and Laplace–Beltrami commutation -/

section SymmetryAndRegularity
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Lorentz equivariance.** `M^H_{f ∘ (A • ·)}(r, p) = M^H_f(r, A • p)`. -/
theorem hypSphericalMean_comp_smul (A : LorentzGroup m) (f : HypSpace m → F) (r : ℝ)
    (p : HypSpace m) :
    hypSphericalMean (fun z ↦ f (A • z)) r p = hypSphericalMean f r (A • p) := by
  obtain ⟨eA, heA⟩ := A.toIsom.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv p
  rw [← toIsom_apply A p, hypSphericalMean_eq_exp (fun z ↦ f (A • z)) r p (hypOriginFrame p),
    hypSphericalMean_eq_exp f r (A.toIsom p) ((hypOriginFrame p).trans eA)]
  congr 1; funext θ
  rw [show r • ((hypOriginFrame p).trans eA) ↑θ =
    mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) A.toIsom p (r • hypOriginFrame p ↑θ) by
    rw [map_smul, ← heA]; rfl]
  simpa only [toIsom_apply] using congrArg f
    (A.toIsom.riemannianExp_mfderiv p (r • hypOriginFrame p ↑θ)).symm

/-- **Even symmetry in geodesic radius.** `M^H_f(-r, p) = M^H_f(r, p)`. -/
theorem hypSphericalMean_neg_radius (f : HypSpace m → F) (r : ℝ) (p : HypSpace m) :
    hypSphericalMean f (-r) p = hypSphericalMean f r p := by
  simpa only [hypSphericalMean_def, Real.sinh_neg, neg_smul, LinearIsometryEquiv.coe_neg,
    Pi.neg_apply, smul_neg] using average_sphere_comp_linearIsometryEquiv
      (LinearIsometryEquiv.neg ℝ (E := HypVec m))
      (fun v ↦ f (boostTo p.ofWithMetric • toWithMetric (hypMetric m) (Real.sinh r • v)))

private lemma hypTime_sinh_smul (r : ℝ) (θ : HypSphere m) :
    hypTime (Real.sinh r • (θ : HypVec m)) = Real.cosh r := by
  rw [hypTime_def, norm_smul, mem_sphere_zero_iff_norm.mp θ.property, mul_one, Real.norm_eq_abs,
      sq_abs,
    show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq r],
    Real.sqrt_sq (Real.cosh_pos r).le]

private def boostOrbCoord (r : ℝ) (z v : HypVec m) : HypVec m :=
  Real.sinh r • v + (Real.cosh r + ⟪z, Real.sinh r • v⟫_ℝ / (1 + hypTime z)) • z

private lemma boostTo_smul_sinh_eq (r : ℝ) (z : HypVec m) (θ : HypSphere m) :
    boostTo z • toWithMetric (hypMetric m) (Real.sinh r • ↑θ) =
      toWithMetric (hypMetric m) (boostOrbCoord r z ↑θ) :=
  ofWithMetric_injective <| by
    rw [ofWithMetric_toWithMetric, ofWithMetric_boostTo_smul, hypTime_sinh_smul, boostOrbCoord]

private lemma contDiff_boostOrbCoord :
    ContDiff ℝ ∞ (fun q : (ℝ × HypVec m) × HypVec m ↦ boostOrbCoord q.1.1 q.1.2 q.2) := by
  have hr : ContDiff ℝ ∞ (fun q : (ℝ × HypVec m) × HypVec m ↦ q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hz : ContDiff ℝ ∞ (fun q : (ℝ × HypVec m) × HypVec m ↦ q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hsinh := (Real.contDiff_sinh.comp hr).smul contDiff_snd
  have hdiv := (hz.inner ℝ hsinh).div (contDiff_const.add (contDiff_hypTime.comp hz))
    fun q ↦ (add_pos zero_lt_one (hypTime_pos q.1.2)).ne'
  exact hsinh.add (((Real.contDiff_cosh.comp hr).add hdiv).smul hz)

private lemma contDiff_average_sphere {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ∞} {G : E' × HypVec m → F} (hG : ContDiff ℝ k G) :
    ContDiff ℝ k (fun x ↦ ⨍ θ : HypSphere m, G (x, ↑θ) ∂hypSphMeas m) := by
  have hint := contDiffOn_integral_smul_of_contDiffOn (n := k) (μ := hypSphMeas m)
    (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val) (integrable_const 1) continuous_subtypeVal
    isOpen_univ hG.contDiffOn (U := univ) (fun _ _ _ ↦ mem_univ _)
  convert (contDiff_const (c := ((hypSphMeas m).real univ)⁻¹)).smul (contDiffOn_univ.mp hint)
    using 1; funext x; simp [average_eq]

private lemma hasDerivAt_average_sphere {G : ℝ × HypVec m → F}
    (hG : ContDiff ℝ 1 G) (r : ℝ) :
    HasDerivAt (fun s ↦ ⨍ θ : HypSphere m, G (s, ↑θ) ∂hypSphMeas m)
      (⨍ θ : HypSphere m, deriv (fun s ↦ G (s, ↑θ)) r ∂hypSphMeas m) r := by
  have hfd := hasFDerivAt_integral_smul_of_contDiffOn (μ := hypSphMeas m)
    (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val) (integrable_const 1) continuous_subtypeVal
    isOpen_univ hG.contDiffOn (x₀ := r) (fun _ ↦ mem_univ _)
  have hderiv : HasDerivAt (fun s ↦ ⨍ θ : HypSphere m, G (s, ↑θ) ∂hypSphMeas m)
      ((((hypSphMeas m).real univ)⁻¹ • ∫ θ : HypSphere m, (1 : ℝ) •
        fderiv ℝ (fun s ↦ G (s, ↑θ)) r ∂hypSphMeas m) 1) r := by
    convert (hfd.const_smul ((hypSphMeas m).real univ)⁻¹).hasDerivAt using 1
    funext s; simp [average_eq]
  refine hderiv.congr_deriv ?_; rw [average_eq]; simp only [smul_apply, one_smul]; congr 1
  have hint : Integrable (fun θ : HypSphere m ↦ fderiv ℝ (fun s ↦ G (s, ↑θ)) r)
      (hypSphMeas m) := by
    simpa only [one_smul] using integrable_smul_of_continuousOn (μ := hypSphMeas m)
      (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val) (integrable_const 1) continuous_subtypeVal
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hG.contDiffOn)
        isOpen_univ).continuousOn (x := r) (fun _ ↦ mem_univ _)
  rw [ContinuousLinearMap.integral_apply hint (1 : ℝ)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have hd : DifferentiableAt ℝ (fun s ↦ G (s, (θ : HypVec m))) r :=
    (hG.differentiable one_ne_zero _).comp r (differentiableAt_id.prodMk (differentiableAt_const _))
  dsimp only; rw [hd.hasDerivAt.hasFDerivAt.fderiv]; simp

/-- **Joint `C^k` regularity in hyperboloid graph coordinates.** -/
theorem contDiff_hypSphericalMean_coords {k : ℕ∞} {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) k f) :
    ContDiff ℝ k (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hypSphericalMean f q.1 (toWithMetric (hypMetric m) q.2)) := by
  have hG := (contMDiff_iff_contDiff.mp (hf.comp contMDiff_toWithMetric)).comp
    (contDiff_boostOrbCoord.of_le (by simp))
  convert contDiff_average_sphere hG using 1
  funext q; rw [hypSphericalMean_def]; congr 1; funext θ; simp [boostTo_smul_sinh_eq]

/-- **Joint `C^k` manifold regularity of the hyperbolic spherical mean.** -/
theorem contMDiff_hypSphericalMean {k : ℕ∞} {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) k f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, F) k
      (fun q : ℝ × HypSpace m ↦ hypSphericalMean f q.1 q.2) := by
  have hcoord : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, F) k
      (fun q : ℝ × HypVec m ↦ hypSphericalMean f q.1 (toWithMetric (hypMetric m) q.2)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_hypSphericalMean_coords hf).contMDiff
  simpa only [Function.comp_def, toWithMetric_ofWithMetric] using
    hcoord.comp (contMDiff_fst.prodMk (contMDiff_ofWithMetric.comp contMDiff_snd))

/-- **Radial differentiation of the hyperbolic spherical mean.** -/
theorem hasDerivAt_hypSphericalMean {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) 1 f) (r : ℝ) (p : HypSpace m) :
    HasDerivAt (fun s ↦ hypSphericalMean f s p) (hypRadialDerivMean f r p) r := by
  set g : HypVec m → F := f ∘ toWithMetric (hypMetric m)
  have hG : ContDiff ℝ 1 (fun q : ℝ × HypVec m ↦ g (boostOrbCoord q.1 p.ofWithMetric q.2)) :=
    (contMDiff_iff_contDiff.mp (hf.comp contMDiff_toWithMetric)).comp
      ((contDiff_boostOrbCoord.comp
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).of_le (by simp))
  have hslice : ∀ s (θ : HypSphere m),
      f (boostTo p.ofWithMetric • toWithMetric (hypMetric m) (Real.sinh s • ↑θ)) =
        g (boostOrbCoord s p.ofWithMetric ↑θ) := fun s θ ↦ by simp [g, boostTo_smul_sinh_eq]
  convert hasDerivAt_average_sphere hG r using 1
  · funext s; rw [hypSphericalMean_def]; congr 1; funext θ; exact hslice s θ
  · rw [hypRadialDerivMean_def]; congr 1; funext θ; congr 1; funext s; exact hslice s θ

theorem deriv_hypSphericalMean {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) 1 f) (r : ℝ) (p : HypSpace m) :
    deriv (fun s ↦ hypSphericalMean f s p) r = hypRadialDerivMean f r p :=
  (hasDerivAt_hypSphericalMean hf r p).deriv

/-- Whenever `r ↦ M^H_f(r, p)` is differentiable at `0`, its radial derivative vanishes at `0`. -/
theorem deriv_hypSphericalMean_zero {f : HypSpace m → F} {p : HypSpace m}
    (hd : DifferentiableAt ℝ (fun r ↦ hypSphericalMean f r p) 0) :
    deriv (fun r ↦ hypSphericalMean f r p) 0 = 0 := by
  have h1 : HasDerivAt (fun r ↦ hypSphericalMean f r p)
      (-deriv (fun r ↦ hypSphericalMean f r p) 0) 0 := by
    simpa only [Function.comp_def, hypSphericalMean_neg_radius, neg_one_smul] using
      (by simpa only [neg_zero] using hd.hasDerivAt :
        HasDerivAt (fun r ↦ hypSphericalMean f r p) _ (-0)).scomp (0 : ℝ) (hasDerivAt_neg 0)
  exact (smul_eq_zero.mp (show (2 : ℝ) • deriv (fun r ↦ hypSphericalMean f r p) 0 = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (hd.hasDerivAt.unique h1))).resolve_left
    two_ne_zero

/-- **Odd symmetry of the geodesic radial derivative mean.** `R^H_f(-r, p) = -R^H_f(r, p)`. -/
theorem hypRadialDerivMean_neg_radius {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) 1 f) (r : ℝ) (p : HypSpace m) :
    hypRadialDerivMean f (-r) p = -hypRadialDerivMean f r p := by
  have h1 : HasDerivAt (fun s ↦ hypSphericalMean f s p) (-hypRadialDerivMean f (-r) p) r := by
    simpa only [Function.comp_def, hypSphericalMean_neg_radius, neg_one_smul] using
      (hasDerivAt_hypSphericalMean hf (-r) p).scomp r (hasDerivAt_neg r)
  exact neg_eq_iff_eq_neg.mp ((hasDerivAt_hypSphericalMean hf r p).unique h1).symm

/-- For `f ∈ C^1(HypSpace m, F)`, the geodesic radial derivative mean vanishes at radius `0`. -/
@[simp] theorem hypRadialDerivMean_zero_radius {f : HypSpace m → F}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, F) 1 f) (p : HypSpace m) :
    hypRadialDerivMean f 0 p = 0 := by
  rw [← deriv_hypSphericalMean hf 0 p]
  exact deriv_hypSphericalMean_zero (hasDerivAt_hypSphericalMean hf 0 p).differentiableAt

end SymmetryAndRegularity

/-! ### Laplace–Beltrami commutation and the Hyperbolic Darboux Equation -/

section Darboux
variable {m : ℕ}

private lemma contDiff_fderiv_of_two {g : HypVec m → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fderiv ℝ g) ∧ Continuous (fderiv ℝ (fderiv ℝ g)) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1 : ℕ) g from by simpa using hg)).2.2
  exact ⟨h1, h1.continuous_fderiv one_ne_zero⟩

private lemma integrable_sphere_of_continuous {h : HypSphere m → ℝ} (hh : Continuous h) :
    Integrable h (hypSphMeas m) :=
  hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma laplacian_average_sphere {G : HypVec m × HypVec m → ℝ}
    (hG : ContDiff ℝ 2 G) (x : HypVec m) :
    Δ (fun v ↦ ⨍ θ : HypSphere m, G (v, ↑θ) ∂hypSphMeas m) x =
      ⨍ θ : HypSphere m, Δ (fun v ↦ G (v, ↑θ)) x ∂hypSphMeas m := by
  have hint := (contDiffOn_integral_smul_of_contDiffOn (n := 2) (μ := hypSphMeas m)
    (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val) (integrable_const 1) continuous_subtypeVal
    isOpen_univ hG.contDiffOn (U := univ) (fun _ _ _ ↦ mem_univ _)).contDiffAt
    (isOpen_univ.mem_nhds (mem_univ x))
  have heq : (fun v ↦ ⨍ θ : HypSphere m, G (v, ↑θ) ∂hypSphMeas m) =
      ((hypSphMeas m).real univ)⁻¹ •
        fun v ↦ ∫ θ : HypSphere m, (1 : ℝ) • G (v, ↑θ) ∂hypSphMeas m :=
    funext fun v ↦ by simp [average_eq]
  rw [heq, laplacian_smul _ hint, laplacian_integral_smul_of_contDiffOn (μ := hypSphMeas m)
    (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val) (integrable_const 1) continuous_subtypeVal
    isOpen_univ hG.contDiffOn (fun _ ↦ mem_univ _)]
  simp [average_eq]

private lemma boostTo_reduction {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f) (p : HypSpace m) :
    let B := boostTo p.ofWithMetric
    ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 (f ∘ B.toIsom) ∧
    (∀ s, hypSphericalMean f s p = hypSphericalMean (f ∘ B.toIsom) s (hypOrigin m)) ∧
    (∀ s, hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) s p =
      hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) (f ∘ B.toIsom)) s (hypOrigin m)) := by
  intro B
  have hBp : B • hypOrigin m = p := by rw [boostTo_smul_hypOrigin, toWithMetric_ofWithMetric]
  refine ⟨hf.comp (B.toIsom.contMDiff.of_le (by simp)), fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [← hBp, ← hypSphericalMean_comp_smul B f s (hypOrigin m)]
    congr 1; funext z; simp [toIsom_apply]
  · rw [show laplaceBeltrami (𝓡 (m + 1)) (f ∘ B.toIsom) =
      fun q ↦ laplaceBeltrami (𝓡 (m + 1)) f (B • q) from funext fun q ↦ by
        simpa only [toIsom_apply] using
          B.toIsom.laplaceBeltrami_comp (φ := f) (x := q) hf.contMDiffAt,
      hypSphericalMean_comp_smul, hBp]

private lemma deriv_deriv_sphericalMean_zero_eq_average {g : HypVec m → ℝ}
    (hg : ContDiff ℝ 2 g) (s : ℝ) :
    deriv (deriv (fun t ↦ sphericalMean g t 0)) s =
      ⨍ θ : HypSphere m,
        fderiv ℝ (fderiv ℝ g) (s • ↑θ) ↑θ ↑θ ∂hypSphMeas m := by
  have hG : ContDiff ℝ 1 (fun q : ℝ × HypVec m ↦ fderiv ℝ g (q.1 • q.2) q.2) :=
    ((contDiff_fderiv_of_two hg).1.comp (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_snd
  have h1 : deriv (fun t ↦ sphericalMean g t 0) =
      fun t ↦ ⨍ θ : HypSphere m, fderiv ℝ g (t • ↑θ) ↑θ ∂hypSphMeas m :=
    funext fun t ↦ by
      rw [deriv_sphericalMean (hg.of_le (by norm_num)) t 0, radialDerivSphericalMean_def]; simp
  rw [h1, (hasDerivAt_average_sphere hG s).deriv]; congr 1; funext θ
  have hd1 := ((contDiff_fderiv_of_two hg).1.differentiable one_ne_zero _).hasFDerivAt
    |>.comp_hasDerivAt s (by simpa using (hasDerivAt_id s).smul_const (θ : HypVec m))
  exact ((ContinuousLinearMap.apply ℝ ℝ (θ : HypVec m)).hasFDerivAt
    |>.comp_hasDerivAt s hd1).deriv

private lemma hypSphericalMean_laplaceBeltrami_hypOrigin {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f) (r : ℝ) :
    let g : HypVec m → ℝ := f ∘ toWithMetric (hypMetric m)
    let s := Real.sinh r
    hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) r (hypOrigin m) =
      sphericalMean (Δ g) s 0 + s ^ 2 * deriv (deriv (fun t ↦ sphericalMean g t 0)) s +
        ((m + 1 : ℕ) : ℝ) * s * deriv (fun t ↦ sphericalMean g t 0) s := by
  intro g s
  have hg : ContDiff ℝ 2 g := contMDiff_iff_contDiff.mp (hf.comp contMDiff_toWithMetric)
  have hpt : ∀ u : HypVec m,
      laplaceBeltrami (𝓡 (m + 1)) f (toWithMetric (hypMetric m) (Real.sinh r • u)) =
        Δ g (s • u) + s ^ 2 * fderiv ℝ (fderiv ℝ g) (s • u) u u +
          ((m + 1 : ℕ) : ℝ) * s * fderiv ℝ g (s • u) u := fun u ↦ by
    rw [show f = g ∘ ofWithMetric from funext fun x ↦ by simp [g],
      hypSpace_laplaceBeltrami_comp_ofWithMetric hg.contDiffAt]
    simp only [s, map_smul, smul_apply, smul_eq_mul]; ring
  have ⟨hfd1, hfd2⟩ := contDiff_fderiv_of_two hg
  have hs : Continuous fun θ : HypSphere m ↦ s • (θ : HypVec m) := by fun_prop
  have hi1 := integrable_sphere_of_continuous (hg.continuous_laplacian.comp hs)
  have hi2 := (integrable_sphere_of_continuous (((hfd2.comp hs).clm_apply continuous_subtypeVal)
    |>.clm_apply continuous_subtypeVal)).const_mul (s ^ 2)
  have hi3 := (integrable_sphere_of_continuous ((hfd1.continuous.comp hs).clm_apply
    continuous_subtypeVal)).const_mul (((m + 1 : ℕ) : ℝ) * s)
  dsimp only [Function.comp_def] at hi1 hi2 hi3
  have hi12 := hi1.add hi2
  rw [Pi.add_def] at hi12
  rw [hypSphericalMean_hypOrigin, sphericalMean_def]
  simp only [Function.comp_apply, zero_add]; simp_rw [hpt]
  rw [average_fun_add hi12 hi3, average_fun_add hi1 hi2, average_const_mul,
    average_const_mul, ← deriv_deriv_sphericalMean_zero_eq_average hg s,
    deriv_sphericalMean (hg.of_le (by norm_num)) s 0, radialDerivSphericalMean_def,
    sphericalMean_def]; simp only [zero_add]

private lemma second_fderiv_eq_deriv_deriv_line {G : HypVec m → ℝ}
    (hG : ContDiff ℝ 2 G) (h : HypVec m) :
    fderiv ℝ (fderiv ℝ G) 0 h h = deriv (deriv (fun t : ℝ ↦ G (t • h))) 0 := by
  have h1 : deriv (fun τ : ℝ ↦ G (τ • h)) = fun t ↦ fderiv ℝ G (t • h) h :=
    funext fun t ↦ ((hG.differentiable (by norm_num) (t • h)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const h)).deriv
  have hfd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0) ((0 : ℝ) • h) := by
    rw [zero_smul]; exact ((contDiff_fderiv_of_two hG).1.differentiable one_ne_zero 0).hasFDerivAt
  rw [h1]; exact ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt 0
    (hfd.comp_hasDerivAt (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const h))).deriv.symm

private lemma laplacian_comp_boostOrbCoord_zero {g : HypVec m → ℝ}
    (hg : ContDiff ℝ 2 g) (r : ℝ) (u : HypVec m) :
    Δ (fun v ↦ g (boostOrbCoord r v u)) 0 =
      Real.cosh r ^ 2 * Δ g (Real.sinh r • u) +
        Real.sinh r * fderiv ℝ g (Real.sinh r • u) u := by
  set s := Real.sinh r; set c := Real.cosh r
  have hG : ContDiff ℝ 2 (fun v ↦ g (boostOrbCoord r v u)) :=
    hg.comp ((contDiff_boostOrbCoord.comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).of_le (by simp))
  let b := stdOrthonormalBasis ℝ (HypVec m)
  have hdir : ∀ h : HypVec m, fderiv ℝ (fderiv ℝ (fun v ↦ g (boostOrbCoord r v u))) 0 h h =
      c ^ 2 * fderiv ℝ (fderiv ℝ g) (s • u) h h +
        ⟪h, s • u⟫_ℝ * fderiv ℝ g (s • u) h := by
    intro h; rw [second_fderiv_eq_deriv_deriv_line hG h]
    let q : ℝ → ℝ := fun t ↦ ⟪h, s • u⟫_ℝ / (1 + hypTime (t • h))
    let α : ℝ → ℝ := fun t ↦ c * t + t ^ 2 * q t
    have hq : ContDiff ℝ ∞ q := contDiff_const.div
      (contDiff_const.add (contDiff_hypTime.comp (contDiff_id.smul contDiff_const)))
      fun t ↦ (add_pos zero_lt_one (hypTime_pos _)).ne'
    have hα0 : α 0 = 0 := by simp [α]
    have hα' : ∀ t : ℝ, HasDerivAt α (c + (2 * t * q t + t ^ 2 * deriv q t)) t := fun t ↦
      (by simpa using (hasDerivAt_id t).const_mul c : HasDerivAt (fun τ : ℝ ↦ c * τ) c t).add
        ((by simpa [pow_one] using hasDerivAt_pow 2 t :
          HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t).mul
          (hq.differentiable (by simp) t).hasDerivAt)
    have hα'' : HasDerivAt (deriv α) ⟪h, s • u⟫_ℝ 0 := by
      rw [show deriv α = fun t ↦ c + (2 * t * q t + t ^ 2 * deriv q t) from
        funext fun t ↦ (hα' t).deriv]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t * q t) (2 * q 0) 0 :=
        ((by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ) :
          HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0).mul
          (hq.differentiable (by simp) 0).hasDerivAt).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * deriv q t) 0 0 :=
        ((by simpa using hasDerivAt_pow 2 (0 : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0).mul
          ((contDiff_infty_iff_deriv.mp hq).2.differentiable (by simp) 0).hasDerivAt)
          |>.congr_deriv (by ring)
      exact ((hasDerivAt_const (0 : ℝ) c).add (hd1.add hd2)).congr_deriv
        (by simp only [q, zero_smul, hypTime_zero]; norm_num; ring)
    have hline : ∀ t : ℝ, boostOrbCoord r (t • h) u = s • u + α t • h := fun t ↦ by
      simp only [boostOrbCoord, α, q, s, c, inner_smul_left, conj_trivial]
      rw [add_smul, smul_smul, smul_smul, ← add_smul]; congr 2; ring
    have h1 : deriv (fun τ : ℝ ↦ g (boostOrbCoord r (τ • h) u)) =
        fun t ↦ deriv α t * fderiv ℝ g (s • u + α t • h) h := funext fun t ↦ by
      have hc := (hg.differentiable (by norm_num) (s • u + α t • h)).hasFDerivAt
        |>.comp_hasDerivAt t (((hα' t).deriv ▸ hα' t).smul_const h |>.const_add (s • u))
      rw [show (fun τ ↦ g (boostOrbCoord r (τ • h) u)) =
        g ∘ fun τ ↦ s • u + α τ • h from funext fun τ ↦ by simp [hline],
        hc.deriv, map_smul, smul_eq_mul]
    have hdg : HasDerivAt (fun t ↦ fderiv ℝ g (s • u + α t • h) h)
        (c * fderiv ℝ (fderiv ℝ g) (s • u) h h) 0 := by
      have hfd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (s • u))
          (s • u + α 0 • h) := by
        rw [hα0, zero_smul, add_zero]
        exact ((contDiff_fderiv_of_two hg).1.differentiable one_ne_zero (s • u)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt 0
        (hfd.comp_hasDerivAt 0 (((show HasDerivAt α c 0 from by simpa using hα' 0).smul_const h)
          |>.const_add (s • u)))).congr_deriv (by simp)
    rw [h1]; change deriv (deriv α * fun t ↦ fderiv ℝ g (s • u + α t • h) h) 0 = _
    rw [(hα''.mul hdg).deriv, (hα' 0).deriv, hα0, zero_smul, add_zero]; ring
  rw [laplacian_eq_traceL, ContinuousLinearMap.traceL_apply, laplacian_eq_traceL,
    ContinuousLinearMap.traceL_apply]
  simp_rw [hdir, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  have hsum : ∑ i, ⟪b i, s • u⟫_ℝ * fderiv ℝ g (s • u) (b i) =
      fderiv ℝ g (s • u) (∑ i, ⟪b i, s • u⟫_ℝ • b i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hsum, b.sum_repr' (s • u), map_smul, smul_eq_mul]

/-- **Laplace–Beltrami commutation with the hyperbolic spherical mean.**
`Δ_H (fun q ↦ M^H_f(r, q)) p = M^H_{Δ_H f}(r, p)` for `f ∈ C^2(HypSpace m, ℝ)`. -/
theorem laplaceBeltrami_hypSphericalMean {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f) (r : ℝ) (p : HypSpace m) :
    laplaceBeltrami (𝓡 (m + 1)) (fun q ↦ hypSphericalMean f r q) p =
      hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) r p := by
  suffices h0 : ∀ (f₀ : HypSpace m → ℝ), ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f₀ →
      laplaceBeltrami (𝓡 (m + 1)) (fun q ↦ hypSphericalMean f₀ r q) (hypOrigin m) =
        hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f₀) r (hypOrigin m) by
    set B := boostTo p.ofWithMetric
    have ⟨hfB, _, hΔB⟩ := boostTo_reduction hf p
    have hBp : B • hypOrigin m = p := by rw [boostTo_smul_hypOrigin, toWithMetric_ofWithMetric]
    have hM2 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 (fun q ↦ hypSphericalMean f r q) :=
      (contMDiff_hypSphericalMean hf).comp (contMDiff_const.prodMk contMDiff_id)
    have h1 := B.toIsom.laplaceBeltrami_comp (φ := fun q ↦ hypSphericalMean f r q)
      (x := hypOrigin m) hM2.contMDiffAt
    rw [show (fun q ↦ hypSphericalMean f r q) ∘ B.toIsom =
        fun q ↦ hypSphericalMean (f ∘ B.toIsom) r q from funext fun q ↦ by
      simp only [Function.comp_apply, toIsom_apply]
      rw [← hypSphericalMean_comp_smul B f r q]; congr 1; funext z; simp [toIsom_apply],
      toIsom_apply, hBp] at h1
    rw [← h1, h0 (f ∘ B.toIsom) hfB, ← hΔB r]
  intro f₀ hf₀
  set g : HypVec m → ℝ := f₀ ∘ toWithMetric (hypMetric m)
  have hg : ContDiff ℝ 2 g := contMDiff_iff_contDiff.mp (hf₀.comp contMDiff_toWithMetric)
  have hF : ContDiff ℝ 2 (fun q : HypVec m × HypVec m ↦ g (boostOrbCoord r q.1 q.2)) :=
    hg.comp ((contDiff_boostOrbCoord.comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by simp))
  have hH_eq : (fun q ↦ hypSphericalMean f₀ r q) =
      (fun v ↦ ⨍ θ : HypSphere m, g (boostOrbCoord r v ↑θ) ∂hypSphMeas m) ∘
        ofWithMetric :=
    funext fun q ↦ by rw [Function.comp_apply, hypSphericalMean_def]; congr 1; funext θ
                      simp [g, boostTo_smul_sinh_eq]
  rw [hH_eq, hypSpace_laplaceBeltrami_comp_ofWithMetric_hypOrigin
      (contDiff_average_sphere hF).contDiffAt, laplacian_average_sphere hF 0]
  simp_rw [laplacian_comp_boostOrbCoord_zero hg r]
  have hs : Continuous fun θ : HypSphere m ↦ Real.sinh r • (θ : HypVec m) := by fun_prop
  have hi1 := (integrable_sphere_of_continuous (hg.continuous_laplacian.comp hs)).const_mul
    (Real.cosh r ^ 2)
  have hi2 := (integrable_sphere_of_continuous (((contDiff_fderiv_of_two hg).1.continuous.comp hs)
    |>.clm_apply continuous_subtypeVal)).const_mul (Real.sinh r)
  dsimp only [Function.comp_def] at hi1 hi2
  rw [average_fun_add hi1 hi2, average_const_mul, average_const_mul,
    hypSphericalMean_laplaceBeltrami_hypOrigin hf₀ r,
    show ⨍ θ : HypSphere m, Δ g (Real.sinh r • ↑θ) ∂hypSphMeas m =
      sphericalMean (Δ g) (Real.sinh r) 0 by simp [sphericalMean_def],
    show ⨍ θ : HypSphere m, fderiv ℝ g (Real.sinh r • ↑θ) ↑θ ∂hypSphMeas m =
      deriv (fun t ↦ sphericalMean g t 0) (Real.sinh r) by
        rw [deriv_sphericalMean (hg.of_le (by norm_num)) (Real.sinh r) 0,
          radialDerivSphericalMean_def]; simp]
  have hdarb := smul_deriv_deriv_sphericalMean_add hg 0 (Real.sinh r)
  rw [show Module.finrank ℝ (HypVec m) - 1 = m by simp] at hdarb; simp only [smul_eq_mul] at hdarb
  have hch : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
  push_cast
  linear_combination Real.sinh r * hdarb.symm + sphericalMean (Δ g) (Real.sinh r) 0 * hch

/-- **The Hyperbolic Euler–Poisson–Darboux equation (singular form for `r ≠ 0`).**
`∂_r² M^H_f(r, p) + m (cosh r / sinh r) ∂_r M^H_f(r, p) = M^H_{Δ_H f}(r, p)`. -/
theorem deriv_deriv_hypSphericalMean_add {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f) (p : HypSpace m) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun s ↦ hypSphericalMean f s p)) r +
      (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv (fun s ↦ hypSphericalMean f s p) r =
      hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) r p := by
  obtain ⟨hf₀, hMeq, hΔeq⟩ := boostTo_reduction hf p
  set f₀ := f ∘ (boostTo p.ofWithMetric).toIsom; rw [funext hMeq, hΔeq r]
  set g : HypVec m → ℝ := f₀ ∘ toWithMetric (hypMetric m)
  have hg : ContDiff ℝ 2 g := contMDiff_iff_contDiff.mp (hf₀.comp contMDiff_toWithMetric)
  set φ : ℝ → ℝ := fun s ↦ sphericalMean g s 0
  have hφ2 : ContDiff ℝ 2 φ :=
    (contDiff_sphericalMean hg).comp (contDiff_id.prodMk contDiff_const)
  have hd1 : deriv (fun s ↦ φ (Real.sinh s)) = fun s ↦ Real.cosh s * deriv φ (Real.sinh s) :=
    funext fun s ↦ by
      have h : HasDerivAt (fun t ↦ φ (Real.sinh t)) (deriv φ (Real.sinh s) * Real.cosh s) s :=
        (hφ2.differentiable (by norm_num) (Real.sinh s)).hasDerivAt.comp s (Real.hasDerivAt_sinh s)
      rw [h.deriv, mul_comm]
  have hd2 : deriv (deriv (fun s ↦ φ (Real.sinh s))) r =
      Real.sinh r * deriv φ (Real.sinh r) + Real.cosh r ^ 2 * deriv (deriv φ) (Real.sinh r) := by
    rw [hd1]
    have hmul : HasDerivAt (fun s ↦ Real.cosh s * deriv φ (Real.sinh s))
        (Real.sinh r * deriv φ (Real.sinh r) +
          Real.cosh r * (deriv (deriv φ) (Real.sinh r) * Real.cosh r)) r :=
      (Real.hasDerivAt_cosh r).mul
        ((hφ2.deriv'.differentiable one_ne_zero (Real.sinh r)).hasDerivAt.comp r
          (Real.hasDerivAt_sinh r))
    rw [hmul.deriv]; ring
  rw [show (fun s ↦ hypSphericalMean f₀ s (hypOrigin m)) = fun s ↦ φ (Real.sinh s) from
      funext fun s ↦ hypSphericalMean_hypOrigin f₀ s,
    hd2, hd1, hypSphericalMean_laplaceBeltrami_hypOrigin hf₀ r]
  have hsinh_ne : Real.sinh r ≠ 0 := mt Real.sinh_eq_zero.mp hr
  have hdarb := deriv_deriv_sphericalMean_add hg 0 hsinh_ne
  rw [show (Module.finrank ℝ (HypVec m) : ℝ) - 1 = (m : ℝ) by simp, smul_eq_mul] at hdarb
  have hch : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
  rw [← hdarb]; push_cast; field_simp [hsinh_ne]
  linear_combination (deriv (deriv φ) (Real.sinh r) * Real.sinh r +
    (m : ℝ) * deriv φ (Real.sinh r)) * hch

private lemma continuous_hypSphericalMean_laplaceBeltrami {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f) (p : HypSpace m) :
    Continuous (fun r ↦ hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) r p) := by
  set g : HypVec m → ℝ := f ∘ toWithMetric (hypMetric m)
  have hg : ContDiff ℝ 2 g := contMDiff_iff_contDiff.mp (hf.comp contMDiff_toWithMetric)
  have ⟨hfd1, hfd2⟩ := contDiff_fderiv_of_two hg
  have hΔ_cont : Continuous (fun v : HypVec m ↦
      laplaceBeltrami (𝓡 (m + 1)) f (toWithMetric (hypMetric m) v)) := by
    rw [show (fun v : HypVec m ↦
          laplaceBeltrami (𝓡 (m + 1)) f (toWithMetric (hypMetric m) v)) =
        fun v ↦ Δ g v + fderiv ℝ (fderiv ℝ g) v v v +
          ((m + 1 : ℕ) : ℝ) * fderiv ℝ g v v from
      funext fun v ↦ by
        rw [show f = g ∘ ofWithMetric from funext fun x ↦ by simp [g],
          hypSpace_laplaceBeltrami_comp_ofWithMetric hg.contDiffAt]]
    exact (hg.continuous_laplacian.add
      ((hfd2.clm_apply continuous_id).clm_apply continuous_id)).add
      (continuous_const.mul (hfd1.continuous.clm_apply continuous_id))
  have hΔ_c0 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 0 (laplaceBeltrami (𝓡 (m + 1)) f) := by
    rw [show laplaceBeltrami (𝓡 (m + 1)) f = (fun v ↦
        laplaceBeltrami (𝓡 (m + 1)) f (toWithMetric (hypMetric m) v)) ∘ ofWithMetric from
      funext fun x ↦ by simp]
    exact (contMDiff_iff_contDiff.mpr (contDiff_zero.mpr hΔ_cont)).comp contMDiff_ofWithMetric
  exact (contMDiff_hypSphericalMean hΔ_c0).continuous.comp (continuous_id.prodMk continuous_const)

private lemma contDiff_hypSphericalMean_radius {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f) (p : HypSpace m) :
    ContDiff ℝ 2 (fun s ↦ hypSphericalMean f s p) := by
  have hc := (contDiff_hypSphericalMean_coords (k := 2) hf).comp
    (contDiff_id.prodMk (contDiff_const (c := p.ofWithMetric)))
  exact_mod_cast (by simpa only [Function.comp_def, id_eq, toWithMetric_ofWithMetric]
    using hc : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (fun s ↦ hypSphericalMean f s p))

/-- **The Hyperbolic Euler–Poisson–Darboux equation (radial divergence form, `HasDerivAt`).**
`d/dr ((sinh r)^m ∂_r M^H_f(r, p)) = (sinh r)^m M^H_{Δ_H f}(r, p)` for all `r : ℝ`. -/
theorem hasDerivAt_sinh_pow_mul_deriv_hypSphericalMean {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f) (p : HypSpace m) (r : ℝ) :
    HasDerivAt (fun s ↦ Real.sinh s ^ m * deriv (fun t ↦ hypSphericalMean f t p) s)
      (Real.sinh r ^ m * hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) r p) r := by
  set M : ℝ → ℝ := fun s ↦ hypSphericalMean f s p
  have hM2 : ContDiff ℝ 2 M := contDiff_hypSphericalMean_radius hf p
  have hGc : Continuous fun s ↦ Real.sinh s ^ m * deriv M s :=
    (Real.continuous_sinh.pow m).mul (hM2.continuous_deriv (by norm_num))
  have hhc : Continuous fun s ↦
      Real.sinh s ^ m * hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) s p :=
    (Real.continuous_sinh.pow m).mul (continuous_hypSphericalMean_laplaceBeltrami hf p)
  have hne : ∀ s ≠ 0, HasDerivAt (fun t ↦ Real.sinh t ^ m * deriv M t)
      (Real.sinh s ^ m * hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) s p) s := by
    intro s hs
    refine (((hasDerivAt_pow m (Real.sinh s)).comp s (Real.hasDerivAt_sinh s)).mul
      (hM2.deriv'.differentiable one_ne_zero s).hasDerivAt).congr_deriv ?_
    have hsinh_ne : Real.sinh s ≠ 0 := mt Real.sinh_eq_zero.mp hs
    rw [← deriv_deriv_hypSphericalMean_add hf p hs]; dsimp only [M, Function.comp_apply]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hsinh_ne]; ring
  exact hasDerivAt_of_hasDerivAt_of_ne' hne hGc.continuousAt hhc.continuousAt r

/-- **The Hyperbolic Euler–Poisson–Darboux equation (radial divergence form).** -/
theorem deriv_sinh_pow_mul_deriv_hypSphericalMean {f : HypSpace m → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 f) (p : HypSpace m) (r : ℝ) :
    deriv (fun s ↦ Real.sinh s ^ m * deriv (fun t ↦ hypSphericalMean f t p) s) r =
      Real.sinh r ^ m * hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) f) r p :=
  (hasDerivAt_sinh_pow_mul_deriv_hypSphericalMean hf p r).deriv

/-- **Three-dimensional conformal shift identity (`HasDerivAt` form).** On `HypSpace 2 = ℍ³`,
`∂_r² (sinh r * M^H_f(r, p)) = sinh r * (M^H_{Δ_H f}(r, p) + M^H_f(r, p))`. -/
theorem hasDerivAt_deriv_sinh_mul_hypSphericalMean_three {f : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f) (p : HypSpace 2) (r : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ Real.sinh t * hypSphericalMean f t p) s)
      (Real.sinh r * (hypSphericalMean (laplaceBeltrami (𝓡 3) f) r p +
        hypSphericalMean f r p)) r := by
  set M : ℝ → ℝ := fun s ↦ hypSphericalMean f s p
  have hM2 : ContDiff ℝ 2 M := contDiff_hypSphericalMean_radius hf p
  have hM1 : ContDiff ℝ 1 M := hM2.of_le (by norm_num)
  rw [show (fun s ↦ deriv (fun t ↦ Real.sinh t * M t) s) =
      fun s ↦ Real.cosh s * M s + Real.sinh s * deriv M s from funext fun s ↦
    ((Real.hasDerivAt_sinh s).mul (hM1.differentiable one_ne_zero s).hasDerivAt).deriv]
  refine (((Real.hasDerivAt_cosh r).mul (hM1.differentiable one_ne_zero r).hasDerivAt).add
    ((Real.hasDerivAt_sinh r).mul (hM2.deriv'.differentiable one_ne_zero r).hasDerivAt)).congr_deriv
    ?_
  by_cases hr : r = 0
  · subst hr; simp [show deriv M 0 = 0 from
      deriv_hypSphericalMean_zero (hM1.differentiable one_ne_zero 0)]
  · have hsinh_ne : Real.sinh r ≠ 0 := mt Real.sinh_eq_zero.mp hr
    rw [← deriv_deriv_hypSphericalMean_add hf p hr]; push_cast; field_simp [hsinh_ne]; ring

/-- **Three-dimensional conformal shift identity.** On `HypSpace 2 = ℍ³`,
`∂_r² (sinh r * M^H_f(r, p)) = sinh r * (Δ_H M^H_f(r, p) + M^H_f(r, p))
 = sinh r * (M^H_{Δ_H f}(r, p) + M^H_f(r, p))`. -/
theorem deriv_deriv_sinh_mul_hypSphericalMean_three {f : HypSpace 2 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f) (p : HypSpace 2) (r : ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ Real.sinh t * hypSphericalMean f t p) s) r =
        Real.sinh r * (laplaceBeltrami (𝓡 3) (fun q ↦ hypSphericalMean f r q) p +
          hypSphericalMean f r p) ∧
      Real.sinh r * (laplaceBeltrami (𝓡 3) (fun q ↦ hypSphericalMean f r q) p +
          hypSphericalMean f r p) =
        Real.sinh r * (hypSphericalMean (laplaceBeltrami (𝓡 3) f) r p +
          hypSphericalMean f r p) := by
  have hlap := laplaceBeltrami_hypSphericalMean hf r p
  exact ⟨by rw [(hasDerivAt_deriv_sinh_mul_hypSphericalMean_three hf p r).deriv, hlap],
    by rw [hlap]⟩

end Darboux

/-! ### Non-vacuity witness -/

section Witness
variable {m : ℕ}

/-- Exact hyperbolic spherical mean of `q ↦ hypTime q.ofWithMetric`. -/
theorem hypSphericalMean_hypTime (r : ℝ) (p : HypSpace m) :
    hypSphericalMean (fun q : HypSpace m ↦ hypTime q.ofWithMetric) r p =
      Real.cosh r * hypTime p.ofWithMetric := by
  have hpt : ∀ θ : HypSphere m,
      hypTime (boostTo p.ofWithMetric •
        toWithMetric (hypMetric m) (Real.sinh r • ↑θ)).ofWithMetric =
        hypTime p.ofWithMetric * Real.cosh r + Real.sinh r * ⟪p.ofWithMetric, ↑θ⟫_ℝ := by
    intro θ
    have hfst := congrArg Prod.fst (hypLift_smul (boostTo p.ofWithMetric)
      (toWithMetric (hypMetric m) (Real.sinh r • (θ : HypVec m))))
    rw [hypLift_fst, ofWithMetric_toWithMetric,
      ← Prod.eta (hypLift (Real.sinh r • (θ : HypVec m))),
      hypLift_fst, hypLift_snd, boostTo_apply, hypTime_sinh_smul] at hfst
    simpa only [inner_smul_right] using hfst
  have hodd : ⨍ θ : HypSphere m, ⟪p.ofWithMetric, (θ : HypVec m)⟫_ℝ
      ∂hypSphMeas m = 0 := by
    have hm := sphericalMean_neg_radius (fun y ↦ ⟪p.ofWithMetric, y⟫_ℝ) 1 0
    simp only [sphericalMean_def, zero_add, neg_smul, one_smul, inner_neg_right,
      average_fun_neg] at hm; linarith
  have := neZero_hypSphMeas m; rw [hypSphericalMean_def]; simp_rw [hpt]
  rw [average_fun_add (integrable_const _) (integrable_sphere_of_continuous (by fun_prop)),
    average_const, average_const_mul, hodd, mul_zero, add_zero, mul_comm]

/-- Eigenfunction identity on `HypSpace m`: `Δ_H hypTime = (m + 1) * hypTime`. -/
theorem laplaceBeltrami_hypTime (p : HypSpace m) :
    laplaceBeltrami (𝓡 (m + 1)) (fun q : HypSpace m ↦ hypTime q.ofWithMetric) p =
      ((m + 1 : ℕ) : ℝ) * hypTime p.ofWithMetric := by
  have hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 (fun q : HypSpace m ↦ hypTime q.ofWithMetric) :=
    (contDiff_hypTime.of_le (by simp)).contMDiff.comp contMDiff_ofWithMetric
  have h1 : ∀ r ≠ 0, hypSphericalMean (laplaceBeltrami (𝓡 (m + 1))
      (fun q : HypSpace m ↦ hypTime q.ofWithMetric)) r p =
      ((m + 1 : ℕ) : ℝ) * Real.cosh r * hypTime p.ofWithMetric := fun r hr ↦ by
    have hdarb := deriv_deriv_hypSphericalMean_add hf p hr
    rw [show (fun s ↦ hypSphericalMean (fun q : HypSpace m ↦ hypTime q.ofWithMetric) s p) =
        fun s ↦ Real.cosh s * hypTime p.ofWithMetric from
      funext fun s ↦ hypSphericalMean_hypTime s p,
      show deriv (fun s ↦ Real.cosh s * hypTime p.ofWithMetric) =
        fun s ↦ Real.sinh s * hypTime p.ofWithMetric from
      funext fun s ↦ ((Real.hasDerivAt_cosh s).mul_const _).deriv,
      ((Real.hasDerivAt_sinh r).mul_const _).deriv] at hdarb
    have hsinh_ne : Real.sinh r ≠ 0 := mt Real.sinh_eq_zero.mp hr
    rw [← hdarb]; push_cast; field_simp [hsinh_ne]; ring
  have hcL := continuous_hypSphericalMean_laplaceBeltrami hf p
  have hcR : Continuous fun r : ℝ ↦
      ((m + 1 : ℕ) : ℝ) * Real.cosh r * hypTime p.ofWithMetric := by fun_prop
  have h0 := tendsto_nhds_unique (l := 𝓝[{(0 : ℝ)}ᶜ] 0)
    (hcL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (h1 r hr).symm))
  simpa only [hypSphericalMean_zero_radius, Real.cosh_zero, mul_one] using h0

/-- Explicit non-vacuity witness for the 3D hyperbolic conformal shift identity on `HypSpace 2`. -/
theorem hypDarboux_witness_hypTime_three (p : HypSpace 2) (r : ℝ) :
    ∃ f : HypSpace 2 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) 2 f ∧
      deriv (fun s ↦ deriv (fun t ↦ Real.sinh t * hypSphericalMean f t p) s) r =
        4 * Real.sinh r * Real.cosh r * hypTime p.ofWithMetric ∧
      Real.sinh r * (hypSphericalMean (laplaceBeltrami (𝓡 3) f) r p + hypSphericalMean f r p) =
        4 * Real.sinh r * Real.cosh r * hypTime p.ofWithMetric := by
  let f : HypSpace 2 → ℝ := fun q ↦ hypTime q.ofWithMetric
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f :=
    (contDiff_hypTime.of_le (by simp)).contMDiff.comp contMDiff_ofWithMetric
  have hΔ : laplaceBeltrami (𝓡 3) f = (3 : ℝ) • f :=
    funext fun q ↦ by simpa [f, Pi.smul_apply, smul_eq_mul] using laplaceBeltrami_hypTime q
  have hR : Real.sinh r *
      (hypSphericalMean (laplaceBeltrami (𝓡 3) f) r p + hypSphericalMean f r p) =
      4 * Real.sinh r * Real.cosh r * hypTime p.ofWithMetric := by
    rw [hΔ, hypSphericalMean_smul, smul_eq_mul, hypSphericalMean_hypTime]; ring
  have ⟨h1, h2⟩ := deriv_deriv_sinh_mul_hypSphericalMean_three hf p r
  exact ⟨f, hf, by rw [h1, h2, hR], hR⟩

end Witness

end TauCeti.Mostow

end
