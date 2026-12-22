/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian

import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Polar Decomposition of the Euclidean Laplacian and Spherical Harmonic Eigenvalues

Building on the extrinsic-to-intrinsic spherical Hessian and Laplace–Beltrami formulas in
`TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian`, this module provides:

1. the **general (non-separable) polar decomposition of the Euclidean Laplacian** at `r • p`
   (`r > 0`) for an arbitrary `C²` ambient function `F : E → ℝ` (`TauCeti.laplacian_polar_decomp`),
2. smoothness and the **spherical harmonic eigenvalue theorem** `Δ_{Sⁿ} Y = -ℓ (ℓ + n - 1) Y` for
   `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ`,
3. concrete eigenvalue witnesses on `S¹ ⊂ ℝ²` and `S² ⊂ ℝ³`.

## Main declarations

* `TauCeti.laplacian_polar_decomp`: polar decomposition of the Euclidean Laplacian at `r • p` for
  an arbitrary `C²` function `F : E → ℝ`.
* `MvPolynomial.contMDiff_sphereEval`, `MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule`:
  smoothness of restricted polynomials and spherical harmonics on `Sⁿ`.
* `MvPolynomial.laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule`,
  `MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule`: spherical harmonic eigenvalue
  theorem `Δ_{Sⁿ} Y = -ℓ (ℓ + n - 1) Y`.
* `MvPolynomial.laplaceBeltrami_sphereEval_sub_sq_fin_two`,
  `MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three`: concrete eigenvalue witnesses on
  `S¹ ⊂ ℝ²` (`ℓ = 2`, eigenvalue `-4`) and `S² ⊂ ℝ³` (`ℓ = 1`, eigenvalue `-2`).
-/

public section

noncomputable section

open Filter Manifold Metric Module Topology
open scoped ContDiff InnerProductSpace Laplacian Manifold

/-! ### Section 1: Polar decomposition of the Euclidean Laplacian for general `C²` functions -/

namespace TauCeti

section RadialSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_comp_smul_right {F : E → ℝ} {x : E} {t : ℝ}
    (hF : DifferentiableAt ℝ F (t • x)) :
    HasDerivAt (fun s : ℝ ↦ F (s • x)) (fderiv ℝ F (t • x) x) t := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  exact hF.hasFDerivAt.comp_hasDerivAt t hsmul

private lemma deriv_deriv_comp_smul_right {F : E → ℝ} {x : E} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (t • x)) :
    deriv (deriv (fun s : ℝ ↦ F (s • x))) t = fderiv ℝ (fderiv ℝ F) (t • x) x x := by
  have hsmul_cont : ContinuousAt (fun s : ℝ ↦ s • x) t :=
    (continuous_id.smul continuous_const).continuousAt
  have hF_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ F (s • x) :=
    hsmul_cont.eventually ((hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
  have hd_ev : deriv (fun s : ℝ ↦ F (s • x)) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ F (s • x) x := by
    filter_upwards [hF_ev] with s hs
    exact (hasDerivAt_comp_smul_right hs).deriv
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (t • x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (s • x) x)
      (fderiv ℝ (fderiv ℝ F) (t • x) x x) t := by
    have h1 := hDF.hasFDerivAt.comp_hasDerivAt t hsmul
    exact (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp_hasDerivAt t h1
  rw [hd_ev.deriv_eq, hcomp.deriv]

end RadialSlice

section PolarDecomp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

local notation "ι" => ((↑) : sphere (0 : E) 1 → E)

/-- **Polar decomposition of the Euclidean Laplacian.** Let `F : E → ℝ` be `C²` at `r • p`,
where `r > 0` and `p` lies on the unit round sphere `Sⁿ ⊂ E` (`dim E = n + 1`). Writing
`u(t) = F (t • p)` for the radial slice and `g(q) = F (r • q)` for the spherical slice at radius
`r`, we have
`Δ_E F (r • p) = u''(r) + (n / r) · u'(r) + (1 / r²) · Δ_{Sⁿ} g(p)`. -/
theorem laplacian_polar_decomp {F : E → ℝ} {p : sphere (0 : E) 1} {r : ℝ}
    (hr : 0 < r) (hF : ContDiffAt ℝ 2 F (r • (p : E))) :
    Δ F (r • (p : E)) =
      deriv (deriv (fun t : ℝ ↦ F (t • (p : E)))) r +
        ((n : ℝ) / r) * deriv (fun t : ℝ ↦ F (t • (p : E))) r +
        (1 / r ^ 2) *
          Manifold.laplaceBeltrami (𝓡 n) (fun q : sphere (0 : E) 1 ↦ F (r • (q : E))) p := by
  let Fr : E → ℝ := fun x ↦ F (r • x)
  have hFr : ContDiffAt ℝ 2 Fr (p : E) :=
    hF.comp (p : E) (contDiff_const.smul contDiff_id).contDiffAt
  have hcomp_sph : Fr ∘ ι = fun q : sphere (0 : E) 1 ↦ F (r • (q : E)) := rfl
  have hsph := laplaceBeltrami_comp_coe_sphere (n := n) (F := Fr) (p := p) hFr
  rw [hcomp_sph, iteratedFDeriv_two_apply, inner_gradient_left] at hsph
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsph
  have hΔFr : Δ Fr (p : E) = r ^ 2 * Δ F (r • (p : E)) := by
    simpa [Fr, smul_eq_mul] using congrFun (laplacian_comp_smul_right r F) (p : E)
  have hF_diff : DifferentiableAt ℝ F (r • (p : E)) := hF.differentiableAt (by norm_num)
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (r • (p : E)) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hscale_clm : HasFDerivAt (fun x : E ↦ r • x) (r • ContinuousLinearMap.id ℝ E) (p : E) :=
    (hasFDerivAt_id (p : E)).const_smul r
  have hfderiv_Fr : fderiv ℝ Fr (p : E) (p : E) = r * fderiv ℝ F (r • (p : E)) (p : E) := by
    have hd : HasFDerivAt Fr ((fderiv ℝ F (r • (p : E))).comp (r • ContinuousLinearMap.id ℝ E))
        (p : E) := hF_diff.hasFDerivAt.comp (p : E) hscale_clm
    rw [hd.fderiv]
    simp
  have hfderiv_Fr_ev : fderiv ℝ Fr =ᶠ[𝓝 (p : E)] fun x ↦ r • fderiv ℝ F (r • x) := by
    have hsmul_cont : ContinuousAt (fun x : E ↦ r • x) (p : E) :=
      (continuous_const.smul continuous_id).continuousAt
    filter_upwards [hsmul_cont.eventually
        ((hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))] with x hx
    have hs : HasFDerivAt (fun z : E ↦ r • z) (r • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul r
    have hd : HasFDerivAt Fr ((fderiv ℝ F (r • x)).comp (r • ContinuousLinearMap.id ℝ E)) x :=
      hx.hasFDerivAt.comp x hs
    rw [hd.fderiv]
    ext v
    simp
  have hfderiv2_Fr : fderiv ℝ (fderiv ℝ Fr) (p : E) (p : E) (p : E) =
      r ^ 2 * fderiv ℝ (fderiv ℝ F) (r • (p : E)) (p : E) (p : E) := by
    rw [hfderiv_Fr_ev.fderiv_eq]
    have h1 : HasFDerivAt (fun x : E ↦ fderiv ℝ F (r • x))
        ((fderiv ℝ (fderiv ℝ F) (r • (p : E))).comp (r • ContinuousLinearMap.id ℝ E)) (p : E) :=
      hDF_diff.hasFDerivAt.comp (p : E) hscale_clm
    have h2 : HasFDerivAt (fun x : E ↦ r • fderiv ℝ F (r • x))
        (r • ((fderiv ℝ (fderiv ℝ F) (r • (p : E))).comp (r • ContinuousLinearMap.id ℝ E)))
        (p : E) := h1.const_smul r
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring
  have hdu : deriv (fun t : ℝ ↦ F (t • (p : E))) r = fderiv ℝ F (r • (p : E)) (p : E) :=
    (hasDerivAt_comp_smul_right hF_diff).deriv
  have hddu : deriv (deriv (fun t : ℝ ↦ F (t • (p : E)))) r =
      fderiv ℝ (fderiv ℝ F) (r • (p : E)) (p : E) (p : E) :=
    deriv_deriv_comp_smul_right hF
  rw [hΔFr, hfderiv2_Fr, hfderiv_Fr] at hsph
  rw [hdu, hddu]
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]
  linarith

end PolarDecomp

end TauCeti

/-! ### Section 2: Spherical harmonic smoothness, eigenvalue theorem, and concrete witnesses -/

namespace MvPolynomial

section SphericalHarmonicEigenvalue

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Every multivariate polynomial restricts to a smooth (`C^∞`) function on the unit round sphere
`Sⁿ ⊂ ℝⁿ⁺¹`. -/
theorem contMDiff_sphereEval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (sphereEval P : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) := by
  have hP : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ eval x P) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap P).contDiff
  have heq : (sphereEval P : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) =
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ eval x P) ∘ Subtype.val := by
    funext p
    exact sphereEval_apply P p
  rw [heq]
  exact hP.contMDiff.comp contMDiff_coe_sphere

/-- Every spherical harmonic `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ` is a
smooth (`C^∞`) function on the unit round sphere `Sⁿ ⊂ ℝⁿ⁺¹`. -/
theorem contMDiff_of_mem_sphericalHarmonicSubmodule {n ℓ : ℕ}
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)}
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin (n + 1)) ℓ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) := by
  obtain ⟨P, -, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  exact contMDiff_sphereEval P

/-- **Spherical harmonic eigenvalue theorem (polynomial form).** For every homogeneous harmonic
polynomial `P ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ ℓ` and every `p ∈ Sⁿ ⊂ ℝⁿ⁺¹`,
`Δ_{Sⁿ}(sphereEval P)(p) = -ℓ (ℓ + n - 1) · sphereEval P p`. -/
theorem laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule {n ℓ : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P ∈ harmonicSubmodule (Fin (n + 1)) ℝ ℓ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n)
        (sphereEval P : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) p =
      -((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1)) * sphereEval P p := by
  obtain ⟨hPhom, hPΔ⟩ := mem_harmonicSubmodule_iff.mp hP
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ eval x P
  have hF : ContDiff ℝ 2 F :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap P).contDiff
  have heq : (sphereEval P : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) =
      F ∘ Subtype.val := by
    funext q
    exact sphereEval_apply P q
  have hsmul : (fun t : ℝ ↦ F (t • (p : EuclideanSpace ℝ (Fin (n + 1))))) =ᶠ[𝓝 (1 : ℝ)]
      fun t ↦ t ^ (ℓ : ℝ) * F (p : _) :=
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [Real.rpow_natCast]
      change eval (t • fun i ↦ (p : EuclideanSpace ℝ (Fin (n + 1))) i) P = _
      simpa [F, smul_eq_mul] using
        hPhom.eval_smul t (fun i ↦ (p : EuclideanSpace ℝ (Fin (n + 1))) i)
  have hΔ : Δ F (p : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    change Δ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ eval x P) (p : _) = 0
    rw [laplacian_eval_euclidean P, hPΔ]
    exact map_zero _
  rw [heq, TauCeti.laplaceBeltrami_comp_coe_sphere_of_smul (n := n) (μ := (ℓ : ℝ))
    hF.contDiffAt hsmul, hΔ]
  simp only [Function.comp_apply, zero_sub, neg_mul]

/-- **Spherical harmonic eigenvalue theorem.** Every spherical harmonic
`Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ` on the unit round sphere
`Sⁿ ⊂ ℝⁿ⁺¹` is an eigenfunction of the spherical Laplace–Beltrami operator with eigenvalue
`-ℓ (ℓ + n - 1)`. -/
theorem laplaceBeltrami_of_mem_sphericalHarmonicSubmodule {n ℓ : ℕ}
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)}
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin (n + 1)) ℓ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n)
        (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) p =
      -((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1)) * Y p := by
  obtain ⟨P, hP, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  exact laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule hP p

/-! ### Section 3: Concrete eigenvalue witnesses on `S¹ ⊂ ℝ²` and `S² ⊂ ℝ³` -/

/-- **Concrete `S¹ ⊂ ℝ²` eigenvalue witness (`n = 1`, `ℓ = 2`):** the degree-`2` spherical harmonic
`sphereEval (X 0 ^ 2 - X 1 ^ 2)` has Laplace–Beltrami eigenvalue `-4` on the unit circle. -/
theorem laplaceBeltrami_sphereEval_sub_sq_fin_two
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 1)
        (sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) :
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) p =
      -4 * sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) p := by
  rw [laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule (n := 1) (ℓ := 2)
    sub_sq_mem_harmonicSubmodule_fin_two p]
  norm_num

/-- **Concrete `S² ⊂ ℝ³` eigenvalue witness (`n = 2`, `ℓ = 1`):** the coordinate function
`sphereEval (X 0)` has Laplace–Beltrami eigenvalue `-2` on the unit `2`-sphere. -/
theorem laplaceBeltrami_sphereEval_X_zero_fin_three
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 2)
        (sphereEval (X 0 : MvPolynomial (Fin 3) ℝ) :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) p =
      -2 * sphereEval (X 0 : MvPolynomial (Fin 3) ℝ) p := by
  have hX : (X 0 : MvPolynomial (Fin 3) ℝ) ∈ harmonicSubmodule (Fin 3) ℝ 1 := by
    refine mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ (0 : Fin 3), ?_⟩
    rw [laplacian_apply, Fin.sum_univ_three]
    simp [pderiv_X]
  rw [laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule (n := 2) (ℓ := 1) hX p]
  norm_num

end SphericalHarmonicEigenvalue

end MvPolynomial
