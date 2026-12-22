/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Euclidean Spherical Means and the Darboux Equation

For a finite-dimensional real inner product space `E` of dimension `d = dim_ℝ E`, equipped with its
canonical additive Haar measure `volume` and spherical surface measure `volume.toSphere` on
`sphere (0 : E) 1`, and a real normed (or Banach) space `F`, the **spherical mean** of `f : E → F`
at radius `r : ℝ` and center `x : E` is

`sphericalMean f r x := ⨍ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂(volume : Measure E).toSphere`,

with radial derivative mean
`radialDerivSphericalMean f r x := ⨍ θ, fderiv ℝ f (x + r • θ) θ ∂volume.toSphere`.

This module proves:
1. Algebraic API (`_def`, `_eq_integral`, trivial-space vanishing, origin evaluation, linearity).
2. Orthogonal invariance under `T : E ≃ₗᵢ[ℝ] E'`, evenness in radius, joint `C^k` regularity,
   radial differentiation `∂_r M_f(r, x) = R_f(r, x)`, and Laplacian commutation
   `Δ_x M_f(r, x) = M_{Δ f}(r, x)`.
3. The Euclidean Darboux equation in every positive dimension `d ≥ 1` (`[Nontrivial E]`): weighted
   radial divergence form `d/dr (r ^ (d - 1) • ∂_r M_f) = r ^ (d - 1) • M_{Δ f}`, singular form
   (`r ≠ 0`), desingularized global form (`∀ r`), and the 3D factorization
   `∂_r² (r • M_f(r, x)) = r • Δ_x M_f(r, x) = r • M_{Δ f}(r, x)`.
4. Explicit non-vacuity witnesses for `y ↦ ‖y‖ ^ 2` on general `E` and `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `TauCeti.sphericalMean`, `TauCeti.radialDerivSphericalMean`
* `TauCeti.sphericalMean_def`, `TauCeti.sphericalMean_eq_integral`,
  `TauCeti.sphericalMean_eq_zero_of_subsingleton`, `TauCeti.sphericalMean_zero_radius`,
  `TauCeti.sphericalMean_zero`, `TauCeti.sphericalMean_const`, `TauCeti.sphericalMean_add`,
  `TauCeti.sphericalMean_smul`, `TauCeti.sphericalMean_neg`, `TauCeti.sphericalMean_sub`
* `TauCeti.radialDerivSphericalMean_def`, `TauCeti.radialDerivSphericalMean_eq_integral`,
  `TauCeti.radialDerivSphericalMean_zero`
* `TauCeti.sphericalMean_comp_linearIsometryEquiv`, `TauCeti.sphericalMean_neg_radius`,
  `TauCeti.deriv_sphericalMean_zero`, `TauCeti.contDiff_sphericalMean`,
  `TauCeti.hasDerivAt_sphericalMean`, `TauCeti.deriv_sphericalMean`,
  `TauCeti.radialDerivSphericalMean_neg_radius`, `TauCeti.radialDerivSphericalMean_zero_radius`,
  `TauCeti.laplacian_sphericalMean`
* `TauCeti.hasDerivAt_pow_mul_deriv_sphericalMean`, `TauCeti.deriv_pow_mul_deriv_sphericalMean`,
  `TauCeti.deriv_deriv_sphericalMean_add`, `TauCeti.smul_deriv_deriv_sphericalMean_add`,
  `TauCeti.hasDerivAt_deriv_mul_sphericalMean_three`,
  `TauCeti.deriv_deriv_mul_sphericalMean_three`
* `TauCeti.sphericalMean_norm_sq`, `TauCeti.darboux_witness_norm_sq_fin3`
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions

/-! ### Definitions and basic algebraic API -/

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Euclidean spherical mean** of `f : E → F` at radius `r` centered at `x`: the normalized
average of `θ ↦ f (x + r • θ)` over `sphere (0 : E) 1` with respect to `volume.toSphere`. In the
trivial space `dim_ℝ E = 0`, the unit sphere is empty and the average evaluates to `0`. -/
def sphericalMean (f : E → F) (r : ℝ) (x : E) : F :=
  ⨍ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂(volume : Measure E).toSphere

/-- The **radial derivative spherical mean** of `f : E → F` at radius `r` centered at `x`: the
normalized unit-sphere average of the outward radial derivative `θ ↦ Df(x + r • θ)(θ)`. -/
def radialDerivSphericalMean (f : E → F) (r : ℝ) (x : E) : F :=
  ⨍ θ : sphere (0 : E) 1, fderiv ℝ f (x + r • (θ : E)) (θ : E) ∂(volume : Measure E).toSphere

theorem sphericalMean_def (f : E → F) (r : ℝ) (x : E) :
    sphericalMean f r x =
      ⨍ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂(volume : Measure E).toSphere := by rfl

theorem sphericalMean_eq_integral (f : E → F) (r : ℝ) (x : E) :
    sphericalMean f r x = ((volume : Measure E).toSphere.real univ)⁻¹ •
      ∫ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂(volume : Measure E).toSphere := by
  rw [sphericalMean_def, average_eq]

theorem radialDerivSphericalMean_def (f : E → F) (r : ℝ) (x : E) :
    radialDerivSphericalMean f r x =
      ⨍ θ : sphere (0 : E) 1, fderiv ℝ f (x + r • (θ : E)) (θ : E)
        ∂(volume : Measure E).toSphere := by rfl

theorem radialDerivSphericalMean_eq_integral (f : E → F) (r : ℝ) (x : E) :
    radialDerivSphericalMean f r x = ((volume : Measure E).toSphere.real univ)⁻¹ •
      ∫ θ : sphere (0 : E) 1, fderiv ℝ f (x + r • (θ : E)) (θ : E)
        ∂(volume : Measure E).toSphere := by
  rw [radialDerivSphericalMean_def, average_eq]

/-- In a trivial inner product space (`dim_ℝ E = 0`), the unit sphere is empty and the spherical
mean vanishes identically. -/
theorem sphericalMean_eq_zero_of_subsingleton [Subsingleton E] (f : E → F) (r : ℝ) (x : E) :
    sphericalMean f r x = 0 := by
  have : IsEmpty (sphere (0 : E) 1) :=
    ⟨fun θ ↦ by simpa [Subsingleton.elim (θ : E) 0] using norm_eq_of_mem_sphere θ⟩
  simp [sphericalMean_eq_integral, integral_of_isEmpty]

@[simp]
theorem sphericalMean_zero (r : ℝ) (x : E) : sphericalMean (0 : E → F) r x = 0 := by
  simp [sphericalMean_def]

@[simp]
theorem radialDerivSphericalMean_zero (r : ℝ) (x : E) :
    radialDerivSphericalMean (0 : E → F) r x = 0 := by
  simp [radialDerivSphericalMean_def]

@[simp]
theorem sphericalMean_neg (f : E → F) (r : ℝ) (x : E) :
    sphericalMean (-f) r x = -sphericalMean f r x := by
  simp [sphericalMean_def]

theorem sphericalMean_smul (c : ℝ) (f : E → F) (r : ℝ) (x : E) :
    sphericalMean (c • f) r x = c • sphericalMean f r x := by
  simp [sphericalMean_def, average_const_smul]

theorem sphericalMean_add {f g : E → F} {r : ℝ} {x : E}
    (hf : Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (volume : Measure E).toSphere)
    (hg : Integrable (fun θ : sphere (0 : E) 1 ↦ g (x + r • (θ : E)))
      (volume : Measure E).toSphere) :
    sphericalMean (f + g) r x = sphericalMean f r x + sphericalMean g r x := by
  simpa [sphericalMean_def, Pi.add_apply] using average_fun_add hf hg

theorem sphericalMean_sub {f g : E → F} {r : ℝ} {x : E}
    (hf : Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (volume : Measure E).toSphere)
    (hg : Integrable (fun θ : sphere (0 : E) 1 ↦ g (x + r • (θ : E)))
      (volume : Measure E).toSphere) :
    sphericalMean (f - g) r x = sphericalMean f r x - sphericalMean g r x := by
  simpa [sphericalMean_def, Pi.sub_apply] using average_fun_sub hf hg

/-- **Origin evaluation of the spherical mean.** In positive dimension (`dim_ℝ E ≥ 1`) with values
in a Banach space, the radius-`0` spherical mean of `f` at `x` equals `f x`. -/
@[simp]
theorem sphericalMean_zero_radius [Nontrivial E] [CompleteSpace F] (f : E → F) (x : E) :
    sphericalMean f 0 x = f x := by
  have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
  simp [sphericalMean_def]

/-- The spherical mean of a constant function in positive dimension is that constant. -/
@[simp]
theorem sphericalMean_const [Nontrivial E] [CompleteSpace F] (c : F) (r : ℝ) (x : E) :
    sphericalMean (fun _ : E ↦ c) r x = c := by
  have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
  simp [sphericalMean_def]

/-- Translating the function by `a` shifts the center of its spherical mean by `a`. -/
theorem sphericalMean_comp_add_left (f : E → F) (a : E) (r : ℝ) (x : E) :
    sphericalMean (fun y ↦ f (a + y)) r x = sphericalMean f r (a + x) := by
  simp only [sphericalMean_def, add_assoc]

/-- Translating the function by `a` shifts the center of its radial derivative mean by `a`. -/
theorem radialDerivSphericalMean_comp_add_left (f : E → F) (a : E) (r : ℝ) (x : E) :
    radialDerivSphericalMean (fun y ↦ f (a + y)) r x = radialDerivSphericalMean f r (a + x) := by
  simp only [radialDerivSphericalMean_def]
  congr 1; funext θ; rw [fderiv_comp_add_left, add_assoc]

end Basic

/-! ### Symmetry, regularity, radial derivative, and Laplacian commutation -/

section SymmetryAndRegularity

variable {E E' F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every linear isometry equivalence restricts to a measure-preserving map on the unit spheres
with their canonical spherical surface measures. -/
private lemma measurePreserving_unitSphere_map (T : E ≃ₗᵢ[ℝ] E') :
    MeasurePreserving
      (Subtype.map T fun θ hθ ↦ by
        rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm])
      (volume : Measure E).toSphere (volume : Measure E').toSphere :=
  ⟨T.continuous.measurable.subtype_map _, by
    rw [LinearIsometryEquiv.map_toSphere, T.measurePreserving.map_eq]⟩

/-- **Orthogonal invariance of the spherical mean.** For every linear isometry equivalence
`T : E ≃ₗᵢ[ℝ] E'`, `sphericalMean (f ∘ T) r x = sphericalMean f r (T x)`. -/
theorem sphericalMean_comp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E') (f : E' → F) (r : ℝ) (x : E) :
    sphericalMean (f ∘ T) r x = sphericalMean f r (T x) := by
  let e : sphere (0 : E) 1 ≃ᵐ sphere (0 : E') 1 :=
    (T.toHomeomorph.subtype fun θ ↦ by simp).toMeasurableEquiv
  have he_mp : MeasurePreserving e (volume : Measure E).toSphere (volume : Measure E').toSphere :=
    measurePreserving_unitSphere_map T
  have hmass : (volume : Measure E').toSphere.real univ =
      (volume : Measure E).toSphere.real univ := by
    rw [measureReal_def, measureReal_def, ← he_mp.map_eq,
      Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ]
  rw [sphericalMean_eq_integral, sphericalMean_eq_integral, hmass]
  congr 1
  rw [← he_mp.integral_comp e.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ by
    change f (T (x + r • (θ : E))) = f (T x + r • T (θ : E)); rw [map_add, map_smul])

/-- **Even symmetry in radius.** The spherical mean satisfies `M_f(-r, x) = M_f(r, x)`. -/
theorem sphericalMean_neg_radius (f : E → F) (r : ℝ) (x : E) :
    sphericalMean f (-r) x = sphericalMean f r x := by
  simpa [sphericalMean_def, neg_smul] using
    sphericalMean_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ (E := E))
      (fun y ↦ f (x + y)) r 0

/-- Whenever `r ↦ M_f(r, x)` is differentiable at `0`, its radial derivative at `0` vanishes by
even symmetry. -/
theorem deriv_sphericalMean_zero {f : E → F} {x : E}
    (hd : DifferentiableAt ℝ (fun r ↦ sphericalMean f r x) 0) :
    deriv (fun r ↦ sphericalMean f r x) 0 = 0 := by
  have h1 : HasDerivAt (fun r ↦ sphericalMean f r x)
      (-deriv (fun r ↦ sphericalMean f r x) 0) 0 := by
    have hd0 : HasDerivAt (fun r ↦ sphericalMean f r x)
        (deriv (fun r ↦ sphericalMean f r x) 0) (-0) := by simpa only [neg_zero] using hd.hasDerivAt
    simpa only [Function.comp_def, sphericalMean_neg_radius, neg_one_smul] using
      hd0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have htwo : (2 : ℝ) • deriv (fun r ↦ sphericalMean f r x) 0 = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (hd.hasDerivAt.unique h1)
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Joint `C^k` regularity of the spherical mean.** If `f ∈ C^k(E, F)` (`k : ℕ∞`), then
`(r, x) ↦ M_f(r, x)` belongs to `C^k(ℝ × E, F)`. -/
theorem contDiff_sphericalMean {k : ℕ∞} {f : E → F} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun p : ℝ × E ↦ sphericalMean f p.1 p.2) := by
  have hF : ContDiffOn ℝ k (fun q : (ℝ × E) × E ↦ f (q.1.2 + q.1.1 • q.2)) univ :=
    (hf.comp ((contDiff_snd.comp contDiff_fst).add
      ((contDiff_fst.comp contDiff_fst).smul contDiff_snd))).contDiffOn
  have hint := contDiffOn_integral_smul_of_contDiffOn (n := k) (μ := (volume : Measure E).toSphere)
    (g := fun _ ↦ (1 : ℝ)) (ι := (Subtype.val : sphere (0 : E) 1 → E))
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ hF (U := univ)
    (fun _ _ _ ↦ mem_univ _)
  convert (contDiff_const (c := ((volume : Measure E).toSphere.real univ)⁻¹)).smul
    (contDiffOn_univ.mp hint) using 1
  funext p; simp [sphericalMean_eq_integral]

/-- For fixed center `x`, `r ↦ M_f(r, x)` inherits `C^k` regularity from `f`. -/
private lemma contDiff_sphericalMean_radius {k : ℕ∞} {f : E → F} (hf : ContDiff ℝ k f) (x : E) :
    ContDiff ℝ k (fun r : ℝ ↦ sphericalMean f r x) :=
  (contDiff_sphericalMean hf).comp (contDiff_id.prodMk (contDiff_const (c := x)))

/-- **Radial derivative of the spherical mean.** If `f ∈ C^1(E, F)`, then `r ↦ M_f(r, x)` has
derivative `radialDerivSphericalMean f r x` at every `r : ℝ`. -/
theorem hasDerivAt_sphericalMean {f : E → F} (hf : ContDiff ℝ 1 f) (r : ℝ) (x : E) :
    HasDerivAt (fun s ↦ sphericalMean f s x) (radialDerivSphericalMean f r x) r := by
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ f (x + q.1 • q.2)) univ :=
    (hf.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))).contDiffOn
  have hfd := hasFDerivAt_integral_smul_of_contDiffOn (μ := (volume : Measure E).toSphere)
    (g := fun _ ↦ (1 : ℝ)) (ι := (Subtype.val : sphere (0 : E) 1 → E))
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ hF (x₀ := r) (fun _ ↦ mem_univ _)
  have hderiv : HasDerivAt (fun s ↦ sphericalMean f s x)
      ((((volume : Measure E).toSphere.real univ)⁻¹ •
        ∫ θ : sphere (0 : E) 1, (1 : ℝ) •
          fderiv ℝ (fun s ↦ f (x + s • (θ : E))) r ∂(volume : Measure E).toSphere) 1) r := by
    convert (hfd.const_smul ((volume : Measure E).toSphere.real univ)⁻¹).hasDerivAt using 1
    funext s; simp [sphericalMean_eq_integral]
  refine hderiv.congr_deriv ?_
  rw [radialDerivSphericalMean_eq_integral]
  simp only [smul_apply, one_smul]
  congr 1
  have hDcont : ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ (fun s ↦ f (x + s • q.2)) q.1) univ :=
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF) isOpen_univ).continuousOn
  have hint : Integrable
      (fun θ : sphere (0 : E) 1 ↦ fderiv ℝ (fun s ↦ f (x + s • (θ : E))) r)
      (volume : Measure E).toSphere := by
    simpa only [one_smul] using integrable_smul_of_continuousOn
      (μ := (volume : Measure E).toSphere) (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val)
      (integrable_const (1 : ℝ)) continuous_subtypeVal hDcont (x := r) (fun _ ↦ mem_univ _)
  rw [ContinuousLinearMap.integral_apply hint (1 : ℝ)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have hslice : HasDerivAt (fun s ↦ f (x + s • (θ : E)))
      (fderiv ℝ f (x + r • (θ : E)) (θ : E)) r :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_id r).smul_const (θ : E)).const_add x)
  change fderiv ℝ (fun s ↦ f (x + s • (θ : E))) r 1 = fderiv ℝ f (x + r • (θ : E)) (θ : E)
  rw [hslice.hasFDerivAt.fderiv]; simp

theorem deriv_sphericalMean {f : E → F} (hf : ContDiff ℝ 1 f) (r : ℝ) (x : E) :
    deriv (fun s ↦ sphericalMean f s x) r = radialDerivSphericalMean f r x :=
  (hasDerivAt_sphericalMean hf r x).deriv

/-- **Odd symmetry of the radial derivative mean.** For `f ∈ C^1(E, F)`,
`R_f(-r, x) = -R_f(r, x)`. -/
theorem radialDerivSphericalMean_neg_radius {f : E → F} (hf : ContDiff ℝ 1 f) (r : ℝ) (x : E) :
    radialDerivSphericalMean f (-r) x = -radialDerivSphericalMean f r x := by
  have h1 : HasDerivAt (fun s ↦ sphericalMean f s x) (-radialDerivSphericalMean f (-r) x) r := by
    simpa only [Function.comp_def, sphericalMean_neg_radius, neg_one_smul] using
      (hasDerivAt_sphericalMean hf (-r) x).scomp r (hasDerivAt_neg r)
  exact neg_eq_iff_eq_neg.mp ((hasDerivAt_sphericalMean hf r x).unique h1).symm

/-- For `f ∈ C^1(E, F)`, the radial derivative mean vanishes at radius `0`. -/
@[simp]
theorem radialDerivSphericalMean_zero_radius {f : E → F} (hf : ContDiff ℝ 1 f) (x : E) :
    radialDerivSphericalMean f 0 x = 0 := by
  rw [← deriv_sphericalMean hf 0 x]
  exact deriv_sphericalMean_zero (hasDerivAt_sphericalMean hf 0 x).differentiableAt

/-- **Spatial Laplacian commutation.** If `f ∈ C^2(E, F)` with values in a Banach space, then
`Δ (fun y ↦ M_f(r, y)) x = M_{Δ f}(r, x)`. -/
theorem laplacian_sphericalMean [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 2 f)
    (r : ℝ) (x : E) :
    Δ (fun y ↦ sphericalMean f r y) x = sphericalMean (Δ f) r x := by
  have hF : ContDiffOn ℝ 2 (fun q : E × E ↦ f (q.1 + r • q.2)) univ :=
    (hf.comp (contDiff_fst.add (contDiff_const.smul contDiff_snd))).contDiffOn
  have hfun : (fun y ↦ sphericalMean f r y) =
      ((volume : Measure E).toSphere.real univ)⁻¹ •
        fun y ↦ ∫ θ : sphere (0 : E) 1, (1 : ℝ) • f (y + r • (θ : E))
          ∂(volume : Measure E).toSphere :=
    funext fun y ↦ by simp [sphericalMean_eq_integral]
  have hint_c2 : ContDiff ℝ 2 (fun y ↦ ∫ θ : sphere (0 : E) 1, (1 : ℝ) • f (y + r • (θ : E))
      ∂(volume : Measure E).toSphere) :=
    contDiffOn_univ.mp (contDiffOn_integral_smul_of_contDiffOn (n := 2)
      (μ := (volume : Measure E).toSphere) (g := fun _ ↦ (1 : ℝ))
      (ι := (Subtype.val : sphere (0 : E) 1 → E)) (integrable_const (1 : ℝ))
      continuous_subtypeVal isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _))
  rw [hfun, laplacian_smul _ hint_c2.contDiffAt,
    laplacian_integral_smul_of_contDiffOn (μ := (volume : Measure E).toSphere)
      (g := fun _ ↦ (1 : ℝ)) (ι := (Subtype.val : sphere (0 : E) 1 → E))
      (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ hF (fun _ ↦ mem_univ _),
    sphericalMean_eq_integral]
  simp only [one_smul, laplacian_comp_add_right]

end SymmetryAndRegularity

/-! ### The Euclidean Darboux equation -/

section Darboux

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [Nontrivial E] in
/-- Integration by parts on `ℝ` for a smooth scalar function `η` with `tsupport η ⊆ Ioo 0 R`
against a `C^1` function `u : ℝ → F`. -/
private lemma integral_deriv_smul_eq_neg_integral_smul_deriv {R : ℝ} (hR : 0 < R)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Ioo 0 R)
    {u : ℝ → F} (hu : ContDiff ℝ 1 u) :
    ∫ s : ℝ, deriv η s • u s = -∫ s : ℝ, η s • deriv u s := by
  have hη0 : ∀ s, s ∉ Ioo 0 R → η s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hηs h)
  have hη'0 : ∀ s, s ∉ Ioo 0 R → deriv η s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hηs (tsupport_deriv_subset h))
  have h1 : ∫ s : ℝ, deriv η s • u s = ∫ s in (0 : ℝ)..R, deriv η s • u s := by
    rw [intervalIntegral.integral_of_le hR.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun s hs ↦ by simp [hη'0 s fun h ↦ hs ⟨h.1, h.2.le⟩]
  have h2 : ∫ s : ℝ, η s • deriv u s = ∫ s in (0 : ℝ)..R, η s • deriv u s := by
    rw [intervalIntegral.integral_of_le hR.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun s hs ↦ by simp [hη0 s fun h ↦ hs ⟨h.1, h.2.le⟩]
  have hc1 : Continuous fun s ↦ η s • deriv u s := hη.continuous.smul (hu.continuous_deriv le_rfl)
  have hc2 : Continuous fun s ↦ deriv η s • u s :=
    (hη.continuous_deriv (by simp)).smul hu.continuous
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ η t • u t)
    (fun s _ ↦ ((hη.differentiable (by simp) s).hasDerivAt).smul
      ((hu.differentiable one_ne_zero s).hasDerivAt))
    ((hc1.add hc2).intervalIntegrable 0 R)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 R) (hc2.intervalIntegrable 0 R),
    hη0 R (by simp), hη0 0 (by simp), zero_smul, zero_smul, sub_zero] at hftc
  rw [h1, h2]; exact eq_neg_of_add_eq_zero_right hftc

/-- Core variational identity at the origin: for `f ∈ C^2(E, F)` and `φ ∈ C_c^∞((0, R), ℝ)`,
integrating `φ'` against `s ^ (d - 1) • M_f'(s, 0)` equals `-∫ φ • s ^ (d - 1) • M_{Δ f}`. -/
private lemma integral_deriv_smul_pow_mul_deriv_sphericalMean_zero {f : E → F}
    (hf : ContDiff ℝ 2 f) {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ Ioo 0 R) :
    ∫ s : ℝ, deriv φ s • (s ^ (Module.finrank ℝ E - 1) •
        deriv (fun r ↦ sphericalMean f r 0) s) =
      -∫ s : ℝ, φ s • (s ^ (Module.finrank ℝ E - 1) • sphericalMean (Δ f) s 0) := by
  set d := Module.finrank ℝ E
  set M : ℝ → F := fun s ↦ sphericalMean f s 0
  have hM1 : ContDiff ℝ 1 M := (contDiff_sphericalMean_radius hf 0).of_le (by norm_num)
  set ψ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ (d - 1) * deriv φ s with hψ_def
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul (contDiff_id.pow (d - 1))).mul (contDiff_infty_iff_deriv.mp hφ).2
  have hψs : tsupport ψ ⊆ Ioo 0 R :=
    tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans hφs)
  obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, -, hψρ, -⟩ := exists_contDiff_eq_pow_mul_deriv d hR hψ hψs
  have hσ : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ).2
  have hρφ : ∀ s, 0 < s → ρ (s ^ 2) = φ s := by
    have hdiff : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ ρ (t ^ 2) - φ t) 0 s := fun s hs ↦ by
      have h1 : HasDerivAt (fun t ↦ ρ (t ^ 2)) (deriv ρ (s ^ 2) * (2 * s)) s := by
        simpa [Function.comp_def, pow_one] using
          ((hρ.differentiable (by simp) (s ^ 2)).hasDerivAt).comp s (hasDerivAt_pow 2 s)
      refine (h1.sub (hφ.differentiable (by simp) s).hasDerivAt).congr_deriv ?_
      have hpow_d : s ^ d = s ^ (d - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
      have hψs_eq : (1 / 2 : ℝ) * s ^ (d - 1) * deriv φ s = s ^ (d - 1) * s * deriv ρ (s ^ 2) := by
        simpa [hψ_def, hpow_d] using hψρ s hs
      have hmul : s ^ (d - 1) * (deriv ρ (s ^ 2) * (2 * s) - deriv φ s) = 0 := by
        linear_combination -2 * hψs_eq
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (ne_of_gt hs))
    intro s hs
    have hval := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (f := fun t ↦ ρ (t ^ 2) - φ t)
      (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hdiff t ht).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffOn t ht)]; ext; simp) hs hR
    have hρR : ρ (R ^ 2) = 0 := hρ0 (R ^ 2) (pow_le_pow_left₀ hR'0.le hR'R.le 2)
    have hφR : φ R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hφs h).2.ne rfl
    rw [hρR, hφR, sub_zero] at hval; exact sub_eq_zero.mp hval
  set Ω : Opens E := ⟨ball (0 : E) R, isOpen_ball⟩
  have hχ_supp : tsupport (fun y : E ↦ ρ (‖y‖ ^ 2)) ⊆ closedBall (0 : E) R' :=
    (closure_mono fun y hy ↦ by
      rw [mem_ball_zero_iff]; by_contra h
      exact hy (hρ0 _ (pow_le_pow_left₀ hR'0.le (not_lt.mp h) 2))).trans
        closure_ball_subset_closedBall
  let χ : 𝓓(Ω, ℝ) := ⟨fun y ↦ ρ (‖y‖ ^ 2), hρ.comp (contDiff_norm_sq ℝ),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχ_supp,
    hχ_supp.trans (closedBall_subset_ball hR'R)⟩
  have hχ : (χ : E → ℝ) = fun y ↦ ρ (‖y‖ ^ 2) := rfl
  have hΔχ : Δ (χ : E → ℝ) = fun y ↦ 4 * ‖y‖ ^ 2 * deriv (deriv ρ) (‖y‖ ^ 2) +
      2 * (d : ℝ) * deriv ρ (‖y‖ ^ 2) := funext fun y ↦ by
    rw [hχ, (hρ.contDiffAt.of_le (by norm_num)).laplacian_comp_norm_sq]
  have hgreen := hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := (volume : Measure E)) χ
  have hΔχ_int : Integrable (fun y ↦ Δ (χ : E → ℝ) y • f y) (volume : Measure E) :=
    (((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).continuous_laplacian.smul
      hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro χ.hasCompactSupport fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_laplacian_subset _ h)).smul_right
  have hχΔ_int : Integrable (fun y ↦ (χ : E → ℝ) y • Δ f y) (volume : Measure E) :=
    (χ.contDiff.continuous.smul hf.continuous_laplacian).integrable_of_hasCompactSupport
      χ.hasCompactSupport.smul_right
  have hnorm : ∀ {s : ℝ}, 0 < s → ∀ θ : sphere (0 : E) 1, ‖s • (θ : E)‖ = s := fun hs θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
  have hLpolar : ∫ y, Δ (χ : E → ℝ) y • f y ∂(volume : Measure E) =
      (2 : ℝ) • ((volume : Measure E).toSphere.real univ • ∫ s : ℝ, deriv ψ s • M s) := by
    rw [integral_eq_integral_Ioi_integral_toSphere _ hΔχ_int,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun s ↦ (2 * deriv ψ s) • ((volume : Measure E).toSphere.real univ • M s))
        fun s hs ↦ by
          simp_rw [hΔχ, hnorm hs]
          rw [MeasureTheory.integral_smul, smul_smul,
            pow_mul_add_eq_two_mul_deriv Module.finrank_pos.ne'
              (hσ.differentiable (by simp) (s ^ 2)) hψρ hs]
          congr 1
          simpa [M, sphericalMean_def] using (measure_smul_average (volume : Measure E).toSphere
            (fun θ : sphere (0 : E) 1 ↦ f (s • (θ : E)))).symm,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψs (tsupport_deriv_subset h)).1]]
    simp_rw [mul_smul, smul_comm (deriv ψ _) ((volume : Measure E).toSphere.real univ)]
    rw [MeasureTheory.integral_smul, MeasureTheory.integral_smul]
  have hRpolar : ∫ y, (χ : E → ℝ) y • Δ f y ∂(volume : Measure E) =
      (volume : Measure E).toSphere.real univ •
        ∫ s : ℝ, φ s • (s ^ (d - 1) • sphericalMean (Δ f) s 0) := by
    rw [integral_eq_integral_Ioi_integral_toSphere _ hχΔ_int,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun s ↦ (volume : Measure E).toSphere.real univ •
          (φ s • (s ^ (d - 1) • sphericalMean (Δ f) s 0)))
        fun s hs ↦ by
          simp_rw [hχ, hnorm hs, hρφ s hs]
          rw [MeasureTheory.integral_smul, ← show (volume : Measure E).toSphere.real univ •
              sphericalMean (Δ f) s 0 = ∫ θ : sphere (0 : E) 1, Δ f (s • (θ : E))
                ∂(volume : Measure E).toSphere from by
            simpa [sphericalMean_def] using measure_smul_average (volume : Measure E).toSphere
              (fun θ : sphere (0 : E) 1 ↦ Δ f (s • (θ : E))),
            smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hφs h).1],
      MeasureTheory.integral_smul]
  have hvol_ne : (volume : Measure E).toSphere.real univ ≠ 0 := by
    have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
    exact measureReal_univ_ne_zero
  rw [hLpolar, hRpolar, smul_comm (2 : ℝ)] at hgreen
  have hgreen' := (smul_right_injective F hvol_ne) hgreen
  have hibp := integral_deriv_smul_eq_neg_integral_smul_deriv hR hψ hψs hM1
  have hLHS : ∫ s : ℝ, deriv φ s • (s ^ (d - 1) • deriv M s) =
      (2 : ℝ) • ∫ s : ℝ, ψ s • deriv M s := by
    rw [← MeasureTheory.integral_smul]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only; rw [hψ_def, smul_smul, smul_smul]; congr 1; ring)
  rw [hLHS, ← neg_eq_iff_eq_neg.mpr hibp, smul_neg, hgreen']

/-- On `(0, ∞)`, `s ^ (d - 1) • M_f'(s, 0)` equals `∫ t in 0..s, t ^ (d - 1) • M_{Δ f}(t, 0)`. -/
private lemma pow_mul_deriv_sphericalMean_zero_eq_integral {f : E → F} (hf : ContDiff ℝ 2 f)
    {r : ℝ} (hr : 0 < r) :
    r ^ (Module.finrank ℝ E - 1) • deriv (fun s ↦ sphericalMean f s 0) r =
      ∫ t in (0 : ℝ)..r, t ^ (Module.finrank ℝ E - 1) • sphericalMean (Δ f) t 0 := by
  set d := Module.finrank ℝ E
  set G : ℝ → F := fun s ↦ s ^ (d - 1) • deriv (fun t ↦ sphericalMean f t 0) s
  set h : ℝ → F := fun t ↦ t ^ (d - 1) • sphericalMean (Δ f) t 0
  set H : ℝ → F := fun s ↦ ∫ t in (0 : ℝ)..s, h t
  have hM2 : ContDiff ℝ 2 (fun s ↦ sphericalMean f s 0) := contDiff_sphericalMean_radius hf 0
  have hGc : Continuous G := (continuous_pow (d - 1)).smul (hM2.continuous_deriv (by norm_num))
  have hhc : Continuous h := (continuous_pow (d - 1)).smul
    (contDiff_sphericalMean_radius (k := 0)
      (contDiff_zero.mpr hf.continuous_laplacian) 0).continuous
  have hHderiv : ∀ s, HasDerivAt H (h s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable 0 s)
      (hhc.stronglyMeasurableAtFilter _ _) hhc.continuousAt
  have hderivH : deriv H = h := funext fun s ↦ (hHderiv s).deriv
  have hH1 : ContDiff ℝ 1 H :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hHderiv s).differentiableAt, hderivH ▸ hhc⟩
  set R : ℝ := r + 1; have hR : 0 < R := by linarith
  obtain ⟨c, hc⟩ :=
    (hGc.sub hH1.continuous).continuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero
      (a := 0) (b := R) fun φ hφ hφs ↦ by
      have hφ'c : HasCompactSupport (deriv φ) :=
        HasCompactSupport.intro
          ((isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset (isClosed_tsupport _)
            (hφs.trans Ioo_subset_Icc_self))
          fun s hs ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hs (tsupport_deriv_subset h')
      have hiG : Integrable (fun s ↦ deriv φ s • G s) :=
        ((hφ.continuous_deriv (by simp)).smul hGc).integrable_of_hasCompactSupport hφ'c.smul_right
      have hiH : Integrable (fun s ↦ deriv φ s • H s) :=
        ((hφ.continuous_deriv (by simp)).smul hH1.continuous).integrable_of_hasCompactSupport
          hφ'c.smul_right
      simp_rw [Pi.sub_apply, smul_sub]
      rw [integral_sub hiG hiH, integral_deriv_smul_pow_mul_deriv_sphericalMean_zero hf hR hφ hφs,
        integral_deriv_smul_eq_neg_integral_smul_deriv hR hφ hφs hH1, hderivH, sub_self]
  have hIcc : EqOn (G - H) (fun _ ↦ c) (Icc 0 R) :=
    hc.of_subset_closure (hGc.sub hH1.continuous).continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hR.ne])
  have hc0 : c = 0 := by
    simpa [G, H, deriv_sphericalMean_zero (hM2.differentiable (by norm_num) 0)] using
      (hIcc ⟨le_rfl, hR.le⟩).symm
  exact sub_eq_zero.mp (hc0 ▸ hIcc ⟨hr.le, by linarith⟩)

/-- **The Euclidean Darboux equation (radial divergence weight form, `HasDerivAt`).**
In any finite-dimensional real inner product space `E` of dimension `d ≥ 1`, for every
`f ∈ C^2(E, F)`, `x : E`, and `r : ℝ`,
`d/dr (r ^ (d - 1) • ∂_r M_f(r, x)) = r ^ (d - 1) • M_{Δ f}(r, x)`. -/
theorem hasDerivAt_pow_mul_deriv_sphericalMean {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    HasDerivAt
      (fun s ↦ s ^ (Module.finrank ℝ E - 1) • deriv (fun t ↦ sphericalMean f t x) s)
      (r ^ (Module.finrank ℝ E - 1) • sphericalMean (Δ f) r x) r := by
  suffices h0 : ∀ (g : E → F), ContDiff ℝ 2 g → ∀ s : ℝ,
      HasDerivAt
        (fun u ↦ u ^ (Module.finrank ℝ E - 1) • deriv (fun t ↦ sphericalMean g t 0) u)
        (s ^ (Module.finrank ℝ E - 1) • sphericalMean (Δ g) s 0) s by
    have hspec := h0 (fun y ↦ f (x + y)) (hf.comp (contDiff_const.add contDiff_id)) r
    have hEq1 : (fun u ↦ u ^ (Module.finrank ℝ E - 1) •
        deriv (fun t ↦ sphericalMean (fun y ↦ f (x + y)) t 0) u) =
        fun u ↦ u ^ (Module.finrank ℝ E - 1) • deriv (fun t ↦ sphericalMean f t x) u :=
      funext fun u ↦ by simp [sphericalMean_comp_add_left]
    have hΔtr : Δ (fun y ↦ f (x + y)) = fun y ↦ Δ f (x + y) := by
      have hcomm : (fun y ↦ f (x + y)) = fun y ↦ f (y + x) := funext fun y ↦ by rw [add_comm]
      rw [hcomm, laplacian_comp_add_right]; exact funext fun y ↦ by rw [add_comm]
    rwa [hEq1, hΔtr, sphericalMean_comp_add_left, add_zero] at hspec
  intro g hg
  set d := Module.finrank ℝ E
  set G : ℝ → F := fun s ↦ s ^ (d - 1) • deriv (fun t ↦ sphericalMean g t 0) s
  set h : ℝ → F := fun s ↦ s ^ (d - 1) • sphericalMean (Δ g) s 0
  have hM2 : ContDiff ℝ 2 (fun s ↦ sphericalMean g s 0) := contDiff_sphericalMean_radius hg 0
  have hGc : Continuous G := (continuous_pow (d - 1)).smul (hM2.continuous_deriv (by norm_num))
  have hhc : Continuous h := (continuous_pow (d - 1)).smul
    (contDiff_sphericalMean_radius (k := 0)
      (contDiff_zero.mpr hg.continuous_laplacian) 0).continuous
  have hpos : ∀ s : ℝ, 0 < s → HasDerivAt G (h s) s := fun s hs ↦
    (intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable 0 s)
      (hhc.stronglyMeasurableAtFilter _ _) hhc.continuousAt).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hs] with u hu
          exact pow_mul_deriv_sphericalMean_zero_eq_integral hg hu)
  have hne : ∀ s : ℝ, s ≠ 0 → HasDerivAt G (h s) s := fun s hs ↦ by
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hpow_neg1 : (-1 : ℝ) ^ d = (-1 : ℝ) ^ (d - 1) * (-1 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
      have hGneg : ∀ u, G (-u) = (-1 : ℝ) ^ d • G u := fun u ↦ by
        have hM'neg : deriv (fun t ↦ sphericalMean g t 0) (-u) =
            -deriv (fun t ↦ sphericalMean g t 0) u := by
          rw [deriv_sphericalMean (hg.of_le (by norm_num)),
            deriv_sphericalMean (hg.of_le (by norm_num)),
            radialDerivSphericalMean_neg_radius (hg.of_le (by norm_num))]
        have hsign : (-1 : ℝ) * (-u) ^ (d - 1) = (-1 : ℝ) ^ d * u ^ (d - 1) := by
          rw [neg_eq_neg_one_mul u, mul_pow, hpow_neg1]; ring
        change (-u) ^ (d - 1) • deriv (fun t ↦ sphericalMean g t 0) (-u) =
          (-1 : ℝ) ^ d • (u ^ (d - 1) • deriv (fun t ↦ sphericalMean g t 0) u)
        rw [hM'neg, smul_neg, ← neg_one_smul ℝ, smul_smul, smul_smul, hsign]
      have hGeq : ((-1 : ℝ) ^ d • (G ∘ Neg.neg)) = G := funext fun u ↦ by
        change (-1 : ℝ) ^ d • G (-u) = G u
        rw [hGneg, smul_smul, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_smul]
      have hcomp := ((hpos (-s) (neg_pos.mpr hlt)).scomp s (hasDerivAt_neg s)).const_smul
        ((-1 : ℝ) ^ d)
      rw [hGeq] at hcomp
      refine hcomp.congr_deriv ?_
      have hsq : (-1 : ℝ) ^ (d - 1) * (-1 : ℝ) ^ (d - 1) = 1 := by
        rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
      have hcoeff : (-1 : ℝ) ^ d * (-1 : ℝ) * (-s) ^ (d - 1) = s ^ (d - 1) := by
        rw [hpow_neg1, neg_eq_neg_one_mul s, mul_pow]; linear_combination s ^ (d - 1) * hsq
      change (-1 : ℝ) ^ d • ((-1 : ℝ) • ((-s) ^ (d - 1) • sphericalMean (Δ g) (-s) 0)) =
        s ^ (d - 1) • sphericalMean (Δ g) s 0
      rw [sphericalMean_neg_radius, smul_smul, smul_smul, hcoeff]
    · exact hpos s hgt
  exact hasDerivAt_of_hasDerivAt_of_ne' hne hGc.continuousAt hhc.continuousAt

/-- **The Euclidean Darboux equation (radial divergence weight form).** -/
theorem deriv_pow_mul_deriv_sphericalMean {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    deriv (fun s ↦ s ^ (Module.finrank ℝ E - 1) • deriv (fun t ↦ sphericalMean f t x) s) r =
      r ^ (Module.finrank ℝ E - 1) • sphericalMean (Δ f) r x :=
  (hasDerivAt_pow_mul_deriv_sphericalMean hf x r).deriv

/-- **The Euclidean Darboux equation (classical singular form for `r ≠ 0`).** For every `r ≠ 0`,
`∂_r² M_f(r, x) + ((d - 1) / r) • ∂_r M_f(r, x) = M_{Δ f}(r, x)`. -/
theorem deriv_deriv_sphericalMean_add {f : E → F} (hf : ContDiff ℝ 2 f) (x : E)
    {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun s ↦ sphericalMean f s x)) r +
      (((Module.finrank ℝ E : ℝ) - 1) / r) • deriv (fun s ↦ sphericalMean f s x) r =
      sphericalMean (Δ f) r x := by
  set d := Module.finrank ℝ E
  set M : ℝ → F := fun s ↦ sphericalMean f s x
  have hM' : HasDerivAt (deriv M) (deriv (deriv M) r) r :=
    ((contDiff_sphericalMean_radius hf x).deriv'.differentiable one_ne_zero r).hasDerivAt
  have heq := ((hasDerivAt_pow (d - 1) r).smul hM').unique
    (hasDerivAt_pow_mul_deriv_sphericalMean hf x r)
  have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (Module.finrank_pos (R := ℝ) (M := E))
  apply smul_right_injective F (pow_ne_zero (d - 1) hr)
  dsimp only
  rw [smul_add, smul_smul, ← heq, ← hdcast]
  congr 1
  rcases eq_or_ne (d - 1) 0 with hd0 | hd0
  · simp [hd0]
  · congr 1
    have hpow_split : r ^ (d - 1) = r ^ (d - 1 - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
    rw [hpow_split]; field_simp [hr]

/-- **The Euclidean Darboux equation (desingularized global form).** For every `r : ℝ` (including
`r = 0`), `r • ∂_r² M_f(r, x) + (d - 1) • ∂_r M_f(r, x) = r • M_{Δ f}(r, x)`. -/
theorem smul_deriv_deriv_sphericalMean_add {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    r • deriv (deriv (fun s ↦ sphericalMean f s x)) r +
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) • deriv (fun s ↦ sphericalMean f s x) r =
      r • sphericalMean (Δ f) r x := by
  by_cases hr : r = 0
  · subst hr
    simp [deriv_sphericalMean_zero
      ((contDiff_sphericalMean_radius hf x).differentiable (by norm_num) 0)]
  · simpa [smul_add, smul_smul, mul_div_cancel₀ _ hr, Nat.cast_sub Module.finrank_pos] using
      congrArg (r • ·) (deriv_deriv_sphericalMean_add hf x hr)

/-- **Three-dimensional Darboux factorization (`HasDerivAt` form).** When `dim_ℝ E = 3`, for every
`f ∈ C^2(E, F)`, `x : E`, and `r : ℝ`, the second radial derivative of `r • M_f(r, x)` equals
`r • M_{Δ f}(r, x)`. -/
theorem hasDerivAt_deriv_mul_sphericalMean_three (hdim : Module.finrank ℝ E = 3)
    {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ t • sphericalMean f t x) s)
      (r • sphericalMean (Δ f) r x) r := by
  set M : ℝ → F := fun s ↦ sphericalMean f s x
  have hM2 : ContDiff ℝ 2 M := contDiff_sphericalMean_radius hf x
  have hM1 : ContDiff ℝ 1 M := hM2.of_le (by norm_num)
  have hderiv1 : (fun s ↦ deriv (fun t ↦ t • M t) s) = fun s ↦ s • deriv M s + M s :=
    funext fun s ↦ by
      have hsmul : HasDerivAt (fun t : ℝ ↦ t • M t) (s • deriv M s + (1 : ℝ) • M s) s :=
        (hasDerivAt_id s).smul (hM1.differentiable one_ne_zero s).hasDerivAt
      simpa [one_smul] using hsmul.deriv
  have hM' : HasDerivAt (deriv M) (deriv (deriv M) r) r :=
    (hM2.deriv'.differentiable one_ne_zero r).hasDerivAt
  rw [hderiv1]
  refine (((hasDerivAt_id r).smul hM').add
    ((hM1.differentiable one_ne_zero r).hasDerivAt)).congr_deriv ?_
  have hdarb := smul_deriv_deriv_sphericalMean_add hf x r
  rw [hdim] at hdarb; norm_num at hdarb
  rw [← hdarb, id_eq, one_smul, two_smul]; abel

/-- **Three-dimensional Darboux factorization.** When `dim_ℝ E = 3`, for every `f ∈ C^2(E, F)`,
`x : E`, and `r : ℝ`, `∂_r² (r • M_f(r, x)) = r • Δ_x M_f(r, x) = r • M_{Δ f}(r, x)`. -/
theorem deriv_deriv_mul_sphericalMean_three (hdim : Module.finrank ℝ E = 3)
    {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ t • sphericalMean f t x) s) r =
        r • Δ (fun y ↦ sphericalMean f r y) x ∧
      r • Δ (fun y ↦ sphericalMean f r y) x = r • sphericalMean (Δ f) r x := by
  have hlap := laplacian_sphericalMean hf r x
  exact ⟨by rw [(hasDerivAt_deriv_mul_sphericalMean_three hdim hf x r).deriv, hlap], by rw [hlap]⟩

end Darboux

/-! ### Non-vacuity witnesses -/

section Witness

/-- Exact spherical mean of `y ↦ ‖y‖ ^ 2` in any nontrivial finite-dimensional real inner product
space: `M_{‖·‖²}(r, x) = ‖x‖ ^ 2 + r ^ 2`. -/
theorem sphericalMean_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (r : ℝ) (x : E) :
    sphericalMean (fun y : E ↦ ‖y‖ ^ 2) r x = ‖x‖ ^ 2 + r ^ 2 := by
  have hlin : ∀ θ : sphere (0 : E) 1,
      ‖x + r • (θ : E)‖ ^ 2 = ‖x‖ ^ 2 + r ^ 2 + (2 * r) * ⟪x, (θ : E)⟫_ℝ := fun θ ↦ by
    rw [norm_add_sq_real, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs,
      sq_abs, inner_smul_right]; ring
  have hodd : ⨍ θ : sphere (0 : E) 1, ⟪x, (θ : E)⟫_ℝ ∂(volume : Measure E).toSphere = 0 := by
    have hmean := sphericalMean_neg_radius (fun y : E ↦ ⟪x, y⟫_ℝ) 1 0
    simp only [sphericalMean_def, zero_add, neg_smul, one_smul, inner_neg_right,
      average_fun_neg] at hmean
    linarith
  have hi2 : Integrable (fun θ : sphere (0 : E) 1 ↦ (2 * r) * ⟪x, (θ : E)⟫_ℝ)
      (volume : Measure E).toSphere :=
    (continuous_const.mul
      (continuous_const.inner continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
  rw [sphericalMean_def]; simp_rw [hlin]
  rw [average_fun_add (integrable_const _) hi2, average_const, average_const_mul, hodd, mul_zero,
    add_zero]

/-- Explicit non-vacuity witness for the three-dimensional Darboux factorization on
`EuclideanSpace ℝ (Fin 3)` with `f y = ‖y‖ ^ 2`, where `Δ f = 6` and
`∂_r² (r (‖x‖² + r²)) = 6 r = r M_{Δ f}(r, x)`. -/
theorem darboux_witness_norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 f ∧
      deriv (fun s ↦ deriv (fun t ↦ t • sphericalMean f t x) s) r = 6 * r ∧
      r • sphericalMean (Δ f) r x = 6 * r := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hsq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) = fun _ ↦ (6 : ℝ) := funext fun y ↦ by
    rw [laplacian_norm_sq, hdim]; norm_num
  have hR : r • sphericalMean (Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)) r x = 6 * r := by
    rw [hΔ, sphericalMean_const, smul_eq_mul, mul_comm]
  have ⟨h1, h2⟩ := deriv_deriv_mul_sphericalMean_three hdim hsq x r
  exact ⟨fun y ↦ ‖y‖ ^ 2, hsq, by rw [h1, h2, hR], hR⟩

end Witness

end TauCeti
