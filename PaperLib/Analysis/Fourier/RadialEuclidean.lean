module

public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.Fourier.RieszPotential
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonSemigroup
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Physics-Normalized Euclidean Fourier Transforms, Radial Invariance, Gaussian/Poisson Inversions,
# and Isotropic Bounds

This module develops physics-normalized (`exp (-i ⟪x, ξ⟫)` / `(2π)^{-d} exp (i ⟪ξ, x⟫)`)
Euclidean Fourier theory on arbitrary finite-dimensional real inner product spaces `E`, bridging
Mathlib's unitary `2π` transforms (`𝓕`, `𝓕⁻`), TauCeti's Bochner positive-definiteness API,
Laplacian computations, and Bessel-radial formulas:

1. **Physics-normalized Euclidean Fourier transform & inverse**: extending
   `MeasureTheory.fourierPhys` (from `RieszPotential`) with `MeasureTheory.fourierPhys_apply`,
   `MeasureTheory.fourierPhysInv`, linearity, `𝓕`/`𝓕⁻` rescaling bridges, continuous $L^1$
   inversion (`fourierPhysInv_fourierPhys`, `fourierPhys_fourierPhysInv`), even real-valued reality
   (`fourierPhysInv_ofReal_eq_re`), and Fubini product decomposition on `E × ℝ`
   (`fourierPhysInv_prod`).
2. **Orthogonal and radial invariance, `d = 1` cosine vs `d ≥ 2` Bessel representations**:
   invariance under linear isometry equivalences (`fourierPhys_comp_linearIsometryEquiv`,
   `fourierPhysInv_comp_linearIsometryEquiv`), Householder reflection mapping between equal-norm
   vectors (`LinearIsometryEquiv.exists_apply_eq_of_norm_eq`), full radial invariance
   (`fourierPhys_radial_invariant`, `fourierPhysInv_radial_invariant`), and explicit radial
   representations (`fourierPhysInv_radial` for `d ≥ 2`, `fourierPhysInv_radial_real` and
   `fourierPhysInv_radial_finOne` for `d = 1`).
3. **$L^1$-Bochner admissibility and strict positive definiteness**: `L¹` inverse transforms of
   nonnegative integrable densities are `TauCeti.IsPositiveDefiniteSub`
   (`isPositiveDefiniteSub_fourierPhysInv_of_nonneg`), strictly positive definite when continuous
   and nontrivial (`isStrictlyPositiveDefiniteSub_fourierPhysInv_of_nonneg`), and continuous
   integrable real functions are positive definite iff `fourierPhys` is real, nonnegative, and
   integrable (`isPositiveDefiniteSub_iff_fourierPhys_nonneg`).
4. **Explicit Gaussian and exponential-norm (`Poisson`) inverse Fourier transforms and Laplacian**:
   arbitrary-dimension inverse transforms of `exp (-a ‖ξ‖²)` (`0 < a.re`),
   `‖ξ‖² exp (-a ‖ξ‖²)` (`0 < a`, via differentiation under the integral sign),
   `Δ (exp (-c ‖r‖²))` (`laplacian_exp_neg_mul_norm_sq`), `exp (-a ‖ξ‖)` (`0 < a.re`, via Poisson
   inversion + complex analytic continuation), and `‖ξ‖ exp (-a ‖ξ‖)` (`0 < a`, via parametric
   differentiation).
5. **Regular simplex and Adler isotropic lower bound**: equidistant `(d + 1)`-point regular
   simplices (`EuclideanSpace.exists_regularSimplex_dist_eq`), the isotropic bound
   `-(f 0 / d) ≤ f u` (`TauCeti.IsPositiveDefiniteSub.neg_div_finrank_le_of_radial`), and
   `d → ∞` nonnegativity (`TauCeti.IsPositiveDefiniteSub.nonneg_of_forall_dim_radial`).
6. **Non-vacuity and sharpness witnesses**: explicit `d = 1` vs `d = 3` Poisson evaluations,
   strict positive definiteness of Gaussians, and `Real.cos` as a `d = 1` positive-definite
   witness saturating `-1 = cos π` while failing in `d = 2`.

## Main declarations

* `MeasureTheory.fourierPhys_apply`, `MeasureTheory.fourierPhysInv`,
  `MeasureTheory.fourierPhysInv_def`, `MeasureTheory.fourierPhysInv_apply` and their API.
* `MeasureTheory.fourierPhysInv_prod`, `MeasureTheory.fourierPhys_comp_linearIsometryEquiv`,
  `MeasureTheory.fourierPhysInv_comp_linearIsometryEquiv`,
  `LinearIsometryEquiv.exists_apply_eq_of_norm_eq`, `MeasureTheory.fourierPhys_radial_invariant`,
  `MeasureTheory.fourierPhysInv_radial_invariant`, `MeasureTheory.fourierPhysInv_radial`,
  `MeasureTheory.fourierPhysInv_radial_real`, `MeasureTheory.fourierPhysInv_radial_finOne`.
* `MeasureTheory.isPositiveDefiniteSub_fourierPhysInv_of_nonneg`,
  `MeasureTheory.isStrictlyPositiveDefiniteSub_fourierPhysInv_of_nonneg`,
  `MeasureTheory.isPositiveDefiniteSub_iff_fourierPhys_nonneg`.
* `MeasureTheory.integrable_cexp_neg_mul_norm_sq`,
  `MeasureTheory.fourierPhysInv_cexp_neg_mul_norm_sq`,
  `MeasureTheory.fourierPhysInv_norm_sq_mul_exp_neg_mul_norm_sq`,
  `MeasureTheory.laplacian_exp_neg_mul_norm_sq`,
  `MeasureTheory.integrable_cexp_neg_mul_norm`,
  `MeasureTheory.integrable_norm_mul_exp_neg_mul_norm`,
  `MeasureTheory.fourierPhysInv_cexp_neg_mul_norm`,
  `MeasureTheory.fourierPhysInv_norm_mul_exp_neg_mul_norm`.
* `EuclideanSpace.exists_regularSimplex_dist_eq`,
  `TauCeti.IsPositiveDefiniteSub.neg_div_finrank_le_of_radial`,
  `TauCeti.IsPositiveDefiniteSub.nonneg_of_forall_dim_radial`.
* Witnesses: `MeasureTheory.fourierPhysInv_poisson_finOne`,
  `MeasureTheory.fourierPhysInv_poisson_finThree`,
  `MeasureTheory.isStrictlyPositiveDefiniteSub_exp_neg_mul_norm_sq`,
  `MeasureTheory.isPositiveDefiniteSub_cos`, `MeasureTheory.isPositiveDefiniteSub_cos_norm_finOne`,
  `MeasureTheory.not_isPositiveDefiniteSub_cos_norm_finTwo`.

## References

* Dionissios T. Hristopulos, *Non-Separable Covariance Kernels for Spatiotemporal Gaussian
  Processes Based on a Hybrid Spectral Method and the Harmonic Oscillator*, arXiv:2302.09580
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Metric Module Set Topology
open scoped ComplexOrder ContDiff ENNReal FourierTransform InnerProductSpace Laplacian
  RealInnerProductSpace

/-! ### Part 1: Physics-Normalized Euclidean Fourier Transform and Inverse -/

namespace MeasureTheory
section PhysicsFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Physics-normalized Euclidean Fourier transform evaluation on `E` (matching `RieszPotential`'s
`fourierPhys f ξ = ∫ x, exp (-i ⟪x, ξ⟫_ℝ) * f x`). -/
theorem fourierPhys_apply (f : E → ℂ) (ξ : E) :
    fourierPhys f ξ = ∫ x : E, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f x := by
  simp only [fourierPhys_def, smul_eq_mul]

/-- Physics-normalized Euclidean inverse Fourier transform on `E`:
`fourierPhysInv g x = (2π)^{-d} • ∫ ξ, exp (i ⟪ξ, x⟫_ℝ) * g ξ`. -/
def fourierPhysInv (g : E → ℂ) (x : E) : ℂ :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
    ∫ ξ : E, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * g ξ

theorem fourierPhysInv_def (g : E → ℂ) :
    fourierPhysInv g = fun x : E ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
      ∫ ξ : E, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * g ξ := rfl

theorem fourierPhysInv_apply (g : E → ℂ) (x : E) :
    fourierPhysInv g x = ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
      ∫ ξ : E, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * g ξ := rfl

@[simp, grind =]
theorem fourierPhysInv_zero (x : E) : fourierPhysInv (0 : E → ℂ) x = 0 := by
  simp [fourierPhysInv_apply]

private lemma integrable_cexp_I_inner_mul {g : E → ℂ} (hg : Integrable g) (x : E) :
    Integrable (fun ξ : E ↦ Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * g ξ) := by
  refine Integrable.bdd_mul (c := 1) hg (by fun_prop) (.of_forall fun ξ ↦ ?_)
  rw [show Complex.I * (⟪ξ, x⟫_ℝ : ℂ) = (⟪ξ, x⟫_ℝ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Additivity of `MeasureTheory.fourierPhysInv` for integrable functions. -/
theorem fourierPhysInv_add {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (x : E) :
    fourierPhysInv (f + g) x = fourierPhysInv f x + fourierPhysInv g x := by
  simp only [fourierPhysInv_apply, Pi.add_apply, mul_add]
  rw [integral_add (integrable_cexp_I_inner_mul hf x) (integrable_cexp_I_inner_mul hg x),
    smul_add]

@[simp, grind =]
theorem fourierPhys_smul (c : ℂ) (f : E → ℂ) (ξ : E) :
    fourierPhys (c • f) ξ = c * fourierPhys f ξ := by
  simp only [fourierPhys_apply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

@[simp, grind =]
theorem fourierPhysInv_smul (c : ℂ) (g : E → ℂ) (x : E) :
    fourierPhysInv (c • g) x = c * fourierPhysInv g x := by
  have hI :
      (∫ ξ : E, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (c • g) ξ) =
        ∫ ξ : E, c * (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * g ξ) :=
    integral_congr_ae (.of_forall fun ξ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  rw [fourierPhysInv_apply, fourierPhysInv_apply, hI, integral_const_mul, Complex.real_smul,
    Complex.real_smul, mul_left_comm]

/-- Bridge from `MeasureTheory.fourierPhysInv` to Mathlib's `𝓕⁻`. -/
theorem fourierPhysInv_eq_smul_fourierInv (g : E → ℂ) (x : E) :
    fourierPhysInv g x =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • 𝓕⁻ g ((2 * Real.pi)⁻¹ • x) := by
  rw [fourierPhysInv_apply, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [inner_smul_right, smul_eq_mul]
  congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp [hpi]

/-- Relation between `MeasureTheory.fourierPhysInv` and `MeasureTheory.fourierPhys`. -/
theorem fourierPhysInv_eq_fourierPhys_neg (g : E → ℂ) (x : E) :
    fourierPhysInv g x =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • fourierPhys g (-x) := by
  rw [fourierPhysInv_apply, fourierPhys_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [inner_neg_right, Complex.ofReal_neg]
  congr 2
  ring

/-- **Fourier inversion** (`fourierPhysInv ∘ fourierPhys = id`) for continuous integrable
functions with integrable `fourierPhys`. -/
theorem fourierPhysInv_fourierPhys {f : E → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f) (hFf_int : Integrable (fourierPhys f)) (x : E) :
    fourierPhysInv (fourierPhys f) x = f x := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h𝓕_int : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun ξ : E ↦ fourierPhys f ((2 * Real.pi) • ξ) from
      funext (fourier_eq_fourierPhys f)]
    exact hFf_int.comp_smul h2pi.ne'
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int h𝓕_int) x
  rw [Real.fourierInv_eq'] at hinv
  have heq :
      (fun η : E ↦ Complex.exp (↑(2 * Real.pi * ⟪η, x⟫_ℝ) * Complex.I) • 𝓕 f η) =
        fun η : E ↦ Complex.exp (Complex.I * (⟪(2 * Real.pi) • η, x⟫_ℝ : ℂ)) *
          fourierPhys f ((2 * Real.pi) • η) := by
    ext η
    rw [fourier_eq_fourierPhys, inner_smul_left, RCLike.conj_to_real, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_mul]
    congr 2
    push_cast
    ring
  rw [heq, Measure.integral_comp_smul (volume : Measure E)
      (fun ξ : E ↦ Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * fourierPhys f ξ) (2 * Real.pi),
    abs_inv, abs_of_pos (pow_pos h2pi _), ← Real.rpow_natCast, ← Real.rpow_neg h2pi.le] at hinv
  simpa only [fourierPhysInv_apply] using hinv

/-- **Inverse Fourier inversion** (`fourierPhys ∘ fourierPhysInv = id`) for continuous integrable
functions with integrable `fourierPhysInv`. -/
theorem fourierPhys_fourierPhysInv {g : E → ℂ} (hg_cont : Continuous g)
    (hg_int : Integrable g) (hFg_int : Integrable (fourierPhysInv g)) (ξ : E) :
    fourierPhys (fourierPhysInv g) ξ = g ξ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h𝓕_int : Integrable (𝓕 g) := by
    have heq : 𝓕 g = fun η : E ↦
        ((2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) : ℝ) •
          fourierPhysInv g ((2 * Real.pi) • (-η)) := by
      ext η
      rw [fourier_eq_fourierPhys, fourierPhysInv_eq_fourierPhys_neg, smul_neg, neg_neg, smul_smul,
        ← Real.rpow_add h2pi, add_neg_cancel, Real.rpow_zero, one_smul]
    rw [heq]
    exact ((hFg_int.comp_smul h2pi.ne').comp_neg).smul ((2 * Real.pi) ^ (Module.finrank ℝ E : ℝ))
  have hinv := congrFun (hg_cont.fourier_fourierInv_eq hg_int h𝓕_int) ξ
  rw [Real.fourier_eq'] at hinv
  have hscale :
      (fun y : E ↦ Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫_ℝ) * Complex.I) • 𝓕⁻ g y) =
        fun y : E ↦ ((2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) : ℝ) •
          (Complex.exp (-Complex.I * (⟪(2 * Real.pi) • y, ξ⟫_ℝ : ℂ)) *
            fourierPhysInv g ((2 * Real.pi) • y)) := by
    ext y
    rw [fourierPhysInv_eq_smul_fourierInv, inv_smul_smul₀ h2pi.ne', smul_eq_mul, Complex.real_smul,
      Complex.real_smul, mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add h2pi, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul,
      inner_smul_left, RCLike.conj_to_real]
    congr 2
    push_cast
    ring
  rw [hscale, integral_smul, Measure.integral_comp_smul (volume : Measure E)
      (fun x : E ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * fourierPhysInv g x)
      (2 * Real.pi),
    abs_inv, abs_of_pos (pow_pos h2pi _), smul_smul, ← Real.rpow_natCast,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos h2pi _).ne', one_smul] at hinv
  simpa only [fourierPhys_apply] using hinv

/-- For an even real-valued `g : E → ℝ`, `(fourierPhysInv (fun ξ ↦ (g ξ : ℂ)) x).im = 0`. -/
theorem fourierPhysInv_ofReal_im_eq_zero {g : E → ℝ} (h_even : ∀ ξ : E, g (-ξ) = g ξ) (x : E) :
    (fourierPhysInv (fun ξ : E ↦ (g ξ : ℂ)) x).im = 0 := by
  have hconj :
      conj (∫ ξ : E, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (g ξ : ℂ)) =
        ∫ ξ : E, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (g ξ : ℂ) := by
    rw [← integral_conj]
    have hpt :
        (fun ξ : E ↦ conj (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (g ξ : ℂ))) =
          fun ξ : E ↦ Complex.exp (Complex.I * (⟪-ξ, x⟫_ℝ : ℂ)) * (g (-ξ) : ℂ) := by
      ext ξ
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal, h_even ξ, inner_neg_left, Complex.ofReal_neg]
      congr 2
      ring
    rw [hpt]
    exact integral_neg_eq_self
      (fun ξ : E ↦ Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (g ξ : ℂ)) volume
  have him : (∫ ξ : E, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (g ξ : ℂ)).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  rw [fourierPhysInv_apply, Complex.smul_im, smul_eq_mul, him, mul_zero]

/-- For an even real-valued `g : E → ℝ`, `fourierPhysInv (fun ξ ↦ (g ξ : ℂ)) x` is real. -/
theorem fourierPhysInv_ofReal_eq_re {g : E → ℝ} (h_even : ∀ ξ : E, g (-ξ) = g ξ) (x : E) :
    fourierPhysInv (fun ξ : E ↦ (g ξ : ℂ)) x =
      ((fourierPhysInv (fun ξ : E ↦ (g ξ : ℂ)) x).re : ℂ) :=
  Complex.ext rfl (fourierPhysInv_ofReal_im_eq_zero h_even x)

/-- Product Fubini decomposition of the physics-normalized inverse Fourier transform on `E × ℝ`. -/
theorem fourierPhysInv_prod {g : E → ℝ → ℂ}
    (hg : Integrable (Function.uncurry g) ((volume : Measure E).prod (volume : Measure ℝ)))
    (r : E) (τ : ℝ) :
    ((2 * Real.pi) ^ (-((Module.finrank ℝ E : ℝ) + 1)) : ℝ) •
        ∫ p : E × ℝ,
          Complex.exp (Complex.I * ((⟪p.1, r⟫_ℝ + p.2 * τ : ℝ) : ℂ)) * g p.1 p.2 =
      fourierPhysInv (fun k : E ↦
        ((2 * Real.pi)⁻¹ : ℝ) •
          (∫ t : ℝ, Complex.exp (Complex.I * ((t * τ : ℝ) : ℂ)) * g k t)) r := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint : Integrable (fun p : E × ℝ ↦
      Complex.exp (Complex.I * ((⟪p.1, r⟫_ℝ + p.2 * τ : ℝ) : ℂ)) * g p.1 p.2)
      ((volume : Measure E).prod (volume : Measure ℝ)) := by
    refine Integrable.bdd_mul (c := 1) hg (by fun_prop) (.of_forall fun p ↦ ?_)
    rw [show Complex.I * ((⟪p.1, r⟫_ℝ + p.2 * τ : ℝ) : ℂ) =
        ((⟪p.1, r⟫_ℝ + p.2 * τ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hfub :
      (∫ p : E × ℝ,
          Complex.exp (Complex.I * ((⟪p.1, r⟫_ℝ + p.2 * τ : ℝ) : ℂ)) * g p.1 p.2) =
        ∫ k : E, Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) *
          (∫ t : ℝ, Complex.exp (Complex.I * ((t * τ : ℝ) : ℂ)) * g k t) := by
    rw [Measure.volume_eq_prod, integral_prod _ hint]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  rw [hfub, fourierPhysInv_apply]
  have hpow :
      (2 * Real.pi) ^ (-((Module.finrank ℝ E : ℝ) + 1)) =
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * (2 * Real.pi)⁻¹ := by
    rw [neg_add, Real.rpow_add h2pi, Real.rpow_neg_one]
  rw [hpow, mul_smul, ← integral_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  dsimp only
  rw [Complex.real_smul, Complex.real_smul]
  ring

end PhysicsFourier

/-! ### Part 2: Orthogonal / Radial Invariance and `d = 1` vs `d ≥ 2` Radial Representations -/

section RadialInvariance

/-- For equal-norm vectors `ξ₁, ξ₂ : E`, there exists `U : E ≃ₗᵢ[ℝ] E` with `U ξ₁ = ξ₂`. -/
theorem _root_.LinearIsometryEquiv.exists_apply_eq_of_norm_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ξ₁ ξ₂ : E} (hξ : ‖ξ₁‖ = ‖ξ₂‖) : ∃ U : E ≃ₗᵢ[ℝ] E, U ξ₁ = ξ₂ :=
  ⟨(ℝ ∙ (ξ₁ - ξ₂))ᗮ.reflection, Submodule.reflection_sub hξ⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Invariance of `MeasureTheory.fourierPhys` under orthogonal transformations. -/
theorem fourierPhys_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (f : E → ℂ) (ξ : E) :
    fourierPhys (f ∘ U) ξ = fourierPhys f (U ξ) := by
  simp only [fourierPhys_apply, Function.comp_apply]
  have heq :
      (fun x : E ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f (U x)) =
        fun x : E ↦ Complex.exp (-Complex.I * (⟪U x, U ξ⟫_ℝ : ℂ)) * f (U x) :=
    funext fun x ↦ by rw [U.inner_map_map]
  rw [heq]
  exact U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun y : E ↦ Complex.exp (-Complex.I * (⟪y, U ξ⟫_ℝ : ℂ)) * f y)

/-- Invariance of `MeasureTheory.fourierPhysInv` under orthogonal transformations. -/
theorem fourierPhysInv_comp_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (g : E → ℂ) (x : E) :
    fourierPhysInv (g ∘ U) x = fourierPhysInv g (U x) := by
  simp only [fourierPhysInv_apply, Function.comp_apply]
  congr 1
  have heq :
      (fun ξ : E ↦ Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * g (U ξ)) =
        fun ξ : E ↦ Complex.exp (Complex.I * (⟪U ξ, U x⟫_ℝ : ℂ)) * g (U ξ) :=
    funext fun ξ ↦ by rw [U.inner_map_map]
  rw [heq]
  exact U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun η : E ↦ Complex.exp (Complex.I * (⟪η, U x⟫_ℝ : ℂ)) * g η)

/-- Radial invariance of `MeasureTheory.fourierPhys`. -/
theorem fourierPhys_radial_invariant {f : E → ℂ} {g : ℝ → ℂ} (hfg : ∀ x : E, f x = g ‖x‖)
    {ξ₁ ξ₂ : E} (hξ : ‖ξ₁‖ = ‖ξ₂‖) : fourierPhys f ξ₁ = fourierPhys f ξ₂ := by
  obtain ⟨U, rfl⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq_of_norm_eq ℝ hξ
  have hcomp : f ∘ U = f := funext fun x ↦ by rw [Function.comp_apply, hfg, hfg, U.norm_map]
  rw [← fourierPhys_comp_linearIsometryEquiv U f ξ₁, hcomp]

/-- Radial invariance of `MeasureTheory.fourierPhysInv`. -/
theorem fourierPhysInv_radial_invariant {f : E → ℂ} {g : ℝ → ℂ} (hfg : ∀ x : E, f x = g ‖x‖)
    {x₁ x₂ : E} (hx : ‖x₁‖ = ‖x₂‖) : fourierPhysInv f x₁ = fourierPhysInv f x₂ := by
  obtain ⟨U, rfl⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq_of_norm_eq ℝ hx
  have hcomp : f ∘ U = f := funext fun ξ ↦ by rw [Function.comp_apply, hfg, hfg, U.norm_map]
  rw [← fourierPhysInv_comp_linearIsometryEquiv U f x₁, hcomp]

/-- **Bochner–Hankel radial inverse Fourier transform** in dimension `n ≥ 2`. -/
theorem fourierPhysInv_radial {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun k : EuclideanSpace ℝ (Fin n) ↦ g ‖k‖) volume)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ≠ 0) :
    fourierPhysInv (fun k : EuclideanSpace ℝ (Fin n) ↦ g ‖k‖) r =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) * ‖r‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ k in Ioi (0 : ℝ),
          g k * (Real.besselJ (((n : ℝ) - 2) / 2) (k * ‖r‖) : ℂ) *
            ((k ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [fourierPhysInv_apply, finrank_euclideanSpace_fin, fourierPhys_pos_radial hn hg hr,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  calc (2 * Real.pi) ^ (-(n : ℝ)) *
        ((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖r‖ ^ (-(((n : ℝ) - 2) / 2)))
      = ((2 * Real.pi) ^ (-(n : ℝ)) * (2 * Real.pi) ^ ((n : ℝ) / 2)) *
          ‖r‖ ^ (-(((n : ℝ) - 2) / 2)) := by ring
    _ = (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ‖r‖ ^ (-(((n : ℝ) - 2) / 2)) := by
        rw [← Real.rpow_add h2pi]
        congr 2
        ring

/-- **One-dimensional radial inverse Fourier cosine formula** on `ℝ`. -/
theorem fourierPhysInv_radial_real {g : ℝ → ℂ} (hg : Integrable (fun k : ℝ ↦ g |k|) volume)
    (r : ℝ) :
    fourierPhysInv (fun k : ℝ ↦ g ‖k‖) r =
      ((1 / Real.pi : ℝ) : ℂ) * ∫ k in Ioi (0 : ℝ), (Real.cos (k * ‖r‖) : ℂ) * g k := by
  have hint_pos : IntegrableOn (fun k : ℝ ↦ Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k|)
      (Ioi 0) volume :=
    (Integrable.bdd_mul (c := 1) hg (by fun_prop) (.of_forall fun k ↦ by
      rw [show Complex.I * ((k * r : ℝ) : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I])).integrableOn
  have hint_neg : IntegrableOn (fun k : ℝ ↦ Complex.exp (-Complex.I * ((k * r : ℝ) : ℂ)) * g |k|)
      (Ioi 0) volume :=
    (Integrable.bdd_mul (c := 1) hg (by fun_prop) (.of_forall fun k ↦ by
      rw [show -Complex.I * ((k * r : ℝ) : ℂ) = ((-(k * r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])).integrableOn
  have hint_all : Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k|)
      volume :=
    Integrable.bdd_mul (c := 1) hg (by fun_prop) (.of_forall fun k ↦ by
      rw [show Complex.I * ((k * r : ℝ) : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I])
  have hsplit :
      (∫ k : ℝ, Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k|) =
        (∫ k in Ioi (0 : ℝ), Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k|) +
          ∫ k in Iic (0 : ℝ), Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k| := by
    rw [← integral_add_compl measurableSet_Ioi hint_all, compl_Ioi]
  have hIic :
      (∫ k in Iic (0 : ℝ), Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k|) =
        ∫ k in Ioi (0 : ℝ), Complex.exp (-Complex.I * ((k * r : ℝ) : ℂ)) * g |k| := by
    let F : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * ((t * r : ℝ) : ℂ)) * g |t|
    have hneg_fn :
        (fun k : ℝ ↦ Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k|) = fun k : ℝ ↦ F (-k) := by
      ext k
      dsimp only [F]
      rw [abs_neg]
      congr 2
      push_cast
      ring
    rw [hneg_fn, ← neg_zero, integral_comp_neg_Iic]
    simp [F]
  have heq_in :
      (∫ k : ℝ, Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) * g ‖k‖) =
        ∫ k : ℝ, Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k| :=
    integral_congr_ae (.of_forall fun k ↦ by simp [RCLike.inner_apply, Real.norm_eq_abs, mul_comm])
  have hcos :
      (∫ k in Ioi (0 : ℝ),
          (Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * g |k| +
            Complex.exp (-Complex.I * ((k * r : ℝ) : ℂ)) * g |k|)) =
        2 * ∫ k in Ioi (0 : ℝ), (Real.cos (k * ‖r‖) : ℂ) * g k := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k (hk : 0 < k) ↦ ?_
    rw [abs_of_pos hk, Real.norm_eq_abs]
    have hcos_abs : Real.cos (k * |r|) = Real.cos (k * r) := by
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr]
      · rw [abs_of_nonpos hr, mul_neg, Real.cos_neg]
    rw [hcos_abs, Complex.ofReal_cos, Complex.cos, mul_comm ((k * r : ℝ) : ℂ) Complex.I,
      mul_comm (-((k * r : ℝ) : ℂ)) Complex.I, mul_neg, ← neg_mul]
    ring
  rw [fourierPhysInv_apply, finrank_self, Nat.cast_one, Real.rpow_neg_one, heq_in, hsplit, hIic,
    ← integral_add hint_pos hint_neg, hcos, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  congr 2
  field_simp [Real.pi_ne_zero]

/-- **One-dimensional radial inverse Fourier cosine formula** on `EuclideanSpace ℝ (Fin 1)`. -/
theorem fourierPhysInv_radial_finOne {g : ℝ → ℂ}
    (hg : Integrable (fun k : EuclideanSpace ℝ (Fin 1) ↦ g ‖k‖) volume)
    (r : EuclideanSpace ℝ (Fin 1)) :
    fourierPhysInv (fun k : EuclideanSpace ℝ (Fin 1) ↦ g ‖k‖) r =
      ((1 / Real.pi : ℝ) : ℂ) * ∫ k in Ioi (0 : ℝ), (Real.cos (k * ‖r‖) : ℂ) * g k := by
  have hmp := TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) 0
  have hnorm_eq (k : EuclideanSpace ℝ (Fin 1)) : ‖k‖ = |k 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hinner_eq (k : EuclideanSpace ℝ (Fin 1)) : ⟪k, r⟫_ℝ = k 0 * r 0 := by
    simp [PiLp.inner_apply, Finset.univ_unique, mul_comm]
  have hg_real : Integrable (fun t : ℝ ↦ g |t|) volume := by
    have hg0 : Integrable ((fun t : ℝ ↦ g |t|) ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        volume := hg.congr (.of_forall fun k ↦ by simp [hnorm_eq k])
    exact (hmp.integrable_comp_emb (TauCeti.measurableEmbedding_euclideanSpace_proj 0)).mp hg0
  have hint_eq :
      (∫ k : EuclideanSpace ℝ (Fin 1), Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) * g ‖k‖) =
        ∫ t : ℝ, Complex.exp (Complex.I * (⟪t, r 0⟫_ℝ : ℂ)) * g ‖t‖ := by
    have h1 :
        (∫ k : EuclideanSpace ℝ (Fin 1), Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) * g ‖k‖) =
          ∫ k : EuclideanSpace ℝ (Fin 1),
            Complex.exp (Complex.I * ((k 0 * r 0 : ℝ) : ℂ)) * g |k 0| :=
      integral_congr_ae (.of_forall fun k ↦ by simp [hinner_eq k, hnorm_eq k])
    have h2 :
        (∫ t : ℝ, Complex.exp (Complex.I * (⟪t, r 0⟫_ℝ : ℂ)) * g ‖t‖) =
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * r 0 : ℝ) : ℂ)) * g |t| :=
      integral_congr_ae (.of_forall fun t ↦ by
        simp [RCLike.inner_apply, Real.norm_eq_abs, mul_comm])
    rw [h1, h2]
    exact hmp.integral_comp (TauCeti.measurableEmbedding_euclideanSpace_proj 0)
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((t * r 0 : ℝ) : ℂ)) * g |t|)
  have hreal := fourierPhysInv_radial_real hg_real (r 0)
  rw [fourierPhysInv_apply, finrank_euclideanSpace_fin, Nat.cast_one, hint_eq]
  rw [fourierPhysInv_apply, finrank_self, Nat.cast_one] at hreal
  rw [hreal, hnorm_eq r]
  simp [Real.norm_eq_abs]

end RadialInvariance

/-! ### Part 3: $L^1$-Bochner Admissibility and Strict Positive Definiteness -/

section BochnerAdmissibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Spectral $L^1$ admissibility**: `fourierPhysInv (fun ξ ↦ (g ξ : ℂ))` is positive definite
whenever `g : E → ℝ` is nonnegative and integrable. -/
theorem isPositiveDefiniteSub_fourierPhysInv_of_nonneg {g : E → ℝ}
    (hg_nn : ∀ ξ : E, 0 ≤ g ξ) (hg_int : Integrable g) :
    TauCeti.IsPositiveDefiniteSub (fun x : E ↦ fourierPhysInv (fun ξ ↦ (g ξ : ℂ)) x) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hg_c_int : Integrable (fun ξ : E ↦ (g ξ : ℂ)) := hg_int.ofReal
  have hterm_int (i j : Fin n) : Integrable (fun ξ : E ↦
      c i * conj (c j) *
        (Complex.exp (Complex.I * (⟪ξ, v i - v j⟫_ℝ : ℂ)) * (g ξ : ℂ))) :=
    (integrable_cexp_I_inner_mul hg_c_int (v i - v j)).const_mul _
  have hpt (ξ : E) :
      (∑ i : Fin n, ∑ j : Fin n,
          c i * conj (c j) * (Complex.exp (Complex.I * (⟪ξ, v i - v j⟫_ℝ : ℂ)) * (g ξ : ℂ))) =
        ((‖∑ i : Fin n, c i * Complex.exp (Complex.I * (⟪ξ, v i⟫_ℝ : ℂ))‖ ^ 2 *
          g ξ : ℝ) : ℂ) := by
    set z : ℂ := ∑ i : Fin n, c i * Complex.exp (Complex.I * (⟪ξ, v i⟫_ℝ : ℂ))
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    have hconj_exp (j : Fin n) :
        conj (Complex.exp (Complex.I * (⟪ξ, v j⟫_ℝ : ℂ))) =
          Complex.exp (-Complex.I * (⟪ξ, v j⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hmul : z * conj z = ∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * Complex.exp (Complex.I * (⟪ξ, v i - v j⟫_ℝ : ℂ)) := by
      dsimp only [z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hconj_exp j, inner_sub_right, Complex.ofReal_sub,
        mul_mul_mul_comm, ← Complex.exp_add]
      congr 1
      congr 1
      ring
    rw [hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_eq :
      (∑ i : Fin n, ∑ j : Fin n,
          c i * conj (c j) * fourierPhysInv (fun ξ ↦ (g ξ : ℂ)) (v i - v j)) =
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
          ∫ ξ : E, ‖∑ i : Fin n,
            c i * Complex.exp (Complex.I * (⟪ξ, v i⟫_ℝ : ℂ))‖ ^ 2 * g ξ : ℝ) : ℂ) := by
    calc (∑ i : Fin n, ∑ j : Fin n,
            c i * conj (c j) * fourierPhysInv (fun ξ ↦ (g ξ : ℂ)) (v i - v j))
        = ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
            ∑ i : Fin n, ∑ j : Fin n,
              ∫ ξ : E, c i * conj (c j) *
                (Complex.exp (Complex.I * (⟪ξ, v i - v j⟫_ℝ : ℂ)) * (g ξ : ℂ)) := by
          simp_rw [fourierPhysInv_apply, Complex.real_smul, ← integral_const_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_const_mul]
          exact congrArg (integral volume) (funext fun ξ ↦ by ring)
      _ = ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
            ∫ ξ : E, ∑ i : Fin n, ∑ j : Fin n,
              c i * conj (c j) *
                (Complex.exp (Complex.I * (⟪ξ, v i - v j⟫_ℝ : ℂ)) * (g ξ : ℂ)) := by
          congr 1
          simp_rw [← integral_finsetSum _ fun j _ ↦ hterm_int _ j]
          rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
      _ = (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
            ∫ ξ : E, ‖∑ i : Fin n,
              c i * Complex.exp (Complex.I * (⟪ξ, v i⟫_ℝ : ℂ))‖ ^ 2 * g ξ : ℝ) : ℂ) := by
          simp_rw [hpt, integral_complex_ofReal, Complex.real_smul, Complex.ofReal_mul]
  rw [hsum_eq]
  exact Complex.zero_le_real.mpr (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (hg_nn ξ)))

/-- **Spectral $L^1$ strict positive definiteness** for continuous nontrivial nonnegative
integrable densities `g : E → ℝ`. -/
theorem isStrictlyPositiveDefiniteSub_fourierPhysInv_of_nonneg {g : E → ℝ}
    (hg_nn : ∀ ξ : E, 0 ≤ g ξ) (hg_int : Integrable g) (hg_cont : Continuous g)
    (hg_pos : ∃ ξ : E, 0 < g ξ) :
    TauCeti.IsStrictlyPositiveDefiniteSub (fun x : E ↦ fourierPhysInv (fun ξ ↦ (g ξ : ℂ)) x) := by
  obtain ⟨ξ₀, hξ₀⟩ := hg_pos
  let ρ : E → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (g ξ)
  let μ : Measure E := (volume : Measure E).withDensity ρ
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hg_int.2
  let δ : ℝ := g ξ₀ / 2
  have hδ : 0 < δ := half_pos hξ₀
  let U : Set E := {ξ : E | δ < g ξ}
  have hopen_pos : ∃ U' : Set E, IsOpen U' ∧ U'.Nonempty ∧
      ∀ W : Set E, IsOpen W → W.Nonempty → W ⊆ U' → μ W ≠ 0 := by
    refine ⟨U, isOpen_lt continuous_const hg_cont, ⟨ξ₀, by change g ξ₀ / 2 < g ξ₀; linarith⟩,
      fun W hW hW_ne hWU ↦ ?_⟩
    have hle : ENNReal.ofReal δ * volume W ≤ μ W := calc
      ENNReal.ofReal δ * volume W = ∫⁻ _ in W, ENNReal.ofReal δ ∂volume := by
        rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ξ in W, ρ ξ ∂volume := setLIntegral_mono' hW.measurableSet fun ξ hξ ↦
        ENNReal.ofReal_le_ofReal (hWU hξ).le
      _ = μ W := (withDensity_apply ρ hW.measurableSet).symm
    exact pos_iff_ne_zero.mp <| lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' (hW.measure_ne_zero volume hW_ne)) hle
  have hstrict := (TauCeti.isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos μ
    hopen_pos).comp_smul_of_ne_zero
    (neg_ne_zero.mpr (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0)))
  have hfinal := hstrict.real_smul_of_pos
    (c := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) (Real.rpow_pos_of_pos (by positivity) _)
  have heq :
      (fun x : E ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) •
          ∫ ξ : E, TauCeti.fourierAtom (-((2 * Real.pi)⁻¹) • x) ξ ∂μ) =
        fun x : E ↦ fourierPhysInv (fun ξ ↦ (g ξ : ℂ)) x := by
    ext x
    rw [fourierPhysInv_apply]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg_cont.measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_nn ξ), TauCeti.fourierAtom_apply, Complex.real_smul,
      inner_smul_right, real_inner_comm x ξ, mul_comm (g ξ : ℂ)]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    congr 2
    push_cast
    field_simp [hpi]
  exact heq ▸ hfinal

/-- **Bochner $L^1$ characterization** in physics normalization. -/
theorem isPositiveDefiniteSub_iff_fourierPhys_nonneg {f : E → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f) :
    TauCeti.IsPositiveDefiniteSub (fun x : E ↦ (f x : ℂ)) ↔
      (∀ ξ : E, 0 ≤ (fourierPhys (fun x : E ↦ (f x : ℂ)) ξ).re) ∧
      (∀ ξ : E, (fourierPhys (fun x : E ↦ (f x : ℂ)) ξ).im = 0) ∧
      Integrable (fourierPhys (fun x : E ↦ (f x : ℂ))) := by
  let F : E → ℂ := fun x ↦ (f x : ℂ)
  have hF_cont : Continuous F := Complex.continuous_ofReal.comp hf_cont
  have hF_int : Integrable F := hf_int.ofReal
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · intro hpd
    have hpsd := hpd.posSemidef
    refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_, ?_⟩
    · rw [fourierPhys_eq_fourier]
      exact TauCeti.fourier_re_nonneg_of_posSemidef F hpsd hF_cont _
    · rw [fourierPhys_eq_fourier]
      exact TauCeti.fourier_im_eq_zero_of_posSemidef F hpsd _
    · rw [show fourierPhys F = fun ξ : E ↦ 𝓕 F ((2 * Real.pi)⁻¹ • ξ) from
        funext (fourierPhys_eq_fourier F)]
      exact (TauCeti.integrable_fourier_of_posSemidef F hpsd hF_int hF_cont).comp_smul
        (inv_ne_zero h2pi.ne')
  · rintro ⟨hre, him, hint⟩
    have hpd_inv := isPositiveDefiniteSub_fourierPhysInv_of_nonneg hre hint.re
    have heq : (fun x : E ↦ fourierPhysInv (fun ξ : E ↦ ((fourierPhys F ξ).re : ℂ)) x) = F := by
      ext x
      have hreal : (fun ξ : E ↦ ((fourierPhys F ξ).re : ℂ)) = fourierPhys F :=
        funext fun ξ ↦ (Complex.ext (by simp)
          (by simp only [Complex.ofReal_im]; dsimp only [F]; exact him ξ)).symm
      rw [hreal, fourierPhysInv_fourierPhys hF_cont hF_int hint]
    change TauCeti.IsPositiveDefiniteSub F
    exact heq ▸ hpd_inv

end BochnerAdmissibility

/-! ### Part 4: Explicit Gaussian and Exponential-Norm (`Poisson`) Inverse Fourier Transforms -/

section GaussianAndPoisson

section GaussianLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Laplacian of the radial Gaussian** `r ↦ exp (-c ‖r‖²)` on `E`. -/
theorem laplacian_exp_neg_mul_norm_sq (c : ℝ) (x : E) :
    Δ (fun r : E ↦ Real.exp (-c * ‖r‖ ^ 2)) x =
      (4 * c ^ 2 * ‖x‖ ^ 2 - 2 * (Module.finrank ℝ E : ℝ) * c) * Real.exp (-c * ‖x‖ ^ 2) := by
  let ρ : ℝ → ℝ := fun u ↦ Real.exp (-c * u)
  have hρ : ContDiff ℝ 2 ρ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hderiv1 : deriv ρ = fun u : ℝ ↦ -c * Real.exp (-c * u) := by
    ext u
    have hd : HasDerivAt ρ (Real.exp (-c * u) * (-c)) u := by
      simpa [ρ] using ((hasDerivAt_id u).const_mul (-c)).exp
    rw [hd.deriv]
    ring
  have hderiv2 : deriv (deriv ρ) (‖x‖ ^ 2) = c ^ 2 * Real.exp (-c * ‖x‖ ^ 2) := by
    rw [hderiv1]
    have hd : HasDerivAt (fun y : ℝ ↦ -c * Real.exp (-c * y))
        (-c * (Real.exp (-c * ‖x‖ ^ 2) * (-c))) (‖x‖ ^ 2) := by
      simpa using (((hasDerivAt_id (‖x‖ ^ 2)).const_mul (-c)).exp).const_mul (-c)
    rw [hd.deriv]
    ring
  have hlap := hρ.contDiffAt.laplacian_comp_norm_sq (x := x)
  rw [hderiv2, hderiv1] at hlap
  dsimp only [ρ] at hlap
  rw [hlap]
  ring

end GaussianLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of the complex Gaussian `ξ ↦ exp (-a * ‖ξ‖²)` when `0 < a.re`. -/
theorem integrable_cexp_neg_mul_norm_sq {a : ℂ} (ha : 0 < a.re) :
    Integrable (fun ξ : E ↦ Complex.exp (-a * (‖ξ‖ ^ 2 : ℂ))) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add ha (0 : ℂ) (0 : E)).congr
    (.of_forall fun ξ ↦ ?_)
  simp

/-- **Gaussian inverse Fourier transform** on `E` for complex `a` with `0 < a.re`. -/
theorem fourierPhysInv_cexp_neg_mul_norm_sq {a : ℂ} (ha : 0 < a.re) (x : E) :
    fourierPhysInv (fun ξ : E ↦ Complex.exp (-a * (‖ξ‖ ^ 2 : ℂ))) x =
      ((4 * Real.pi : ℂ) * a) ^ (-(Module.finrank ℝ E : ℂ) / 2) *
        Complex.exp (-((‖x‖ ^ 2 : ℂ) / (4 * a))) := by
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_norm_add ha Complex.I x
  have hint_eq :
      (∫ ξ : E, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          Complex.exp (-a * (‖ξ‖ ^ 2 : ℂ))) =
        ∫ ξ : E, Complex.exp (-a * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Complex.exp_add, real_inner_comm x ξ]
    congr 1; ring
  rw [fourierPhysInv_apply, hint_eq, hgauss, Complex.real_smul, ← mul_assoc]
  have hre_pos : 0 < (a / (Real.pi : ℂ)).re := by
    rw [Complex.div_ofReal_re]
    exact div_pos ha Real.pi_pos
  have harg : (a / (Real.pi : ℂ)).arg ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]; exact Or.inl hre_pos.le
  have hinv_pow : ((Real.pi : ℂ) / a) ^ ((Module.finrank ℝ E : ℂ) / 2) =
      (a / (Real.pi : ℂ)) ^ (-((Module.finrank ℝ E : ℂ) / 2)) := by
    rw [show (Real.pi : ℂ) / a = (a / (Real.pi : ℂ))⁻¹ by rw [inv_div],
      Complex.inv_cpow _ _ harg, Complex.cpow_neg]
  have h2pi_pow : (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) ^ (-((Module.finrank ℝ E : ℂ) / 2)) := by
    have hreal : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) =
        (4 * Real.pi ^ 2) ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by
      rw [show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring,
        ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [hreal, Complex.ofReal_cpow (by positivity)]
    congr 1; push_cast; ring
  have hmul_cpow : ∀ (c : ℝ) (hc : 0 < c) (y : ℂ) (hy : 0 < y.re) (w : ℂ),
      ((c : ℂ) * y) ^ w = (c : ℂ) ^ w * y ^ w := by
    intro c hc y hy w
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hy0), Complex.cpow_def_of_ne_zero hc0,
      Complex.cpow_def_of_ne_zero hy0, Complex.log_mul hc0 hy0 (by
        rw [Complex.arg_ofReal_of_nonneg hc.le, zero_add]
        exact ⟨Complex.neg_pi_lt_arg y, Complex.arg_le_pi y⟩),
      add_mul, Complex.exp_add]
  have hpref :
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
          ((Real.pi : ℂ) / a) ^ ((Module.finrank ℝ E : ℂ) / 2) =
        ((4 * Real.pi : ℂ) * a) ^ (-(Module.finrank ℝ E : ℂ) / 2) := by
    rw [h2pi_pow, hinv_pow,
      ← hmul_cpow (4 * Real.pi ^ 2) (by positivity) (a / (Real.pi : ℂ)) hre_pos
        (-((Module.finrank ℝ E : ℂ) / 2)), neg_div]
    congr 1
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi_ne]
  rw [hpref]
  congr 2
  rw [Complex.I_sq, neg_one_mul, neg_div]

private lemma real_mul_exp_neg_le_two_inv_mul_exp {b : ℝ} (hb : 0 < b) (u : ℝ) :
    u * Real.exp (-b * u) ≤ (2 / b) * Real.exp (-(b / 2) * u) := by
  have hu_le : b / 2 * u ≤ Real.exp (b / 2 * u) := by linarith [Real.add_one_le_exp (b / 2 * u)]
  have h1 : (b / 2) * u * Real.exp (-b * u) ≤ Real.exp (-(b / 2) * u) := by
    calc (b / 2) * u * Real.exp (-b * u)
        ≤ Real.exp (b / 2 * u) * Real.exp (-b * u) :=
          mul_le_mul_of_nonneg_right hu_le (Real.exp_nonneg _)
      _ = Real.exp (-(b / 2) * u) := by rw [← Real.exp_add]; congr 1; ring
  calc u * Real.exp (-b * u)
      = (2 / b) * ((b / 2) * u * Real.exp (-b * u)) := by field_simp [hb.ne']
    _ ≤ (2 / b) * Real.exp (-(b / 2) * u) := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : E ↦ Real.exp (-a * ‖ξ‖ ^ 2)) := by
  simpa only [pow_zero, one_mul, SchwartzMap.norm_gaussian_apply, Complex.ofReal_re] using
    (SchwartzMap.gaussian (V := E) (b := (a : ℂ)) ha).integrable_pow_mul volume 0

/-- Integrability of `ξ ↦ ‖ξ‖ * exp (-a * ‖ξ‖)` for `a > 0`. -/
theorem integrable_norm_mul_exp_neg_mul_norm {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : E ↦ ‖ξ‖ * Real.exp (-a * ‖ξ‖)) := by
  have hbase : Integrable (fun ξ : E ↦ Real.exp (-(a / 2) * ‖ξ‖)) :=
    (integrable_exp_neg_mul_norm (half_pos ha)).congr (.of_forall fun ξ ↦ by ring_nf)
  refine (hbase.const_mul (2 / a)).mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
  exact real_mul_exp_neg_le_two_inv_mul_exp ha ‖ξ‖

/-- Integrability of `ξ ↦ exp (-a * ‖ξ‖)` for complex `a` with `0 < a.re`. -/
theorem integrable_cexp_neg_mul_norm {a : ℂ} (ha : 0 < a.re) :
    Integrable (fun ξ : E ↦ Complex.exp (-a * (‖ξ‖ : ℂ))) := by
  refine (integrable_exp_neg_mul_norm ha).mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
  simp [Complex.norm_exp, Complex.mul_re]

/-- Shared complex parametric differentiation under `fourierPhysInv` for weights `w ≥ 0`. -/
private lemma hasDerivAt_fourierPhysInv_cexp_neg_mul {w : E → ℝ} (hw_cont : Continuous w)
    (hw_nn : ∀ ξ : E, 0 ≤ w ξ)
    (hw_int : ∀ b : ℝ, 0 < b → Integrable (fun ξ : E ↦ Real.exp (-b * w ξ)))
    (hw_mul_int : ∀ b : ℝ, 0 < b → Integrable (fun ξ : E ↦ w ξ * Real.exp (-b * w ξ)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.re) (x : E) :
    HasDerivAt (fun z : ℂ ↦ fourierPhysInv (fun ξ : E ↦ Complex.exp (-z * (w ξ : ℂ))) x)
      (-fourierPhysInv (fun ξ : E ↦ (w ξ : ℂ) * Complex.exp (-z₀ * (w ξ : ℂ))) x) z₀ := by
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hz₀
  let G : ℂ → E → ℂ := fun z ξ ↦
    Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * Complex.exp (-z * (w ξ : ℂ))
  let G' : ℂ → E → ℂ := fun z ξ ↦
    -(w ξ : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * Complex.exp (-z * (w ξ : ℂ))
  have hG_int : Integrable (G z₀) volume := by
    refine integrable_cexp_I_inner_mul
      ((hw_int z₀.re hz₀).mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)) x
    simp [Complex.norm_exp, Complex.mul_re]
  have hG_bound : ∀ᵐ ξ ∂volume, ∀ z ∈ Metric.ball z₀ r, ‖G' z ξ‖ ≤ w ξ * Real.exp (-r * w ξ) := by
    refine .of_forall fun ξ z hz ↦ ?_
    have hre : r < z.re := by
      have hdist : |z.re - z₀.re| < r := (Complex.abs_re_le_norm (z - z₀)).trans_lt
        (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz)
      have hr_eq : r = z₀.re / 2 := rfl
      linarith [(abs_lt.mp hdist).1]
    have hexp_norm : ‖Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
      rw [show Complex.I * (⟪ξ, x⟫_ℝ : ℂ) = (⟪ξ, x⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only [G']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hw_nn ξ),
      hexp_norm, mul_one, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hw_nn ξ])) (hw_nn ξ)
  have hG_diff : ∀ᵐ ξ ∂volume, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (G · ξ) (G' z ξ) z := by
    refine .of_forall fun ξ z _ ↦ ?_
    have hlin : HasDerivAt (fun v : ℂ ↦ -v * (w ξ : ℂ)) (-(w ξ : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (w ξ : ℂ)
    refine ((hlin.cexp).const_mul (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)))).congr_deriv ?_
    dsimp only [G']
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    (.of_forall fun z ↦ (by fun_prop : Continuous (G z)).aestronglyMeasurable) hG_int
    (by fun_prop : Continuous (G' z₀)).aestronglyMeasurable hG_bound (hw_mul_int r hr) hG_diff).2
  have hfun : (fun z : ℂ ↦ fourierPhysInv (fun ξ : E ↦ Complex.exp (-z * (w ξ : ℂ))) x) =
      fun z : ℂ ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • ∫ ξ : E, G z ξ := rfl
  rw [hfun]
  refine (hd.const_smul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ)).congr_deriv ?_
  rw [fourierPhysInv_apply, ← smul_neg, ← integral_neg]
  congr 1
  exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only [G']; ring)

/-- **Weighted Gaussian inverse Fourier transform** (`‖ξ‖² exp (-a ‖ξ‖²)`) for `a > 0`. -/
theorem fourierPhysInv_norm_sq_mul_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) (x : E) :
    fourierPhysInv (fun ξ : E ↦ ((‖ξ‖ ^ 2 * Real.exp (-a * ‖ξ‖ ^ 2) : ℝ) : ℂ)) x =
      (((4 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(‖x‖ ^ 2) / (4 * a)) *
          ((Module.finrank ℝ E : ℝ) / (2 * a) - ‖x‖ ^ 2 / (4 * a ^ 2)) : ℝ) : ℂ) := by
  have hd_c := hasDerivAt_fourierPhysInv_cexp_neg_mul (E := E) (w := fun ξ ↦ ‖ξ‖ ^ 2)
    (by fun_prop) (fun _ ↦ sq_nonneg _) (fun b hb ↦ integrable_exp_neg_mul_norm_sq hb)
    (fun b hb ↦ by
      simpa only [SchwartzMap.norm_gaussian_apply, Complex.ofReal_re] using
        (SchwartzMap.gaussian (V := E) (b := (b : ℂ)) hb).integrable_pow_mul volume 2)
    (z₀ := (a : ℂ)) ha x
  have hd_lhs : HasDerivAt
      (fun t : ℝ ↦ fourierPhysInv (fun ξ : E ↦ Complex.exp (-(t : ℂ) * (‖ξ‖ ^ 2 : ℂ))) x)
      (-fourierPhysInv (fun ξ : E ↦ ((‖ξ‖ ^ 2 * Real.exp (-a * ‖ξ‖ ^ 2) : ℝ) : ℂ)) x) a := by
    refine ((hd_c.comp a Complex.ofRealCLM.hasDerivAt).congr_of_eventuallyEq
      (.of_forall fun t ↦ by simp [Complex.ofReal_pow])).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    rw [fourierPhysInv_apply, fourierPhysInv_apply]
    congr 2
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow]
    push_cast
    ring
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let phi : ℝ → ℝ := fun t ↦ (4 * Real.pi * t) ^ (-d / 2) * Real.exp (-(‖x‖ ^ 2) / (4 * t))
  have hphi_deriv : HasDerivAt phi
      ((4 * Real.pi * a) ^ (-d / 2) * Real.exp (-(‖x‖ ^ 2) / (4 * a)) *
        (-(d / (2 * a) - ‖x‖ ^ 2 / (4 * a ^ 2)))) a := by
    have h4pi : 0 < 4 * Real.pi * a := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ (4 * Real.pi * t) ^ (-d / 2))
        ((-(d / (2 * a))) * (4 * Real.pi * a) ^ (-d / 2)) a := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t) (4 * Real.pi) a := by
        simpa using (hasDerivAt_id a).const_mul (4 * Real.pi)
      refine (hlin.rpow_const (Or.inl h4pi.ne')).congr_deriv ?_
      rw [Real.rpow_sub h4pi, Real.rpow_one]
      field_simp [Real.pi_ne_zero, ha.ne']
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(‖x‖ ^ 2) / (4 * t)))
        (Real.exp (-(‖x‖ ^ 2) / (4 * a)) * (‖x‖ ^ 2 / (4 * a ^ 2))) a := by
      have hinv : HasDerivAt (fun t : ℝ ↦ -(‖x‖ ^ 2) / (4 * t)) (‖x‖ ^ 2 / (4 * a ^ 2)) a := by
        refine ((hasDerivAt_inv ha.ne').const_mul (-(‖x‖ ^ 2) / 4)).congr_of_eventuallyEq
          (.of_forall fun t ↦ by ring) |>.congr_deriv (by ring)
      exact hinv.exp
    refine (hd1.mul hd2).congr_deriv (by ring)
  have hEq :
      (fun t : ℝ ↦ fourierPhysInv (fun ξ : E ↦ Complex.exp (-(t : ℂ) * (‖ξ‖ ^ 2 : ℂ))) x) =ᶠ[𝓝 a]
        fun t : ℝ ↦ (phi t : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds a (half_pos ha)] with t ht
    have ht_pos : 0 < t := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith
    rw [fourierPhysInv_cexp_neg_mul_norm_sq (a := (t : ℂ)) ht_pos x]
    dsimp only [phi, d]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp,
      show (-(Module.finrank ℝ E : ℂ) / 2 : ℂ) = ((-(Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by
        push_cast; ring,
      show -((‖x‖ ^ 2 : ℂ) / (4 * (t : ℂ))) = ((-(‖x‖ ^ 2) / (4 * t) : ℝ) : ℂ) by
        push_cast; ring]
    push_cast
    rfl
  have hneg := neg_eq_iff_eq_neg.mp
    (hd_lhs.unique ((hphi_deriv.ofReal_comp).congr_of_eventuallyEq hEq))
  rw [hneg, ← Complex.ofReal_neg]
  congr 1
  dsimp only [d]; ring

private lemma sq_add_ofReal_sq_mem_slitPlane {a : ℂ} (ha : 0 < a.re) (r : ℝ) :
    a ^ 2 + (r ^ 2 : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : a.im = 0
  · left
    have hre : (a ^ 2 + (r ^ 2 : ℂ)).re = a.re ^ 2 - a.im ^ 2 + r ^ 2 := by
      simp [sq, Complex.mul_re]
    rw [hre, him]
    nlinarith [ha, sq_nonneg r]
  · right
    have him2 : (a ^ 2 + (r ^ 2 : ℂ)).im = 2 * a.re * a.im := by
      simp [sq, Complex.mul_im]
      ring
    rw [him2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') him

private lemma fourierPhysInv_cexp_neg_mul_norm_pos {a : ℝ} (ha : 0 < a) (x : E) :
    fourierPhysInv (fun ξ : E ↦ Complex.exp (-(a : ℂ) * (‖ξ‖ : ℂ))) x =
      ((Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) *
          Real.pi ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) * a *
          (a ^ 2 + ‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let t : ℝ := a / (2 * Real.pi)
  have ht : 0 < t := div_pos ha h2pi
  let P : E → ℂ := fun y ↦ (poissonKernel t y : ℂ)
  have hP_cont : Continuous P := Complex.continuous_ofReal.comp (continuous_poissonKernel ht)
  have hP_int : Integrable P := (integrable_poissonKernel ht).ofReal
  have hFP_eq : 𝓕 P = fun ξ : E ↦ Complex.exp (-(a : ℂ) * (‖ξ‖ : ℂ)) := by
    ext ξ
    rw [fourier_poissonKernel ht ξ, Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp only [t]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hFP_int : Integrable (𝓕 P) := hFP_eq ▸ integrable_cexp_neg_mul_norm (a := (a : ℂ)) ha
  have hinv := congrFun (hP_cont.fourierInv_fourier_eq hP_int hFP_int) ((2 * Real.pi)⁻¹ • x)
  rw [hFP_eq] at hinv
  rw [fourierPhysInv_eq_smul_fourierInv, hinv]
  dsimp only [P]
  rw [Complex.real_smul, ← Complex.ofReal_mul, poissonKernel_def]
  congr 1
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hnorm :
      ‖(2 * Real.pi)⁻¹ • x‖ ^ 2 + t ^ 2 = (2 * Real.pi) ^ (-2 : ℝ) * (a ^ 2 + ‖x‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le), mul_pow, inv_pow,
      show (2 * Real.pi) ^ (-2 : ℝ) = ((2 * Real.pi) ^ 2)⁻¹ by
        rw [← Real.rpow_ofNat (2 * Real.pi) 2, Real.rpow_neg h2pi.le]]
    dsimp only [t]
    field_simp [h2pi.ne']
    ring
  have hrpow :
      ((2 * Real.pi) ^ (-2 : ℝ) * (a ^ 2 + ‖x‖ ^ 2)) ^ (-((d + 1) / 2)) =
        (2 * Real.pi) ^ (d + 1) * (a ^ 2 + ‖x‖ ^ 2) ^ (-((d + 1) / 2)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg h2pi.le _) (by positivity), ← Real.rpow_mul h2pi.le]
    congr 1; congr 1; ring
  have hpow2 : (2 * Real.pi) ^ (-d) * (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (d + 1) = 1 := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h2pi, ← Real.rpow_add h2pi,
      show -d + -1 + (d + 1) = 0 by ring, Real.rpow_zero]
  rw [hnorm, hrpow]
  dsimp only [t]
  calc (2 * Real.pi) ^ (-d) *
        (Real.Gamma ((d + 1) / 2) * Real.pi ^ (-((d + 1) / 2)) * (a / (2 * Real.pi)) *
          ((2 * Real.pi) ^ (d + 1) * (a ^ 2 + ‖x‖ ^ 2) ^ (-((d + 1) / 2))))
      = Real.Gamma ((d + 1) / 2) * Real.pi ^ (-((d + 1) / 2)) * a *
          ((2 * Real.pi) ^ (-d) * (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (d + 1)) *
          (a ^ 2 + ‖x‖ ^ 2) ^ (-((d + 1) / 2)) := by ring
    _ = Real.Gamma ((d + 1) / 2) * Real.pi ^ (-((d + 1) / 2)) * a *
          (a ^ 2 + ‖x‖ ^ 2) ^ (-((d + 1) / 2)) := by rw [hpow2, mul_one]

/-- **Exponential-norm (`Poisson`) inverse Fourier transform** on `E` for complex `a` with
`0 < a.re`. -/
theorem fourierPhysInv_cexp_neg_mul_norm {a : ℂ} (ha : 0 < a.re) (x : E) :
    fourierPhysInv (fun ξ : E ↦ Complex.exp (-a * (‖ξ‖ : ℂ))) x =
      ((Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) *
          Real.pi ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ) * a *
        (a ^ 2 + (‖x‖ ^ 2 : ℂ)) ^ (-(((Module.finrank ℝ E : ℂ) + 1) / 2)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F₁ : ℂ → ℂ := fun z ↦ fourierPhysInv (fun ξ : E ↦ Complex.exp (-z * (‖ξ‖ : ℂ))) x
  let C_d : ℂ := ((Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) *
      Real.pi ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ)
  let F₂ : ℂ → ℂ := fun z ↦
    C_d * z * (z ^ 2 + (‖x‖ ^ 2 : ℂ)) ^ (-(((Module.finrank ℝ E : ℂ) + 1) / 2))
  have hF₁_diff : DifferentiableOn ℂ F₁ U := fun z₀ hz₀ ↦
    (hasDerivAt_fourierPhysInv_cexp_neg_mul (E := E) continuous_norm (fun _ ↦ norm_nonneg _)
      (fun b hb ↦ (integrable_exp_neg_mul_norm hb).congr (.of_forall fun _ ↦ by ring_nf))
      (fun b hb ↦ integrable_norm_mul_exp_neg_mul_norm hb)
      hz₀ x).differentiableAt.differentiableWithinAt
  have hF₂_diff : DifferentiableOn ℂ F₂ U := fun z hz ↦ by
    have hbase : HasDerivAt (fun w : ℂ ↦ w ^ 2 + (‖x‖ ^ 2 : ℂ)) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).add_const (‖x‖ ^ 2 : ℂ)
    have hpow := (hbase.cpow_const (c := -(((Module.finrank ℝ E : ℂ) + 1) / 2))
      (sq_add_ofReal_sq_mem_slitPlane hz ‖x‖)).differentiableAt
    exact ((differentiableAt_const C_d).mul differentiableAt_id |>.mul hpow).differentiableWithinAt
  have hreal_eq : ∀ t : ℝ, 0 < t → F₁ (t : ℂ) = F₂ (t : ℂ) := fun t ht ↦ by
    dsimp only [F₁, F₂, C_d]
    rw [fourierPhysInv_cexp_neg_mul_norm_pos ht x, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : 0 ≤ t ^ 2 + ‖x‖ ^ 2)]
    push_cast
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F₁ z = F₂ z := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun n ↦ ?_)
      · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1)
        exact (Complex.continuous_ofReal.tendsto 1).comp
          (by simpa only [add_zero] using tendsto_const_nhds.add hinv)
      · intro heq
        have hre := congrArg Complex.re heq
        simp only [seq, Complex.ofReal_re, Complex.one_re] at hre
        linarith [(by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    exact htend.frequently (.of_forall fun n ↦ hreal_eq _ (by positivity))
  exact (hF₁_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hF₂_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hfreq ha

/-- **Weighted exponential-norm inverse Fourier transform** (`‖ξ‖ exp (-a ‖ξ‖)`) for `a > 0`. -/
theorem fourierPhysInv_norm_mul_exp_neg_mul_norm {a : ℝ} (ha : 0 < a) (x : E) :
    fourierPhysInv (fun ξ : E ↦ ((‖ξ‖ * Real.exp (-a * ‖ξ‖) : ℝ) : ℂ)) x =
      ((Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) *
          Real.pi ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) *
          ((Module.finrank ℝ E : ℝ) * a ^ 2 - ‖x‖ ^ 2) *
          (a ^ 2 + ‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 3) / 2)) : ℝ) : ℂ) := by
  have hd_c := hasDerivAt_fourierPhysInv_cexp_neg_mul (E := E) (w := fun ξ ↦ ‖ξ‖)
    continuous_norm (fun _ ↦ norm_nonneg _)
    (fun b hb ↦ (integrable_exp_neg_mul_norm hb).congr (.of_forall fun _ ↦ by ring_nf))
    (fun b hb ↦ integrable_norm_mul_exp_neg_mul_norm hb) (z₀ := (a : ℂ)) ha x
  have hd_lhs : HasDerivAt
      (fun t : ℝ ↦ fourierPhysInv (fun ξ : E ↦ Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ))) x)
      (-fourierPhysInv (fun ξ : E ↦ ((‖ξ‖ * Real.exp (-a * ‖ξ‖) : ℝ) : ℂ)) x) a := by
    refine ((hd_c.comp a Complex.ofRealCLM.hasDerivAt).congr_of_eventuallyEq
      (.of_forall fun t ↦ rfl)).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    rw [fourierPhysInv_apply, fourierPhysInv_apply]
    congr 2
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let C_d : ℝ := Real.Gamma ((d + 1) / 2) * Real.pi ^ (-((d + 1) / 2))
  let phi : ℝ → ℝ := fun t ↦ C_d * t * (t ^ 2 + ‖x‖ ^ 2) ^ (-((d + 1) / 2))
  have hphi_deriv : HasDerivAt phi
      (-(C_d * (d * a ^ 2 - ‖x‖ ^ 2) * (a ^ 2 + ‖x‖ ^ 2) ^ (-((d + 3) / 2)))) a := by
    have hden : 0 < a ^ 2 + ‖x‖ ^ 2 := by positivity
    have hd_pow : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + ‖x‖ ^ 2) ^ (-((d + 1) / 2)))
        ((-((d + 1) / 2)) * (a ^ 2 + ‖x‖ ^ 2) ^ (-((d + 1) / 2) - 1) * (2 * a)) a := by
      have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ‖x‖ ^ 2) (2 * a) a := by
        simpa using (hasDerivAt_pow 2 a).add_const (‖x‖ ^ 2)
      refine (hbase.rpow_const (Or.inl hden.ne')).congr_deriv (by ring)
    have hmul := ((hasDerivAt_id a).const_mul C_d).mul hd_pow
    refine hmul.congr_deriv ?_
    have hexp : -((d + 1) / 2) - 1 = -((d + 3) / 2) := by ring
    have hsplit : (a ^ 2 + ‖x‖ ^ 2) ^ (-((d + 1) / 2)) =
        (a ^ 2 + ‖x‖ ^ 2) * (a ^ 2 + ‖x‖ ^ 2) ^ (-((d + 3) / 2)) := by
      conv_rhs => lhs; rw [← Real.rpow_one (a ^ 2 + ‖x‖ ^ 2)]
      rw [← Real.rpow_add hden]
      congr 1
      ring
    rw [hexp, hsplit]
    dsimp only [id_eq]
    ring
  have hEq :
      (fun t : ℝ ↦ fourierPhysInv (fun ξ : E ↦ Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ))) x) =ᶠ[𝓝 a]
        fun t : ℝ ↦ (phi t : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds a (half_pos ha)] with t ht
    have ht_pos : 0 < t := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith
    exact fourierPhysInv_cexp_neg_mul_norm_pos ht_pos x
  have hneg := neg_eq_iff_eq_neg.mp
    (hd_lhs.unique ((hphi_deriv.ofReal_comp).congr_of_eventuallyEq hEq))
  rw [hneg, ← Complex.ofReal_neg]
  congr 1
  dsimp only [C_d, d]; ring

end GaussianAndPoisson

end MeasureTheory

/-! ### Part 5: Regular Simplex and Isotropic Adler Lower Bound -/

section RegularSimplex

/-- For every `d ≥ 1` and `u ≥ 0`, there exists a regular `d`-simplex in
`EuclideanSpace ℝ (Fin d)` of edge length `u`. -/
theorem EuclideanSpace.exists_regularSimplex_dist_eq {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    ∃ v : Fin (d + 1) → EuclideanSpace ℝ (Fin d), ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = u := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let s : ℝ := u / Real.sqrt 2
  have hs_nn : 0 ≤ s := div_nonneg hu (Real.sqrt_nonneg 2)
  let a : ℝ := (1 + Real.sqrt ((d : ℝ) + 1)) / (d : ℝ)
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let allOnes : EuclideanSpace ℝ (Fin d) := ∑ k : Fin d, e k
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Fin.cases (a • allOnes) e
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ s • w i
  refine ⟨v, fun i j hij ↦ ?_⟩
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have he_diff (p q : Fin d) (hpq : p ≠ q) : ‖e p - e q‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    have hterm : ∀ k : Fin d, ‖(e p - e q) k‖ ^ 2 = if k = p ∨ k = q then (1 : ℝ) else 0 := by
      intro k
      simp only [e, PiLp.sub_apply, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
      by_cases hkp : k = p <;> by_cases hkq : k = q <;> simp [hkp, hkq, hpq, hpq.symm]
    simp_rw [hterm, Finset.sum_ite]
    have hcard : (Finset.univ.filter (fun k : Fin d ↦ k = p ∨ k = q)).card = 2 := by
      have hset : Finset.univ.filter (fun k : Fin d ↦ k = p ∨ k = q) = {p, q} := by ext k; simp
      rw [hset, Finset.card_pair hpq]
    simp [hcard]
  have ha_sq : (d : ℝ) * a ^ 2 - 2 * a + 1 = 2 := by
    have hrad : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
    dsimp only [a]; field_simp [hd_pos.ne']; nlinarith [hrad]
  have hw0 (p : Fin d) : ‖a • allOnes - e p‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    have hall : ∀ k : Fin d, allOnes k = 1 := fun k ↦ by simp [allOnes, e]
    have hterm : ∀ k : Fin d, ‖(a • allOnes - e p) k‖ ^ 2 =
        a ^ 2 + if k = p then (1 - 2 * a) else 0 := fun k ↦ by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hall k, mul_one,
        e, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith [ha_sq]
  have hw_dist : ‖w i - w j‖ = Real.sqrt 2 := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨p, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩
    · exact absurd rfl hij
    · exact hw0 q
    · rw [norm_sub_rev]; exact hw0 p
    · exact he_diff p q (fun h ↦ hij (congrArg Fin.succ h))
  dsimp only [v]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs_nn, hw_dist]
  exact div_mul_cancel₀ u hsqrt2

end RegularSimplex

namespace TauCeti.IsPositiveDefiniteSub

section IsotropicAdler

/-- **Adler's isotropic lower bound**: if `x ↦ (f ‖x‖ : ℂ)` is positive definite
(`IsPositiveDefiniteSub`) on `E` of finite dimension `d ≥ 1`, then `-(f 0 / d) ≤ f u` for all
`u ≥ 0`. -/
theorem neg_div_finrank_le_of_radial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : ℝ → ℝ}
    (hF : TauCeti.IsPositiveDefiniteSub (fun x : E ↦ (f ‖x‖ : ℂ)))
    (hd : 1 ≤ Module.finrank ℝ E) {u : ℝ} (hu : 0 ≤ u) :
    -(f 0 / (Module.finrank ℝ E : ℝ)) ≤ f u := by
  set d : ℕ := Module.finrank ℝ E
  obtain ⟨v₀, hv₀⟩ := EuclideanSpace.exists_regularSimplex_dist_eq hd hu
  let iso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let v : Fin (d + 1) → E := fun i ↦ iso (v₀ i)
  have hv_dist : ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = u := fun i j hij ↦ by
    dsimp only [v]
    rw [← map_sub, iso.norm_map]
    exact hv₀ i j hij
  have hre_nn : 0 ≤ (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (1 : ℂ) * conj (1 : ℂ) * (f ‖v i - v j‖ : ℂ)).re :=
    (Complex.nonneg_iff.mp (hF.sum_nonneg (fun _ : Fin (d + 1) ↦ (1 : ℂ)) v)).1
  have hcalc :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          ((1 : ℂ) * conj (1 : ℂ) * (f ‖v i - v j‖ : ℂ))).re =
        ((d : ℝ) + 1) * (f 0 + (d : ℝ) * f u) := by
    have hsimp :
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            ((1 : ℂ) * conj (1 : ℂ) * (f ‖v i - v j‖ : ℂ))).re =
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), f ‖v i - v j‖ := by
      simp only [map_one, one_mul, Complex.re_sum, Complex.ofReal_re]
    rw [hsimp]
    have hrow : ∀ i : Fin (d + 1),
        (∑ j : Fin (d + 1), f ‖v i - v j‖) = f 0 + (d : ℝ) * f u := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero]
      have hsum : (∑ j ∈ Finset.univ.erase i, f ‖v i - v j‖) = (d : ℝ) * f u := by
        calc (∑ j ∈ Finset.univ.erase i, f ‖v i - v j‖)
            = ∑ _j ∈ Finset.univ.erase i, f u :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [hv_dist i j (Finset.ne_of_mem_erase hj).symm]
          _ = (d : ℝ) * f u := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
                Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hsum]
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hcalc] at hre_nn
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlin : 0 ≤ f 0 + (d : ℝ) * f u := nonneg_of_mul_nonneg_right hre_nn hd1
  rw [neg_le_iff_add_nonneg]
  have hdiv : f u + f 0 / (d : ℝ) = (f 0 + (d : ℝ) * f u) / (d : ℝ) := by
    field_simp [hd_pos.ne']
    ring
  rw [hdiv]
  exact div_nonneg hlin hd_pos.le

/-- **Dimension-free Schoenberg nonnegativity**: if a radial profile `f : ℝ → ℝ` induces a
positive-definite function on `EuclideanSpace ℝ (Fin d)` for every `d ≥ 1`, then `0 ≤ f u`. -/
theorem nonneg_of_forall_dim_radial {f : ℝ → ℝ}
    (hF : ∀ d : ℕ, 1 ≤ d →
      TauCeti.IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin d) ↦ (f ‖x‖ : ℂ)))
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hle : ∀ d : ℕ, 1 ≤ d → -(f 0 / (d : ℝ)) ≤ f u := fun d hd ↦ by
    simpa [finrank_euclideanSpace_fin] using (hF d hd).neg_div_finrank_le_of_radial
      (by simpa [finrank_euclideanSpace_fin] using hd) hu
  have htend : Tendsto (fun d : ℕ ↦ -(f 0 / (d : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun d : ℕ ↦ f 0 / (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [neg_zero] using h0.neg
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, hle⟩)

end IsotropicAdler

end TauCeti.IsPositiveDefiniteSub

/-! ### Part 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace MeasureTheory

/-- **1D Poisson inverse Fourier witness**. -/
theorem fourierPhysInv_poisson_finOne {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 1)) :
    fourierPhysInv (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ Complex.exp (-(a : ℂ) * (‖ξ‖ : ℂ))) x =
      ((a / (Real.pi * (a ^ 2 + ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  rw [fourierPhysInv_cexp_neg_mul_norm (a := (a : ℂ)) ha x, finrank_euclideanSpace_fin]
  have hden : 0 ≤ a ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [show (((1 : ℕ) : ℝ) + 1) / 2 = 1 by norm_num,
    show -((((1 : ℕ) : ℂ) + 1) / 2) = ((-1 : ℝ) : ℂ) by norm_num,
    Real.Gamma_one, Real.rpow_neg_one, one_mul,
    show (a ^ 2 + (‖x‖ ^ 2 : ℂ)) = ((a ^ 2 + ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hden, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_neg_one]
  field_simp [Real.pi_ne_zero]

/-- **3D Poisson inverse Fourier witness**. -/
theorem fourierPhysInv_poisson_finThree {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    fourierPhysInv (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (-(a : ℂ) * (‖ξ‖ : ℂ))) x =
      ((a / (Real.pi ^ 2 * (a ^ 2 + ‖x‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
  rw [fourierPhysInv_cexp_neg_mul_norm (a := (a : ℂ)) ha x, finrank_euclideanSpace_fin]
  have hden : 0 ≤ a ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num,
    show -((((3 : ℕ) : ℂ) + 1) / 2) = ((-2 : ℝ) : ℂ) by norm_num,
    show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one zero_lt_one.ne',
    Real.Gamma_one, mul_one, ← Real.rpow_ofNat Real.pi 2, Real.rpow_neg Real.pi_pos.le,
    show (a ^ 2 + (‖x‖ ^ 2 : ℂ)) = ((a ^ 2 + ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hden, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  norm_num
  field_simp [Real.pi_ne_zero]

/-- **Gaussian strict positive definiteness witness** for `c > 0`. -/
theorem isStrictlyPositiveDefiniteSub_exp_neg_mul_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : 0 < c) :
    TauCeti.IsStrictlyPositiveDefiniteSub (fun x : E ↦ Complex.exp (-(c : ℂ) * (‖x‖ ^ 2 : ℂ))) := by
  let a : ℝ := (4 * c)⁻¹
  have ha : 0 < a := by positivity
  let C : ℝ := (4 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  let g : E → ℝ := fun ξ ↦ C⁻¹ * Real.exp (-a * ‖ξ‖ ^ 2)
  have hg_cont : Continuous g := continuous_const.mul (by fun_prop)
  have hstrict := isStrictlyPositiveDefiniteSub_fourierPhysInv_of_nonneg (E := E) (g := g)
    (fun ξ ↦ mul_nonneg (inv_nonneg.mpr hC.le) (Real.exp_pos _).le)
    ((integrable_exp_neg_mul_norm_sq (E := E) ha).const_mul C⁻¹) hg_cont
    ⟨0, by dsimp [g]; positivity⟩
  have heq : (fun x : E ↦ fourierPhysInv (fun ξ : E ↦ (g ξ : ℂ)) x) =
      fun x : E ↦ Complex.exp (-(c : ℂ) * (‖x‖ ^ 2 : ℂ)) := by
    ext x
    have hsmul : (fun ξ : E ↦ (g ξ : ℂ)) =
        (C⁻¹ : ℂ) • fun ξ : E ↦ Complex.exp (-(a : ℂ) * (‖ξ‖ ^ 2 : ℂ)) := by
      ext ξ
      simp only [g, Complex.ofReal_mul, Complex.ofReal_exp, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring_nf
    rw [hsmul, fourierPhysInv_smul, fourierPhysInv_cexp_neg_mul_norm_sq (a := (a : ℂ)) ha x]
    have hpow_eq : ((4 * Real.pi : ℂ) * (a : ℂ)) ^ (-(Module.finrank ℝ E : ℂ) / 2) = (C : ℂ) := by
      dsimp only [C]
      rw [show (-(Module.finrank ℝ E : ℂ) / 2 : ℂ) = ((-(Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by
          push_cast; ring,
        show (4 * Real.pi : ℂ) * (a : ℂ) = ((4 * Real.pi * a : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : 0 ≤ 4 * Real.pi * a)]
    rw [hpow_eq, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hC.ne'), one_mul]
    congr 1
    dsimp only [a]
    push_cast
    field_simp [hc.ne']
  exact heq ▸ hstrict

/-- On `ℝ`, `x ↦ (Real.cos x : ℂ)` is positive definite (`IsPositiveDefiniteSub`). -/
theorem isPositiveDefiniteSub_cos :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (Real.cos x : ℂ)) := by
  have hpos : TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) := by
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro n c v
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n,
            c i * conj (c j) * Complex.exp (Complex.I * ((v i - v j : ℝ) : ℂ))) =
          ((‖∑ i : Fin n, c i * Complex.exp (Complex.I * (v i : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      set z : ℂ := ∑ i : Fin n, c i * Complex.exp (Complex.I * (v i : ℂ))
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      dsimp only [z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj : conj (Complex.exp (Complex.I * (v j : ℂ))) =
          Complex.exp (-Complex.I * (v j : ℂ)) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [map_mul, hconj, Complex.ofReal_sub, mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      ring
    rw [hsum]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  have hadd := (hpos.add hpos.comp_neg).real_smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) •
      (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)))) =
      fun x : ℝ ↦ (Real.cos x : ℂ) := by
    ext x
    rw [Complex.ofReal_cos, Complex.cos, Complex.real_smul]
    push_cast
    ring_nf
  exact heq ▸ hadd

/-- On `EuclideanSpace ℝ (Fin 1)`, `x ↦ (Real.cos ‖x‖ : ℂ)` is positive definite and saturates
Adler's bound `-(cos 0 / 1) = -1 = cos π`. -/
theorem isPositiveDefiniteSub_cos_norm_finOne :
    TauCeti.IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.cos ‖x‖ : ℂ)) := by
  let φ : EuclideanSpace ℝ (Fin 1) →+ ℝ :=
    { toFun := fun x ↦ x 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcomp := isPositiveDefiniteSub_cos.comp_addMonoidHom φ
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.cos (φ x) : ℂ)) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.cos ‖x‖ : ℂ) := by
    ext x
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Finset.univ_unique, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, Real.cos_abs]; rfl
  exact heq ▸ hcomp

/-- Sharpness witness: on `EuclideanSpace ℝ (Fin 2)`, `x ↦ (Real.cos ‖x‖ : ℂ)` fails
`IsPositiveDefiniteSub` because `-(cos 0 / 2) = -1 / 2 > -1 = cos π`. -/
theorem not_isPositiveDefiniteSub_cos_norm_finTwo :
    ¬ TauCeti.IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.cos ‖x‖ : ℂ)) := by
  intro hpd
  have hle := hpd.neg_div_finrank_le_of_radial (by simp) Real.pi_pos.le
  rw [finrank_euclideanSpace_fin] at hle
  norm_num [Real.cos_zero, Real.cos_pi] at hle

end MeasureTheory
end Witnesses
end
