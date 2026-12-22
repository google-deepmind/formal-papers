module

public import PaperLib.Analysis.PDE.PeriodicGrating.RayleighExpansion

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exterior Rayleigh Expansions: Rellich Slice Identity and Exterior Green Identity

Rellich horizontal flux identity and second-order exterior distributional Green identity for the
upward-propagating Rayleigh expansion `PeriodicGrating.rayleighExpansion` of the two-dimensional
Helmholtz equation:

1. **Rellich horizontal slice identity**
   (`PeriodicGrating.integral_rayleighExpansion_rellich_slice_eq_zero`): whenever all strictly
   propagating diffraction modes (`|α_n| < κ`) vanish, the horizontal Rellich flux integral
   `∫_0^Λ (|∂_y u(x, y)|² - |∂_x u(x, y)|² + κ² |u(x, y)|²) dx` vanishes identically at every
   height `y > h` (including grazing modes `|α_n| = κ`).
2. **Quasi-periodic slice Fourier traces and exterior distributional Green identity**
   (`PeriodicGrating.sliceFourierCoeff`, `PeriodicGrating.sliceFourierAt`,
   `PeriodicGrating.integral_rayleighExpansion_mul_laplacian_add_sq`): Sobolev `H^{1/2}` trace
   extraction for `C^2` `α`-quasi-periodic test functions and the exact second-order exterior
   Green identity pairing `rayleighExpansion Λ α κ h u` against `(Δ + κ²) φ` on `(0, Λ) × (h, R)`.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PeriodicGrating.integral_rayleighExpansion_rellich_slice_eq_zero`: vanishing of the horizontal
  Rellich slice integral when all strictly propagating modes vanish.
- `PeriodicGrating.sliceFourierCoeff`, `PeriodicGrating.sliceFourierCoeff_def`,
  `PeriodicGrating.sliceFourierCoeff_apply`, `PeriodicGrating.sliceFourierAt`,
  `PeriodicGrating.coeff_sliceFourierAt`: slice Fourier coefficients and `H^{1/2}` trace
  construction for `C^2` `α`-quasi-periodic functions.
- `PeriodicGrating.integral_rayleighExpansion_mul_laplacian_add_sq`: second-order exterior Green
  identity pairing `rayleighExpansion Λ α κ h u` against `(Δ + κ²) φ`.

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Complex Filter MeasureTheory
open scoped ContDiff ENNReal Topology

private lemma continuous_planarRealVecMk_slice (y : ℝ) :
    Continuous (fun x : ℝ ↦ Elasticity.planarRealVecMk x y) := by
  refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop

private lemma continuous_planarRealVecMk_prod :
    Continuous (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) := by
  refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop

private lemma star_exp_I_mul_real (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

/-! ### 1. Rellich Horizontal Slice Identity -/

/-- Vanishing of the horizontal Rellich flux integral for non-propagating Rayleigh expansions:
if `κ ≥ 0`, `y > h`, and all strictly propagating diffraction modes (`|α_n| < κ`) vanish, then
`∫_0^Λ (|∂_y u(x, y)|² - |∂_x u(x, y)|² + κ² |u(x, y)|²) dx = 0`. Grazing modes `|α_n| = κ`
are permitted since `β_n = 0` and `κ² - α_n² = 0` on those modes. -/
theorem integral_rayleighExpansion_rellich_slice_eq_zero {Λ α κ h y : ℝ} (hΛ : 0 < Λ)
    (hκ : 0 ≤ κ) (hy : h < y) (u : TauCeti.CircleSobolev (1 / 2) ℂ)
    (hprop : ∀ n : ℤ, |quasiFreq Λ α n| < κ → u.coeff n = 0) :
    (∫ x in (0 : ℝ)..Λ,
      (‖Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
          (Elasticity.planarRealVecMk x y)‖ ^ 2 -
        ‖Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
          (Elasticity.planarRealVecMk x y)‖ ^ 2 +
        κ ^ 2 * ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2)) = 0 := by
  have hmap := continuous_planarRealVecMk_slice y
  have hcont0 : Continuous (fun x : ℝ ↦
      ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2) :=
    (((rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u).continuousOn.comp_continuous
      hmap fun _ ↦ by simp [hy]).norm).pow 2
  have hcontx : Continuous (fun x : ℝ ↦
      ‖Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) :=
    (((continuousOn_planarPartial_rayleighExpansion (α := α) (κ := κ) (h := h)
      hΛ u 0).comp_continuous hmap fun _ ↦ by simp [hy]).norm).pow 2
  have hconty : Continuous (fun x : ℝ ↦
      ‖Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) :=
    (((continuousOn_planarPartial_rayleighExpansion (α := α) (κ := κ) (h := h)
      hΛ u 1).comp_continuous hmap fun _ ↦ by simp [hy]).norm).pow 2
  have hi0 : IntervalIntegrable (fun x ↦
      ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2) volume 0 Λ :=
    hcont0.intervalIntegrable 0 Λ
  have hix : IntervalIntegrable (fun x ↦
      ‖Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) volume 0 Λ :=
    hcontx.intervalIntegrable 0 Λ
  have hiy : IntervalIntegrable (fun x ↦
      ‖Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) volume 0 Λ :=
    hconty.intervalIntegrable 0 Λ
  have hi1 : IntervalIntegrable (fun x ↦
      ‖Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2 -
      ‖Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) volume 0 Λ :=
    hiy.sub hix
  have hi2 : IntervalIntegrable (fun x ↦
      κ ^ 2 * ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2) volume 0 Λ :=
    hi0.const_mul (κ ^ 2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_sub hiy hix,
    intervalIntegral.integral_const_mul,
    integral_norm_sq_planarPartial_one_rayleighExpansion_slice hΛ hy u,
    integral_norm_sq_planarPartial_zero_rayleighExpansion_slice hΛ hy u,
    integral_norm_sq_rayleighExpansion_slice hΛ hy u]
  have hsy := summable_norm_sq_planarPartial_one_rayleighExpansion_slice (α := α) (κ := κ)
    (h := h) hΛ hy u
  have hsx := summable_norm_sq_planarPartial_zero_rayleighExpansion_slice (α := α) (κ := κ)
    (h := h) hΛ hy u
  have hs0 := summable_norm_sq_rayleighExpansion_slice (α := α) (κ := κ) (h := h) hΛ hy u
  have hcomb :
      Λ * ∑' n : ℤ,
          ‖u.coeff n * (Complex.I * rayleighBeta Λ α κ n) *
            Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 -
        Λ * ∑' n : ℤ,
          ‖u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ)) *
            Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 +
        κ ^ 2 * (Λ * ∑' n : ℤ,
          ‖u.coeff n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2) =
      Λ * ∑' n : ℤ,
        (‖u.coeff n * (Complex.I * rayleighBeta Λ α κ n) *
            Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 -
          ‖u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ)) *
            Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 +
          κ ^ 2 *
            ‖u.coeff n *
              Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2) := by
    rw [(hsy.sub hsx).tsum_add (hs0.mul_left (κ ^ 2)), hsy.tsum_sub hsx, tsum_mul_left]
    ring
  rw [hcomb]
  have hzero : ∀ n : ℤ,
      ‖u.coeff n * (Complex.I * rayleighBeta Λ α κ n) *
          Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 -
        ‖u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ)) *
          Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 +
        κ ^ 2 *
          ‖u.coeff n *
            Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 = 0 := by
    intro n
    by_cases hlt : |quasiFreq Λ α n| < κ
    · simp [hprop n hlt]
    · have hge : |κ| ≤ |quasiFreq Λ α n| := by rw [abs_of_nonneg hκ]; exact not_lt.mp hlt
      have hsq := norm_sq_rayleighBeta_of_abs_le hge
      have h1 : ‖u.coeff n * (Complex.I * rayleighBeta Λ α κ n) *
          Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 =
          ‖rayleighBeta Λ α κ n‖ ^ 2 *
            ‖u.coeff n *
              Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_mul]; ring
      have h2 : ‖u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ)) *
          Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 =
          quasiFreq Λ α n ^ 2 *
            ‖u.coeff n *
              Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, mul_pow, mul_pow, sq_abs]
        ring
      rw [h1, h2, hsq]
      ring
  simp_rw [hzero, tsum_zero, mul_zero]

/-! ### 2. Quasi-Periodic Slice Traces and Exterior Distributional Green Identity -/

/-- Horizontal slice Fourier coefficient of a planar function `φ` at height `y`:
`(1 / Λ) ∫_0^Λ φ(x, y) exp(-i α_n x) dx`. -/
def sliceFourierCoeff (Λ α y : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) : ℂ :=
  (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
    φ (Elasticity.planarRealVecMk x y) *
      Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))

/-- Unapplied definitional equality for `sliceFourierCoeff`. -/
theorem sliceFourierCoeff_def (Λ α y : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    sliceFourierCoeff Λ α y φ = fun n : ℤ ↦
      (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
        φ (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =]
theorem sliceFourierCoeff_apply (Λ α y : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) :
    sliceFourierCoeff Λ α y φ n =
      (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
        φ (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := by rfl

private lemma hasDerivAt_planarRealVecMk_fst (y x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Elasticity.planarRealVecMk t y) (Elasticity.planarBasis 0) x := by
  have hlin : (fun t : ℝ ↦ Elasticity.planarRealVecMk t y) =
      fun t : ℝ ↦ t • Elasticity.planarBasis 0 + Elasticity.planarRealVecMk 0 y := by
    ext t i
    fin_cases i <;> simp [Elasticity.planarBasis_apply]
  rw [hlin]
  simpa using ((hasDerivAt_id x).smul_const (Elasticity.planarBasis 0)).add_const
    (Elasticity.planarRealVecMk 0 y)

private lemma hasDerivAt_planarRealVecMk_snd (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Elasticity.planarRealVecMk x t) (Elasticity.planarBasis 1) y := by
  have hlin : (fun t : ℝ ↦ Elasticity.planarRealVecMk x t) =
      fun t : ℝ ↦ t • Elasticity.planarBasis 1 + Elasticity.planarRealVecMk x 0 := by
    ext t i
    fin_cases i <;> simp [Elasticity.planarBasis_apply]
  rw [hlin]
  simpa using ((hasDerivAt_id y).smul_const (Elasticity.planarBasis 1)).add_const
    (Elasticity.planarRealVecMk x 0)

private lemma hasDerivAt_slice_x {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (Elasticity.planarRealVecMk x y)) :
    HasDerivAt (fun t : ℝ ↦ f (Elasticity.planarRealVecMk t y))
      (Elasticity.planarPartial 0 f (Elasticity.planarRealVecMk x y)) x := by
  rw [Elasticity.planarPartial_def]
  exact hf.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_planarRealVecMk_fst y x)

private lemma hasDerivAt_slice_y {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (Elasticity.planarRealVecMk x y)) :
    HasDerivAt (fun t : ℝ ↦ f (Elasticity.planarRealVecMk x t))
      (Elasticity.planarPartial 1 f (Elasticity.planarRealVecMk x y)) y := by
  rw [Elasticity.planarPartial_def]
  exact hf.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_planarRealVecMk_snd x y)

private lemma contDiff_planarPartial {f : EuclideanSpace ℝ (Fin 2) → ℂ} {k : ℕ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (j : Fin 2) :
    ContDiff ℝ (k : ℕ) (Elasticity.planarPartial j f) := by
  have hfd : ContDiff ℝ (k : ℕ) (fderiv ℝ f) :=
    hf.fderiv_right (m := (k : ℕ∞ω)) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.comp hfd

private lemma quasiPeriodic_planarPartial {Λ α : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      f (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * f p) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j f (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * Elasticity.planarPartial j f p := by
  let a : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk Λ 0
  have hshift : (fun q : EuclideanSpace ℝ (Fin 2) ↦ f (q + a)) =
      fun q ↦ Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * f q := by
    ext q
    have hqa : q + a = Elasticity.planarRealVecMk (q 0 + Λ) (q 1) := by
      ext i; fin_cases i <;> simp [a]
    rw [hqa, hqp q]
  have h1 : fderiv ℝ (fun q ↦ f (q + a)) p = fderiv ℝ f (p + a) :=
    fderiv_comp_add_right a
  have h2 : Elasticity.planarPartial j (fun q ↦ f (q + a)) p =
      Elasticity.planarPartial j f (p + a) := by
    rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def, h1]
  have hpa : p + a = Elasticity.planarRealVecMk (p 0 + Λ) (p 1) := by
    ext i; fin_cases i <;> simp [a]
  rw [← hpa, ← h2, hshift, Elasticity.planarPartial_const_mul]

private lemma exp_neg_I_mul_quasiFreq_period {Λ α : ℝ} (hΛ : Λ ≠ 0) (n : ℤ) :
    Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (Λ : ℂ)) =
      Complex.exp (-Complex.I * ((α * Λ : ℝ) : ℂ)) := by
  have hp := congr_arg (fun r : ℝ ↦ (r : ℂ)) (quasiFreq_period hΛ α n)
  have harg : -Complex.I * (quasiFreq Λ α n : ℂ) * (Λ : ℂ) =
      -Complex.I * ((α * Λ : ℝ) : ℂ) + ((-n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast at hp ⊢
    linear_combination -Complex.I * hp
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sliceFourierCoeff_planarPartial_zero {Λ α y : ℝ} (hΛ : Λ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      f (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * f p) (n : ℤ) :
    sliceFourierCoeff Λ α y (Elasticity.planarPartial 0 f) n =
      Complex.I * (quasiFreq Λ α n : ℂ) * sliceFourierCoeff Λ α y f n := by
  rw [sliceFourierCoeff_apply, sliceFourierCoeff_apply]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Λ,
      HasDerivAt (fun t : ℝ ↦
        f (Elasticity.planarRealVecMk t y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (t : ℂ)))
        (Elasticity.planarPartial 0 f (Elasticity.planarRealVecMk x y) *
            Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) +
          f (Elasticity.planarRealVecMk x y) *
            (-Complex.I * (quasiFreq Λ α n : ℂ) *
              Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)))) x := by
    intro x _
    have h1 := hasDerivAt_slice_x (x := x) (y := y) (hf.differentiable_one _)
    have h2 : HasDerivAt (fun t : ℝ ↦
        Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (t : ℂ)))
        (-Complex.I * (quasiFreq Λ α n : ℂ) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (quasiFreq Λ α n : ℂ) * (t : ℂ))
          (-Complex.I * (quasiFreq Λ α n : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          (-Complex.I * (quasiFreq Λ α n : ℂ))
      refine hlin.cexp.congr_deriv ?_
      ring
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hmap := continuous_planarRealVecMk_slice y
  have hcont_dx : Continuous (fun x : ℝ ↦
      Elasticity.planarPartial 0 f (Elasticity.planarRealVecMk x y) *
        Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) :=
    ((contDiff_planarPartial (k := 0) hf 0).continuous.comp hmap).mul (by fun_prop)
  have hcont_f : Continuous (fun x : ℝ ↦
      f (Elasticity.planarRealVecMk x y) *
        (-Complex.I * (quasiFreq Λ α n : ℂ) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)))) :=
    (hf.continuous.comp hmap).mul (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_dx.add hcont_f).intervalIntegrable 0 Λ)
  have hbdry :
      f (Elasticity.planarRealVecMk Λ y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (Λ : ℂ)) -
        f (Elasticity.planarRealVecMk 0 y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * ((0 : ℝ) : ℂ)) = 0 := by
    have h0 : Elasticity.planarRealVecMk Λ y =
        Elasticity.planarRealVecMk ((Elasticity.planarRealVecMk 0 y) 0 + Λ)
          ((Elasticity.planarRealVecMk 0 y) 1) := by simp
    rw [h0, hqp (Elasticity.planarRealVecMk 0 y), exp_neg_I_mul_quasiFreq_period hΛ n]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hcancel : Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((α * Λ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination f (Elasticity.planarRealVecMk 0 y) * hcancel
  rw [hbdry, intervalIntegral.integral_add (hcont_dx.intervalIntegrable 0 Λ)
    (hcont_f.intervalIntegrable 0 Λ)] at hftc
  have hfactor : (∫ x in (0 : ℝ)..Λ,
      f (Elasticity.planarRealVecMk x y) *
        (-Complex.I * (quasiFreq Λ α n : ℂ) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)))) =
      (-Complex.I * (quasiFreq Λ α n : ℂ)) * ∫ x in (0 : ℝ)..Λ,
        f (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  rw [hfactor] at hftc
  have hint_eq : (∫ x in (0 : ℝ)..Λ,
      Elasticity.planarPartial 0 f (Elasticity.planarRealVecMk x y) *
        Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) =
      (Complex.I * (quasiFreq Λ α n : ℂ)) * ∫ x in (0 : ℝ)..Λ,
        f (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := by
    linear_combination hftc
  rw [hint_eq]
  ring

private lemma norm_sliceFourierCoeff_le {Λ α y : ℝ} (hΛ : 0 < Λ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {M : ℝ}
    (hbound : ∀ x ∈ Set.uIcc 0 Λ, ‖f (Elasticity.planarRealVecMk x y)‖ ≤ M) (n : ℤ) :
    ‖sliceFourierCoeff Λ α y f n‖ ≤ M := by
  rw [sliceFourierCoeff_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hΛ.le]
  have hint : ‖∫ x in (0 : ℝ)..Λ,
      f (Elasticity.planarRealVecMk x y) *
        Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))‖ ≤ M * |Λ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [norm_mul]
    have hosc : ‖Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))‖ = 1 := by
      have harg : -Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ) =
          ((-(quasiFreq Λ α n * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hosc, mul_one]
    exact hbound x (Set.uIoc_subset_uIcc hx)
  rw [sub_zero, abs_of_pos hΛ] at hint
  calc Λ⁻¹ * ‖∫ x in (0 : ℝ)..Λ,
        f (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))‖
      ≤ Λ⁻¹ * (M * Λ) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hΛ.le)
    _ = M := by field_simp [hΛ.ne']

private lemma quasiFreq_lower_bound_of_large {Λ α : ℝ} (hΛ : 0 < Λ) {n : ℤ}
    (hn : |α| / (Real.pi / Λ) + 1 < |(n : ℝ)|) :
    (Real.pi / Λ / 2) * (1 + |(n : ℝ)|) ≤ |quasiFreq Λ α n| := by
  let c : ℝ := Real.pi / Λ
  have hc : 0 < c := by positivity
  have hfreq : 2 * c * |(n : ℝ)| - |α| ≤ |quasiFreq Λ α n| := by
    have h1 : |2 * Real.pi / Λ * (n : ℝ)| - |α| ≤ |α + 2 * Real.pi / Λ * (n : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (2 * Real.pi / Λ * (n : ℝ)) (-α)
      simpa [sub_neg_eq_add, add_comm] using this
    have h2 : |2 * Real.pi / Λ * (n : ℝ)| = 2 * c * |(n : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / Λ)]
      dsimp only [c]; ring
    rw [quasiFreq_apply]; linarith
  have hα_le : |α| ≤ c * |(n : ℝ)| := by
    have h1 : |α| / c < |(n : ℝ)| := by change |α| / (Real.pi / Λ) < |(n : ℝ)|; linarith
    exact ((div_lt_iff₀ hc).mp h1).le.trans_eq (mul_comm _ _)
  have h1_le : 1 ≤ |(n : ℝ)| := by
    have hnonneg : 0 ≤ |α| / (Real.pi / Λ) := div_nonneg (abs_nonneg α) hc.le
    linarith
  change (c / 2) * (1 + |(n : ℝ)|) ≤ |quasiFreq Λ α n|
  nlinarith

private lemma exists_slice_weight_neg_bound {Λ α y₁ y₂ M : ℝ} (hΛ : 0 < Λ) (hM : 0 ≤ M)
    (k : ℕ) (a : ℝ → ℤ → ℂ)
    (h0 : ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ, ‖a y n‖ ≤ M)
    (hk : ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ, |quasiFreq Λ α n| ^ k * ‖a y n‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ,
      ‖a y n‖ ≤ C * TauCeti.CircleSobolev.weight (-(k : ℝ)) n := by
  let c : ℝ := Real.pi / Λ
  have hc : 0 < c := by positivity
  let N : ℝ := |α| / c + 1
  let C : ℝ := M * max ((1 + N) ^ k) ((2 / c) ^ k)
  refine ⟨C, by positivity, fun y hy n ↦ ?_⟩
  rw [TauCeti.CircleSobolev.weight_def, Real.rpow_neg (by positivity), Real.rpow_natCast,
    le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (1 + |(n : ℝ)|) ^ k)]
  by_cases hn : |(n : ℝ)| ≤ N
  · calc ‖a y n‖ * (1 + |(n : ℝ)|) ^ k
        ≤ M * (1 + N) ^ k :=
          mul_le_mul (h0 y hy n) (pow_le_pow_left₀ (by positivity) (by linarith) k)
            (by positivity) hM
      _ ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hM
  · have hlow := quasiFreq_lower_bound_of_large (α := α) hΛ (not_le.mp hn)
    have hpow : (c / 2) ^ k * (1 + |(n : ℝ)|) ^ k ≤ |quasiFreq Λ α n| ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlow k
    have hck_pos : 0 < (c / 2) ^ k := by positivity
    have hmul : (c / 2) ^ k * ((1 + |(n : ℝ)|) ^ k * ‖a y n‖) ≤ M := by
      have h1 := mul_le_mul_of_nonneg_right hpow (norm_nonneg (a y n))
      have h2 := hk y hy n
      linarith
    have hkey : (1 + |(n : ℝ)|) ^ k * ‖a y n‖ ≤ M * (2 / c) ^ k := by
      calc (1 + |(n : ℝ)|) ^ k * ‖a y n‖
          = (2 / c) ^ k * ((c / 2) ^ k * ((1 + |(n : ℝ)|) ^ k * ‖a y n‖)) := by
              rw [← mul_assoc, ← mul_pow]; field_simp [hc.ne']; simp
        _ ≤ (2 / c) ^ k * M := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = M * (2 / c) ^ k := by ring
    calc ‖a y n‖ * (1 + |(n : ℝ)|) ^ k
        = (1 + |(n : ℝ)|) ^ k * ‖a y n‖ := by ring
      _ ≤ M * (2 / c) ^ k := hkey
      _ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) hM

private lemma exists_sliceFourierCoeff_quadratic_bound {Λ α y₁ y₂ : ℝ} (hΛ : 0 < Λ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ,
      ‖sliceFourierCoeff Λ α y φ n‖ ≤ C * TauCeti.CircleSobolev.weight (-2) n := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) '' (Set.uIcc 0 Λ ×ˢ Set.uIcc y₁ y₂)
  have hK_cpt : IsCompact K :=
    (isCompact_uIcc.prod isCompact_uIcc).image continuous_planarRealVecMk_prod
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdx_cd1 : ContDiff ℝ 1 (Elasticity.planarPartial 0 φ) :=
    contDiff_planarPartial (k := 1) hφ 0
  have hdxx_cont : Continuous (Elasticity.planarPartial 0 (Elasticity.planarPartial 0 φ)) :=
    (contDiff_planarPartial (k := 0) hdx_cd1 0).continuous
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK_cpt.exists_bound_of_continuousOn hdxx_cont.continuousOn
  let M : ℝ := max (max M₀ M₂) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have h0 : ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ, ‖sliceFourierCoeff Λ α y φ n‖ ≤ M := fun y hy n ↦
    norm_sliceFourierCoeff_le hΛ (fun x hx ↦
      (hM₀ _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))) n
  have hk : ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ,
      |quasiFreq Λ α n| ^ 2 * ‖sliceFourierCoeff Λ α y φ n‖ ≤ M := by
    intro y hy n
    have hibp2 : sliceFourierCoeff Λ α y
        (Elasticity.planarPartial 0 (Elasticity.planarPartial 0 φ)) n =
        -(quasiFreq Λ α n : ℂ) ^ 2 * sliceFourierCoeff Λ α y φ n := by
      rw [sliceFourierCoeff_planarPartial_zero hΛ.ne' hdx_cd1
          (quasiPeriodic_planarPartial hqp 0) n,
        sliceFourierCoeff_planarPartial_zero hΛ.ne' hφ_cd1 hqp n, ← mul_assoc]
      congr 1
      calc (Complex.I * (quasiFreq Λ α n : ℂ)) * (Complex.I * (quasiFreq Λ α n : ℂ))
          = Complex.I ^ 2 * (quasiFreq Λ α n : ℂ) ^ 2 := by ring
        _ = -(quasiFreq Λ α n : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    have h2' := norm_sliceFourierCoeff_le (α := α) (y := y) (M := M)
      (f := Elasticity.planarPartial 0 (Elasticity.planarPartial 0 φ)) hΛ (fun x hx ↦
        (hM₂ _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))) n
    rw [hibp2, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h2'
    exact h2'
  simpa using exists_slice_weight_neg_bound hΛ hM0 2 (fun y n ↦ sliceFourierCoeff Λ α y φ n) h0 hk

private lemma exists_sliceFourierCoeff_partial_one_linear_bound {Λ α y₁ y₂ : ℝ} (hΛ : 0 < Λ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ,
      ‖sliceFourierCoeff Λ α y (Elasticity.planarPartial 1 φ) n‖ ≤
        C * TauCeti.CircleSobolev.weight (-1) n := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) '' (Set.uIcc 0 Λ ×ˢ Set.uIcc y₁ y₂)
  have hK_cpt : IsCompact K :=
    (isCompact_uIcc.prod isCompact_uIcc).image continuous_planarRealVecMk_prod
  have hφy_cd1 : ContDiff ℝ 1 (Elasticity.planarPartial 1 φ) :=
    contDiff_planarPartial (k := 1) hφ 1
  have hφyx_cont : Continuous (Elasticity.planarPartial 0 (Elasticity.planarPartial 1 φ)) :=
    (contDiff_planarPartial (k := 0) hφy_cd1 0).continuous
  obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn hφy_cd1.continuous.continuousOn
  obtain ⟨M₁x, hM₁x⟩ := hK_cpt.exists_bound_of_continuousOn hφyx_cont.continuousOn
  let M : ℝ := max (max M₁ M₁x) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have h0 : ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ,
      ‖sliceFourierCoeff Λ α y (Elasticity.planarPartial 1 φ) n‖ ≤ M := fun y hy n ↦
    norm_sliceFourierCoeff_le hΛ (fun x hx ↦
      (hM₁ _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))) n
  have hk : ∀ y ∈ Set.uIcc y₁ y₂, ∀ n : ℤ,
      |quasiFreq Λ α n| ^ 1 *
        ‖sliceFourierCoeff Λ α y (Elasticity.planarPartial 1 φ) n‖ ≤ M := by
    intro y hy n
    have hibp1 := sliceFourierCoeff_planarPartial_zero (y := y) hΛ.ne' hφy_cd1
      (quasiPeriodic_planarPartial hqp 1) n
    have h1' := norm_sliceFourierCoeff_le (α := α) (y := y) (M := M)
      (f := Elasticity.planarPartial 0 (Elasticity.planarPartial 1 φ)) hΛ (fun x hx ↦
        (hM₁x _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))) n
    rw [hibp1, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1'
    simpa only [pow_one] using h1'
  simpa using exists_slice_weight_neg_bound hΛ hM0 1
    (fun y n ↦ sliceFourierCoeff Λ α y (Elasticity.planarPartial 1 φ) n) h0 hk

/-- Sobolev `H^{1/2}` horizontal slice trace of a `C^2` `α`-quasi-periodic function `φ` at height
`y`: its `n`-th Fourier coefficient is `sliceFourierCoeff Λ α y φ n`. -/
def sliceFourierAt {Λ α y : ℝ} (hΛ : 0 < Λ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) :
    TauCeti.CircleSobolev (1 / 2) ℂ where
  coeff := sliceFourierCoeff Λ α y φ
  memℓp_weight_smul_coeff := by
    rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
    obtain ⟨C, hC0, hC⟩ := exists_sliceFourierCoeff_quadratic_bound (y₁ := y) (y₂ := y) hΛ hφ hqp
    have hy : y ∈ Set.uIcc y y := Set.left_mem_uIcc
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((TauCeti.CircleSobolev.summable_weight_iff (r := -3).mpr (by norm_num)).mul_left (C ^ 2))
    have h1 : TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * ‖sliceFourierCoeff Λ α y φ n‖ ≤
        C * TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n := by
      calc TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * ‖sliceFourierCoeff Λ α y φ n‖
          ≤ TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n *
              (C * TauCeti.CircleSobolev.weight (-2) n) :=
            mul_le_mul_of_nonneg_left (hC y hy n) (TauCeti.CircleSobolev.weight_nonneg _ _)
        _ = C * (TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n *
              TauCeti.CircleSobolev.weight (-2) n) := by ring
        _ = C * TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n := by
            rw [← TauCeti.CircleSobolev.weight_add]; norm_num
    calc (TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * ‖sliceFourierCoeff Λ α y φ n‖) ^ 2
        ≤ (C * TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n) ^ 2 :=
          pow_le_pow_left₀
            (by positivity [TauCeti.CircleSobolev.weight_nonneg (1 / 2 : ℝ) n]) h1 2
      _ = C ^ 2 * (TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n *
            TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n) := by ring
      _ = C ^ 2 * TauCeti.CircleSobolev.weight (-3) n := by
          rw [← TauCeti.CircleSobolev.weight_add]; norm_num

@[simp, grind =]
theorem coeff_sliceFourierAt {Λ α y : ℝ} (hΛ : 0 < Λ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) (n : ℤ) :
    (sliceFourierAt (Λ := Λ) (α := α) (y := y) hΛ hφ hqp).coeff n =
      sliceFourierCoeff Λ α y φ n := by rfl

private lemma partial_one_eq_zero_of_eq_zero_ge {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {R : ℝ}
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), R ≤ p 1 → φ p = 0)
    (hφ : ContDiff ℝ 1 φ) (x : ℝ) :
    Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x R) = 0 := by
  have hd := hasDerivAt_slice_y (x := x) (y := R) (hφ.differentiable_one _)
  have hev : (fun t : ℝ ↦ φ (Elasticity.planarRealVecMk x t)) =ᶠ[𝓝[>] R] fun _ ↦ (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hsupp _ (by simpa using le_of_lt ht)
  have hd0 : HasDerivWithinAt (fun t : ℝ ↦ φ (Elasticity.planarRealVecMk x t)) 0 (Set.Ioi R) R :=
    (hasDerivWithinAt_const R (Set.Ioi R) (0 : ℂ)).congr_of_eventuallyEq hev (hsupp _ (by simp))
  exact (uniqueDiffWithinAt_Ioi R).eq_deriv (Set.Ioi R) hd.hasDerivWithinAt hd0

private def greenTerm (f g : EuclideanSpace ℝ (Fin 2) → ℂ) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  f p * star (Elasticity.planarPartial j (Elasticity.planarPartial j g) p) -
    Elasticity.planarPartial j (Elasticity.planarPartial j f) p * star (g p)

private lemma greenTerm_add_eq_helmholtz_pairing {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    rayleighExpansion Λ α κ h u p *
        star (Elasticity.planarScalarLaplacian φ p + ((κ ^ 2 : ℝ) : ℂ) * φ p) =
      greenTerm (rayleighExpansion Λ α κ h u) φ 0 p +
        greenTerm (rayleighExpansion Λ α κ h u) φ 1 p := by
  have hhelm := planarScalarLaplacian_rayleighExpansion (α := α) (κ := κ) hΛ u hp
  rw [Elasticity.planarScalarLaplacian_def] at hhelm ⊢
  simp only [greenTerm, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  linear_combination (starRingEnd ℂ (φ p)) * hhelm

private lemma greenTerm_continuousOn {Λ α κ h y₀ R : ℝ} (hΛ : 0 < Λ) (hy₀ : h < y₀) (hR : y₀ ≤ R)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (j : Fin 2) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      greenTerm (rayleighExpansion Λ α κ h u) φ j (Elasticity.planarRealVecMk p.1 p.2))
      (Set.uIcc 0 Λ ×ˢ Set.uIcc y₀ R) := by
  have hsub : ∀ p ∈ Set.uIcc (0 : ℝ) Λ ×ˢ Set.uIcc y₀ R,
      Elasticity.planarRealVecMk p.1 p.2 ∈ {q : EuclideanSpace ℝ (Fin 2) | h < q 1} := by
    intro p hp
    change h < p.2
    rw [Set.uIcc_of_le hR] at hp
    exact hy₀.trans_le hp.2.1
  have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk p.1 p.2))
      (Set.uIcc 0 Λ ×ˢ Set.uIcc y₀ R) :=
    (rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u).continuousOn.comp
      continuous_planarRealVecMk_prod.continuousOn hsub
  have hUjj_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      Elasticity.planarPartial j (Elasticity.planarPartial j (rayleighExpansion Λ α κ h u))
        (Elasticity.planarRealVecMk p.1 p.2))
      (Set.uIcc 0 Λ ×ˢ Set.uIcc y₀ R) :=
    (continuousOn_planarPartial_second_rayleighExpansion (α := α) (κ := κ) (h := h) hΛ u j j).comp
      continuous_planarRealVecMk_prod.continuousOn hsub
  have hφj_cd1 : ContDiff ℝ 1 (Elasticity.planarPartial j φ) :=
    contDiff_planarPartial (k := 1) hφ j
  have hφjj_cont : Continuous (Elasticity.planarPartial j (Elasticity.planarPartial j φ)) :=
    (contDiff_planarPartial (k := 0) hφj_cd1 j).continuous
  change ContinuousOn (fun p : ℝ × ℝ ↦
    rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk p.1 p.2) *
      star (Elasticity.planarPartial j (Elasticity.planarPartial j φ)
        (Elasticity.planarRealVecMk p.1 p.2)) -
    Elasticity.planarPartial j (Elasticity.planarPartial j (rayleighExpansion Λ α κ h u))
        (Elasticity.planarRealVecMk p.1 p.2) *
      star (φ (Elasticity.planarRealVecMk p.1 p.2))) (Set.uIcc 0 Λ ×ˢ Set.uIcc y₀ R)
  exact (hU_cont.mul (hφjj_cont.comp continuous_planarRealVecMk_prod).star.continuousOn).sub
    (hUjj_cont.mul (hφ.continuous.comp continuous_planarRealVecMk_prod).star.continuousOn)

private lemma greenTerm_zero_slice_integral_eq_zero {Λ α κ h y₀ R y : ℝ} (hΛ : 0 < Λ)
    (hy₀ : h < y₀) (hR : y₀ ≤ R) (hy : y ∈ Set.uIcc y₀ R)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) :
    (∫ x in (0 : ℝ)..Λ,
      greenTerm (rayleighExpansion Λ α κ h u) φ 0 (Elasticity.planarRealVecMk x y)) = 0 := by
  have hy_gt : h < y := by rw [Set.uIcc_of_le hR] at hy; exact hy₀.trans_le hy.1
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | h < p 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hU_cd := rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u
  have hUx_cd := contDiffOn_planarPartial_rayleighExpansion (α := α) (κ := κ) (h := h) hΛ u 0
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφx_cd1 : ContDiff ℝ 1 (Elasticity.planarPartial 0 φ) :=
    contDiff_planarPartial (k := 1) hφ 0
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Λ,
      HasDerivAt (fun t : ℝ ↦
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk t y) *
          star (Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk t y)) -
        Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
            (Elasticity.planarRealVecMk t y) *
          star (φ (Elasticity.planarRealVecMk t y)))
        (greenTerm (rayleighExpansion Λ α κ h u) φ 0 (Elasticity.planarRealVecMk x y)) x := by
    intro x _
    have hmem : Elasticity.planarRealVecMk x y ∈ {p : EuclideanSpace ℝ (Fin 2) | h < p 1} := by
      simp [hy_gt]
    have hU_diff : DifferentiableAt ℝ (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y) :=
      (hU_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hUx_diff : DifferentiableAt ℝ (Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u))
        (Elasticity.planarRealVecMk x y) :=
      (hUx_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have h1 := hasDerivAt_slice_x (y := y) hU_diff
    have h2 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_slice_x (y := y) (hφx_cd1.differentiable_one _))
    have h3 := hasDerivAt_slice_x (y := y) hUx_diff
    have h4 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_slice_x (y := y) (hφ_cd1.differentiable_one _))
    refine ((h1.mul h2).sub (h3.mul h4)).congr_deriv ?_
    simp only [greenTerm, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ← Complex.star_def]
    ring
  have hcont_x : ContinuousOn (fun x ↦
      greenTerm (rayleighExpansion Λ α κ h u) φ 0 (Elasticity.planarRealVecMk x y))
      (Set.uIcc 0 Λ) :=
    (greenTerm_continuousOn hΛ hy₀ hR u hφ 0).comp
      (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hy⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_x.intervalIntegrable]
  have hU_qp : rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk Λ y) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk 0 y) := by
    simpa using rayleighExpansion_quasiPeriodic hΛ.ne' u (Elasticity.planarRealVecMk 0 y)
  have hUx_qp : Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk Λ y) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
        Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
          (Elasticity.planarRealVecMk 0 y) := by
    simpa using planarPartial_rayleighExpansion_quasiPeriodic hΛ.ne' u 0
      (Elasticity.planarRealVecMk 0 y)
  have hφ_qp : φ (Elasticity.planarRealVecMk Λ y) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ (Elasticity.planarRealVecMk 0 y) := by
    simpa using hqp (Elasticity.planarRealVecMk 0 y)
  have hφx_qp : Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk Λ y) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
        Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk 0 y) := by
    simpa using quasiPeriodic_planarPartial hqp 0 (Elasticity.planarRealVecMk 0 y)
  have hunit : Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
      star (Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ))) = 1 := by
    rw [star_exp_I_mul_real, ← Complex.exp_add]; simp
  rw [hU_qp, hUx_qp, hφ_qp, hφx_qp, star_mul', star_mul']
  linear_combination
    (rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk 0 y) *
        star (Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk 0 y)) -
      Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
          (Elasticity.planarRealVecMk 0 y) *
        star (φ (Elasticity.planarRealVecMk 0 y))) * hunit

private lemma greenTerm_one_slice_integral_eq {Λ α κ h y₀ R x : ℝ} (hΛ : 0 < Λ)
    (hy₀ : h < y₀) (hR : y₀ ≤ R) (hx : x ∈ Set.uIcc 0 Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), R ≤ p 1 → φ p = 0) :
    (∫ y in y₀..R,
      greenTerm (rayleighExpansion Λ α κ h u) φ 1 (Elasticity.planarRealVecMk x y)) =
      Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u) (Elasticity.planarRealVecMk x y₀) *
          star (φ (Elasticity.planarRealVecMk x y₀)) -
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y₀) *
          star (Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y₀)) := by
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | h < p 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hU_cd := rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u
  have hUy_cd := contDiffOn_planarPartial_rayleighExpansion (α := α) (κ := κ) (h := h) hΛ u 1
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφy_cd1 : ContDiff ℝ 1 (Elasticity.planarPartial 1 φ) :=
    contDiff_planarPartial (k := 1) hφ 1
  have hderiv : ∀ y ∈ Set.uIcc y₀ R,
      HasDerivAt (fun t : ℝ ↦
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x t) *
          star (Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x t)) -
        Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
            (Elasticity.planarRealVecMk x t) *
          star (φ (Elasticity.planarRealVecMk x t)))
        (greenTerm (rayleighExpansion Λ α κ h u) φ 1 (Elasticity.planarRealVecMk x y)) y := by
    intro y hy
    have hy_gt : h < y := by rw [Set.uIcc_of_le hR] at hy; exact hy₀.trans_le hy.1
    have hmem : Elasticity.planarRealVecMk x y ∈ {p : EuclideanSpace ℝ (Fin 2) | h < p 1} := by
      simp [hy_gt]
    have hU_diff : DifferentiableAt ℝ (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y) :=
      (hU_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hUy_diff : DifferentiableAt ℝ (Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u))
        (Elasticity.planarRealVecMk x y) :=
      (hUy_cd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have h1 := hasDerivAt_slice_y (x := x) hU_diff
    have h2 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_slice_y (x := x) (hφy_cd1.differentiable_one _))
    have h3 := hasDerivAt_slice_y (x := x) hUy_diff
    have h4 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_slice_y (x := x) (hφ_cd1.differentiable_one _))
    refine ((h1.mul h2).sub (h3.mul h4)).congr_deriv ?_
    simp only [greenTerm, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ← Complex.star_def]
    ring
  have hcont_y : ContinuousOn (fun y ↦
      greenTerm (rayleighExpansion Λ α κ h u) φ 1 (Elasticity.planarRealVecMk x y))
      (Set.uIcc y₀ R) :=
    (greenTerm_continuousOn hΛ hy₀ hR u hφ 1).comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_y.intervalIntegrable]
  have hφR : φ (Elasticity.planarRealVecMk x R) = 0 := hsupp _ (by simp)
  have hφyR : Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x R) = 0 :=
    partial_one_eq_zero_of_eq_zero_ge hsupp hφ_cd1 x
  rw [hφR, hφyR]
  simp

private lemma green_truncated_strip {Λ α κ h y₀ R : ℝ} (hΛ : 0 < Λ) (hy₀ : h < y₀) (hR : y₀ ≤ R)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p)
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), R ≤ p 1 → φ p = 0) :
    (∫ x in (0 : ℝ)..Λ, ∫ y in y₀..R,
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
        star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk x y) +
          ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk x y))) =
      (∫ x in (0 : ℝ)..Λ,
        Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
            (Elasticity.planarRealVecMk x y₀) *
          star (φ (Elasticity.planarRealVecMk x y₀))) -
      (∫ x in (0 : ℝ)..Λ,
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y₀) *
          star (Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y₀))) := by
  let Ax : ℝ → ℝ → ℂ := fun x y ↦
    greenTerm (rayleighExpansion Λ α κ h u) φ 0 (Elasticity.planarRealVecMk x y)
  let Ay : ℝ → ℝ → ℂ := fun x y ↦
    greenTerm (rayleighExpansion Λ α κ h u) φ 1 (Elasticity.planarRealVecMk x y)
  have hAx_cont : ContinuousOn (Function.uncurry Ax) (Set.uIcc 0 Λ ×ˢ Set.uIcc y₀ R) :=
    greenTerm_continuousOn hΛ hy₀ hR u hφ 0
  have hAy_cont : ContinuousOn (Function.uncurry Ay) (Set.uIcc 0 Λ ×ˢ Set.uIcc y₀ R) :=
    greenTerm_continuousOn hΛ hy₀ hR u hφ 1
  have hAx_int_box : IntegrableOn (Function.uncurry Ax) (Set.uIoc 0 Λ ×ˢ Set.uIoc y₀ R) :=
    (hAx_cont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hAy_int_box : IntegrableOn (Function.uncurry Ay) (Set.uIoc 0 Λ ×ˢ Set.uIoc y₀ R) :=
    (hAy_cont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hinner : ∀ x ∈ Set.uIcc 0 Λ, (∫ y in y₀..R,
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
        star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk x y) +
          ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk x y))) =
      (∫ y in y₀..R, Ax x y) + ∫ y in y₀..R, Ay x y := by
    intro x hx
    have h1 : (∫ y in y₀..R,
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
          star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk x y) +
            ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk x y))) =
        ∫ y in y₀..R, (Ax x y + Ay x y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hR] at hy
      exact greenTerm_add_eq_helmholtz_pairing hΛ u φ (by simp [hy₀.trans_le hy.1])
    have hAx_y : ContinuousOn (fun y ↦ Ax x y) (Set.uIcc y₀ R) :=
      hAx_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
    have hAy_y : ContinuousOn (fun y ↦ Ay x y) (Set.uIcc y₀ R) :=
      hAy_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
    rw [h1]
    exact intervalIntegral.integral_add hAx_y.intervalIntegrable hAy_y.intervalIntegrable
  have hAx_int_x : IntervalIntegrable (fun x ↦ ∫ y in y₀..R, Ax x y) volume 0 Λ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ.le]
    simp_rw [intervalIntegral.integral_of_le hR]
    have hprod : Integrable (Function.uncurry Ax)
        ((volume.restrict (Set.Ioc 0 Λ)).prod (volume.restrict (Set.Ioc y₀ R))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn,
        ← Set.uIoc_of_le hΛ.le, ← Set.uIoc_of_le hR]
    exact hprod.integral_prod_left
  have hAy_int_x : IntervalIntegrable (fun x ↦ ∫ y in y₀..R, Ay x y) volume 0 Λ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ.le]
    simp_rw [intervalIntegral.integral_of_le hR]
    have hprod : Integrable (Function.uncurry Ay)
        ((volume.restrict (Set.Ioc 0 Λ)).prod (volume.restrict (Set.Ioc y₀ R))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn,
        ← Set.uIoc_of_le hΛ.le, ← Set.uIoc_of_le hR]
    exact hprod.integral_prod_left
  have hAx_zero : (∫ x in (0 : ℝ)..Λ, ∫ y in y₀..R, Ax x y) = 0 := by
    rw [intervalIntegral_intervalIntegral_swap hAx_int_box]
    have hinner_zero : ∀ y ∈ Set.uIcc y₀ R, (∫ x in (0 : ℝ)..Λ, Ax x y) = 0 := fun y hy ↦
      greenTerm_zero_slice_integral_eq_zero hΛ hy₀ hR hy u hφ hqp
    rw [intervalIntegral.integral_congr hinner_zero, intervalIntegral.integral_zero]
  have hAy_eq : ∀ x ∈ Set.uIcc 0 Λ, (∫ y in y₀..R, Ay x y) =
      Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u) (Elasticity.planarRealVecMk x y₀) *
          star (φ (Elasticity.planarRealVecMk x y₀)) -
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y₀) *
          star (Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y₀)) := fun x hx ↦
    greenTerm_one_slice_integral_eq hΛ hy₀ hR hx u hφ hsupp
  have hmap_y0 := continuous_planarRealVecMk_slice y₀
  have hterm1_cont : Continuous (fun x : ℝ ↦
      Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u) (Elasticity.planarRealVecMk x y₀) *
        star (φ (Elasticity.planarRealVecMk x y₀))) :=
    ((continuousOn_planarPartial_rayleighExpansion (α := α) (κ := κ) (h := h) hΛ u
        1).comp_continuous hmap_y0 fun _ ↦ by simp [hy₀]).mul
      (hφ.continuous.comp hmap_y0).star
  have hterm2_cont : Continuous (fun x : ℝ ↦
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y₀) *
        star (Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y₀))) :=
    ((rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u).continuousOn.comp_continuous
      hmap_y0 fun _ ↦ by simp [hy₀]).mul
      ((contDiff_planarPartial (k := 1) hφ 1).continuous.comp hmap_y0).star
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_add hAx_int_x hAy_int_x,
    hAx_zero, zero_add, intervalIntegral.integral_congr hAy_eq,
    intervalIntegral.integral_sub (hterm1_cont.intervalIntegrable 0 Λ)
      (hterm2_cont.intervalIntegrable 0 Λ)]

private lemma integrable_green_integrand {Λ α κ h R : ℝ} (hΛ : 0 < Λ) (hR : h < R)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ) :
    Integrable (fun p : ℝ × ℝ ↦
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk p.1 p.2) *
        star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk p.1 p.2) +
          ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk p.1 p.2)))
      ((volume.restrict (Set.Ioo 0 Λ)).prod (volume.restrict (Set.Ioo h R))) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    Elasticity.planarScalarLaplacian φ p + ((κ ^ 2 : ℝ) : ℂ) * φ p
  let F : ℝ × ℝ → ℂ := fun p ↦
    rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk p.1 p.2) *
      star (ψ (Elasticity.planarRealVecMk p.1 p.2))
  have hφx_cd1 : ContDiff ℝ 1 (Elasticity.planarPartial 0 φ) :=
    contDiff_planarPartial (k := 1) hφ 0
  have hφy_cd1 : ContDiff ℝ 1 (Elasticity.planarPartial 1 φ) :=
    contDiff_planarPartial (k := 1) hφ 1
  have hψ_cont : Continuous ψ :=
    ((contDiff_planarPartial (k := 0) hφx_cd1 0).continuous.add
      (contDiff_planarPartial (k := 0) hφy_cd1 1).continuous).add
      (continuous_const.mul hφ.continuous)
  have hF_meas : AEStronglyMeasurable F
      ((volume.restrict (Set.Ioo 0 Λ)).prod (volume.restrict (Set.Ioo h R))) := by
    have hcont_open : ContinuousOn F (Set.Ioo 0 Λ ×ˢ Set.Ioo h R) := by
      have hU_cont := (rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u).continuousOn
      have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2)
          (Set.Ioo 0 Λ ×ˢ Set.Ioo h R) {q : EuclideanSpace ℝ (Fin 2) | h < q 1} :=
        fun p hp ↦ by simp [hp.2.1]
      exact (hU_cont.comp continuous_planarRealVecMk_prod.continuousOn hmaps).mul
        (hψ_cont.comp continuous_planarRealVecMk_prod).star.continuousOn
    rw [Measure.prod_restrict]
    exact hcont_open.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  obtain ⟨Mψ, hMψ⟩ := (isCompact_uIcc.prod isCompact_uIcc).exists_bound_of_continuousOn
    ((hψ_cont.comp continuous_planarRealVecMk_prod).continuousOn
      (s := Set.uIcc 0 Λ ×ˢ Set.uIcc h R))
  have hMψ0 : 0 ≤ max Mψ 0 := le_max_right _ _
  have hF_slice_int : ∀ y ∈ Set.Ioo h R,
      Integrable (fun x ↦ F (x, y)) (volume.restrict (Set.Ioo 0 Λ)) := by
    intro y hy
    have hU_cont := (rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u).continuousOn
    have hmap_y := continuous_planarRealVecMk_slice y
    have hcont : ContinuousOn (fun x ↦ F (x, y)) (Set.uIcc 0 Λ) :=
      ((hU_cont.comp_continuous hmap_y fun _ ↦ by simp [hy.1]).mul
        (hψ_cont.comp hmap_y).star).continuousOn
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact (hcont.intervalIntegrable).1
  have hF_slice_bound : ∀ y ∈ Set.Ioo h R,
      (∫ x in Set.Ioo 0 Λ, ‖F (x, y)‖) ≤ max Mψ 0 * (Λ * (‖u‖ + 1)) := by
    intro y hy
    have hU_cont := (rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u).continuousOn
    have hU_y_cont : Continuous (fun x ↦
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)) :=
      hU_cont.comp_continuous (continuous_planarRealVecMk_slice y) fun _ ↦ by simp [hy.1]
    have hle1 : (∫ x in Set.Ioo 0 Λ, ‖F (x, y)‖) ≤
        max Mψ 0 * ∫ x in Set.Ioo 0 Λ,
          ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hF_slice_int y hy).norm
        ((hU_y_cont.norm.const_mul (max Mψ 0)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self)
        measurableSet_Ioo fun x hx ↦ ?_
      dsimp only [F]
      rw [norm_mul, norm_star, mul_comm]
      have hx_mem : (x, y) ∈ Set.uIcc 0 Λ ×ˢ Set.uIcc h R := by
        rw [Set.uIcc_of_le hΛ.le, Set.uIcc_of_le hR.le]
        exact ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
      exact mul_le_mul_of_nonneg_right ((hMψ (x, y) hx_mem).trans (le_max_left _ _))
        (norm_nonneg _)
    have hle2 : (∫ x in Set.Ioo 0 Λ,
        ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖) ≤ Λ * (‖u‖ + 1) := by
      have hsq : (∫ x in Set.Ioo 0 Λ,
          ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2) ≤ Λ * ‖u‖ ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ.le]
        exact rayleighExpansion_l2_slice_bound hΛ hy.1 u
      have hpos : 0 < ‖u‖ + 1 := by positivity
      have hAMGM : ∀ x : ℝ,
          ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ≤
            (‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2 / (‖u‖ + 1) +
              (‖u‖ + 1)) / 2 := by
        intro x
        set a := ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖
        have h2 : 2 * a * (‖u‖ + 1) ≤ a ^ 2 + (‖u‖ + 1) ^ 2 := by
          nlinarith [sq_nonneg (a - (‖u‖ + 1))]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have h3 : 2 * a ≤ (a ^ 2 + (‖u‖ + 1) ^ 2) / (‖u‖ + 1) := (le_div_iff₀ hpos).mpr h2
        have h4 : (a ^ 2 + (‖u‖ + 1) ^ 2) / (‖u‖ + 1) = a ^ 2 / (‖u‖ + 1) + (‖u‖ + 1) := by
          field_simp [hpos.ne']
        linarith
      have hint_U : IntegrableOn
          (fun x ↦ ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖)
          (Set.Ioo 0 Λ) :=
        hU_y_cont.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hint_U2 : IntegrableOn
          (fun x ↦ ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2)
          (Set.Ioo 0 Λ) :=
        (hU_y_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hint_rhs : IntegrableOn
          (fun x ↦ (‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2 /
            (‖u‖ + 1) + (‖u‖ + 1)) / 2) (Set.Ioo 0 Λ) :=
        ((hint_U2.div_const (‖u‖ + 1)).add (integrableOn_const measure_Ioo_lt_top.ne)).div_const 2
      have hmono := setIntegral_mono_on hint_U hint_rhs measurableSet_Ioo fun x _ ↦ hAMGM x
      rw [integral_div,
        integral_add (hint_U2.div_const _) (integrableOn_const measure_Ioo_lt_top.ne),
        integral_div, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hΛ.le, sub_zero]
        at hmono
      have hquot : (∫ x in Set.Ioo 0 Λ,
          ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2) / (‖u‖ + 1) ≤
          Λ * (‖u‖ + 1) := by
        rw [div_le_iff₀ hpos]
        exact hsq.trans (by nlinarith [hΛ, norm_nonneg u])
      linarith
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 hMψ0)
  rw [integrable_prod_iff' hF_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hF_slice_int y hy
  · refine Integrable.mono'
      (integrableOn_const (C := max Mψ 0 * (Λ * (‖u‖ + 1))) measure_Ioo_lt_top.ne)
      hF_meas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hF_slice_bound y hy

private lemma tendsto_green_lhs {Λ α κ h R : ℝ} (hΛ : 0 < Λ) (hR : h < R)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ) :
    Tendsto
      (fun y₀ : ℝ ↦ ∫ x in (0 : ℝ)..Λ, ∫ y in y₀..R,
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
          star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk x y) +
            ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk x y)))
      (𝓝[>] h)
      (𝓝 (∫ x in Set.Ioo 0 Λ, ∫ y in Set.Ioo h R,
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
          star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk x y) +
            ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk x y)))) := by
  let F : ℝ × ℝ → ℂ := fun p ↦
    rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk p.1 p.2) *
      star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk p.1 p.2) +
        ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk p.1 p.2))
  have hF_int := integrable_green_integrand (α := α) (κ := κ) (h := h) hΛ hR u hφ
  have hsw : (∫ x in Set.Ioo 0 Λ, ∫ y in Set.Ioo h R, F (x, y)) =
      ∫ y in Set.Ioo h R, ∫ x in Set.Ioo 0 Λ, F (x, y) :=
    integral_integral_swap hF_int
  change Tendsto (fun y₀ : ℝ ↦ ∫ x in (0 : ℝ)..Λ, ∫ y in y₀..R, F (x, y)) (𝓝[>] h)
    (𝓝 (∫ x in Set.Ioo 0 Λ, ∫ y in Set.Ioo h R, F (x, y)))
  rw [hsw]
  have hg_int : IntegrableOn (fun y ↦ ∫ x in Set.Ioo 0 Λ, F (x, y)) (Set.Ioo h R) :=
    hF_int.integral_prod_right
  have hg_uIcc : IntegrableOn (fun y ↦ ∫ x in Set.Ioo 0 Λ, F (x, y)) (Set.uIcc h R) := by
    rwa [Set.uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioo]
  have hcont_prim := intervalIntegral.continuousOn_primitive_interval_left hg_uIcc h
    Set.left_mem_uIcc
  have hlim0 : Tendsto (fun y₀ : ℝ ↦ ∫ y in y₀..R, ∫ x in Set.Ioo 0 Λ, F (x, y))
      (𝓝[>] h) (𝓝 (∫ y in Set.Ioo h R, ∫ x in Set.Ioo 0 Λ, F (x, y))) := by
    have heq_h : (∫ y in h..R, ∫ x in Set.Ioo 0 Λ, F (x, y)) =
        ∫ y in Set.Ioo h R, ∫ x in Set.Ioo 0 Λ, F (x, y) := by
      rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    rw [← heq_h]
    have hsub_mem : Set.uIcc h R ∈ 𝓝[>] h := by
      rw [Set.uIcc_of_le hR.le]
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT hR) fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
    exact hcont_prim.tendsto.mono_left (nhdsWithin_le_iff.mpr hsub_mem)
  refine hlim0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with y₀ hy₀
  have hsub_int : Integrable F
      ((volume.restrict (Set.Ioo 0 Λ)).prod (volume.restrict (Set.Ioo y₀ R))) :=
    hF_int.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Set.Ioo_subset_Ioo hy₀.1.le le_rfl) le_rfl))
  have hsw2 := integral_integral_swap (f := fun x y ↦ F (x, y)) hsub_int
  rw [intervalIntegral.integral_of_le hy₀.2.le, integral_Ioc_eq_integral_Ioo, ← hsw2,
    intervalIntegral.integral_of_le hΛ.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hy₀.2.le, integral_Ioc_eq_integral_Ioo]

private lemma norm_exp_I_mul_rayleighBeta_le_one {Λ α κ d : ℝ} (hd : 0 ≤ d) (n : ℤ) :
    ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * (d : ℂ))‖ ≤ 1 := by
  rw [norm_exp_I_mul_rayleighBeta_eq]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (im_rayleighBeta_nonneg Λ α κ n) hd))

private lemma tendsto_green_term1 {Λ α κ h R : ℝ} (hΛ : 0 < Λ) (hR : h < R)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) :
    Tendsto
      (fun y₀ : ℝ ↦ ∫ x in (0 : ℝ)..Λ,
        Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
            (Elasticity.planarRealVecMk x y₀) *
          star (φ (Elasticity.planarRealVecMk x y₀)))
      (𝓝[>] h)
      (𝓝 (-gratingDtNForm (α := α) (κ := κ) hΛ u (sliceFourierAt (y := h) hΛ hφ hqp))) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_sliceFourierCoeff_quadratic_bound (y₁ := h) (y₂ := R) hΛ hφ hqp
  obtain ⟨Cβ, hCβ0, hCβ⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  have hseries : ∀ y₀ : ℝ, h < y₀ →
      (∫ x in (0 : ℝ)..Λ,
        Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
            (Elasticity.planarRealVecMk x y₀) *
          star (φ (Elasticity.planarRealVecMk x y₀))) =
        (Λ : ℂ) * ∑' n : ℤ,
          (Complex.I * rayleighBeta Λ α κ n) * u.coeff n *
            Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y₀ - h : ℝ) : ℂ)) *
            star (sliceFourierCoeff Λ α y₀ φ n) := by
    intro y₀ hy₀
    have hcont_φ : ContinuousOn (fun x ↦
        φ (Elasticity.planarRealVecMk x y₀)) (Set.uIcc 0 Λ) :=
      (hφ.continuous.comp (continuous_planarRealVecMk_slice y₀)).continuousOn
    rw [integral_planarPartial_one_rayleighExpansion_mul_star hΛ hy₀ u hcont_φ, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [sliceFourierCoeff_apply, star_mul', Complex.star_def, Complex.conj_inv,
      Complex.conj_ofReal]
    have hΛc : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΛ.ne'
    field_simp [hΛc]
  have htarget : -gratingDtNForm (α := α) (κ := κ) hΛ u (sliceFourierAt (y := h) hΛ hφ hqp) =
      (Λ : ℂ) * ∑' n : ℤ,
        (Complex.I * rayleighBeta Λ α κ n) * u.coeff n *
          star (sliceFourierCoeff Λ α h φ n) := by
    rw [gratingDtNForm_apply, ← mul_neg, ← tsum_neg]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [coeff_sliceFourierAt]; ring
  rw [htarget]
  refine Tendsto.congr'
    (by filter_upwards [self_mem_nhdsWithin] with y₀ hy₀ using (hseries y₀ hy₀).symm) ?_
  refine tendsto_const_nhds.mul ?_
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℤ ↦ (Cβ * ‖u‖ * Cφ) * TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n)
    ((TauCeti.CircleSobolev.summable_weight_iff (r := -(3 / 2 : ℝ)).mpr
      (by norm_num)).mul_left _) ?_ ?_
  · intro n
    have hcont_c : Continuous (fun y₀ : ℝ ↦ sliceFourierCoeff Λ α y₀ φ n) := by
      refine continuous_const.mul ?_
      have hunc : Continuous (Function.uncurry fun (y₀ x : ℝ) ↦
          φ (Elasticity.planarRealVecMk x y₀) *
            Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) :=
        (hφ.continuous.comp (continuous_planarRealVecMk_prod.comp continuous_swap)).mul
          (by fun_prop)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 Λ
    have hcont_e : Continuous (fun y₀ : ℝ ↦
        Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y₀ - h : ℝ) : ℂ))) := by fun_prop
    have hlim :=
      ((tendsto_const_nhds (x := (Complex.I * rayleighBeta Λ α κ n) * u.coeff n)).mul
        (hcont_e.tendsto h)).mul (hcont_c.star.tendsto h)
    simpa using hlim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi h))
  · filter_upwards [Ioo_mem_nhdsGT hR] with y₀ hy₀ n
    have hy₀_mem : y₀ ∈ Set.uIcc h R := by
      rw [Set.uIcc_of_le hR.le]; exact ⟨hy₀.1.le, hy₀.2.le⟩
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_star]
    have hexp := norm_exp_I_mul_rayleighBeta_le_one (Λ := Λ) (α := α) (κ := κ)
      (sub_pos.mpr hy₀.1).le n
    have hu_le : ‖u.coeff n‖ ≤ ‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n := by
      rw [mul_comm]; exact TauCeti.CircleSobolev.norm_coeff_le u n
    calc ‖rayleighBeta Λ α κ n‖ * ‖u.coeff n‖ *
            ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y₀ - h : ℝ) : ℂ))‖ *
            ‖sliceFourierCoeff Λ α y₀ φ n‖
        ≤ (Cβ * TauCeti.CircleSobolev.weight 1 n) *
            (‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n) * 1 *
            (Cφ * TauCeti.CircleSobolev.weight (-2) n) := by
          have h1 := mul_le_mul (hCβ n) hu_le (norm_nonneg _)
            (by positivity [TauCeti.CircleSobolev.weight_nonneg 1 n])
          have h2 := mul_le_mul h1 hexp (norm_nonneg _)
            (by positivity [TauCeti.CircleSobolev.weight_nonneg 1 n,
              TauCeti.CircleSobolev.weight_nonneg (-(1 / 2 : ℝ)) n])
          exact mul_le_mul h2 (hCφ y₀ hy₀_mem n) (norm_nonneg _)
            (by positivity [TauCeti.CircleSobolev.weight_nonneg 1 n,
              TauCeti.CircleSobolev.weight_nonneg (-(1 / 2 : ℝ)) n])
      _ = (Cβ * ‖u‖ * Cφ) * ((TauCeti.CircleSobolev.weight 1 n *
            TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n) *
            TauCeti.CircleSobolev.weight (-2) n) := by ring
      _ = (Cβ * ‖u‖ * Cφ) * TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n := by
          rw [← TauCeti.CircleSobolev.weight_add, ← TauCeti.CircleSobolev.weight_add]; norm_num

private lemma tendsto_green_term2 {Λ α κ h R : ℝ} (hΛ : 0 < Λ) (hR : h < R)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) :
    Tendsto
      (fun y₀ : ℝ ↦ ∫ x in (0 : ℝ)..Λ,
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y₀) *
          star (Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y₀)))
      (𝓝[>] h)
      (𝓝 ((Λ : ℂ) * ∑' n : ℤ, u.coeff n *
        star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 φ) n))) := by
  have hφy_cd1 : ContDiff ℝ 1 (Elasticity.planarPartial 1 φ) :=
    contDiff_planarPartial (k := 1) hφ 1
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_sliceFourierCoeff_partial_one_linear_bound (y₁ := h) (y₂ := R) hΛ hφ hqp
  have hseries : ∀ y₀ : ℝ, h < y₀ →
      (∫ x in (0 : ℝ)..Λ,
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y₀) *
          star (Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y₀))) =
        (Λ : ℂ) * ∑' n : ℤ,
          u.coeff n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y₀ - h : ℝ) : ℂ)) *
            star (sliceFourierCoeff Λ α y₀ (Elasticity.planarPartial 1 φ) n) := by
    intro y₀ hy₀
    have hcont_φy : ContinuousOn (fun x ↦
        Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y₀)) (Set.uIcc 0 Λ) :=
      (hφy_cd1.continuous.comp (continuous_planarRealVecMk_slice y₀)).continuousOn
    rw [integral_rayleighExpansion_mul_star hΛ hy₀ u hcont_φy, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [sliceFourierCoeff_apply, star_mul', Complex.star_def, Complex.conj_inv,
      Complex.conj_ofReal]
    have hΛc : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΛ.ne'
    field_simp [hΛc]
  refine Tendsto.congr'
    (by filter_upwards [self_mem_nhdsWithin] with y₀ hy₀ using (hseries y₀ hy₀).symm) ?_
  refine tendsto_const_nhds.mul ?_
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℤ ↦ (‖u‖ * C₁) * TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n)
    ((TauCeti.CircleSobolev.summable_weight_iff (r := -(3 / 2 : ℝ)).mpr
      (by norm_num)).mul_left _) ?_ ?_
  · intro n
    have hcont_c : Continuous (fun y₀ : ℝ ↦
        sliceFourierCoeff Λ α y₀ (Elasticity.planarPartial 1 φ) n) := by
      refine continuous_const.mul ?_
      have hunc : Continuous (Function.uncurry fun (y₀ x : ℝ) ↦
          Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y₀) *
            Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) :=
        (hφy_cd1.continuous.comp (continuous_planarRealVecMk_prod.comp continuous_swap)).mul
          (by fun_prop)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 Λ
    have hcont_e : Continuous (fun y₀ : ℝ ↦
        Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y₀ - h : ℝ) : ℂ))) := by fun_prop
    have hlim := ((tendsto_const_nhds (x := u.coeff n)).mul
      (hcont_e.tendsto h)).mul (hcont_c.star.tendsto h)
    simpa using hlim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi h))
  · filter_upwards [Ioo_mem_nhdsGT hR] with y₀ hy₀ n
    have hy₀_mem : y₀ ∈ Set.uIcc h R := by
      rw [Set.uIcc_of_le hR.le]; exact ⟨hy₀.1.le, hy₀.2.le⟩
    rw [norm_mul, norm_mul, norm_star]
    have hexp := norm_exp_I_mul_rayleighBeta_le_one (Λ := Λ) (α := α) (κ := κ)
      (sub_pos.mpr hy₀.1).le n
    have hu_le : ‖u.coeff n‖ ≤ ‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n := by
      rw [mul_comm]; exact TauCeti.CircleSobolev.norm_coeff_le u n
    calc ‖u.coeff n‖ *
            ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y₀ - h : ℝ) : ℂ))‖ *
            ‖sliceFourierCoeff Λ α y₀ (Elasticity.planarPartial 1 φ) n‖
        ≤ (‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n) * 1 *
            (C₁ * TauCeti.CircleSobolev.weight (-1) n) := by
          have h1 := mul_le_mul hu_le hexp (norm_nonneg _)
            (by positivity [TauCeti.CircleSobolev.weight_nonneg (-(1 / 2 : ℝ)) n])
          exact mul_le_mul h1 (hC₁ y₀ hy₀_mem n) (norm_nonneg _)
            (by positivity [TauCeti.CircleSobolev.weight_nonneg (-(1 / 2 : ℝ)) n])
      _ = (‖u‖ * C₁) * (TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n *
            TauCeti.CircleSobolev.weight (-1) n) := by ring
      _ = (‖u‖ * C₁) * TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) n := by
          rw [← TauCeti.CircleSobolev.weight_add]; norm_num

/-- Second-order exterior distributional Green identity for the upward-propagating Rayleigh
expansion `U = rayleighExpansion Λ α κ h u` on `(0, Λ) × (h, R)`: for any `C^2` `α`-quasi-periodic
test function `φ` supported below height `R > h`,
`∫_{x ∈ (0, Λ)} ∫_{y ∈ (h, R)} U(x, y) conj((Δ + κ²) φ(x, y)) dy dx` equals
`-b(u, Φ_h) - Λ ∑_n u_n conj((∂_y φ)_n(h))`, where `Φ_h = sliceFourierAt hΛ hφ hqp` is the
`H^{1/2}` trace of `φ` at height `h`. -/
theorem integral_rayleighExpansion_mul_laplacian_add_sq {Λ α κ h R : ℝ} (hΛ : 0 < Λ) (hR : h < R)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ)
    (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p)
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), R ≤ p 1 → φ p = 0) :
    (∫ x in Set.Ioo 0 Λ, ∫ y in Set.Ioo h R,
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
        star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk x y) +
          ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk x y))) =
      -gratingDtNForm (α := α) (κ := κ) hΛ u (sliceFourierAt (y := h) hΛ hφ hqp) -
        (Λ : ℂ) * ∑' n : ℤ, u.coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 φ) n) := by
  have hlhs_lim := tendsto_green_lhs (α := α) (κ := κ) (h := h) hΛ hR u hφ
  have hterm1_lim := tendsto_green_term1 (α := α) (κ := κ) (h := h) hΛ hR u hφ hqp
  have hterm2_lim := tendsto_green_term2 (α := α) (κ := κ) (h := h) hΛ hR u hφ hqp
  have hrhs_lim : Tendsto
      (fun y₀ : ℝ ↦ ∫ x in (0 : ℝ)..Λ, ∫ y in y₀..R,
        rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
          star (Elasticity.planarScalarLaplacian φ (Elasticity.planarRealVecMk x y) +
            ((κ ^ 2 : ℝ) : ℂ) * φ (Elasticity.planarRealVecMk x y)))
      (𝓝[>] h)
      (𝓝 (-gratingDtNForm (α := α) (κ := κ) hΛ u (sliceFourierAt (y := h) hΛ hφ hqp) -
        (Λ : ℂ) * ∑' n : ℤ, u.coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 φ) n))) := by
    refine (hterm1_lim.sub hterm2_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with y₀ hy₀
    exact (green_truncated_strip hΛ hy₀.1 hy₀.2.le u hφ hqp hsupp).symm
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

end PeriodicGrating

end
