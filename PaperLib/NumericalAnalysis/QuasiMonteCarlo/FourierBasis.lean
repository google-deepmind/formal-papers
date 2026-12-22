module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Cube Fourier Basis, Hilbert Basis, and Parseval Decomposition

This module develops the multivariate exponential Fourier system
`e_h(x) = exp(2πi h · x)` (`h ∈ ℤ^d`) on the closed unit cube `[0, 1]^d` and the half-open unit
cube `[0, 1)^d`, establishing coordinatewise `1`-periodicity, cube Fourier coefficients,
trigonometric polynomials, complete `HilbertBasis` structures on both `L^2([0, 1]^d; ℂ)` and
`L^2([0, 1)^d; ℂ)` via measure-preserving pullback to `UnitAddTorus (Fin d)`, unconditional `L^2`
Parseval identities and trigonometric-polynomial error decompositions, and Fourier uniqueness for
continuous `1`-periodic functions on `ℝ^d` in arbitrary dimension `d : ℕ`.

## Main declarations

- `QMC.fourierBasisFun`, `QMC.fourierBasisFun_add_int`, `QMC.fourierBasisFun_fract`,
  `QMC.fourierBasisFun_sub`: multivariate Fourier characters on `ℝ^d` and their periodicity and
  translation-conjugation identities.
- `QMC.integral_halfOpenUnitCube_fourierBasisFun_mul_conj`,
  `QMC.integral_unitCube_fourierBasisFun_mul_conj`, `QMC.fourierCoeffCube`,
  `QMC.fourierCoeffCube_eq_integral_halfOpenUnitCube`, `QMC.trigPoly`: cube Fourier coefficients,
  orthonormality integrals, and pointwise trigonometric polynomials.
- `QMC.fourierBasisLp`, `QMC.orthonormal_fourierBasisLp`, `QMC.trigPolyLp`,
  `QMC.fourierBasisLpHalfOpen`, `QMC.orthonormal_fourierBasisLpHalfOpen`: `L^2` Fourier basis
  elements and trigonometric polynomials on `[0, 1]^d` and `[0, 1)^d`.
- `QMC.fourierHilbertBasis`, `QMC.fourierHilbertBasis_repr`,
  `QMC.fourierHilbertBasisHalfOpen`, `QMC.fourierHilbertBasisHalfOpen_repr`: complete `ℤ^d`-indexed
  Hilbert bases of `L^2([0, 1]^d; ℂ)` and `L^2([0, 1)^d; ℂ)`.
- `QMC.hasSum_norm_fourierCoeffCube_sq`, `QMC.norm_sq_eq_tsum_fourierCoeffCube_L2`,
  `QMC.fourierCoeffCube_trigPolyLp`, `QMC.norm_sub_trigPolyLp_sq`,
  `QMC.norm_sub_trigPolyLp_sq_eq_norm_sq_sub`: general-`L^2` Parseval identities and trigonometric
  polynomial approximation decompositions.
- `QMC.eqOn_unitCube_of_continuous_fourierCoeffCube_eq`,
  `QMC.eq_of_continuous_fract_fourierCoeffCube_eq`,
  `QMC.eq_of_continuous_periodic_fourierCoeffCube_eq`: Fourier uniqueness for continuous functions
  on `[0, 1]^d` and continuous coordinatewise `1`-periodic functions on `ℝ^d`.

## References

* Zexin Pan, Peter Kritzer, Takashi Goda, *$L_2$-approximation using median lattice algorithms*,
  arXiv:2501.15331 (2025) (source licensed under CC BY 4.0).
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Topology

@[expose] public section

namespace QMC

/-! ### 1. Multivariate Fourier characters, cube Fourier coefficients, and trigonometric sums -/

/-- Multivariate exponential Fourier basis function `e_h(x) = exp(2πi h · x)` on `ℝ^d`. -/
noncomputable def fourierBasisFun {d : ℕ} (h : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ))

lemma fourierBasisFun_def {d : ℕ} (h : Fin d → ℤ) (x : Fin d → ℝ) :
    fourierBasisFun h x =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) := rfl

@[simp, grind =] lemma fourierBasisFun_zero {d : ℕ} (x : Fin d → ℝ) :
    fourierBasisFun (0 : Fin d → ℤ) x = 1 := by simp [fourierBasisFun_def]

@[simp, grind =] lemma norm_fourierBasisFun {d : ℕ} (h : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖fourierBasisFun h x‖ = 1 := by
  rw [fourierBasisFun_def, show (2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) =
      ((2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * x j : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Continuity of `fourierBasisFun h` on `ℝ^d`. -/
theorem continuous_fourierBasisFun {d : ℕ} (h : Fin d → ℤ) : Continuous (fourierBasisFun h) := by
  unfold fourierBasisFun; fun_prop

private lemma fract_vec_eq_add_neg_floor {d : ℕ} (x : Fin d → ℝ) :
    (fun j ↦ Int.fract (x j)) = x + fun j ↦ ((-⌊x j⌋ : ℤ) : ℝ) := by
  ext j; simp [Int.fract, sub_eq_add_neg]

/-- Coordinatewise `1`-periodicity `e_h(x + m) = e_h(x)` of `fourierBasisFun h` under integer
lattice translations `m ∈ ℤ^d`. -/
theorem fourierBasisFun_add_int {d : ℕ} (h : Fin d → ℤ) (x : Fin d → ℝ) (m : Fin d → ℤ) :
    fourierBasisFun h (x + fun j ↦ (m j : ℝ)) = fourierBasisFun h x := by
  rw [fourierBasisFun_def, fourierBasisFun_def]
  rw [show (2 * Real.pi * Complex.I *
        ∑ j : Fin d, (h j : ℂ) * Complex.ofReal ((x + fun i ↦ (m i : ℝ)) j)) =
      (2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) +
        (((∑ j : Fin d, h j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
        simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_intCast]
        simp_rw [mul_add, Finset.sum_add_distrib]; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Coordinatewise `1`-periodicity of `fourierBasisFun h` under `Int.fract`. -/
theorem fourierBasisFun_fract {d : ℕ} (h : Fin d → ℤ) (x : Fin d → ℝ) :
    fourierBasisFun h (fun j ↦ Int.fract (x j)) = fourierBasisFun h x := by
  rw [fract_vec_eq_add_neg_floor, fourierBasisFun_add_int]

/-- Pointwise complex conjugation `conj(e_h(x)) = exp(-2πi h · x)` of `fourierBasisFun h`. -/
theorem star_fourierBasisFun {d : ℕ} (h : Fin d → ℤ) (x : Fin d → ℝ) :
    star (fourierBasisFun h x) =
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) := by
  rw [fourierBasisFun_def]; change (starRingEnd ℂ) _ = _; rw [← Complex.exp_conj]; congr 1
  rw [show (2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) =
      ((2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- Translation-conjugation identity `e_h(x - y) = e_h(x) conj(e_h(y))`. -/
theorem fourierBasisFun_sub {d : ℕ} (h : Fin d → ℤ) (x y : Fin d → ℝ) :
    fourierBasisFun h (x - y) = fourierBasisFun h x * star (fourierBasisFun h y) := by
  rw [fourierBasisFun_def, fourierBasisFun_def, star_fourierBasisFun, ← Complex.exp_add]; congr 1
  simp only [Pi.sub_apply, Complex.ofReal_sub]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

private lemma volume_unitCube_qmc (d : ℕ) : (volume : Measure (Fin d → ℝ)) (unitCube d) = 1 := by
  rw [unitCube_def, volume_pi_pi]; simp

private lemma volume_halfOpenUnitCube_qmc (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (halfOpenUnitCube d) = 1 := by
  rw [halfOpenUnitCube_def, volume_pi_pi]; simp

private lemma isProbabilityMeasure_restrict_unitCube (d : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube_qmc]⟩

private lemma isProbabilityMeasure_restrict_halfOpenUnitCube (d : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Fin d → ℝ)).restrict (halfOpenUnitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_halfOpenUnitCube_qmc]⟩

private lemma halfOpenUnitCube_ae_eq_unitCube_qmc (d : ℕ) :
    halfOpenUnitCube d =ᵐ[volume] unitCube d := by
  have hsub : halfOpenUnitCube d ⊆ unitCube d := by
    rw [halfOpenUnitCube_def, unitCube_def]; exact fun x hx j hj ↦ Ico_subset_Icc_self (hx j hj)
  have hm : MeasurableSet (halfOpenUnitCube d) := by
    rw [halfOpenUnitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hv := volume_halfOpenUnitCube_qmc d
  exact ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub], by
    rw [measure_sdiff hsub hm.nullMeasurableSet (hv ▸ ENNReal.one_ne_top),
      volume_unitCube_qmc, hv, tsub_self]⟩

private lemma integral_Ico_exp_int (m : ℤ) :
    ∫ t in Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc, Complex.ofReal_one, mul_one,
      show 2 * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, zero_div]

/-- Orthonormality of the Fourier basis on `[0, 1)^d`. -/
theorem integral_halfOpenUnitCube_fourierBasisFun_mul_conj {d : ℕ} (h₁ h₂ : Fin d → ℤ) :
    ∫ x in halfOpenUnitCube d, fourierBasisFun h₁ x * star (fourierBasisFun h₂ x) =
      if h₁ = h₂ then 1 else 0 := by
  let m : Fin d → ℤ := h₁ - h₂
  let ϕ : Fin d → ℝ → ℂ := fun j t ↦ Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ))
  have hprod : ∀ x : Fin d → ℝ,
      fourierBasisFun h₁ x * star (fourierBasisFun h₂ x) = ∏ j : Fin d, ϕ j (x j) := fun x ↦ by
    dsimp only [ϕ]; rw [fourierBasisFun_def, star_fourierBasisFun, ← Complex.exp_add,
      ← Complex.exp_sum]; congr 1; simp only [m, Pi.sub_apply, Int.cast_sub]
    rw [show 2 * Real.pi * Complex.I * (∑ j : Fin d, (h₁ j : ℂ) * (x j : ℂ)) +
        -2 * Real.pi * Complex.I * (∑ j : Fin d, (h₂ j : ℂ) * (x j : ℂ)) =
        2 * Real.pi * Complex.I * ((∑ j : Fin d, (h₁ j : ℂ) * (x j : ℂ)) -
          ∑ j : Fin d, (h₂ j : ℂ) * (x j : ℂ)) by ring,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hprod]
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict (halfOpenUnitCube d) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict (halfOpenUnitCube d) = _
    rw [halfOpenUnitCube_def, Measure.restrict_pi_pi]
  rw [hmeas, MeasureTheory.integral_fintype_prod_eq_prod ϕ]; dsimp only [ϕ]
  simp_rw [integral_Ico_exp_int]
  by_cases heq : h₁ = h₂
  · subst heq; simp [m]
  · simp only [heq, ↓reduceIte]
    have hex : ∃ j : Fin d, m j ≠ 0 := by
      by_contra hall; push Not at hall; exact sub_ne_zero.mpr heq (funext hall)
    obtain ⟨j, hj⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Orthonormality of the Fourier basis on `[0, 1]^d`. -/
theorem integral_unitCube_fourierBasisFun_mul_conj {d : ℕ} (h₁ h₂ : Fin d → ℤ) :
    ∫ x in unitCube d, fourierBasisFun h₁ x * star (fourierBasisFun h₂ x) =
      if h₁ = h₂ then 1 else 0 := by
  rw [← setIntegral_congr_set (halfOpenUnitCube_ae_eq_unitCube_qmc d)]
  exact integral_halfOpenUnitCube_fourierBasisFun_mul_conj h₁ h₂

/-- The `h`-th Fourier coefficient `∫_{[0, 1]^d} f(x) exp(-2πi h · x) dx` on `[0, 1]^d`. -/
noncomputable def fourierCoeffCube {d : ℕ} (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) : ℂ :=
  ∫ x in unitCube d,
    f x * Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ))

lemma fourierCoeffCube_def {d : ℕ} (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) :
    fourierCoeffCube f h = ∫ x in unitCube d,
      f x * Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) := rfl

/-- Representation of `fourierCoeffCube f h` against `star (fourierBasisFun h x)`. -/
lemma fourierCoeffCube_eq_integral_mul_star {d : ℕ} (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) :
    fourierCoeffCube f h = ∫ x in unitCube d, f x * star (fourierBasisFun h x) := by
  simp_rw [fourierCoeffCube_def, star_fourierBasisFun]

/-- Equivalence of `fourierCoeffCube` over `unitCube d` and `halfOpenUnitCube d`. -/
theorem fourierCoeffCube_eq_integral_halfOpenUnitCube {d : ℕ} (f : (Fin d → ℝ) → ℂ)
    (h : Fin d → ℤ) :
    fourierCoeffCube f h = ∫ x in halfOpenUnitCube d,
      f x * Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) := by
  rw [fourierCoeffCube_def, setIntegral_congr_set (halfOpenUnitCube_ae_eq_unitCube_qmc d)]

@[simp, grind =] lemma fourierCoeffCube_zero {d : ℕ} (h : Fin d → ℤ) :
    fourierCoeffCube (0 : (Fin d → ℝ) → ℂ) h = 0 := by simp [fourierCoeffCube_def]

/-- Homogeneity of `fourierCoeffCube` under scalar multiplication. -/
lemma fourierCoeffCube_const_mul {d : ℕ} (c : ℂ) (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) :
    fourierCoeffCube (fun x ↦ c * f x) h = c * fourierCoeffCube f h := by
  rw [fourierCoeffCube_def, fourierCoeffCube_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_assoc _ _ _)

private lemma integrableOn_mul_star_fourierBasisFun {d : ℕ} {g : (Fin d → ℝ) → ℂ}
    (hg : IntegrableOn g (unitCube d)) (h : Fin d → ℤ) :
    IntegrableOn (fun x ↦ g x * star (fourierBasisFun h x)) (unitCube d) :=
  hg.norm.mono'
    (hg.aestronglyMeasurable.mul (continuous_fourierBasisFun h).star.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [norm_mul, norm_star, norm_fourierBasisFun, mul_one])

/-- Additivity of `fourierCoeffCube` for integrable functions on `unitCube d`. -/
lemma fourierCoeffCube_add {d : ℕ} {f₁ f₂ : (Fin d → ℝ) → ℂ}
    (hf₁ : IntegrableOn f₁ (unitCube d)) (hf₂ : IntegrableOn f₂ (unitCube d)) (h : Fin d → ℤ) :
    fourierCoeffCube (fun x ↦ f₁ x + f₂ x) h = fourierCoeffCube f₁ h + fourierCoeffCube f₂ h := by
  simp_rw [fourierCoeffCube_eq_integral_mul_star, add_mul]
  exact integral_add (integrableOn_mul_star_fourierBasisFun hf₁ h)
    (integrableOn_mul_star_fourierBasisFun hf₂ h)

/-- Trigonometric polynomial `∑_{h ∈ A} c(h) exp(2πi h · x)` supported on `A ⊆ ℤ^d`. -/
noncomputable def trigPoly {d : ℕ} (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (x : Fin d → ℝ) : ℂ := ∑ h ∈ A, c h * fourierBasisFun h x

lemma trigPoly_def {d : ℕ} (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    trigPoly A c x = ∑ h ∈ A, c h * fourierBasisFun h x := rfl

@[simp, grind =] lemma trigPoly_empty {d : ℕ} (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    trigPoly ∅ c x = 0 := by simp [trigPoly_def]

/-! ### 2. `L^2` Fourier basis vectors on `[0, 1]^d` and `[0, 1)^d` -/

/-- Square-integrability of `fourierBasisFun h` on `[0, 1]^d`. -/
lemma memLp_fourierBasisFun {d : ℕ} (h : Fin d → ℤ) :
    MemLp (fourierBasisFun h) 2 (volume.restrict (unitCube d)) := by
  have hprob := isProbabilityMeasure_restrict_unitCube d
  exact MemLp.of_bound (continuous_fourierBasisFun h).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_fourierBasisFun h x).le)

/-- The `h`-th Fourier basis element in `L^2([0, 1]^d)`. -/
noncomputable def fourierBasisLp {d : ℕ} (h : Fin d → ℤ) :
    Lp ℂ 2 (volume.restrict (unitCube d)) := (memLp_fourierBasisFun h).toLp (fourierBasisFun h)

/-- `fourierBasisLp h` agrees almost everywhere on `unitCube d` with `fourierBasisFun h`. -/
theorem coeFn_fourierBasisLp {d : ℕ} (h : Fin d → ℤ) :
    (fourierBasisLp h : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (unitCube d)] fourierBasisFun h :=
  (memLp_fourierBasisFun h).coeFn_toLp

/-- `L^2([0, 1]^d)` inner product of two Fourier basis vectors. -/
theorem inner_fourierBasisLp {d : ℕ} (h₁ h₂ : Fin d → ℤ) :
    ⟪fourierBasisLp h₁, fourierBasisLp h₂⟫_ℂ = if h₁ = h₂ then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(fourierBasisLp h₁ : (Fin d → ℝ) → ℂ) x,
      (fourierBasisLp h₂ : (Fin d → ℝ) → ℂ) x⟫_ℂ) =ᵐ[volume.restrict (unitCube d)]
      fun x ↦ fourierBasisFun h₂ x * star (fourierBasisFun h₁ x) := by
    filter_upwards [coeFn_fourierBasisLp h₁, coeFn_fourierBasisLp h₂] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply]; rfl
  rw [integral_congr_ae hae, integral_unitCube_fourierBasisFun_mul_conj]
  by_cases h : h₁ = h₂ <;> simp [h, eq_comm]

/-- The family `fourierBasisLp` is orthonormal in `L^2([0, 1]^d)`. -/
theorem orthonormal_fourierBasisLp {d : ℕ} : Orthonormal ℂ (fourierBasisLp (d := d)) :=
  orthonormal_iff_ite.mpr inner_fourierBasisLp

/-- Trigonometric polynomial `∑_{h ∈ A} c(h) • fourierBasisLp h` in `L^2([0, 1]^d)`. -/
noncomputable def trigPolyLp {d : ℕ} (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    Lp ℂ 2 (volume.restrict (unitCube d)) := ∑ h ∈ A, c h • fourierBasisLp h

lemma trigPolyLp_def {d : ℕ} (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    trigPolyLp A c = ∑ h ∈ A, c h • fourierBasisLp h := rfl

/-- `trigPolyLp A c` agrees almost everywhere on `unitCube d` with `trigPoly A c`. -/
theorem coeFn_trigPolyLp {d : ℕ} (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (trigPolyLp A c : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (unitCube d)] trigPoly A c := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [trigPolyLp_def, Finset.sum_empty, show trigPoly ∅ c = 0 from funext (trigPoly_empty c)]
    exact Lp.coeFn_zero ℂ 2 (volume.restrict (unitCube d))
  | insert h₀ B hh₀ ih =>
    rw [trigPolyLp_def, Finset.sum_insert hh₀, ← trigPolyLp_def]
    filter_upwards [Lp.coeFn_add (c h₀ • fourierBasisLp h₀) (trigPolyLp B c),
      Lp.coeFn_smul (c h₀) (fourierBasisLp h₀), coeFn_fourierBasisLp h₀, ih] with x hadd hsmul hb ht
    change ((c h₀ • fourierBasisLp h₀ + trigPolyLp B c : Lp ℂ 2 _) : (Fin d → ℝ) → ℂ) x = _
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hb, ht]
    simp [trigPoly_def, Finset.sum_insert hh₀]

/-- Square-integrability of `fourierBasisFun h` on `[0, 1)^d`. -/
lemma memLp_fourierBasisFun_halfOpen {d : ℕ} (h : Fin d → ℤ) :
    MemLp (fourierBasisFun h) 2 (volume.restrict (halfOpenUnitCube d)) := by
  have hprob := isProbabilityMeasure_restrict_halfOpenUnitCube d
  exact MemLp.of_bound (continuous_fourierBasisFun h).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_fourierBasisFun h x).le)

/-- The `h`-th Fourier basis element in `L^2([0, 1)^d)`. -/
noncomputable def fourierBasisLpHalfOpen {d : ℕ} (h : Fin d → ℤ) :
    Lp ℂ 2 (volume.restrict (halfOpenUnitCube d)) :=
  (memLp_fourierBasisFun_halfOpen h).toLp (fourierBasisFun h)

/-- `fourierBasisLpHalfOpen h` agrees almost everywhere on `halfOpenUnitCube d` with
`fourierBasisFun h`. -/
theorem coeFn_fourierBasisLpHalfOpen {d : ℕ} (h : Fin d → ℤ) :
    (fourierBasisLpHalfOpen h : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (halfOpenUnitCube d)]
      fourierBasisFun h :=
  (memLp_fourierBasisFun_halfOpen h).coeFn_toLp

/-- `L^2([0, 1)^d)` inner product of two Fourier basis vectors. -/
theorem inner_fourierBasisLpHalfOpen {d : ℕ} (h₁ h₂ : Fin d → ℤ) :
    ⟪fourierBasisLpHalfOpen h₁, fourierBasisLpHalfOpen h₂⟫_ℂ = if h₁ = h₂ then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(fourierBasisLpHalfOpen h₁ : (Fin d → ℝ) → ℂ) x,
      (fourierBasisLpHalfOpen h₂ : (Fin d → ℝ) → ℂ) x⟫_ℂ) =ᵐ[volume.restrict (halfOpenUnitCube d)]
      fun x ↦ fourierBasisFun h₂ x * star (fourierBasisFun h₁ x) := by
    filter_upwards [coeFn_fourierBasisLpHalfOpen h₁, coeFn_fourierBasisLpHalfOpen h₂]
      with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply]; rfl
  rw [integral_congr_ae hae, integral_halfOpenUnitCube_fourierBasisFun_mul_conj]
  by_cases h : h₁ = h₂ <;> simp [h, eq_comm]

/-- The family `fourierBasisLpHalfOpen` is orthonormal in `L^2([0, 1)^d)`. -/
theorem orthonormal_fourierBasisLpHalfOpen {d : ℕ} :
    Orthonormal ℂ (fourierBasisLpHalfOpen (d := d)) :=
  orthonormal_iff_ite.mpr inner_fourierBasisLpHalfOpen

private lemma inner_fourierBasisLp_eq_fourierCoeffCube {d : ℕ}
    (f : Lp ℂ 2 (volume.restrict (unitCube d))) (h : Fin d → ℤ) :
    ⟪fourierBasisLp h, f⟫_ℂ = fourierCoeffCube f h := by
  rw [L2.inner_def, fourierCoeffCube_eq_integral_mul_star]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierBasisLp h] with x hx
  rw [hx, RCLike.inner_apply]; rfl

private lemma inner_fourierBasisLpHalfOpen_eq_fourierCoeffCube {d : ℕ}
    (f : Lp ℂ 2 (volume.restrict (halfOpenUnitCube d))) (h : Fin d → ℤ) :
    ⟪fourierBasisLpHalfOpen h, f⟫_ℂ = fourierCoeffCube f h := by
  rw [L2.inner_def, fourierCoeffCube_eq_integral_halfOpenUnitCube]
  simp_rw [← star_fourierBasisFun]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierBasisLpHalfOpen h] with x hx
  rw [hx, RCLike.inner_apply]; rfl

/-! ### 3. Complete `HilbertBasis` structures via `UnitAddTorus` -/

end QMC

end

namespace QMC

section TorusBridge

noncomputable local instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle (T := (1 : ℝ))⟩

local instance instIsAddHaarMeasureUnitAddCircle :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))

local instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))

private lemma piIoc_ae_eq_unitCube (d : ℕ) :
    {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) ((0 : ℝ) + 1)} =ᵐ[volume] unitCube d := by
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) ((0 : ℝ) + 1)}
  have hpi : S = Set.pi Set.univ fun _ : Fin d ↦ Ioc (0 : ℝ) 1 := by ext x; simp [S]
  have hsub : S ⊆ unitCube d := by
    rw [hpi, unitCube_def]; exact fun x hx j hj ↦ Ioc_subset_Icc_self (hx j hj)
  have hm : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hv : (volume : Measure (Fin d → ℝ)) S = 1 := by rw [hpi, volume_pi_pi]; simp
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · change volume (S \ unitCube d) = 0
    rw [sdiff_eq_empty.mpr hsub, measure_empty]
  · rw [measure_sdiff hsub hm.nullMeasurableSet (hv ▸ ENNReal.one_ne_top),
      volume_unitCube_qmc, hv, tsub_self]

private lemma measurePreserving_torusToUnitCube (d : ℕ) :
    MeasurePreserving
      (Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (0 : ℝ)))
      (volume : Measure (UnitAddTorus (Fin d)))
      ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) := by
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) ((0 : ℝ) + 1)}
  have hm : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hmp_sub : MeasurePreserving (Subtype.val : S → (Fin d → ℝ))
      (Measure.comap Subtype.val volume) (volume.restrict S) :=
    ⟨measurable_subtypeVal, map_comap_subtypeVal hm volume⟩
  have hmp := hmp_sub.comp (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin d ↦ (0 : ℝ)))
  rwa [Measure.restrict_congr_set (piIoc_ae_eq_unitCube d)] at hmp

private lemma mFourier_neg_eq_star_fourierBasisFun {d : ℕ} (h : Fin d → ℤ)
    (t : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (-h) t =
      star (fourierBasisFun h
        ((Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (0 : ℝ))) t)) := by
  let b : Fin d → ℝ := fun _ ↦ 0
  let y := UnitAddTorus.measurableEquivPiIoc b t
  have hy : ∀ j : Fin d, (y.val j : UnitAddCircle) = t j := fun j ↦ by
    have hsymm := (UnitAddTorus.measurableEquivPiIoc b).symm_apply_apply t
    exact congrFun hsymm j
  change (∏ j : Fin d, AddCircle.fourier ((-h) j) (t j)) = star (fourierBasisFun h y.val)
  have hterm : ∀ j : Fin d, AddCircle.fourier ((-h) j) (t j) =
      Complex.exp (-2 * Real.pi * Complex.I * ((h j : ℂ) * (y.val j : ℂ))) := fun j ↦ by
    rw [← hy j, AddCircle.fourier_coe_apply]
    simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_one, div_one]
    congr 1; ring
  simp_rw [hterm, ← Complex.exp_sum, ← Finset.mul_sum, star_fourierBasisFun]

private lemma eq_zero_of_fourierCoeffCube_eq_zero {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hμ : μ = volume.restrict (unitCube d)) (f : Lp ℂ 2 μ)
    (hf : ∀ h : Fin d → ℤ, fourierCoeffCube f h = 0) : f = 0 := by
  let e : UnitAddTorus (Fin d) → (Fin d → ℝ) :=
    Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (0 : ℝ))
  have he : MeasurePreserving e volume μ := hμ ▸ measurePreserving_torusToUnitCube d
  let g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := Lp.compMeasurePreserving e he f
  have hrepr : UnitAddTorus.mFourierBasis.repr g = 0 := by
    ext h
    rw [FunLike.coe_zero, Pi.zero_apply, UnitAddTorus.mFourierBasis_repr]
    change ∫ t : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-h) t • (g : _ → ℂ) t = 0
    let φ : (Fin d → ℝ) → ℂ := fun x ↦ (f : (Fin d → ℝ) → ℂ) x * star (fourierBasisFun h x)
    have hae : (fun t : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-h) t • (g : _ → ℂ) t) =ᵐ[
        volume] fun t ↦ φ (e t) := by
      filter_upwards [Lp.coeFn_compMeasurePreserving f he] with t ht
      rw [smul_eq_mul, ht, Function.comp_apply, mFourier_neg_eq_star_fourierBasisFun h t, mul_comm]
    rw [integral_congr_ae hae]
    have hφ : AEStronglyMeasurable φ (Measure.map e volume) := by
      rw [he.map_eq]
      exact (Lp.aestronglyMeasurable f).mul (continuous_fourierBasisFun h).star.aestronglyMeasurable
    rw [← integral_map he.measurable.aemeasurable hφ, he.map_eq, hμ]
    dsimp only [φ]
    rw [← fourierCoeffCube_eq_integral_mul_star]
    exact hf h
  have hg0 : Lp.compMeasurePreserving e he f = 0 :=
    (LinearIsometryEquiv.map_eq_zero_iff _).mp hrepr
  exact norm_eq_zero.mp (by rw [← Lp.norm_compMeasurePreserving f he, hg0, norm_zero])

end TorusBridge

end QMC

@[expose] public section

namespace QMC

/-- The span of `fourierBasisLp` has trivial orthogonal complement in `L^2([0, 1]^d; ℂ)`. -/
theorem orthogonal_span_fourierBasisLp_eq_bot (d : ℕ) :
    (Submodule.span ℂ (Set.range (fourierBasisLp (d := d))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  refine eq_zero_of_fourierCoeffCube_eq_zero rfl f fun h ↦ ?_
  rw [← inner_fourierBasisLp_eq_fourierCoeffCube]
  exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨h, rfl⟩)

/-- The span of `fourierBasisLpHalfOpen` has trivial orthogonal complement in `L^2([0, 1)^d; ℂ)`. -/
theorem orthogonal_span_fourierBasisLpHalfOpen_eq_bot (d : ℕ) :
    (Submodule.span ℂ (Set.range (fourierBasisLpHalfOpen (d := d))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  refine eq_zero_of_fourierCoeffCube_eq_zero
    (Measure.restrict_congr_set (halfOpenUnitCube_ae_eq_unitCube_qmc d)) f fun h ↦ ?_
  rw [← inner_fourierBasisLpHalfOpen_eq_fourierCoeffCube]
  exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨h, rfl⟩)

/-- Complete `ℤ^d`-indexed Fourier `HilbertBasis` of `L^2([0, 1]^d; ℂ)`. -/
noncomputable def fourierHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume.restrict (unitCube d))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fourierBasisLp
    (orthogonal_span_fourierBasisLp_eq_bot d)

/-- Coercion of `fourierHilbertBasis d` to `ℤ^d → L^2([0, 1]^d; ℂ)` is `fourierBasisLp`. -/
@[simp] theorem coe_fourierHilbertBasis (d : ℕ) :
    ⇑(fourierHilbertBasis d) = fourierBasisLp (d := d) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Coordinates of `f ∈ L^2([0, 1]^d; ℂ)` in `fourierHilbertBasis d` are `fourierCoeffCube f`. -/
theorem fourierHilbertBasis_repr {d : ℕ} (f : Lp ℂ 2 (volume.restrict (unitCube d)))
    (h : Fin d → ℤ) :
    (fourierHilbertBasis d).repr f h = fourierCoeffCube f h := by
  rw [HilbertBasis.repr_apply_apply, coe_fourierHilbertBasis,
    inner_fourierBasisLp_eq_fourierCoeffCube]

/-- Complete `ℤ^d`-indexed Fourier `HilbertBasis` of `L^2([0, 1)^d; ℂ)`. -/
noncomputable def fourierHilbertBasisHalfOpen (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume.restrict (halfOpenUnitCube d))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fourierBasisLpHalfOpen
    (orthogonal_span_fourierBasisLpHalfOpen_eq_bot d)

/-- Coercion of `fourierHilbertBasisHalfOpen d` to `ℤ^d → L^2([0, 1)^d; ℂ)` is
`fourierBasisLpHalfOpen`. -/
@[simp] theorem coe_fourierHilbertBasisHalfOpen (d : ℕ) :
    ⇑(fourierHilbertBasisHalfOpen d) = fourierBasisLpHalfOpen (d := d) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Coordinates of `f ∈ L^2([0, 1)^d; ℂ)` in `fourierHilbertBasisHalfOpen d` are
`fourierCoeffCube f`. -/
theorem fourierHilbertBasisHalfOpen_repr {d : ℕ}
    (f : Lp ℂ 2 (volume.restrict (halfOpenUnitCube d))) (h : Fin d → ℤ) :
    (fourierHilbertBasisHalfOpen d).repr f h = fourierCoeffCube f h := by
  rw [HilbertBasis.repr_apply_apply, coe_fourierHilbertBasisHalfOpen,
    inner_fourierBasisLpHalfOpen_eq_fourierCoeffCube]

/-! ### 4. Unconditional `L^2` Parseval identities and trigonometric polynomial decompositions -/

/-- Unconditional `L^2([0, 1]^d)` Fourier series expansion `f = ∑_{h ∈ ℤ^d} f̂(h) e_h`. -/
theorem hasSum_fourierCoeffCube_smul_fourierBasisLp {d : ℕ}
    (f : Lp ℂ 2 (volume.restrict (unitCube d))) :
    HasSum (fun h : Fin d → ℤ ↦ fourierCoeffCube f h • fourierBasisLp h) f := by
  simpa only [← coe_fourierHilbertBasis, fourierHilbertBasis_repr] using
    (fourierHilbertBasis d).hasSum_repr f

/-- Parseval identity (`HasSum` form) for `f ∈ L^2([0, 1]^d; ℂ)`:
`∑_{h ∈ ℤ^d} ‖fourierCoeffCube f h‖^2 = ‖f‖^2`. -/
theorem hasSum_norm_fourierCoeffCube_sq {d : ℕ}
    (f : Lp ℂ 2 (volume.restrict (unitCube d))) :
    HasSum (fun h : Fin d → ℤ ↦ ‖fourierCoeffCube f h‖ ^ 2) (‖f‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hsum := lp.hasSum_norm hp ((fourierHilbertBasis d).repr f)
  rw [LinearIsometryEquiv.norm_map] at hsum
  convert hsum using 1
  · ext h; rw [fourierHilbertBasis_repr]; norm_cast
  · norm_cast

/-- Square-summability of the Fourier coefficients of any `f ∈ L^2([0, 1]^d; ℂ)`. -/
theorem summable_norm_fourierCoeffCube_sq {d : ℕ}
    (f : Lp ℂ 2 (volume.restrict (unitCube d))) :
    Summable fun h : Fin d → ℤ ↦ ‖fourierCoeffCube f h‖ ^ 2 :=
  (hasSum_norm_fourierCoeffCube_sq f).summable

/-- Parseval identity (`tsum` form) `‖f‖^2 = ∑'_{h ∈ ℤ^d} ‖fourierCoeffCube f h‖^2` for
`f ∈ L^2([0, 1]^d; ℂ)`. -/
theorem norm_sq_eq_tsum_fourierCoeffCube_L2 {d : ℕ}
    (f : Lp ℂ 2 (volume.restrict (unitCube d))) :
    ‖f‖ ^ 2 = ∑' h : Fin d → ℤ, ‖fourierCoeffCube f h‖ ^ 2 :=
  (hasSum_norm_fourierCoeffCube_sq f).tsum_eq.symm

/-- Cube Fourier coefficients of an `L^2([0, 1]^d)` trigonometric polynomial `trigPolyLp A c`. -/
theorem fourierCoeffCube_trigPolyLp {d : ℕ} (A : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (h : Fin d → ℤ) :
    fourierCoeffCube (trigPolyLp A c) h = if h ∈ A then c h else 0 := by
  rw [← fourierHilbertBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierHilbertBasis,
    trigPolyLp_def, inner_sum]
  have hterm : ∀ k ∈ A,
      ⟪fourierBasisLp h, c k • fourierBasisLp k⟫_ℂ = if h = k then c k else 0 := fun k _ ↦ by
    rw [inner_smul_right, inner_fourierBasisLp]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

/-- Exact `L^2([0, 1]^d)` Parseval decomposition of the approximation error `f - trigPolyLp A c`
into in-set coefficient error on `A` and tail energy outside `A`. -/
theorem norm_sub_trigPolyLp_sq {d : ℕ} (f : Lp ℂ 2 (volume.restrict (unitCube d)))
    (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ‖f - trigPolyLp A c‖ ^ 2 =
      (∑ h ∈ A, ‖fourierCoeffCube f h - c h‖ ^ 2) +
        ∑' h : {h : Fin d → ℤ // h ∉ A}, ‖fourierCoeffCube f h.val‖ ^ 2 := by
  have hsub_coeff : ∀ h : Fin d → ℤ,
      fourierCoeffCube (f - trigPolyLp A c) h =
        fourierCoeffCube f h - if h ∈ A then c h else 0 := fun h ↦ by
    rw [← fourierHilbertBasis_repr, map_sub, FunLike.coe_sub, Pi.sub_apply,
      fourierHilbertBasis_repr, fourierHilbertBasis_repr, fourierCoeffCube_trigPolyLp]
  have hs := hasSum_norm_fourierCoeffCube_sq (f - trigPolyLp A c)
  have hcompl := (A.hasSum_iff_compl.mp hs).tsum_eq
  have hsplit : ‖f - trigPolyLp A c‖ ^ 2 =
      (∑ h ∈ A, ‖fourierCoeffCube (f - trigPolyLp A c) h‖ ^ 2) +
        ∑' h : {h : Fin d → ℤ // h ∉ A}, ‖fourierCoeffCube (f - trigPolyLp A c) h.val‖ ^ 2 := by
    linarith
  rw [hsplit]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun h hh ↦ by simp only [hsub_coeff h, hh, ↓reduceIte])
    (tsum_congr fun h ↦ by simp only [hsub_coeff h.val, h.property, ↓reduceIte, sub_zero])

/-- Equivalent `L^2([0, 1]^d)` Parseval error identity expressing `‖f - trigPolyLp A c‖^2` in
terms of `‖f‖^2 - ∑_{h ∈ A} ‖fourierCoeffCube f h‖^2`. -/
theorem norm_sub_trigPolyLp_sq_eq_norm_sq_sub {d : ℕ}
    (f : Lp ℂ 2 (volume.restrict (unitCube d))) (A : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    ‖f - trigPolyLp A c‖ ^ 2 =
      ‖f‖ ^ 2 - (∑ h ∈ A, ‖fourierCoeffCube f h‖ ^ 2) +
        ∑ h ∈ A, ‖c h - fourierCoeffCube f h‖ ^ 2 := by
  have htail := (A.hasSum_iff_compl.mp (hasSum_norm_fourierCoeffCube_sq f)).tsum_eq
  have hrev : (∑ h ∈ A, ‖fourierCoeffCube f h - c h‖ ^ 2) =
      ∑ h ∈ A, ‖c h - fourierCoeffCube f h‖ ^ 2 :=
    Finset.sum_congr rfl fun h _ ↦ by rw [norm_sub_rev]
  rw [norm_sub_trigPolyLp_sq, htail, hrev]; ring

/-! ### 5. Continuous periodic Fourier uniqueness on `[0, 1]^d` and `ℝ^d` -/

private lemma isCompact_unitCube_qmc (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurableSet_unitCube_qmc (d : ℕ) : MeasurableSet (unitCube d) := by
  rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma unitCube_subset_closure_interior (d : ℕ) :
    unitCube d ⊆ closure (interior (unitCube d)) := by
  rw [unitCube_def, interior_pi_set Set.finite_univ, closure_pi_set]
  intro x hx j hj
  rw [interior_Icc, closure_Ioo zero_ne_one]
  exact hx j hj

/-- Two continuous functions on `ℝ^d` with identical cube Fourier coefficients agree everywhere on
`[0, 1]^d` (valid in every dimension `d : ℕ`, including `d = 0`). -/
theorem eqOn_unitCube_of_continuous_fourierCoeffCube_eq {d : ℕ} {u v : (Fin d → ℝ) → ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (hcoeff : ∀ h : Fin d → ℤ, fourierCoeffCube u h = fourierCoeffCube v h) :
    Set.EqOn u v (unitCube d) := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_restrict_unitCube d
  let w : (Fin d → ℝ) → ℂ := u - v
  have hw : Continuous w := hu.sub hv
  obtain ⟨C, hC⟩ := (isCompact_unitCube_qmc d).exists_bound_of_continuousOn hw.continuousOn
  have hw_lp : MemLp w 2 μ :=
    MemLp.of_bound hw.aestronglyMeasurable C
      ((ae_restrict_iff' (measurableSet_unitCube_qmc d)).mpr (ae_of_all _ hC))
  let W : Lp ℂ 2 μ := hw_lp.toLp w
  have hu_int : IntegrableOn u (unitCube d) :=
    hu.continuousOn.integrableOn_compact (isCompact_unitCube_qmc d)
  have hv_int : IntegrableOn v (unitCube d) :=
    hv.continuousOn.integrableOn_compact (isCompact_unitCube_qmc d)
  have hW_coeff : ∀ h : Fin d → ℤ, fourierCoeffCube W h = 0 := fun h ↦ by
    have hae : (fun x ↦ (W : (Fin d → ℝ) → ℂ) x * star (fourierBasisFun h x)) =ᵐ[μ]
        fun x ↦ u x * star (fourierBasisFun h x) - v x * star (fourierBasisFun h x) := by
      filter_upwards [hw_lp.coeFn_toLp] with x hx
      rw [hx]; dsimp only [w, Pi.sub_apply]; ring
    rw [fourierCoeffCube_eq_integral_mul_star, integral_congr_ae hae,
      integral_sub (integrableOn_mul_star_fourierBasisFun hu_int h)
        (integrableOn_mul_star_fourierBasisFun hv_int h),
      ← fourierCoeffCube_eq_integral_mul_star, ← fourierCoeffCube_eq_integral_mul_star,
      hcoeff h, sub_self]
  have hW0 : hw_lp.toLp w = 0 := eq_zero_of_fourierCoeffCube_eq_zero rfl W hW_coeff
  have hw_ae : w =ᵐ[μ] (0 : (Fin d → ℝ) → ℂ) := by
    filter_upwards [hw_lp.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with x hwx h0
    rw [← hwx, hW0, h0]
  have hw_eqOn : Set.EqOn w 0 (unitCube d) :=
    Measure.eqOn_of_ae_eq hw_ae hw.continuousOn continuousOn_const
      (unitCube_subset_closure_interior d)
  intro x hx
  exact sub_eq_zero.mp (hw_eqOn hx)

/-- Two continuous functions on `ℝ^d` that are invariant under coordinatewise `Int.fract` and have
identical cube Fourier coefficients are equal everywhere on `ℝ^d`. -/
theorem eq_of_continuous_fract_fourierCoeffCube_eq {d : ℕ} {u v : (Fin d → ℝ) → ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (hu_per : ∀ x, u (fun j ↦ Int.fract (x j)) = u x)
    (hv_per : ∀ x, v (fun j ↦ Int.fract (x j)) = v x)
    (hcoeff : ∀ h : Fin d → ℤ, fourierCoeffCube u h = fourierCoeffCube v h) : u = v := by
  have heq := eqOn_unitCube_of_continuous_fourierCoeffCube_eq hu hv hcoeff
  ext x
  have hmem : (fun j : Fin d ↦ Int.fract (x j)) ∈ unitCube d := by
    rw [unitCube_def]; exact fun _ _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [← hu_per x, ← hv_per x]
  exact heq hmem

/-- Two continuous coordinatewise `1`-periodic functions on `ℝ^d` with identical cube Fourier
coefficients are equal everywhere on `ℝ^d`. -/
theorem eq_of_continuous_periodic_fourierCoeffCube_eq {d : ℕ} {u v : (Fin d → ℝ) → ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (hu_per : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ), u (x + fun j ↦ (m j : ℝ)) = u x)
    (hv_per : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ), v (x + fun j ↦ (m j : ℝ)) = v x)
    (hcoeff : ∀ h : Fin d → ℤ, fourierCoeffCube u h = fourierCoeffCube v h) : u = v :=
  eq_of_continuous_fract_fourierCoeffCube_eq hu hv
    (fun x ↦ by rw [fract_vec_eq_add_neg_floor]; exact hu_per x _)
    (fun x ↦ by rw [fract_vec_eq_add_neg_floor]; exact hv_per x _)
    hcoeff

end QMC
