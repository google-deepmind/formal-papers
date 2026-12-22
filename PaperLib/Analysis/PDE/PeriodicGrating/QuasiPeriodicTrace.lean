module

public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Quasi-Periodic Trace Spaces and Dirichlet-to-Neumann Boundary Operator

Quasi-periodic Fourier-mode trace theory and exterior Dirichlet-to-Neumann (DtN) boundary operators
for the two-dimensional Helmholtz equation on periodic grating geometries of period `Λ > 0` and
quasi-momentum `α ∈ ℝ`:

1. **Quasi-periodic frequencies and Rayleigh propagation constants** (`PeriodicGrating.quasiFreq`,
   `PeriodicGrating.rayleighBeta`, `PeriodicGrating.evanescentModes`): shifted Fourier wavenumbers
   `α_n = α + (2π / Λ) n`, square-root branch `β_n` with `β_n² = κ² - α_n²`, dissipative real and
   imaginary parts of `-i β_n`, linear Sobolev-weight growth `‖β_n‖ ≤ C (1 + |n|)`, and high-order
   exponential decay `‖exp(i β_n d)‖ ≤ exp((B - c |n|) d)` and modewise evanescent lower bounds.
2. **Continuous Dirichlet-to-Neumann operator and sesquilinear boundary form**
   (`PeriodicGrating.gratingDtN`, `PeriodicGrating.gratingDtNForm`): continuous Fourier multiplier
   `H^s →L[ℂ] H^{s - 1}` with symbol `i β_n`, continuous sesquilinear form on `H^{1/2}` with symbol
   `Λ (-i β_n)`, nonnegativity of its real part, and exact radiative imaginary-part identity.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PeriodicGrating.quasiFreq`, `PeriodicGrating.rayleighBeta`, `PeriodicGrating.evanescentModes`:
  quasi-periodic frequencies, Rayleigh vertical wavenumbers, and evanescent mode index set.
- `PeriodicGrating.rayleighBeta_sq`, `PeriodicGrating.norm_sq_rayleighBeta_of_abs_le`,
  `PeriodicGrating.re_neg_I_mul_rayleighBeta_nonneg`, `PeriodicGrating.abs_quasiFreq_le_weight`,
  `PeriodicGrating.norm_rayleighBeta_le_weight`, `PeriodicGrating.exists_evanescent_exp_bound`,
  `PeriodicGrating.exists_pos_im_rayleighBeta_div_weight`: dispersion relation, accretivity,
  Sobolev symbol bounds, and evanescent exponential decay.
- `PeriodicGrating.gratingDtN`, `PeriodicGrating.coeff_gratingDtN`,
  `PeriodicGrating.gratingDtNForm`, `PeriodicGrating.re_gratingDtNForm_self_nonneg`,
  `PeriodicGrating.im_gratingDtNForm_self_eq`: continuous DtN operator and sesquilinear form.

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Complex Filter
open scoped ENNReal Topology

/-! ### 1. Quasi-Periodic Frequencies and Rayleigh Propagation Constants -/

/-- The `n`-th quasi-periodic tangential wavenumber `α_n = α + (2π / Λ) n` associated with
period `Λ` and quasi-momentum `α`. -/
def quasiFreq (Λ α : ℝ) (n : ℤ) : ℝ :=
  α + 2 * Real.pi / Λ * (n : ℝ)

/-- Unapplied definitional equality for `quasiFreq`. -/
theorem quasiFreq_def (Λ α : ℝ) :
    quasiFreq Λ α = fun n : ℤ ↦ α + 2 * Real.pi / Λ * (n : ℝ) := by rfl

@[simp, grind =]
theorem quasiFreq_apply (Λ α : ℝ) (n : ℤ) :
    quasiFreq Λ α n = α + 2 * Real.pi / Λ * (n : ℝ) := by rfl

/-- Zeroth diffraction order `α_0 = α`. -/
theorem quasiFreq_zero (Λ α : ℝ) : quasiFreq Λ α 0 = α := by
  simp [quasiFreq]

/-- Period-scaling identity `α_n Λ = α Λ + 2π n` for `Λ ≠ 0`. -/
theorem quasiFreq_period {Λ : ℝ} (hΛ : Λ ≠ 0) (α : ℝ) (n : ℤ) :
    quasiFreq Λ α n * Λ = α * Λ + 2 * Real.pi * (n : ℝ) := by
  rw [quasiFreq_apply]
  field_simp [hΛ]

/-- Upward-propagating and evanescent Rayleigh vertical wavenumber
`β_n = √(κ² - α_n²)` when `|α_n| ≤ |κ|` and `β_n = i √(α_n² - κ²)` when `|κ| < |α_n|`.
Note: for nonnegative physical wavenumbers `κ ≥ 0`, `|κ| = κ`, while using `|κ|` ensures the
dispersion relation `β_n² = κ² - α_n²` holds unconditionally for all real `κ`. -/
def rayleighBeta (Λ α κ : ℝ) (n : ℤ) : ℂ :=
  if |quasiFreq Λ α n| ≤ |κ| then
    (Real.sqrt (κ ^ 2 - quasiFreq Λ α n ^ 2) : ℂ)
  else
    Complex.I * (Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) : ℂ)

/-- Unapplied definitional equality for `rayleighBeta`. -/
theorem rayleighBeta_def (Λ α κ : ℝ) :
    rayleighBeta Λ α κ = fun n : ℤ ↦
      if |quasiFreq Λ α n| ≤ |κ| then
        (Real.sqrt (κ ^ 2 - quasiFreq Λ α n ^ 2) : ℂ)
      else
        Complex.I * (Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) : ℂ) := by rfl

/-- The set of evanescent diffraction orders `{n ∈ ℤ | κ < |α_n|}`. -/
def evanescentModes (Λ α κ : ℝ) : Set ℤ :=
  {n : ℤ | κ < |quasiFreq Λ α n|}

/-- Unapplied definitional equality for `evanescentModes`. -/
theorem evanescentModes_def (Λ α κ : ℝ) :
    evanescentModes Λ α κ = {n : ℤ | κ < |quasiFreq Λ α n|} := by rfl

@[simp, grind =]
theorem mem_evanescentModes_iff {Λ α κ : ℝ} {n : ℤ} :
    n ∈ evanescentModes Λ α κ ↔ κ < |quasiFreq Λ α n| := by rfl

/-- Evaluation of `rayleighBeta` when `|α_n| ≤ |κ|`. -/
theorem rayleighBeta_of_abs_le {Λ α κ : ℝ} {n : ℤ} (h : |quasiFreq Λ α n| ≤ |κ|) :
    rayleighBeta Λ α κ n = (Real.sqrt (κ ^ 2 - quasiFreq Λ α n ^ 2) : ℂ) :=
  ite_eq_left_iff.mpr fun hc ↦ absurd h hc

/-- Evaluation of `rayleighBeta` on propagating/grazing modes `|α_n| ≤ κ` (which implies `κ ≥ 0`
and hence `|κ| = κ`). -/
theorem rayleighBeta_of_le {Λ α κ : ℝ} {n : ℤ} (h : |quasiFreq Λ α n| ≤ κ) :
    rayleighBeta Λ α κ n = (Real.sqrt (κ ^ 2 - quasiFreq Λ α n ^ 2) : ℂ) :=
  rayleighBeta_of_abs_le (h.trans (le_abs_self κ))

/-- Evaluation of `rayleighBeta` when `|κ| < |α_n|`. -/
theorem rayleighBeta_of_abs_lt {Λ α κ : ℝ} {n : ℤ} (h : |κ| < |quasiFreq Λ α n|) :
    rayleighBeta Λ α κ n = Complex.I * (Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) : ℂ) :=
  ite_eq_right_iff.mpr fun hc ↦ absurd h (not_lt.mpr hc)

/-- Evaluation of `rayleighBeta` on evanescent modes `κ < |quasiFreq Λ α n|` for `κ ≥ 0`. -/
theorem rayleighBeta_of_lt {Λ α κ : ℝ} {n : ℤ} (hκ : 0 ≤ κ) (h : κ < |quasiFreq Λ α n|) :
    rayleighBeta Λ α κ n = Complex.I * (Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) : ℂ) :=
  rayleighBeta_of_abs_lt (by rwa [abs_of_nonneg hκ])

/-- Dispersion relation `β_n² = κ² - α_n²` valid unconditionally for all `Λ, α, κ ∈ ℝ` and
`n ∈ ℤ`. -/
theorem rayleighBeta_sq (Λ α κ : ℝ) (n : ℤ) :
    rayleighBeta Λ α κ n ^ 2 = (κ : ℂ) ^ 2 - (quasiFreq Λ α n : ℂ) ^ 2 := by
  by_cases h : |quasiFreq Λ α n| ≤ |κ|
  · rw [rayleighBeta_of_abs_le h]
    have hsq : quasiFreq Λ α n ^ 2 ≤ κ ^ 2 := sq_le_sq.mpr h
    norm_cast
    rw [Real.sq_sqrt (sub_nonneg.mpr hsq)]
  · have hlt : |κ| < |quasiFreq Λ α n| := not_le.mp h
    rw [rayleighBeta_of_abs_lt hlt, mul_pow, Complex.I_sq]
    have hsq : κ ^ 2 ≤ quasiFreq Λ α n ^ 2 := sq_le_sq.mpr hlt.le
    have hsub : ((Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) : ℂ) ^ 2) =
        (quasiFreq Λ α n : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by
      norm_cast
      exact Real.sq_sqrt (sub_nonneg.mpr hsq)
    rw [hsub]
    ring

/-- Real part of `rayleighBeta` when `|α_n| ≤ |κ|`. -/
theorem re_rayleighBeta_of_abs_le {Λ α κ : ℝ} {n : ℤ} (h : |quasiFreq Λ α n| ≤ |κ|) :
    (rayleighBeta Λ α κ n).re = Real.sqrt (κ ^ 2 - quasiFreq Λ α n ^ 2) := by
  rw [rayleighBeta_of_abs_le h, ofReal_re]

/-- Real part of `rayleighBeta` vanishes when `|κ| < |α_n|`. -/
theorem re_rayleighBeta_of_abs_lt {Λ α κ : ℝ} {n : ℤ} (h : |κ| < |quasiFreq Λ α n|) :
    (rayleighBeta Λ α κ n).re = 0 := by
  rw [rayleighBeta_of_abs_lt h]
  simp

/-- Imaginary part of `rayleighBeta` vanishes when `|α_n| ≤ |κ|`. -/
theorem im_rayleighBeta_of_abs_le {Λ α κ : ℝ} {n : ℤ} (h : |quasiFreq Λ α n| ≤ |κ|) :
    (rayleighBeta Λ α κ n).im = 0 := by
  rw [rayleighBeta_of_abs_le h, ofReal_im]

/-- Imaginary part of `rayleighBeta` when `|κ| < |α_n|`. -/
theorem im_rayleighBeta_of_abs_lt {Λ α κ : ℝ} {n : ℤ} (h : |κ| < |quasiFreq Λ α n|) :
    (rayleighBeta Λ α κ n).im = Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) := by
  rw [rayleighBeta_of_abs_lt h]
  simp

/-- Nonnegativity of the real part of `rayleighBeta Λ α κ n`. -/
theorem re_rayleighBeta_nonneg (Λ α κ : ℝ) (n : ℤ) : 0 ≤ (rayleighBeta Λ α κ n).re := by
  by_cases h : |quasiFreq Λ α n| ≤ |κ|
  · rw [re_rayleighBeta_of_abs_le h]; exact Real.sqrt_nonneg _
  · rw [re_rayleighBeta_of_abs_lt (not_le.mp h)]

/-- Nonnegativity of the imaginary part of `rayleighBeta Λ α κ n`. -/
theorem im_rayleighBeta_nonneg (Λ α κ : ℝ) (n : ℤ) : 0 ≤ (rayleighBeta Λ α κ n).im := by
  by_cases h : |quasiFreq Λ α n| ≤ |κ|
  · rw [im_rayleighBeta_of_abs_le h]
  · rw [im_rayleighBeta_of_abs_lt (not_le.mp h)]; exact Real.sqrt_nonneg _

/-- Accretivity of the DtN symbol: `0 ≤ Re (-i β_n)` for every diffraction order `n ∈ ℤ`. -/
theorem re_neg_I_mul_rayleighBeta_nonneg (Λ α κ : ℝ) (n : ℤ) :
    0 ≤ (-Complex.I * rayleighBeta Λ α κ n).re := by
  have hre : (-Complex.I * rayleighBeta Λ α κ n).re = (rayleighBeta Λ α κ n).im := by simp
  rw [hre]
  exact im_rayleighBeta_nonneg Λ α κ n

/-- On evanescent modes `|κ| < |α_n|`, `Re (-i β_n) = √(α_n² - κ²)`. -/
theorem re_neg_I_mul_rayleighBeta_eq_of_abs_lt {Λ α κ : ℝ} {n : ℤ}
    (h : |κ| < |quasiFreq Λ α n|) :
    (-Complex.I * rayleighBeta Λ α κ n).re = Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) := by
  rw [rayleighBeta_of_abs_lt h]
  simp

/-- On evanescent modes `κ < |α_n|` with `κ ≥ 0`, `Re (-i β_n) = √(α_n² - κ²)`. -/
theorem re_neg_I_mul_rayleighBeta_eq_of_lt {Λ α κ : ℝ} {n : ℤ}
    (hκ : 0 ≤ κ) (h : κ < |quasiFreq Λ α n|) :
    (-Complex.I * rayleighBeta Λ α κ n).re = Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) :=
  re_neg_I_mul_rayleighBeta_eq_of_abs_lt (by rwa [abs_of_nonneg hκ])

/-- On propagating/grazing modes `|α_n| ≤ κ`, `Im (-i β_n) = -√(κ² - α_n²)`. -/
theorem im_neg_I_mul_rayleighBeta_eq_of_le {Λ α κ : ℝ} {n : ℤ}
    (h : |quasiFreq Λ α n| ≤ κ) :
    (-Complex.I * rayleighBeta Λ α κ n).im = -Real.sqrt (κ ^ 2 - quasiFreq Λ α n ^ 2) := by
  rw [rayleighBeta_of_le h]
  simp

/-- Squared modulus identity `‖β_n‖² = α_n² - κ²` on grazing and evanescent modes `|κ| ≤ |α_n|`. -/
theorem norm_sq_rayleighBeta_of_abs_le {Λ α κ : ℝ} {n : ℤ}
    (h : |κ| ≤ |quasiFreq Λ α n|) :
    ‖rayleighBeta Λ α κ n‖ ^ 2 = quasiFreq Λ α n ^ 2 - κ ^ 2 := by
  rcases h.eq_or_lt with heq | hlt
  · have hle : |quasiFreq Λ α n| ≤ |κ| := heq.symm.le
    have hsq : κ ^ 2 = quasiFreq Λ α n ^ 2 := by rw [← sq_abs κ, ← sq_abs (quasiFreq Λ α n), heq]
    rw [rayleighBeta_of_abs_le hle, hsq, sub_self, Real.sqrt_zero, ofReal_zero, norm_zero]
    ring
  · rw [rayleighBeta_of_abs_lt hlt, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    exact sub_nonneg.mpr (sq_le_sq.mpr hlt.le)

/-- First-order Sobolev growth bound `|α_n| ≤ (|α| + 2π / Λ) (1 + |n|)` on the quasi-periodic
tangential wavenumbers. -/
theorem abs_quasiFreq_le_weight {Λ α : ℝ} (hΛ : 0 < Λ) (n : ℤ) :
    |quasiFreq Λ α n| ≤ (|α| + 2 * Real.pi / Λ) * TauCeti.CircleSobolev.weight 1 n := by
  rw [TauCeti.CircleSobolev.weight_def, Real.rpow_one, quasiFreq_apply]
  have hpos : 0 ≤ 2 * Real.pi / Λ := by positivity
  calc |α + 2 * Real.pi / Λ * (n : ℝ)|
      ≤ |α| + |2 * Real.pi / Λ * (n : ℝ)| := abs_add_le _ _
    _ = |α| + 2 * Real.pi / Λ * |(n : ℝ)| := by rw [abs_mul, abs_of_nonneg hpos]
    _ ≤ (|α| + 2 * Real.pi / Λ) * (1 + |(n : ℝ)|) := by
        nlinarith [abs_nonneg α, abs_nonneg (n : ℝ), hpos]

private lemma norm_rayleighBeta_le_add_abs (Λ α κ : ℝ) (n : ℤ) :
    ‖rayleighBeta Λ α κ n‖ ≤ |κ| + |quasiFreq Λ α n| := by
  by_cases h : |quasiFreq Λ α n| ≤ |κ|
  · rw [rayleighBeta_of_abs_le h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (κ ^ 2 - quasiFreq Λ α n ^ 2) ≤ |κ| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (quasiFreq Λ α n)])
    linarith [abs_nonneg (quasiFreq Λ α n)]
  · rw [rayleighBeta_of_abs_lt (not_le.mp h), norm_mul, norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (quasiFreq Λ α n ^ 2 - κ ^ 2) ≤ |quasiFreq Λ α n| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg κ])
    linarith [abs_nonneg κ]

/-- First-order Sobolev growth bound `‖β_n‖ ≤ C (1 + |n|)` on the Rayleigh vertical wavenumbers. -/
theorem norm_rayleighBeta_le_weight {Λ α κ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ,
      ‖rayleighBeta Λ α κ n‖ ≤ C * TauCeti.CircleSobolev.weight 1 n := by
  refine ⟨|κ| + |α| + 2 * Real.pi / Λ, by positivity, fun n ↦ ?_⟩
  have hw1 : 1 ≤ TauCeti.CircleSobolev.weight 1 n :=
    TauCeti.CircleSobolev.one_le_weight zero_le_one n
  calc ‖rayleighBeta Λ α κ n‖
      ≤ |κ| + |quasiFreq Λ α n| := norm_rayleighBeta_le_add_abs Λ α κ n
    _ ≤ |κ| * TauCeti.CircleSobolev.weight 1 n +
          (|α| + 2 * Real.pi / Λ) * TauCeti.CircleSobolev.weight 1 n :=
        add_le_add (le_mul_of_one_le_right (abs_nonneg κ) hw1) (abs_quasiFreq_le_weight hΛ n)
    _ = (|κ| + |α| + 2 * Real.pi / Λ) * TauCeti.CircleSobolev.weight 1 n := by ring

/-- Norm identity `‖exp(i β_n d)‖ = exp(-Im(β_n) d)` for the vertical Rayleigh factor. -/
theorem norm_exp_I_mul_rayleighBeta_eq (Λ α κ d : ℝ) (n : ℤ) :
    ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * (d : ℂ))‖ =
      Real.exp (-((rayleighBeta Λ α κ n).im * d)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_exp_I_mul_rayleighBeta_le_one {Λ α κ d : ℝ} (hd : 0 ≤ d) (n : ℤ) :
    ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * (d : ℂ))‖ ≤ 1 := by
  rw [norm_exp_I_mul_rayleighBeta_eq]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (im_rayleighBeta_nonneg Λ α κ n) hd))

private lemma im_rayleighBeta_ge_sub (Λ α κ : ℝ) (n : ℤ) :
    |quasiFreq Λ α n| - |κ| ≤ (rayleighBeta Λ α κ n).im := by
  by_cases h : |quasiFreq Λ α n| ≤ |κ|
  · rw [im_rayleighBeta_of_abs_le h]
    linarith
  · have hlt : |κ| < |quasiFreq Λ α n| := not_le.mp h
    rw [im_rayleighBeta_of_abs_lt hlt]
    have hpos : 0 ≤ |quasiFreq Λ α n| - |κ| := sub_nonneg.mpr hlt.le
    rw [← Real.sqrt_sq hpos]
    refine Real.sqrt_le_sqrt ?_
    have hsum : 0 ≤ |quasiFreq Λ α n| + |κ| := by positivity
    nlinarith [sq_abs (quasiFreq Λ α n), sq_abs κ,
      mul_nonneg hpos (abs_nonneg κ)]

/-- Uniform high-order exponential decay of the vertical Rayleigh factor `exp(i β_n d)`: there exist
constants `c > 0` and `B ≥ 0` such that for every `n ∈ ℤ` and `d ≥ 0`,
`‖exp(i β_n d)‖ ≤ exp((B - c |n|) d)`, and whenever `B / c ≤ |n|`,
`‖exp(i β_n d)‖ ≤ exp(-c |n| d)`. -/
theorem exists_evanescent_exp_bound {Λ α κ : ℝ} (hΛ : 0 < Λ) :
    ∃ (c B : ℝ), 0 < c ∧ 0 ≤ B ∧
      (∀ n : ℤ, ∀ d : ℝ, 0 ≤ d →
        ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * (d : ℂ))‖ ≤
          Real.exp ((B - c * |(n : ℝ)|) * d)) ∧
      (∀ n : ℤ, B / c ≤ |(n : ℝ)| → ∀ d : ℝ, 0 ≤ d →
        ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * (d : ℂ))‖ ≤
          Real.exp (-(c * |(n : ℝ)| * d))) := by
  let c : ℝ := Real.pi / Λ
  have hc : 0 < c := by positivity
  let B : ℝ := |α| + |κ|
  have hB : 0 ≤ B := by positivity
  have hfreq : ∀ n : ℤ, 2 * c * |(n : ℝ)| - |α| ≤ |quasiFreq Λ α n| := by
    intro n
    have h1 : |2 * Real.pi / Λ * (n : ℝ)| - |α| ≤ |α + 2 * Real.pi / Λ * (n : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (2 * Real.pi / Λ * (n : ℝ)) (-α)
      simpa [sub_neg_eq_add, add_comm] using this
    have h2 : |2 * Real.pi / Λ * (n : ℝ)| = 2 * c * |(n : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / Λ)]
      dsimp only [c]
      ring
    rw [quasiFreq_apply]
    linarith
  have hmain : ∀ n : ℤ, ∀ d : ℝ, 0 ≤ d →
      ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * (d : ℂ))‖ ≤
        Real.exp ((B - c * |(n : ℝ)|) * d) := by
    intro n d hd
    rw [norm_exp_I_mul_rayleighBeta_eq]
    refine Real.exp_le_exp.mpr ?_
    have him : c * |(n : ℝ)| - B ≤ (rayleighBeta Λ α κ n).im := by
      have h1 := im_rayleighBeta_ge_sub Λ α κ n
      have h2 := hfreq n
      dsimp only [B]
      linarith [mul_nonneg hc.le (abs_nonneg (n : ℝ))]
    have hmul : (c * |(n : ℝ)| - B) * d ≤ (rayleighBeta Λ α κ n).im * d :=
      mul_le_mul_of_nonneg_right him hd
    linarith
  refine ⟨c, B, hc, hB, hmain, fun n hn d hd ↦ ?_⟩
  rw [norm_exp_I_mul_rayleighBeta_eq]
  refine Real.exp_le_exp.mpr ?_
  have hBn : B ≤ c * |(n : ℝ)| := by
    have := (div_le_iff₀ hc).mp hn
    linarith
  have him : c * |(n : ℝ)| ≤ (rayleighBeta Λ α κ n).im := by
    have h1 := im_rayleighBeta_ge_sub Λ α κ n
    have h2 := hfreq n
    dsimp only [B] at hBn
    linarith
  have hmul : c * |(n : ℝ)| * d ≤ (rayleighBeta Λ α κ n).im * d :=
    mul_le_mul_of_nonneg_right him hd
  linarith

/-- Uniform linear lower bound `γ (1 + |n|) ≤ Im(β_n)` on all evanescent diffraction modes
`|κ| < |α_n|`. -/
theorem exists_pos_im_rayleighBeta_div_weight {Λ α κ : ℝ} (hΛ : 0 < Λ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℤ, |κ| < |quasiFreq Λ α n| →
      γ * TauCeti.CircleSobolev.weight 1 n ≤ (rayleighBeta Λ α κ n).im := by
  let c : ℝ := Real.pi / Λ
  have hc : 0 < c := by positivity
  let B : ℝ := |α| + |κ| + c
  have hB : 0 < B := by positivity
  let N : ℕ := ⌈B / c⌉₊
  have hlarge : ∀ n : ℤ, (N : ℝ) ≤ |(n : ℝ)| → |κ| < |quasiFreq Λ α n| →
      (c / 2) * TauCeti.CircleSobolev.weight 1 n ≤ (rayleighBeta Λ α κ n).im := by
    intro n hn _
    have hBn : B ≤ c * |(n : ℝ)| := by
      have h1 : B / c ≤ (N : ℝ) := Nat.le_ceil _
      have h2 : B / c ≤ |(n : ℝ)| := h1.trans hn
      have h3 := (div_le_iff₀ hc).mp h2
      linarith
    have hfreq : 2 * c * |(n : ℝ)| - |α| ≤ |quasiFreq Λ α n| := by
      have h1 : |2 * Real.pi / Λ * (n : ℝ)| - |α| ≤ |α + 2 * Real.pi / Λ * (n : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (2 * Real.pi / Λ * (n : ℝ)) (-α)
        simpa [sub_neg_eq_add, add_comm] using this
      have h2 : |2 * Real.pi / Λ * (n : ℝ)| = 2 * c * |(n : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / Λ)]
        dsimp only [c]; ring
      rw [quasiFreq_apply]
      linarith
    have him : c * (1 + |(n : ℝ)|) ≤ (rayleighBeta Λ α κ n).im := by
      have h1 := im_rayleighBeta_ge_sub Λ α κ n
      dsimp only [B] at hBn
      linarith
    rw [TauCeti.CircleSobolev.weight_def, Real.rpow_one]
    linarith [abs_nonneg (n : ℝ)]
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun n ↦ |κ| < |quasiFreq Λ α n|
  by_cases hS : S.Nonempty
  · have hposS : ∀ n ∈ S, 0 < (rayleighBeta Λ α κ n).im / TauCeti.CircleSobolev.weight 1 n := by
      intro n hn
      have hlt : |κ| < |quasiFreq Λ α n| := (Finset.mem_filter.mp hn).2
      rw [im_rayleighBeta_of_abs_lt hlt]
      refine div_pos (Real.sqrt_pos.mpr ?_) (TauCeti.CircleSobolev.weight_pos 1 n)
      exact sub_pos.mpr (sq_lt_sq.mpr hlt)
    let mS : ℝ := S.inf' hS fun n ↦ (rayleighBeta Λ α κ n).im / TauCeti.CircleSobolev.weight 1 n
    have hmS_pos : 0 < mS := (Finset.lt_inf'_iff hS).mpr hposS
    refine ⟨min (c / 2) mS, lt_min (by positivity) hmS_pos, fun n hlt ↦ ?_⟩
    by_cases hn : (N : ℝ) ≤ |(n : ℝ)|
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (TauCeti.CircleSobolev.weight_nonneg 1 n)).trans (hlarge n hn hlt)
    · have habs : |n| ≤ (N : ℤ) := by
        have hlt' : |(n : ℝ)| < (N : ℝ) := not_le.mp hn
        exact_mod_cast hlt'.le
      have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp habs), hlt⟩
      have hle : mS ≤ (rayleighBeta Λ α κ n).im / TauCeti.CircleSobolev.weight 1 n :=
        Finset.inf'_le _ hnS
      have hwpos := TauCeti.CircleSobolev.weight_pos 1 n
      calc min (c / 2) mS * TauCeti.CircleSobolev.weight 1 n
          ≤ mS * TauCeti.CircleSobolev.weight 1 n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hwpos.le
        _ ≤ (rayleighBeta Λ α κ n).im := (le_div_iff₀ hwpos).mp hle
  · refine ⟨c / 2, by positivity, fun n hlt ↦ hlarge n ?_ hlt⟩
    by_contra hn
    have habs : |n| ≤ (N : ℤ) := by
      have hlt' : |(n : ℝ)| < (N : ℝ) := not_le.mp hn
      exact_mod_cast hlt'.le
    exact hS ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp habs), hlt⟩⟩

/-! ### 2. Continuous Dirichlet-to-Neumann Operator and Sesquilinear Boundary Form -/

private lemma gratingDtN_memℓp {Λ α κ s : ℝ} (hΛ : 0 < Λ) (u : TauCeti.CircleSobolev s ℂ) :
    Memℓp (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (s - 1) n •
      (Complex.I * rayleighBeta Λ α κ n * u.coeff n)) 2 := by
  obtain ⟨C, -, hC⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  refine TauCeti.CircleSobolev.memℓp_of_forall_le (a := u) (C := C) fun n ↦ ?_
  have hw : TauCeti.CircleSobolev.weight (s - 1) n * TauCeti.CircleSobolev.weight 1 n =
      TauCeti.CircleSobolev.weight s n := by
    rw [← TauCeti.CircleSobolev.weight_add, sub_add_cancel]
  rw [norm_mul, norm_mul, norm_I, one_mul]
  calc TauCeti.CircleSobolev.weight (s - 1) n * (‖rayleighBeta Λ α κ n‖ * ‖u.coeff n‖)
      ≤ TauCeti.CircleSobolev.weight (s - 1) n *
          ((C * TauCeti.CircleSobolev.weight 1 n) * ‖u.coeff n‖) := by
        gcongr
        · exact TauCeti.CircleSobolev.weight_nonneg _ _
        · exact hC n
    _ = C * ((TauCeti.CircleSobolev.weight (s - 1) n * TauCeti.CircleSobolev.weight 1 n) *
          ‖u.coeff n‖) := by ring
    _ = C * (TauCeti.CircleSobolev.weight s n * ‖u.coeff n‖) := by rw [hw]

private def gratingDtNFun (Λ α κ s : ℝ) (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev s ℂ) : TauCeti.CircleSobolev (s - 1) ℂ :=
  ⟨fun n ↦ Complex.I * rayleighBeta Λ α κ n * u.coeff n, gratingDtN_memℓp hΛ u⟩

/-- Continuous exterior Dirichlet-to-Neumann (DtN) operator
`T : H^s →L[ℂ] H^{s - 1}` with Fourier multiplier symbol `(T u)_n = i β_n u_n`. -/
def gratingDtN {Λ α κ s : ℝ} (hΛ : 0 < Λ) :
    TauCeti.CircleSobolev s ℂ →L[ℂ] TauCeti.CircleSobolev (s - 1) ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := gratingDtNFun Λ α κ s hΛ
      map_add' := fun u v ↦ TauCeti.CircleSobolev.ext <| funext fun n ↦ by
        simp [gratingDtNFun, mul_add]
      map_smul' := fun c u ↦ TauCeti.CircleSobolev.ext <| funext fun n ↦ by
        simp [gratingDtNFun]
        ring }
    (by
      obtain ⟨C, -, hC⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
      refine ⟨C, fun u ↦ TauCeti.CircleSobolev.norm_le_of_forall_le fun n ↦ ?_⟩
      change TauCeti.CircleSobolev.weight (s - 1) n *
          ‖Complex.I * rayleighBeta Λ α κ n * u.coeff n‖ ≤
        C * (TauCeti.CircleSobolev.weight s n * ‖u.coeff n‖)
      have hw : TauCeti.CircleSobolev.weight (s - 1) n * TauCeti.CircleSobolev.weight 1 n =
          TauCeti.CircleSobolev.weight s n := by
        rw [← TauCeti.CircleSobolev.weight_add, sub_add_cancel]
      rw [norm_mul, norm_mul, norm_I, one_mul]
      calc TauCeti.CircleSobolev.weight (s - 1) n * (‖rayleighBeta Λ α κ n‖ * ‖u.coeff n‖)
          ≤ TauCeti.CircleSobolev.weight (s - 1) n *
              ((C * TauCeti.CircleSobolev.weight 1 n) * ‖u.coeff n‖) := by
            gcongr
            · exact TauCeti.CircleSobolev.weight_nonneg _ _
            · exact hC n
        _ = C * ((TauCeti.CircleSobolev.weight (s - 1) n * TauCeti.CircleSobolev.weight 1 n) *
              ‖u.coeff n‖) := by ring
        _ = C * (TauCeti.CircleSobolev.weight s n * ‖u.coeff n‖) := by rw [hw])

@[simp, grind =]
theorem coeff_gratingDtN {Λ α κ s : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    (gratingDtN (Λ := Λ) (α := α) (κ := κ) hΛ u).coeff n =
      Complex.I * rayleighBeta Λ α κ n * u.coeff n := by
  simp [gratingDtN, gratingDtNFun]

private lemma summable_gratingDtNForm_term {Λ α κ : ℝ} (hΛ : 0 < Λ)
    (u v : TauCeti.CircleSobolev (1 / 2) ℂ) :
    Summable (fun n : ℤ ↦
      ‖(-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)‖) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ w₁ w₂ : TauCeti.CircleSobolev (1 / 2) ℂ,
        (∑' n : ℤ, ‖(-Complex.I * rayleighBeta Λ α κ n) * w₁.coeff n * star (w₂.coeff n)‖) ≤
          C * ‖w₁‖ * ‖w₂‖) := by
  obtain ⟨C, hC0, hC⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_ofNat]
    exact ⟨by norm_num, by positivity, by positivity⟩
  have haux : ∀ w₁ w₂ : TauCeti.CircleSobolev (1 / 2) ℂ,
      Summable (fun n : ℤ ↦
        ‖(-Complex.I * rayleighBeta Λ α κ n) * w₁.coeff n * star (w₂.coeff n)‖) ∧
      (∑' n : ℤ, ‖(-Complex.I * rayleighBeta Λ α κ n) * w₁.coeff n * star (w₂.coeff n)‖) ≤
        C * ‖w₁‖ * ‖w₂‖ := by
    intro w₁ w₂
    have hholder := lp.tsum_mul_le_mul_norm hpq
      (TauCeti.CircleSobolev.toℓ2 w₁) (TauCeti.CircleSobolev.toℓ2 w₂)
    have hterm : ∀ n : ℤ,
        ‖(-Complex.I * rayleighBeta Λ α κ n) * w₁.coeff n * star (w₂.coeff n)‖ ≤
          C * (‖TauCeti.CircleSobolev.toℓ2 w₁ n‖ * ‖TauCeti.CircleSobolev.toℓ2 w₂ n‖) := by
      intro n
      rw [TauCeti.CircleSobolev.toℓ2_apply, TauCeti.CircleSobolev.toℓ2_apply,
        norm_smul, norm_smul, TauCeti.CircleSobolev.norm_weight,
        norm_mul, norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_star]
      have hw : TauCeti.CircleSobolev.weight 1 n =
          TauCeti.CircleSobolev.weight (1 / 2) n * TauCeti.CircleSobolev.weight (1 / 2) n := by
        rw [← TauCeti.CircleSobolev.weight_add]
        norm_num
      calc ‖rayleighBeta Λ α κ n‖ * ‖w₁.coeff n‖ * ‖w₂.coeff n‖
          ≤ (C * TauCeti.CircleSobolev.weight 1 n) * ‖w₁.coeff n‖ * ‖w₂.coeff n‖ := by
            gcongr
            exact hC n
        _ = C * ((TauCeti.CircleSobolev.weight (1 / 2) n * ‖w₁.coeff n‖) *
              (TauCeti.CircleSobolev.weight (1 / 2) n * ‖w₂.coeff n‖)) := by
            rw [hw]; ring
    have hsum : Summable (fun n : ℤ ↦
        ‖(-Complex.I * rayleighBeta Λ α κ n) * w₁.coeff n * star (w₂.coeff n)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hholder.1.mul_left C)
    refine ⟨hsum, ?_⟩
    calc (∑' n : ℤ, ‖(-Complex.I * rayleighBeta Λ α κ n) * w₁.coeff n * star (w₂.coeff n)‖)
        ≤ ∑' n : ℤ, C * (‖TauCeti.CircleSobolev.toℓ2 w₁ n‖ * ‖TauCeti.CircleSobolev.toℓ2 w₂ n‖) :=
          Summable.tsum_le_tsum hterm hsum (hholder.1.mul_left C)
      _ = C * ∑' n : ℤ, ‖TauCeti.CircleSobolev.toℓ2 w₁ n‖ * ‖TauCeti.CircleSobolev.toℓ2 w₂ n‖ :=
          tsum_mul_left
      _ ≤ C * (‖TauCeti.CircleSobolev.toℓ2 w₁‖ * ‖TauCeti.CircleSobolev.toℓ2 w₂‖) :=
          mul_le_mul_of_nonneg_left hholder.2 hC0
      _ = C * ‖w₁‖ * ‖w₂‖ := by simp [mul_assoc]
  exact ⟨(haux u v).1, C, hC0, fun w₁ w₂ ↦ (haux w₁ w₂).2⟩

private lemma summable_gratingDtNForm_val {Λ α κ : ℝ} (hΛ : 0 < Λ)
    (u v : TauCeti.CircleSobolev (1 / 2) ℂ) :
    Summable (fun n : ℤ ↦ (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)) :=
  (summable_gratingDtNForm_term hΛ u v).1.of_norm

private def gratingDtNFormLinear {Λ α κ : ℝ} (hΛ : 0 < Λ) :
    TauCeti.CircleSobolev (1 / 2) ℂ →ₗ[ℂ] TauCeti.CircleSobolev (1 / 2) ℂ →ₛₗ[starRingEnd ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦
        (Λ : ℂ) * ∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)
      map_add' := fun v₁ v₂ ↦ by
        have hs1 := summable_gratingDtNForm_val (α := α) (κ := κ) hΛ u v₁
        have hs2 := summable_gratingDtNForm_val (α := α) (κ := κ) hΛ u v₂
        rw [← mul_add, ← hs1.tsum_add hs2]
        congr 1; refine tsum_congr fun n ↦ ?_
        simp only [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, star_add]
        ring
      map_smul' := fun c v ↦ by
        have hs := summable_gratingDtNForm_val (α := α) (κ := κ) hΛ u v
        simp only [starRingEnd_apply, smul_eq_mul]
        calc (Λ : ℂ) * ∑' n : ℤ,
              (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star ((c • v).coeff n)
            = (Λ : ℂ) * ∑' n : ℤ,
                star c * ((-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)) := by
              congr 1; refine tsum_congr fun n ↦ ?_
              simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, star_mul']
              ring
          _ = (Λ : ℂ) * (star c *
                ∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)) := by
              rw [hs.tsum_mul_left]
          _ = star c * ((Λ : ℂ) *
                ∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)) := by
              ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    have hs1 := summable_gratingDtNForm_val (α := α) (κ := κ) hΛ u₁ v
    have hs2 := summable_gratingDtNForm_val (α := α) (κ := κ) hΛ u₂ v
    change (Λ : ℂ) * ∑' n : ℤ,
        (-Complex.I * rayleighBeta Λ α κ n) * (u₁ + u₂).coeff n * star (v.coeff n) =
      (Λ : ℂ) * (∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u₁.coeff n * star (v.coeff n)) +
      (Λ : ℂ) * (∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u₂.coeff n * star (v.coeff n))
    rw [← mul_add, ← hs1.tsum_add hs2]
    congr 1; refine tsum_congr fun n ↦ ?_
    simp only [TauCeti.CircleSobolev.coeff_add, Pi.add_apply]
    ring
  map_smul' c u := LinearMap.ext fun v ↦ by
    have hs := summable_gratingDtNForm_val (α := α) (κ := κ) hΛ u v
    change (Λ : ℂ) * ∑' n : ℤ,
        (-Complex.I * rayleighBeta Λ α κ n) * (c • u).coeff n * star (v.coeff n) =
      c * ((Λ : ℂ) * ∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n))
    calc (Λ : ℂ) * ∑' n : ℤ,
          (-Complex.I * rayleighBeta Λ α κ n) * (c • u).coeff n * star (v.coeff n)
        = (Λ : ℂ) * ∑' n : ℤ,
            c * ((-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)) := by
          congr 1; refine tsum_congr fun n ↦ ?_
          simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]
          ring
      _ = (Λ : ℂ) * (c *
            ∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)) := by
          rw [hs.tsum_mul_left]
      _ = c * ((Λ : ℂ) *
            ∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)) := by
          ring

/-- Continuous sesquilinear DtN boundary form
`b(u, v) = Λ ∑_{n ∈ ℤ} (-i β_n) u_n conj(v_n)` on `H^{1/2}` representing `-∫_0^Λ (T u) conj(v) dx`
in variational formulations of periodic grating scattering. -/
def gratingDtNForm {Λ α κ : ℝ} (hΛ : 0 < Λ) :
    TauCeti.CircleSobolev (1 / 2) ℂ →L[ℂ] TauCeti.CircleSobolev (1 / 2) ℂ →L⋆[ℂ] ℂ :=
  (gratingDtNFormLinear (α := α) (κ := κ) hΛ).mkContinuousOfExistsBound₂ <| by
    obtain ⟨-, C, -, hC⟩ :=
      summable_gratingDtNForm_term (α := α) (κ := κ) hΛ 0 0
    refine ⟨Λ * C, fun u v ↦ ?_⟩
    have hs := (summable_gratingDtNForm_term (α := α) (κ := κ) hΛ u v).1
    change ‖(Λ : ℂ) * ∑' n : ℤ,
      (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)‖ ≤
        (Λ * C) * ‖u‖ * ‖v‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ.le]
    calc Λ * ‖∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)‖
        ≤ Λ * ∑' n : ℤ, ‖(-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) hΛ.le
      _ ≤ Λ * (C * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hC u v) hΛ.le
      _ = (Λ * C) * ‖u‖ * ‖v‖ := by ring

@[simp, grind =]
theorem gratingDtNForm_apply {Λ α κ : ℝ} (hΛ : 0 < Λ)
    (u v : TauCeti.CircleSobolev (1 / 2) ℂ) :
    gratingDtNForm (α := α) (κ := κ) hΛ u v =
      (Λ : ℂ) * ∑' n : ℤ, (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (v.coeff n) := by
  rfl

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real-part accretivity `0 ≤ Re (gratingDtNForm hΛ u u)` of the exterior DtN sesquilinear form. -/
theorem re_gratingDtNForm_self_nonneg {Λ α κ : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    0 ≤ (gratingDtNForm (α := α) (κ := κ) hΛ u u).re := by
  rw [gratingDtNForm_apply]
  have hs := summable_gratingDtNForm_val (α := α) (κ := κ) hΛ u u
  have hre_mul : ((Λ : ℂ) * ∑' n : ℤ,
      (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (u.coeff n)).re =
      Λ * ∑' n : ℤ, ((-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (u.coeff n)).re := by
    rw [Complex.re_ofReal_mul]
    congr 1
    exact Complex.reCLM.map_tsum hs
  rw [hre_mul]
  refine mul_nonneg hΛ.le (tsum_nonneg fun n ↦ ?_)
  have hterm : ((-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (u.coeff n)).re =
      (-Complex.I * rayleighBeta Λ α κ n).re * ‖u.coeff n‖ ^ 2 := by
    rw [mul_assoc, mul_star_self_eq_norm_sq, Complex.re_mul_ofReal]
  rw [hterm]
  exact mul_nonneg (re_neg_I_mul_rayleighBeta_nonneg Λ α κ n) (sq_nonneg _)

/-- Exact radiative imaginary-part identity
`Im (gratingDtNForm hΛ u u) = -Λ ∑_{n ∈ ℤ} Re(β_n) ‖u_n‖²`. -/
theorem im_gratingDtNForm_self_eq {Λ α κ : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    (gratingDtNForm (α := α) (κ := κ) hΛ u u).im =
      -Λ * ∑' n : ℤ, (rayleighBeta Λ α κ n).re * ‖u.coeff n‖ ^ 2 := by
  rw [gratingDtNForm_apply]
  have hs := summable_gratingDtNForm_val (α := α) (κ := κ) hΛ u u
  have him_mul : ((Λ : ℂ) * ∑' n : ℤ,
      (-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (u.coeff n)).im =
      Λ * ∑' n : ℤ, ((-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (u.coeff n)).im := by
    rw [Complex.im_ofReal_mul]
    congr 1
    exact Complex.imCLM.map_tsum hs
  rw [him_mul]
  have hterm : ∀ n : ℤ,
      ((-Complex.I * rayleighBeta Λ α κ n) * u.coeff n * star (u.coeff n)).im =
        -((rayleighBeta Λ α κ n).re * ‖u.coeff n‖ ^ 2) := by
    intro n
    rw [mul_assoc, mul_star_self_eq_norm_sq, Complex.im_mul_ofReal]
    simp [Complex.mul_im]
  simp_rw [hterm, tsum_neg]
  ring

end PeriodicGrating

end
