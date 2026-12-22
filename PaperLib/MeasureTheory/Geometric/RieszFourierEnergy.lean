/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.MeasureTheory.Geometric.RieszEnergy
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Fourier–Plancherel Identities for Riesz `s`-Energies and Fourier Decay Dimension Bounds

This module establishes the exact Fourier–Plancherel representation of the Riesz `s`-energy of a
finite Borel measure on a finite-dimensional real inner product space `E` of dimension
`d = Module.finrank ℝ E` (`0 < s < d`), together with its `2π`-frequency counterpart on
`EuclideanSpace ℝ (Fin d)` and consequences for Hausdorff measure, Hausdorff dimension, and
power-law Fourier decay.

## Mathematical overview

For any finite Borel measure `μ` on `E`, Mathlib's characteristic / angular Fourier-Stieltjes
transform is `charFun μ ξ = ∫ x, exp(⟪x, ξ⟫ * I) ∂μ`. Gaussian heat-kernel subordination (`t > 0`)
combines two exact identities:

1. **Gaussian Plancherel identity** (`integral_charFun_norm_sq_mul_exp_eq`):
   `∫ ξ, ‖charFun μ ξ‖ ^ 2 * exp(-t ‖ξ‖ ^ 2) =
      (π / t) ^ (d / 2) * ∫ x, ∫ y, exp(-‖x - y‖ ^ 2 / (4 t)) ∂μ ∂μ`.
2. **Euler Gamma subordination** on `(0, ∞)` with weight `t ^ ((d - s) / 2 - 1)` on the frequency
   side and `u = t⁻¹` on the physical side, valid in `ℝ≥0∞` including `ξ = 0` and `x = y`.

Tonelli's theorem yields an **unconditional equality in `ℝ≥0∞`**
(`rieszEnergy_eq_lintegral_charFun`) for every finite Borel measure `μ`, with no compact-support,
smoothness, or a priori finiteness hypotheses:
`rieszEnergy s μ = ENNReal.ofReal (rieszCharFunConst d s) *
    ∫⁻ ξ, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)`,
where `rieszCharFunConst d s = 2 ^ (-s) * π ^ (-d / 2) * Γ((d - s) / 2) / Γ(s / 2)`. Under the
`2π`-frequency normalization `fourierMeasure μ ξ = ∫ x, exp(-2π i ⟪ξ, x⟫) ∂μ` on
`EuclideanSpace ℝ (Fin d)`, rescaling `ξ ↦ -2π ξ` yields the companion identity
`rieszEnergy s μ = ENNReal.ofReal (rieszFourierConst d s) *
    ∫⁻ ξ, ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)`
with `rieszFourierConst d s = π ^ (s - d / 2) * Γ((d - s) / 2) / Γ(s / 2)`.

## Main declarations

* `MeasureTheory.rieszCharFunConst`, `MeasureTheory.rieszFourierConst`: normalization factors for
  angular (`charFun`) and `2π`-normalized (`fourierMeasure`) quadratic Fourier representations of
  `rieszEnergy s μ`, together with positivity, reflection, midpoint, and 3D Newtonian (`s = 1`,
  `d = 3`) identities.
* `MeasureTheory.charFun_norm_sq_eq`, `MeasureTheory.integral_charFun_norm_sq_mul_exp_eq`:
  double-integral representation of `‖charFun μ ξ‖ ^ 2` and Gaussian heat-kernel Plancherel
  identity on finite-dimensional real inner product spaces.
* `MeasureTheory.rieszEnergy_eq_lintegral_charFun`,
  `MeasureTheory.rieszEnergy_lt_top_iff_lintegral_charFun_lt_top`,
  `MeasureTheory.toReal_rieszEnergy_eq_integral_charFun`: unconditional `ℝ≥0∞` Riesz–Fourier
  identity, finiteness equivalence, and Bochner integral form for `charFun`.
* `MeasureTheory.rieszEnergy_eq_lintegral_fourierMeasure`,
  `MeasureTheory.rieszEnergy_lt_top_iff_lintegral_fourierMeasure_lt_top`,
  `MeasureTheory.toReal_rieszEnergy_eq_integral_fourierMeasure`: `2π`-frequency counterparts and
  Bochner integral form for `fourierMeasure` on `EuclideanSpace ℝ (Fin d)`.
* `MeasureTheory.hausdorffMeasure_ne_zero_of_lintegral_charFun_lt_top`,
  `MeasureTheory.ofReal_le_dimH_of_lintegral_charFun_lt_top`,
  `MeasureTheory.rieszEnergy_lt_top_of_charFun_decay`,
  `MeasureTheory.ofReal_min_le_dimH_of_charFun_decay`,
  `MeasureTheory.dimH_eq_finrank_of_charFun_decay`,
  `MeasureTheory.ofReal_min_le_dimH_of_fourierMeasure_decay`: Fourier-analytic criteria for
  positive Hausdorff measure, Hausdorff dimension lower bounds `min d β ≤ dimH F` from power-law
  decay `O(‖ξ‖ ^ (-β / 2))`, and full dimension `dimH F = d` when `d ≤ β`.
* `MeasureTheory.norm_charFun_volume_restrict_Icc_le`,
  `MeasureTheory.lintegral_charFun_dirac_eq_top`: concrete positive and negative witnesses on `ℝ`
  (`volume.restrict [0, 1]` with `O(|ξ|⁻¹)` decay vs. `Measure.dirac 0` with infinite weighted
  Fourier energy).

## Source correspondence

* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press (1995),
  §12.12 (Lemma 12.12, p. 162): angular-frequency Fourier representation of Riesz `s`-energy
  `I_s(μ)` and Fourier decay lower bounds on Hausdorff dimension.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Univ. Press (2015),
  §3.5–§3.6 (Theorem 3.10 & Corollary 3.11, pp. 38–40): `2π`-frequency Plancherel representation of
  Riesz `s`-energy and Fourier dimension inequalities.

## References

* Benjamin B. Bruce, Malabika Pramanik, *Two-point patterns determined by curves*,
  arXiv:2304.02882 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal Real RealInnerProductSpace
open Metric Set Filter Complex

namespace MeasureTheory

/-! ### Normalization constants `rieszCharFunConst` and `rieszFourierConst` -/

section Constants

/-- The normalization constant `2 ^ (-s) * π ^ (-d / 2) * Γ((d - s) / 2) / Γ(s / 2)` relating
`rieszEnergy s μ` to the angular-frequency weighted integral
`∫⁻ ξ, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)` on a `d`-dimensional real inner product space. -/
noncomputable def rieszCharFunConst (d : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (-s) * Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma (s / 2)

/-- Explicit formula for `rieszCharFunConst`. -/
theorem rieszCharFunConst_def (d : ℕ) (s : ℝ) :
    rieszCharFunConst d s =
      (2 : ℝ) ^ (-s) * Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) /
        Real.Gamma (s / 2) := by
  rfl

/-- For `0 < s < d`, `rieszCharFunConst d s` is strictly positive. -/
theorem rieszCharFunConst_pos {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    0 < rieszCharFunConst d s := by
  rw [rieszCharFunConst_def]
  have h1 : 0 < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.pi ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h3 : 0 < Real.Gamma (((d : ℝ) - s) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- For the 3D Newtonian / Coulomb exponent (`d = 3`, `s = 1`),
`rieszCharFunConst 3 1 = (2 * π ^ 2)⁻¹`. -/
theorem rieszCharFunConst_three_one : rieszCharFunConst 3 1 = (2 * Real.pi ^ 2)⁻¹ := by
  rw [rieszCharFunConst_def]
  have harg1 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  have hexp : -(((3 : ℕ) : ℝ)) / 2 = -(3 / 2 : ℝ) := by norm_num
  rw [harg1, hexp, Real.Gamma_one, mul_one, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hpi : Real.pi ^ (-(3 / 2 : ℝ)) / Real.pi ^ (1 / 2 : ℝ) = (Real.pi ^ 2)⁻¹ := by
    rw [← Real.rpow_sub Real.pi_pos]
    have hsub : -(3 / 2 : ℝ) - 1 / 2 = (-2 : ℝ) := by norm_num
    rw [hsub, Real.rpow_neg Real.pi_pos.le, ← Real.rpow_natCast Real.pi 2]
    norm_num
  have htwo : (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ := Real.rpow_neg_one 2
  rw [htwo, mul_div_assoc, hpi, mul_inv]

/-- The normalization constant `π ^ (s - d / 2) * Γ((d - s) / 2) / Γ(s / 2)` relating
`rieszEnergy s μ` to the `2π`-normalized weighted integral
`∫⁻ ξ, ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rieszFourierConst (d : ℕ) (s : ℝ) : ℝ :=
  Real.pi ^ (s - (d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma (s / 2)

/-- Explicit formula for `rieszFourierConst`. -/
theorem rieszFourierConst_def (d : ℕ) (s : ℝ) :
    rieszFourierConst d s =
      Real.pi ^ (s - (d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma (s / 2) := by
  rfl

/-- Exact scaling relation `rieszFourierConst d s = (2 * π) ^ s * rieszCharFunConst d s`. -/
theorem rieszFourierConst_eq_mul_rieszCharFunConst (d : ℕ) (s : ℝ) :
    rieszFourierConst d s = (2 * Real.pi) ^ s * rieszCharFunConst d s := by
  rw [rieszFourierConst_def, rieszCharFunConst_def,
    Real.mul_rpow two_pos.le Real.pi_pos.le]
  have h2 : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have hpi : Real.pi ^ s * Real.pi ^ (-(d : ℝ) / 2) = Real.pi ^ (s - (d : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  calc Real.pi ^ (s - (d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma (s / 2)
      = 1 * Real.pi ^ (s - (d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) /
          Real.Gamma (s / 2) := by ring
    _ = ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) * (Real.pi ^ s * Real.pi ^ (-(d : ℝ) / 2)) *
          Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma (s / 2) := by rw [h2, hpi]
    _ = ((2 : ℝ) ^ s * Real.pi ^ s) *
          ((2 : ℝ) ^ (-s) * Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) /
            Real.Gamma (s / 2)) := by ring

/-- For `0 < s < d`, `rieszFourierConst d s` is strictly positive. -/
theorem rieszFourierConst_pos {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    0 < rieszFourierConst d s := by
  rw [rieszFourierConst_eq_mul_rieszCharFunConst]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (rieszCharFunConst_pos hs0 hsd)

/-- Reflection duality `rieszFourierConst d (d - s) = (rieszFourierConst d s)⁻¹`. -/
theorem rieszFourierConst_sub (d : ℕ) (s : ℝ) :
    rieszFourierConst d ((d : ℝ) - s) = (rieszFourierConst d s)⁻¹ := by
  rw [rieszFourierConst_def, rieszFourierConst_def]
  have hexp : (d : ℝ) - s - (d : ℝ) / 2 = -(s - (d : ℝ) / 2) := by ring
  have harg : ((d : ℝ) - ((d : ℝ) - s)) / 2 = s / 2 := by ring
  rw [hexp, harg, Real.rpow_neg Real.pi_pos.le]
  field_simp

/-- At the self-dual midpoint `s = d / 2` (`0 < d`), `rieszFourierConst d (d / 2) = 1`. -/
@[simp, grind =]
theorem rieszFourierConst_half_dim {d : ℕ} (hd : 0 < d) :
    rieszFourierConst d ((d : ℝ) / 2) = 1 := by
  rw [rieszFourierConst_def]
  have hexp : (d : ℝ) / 2 - (d : ℝ) / 2 = 0 := sub_self _
  have harg : ((d : ℝ) - (d : ℝ) / 2) / 2 = (d : ℝ) / 2 / 2 := by ring
  have hg_ne : Real.Gamma ((d : ℝ) / 2 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hexp, harg, Real.rpow_zero, one_mul, div_self hg_ne]

/-- For the 3D Newtonian / Coulomb exponent (`d = 3`, `s = 1`), `rieszFourierConst 3 1 = π⁻¹`. -/
theorem rieszFourierConst_three_one : rieszFourierConst 3 1 = Real.pi⁻¹ := by
  rw [rieszFourierConst_eq_mul_rieszCharFunConst, Real.rpow_one, rieszCharFunConst_three_one]
  field_simp [Real.pi_pos.ne']

end Constants

/-! ### Gamma subordination integrals in `ℝ≥0∞` -/

section GammaSubordination

private lemma lintegral_rpow_mul_exp_neg_mul_Ioi_eq {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t))) =
      ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal r) ^ (-a) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ha)]
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos ha)).ne']
    by_contra hne
    have hlt_top : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1)) < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    have hm : AEMeasurable (fun t : ℝ ↦ t ^ (a - 1)) (volume.restrict (Ioi (0 : ℝ))) :=
      (ContinuousOn.aestronglyMeasurable
        (fun t ht ↦ (Real.continuousAt_rpow_const t (a - 1)
          (Or.inl (mem_Ioi.mp ht).ne')).continuousWithinAt)
        measurableSet_Ioi).aemeasurable
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioi (0 : ℝ)) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact hlt_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (mem_Ioi.mp ht).le _
    exact not_integrableOn_Ioi_rpow (a - 1) hint
  · have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr_pos
    have hval_pos : 0 < (1 / r) ^ a * Real.Gamma a :=
      mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hr_pos) a) (Real.Gamma_pos_of_pos ha)
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi (0 : ℝ)) := by
      by_contra hni
      have h0 : ∫ t : ℝ in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(r * t)) = 0 :=
        MeasureTheory.integral_undef hni
      linarith
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval,
      one_div, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, mul_comm,
      ENNReal.ofReal_mul (Real.Gamma_pos_of_pos ha).le, ENNReal.ofReal_rpow_of_pos hr_pos]

private lemma lintegral_rpow_neg_mul_exp_neg_div_Ioi_eq {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-a - 1) * Real.exp (-(r / t))) =
      ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal r) ^ (-a) := by
  have himg : Inv.inv '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ inv_pos.mpr hy,
      fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt Inv.inv (-(u ^ 2)⁻¹) (Ioi (0 : ℝ)) u :=
    fun u hu ↦ (hasDerivAt_inv (mem_Ioi.mp hu).ne').hasDerivWithinAt
  have hinj : InjOn Inv.inv (Ioi (0 : ℝ)) := inv_injective.injOn
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-a - 1) * Real.exp (-(r / t)))
  calc ∫⁻ t in Ioi (0 : ℝ), g t
      = ∫⁻ t in Inv.inv '' Ioi (0 : ℝ), g t := by rw [himg]
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (|-(u ^ 2)⁻¹|) * g u⁻¹ :=
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj g
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (a - 1) * Real.exp (-(r * u))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu_pos : 0 < u := mem_Ioi.mp hu
        simp only [g, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos)),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg u)), div_inv_eq_mul]
        congr 1
        rw [Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
        have hsq : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu_pos.le]
          norm_num
        rw [hsq, ← mul_assoc, ← Real.rpow_add hu_pos]
        congr 2
        ring
    _ = ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal r) ^ (-a) :=
        lintegral_rpow_mul_exp_neg_mul_Ioi_eq ha hr

end GammaSubordination

/-! ### Gaussian Plancherel identity and exact Riesz–Fourier identities -/

section FourierPlancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Double-integral representation of `‖charFun μ ξ‖ ^ 2` for any measure `μ` on a real inner
product space `E`. -/
theorem charFun_norm_sq_eq (μ : Measure E) (ξ : E) :
    ((‖charFun μ ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ x : E, ∫ y : E, Complex.exp ((⟪x - y, ξ⟫ : ℂ) * Complex.I) ∂μ ∂μ := by
  have hmul : ((‖charFun μ ξ‖ ^ 2 : ℝ) : ℂ) = charFun μ ξ * (starRingEnd ℂ) (charFun μ ξ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, ← charFun_neg, charFun_apply, charFun_apply]
  calc (∫ x : E, Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) ∂μ) *
        ∫ y : E, Complex.exp ((⟪y, -ξ⟫ : ℂ) * Complex.I) ∂μ
      = ∫ x : E, (Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) *
          ∫ y : E, Complex.exp ((⟪y, -ξ⟫ : ℂ) * Complex.I) ∂μ) ∂μ :=
        (integral_mul_const _ _).symm
    _ = ∫ x : E, ∫ y : E,
          Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) *
            Complex.exp ((⟪y, -ξ⟫ : ℂ) * Complex.I) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm)
    _ = ∫ x : E, ∫ y : E, Complex.exp ((⟪x - y, ξ⟫ : ℂ) * Complex.I) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [← Complex.exp_add, inner_sub_left, inner_neg_right]
        congr 1
        push_cast
        ring

private lemma integrable_rexp_neg_mul_sq_norm {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E ↦ Real.exp (-t * ‖ξ‖ ^ 2)) volume := by
  have hb : 0 < (t : ℂ).re := by simp [ht]
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hb 0 0
  have heq : (fun ξ : E ↦ Real.exp (-t * ‖ξ‖ ^ 2)) =
      fun ξ : E ↦ (Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * ⟪(0 : E), ξ⟫)).re := by
    ext ξ
    have harg : -(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * ⟪(0 : E), ξ⟫ = ((-t * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [heq]
  exact hc.re

private lemma integral_cexp_inner_mul_rexp_eq (z : E) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : E, Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) * (Real.exp (-t * ‖ξ‖ ^ 2) : ℂ) =
      (((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  have hb : 0 < (t : ℂ).re := by simp [ht]
  have hfg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) hb Complex.I z
  have hlhs : (∫ ξ : E, Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) *
        (Real.exp (-t * ‖ξ‖ ^ 2) : ℂ)) =
      ∫ v : E, Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * ⟪z, v⟫) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hlhs, hfg]
  have hpow : ((Real.pi : ℂ) / (t : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) =
      (((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    have harg : (Module.finrank ℝ E / 2 : ℂ) =
        (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [← Complex.ofReal_div, harg,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ht.le)]
  have hexp : Complex.exp (Complex.I ^ 2 * (‖z‖ : ℂ) ^ 2 / (4 * (t : ℂ))) =
      ((Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [Complex.I_sq, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hpow, hexp, ← Complex.ofReal_mul]

/-- **Gaussian heat-kernel Plancherel identity for finite Borel measures**: for every finite Borel
measure `μ` on a finite-dimensional real inner product space `E` and every `t > 0`,
`∫ ξ, ‖charFun μ ξ‖ ^ 2 * exp(-t ‖ξ‖ ^ 2) =
  (π / t) ^ (finrank ℝ E / 2) * ∫ x, ∫ y, exp(-‖x - y‖ ^ 2 / (4 t)) ∂μ ∂μ`. -/
theorem integral_charFun_norm_sq_mul_exp_eq (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    ∫ ξ : E, ‖charFun μ ξ‖ ^ 2 * Real.exp (-t * ‖ξ‖ ^ 2) =
      (Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ∂μ ∂μ := by
  let g : E → ℝ := fun ξ ↦ Real.exp (-t * ‖ξ‖ ^ 2)
  have hg_int : Integrable g volume := integrable_rexp_neg_mul_sq_norm ht
  let H : E → E × E → ℂ := fun ξ p ↦ Complex.exp ((⟪p.1 - p.2, ξ⟫ : ℂ) * Complex.I) * (g ξ : ℂ)
  have hH_cont : Continuous (Function.uncurry H) := by
    change Continuous fun q : E × (E × E) ↦
      Complex.exp ((⟪q.2.1 - q.2.2, q.1⟫ : ℂ) * Complex.I) * (Real.exp (-t * ‖q.1‖ ^ 2) : ℂ)
    fun_prop
  have hH_int : Integrable (Function.uncurry H) (volume.prod (μ.prod μ)) := by
    refine (hg_int.mul_prod (integrable_const (1 : ℝ))).mono' hH_cont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun q ↦ ?_
    change ‖Complex.exp ((⟪q.2.1 - q.2.2, q.1⟫ : ℂ) * Complex.I) * (g q.1 : ℂ)‖ ≤ g q.1 * 1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hchar_int : ∀ ξ : E,
      Integrable (fun p : E × E ↦ Complex.exp ((⟪p.1 - p.2, ξ⟫ : ℂ) * Complex.I)) (μ.prod μ) :=
    fun ξ ↦ by
      have hc : Continuous fun p : E × E ↦ Complex.exp ((⟪p.1 - p.2, ξ⟫ : ℂ) * Complex.I) := by
        fun_prop
      refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
      exact Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]
  have hgauss_int : Integrable
      (fun p : E × E ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t))) (μ.prod μ) := by
    have hc : Continuous fun p : E × E ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t)) := by fun_prop
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hcomplex :
      ((∫ ξ : E, ‖charFun μ ξ‖ ^ 2 * g ξ : ℝ) : ℂ) =
        (((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ∂μ ∂μ : ℝ) : ℂ) := by
    calc ((∫ ξ : E, ‖charFun μ ξ‖ ^ 2 * g ξ : ℝ) : ℂ)
        = ∫ ξ : E, (((‖charFun μ ξ‖ ^ 2 * g ξ : ℝ) : ℂ)) := integral_ofReal.symm
      _ = ∫ ξ : E, ((‖charFun μ ξ‖ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
          push_cast; rfl
      _ = ∫ ξ : E, ∫ p : E × E, H ξ p ∂(μ.prod μ) := by
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only [H]
          rw [integral_mul_const, integral_prod _ (hchar_int ξ), charFun_norm_sq_eq]
      _ = ∫ p : E × E, (∫ ξ : E, H ξ p) ∂(μ.prod μ) := integral_integral_swap hH_int
      _ = ∫ p : E × E,
            (((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t)) : ℝ) : ℂ) ∂(μ.prod μ) := by
          refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          exact integral_cexp_inner_mul_rexp_eq (p.1 - p.2) ht
      _ = ((∫ p : E × E,
            (Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t)) ∂(μ.prod μ) : ℝ) : ℂ) := integral_ofReal
      _ = (((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ∂μ ∂μ : ℝ) : ℂ) := by
          congr 1
          rw [integral_const_mul, integral_prod _ hgauss_int]
  exact Complex.ofReal_injective hcomplex

private lemma lintegral_charFun_norm_sq_mul_exp_eq (μ : Measure E) [IsFiniteMeasure μ]
    {s t : ℝ} (ht : 0 < t) :
    ∫⁻ ξ : E,
        ENNReal.ofReal (‖charFun μ ξ‖ ^ 2 *
          (t ^ (((Module.finrank ℝ E : ℝ) - s) / 2 - 1) * Real.exp (-t * ‖ξ‖ ^ 2))) =
      ENNReal.ofReal (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x : E, ∫⁻ y : E,
          ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-((‖x - y‖ ^ 2 / 4) / t))) ∂μ ∂μ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  let g : E → ℝ := fun ξ ↦ Real.exp (-t * ‖ξ‖ ^ 2)
  have hg_int : Integrable g volume := integrable_rexp_neg_mul_sq_norm ht
  have hf_int : Integrable (fun ξ : E ↦ ‖charFun μ ξ‖ ^ 2 * g ξ) volume := by
    have hm : AEStronglyMeasurable (fun ξ : E ↦ ‖charFun μ ξ‖ ^ 2 * g ξ) volume :=
      (Measurable.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
    refine (hg_int.const_mul (μ.real univ ^ 2)).mono' hm ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    have hle : ‖charFun μ ξ‖ ^ 2 ≤ μ.real univ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hf_nn : 0 ≤ᵐ[volume] fun ξ : E ↦ ‖charFun μ ξ‖ ^ 2 * g ξ :=
    Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hgauss_prod_int : Integrable
      (fun p : E × E ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t))) (μ.prod μ) := by
    have hc : Continuous fun p : E × E ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t)) := by fun_prop
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hgauss_prod_nn : 0 ≤ᵐ[μ.prod μ]
      fun p : E × E ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t)) :=
    Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have ht_pos1 : 0 ≤ t ^ ((d - s) / 2 - 1) := Real.rpow_nonneg ht.le _
  have ht_pos2 : 0 ≤ (Real.pi / t) ^ (d / 2) := Real.rpow_nonneg (div_nonneg Real.pi_pos.le ht.le) _
  have ht_pos3 : 0 ≤ t ^ (-s / 2 - 1) := Real.rpow_nonneg ht.le _
  have hpref : t ^ ((d - s) / 2 - 1) * (Real.pi / t) ^ (d / 2) =
      Real.pi ^ (d / 2) * t ^ (-s / 2 - 1) := by
    calc t ^ ((d - s) / 2 - 1) * (Real.pi / t) ^ (d / 2)
        = Real.pi ^ (d / 2) * (t ^ ((d - s) / 2 - 1) / t ^ (d / 2)) := by
          rw [Real.div_rpow Real.pi_pos.le ht.le]; ring
      _ = Real.pi ^ (d / 2) * t ^ (-s / 2 - 1) := by
          rw [← Real.rpow_sub ht]; congr 2; ring
  calc ∫⁻ ξ : E, ENNReal.ofReal (‖charFun μ ξ‖ ^ 2 * (t ^ ((d - s) / 2 - 1) * g ξ))
      = ENNReal.ofReal (t ^ ((d - s) / 2 - 1)) *
          ∫⁻ ξ : E, ENNReal.ofReal (‖charFun μ ξ‖ ^ 2 * g ξ) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ ↦ ?_
        rw [← ENNReal.ofReal_mul ht_pos1]
        congr 1; ring
    _ = ENNReal.ofReal (t ^ ((d - s) / 2 - 1)) *
          ENNReal.ofReal (∫ ξ : E, ‖charFun μ ξ‖ ^ 2 * g ξ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
    _ = ENNReal.ofReal (Real.pi ^ (d / 2)) *
          (ENNReal.ofReal (t ^ (-s / 2 - 1)) *
            ENNReal.ofReal (∫ p : E × E,
              Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t)) ∂(μ.prod μ))) := by
        rw [integral_charFun_norm_sq_mul_exp_eq μ ht, ENNReal.ofReal_mul ht_pos2,
          ← mul_assoc, ← ENNReal.ofReal_mul ht_pos1, hpref,
          ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _), mul_assoc,
          integral_prod _ hgauss_prod_int]
    _ = ENNReal.ofReal (Real.pi ^ (d / 2)) *
          (ENNReal.ofReal (t ^ (-s / 2 - 1)) *
            ∫⁻ p : E × E,
              ENNReal.ofReal (Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t))) ∂(μ.prod μ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hgauss_prod_int hgauss_prod_nn]
    _ = ENNReal.ofReal (Real.pi ^ (d / 2)) *
          ∫⁻ x : E, ∫⁻ y : E,
            ENNReal.ofReal (t ^ (-s / 2 - 1) *
              Real.exp (-((‖x - y‖ ^ 2 / 4) / t))) ∂μ ∂μ := by
        congr 1
        have hm_gauss : Measurable fun p : E × E ↦
            ENNReal.ofReal (t ^ (-s / 2 - 1) *
              Real.exp (-((‖p.1 - p.2‖ ^ 2 / 4) / t))) := by fun_prop
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hcongr_p : (fun p : E × E ↦ ENNReal.ofReal (t ^ (-s / 2 - 1)) *
            ENNReal.ofReal (Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * t)))) =
            fun p : E × E ↦ ENNReal.ofReal (t ^ (-s / 2 - 1) *
              Real.exp (-((‖p.1 - p.2‖ ^ 2 / 4) / t))) := by
          ext p
          rw [← ENNReal.ofReal_mul ht_pos3]
          congr 2
          congr 1
          ring
        rw [hcongr_p, lintegral_prod _ hm_gauss.aemeasurable]

private lemma enorm_sq_eq_ofReal {F : Type*} [SeminormedAddCommGroup F] (z : F) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [sq, sq, ENNReal.ofReal_mul (norm_nonneg z), ofReal_norm]

/-- **Exact angular Fourier–Plancherel identity for Riesz `s`-energy**: for every finite Borel
measure `μ` on a finite-dimensional real inner product space `E` and every `s` with
`0 < s < Module.finrank ℝ E`,
`rieszEnergy s μ = ENNReal.ofReal (rieszCharFunConst (Module.finrank ℝ E) s) *
  ∫⁻ ξ : E, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - Module.finrank ℝ E)`
unconditionally in `ℝ≥0∞`. -/
theorem rieszEnergy_eq_lintegral_charFun (μ : Measure E) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) :
    rieszEnergy s μ =
      ENNReal.ofReal (rieszCharFunConst (Module.finrank ℝ E) s) *
        ∫⁻ ξ : E, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have ha1 : 0 < (d - s) / 2 := by linarith
  have ha2 : 0 < s / 2 := by linarith
  let Φ : ℝ → E → ℝ≥0∞ := fun t ξ ↦
    ENNReal.ofReal (‖charFun μ ξ‖ ^ 2 *
      (t ^ ((d - s) / 2 - 1) * Real.exp (-t * ‖ξ‖ ^ 2)))
  let Ψ : ℝ → E × E → ℝ≥0∞ := fun t p ↦
    ENNReal.ofReal (t ^ (-(s / 2) - 1) * Real.exp (-((‖p.1 - p.2‖ ^ 2 / 4) / t)))
  have hmΦ : Measurable (Function.uncurry Φ) := by
    have hc_four : Measurable fun q : ℝ × E ↦ ‖charFun μ q.2‖ ^ 2 :=
      ((measurable_charFun (μ := μ)).norm.pow_const 2).comp measurable_snd
    have hm_t : Measurable fun q : ℝ × E ↦
        q.1 ^ ((d - s) / 2 - 1) * Real.exp (-q.1 * ‖q.2‖ ^ 2) :=
      (measurable_fst.pow_const _).mul
        (Real.continuous_exp.measurable.comp
          (measurable_fst.neg.mul (measurable_snd.norm.pow_const 2)))
    exact ENNReal.measurable_ofReal.comp (hc_four.mul hm_t)
  have hmΨ : Measurable (Function.uncurry Ψ) := by
    refine ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).mul ?_)
    refine Real.continuous_exp.measurable.comp ?_
    have hm_diff : Measurable fun q : ℝ × (E × E) ↦ ‖q.2.1 - q.2.2‖ ^ 2 / 4 :=
      (((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)).norm.pow_const 2).div_const 4
    exact (hm_diff.div measurable_fst).neg
  have hfreq : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ : E, Φ t ξ =
      ENNReal.ofReal (Real.Gamma ((d - s) / 2)) *
        ∫⁻ ξ : E, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d) := by
    rw [lintegral_lintegral_swap hmΦ.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ ↦ ?_
    have hpull : (∫⁻ t in Ioi (0 : ℝ), Φ t ξ) =
        ENNReal.ofReal (‖charFun μ ξ‖ ^ 2) *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ ((d - s) / 2 - 1) * Real.exp (-(‖ξ‖ ^ 2 * t))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [Φ]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), show -t * ‖ξ‖ ^ 2 = -(‖ξ‖ ^ 2 * t) by ring]
    rw [hpull, lintegral_rpow_mul_exp_neg_mul_Ioi_eq ha1 (sq_nonneg _), ← enorm_sq_eq_ofReal]
    have hxi_sq : (ENNReal.ofReal (‖ξ‖ ^ 2)) ^ (-((d - s) / 2)) = ‖ξ‖ₑ ^ (s - d) := by
      rw [← enorm_sq_eq_ofReal, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (2 : ℝ) * -((d - s) / 2) = s - d by ring]
    rw [hxi_sq]
    ring
  have hphys : ENNReal.ofReal (Real.pi ^ (d / 2)) *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p : E × E, Ψ t p ∂(μ.prod μ) =
      ENNReal.ofReal ((2 : ℝ) ^ s * Real.pi ^ (d / 2) * Real.Gamma (s / 2)) *
        rieszEnergy s μ := by
    rw [lintegral_lintegral_swap hmΨ.aemeasurable, rieszEnergy_eq_lintegral_prod,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p ↦ ?_
    dsimp only [Ψ]
    rw [lintegral_rpow_neg_mul_exp_neg_div_Ioi_eq ha2 (by positivity)]
    have hp_rpow : (ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / 4)) ^ (-(s / 2)) =
        ENNReal.ofReal ((2 : ℝ) ^ s) * edist p.1 p.2 ^ (-s) := by
      have hdiv : ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / 4) =
          ENNReal.ofReal ((4 : ℝ)⁻¹) * edist p.1 p.2 ^ (2 : ℝ) := by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), sq,
          ENNReal.ofReal_mul (norm_nonneg _), ← dist_eq_norm, ← edist_dist, ← sq,
          ENNReal.rpow_two]
      have h4 : (ENNReal.ofReal ((4 : ℝ)⁻¹)) ^ (-(s / 2)) = ENNReal.ofReal ((2 : ℝ) ^ s) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
        congr 1
        have h4_eq : (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
        rw [h4_eq, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [hdiv, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
        (by rw [ENNReal.rpow_two]; exact ENNReal.pow_ne_top (edist_ne_top p.1 p.2)),
        h4, ← ENNReal.rpow_mul]
      congr 2; ring
    rw [hp_rpow, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  have hbridge : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ : E, Φ t ξ =
      ENNReal.ofReal (Real.pi ^ (d / 2)) *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p : E × E, Ψ t p ∂(μ.prod μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hmΨ_t : Measurable fun p : E × E ↦ Ψ t p :=
      hmΨ.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmΨ_t.aemeasurable]
    convert lintegral_charFun_norm_sq_mul_exp_eq (s := s) μ ht using 4 with x
    congr 1 with y
    dsimp only [Ψ]
    rw [show -(s / 2) = -s / 2 by ring]
  rw [hfreq, hphys] at hbridge
  set c₁ : ℝ := (2 : ℝ) ^ s * Real.pi ^ (d / 2) * Real.Gamma (s / 2)
  have hc₁_pos : 0 < c₁ := by
    have := Real.Gamma_pos_of_pos ha2
    have := Real.rpow_pos_of_pos two_pos s
    have := Real.rpow_pos_of_pos Real.pi_pos (d / 2)
    positivity
  have hc₁_ne0 : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₁_pos).ne'
  have hc₁_ntop : ENNReal.ofReal c₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hconst_prod : c₁ * rieszCharFunConst (Module.finrank ℝ E) s =
      Real.Gamma ((d - s) / 2) := by
    rw [rieszCharFunConst_def]
    have hg_ne : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha2).ne'
    have h2 : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hpi : Real.pi ^ (d / 2) * Real.pi ^ (-d / 2) = 1 := by
      rw [← Real.rpow_add Real.pi_pos]
      have : d / 2 + -d / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    calc (2 : ℝ) ^ s * Real.pi ^ (d / 2) * Real.Gamma (s / 2) *
          ((2 : ℝ) ^ (-s) * Real.pi ^ (-d / 2) * Real.Gamma ((d - s) / 2) / Real.Gamma (s / 2))
        = ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) * (Real.pi ^ (d / 2) * Real.pi ^ (-d / 2)) *
            Real.Gamma ((d - s) / 2) * (Real.Gamma (s / 2) / Real.Gamma (s / 2)) := by ring
      _ = Real.Gamma ((d - s) / 2) := by rw [h2, hpi, div_self hg_ne]; ring
  have hmul_eq : ENNReal.ofReal c₁ * rieszEnergy s μ =
      ENNReal.ofReal c₁ *
        (ENNReal.ofReal (rieszCharFunConst (Module.finrank ℝ E) s) *
          ∫⁻ ξ : E, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)) := by
    rw [← hbridge, ← mul_assoc, ← ENNReal.ofReal_mul hc₁_pos.le, hconst_prod]
  exact (ENNReal.mul_right_inj hc₁_ne0 hc₁_ntop).mp hmul_eq

/-- For a finite Borel measure `μ` on `E` and `0 < s < Module.finrank ℝ E`, `rieszEnergy s μ` is
finite if and only if the weighted angular Fourier integral is finite. -/
theorem rieszEnergy_lt_top_iff_lintegral_charFun_lt_top (μ : Measure E) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) :
    rieszEnergy s μ < ⊤ ↔
      (∫⁻ ξ : E, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (Module.finrank ℝ E : ℝ))) < ⊤ := by
  rw [rieszEnergy_eq_lintegral_charFun μ hs0 hsd]
  have hc0 : ENNReal.ofReal (rieszCharFunConst (Module.finrank ℝ E) s) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (rieszCharFunConst_pos hs0 hsd)).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  by_contra hge
  rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.mul_top hc0] at h
  exact lt_irrefl ⊤ h

/-- Real-valued Bochner integral form of `rieszEnergy_eq_lintegral_charFun` when
`rieszEnergy s μ < ⊤` (`0 < s < Module.finrank ℝ E`). -/
theorem toReal_rieszEnergy_eq_integral_charFun (μ : Measure E) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) (hfin : rieszEnergy s μ < ⊤) :
    (rieszEnergy s μ).toReal =
      rieszCharFunConst (Module.finrank ℝ E) s *
        ∫ ξ : E, ‖charFun μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < Module.finrank ℝ E :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      have hsd' : s < (Module.finrank ℝ E : ℝ) := hsd
      rw [h0, Nat.cast_zero] at hsd'; linarith
  have : Nontrivial E := Module.finrank_pos_iff.mp hd_pos
  have hae_ne0 : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hset : {ξ : E | ¬ ξ ≠ 0} = {(0 : E)} := by ext ξ; simp
    rw [hset]
    exact measure_singleton (0 : E)
  have hF_lt : (∫⁻ ξ : E, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)) < ⊤ :=
    (rieszEnergy_lt_top_iff_lintegral_charFun_lt_top μ hs0 hsd).mp hfin
  have hae_ofReal : (fun ξ : E ↦ ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)) =ᵐ[volume]
      fun ξ : E ↦ ENNReal.ofReal (‖charFun μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - d)) := by
    refine hae_ne0.mono fun ξ hξ ↦ ?_
    dsimp only
    have hxi_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [enorm_sq_eq_ofReal, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxi_pos,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hofReal_lt : (∫⁻ ξ : E, ENNReal.ofReal (‖charFun μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - d))) < ⊤ := by
    rwa [← lintegral_congr_ae hae_ofReal]
  have hm : AEStronglyMeasurable
      (fun ξ : E ↦ ‖charFun μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - d)) volume :=
    (((measurable_charFun (μ := μ)).norm.pow_const 2).mul
      (measurable_norm.pow_const (s - d))).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] fun ξ : E ↦ ‖charFun μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - d) :=
    Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint : Integrable (fun ξ : E ↦ ‖charFun μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - d)) volume := by
    refine ⟨hm, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal hnn]
  rw [rieszEnergy_eq_lintegral_charFun μ hs0 hsd,
    lintegral_congr_ae hae_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (rieszCharFunConst_pos hs0 hsd).le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

end FourierPlancherel

/-! ### `2π`-normalized `fourierMeasure` identity on `EuclideanSpace ℝ (Fin d)` -/

section EuclideanFourierMeasure

/-- **Exact `2π`-normalized Fourier–Plancherel identity for Riesz `s`-energy** on
`EuclideanSpace ℝ (Fin d)` (`0 < s < d`):
`rieszEnergy s μ = ENNReal.ofReal (rieszFourierConst d s) *
  ∫⁻ ξ, ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)`
unconditionally in `ℝ≥0∞`. -/
theorem rieszEnergy_eq_lintegral_fourierMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    rieszEnergy s μ =
      ENNReal.ofReal (rieszFourierConst d s) *
        ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (d : ℝ)) := by
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hsd' : s < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := hfinrank.symm ▸ hsd
  rw [rieszEnergy_eq_lintegral_charFun μ hs0 hsd', hfinrank]
  set r : ℝ := -(2 * Real.pi)
  have hr_ne : r ≠ 0 := neg_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne'
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun η ↦ ‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (s - (d : ℝ))
  have hF_meas : Measurable F := by
    refine (((measurable_charFun (μ := μ)).eNorm.pow_const 2).mul ?_)
    exact (ENNReal.continuous_rpow_const).measurable.comp measurable_eNorm
  have hmap : Measure.map (r • ·) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) • volume := by
    rw [Measure.map_addHaar_smul volume hr_ne, hfinrank]
    congr 2
    rw [abs_inv, abs_pow, abs_neg, abs_of_pos (mul_pos two_pos Real.pi_pos),
      ← Real.rpow_natCast, ← Real.rpow_neg (mul_pos two_pos Real.pi_pos).le]
  have hchg : ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) * ∫⁻ η, F η =
      ENNReal.ofReal ((2 * Real.pi) ^ (s - (d : ℝ))) *
        ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (d : ℝ)) := by
    calc ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) * ∫⁻ η, F η
        = ∫⁻ η, F η ∂(ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) • volume) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ η, F η ∂(Measure.map (r • ·) volume) := by rw [hmap]
      _ = ∫⁻ ξ, F (r • ξ) := lintegral_map hF_meas (measurable_const_smul r)
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (s - (d : ℝ))) *
            ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
              ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (d : ℝ)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ξ ↦ ?_
          dsimp only [F]
          have hfour : charFun μ (r • ξ) = fourierMeasure μ ξ :=
            (fourierMeasure_eq_charFun μ ξ).symm
          have hnorm_smul : ‖r • ξ‖ₑ ^ (s - (d : ℝ)) =
              ENNReal.ofReal ((2 * Real.pi) ^ (s - (d : ℝ))) * ‖ξ‖ₑ ^ (s - (d : ℝ)) := by
            have hen : ‖r • ξ‖ₑ = ENNReal.ofReal (2 * Real.pi) * ‖ξ‖ₑ := by
              rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_neg,
                abs_of_pos (mul_pos two_pos Real.pi_pos)]
            rw [hen, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top eNorm_ne_top,
              ENNReal.ofReal_rpow_of_pos (mul_pos two_pos Real.pi_pos)]
          rw [hfour, hnorm_smul]
          ring
  have hc_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  have hscale : ∫⁻ η, F η =
      ENNReal.ofReal ((2 * Real.pi) ^ s) *
        ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (d : ℝ)) := by
    refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [hchg]
    have hpow_split : (2 * Real.pi) ^ (s - (d : ℝ)) =
        (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ s := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    rw [hpow_split, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc]
  rw [hscale, ← mul_assoc,
    ← ENNReal.ofReal_mul (rieszCharFunConst_pos hs0 hsd).le,
    mul_comm (rieszCharFunConst d s), ← rieszFourierConst_eq_mul_rieszCharFunConst]

/-- Finiteness equivalence for `rieszEnergy s μ` in terms of `fourierMeasure` on
`EuclideanSpace ℝ (Fin d)` (`0 < s < d`). -/
theorem rieszEnergy_lt_top_iff_lintegral_fourierMeasure_lt_top {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    rieszEnergy s μ < ⊤ ↔
      (∫⁻ ξ : EuclideanSpace ℝ (Fin d),
        ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (d : ℝ))) < ⊤ := by
  rw [rieszEnergy_eq_lintegral_fourierMeasure μ hs0 hsd]
  have hc0 : ENNReal.ofReal (rieszFourierConst d s) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (rieszFourierConst_pos hs0 hsd)).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  by_contra hge
  rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.mul_top hc0] at h
  exact lt_irrefl ⊤ h

/-- Real-valued Bochner integral form of `rieszEnergy_eq_lintegral_fourierMeasure` on
`EuclideanSpace ℝ (Fin d)` when `rieszEnergy s μ < ⊤` (`0 < s < d`). -/
theorem toReal_rieszEnergy_eq_integral_fourierMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (hfin : rieszEnergy s μ < ⊤) :
    (rieszEnergy s μ).toReal =
      rieszFourierConst d s *
        ∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ)) := by
  have hd_pos : 0 < d :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.cast_zero] at hsd; linarith
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp (hfinrank.symm ▸ hd_pos)
  have hae_ne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hset : {ξ : EuclideanSpace ℝ (Fin d) | ¬ ξ ≠ 0} = {0} := by ext ξ; simp
    rw [hset]
    exact measure_singleton 0
  have hF_lt : (∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (d : ℝ))) < ⊤ :=
    (rieszEnergy_lt_top_iff_lintegral_fourierMeasure_lt_top μ hs0 hsd).mp hfin
  have hae_ofReal :
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (d : ℝ))) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ))) := by
    refine hae_ne0.mono fun ξ hξ ↦ ?_
    dsimp only
    have hxi_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [enorm_sq_eq_ofReal, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxi_pos,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hofReal_lt : (∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ)))) < ⊤ := by
    rwa [← lintegral_congr_ae hae_ofReal]
  have hm : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ))) volume :=
    (((continuous_fourierMeasure μ).measurable.norm.pow_const 2).mul
      (measurable_norm.pow_const (s - (d : ℝ)))).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ)) :=
    Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ))) volume := by
    refine ⟨hm, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal hnn]
  rw [rieszEnergy_eq_lintegral_fourierMeasure μ hs0 hsd,
    lintegral_congr_ae hae_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (rieszFourierConst_pos hs0 hsd).le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

end EuclideanFourierMeasure

/-! ### Fourier-analytic Hausdorff dimension inequalities and power-law decay -/

section FourierDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Fourier energy criterion for positive Hausdorff measure**: if a nonzero finite Borel measure
`μ` on `E` gives zero outer measure to `Fᶜ` and satisfies
`∫⁻ ξ, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - finrank ℝ E) < ⊤` (`0 < s < finrank ℝ E`), then
`μH[s] F ≠ 0`. -/
theorem hausdorffMeasure_ne_zero_of_lintegral_charFun_lt_top
    {μ : Measure E} [IsFiniteMeasure μ] {F : Set E} {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    (hμ0 : μ univ ≠ 0) (hF : μ Fᶜ = 0)
    (hint : (∫⁻ ξ : E, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (Module.finrank ℝ E : ℝ))) < ⊤) :
    μH[s] F ≠ 0 := by
  have hRE : rieszEnergy s μ < ⊤ :=
    (rieszEnergy_lt_top_iff_lintegral_charFun_lt_top μ hs0 hsd).mpr hint
  exact hausdorffMeasure_ne_zero_of_rieszEnergy_lt_top hs0.le hμ0 hF hRE

/-- **Fourier energy lower bound on Hausdorff dimension**: if a nonzero finite Borel measure `μ` on
`E` gives zero outer measure to `Fᶜ` and satisfies
`∫⁻ ξ, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - finrank ℝ E) < ⊤` (`0 < s < finrank ℝ E`), then
`ENNReal.ofReal s ≤ dimH F`. -/
theorem ofReal_le_dimH_of_lintegral_charFun_lt_top
    {μ : Measure E} [IsFiniteMeasure μ] {F : Set E} {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    (hμ0 : μ univ ≠ 0) (hF : μ Fᶜ = 0)
    (hint : (∫⁻ ξ : E, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - (Module.finrank ℝ E : ℝ))) < ⊤) :
    ENNReal.ofReal s ≤ dimH F := by
  have hRE : rieszEnergy s μ < ⊤ :=
    (rieszEnergy_lt_top_iff_lintegral_charFun_lt_top μ hs0 hsd).mpr hint
  exact ofReal_le_dimH_of_rieszEnergy_lt_top hs0.le hμ0 hF hRE

private lemma isFrostmanMeasure_volume_restrict_closedBall (R : ℝ) :
    IsFrostmanMeasure (volume.restrict (Metric.closedBall (0 : E) R))
      (Module.finrank ℝ E : ℝ) (volume (Metric.closedBall (0 : E) 1)) ⊤ := by
  rw [isFrostmanMeasure_iff]
  refine ⟨ENNReal.zero_lt_top, (IsCompact.measure_lt_top (isCompact_closedBall (0 : E) 1)).ne,
    fun x r _ ↦ ?_⟩
  rcases eq_or_ne r ⊤ with rfl | hr_ntop
  · by_cases hd0 : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
      have hb1 : Metric.closedBall (0 : E) 1 = univ :=
        eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y 0]
      simp only [hd0, Nat.cast_zero, ENNReal.rpow_zero, mul_one, hb1]
      exact (Measure.restrict_apply_le _ _).trans (measure_mono (subset_univ _))
    · have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hb_pos : 0 < volume (Metric.closedBall (0 : E) 1) :=
        Metric.measure_closedBall_pos volume (0 : E) one_pos
      rw [ENNReal.top_rpow_of_pos hd_pos, ENNReal.mul_top hb_pos.ne']
      exact le_top
  · set ρ := r.toReal
    have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
    have heball : Metric.closedEBall x r = Metric.closedBall x ρ := by
      ext y
      rw [Metric.mem_closedEBall, Metric.mem_closedBall, edist_dist]
      exact ENNReal.ofReal_le_iff_le_toReal hr_ntop
    calc (volume.restrict (Metric.closedBall (0 : E) R)) (Metric.closedEBall x r)
        ≤ volume (Metric.closedEBall x r) := Measure.restrict_apply_le _ _
      _ = volume (Metric.closedBall x ρ) := by rw [heball]
      _ = ENNReal.ofReal (ρ ^ Module.finrank ℝ E) * volume (Metric.closedBall (0 : E) 1) :=
          Measure.addHaar_closedBall' volume x hρ_nn
      _ = volume (Metric.closedBall (0 : E) 1) * r ^ (Module.finrank ℝ E : ℝ) := by
          rw [mul_comm, ← Real.rpow_natCast,
            ← ENNReal.ofReal_rpow_of_nonneg hρ_nn (Nat.cast_nonneg _),
            ENNReal.ofReal_toReal hr_ntop]

/-- **Power-law Fourier decay implies finite Riesz `s`-energy**: if a finite Borel measure `μ` on
`E` obeys `‖charFun μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)` for all `‖ξ‖ > R` (`0 < R`), then
`rieszEnergy s μ < ⊤` for every `s` satisfying `0 ≤ s < min (Module.finrank ℝ E) β`. -/
theorem rieszEnergy_lt_top_of_charFun_decay
    {μ : Measure E} [IsFiniteMeasure μ] {β C R s : ℝ} (hR : 0 < R)
    (hdecay : ∀ ξ : E, R < ‖ξ‖ → ‖charFun μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2))
    (hs0 : 0 ≤ s) (hsd : s < (Module.finrank ℝ E : ℝ)) (hsβ : s < β) :
    rieszEnergy s μ < ⊤ := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [rieszEnergy_zero_exp]
    exact ENNReal.pow_lt_top (measure_lt_top μ univ)
  rw [rieszEnergy_lt_top_iff_lintegral_charFun_lt_top μ hs_pos hsd]
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hsplit : (univ : Set E) = Metric.closedBall (0 : E) R ∪ {ξ : E | R < ‖ξ‖} := by
    ext ξ
    simp only [mem_univ, mem_union, Metric.mem_closedBall, dist_zero_right, true_iff]
    exact le_or_gt ‖ξ‖ R
  rw [← setLIntegral_univ, hsplit]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · let ν := volume.restrict (Metric.closedBall (0 : E) R)
    have hfin_ν : IsFiniteMeasure ν := ⟨by
      rw [Measure.restrict_apply_univ]
      exact IsCompact.measure_lt_top (isCompact_closedBall (0 : E) R)⟩
    have hFrost := isFrostmanMeasure_volume_restrict_closedBall (E := E) R
    have hpot_lt : rieszPotentialMeasure (d - s) ν 0 < ⊤ :=
      hFrost.rieszPotentialMeasure_lt_top (by linarith) (by linarith) 0
    calc ∫⁻ ξ in Metric.closedBall (0 : E) R, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)
        ≤ ∫⁻ ξ in Metric.closedBall (0 : E) R,
            ENNReal.ofReal (μ.real univ ^ 2) * edist (0 : E) ξ ^ (-(d - s)) := by
          refine setLIntegral_mono' measurableSet_closedBall fun ξ _ ↦ ?_
          have hfour : ‖charFun μ ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (μ.real univ ^ 2) := by
            rw [enorm_sq_eq_ofReal]
            exact ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2)
          have hnorm_ed : ‖ξ‖ₑ ^ (s - d) = edist (0 : E) ξ ^ (-(d - s)) := by
            have hed : edist (0 : E) ξ = ‖ξ‖ₑ := by rw [edist_comm, edist_zero_right]
            have hexp : s - d = -(d - s) := by ring
            rw [hed, hexp]
          rw [hnorm_ed]
          exact mul_le_mul_left hfour _
      _ = ENNReal.ofReal (μ.real univ ^ 2) * rieszPotentialMeasure (d - s) ν 0 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rieszPotentialMeasure_def]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpot_lt
  · have hm_out : MeasurableSet {ξ : E | R < ‖ξ‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    calc ∫⁻ ξ in {ξ : E | R < ‖ξ‖}, ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d)
        ≤ ∫⁻ ξ in {ξ : E | R < ‖ξ‖},
            ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (‖ξ‖ ^ (-(d + β - s))) := by
          refine setLIntegral_mono' hm_out fun ξ hξ ↦ ?_
          have hxi_pos : 0 < ‖ξ‖ := hR.trans hξ
          have hsq : ‖charFun μ ξ‖ ^ 2 ≤ C ^ 2 * ‖ξ‖ ^ (-β) := by
            have h1 := hdecay ξ hξ
            calc ‖charFun μ ξ‖ ^ 2
                ≤ (C * ‖ξ‖ ^ (-β / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = C ^ 2 * (‖ξ‖ ^ (-β / 2)) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]
              _ = C ^ 2 * ‖ξ‖ ^ (-β) := by rw [← Real.rpow_mul hxi_pos.le]; ring_nf
          have hlhs_eq : ‖charFun μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - d) =
              ENNReal.ofReal (‖charFun μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - d)) := by
            rw [enorm_sq_eq_ofReal, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxi_pos,
              ← ENNReal.ofReal_mul (sq_nonneg _)]
          rw [hlhs_eq, ← ENNReal.ofReal_mul (sq_nonneg C)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖charFun μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - d)
              ≤ (C ^ 2 * ‖ξ‖ ^ (-β)) * ‖ξ‖ ^ (s - d) :=
                mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hxi_pos.le _)
            _ = C ^ 2 * ‖ξ‖ ^ (-(d + β - s)) := by
                rw [mul_assoc, ← Real.rpow_add hxi_pos]
                congr 2; ring
      _ = ENNReal.ofReal (C ^ 2) *
            ∫⁻ ξ in {ξ : E | R < ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (-(d + β - s))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          refine (Measure.setLIntegral_ofReal_norm_rpow_neg_le volume (by linarith) hR).trans_lt ?_
          exact ENNReal.mul_lt_top
            ((measure_mono Metric.ball_subset_closedBall).trans_lt
              (IsCompact.measure_lt_top (isCompact_closedBall (0 : E) 1)))
            ENNReal.ofReal_lt_top

/-- **Fourier dimension inequality**: if a nonzero finite Borel measure `μ` on `E` gives zero outer
measure to `Fᶜ` and obeys `‖charFun μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)` for all `‖ξ‖ > R`
(`0 ≤ β`, `0 < R`), then `ENNReal.ofReal (min (Module.finrank ℝ E) β) ≤ dimH F`. -/
theorem ofReal_min_le_dimH_of_charFun_decay
    {μ : Measure E} [IsFiniteMeasure μ] {F : Set E} {β C R : ℝ}
    (hβ : 0 ≤ β) (hR : 0 < R) (hμ0 : μ univ ≠ 0) (hF : μ Fᶜ = 0)
    (hdecay : ∀ ξ : E, R < ‖ξ‖ → ‖charFun μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)) :
    ENNReal.ofReal (min (Module.finrank ℝ E : ℝ) β) ≤ dimH F := by
  set m : ℝ := min (Module.finrank ℝ E : ℝ) β
  have hm0 : 0 ≤ m := le_min (Nat.cast_nonneg _) hβ
  rcases eq_or_lt_of_le hm0 with hm_zero | hm_pos
  · simp [← hm_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hεm : m ≤ (ε : ℝ)
  · calc ENNReal.ofReal m
        ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hεm
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ dimH F + (ε : ℝ≥0∞) := le_add_self
  · push Not at hεm
    set s : ℝ := m - (ε : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr hεm.le
    have hsm : s < m := sub_lt_self m (NNReal.coe_pos.mpr hε)
    have hsd : s < (Module.finrank ℝ E : ℝ) := hsm.trans_le (min_le_left _ _)
    have hsβ : s < β := hsm.trans_le (min_le_right _ _)
    have hRE : rieszEnergy s μ < ⊤ :=
      rieszEnergy_lt_top_of_charFun_decay hR hdecay hs0 hsd hsβ
    have hle : ENNReal.ofReal s ≤ dimH F :=
      ofReal_le_dimH_of_rieszEnergy_lt_top hs0 hμ0 hF hRE
    have hm_sum : m = s + (ε : ℝ) := (sub_add_cancel m (ε : ℝ)).symm
    calc ENNReal.ofReal m
        = ENNReal.ofReal (s + (ε : ℝ)) := congrArg ENNReal.ofReal hm_sum
      _ = ENNReal.ofReal s + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hs0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ dimH F + (ε : ℝ≥0∞) := by gcongr

/-- **Full Hausdorff dimension from critical Fourier decay**: if a nonzero finite Borel measure `μ`
concentrated on `F ⊆ E` satisfies `‖charFun μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)` outside a ball for some
`β ≥ Module.finrank ℝ E`, then `dimH F = Module.finrank ℝ E`. -/
theorem dimH_eq_finrank_of_charFun_decay
    {μ : Measure E} [IsFiniteMeasure μ] {F : Set E} {β C R : ℝ}
    (hR : 0 < R) (hμ0 : μ univ ≠ 0) (hF : μ Fᶜ = 0)
    (hβ : (Module.finrank ℝ E : ℝ) ≤ β)
    (hdecay : ∀ ξ : E, R < ‖ξ‖ → ‖charFun μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)) :
    dimH F = (Module.finrank ℝ E : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · calc dimH F
        ≤ dimH (univ : Set E) := dimH_mono (subset_univ F)
      _ = (Module.finrank ℝ E : ℝ≥0∞) := Real.dimH_univ_eq_finrank E
  · have hβ0 : 0 ≤ β := (Nat.cast_nonneg _).trans hβ
    have hle := ofReal_min_le_dimH_of_charFun_decay hβ0 hR hμ0 hF hdecay
    rwa [min_eq_left hβ, ENNReal.ofReal_natCast] at hle

/-- **`2π`-frequency Fourier dimension inequality** on `EuclideanSpace ℝ (Fin d)`: power-law decay
`‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)` for `‖ξ‖ > R` implies
`ENNReal.ofReal (min d β) ≤ dimH F`. -/
theorem ofReal_min_le_dimH_of_fourierMeasure_decay {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {F : Set (EuclideanSpace ℝ (Fin d))} {β C R : ℝ}
    (hβ : 0 ≤ β) (hR : 0 < R) (hμ0 : μ univ ≠ 0) (hF : μ Fᶜ = 0)
    (hdecay : ∀ ξ : EuclideanSpace ℝ (Fin d), R < ‖ξ‖ →
      ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)) :
    ENNReal.ofReal (min (d : ℝ) β) ≤ dimH F := by
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set C' : ℝ := C * (2 * Real.pi) ^ (β / 2)
  have hR' : 0 < 2 * Real.pi * R := by positivity
  have hle : ENNReal.ofReal (min (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) β) ≤ dimH F := by
    refine ofReal_min_le_dimH_of_charFun_decay (C := C') hβ hR' hμ0 hF fun η hη ↦ ?_
    set ξ : EuclideanSpace ℝ (Fin d) := (-(2 * Real.pi)⁻¹) • η
    have hη_eq : η = -(2 * Real.pi) • ξ := by
      dsimp only [ξ]
      rw [neg_smul, smul_smul, mul_neg, neg_smul, neg_neg,
        mul_inv_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_smul]
    have hξ_norm : ‖ξ‖ = (2 * Real.pi)⁻¹ * ‖η‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have hR_lt_ξ : R < ‖ξ‖ := by
      rw [hξ_norm, lt_inv_mul_iff₀ (mul_pos two_pos Real.pi_pos)]
      exact hη
    have hη_pos : 0 < ‖η‖ := hR'.trans hη
    calc ‖charFun μ η‖
        = ‖fourierMeasure μ ξ‖ := by rw [fourierMeasure_eq_charFun, ← hη_eq]
      _ ≤ C * ‖ξ‖ ^ (-β / 2) := hdecay ξ hR_lt_ξ
      _ = C' * ‖η‖ ^ (-β / 2) := by
          rw [hξ_norm, Real.mul_rpow (inv_nonneg.mpr (by positivity)) hη_pos.le,
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
            show -(-β / 2) = β / 2 by ring]
          ring
  rwa [hfinrank] at hle

end FourierDimension

/-! ### Concrete positive and negative witnesses on `ℝ` -/

section Witnesses

/-- **Positive Fourier-decay witness on `ℝ`**: the characteristic function of Lebesgue measure
restricted to `[0, 1] ⊆ ℝ` satisfies `‖charFun (volume.restrict [0, 1]) ξ‖ ≤ 2 * ‖ξ‖ ^ (-1)` for
all `ξ ≠ 0` (decay exponent `β = 2 > 1 = finrank ℝ ℝ`). -/
theorem norm_charFun_volume_restrict_Icc_le {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖charFun (volume.restrict (Icc (0 : ℝ) 1)) ξ‖ ≤ 2 * ‖ξ‖ ^ (-1 : ℝ) := by
  set c : ℂ := (ξ : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ) Complex.I_ne_zero
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * c) / c)
      (Complex.exp ((x : ℂ) * c)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * c) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const c
    convert hd1.cexp.div_const c using 1
    field_simp [hc_ne]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp ((x : ℂ) * c)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc : ∫ x in (0 : ℝ)..1, Complex.exp ((x : ℂ) * c) =
      Complex.exp c / c - 1 / c := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint
  have hfour_eq : charFun (volume.restrict (Icc (0 : ℝ) 1)) ξ =
      (Complex.exp c - 1) / c := by
    rw [charFun_apply_real, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ x in (0 : ℝ)..1, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) =
        ∫ x in (0 : ℝ)..1, Complex.exp ((x : ℂ) * c) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 1; simp [c]; ring
    rw [hcongr, hftc, sub_div]
  have hexp_norm : ‖Complex.exp c - 1‖ ≤ 2 := by
    calc ‖Complex.exp c - 1‖
        ≤ ‖Complex.exp c‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hc_norm : ‖c‖ = ‖ξ‖ := by simp [c]
  rw [hfour_eq, norm_div, hc_norm, Real.rpow_neg_one]
  calc ‖Complex.exp c - 1‖ / ‖ξ‖
      ≤ 2 / ‖ξ‖ := div_le_div_of_nonneg_right hexp_norm (norm_nonneg ξ)
    _ = 2 * ‖ξ‖⁻¹ := div_eq_mul_inv 2 ‖ξ‖

/-- **Negative Fourier-decay witness on `ℝ`**: the Dirac mass `Measure.dirac (0 : ℝ)` has constant
unit characteristic function, and for every `0 < s < 1` its weighted quadratic Fourier integral
equals `⊤` (matching `rieszEnergy s (Measure.dirac (0 : ℝ)) = ⊤`). -/
theorem lintegral_charFun_dirac_eq_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∫⁻ ξ : ℝ, ‖charFun (Measure.dirac (0 : ℝ)) ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - 1)) = ⊤ := by
  have hs1' : s < (Module.finrank ℝ ℝ : ℝ) := by simpa [Module.finrank_self] using hs1
  by_contra hne
  have hlt : (∫⁻ ξ : ℝ, ‖charFun (Measure.dirac (0 : ℝ)) ξ‖ₑ ^ 2 *
      ‖ξ‖ₑ ^ (s - (Module.finrank ℝ ℝ : ℝ))) < ⊤ := by
    simpa [Module.finrank_self] using lt_top_iff_ne_top.mpr hne
  have hRE := (rieszEnergy_lt_top_iff_lintegral_charFun_lt_top
    (Measure.dirac (0 : ℝ)) hs0 hs1').mpr hlt
  exact hRE.ne (rieszEnergy_dirac_of_pos hs0 (0 : ℝ))

end Witnesses

end MeasureTheory
