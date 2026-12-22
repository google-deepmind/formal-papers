module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Hankel-Type Gevrey Contours and Vertical Line Deformation

This module defines the fractional Hankel-type contour integral $\int_\Gamma F(s)\,ds$ formed by
the rays $\mathrm{Re} s = -c\,|\mathrm{Im} s|^\Psi$ ($|\mathrm{Im} s| \ge R_1$,
with $c > 0$ and $\Psi > 0$) closed across the finite bridge around $\mathrm{Re} s = \sigma$
for $|\mathrm{Im} s| \le R_1$, and establishes the homotopy deformation identity to the
Bromwich vertical line $\mathrm{Re} s = \sigma$ as well as the explicit contour residues for
$e^{ts}/s$ and $e^{ts}/s^2$.

## Main declarations

* `Semigroups.GevreyContour.omega_rpow_mul_exp_neg_le`
* `Semigroups.GevreyContour.contourGamma`
* `Semigroups.GevreyContour.ContourIntegrable`
* `Semigroups.GevreyContour.contourGamma_congr`
* `Semigroups.GevreyContour.contourGamma_add`
* `Semigroups.GevreyContour.contourGamma_sub`
* `Semigroups.GevreyContour.contourGamma_smul`
* `Semigroups.GevreyContour.contourGamma_apply_clm`
* `Semigroups.GevreyContour.contourGamma_eq_vertical`
* `Semigroups.GevreyContour.contourIntegrable_cexp_div_pow`
* `Semigroups.GevreyContour.contourGamma_cexp_div_id`
* `Semigroups.GevreyContour.contourGamma_cexp_div_sq`

## References

* Fredy M. Sobrado Suárez, Lesly D. Barbosa Sobrado, Gabriel L. Lacerda de Araujo, Filomena B.
  Rodrigues Mendes, *Stability and Regularity for Double Wall Carbon Nanotubes Modeled as
  Timoshenko Beams with Thermoelastic Effects and Intermediate Damping*, arXiv:2309.04906 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace Semigroups.GevreyContour

/-! ### 1. Exponential-Power Bounds and Hankel-Type Contour Definition -/

private lemma rpow_mul_exp_neg_le {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    u ^ a * Real.exp (-u) ≤ a ^ a := by
  have hlog : Real.log (u / a) ≤ u / a - 1 := Real.log_le_sub_one_of_pos (div_pos hu ha)
  have hmul : a * Real.log (u / a) ≤ u := by
    have h1 := mul_le_mul_of_nonneg_left hlog ha.le
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h1
    linarith
  have hexp : (u / a) ^ a ≤ Real.exp u := by
    rw [Real.rpow_def_of_pos (div_pos hu ha), mul_comm]
    exact Real.exp_le_exp.mpr hmul
  have h1 := mul_le_mul_of_nonneg_right hexp (mul_nonneg (Real.rpow_nonneg ha.le a)
    (Real.exp_pos (-u)).le)
  calc u ^ a * Real.exp (-u)
      = (u / a) ^ a * (a ^ a * Real.exp (-u)) := by
          rw [Real.div_rpow hu.le ha.le]
          field_simp [(Real.rpow_pos_of_pos ha a).ne']
    _ ≤ Real.exp u * (a ^ a * Real.exp (-u)) := h1
    _ = a ^ a := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Polynomial-times-stretched-exponential decay bound: for `Ψ > 0`, `c > 0`, `a₀ > 0`, `n : ℕ`,
and `ω ≥ 1`,
`ω ^ n * exp (-(c * a₀) * ω ^ Ψ) ≤ ((n + 2) / (Ψ * c * a₀)) ^ ((n + 2) / Ψ) * ω ^ (-2)`. -/
theorem omega_rpow_mul_exp_neg_le {Ψ c a₀ : ℝ} {n : ℕ} (hΨ : 0 < Ψ) (hc : 0 < c)
    (ha₀ : 0 < a₀) {ω : ℝ} (hω : 1 ≤ ω) :
    ω ^ n * Real.exp (-(c * a₀) * ω ^ Ψ) ≤
      ((n + 2 : ℝ) / (Ψ * c * a₀)) ^ ((n + 2 : ℝ) / Ψ) * ω ^ (-2 : ℝ) := by
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω
  have ha_pos : 0 < (n + 2 : ℝ) / Ψ := by positivity
  have hu_pos : 0 < c * a₀ * ω ^ Ψ := by positivity
  have hbase := rpow_mul_exp_neg_le ha_pos hu_pos
  have hrpow_eq : (c * a₀ * ω ^ Ψ) ^ ((n + 2 : ℝ) / Ψ) =
      (c * a₀) ^ ((n + 2 : ℝ) / Ψ) * (ω ^ n * ω ^ (2 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hω_pos.le Ψ), ← Real.rpow_mul hω_pos.le]
    have hexp : Ψ * ((n + 2 : ℝ) / Ψ) = (n : ℝ) + 2 := by field_simp [hΨ.ne']
    rw [hexp, Real.rpow_add hω_pos, Real.rpow_natCast]
  have hneg : -(c * a₀ * ω ^ Ψ) = -(c * a₀) * ω ^ Ψ := by ring
  rw [hrpow_eq, hneg] at hbase
  have hca_pos : 0 < (c * a₀) ^ ((n + 2 : ℝ) / Ψ) := Real.rpow_pos_of_pos (by positivity) _
  have hω2_pos : 0 < ω ^ (2 : ℝ) := Real.rpow_pos_of_pos hω_pos 2
  have hdiv : ((n + 2 : ℝ) / Ψ) ^ ((n + 2 : ℝ) / Ψ) / (c * a₀) ^ ((n + 2 : ℝ) / Ψ) =
      ((n + 2 : ℝ) / (Ψ * c * a₀)) ^ ((n + 2 : ℝ) / Ψ) := by
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1; ring
  calc ω ^ n * Real.exp (-(c * a₀) * ω ^ Ψ)
      = (ω ^ n * ω ^ (2 : ℝ) * Real.exp (-(c * a₀) * ω ^ Ψ)) * ω ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hω_pos.le]; field_simp [hω2_pos.ne']
    _ ≤ (((n + 2 : ℝ) / Ψ) ^ ((n + 2 : ℝ) / Ψ) / (c * a₀) ^ ((n + 2 : ℝ) / Ψ)) *
          ω ^ (-2 : ℝ) := by
          gcongr
          calc ω ^ n * ω ^ (2 : ℝ) * Real.exp (-(c * a₀) * ω ^ Ψ)
              = ((c * a₀) ^ ((n + 2 : ℝ) / Ψ) * (ω ^ n * ω ^ (2 : ℝ)) *
                  Real.exp (-(c * a₀) * ω ^ Ψ)) / (c * a₀) ^ ((n + 2 : ℝ) / Ψ) := by
                    field_simp [hca_pos.ne']
            _ ≤ ((n + 2 : ℝ) / Ψ) ^ ((n + 2 : ℝ) / Ψ) / (c * a₀) ^ ((n + 2 : ℝ) / Ψ) := by
                    gcongr
    _ = ((n + 2 : ℝ) / (Ψ * c * a₀)) ^ ((n + 2 : ℝ) / Ψ) * ω ^ (-2 : ℝ) := by rw [hdiv]

/-- Fractional Hankel-type contour integral $\int_{\Gamma(c, \Psi, R_1, \sigma)} F(s)\,ds$. -/
@[expose]
def contourGamma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c Ψ R₁ σ : ℝ) (F : ℂ → E) : E :=
  (∫ ω in Ioi R₁, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
      F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) +
    (∫ x in (-c * R₁ ^ Ψ)..σ, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) +
    Complex.I • (∫ y in (-R₁)..R₁, F ((σ : ℂ) + (y : ℂ) * Complex.I)) -
    (∫ x in (-c * R₁ ^ Ψ)..σ, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) +
    (∫ ω in Ioi R₁, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
      F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I))

/-- Unfolding identity for `contourGamma`. -/
theorem contourGamma_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c Ψ R₁ σ : ℝ) (F : ℂ → E) :
    contourGamma c Ψ R₁ σ F =
      (∫ ω in Ioi R₁, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) +
        (∫ x in (-c * R₁ ^ Ψ)..σ, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-R₁)..R₁, F ((σ : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ x in (-c * R₁ ^ Ψ)..σ, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) +
        (∫ ω in Ioi R₁, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) :=
  rfl

/-- Piece-by-piece integrability predicate for `contourGamma c Ψ R₁ σ F`. -/
@[expose]
def ContourIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c Ψ R₁ σ : ℝ) (F : ℂ → E) : Prop :=
  IntegrableOn (fun ω : ℝ ↦ (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
      F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) (Ioi R₁) ∧
    IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (R₁ : ℂ) * Complex.I))
      volume (-c * R₁ ^ Ψ) σ ∧
    IntervalIntegrable (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I)) volume (-R₁) R₁ ∧
    IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (R₁ : ℂ) * Complex.I))
      volume (-c * R₁ ^ Ψ) σ ∧
    IntegrableOn (fun ω : ℝ ↦ (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
      F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) (Ioi R₁)

/-- Unfolding identity for `ContourIntegrable`. -/
theorem ContourIntegrable_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c Ψ R₁ σ : ℝ) (F : ℂ → E) :
    ContourIntegrable c Ψ R₁ σ F =
      (IntegrableOn (fun ω : ℝ ↦ (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) (Ioi R₁) ∧
        IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (R₁ : ℂ) * Complex.I))
          volume (-c * R₁ ^ Ψ) σ ∧
        IntervalIntegrable (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I)) volume (-R₁) R₁ ∧
        IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (R₁ : ℂ) * Complex.I))
          volume (-c * R₁ ^ Ψ) σ ∧
        IntegrableOn (fun ω : ℝ ↦ (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) (Ioi R₁)) :=
  rfl

/-- Congruence of `contourGamma` under pointwise equality. -/
theorem contourGamma_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c Ψ R₁ σ : ℝ} {F G : ℂ → E} (hFG : ∀ z : ℂ, F z = G z) :
    contourGamma c Ψ R₁ σ F = contourGamma c Ψ R₁ σ G := by
  simp only [contourGamma, hFG]

/-- Linearity of `contourGamma` with respect to addition of contour-integrable functions. -/
theorem contourGamma_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c Ψ R₁ σ : ℝ} {F G : ℂ → E} (hF : ContourIntegrable c Ψ R₁ σ F)
    (hG : ContourIntegrable c Ψ R₁ σ G) :
    contourGamma c Ψ R₁ σ (fun z ↦ F z + G z) =
      contourGamma c Ψ R₁ σ F + contourGamma c Ψ R₁ σ G := by
  simp only [contourGamma, smul_add]
  rw [integral_add hF.1 hG.1, intervalIntegral.integral_add hF.2.1 hG.2.1,
    intervalIntegral.integral_add hF.2.2.1 hG.2.2.1, smul_add,
    intervalIntegral.integral_add hF.2.2.2.1 hG.2.2.2.1, integral_add hF.2.2.2.2 hG.2.2.2.2]
  module

/-- Linearity of `contourGamma` with respect to subtraction of contour-integrable functions. -/
theorem contourGamma_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c Ψ R₁ σ : ℝ} {F G : ℂ → E} (hF : ContourIntegrable c Ψ R₁ σ F)
    (hG : ContourIntegrable c Ψ R₁ σ G) :
    contourGamma c Ψ R₁ σ (fun z ↦ F z - G z) =
      contourGamma c Ψ R₁ σ F - contourGamma c Ψ R₁ σ G := by
  simp only [contourGamma, smul_sub]
  rw [integral_sub hF.1 hG.1, intervalIntegral.integral_sub hF.2.1 hG.2.1,
    intervalIntegral.integral_sub hF.2.2.1 hG.2.2.1, smul_sub,
    intervalIntegral.integral_sub hF.2.2.2.1 hG.2.2.2.1, integral_sub hF.2.2.2.2 hG.2.2.2.2]
  module

/-- Homogeneity of `contourGamma` under complex scalar multiplication. -/
theorem contourGamma_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c Ψ R₁ σ : ℝ} (α : ℂ) (F : ℂ → E) :
    contourGamma c Ψ R₁ σ (fun z ↦ α • F z) = α • contourGamma c Ψ R₁ σ F := by
  simp only [contourGamma, smul_comm _ α, integral_smul, intervalIntegral.integral_smul,
    smul_add, smul_sub]

/-- Commutation of `contourGamma` with a continuous complex-linear map. -/
theorem contourGamma_apply_clm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    (L : E →L[ℂ] E') {c Ψ R₁ σ : ℝ} {F : ℂ → E} (hF : ContourIntegrable c Ψ R₁ σ F) :
    L (contourGamma c Ψ R₁ σ F) = contourGamma c Ψ R₁ σ (fun z ↦ L (F z)) := by
  rw [contourGamma, contourGamma, L.map_add, L.map_sub, L.map_add, L.map_add, L.map_smul,
    ← L.integral_comp_comm hF.1, ← L.intervalIntegral_comp_comm hF.2.1,
    ← L.intervalIntegral_comp_comm hF.2.2.1, ← L.intervalIntegral_comp_comm hF.2.2.2.1,
    ← L.integral_comp_comm hF.2.2.2.2]
  simp only [L.map_smul]

/-! ### 2. Homotopy Deformation to Vertical Lines and Exponential Contour Identities -/

private lemma contourGamma_sub_contourGamma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c Ψ R₁ σ₁ σ₂ : ℝ} {F : ℂ → E}
    (hbot₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (R₁ : ℂ) * Complex.I))
      volume (-c * R₁ ^ Ψ) σ₂)
    (hbot₁₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) volume σ₂ σ₁)
    (htop₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (R₁ : ℂ) * Complex.I))
      volume (-c * R₁ ^ Ψ) σ₂)
    (htop₁₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) volume σ₂ σ₁) :
    contourGamma c Ψ R₁ σ₁ F - contourGamma c Ψ R₁ σ₂ F =
      (∫ x in σ₂..σ₁, F ((x : ℂ) + ((-R₁ : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) := by
  have hb : (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) -
      (∫ x in (-c * R₁ ^ Ψ)..σ₂, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) =
      ∫ x in σ₂..σ₁, F ((x : ℂ) + ((-R₁ : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hbot₂ hbot₁₂]
    simp only [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]; abel
  have ht : (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) -
      (∫ x in (-c * R₁ ^ Ψ)..σ₂, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) =
      ∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals htop₂ htop₁₂]; abel
  simp only [contourGamma]
  calc _ = ((∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) -
          (∫ x in (-c * R₁ ^ Ψ)..σ₂, F ((x : ℂ) - (R₁ : ℂ) * Complex.I))) -
        ((∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) -
          (∫ x in (-c * R₁ ^ Ψ)..σ₂, F ((x : ℂ) + (R₁ : ℂ) * Complex.I))) +
        Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) := by module
    _ = _ := by rw [hb, ht]

private lemma cauchy_homotopy_branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {F : ℂ → E} (hF : DifferentiableOn ℂ F U)
    {c Ψ R₁ R σ₁ sg : ℝ} (hΨ0 : 0 < Ψ) (hR₁ : 0 < R₁) (hR : R₁ ≤ R)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc R₁ R,
      ((((1 - s) * σ₁ + s * (-c * ω ^ Ψ) : ℝ) : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I) ∈ U) :
    (∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + (sg : ℂ) * Complex.I) •
        F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I)) -
      (∫ ω in R₁..R, ((sg : ℂ) * Complex.I) •
        F ((σ₁ : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I)) =
      -(∫ x in (-c * R ^ Ψ)..σ₁, F ((x : ℂ) + ((sg * R : ℝ) : ℂ) * Complex.I)) +
        (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) + ((sg * R₁ : ℝ) : ℂ) * Complex.I)) := by
  let γ : ℝ → ℝ → ℂ := fun s ω ↦
    (((1 - s) * σ₁ + s * (-c * ω ^ Ψ) : ℝ) : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I
  let dγ_dω : ℝ → ℝ → ℂ := fun s ω ↦
    (((-s * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + (sg : ℂ) * Complex.I)
  let dγ_ds : ℝ → ℂ := fun ω ↦ ((-σ₁ - c * ω ^ Ψ : ℝ) : ℂ)
  let G : ℝ → ℝ → E := fun s ω ↦ dγ_dω s ω • F (γ s ω)
  let G' : ℝ → ℝ → E := fun s ω ↦
    ((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) • F (γ s ω) + dγ_dω s ω • (dγ_ds ω • deriv F (γ s ω))
  have hrpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ Ψ) (Set.univ ×ˢ Icc R₁ R) :=
    continuousOn_snd.rpow_const fun p hp ↦ Or.inl (lt_of_lt_of_le hR₁ hp.2.1).ne'
  have hrpow1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ (Ψ - 1)) (Set.univ ×ˢ Icc R₁ R) :=
    continuousOn_snd.rpow_const fun p hp ↦ Or.inl (lt_of_lt_of_le hR₁ hp.2.1).ne'
  have hγ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Set.univ ×ˢ Icc R₁ R) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (((continuousOn_const.sub continuousOn_fst).mul continuousOn_const).add
        (continuousOn_fst.mul (continuousOn_const.mul hrpow)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul
        continuous_const).continuousOn
  have hK_comp : IsCompact ((fun p : ℝ × ℝ ↦ γ p.1 p.2) '' (Icc 0 1 ×ˢ Icc R₁ R)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hγ_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
  obtain ⟨δ, hδ, hthick⟩ := hK_comp.exists_thickening_subset_open hU
    (by rintro _ ⟨⟨s, ω⟩, ⟨hs, hω⟩, rfl⟩; exact hmem s hs ω hω)
  let M_lip : ℝ := |σ₁| + |c| * R ^ Ψ + 1
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁ hR
  have hM_lip_pos : 0 < M_lip := by dsimp only [M_lip]; positivity
  let r : ℝ := δ / (2 * M_lip)
  have hr_pos : 0 < r := div_pos hδ (mul_pos two_pos hM_lip_pos)
  have hball : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Metric.closedBall s₀ r, ∀ ω ∈ Icc R₁ R, γ s ω ∈ U := by
    intro s₀ hs₀ s hs ω hω
    have hω_pos : 0 < ω := lt_of_lt_of_le hR₁ hω.1
    have hωΨ : ω ^ Ψ ≤ R ^ Ψ := Real.rpow_le_rpow hω_pos.le hω.2 hΨ0.le
    have hdiff_eq : γ s ω - γ s₀ ω = (((s - s₀) * (-σ₁ - c * ω ^ Ψ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [γ]; ring
    have hdist_le : dist (γ s ω) (γ s₀ ω) < δ := by
      rw [Complex.dist_eq, hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have h2 : |-σ₁ - c * ω ^ Ψ| ≤ M_lip := by
        calc |-σ₁ - c * ω ^ Ψ| = |σ₁ + c * ω ^ Ψ| := by rw [← abs_neg]; ring_nf
          _ ≤ |σ₁| + |c| * ω ^ Ψ := by
              simpa only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hω_pos.le Ψ)] using
                abs_add_le σ₁ (c * ω ^ Ψ)
          _ ≤ |σ₁| + |c| * R ^ Ψ := by gcongr
          _ ≤ M_lip := by dsimp only [M_lip]; linarith
      calc |s - s₀| * |-σ₁ - c * ω ^ Ψ| ≤ r * M_lip :=
            mul_le_mul (Metric.mem_closedBall.mp hs) h2 (abs_nonneg _) hr_pos.le
        _ = δ / 2 := by dsimp only [r]; field_simp [hM_lip_pos.ne']
        _ < δ := half_lt_self hδ
    exact hthick (Metric.mem_thickening_iff.mpr ⟨γ s₀ ω, ⟨⟨s₀, ω⟩, ⟨hs₀, hω⟩, rfl⟩, hdist_le⟩)
  have hFd : DifferentiableOn ℂ (deriv F) U := hF.deriv hU
  have hdω_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dγ_dω p.1 p.2) (Set.univ ×ˢ Icc R₁ R) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((((continuousOn_fst.neg.mul continuousOn_const).mul continuousOn_const).mul
        hrpow1))).add continuousOn_const
  let I : ℝ → E := fun s ↦ ∫ ω in R₁..R, G s ω
  have hI_deriv : ∀ s₀ ∈ Icc (0 : ℝ) 1,
      HasDerivAt I (dγ_ds R • F (γ s₀ R) - dγ_ds R₁ • F (γ s₀ R₁)) s₀ := by
    intro s₀ hs₀
    let S₀ : Set ℝ := Metric.closedBall s₀ r
    have hγ_S₀ : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (S₀ ×ˢ Icc R₁ R) :=
      hγ_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)
    have hγ_sub : MapsTo (fun p : ℝ × ℝ ↦ γ p.1 p.2) (S₀ ×ˢ Icc R₁ R) U :=
      fun _ hp ↦ hball s₀ hs₀ _ hp.1 _ hp.2
    have hF_comp := hF.continuousOn.comp hγ_S₀ hγ_sub
    have hdF_comp := hFd.continuousOn.comp hγ_S₀ hγ_sub
    have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (S₀ ×ˢ Icc R₁ R) :=
      (hdω_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)).smul hF_comp
    have hG'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (S₀ ×ˢ Icc R₁ R) :=
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (hrpow1.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)))).smul
          hF_comp).add
        ((hdω_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)).smul
          ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub
            (continuousOn_const.mul
              (hrpow.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))))).smul hdF_comp))
    obtain ⟨pm, _, hpm_max⟩ := ((isCompact_closedBall s₀ r).prod isCompact_Icc).exists_isMaxOn
      ⟨(s₀, R₁), Metric.mem_closedBall_self hr_pos.le, left_mem_Icc.mpr hR⟩ hG'_cont.norm
    have hdiff_s : ∀ ω ∈ uIoc R₁ R, ∀ s ∈ Metric.ball s₀ r,
        HasDerivAt (fun u ↦ G u ω) (G' s ω) s := by
      intro ω hω s hs
      rw [uIoc_of_le hR] at hω
      have hmem_U := hball s₀ hs₀ s (Metric.ball_subset_closedBall hs) ω ⟨hω.1.le, hω.2⟩
      have hγ_s : HasDerivAt (fun u : ℝ ↦ γ u ω) (dγ_ds ω) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        have hlin : HasDerivAt (fun u : ℝ ↦ (1 - u) * σ₁ + u * (-c * ω ^ Ψ))
            (-σ₁ - c * ω ^ Ψ) s :=
          ((h1.mul_const σ₁).fun_add ((hasDerivAt_id s).mul_const (-c * ω ^ Ψ))).congr_deriv
            (by ring)
        simpa only [γ, dγ_ds] using hlin.ofReal_comp.add_const (((sg * ω : ℝ) : ℂ) * Complex.I)
      have hdω_s : HasDerivAt (fun u : ℝ ↦ dγ_dω u ω) ((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ -u * c * Ψ * ω ^ (Ψ - 1))
            (-c * Ψ * ω ^ (Ψ - 1)) s := by
          have heq : (fun u : ℝ ↦ -u * c * Ψ * ω ^ (Ψ - 1)) =
              fun u : ℝ ↦ -u * (c * Ψ * ω ^ (Ψ - 1)) := by ext u; ring
          rw [heq]
          exact (((hasDerivAt_id s).fun_neg).mul_const (c * Ψ * ω ^ (Ψ - 1))).congr_deriv
            (by ring)
        simpa only [dγ_dω] using hlin.ofReal_comp.add_const ((sg : ℂ) * Complex.I)
      have hFγ_s : HasDerivAt (fun u : ℝ ↦ F (γ u ω)) (dγ_ds ω • deriv F (γ s ω)) s :=
        ((hF _ hmem_U).differentiableAt (hU.mem_nhds hmem_U)).hasDerivAt.scomp s hγ_s
      exact (hdω_s.smul hFγ_s).congr_deriv (by dsimp only [G']; rw [add_comm])
    have hG_slice : ∀ s ∈ S₀, ContinuousOn (G s) (Icc R₁ R) := fun s hs ↦
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun ω hω ↦ ⟨hs, hω⟩
    have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s₀ hr_pos)
      (by filter_upwards [Metric.ball_mem_nhds s₀ hr_pos] with s hs
          rw [uIoc_of_le hR]
          exact ((hG_slice s (Metric.ball_subset_closedBall hs)).mono
            Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by rw [← uIcc_of_le hR] at *; exact (hG_slice s₀
            (Metric.mem_closedBall_self hr_pos.le)).intervalIntegrable)
      (by rw [uIoc_of_le hR]
          exact ((hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun ω hω ↦ ⟨Metric.mem_closedBall_self hr_pos.le, hω⟩).mono
            Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall fun ω hω s hs ↦ by
        rw [uIoc_of_le hR] at hω
        exact hpm_max (⟨Metric.ball_subset_closedBall hs, hω.1.le, hω.2⟩ :
          (s, ω) ∈ S₀ ×ˢ Icc R₁ R))
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ ‖G' pm.1 pm.2‖) volume R₁ R)
      (Eventually.of_forall hdiff_s)).2
    have hftc_ω : ∫ ω in R₁..R, G' s₀ ω = dγ_ds R • F (γ s₀ R) - dγ_ds R₁ • F (γ s₀ R₁) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ω ↦ dγ_ds ω • F (γ s₀ ω))
        (fun ω hω ↦ ?_) ?_
      · rw [uIcc_of_le hR] at hω
        have hω_pos : 0 < ω := lt_of_lt_of_le hR₁ hω.1
        have hmem_U := hball s₀ hs₀ s₀ (Metric.mem_closedBall_self hr_pos.le) ω hω
        have hrpow_d : HasDerivAt (fun u : ℝ ↦ u ^ Ψ) (Ψ * ω ^ (Ψ - 1)) ω :=
          Real.hasDerivAt_rpow_const (Or.inl hω_pos.ne')
        have hd_s : HasDerivAt (fun u : ℝ ↦ dγ_ds u) ((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) ω := by
          have h1 : HasDerivAt (fun u : ℝ ↦ -σ₁ - c * u ^ Ψ) (-c * Ψ * ω ^ (Ψ - 1)) ω :=
            ((hasDerivAt_const ω (-σ₁)).fun_sub (hrpow_d.const_mul c)).congr_deriv (by ring)
          exact h1.ofReal_comp
        have hγ_ω : HasDerivAt (fun u : ℝ ↦ γ s₀ u) (dγ_dω s₀ ω) ω := by
          have hre : HasDerivAt (fun u : ℝ ↦ (1 - s₀) * σ₁ + s₀ * (-c * u ^ Ψ))
              (-s₀ * c * Ψ * ω ^ (Ψ - 1)) ω :=
            ((hasDerivAt_const ω ((1 - s₀) * σ₁)).fun_add
              ((hrpow_d.const_mul (-c)).const_mul s₀)).congr_deriv (by ring)
          have him : HasDerivAt (fun u : ℝ ↦ ((sg * u : ℝ) : ℂ) * Complex.I)
              ((sg : ℂ) * Complex.I) ω :=
            (((hasDerivAt_id ω).const_mul sg).ofReal_comp.mul_const Complex.I).congr_deriv
              (by simp)
          exact hre.ofReal_comp.add him
        have hFγ_ω : HasDerivAt (fun u : ℝ ↦ F (γ s₀ u)) (dγ_dω s₀ ω • deriv F (γ s₀ ω)) ω :=
          ((hF _ hmem_U).differentiableAt (hU.mem_nhds hmem_U)).hasDerivAt.scomp ω hγ_ω
        exact (hd_s.smul hFγ_ω).congr_deriv (by
          dsimp only [G']; rw [smul_comm (dγ_ds ω) (dγ_dω s₀ ω), add_comm])
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR]
        exact hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun ω hω ↦ ⟨Metric.mem_closedBall_self hr_pos.le, hω⟩
    exact hftc_ω ▸ hdom
  have hcont_end : ∀ ω ∈ Icc R₁ R, ContinuousOn (fun s : ℝ ↦ dγ_ds ω • F (γ s ω)) (Icc 0 1) :=
    fun ω hω ↦ (hF.continuousOn.comp
      ((hγ_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)).comp
        (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hω⟩)
      fun s hs ↦ hmem s hs ω hω).const_smul _
  have hint_R : IntervalIntegrable (fun s : ℝ ↦ dγ_ds R • F (γ s R)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hcont_end R (right_mem_Icc.mpr hR)
  have hint_R₁ : IntervalIntegrable (fun s : ℝ ↦ dγ_ds R₁ • F (γ s R₁)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hcont_end R₁ (left_mem_Icc.mpr hR)
  have hftc_s := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun s hs ↦ (hI_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hI_deriv s (Ioo_subset_Icc_self hs)) (hint_R.sub hint_R₁)
  have hI1 : I 1 = ∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + (sg : ℂ) * Complex.I) •
      F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    dsimp only [G, dγ_dω, γ]
    congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
  have hI0 : I 0 = ∫ ω in R₁..R, ((sg : ℂ) * Complex.I) •
      F ((σ₁ : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    dsimp only [G, dγ_dω, γ]
    congr 1
    · simp
    · congr 2; push_cast; ring
  have hsub_end : ∀ ω ∈ Icc R₁ R,
      ∫ s in (0 : ℝ)..1, dγ_ds ω • F (γ s ω) =
        -(∫ x in (-c * ω ^ Ψ)..σ₁, F ((x : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I)) := by
    intro ω _
    let c₀ : ℝ := -σ₁ - c * ω ^ Ψ
    let g : ℝ → E := fun x ↦ F ((x : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I)
    have hcomp : ∀ s : ℝ, dγ_ds ω • F (γ s ω) = c₀ • g (c₀ * s + σ₁) := fun s ↦ by
      have h1 : (1 - s) * σ₁ + s * (-c * ω ^ Ψ) = c₀ * s + σ₁ := by dsimp only [c₀]; ring
      simp only [dγ_ds, γ, g, c₀, h1, Complex.coe_smul]
    simp_rw [hcomp]
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_add (f := g) c₀ σ₁,
      mul_zero, zero_add, mul_one,
      show c₀ + σ₁ = -c * ω ^ Ψ by dsimp only [c₀]; ring, intervalIntegral.integral_symm]
  rw [← hI1, ← hI0, ← hftc_s, intervalIntegral.integral_sub hint_R hint_R₁,
    hsub_end R (right_mem_Icc.mpr hR), hsub_end R₁ (left_mem_Icc.mpr hR)]
  ring_nf; module

/-- Deformation of `contourGamma c Ψ R₁ σ₁ F` to the vertical Bromwich line `Re s = σ₁` when `F`
is holomorphic on the closed intermediate region and horizontal closing segments vanish at `∞`. -/
theorem contourGamma_eq_vertical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {F : ℂ → E} (hF : DifferentiableOn ℂ F U)
    {c Ψ R₁ σ₁ : ℝ} (hΨ0 : 0 < Ψ) (hR₁ : 0 < R₁)
    (hmem : ∀ z : ℂ, R₁ ≤ |z.im| → min σ₁ (-c * |z.im| ^ Ψ) ≤ z.re →
      z.re ≤ max σ₁ (-c * |z.im| ^ Ψ) → z ∈ U)
    (hcont_int : ContourIntegrable c Ψ R₁ σ₁ F)
    (hvert_int : Integrable (fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) volume)
    (htop_tend : Tendsto (fun R : ℝ ↦
        ∫ x in (-c * R ^ Ψ)..σ₁, F ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0))
    (hbot_tend : Tendsto (fun R : ℝ ↦
        ∫ x in (-c * R ^ Ψ)..σ₁, F ((x : ℂ) - (R : ℂ) * Complex.I)) atTop (𝓝 0)) :
    contourGamma c Ψ R₁ σ₁ F =
      Complex.I • (∫ y : ℝ, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) := by
  let trunc : ℝ → E := fun R ↦
    (∫ ω in R₁..R, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
        F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) +
      (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) +
      (∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
        F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I))
  let vert : ℝ → E := fun R ↦ Complex.I • (∫ y in (-R)..R, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
  have ht_trunc : Tendsto trunc atTop (𝓝 (contourGamma c Ψ R₁ σ₁ F)) :=
    ((((intervalIntegral_tendsto_integral_Ioi R₁ hcont_int.1 tendsto_id).add
      tendsto_const_nhds).add tendsto_const_nhds).sub tendsto_const_nhds).add
      (intervalIntegral_tendsto_integral_Ioi R₁ hcont_int.2.2.2.2 tendsto_id)
  have ht_vert : Tendsto vert atTop
      (𝓝 (Complex.I • (∫ y : ℝ, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))) :=
    (intervalIntegral_tendsto_integral hvert_int tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I
  have hdiff_ev : ∀ᶠ R in atTop, trunc R - vert R =
      (∫ x in (-c * R ^ Ψ)..σ₁, F ((x : ℂ) - (R : ℂ) * Complex.I)) -
        (∫ x in (-c * R ^ Ψ)..σ₁, F ((x : ℂ) + (R : ℂ) * Complex.I)) := by
    filter_upwards [eventually_ge_atTop R₁] with R hR
    have hmem_sg : ∀ sg : ℝ, |sg| = 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc R₁ R,
        ((((1 - s) * σ₁ + s * (-c * ω ^ Ψ) : ℝ) : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I) ∈ U := by
      intro sg hsg s hs ω hω
      set z : ℂ := (((1 - s) * σ₁ + s * (-c * ω ^ Ψ) : ℝ) : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I
      have him : |z.im| = ω := by
        simp [z, abs_mul, hsg, abs_of_pos (lt_of_lt_of_le hR₁ hω.1)]
      refine hmem z (by rw [him]; exact hω.1) ?_ ?_ <;> rw [him]
      · simpa [z] using show min σ₁ (-c * ω ^ Ψ) ≤ (1 - s) * σ₁ + s * (-c * ω ^ Ψ) by
          nlinarith [hs.1, hs.2, min_le_left σ₁ (-c * ω ^ Ψ), min_le_right σ₁ (-c * ω ^ Ψ)]
      · simpa [z] using show (1 - s) * σ₁ + s * (-c * ω ^ Ψ) ≤ max σ₁ (-c * ω ^ Ψ) by
          nlinarith [hs.1, hs.2, le_max_left σ₁ (-c * ω ^ Ψ), le_max_right σ₁ (-c * ω ^ Ψ)]
    have hup := cauchy_homotopy_branch hU hF (sg := 1) hΨ0 hR₁ hR (hmem_sg 1 (by norm_num))
    have hlo := cauchy_homotopy_branch hU hF (sg := -1) hΨ0 hR₁ hR (hmem_sg (-1) (by norm_num))
    have hup' : (∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) -
          Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) =
          -(∫ x in (-c * R ^ Ψ)..σ₁, F ((x : ℂ) + (R : ℂ) * Complex.I)) +
            (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) := by
      simpa only [Complex.ofReal_one, one_mul, intervalIntegral.integral_smul] using hup
    have hlo_neg : (∫ ω in R₁..R, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) -
          Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) =
          (∫ x in (-c * R ^ Ψ)..σ₁, F ((x : ℂ) - (R : ℂ) * Complex.I)) -
            (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) := by
      have h1 : ∀ ω : ℝ, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) =
          -((((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((-1 * ω : ℝ) : ℂ) * Complex.I)) := fun ω ↦ by
        rw [← neg_smul]; congr 1 <;> [skip; congr 1] <;> push_cast <;> ring
      have h2 : ∀ ω : ℝ, Complex.I • F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I) =
          -((((-1 : ℝ) : ℂ) * Complex.I) • F ((σ₁ : ℂ) + ((-1 * ω : ℝ) : ℂ) * Complex.I)) :=
        fun ω ↦ by rw [← neg_smul]; congr 1 <;> [skip; congr 1] <;> push_cast <;> ring
      have h3 : ∀ t : ℝ, (∫ x in (-c * t ^ Ψ)..σ₁, F ((x : ℂ) + ((-1 * t : ℝ) : ℂ) * Complex.I)) =
          ∫ x in (-c * t ^ Ψ)..σ₁, F ((x : ℂ) - (t : ℂ) * Complex.I) := fun t ↦
        intervalIntegral.integral_congr fun x _ ↦ by congr 1; push_cast; ring
      rw [← intervalIntegral.integral_smul]
      simp_rw [h1, h2, intervalIntegral.integral_neg]
      rw [h3 R, h3 R₁] at hlo
      calc _ = -((∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) •
              F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((-1 * ω : ℝ) : ℂ) * Complex.I)) -
            ∫ ω in R₁..R, (((-1 : ℝ) : ℂ) * Complex.I) •
              F ((σ₁ : ℂ) + ((-1 * ω : ℝ) : ℂ) * Complex.I)) := by module
        _ = _ := by rw [hlo]; module
    have hvert_split : vert R =
        Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) := by
      have h_all : ∀ a b : ℝ,
          IntervalIntegrable (fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
        fun _ _ ↦ hvert_int.intervalIntegrable
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (h_all (-R) (-R₁)) (h_all (-R₁) R)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (h_all (-R₁) R₁) (h_all R₁ R)
      have hcomp_neg : ∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I) =
          ∫ y in (-R)..(-R₁), F ((σ₁ : ℂ) + (y : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_comp_neg (a := R₁) (b := R)
          (f := fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * Complex.I))]
        exact intervalIntegral.integral_congr fun ω _ ↦ by congr 1; push_cast; ring
      dsimp only [vert]; rw [← hs1, ← hs2, hcomp_neg]; simp only [smul_add]; module
    dsimp only [trunc]; rw [hvert_split]
    calc _ = ((∫ ω in R₁..R, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) -
          Complex.I • ∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) +
        ((∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) -
          Complex.I • ∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) +
        (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) -
        (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) := by module
      _ = _ := by rw [hlo_neg, hup']; module
  have ht_diff := (hbot_tend.sub htop_tend).congr' (hdiff_ev.mono fun _ h ↦ h.symm)
  rw [sub_self] at ht_diff
  exact sub_eq_zero.mp (tendsto_nhds_unique (ht_trunc.sub ht_vert) ht_diff)

private def rectBoundaryIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z w : ℂ) : E :=
  (∫ x in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * Complex.I)) -
    (∫ x in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * Complex.I)) +
    Complex.I • (∫ y in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * Complex.I))

private lemma contourGamma_sub_contourGamma_eq_rect {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {c Ψ R₁ σ₁ σ₂ : ℝ} {F : ℂ → E}
    (hbot₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (R₁ : ℂ) * Complex.I))
      volume (-c * R₁ ^ Ψ) σ₂)
    (hbot₁₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) volume σ₂ σ₁)
    (htop₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (R₁ : ℂ) * Complex.I))
      volume (-c * R₁ ^ Ψ) σ₂)
    (htop₁₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) volume σ₂ σ₁) :
    contourGamma c Ψ R₁ σ₁ F - contourGamma c Ψ R₁ σ₂ F =
      rectBoundaryIntegral F ((σ₂ : ℂ) - (R₁ : ℂ) * Complex.I)
        ((σ₁ : ℂ) + (R₁ : ℂ) * Complex.I) := by
  rw [contourGamma_sub_contourGamma hbot₂ hbot₁₂ htop₂ htop₁₂, rectBoundaryIntegral]
  have hz_re : ((σ₂ : ℂ) - (R₁ : ℂ) * Complex.I).re = σ₂ := by simp
  have hz_im : ((σ₂ : ℂ) - (R₁ : ℂ) * Complex.I).im = -R₁ := by simp
  have hw_re : ((σ₁ : ℂ) + (R₁ : ℂ) * Complex.I).re = σ₁ := by simp
  have hw_im : ((σ₁ : ℂ) + (R₁ : ℂ) * Complex.I).im = R₁ := by simp
  rw [hz_re, hz_im, hw_re, hw_im]

private lemma integral_boundary_rect_inv_eq_two_pi_I {z w : ℂ} (hre : z.re < 0 ∧ 0 < w.re)
    (him : z.im < 0 ∧ 0 < w.im) :
    rectBoundaryIntegral (fun u : ℂ ↦ u⁻¹) z w = 2 * (Real.pi : ℂ) * Complex.I := by
  have hp : (0 : ℂ) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := ⟨hre, him⟩
  have hfr : (0 : ℂ) ∉ frontier (Complex.Rectangle z w) := by
    have hint := hp
    rw [← Complex.interior_rectangle (hre.1.trans hre.2).le (him.1.trans him.2).le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  have hpc1 := Complex.isPiecewiseC1On_rectBoundary z w
  have hcont : ContinuousOn (Complex.rectBoundary z w) (Set.uIcc 0 4) := hpc1.continuousOn
  have havoid : ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ≠ 0 := fun t _ h ↦
    hfr (h ▸ Complex.rectBoundary_mem_frontier t)
  have hf_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid
    hpc1.intervalIntegrable_deriv
  have hwind := TauCeti.Contour.windingNumber_rectBoundary_eq_one hp
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hf_int] at hwind
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint_eq : ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - 0)⁻¹ * deriv (Complex.rectBoundary z w) t =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hmul := congrArg (fun c : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) * c) hwind
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, mul_one] at hmul
    exact hmul
  have hcont_f : ContinuousOn (fun u : ℂ ↦ u⁻¹) (frontier (Complex.Rectangle z w)) :=
    continuousOn_id.inv₀ fun u hu h0 ↦ hfr (h0 ▸ hu)
  have hrect := Complex.integral_rectBoundary hcont_f
  have hcomm : (∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z w) t •
        (Complex.rectBoundary z w t)⁻¹) =
      ∫ t in (0 : ℝ)..4, (Complex.rectBoundary z w t - 0)⁻¹ * deriv (Complex.rectBoundary z w) t :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [smul_eq_mul, mul_comm]
  rw [hcomm, hint_eq] at hrect
  simpa [rectBoundaryIntegral, smul_eq_mul] using hrect.symm

private lemma rectBoundaryIntegral_add_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : ℂ → E} {z w : ℂ}
    (hf : ContinuousOn f (Set.uIcc z.re w.re ×ℂ {z.im, w.im} ∪
      {z.re, w.re} ×ℂ Set.uIcc z.im w.im))
    (hg : ContinuousOn g (Set.uIcc z.re w.re ×ℂ {z.im, w.im} ∪
      {z.re, w.re} ×ℂ Set.uIcc z.im w.im)) :
    rectBoundaryIntegral (fun s ↦ f s + g s) z w =
      rectBoundaryIntegral f z w + rectBoundaryIntegral g z w := by
  have hint_h : ∀ (h : ℂ → E),
      ContinuousOn h (Set.uIcc z.re w.re ×ℂ {z.im, w.im} ∪
        {z.re, w.re} ×ℂ Set.uIcc z.im w.im) →
      ∀ y ∈ ({z.im, w.im} : Set ℝ),
        IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (y : ℂ) * Complex.I))
          volume z.re w.re := fun h hh y hy ↦
    (hh.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx ↦
      Or.inl ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have hint_v : ∀ (h : ℂ → E),
      ContinuousOn h (Set.uIcc z.re w.re ×ℂ {z.im, w.im} ∪
        {z.re, w.re} ×ℂ Set.uIcc z.im w.im) →
      ∀ x ∈ ({z.re, w.re} : Set ℝ),
        IntervalIntegrable (fun y : ℝ ↦ h ((x : ℂ) + (y : ℂ) * Complex.I))
          volume z.im w.im := fun h hh x hx ↦
    (hh.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y hy ↦
      Or.inr ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  simp only [rectBoundaryIntegral]
  rw [intervalIntegral.integral_add (hint_h f hf _ (Set.mem_insert _ _))
      (hint_h g hg _ (Set.mem_insert _ _)),
    intervalIntegral.integral_add (hint_h f hf _ (Set.mem_insert_of_mem _ rfl))
      (hint_h g hg _ (Set.mem_insert_of_mem _ rfl)),
    intervalIntegral.integral_add (hint_v f hf _ (Set.mem_insert_of_mem _ rfl))
      (hint_v g hg _ (Set.mem_insert_of_mem _ rfl)),
    intervalIntegral.integral_add (hint_v f hf _ (Set.mem_insert _ _))
      (hint_v g hg _ (Set.mem_insert _ _)),
    smul_add, smul_add]
  module

private lemma zero_notMem_rectEdges {z w : ℂ} (hre : z.re < 0 ∧ 0 < w.re)
    (him : z.im < 0 ∧ 0 < w.im) :
    (0 : ℂ) ∉ Set.uIcc z.re w.re ×ℂ {z.im, w.im} ∪
      {z.re, w.re} ×ℂ Set.uIcc z.im w.im := by
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · rcases h with h | h
    · exact him.1.ne (by simpa using h.symm)
    · exact him.2.ne' (by simpa using h.symm)
  · rcases h with h | h
    · exact hre.1.ne (by simpa using h.symm)
    · exact hre.2.ne' (by simpa using h.symm)

private lemma rectBoundaryIntegral_congr_rectEdges {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : ℂ → E} {z w : ℂ}
    (hfg : Set.EqOn f g (Set.uIcc z.re w.re ×ℂ {z.im, w.im} ∪
      {z.re, w.re} ×ℂ Set.uIcc z.im w.im)) :
    rectBoundaryIntegral f z w = rectBoundaryIntegral g z w := by
  have hb : ∀ y ∈ ({z.im, w.im} : Set ℝ),
      ∫ x in z.re..w.re, f ((x : ℂ) + (y : ℂ) * Complex.I) =
        ∫ x in z.re..w.re, g ((x : ℂ) + (y : ℂ) * Complex.I) := fun y hy ↦
    intervalIntegral.integral_congr fun x hx ↦
      hfg (Or.inl ⟨by simpa using hx, by simpa using hy⟩)
  have hv : ∀ x ∈ ({z.re, w.re} : Set ℝ),
      ∫ y in z.im..w.im, f ((x : ℂ) + (y : ℂ) * Complex.I) =
        ∫ y in z.im..w.im, g ((x : ℂ) + (y : ℂ) * Complex.I) := fun x hx ↦
    intervalIntegral.integral_congr fun y hy ↦
      hfg (Or.inr ⟨by simpa using hx, by simpa using hy⟩)
  simp only [rectBoundaryIntegral, hb _ (Set.mem_insert _ _),
    hb _ (Set.mem_insert_of_mem _ rfl), hv _ (Set.mem_insert_of_mem _ rfl),
    hv _ (Set.mem_insert _ _)]

private lemma rectBoundaryIntegral_cexp_mul_inv {z w : ℂ} (hre : z.re < 0 ∧ 0 < w.re)
    (him : z.im < 0 ∧ 0 < w.im) (u : ℝ) :
    rectBoundaryIntegral (fun s : ℂ ↦ Complex.exp (s * u) * s⁻¹) z w =
      2 * (Real.pi : ℂ) * Complex.I := by
  let g : ℂ → ℂ := fun s ↦ Complex.exp (s * (u : ℂ))
  let q : ℂ → ℂ := dslope g 0
  have hg_diff : Differentiable ℂ g :=
    Complex.differentiable_exp.comp (differentiable_id.mul_const _)
  have hq_cont_all : ContinuousOn q Set.univ :=
    (continuousOn_dslope Filter.univ_mem).2 ⟨hg_diff.continuous.continuousOn, hg_diff 0⟩
  have hq_cont : ContinuousOn q (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) :=
    hq_cont_all.mono (Set.subset_univ _)
  have hq_zero : rectBoundaryIntegral q z w = 0 := by
    simpa only [rectBoundaryIntegral, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable q z w {0}
        (Set.countable_singleton 0) hq_cont fun x hx ↦
          (differentiableAt_dslope_of_ne hx.2).2 (hg_diff x)
  let edges : Set ℂ := Set.uIcc z.re w.re ×ℂ {z.im, w.im} ∪
    {z.re, w.re} ×ℂ Set.uIcc z.im w.im
  have h0_not : (0 : ℂ) ∉ edges := zero_notMem_rectEdges hre him
  have hval : Set.EqOn (fun s : ℂ ↦ Complex.exp (s * (u : ℂ)) * s⁻¹)
      (fun s : ℂ ↦ q s + s⁻¹) edges := by
    intro s hs
    have hne : s ≠ 0 := fun h0 ↦ h0_not (h0 ▸ hs)
    have h1 : q s = s⁻¹ * (Complex.exp (s * (u : ℂ)) - 1) := by
      simp [q, g, dslope_of_ne, hne, slope_def_module, smul_eq_mul]
    dsimp only
    rw [h1]; ring
  have hinv_cont : ContinuousOn (fun s : ℂ ↦ s⁻¹) edges :=
    continuousOn_id.inv₀ fun s hs h0 ↦ h0_not (h0 ▸ hs)
  rw [rectBoundaryIntegral_congr_rectEdges hval,
    rectBoundaryIntegral_add_of_continuousOn (hq_cont_all.mono (Set.subset_univ _)) hinv_cont,
    hq_zero, zero_add]
  exact integral_boundary_rect_inv_eq_two_pi_I hre him

private lemma rectBoundaryIntegral_inv_sq {z w : ℂ} (hre : z.re < 0 ∧ 0 < w.re)
    (him : z.im < 0 ∧ 0 < w.im) :
    rectBoundaryIntegral (fun s : ℂ ↦ (s ^ 2)⁻¹) z w = 0 := by
  have h_horiz : ∀ y₀ : ℝ, y₀ ≠ 0 →
      ∫ x in z.re..w.re, (((x : ℂ) + (y₀ : ℂ) * Complex.I) ^ 2)⁻¹ =
        ((z.re : ℂ) + (y₀ : ℂ) * Complex.I)⁻¹ - ((w.re : ℂ) + (y₀ : ℂ) * Complex.I)⁻¹ := by
    intro y₀ hy₀
    have hne : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * Complex.I ≠ 0 := fun x h ↦
      hy₀ (by simpa using congrArg Complex.im h)
    have hd : ∀ x ∈ Set.uIcc z.re w.re,
        HasDerivAt (fun r : ℝ ↦ -((r : ℂ) + (y₀ : ℂ) * Complex.I)⁻¹)
          (((x : ℂ) + (y₀ : ℂ) * Complex.I) ^ 2)⁻¹ x := by
      intro x _
      have hl : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (y₀ : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₀ : ℂ) * Complex.I)
      have hi := (hl.inv (hne x)).neg
      convert hi using 1
      ring
    have hc : ContinuousOn (fun x : ℝ ↦ (((x : ℂ) + (y₀ : ℂ) * Complex.I) ^ 2)⁻¹)
        (Set.uIcc z.re w.re) :=
      (((Complex.continuous_ofReal.add continuous_const).pow 2).continuousOn.inv₀
        fun x _ ↦ pow_ne_zero 2 (hne x))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    ring
  have h_vert : ∀ x₀ : ℝ, x₀ ≠ 0 →
      Complex.I • (∫ y in z.im..w.im, (((x₀ : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹) =
        ((x₀ : ℂ) + (z.im : ℂ) * Complex.I)⁻¹ - ((x₀ : ℂ) + (w.im : ℂ) * Complex.I)⁻¹ := by
    intro x₀ hx₀
    have hne : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h ↦
      hx₀ (by simpa using congrArg Complex.re h)
    have hd : ∀ y ∈ Set.uIcc z.im w.im,
        HasDerivAt (fun r : ℝ ↦ Complex.I * ((x₀ : ℂ) + (r : ℂ) * Complex.I)⁻¹)
          (((x₀ : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹ y := by
      intro y _
      have hl : HasDerivAt (fun r : ℝ ↦ (x₀ : ℂ) + (r : ℂ) * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I |>.const_add
          (x₀ : ℂ)
      have hi := (hl.inv (hne y)).const_mul Complex.I
      convert hi using 1
      calc (((x₀ : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹
          = -(Complex.I * Complex.I) * (((x₀ : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹ := by
              rw [Complex.I_mul_I]; ring
        _ = Complex.I * (-Complex.I / ((x₀ : ℂ) + (y : ℂ) * Complex.I) ^ 2) := by
              rw [div_eq_mul_inv]; ring
    have hc : ContinuousOn (fun y : ℝ ↦ (((x₀ : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹)
        (Set.uIcc z.im w.im) :=
      (((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).pow 2).continuousOn.inv₀
        fun y _ ↦ pow_ne_zero 2 (hne y))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, smul_eq_mul,
      mul_sub, ← mul_assoc, ← mul_assoc, Complex.I_mul_I]
    ring
  rw [rectBoundaryIntegral, h_horiz z.im him.1.ne, h_horiz w.im him.2.ne',
    h_vert w.re hre.2.ne', h_vert z.re hre.1.ne]
  ring

private lemma hasDerivAt_intervalIntegral_cexp_inv_sq {a b : ℝ} (p : ℝ → ℂ) (hp : Continuous p)
    (hp_ne : ∀ r ∈ Set.uIcc a b, p r ≠ 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ ∫ r in a..b, Complex.exp (p r * (v : ℂ)) * (p r ^ 2)⁻¹)
      (∫ r in a..b, Complex.exp (p r * (u : ℂ)) * (p r)⁻¹) u := by
  let F : ℝ → ℝ → ℂ := fun v r ↦ Complex.exp (p r * (v : ℂ)) * (p r ^ 2)⁻¹
  let F' : ℝ → ℝ → ℂ := fun v r ↦ Complex.exp (p r * (v : ℂ)) * (p r)⁻¹
  let boundFn : ℝ → ℝ := fun r ↦ Real.exp (|(p r).re| * (|u| + 1)) * ‖(p r)⁻¹‖
  have hbound_cont : ContinuousOn boundFn (Set.uIcc a b) := by
    have h1 : Continuous (fun r : ℝ ↦ Real.exp (|(p r).re| * (|u| + 1))) :=
      Real.continuous_exp.comp (((Complex.continuous_re.comp hp).abs).mul continuous_const)
    have h2 : ContinuousOn (fun r : ℝ ↦ ‖(p r)⁻¹‖) (Set.uIcc a b) :=
      (hp.continuousOn.inv₀ hp_ne).norm
    exact h1.continuousOn.mul h2
  obtain ⟨rm, _, hrm_max⟩ := isCompact_uIcc.exists_isMaxOn ⟨a, Set.left_mem_uIcc⟩ hbound_cont
  have hF_meas : ∀ᶠ v in 𝓝 u,
      AEStronglyMeasurable (fun r ↦ F v r) (volume.restrict (Set.uIoc a b)) := by
    refine Eventually.of_forall fun v ↦ ?_
    have hcont : ContinuousOn (F v) (Set.uIcc a b) :=
      (Complex.continuous_exp.comp (hp.mul continuous_const)).continuousOn.mul
        ((hp.continuousOn.pow 2).inv₀ fun r hr ↦ pow_ne_zero 2 (hp_ne r hr))
    exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hFu_int : IntervalIntegrable (F u) volume a b :=
    ((Complex.continuous_exp.comp (hp.mul continuous_const)).continuousOn.mul
      ((hp.continuousOn.pow 2).inv₀ fun r hr ↦ pow_ne_zero 2 (hp_ne r hr))).intervalIntegrable
  have hF'u_meas : AEStronglyMeasurable (fun r ↦ F' u r) (volume.restrict (Set.uIoc a b)) :=
    (((Complex.continuous_exp.comp (hp.mul continuous_const)).continuousOn.mul
      (hp.continuousOn.inv₀ hp_ne)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  have hbd : ∀ r ∈ Set.uIoc a b, ∀ v ∈ Metric.ball u 1, ‖F' v r‖ ≤ boundFn rm := by
    intro r hr v hv
    have hr_icc : r ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hr
    have hv_abs : |v| ≤ |u| + 1 := by
      have h1 : |v - u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
      linarith [abs_sub_abs_le_abs_sub v u]
    have hexp_re : ((p r) * (v : ℂ)).re = (p r).re * v := by simp
    have hnorm : ‖F' v r‖ ≤ boundFn r := by
      rw [norm_mul, Complex.norm_exp, hexp_re]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      exact (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv_abs (abs_nonneg _))
    exact hnorm.trans (hrm_max hr_icc)
  have hdiff : ∀ r ∈ Set.uIoc a b, ∀ v ∈ Metric.ball u 1,
      HasDerivAt (fun w ↦ F w r) (F' v r) v := by
    intro r hr v _
    have hpr_ne : p r ≠ 0 := hp_ne r (Set.uIoc_subset_uIcc hr)
    have hmul : HasDerivAt (fun w : ℝ ↦ p r * (w : ℂ)) (p r) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (p r)
    have hcexp := (hmul.cexp).mul_const ((p r ^ 2)⁻¹)
    refine hcexp.congr_deriv ?_
    simp only [F']
    field_simp [hpr_ne]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u zero_lt_one) hF_meas hFu_int hF'u_meas
    (Eventually.of_forall hbd) intervalIntegrable_const (Eventually.of_forall hdiff)).2

private lemma hasDerivAt_rectBoundaryIntegral_cexp_inv_sq {z w : ℂ} (hre : z.re < 0 ∧ 0 < w.re)
    (him : z.im < 0 ∧ 0 < w.im) (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ rectBoundaryIntegral (fun s : ℂ ↦ Complex.exp (s * v) * (s ^ 2)⁻¹) z w)
      (rectBoundaryIntegral (fun s : ℂ ↦ Complex.exp (s * u) * s⁻¹) z w) u := by
  have h_horiz : ∀ y₀ : ℝ, y₀ ≠ 0 →
      HasDerivAt (fun v : ℝ ↦ ∫ x in z.re..w.re,
          Complex.exp (((x : ℂ) + (y₀ : ℂ) * Complex.I) * (v : ℂ)) *
            (((x : ℂ) + (y₀ : ℂ) * Complex.I) ^ 2)⁻¹)
        (∫ x in z.re..w.re, Complex.exp (((x : ℂ) + (y₀ : ℂ) * Complex.I) * (u : ℂ)) *
          ((x : ℂ) + (y₀ : ℂ) * Complex.I)⁻¹) u := fun y₀ hy₀ ↦
    hasDerivAt_intervalIntegral_cexp_inv_sq (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * Complex.I)
      (Complex.continuous_ofReal.add continuous_const)
      (fun x _ h ↦ hy₀ (by simpa using congrArg Complex.im h)) u
  have h_vert : ∀ x₀ : ℝ, x₀ ≠ 0 →
      HasDerivAt (fun v : ℝ ↦ Complex.I • ∫ y in z.im..w.im,
          Complex.exp (((x₀ : ℂ) + (y : ℂ) * Complex.I) * (v : ℂ)) *
            (((x₀ : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹)
        (Complex.I • ∫ y in z.im..w.im,
          Complex.exp (((x₀ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) *
            ((x₀ : ℂ) + (y : ℂ) * Complex.I)⁻¹) u := fun x₀ hx₀ ↦
    (hasDerivAt_intervalIntegral_cexp_inv_sq (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * Complex.I)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y _ h ↦ hx₀ (by simpa using congrArg Complex.re h)) u).const_smul Complex.I
  exact (((h_horiz z.im him.1.ne).sub (h_horiz w.im him.2.ne')).add
    (h_vert w.re hre.2.ne')).sub (h_vert z.re hre.1.ne)

private lemma rectBoundaryIntegral_cexp_mul_inv_sq {z w : ℂ} (hre : z.re < 0 ∧ 0 < w.re)
    (him : z.im < 0 ∧ 0 < w.im) (t : ℝ) :
    rectBoundaryIntegral (fun s : ℂ ↦ Complex.exp (s * t) * (s ^ 2)⁻¹) z w =
      2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) := by
  let g : ℝ → ℂ := fun u ↦
    rectBoundaryIntegral (fun s : ℂ ↦ Complex.exp (s * u) * (s ^ 2)⁻¹) z w -
      2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)
  have hg_d : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    have h1 := hasDerivAt_rectBoundaryIntegral_cexp_inv_sq hre him u
    rw [rectBoundaryIntegral_cexp_mul_inv hre him u] at h1
    have h2 : HasDerivAt (fun v : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
        (2 * (Real.pi : ℂ) * Complex.I)
    have h3 : HasDerivAt g (2 * (Real.pi : ℂ) * Complex.I - 2 * (Real.pi : ℂ) * Complex.I) u :=
      h1.sub h2
    rwa [sub_self] at h3
  have hg_const : g t = g 0 := is_const_of_deriv_eq_zero
    (fun u ↦ (hg_d u).differentiableAt) (fun u ↦ (hg_d u).deriv) t 0
  have hg0 : g 0 = 0 := by
    simp only [g, Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, one_mul]
    exact rectBoundaryIntegral_inv_sq hre him
  rw [hg0] at hg_const
  exact sub_eq_zero.mp hg_const

private lemma contourGamma_eq_zero_of_re_lt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {F : ℂ → E}
    (hF : DifferentiableOn ℂ F U) {c Ψ R₁ : ℝ} (hc : 0 < c) (hΨ0 : 0 < Ψ) (hR₁ : 0 < R₁)
    (hmem : ∀ z : ℂ, z.re ≤ -c * R₁ ^ Ψ → z ∈ U)
    (hcont_int : ContourIntegrable c Ψ R₁ (-c * R₁ ^ Ψ) F)
    (hvert_tend : Tendsto (fun R : ℝ ↦
      ∫ y in (-R)..R, F (((-c * R ^ Ψ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    contourGamma c Ψ R₁ (-c * R₁ ^ Ψ) F = 0 := by
  set σ₂ : ℝ := -c * R₁ ^ Ψ
  let trunc : ℝ → E := fun R ↦
    (∫ ω in R₁..R, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
        F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
        F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I))
  have ht_trunc : Tendsto trunc atTop (𝓝 (contourGamma c Ψ R₁ σ₂ F)) := by
    have hlim : Tendsto trunc atTop
        (𝓝 ((∫ ω in Ioi R₁, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ ω in Ioi R₁, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)))) :=
      ((intervalIntegral_tendsto_integral_Ioi R₁ hcont_int.1 tendsto_id).add
        tendsto_const_nhds).add
        (intervalIntegral_tendsto_integral_Ioi R₁ hcont_int.2.2.2.2 tendsto_id)
    have hcg : contourGamma c Ψ R₁ σ₂ F =
        (∫ ω in Ioi R₁, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ ω in Ioi R₁, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) := by
      simp only [contourGamma]
      dsimp only [σ₂]
      simp only [intervalIntegral.integral_same, add_zero, sub_zero]
    rwa [hcg]
  have hev : ∀ᶠ R in atTop,
      trunc R =
        Complex.I • ∫ y in (-R)..R, F (((-c * R ^ Ψ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    filter_upwards [eventually_ge_atTop R₁] with R hR
    set σ₁ : ℝ := -c * R ^ Ψ
    have hσ : σ₁ ≤ σ₂ := by
      have hpow : R₁ ^ Ψ ≤ R ^ Ψ := Real.rpow_le_rpow hR₁.le hR hΨ0.le
      dsimp only [σ₁, σ₂]; linarith [mul_le_mul_of_nonneg_left hpow hc.le]
    have hmem_sg : ∀ sg : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Icc R₁ R,
        ((((1 - s) * σ₁ + s * (-c * ω ^ Ψ) : ℝ) : ℂ) + ((sg * ω : ℝ) : ℂ) * Complex.I) ∈ U := by
      intro sg s hs ω hω
      refine hmem _ ?_
      have hω1 : -c * ω ^ Ψ ≤ σ₂ := by
        have hpow : R₁ ^ Ψ ≤ ω ^ Ψ := Real.rpow_le_rpow hR₁.le hω.1 hΨ0.le
        dsimp only [σ₂]; linarith [mul_le_mul_of_nonneg_left hpow hc.le]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, Complex.ofReal_im, sub_zero, add_zero]
      nlinarith [hs.1, hs.2, hσ, hω1]
    have hup := cauchy_homotopy_branch hU hF (sg := 1) hΨ0 hR₁ hR (hmem_sg 1)
    have hlo := cauchy_homotopy_branch hU hF (sg := -1) hΨ0 hR₁ hR (hmem_sg (-1))
    have hup' : (∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) -
          Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) =
          ∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I) := by
      simpa only [Complex.ofReal_one, one_mul, intervalIntegral.integral_smul, σ₁,
        intervalIntegral.integral_same, neg_zero, zero_add] using hup
    have hlo' : (∫ ω in R₁..R, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) -
          Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) =
          -(∫ x in σ₂..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) := by
      have h1 : ∀ ω : ℝ, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) =
          -((((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) •
            F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((-1 * ω : ℝ) : ℂ) * Complex.I)) := fun ω ↦ by
        rw [← neg_smul]; congr 1 <;> [skip; congr 1] <;> push_cast <;> ring
      have h2 : ∀ ω : ℝ, Complex.I • F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I) =
          -((((-1 : ℝ) : ℂ) * Complex.I) • F ((σ₁ : ℂ) + ((-1 * ω : ℝ) : ℂ) * Complex.I)) :=
        fun ω ↦ by rw [← neg_smul]; congr 1 <;> [skip; congr 1] <;> push_cast <;> ring
      have h3 : (∫ x in (-c * R₁ ^ Ψ)..σ₁, F ((x : ℂ) + ((-1 * R₁ : ℝ) : ℂ) * Complex.I)) =
          ∫ x in σ₂..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I) :=
        intervalIntegral.integral_congr fun x _ ↦ by congr 1; push_cast; ring
      rw [← intervalIntegral.integral_smul]
      simp_rw [h1, h2, intervalIntegral.integral_neg]
      have hzero : ∫ x in (-c * R ^ Ψ)..σ₁, F ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * Complex.I) = 0 := by
        dsimp only [σ₁]; exact intervalIntegral.integral_same
      rw [hzero, neg_zero, zero_add, h3] at hlo
      calc _ = -((∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) •
              F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((-1 * ω : ℝ) : ℂ) * Complex.I)) -
            ∫ ω in R₁..R, (((-1 : ℝ) : ℂ) * Complex.I) •
              F ((σ₁ : ℂ) + ((-1 * ω : ℝ) : ℂ) * Complex.I)) := by module
        _ = _ := by rw [hlo]
    let z₀ : ℂ := (σ₁ : ℂ) - (R₁ : ℂ) * Complex.I
    let w₀ : ℂ := (σ₂ : ℂ) + (R₁ : ℂ) * Complex.I
    have hrect_sub : Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im ⊆ U := by
      intro z hz
      refine hmem z ?_
      have hre_mem : z.re ∈ Set.uIcc σ₁ σ₂ := by simpa [z₀, w₀] using hz.1
      rw [Set.uIcc_of_le hσ] at hre_mem
      exact hre_mem.2
    have hrect_zero : rectBoundaryIntegral F z₀ w₀ = 0 := by
      have hsub := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable F
        z₀ w₀ ∅ Set.countable_empty (hF.continuousOn.mono hrect_sub) fun z hz ↦ by
          have hz_sub : z ∈ Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im := by
            refine ⟨Set.Ioo_subset_Icc_self ?_, Set.Ioo_subset_Icc_self ?_⟩
            · simpa [Set.uIcc, min_comm, max_comm] using hz.1.1
            · simpa [Set.uIcc, min_comm, max_comm] using hz.1.2
          exact (hF z (hrect_sub hz_sub)).differentiableAt (hU.mem_nhds (hrect_sub hz_sub))
      simpa [rectBoundaryIntegral] using hsub
    have hrect_exp : rectBoundaryIntegral F z₀ w₀ =
        -(∫ x in σ₂..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) +
          (∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) := by
      have hz_re : z₀.re = σ₁ := by simp [z₀]
      have hz_im : z₀.im = -R₁ := by simp [z₀]
      have hw_re : w₀.re = σ₂ := by simp [w₀]
      have hw_im : w₀.im = R₁ := by simp [w₀]
      rw [rectBoundaryIntegral, hz_re, hz_im, hw_re, hw_im]
      have hb_eq : (∫ x in σ₁..σ₂, F ((x : ℂ) + ((-R₁ : ℝ) : ℂ) * Complex.I)) =
          -(∫ x in σ₂..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) := by
        rw [intervalIntegral.integral_symm σ₂ σ₁]
        congr 1
        exact intervalIntegral.integral_congr fun x _ ↦ by congr 1; push_cast; ring
      have ht_eq : (∫ x in σ₁..σ₂, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) =
          -(∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) :=
        intervalIntegral.integral_symm σ₂ σ₁
      rw [hb_eq, ht_eq]
      simp only [sub_neg_eq_add]
    have h_line_int : ∀ a b : ℝ,
        IntervalIntegrable (fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) volume a b := by
      intro a b
      refine ContinuousOn.intervalIntegrable ?_
      have hcont : Continuous (fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) := by
        rw [continuous_iff_continuousAt]
        intro y
        have hyU : (σ₁ : ℂ) + (y : ℂ) * Complex.I ∈ U := hmem _ (by simpa using hσ)
        have hc_arg : ContinuousAt (fun r : ℝ ↦ (σ₁ : ℂ) + (r : ℂ) * Complex.I) y :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        exact ContinuousAt.comp
          ((hF _ hyU).continuousWithinAt.continuousAt (hU.mem_nhds hyU)) hc_arg
      exact hcont.continuousOn
    have hvert_split : (∫ y in (-R)..R, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) +
          (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) := by
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (h_line_int (-R) (-R₁)) (h_line_int (-R₁) R)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (h_line_int (-R₁) R₁) (h_line_int R₁ R)
      have hcomp_neg : ∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I) =
          ∫ y in (-R)..(-R₁), F ((σ₁ : ℂ) + (y : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_comp_neg (a := R₁) (b := R)
          (f := fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * Complex.I))]
        exact intervalIntegral.integral_congr fun ω _ ↦ by congr 1; push_cast; ring
      rw [← hs1, ← hs2, hcomp_neg]; module
    have h_sum_zero : -(∫ x in σ₂..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) =
        Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [hrect_exp] at hrect_zero
      have h1 := congrArg (· + Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))
        hrect_zero
      calc _ = (-(∫ x in σ₂..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) +
              (∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) +
              Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
              Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) +
            Complex.I • (∫ y in (-R₁)..R₁, F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) := by module
        _ = _ := by simpa only [zero_add] using h1
    dsimp only [trunc]
    have hlo_rep : (∫ ω in R₁..R, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) =
        Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) -
          (∫ x in σ₂..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) := by
      calc _ = (∫ ω in R₁..R, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
              F (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) -
            Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) +
            Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) := by module
        _ = _ := by rw [hlo']; module
    have hup_rep : (∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) =
        Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) +
          (∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I)) := by
      calc _ = (∫ ω in R₁..R, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
              F (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) -
            Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) +
            Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) := by module
        _ = _ := by rw [hup']; module
    rw [hlo_rep, hup_rep, hvert_split, smul_add, smul_add]
    calc _ = Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) - (ω : ℂ) * Complex.I)) +
          Complex.I • (∫ ω in R₁..R, F ((σ₁ : ℂ) + (ω : ℂ) * Complex.I)) +
          (-(∫ x in σ₂..σ₁, F ((x : ℂ) - (R₁ : ℂ) * Complex.I)) +
            Complex.I • (∫ y in (-R₁)..R₁, F ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) +
            (∫ x in σ₂..σ₁, F ((x : ℂ) + (R₁ : ℂ) * Complex.I))) := by module
      _ = _ := by rw [h_sum_zero]; module
  have ht_vert : Tendsto (fun R : ℝ ↦ Complex.I • ∫ y in (-R)..R,
      F (((-c * R ^ Ψ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa only [smul_zero] using hvert_tend.const_smul Complex.I
  exact tendsto_nhds_unique ht_trunc (ht_vert.congr' (hev.mono fun _ h ↦ h.symm))

private lemma intervalIntegrable_horiz_cexp_div_pow {a b y₀ t : ℝ} (hy₀ : y₀ ≠ 0) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦
      Complex.exp (((x : ℂ) + (y₀ : ℂ) * Complex.I) * (t : ℂ)) *
        (((x : ℂ) + (y₀ : ℂ) * Complex.I) ^ k)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have hp : Continuous (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  exact (Complex.continuous_exp.comp (hp.mul continuous_const)).continuousOn.mul
    ((hp.continuousOn.pow k).inv₀ fun x _ h0 ↦ pow_ne_zero k (fun h1 ↦
      hy₀ (by simpa using congrArg Complex.im h1)) h0)

private lemma intervalIntegrable_horiz_sub_cexp_div_pow {a b y₀ t : ℝ} (hy₀ : y₀ ≠ 0) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦
      Complex.exp (((x : ℂ) - (y₀ : ℂ) * Complex.I) * (t : ℂ)) *
        (((x : ℂ) - (y₀ : ℂ) * Complex.I) ^ k)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have hp : Continuous (fun x : ℝ ↦ (x : ℂ) - (y₀ : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.sub continuous_const
  exact (Complex.continuous_exp.comp (hp.mul continuous_const)).continuousOn.mul
    ((hp.continuousOn.pow k).inv₀ fun x _ h0 ↦ pow_ne_zero k (fun h1 ↦
      hy₀ (by simpa using congrArg Complex.im h1)) h0)

/-- Piece-by-piece contour integrability of $s \mapsto e^{st} s^{-k}$ along
`contourGamma c Ψ R₁ σ` for `c > 0`, `0 < Ψ ≤ 1`, `1 ≤ R₁`, `σ ≠ 0`, and `t > 0`. -/
theorem contourIntegrable_cexp_div_pow {c Ψ R₁ σ t : ℝ} (hc : 0 < c) (hΨ0 : 0 < Ψ)
    (hΨ1 : Ψ ≤ 1) (hR₁ : 1 ≤ R₁) (hσ : σ ≠ 0) (ht : 0 < t) (k : ℕ) :
    ContourIntegrable c Ψ R₁ σ (fun s : ℂ ↦ Complex.exp (s * t) * (s ^ k)⁻¹) := by
  let F : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * (s ^ k)⁻¹
  have hF_cont : ContinuousOn F {s : ℂ | s ≠ 0} :=
    (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.mul
      ((continuousOn_id.pow k).inv₀ fun s hs ↦ pow_ne_zero k hs)
  have htail : ∀ sg_c sg_im : ℝ, |sg_c| = 1 → |sg_im| = 1 →
      IntegrableOn (fun ω : ℝ ↦ (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
        F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I)) (Ioi R₁) := by
    intro sg_c sg_im hsg_c hsg_im
    have hcont_ω : ContinuousOn (fun ω : ℝ ↦
        (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I)) (Ioi R₁) := by
      have hpow1 : ContinuousOn (fun ω : ℝ ↦ ω ^ (Ψ - 1)) (Ioi R₁) :=
        continuousOn_id.rpow_const fun ω hω ↦ Or.inl (lt_of_le_of_lt (by linarith) hω).ne'
      have hpow : ContinuousOn (fun ω : ℝ ↦ ω ^ Ψ) (Ioi R₁) :=
        continuousOn_id.rpow_const fun ω hω ↦ Or.inl (lt_of_le_of_lt (by linarith) hω).ne'
      have hcoeff : ContinuousOn (fun ω : ℝ ↦
          (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)) (Ioi R₁) :=
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul hpow1)).add continuousOn_const
      have harg : ContinuousOn (fun ω : ℝ ↦
          ((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I) (Ioi R₁) :=
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hpow)).add
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const).continuousOn
      refine hcoeff.smul (hF_cont.comp harg fun ω hω h0 ↦ ?_)
      have him : |(((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I).im| = ω := by
        simp [abs_mul, hsg_im, abs_of_pos (lt_of_le_of_lt (by linarith) (mem_Ioi.mp hω))]
      have hω1 : (1 : ℝ) < ω := lt_of_le_of_lt hR₁ (mem_Ioi.mp hω)
      rw [h0, Complex.zero_im, abs_zero] at him
      linarith
    set M₀ : ℝ := (c * Ψ + 1) * ((2 : ℝ) / (Ψ * c * t)) ^ ((2 : ℝ) / Ψ)
    have hbd : ∀ ω ∈ Ioi R₁,
        ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          F (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I)‖ ≤
          M₀ * ω ^ (-2 : ℝ) := by
      intro ω hω
      have hω1 : 1 ≤ ω := (lt_of_le_of_lt hR₁ (mem_Ioi.mp hω)).le
      have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
      set s : ℂ := ((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I
      have hωΨ_le : ω ^ (Ψ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hω1 (sub_nonpos.mpr hΨ1)
      have hcoeff_le : ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖ ≤ c * Ψ + 1 := by
        calc ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖
            ≤ ‖((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
          _ = |sg_c * c * Ψ * ω ^ (Ψ - 1)| + 1 := by simp [Complex.norm_real]
          _ = |sg_c| * c * Ψ * ω ^ (Ψ - 1) + 1 := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hΨ0,
                abs_of_nonneg (Real.rpow_nonneg hω_pos.le _)]
          _ = c * Ψ * ω ^ (Ψ - 1) + 1 := by rw [hsg_c, one_mul]
          _ ≤ c * Ψ * 1 + 1 := by gcongr
          _ = c * Ψ + 1 := by ring
      have hs_ge1 : 1 ≤ ‖s‖ := by
        have him : |s.im| = ω := by simp [s, abs_mul, hsg_im, abs_of_pos hω_pos]
        exact hω1.trans (him ▸ Complex.abs_im_le_norm s)
      have hinv_le : ‖(s ^ k)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_pow]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hs_ge1)
      have hexp_le : ‖Complex.exp (s * (t : ℂ))‖ = Real.exp (-(c * t) * ω ^ Ψ) := by
        rw [Complex.norm_exp]
        have hre : (s * (t : ℂ)).re = -(c * t) * ω ^ Ψ := by simp [s]; ring
        rw [hre]
      have hF_le : ‖F s‖ ≤ Real.exp (-(c * t) * ω ^ Ψ) := by
        rw [show F s = Complex.exp (s * (t : ℂ)) * (s ^ k)⁻¹ from rfl, norm_mul, hexp_le]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
      have homega := omega_rpow_mul_exp_neg_le (n := 0) hΨ0 hc ht hω1
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at homega
      rw [norm_smul]
      calc ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖ * ‖F s‖
          ≤ (c * Ψ + 1) * Real.exp (-(c * t) * ω ^ Ψ) :=
            mul_le_mul hcoeff_le hF_le (norm_nonneg _) (by positivity)
        _ ≤ (c * Ψ + 1) * (((2 : ℝ) / (Ψ * c * t)) ^ ((2 : ℝ) / Ψ) * ω ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left homega (by positivity)
        _ = M₀ * ω ^ (-2 : ℝ) := by dsimp only [M₀]; ring
    have hint_dom : IntegrableOn (fun ω : ℝ ↦ M₀ * ω ^ (-2 : ℝ)) (Ioi R₁) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul M₀
    exact hint_dom.mono' (hcont_ω.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun ω hω ↦ hbd ω hω)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (htail 1 (-1) (by norm_num) (by norm_num)).congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]
    simp only [one_mul, neg_mul, Complex.ofReal_neg, sub_eq_add_neg]
  · exact intervalIntegrable_horiz_sub_cexp_div_pow (by linarith) k
  · refine ContinuousOn.intervalIntegrable ?_
    refine hF_cont.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
    exact hσ hre
  · exact intervalIntegrable_horiz_cexp_div_pow (by linarith) k
  · refine (htail (-1) 1 (by norm_num) (by norm_num)).congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]
    simp only [neg_mul, one_mul, Complex.ofReal_neg]

private lemma tendsto_vert_cexp_div_pow {c Ψ t : ℝ} (hc : 0 < c) (hΨ0 : 0 < Ψ) (ht : 0 < t)
    (k : ℕ) :
    Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R,
        (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * (s ^ k)⁻¹)
          (((-c * R ^ Ψ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ ↦
      2 * (c⁻¹ ^ k * ((3 : ℝ) / (Ψ * c * t)) ^ ((3 : ℝ) / Ψ)) * R ^ (-2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul
      (2 * (c⁻¹ ^ k * ((3 : ℝ) / (Ψ * c * t)) ^ ((3 : ℝ) / Ψ)))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h1 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcR : c ≤ c * R ^ Ψ :=
    le_mul_of_one_le_right hc.le (Real.one_le_rpow hR hΨ0.le)
  have hbd : ∀ y ∈ Set.uIoc (-R) R,
      ‖Complex.exp ((((-c * R ^ Ψ : ℝ) : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        (((((-c * R ^ Ψ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ k)⁻¹)‖ ≤
        Real.exp (-(c * t) * R ^ Ψ) * c⁻¹ ^ k := by
    intro y _
    set s : ℂ := ((-c * R ^ Ψ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hre_ge : c ≤ ‖s‖ := by
      have hsre : |s.re| = c * R ^ Ψ := by
        simp [s, abs_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hR_pos.le Ψ))]
      exact hcR.trans (hsre ▸ Complex.abs_re_le_norm s)
    have hinv_le : ‖(s ^ k)⁻¹‖ ≤ c⁻¹ ^ k := by
      rw [norm_inv, norm_pow, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hc hre_ge) k
    have hexp_eq : ‖Complex.exp (s * (t : ℂ))‖ = Real.exp (-(c * t) * R ^ Ψ) := by
      rw [Complex.norm_exp]
      have hre : (s * (t : ℂ)).re = -(c * t) * R ^ Ψ := by simp [s]; ring
      rw [hre]
    rw [norm_mul, hexp_eq]
    exact mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_neg_eq_add, abs_of_nonneg (by positivity)] at hint
  have homega := omega_rpow_mul_exp_neg_le (n := 1) hΨ0 hc ht hR
  simp only [pow_one, Nat.cast_one] at homega
  have h3 : (1 : ℝ) + 2 = 3 := by norm_num
  rw [h3] at homega
  refine hint.trans ?_
  calc (Real.exp (-(c * t) * R ^ Ψ) * c⁻¹ ^ k) * (R + R)
      = 2 * c⁻¹ ^ k * (R * Real.exp (-(c * t) * R ^ Ψ)) := by ring
    _ ≤ 2 * c⁻¹ ^ k * (((3 : ℝ) / (Ψ * c * t)) ^ ((3 : ℝ) / Ψ) * R ^ (-2 : ℝ)) := by
        gcongr
    _ = 2 * (c⁻¹ ^ k * ((3 : ℝ) / (Ψ * c * t)) ^ ((3 : ℝ) / Ψ)) * R ^ (-2 : ℝ) := by ring

/-- Explicit contour integral $\int_\Gamma e^{st} s^{-1}\,ds = 2\pi i$ for `c > 0`, `0 < Ψ ≤ 1`,
`1 ≤ R₁`, `σ > 0`, and `t > 0`. -/
theorem contourGamma_cexp_div_id {c Ψ R₁ σ t : ℝ} (hc : 0 < c) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ ≤ 1)
    (hR₁ : 1 ≤ R₁) (hσ : 0 < σ) (ht : 0 < t) :
    contourGamma c Ψ R₁ σ (fun s : ℂ ↦ Complex.exp (s * t) * s⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let F : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * s⁻¹
  have hF_eq : F = fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * (s ^ 1)⁻¹ := by
    ext s; simp [F]
  set σ₂ : ℝ := -c * R₁ ^ Ψ
  have hσ₂ : σ₂ < 0 := by
    have hpow : 0 < R₁ ^ Ψ := Real.rpow_pos_of_pos (by linarith) Ψ
    dsimp only [σ₂]; nlinarith
  have hci₂ : ContourIntegrable c Ψ R₁ σ₂ F := hF_eq ▸
    contourIntegrable_cexp_div_pow hc hΨ0 hΨ1 hR₁ hσ₂.ne ht 1
  have hzero : contourGamma c Ψ R₁ σ₂ F = 0 := by
    have hU : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
    have hdiff : DifferentiableOn ℂ F {z : ℂ | z ≠ 0} :=
      (Complex.differentiable_exp.comp (differentiable_id.mul_const _)).differentiableOn.mul
        (differentiableOn_id.inv fun z hz ↦ hz)
    refine contourGamma_eq_zero_of_re_lt_zero hU hdiff hc hΨ0 (by linarith)
      (fun z hz h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith) hci₂ ?_
    simpa only [F, pow_one] using tendsto_vert_cexp_div_pow hc hΨ0 ht 1
  have hbot₁₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (R₁ : ℂ) * Complex.I))
      volume σ₂ σ := by
    simpa only [F, pow_one] using intervalIntegrable_horiz_sub_cexp_div_pow (a := σ₂) (b := σ)
      (t := t) (by linarith : R₁ ≠ 0) 1
  have htop₁₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (R₁ : ℂ) * Complex.I))
      volume σ₂ σ := by
    simpa only [F, pow_one] using intervalIntegrable_horiz_cexp_div_pow (a := σ₂) (b := σ)
      (t := t) (by linarith) 1
  have hsub := contourGamma_sub_contourGamma_eq_rect hci₂.2.1 hbot₁₂ hci₂.2.2.2.1 htop₁₂
  rw [hzero, sub_zero] at hsub
  rw [hsub]
  exact rectBoundaryIntegral_cexp_mul_inv ⟨by simpa using hσ₂, by simpa using hσ⟩
    ⟨by simpa using (by linarith : -R₁ < 0), by simpa using (by linarith : 0 < R₁)⟩ t

/-- Explicit contour integral $\int_\Gamma e^{st} s^{-2}\,ds = 2\pi i t$ for `c > 0`, `0 < Ψ ≤ 1`,
`1 ≤ R₁`, `σ > 0`, and `t > 0`. -/
theorem contourGamma_cexp_div_sq {c Ψ R₁ σ t : ℝ} (hc : 0 < c) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ ≤ 1)
    (hR₁ : 1 ≤ R₁) (hσ : 0 < σ) (ht : 0 < t) :
    contourGamma c Ψ R₁ σ (fun s : ℂ ↦ Complex.exp (s * t) * (s ^ 2)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) := by
  let F : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * (s ^ 2)⁻¹
  set σ₂ : ℝ := -c * R₁ ^ Ψ
  have hσ₂ : σ₂ < 0 := by
    have hpow : 0 < R₁ ^ Ψ := Real.rpow_pos_of_pos (by linarith) Ψ
    dsimp only [σ₂]; nlinarith
  have hci₂ : ContourIntegrable c Ψ R₁ σ₂ F :=
    contourIntegrable_cexp_div_pow hc hΨ0 hΨ1 hR₁ hσ₂.ne ht 2
  have hzero : contourGamma c Ψ R₁ σ₂ F = 0 := by
    have hU : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
    have hdiff : DifferentiableOn ℂ F {z : ℂ | z ≠ 0} :=
      (Complex.differentiable_exp.comp (differentiable_id.mul_const _)).differentiableOn.mul
        ((differentiableOn_id.pow 2).inv fun z hz ↦ pow_ne_zero 2 hz)
    exact contourGamma_eq_zero_of_re_lt_zero hU hdiff hc hΨ0 (by linarith)
      (fun z hz h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith) hci₂
      (tendsto_vert_cexp_div_pow hc hΨ0 ht 2)
  have hbot₁₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (R₁ : ℂ) * Complex.I))
      volume σ₂ σ :=
    intervalIntegrable_horiz_sub_cexp_div_pow (a := σ₂) (b := σ) (t := t) (by linarith : R₁ ≠ 0) 2
  have htop₁₂ : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (R₁ : ℂ) * Complex.I))
      volume σ₂ σ :=
    intervalIntegrable_horiz_cexp_div_pow (a := σ₂) (b := σ) (t := t) (by linarith) 2
  have hsub := contourGamma_sub_contourGamma_eq_rect hci₂.2.1 hbot₁₂ hci₂.2.2.2.1 htop₁₂
  rw [hzero, sub_zero] at hsub
  rw [hsub]
  exact rectBoundaryIntegral_cexp_mul_inv_sq ⟨by simpa using hσ₂, by simpa using hσ⟩
    ⟨by simpa using (by linarith : -R₁ < 0), by simpa using (by linarith : 0 < R₁)⟩ t

end Semigroups.GevreyContour

end
