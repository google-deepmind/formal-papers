/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MellinTransform.Strip
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.SpecialFunctions.KratzelFunction.MellinLaplace
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Products of Independent Gamma Laws and Generalized-$K^2$ Densities

This module develops the measure-theoretic density and moment theory of the product `P = X * Y` of
two independent Gamma random variables `X ∼ gammaMeasure a 1` and `Y ∼ gammaMeasure b 1`
(`0 < a`, `0 < b`), corresponding to the generalized-$K$-squared family in wireless
communications and the product of independent central chi-squared variables scaled by `1 / 2`:

1. **Product measure and Lebesgue density**: `gammaProductMeasure a b`,
   `gammaProductPDFReal a b x` (`2 * x ^ ((a + b) / 2 - 1) * Real.besselK (a - b) (2 * √x) /
   (Real.Gamma a * Real.Gamma b)` for `0 < x`, and `0` otherwise), symmetry `a ↔ b`,
   `gammaProductMeasure_eq_withDensity`, `hasPDF_of_hasLaw_gammaProductMeasure`, and
   `HasLaw.mul_gammaMeasure_one`.
2. **Real-power moments**: `integrable_rpow_gammaProductMeasure_iff` (`-min a b < q`) and
   `integral_rpow_gammaProductMeasure` (`Gamma (a + q) * Gamma (b + q) / (Gamma a * Gamma b)`).

## Main declarations

- `ProbabilityTheory.gammaProductPDFReal`, `ProbabilityTheory.gammaProductPDF`,
  `ProbabilityTheory.gammaProductMeasure`: generalized-$K^2$ product-Gamma PDF and law.
- `ProbabilityTheory.gammaProductPDFReal_symm`, `ProbabilityTheory.gammaProductMeasure_symm`,
  `ProbabilityTheory.gammaProductMeasure_eq_withDensity`,
  `ProbabilityTheory.hasPDF_of_hasLaw_gammaProductMeasure`,
  `ProbabilityTheory.pdf_eq_gammaProductPDF_of_hasLaw_gammaProductMeasure`,
  `ProbabilityTheory.HasLaw.mul_gammaMeasure_one`.
- `ProbabilityTheory.integrable_rpow_gammaProductMeasure_iff`,
  `ProbabilityTheory.integral_rpow_gammaProductMeasure`.

## References

* Thanh Luan Nguyen, Georges Kaddoum, Tri Nhu Do, Zygmunt J. Haas, *Ground-to-UAV and
  RIS-assisted UAV-to-Ground Communication Under Channel Aging: Statistical Characterization and
  Outage Performance*, arXiv:2408.00600 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open TauCeti.Probability

/-- Real-valued Lebesgue density of the product of two independent `gammaMeasure a 1` and
`gammaMeasure b 1` random variables:
`2 * x ^ ((a + b) / 2 - 1) * Real.besselK (a - b) (2 * √x) / (Real.Gamma a * Real.Gamma b)`
for `0 < a`, `0 < b`, and `0 < x`, totalized to `0` otherwise. -/
def gammaProductPDFReal (a b x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < x then
    2 * x ^ ((a + b) / 2 - 1) * Real.besselK (a - b) (2 * Real.sqrt x) /
      (Real.Gamma a * Real.Gamma b)
  else 0

/-- Defining equation for `gammaProductPDFReal`. -/
theorem gammaProductPDFReal_def (a b x : ℝ) :
    gammaProductPDFReal a b x =
      if 0 < a ∧ 0 < b ∧ 0 < x then
        2 * x ^ ((a + b) / 2 - 1) * Real.besselK (a - b) (2 * Real.sqrt x) /
          (Real.Gamma a * Real.Gamma b)
      else 0 := by rfl

/-- Extended nonnegative density of the product of two independent standard Gamma laws. -/
def gammaProductPDF (a b x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaProductPDFReal a b x)

/-- Extended density agrees with `ENNReal.ofReal` of `gammaProductPDFReal`. -/
theorem gammaProductPDF_eq_ofReal (a b x : ℝ) :
    gammaProductPDF a b x = ENNReal.ofReal (gammaProductPDFReal a b x) := by rfl

/-- On `(0, ∞)` with positive shapes `0 < a` and `0 < b`, `gammaProductPDFReal` takes its
modified-Bessel-$K$ closed form. -/
theorem gammaProductPDFReal_of_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    gammaProductPDFReal a b x =
      2 * x ^ ((a + b) / 2 - 1) * Real.besselK (a - b) (2 * Real.sqrt x) /
        (Real.Gamma a * Real.Gamma b) := by
  have hdom : 0 < a ∧ 0 < b ∧ 0 < x := ⟨ha, hb, hx⟩
  rw [gammaProductPDFReal_def, ite_eq_left hdom]

/-- At nonpositive arguments `x ≤ 0`, `gammaProductPDFReal` vanishes. -/
@[simp, grind =]
theorem gammaProductPDFReal_of_nonpos {a b x : ℝ} (hx : x ≤ 0) :
    gammaProductPDFReal a b x = 0 := by
  rw [gammaProductPDFReal_def]
  split_ifs with h
  · linarith [h.2.2]
  · rfl

/-- Outside `0 < a ∧ 0 < b`, `gammaProductPDFReal` vanishes. -/
@[simp]
theorem gammaProductPDFReal_of_not_pos {a b x : ℝ} (h : ¬ (0 < a ∧ 0 < b)) :
    gammaProductPDFReal a b x = 0 := by
  rw [gammaProductPDFReal_def]
  split_ifs with h'
  · exact absurd ⟨h'.1, h'.2.1⟩ h
  · rfl

/-- `gammaProductPDFReal` is everywhere nonnegative. -/
theorem gammaProductPDFReal_nonneg (a b x : ℝ) : 0 ≤ gammaProductPDFReal a b x := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < x
  · rw [gammaProductPDFReal_of_pos h.1 h.2.1 h.2.2]
    have hsqrt : 0 < 2 * Real.sqrt x := mul_pos two_pos (Real.sqrt_pos.mpr h.2.2)
    have hK : 0 < Real.besselK (a - b) (2 * Real.sqrt x) := Real.besselK_pos (a - b) hsqrt
    have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos h.1
    have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos h.2.1
    have hxpow : 0 ≤ x ^ ((a + b) / 2 - 1) := Real.rpow_nonneg h.2.2.le _
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hxpow) hK.le)
      (mul_pos hGa hGb).le
  · rw [gammaProductPDFReal_def, ite_eq_right h]

/-- Symmetry in the two shape parameters:
`gammaProductPDFReal a b x = gammaProductPDFReal b a x`. -/
theorem gammaProductPDFReal_symm (a b x : ℝ) :
    gammaProductPDFReal a b x = gammaProductPDFReal b a x := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < x
  · rw [gammaProductPDFReal_of_pos h.1 h.2.1 h.2.2,
      gammaProductPDFReal_of_pos h.2.1 h.1 h.2.2]
    have hneg : a - b = -(b - a) := by ring
    rw [hneg, Real.besselK_neg_left]
    ring_nf
  · have h' : ¬ (0 < b ∧ 0 < a ∧ 0 < x) := fun ⟨hb, ha, hx⟩ ↦ h ⟨ha, hb, hx⟩
    rw [gammaProductPDFReal_def, ite_eq_right h, gammaProductPDFReal_def, ite_eq_right h']

/-- The product-Gamma probability measure
`((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun p ↦ p.1 * p.2)`
for `0 < a` and `0 < b`, totalized to `0` otherwise. -/
def gammaProductMeasure (a b : ℝ) : Measure ℝ :=
  if 0 < a ∧ 0 < b then
    ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
  else 0

/-- Defining equation for `gammaProductMeasure`. -/
theorem gammaProductMeasure_def (a b : ℝ) :
    gammaProductMeasure a b =
      if 0 < a ∧ 0 < b then
        ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
      else 0 := by rfl

/-- Outside `0 < a ∧ 0 < b`, `gammaProductMeasure a b` vanishes by totalization. -/
@[simp]
theorem gammaProductMeasure_of_not_pos {a b : ℝ} (h : ¬ (0 < a ∧ 0 < b)) :
    gammaProductMeasure a b = 0 := by
  rw [gammaProductMeasure_def, ite_eq_right h]

/-- When `0 < a` and `0 < b`, `gammaProductMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_gammaProductMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (gammaProductMeasure a b) := by
  have hdom : 0 < a ∧ 0 < b := ⟨ha, hb⟩
  rw [gammaProductMeasure_def, ite_eq_left hdom]
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  have : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Measurability of `gammaProductPDFReal a b`. -/
@[fun_prop]
theorem measurable_gammaProductPDFReal (a b : ℝ) :
    Measurable (gammaProductPDFReal a b) := by
  by_cases hab : 0 < a ∧ 0 < b
  · have hcond : ∀ x : ℝ, 0 < x → Real.besselK (a - b) (2 * Real.sqrt x) =
        Real.kratzel 1 (a - b) x / (2 * x ^ ((a - b) / 2)) := fun x hx ↦ by
      rw [Real.kratzel_one_left hx]
      have hxpos : 0 < 2 * x ^ ((a - b) / 2) := by positivity
      field_simp
    have heq : gammaProductPDFReal a b =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
          2 * x ^ ((a + b) / 2 - 1) * (Real.kratzel 1 (a - b) x / (2 * x ^ ((a - b) / 2))) /
            (Real.Gamma a * Real.Gamma b)) := by
      ext x
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem hx, gammaProductPDFReal_of_pos hab.1 hab.2 hx, hcond x hx]
      · rw [Set.indicator_of_notMem hx, gammaProductPDFReal_of_nonpos (not_lt.mp hx)]
    rw [heq]
    refine Measurable.indicator ?_ measurableSet_Ioi
    have hk_meas : Measurable (Real.kratzel 1 (a - b)) := Real.measurable_kratzel 1 (a - b)
    fun_prop
  · have heq : gammaProductPDFReal a b = fun _ ↦ 0 := by
      ext x
      exact gammaProductPDFReal_of_not_pos hab
    rw [heq]
    exact measurable_const

/-- Measurability of `gammaProductPDF a b`. -/
@[fun_prop]
theorem measurable_gammaProductPDF (a b : ℝ) : Measurable (gammaProductPDF a b) :=
  (measurable_gammaProductPDFReal a b).ennreal_ofReal

/-- Continuity of `gammaProductPDFReal a b` on `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_gammaProductPDFReal (a b : ℝ) :
    ContinuousOn (gammaProductPDFReal a b) (Ioi 0) := by
  by_cases hab : 0 < a ∧ 0 < b
  · have hK : ContinuousOn (fun x : ℝ ↦ Real.besselK (a - b) (2 * Real.sqrt x)) (Ioi 0) :=
      (Real.contDiffOn_besselK_Ioi (a - b)).continuousOn.comp
        (continuousOn_const.mul continuousOn_id.sqrt)
        (fun x (hx : 0 < x) ↦ mem_Ioi.mpr (by positivity))
    refine ContinuousOn.congr ?_ (fun x hx ↦ gammaProductPDFReal_of_pos hab.1 hab.2 hx)
    refine ((continuousOn_const.mul
      (continuousOn_id.rpow_const fun x (hx : x ∈ Ioi (0 : ℝ)) ↦
        Or.inl (mem_Ioi.mp hx).ne')).mul hK).div_const _
  · exact continuousOn_const.congr fun x _ ↦ gammaProductPDFReal_of_not_pos hab

private lemma gammaProductMeasure_eq_withDensity_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaProductMeasure a b = volume.withDensity (gammaProductPDF a b) := by
  have : SigmaFinite (gammaMeasure a 1) := inferInstance
  have : SigmaFinite (gammaMeasure b 1) := inferInstance
  have hpdf_eq : ∀ {z : ℝ}, 0 < z →
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal a 1 x * gammaPDFReal b 1 (z / x) * x⁻¹) =
      gammaProductPDF a b z := by
    intro z hz
    have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
    have h2sz : 0 < 2 * Real.sqrt z := by positivity
    have he_map : (volume : Measure ℝ).map (MeasurableEquiv.mulLeft₀ (Real.sqrt z) hsz.ne') =
        ENNReal.ofReal (Real.sqrt z)⁻¹ • volume := by
      have h := Real.map_volume_mul_left hsz.ne'
      rw [abs_of_pos (inv_pos.mpr hsz)] at h
      exact h
    let g : ℝ → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (gammaPDFReal a 1 x * gammaPDFReal b 1 (z / x) * x⁻¹)
    have hpre : (MeasurableEquiv.mulLeft₀ (Real.sqrt z) hsz.ne') ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
      ext u
      simp [MeasurableEquiv.coe_mulLeft₀, mul_pos_iff_of_pos_left hsz]
    have hsubst := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul
      (μ := volume) (ν := volume) he_map g (Ioi 0)
    rw [hpre] at hsubst
    have hrewrite :
        (fun u : ℝ ↦
          ENNReal.ofReal (Real.sqrt z) *
            g (MeasurableEquiv.mulLeft₀ (Real.sqrt z) hsz.ne' u)) =ᵐ[volume.restrict (Ioi 0)]
        fun u : ℝ ↦
          ENNReal.ofReal ((z ^ ((a + b) / 2 - 1) / (Real.Gamma a * Real.Gamma b)) *
            (u ^ (a - b - 1) * Real.exp (-(2 * Real.sqrt z / 2) * (u + u⁻¹)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      dsimp only [g]
      rw [MeasurableEquiv.coe_mulLeft₀, ← ENNReal.ofReal_mul hsz.le]
      congr 1
      have hxu : 0 < Real.sqrt z * u := mul_pos hsz hu
      have hzxu : 0 < z / (Real.sqrt z * u) := div_pos hz hxu
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg hxu.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg hzxu.le]
      simp only [Real.one_rpow, one_mul, div_eq_mul_inv]
      have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz.le
      have hzx : z * (Real.sqrt z * u)⁻¹ = Real.sqrt z * u⁻¹ := by
        calc
          z * (Real.sqrt z * u)⁻¹ = (Real.sqrt z * Real.sqrt z) * (Real.sqrt z * u)⁻¹ := by
            rw [hsq]
          _ = Real.sqrt z * u⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel_right₀ hsz.ne']
      have hpow1 : (Real.sqrt z * u) ^ (a - 1) = (Real.sqrt z) ^ (a - 1) * u ^ (a - 1) :=
        Real.mul_rpow hsz.le hu.le
      have hpow2 : (Real.sqrt z * u⁻¹) ^ (b - 1) =
          (Real.sqrt z) ^ (b - 1) * u⁻¹ ^ (b - 1) :=
        Real.mul_rpow hsz.le (inv_pos.mpr hu).le
      have hpow_u : u ^ (a - 1) * u⁻¹ ^ (b - 1) * u⁻¹ = u ^ (a - b - 1) := by
        rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, ← Real.rpow_add hu, ← Real.rpow_neg_one,
          ← Real.rpow_add hu]
        congr 1
        ring
      have hpow_z : Real.sqrt z * (Real.sqrt z) ^ (a - 1) * (Real.sqrt z) ^ (b - 1) *
          (Real.sqrt z)⁻¹ = z ^ ((a + b) / 2 - 1) := by
        have hsqrt_pow : Real.sqrt z = z ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow z
        calc
          Real.sqrt z * (Real.sqrt z) ^ (a - 1) * (Real.sqrt z) ^ (b - 1) * (Real.sqrt z)⁻¹
              = (Real.sqrt z) ^ (a - 1) * (Real.sqrt z) ^ (b - 1) := by
                field_simp [hsz.ne']
          _ = (Real.sqrt z) ^ (a + b - 2) := by
                rw [← Real.rpow_add hsz]
                congr 1
                ring
          _ = (z ^ (1 / 2 : ℝ)) ^ (a + b - 2) := by rw [hsqrt_pow]
          _ = z ^ ((1 / 2 : ℝ) * (a + b - 2)) := by rw [← Real.rpow_mul hz.le]
          _ = z ^ ((a + b) / 2 - 1) := by
                congr 1
                ring
      have hexp : Real.exp (-(Real.sqrt z * u)) * Real.exp (-(Real.sqrt z * u⁻¹)) =
          Real.exp (-(2 * Real.sqrt z / 2) * (u + u⁻¹)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hzx, hpow1, hpow2]
      calc
        Real.sqrt z *
            (((Real.Gamma a)⁻¹ * ((Real.sqrt z) ^ (a - 1) * u ^ (a - 1)) *
                Real.exp (-(Real.sqrt z * u))) *
              ((Real.Gamma b)⁻¹ * ((Real.sqrt z) ^ (b - 1) * u⁻¹ ^ (b - 1)) *
                Real.exp (-(Real.sqrt z * u⁻¹))) *
              (Real.sqrt z * u)⁻¹)
            = ((Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) *
                (Real.sqrt z * (Real.sqrt z) ^ (a - 1) * (Real.sqrt z) ^ (b - 1) *
                  (Real.sqrt z)⁻¹) *
                (u ^ (a - 1) * u⁻¹ ^ (b - 1) * u⁻¹) *
                (Real.exp (-(Real.sqrt z * u)) * Real.exp (-(Real.sqrt z * u⁻¹))) := by
              rw [mul_inv]
              ring
        _ = (z ^ ((a + b) / 2 - 1) / (Real.Gamma a * Real.Gamma b)) *
              (u ^ (a - b - 1) * Real.exp (-(2 * Real.sqrt z / 2) * (u + u⁻¹))) := by
            rw [hpow_z, hpow_u, hexp]
            ring
    have hmul : ∫⁻ x in Ioi (0 : ℝ), g x =
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.sqrt z) *
          g (MeasurableEquiv.mulLeft₀ (Real.sqrt z) hsz.ne' u) := by
      have h1 := congrArg (fun t ↦ ENNReal.ofReal (Real.sqrt z) * t) hsubst
      rw [← mul_assoc, ← ENNReal.ofReal_mul hsz.le, mul_inv_cancel₀ hsz.ne',
        ENNReal.ofReal_one, one_mul, ← lintegral_const_mul'' _ (by fun_prop)] at h1
      exact h1.symm
    rw [hmul, lintegral_congr_ae hrewrite]
    have hint : IntegrableOn
        (fun u : ℝ ↦ (z ^ ((a + b) / 2 - 1) / (Real.Gamma a * Real.Gamma b)) *
          (u ^ (a - b - 1) * Real.exp (-(2 * Real.sqrt z / 2) * (u + u⁻¹)))) (Ioi 0) :=
      (Real.integrableOn_bassetMacdonald (a - b) h2sz).const_mul _
    have hnn : ∀ᵐ u ∂volume.restrict (Ioi 0),
        0 ≤ (z ^ ((a + b) / 2 - 1) / (Real.Gamma a * Real.Gamma b)) *
          (u ^ (a - b - 1) * Real.exp (-(2 * Real.sqrt z / 2) * (u + u⁻¹))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      ← show 2 * Real.besselK (a - b) (2 * Real.sqrt z) =
        ∫ u in Ioi (0 : ℝ), u ^ (a - b - 1) * Real.exp (-(2 * Real.sqrt z / 2) * (u + u⁻¹)) by
          rw [Real.besselK_eq_basset_integral (a - b) h2sz]
          ring]
    rw [gammaProductPDF_eq_ofReal, gammaProductPDFReal_of_pos ha hb hz]
    congr 1
    ring
  ext s hs
  have hdom : 0 < a ∧ 0 < b := ⟨ha, hb⟩
  rw [gammaProductMeasure_def, ite_eq_left hdom, Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ hs]
  let μ : Measure (ℝ × ℝ) := (gammaMeasure a 1).prod (gammaMeasure b 1)
  have hae : ∀ᵐ z ∂μ, z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
  have hS_meas : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) :=
    hs.preimage (measurable_fst.mul measurable_snd)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ s.indicator (1 : ℝ → ℝ≥0∞) (p.1 * p.2)
  have hF_meas : Measurable F :=
    (measurable_const.indicator hs).comp (measurable_fst.mul measurable_snd)
  have h_lhs :
      μ ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) =
        ∫⁻ z in s ∩ Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (gammaPDFReal a 1 x * gammaPDFReal b 1 (z / x) * x⁻¹) := by
    calc
      μ ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)
          = (μ.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) := by
            rw [Measure.restrict_eq_self_of_ae_mem hae]
      _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F p ∂μ := by
            rw [Measure.restrict_apply hS_meas, ← setLIntegral_one (μ := μ) _,
              ← setLIntegral_indicator (μ := μ) hS_meas]
            rfl
      _ = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
            F (x, y) ∂(gammaMeasure b 1) ∂(gammaMeasure a 1) :=
            setLIntegral_prod F hF_meas.aemeasurable
      _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a 1 x) *
            ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal b 1 y) * F (x, y) := by
            have hf_outer : Measurable (fun x ↦
                ∫⁻ y in Ioi (0 : ℝ), F (x, y) ∂(gammaMeasure b 1)) :=
              hF_meas.lintegral_prod_right'
            rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
              setLIntegral_withDensity_eq_setLIntegral_mul (volume : Measure ℝ)
                (f := fun x ↦ ENNReal.ofReal (gammaPDFReal a 1 x))
                (g := fun x ↦ ∫⁻ y in Ioi (0 : ℝ), F (x, y) ∂gammaMeasure b 1)
                (measurable_gammaPDFReal a 1).ennreal_ofReal hf_outer measurableSet_Ioi]
            refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
            rw [Pi.mul_apply]
            congr 1
            rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
              setLIntegral_withDensity_eq_setLIntegral_mul (volume : Measure ℝ)
                (f := fun y ↦ ENNReal.ofReal (gammaPDFReal b 1 y))
                (g := fun y ↦ F (x, y))
                (measurable_gammaPDFReal b 1).ennreal_ofReal
                (hF_meas.comp (measurable_const.prodMk measurable_id)) measurableSet_Ioi]
            rfl
      _ = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ),
            ENNReal.ofReal (gammaPDFReal a 1 x * gammaPDFReal b 1 (z / x) * x⁻¹) *
              s.indicator 1 z := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
            have hxne : x ≠ 0 := hx.ne'
            have he_map : (volume : Measure ℝ).map (MeasurableEquiv.mulLeft₀ x hxne) =
                ENNReal.ofReal x⁻¹ • volume := by
              have h := Real.map_volume_mul_left hxne
              rw [abs_of_pos (inv_pos.mpr hx)] at h
              exact h
            have hpre : (MeasurableEquiv.mulLeft₀ x hxne) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
              ext y
              simp [MeasurableEquiv.coe_mulLeft₀, mul_pos_iff_of_pos_left hx]
            have hinner := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul
              (μ := volume) (ν := volume) he_map
              (fun z : ℝ ↦ ENNReal.ofReal (gammaPDFReal b 1 (z / x)) * s.indicator 1 z)
              (Ioi 0)
            rw [hpre] at hinner
            calc
              ENNReal.ofReal (gammaPDFReal a 1 x) *
                  ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal b 1 y) * F (x, y)
                  = ENNReal.ofReal (gammaPDFReal a 1 x) *
                      (ENNReal.ofReal x⁻¹ * ∫⁻ z in Ioi (0 : ℝ),
                        ENNReal.ofReal (gammaPDFReal b 1 (z / x)) * s.indicator 1 z) := by
                    congr 1
                    rw [← hinner]
                    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
                    dsimp only [F]
                    rw [MeasurableEquiv.coe_mulLeft₀, mul_div_cancel_left₀ y hxne]
              _ = ∫⁻ z in Ioi (0 : ℝ),
                    ENNReal.ofReal (gammaPDFReal a 1 x * gammaPDFReal b 1 (z / x) * x⁻¹) *
                      s.indicator 1 z := by
                    have hgm : Measurable fun z : ℝ ↦
                        ENNReal.ofReal (gammaPDFReal b 1 (z / x)) * s.indicator 1 z :=
                      ((measurable_gammaPDFReal b 1).comp
                        (measurable_id.div_const x)).ennreal_ofReal.mul
                        (measurable_const.indicator hs)
                    rw [mul_left_comm, ← lintegral_const_mul _ hgm,
                      ← lintegral_const_mul _ (hgm.const_mul _)]
                    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
                    have hga : 0 ≤ gammaPDFReal a 1 x :=
                      gammaPDFReal_nonneg ha one_pos x
                    have hgb : 0 ≤ gammaPDFReal b 1 (z / x) :=
                      gammaPDFReal_nonneg hb one_pos (z / x)
                    rw [← mul_assoc (ENNReal.ofReal x⁻¹),
                      ← mul_assoc (ENNReal.ofReal x⁻¹ * ENNReal.ofReal (gammaPDFReal a 1 x)),
                      ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),
                      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hx.le) hga)]
                    congr 2
                    ring
      _ = ∫⁻ z in Ioi (0 : ℝ), s.indicator 1 z * ∫⁻ x in Ioi (0 : ℝ),
            ENNReal.ofReal (gammaPDFReal a 1 x * gammaPDFReal b 1 (z / x) * x⁻¹) := by
            have hm_xz : Measurable (fun p : ℝ × ℝ ↦
                ENNReal.ofReal (gammaPDFReal a 1 p.1 * gammaPDFReal b 1 (p.2 / p.1) * p.1⁻¹) *
                  s.indicator (1 : ℝ → ℝ≥0∞) p.2) := by
              refine Measurable.mul ?_ ((measurable_const.indicator hs).comp measurable_snd)
              exact ((measurable_gammaPDFReal a 1).comp measurable_fst |>.mul
                ((measurable_gammaPDFReal b 1).comp (measurable_snd.div measurable_fst)) |>.mul
                (measurable_fst.inv)).ennreal_ofReal
            have hswap := setLIntegral_prod_symm (μ := volume) (ν := volume)
              (s := Ioi (0 : ℝ)) (t := Ioi (0 : ℝ))
              (fun p : ℝ × ℝ ↦
                ENNReal.ofReal (gammaPDFReal a 1 p.1 * gammaPDFReal b 1 (p.2 / p.1) * p.1⁻¹) *
                  s.indicator (1 : ℝ → ℝ≥0∞) p.2)
              hm_xz.aemeasurable
            have hprod := setLIntegral_prod (μ := volume) (ν := volume)
              (s := Ioi (0 : ℝ)) (t := Ioi (0 : ℝ))
              (fun p : ℝ × ℝ ↦
                ENNReal.ofReal (gammaPDFReal a 1 p.1 * gammaPDFReal b 1 (p.2 / p.1) * p.1⁻¹) *
                  s.indicator (1 : ℝ → ℝ≥0∞) p.2)
              hm_xz.aemeasurable
            rw [← hprod, hswap]
            refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
            rw [← lintegral_const_mul' _ _ (by by_cases hzs : z ∈ s <;> simp [hzs])]
            refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
            ring
      _ = ∫⁻ z in s ∩ Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
            ENNReal.ofReal (gammaPDFReal a 1 x * gammaPDFReal b 1 (z / x) * x⁻¹) := by
            rw [← setLIntegral_indicator hs]
            refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
            by_cases hzs : z ∈ s <;> simp [hzs]
  have h_rhs :
      ∫⁻ z in s, gammaProductPDF a b z =
        ∫⁻ z in s ∩ Ioi (0 : ℝ), gammaProductPDF a b z := by
    have hunion : (s ∩ Ioi (0 : ℝ)) ∪ (s \ Ioi (0 : ℝ)) = s := by
      ext z; by_cases hz : 0 < z <;> simp
    nth_rw 1 [← hunion]
    rw [lintegral_union (hs.diff measurableSet_Ioi)
      (disjoint_sdiff_self_right.mono_left inter_subset_right)]
    have hzero : ∫⁻ z in s \ Ioi (0 : ℝ), gammaProductPDF a b z = 0 := by
      have hae0 : ∀ᵐ z ∂volume.restrict (s \ Ioi (0 : ℝ)), gammaProductPDF a b z = 0 := by
        filter_upwards [ae_restrict_mem (hs.diff measurableSet_Ioi)] with z hz
        rw [gammaProductPDF_eq_ofReal, gammaProductPDFReal_of_nonpos (not_lt.mp hz.2),
          ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hae0, lintegral_zero]
    rw [hzero, add_zero]
  rw [h_lhs, h_rhs]
  exact setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun z hz ↦ hpdf_eq hz.2

/-- When `0 < a` and `0 < b`, `gammaProductMeasure a b` is presented by the Lebesgue density
`gammaProductPDF a b`. -/
theorem gammaProductMeasure_eq_withDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaProductMeasure a b = volume.withDensity (gammaProductPDF a b) :=
  gammaProductMeasure_eq_withDensity_of_pos ha hb

/-- Symmetry of the product-Gamma probability measure in its two shape parameters. -/
theorem gammaProductMeasure_symm (a b : ℝ) :
    gammaProductMeasure a b = gammaProductMeasure b a := by
  by_cases hab : 0 < a ∧ 0 < b
  · rw [gammaProductMeasure_eq_withDensity hab.1 hab.2,
      gammaProductMeasure_eq_withDensity hab.2 hab.1]
    congr 1
    ext x
    simp only [gammaProductPDF_eq_ofReal, gammaProductPDFReal_symm]
  · have hba : ¬ (0 < b ∧ 0 < a) := fun h ↦ hab ⟨h.2, h.1⟩
    rw [gammaProductMeasure_of_not_pos hab, gammaProductMeasure_of_not_pos hba]

/-- Almost every sample under `gammaProductMeasure a b` (`0 < a`, `0 < b`) is strictly positive. -/
theorem ae_pos_gammaProductMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ x ∂gammaProductMeasure a b, 0 < x := by
  have hdom : 0 < a ∧ 0 < b := ⟨ha, hb⟩
  rw [gammaProductMeasure_def, ite_eq_left hdom]
  refine (ae_map_iff (measurable_fst.mul measurable_snd).aemeasurable measurableSet_Ioi).mpr ?_
  filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with p hp
  exact mul_pos hp.1 hp.2

/-- The generalized-$K^2$ density `gammaProductPDFReal a b` is Lebesgue integrable on `ℝ` for
all positive shape parameters `0 < a` and `0 < b`. -/
theorem integrable_gammaProductPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (gammaProductPDFReal a b) := by
  have : IsProbabilityMeasure (gammaProductMeasure a b) :=
    isProbabilityMeasure_gammaProductMeasure ha hb
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (gammaProductMeasure_eq_withDensity ha hb)
    (measurable_gammaProductPDFReal a b).aemeasurable
    (ae_of_all _ (gammaProductPDFReal_nonneg a b))

/-- The total Lebesgue integral of `gammaProductPDFReal a b` is `1` when `0 < a` and `0 < b`. -/
theorem integral_gammaProductPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, gammaProductPDFReal a b x = 1 := by
  have : IsProbabilityMeasure (gammaProductMeasure a b) :=
    isProbabilityMeasure_gammaProductMeasure ha hb
  have h := TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := volume)
    (measurable_gammaProductPDFReal a b).aemeasurable
    (ae_of_all _ (gammaProductPDFReal_nonneg a b)) (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  change ∫ x : ℝ, (1 : ℝ) ∂volume.withDensity (gammaProductPDF a b) =
    ∫ x : ℝ, gammaProductPDFReal a b x at h
  rw [← gammaProductMeasure_eq_withDensity ha hb] at h
  rw [← h]
  simp

/-- A random variable distributed as `gammaProductMeasure a b` has a Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_gammaProductMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (gammaProductMeasure a b) P) : HasPDF X P := by
  rw [gammaProductMeasure_eq_withDensity ha hb] at hX
  exact hX.hasPDF (measurable_gammaProductPDF a b).aemeasurable

/-- The Lebesgue PDF of a random variable with law `gammaProductMeasure a b` agrees almost
everywhere with `gammaProductPDF a b`. -/
theorem pdf_eq_gammaProductPDF_of_hasLaw_gammaProductMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (gammaProductMeasure a b) P) :
    pdf X P =ᵐ[volume] gammaProductPDF a b := by
  rw [gammaProductMeasure_eq_withDensity ha hb] at hX
  exact hX.pdf_eq (measurable_gammaProductPDF a b).aemeasurable

/-- The product of two independent standard Gamma random variables has law
`gammaProductMeasure a b`. -/
theorem HasLaw.mul_gammaMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (gammaMeasure a 1) P) (hY : HasLaw Y (gammaMeasure b 1) P)
    (hind : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ X ω * Y ω) (gammaProductMeasure a b) P := by
  have hdom : 0 < a ∧ 0 < b := ⟨ha, hb⟩
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((gammaMeasure a 1).prod (gammaMeasure b 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hind
  rw [gammaProductMeasure_def, ite_eq_left hdom]
  exact
    { aemeasurable := (measurable_fst.mul measurable_snd).aemeasurable.comp_aemeasurable
        hprod.aemeasurable
      map_eq := by
        change Measure.map ((Prod.fst * Prod.snd) ∘ fun ω ↦ (X ω, Y ω)) P = _
        rw [← AEMeasurable.map_map_of_aemeasurable
          (measurable_fst.mul measurable_snd).aemeasurable hprod.aemeasurable, hprod.map_eq]
        rfl }

/-! ### Real-power moments -/

/-- A real power `x ^ q` is integrable under `gammaProductMeasure a b` (`0 < a`, `0 < b`)
if and only if `-min a b < q`. -/
@[simp]
theorem integrable_rpow_gammaProductMeasure_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (gammaProductMeasure a b) ↔ -min a b < q := by
  have hdom : 0 < a ∧ 0 < b := ⟨ha, hb⟩
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  have : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  rw [gammaProductMeasure_def, ite_eq_left hdom,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ q)
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) ↔ -min a b < q
  have hae : (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ q) =ᵐ[(gammaMeasure a 1).prod (gammaMeasure b 1)]
      fun p : ℝ × ℝ ↦ p.1 ^ q * p.2 ^ q := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with p hp
    exact Real.mul_rpow hp.1.le hp.2.le
  rw [integrable_congr hae]
  constructor
  · intro hint
    have h1 : ∀ᵐ x ∂gammaMeasure a 1, Integrable (fun y : ℝ ↦ x ^ q * y ^ q) (gammaMeasure b 1) :=
      (integrable_prod_iff hint.aestronglyMeasurable).mp hint |>.1
    have h2 : ∀ᵐ y ∂gammaMeasure b 1, Integrable (fun x : ℝ ↦ x ^ q * y ^ q) (gammaMeasure a 1) :=
      (integrable_prod_iff' hint.aestronglyMeasurable).mp hint |>.1
    obtain ⟨x, hxint, hx0⟩ := (h1.and (ae_pos_gammaMeasure a 1)).exists
    obtain ⟨y, hyint, hy0⟩ := (h2.and (ae_pos_gammaMeasure b 1)).exists
    have hxpow_ne : x ^ q ≠ 0 := (Real.rpow_pos_of_pos hx0 q).ne'
    have hypow_ne : y ^ q ≠ 0 := (Real.rpow_pos_of_pos hy0 q).ne'
    have hqy : Integrable (fun y : ℝ ↦ y ^ q) (gammaMeasure b 1) := by
      simpa only [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hxpow_ne)] using hxint
    have hqx : Integrable (fun x : ℝ ↦ x ^ q) (gammaMeasure a 1) := by
      simpa only [integrable_mul_const_iff (isUnit_iff_ne_zero.mpr hypow_ne)] using hyint
    have hqb : -b < q := (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hb one_pos q).mp hqy
    have hqa : -a < q := (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha one_pos q).mp hqx
    rcases min_cases a b with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
  · intro hq
    have hqa : -a < q := by linarith [min_le_left a b]
    have hqb : -b < q := by linarith [min_le_right a b]
    exact ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha one_pos q).mpr hqa).mul_prod
      ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff hb one_pos q).mpr hqb)

/-- The `q`-th real-power moment of `gammaProductMeasure a b` (`0 < a`, `0 < b`) for
`-min a b < q`. -/
theorem integral_rpow_gammaProductMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {q : ℝ}
    (hq : -min a b < q) :
    ∫ x : ℝ, x ^ q ∂gammaProductMeasure a b =
      Real.Gamma (a + q) * Real.Gamma (b + q) / (Real.Gamma a * Real.Gamma b) := by
  have hdom : 0 < a ∧ 0 < b := ⟨ha, hb⟩
  have hqa : -a < q := by linarith [min_le_left a b]
  have hqb : -b < q := by linarith [min_le_right a b]
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  have : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  rw [gammaProductMeasure_def, ite_eq_left hdom,
    integral_map (by fun_prop) (by fun_prop)]
  have hae : (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ q) =ᵐ[(gammaMeasure a 1).prod (gammaMeasure b 1)]
      fun p : ℝ × ℝ ↦ p.1 ^ q * p.2 ^ q := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with p hp
    exact Real.mul_rpow hp.1.le hp.2.le
  rw [integral_congr_ae hae]
  change ∫ p : ℝ × ℝ, p.1 ^ q * p.2 ^ q ∂((gammaMeasure a 1).prod (gammaMeasure b 1)) =
    Real.Gamma (a + q) * Real.Gamma (b + q) / (Real.Gamma a * Real.Gamma b)
  rw [integral_prod_mul (fun x : ℝ ↦ x ^ q) (fun y : ℝ ↦ y ^ q),
    TauCeti.Probability.integral_rpow_gammaMeasure ha one_pos hqa,
    TauCeti.Probability.integral_rpow_gammaMeasure hb one_pos hqb]
  simp only [Real.one_rpow]
  ring

end ProbabilityTheory
