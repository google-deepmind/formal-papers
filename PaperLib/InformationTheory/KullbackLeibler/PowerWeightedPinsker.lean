module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Weighted Csiszár–Kullback–Pinsker Inequality and Bolley–Villani Theorem

This module formalizes the weighted Csiszár–Kullback–Pinsker inequality and the **Bolley–Villani
weighted Pinsker–Wasserstein inequality**, bounding the `p`-Wasserstein distance
`TauCeti.wassersteinEDist (ENNReal.ofReal p)` in terms of relative entropy `InformationTheory.klDiv`
whenever the reference probability measure `ν` admits a finite exponential moment
`∫ x, exp (s * dist x₀ x ^ p) ∂ν < ∞` for some `x₀ : X` and `s > 0`. It also defines the `Lᵖ`
transportation–entropy inequality `HasPowerTransportEntropy` (`T_p(c)`), generalizing
`HasTransportEntropy` (`p = 1`) and `HasQuadraticTransportEntropy` (`p = 2`).

## Main declarations

* `InformationTheory.bolleyVillaniRate`, `InformationTheory.bolleyVillaniRate_def`,
  `InformationTheory.bolleyVillaniRate_apply`, `InformationTheory.bolleyVillaniRate_zero`,
  `InformationTheory.bolleyVillaniRate_nonneg`, `InformationTheory.bolleyVillaniRate_pos`,
  `InformationTheory.monotoneOn_bolleyVillaniRate`, `InformationTheory.bolleyVillaniRate_mono`:
  the Bolley–Villani entropy rate `t ↦ t ^ p⁻¹ + (t / 2) ^ (2 * p)⁻¹`.
* `InformationTheory.bolleyVillaniParamConst`, `InformationTheory.bolleyVillaniConst`,
  `InformationTheory.bolleyVillaniParamConst_nonneg`, `InformationTheory.bolleyVillaniConst_nonneg`,
  `InformationTheory.bolleyVillaniConst_le_paramConst`: the parametric and infimized Bolley–Villani
  transportation constants `C_{ν, p}`.
* `InformationTheory.HasExpMoment`, `InformationTheory.hasExpMoment_def`,
  `InformationTheory.hasExpMoment_iff`: existence of an exponential `p`-th-power moment under `ν`.
* `InformationTheory.HasPowerTransportEntropy`, `InformationTheory.hasPowerTransportEntropy_def`,
  `InformationTheory.hasPowerTransportEntropy_iff`,
  `InformationTheory.HasPowerTransportEntropy.wassersteinEDist_sq_le`,
  `InformationTheory.HasPowerTransportEntropy.toReal_wassersteinEDist_le_sqrt`,
  `InformationTheory.HasPowerTransportEntropy.mono`: Talagrand's `Lᵖ` transportation–entropy
  inequality `T_p(c)`.
* `InformationTheory.wassersteinEDist_rpow_le_lintegral_dist_rpow_mul_rnDeriv_sub_one`: the
  explicit coupling bound `W_p(μ, ν) ^ p ≤ 2 ^ (p - 1) * ∫ d(x₀, x)^p |dμ/dν - 1| dν`.
* `InformationTheory.integral_mul_abs_rnDeriv_sub_one_le_bolleyVillani`: the weighted
  Csiszár–Kullback–Pinsker inequality for nonnegative measurable weights with finite exponential
  moment.
* `InformationTheory.wassersteinEDist_ne_top_of_hasExpMoment`,
  `InformationTheory.wassersteinEDist_toReal_le_bolleyVillaniParamConst`,
  `InformationTheory.wassersteinEDist_toReal_le_bolleyVillaniConst`,
  `InformationTheory.wassersteinEDist_le_ofReal_bolleyVillaniConst`: the **Bolley–Villani
  weighted Pinsker–Wasserstein inequality** in parametric and infimized real and extended-real
  forms.
* `InformationTheory.hasExpMoment_dirac`, `InformationTheory.bolleyVillaniConst_dirac_eq_zero`,
  `InformationTheory.hasExpMoment_gaussianReal_one`,
  `InformationTheory.bolleyVillaniConst_gaussianReal_le`: concrete Dirac and univariate Gaussian
  witnesses.

## References

* Lukang Sun, Peter Richtárik, *A Note on the Convergence of Mirrored Stein Variational Gradient
  Descent under $(L_0,L_1)-$Smoothness Condition*, arXiv:2206.09709 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Bolley–Villani rate, constants, exponential moments, and `T_p(c)` -/

section Definitions

/-- The Bolley–Villani entropy rate `t ↦ t ^ p⁻¹ + (t / 2) ^ (2 * p)⁻¹`. -/
noncomputable def bolleyVillaniRate (p t : ℝ) : ℝ :=
  t ^ p⁻¹ + (t / 2) ^ (2 * p)⁻¹

/-- Definitional unfolding of `InformationTheory.bolleyVillaniRate`. -/
theorem bolleyVillaniRate_def (p t : ℝ) :
    bolleyVillaniRate p t = t ^ p⁻¹ + (t / 2) ^ (2 * p)⁻¹ := by rfl

theorem bolleyVillaniRate_apply (p t : ℝ) :
    bolleyVillaniRate p t = t ^ p⁻¹ + (t / 2) ^ (2 * p)⁻¹ := by rfl

/-- At `t = 0`, the Bolley–Villani rate vanishes for every positive exponent `p > 0`. -/
theorem bolleyVillaniRate_zero {p : ℝ} (hp : 0 < p) :
    bolleyVillaniRate p 0 = 0 := by
  have hp1 : p⁻¹ ≠ 0 := inv_ne_zero hp.ne'
  have hp2 : (2 * p)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hp.ne')
  rw [bolleyVillaniRate, zero_div, Real.zero_rpow hp1, Real.zero_rpow hp2, add_zero]

/-- The Bolley–Villani rate is nonnegative for all `t ≥ 0`. -/
theorem bolleyVillaniRate_nonneg (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ bolleyVillaniRate p t := by
  rw [bolleyVillaniRate]
  positivity

/-- The Bolley–Villani rate is strictly positive for all `t > 0`. -/
theorem bolleyVillaniRate_pos (p : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < bolleyVillaniRate p t := by
  rw [bolleyVillaniRate]
  positivity

/-- For `p > 0`, `t ↦ bolleyVillaniRate p t` is monotone on `[0, ∞)`. -/
theorem monotoneOn_bolleyVillaniRate {p : ℝ} (hp : 0 < p) :
    MonotoneOn (bolleyVillaniRate p) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁' : 0 ≤ t₁ := ht₁
  have h1 : 0 ≤ p⁻¹ := inv_nonneg.mpr hp.le
  have h2 : 0 ≤ (2 * p)⁻¹ := inv_nonneg.mpr (by positivity)
  rw [bolleyVillaniRate, bolleyVillaniRate]
  exact add_le_add (Real.rpow_le_rpow ht₁' hle h1)
    (Real.rpow_le_rpow (by linarith) (by linarith) h2)

/-- Pointwise monotonicity of `bolleyVillaniRate p` on nonnegative arguments for `p > 0`. -/
theorem bolleyVillaniRate_mono {p t₁ t₂ : ℝ} (hp : 0 < p) (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    bolleyVillaniRate p t₁ ≤ bolleyVillaniRate p t₂ :=
  monotoneOn_bolleyVillaniRate hp ht₁ (ht₁.trans hle) hle

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Parametric Bolley–Villani constant associated to exponent `p`, exponential rate `s`, basepoint
`x₀`, and reference measure `ν`. -/
noncomputable def bolleyVillaniParamConst (p s : ℝ) (x₀ : X) (ν : Measure X) : ℝ :=
  2 * (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) ^ p⁻¹

/-- Definitional unfolding of `InformationTheory.bolleyVillaniParamConst`. -/
theorem bolleyVillaniParamConst_def (p s : ℝ) (x₀ : X) (ν : Measure X) :
    bolleyVillaniParamConst p s x₀ ν =
      2 * (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) ^ p⁻¹ := by rfl

theorem bolleyVillaniParamConst_apply (p s : ℝ) (x₀ : X) (ν : Measure X) :
    bolleyVillaniParamConst p s x₀ ν =
      2 * (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) ^ p⁻¹ := by rfl

/-- The infimized Bolley–Villani transportation constant `C_{ν, p}`. -/
noncomputable def bolleyVillaniConst (p : ℝ) (ν : Measure X) : ℝ :=
  2 * sInf {c : ℝ | ∃ (x₀ : X) (s : ℝ), 0 < s ∧
    Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν ∧
    c = (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) ^ p⁻¹}

/-- Definitional unfolding of `InformationTheory.bolleyVillaniConst`. -/
theorem bolleyVillaniConst_def (p : ℝ) (ν : Measure X) :
    bolleyVillaniConst p ν = 2 * sInf {c : ℝ | ∃ (x₀ : X) (s : ℝ), 0 < s ∧
      Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν ∧
      c = (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) ^ p⁻¹} := by rfl

/-- A measure `ν` on a pseudometric measurable space `X` has a finite exponential `p`-th-power
moment if there exist `x₀ : X` and `s > 0` such that `x ↦ exp (s * dist x₀ x ^ p)` is
`ν`-integrable. -/
def HasExpMoment (p : ℝ) (ν : Measure X) : Prop :=
  ∃ (x₀ : X) (s : ℝ), 0 < s ∧ Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν

/-- Definitional unfolding of `InformationTheory.HasExpMoment`. -/
theorem hasExpMoment_def (p : ℝ) (ν : Measure X) :
    HasExpMoment p ν =
      (∃ (x₀ : X) (s : ℝ), 0 < s ∧ Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν) := by rfl

theorem hasExpMoment_iff {p : ℝ} {ν : Measure X} :
    HasExpMoment p ν ↔
      ∃ (x₀ : X) (s : ℝ), 0 < s ∧ Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν := by
  rfl

/-- For a probability measure `ν`, `s > 0`, and `x ↦ exp (s * dist x₀ x ^ p)` integrable, the
parametric Bolley–Villani constant is nonnegative. -/
theorem bolleyVillaniParamConst_nonneg {p s : ℝ} {x₀ : X} {ν : Measure X}
    [IsProbabilityMeasure ν] (hs : 0 < s)
    (hint : Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν) :
    0 ≤ bolleyVillaniParamConst p s x₀ ν := by
  have hge1 : 1 ≤ ∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
      _ ≤ ∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν :=
          integral_mono (integrable_const 1) hint fun x ↦
            Real.one_le_exp (mul_nonneg hs.le (Real.rpow_nonneg dist_nonneg p))
  have hlog : 0 ≤ Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν) := Real.log_nonneg hge1
  rw [bolleyVillaniParamConst]
  positivity

/-- The infimized Bolley–Villani constant `bolleyVillaniConst p ν` is always nonnegative for a
probability measure `ν`. -/
theorem bolleyVillaniConst_nonneg (p : ℝ) (ν : Measure X) [IsProbabilityMeasure ν] :
    0 ≤ bolleyVillaniConst p ν := by
  rw [bolleyVillaniConst]
  refine mul_nonneg zero_le_two (Real.sInf_nonneg ?_)
  rintro c ⟨x₀, s, hs, hint, rfl⟩
  have hge1 : 1 ≤ ∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
      _ ≤ ∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν :=
          integral_mono (integrable_const 1) hint fun x ↦
            Real.one_le_exp (mul_nonneg hs.le (Real.rpow_nonneg dist_nonneg p))
  have hlog : 0 ≤ Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν) := Real.log_nonneg hge1
  positivity

/-- The infimized Bolley–Villani constant is bounded above by every valid parametric constant. -/
theorem bolleyVillaniConst_le_paramConst {p s : ℝ} {x₀ : X} {ν : Measure X}
    [IsProbabilityMeasure ν] (hs : 0 < s)
    (hint : Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν) :
    bolleyVillaniConst p ν ≤ bolleyVillaniParamConst p s x₀ ν := by
  rw [bolleyVillaniConst, bolleyVillaniParamConst]
  refine mul_le_mul_of_nonneg_left (csInf_le ?_ ⟨x₀, s, hs, hint, rfl⟩) zero_le_two
  refine ⟨0, ?_⟩
  rintro c ⟨y₀, t, ht, hti, rfl⟩
  have hge1 : 1 ≤ ∫ x, Real.exp (t * dist y₀ x ^ p) ∂ν := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
      _ ≤ ∫ x, Real.exp (t * dist y₀ x ^ p) ∂ν :=
          integral_mono (integrable_const 1) hti fun x ↦
            Real.one_le_exp (mul_nonneg ht.le (Real.rpow_nonneg dist_nonneg p))
  have hlog : 0 ≤ Real.log (∫ x, Real.exp (t * dist y₀ x ^ p) ∂ν) := Real.log_nonneg hge1
  positivity

/-- A measure `ν` on a pseudometric measurable space `X` satisfies the `Lᵖ` transportation–entropy
inequality `T_p(c)` (`c : ℝ≥0`) if for every probability measure `μ` on `X` with `klDiv μ ν ≠ ∞`,
`TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ 2 ≤ 2 * c * klDiv μ ν`. -/
def HasPowerTransportEntropy (p : ℝ) (ν : Measure X) (c : ℝ≥0) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν

/-- Definitional unfolding of `InformationTheory.HasPowerTransportEntropy`. -/
theorem hasPowerTransportEntropy_def (p : ℝ) (ν : Measure X) (c : ℝ≥0) :
    HasPowerTransportEntropy p ν c =
      (∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν) := by
  rfl

theorem hasPowerTransportEntropy_iff {p : ℝ} {ν : Measure X} {c : ℝ≥0} :
    HasPowerTransportEntropy p ν c ↔
      ∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν := by
  rfl

/-- Applying `HasPowerTransportEntropy p ν c` to a probability measure `μ` with finite relative
entropy bounds `W_p(μ, ν) ^ 2` by `2 * c * klDiv μ ν`. -/
theorem HasPowerTransportEntropy.wassersteinEDist_sq_le {p : ℝ} {ν : Measure X} {c : ℝ≥0}
    (h : HasPowerTransportEntropy p ν c) (μ : Measure X) [IsProbabilityMeasure μ]
    (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν :=
  h μ inferInstance hkl

/-- Real square-root form of `HasPowerTransportEntropy`: `W_p(μ, ν) ≤ √(2 * c * D(μ ‖ ν))`. -/
theorem HasPowerTransportEntropy.toReal_wassersteinEDist_le_sqrt {p : ℝ} {ν : Measure X} {c : ℝ≥0}
    (h : HasPowerTransportEntropy p ν c) (μ : Measure X) [IsProbabilityMeasure μ]
    (hkl : klDiv μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      Real.sqrt (2 * (c : ℝ) * (klDiv μ ν).toReal) := by
  have hsq := h μ inferInstance hkl
  have hrhs_ne : 2 * (c : ℝ≥0∞) * klDiv μ ν ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hkl
  have hreal : ((TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal) ^ 2 ≤
      2 * (c : ℝ) * (klDiv μ ν).toReal := by
    have h1 := ENNReal.toReal_mono hrhs_ne hsq
    simpa [ENNReal.toReal_pow, ENNReal.toReal_mul] using h1
  exact Real.le_sqrt_of_sq_le hreal

/-- Monotonicity of `HasPowerTransportEntropy` in the constant `c`. -/
theorem HasPowerTransportEntropy.mono {p : ℝ} {ν : Measure X} {c₁ c₂ : ℝ≥0}
    (h : HasPowerTransportEntropy p ν c₁) (hc : c₁ ≤ c₂) :
    HasPowerTransportEntropy p ν c₂ := fun μ hμ hkl ↦
  (h μ hμ hkl).trans (by gcongr)

end Definitions

/-! ### Step A: Explicit coupling bound for `W_p^p` by weighted total variation -/

section CouplingBound

private lemma add_tsub_eq_max_pair (a : ℝ≥0∞) : min a 1 + (a - 1) = a := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private lemma min_add_one_sub_eq_one (a : ℝ≥0∞) : min a 1 + (1 - a) = 1 := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h, add_tsub_cancel_of_le h]
  · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]

private lemma tsub_add_tsub_eq_ofReal_abs {a : ℝ≥0∞} (ha : a ≠ ∞) :
    (a - 1) + (1 - a) = ENNReal.ofReal |a.toReal - 1| := by
  lift a to ℝ≥0 using ha
  simp only [ENNReal.coe_toReal]
  rcases le_total (a : ℝ) 1 with h | h
  · have h' : (a : ℝ≥0∞) ≤ 1 := by exact_mod_cast h
    rw [tsub_eq_zero_of_le h', zero_add, abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
      ENNReal.ofReal_sub _ a.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  · have h' : (1 : ℝ≥0∞) ≤ a := by exact_mod_cast h
    rw [tsub_eq_zero_of_le h', add_zero, abs_of_nonneg (sub_nonneg.mpr h),
      ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

/-- **Coupling bound for `W_p^p` by weighted total variation**: for probability measures `μ ≪ ν`
on a pseudometric measurable space with jointly measurable extended distance, `x₀ : X`, and
`1 ≤ p`,
`W_p(μ, ν) ^ p ≤ 2 ^ (p - 1) * ∫⁻ x, edist x₀ x ^ p * ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν`. -/
theorem wassersteinEDist_rpow_le_lintegral_dist_rpow_mul_rnDeriv_sub_one
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    (x₀ : X) {p : ℝ} (hp : 1 ≤ p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
      ENNReal.ofReal (2 ^ (p - 1)) *
        ∫⁻ x, edist x₀ x ^ p * ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_netop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  set g : X → ℝ≥0∞ := μ.rnDeriv ν
  have hg : Measurable g := Measure.measurable_rnDeriv μ ν
  have hmin_m : Measurable (fun x ↦ min (g x) 1) := hg.min measurable_const
  have hpos_m : Measurable (fun x ↦ g x - 1) := hg.sub measurable_const
  have hneg_m : Measurable (fun x ↦ 1 - g x) := measurable_const.sub hg
  let η : Measure X := ν.withDensity (fun x ↦ min (g x) 1)
  let μp : Measure X := ν.withDensity (fun x ↦ g x - 1)
  let νp : Measure X := ν.withDensity (fun x ↦ 1 - g x)
  have hη_add_μp : η + μp = μ := by
    rw [← withDensity_add_left hmin_m]
    have hfn : ((fun x ↦ min (g x) 1) + fun x ↦ g x - 1) = g :=
      funext fun x ↦ add_tsub_eq_max_pair (g x)
    rw [hfn]
    exact Measure.withDensity_rnDeriv_eq μ ν hμν
  have hη_add_νp : η + νp = ν := by
    rw [← withDensity_add_left hmin_m]
    have hfn : ((fun x ↦ min (g x) 1) + fun x ↦ 1 - g x) = 1 :=
      funext fun x ↦ min_add_one_sub_eq_one (g x)
    rw [hfn]
    exact withDensity_one
  have hη_le_ν : η ≤ ν := hη_add_νp ▸ Measure.le_add_right le_rfl
  have hμp_le_μ : μp ≤ μ := hη_add_μp ▸ Measure.le_add_left le_rfl
  have hνp_le_ν : νp ≤ ν := hη_add_νp ▸ Measure.le_add_left le_rfl
  have : IsFiniteMeasure η := isFiniteMeasure_of_le ν hη_le_ν
  have : IsFiniteMeasure μp := isFiniteMeasure_of_le μ hμp_le_μ
  have : IsFiniteMeasure νp := isFiniteMeasure_of_le ν hνp_le_ν
  set α : ℝ≥0∞ := μp univ
  have hα_eq : νp univ = α := by
    have h1 : η univ + α = 1 := by
      simpa only [_root_.add_apply, measure_univ] using
        congrArg (fun m : Measure X ↦ m univ) hη_add_μp
    have h2 : η univ + νp univ = 1 := by
      simpa only [_root_.add_apply, measure_univ] using
        congrArg (fun m : Measure X ↦ m univ) hη_add_νp
    exact (ENNReal.add_right_inj (measure_ne_top η univ)).mp (h2.trans h1.symm)
  by_cases hα0 : α = 0
  · have hμp0 : μp = 0 := Measure.measure_univ_eq_zero.mp hα0
    have hνp0 : νp = 0 := Measure.measure_univ_eq_zero.mp (hα_eq.trans hα0)
    have hμeqν : μ = ν := by
      calc μ = η + μp := hη_add_μp.symm
        _ = η := by rw [hμp0, add_zero]
        _ = η + νp := by rw [hνp0, add_zero]
        _ = ν := hη_add_νp
    rw [hμeqν, TauCeti.wassersteinEDist_self_of_measurable_edist hd (ENNReal.ofReal p) ν,
      ENNReal.zero_rpow_of_pos hp_pos]
    exact zero_le
  · have hα_top : α ≠ ∞ := measure_ne_top μp univ
    have hdiag_m : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
    let plan : Measure (X × X) := η.map (fun x ↦ (x, x)) + α⁻¹ • (μp.prod νp)
    have hplan : TauCeti.IsCoupling plan μ ν := by
      refine ⟨?_, ?_⟩
      · ext s hs
        rw [Measure.fst_add, _root_.add_apply,
          Measure.fst_map_prodMk (X := fun x : X ↦ x) (Y := fun x : X ↦ x)
            measurable_id measurable_id,
          Measure.map_id', Measure.fst, Measure.map_smul, _root_.smul_apply, smul_eq_mul,
          Measure.map_apply measurable_fst hs, ← Set.prod_univ, Measure.prod_prod, hα_eq,
          mul_comm (μp s), ← mul_assoc, ENNReal.inv_mul_cancel hα0 hα_top, one_mul,
          ← _root_.add_apply, hη_add_μp]
        exact measurable_fst.aemeasurable
      · ext s hs
        rw [Measure.snd_add, _root_.add_apply,
          Measure.snd_map_prodMk (X := fun x : X ↦ x) (Y := fun x : X ↦ x)
            measurable_id measurable_id,
          Measure.map_id', Measure.snd, Measure.map_smul, _root_.smul_apply, smul_eq_mul,
          Measure.map_apply measurable_snd hs, ← Set.univ_prod, Measure.prod_prod,
          ← mul_assoc, ENNReal.inv_mul_cancel hα0 hα_top, one_mul,
          ← _root_.add_apply, hη_add_νp]
        exact measurable_snd.aemeasurable
    have hcost := TauCeti.wassersteinEDist_rpow_le_lintegral hd hp_ne0 hp_netop hplan
    rw [ENNReal.toReal_ofReal hp_pos.le] at hcost
    refine hcost.trans ?_
    have hcost_m : Measurable fun z : X × X ↦ edist z.1 z.2 ^ p := hd.pow_const p
    have hsec_m : Measurable fun x : X ↦ edist x₀ x :=
      hd.comp (measurable_const.prodMk measurable_id)
    have hsec_pow_m : Measurable fun x : X ↦ edist x₀ x ^ p := hsec_m.pow_const p
    rw [lintegral_add_measure, lintegral_map hcost_m hdiag_m, lintegral_smul_measure]
    have hdiag0 : ∫⁻ x, edist x x ^ p ∂η = 0 := by
      simp [ENNReal.zero_rpow_of_pos hp_pos]
    rw [hdiag0, zero_add]
    have hsplit : ∀ z : X × X,
        edist z.1 z.2 ^ p ≤ (2 : ℝ≥0∞) ^ (p - 1) * (edist x₀ z.1 ^ p + edist x₀ z.2 ^ p) := by
      intro z
      calc edist z.1 z.2 ^ p
          ≤ (edist x₀ z.1 + edist x₀ z.2) ^ p :=
            ENNReal.rpow_le_rpow (edist_triangle_left z.1 z.2 x₀) hp_pos.le
        _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * (edist x₀ z.1 ^ p + edist x₀ z.2 ^ p) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    have hsum_m : Measurable fun z : X × X ↦ edist x₀ z.1 ^ p + edist x₀ z.2 ^ p :=
      (hsec_pow_m.comp measurable_fst).add (hsec_pow_m.comp measurable_snd)
    have hprod_le :
        ∫⁻ z, edist z.1 z.2 ^ p ∂(μp.prod νp) ≤
          (2 : ℝ≥0∞) ^ (p - 1) *
            (α * ∫⁻ x, edist x₀ x ^ p ∂μp + α * ∫⁻ y, edist x₀ y ^ p ∂νp) := by
      calc ∫⁻ z, edist z.1 z.2 ^ p ∂(μp.prod νp)
          ≤ ∫⁻ z, (2 : ℝ≥0∞) ^ (p - 1) * (edist x₀ z.1 ^ p + edist x₀ z.2 ^ p) ∂(μp.prod νp) :=
            lintegral_mono hsplit
        _ = (2 : ℝ≥0∞) ^ (p - 1) *
            ∫⁻ z, (edist x₀ z.1 ^ p + edist x₀ z.2 ^ p) ∂(μp.prod νp) :=
            lintegral_const_mul _ hsum_m
        _ = (2 : ℝ≥0∞) ^ (p - 1) *
            (∫⁻ x, ∫⁻ y, (edist x₀ x ^ p + edist x₀ y ^ p) ∂νp ∂μp) := by
            rw [lintegral_prod _ hsum_m.aemeasurable]
        _ = (2 : ℝ≥0∞) ^ (p - 1) *
            (α * ∫⁻ x, edist x₀ x ^ p ∂μp + α * ∫⁻ y, edist x₀ y ^ p ∂νp) := by
            congr 1
            have hinner (x : X) :
                ∫⁻ y, (edist x₀ x ^ p + edist x₀ y ^ p) ∂νp =
                  edist x₀ x ^ p * α + ∫⁻ y, edist x₀ y ^ p ∂νp := by
              rw [lintegral_add_right _ hsec_pow_m, lintegral_const, hα_eq]
            simp_rw [hinner]
            rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ hsec_pow_m,
              lintegral_const, mul_comm _ α, mul_comm (∫⁻ y, edist x₀ y ^ p ∂νp) α]
    have h2eq : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) := by
      rw [← ENNReal.ofReal_rpow_of_pos (zero_lt_two : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    calc α⁻¹ * ∫⁻ z, edist z.1 z.2 ^ p ∂(μp.prod νp)
        ≤ α⁻¹ * ((2 : ℝ≥0∞) ^ (p - 1) *
            (α * ∫⁻ x, edist x₀ x ^ p ∂μp + α * ∫⁻ y, edist x₀ y ^ p ∂νp)) :=
          mul_le_mul_right hprod_le _
      _ = (2 : ℝ≥0∞) ^ (p - 1) *
            ((α⁻¹ * α) * (∫⁻ x, edist x₀ x ^ p ∂μp + ∫⁻ y, edist x₀ y ^ p ∂νp)) := by
          rw [← mul_add]; ring
      _ = ENNReal.ofReal (2 ^ (p - 1)) *
            (∫⁻ x, edist x₀ x ^ p ∂μp + ∫⁻ y, edist x₀ y ^ p ∂νp) := by
          rw [ENNReal.inv_mul_cancel hα0 hα_top, one_mul, h2eq]
      _ = ENNReal.ofReal (2 ^ (p - 1)) *
            ∫⁻ x, edist x₀ x ^ p * ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
          congr 1
          rw [lintegral_withDensity_eq_lintegral_mul _ hpos_m hsec_pow_m,
            lintegral_withDensity_eq_lintegral_mul _ hneg_m hsec_pow_m,
            ← lintegral_add_left (hpos_m.mul hsec_pow_m)]
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
          dsimp only [Pi.mul_apply]
          rw [← add_mul, mul_comm, tsub_add_tsub_eq_ofReal_abs hx.ne]

end CouplingBound

/-! ### Step B: Elementary Fenchel–Young and weighted Csiszár–Kullback–Pinsker inequality -/

section WeightedPinsker

private lemma exp_sub_one_sub_le_sq_mul {lam w : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hw : 0 ≤ w) :
    Real.exp (lam * w) - 1 - lam * w ≤ lam ^ 2 * (Real.exp w - 1 - w) := by
  let f : ℝ → ℝ := fun t ↦ lam ^ 2 * (Real.exp t - 1 - t) - (Real.exp (lam * t) - 1 - lam * t)
  have hf' (t : ℝ) :
      HasDerivAt f (lam ^ 2 * (Real.exp t - 1) - lam * (Real.exp (lam * t) - 1)) t := by
    have h1 : HasDerivAt (fun t ↦ Real.exp t - 1 - t) (Real.exp t - 1) t :=
      ((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun t ↦ Real.exp (lam * t) - 1 - lam * t)
        (Real.exp (lam * t) * lam - lam) t := by
      have hm : HasDerivAt (fun t ↦ lam * t) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      exact (hm.exp.sub_const 1).fun_sub hm
    have h3 := (h1.const_mul (lam ^ 2)).fun_sub h2
    convert h3 using 1; ring
  have hderiv_nonneg (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ lam ^ 2 * (Real.exp t - 1) - lam * (Real.exp (lam * t) - 1) := by
    have h1 : Real.exp (lam * t) - 1 ≤ lam * (Real.exp t - 1) := by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
        (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hlam0
    nlinarith
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf' t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hf' t).deriv]
        exact hderiv_nonneg t (le_of_lt (by simpa [interior_Ici] using ht)))
  have h0 : f 0 ≤ f w := hmono (Set.self_mem_Ici) hw hw
  simp only [f, mul_zero, Real.exp_zero, sub_self, mul_zero] at h0
  linarith

private lemma exp_neg_sub_one_add_le_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) - 1 + y ≤ y ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
  have hf' (t : ℝ) : HasDerivAt f (t + Real.exp (-t) - 1) t := by
    have h1 : HasDerivAt (fun t ↦ t ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      simpa [mul_comm] using h
    have h2 : HasDerivAt (fun t ↦ Real.exp (-t) - 1 + t) (-Real.exp (-t) + 1) t := by
      have hm : HasDerivAt (fun t ↦ -t) (-1) t := (hasDerivAt_id t).neg
      have h : HasDerivAt (fun t ↦ Real.exp (-t) - 1 + t) (Real.exp (-t) * -1 + 1) t :=
        (hm.exp.sub_const 1).fun_add (hasDerivAt_id t)
      convert h using 1; ring
    convert h1.fun_sub h2 using 1; ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf' t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by
        rw [(hf' t).deriv]
        linarith [Real.add_one_le_exp (-t)])
  have h0 : f 0 ≤ f y := hmono (Set.self_mem_Ici) hy hy
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, sub_self, add_zero] at h0
  linarith

private lemma half_sq_le_exp_sub_one_sub {w : ℝ} (hw : 0 ≤ w) :
    w ^ 2 / 2 ≤ Real.exp w - 1 - w := by
  have h := Real.sum_le_exp_of_nonneg hw 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma mul_abs_sub_one_le_klFun_add_exp_sub_one {u w lam : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    w * |u - 1| ≤ lam⁻¹ * klFun u + lam * (Real.exp w - 1) := by
  have hexp_ge : w ≤ Real.exp w - 1 := by linarith [Real.add_one_le_exp w]
  rcases le_total 1 u with h1 | h1
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun hu (lam * w)
    have hrem := exp_sub_one_sub_le_sq_mul hlam0.le hlam1 hw
    have h1' : lam * (w * (u - 1)) ≤ klFun u + (Real.exp (lam * w) - 1 - lam * w) := by linarith
    have h2' : Real.exp (lam * w) - 1 - lam * w ≤ lam ^ 2 * (Real.exp w - 1) := by
      have : Real.exp w - 1 - w ≤ Real.exp w - 1 := by linarith
      exact hrem.trans (mul_le_mul_of_nonneg_left this (sq_nonneg lam))
    have h3' : lam * (w * (u - 1)) ≤ klFun u + lam ^ 2 * (Real.exp w - 1) := by linarith
    have h4' := mul_le_mul_of_nonneg_left h3' (inv_nonneg.mpr hlam0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul] at h4'
    have hrhs : lam⁻¹ * (klFun u + lam ^ 2 * (Real.exp w - 1)) =
        lam⁻¹ * klFun u + lam * (Real.exp w - 1) := by
      field_simp [hlam0.ne']
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun hu (-(lam * w))
    have hneg := exp_neg_sub_one_add_le_half_sq (mul_nonneg hlam0.le hw)
    have hsq := half_sq_le_exp_sub_one_sub hw
    have h2' : Real.exp (-(lam * w)) - 1 + lam * w ≤ lam ^ 2 * (Real.exp w - 1) := by
      calc Real.exp (-(lam * w)) - 1 + lam * w
          ≤ (lam * w) ^ 2 / 2 := hneg
        _ = lam ^ 2 * (w ^ 2 / 2) := by ring
        _ ≤ lam ^ 2 * (Real.exp w - 1 - w) := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
        _ ≤ lam ^ 2 * (Real.exp w - 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg lam)
    have h3' : lam * (w * (1 - u)) ≤ klFun u + lam ^ 2 * (Real.exp w - 1) := by linarith
    have h4' := mul_le_mul_of_nonneg_left h3' (inv_nonneg.mpr hlam0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul] at h4'
    have hrhs : lam⁻¹ * (klFun u + lam ^ 2 * (Real.exp w - 1)) =
        lam⁻¹ * klFun u + lam * (Real.exp w - 1) := by
      field_simp [hlam0.ne']
    linarith

/-- **Weighted Csiszár–Kullback–Pinsker inequality**: for a nonnegative measurable weight `φ` with
`Integrable (fun x ↦ exp (φ x)) ν` under a probability measure `ν`, and any probability measure `μ`
with finite `klDiv μ ν`,
`∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν ≤ 2 * (3 / 2 + log (∫ x, exp (φ x) ∂ν)) * (D + √(D/2))`
where `D = (klDiv μ ν).toReal`. -/
theorem integral_mul_abs_rnDeriv_sub_one_le_bolleyVillani
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφexp : Integrable (fun x ↦ Real.exp (φ x)) ν)
    (hkl : klDiv μ ν ≠ ∞) :
    Integrable (fun x ↦ φ x * |(μ.rnDeriv ν x).toReal - 1|) ν ∧
      ∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν ≤
        2 * (3 / 2 + Real.log (∫ x, Real.exp (φ x) ∂ν)) *
          ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hkl
  set f : X → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hfm : Measurable f := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf_int : Integrable f ν := by
    have hle : ∫⁻ x, ‖f x‖ₑ ∂ν < ∞ := by
      calc ∫⁻ x, ‖f x‖ₑ ∂ν
          = ∫⁻ x, ENNReal.ofReal (μ.rnDeriv ν x).toReal ∂ν := by
            refine lintegral_congr fun x ↦ ?_
            rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        _ ≤ ∫⁻ x, μ.rnDeriv ν x ∂ν := lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
        _ = μ univ := Measure.lintegral_rnDeriv hμν
        _ = 1 := measure_univ
        _ < ∞ := ENNReal.one_lt_top
    exact ⟨hfm.aestronglyMeasurable, hle⟩
  have hklFun_int : Integrable (fun x ↦ klFun (f x)) ν :=
    (integrable_klFun_rnDeriv_iff hμν).mpr hllr
  set Z : ℝ := ∫ x, Real.exp (φ x) ∂ν
  have hZ_ge1 : 1 ≤ Z := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
      _ ≤ ∫ x, Real.exp (φ x) ∂ν :=
          integral_mono (integrable_const 1) hφexp fun x ↦ Real.one_le_exp (hφ0 x)
  have hZ_pos : 0 < Z := zero_lt_one.trans_le hZ_ge1
  set c : ℝ := Real.log Z
  have hc0 : 0 ≤ c := Real.log_nonneg hZ_ge1
  set w : X → ℝ := fun x ↦ max (φ x - c) 0
  have hwm : Measurable w := (hφm.sub measurable_const).max measurable_const
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ le_max_right _ _
  have hφ_le : ∀ x, φ x ≤ c + w x := fun x ↦ by
    have : φ x - c ≤ w x := le_max_left _ _
    linarith
  have hexp_w_le : ∀ x, Real.exp (w x) - 1 ≤ Real.exp (φ x) / Z := by
    intro x
    rcases le_total (φ x - c) 0 with h | h
    · rw [show w x = 0 from max_eq_right h, Real.exp_zero, sub_self]
      positivity
    · rw [show w x = φ x - c from max_eq_left h, Real.exp_sub, Real.exp_log hZ_pos]
      linarith
  have hexp_w_int : Integrable (fun x ↦ Real.exp (w x) - 1) ν := by
    refine Integrable.mono' (hφexp.div_const Z)
      (hwm.exp.sub measurable_const).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (hw0 x)))]
    exact hexp_w_le x
  have hexp_w_integral_le : ∫ x, (Real.exp (w x) - 1) ∂ν ≤ 1 := by
    calc ∫ x, (Real.exp (w x) - 1) ∂ν
        ≤ ∫ x, Real.exp (φ x) / Z ∂ν := integral_mono hexp_w_int (hφexp.div_const Z) hexp_w_le
      _ = Z / Z := by rw [integral_div]
      _ = 1 := div_self hZ_pos.ne'
  have habs_int : Integrable (fun x ↦ |f x - 1|) ν := (hf_int.sub (integrable_const 1)).abs
  have hf_sub_abs_m : Measurable fun x ↦ |f x - 1| :=
    continuous_abs.measurable.comp (hfm.sub measurable_const)
  have hw_abs_int : Integrable (fun x ↦ w x * |f x - 1|) ν := by
    refine Integrable.mono' (hklFun_int.add hexp_w_int)
      (hwm.mul hf_sub_abs_m).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 x) (abs_nonneg _))]
    have hpt := mul_abs_sub_one_le_klFun_add_exp_sub_one (u := f x) ENNReal.toReal_nonneg
      (hw0 x) zero_lt_one le_rfl
    simpa only [inv_one, one_mul, Pi.add_apply] using hpt
  have hφ_abs_int : Integrable (fun x ↦ φ x * |f x - 1|) ν := by
    refine Integrable.mono' ((habs_int.const_mul c).add hw_abs_int)
      (hφm.mul hf_sub_abs_m).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0 x) (abs_nonneg _))]
    have hpt := mul_le_mul_of_nonneg_right (hφ_le x) (abs_nonneg (f x - 1))
    have hbound : φ x * |f x - 1| ≤ c * |f x - 1| + w x * |f x - 1| := by linarith
    simpa only [Pi.add_apply] using hbound
  refine ⟨hφ_abs_int, ?_⟩
  set D : ℝ := (klDiv μ ν).toReal
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hklFun_eq : ∫ x, klFun (f x) ∂ν = D := (toReal_klDiv_eq_integral_klFun hμν).symm
  have htv_eq : ∫ x, |f x - 1| ∂ν = (etvDist μ ν).toReal := by
    rw [etvDist_eq_lintegral_eNorm_rnDeriv_of_ac hμν]
    have hconv : (fun x ↦ ‖1 - f x‖ₑ) = fun x ↦ ENNReal.ofReal |f x - 1| := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm]
    rw [hconv, ← ofReal_integral_eq_lintegral_ofReal habs_int (.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have htv_le : ∫ x, |f x - 1| ∂ν ≤ Real.sqrt (2 * D) := by
    rw [htv_eq]
    have hp := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
    have h2D_ne : 2 * klDiv μ ν ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl
    have hsq : (etvDist μ ν).toReal ^ 2 ≤ 2 * D := by
      simpa [ENNReal.toReal_pow, ENNReal.toReal_mul] using ENNReal.toReal_mono h2D_ne hp
    exact Real.le_sqrt_of_sq_le hsq
  have hlam_bound (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
      ∫ x, φ x * |f x - 1| ∂ν ≤ c * Real.sqrt (2 * D) + lam⁻¹ * D + lam := by
    have hstep1 : ∫ x, φ x * |f x - 1| ∂ν ≤
        c * ∫ x, |f x - 1| ∂ν + ∫ x, w x * |f x - 1| ∂ν := by
      calc ∫ x, φ x * |f x - 1| ∂ν
          ≤ ∫ x, (c * |f x - 1| + w x * |f x - 1|) ∂ν :=
            integral_mono hφ_abs_int ((habs_int.const_mul c).add hw_abs_int) fun x ↦ by
              have := mul_le_mul_of_nonneg_right (hφ_le x) (abs_nonneg (f x - 1))
              linarith
        _ = c * ∫ x, |f x - 1| ∂ν + ∫ x, w x * |f x - 1| ∂ν := by
            rw [integral_add (habs_int.const_mul c) hw_abs_int, integral_const_mul]
    have hstep2 : ∫ x, w x * |f x - 1| ∂ν ≤ lam⁻¹ * D + lam := by
      calc ∫ x, w x * |f x - 1| ∂ν
          ≤ ∫ x, (lam⁻¹ * klFun (f x) + lam * (Real.exp (w x) - 1)) ∂ν :=
            integral_mono hw_abs_int
              ((hklFun_int.const_mul lam⁻¹).add (hexp_w_int.const_mul lam))
              fun x ↦ mul_abs_sub_one_le_klFun_add_exp_sub_one
                ENNReal.toReal_nonneg (hw0 x) hlam0 hlam1
        _ = lam⁻¹ * ∫ x, klFun (f x) ∂ν + lam * ∫ x, (Real.exp (w x) - 1) ∂ν := by
            rw [integral_add (hklFun_int.const_mul lam⁻¹) (hexp_w_int.const_mul lam),
              integral_const_mul, integral_const_mul]
        _ ≤ lam⁻¹ * D + lam * 1 := by
            rw [hklFun_eq]
            gcongr
        _ = lam⁻¹ * D + lam := by ring
    have hc_mul := mul_le_mul_of_nonneg_left htv_le hc0
    linarith
  have hsqrt_rel : Real.sqrt (2 * D) = 2 * Real.sqrt (D / 2) := by
    have h1 : 2 * D = 4 * (D / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  rcases hD0.eq_or_lt with hD_eq | hD_pos
  · have hkl0 : klDiv μ ν = 0 := by
      rw [← ENNReal.ofReal_toReal hkl, show (klDiv μ ν).toReal = 0 from hD_eq.symm,
        ENNReal.ofReal_zero]
    have hμeq : μ = ν := (klDiv_eq_zero_iff (μ := μ) (ν := ν)).mp hkl0
    have hae : ∀ᵐ x ∂ν, φ x * |f x - 1| = 0 := by
      have hrn : μ.rnDeriv ν =ᵐ[ν] 1 := by
        rw [hμeq]
        exact Measure.rnDeriv_self ν
      filter_upwards [hrn] with x hx
      simp [f, hx]
    rw [integral_congr_ae hae, integral_zero]
    positivity
  · rcases le_total D 1 with hD1 | hD1
    · have hlam0 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
      have hlam1 : Real.sqrt D ≤ 1 := Real.sqrt_le_one.mpr hD1
      have hb := hlam_bound (Real.sqrt D) hlam0 hlam1
      have hinvD : (Real.sqrt D)⁻¹ * D = Real.sqrt D := by
        calc (Real.sqrt D)⁻¹ * D
            = (Real.sqrt D)⁻¹ * (Real.sqrt D * Real.sqrt D) := by rw [Real.mul_self_sqrt hD_pos.le]
          _ = ((Real.sqrt D)⁻¹ * Real.sqrt D) * Real.sqrt D := by ring
          _ = Real.sqrt D := by rw [inv_mul_cancel₀ hlam0.ne', one_mul]
      have h2sqrt : 2 * Real.sqrt D ≤ 3 * Real.sqrt (D / 2) := by
        have hsq : (2 * Real.sqrt D) ^ 2 ≤ (3 * Real.sqrt (D / 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hD_pos.le, Real.sq_sqrt (by linarith)]
          linarith
        nlinarith [Real.sqrt_nonneg D, Real.sqrt_nonneg (D / 2)]
      rw [hinvD, hsqrt_rel] at hb
      have hD_nonneg : 0 ≤ 2 * (3 / 2 + c) * D := by positivity
      linarith
    · have hb := hlam_bound 1 zero_lt_one le_rfl
      rw [inv_one, one_mul, hsqrt_rel] at hb
      have h1 : D + 1 ≤ 3 * D := by linarith
      have h2 : 0 ≤ 2 * c * D := by positivity
      have h3 : 0 ≤ 3 * Real.sqrt (D / 2) := by positivity
      linarith

end WeightedPinsker

/-! ### Step C: Bolley–Villani weighted Pinsker–Wasserstein inequality -/

section BolleyVillani

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma rpow_inv_add_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p⁻¹ ≤ a ^ p⁻¹ + b ^ p⁻¹ :=
  Real.rpow_add_le_add_rpow ha hb (inv_nonneg.mpr (zero_le_one.trans hp)) (inv_le_one_of_one_le₀ hp)

private lemma wassersteinEDist_rpow_le_ofReal_bolleyVillaniParam
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p s : ℝ} {x₀ : X} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : 1 ≤ p) (hs : 0 < s)
    (hint : Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν)
    (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
      ENNReal.ofReal (2 ^ p *
        (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) *
        ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hμν, _⟩ := klDiv_ne_top_iff.mp hkl
  have hdist_m : Measurable fun x : X ↦ dist x₀ x := by
    have hsec : Measurable fun x : X ↦ edist x₀ x := hd.comp (measurable_const.prodMk measurable_id)
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hsec.ennreal_toReal
  set φ : X → ℝ := fun x ↦ s * dist x₀ x ^ p
  have hφm : Measurable φ := (hdist_m.pow_const p).const_mul s
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg hs.le (Real.rpow_nonneg dist_nonneg p)
  obtain ⟨hφ_abs_int, hφ_bound⟩ :=
    integral_mul_abs_rnDeriv_sub_one_le_bolleyVillani hφm hφ0 hint hkl
  have hdist_abs_int :
      Integrable (fun x ↦ dist x₀ x ^ p * |(μ.rnDeriv ν x).toReal - 1|) ν := by
    have h := hφ_abs_int.const_mul s⁻¹
    refine h.congr (.of_forall fun x ↦ ?_)
    simp only [φ, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hlint_eq :
      ∫⁻ x, edist x₀ x ^ p * ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν =
        ENNReal.ofReal (∫ x, dist x₀ x ^ p * |(μ.rnDeriv ν x).toReal - 1| ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdist_abs_int
      (.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg p) (abs_nonneg _))]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg p)]
  have hdiv_bound :
      ∫ x, dist x₀ x ^ p * |(μ.rnDeriv ν x).toReal - 1| ∂ν ≤
        s⁻¹ * (2 * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν)) *
          ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2))) := by
    have hmul : ∫ x, φ x * |(μ.rnDeriv ν x).toReal - 1| ∂ν =
        s * ∫ x, dist x₀ x ^ p * |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [φ, mul_assoc]
    rw [hmul] at hφ_bound
    have h := mul_le_mul_of_nonneg_left hφ_bound (inv_nonneg.mpr hs.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at h
  have hpow2 : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
    calc (2 : ℝ) ^ (p - 1) * 2 = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = 2 ^ ((p - 1) + 1) := (Real.rpow_add zero_lt_two _ _).symm
      _ = 2 ^ p := by ring_nf
  calc TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p
      ≤ ENNReal.ofReal (2 ^ (p - 1)) *
          ∫⁻ x, edist x₀ x ^ p * ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν :=
        wassersteinEDist_rpow_le_lintegral_dist_rpow_mul_rnDeriv_sub_one hd hμν x₀ hp
    _ = ENNReal.ofReal (2 ^ (p - 1)) *
          ENNReal.ofReal (∫ x, dist x₀ x ^ p * |(μ.rnDeriv ν x).toReal - 1| ∂ν) := by
        rw [hlint_eq]
    _ = ENNReal.ofReal (2 ^ (p - 1) *
          ∫ x, dist x₀ x ^ p * |(μ.rnDeriv ν x).toReal - 1| ∂ν) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    _ ≤ ENNReal.ofReal (2 ^ p *
          (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) *
          ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := mul_le_mul_of_nonneg_left hdiv_bound (Real.rpow_nonneg zero_le_two (p - 1))
        refine h.trans_eq ?_
        calc (2 : ℝ) ^ (p - 1) *
              (s⁻¹ * (2 * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν)) *
                ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2))))
            = ((2 : ℝ) ^ (p - 1) * 2) *
                (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) *
                ((klDiv μ ν).toReal + Real.sqrt ((klDiv μ ν).toReal / 2)) := by ring
          _ = _ := by rw [hpow2]

/-- If `ν` has a finite exponential `p`-th-power moment (`1 ≤ p`) and `klDiv μ ν ≠ ∞`, then
`TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞`. -/
theorem wassersteinEDist_ne_top_of_hasExpMoment
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : 1 ≤ p) (hexp : HasExpMoment p ν) (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ := by
  obtain ⟨x₀, s, hs, hint⟩ := hexp
  have hle := wassersteinEDist_rpow_le_ofReal_bolleyVillaniParam hd hp hs hint hkl
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hp)] at hle
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne rfl

/-- **Bolley–Villani weighted Pinsker–Wasserstein inequality (parametric real form)**: if `1 ≤ p`,
`s > 0`, `x ↦ exp (s * dist x₀ x ^ p)` is `ν`-integrable, and `klDiv μ ν ≠ ∞`, then
`(W_p(μ, ν)).toReal ≤ bolleyVillaniParamConst p s x₀ ν * bolleyVillaniRate p (klDiv μ ν).toReal`.
-/
theorem wassersteinEDist_toReal_le_bolleyVillaniParamConst
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p s : ℝ} {x₀ : X} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : 1 ≤ p) (hs : 0 < s)
    (hint : Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν)
    (hkl : klDiv μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      bolleyVillaniParamConst p s x₀ ν * bolleyVillaniRate p (klDiv μ ν).toReal := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpow := wassersteinEDist_rpow_le_ofReal_bolleyVillaniParam hd hp hs hint hkl
  have hne : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ :=
    wassersteinEDist_ne_top_of_hasExpMoment hd hp ⟨x₀, s, hs, hint⟩ hkl
  set D : ℝ := (klDiv μ ν).toReal
  set A : ℝ := s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))
  have hZ_ge1 : 1 ≤ ∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
      _ ≤ ∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν :=
          integral_mono (integrable_const 1) hint fun x ↦
            Real.one_le_exp (mul_nonneg hs.le (Real.rpow_nonneg dist_nonneg p))
  have hA0 : 0 ≤ A := by
    have hlog : 0 ≤ Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν) := Real.log_nonneg hZ_ge1
    positivity
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hreal_pow :
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p ≤
        2 ^ p * A * (D + Real.sqrt (D / 2)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg p) hreal_pow
    (inv_nonneg.mpr hp_pos.le)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hroot
  have hrhs_split :
      (2 ^ p * A * (D + Real.sqrt (D / 2))) ^ p⁻¹ =
        2 * A ^ p⁻¹ * (D + Real.sqrt (D / 2)) ^ p⁻¹ := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hA0, ← Real.rpow_mul zero_le_two,
      mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  have hsqrt_rpow : (Real.sqrt (D / 2)) ^ p⁻¹ = (D / 2) ^ (2 * p)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; field_simp
  have hsubadd : (D + Real.sqrt (D / 2)) ^ p⁻¹ ≤ bolleyVillaniRate p D := by
    calc (D + Real.sqrt (D / 2)) ^ p⁻¹
        ≤ D ^ p⁻¹ + (Real.sqrt (D / 2)) ^ p⁻¹ :=
          rpow_inv_add_le hD0 (Real.sqrt_nonneg _) hp
      _ = bolleyVillaniRate p D := by rw [hsqrt_rpow, bolleyVillaniRate]
  calc (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal
      ≤ (2 ^ p * A * (D + Real.sqrt (D / 2))) ^ p⁻¹ := hroot
    _ = 2 * A ^ p⁻¹ * (D + Real.sqrt (D / 2)) ^ p⁻¹ := hrhs_split
    _ ≤ 2 * A ^ p⁻¹ * bolleyVillaniRate p D :=
        mul_le_mul_of_nonneg_left hsubadd (by positivity)
    _ = bolleyVillaniParamConst p s x₀ ν * bolleyVillaniRate p D := rfl

/-- **Bolley–Villani weighted Pinsker–Wasserstein inequality (infimized real form)**: if `1 ≤ p`,
`ν` satisfies `HasExpMoment p ν`, and `klDiv μ ν ≠ ∞`, then
`(W_p(μ, ν)).toReal ≤ bolleyVillaniConst p ν * bolleyVillaniRate p (klDiv μ ν).toReal`. -/
theorem wassersteinEDist_toReal_le_bolleyVillaniConst
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : 1 ≤ p) (hexp : HasExpMoment p ν) (hkl : klDiv μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      bolleyVillaniConst p ν * bolleyVillaniRate p (klDiv μ ν).toReal := by
  set D : ℝ := (klDiv μ ν).toReal
  set R : ℝ := bolleyVillaniRate p D
  have hR0 : 0 ≤ R := bolleyVillaniRate_nonneg p ENNReal.toReal_nonneg
  rcases hR0.eq_or_lt with hR_eq | hR_pos
  · obtain ⟨x₀, s, hs, hint⟩ := hexp
    have hb := wassersteinEDist_toReal_le_bolleyVillaniParamConst hd hp hs hint hkl
    have hR0' : R = 0 := hR_eq.symm
    change (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      bolleyVillaniParamConst p s x₀ ν * R at hb
    rw [hR0', mul_zero] at hb ⊢
    exact hb
  · set S : Set ℝ := {c : ℝ | ∃ (x₀ : X) (s : ℝ), 0 < s ∧
      Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) ν ∧
      c = (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) ^ p⁻¹}
    have hS_ne : S.Nonempty := by
      obtain ⟨x₀, s, hs, hint⟩ := hexp
      exact ⟨_, x₀, s, hs, hint, rfl⟩
    have h2R_pos : 0 < 2 * R := by positivity
    have hgoal : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal / (2 * R) ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro c ⟨x₀, s, hs, hint, rfl⟩
      rw [div_le_iff₀ h2R_pos]
      have hb := wassersteinEDist_toReal_le_bolleyVillaniParamConst hd hp hs hint hkl
      rw [bolleyVillaniParamConst] at hb
      change (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
        2 * (s⁻¹ * (3 / 2 + Real.log (∫ x, Real.exp (s * dist x₀ x ^ p) ∂ν))) ^ p⁻¹ * R at hb
      linarith
    rw [div_le_iff₀ h2R_pos] at hgoal
    change (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      2 * sInf S * R
    linarith

/-- **Bolley–Villani weighted Pinsker–Wasserstein inequality (extended-real form)**: for any
probability measure `μ` with `klDiv μ ν ≠ ∞`, under `HasExpMoment p ν` (`1 ≤ p`),
`W_p(μ, ν) ≤ ENNReal.ofReal (bolleyVillaniConst p ν * bolleyVillaniRate p (klDiv μ ν).toReal)`. -/
theorem wassersteinEDist_le_ofReal_bolleyVillaniConst
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : 1 ≤ p) (hexp : HasExpMoment p ν) (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≤
      ENNReal.ofReal (bolleyVillaniConst p ν * bolleyVillaniRate p (klDiv μ ν).toReal) := by
  have hne := wassersteinEDist_ne_top_of_hasExpMoment hd hp hexp hkl
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (wassersteinEDist_toReal_le_bolleyVillaniConst hd hp hexp hkl)

end BolleyVillani

/-! ### Step D: Concrete Dirac and Gaussian witnesses -/

section Witnesses

/-- Every Dirac probability measure `Measure.dirac x₀` on a pseudometric measurable space with
measurable singletons has a finite exponential `p`-th-power moment for every `p : ℝ`. -/
theorem hasExpMoment_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : ℝ) (x₀ : X) :
    HasExpMoment p (Measure.dirac x₀) :=
  ⟨x₀, 1, zero_lt_one, integrable_dirac (by simp)⟩

/-- For every `p > 0`, the Bolley–Villani constant of a Dirac mass vanishes:
`bolleyVillaniConst p (Measure.dirac x₀) = 0`. -/
theorem bolleyVillaniConst_dirac_eq_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ} (hp : 0 < p) (x₀ : X) :
    bolleyVillaniConst p (Measure.dirac x₀) = 0 := by
  refine le_antisymm ?_ (bolleyVillaniConst_nonneg p (Measure.dirac x₀))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hs_pos : 0 < (3 / 2 : ℝ) * (2 / ε) ^ p := by positivity
  set s : ℝ := (3 / 2 : ℝ) * (2 / ε) ^ p
  have hint : Integrable (fun x ↦ Real.exp (s * dist x₀ x ^ p)) (Measure.dirac x₀) :=
    integrable_dirac (by simp)
  refine (bolleyVillaniConst_le_paramConst hs_pos hint).trans ?_
  rw [bolleyVillaniParamConst, integral_dirac, dist_self, Real.zero_rpow hp.ne', mul_zero,
    Real.exp_zero, Real.log_one, add_zero]
  have hcalc : s⁻¹ * (3 / 2 : ℝ) = (ε / 2) ^ p := by
    simp only [s]
    rw [mul_inv, mul_assoc, mul_comm ((2 / ε) ^ p)⁻¹, ← mul_assoc,
      inv_mul_cancel₀ (by norm_num : (3 / 2 : ℝ) ≠ 0), one_mul, ← Real.inv_rpow (by positivity),
      inv_div]
  rw [hcalc, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  linarith

private lemma integrable_exp_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ Real.exp (x - m)) (gaussianReal m v) := by
  have he := integrable_exp_mul_gaussianReal (μ := m) (v := v) 1
  refine (he.mul_const (Real.exp (-m))).congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [one_mul, ← Real.exp_add, sub_eq_add_neg]

private lemma integrable_exp_neg_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ Real.exp (-(x - m))) (gaussianReal m v) := by
  have he := integrable_exp_mul_gaussianReal (μ := m) (v := v) (-1)
  refine (he.mul_const (Real.exp m)).congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [neg_one_mul, ← Real.exp_add]
  congr 1; ring

private lemma integrable_exp_dist_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ Real.exp (1 * dist m x ^ (1 : ℝ))) (gaussianReal m v) := by
  have h1 := integrable_exp_sub_gaussianReal m v
  have h2 := integrable_exp_neg_sub_gaussianReal m v
  refine Integrable.mono' (h1.add h2)
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (1 * dist m x ^ (1 : ℝ))).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one, one_mul, Real.dist_eq,
    abs_sub_comm]
  change Real.exp |x - m| ≤ Real.exp (x - m) + Real.exp (-(x - m))
  rcases le_total 0 (x - m) with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(x - m))]
  · rw [abs_of_nonpos hx]; linarith [Real.exp_pos (x - m)]

/-- Every univariate Gaussian probability measure `gaussianReal m v` satisfies `HasExpMoment 1`. -/
theorem hasExpMoment_gaussianReal_one (m : ℝ) (v : ℝ≥0) :
    HasExpMoment 1 (gaussianReal m v) :=
  ⟨m, 1, zero_lt_one, integrable_exp_dist_gaussianReal m v⟩

/-- Explicit finite upper bound for the `p = 1` Bolley–Villani constant of a univariate Gaussian
measure `gaussianReal m v`: `bolleyVillaniConst 1 (gaussianReal m v) ≤ 3 + 2 * log 2 + v`. -/
theorem bolleyVillaniConst_gaussianReal_le (m : ℝ) (v : ℝ≥0) :
    bolleyVillaniConst 1 (gaussianReal m v) ≤ 3 + 2 * Real.log 2 + v := by
  have hint := integrable_exp_dist_gaussianReal m v
  have h1 := integrable_exp_sub_gaussianReal m v
  have h2 := integrable_exp_neg_sub_gaussianReal m v
  refine (bolleyVillaniConst_le_paramConst (p := 1) (s := 1) (x₀ := m) zero_lt_one hint).trans ?_
  rw [bolleyVillaniParamConst, inv_one, one_mul, Real.rpow_one]
  have hint_pos : ∫ x, Real.exp (x - m) ∂gaussianReal m v = Real.exp ((v : ℝ) / 2) := by
    have heq : (fun x ↦ Real.exp (x - m)) = fun x ↦ Real.exp (1 * x) * Real.exp (-m) := by
      ext x; rw [one_mul, ← Real.exp_add, sub_eq_add_neg]
    have hmgf : ∫ x, Real.exp (1 * x) ∂gaussianReal m v = Real.exp (m * 1 + v * 1 ^ 2 / 2) :=
      congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) 1
    rw [heq, integral_mul_const, hmgf, ← Real.exp_add]
    congr 1; ring
  have hint_neg : ∫ x, Real.exp (-(x - m)) ∂gaussianReal m v = Real.exp ((v : ℝ) / 2) := by
    have heq : (fun x ↦ Real.exp (-(x - m))) = fun x ↦ Real.exp ((-1) * x) * Real.exp m := by
      ext x; rw [neg_one_mul, ← Real.exp_add]; congr 1; ring
    have hmgf : ∫ x, Real.exp ((-1) * x) ∂gaussianReal m v =
        Real.exp (m * (-1) + v * (-1) ^ 2 / 2) :=
      congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) (-1)
    rw [heq, integral_mul_const, hmgf, ← Real.exp_add]
    congr 1; ring
  have hle : ∫ x, Real.exp (1 * dist m x ^ (1 : ℝ)) ∂gaussianReal m v ≤
      2 * Real.exp ((v : ℝ) / 2) := by
    calc ∫ x, Real.exp (1 * dist m x ^ (1 : ℝ)) ∂gaussianReal m v
        ≤ ∫ x, (Real.exp (x - m) + Real.exp (-(x - m))) ∂gaussianReal m v :=
          integral_mono hint (h1.add h2) fun x ↦ by
            rw [Real.rpow_one, one_mul, Real.dist_eq, abs_sub_comm]
            rcases le_total 0 (x - m) with hx | hx
            · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(x - m))]
            · rw [abs_of_nonpos hx]; linarith [Real.exp_pos (x - m)]
      _ = ∫ x, Real.exp (x - m) ∂gaussianReal m v +
            ∫ x, Real.exp (-(x - m)) ∂gaussianReal m v := integral_add h1 h2
      _ = 2 * Real.exp ((v : ℝ) / 2) := by rw [hint_pos, hint_neg]; ring
  have hlog : Real.log (∫ x, Real.exp (1 * dist m x ^ (1 : ℝ)) ∂gaussianReal m v) ≤
      Real.log 2 + (v : ℝ) / 2 := by
    have hpos : 0 < ∫ x, Real.exp (1 * dist m x ^ (1 : ℝ)) ∂gaussianReal m v :=
      integral_exp_pos hint
    calc Real.log (∫ x, Real.exp (1 * dist m x ^ (1 : ℝ)) ∂gaussianReal m v)
        ≤ Real.log (2 * Real.exp ((v : ℝ) / 2)) := Real.log_le_log hpos hle
      _ = Real.log 2 + (v : ℝ) / 2 := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  linarith

end Witnesses

end InformationTheory
