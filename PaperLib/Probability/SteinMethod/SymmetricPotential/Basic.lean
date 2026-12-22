module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Symmetric Potential Stein Operators, Continuous Mills Ratios, and Indicator Solutions

Foundational theory under standard Lean axioms for Stein's density method with symmetric smooth
potentials `V : ℝ → ℝ` on `ℝ`:

1. **Core definitions**: normalizing constant `symmetricPotentialNorm`, probability density
   `symmetricPotentialPDF`, cumulative distribution function `symmetricPotentialCDF`, Stein
   differential operator `symmetricPotentialSteinOp`, canonical Stein solution
   `symmetricPotentialSteinSol`, indicator Stein solution `symmetricPotentialIndSol`, continuous
   lower and upper Mills ratios `symmetricPotentialLowerMills` and `symmetricPotentialUpperMills`,
   Kolmogorov envelope `symmetricPotentialEnvelope`, and Kolmogorov factor
   `symmetricPotentialKolmogorovFactor`.
2. **General `C¹` even potential calculus**: positivity, normalization, symmetry, derivatives of
   `p_V`, `F_V`, `m`, `r`, and `m'` (on open `C²` sets and globally), and the complementary
   Mills-derivative identity `F_V(-x) * m'(x) + F_V(x) * m'(-x) = 1`.
3. **Indicator Stein solutions and `L^∞` derivative bounds**: identification of the indicator
   Stein solution, piecewise derivatives and Stein ODE off `{z}`, Kolmogorov envelope supremum,
   and Lebesgue essential supremum equivalence (`eLpNorm ... ⊤`) and unit upper bound.
4. **Standard Gaussian potential benchmark**: explicit evaluations of `Z_V`, `p_V(0)`, and the
   origin Kolmogorov envelope for `V(x) = x ^ 2 / 2`.

## Main declarations

- `ProbabilityTheory.symmetricPotentialNorm`, `ProbabilityTheory.symmetricPotentialPDF`,
  `ProbabilityTheory.symmetricPotentialCDF`, `ProbabilityTheory.symmetricPotentialSteinOp`,
  `ProbabilityTheory.symmetricPotentialSteinSol`, `ProbabilityTheory.symmetricPotentialIndSol`,
  `ProbabilityTheory.symmetricPotentialLowerMills`,
  `ProbabilityTheory.symmetricPotentialUpperMills`, `ProbabilityTheory.symmetricPotentialEnvelope`,
  `ProbabilityTheory.symmetricPotentialKolmogorovFactor`.
- `ProbabilityTheory.symmetricPotentialNorm_pos`, `ProbabilityTheory.symmetricPotentialPDF_pos`,
  `ProbabilityTheory.symmetricPotentialPDF_zero`, `ProbabilityTheory.symmetricPotentialPDF_even`,
  `ProbabilityTheory.integrable_symmetricPotentialPDF`,
  `ProbabilityTheory.integral_symmetricPotentialPDF_eq_one`,
  `ProbabilityTheory.hasDerivAt_symmetricPotentialPDF`,
  `ProbabilityTheory.symmetricPotentialCDF_eq_Iio`,
  `ProbabilityTheory.hasDerivAt_symmetricPotentialCDF`,
  `ProbabilityTheory.continuous_symmetricPotentialCDF`,
  `ProbabilityTheory.strictMono_symmetricPotentialCDF`,
  `ProbabilityTheory.symmetricPotentialCDF_neg`, `ProbabilityTheory.symmetricPotentialCDF_zero`,
  `ProbabilityTheory.symmetricPotentialCDF_pos`, `ProbabilityTheory.symmetricPotentialCDF_lt_one`,
  `ProbabilityTheory.tendsto_symmetricPotentialCDF_atTop`,
  `ProbabilityTheory.tendsto_symmetricPotentialCDF_atBot`,
  `ProbabilityTheory.symmetricPotentialUpperMills_eq`,
  `ProbabilityTheory.hasDerivAt_symmetricPotentialLowerMills`,
  `ProbabilityTheory.hasDerivAt_symmetricPotentialUpperMills`,
  `ProbabilityTheory.symmetricPotentialCDF_mul_deriv_lowerMills_add`,
  `ProbabilityTheory.hasDerivAt_deriv_symmetricPotentialLowerMills_of_contDiffOn`,
  `ProbabilityTheory.hasDerivAt_deriv_symmetricPotentialLowerMills`.
- `ProbabilityTheory.symmetricPotentialSteinSol_indicator_Iic_eq`,
  `ProbabilityTheory.continuous_symmetricPotentialIndSol`,
  `ProbabilityTheory.hasDerivAt_symmetricPotentialIndSol_of_lt`,
  `ProbabilityTheory.hasDerivAt_symmetricPotentialIndSol_of_gt`,
  `ProbabilityTheory.symmetricPotentialSteinOp_indSol_of_ne`,
  `ProbabilityTheory.iSup_abs_symmetricPotentialIndSol_eq_envelope`,
  `ProbabilityTheory.eLpNorm_deriv_symmetricPotentialIndSol_eq`,
  `ProbabilityTheory.eLpNorm_deriv_symmetricPotentialIndSol_le_one`,
  `ProbabilityTheory.eLpNorm_deriv_symmetricPotentialIndSol_ne_top`,
  `ProbabilityTheory.symmetricPotentialNorm_half_sq`,
  `ProbabilityTheory.symmetricPotentialPDF_half_sq_zero`,
  `ProbabilityTheory.symmetricPotentialEnvelope_half_sq_zero`.

## References

* Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth Rates and
  Symmetric Potential Distributions*, arXiv:2609.25380 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Core Definitions and Pointwise API -/

section Definitions

/-- Normalizing constant `Z_V = ∫ x, exp (-V x)` of a potential `V : ℝ → ℝ`. -/
@[expose] def symmetricPotentialNorm (V : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-V x)

/-- Definitional equation for `symmetricPotentialNorm`. -/
lemma symmetricPotentialNorm_def (V : ℝ → ℝ) :
    symmetricPotentialNorm V = ∫ x : ℝ, Real.exp (-V x) := rfl

/-- Probability density `p_V(x) = Z_V⁻¹ * exp (-V x)` associated with a potential `V : ℝ → ℝ`. -/
@[expose] def symmetricPotentialPDF (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (symmetricPotentialNorm V)⁻¹ * Real.exp (-V x)

/-- Definitional equation for `symmetricPotentialPDF`. -/
lemma symmetricPotentialPDF_def (V : ℝ → ℝ) :
    symmetricPotentialPDF V = fun x ↦ (symmetricPotentialNorm V)⁻¹ * Real.exp (-V x) := rfl

/-- Pointwise evaluation of `symmetricPotentialPDF V` at `x : ℝ`. -/
@[simp, grind =] theorem symmetricPotentialPDF_apply (V : ℝ → ℝ) (x : ℝ) :
    symmetricPotentialPDF V x = (symmetricPotentialNorm V)⁻¹ * Real.exp (-V x) := rfl

/-- Cumulative distribution function `F_V(x) = ∫ t in Iic x, p_V(t)` of a potential `V`. -/
@[expose] def symmetricPotentialCDF (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, symmetricPotentialPDF V t

/-- Definitional equation for `symmetricPotentialCDF`. -/
lemma symmetricPotentialCDF_def (V : ℝ → ℝ) :
    symmetricPotentialCDF V = fun x ↦ ∫ t in Set.Iic x, symmetricPotentialPDF V t := rfl

/-- Pointwise evaluation of `symmetricPotentialCDF V` at `x : ℝ`. -/
@[simp, grind =] theorem symmetricPotentialCDF_apply (V : ℝ → ℝ) (x : ℝ) :
    symmetricPotentialCDF V x = ∫ t in Set.Iic x, symmetricPotentialPDF V t := rfl

/-- Stein differential operator `T_V f x = f'(x) - V'(x) * f(x)` for a potential `V`. -/
@[expose] def symmetricPotentialSteinOp (V : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x - deriv V x * f x

/-- Definitional equation for `symmetricPotentialSteinOp`. -/
lemma symmetricPotentialSteinOp_def (V : ℝ → ℝ) (f : ℝ → ℝ) :
    symmetricPotentialSteinOp V f = fun x ↦ deriv f x - deriv V x * f x := rfl

/-- Pointwise evaluation of `symmetricPotentialSteinOp V f` at `x : ℝ`. -/
@[simp, grind =] theorem symmetricPotentialSteinOp_apply (V : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    symmetricPotentialSteinOp V f x = deriv f x - deriv V x * f x := rfl

/-- Canonical Stein solution `f_h(x) = p_V(x)⁻¹ * ∫ t in Iic x, (h(t) - E[h]) * p_V(t)`. -/
@[expose] def symmetricPotentialSteinSol (V : ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (symmetricPotentialPDF V x)⁻¹ *
    ∫ t in Set.Iic x, (h t - ∫ u, h u * symmetricPotentialPDF V u) * symmetricPotentialPDF V t

/-- Definitional equation for `symmetricPotentialSteinSol`. -/
lemma symmetricPotentialSteinSol_def (V : ℝ → ℝ) (h : ℝ → ℝ) :
    symmetricPotentialSteinSol V h = fun x ↦ (symmetricPotentialPDF V x)⁻¹ *
      ∫ t in Set.Iic x,
        (h t - ∫ u, h u * symmetricPotentialPDF V u) * symmetricPotentialPDF V t := rfl

/-- Pointwise evaluation of `symmetricPotentialSteinSol V h` at `x : ℝ`. -/
@[simp, grind =] theorem symmetricPotentialSteinSol_apply (V : ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) :
    symmetricPotentialSteinSol V h x = (symmetricPotentialPDF V x)⁻¹ *
      ∫ t in Set.Iic x,
        (h t - ∫ u, h u * symmetricPotentialPDF V u) * symmetricPotentialPDF V t := rfl

/-- Indicator Stein solution `f_z(x)` for the half-line indicator `1_{(-∞, z]}`. -/
@[expose] def symmetricPotentialIndSol (V : ℝ → ℝ) (z x : ℝ) : ℝ :=
  if x ≤ z then
    symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) / symmetricPotentialPDF V x
  else
    symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x

/-- Definitional equation for `symmetricPotentialIndSol`. -/
lemma symmetricPotentialIndSol_def (V : ℝ → ℝ) (z : ℝ) :
    symmetricPotentialIndSol V z = fun x ↦
      if x ≤ z then
        symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) / symmetricPotentialPDF V x
      else
        symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x :=
  rfl

/-- Pointwise evaluation of `symmetricPotentialIndSol V z` at `x : ℝ`. -/
@[simp, grind =] theorem symmetricPotentialIndSol_apply (V : ℝ → ℝ) (z x : ℝ) :
    symmetricPotentialIndSol V z x =
      if x ≤ z then
        symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) / symmetricPotentialPDF V x
      else
        symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x :=
  rfl

/-- Continuous lower Mills ratio `m(x) = F_V(x) / p_V(x)`. -/
@[expose] def symmetricPotentialLowerMills (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  symmetricPotentialCDF V x / symmetricPotentialPDF V x

/-- Definitional equation for `symmetricPotentialLowerMills`. -/
lemma symmetricPotentialLowerMills_def (V : ℝ → ℝ) :
    symmetricPotentialLowerMills V =
      fun x ↦ symmetricPotentialCDF V x / symmetricPotentialPDF V x := rfl

/-- Pointwise evaluation of `symmetricPotentialLowerMills V` at `x : ℝ`. -/
@[simp, grind =] theorem symmetricPotentialLowerMills_apply (V : ℝ → ℝ) (x : ℝ) :
    symmetricPotentialLowerMills V x =
      symmetricPotentialCDF V x / symmetricPotentialPDF V x := rfl

/-- Continuous upper Mills ratio `r(x) = m(-x)`, which equals `(1 - F_V(x)) / p_V(x)` when `V` is
even (see `symmetricPotentialUpperMills_eq`). -/
@[expose] def symmetricPotentialUpperMills (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  symmetricPotentialLowerMills V (-x)

/-- Definitional equation for `symmetricPotentialUpperMills`. -/
lemma symmetricPotentialUpperMills_def (V : ℝ → ℝ) :
    symmetricPotentialUpperMills V = fun x ↦ symmetricPotentialLowerMills V (-x) := rfl

/-- Pointwise evaluation of `symmetricPotentialUpperMills V` at `x : ℝ`. -/
@[simp, grind =] theorem symmetricPotentialUpperMills_apply (V : ℝ → ℝ) (x : ℝ) :
    symmetricPotentialUpperMills V x = symmetricPotentialLowerMills V (-x) := rfl

/-- Kolmogorov envelope `F_V(z) * (1 - F_V(z)) / p_V(z)` at threshold `z : ℝ`. -/
@[expose] def symmetricPotentialEnvelope (V : ℝ → ℝ) (z : ℝ) : ℝ :=
  symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V z) / symmetricPotentialPDF V z

/-- Definitional equation for `symmetricPotentialEnvelope`. -/
lemma symmetricPotentialEnvelope_def (V : ℝ → ℝ) :
    symmetricPotentialEnvelope V = fun z ↦
      symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V z) / symmetricPotentialPDF V z :=
  rfl

/-- Pointwise evaluation of `symmetricPotentialEnvelope V` at `z : ℝ`. -/
@[simp, grind =] theorem symmetricPotentialEnvelope_apply (V : ℝ → ℝ) (z : ℝ) :
    symmetricPotentialEnvelope V z =
      symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V z) / symmetricPotentialPDF V z :=
  rfl

/-- Kolmogorov factor `C_K(V) = sup_z (F_V(z) * (1 - F_V(z)) / p_V(z))`. -/
@[expose] def symmetricPotentialKolmogorovFactor (V : ℝ → ℝ) : ℝ :=
  sSup (Set.range (symmetricPotentialEnvelope V))

/-- Definitional equation for `symmetricPotentialKolmogorovFactor`. -/
lemma symmetricPotentialKolmogorovFactor_def (V : ℝ → ℝ) :
    symmetricPotentialKolmogorovFactor V = sSup (Set.range (symmetricPotentialEnvelope V)) := rfl

end Definitions

/-! ### 2. General `C¹` Even Potential and Mills-Ratio Calculus -/

section PotentialCalculus

/-- The normalizing constant `Z_V = ∫ x, exp (-V x)` is strictly positive. -/
theorem symmetricPotentialNorm_pos {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    0 < symmetricPotentialNorm V := by
  rw [symmetricPotentialNorm_def,
    integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos (-V x)).le) hInt]
  have hsupp : Function.support (fun x : ℝ ↦ Real.exp (-V x)) = Set.univ :=
    Function.support_eq_univ fun x ↦ (Real.exp_pos (-V x)).ne'
  simp [hsupp]

/-- The potential density `p_V(x)` is strictly positive everywhere on `ℝ`. -/
theorem symmetricPotentialPDF_pos {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    0 < symmetricPotentialPDF V x := by
  rw [symmetricPotentialPDF_apply]
  exact mul_pos (inv_pos.mpr (symmetricPotentialNorm_pos hInt)) (Real.exp_pos (-V x))

/-- When `V 0 = 0`, the potential density at `0` equals `Z_V⁻¹`. -/
theorem symmetricPotentialPDF_zero {V : ℝ → ℝ} (hZero : V 0 = 0) :
    symmetricPotentialPDF V 0 = (symmetricPotentialNorm V)⁻¹ := by
  simp [symmetricPotentialPDF_apply, hZero]

/-- When `V` is even, `p_V` is even. -/
theorem symmetricPotentialPDF_even {V : ℝ → ℝ} (hEven : Function.Even V) :
    Function.Even (symmetricPotentialPDF V) := by
  intro x
  simp [symmetricPotentialPDF_apply, hEven x]

/-- The potential density `p_V` is Lebesgue integrable on `ℝ`. -/
theorem integrable_symmetricPotentialPDF {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    Integrable (symmetricPotentialPDF V) volume := by
  simpa [symmetricPotentialPDF_def] using hInt.const_mul (symmetricPotentialNorm V)⁻¹

/-- The potential density `p_V` integrates to `1` over `ℝ`. -/
theorem integral_symmetricPotentialPDF_eq_one {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    ∫ x : ℝ, symmetricPotentialPDF V x = 1 := by
  simp_rw [symmetricPotentialPDF_apply]
  rw [integral_const_mul, ← symmetricPotentialNorm_def,
    inv_mul_cancel₀ (symmetricPotentialNorm_pos hInt).ne']

/-- For `C¹` potentials `V`, `p_V` has derivative `-V'(x) * p_V(x)` at every `x : ℝ`. -/
theorem hasDerivAt_symmetricPotentialPDF {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V) (x : ℝ) :
    HasDerivAt (symmetricPotentialPDF V) (-deriv V x * symmetricPotentialPDF V x) x := by
  have hdV : HasDerivAt V (deriv V x) x := (hC1.differentiable one_ne_zero x).hasDerivAt
  have hd := hdV.neg.exp.const_mul (symmetricPotentialNorm V)⁻¹
  refine hd.congr_deriv ?_
  simp only [symmetricPotentialPDF_apply, Pi.neg_apply]
  ring

/-- The cumulative distribution function `F_V(x)` equals `∫ t in Iio x, p_V(t)`. -/
theorem symmetricPotentialCDF_eq_Iio (V : ℝ → ℝ) (x : ℝ) :
    symmetricPotentialCDF V x = ∫ t in Set.Iio x, symmetricPotentialPDF V t := by
  rw [symmetricPotentialCDF_apply, integral_Iic_eq_integral_Iio]

/-- For `C¹` integrable potentials `V`, `F_V` has derivative `p_V(x)` at every `x : ℝ`. -/
theorem hasDerivAt_symmetricPotentialCDF {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    HasDerivAt (symmetricPotentialCDF V) (symmetricPotentialPDF V x) x := by
  let p := symmetricPotentialPDF V
  have hp_int : Integrable p volume := integrable_symmetricPotentialPDF hInt
  have hp_cont : ContinuousAt p x :=
    ((Real.continuous_exp.comp hC1.continuous.neg).const_mul
      (symmetricPotentialNorm V)⁻¹).continuousAt
  have hca : ContinuousAt ((Set.Iic (x + 1)).indicator p) x :=
    hp_cont.congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds (lt_add_one x))
      fun w (hw : w < x + 1) ↦ indicator_of_mem (mem_Iic.mpr hw.le) p)
  have hd := (((integrable_indicator_iff measurableSet_Iic).mpr hp_int.integrableOn).integrableOn
    (s := Set.Ioi (x - 1))).hasDerivAt_integral_Ioi hca (sub_one_lt x)
  rw [indicator_of_mem (mem_Iic.mpr (lt_add_one x).le)] at hd
  refine ((hd.const_sub (∫ w in Set.Iic (x + 1), p w)).congr_of_eventuallyEq
    ?_).congr_deriv (neg_neg _)
  filter_upwards [Iio_mem_nhds (lt_add_one x)] with s (hs : s < x + 1)
  have h1 := setIntegral_sdiff measurableSet_Iic hp_int.integrableOn (Iic_subset_Iic.mpr hs.le)
  rw [show Set.Iic (x + 1) \ Set.Iic s = Set.Ioi s ∩ Set.Iic (x + 1) by
      ext w; simp only [Set.mem_sdiff, mem_Iic, not_le, mem_inter_iff, mem_Ioi]; tauto,
    ← setIntegral_indicator measurableSet_Iic] at h1
  simp only [symmetricPotentialCDF_apply]
  linarith

/-- The cumulative distribution function `F_V` is continuous on `ℝ`. -/
theorem continuous_symmetricPotentialCDF {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    Continuous (symmetricPotentialCDF V) :=
  (integrable_symmetricPotentialPDF hInt).continuous_integral_Iic

/-- For `C¹` integrable potentials `V`, `F_V` is strictly increasing on `ℝ`. -/
theorem strictMono_symmetricPotentialCDF {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    StrictMono (symmetricPotentialCDF V) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_symmetricPotentialCDF hC1 hInt x).deriv]
  exact symmetricPotentialPDF_pos hInt x

/-- Tail symmetry `F_V(-x) = 1 - F_V(x)` for even potentials. -/
theorem symmetricPotentialCDF_neg {V : ℝ → ℝ} (hEven : Function.Even V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    symmetricPotentialCDF V (-x) = 1 - symmetricPotentialCDF V x := by
  have hp_int : Integrable (symmetricPotentialPDF V) volume :=
    integrable_symmetricPotentialPDF hInt
  have hsplit := integral_add_compl (s := Set.Iic x) measurableSet_Iic hp_int
  rw [compl_Iic, integral_symmetricPotentialPDF_eq_one hInt, ← symmetricPotentialCDF_apply]
    at hsplit
  have hneg : ∫ t in Set.Ioi x, symmetricPotentialPDF V t = symmetricPotentialCDF V (-x) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self ((Set.Ioi x).indicator (symmetricPotentialPDF V)) volume]
    have hind : (fun t ↦ (Set.Ioi x).indicator (symmetricPotentialPDF V) (-t)) =
        (Set.Iio (-x)).indicator (symmetricPotentialPDF V) := by
      ext t
      by_cases ht : t < -x
      · have hnt : x < -t := lt_neg.mp ht
        rw [Set.indicator_of_mem hnt, Set.indicator_of_mem ht, symmetricPotentialPDF_even hEven t]
      · have hnt : ¬ x < -t := fun h ↦ ht (lt_neg.mpr h)
        rw [Set.indicator_of_notMem hnt, Set.indicator_of_notMem ht]
    rw [hind, integral_indicator measurableSet_Iio, ← symmetricPotentialCDF_eq_Iio]
  linarith

/-- Median identity `F_V(0) = 1 / 2` for even potentials. -/
theorem symmetricPotentialCDF_zero {V : ℝ → ℝ} (hEven : Function.Even V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    symmetricPotentialCDF V 0 = 1 / 2 := by
  have h0 := symmetricPotentialCDF_neg hEven hInt 0
  rw [neg_zero] at h0
  linarith

/-- Strict positivity `0 < F_V(x)` everywhere on `ℝ`. -/
theorem symmetricPotentialCDF_pos {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    0 < symmetricPotentialCDF V x := by
  rw [symmetricPotentialCDF_apply, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ (symmetricPotentialPDF_pos hInt t).le)
    (integrable_symmetricPotentialPDF hInt).integrableOn]
  have hsupp : Function.support (symmetricPotentialPDF V) = Set.univ :=
    Function.support_eq_univ fun t ↦ (symmetricPotentialPDF_pos hInt t).ne'
  simp [hsupp]

/-- Strict upper bound `F_V(x) < 1` everywhere on `ℝ`. -/
theorem symmetricPotentialCDF_lt_one {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    symmetricPotentialCDF V x < 1 := by
  have hp_int : Integrable (symmetricPotentialPDF V) volume :=
    integrable_symmetricPotentialPDF hInt
  have hsplit := integral_add_compl (s := Set.Iic x) measurableSet_Iic hp_int
  rw [compl_Iic, integral_symmetricPotentialPDF_eq_one hInt, ← symmetricPotentialCDF_apply]
    at hsplit
  have hpos : 0 < ∫ t in Set.Ioi x, symmetricPotentialPDF V t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ (symmetricPotentialPDF_pos hInt t).le) hp_int.integrableOn]
    have hsupp : Function.support (symmetricPotentialPDF V) = Set.univ :=
      Function.support_eq_univ fun t ↦ (symmetricPotentialPDF_pos hInt t).ne'
    simp [hsupp]
  linarith

/-- Upper limit `F_V(x) → 1` as `x → +∞`. -/
theorem tendsto_symmetricPotentialCDF_atTop {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    Tendsto (symmetricPotentialCDF V) atTop (𝓝 1) := by
  let p := symmetricPotentialPDF V
  have hp_int : Integrable p volume := integrable_symmetricPotentialPDF hInt
  have heq : symmetricPotentialCDF V = fun x ↦ ∫ t, (Set.Iic x).indicator p t := by
    ext x; rw [symmetricPotentialCDF_apply, integral_indicator measurableSet_Iic]
  rw [heq, ← integral_symmetricPotentialPDF_eq_one hInt]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖p t‖)
    (.of_forall fun x ↦ hp_int.aestronglyMeasurable.indicator measurableSet_Iic)
    (.of_forall fun x ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self _ _) hp_int.norm ?_
  filter_upwards with t
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun x hx ↦ ?_)
  exact (Set.indicator_of_mem hx p).symm

/-- Lower limit `F_V(x) → 0` as `x → -∞`. -/
theorem tendsto_symmetricPotentialCDF_atBot {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    Tendsto (symmetricPotentialCDF V) atBot (𝓝 0) := by
  let p := symmetricPotentialPDF V
  have hp_int : Integrable p volume := integrable_symmetricPotentialPDF hInt
  have heq : symmetricPotentialCDF V = fun x ↦ ∫ t, (Set.Iic x).indicator p t := by
    ext x; rw [symmetricPotentialCDF_apply, integral_indicator measurableSet_Iic]
  rw [heq, ← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖p t‖)
    (.of_forall fun x ↦ hp_int.aestronglyMeasurable.indicator measurableSet_Iic)
    (.of_forall fun x ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self _ _) hp_int.norm ?_
  filter_upwards with t
  refine tendsto_const_nhds.congr' ((eventually_lt_atBot t).mono fun x hx ↦ ?_)
  exact (Set.indicator_of_notMem (not_le.mpr hx) p).symm

/-- Tail-ratio representation `r(x) = (1 - F_V(x)) / p_V(x)` of the upper Mills ratio for even
potentials. -/
theorem symmetricPotentialUpperMills_eq {V : ℝ → ℝ} (hEven : Function.Even V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    symmetricPotentialUpperMills V x =
      (1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x := by
  rw [symmetricPotentialUpperMills_apply, symmetricPotentialLowerMills_apply,
    symmetricPotentialCDF_neg hEven hInt x, symmetricPotentialPDF_even hEven x]

private lemma deriv_even_odd {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V) (hEven : Function.Even V) :
    Function.Odd (deriv V) ∧ deriv V 0 = 0 := by
  have hodd : Function.Odd (deriv V) := by
    intro x
    have hd := (hC1.differentiable one_ne_zero (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    have hdV : HasDerivAt (fun y ↦ V (-y)) (deriv V x) x := by
      rw [show (fun y ↦ V (-y)) = V from funext hEven]
      exact (hC1.differentiable one_ne_zero x).hasDerivAt
    have heq := hd.unique hdV
    linarith
  have h0 : deriv V 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith
  exact ⟨hodd, h0⟩

/-- Differential equation `m'(x) = 1 + V'(x) * m(x)` for the lower Mills ratio. -/
theorem hasDerivAt_symmetricPotentialLowerMills {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    HasDerivAt (symmetricPotentialLowerMills V)
      (1 + deriv V x * symmetricPotentialLowerMills V x) x := by
  have hdF := hasDerivAt_symmetricPotentialCDF hC1 hInt x
  have hdp := hasDerivAt_symmetricPotentialPDF hC1 x
  have hp0 : symmetricPotentialPDF V x ≠ 0 := (symmetricPotentialPDF_pos hInt x).ne'
  refine (hdF.div hdp hp0).congr_deriv ?_
  simp only [symmetricPotentialLowerMills_apply]
  field_simp [hp0]
  ring

/-- Differential equation `r'(x) = V'(x) * r(x) - 1` for the upper Mills ratio. -/
theorem hasDerivAt_symmetricPotentialUpperMills {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    HasDerivAt (symmetricPotentialUpperMills V)
      (deriv V x * symmetricPotentialUpperMills V x - 1) x := by
  have hdm := (hasDerivAt_symmetricPotentialLowerMills hC1 hInt (-x)).comp x (hasDerivAt_neg x)
  refine hdm.congr_deriv ?_
  rw [(deriv_even_odd hC1 hEven).1 x, symmetricPotentialUpperMills_apply]
  ring

/-- Complementary Mills-derivative identity `F_V(-x) * m'(x) + F_V(x) * m'(-x) = 1`. -/
theorem symmetricPotentialCDF_mul_deriv_lowerMills_add {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    symmetricPotentialCDF V (-x) * deriv (symmetricPotentialLowerMills V) x +
      symmetricPotentialCDF V x * deriv (symmetricPotentialLowerMills V) (-x) = 1 := by
  have hm1 := (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).deriv
  have hm2 := (hasDerivAt_symmetricPotentialLowerMills hC1 hInt (-x)).deriv
  have hp0 : symmetricPotentialPDF V x ≠ 0 := (symmetricPotentialPDF_pos hInt x).ne'
  rw [hm1, hm2, (deriv_even_odd hC1 hEven).1 x, ← symmetricPotentialUpperMills_apply,
    symmetricPotentialLowerMills_apply, symmetricPotentialUpperMills_eq hEven hInt x,
    symmetricPotentialCDF_neg hEven hInt x]
  field_simp [hp0]
  ring

/-- Second derivative of the lower Mills ratio on any open set `U` where `V` is `C²`. -/
theorem hasDerivAt_deriv_symmetricPotentialLowerMills_of_contDiffOn {V : ℝ → ℝ}
    (hC1 : ContDiff ℝ 1 V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    {U : Set ℝ} (hU : IsOpen U) (hC2U : ContDiffOn ℝ 2 V U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (deriv (symmetricPotentialLowerMills V))
      ((deriv (deriv V) x + (deriv V x) ^ 2) * symmetricPotentialLowerMills V x + deriv V x) x := by
  have hdV' : HasDerivAt (deriv V) (deriv (deriv V) x) x :=
    (((ContDiffOn.deriv_of_isOpen hC2U hU (by norm_num)).differentiableOn one_ne_zero x
      hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hdm := hasDerivAt_symmetricPotentialLowerMills hC1 hInt x
  have hd := (hdV'.mul hdm).const_add 1
  have heq : deriv (symmetricPotentialLowerMills V) =
      fun y ↦ 1 + deriv V y * symmetricPotentialLowerMills V y :=
    funext fun y ↦ (hasDerivAt_symmetricPotentialLowerMills hC1 hInt y).deriv
  rw [heq]
  refine hd.congr_deriv ?_
  ring

/-- Global second derivative of the lower Mills ratio for a `C²` potential. -/
theorem hasDerivAt_deriv_symmetricPotentialLowerMills {V : ℝ → ℝ} (hC2 : ContDiff ℝ 2 V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (x : ℝ) :
    HasDerivAt (deriv (symmetricPotentialLowerMills V))
      ((deriv (deriv V) x + (deriv V x) ^ 2) * symmetricPotentialLowerMills V x + deriv V x) x :=
  hasDerivAt_deriv_symmetricPotentialLowerMills_of_contDiffOn
    (hC2.of_le (by norm_num)) hInt isOpen_univ hC2.contDiffOn (mem_univ x)

end PotentialCalculus

/-! ### 3. Indicator Stein Solutions and General `C¹` First-Order Sharpness -/

section IndicatorAndSharpness

/-- Identification of `symmetricPotentialSteinSol V (Set.indicator (Set.Iic z) 1)` with
`symmetricPotentialIndSol V z`. -/
theorem symmetricPotentialSteinSol_indicator_Iic_eq {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (z x : ℝ) :
    symmetricPotentialSteinSol V (Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ))) x =
      symmetricPotentialIndSol V z x := by
  let p := symmetricPotentialPDF V
  let h : ℝ → ℝ := Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ))
  have hp_int : Integrable p volume := integrable_symmetricPotentialPDF hInt
  have hmean : ∫ u, h u * p u = symmetricPotentialCDF V z := by
    have hind : (fun u ↦ h u * p u) = (Set.Iic z).indicator p := by
      ext u
      by_cases hu : u ≤ z <;> simp [h, hu]
    rw [hind, integral_indicator measurableSet_Iic, symmetricPotentialCDF_apply]
  rw [symmetricPotentialSteinSol_apply, hmean, symmetricPotentialIndSol_apply]
  by_cases hxz : x ≤ z
  · simp only [hxz, ↓reduceIte]
    have hcongr : Set.EqOn (fun t ↦ (h t - symmetricPotentialCDF V z) * p t)
        (fun t ↦ (1 - symmetricPotentialCDF V z) * p t) (Set.Iic x) := by
      intro t ht
      have htz : t ≤ z := le_trans ht hxz
      simp [h, htz]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      ← symmetricPotentialCDF_apply]
    ring
  · simp only [hxz, ↓reduceIte]
    have hzx : z < x := not_le.mp hxz
    have hint_cen : Integrable (fun t ↦ (h t - symmetricPotentialCDF V z) * p t) volume := by
      have hind : (fun t ↦ (h t - symmetricPotentialCDF V z) * p t) =
          fun t ↦ (Set.Iic z).indicator p t - symmetricPotentialCDF V z * p t := by
        ext t
        by_cases ht : t ≤ z <;> simp [h, ht, sub_mul]
      rw [hind]
      exact (hp_int.indicator measurableSet_Iic).sub (hp_int.const_mul _)
    have htot : ∫ t, (h t - symmetricPotentialCDF V z) * p t = 0 := by
      rw [show (fun t ↦ (h t - symmetricPotentialCDF V z) * p t) =
          fun t ↦ h t * p t - symmetricPotentialCDF V z * p t by ext t; ring]
      have hhp : Integrable (fun t ↦ h t * p t) volume := by
        refine (hp_int.indicator (measurableSet_Iic (a := z))).congr (ae_of_all _ fun t ↦ ?_)
        by_cases ht : t ≤ z <;> simp [h, ht]
      rw [integral_sub hhp (hp_int.const_mul _), hmean, integral_const_mul,
        integral_symmetricPotentialPDF_eq_one hInt, mul_one, sub_self]
    have hsplit := integral_add_compl (s := Set.Iic x) measurableSet_Iic hint_cen
    rw [htot, compl_Iic] at hsplit
    have hcongr : Set.EqOn (fun t ↦ (h t - symmetricPotentialCDF V z) * p t)
        (fun t ↦ -symmetricPotentialCDF V z * p t) (Set.Ioi x) := by
      intro t (ht : x < t)
      have hnt : ¬ t ≤ z := not_le.mpr (hzx.trans ht)
      simp [h, hnt]
    have hIoi : ∫ t in Set.Ioi x, p t = 1 - symmetricPotentialCDF V x := by
      have hsp := integral_add_compl (s := Set.Iic x) measurableSet_Iic hp_int
      rw [compl_Iic, integral_symmetricPotentialPDF_eq_one hInt, ← symmetricPotentialCDF_apply]
        at hsp
      linarith
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hIoi] at hsplit
    have hIic : ∫ t in Set.Iic x, (h t - symmetricPotentialCDF V z) * p t =
        symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) := by
      linarith
    rw [hIic]
    ring

/-- The indicator Stein solution `x ↦ f_z(x)` is continuous on `ℝ`. -/
theorem continuous_symmetricPotentialIndSol {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (z : ℝ) :
    Continuous (symmetricPotentialIndSol V z) := by
  have hp_cont : Continuous (symmetricPotentialPDF V) :=
    (Real.continuous_exp.comp hC1.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
  have hF_cont : Continuous (symmetricPotentialCDF V) := continuous_symmetricPotentialCDF hInt
  have hp_ne : ∀ x, symmetricPotentialPDF V x ≠ 0 :=
    fun x ↦ (symmetricPotentialPDF_pos hInt x).ne'
  have hf1 : Continuous (fun x ↦
      symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) / symmetricPotentialPDF V x) :=
    (hF_cont.mul continuous_const).div hp_cont hp_ne
  have hf2 : Continuous (fun x ↦
      symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x) :=
    (continuous_const.mul (continuous_const.sub hF_cont)).div hp_cont hp_ne
  refine Continuous.if ?_ hf1 hf2
  intro x hx
  have hfr : frontier {t : ℝ | t ≤ z} = {z} := frontier_Iic
  rw [hfr, mem_singleton_iff] at hx
  rw [hx]

/-- Derivative of `f_z` on the left branch `x < z`: `f_z'(x) = (1 - F_V(z)) * m'(x)`. -/
theorem hasDerivAt_symmetricPotentialIndSol_of_lt {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) {z x : ℝ} (hxz : x < z) :
    HasDerivAt (symmetricPotentialIndSol V z)
      ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) x) x := by
  have hdm : HasDerivAt (symmetricPotentialLowerMills V)
      (deriv (symmetricPotentialLowerMills V) x) x :=
    (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).differentiableAt.hasDerivAt
  refine (hdm.const_mul (1 - symmetricPotentialCDF V z)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hxz] with y (hy : y < z)
  simp only [symmetricPotentialIndSol_apply, hy.le, ↓reduceIte, symmetricPotentialLowerMills_apply]
  ring

/-- Derivative of `f_z` on the right branch `z < x`: `f_z'(x) = -F_V(z) * m'(-x)`. -/
theorem hasDerivAt_symmetricPotentialIndSol_of_gt {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    {z x : ℝ} (hzx : z < x) :
    HasDerivAt (symmetricPotentialIndSol V z)
      (-symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-x)) x := by
  have hdm : HasDerivAt (fun y ↦ symmetricPotentialLowerMills V (-y))
      (deriv (symmetricPotentialLowerMills V) (-x) * (-1)) x :=
    (hasDerivAt_symmetricPotentialLowerMills hC1 hInt (-x)).differentiableAt.hasDerivAt.comp
      x (hasDerivAt_neg x)
  refine ((hdm.const_mul (symmetricPotentialCDF V z)).congr_deriv (by ring)).congr_of_eventuallyEq
    ?_
  filter_upwards [Ioi_mem_nhds hzx] with y (hy : z < y)
  simp only [symmetricPotentialIndSol_apply, not_le.mpr hy, ↓reduceIte,
    ← symmetricPotentialUpperMills_apply, symmetricPotentialUpperMills_eq hEven hInt y]
  ring

/-- Indicator Stein ODE off the jump point `z`:
`T_V f_z x = 1_{x ≤ z} - F_V(z)` for every `x ≠ z`. -/
theorem symmetricPotentialSteinOp_indSol_of_ne {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    {z x : ℝ} (hxz : x ≠ z) :
    symmetricPotentialSteinOp V (symmetricPotentialIndSol V z) x =
      (if x ≤ z then 1 else 0) - symmetricPotentialCDF V z := by
  rw [symmetricPotentialSteinOp_apply]
  rcases lt_or_gt_of_ne hxz with hlt | hgt
  · simp only [hlt.le, ↓reduceIte, (hasDerivAt_symmetricPotentialIndSol_of_lt hC1 hInt hlt).deriv,
      (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).deriv, symmetricPotentialIndSol_apply,
      symmetricPotentialLowerMills_apply]
    ring
  · simp only [not_le.mpr hgt, ↓reduceIte,
      (hasDerivAt_symmetricPotentialIndSol_of_gt hC1 hEven hInt hgt).deriv,
      (hasDerivAt_symmetricPotentialLowerMills hC1 hInt (-x)).deriv,
      (deriv_even_odd hC1 hEven).1 x, symmetricPotentialIndSol_apply,
      symmetricPotentialLowerMills_apply, symmetricPotentialCDF_neg hEven hInt x,
      symmetricPotentialPDF_even hEven x]
    ring

private lemma symmetricPotentialIndSol_pos {V : ℝ → ℝ}
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) (z x : ℝ) :
    0 < symmetricPotentialIndSol V z x := by
  rw [symmetricPotentialIndSol_apply]
  by_cases hxz : x ≤ z
  · simp only [hxz, ↓reduceIte]
    exact div_pos (mul_pos (symmetricPotentialCDF_pos hInt x)
      (sub_pos.mpr (symmetricPotentialCDF_lt_one hInt z))) (symmetricPotentialPDF_pos hInt x)
  · simp only [hxz, ↓reduceIte]
    exact div_pos (mul_pos (symmetricPotentialCDF_pos hInt z)
      (sub_pos.mpr (symmetricPotentialCDF_lt_one hInt x))) (symmetricPotentialPDF_pos hInt x)

/-- When `m' ≥ 0` everywhere, `sup_x |f_z(x)|` equals the Kolmogorov envelope at `z`. -/
theorem iSup_abs_symmetricPotentialIndSol_eq_envelope {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_nonneg : ∀ x : ℝ, 0 ≤ deriv (symmetricPotentialLowerMills V) x) (z : ℝ) :
    sSup (Set.range (fun x ↦ |symmetricPotentialIndSol V z x|)) =
      symmetricPotentialEnvelope V z := by
  have hm_diff : Differentiable ℝ (symmetricPotentialLowerMills V) := fun x ↦
    (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).differentiableAt
  have hm_mono : Monotone (symmetricPotentialLowerMills V) :=
    monotone_of_deriv_nonneg hm_diff hm_nonneg
  have hle : ∀ x : ℝ, |symmetricPotentialIndSol V z x| ≤ symmetricPotentialEnvelope V z := by
    intro x
    rw [abs_of_pos (symmetricPotentialIndSol_pos hInt z x)]
    by_cases hxz : x ≤ z
    · simp only [symmetricPotentialIndSol_apply, hxz, ↓reduceIte, symmetricPotentialEnvelope_apply]
      have h1F : 0 ≤ 1 - symmetricPotentialCDF V z :=
        sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le
      calc
        symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) / symmetricPotentialPDF V x
            = (1 - symmetricPotentialCDF V z) * symmetricPotentialLowerMills V x := by
          rw [symmetricPotentialLowerMills_apply]; ring
        _ ≤ (1 - symmetricPotentialCDF V z) * symmetricPotentialLowerMills V z :=
          mul_le_mul_of_nonneg_left (hm_mono hxz) h1F
        _ = symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V z) /
              symmetricPotentialPDF V z := by
          rw [symmetricPotentialLowerMills_apply]; ring
    · have hzx : z ≤ x := (not_le.mp hxz).le
      simp only [symmetricPotentialIndSol_apply, hxz, ↓reduceIte, symmetricPotentialEnvelope_apply]
      have hF : 0 ≤ symmetricPotentialCDF V z := (symmetricPotentialCDF_pos hInt z).le
      calc
        symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x
            = symmetricPotentialCDF V z * symmetricPotentialLowerMills V (-x) := by
          rw [symmetricPotentialLowerMills_apply, symmetricPotentialCDF_neg hEven hInt x,
            symmetricPotentialPDF_even hEven x]
          ring
        _ ≤ symmetricPotentialCDF V z * symmetricPotentialLowerMills V (-z) :=
          mul_le_mul_of_nonneg_left (hm_mono (neg_le_neg hzx)) hF
        _ = symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V z) /
              symmetricPotentialPDF V z := by
          rw [symmetricPotentialLowerMills_apply, symmetricPotentialCDF_neg hEven hInt z,
            symmetricPotentialPDF_even hEven z]
          ring
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (le_csSup ⟨symmetricPotentialEnvelope V z, ?_⟩ ⟨z, ?_⟩)
  · rintro _ ⟨x, rfl⟩
    exact hle x
  · rintro _ ⟨x, rfl⟩
    exact hle x
  · dsimp only
    rw [abs_of_pos (symmetricPotentialIndSol_pos hInt z z), symmetricPotentialIndSol_apply]
    simp only [le_rfl, ↓reduceIte, symmetricPotentialEnvelope_apply]

private lemma continuous_deriv_symmetricPotentialLowerMills {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    Continuous (deriv (symmetricPotentialLowerMills V)) := by
  have heq : deriv (symmetricPotentialLowerMills V) =
      fun x ↦ 1 + deriv V x * symmetricPotentialLowerMills V x :=
    funext fun x ↦ (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).deriv
  rw [heq]
  have hdV : Continuous (deriv V) := hC1.continuous_deriv le_rfl
  have hm : Continuous (symmetricPotentialLowerMills V) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).continuousAt
  exact continuous_const.add (hdV.mul hm)

private lemma continuousAt_deriv_symmetricPotentialIndSol_of_ne {V : ℝ → ℝ}
    (hC1 : ContDiff ℝ 1 V) (hEven : Function.Even V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) {z x : ℝ} (hxz : x ≠ z) :
    ContinuousAt (deriv (symmetricPotentialIndSol V z)) x := by
  have hdm_cont := continuous_deriv_symmetricPotentialLowerMills hC1 hInt
  rcases lt_or_gt_of_ne hxz with hlt | hgt
  · have hcont : ContinuousAt
        (fun y ↦ (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) y) x :=
      (continuous_const.mul hdm_cont).continuousAt
    refine hcont.congr ?_
    filter_upwards [Iio_mem_nhds hlt] with y (hy : y < z)
    exact (hasDerivAt_symmetricPotentialIndSol_of_lt hC1 hInt hy).deriv.symm
  · have hcont : ContinuousAt
        (fun y ↦ -symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-y)) x :=
      (continuous_const.mul (hdm_cont.comp continuous_neg)).continuousAt
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with y (hy : z < y)
    exact (hasDerivAt_symmetricPotentialIndSol_of_gt hC1 hEven hInt hy).deriv.symm

/-- Equality between the `L^∞` essential supremum of `deriv (symmetricPotentialIndSol V z)` and
the pointwise two-branch supremum over `{z}ᶜ`. -/
theorem eLpNorm_deriv_symmetricPotentialIndSol_eq {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (z : ℝ) :
    ENNReal.toReal (eLpNorm (deriv (symmetricPotentialIndSol V z)) ⊤ volume) =
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) := by
  let g := deriv (symmetricPotentialIndSol V z)
  let S : Set ℝ := (fun x ↦ |g x|) '' {z}ᶜ
  rw [eLpNorm_exponent_top (measurable_deriv _).aestronglyMeasurable]
  have hopen_level : ∀ c : ℝ, IsOpen ({z}ᶜ ∩ (fun y ↦ |g y|) ⁻¹' Set.Ioi c) := by
    intro c
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy_ne, hy_gt⟩
    have hcont : ContinuousAt (fun w ↦ |g w|) y :=
      (continuousAt_deriv_symmetricPotentialIndSol_of_ne hC1 hEven hInt hy_ne).abs
    exact Filter.inter_mem (isOpen_compl_singleton.mem_nhds hy_ne)
      (hcont.preimage_mem_nhds (Ioi_mem_nhds hy_gt))
  have hae_le : ∀ᵐ y ∂volume, ENNReal.ofReal |g y| ≤ eLpNormEssSup g volume := by
    simpa only [eLpNormEssSup_eq_essSup_eNorm, Real.eNorm_eq_ofReal_abs] using
      ae_le_essSup (μ := volume) (f := fun y ↦ ‖g y‖ₑ)
  by_cases hBdd : BddAbove S
  · have hS_ne : S.Nonempty := ⟨|g (z + 1)|, z + 1, by simp, rfl⟩
    have hle_top : eLpNormEssSup g volume ≤ ENNReal.ofReal (sSup S) := by
      refine essSup_le_of_ae_le _ ?_
      have hae_compl : ∀ᵐ y ∂volume, y ∈ ({z}ᶜ : Set ℝ) := by
        simp only [ae_iff, not_not, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.ofPred_eq_eq_singleton, measure_singleton]
      filter_upwards [hae_compl] with y hy
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_csSup hBdd ⟨y, hy, rfl⟩)
    have hne_top : eLpNormEssSup g volume ≠ ⊤ :=
      (lt_of_le_of_lt hle_top ENNReal.ofReal_lt_top).ne
    have h1 : ENNReal.toReal (eLpNormEssSup g volume) ≤ sSup S := by
      have h0 : 0 ≤ sSup S := le_trans (abs_nonneg _) (le_csSup hBdd ⟨z + 1, by simp, rfl⟩)
      exact ENNReal.toReal_le_of_le_ofReal h0 hle_top
    have h2 : sSup S ≤ ENNReal.toReal (eLpNormEssSup g volume) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let U : Set ℝ := {z}ᶜ ∩ (fun y ↦ |g y|) ⁻¹' Set.Ioi (|g x| - ε)
      have hU_pos : 0 < volume U :=
        (hopen_level (|g x| - ε)).measure_pos volume ⟨x, hx, sub_lt_self _ hε⟩
      have hex : ∃ y ∈ U, ENNReal.ofReal |g y| ≤ eLpNormEssSup g volume := by
        by_contra hno
        push Not at hno
        have hsub : U ⊆ {y | ¬ (ENNReal.ofReal |g y| ≤ eLpNormEssSup g volume)} :=
          fun y hy ↦ not_le.mpr (hno y hy)
        have hzero : volume U = 0 :=
          measure_mono_null hsub (ae_iff.mp hae_le)
        exact hU_pos.ne' hzero
      obtain ⟨y, ⟨_, (hy_gt : |g x| - ε < |g y|)⟩, hy_le⟩ := hex
      have hy_real : |g y| ≤ ENNReal.toReal (eLpNormEssSup g volume) :=
        (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hy_le
      linarith
    exact le_antisymm h1 h2
  · rw [Real.sSup_of_not_bddAbove hBdd]
    have htop : eLpNormEssSup g volume = ⊤ := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      obtain ⟨_, ⟨x, hx, rfl⟩, hx_gt⟩ := not_bddAbove_iff.mp hBdd (n : ℝ)
      let U : Set ℝ := {z}ᶜ ∩ (fun y ↦ |g y|) ⁻¹' Set.Ioi (n : ℝ)
      have hU_pos : 0 < volume U :=
        (hopen_level (n : ℝ)).measure_pos volume ⟨x, hx, hx_gt⟩
      have hex : ∃ y ∈ U, ENNReal.ofReal |g y| ≤ eLpNormEssSup g volume := by
        by_contra hno
        push Not at hno
        have hsub : U ⊆ {y | ¬ (ENNReal.ofReal |g y| ≤ eLpNormEssSup g volume)} :=
          fun y hy ↦ not_le.mpr (hno y hy)
        have hzero : volume U = 0 := measure_mono_null hsub (ae_iff.mp hae_le)
        exact hU_pos.ne' hzero
      obtain ⟨y, ⟨_, (hy_gt : (n : ℝ) < |g y|)⟩, hy_le⟩ := hex
      have hle_n : (n : ℝ≥0∞) ≤ eLpNormEssSup g volume := by
        simpa only [ENNReal.ofReal_natCast] using (ENNReal.ofReal_le_ofReal hy_gt.le).trans hy_le
      exact (lt_of_le_of_lt hle_n hn).false
    rw [htop, ENNReal.toReal_top]

/-- Under nonnegative monotone lower Mills derivative, `deriv (symmetricPotentialIndSol V z)` has
`L^∞` seminorm at most `1`. -/
theorem eLpNorm_deriv_symmetricPotentialIndSol_le_one {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_nonneg : ∀ x : ℝ, 0 ≤ deriv (symmetricPotentialLowerMills V) x)
    (hm_mono : Monotone (deriv (symmetricPotentialLowerMills V))) (z : ℝ) :
    eLpNorm (deriv (symmetricPotentialIndSol V z)) ⊤ volume ≤ 1 := by
  rw [eLpNorm_exponent_top (measurable_deriv _).aestronglyMeasurable, ← ENNReal.ofReal_one]
  refine essSup_le_of_ae_le _ ?_
  have hae_compl : ∀ᵐ y ∂volume, y ∈ ({z}ᶜ : Set ℝ) := by
    simp only [ae_iff, not_not, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [hae_compl] with y hy
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z +
      symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z) = 1 := by
    rw [← symmetricPotentialCDF_neg hEven hInt z]
    exact symmetricPotentialCDF_mul_deriv_lowerMills_add hC1 hEven hInt z
  have ha : 0 ≤ (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z :=
    mul_nonneg (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le) (hm_nonneg z)
  have hb : 0 ≤ symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z) :=
    mul_nonneg (symmetricPotentialCDF_pos hInt z).le (hm_nonneg (-z))
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [(hasDerivAt_symmetricPotentialIndSol_of_lt hC1 hInt hlt).deriv, abs_of_nonneg
      (mul_nonneg (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le) (hm_nonneg y))]
    have h1 : (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) y ≤
        (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z :=
      mul_le_mul_of_nonneg_left (hm_mono hlt.le)
        (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le)
    linarith
  · rw [(hasDerivAt_symmetricPotentialIndSol_of_gt hC1 hEven hInt hgt).deriv, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (symmetricPotentialCDF_pos hInt z).le (hm_nonneg (-y)))]
    have h1 : symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-y) ≤
        symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z) :=
      mul_le_mul_of_nonneg_left (hm_mono (neg_le_neg hgt.le))
        (symmetricPotentialCDF_pos hInt z).le
    linarith

/-- Under nonnegative monotone lower Mills derivative, `deriv (symmetricPotentialIndSol V z)` has
finite `L^∞` seminorm (`eLpNorm ... ⊤ volume ≠ ⊤`). -/
theorem eLpNorm_deriv_symmetricPotentialIndSol_ne_top {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_nonneg : ∀ x : ℝ, 0 ≤ deriv (symmetricPotentialLowerMills V) x)
    (hm_mono : Monotone (deriv (symmetricPotentialLowerMills V))) (z : ℝ) :
    eLpNorm (deriv (symmetricPotentialIndSol V z)) ⊤ volume ≠ ⊤ :=
  (lt_of_le_of_lt
    (eLpNorm_deriv_symmetricPotentialIndSol_le_one hC1 hEven hInt hm_nonneg hm_mono z)
    ENNReal.one_lt_top).ne

end IndicatorAndSharpness

/-! ### 4. Standard Quadratic Potential Benchmark -/

section GaussianBenchmark

/-- Normalizing constant `Z_V = √(2 * π)` for the standard quadratic potential
`V(x) = x ^ 2 / 2`. -/
theorem symmetricPotentialNorm_half_sq :
    symmetricPotentialNorm (fun x : ℝ ↦ x ^ 2 / 2) = √(2 * π) := by
  rw [symmetricPotentialNorm_def]
  have hg := integral_gaussian (1 / 2 : ℝ)
  have hfun : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =
      fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; ring_nf
  rw [hfun, hg]
  congr 1
  field_simp

/-- Origin density `p_V(0) = (√(2 * π))⁻¹` for `V(x) = x ^ 2 / 2`. -/
theorem symmetricPotentialPDF_half_sq_zero :
    symmetricPotentialPDF (fun x : ℝ ↦ x ^ 2 / 2) 0 = (√(2 * π))⁻¹ := by
  rw [symmetricPotentialPDF_zero (by norm_num : (0 : ℝ) ^ 2 / 2 = 0),
    symmetricPotentialNorm_half_sq]

/-- Origin Kolmogorov envelope `E_V(0) = √(2 * π) / 4` for `V(x) = x ^ 2 / 2`. -/
theorem symmetricPotentialEnvelope_half_sq_zero :
    symmetricPotentialEnvelope (fun x : ℝ ↦ x ^ 2 / 2) 0 = √(2 * π) / 4 := by
  let V : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hEven : Function.Even V := fun x ↦ by simp [V]
  have hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume := by
    have hfun : (fun x : ℝ ↦ Real.exp (-V x)) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; simp only [V]; ring_nf
    rw [hfun]
    exact integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  rw [symmetricPotentialEnvelope_apply, symmetricPotentialCDF_zero hEven hInt,
    symmetricPotentialPDF_half_sq_zero]
  have hpos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']
  ring

end GaussianBenchmark

end ProbabilityTheory
