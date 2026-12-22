module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Barnes Zeta Function via Hankel Contour Integral
This module defines the multidimensional Barnes zeta function `BarnesZeta.barnesZeta` via the
keyhole Hankel contour representation over a finite parameter index type `ι : Type*` with real
frequencies `ω : ι → ℝ`, shift `a : ℂ`, and exponent `s : ℂ`, and establishes its core algebraic,
analytic, and series properties.

## Main declarations
- `BarnesZeta.barnesKeyholeRadius`, `BarnesZeta.barnesKeyholeRadius_pos`,
  `BarnesZeta.two_mul_barnesKeyholeRadius_pos`, `BarnesZeta.barnesKeyholeRadius_comp_equiv`,
  `BarnesZeta.barnesKeyholeRadius_sumElim_neg`, `BarnesZeta.barnesKeyholeRadius_optionElim_le`
- `BarnesZeta.barnesEffectiveOffset`, `BarnesZeta.barnesEffectiveOffset_isEmpty`,
  `BarnesZeta.barnesEffectiveOffset_of_nonneg`, `BarnesZeta.barnesEffectiveOffset_comp_equiv`,
  `BarnesZeta.barnesEffectiveOffset_sumElim_neg`,
  `BarnesZeta.barnesEffectiveOffset_optionElim_of_nonneg`
- `BarnesZeta.barnesKernel`, `BarnesZeta.barnesKernel_isEmpty`,
  `BarnesZeta.barnesKernel_comp_equiv`, `BarnesZeta.barnesKernel_smul`,
  `BarnesZeta.barnesKernel_sumElim_neg`, `BarnesZeta.barnesKernel_optionElim_sub`,
  `BarnesZeta.barnesKernel_denom_ne_zero_of_norm_lt`,
  `BarnesZeta.barnesKernel_denom_ne_zero_of_re_ne_zero`,
  `BarnesZeta.analyticOnNhd_barnesKernel`, `BarnesZeta.norm_barnesKernel_ofReal_le`,
  `BarnesZeta.integrableOn_cpow_mul_barnesKernel`
- `BarnesZeta.barnesHankelIntegral`, `BarnesZeta.barnesHankelIntegral_const_mul`,
  `BarnesZeta.barnesHankelIntegral_sub`, `BarnesZeta.barnesHankelIntegral_eq_of_le`,
  `BarnesZeta.barnesHankelIntegral_barnesKernel_eq_of_lt`,
  `BarnesZeta.differentiable_barnesHankelIntegral_barnesKernel`
- `BarnesZeta.barnesZeta`, `BarnesZeta.barnesZeta_comp_equiv`, `BarnesZeta.barnesZeta_reversal`,
  `BarnesZeta.barnesZeta_reversal_ones`, `BarnesZeta.barnesZeta_optionElim_sub`,
  `BarnesZeta.barnesZeta_unit_succ_sub`, `BarnesZeta.isOpen_barnesZetaDomain`,
  `BarnesZeta.differentiableAt_barnesZeta`, `BarnesZeta.differentiableOn_barnesZeta_lt_one`,
  `BarnesZeta.analyticOnNhd_barnesZeta_lt_one`, `BarnesZeta.analyticOnNhd_barnesZeta_of_ne_nat`,
  `BarnesZeta.barnesZeta_isEmpty`, `BarnesZeta.barnesZeta_eq_mellin_of_pos`,
  `BarnesZeta.hasSum_barnesZeta_of_pos`, `BarnesZeta.barnesZeta_eq_tsum_of_pos`

## References

* J. S. Dowker, *A note on the functional determinant of higher-derivative scalar fields on
  sphere products*, arXiv:2310.12027 (2023) (source licensed under CC BY 4.0). -/

public section

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace BarnesZeta

/-! ### Keyhole radius and effective offset -/

/-- Canonical keyhole contour radius `π / (∑ i, |ω i| + 1)`, strictly positive and strictly
smaller than half the smallest nonzero pole modulus `2 * π / |ω i|` whenever `ω i ≠ 0`. -/
noncomputable def barnesKeyholeRadius {ι : Type*} [Fintype ι] (ω : ι → ℝ) : ℝ :=
  Real.pi / (∑ i : ι, |ω i| + 1)

/-- Definitional unfolding of `barnesKeyholeRadius`. -/
theorem barnesKeyholeRadius_def {ι : Type*} [Fintype ι] (ω : ι → ℝ) :
    barnesKeyholeRadius ω = Real.pi / (∑ i : ι, |ω i| + 1) := by rfl

/-- `barnesKeyholeRadius ω` is strictly positive for any frequency tuple `ω`. -/
theorem barnesKeyholeRadius_pos {ι : Type*} [Fintype ι] (ω : ι → ℝ) :
    0 < barnesKeyholeRadius ω := by
  rw [barnesKeyholeRadius_def]
  have hden : 0 < ∑ i : ι, |ω i| + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)) zero_lt_one
  exact div_pos Real.pi_pos hden

/-- Twice `barnesKeyholeRadius ω` is strictly positive for any frequency tuple `ω`. -/
theorem two_mul_barnesKeyholeRadius_pos {ι : Type*} [Fintype ι] (ω : ι → ℝ) :
    0 < 2 * barnesKeyholeRadius ω :=
  mul_pos two_pos (barnesKeyholeRadius_pos ω)

/-- `barnesKeyholeRadius` is invariant under reindexing by an equivalence. -/
theorem barnesKeyholeRadius_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (ω : ι → ℝ) (e : ι' ≃ ι) :
    barnesKeyholeRadius (ω ∘ e) = barnesKeyholeRadius ω := by
  simp only [barnesKeyholeRadius_def]; congr 2
  exact Fintype.sum_equiv e (fun i' ↦ |ω (e i')|) (fun i ↦ |ω i|) fun _ ↦ rfl

/-- `barnesKeyholeRadius` is unchanged by negating the second summand of `Sum.elim`. -/
theorem barnesKeyholeRadius_sumElim_neg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ω₁ : ι₁ → ℝ) (ω₂ : ι₂ → ℝ) :
    barnesKeyholeRadius (Sum.elim ω₁ (-ω₂)) = barnesKeyholeRadius (Sum.elim ω₁ ω₂) := by
  simp only [barnesKeyholeRadius_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, abs_neg]

/-- Appending an extra frequency via `Option.elim` does not increase `barnesKeyholeRadius`. -/
theorem barnesKeyholeRadius_optionElim_le {ι : Type*} [Fintype ι] (ω : ι → ℝ) (ω₀ : ℝ) :
    barnesKeyholeRadius (fun i : Option ι ↦ Option.elim i ω₀ ω) ≤ barnesKeyholeRadius ω := by
  simp only [barnesKeyholeRadius_def, Fintype.sum_option, Option.elim_none, Option.elim_some]
  refine div_le_div_of_nonneg_left Real.pi_pos.le ?_ ?_
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)) zero_lt_one
  · linarith [abs_nonneg ω₀]

/-- Effective decay exponent `a - ∑ i with ω i < 0, ω i` governing convergence of the Hankel
ray integral as `x → ∞` even when some frequencies `ω i` are negative. -/
noncomputable def barnesEffectiveOffset {ι : Type*} [Fintype ι] (ω : ι → ℝ) (a : ℂ) : ℂ :=
  a - ∑ i : ι, if ω i < 0 then (ω i : ℂ) else 0

/-- Definitional unfolding of `barnesEffectiveOffset`. -/
theorem barnesEffectiveOffset_def {ι : Type*} [Fintype ι] (ω : ι → ℝ) (a : ℂ) :
    barnesEffectiveOffset ω a = a - ∑ i : ι, if ω i < 0 then (ω i : ℂ) else 0 := by rfl

/-- When the index type `ι` is empty, `barnesEffectiveOffset ω a` simplifies to `a`. -/
@[simp] theorem barnesEffectiveOffset_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (ω : ι → ℝ) (a : ℂ) : barnesEffectiveOffset ω a = a := by simp [barnesEffectiveOffset_def]

/-- When all frequencies are nonnegative, `barnesEffectiveOffset ω a` equals `a`. -/
theorem barnesEffectiveOffset_of_nonneg {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (a : ℂ) : barnesEffectiveOffset ω a = a := by
  rw [barnesEffectiveOffset_def]
  have hzero : ∀ i : ι, (if ω i < 0 then (ω i : ℂ) else 0) = 0 := fun i ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hω i))
  simp [hzero]

/-- `barnesEffectiveOffset` is invariant under reindexing by an equivalence. -/
theorem barnesEffectiveOffset_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (ω : ι → ℝ) (a : ℂ) (e : ι' ≃ ι) :
    barnesEffectiveOffset (ω ∘ e) a = barnesEffectiveOffset ω a := by
  simp only [barnesEffectiveOffset_def]; congr 1
  exact Fintype.sum_equiv e (fun i' ↦ if ω (e i') < 0 then (ω (e i') : ℂ) else 0)
    (fun i ↦ if ω i < 0 then (ω i : ℂ) else 0) fun _ ↦ rfl

private lemma barnesEffectiveOffset_sumElim_neg_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ω₁ : ι₁ → ℝ) (ω₂ : ι₂ → ℝ) (a : ℂ) :
    barnesEffectiveOffset (Sum.elim ω₁ (-ω₂)) a =
      barnesEffectiveOffset (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ)) := by
  rw [barnesEffectiveOffset_def, barnesEffectiveOffset_def, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have h1 : (∑ i : ι₁, if Sum.elim ω₁ (-ω₂) (Sum.inl i) < 0 then
        ((Sum.elim ω₁ (-ω₂) (Sum.inl i) : ℝ) : ℂ) else 0) =
      ∑ i : ι₁, if Sum.elim ω₁ ω₂ (Sum.inl i) < 0 then
        ((Sum.elim ω₁ ω₂ (Sum.inl i) : ℝ) : ℂ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  have h2 : (∑ j : ι₂, if Sum.elim ω₁ (-ω₂) (Sum.inr j) < 0 then
        ((Sum.elim ω₁ (-ω₂) (Sum.inr j) : ℝ) : ℂ) else 0) =
      -(∑ j : ι₂, (ω₂ j : ℂ)) + ∑ j : ι₂, if Sum.elim ω₁ ω₂ (Sum.inr j) < 0 then
        ((Sum.elim ω₁ ω₂ (Sum.inr j) : ℝ) : ℂ) else 0 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Sum.elim_inr, Pi.neg_apply, ofReal_neg]
      rcases lt_trichotomy (ω₂ j) 0 with hj | hj | hj <;> simp [hj, lt_asymm]
  rw [h1, h2]; ring

/-- Under frequency reversal on `ι₂` with nonnegative `ω₁` and `ω₂`, the effective offset
becomes `a + ∑ j, ω₂ j`. -/
theorem barnesEffectiveOffset_sumElim_neg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ω₁ : ι₁ → ℝ} {ω₂ : ι₂ → ℝ} (hω₁ : ∀ i, 0 ≤ ω₁ i) (hω₂ : ∀ j, 0 ≤ ω₂ j) (a : ℂ) :
    barnesEffectiveOffset (Sum.elim ω₁ (-ω₂)) a = a + ∑ j : ι₂, (ω₂ j : ℂ) := by
  rw [barnesEffectiveOffset_sumElim_neg_eq,
    barnesEffectiveOffset_of_nonneg (fun | .inl i => hω₁ i | .inr j => hω₂ j)]

/-- Appending a nonnegative frequency `ω₀` leaves `barnesEffectiveOffset` unchanged. -/
theorem barnesEffectiveOffset_optionElim_of_nonneg {ι : Type*} [Fintype ι] (ω : ι → ℝ)
    {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀) (a : ℂ) :
    barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω) a =
      barnesEffectiveOffset ω a := by
  rw [barnesEffectiveOffset_def, Fintype.sum_option]
  have hnone : (if Option.elim (none : Option ι) ω₀ ω < 0 then
      ((Option.elim (none : Option ι) ω₀ ω : ℝ) : ℂ) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hω₀)
  rw [hnone, zero_add]; rfl

/-! ### Barnes kernel -/

/-- Generating kernel `exp (-a * t) / ∏ i, (1 - exp (-ω i * t))` for the Barnes zeta
function. -/
noncomputable def barnesKernel {ι : Type*} [Fintype ι] (ω : ι → ℝ) (a t : ℂ) : ℂ :=
  Complex.exp (-a * t) / ∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * t))

/-- Definitional unfolding of `barnesKernel`. -/
theorem barnesKernel_def {ι : Type*} [Fintype ι] (ω : ι → ℝ) (a t : ℂ) :
    barnesKernel ω a t =
      Complex.exp (-a * t) / ∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * t)) := by rfl

/-- When the index type `ι` is empty, `barnesKernel ω a t` simplifies to `Complex.exp (-a * t)`. -/
@[simp] theorem barnesKernel_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (ω : ι → ℝ)
    (a t : ℂ) : barnesKernel ω a t = Complex.exp (-a * t) := by simp [barnesKernel_def]

/-- `barnesKernel` is invariant under reindexing by an equivalence. -/
theorem barnesKernel_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (ω : ι → ℝ) (a t : ℂ) (e : ι' ≃ ι) :
    barnesKernel (ω ∘ e) a t = barnesKernel ω a t := by
  simp only [barnesKernel_def]
  congr 1
  exact Fintype.prod_equiv e (fun i' ↦ 1 - Complex.exp (-((ω ∘ e) i' : ℂ) * t))
    (fun i ↦ 1 - Complex.exp (-(ω i : ℂ) * t)) fun _ ↦ rfl

/-- Scaling `(ω, a)` by `c : ℝ` scales the argument `t` by `(c : ℂ)`. -/
theorem barnesKernel_smul {ι : Type*} [Fintype ι] (c : ℝ) (ω : ι → ℝ) (a t : ℂ) :
    barnesKernel (c • ω) ((c : ℂ) * a) t = barnesKernel ω a ((c : ℂ) * t) := by
  simp only [barnesKernel_def, Pi.smul_apply, smul_eq_mul, ofReal_mul]
  congr 1
  · congr 1; ring
  · exact Finset.prod_congr rfl fun i _ ↦ by congr 2; ring

/-- Frequency-reversal identity for `barnesKernel`, holding unconditionally for all `t : ℂ`. -/
theorem barnesKernel_sumElim_neg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ω₁ : ι₁ → ℝ) (ω₂ : ι₂ → ℝ) (a t : ℂ) :
    barnesKernel (Sum.elim ω₁ (-ω₂)) a t =
      (-1 : ℂ) ^ Fintype.card ι₂ *
        barnesKernel (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ)) t := by
  simp only [barnesKernel_def, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, ofReal_neg]
  have hfac : ∀ j : ι₂, 1 - Complex.exp (-(-(ω₂ j : ℂ)) * t) =
      (-1 : ℂ) * Complex.exp ((ω₂ j : ℂ) * t) * (1 - Complex.exp (-(ω₂ j : ℂ) * t)) := fun j ↦ by
    rw [neg_neg, mul_sub, mul_one, mul_assoc, ← Complex.exp_add,
      show (ω₂ j : ℂ) * t + -(ω₂ j : ℂ) * t = 0 by ring, Complex.exp_zero]
    ring
  have hprod : ∏ j : ι₂, (1 - Complex.exp (-(-(ω₂ j : ℂ)) * t)) =
      (-1 : ℂ) ^ Fintype.card ι₂ * Complex.exp ((∑ j : ι₂, (ω₂ j : ℂ)) * t) *
        ∏ j : ι₂, (1 - Complex.exp (-(ω₂ j : ℂ) * t)) := by
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Complex.exp_sum, Finset.sum_mul]
  set P₁ := ∏ i : ι₁, (1 - Complex.exp (-(ω₁ i : ℂ) * t))
  set P₂ := ∏ j : ι₂, (1 - Complex.exp (-(ω₂ j : ℂ) * t))
  set E := Complex.exp ((∑ j : ι₂, (ω₂ j : ℂ)) * t)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hexp : Complex.exp (-(a + ∑ j : ι₂, (ω₂ j : ℂ)) * t) = Complex.exp (-a * t) / E := by
    rw [eq_div_iff hE, ← Complex.exp_add]; congr 1; ring
  rw [hprod, hexp]
  by_cases hP : P₁ * P₂ = 0
  · have hL : P₁ * ((-1 : ℂ) ^ Fintype.card ι₂ * E * P₂) = 0 := by
      linear_combination (-1 : ℂ) ^ Fintype.card ι₂ * E * hP
    rw [hP, hL, div_zero, div_zero, mul_zero]
  · have hsq : ((-1 : ℂ) ^ Fintype.card ι₂) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hs : (-1 : ℂ) ^ Fintype.card ι₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hP, hE, hs]; rw [hsq]

/-- Shift-difference identity eliminating one frequency parameter `ω₀` via `Option.elim`. -/
theorem barnesKernel_optionElim_sub {ι : Type*} [Fintype ι] (ω : ι → ℝ) {ω₀ : ℝ}
    {a t : ℂ} (ht : 1 - Complex.exp (-(ω₀ : ℂ) * t) ≠ 0) :
    barnesKernel (fun i : Option ι ↦ Option.elim i ω₀ ω) a t -
        barnesKernel (fun i : Option ι ↦ Option.elim i ω₀ ω) (a + (ω₀ : ℂ)) t =
      barnesKernel ω a t := by
  simp only [barnesKernel_def, Fintype.prod_option, Option.elim_none, Option.elim_some]
  have hnum : Complex.exp (-a * t) - Complex.exp (-(a + (ω₀ : ℂ)) * t) =
      Complex.exp (-a * t) * (1 - Complex.exp (-(ω₀ : ℂ) * t)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  rw [← sub_div, hnum, mul_comm (1 - Complex.exp (-(ω₀ : ℂ) * t)), mul_div_mul_right _ _ ht]

private lemma one_sub_exp_ne_zero_of_norm_lt {ω : ℝ} (hω : ω ≠ 0) {t : ℂ}
    (ht₀ : t ≠ 0) (ht : ‖t‖ < 2 * Real.pi / |ω|) :
    1 - Complex.exp (-(ω : ℂ) * t) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h).symm
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, neg_mul, neg_eq_zero, mul_eq_zero,
      ofReal_eq_zero] at hk
    exact hk.elim hω ht₀
  have hnorm : ‖-(ω : ℂ) * t‖ = ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ := congrArg norm hk
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
    Complex.norm_intCast, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hlt : |ω| * ‖t‖ < 2 * Real.pi := (lt_div_iff₀' (abs_pos.mpr hω)).mp ht
  nlinarith [Real.pi_pos]

/-- Nonvanishing of the `barnesKernel` denominator on the punctured open disk of radius
`2 * barnesKeyholeRadius ω`. -/
theorem barnesKernel_denom_ne_zero_of_norm_lt {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {t : ℂ} (ht₀ : t ≠ 0) (ht : ‖t‖ < 2 * barnesKeyholeRadius ω) :
    ∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * t)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ one_sub_exp_ne_zero_of_norm_lt (hω i) ht₀ ?_
  refine lt_of_lt_of_le ht ?_
  rw [barnesKeyholeRadius_def, mul_div_assoc']
  refine div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr (hω i)) ?_
  linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω j)) (Finset.mem_univ i)]

/-- Nonvanishing of the `barnesKernel` denominator whenever `t.re ≠ 0`. -/
theorem barnesKernel_denom_ne_zero_of_re_ne_zero {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {t : ℂ} (ht : t.re ≠ 0) :
    ∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * t)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ h ↦ ?_
  have hnorm : ‖Complex.exp (-(ω i : ℂ) * t)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul,
    sub_zero, Real.exp_eq_one_iff] at hnorm
  exact (mul_ne_zero (neg_ne_zero.mpr (hω i)) ht) hnorm

private lemma isOpen_barnesKernelDomain {ι : Type*} [Fintype ι] (ω : ι → ℝ) :
    IsOpen {t : ℂ | t.re ≠ 0 ∨ (t ≠ 0 ∧ ‖t‖ < 2 * barnesKeyholeRadius ω)} := by
  rw [show {t : ℂ | t.re ≠ 0 ∨ (t ≠ 0 ∧ ‖t‖ < 2 * barnesKeyholeRadius ω)} =
      (Complex.re ⁻¹' {(0 : ℝ)}ᶜ) ∪
        ({(0 : ℂ)}ᶜ ∩ {t : ℂ | ‖t‖ < 2 * barnesKeyholeRadius ω}) from rfl]
  exact (isOpen_compl_singleton.preimage Complex.continuous_re).union
    (isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const))

/-- The open holomorphic domain of `barnesKernel ω a`, combining `{t | t.re ≠ 0}` and the
punctured disk `{t | t ≠ 0 ∧ ‖t‖ < 2 * barnesKeyholeRadius ω}`. -/
theorem analyticOnNhd_barnesKernel {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (a : ℂ) :
    AnalyticOnNhd ℂ (barnesKernel ω a)
      {t : ℂ | t.re ≠ 0 ∨ (t ≠ 0 ∧ ‖t‖ < 2 * barnesKeyholeRadius ω)} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_barnesKernelDomain ω)
  rw [show barnesKernel ω a = fun t : ℂ ↦
      Complex.exp (-a * t) / ∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * t)) from
    funext (barnesKernel_def ω a)]
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
  rcases ht with hre | ⟨ht₀, htball⟩
  · exact barnesKernel_denom_ne_zero_of_re_ne_zero hω hre
  · exact barnesKernel_denom_ne_zero_of_norm_lt hω ht₀ htball

private lemma prod_one_sub_exp_pos {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < ∏ i : ι, (1 - Real.exp (-|ω i| * r)) :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr <| Real.exp_lt_one_iff.mpr <|
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (abs_pos.mpr (hω i))) hr

/-- Exponential decay bound for `barnesKernel ω a (x : ℂ)` on `[r, ∞)` (`r > 0`) in terms
of `(barnesEffectiveOffset ω a).re`. -/
theorem norm_barnesKernel_ofReal_le {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (a : ℂ) {r x : ℝ} (hr : 0 < r) (hx : r ≤ x) :
    ‖barnesKernel ω a (x : ℂ)‖ ≤
      (∏ i : ι, (1 - Real.exp (-|ω i| * r)))⁻¹ *
        Real.exp (-(barnesEffectiveOffset ω a).re * x) := by
  have hden_pos : ∀ i : ι, 0 < 1 - Real.exp (-|ω i| * r) := fun i ↦ sub_pos.mpr <|
    Real.exp_lt_one_iff.mpr <| mul_neg_of_neg_of_pos (neg_lt_zero.mpr (abs_pos.mpr (hω i))) hr
  have hden_x : ∀ i : ι, 1 - Real.exp (-|ω i| * r) ≤ 1 - Real.exp (-|ω i| * x) := fun i ↦
    sub_le_sub_left (Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (abs_nonneg _))) 1
  have hfac_norm : ∀ i : ι, ‖1 - Complex.exp (-(ω i : ℂ) * (x : ℂ))‖ =
      (if ω i < 0 then Real.exp (-ω i * x) else 1) * (1 - Real.exp (-|ω i| * x)) := fun i ↦ by
    have hcexp : Complex.exp (-(ω i : ℂ) * (x : ℂ)) = ((Real.exp (-ω i * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hcexp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hneg : ω i < 0
    · have hlt : 1 - Real.exp (-ω i * x) < 0 := by
        linarith [Real.one_lt_exp_iff.mpr (mul_pos (neg_pos.mpr hneg) (lt_of_lt_of_le hr hx))]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h), abs_of_neg hlt, abs_of_neg hneg, neg_neg]
      have hmul : Real.exp (-ω i * x) * Real.exp (ω i * x) = 1 := by rw [← Real.exp_add]; simp
      linarith
    · have hpos : 0 < ω i := lt_of_le_of_ne (not_lt.mp hneg) (hω i).symm
      have hle1 : Real.exp (-ω i * x) ≤ 1 := Real.exp_le_one_iff.mpr <|
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (lt_of_lt_of_le hr hx).le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), one_mul, abs_of_pos hpos,
        abs_of_nonneg (sub_nonneg.mpr hle1)]
  rw [barnesKernel_def, norm_div, Complex.norm_exp, neg_mul, neg_re, mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero, norm_prod]
  simp_rw [hfac_norm, Finset.prod_mul_distrib]
  have hprod_exp : ∏ i : ι, (if ω i < 0 then Real.exp (-ω i * x) else 1) =
      Real.exp (-((∑ i : ι, if ω i < 0 then ω i else 0) * x)) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hprod_r_pos : 0 < ∏ i : ι, (1 - Real.exp (-|ω i| * r)) := prod_one_sub_exp_pos hω hr
  have hprod_ge : ∏ i : ι, (1 - Real.exp (-|ω i| * r)) ≤ ∏ i : ι, (1 - Real.exp (-|ω i| * x)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ (hden_pos i).le) fun i _ ↦ hden_x i
  have hre : (barnesEffectiveOffset ω a).re = a.re - ∑ i : ι, if ω i < 0 then ω i else 0 := by
    rw [barnesEffectiveOffset_def, sub_re, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hexp_eq : Real.exp (-(a.re - ∑ i : ι, if ω i < 0 then ω i else 0) * x) =
      Real.exp (-(a.re * x)) / Real.exp (-((∑ i : ι, if ω i < 0 then ω i else 0) * x)) := by
    rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]; congr 1; ring
  rw [hprod_exp, hre, hexp_eq]
  calc Real.exp (-(a.re * x)) / (Real.exp (-((∑ i : ι, if ω i < 0 then ω i else 0) * x)) *
          ∏ i : ι, (1 - Real.exp (-|ω i| * x)))
      = (∏ i : ι, (1 - Real.exp (-|ω i| * x)))⁻¹ * (Real.exp (-(a.re * x)) /
          Real.exp (-((∑ i : ι, if ω i < 0 then ω i else 0) * x))) := by ring
    _ ≤ (∏ i : ι, (1 - Real.exp (-|ω i| * r)))⁻¹ * (Real.exp (-(a.re * x)) /
          Real.exp (-((∑ i : ι, if ω i < 0 then ω i else 0) * x))) := by gcongr

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {p c r : ℝ}
    (hp : 0 ≤ p) (hc : 0 < c) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-c * x)) (Set.Ioi r) := by
  have h := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < p + 1) hc).mono_set
    (Set.Ioi_subset_Ioi hr.le)
  simpa [add_sub_cancel_right, neg_mul] using h

private lemma rpow_le_rpow_add_rpow {r x u u₁ u₂ : ℝ} (hr : 0 < r) (hx : r ≤ x)
    (hu₁ : u₁ ≤ 0) (hu₁u : u₁ ≤ u) (huu₂ : u ≤ u₂) :
    x ^ u ≤ r ^ u₁ + x ^ u₂ := by
  have hxpos : 0 < x := lt_of_lt_of_le hr hx
  rcases le_total x 1 with hx1 | hx1
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hu₁u
    have h2 := Real.rpow_le_rpow_of_nonpos hr hx hu₁
    linarith [Real.rpow_pos_of_pos hxpos u₂]
  · have h1 := Real.rpow_le_rpow_of_exponent_le hx1 huu₂
    linarith [Real.rpow_pos_of_pos hr u₁]

/-- Integrability of `(x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ)` on `Set.Ioi r` for `r > 0`
whenever `∀ i, ω i ≠ 0` and `0 < (barnesEffectiveOffset ω a).re`. -/
theorem integrableOn_cpow_mul_barnesKernel {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re)
    (s : ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ)) (Set.Ioi r) := by
  set C := (∏ i : ι, (1 - Real.exp (-|ω i| * r)))⁻¹
  set c := (barnesEffectiveOffset ω a).re
  set u₁ := min (s.re - 1) 0
  set u₂ := max (s.re - 1) 0
  have hdom : IntegrableOn (fun x : ℝ ↦
      C * r ^ u₁ * (x ^ (0 : ℝ) * Real.exp (-c * x)) +
      C * (x ^ u₂ * Real.exp (-c * x))) (Set.Ioi r) :=
    ((integrableOn_rpow_mul_exp_neg_mul_Ioi le_rfl ha hr).const_mul _).add
      ((integrableOn_rpow_mul_exp_neg_mul_Ioi (le_max_right _ _) ha hr).const_mul _)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul
      (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (lt_trans hr (Set.mem_Ioi.mp hx))))
      ((analyticOnNhd_barnesKernel hω a).continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x hx ↦ Or.inl (by simp [(lt_trans hr (Set.mem_Ioi.mp hx)).ne']))
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
    have hrx : r ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
    have hxpos : 0 < x := lt_of_lt_of_le hr hrx
    have hpow : x ^ (s.re - 1) ≤ r ^ u₁ + x ^ u₂ :=
      rpow_le_rpow_add_rpow hr hrx (min_le_right _ _) (min_le_left _ _) (le_max_left _ _)
    have hker := norm_barnesKernel_ofReal_le hω a hr hrx
    have hC0 : 0 ≤ C := inv_nonneg.mpr (prod_one_sub_exp_pos hω hr).le
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re]
    calc x ^ (s.re - 1) * ‖barnesKernel ω a (x : ℂ)‖
        ≤ (r ^ u₁ + x ^ u₂) * (C * Real.exp (-c * x)) :=
          mul_le_mul hpow hker (norm_nonneg _) (by positivity)
      _ = C * r ^ u₁ * (x ^ (0 : ℝ) * Real.exp (-c * x)) +
            C * (x ^ u₂ * Real.exp (-c * x)) := by simp [Real.rpow_zero]; ring

/-! ### Hankel contour integral and radius invariance -/

/-- Hankel keyhole contour integral of `F : ℂ → ℂ` at radius `r` and exponent `s`. -/
noncomputable def barnesHankelIntegral (r : ℝ) (s : ℂ) (F : ℂ → ℂ) : ℂ :=
  (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s)) *
      (∫ x in Set.Ioi r, (x : ℂ) ^ (s - 1) * F (x : ℂ)) +
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        F ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))

/-- Definitional unfolding of `barnesHankelIntegral`. -/
theorem barnesHankelIntegral_def (r : ℝ) (s : ℂ) (F : ℂ → ℂ) :
    barnesHankelIntegral r s F =
      (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s)) *
          (∫ x in Set.Ioi r, (x : ℂ) ^ (s - 1) * F (x : ℂ)) +
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (-Complex.I) * (r : ℂ) ^ s *
            Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
            F ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by rfl

/-- `barnesHankelIntegral` commutes with left multiplication by a complex scalar. -/
theorem barnesHankelIntegral_const_mul (r : ℝ) (s c : ℂ) (F : ℂ → ℂ) :
    barnesHankelIntegral r s (fun t ↦ c * F t) = c * barnesHankelIntegral r s F := by
  simp only [barnesHankelIntegral_def, mul_add]; congr 1
  · rw [show (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (c * F (x : ℂ))) =
        fun x : ℝ ↦ c * ((x : ℂ) ^ (s - 1) * F (x : ℂ)) from funext fun x ↦ by ring,
      MeasureTheory.integral_const_mul]; ring
  · rw [← intervalIntegral.integral_const_mul]; congr 1; ext φ; ring

/-- Linearity of `barnesHankelIntegral` under subtraction of integrable kernels. -/
theorem barnesHankelIntegral_sub {r : ℝ} {s : ℂ} {F₁ F₂ : ℂ → ℂ}
    (hi₁ : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * F₁ (x : ℂ)) (Set.Ioi r))
    (hi₂ : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * F₂ (x : ℂ)) (Set.Ioi r))
    (hc₁ : IntervalIntegrable (fun φ : ℝ ↦ (-Complex.I) * (r : ℂ) ^ s *
      Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
      F₁ ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) volume 0 (2 * Real.pi))
    (hc₂ : IntervalIntegrable (fun φ : ℝ ↦ (-Complex.I) * (r : ℂ) ^ s *
      Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
      F₂ ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) volume 0 (2 * Real.pi)) :
    barnesHankelIntegral r s (fun t ↦ F₁ t - F₂ t) =
      barnesHankelIntegral r s F₁ - barnesHankelIntegral r s F₂ := by
  have h1 : (∫ x in Set.Ioi r, (x : ℂ) ^ (s - 1) * (F₁ (x : ℂ) - F₂ (x : ℂ))) =
      (∫ x in Set.Ioi r, (x : ℂ) ^ (s - 1) * F₁ (x : ℂ)) -
        ∫ x in Set.Ioi r, (x : ℂ) ^ (s - 1) * F₂ (x : ℂ) := by
    rw [← MeasureTheory.integral_sub hi₁ hi₂]; congr 1; ext x; ring
  have h2 : (∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        (F₁ ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) -
          F₂ ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        F₁ ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) -
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        F₂ ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
    rw [← intervalIntegral.integral_sub hc₁ hc₂]; congr 1; ext φ; ring
  simp only [barnesHankelIntegral_def, h1, h2]; ring

private lemma norm_mul_exp_I_mul {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- General keyhole radius invariance of `barnesHankelIntegral` via Fubini's theorem
(`MeasureTheory.intervalIntegral_intervalIntegral_swap`) and the Fundamental Theorem of
Calculus on the closed annulus `[r₁, r₂] × [0, 2π]`. -/
theorem barnesHankelIntegral_eq_of_le {F : ℂ → ℂ} {r₁ r₂ : ℝ} {s : ℂ} {U : Set ℂ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (hU : IsOpen U)
    (hsub : ∀ t : ℂ, r₁ ≤ ‖t‖ → ‖t‖ ≤ r₂ → t ∈ U) (hF : DifferentiableOn ℂ F U)
    (hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * F (x : ℂ)) (Set.Ioi r₁)) :
    barnesHankelIntegral r₁ s F = barnesHankelIntegral r₂ s F := by
  let Φ : ℝ → ℝ → ℂ := fun r φ ↦ (r : ℂ) ^ s *
    Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
    F ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
  let Φr : ℝ → ℝ → ℂ := fun r φ ↦
    Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
      (s * (r : ℂ) ^ (s - 1) * F ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) +
        (r : ℂ) ^ s * Complex.exp (Complex.I * (φ : ℂ)) *
          deriv F ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
  let g : ℝ → ℝ → ℂ := fun r φ ↦ (-Complex.I) * Φr r φ
  have hz_mem : ∀ r ∈ Set.Icc r₁ r₂, ∀ φ : ℝ,
      (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∈ U := fun r hr φ ↦
    hsub _ (by rw [norm_mul_exp_I_mul (lt_of_lt_of_le hr₁ hr.1).le]; exact hr.1)
      (by rw [norm_mul_exp_I_mul (lt_of_lt_of_le hr₁ hr.1).le]; exact hr.2)
  have hpow_sub : ∀ {r : ℝ}, (r : ℂ) ≠ 0 → (r : ℂ) ^ s * (r : ℂ)⁻¹ = (r : ℂ) ^ (s - 1) :=
    fun hrc ↦ by rw [Complex.cpow_sub _ _ hrc, Complex.cpow_one, div_eq_mul_inv]
  have hΦ_r_deriv : ∀ r ∈ Set.Icc r₁ r₂, ∀ φ : ℝ,
      HasDerivAt (fun x : ℝ ↦ (-Complex.I) * Φ x φ) (g r φ) r := fun r hr φ ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s) (s * (r : ℂ) ^ (s - 1)) r := by
      simpa using ((hasDerivAt_id (r : ℂ)).cpow_const (Complex.mem_slitPlane_iff.mpr
        (Or.inl (lt_of_lt_of_le hr₁ hr.1))) (c := s)).comp_ofReal
    have hFz : HasDerivAt (fun x : ℝ ↦ F ((x : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
        (deriv F ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          (1 * Complex.exp (Complex.I * (φ : ℂ)))) r :=
      (hF.differentiableAt (hU.mem_nhds (hz_mem r hr φ))).hasDerivAt.comp r
        (Complex.ofRealCLM.hasDerivAt.mul_const _)
    exact (((hpow.mul_const _).mul hFz).const_mul (-Complex.I)).congr_deriv <| by
      simp only [g, Φr]; ring
  have hΦ_φ_deriv : ∀ r ∈ Set.Icc r₁ r₂, ∀ φ : ℝ,
      HasDerivAt (fun ψ : ℝ ↦ -(r : ℂ)⁻¹ * Φ r ψ) (g r φ) φ := fun r hr φ ↦ by
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hr₁ hr.1).ne'
    have hexp_s : HasDerivAt (fun ψ : ℝ ↦ Complex.exp (Complex.I * s * ((ψ : ℂ) - (Real.pi : ℂ))))
        (Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) * (Complex.I * s)) φ :=
      (by simpa using ((Complex.ofRealCLM.hasDerivAt).sub_const _).const_mul (Complex.I * s) :
        HasDerivAt (fun ψ : ℝ ↦ Complex.I * s * ((ψ : ℂ) - (Real.pi : ℂ))) (Complex.I * s) φ).cexp
    have hexp_φ : HasDerivAt (fun ψ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))
        ((r : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.I)) φ :=
      (by simpa using (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I :
        HasDerivAt (fun ψ : ℝ ↦ Complex.I * (ψ : ℂ)) Complex.I φ).cexp.const_mul (r : ℂ)
    have hFφ : HasDerivAt (fun ψ : ℝ ↦ F ((r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))))
        (deriv F ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((r : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.I))) φ :=
      (hF.differentiableAt (hU.mem_nhds (hz_mem r hr φ))).hasDerivAt.comp φ hexp_φ
    refine (((hexp_s.const_mul ((r : ℂ) ^ s)).mul hFφ).const_mul (-(r : ℂ)⁻¹)).congr_deriv ?_
    simp only [g, Φr]; rw [← hpow_sub hrc]; field_simp [hrc]
  have hΦ_cont_r : ∀ r ∈ Set.Icc r₁ r₂,
      ContinuousOn (fun φ : ℝ ↦ (-Complex.I) * Φ r φ) (Set.Icc 0 (2 * Real.pi)) := fun r hr ↦
    ((by fun_prop : Continuous fun φ : ℝ ↦ (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ)))).continuousOn.mul
      (hF.continuousOn.comp (by fun_prop : Continuous fun φ : ℝ ↦
        (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).continuousOn fun φ _ ↦
        hz_mem r hr φ)).congr fun φ _ ↦ by
      simp only [Φ, Pi.mul_apply, Function.comp_apply]; ring
  have hg_cont : ContinuousOn (Function.uncurry g)
      (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hz_c : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
      fun_prop
    have hpow : ∀ w : ℂ, ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ w)
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) := fun _ ↦
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.cpow_const fun p hp ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le hr₁ hp.1.1))
    exact continuousOn_const.mul <| (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * s * ((p.2 : ℂ) - (Real.pi : ℂ)))).continuousOn.mul <|
      ((continuousOn_const.mul (hpow (s - 1))).mul
        (hF.continuousOn.comp hz_c.continuousOn fun p hp ↦ hz_mem p.1 hp.1 p.2)).add
        (((hpow s).mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.2 : ℂ))).continuousOn).mul
          ((hF.deriv hU).continuousOn.comp hz_c.continuousOn fun p hp ↦ hz_mem p.1 hp.1 p.2))
  have hg_int : IntegrableOn (Function.uncurry g) (Set.uIoc r₁ r₂ ×ˢ Set.uIoc 0 (2 * Real.pi)) := by
    refine (hg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [Set.uIoc_of_le hle, Set.uIoc_of_le (by positivity)]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hLHS : (∫ r in r₁..r₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), g r φ) =
      ∫ r in r₁..r₂, (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s)) *
        ((r : ℂ) ^ (s - 1) * F (r : ℂ)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hle] at hr
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hr₁ hr.1).ne'
    have hg_φ_int : IntervalIntegrable (g r) volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable <| by
        rw [Set.uIcc_of_le (by positivity)]
        exact hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ ↦ ⟨hr, hφ⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hΦ_φ_deriv r hr φ) hg_φ_int]
    have hΦ2π : Φ r (2 * Real.pi) =
        (r : ℂ) ^ s * Complex.exp (Complex.I * ((Real.pi : ℂ) * s)) * F (r : ℂ) := by
      simp only [Φ]
      rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]; congr 1; push_cast; ring_nf
    have hΦ0 : Φ r 0 =
        (r : ℂ) ^ s * Complex.exp (-(Complex.I * ((Real.pi : ℂ) * s))) * F (r : ℂ) := by
      simp only [Φ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; congr 1; ring_nf
    have hsin : Complex.exp (Complex.I * ((Real.pi : ℂ) * s)) -
        Complex.exp (-(Complex.I * ((Real.pi : ℂ) * s))) =
        2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s) := by
      rw [Complex.sin, mul_comm Complex.I]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hΦ2π, hΦ0]
    linear_combination (-F (r : ℂ) * (Complex.exp (Complex.I * ((Real.pi : ℂ) * s)) -
      Complex.exp (-(Complex.I * ((Real.pi : ℂ) * s))))) * hpow_sub hrc -
      ((r : ℂ) ^ (s - 1) * F (r : ℂ)) * hsin
  have hRHS : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in r₁..r₂, g r φ) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * Φ r₂ φ) -
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * Φ r₁ φ := by
    rw [← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by positivity)] at hφ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hΦ_r_deriv r (by rwa [Set.uIcc_of_le hle] at hr) φ) <|
        ContinuousOn.intervalIntegrable <| by
          rw [Set.uIcc_of_le hle]
          exact hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun r hr ↦ ⟨hr, hφ⟩
    · exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by positivity)]; exact hΦ_cont_r _ (by simp [hle]))
    · exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by positivity)]; exact hΦ_cont_r _ (by simp [hle]))
  have hray_split : (∫ x in Set.Ioi r₁, (x : ℂ) ^ (s - 1) * F (x : ℂ)) =
      (∫ x in r₁..r₂, (x : ℂ) ^ (s - 1) * F (x : ℂ)) +
        ∫ x in Set.Ioi r₂, (x : ℂ) ^ (s - 1) * F (x : ℂ) := by
    have hu := MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi_same (a := r₁) (b := r₂)) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hle))
    rw [Set.Ioc_union_Ioi_eq_Ioi hle] at hu
    rw [hu, intervalIntegral.integral_of_le hle]
  have hcirc_eq : (∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * Φ r₂ φ) -
        (∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * Φ r₁ φ) =
      (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s)) *
        ∫ x in r₁..r₂, (x : ℂ) ^ (s - 1) * F (x : ℂ) := by
    rw [← hRHS, ← MeasureTheory.intervalIntegral_intervalIntegral_swap hg_int, hLHS,
      intervalIntegral.integral_const_mul]
  have hΦ_match : ∀ r : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * Φ r φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        F ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := fun r ↦
    intervalIntegral.integral_congr fun φ _ ↦ by simp only [Φ]; ring
  simp only [barnesHankelIntegral_def]
  rw [← hΦ_match r₁, ← hΦ_match r₂, hray_split, mul_add]
  linear_combination -hcirc_eq

/-- Keyhole radius invariance of `barnesHankelIntegral` for `barnesKernel ω a` on the open
punctured disk `0 < r₁ ≤ r₂ < 2 * barnesKeyholeRadius ω`. -/
theorem barnesHankelIntegral_barnesKernel_eq_of_lt {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re)
    (s : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hr₂ : r₂ < 2 * barnesKeyholeRadius ω) :
    barnesHankelIntegral r₁ s (barnesKernel ω a) =
      barnesHankelIntegral r₂ s (barnesKernel ω a) :=
  barnesHankelIntegral_eq_of_le hr₁ hle (isOpen_barnesKernelDomain ω)
    (fun _ ht1 ht2 ↦ Or.inr ⟨norm_pos_iff.mp (lt_of_lt_of_le hr₁ ht1), lt_of_le_of_lt ht2 hr₂⟩)
    (analyticOnNhd_barnesKernel hω a).differentiableOn
    (integrableOn_cpow_mul_barnesKernel hω ha s hr₁)

private lemma abs_log_le_abs_log_add_self {r x : ℝ} (hr : 0 < r) (hx : r ≤ x) :
    |Real.log x| ≤ |Real.log r| + x := by
  have hxpos : 0 < x := lt_of_lt_of_le hr hx
  rcases le_total 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    linarith [Real.log_le_sub_one_of_pos hxpos, abs_nonneg (Real.log r)]
  · rw [abs_of_nonpos (Real.log_nonpos hxpos.le hx1)]
    linarith [Real.log_le_log hr hx, neg_le_abs (Real.log r), hxpos]

/-- Entire differentiability of `s ↦ barnesHankelIntegral r s (barnesKernel ω a)` for any
radius `0 < r < 2 * barnesKeyholeRadius ω` whenever `∀ i, ω i ≠ 0` and
`0 < (barnesEffectiveOffset ω a).re`. -/
theorem differentiable_barnesHankelIntegral_barnesKernel {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re)
    {r : ℝ} (hr : 0 < r) (hr' : r < 2 * barnesKeyholeRadius ω) :
    Differentiable ℂ (fun s : ℂ ↦ barnesHankelIntegral r s (barnesKernel ω a)) := by
  simp_rw [barnesHankelIntegral_def]
  refine Differentiable.add (Differentiable.mul (by fun_prop) fun s₀ ↦ ?_) fun s₀ ↦ ?_
  · let F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ)
    let F' : ℂ → ℝ → ℂ :=
      fun s x ↦ (Real.log x : ℂ) * (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ)
    set C := (∏ i : ι, (1 - Real.exp (-|ω i| * r)))⁻¹
    set c := (barnesEffectiveOffset ω a).re
    set u₁ := min (s₀.re - 2) 0
    set u₂ := max s₀.re 0
    have hC0 : 0 ≤ C := inv_nonneg.mpr (prod_one_sub_exp_pos hω hr).le
    let bound : ℝ → ℝ := fun x ↦
      C * (|Real.log r| * r ^ u₁) * (x ^ (0 : ℝ) * Real.exp (-c * x)) +
      C * r ^ u₁ * (x ^ (1 : ℝ) * Real.exp (-c * x)) +
      C * |Real.log r| * (x ^ u₂ * Real.exp (-c * x)) +
      C * (x ^ (u₂ + 1) * Real.exp (-c * x))
    have hker_cont : ContinuousOn (fun x : ℝ ↦ barnesKernel ω a (x : ℂ)) (Set.Ioi r) :=
      (analyticOnNhd_barnesKernel hω a).continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x hx ↦ Or.inl (by simp [(lt_trans hr (Set.mem_Ioi.mp hx)).ne'])
    have hpow_cont : ∀ s : ℂ, ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (Set.Ioi r) :=
      fun _ ↦ Complex.continuous_ofReal.continuousOn.cpow_const fun x hx ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (lt_trans hr (Set.mem_Ioi.mp hx)))
    have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi r)) := fun s ↦
      ((hpow_cont s).mul hker_cont).aestronglyMeasurable measurableSet_Ioi
    have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi r)) :=
      ((ContinuousOn.mul (fun x hx ↦ (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log (lt_trans hr (Set.mem_Ioi.mp hx)).ne')).continuousWithinAt)
        (hpow_cont s₀)).mul hker_cont).aestronglyMeasurable measurableSet_Ioi
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi r)) :=
      (((((integrableOn_rpow_mul_exp_neg_mul_Ioi le_rfl ha hr).const_mul _).add
        ((integrableOn_rpow_mul_exp_neg_mul_Ioi zero_le_one ha hr).const_mul _)).add
        ((integrableOn_rpow_mul_exp_neg_mul_Ioi (le_max_right _ _) ha hr).const_mul _)).add
        ((integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) ha hr).const_mul _))
    have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioi r)),
        ∀ s ∈ Metric.closedBall s₀ 1, ‖F' s x‖ ≤ bound x := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx s hs ↦ ?_
      have hrx : r ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      have hxpos : 0 < x := lt_of_lt_of_le hr hrx
      have h1 : |s.re - s₀.re| ≤ 1 := by
        rw [← sub_re]; exact (Complex.abs_re_le_norm (s - s₀)).trans
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hs)
      have habs := abs_sub_le_iff.mp h1
      have hpow : x ^ (s.re - 1) ≤ r ^ u₁ + x ^ u₂ := rpow_le_rpow_add_rpow hr hrx
        (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith [habs.2]))
        (le_trans (by linarith [habs.1]) (le_max_left _ _))
      have hlog := abs_log_le_abs_log_add_self hr hrx
      have hker := norm_barnesKernel_ofReal_le hω a hr hrx
      have hxp : x ^ (u₂ + 1) = x ^ u₂ * x := by rw [Real.rpow_add hxpos, Real.rpow_one]
      simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re]
      calc |Real.log x| * x ^ (s.re - 1) * ‖barnesKernel ω a (x : ℂ)‖
          ≤ (|Real.log r| + x) * (r ^ u₁ + x ^ u₂) * (C * Real.exp (-c * x)) := by gcongr
        _ = bound x := by simp only [bound, hxp, Real.rpow_one, Real.rpow_zero]; ring
    have hdiff : ∀ᵐ x ∂(volume.restrict (Set.Ioi r)),
        ∀ s ∈ Metric.closedBall s₀ 1, HasDerivAt (fun z : ℂ ↦ F z x) (F' s x) s := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx s _ ↦ ?_
      have hxpos : 0 < x := lt_trans hr (Set.mem_Ioi.mp hx)
      have hd1 : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (z - 1))
          ((x : ℂ) ^ (s - 1) * Complex.log (x : ℂ) * 1) s :=
        ((hasDerivAt_id s).sub_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hxpos.ne'))
      refine (hd1.mul_const (barnesKernel ω a (x : ℂ))).congr_deriv ?_
      rw [← Complex.ofReal_log hxpos.le]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds s₀ zero_lt_one) (Eventually.of_forall hF_meas)
      (integrableOn_cpow_mul_barnesKernel hω ha s₀ hr) hF'_meas hbound hbound_int
      hdiff).2.differentiableAt
  · let G : ℂ → ℝ → ℂ := fun s φ ↦
      (-Complex.I) * (r : ℂ) ^ s * Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        barnesKernel ω a ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
    let G' : ℂ → ℝ → ℂ := fun s φ ↦
      (-Complex.I) * ((Real.log r : ℂ) + Complex.I * ((φ : ℂ) - (Real.pi : ℂ))) *
        (r : ℂ) ^ s * Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        barnesKernel ω a ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
    have hK_mem : ∀ φ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∈
        {t : ℂ | t.re ≠ 0 ∨ (t ≠ 0 ∧ ‖t‖ < 2 * barnesKeyholeRadius ω)} := fun φ ↦
      Or.inr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _),
        by rwa [norm_mul_exp_I_mul hr.le]⟩
    have hG_cont : ∀ s : ℂ, Continuous (G s) := fun s ↦
      (by fun_prop : Continuous fun φ : ℝ ↦ (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ)))).mul
        ((analyticOnNhd_barnesKernel hω a).continuousOn.comp_continuous (by fun_prop) hK_mem)
    have hG'_cont : Continuous (Function.uncurry G') := by
      have hFz := (analyticOnNhd_barnesKernel hω a).continuousOn.comp_continuous
        (by fun_prop : Continuous fun p : ℂ × ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
        fun p ↦ hK_mem p.2
      have hpow : Continuous (fun p : ℂ × ℝ ↦ (r : ℂ) ^ p.1) := continuous_const.cpow continuous_fst
        (fun _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hr))
      exact (((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (-Complex.I) * ((Real.log r : ℂ) +
        Complex.I * ((p.2 : ℂ) - (Real.pi : ℂ)))).mul hpow).mul
        (by fun_prop : Continuous fun p : ℂ × ℝ ↦
          Complex.exp (Complex.I * p.1 * ((p.2 : ℂ) - (Real.pi : ℂ))))).mul hFz
    obtain ⟨M, hM⟩ := ((isCompact_closedBall s₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hG'_cont.continuousOn
    have hbound : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc 0 (2 * Real.pi) →
        ∀ s ∈ Metric.closedBall s₀ 1, ‖G' s φ‖ ≤ M :=
      Eventually.of_forall fun φ hφ s hs ↦ hM (s, φ)
        ⟨hs, Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by positivity)] at hφ)⟩
    have hdiff : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc 0 (2 * Real.pi) →
        ∀ s ∈ Metric.closedBall s₀ 1, HasDerivAt (fun z : ℂ ↦ G z φ) (G' s φ) s :=
      Eventually.of_forall fun φ _ s _ ↦ by
        have hd1 : HasDerivAt (fun z : ℂ ↦ (r : ℂ) ^ z) ((r : ℂ) ^ s * Complex.log (r : ℂ)) s := by
          simpa using (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
        have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * z * ((φ : ℂ) - (Real.pi : ℂ)))
            (Complex.I * ((φ : ℂ) - (Real.pi : ℂ))) s := by
          simpa using ((hasDerivAt_id s).const_mul Complex.I).mul_const ((φ : ℂ) - (Real.pi : ℂ))
        refine (((hd1.const_mul (-Complex.I)).mul hlin.cexp).mul_const _).congr_deriv ?_
        rw [← Complex.ofReal_log hr.le]; ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds s₀ zero_lt_one)
      (Eventually.of_forall fun s ↦ (hG_cont s).aestronglyMeasurable)
      ((hG_cont s₀).intervalIntegrable 0 (2 * Real.pi))
      (hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      hbound intervalIntegrable_const hdiff).2.differentiableAt

/-! ### Barnes zeta function -/

/-- The multidimensional Barnes zeta function defined via the Hankel keyhole contour integral of
`barnesKernel ω a` at radius `barnesKeyholeRadius ω`. -/
noncomputable def barnesZeta {ι : Type*} [Fintype ι] (ω : ι → ℝ) (a s : ℂ) : ℂ :=
  (Complex.I * Complex.Gamma (1 - s) / (2 * (Real.pi : ℂ))) *
    barnesHankelIntegral (barnesKeyholeRadius ω) s (barnesKernel ω a)

/-- Definitional unfolding of `barnesZeta`. -/
theorem barnesZeta_def {ι : Type*} [Fintype ι] (ω : ι → ℝ) (a s : ℂ) :
    barnesZeta ω a s =
      (Complex.I * Complex.Gamma (1 - s) / (2 * (Real.pi : ℂ))) *
        barnesHankelIntegral (barnesKeyholeRadius ω) s (barnesKernel ω a) := by rfl

/-- `barnesZeta` is invariant under reindexing the frequency tuple by an equivalence. -/
theorem barnesZeta_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (ω : ι → ℝ) (a s : ℂ) (e : ι' ≃ ι) :
    barnesZeta (ω ∘ e) a s = barnesZeta ω a s := by
  simp only [barnesZeta_def, barnesKeyholeRadius_comp_equiv]
  rw [show barnesKernel (ω ∘ e) a = barnesKernel ω a from
    funext fun t ↦ barnesKernel_comp_equiv ω a t e]

/-- Frequency-reversal identity for `barnesZeta` under nonzero frequencies and positive
effective offset. -/
theorem barnesZeta_reversal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ω₁ : ι₁ → ℝ} {ω₂ : ι₂ → ℝ} (hω₁ : ∀ i, ω₁ i ≠ 0) (hω₂ : ∀ j, ω₂ j ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))).re)
    (s : ℂ) :
    barnesZeta (Sum.elim ω₁ (-ω₂)) a s =
      (-1 : ℂ) ^ Fintype.card ι₂ *
        barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ)) s := by
  let ω' := Sum.elim ω₁ (-ω₂); let ω := Sum.elim ω₁ ω₂
  let a' := a + ∑ j : ι₂, (ω₂ j : ℂ); let c : ℂ := (-1 : ℂ) ^ Fintype.card ι₂
  have hω' : ∀ i, ω' i ≠ 0 := fun | .inl i => hω₁ i | .inr j => neg_ne_zero.mpr (hω₂ j)
  have hω : ∀ i, ω i ≠ 0 := fun | .inl i => hω₁ i | .inr j => hω₂ j
  have ha' : 0 < (barnesEffectiveOffset ω' a).re := by
    simpa [ω', ω, a', barnesEffectiveOffset_sumElim_neg_eq] using ha
  let r := barnesKeyholeRadius ω; have hr : 0 < r := barnesKeyholeRadius_pos ω
  have hray : (∫ x in Set.Ioi r, (x : ℂ) ^ (s - 1) * barnesKernel ω' a (x : ℂ)) =
      c * ∫ x in Set.Ioi r, (x : ℂ) ^ (s - 1) * barnesKernel ω a' (x : ℂ) := by
    have h0 := MeasureTheory.integral_sub (integrableOn_cpow_mul_barnesKernel hω' ha' s hr)
      ((integrableOn_cpow_mul_barnesKernel hω ha s hr).const_mul c)
    rw [show (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * barnesKernel ω' a (x : ℂ) -
        c * ((x : ℂ) ^ (s - 1) * barnesKernel ω a' (x : ℂ))) = fun _ ↦ 0 from funext fun x ↦ by
      simp [ω', ω, a', c, barnesKernel_sumElim_neg]; ring, MeasureTheory.integral_zero] at h0
    rw [← MeasureTheory.integral_const_mul, sub_eq_zero.mp h0.symm]
  have hcirc : (∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        barnesKernel ω' a ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
      c * ∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        barnesKernel ω a' ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ by
      simp only [ω', ω, a', c, barnesKernel_sumElim_neg]; ring
  simp only [barnesZeta_def, barnesKeyholeRadius_sumElim_neg]
  change _ * (_ * _ + _) = c * (_ * (_ * _ + _))
  rw [show barnesKeyholeRadius (Sum.elim ω₁ ω₂) = r from rfl, hray, hcirc]; ring

/-- Frequency-reversal identity specialized to unit weights `1` on `Fin q ⊕ Fin p`
(`0 < (a + p).re`). -/
theorem barnesZeta_reversal_ones (q p : ℕ) {a : ℂ} (ha : 0 < (a + (p : ℂ)).re) (s : ℂ) :
    barnesZeta (Sum.elim (fun _ : Fin q ↦ (1 : ℝ)) (-fun _ : Fin p ↦ (1 : ℝ))) a s =
      (-1 : ℂ) ^ p * barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) (a + (p : ℂ)) s := by
  have ha' : 0 < (barnesEffectiveOffset (Sum.elim (fun _ : Fin q ↦ (1 : ℝ))
      (fun _ : Fin p ↦ (1 : ℝ))) (a + ∑ _ : Fin p, ((1 : ℝ) : ℂ))).re := by
    rw [barnesEffectiveOffset_of_nonneg (fun | .inl _ => zero_le_one | .inr _ => zero_le_one)]
    simpa using ha
  rw [barnesZeta_reversal (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) ha' s]
  have hcomp : (fun _ : Fin (q + p) ↦ (1 : ℝ)) ∘ finSumFinEquiv =
      Sum.elim (fun _ : Fin q ↦ (1 : ℝ)) (fun _ : Fin p ↦ (1 : ℝ)) := by
    ext i; cases i <;> rfl
  rw [Fintype.card_fin, show ∑ _ : Fin p, ((1 : ℝ) : ℂ) = (p : ℂ) by simp,
    ← hcomp, barnesZeta_comp_equiv]

/-- Shift-difference recurrence eliminating one frequency parameter `ω₀` via `Option.elim`. -/
theorem barnesZeta_optionElim_sub {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω) a).re)
    (ha' : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω)
      (a + (ω₀ : ℂ))).re)
    (ha₀ : 0 < (barnesEffectiveOffset ω a).re) (s : ℂ) :
    barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) a s -
        barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) (a + (ω₀ : ℂ)) s =
      barnesZeta ω a s := by
  let ω' : Option ι → ℝ := fun i ↦ Option.elim i ω₀ ω
  have hω' : ∀ i : Option ι, ω' i ≠ 0 := fun i ↦ Option.casesOn i hω₀ hω
  set r' := barnesKeyholeRadius ω'
  have hr' : 0 < r' := barnesKeyholeRadius_pos ω'
  have hcont : ∀ b : ℂ, IntervalIntegrable (fun φ : ℝ ↦ (-Complex.I) * (r' : ℂ) ^ s *
      Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
      barnesKernel ω' b ((r' : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) volume 0
      (2 * Real.pi) := fun b ↦ by
    have hz : Continuous fun φ : ℝ ↦ (r' : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by fun_prop
    exact ((by fun_prop : Continuous fun φ : ℝ ↦ (-Complex.I) * (r' : ℂ) ^ s *
      Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ)))).mul
      ((analyticOnNhd_barnesKernel hω' b).continuousOn.comp_continuous hz fun φ ↦
        Or.inr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr'.ne') (Complex.exp_ne_zero _), by
          rw [norm_mul_exp_I_mul hr'.le]; exact lt_two_mul_self hr'⟩)).intervalIntegrable _ _
  have hsub := barnesHankelIntegral_sub (integrableOn_cpow_mul_barnesKernel hω' ha s hr')
    (integrableOn_cpow_mul_barnesKernel hω' ha' s hr') (hcont a) (hcont (a + (ω₀ : ℂ)))
  have hray_eq : (∫ x in Set.Ioi r', (x : ℂ) ^ (s - 1) *
        (barnesKernel ω' a (x : ℂ) - barnesKernel ω' (a + (ω₀ : ℂ)) (x : ℂ))) =
      ∫ x in Set.Ioi r', (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hne : 1 - Complex.exp (-(ω₀ : ℂ) * (x : ℂ)) ≠ 0 := fun heq ↦ by
      have hnorm : ‖Complex.exp (-(ω₀ : ℂ) * (x : ℂ))‖ = 1 := by
        rw [(sub_eq_zero.mp heq).symm, norm_one]
      simp only [Complex.norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero, Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero] at hnorm
      exact hnorm.elim hω₀ (lt_trans hr' hx).ne'
    rw [barnesKernel_optionElim_sub ω hne]
  have hcirc_eq : (∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r' : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        (barnesKernel ω' a ((r' : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) -
          barnesKernel ω' (a + (ω₀ : ℂ)) ((r' : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r' : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        barnesKernel ω a ((r' : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have ht₀ : (r' : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr'.ne') (Complex.exp_ne_zero _)
    have hlt_t : ‖(r' : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ < 2 * Real.pi / |ω₀| := by
      rw [norm_mul_exp_I_mul hr'.le]
      refine lt_of_lt_of_le (lt_two_mul_self hr') ?_
      rw [show r' = barnesKeyholeRadius ω' from rfl, barnesKeyholeRadius_def, mul_div_assoc']
      refine div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hω₀) ?_
      have hsum : 0 ≤ ∑ i : ι, |ω i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)
      simp only [ω', Fintype.sum_option, Option.elim_none, Option.elim_some]; linarith
    rw [barnesKernel_optionElim_sub ω (one_sub_exp_ne_zero_of_norm_lt hω₀ ht₀ hlt_t)]
  simp only [barnesZeta_def]
  rw [← mul_sub, ← hsub, barnesHankelIntegral_def, hray_eq, hcirc_eq, ← barnesHankelIntegral_def,
    barnesHankelIntegral_barnesKernel_eq_of_lt hω ha₀ s hr'
      (barnesKeyholeRadius_optionElim_le ω ω₀) (lt_two_mul_self (barnesKeyholeRadius_pos ω))]

/-- Shift-difference recurrence for the unit-weight Barnes zeta function of dimension `d + 1`. -/
theorem barnesZeta_unit_succ_sub (d : ℕ) {a : ℂ} (ha : 0 < a.re) (s : ℂ) :
    barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) a s -
        barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) (a + 1) s =
      barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a s := by
  let ω' : Option (Fin d) → ℝ := fun i ↦ Option.elim i 1 fun _ ↦ 1
  have hcomp : (fun _ : Fin (d + 1) ↦ (1 : ℝ)) = ω' ∘ finSuccEquiv d := by
    ext i; simp only [Function.comp_apply, ω']; cases finSuccEquiv d i <;> rfl
  rw [hcomp, barnesZeta_comp_equiv, barnesZeta_comp_equiv]
  have ha' : 0 < (a + ((1 : ℝ) : ℂ)).re := by simpa using add_pos ha zero_lt_one
  have hnn : ∀ i : Option (Fin d), 0 ≤ ω' i := fun i ↦ by cases i <;> simp [ω']
  simpa using barnesZeta_optionElim_sub (ω := fun _ : Fin d ↦ (1 : ℝ)) (ω₀ := 1) (a := a)
    (fun _ ↦ one_ne_zero) one_ne_zero (by rwa [barnesEffectiveOffset_of_nonneg hnn])
    (by rwa [barnesEffectiveOffset_of_nonneg hnn])
    (by rwa [barnesEffectiveOffset_of_nonneg (fun _ ↦ zero_le_one)]) s

/-- The domain `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)}` away from positive integers is open. -/
theorem isOpen_barnesZetaDomain :
    IsOpen {s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)} := by
  refine isOpen_iff_mem_nhds.mpr fun s hs ↦ ?_
  let N : ℕ := Nat.ceil ‖s‖ + 1
  let S : Set ℂ := Metric.ball s 1 ∩ ⋂ n ∈ Finset.Icc 1 N, {(n : ℂ)}ᶜ
  refine mem_nhds_iff.mpr ⟨S, fun z ⟨hzb, hzi⟩ n hn heq ↦ ?_,
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ ↦ isOpen_compl_singleton),
    ⟨Metric.mem_ball_self zero_lt_one,
      Set.mem_iInter₂.mpr fun n hn ↦ hs n (Finset.mem_Icc.mp hn).1⟩⟩
  have h1 : ‖(n : ℂ)‖ < ‖s‖ + 1 := by
    rw [← heq]
    calc ‖z‖ ≤ ‖s‖ + ‖z - s‖ := by simpa using norm_add_le s (z - s)
      _ < ‖s‖ + 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
  rw [Complex.norm_natCast] at h1
  have hle : n ≤ N := by exact_mod_cast (show (n : ℝ) ≤ N by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil ‖s‖])
  exact (Set.mem_iInter₂.mp hzi n (Finset.mem_Icc.mpr ⟨hn, hle⟩)) heq

/-- Complex differentiability of `s ↦ barnesZeta ω a s` away from `{1, 2, ...}`. -/
theorem differentiableAt_barnesZeta {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {a s : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    DifferentiableAt ℂ (barnesZeta ω a) s := by
  rw [show barnesZeta ω a = fun z ↦ (Complex.I * Complex.Gamma (1 - z) / (2 * (Real.pi : ℂ))) *
      barnesHankelIntegral (barnesKeyholeRadius ω) z (barnesKernel ω a) from
    funext (barnesZeta_def ω a)]
  have hg : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - z)) s :=
    (Complex.differentiableAt_Gamma (1 - s) fun m hm ↦
      hs (m + 1) (Nat.succ_pos m) (by push_cast; linear_combination -hm)).comp s
      ((differentiableAt_const 1).sub differentiableAt_id)
  exact ((hg.const_mul Complex.I).div_const (2 * (Real.pi : ℂ))).mul
    (differentiable_barnesHankelIntegral_barnesKernel hω ha (barnesKeyholeRadius_pos ω)
      (lt_two_mul_self (barnesKeyholeRadius_pos ω)) s)

/-- `barnesZeta ω a` is complex-differentiable on the half-plane `{s : ℂ | s.re < 1}`. -/
theorem differentiableOn_barnesZeta_lt_one {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re) :
    DifferentiableOn ℂ (barnesZeta ω a) {s : ℂ | s.re < 1} := fun s hs ↦
  (differentiableAt_barnesZeta hω ha fun n hn heq ↦ by
    have hre : (s : ℂ).re = (n : ℝ) := by simp [heq]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [show s.re < 1 from hs]).differentiableWithinAt

/-- `barnesZeta ω a` is analytic on `{s : ℂ | s.re < 1}`. -/
theorem analyticOnNhd_barnesZeta_lt_one {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re) :
    AnalyticOnNhd ℂ (barnesZeta ω a) {s : ℂ | s.re < 1} :=
  (differentiableOn_barnesZeta_lt_one hω ha).analyticOnNhd (Complex.isOpen_re_lt 1)

/-- `barnesZeta ω a` is analytic on `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)}`. -/
theorem analyticOnNhd_barnesZeta_of_ne_nat {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re) :
    AnalyticOnNhd ℂ (barnesZeta ω a) {s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs ↦ (differentiableAt_barnesZeta hω ha hs).differentiableWithinAt)
    isOpen_barnesZetaDomain

private lemma integral_cpow_mul_exp_neg_mul_Ioi_complex {s w : ℂ}
    (hs : 0 < s.re) (hw : 0 < w.re) :
    (∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s - 1) * Complex.exp (-w * (x : ℂ))) =
      w ^ (-s) * Complex.Gamma s := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let K : ℂ → ℝ → ℂ := fun z x ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-z * (x : ℂ))
  let F : ℂ → ℂ := fun z ↦ ∫ x : ℝ, K z x ∂μ
  let G : ℂ → ℂ := fun z ↦ z ^ (-s) * Complex.Gamma s
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (K z) μ := fun z ↦
    ((Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : 0 < x) ↦
      Or.inl (by simpa using hx)).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := fun w₀ hw₀ ↦ by
    let S : Set ℂ := {z : ℂ | w₀.re / 2 < z.re}
    let F' : ℂ → ℝ → ℂ := fun z x ↦ -(x : ℂ) ^ s * Complex.exp (-z * (x : ℂ))
    have hint₀ : Integrable (K w₀) μ := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hw₀).mono' (hmeas w₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      simp [K, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, mul_re]
    have hmeas' : AEStronglyMeasurable (F' w₀) μ :=
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : 0 < x) ↦
        Or.inl (by simpa using hx)).neg.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
    have hderiv_le : ∀ᵐ x ∂μ, ∀ z ∈ S,
        ‖F' z x‖ ≤ x ^ ((s.re + 1) - 1) * Real.exp (-(w₀.re / 2 * x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z hz
      simp only [F', norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx,
        Complex.norm_exp, add_sub_cancel_right, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [show w₀.re / 2 < z.re from hz])) (Real.rpow_pos_of_pos hx s.re).le
    have hderiv : ∀ᵐ x ∂μ, ∀ z ∈ S, HasDerivAt (fun z : ℂ ↦ K z x) (F' z x) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z _
      have hlin : HasDerivAt (fun y : ℂ ↦ -y * (x : ℂ)) (-(x : ℂ)) z :=
        ((hasDerivAt_id z).neg.mul_const (x : ℂ)).congr_deriv (by ring)
      refine (hlin.cexp.const_mul ((x : ℂ) ^ (s - 1))).congr_deriv ?_
      have hpow : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ s := by
        nth_rw 2 [← Complex.cpow_one (x : ℂ)]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), sub_add_cancel]
      simp only [F']; linear_combination -Complex.exp (-z * (x : ℂ)) * hpow
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := F')
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hw₀))
      (Eventually.of_forall hmeas) hint₀ hmeas' hderiv_le
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (half_pos hw₀))
      hderiv).2.differentiableAt.differentiableWithinAt
  have hreal : ∀ r : ℝ, 0 < r → F r = G r := fun r hr ↦ by
    simp only [F, G, K, μ]
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul],
      Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr, one_div, Complex.cpow_neg,
      Complex.inv_cpow_eq_ite]
    simp [Complex.arg_ofReal_of_nonneg hr.le, Real.pi_ne_zero.symm]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto 1).comp h1, Eventually.of_forall fun n ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← Complex.ofReal_one,
          Complex.ofReal_inj]
        exact (lt_add_of_pos_right 1 (by positivity)).ne'⟩
    exact htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by positivity))
  exact (hF_diff.analyticOnNhd (Complex.isOpen_re_gt 0)).eqOn_of_preconnected_of_frequently_eq
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ ((differentiableAt_id.cpow_const
      (Or.inl hz)).mul_const (Complex.Gamma s)).differentiableWithinAt)
      (Complex.isOpen_re_gt 0)) (convex_halfSpace_re_gt 0).isPreconnected (by simp) hfreq hw

private lemma norm_barnesKernel_le_of_pos_of_norm_le {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) (a : ℂ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 2 * barnesKeyholeRadius ω ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ ≤ r₀ →
        ‖barnesKernel ω a t‖ ≤ C * ‖t‖ ^ (-(Fintype.card ι : ℝ)) := by
  let r₀ : ℝ := min (1 / (2 * (∑ i : ι, |ω i| + 1))) (barnesKeyholeRadius ω)
  have hden_pos : 0 < ∑ i : ι, |ω i| + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)) zero_lt_one
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (barnesKeyholeRadius_pos ω)
  let C : ℝ := Real.exp (‖a‖ * r₀) * (∏ i : ι, (ω i / 2))⁻¹
  refine ⟨r₀, hr₀_pos, lt_of_le_of_lt (min_le_right _ _)
      (lt_two_mul_self (barnesKeyholeRadius_pos ω)),
    C, mul_pos (Real.exp_pos _) (inv_pos.mpr (Finset.prod_pos fun i _ ↦ half_pos (hω i))),
    fun t ht_pos ht_le ↦ ?_⟩
  have hfac : ∀ i : ι, ω i / 2 * ‖t‖ ≤ ‖1 - Complex.exp (-(ω i : ℂ) * t)‖ := fun i ↦ by
    set w := -(ω i : ℂ) * t
    have hw_norm : ‖w‖ = ω i * ‖t‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hω i).le]
    have hω_le : ω i ≤ ∑ j : ι, |ω j| + 1 := le_trans (le_abs_self (ω i)) <| le_trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω j)) (Finset.mem_univ i)) (by linarith)
    have hw_half : ‖w‖ ≤ 1 / 2 := by
      rw [hw_norm]
      calc ω i * ‖t‖ ≤ (∑ j : ι, |ω j| + 1) * r₀ :=
            mul_le_mul hω_le ht_le (norm_nonneg t) hden_pos.le
        _ ≤ (∑ j : ι, |ω j| + 1) * (1 / (2 * (∑ j : ι, |ω j| + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hden_pos.le
        _ = 1 / 2 := by field_simp [hden_pos.ne']
    have hquad := Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖w‖ ≤ 1)
    have htri : ‖w‖ ≤ ‖1 - Complex.exp w‖ + ‖Complex.exp w - 1 - w‖ := by
      rw [norm_sub_rev (1 : ℂ)]
      calc ‖w‖ = ‖(Complex.exp w - 1) - (Complex.exp w - 1 - w)‖ := by congr 1; ring
        _ ≤ ‖Complex.exp w - 1‖ + ‖Complex.exp w - 1 - w‖ := norm_sub_le _ _
    have hsq : ‖w‖ ^ 2 ≤ 1 / 2 * ‖w‖ := by nlinarith [norm_nonneg w]
    linarith [hw_norm]
  have hprod_le : (∏ i : ι, (ω i / 2)) * ‖t‖ ^ (Fintype.card ι : ℝ) ≤
      ‖∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * t))‖ := by
    rw [Real.rpow_natCast, ← Finset.card_univ (α := ι), ← Finset.prod_const,
      ← Finset.prod_mul_distrib, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (half_pos (hω i)).le (norm_nonneg t))
      fun i _ ↦ hfac i
  have hnum : ‖Complex.exp (-a * t)‖ ≤ Real.exp (‖a‖ * r₀) := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr <| (Complex.re_le_norm _).trans <| by
      rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_left ht_le (norm_nonneg a)
  rw [barnesKernel_def, norm_div]
  calc ‖Complex.exp (-a * t)‖ / ‖∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * t))‖
      ≤ Real.exp (‖a‖ * r₀) / ((∏ i : ι, (ω i / 2)) * ‖t‖ ^ (Fintype.card ι : ℝ)) :=
        div_le_div₀ (Real.exp_pos _).le hnum
          (mul_pos (Finset.prod_pos fun i _ ↦ half_pos (hω i)) (Real.rpow_pos_of_pos ht_pos _))
          hprod_le
    _ = C * ‖t‖ ^ (-(Fintype.card ι : ℝ)) := by
        dsimp only [C]; rw [Real.rpow_neg (norm_nonneg t), div_eq_mul_inv, mul_inv, mul_assoc]

private lemma barnesHankelIntegral_eq_ray_of_pos {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) {a s : ℂ} (ha : 0 < a.re) (hsre : (Fintype.card ι : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ)) (Set.Ioi 0) ∧
      barnesHankelIntegral (barnesKeyholeRadius ω) s (barnesKernel ω a) =
        (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s)) *
          ∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ) := by
  obtain ⟨r₀, hr₀, _, C, _, hker⟩ := norm_barnesKernel_le_of_pos_of_norm_le hω a
  let f : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ)
  have hω_ne : ∀ i, ω i ≠ 0 := fun i ↦ (hω i).ne'
  have ha_eff : 0 < (barnesEffectiveOffset ω a).re := by
    rwa [barnesEffectiveOffset_of_nonneg (fun i ↦ (hω i).le)]
  have hf_Ioc : IntegrableOn f (Set.Ioc 0 r₀) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ C * x ^ (s.re - 1 - (Fintype.card ι : ℝ)))
        (Set.Ioc 0 r₀) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < s.re - 1 - (Fintype.card ι : ℝ)))).const_mul C
    refine hdom.mono' (((Complex.continuous_ofReal.continuousOn.cpow_const
      fun x (hx : x ∈ Set.Ioc 0 r₀) ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hx.1)).mul
      ((analyticOnNhd_barnesKernel hω_ne a).continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x (hx : x ∈ Set.Ioc 0 r₀) ↦ Or.inl (by simp [hx.1.ne']))).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x (hx : x ∈ Set.Ioc 0 r₀)
    have hx_norm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    have hkx := hker (x : ℂ) (by rw [hx_norm]; exact hx.1) (by rw [hx_norm]; exact hx.2)
    rw [hx_norm] at hkx
    simp only [f, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, one_re]
    calc x ^ (s.re - 1) * ‖barnesKernel ω a (x : ℂ)‖
        ≤ x ^ (s.re - 1) * (C * x ^ (-(Fintype.card ι : ℝ))) :=
          mul_le_mul_of_nonneg_left hkx (Real.rpow_pos_of_pos hx.1 _).le
      _ = C * x ^ (s.re - 1 - (Fintype.card ι : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add hx.1, ← sub_eq_add_neg]
  have hf_Ioi : IntegrableOn f (Set.Ioi 0) :=
    (hf_Ioc.union (integrableOn_cpow_mul_barnesKernel hω_ne ha_eff s hr₀)).mono_set
      (by rw [Set.Ioc_union_Ioi_eq_Ioi hr₀.le])
  refine ⟨hf_Ioi, ?_⟩
  have hmem_gt : ∀ {u : ℝ}, 0 < u → Set.Ioo 0 u ∈ 𝓝[>] (0 : ℝ) := fun hu ↦
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨_, hu, Set.Subset.rfl⟩
  have hIoc_zero : Tendsto (fun r : ℝ ↦ ∫ x in Set.Ioc 0 r, f x) (𝓝[>] 0) (𝓝 0) := by
    have hvol : Tendsto (fun r : ℝ ↦ (volume.restrict (Set.Ioi 0)) (Set.Ioc 0 r))
        (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (ENNReal.tendsto_ofReal (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [ENNReal.ofReal_zero] at h
      refine ht0.congr' (eventually_mem_nhdsWithin.mono fun r _ ↦ ?_)
      dsimp only
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
    refine (hf_Ioi.integrable.tendsto_setIntegral_nhds_zero hvol).congr'
      (eventually_mem_nhdsWithin.mono fun r _ ↦ ?_)
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
  have hray_lim : Tendsto (fun r ↦ ∫ x in Set.Ioi r, f x) (𝓝[>] 0) (𝓝 (∫ x in Set.Ioi 0, f x)) := by
    refine Tendsto.congr' ?_ (by simpa using
      (tendsto_const_nhds (x := ∫ x : ℝ in Set.Ioi 0, f x)).sub hIoc_zero)
    filter_upwards [eventually_mem_nhdsWithin] with r (hr : 0 < r)
    have hu := MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := 0) (b := r))
      measurableSet_Ioi (hf_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hf_Ioi.mono_set (Set.Ioi_subset_Ioi hr.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hr.le] at hu; linear_combination hu
  let cint : ℝ → ℂ := fun r ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * (r : ℂ) ^ s *
    Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
    barnesKernel ω a ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
  have hcint_lim : Tendsto cint (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ (s.re - (Fintype.card ι : ℝ))) :=
      Real.continuous_rpow_const (by linarith)
    have hz : (0 : ℝ) ^ (s.re - (Fintype.card ι : ℝ)) = 0 := Real.zero_rpow (by linarith)
    have hrpow : Tendsto (fun r : ℝ ↦ 2 * Real.pi * (C * Real.exp (|s.im| * Real.pi)) *
        r ^ (s.re - (Fintype.card ι : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa [hz] using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
        (2 * Real.pi * (C * Real.exp (|s.im| * Real.pi)))
    refine squeeze_zero_norm' ?_ hrpow
    filter_upwards [hmem_gt hr₀] with r hr
    have hbd : ∀ φ ∈ Set.uIoc 0 (2 * Real.pi), ‖(-Complex.I) * (r : ℂ) ^ s *
        Complex.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))) *
        barnesKernel ω a ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤
        C * Real.exp (|s.im| * Real.pi) * r ^ (s.re - (Fintype.card ι : ℝ)) := fun φ hφ ↦ by
      rw [Set.uIoc_of_le (by positivity)] at hφ
      have hnt := norm_mul_exp_I_mul hr.1.le φ
      have hker_r := hker ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
        (by rw [hnt]; exact hr.1) (by rw [hnt]; exact hr.2.le)
      rw [hnt] at hker_r
      have hexp_re : (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))).re ≤ |s.im| * Real.pi := by
        rw [show (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))).re = -s.im * (φ - Real.pi) by
          simp [mul_re]]
        have h2 : |φ - Real.pi| ≤ Real.pi := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        calc -s.im * (φ - Real.pi) ≤ |-s.im * (φ - Real.pi)| := le_abs_self _
          _ = |s.im| * |φ - Real.pi| := by rw [abs_mul, abs_neg]
          _ ≤ |s.im| * Real.pi := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      calc _ = r ^ s.re * Real.exp (Complex.I * s * ((φ : ℂ) - (Real.pi : ℂ))).re *
              ‖barnesKernel ω a ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ := by
            simp [Complex.norm_cpow_eq_rpow_re_of_pos hr.1, Complex.norm_exp]
        _ ≤ r ^ s.re * Real.exp (|s.im| * Real.pi) * (C * r ^ (-(Fintype.card ι : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_re)
              (Real.rpow_pos_of_pos hr.1 _).le) hker_r (norm_nonneg _)
              (mul_nonneg (Real.rpow_pos_of_pos hr.1 _).le (Real.exp_pos _).le)
        _ = C * Real.exp (|s.im| * Real.pi) * r ^ (s.re - (Fintype.card ι : ℝ)) := by
            rw [mul_comm C, ← mul_assoc, mul_right_comm (r ^ s.re), ← Real.rpow_add hr.1,
              sub_eq_add_neg]; ring
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hi; exact hi.trans_eq (by ring)
  have hlim : Tendsto (fun r : ℝ ↦ barnesHankelIntegral r s (barnesKernel ω a)) (𝓝[>] 0)
      (𝓝 ((-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s)) * ∫ x : ℝ in Set.Ioi 0, f x)) := by
    rw [show (fun r : ℝ ↦ barnesHankelIntegral r s (barnesKernel ω a)) =
        fun r ↦ (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s)) * (∫ x in Set.Ioi r, f x) +
          cint r from funext fun r ↦ barnesHankelIntegral_def r s (barnesKernel ω a)]
    simpa using (hray_lim.const_mul (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s))).add
      hcint_lim
  have hev_eq : (fun r : ℝ ↦ barnesHankelIntegral r s (barnesKernel ω a)) =ᶠ[𝓝[>] 0]
      fun _ ↦ barnesHankelIntegral (barnesKeyholeRadius ω) s (barnesKernel ω a) := by
    filter_upwards [hmem_gt (lt_min hr₀ (barnesKeyholeRadius_pos ω))] with r hr
    exact barnesHankelIntegral_barnesKernel_eq_of_lt hω_ne ha_eff s hr.1
      (le_of_lt (lt_of_lt_of_le hr.2 (min_le_right _ _)))
      (lt_two_mul_self (barnesKeyholeRadius_pos ω))
  exact (tendsto_nhds_unique (hlim.congr' hev_eq) tendsto_const_nhds).symm

private lemma summable_barnes_real_rpow {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) {a p : ℝ} (ha : 0 < a) (hp : (Fintype.card ι : ℝ) < p) :
    Summable fun n : ι → ℕ ↦ (a + ∑ i : ι, (n i : ℝ) * ω i) ^ (-p) := by
  rcases isEmpty_or_nonempty ι with hE | _
  · have : Subsingleton (ι → ℕ) := ⟨fun f g ↦ funext fun i ↦ hE.elim i⟩
    exact ⟨_, hasSum_single (fun i ↦ hE.elim i) fun n hn ↦ absurd (Subsingleton.elim n _) hn⟩
  let d : ℕ := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let q : ℝ := p / d
  have hq1 : 1 < q := (one_lt_div hd_real).mpr hp
  let g : ι → ℕ → ℝ := fun i k ↦ (a / d + (k : ℝ) * ω i) ^ (-q)
  have hg_nn : ∀ i k, 0 ≤ g i k := fun i k ↦ Real.rpow_nonneg
    (add_nonneg (div_nonneg ha.le (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (hω i).le)) _
  have hg_sum : ∀ i : ι, Summable (g i) := fun i ↦ by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k ↦ hg_nn i (k + 1)) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hq1)).mul_left ((ω i) ^ (-q)))
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    calc g i (k + 1) ≤ (ω i * ((k + 1 : ℕ) : ℝ)) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (hω i) hk_pos)
            (by have := div_pos ha hd_real; push_cast; linarith) (by linarith)
      _ = (ω i) ^ (-q) * (((k + 1 : ℕ) : ℝ) ^ q)⁻¹ := by
          rw [Real.mul_rpow (hω i).le hk_pos.le, Real.rpow_neg hk_pos.le]
  have hprod_sum : Summable fun n : ι → ℕ ↦ ∏ i : ι, g i (n i) :=
    (TauCeti.summable_norm_prod_of_summable_norm (f := g) fun i ↦ by
      simpa [Real.norm_of_nonneg (hg_nn i _)] using hg_sum i).congr fun n ↦
        Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hg_nn i (n i))
  have hsum_nn : ∀ n : ι → ℕ, 0 ≤ a + ∑ j : ι, (n j : ℝ) * ω j := fun n ↦
    add_nonneg ha.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hω j).le)
  refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hsum_nn n) _) (fun n ↦ ?_) hprod_sum
  have hsum_pos : 0 < a + ∑ j : ι, (n j : ℝ) * ω j := add_pos_of_pos_of_nonneg ha
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hω j).le)
  have hterm : ∀ i : ι, (a + ∑ j : ι, (n j : ℝ) * ω j) ^ (-q) ≤ g i (n i) := fun i ↦ by
    have had : a / d ≤ a := div_le_self ha.le (by exact_mod_cast Nat.succ_le_of_lt hd_pos)
    have hle_j : (n i : ℝ) * ω i ≤ ∑ j : ι, (n j : ℝ) * ω j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hω j).le) (Finset.mem_univ i)
    exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg (div_pos ha hd_real)
      (mul_nonneg (Nat.cast_nonneg _) (hω i).le)) (by linarith) (by linarith)
  calc (a + ∑ j : ι, (n j : ℝ) * ω j) ^ (-p)
      = ((a + ∑ j : ι, (n j : ℝ) * ω j) ^ (-q)) ^ (d : ℝ) := by
        dsimp only [q]
        rw [← Real.rpow_mul hsum_pos.le, ← neg_div, div_mul_cancel₀ _ hd_real.ne']
    _ = ∏ _ : ι, (a + ∑ j : ι, (n j : ℝ) * ω j) ^ (-q) := by
        rw [Real.rpow_natCast, Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ i : ι, g i (n i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hsum_pos.le _) fun i _ ↦ hterm i

/-- Mellin integral representation of `barnesZeta ω a s` for positive frequencies `ω` when
`(Fintype.card ι : ℝ) < s.re` and `s ∉ ℤ_{\ge 1}`. -/
theorem barnesZeta_eq_mellin_of_pos {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    {a s : ℂ} (ha : 0 < a.re) (hsre : (Fintype.card ι : ℝ) < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ω a s = (Complex.Gamma s)⁻¹ *
      ∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ) := by
  have hs_pos : 0 < s.re := lt_of_le_of_lt (Nat.cast_nonneg _) hsre
  obtain ⟨_, hhankel⟩ := barnesHankelIntegral_eq_ray_of_pos hω ha hsre
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    have hsk : s = (k : ℂ) := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by simpa [mul_comm] using hk)
    have hk_pos : 0 < k := by exact_mod_cast (by simpa [hsk] using hs_pos : (0 : ℝ) < k)
    exact hs k.toNat (by omega)
      (by rw [hsk]; norm_cast; exact (Int.toNat_of_nonneg hk_pos.le).symm)
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hpref : (Complex.I * Complex.Gamma (1 - s) / (2 * (Real.pi : ℂ))) *
      (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * s)) = (Complex.Gamma s)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : Complex.Gamma (1 - s) * Complex.sin (↑Real.pi * s) =
        (↑Real.pi : ℂ) * (Complex.Gamma s)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hGamma_ne, mul_comm _ (Complex.Gamma s), ← mul_assoc,
        Complex.Gamma_mul_Gamma_one_sub s, div_mul_cancel₀ _ hsin_ne]
    calc _ = -(Complex.I ^ 2) * (Complex.Gamma (1 - s) * Complex.sin (↑Real.pi * s)) /
          (Real.pi : ℂ) := by ring
      _ = (Complex.Gamma s)⁻¹ := by rw [Complex.I_sq, h1]; field_simp [hpi]
  rw [barnesZeta_def, hhankel, ← mul_assoc, hpref]

/-- Convergent multi-series representation of `barnesZeta ω a s` for positive frequencies `ω`
when `(Fintype.card ι : ℝ) < s.re`. -/
theorem hasSum_barnesZeta_of_pos {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    {a s : ℂ} (ha : 0 < a.re) (hsre : (Fintype.card ι : ℝ) < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    HasSum (fun n : ι → ℕ ↦ (a + ∑ i : ι, (n i : ℂ) * (ω i : ℂ)) ^ (-s))
      (barnesZeta ω a s) := by
  have hs_pos : 0 < s.re := lt_of_le_of_lt (Nat.cast_nonneg _) hsre
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hzeta_int := barnesZeta_eq_mellin_of_pos hω ha hsre hs
  let w : (ι → ℕ) → ℂ := fun n ↦ a + ∑ i : ι, (n i : ℂ) * (ω i : ℂ)
  have hw_re : ∀ n : ι → ℕ, (w n).re = a.re + ∑ i : ι, (n i : ℝ) * ω i := fun n ↦ by
    simp [w, Complex.re_sum]
  have hw_pos : ∀ n : ι → ℕ, 0 < (w n).re := fun n ↦ by
    rw [hw_re]; exact add_pos_of_pos_of_nonneg ha
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hω i).le)
  let F : (ι → ℕ) → ℝ → ℂ := fun n x ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-w n * (x : ℂ))
  have hF_int : ∀ n : ι → ℕ, Integrable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs_pos (hw_pos n)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : 0 < x) ↦
        Or.inl (by simpa using hx)).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      simp [F, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, mul_re]
  have hF_norm_int : ∀ n : ι → ℕ,
      ∫ x in Set.Ioi 0, ‖F n x‖ = (w n).re ^ (-s.re) * Real.Gamma s.re := fun n ↦ by
    have hcongr : (∫ x in Set.Ioi 0, ‖F n x‖) =
        ∫ x in Set.Ioi 0, x ^ (s.re - 1) * Real.exp (-((w n).re * x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        simp [F, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, mul_re]
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hs_pos (hw_pos n), one_div,
      Real.inv_rpow (hw_pos n).le, Real.rpow_neg (hw_pos n).le]
  have hF_sum_norm : Summable fun n : ι → ℕ ↦ ∫ x in Set.Ioi 0, ‖F n x‖ := by
    simp_rw [hF_norm_int, hw_re]
    exact (summable_barnes_real_rpow hω ha hsre).mul_right (Real.Gamma s.re)
  have hF_tsum_pt : ∀ x ∈ Set.Ioi (0 : ℝ),
      ∑' n : ι → ℕ, F n x = (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ) := fun x hx ↦ by
    have hr : ∀ i : ι, ‖Complex.exp (-(ω i : ℂ) * (x : ℂ))‖ < 1 := fun i ↦ by
      simp [Complex.norm_exp, mul_re, mul_pos (hω i) hx]
    have hprod_eq : ∀ n : ι → ℕ, ((x : ℂ) ^ (s - 1) * Complex.exp (-a * (x : ℂ))) *
        (∏ i : ι, (Complex.exp (-(ω i : ℂ) * (x : ℂ))) ^ n i) = F n x := fun n ↦ by
      have hexp : ∏ i : ι, (Complex.exp (-(ω i : ℂ) * (x : ℂ))) ^ n i =
          Complex.exp (-(∑ i : ι, (n i : ℂ) * (ω i : ℂ)) * (x : ℂ)) := by
        simp_rw [← Complex.exp_natCast_mul]; rw [← Complex.exp_sum]
        congr 1; simp only [← Finset.sum_neg_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, mul_assoc, ← Complex.exp_add]; congr 2; simp only [w]; ring
    have hker_eq : ((x : ℂ) ^ (s - 1) * Complex.exp (-a * (x : ℂ))) *
        (∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * (x : ℂ)))⁻¹) =
        (x : ℂ) ^ (s - 1) * barnesKernel ω a (x : ℂ) := by
      rw [barnesKernel_def, div_eq_mul_inv, Finset.prod_inv_distrib, mul_assoc]
    rw [← hker_eq, ← ((TauCeti.hasSum_prod_geometric_of_norm_lt_one hr).mul_left _).tsum_eq]
    exact tsum_congr fun n ↦ (hprod_eq n).symm
  have htsum_eq : barnesZeta ω a s = ∑' n : ι → ℕ, (w n) ^ (-s) := by
    have hLHS : ∑' n : ι → ℕ, (∫ x in Set.Ioi 0, F n x) =
        (∑' n : ι → ℕ, (w n) ^ (-s)) * Complex.Gamma s := by
      rw [tsum_congr fun n ↦ integral_cpow_mul_exp_neg_mul_Ioi_complex hs_pos (hw_pos n),
        tsum_mul_right]
    rw [hzeta_int, ← setIntegral_congr_fun measurableSet_Ioi hF_tsum_pt,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm, hLHS,
      mul_comm, mul_assoc, mul_inv_cancel₀ hGamma_ne, mul_one]
  have hsum : Summable fun n : ι → ℕ ↦ (w n) ^ (-s) := by
    refine Summable.of_norm_bounded ((summable_barnes_real_rpow hω ha hsre).mul_left
      (Real.exp (|s.im| * (Real.pi / 2)))) fun n ↦ ?_
    have harg : |(w n).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hw_pos n))
    have hcpow := Complex.norm_cpow_le (w n) (-s)
    rw [neg_re, div_eq_mul_inv, ← Real.exp_neg] at hcpow
    calc ‖(w n) ^ (-s)‖ ≤ ‖w n‖ ^ (-s.re) * Real.exp (-(w n).arg * (-s).im) := by
          simpa [neg_mul] using hcpow
      _ ≤ (w n).re ^ (-s.re) * Real.exp (|s.im| * (Real.pi / 2)) := by
          refine mul_le_mul
            (Real.rpow_le_rpow_of_nonpos (hw_pos n) (Complex.re_le_norm _) (by linarith))
            (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.rpow_nonneg (hw_pos n).le _)
          calc -(w n).arg * (-s).im = (w n).arg * s.im := by simp [neg_im]
            _ ≤ |(w n).arg * s.im| := le_abs_self _
            _ = |(w n).arg| * |s.im| := abs_mul _ _
            _ ≤ (Real.pi / 2) * |s.im| := mul_le_mul_of_nonneg_right harg.le (abs_nonneg _)
            _ = |s.im| * (Real.pi / 2) := mul_comm _ _
      _ = Real.exp (|s.im| * (Real.pi / 2)) * (a.re + ∑ i : ι, (n i : ℝ) * ω i) ^ (-s.re) := by
          rw [mul_comm, hw_re]
  rw [htsum_eq]; exact hsum.hasSum

/-- Series representation `barnesZeta ω a s = ∑' n, (a + ∑ i, n i * ω i) ^ (-s)` for positive
frequencies `ω` when `(Fintype.card ι : ℝ) < s.re` and `s ∉ ℤ_{\ge 1}`. -/
theorem barnesZeta_eq_tsum_of_pos {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    {a s : ℂ} (ha : 0 < a.re) (hsre : (Fintype.card ι : ℝ) < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ω a s = ∑' n : ι → ℕ, (a + ∑ i : ι, (n i : ℂ) * (ω i : ℂ)) ^ (-s) :=
  (hasSum_barnesZeta_of_pos hω ha hsre hs).tsum_eq.symm

private lemma isPreconnected_barnesZetaDomain :
    IsPreconnected {s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)} := by
  let fam : ℕ → Set ℂ := fun k ↦
    if k = 0 then {s : ℂ | s.re < 1} else if k = 1 then {s : ℂ | 0 < s.im}
    else if k = 2 then {s : ℂ | s.im < 0}
    else {s : ℂ | ((k - 3 : ℕ) : ℝ) < s.re ∧ s.re < ((k - 2 : ℕ) : ℝ)}
  have hpre : ∀ k : ℕ, IsPreconnected (fam k) := fun k ↦ by
    rcases k with _ | _ | _ | m
    · simpa [fam] using (convex_halfSpace_re_lt 1).isPreconnected
    · simpa [fam] using (convex_halfSpace_im_gt 0).isPreconnected
    · simpa [fam] using (convex_halfSpace_im_lt 0).isPreconnected
    · simpa [fam, Set.ofPred_and] using ((convex_halfSpace_re_gt (m : ℝ)).inter
        (convex_halfSpace_re_lt ((m + 1 : ℕ) : ℝ))).isPreconnected
  let R : ℕ → ℕ → Prop := fun i j ↦ (fam i ∩ fam j).Nonempty
  have h0reach : ∀ k : ℕ, Relation.ReflTransGen R 0 k := fun k ↦ by
    rcases k with _ | _ | _ | m
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨Complex.I, by simp [fam]⟩
    · exact Relation.ReflTransGen.single ⟨-Complex.I, by simp [fam]⟩
    · exact (Relation.ReflTransGen.single (⟨Complex.I, by simp [fam]⟩ : R 0 1)).tail
        ⟨(m : ℂ) + 1 / 2 + Complex.I, by simp [fam]; norm_num⟩
  have hsym : ∀ {a b : ℕ}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b hab; induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact (Relation.ReflTransGen.single ⟨h.some, h.some_mem.symm⟩).trans ih
  have hunion : {s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)} = ⋃ k : ℕ, fam k := by
    ext s; refine ⟨fun hs ↦ ?_, fun hs n hn heq ↦ ?_⟩
    · rcases lt_or_ge s.re 1 with hre | hre
      · exact Set.mem_iUnion.mpr ⟨0, by simpa [fam] using hre⟩
      · rcases lt_trichotomy s.im 0 with him | him | him
        · exact Set.mem_iUnion.mpr ⟨2, by simpa [fam] using him⟩
        · have hs_ne : s.re ≠ (Nat.floor s.re : ℝ) := fun heq ↦ hs (Nat.floor s.re)
            (Nat.le_floor (by simpa using hre)) (Complex.ext heq (by simp [him]))
          exact Set.mem_iUnion.mpr ⟨Nat.floor s.re + 3, by
            simpa [fam] using ⟨lt_of_le_of_ne (Nat.floor_le (by linarith)) hs_ne.symm,
              Nat.lt_floor_add_one s.re⟩⟩
        · exact Set.mem_iUnion.mpr ⟨1, by simpa [fam] using him⟩
    · rcases Set.mem_iUnion.mp hs with ⟨_ | _ | _ | m, hk⟩
      · have h1 : (n : ℝ) < 1 := by simpa [fam, heq] using hk
        exact absurd (by exact_mod_cast h1 : n < 1) (not_lt.mpr hn)
      · simp [fam, heq] at hk
      · simp [fam, heq] at hk
      · have h1 : (m : ℝ) < n ∧ (n : ℝ) < (m + 1 : ℕ) := by simpa [fam, heq] using hk
        have h2 : m < n ∧ n < m + 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩; omega
  rw [hunion]
  exact IsPreconnected.iUnion_of_reflTransGen hpre fun i j ↦ (hsym (h0reach i)).trans (h0reach j)

/-- Evaluation of the 0-dimensional Barnes zeta function (`IsEmpty ι`): `ζ_0(s, a) = a ^ (-s)`
on `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)}` whenever `0 < a.re`. -/
theorem barnesZeta_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (ω : ι → ℝ)
    {a s : ℂ} (ha : 0 < a.re) (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ω a s = a ^ (-s) := by
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ)}
  have hω : ∀ i : ι, ω i ≠ 0 := fun i ↦ IsEmpty.elim ‹IsEmpty ι› i
  have ha_eff : 0 < (barnesEffectiveOffset ω a).re := by
    simpa [barnesEffectiveOffset_isEmpty] using ha
  have hhalf : (1 / 2 : ℂ) ∈ U := fun n hn heq ↦ by
    have hre : (1 / 2 : ℝ) = (n : ℝ) := by simpa using congrArg Complex.re heq
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have hev : (barnesZeta ω a) =ᶠ[𝓝 (1 / 2 : ℂ)] fun z : ℂ ↦ a ^ (-z) := by
    refine Eventually.mono (Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))
      fun z hz ↦ ?_
    have hzre := abs_lt.mp <| (Complex.abs_re_le_norm (z - 1 / 2)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    rw [sub_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at hzre
    have hzs : ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ) := fun n hn heq ↦ by
      have : z.re = (n : ℝ) := by simp [heq]
      linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
    have htsum := barnesZeta_eq_tsum_of_pos (ω := ω) (fun i ↦ IsEmpty.elim ‹IsEmpty ι› i) ha
      (by simpa [Fintype.card_eq_zero] using show (0 : ℝ) < z.re by linarith) hzs
    rw [htsum, tsum_fintype, Finset.univ_unique]; simp
  exact (analyticOnNhd_barnesZeta_of_ne_nat hω ha_eff).eqOn_of_preconnected_of_eventuallyEq
    ((DifferentiableOn.analyticOnNhd (fun z _ ↦ ((differentiableAt_const a).cpow
      differentiableAt_id.neg (Or.inl ha)).differentiableWithinAt) isOpen_univ).mono
      (Set.subset_univ U)) isPreconnected_barnesZetaDomain hhalf hev hs

private example : barnesZeta Fin.elim0 (2 : ℂ) (-1) = 2 := by
  have hs : ∀ n : ℕ, 1 ≤ n → (-1 : ℂ) ≠ (n : ℂ) := fun n hn heq ↦ by
    have hre : (-1 : ℝ) = (n : ℝ) := by simpa using congrArg Complex.re heq
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  rw [barnesZeta_isEmpty Fin.elim0 (by norm_num : (0 : ℝ) < (2 : ℂ).re) hs]; simp

private example {a : ℂ} (ha : 0 < (a + 1).re) (s : ℂ) :
    barnesZeta (Sum.elim (fun _ : Fin 0 ↦ (1 : ℝ)) (-fun _ : Fin 1 ↦ (1 : ℝ))) a s =
      -barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a + 1) s := by
  simpa using barnesZeta_reversal_ones 0 1 (by simpa using ha) s

end BarnesZeta
