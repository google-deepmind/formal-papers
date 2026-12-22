module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Convex Mixtures, Linear Derivatives, and Second-Order Symmetry on 2-Wasserstein Space

This module introduces clamped convex mixtures `MeasureTheory.wassersteinConvexComb` on
`TauCeti.WassersteinSpace 2 E` ($\mathcal{P}_2(E)$), the linear (flat) derivative predicate
`MeasureTheory.HasWassersteinLinearDeriv` with its calculus rules, second-order Schwarz symmetry,
and the separated-form decomposition for control-independent linear derivatives.

## Main declarations

- `MeasureTheory.wassersteinConvexComb`, `MeasureTheory.wassersteinConvexComb_def`,
  `MeasureTheory.wassersteinConvexComb_toMeasure`,
  `MeasureTheory.wassersteinConvexComb_toMeasure_of_mem_Icc`,
  `MeasureTheory.wassersteinConvexComb_zero`, `MeasureTheory.wassersteinConvexComb_one`,
  `MeasureTheory.wassersteinConvexComb_self`, `MeasureTheory.wassersteinConvexComb_convexComb`,
  `MeasureTheory.integrable_wassersteinConvexComb`,
  `MeasureTheory.integral_wassersteinConvexComb`,
  `MeasureTheory.dist_wassersteinConvexComb_left_sq_le`,
  `MeasureTheory.dist_wassersteinConvexComb_time_sq_le`,
  `MeasureTheory.dist_wassersteinConvexComb_measure_sq_le`,
  `MeasureTheory.continuous_wassersteinConvexComb`.
- `MeasureTheory.HasWassersteinLinearDeriv`, `MeasureTheory.hasWassersteinLinearDeriv_def`,
  `MeasureTheory.hasWassersteinLinearDeriv_iff`,
  `MeasureTheory.HasWassersteinLinearDeriv.integrable_left`,
  `MeasureTheory.HasWassersteinLinearDeriv.integrable_right`,
  `MeasureTheory.HasWassersteinLinearDeriv.integrable_eval`,
  `MeasureTheory.HasWassersteinLinearDeriv.intervalIntegrable`,
  `MeasureTheory.HasWassersteinLinearDeriv.sub_eq_intervalIntegral`,
  `MeasureTheory.HasWassersteinLinearDeriv.hasDerivWithinAt_convexComb`,
  `MeasureTheory.hasWassersteinLinearDeriv_const`,
  `MeasureTheory.HasWassersteinLinearDeriv.add`,
  `MeasureTheory.HasWassersteinLinearDeriv.const_mul`,
  `MeasureTheory.HasWassersteinLinearDeriv.neg`,
  `MeasureTheory.HasWassersteinLinearDeriv.sub`,
  `MeasureTheory.HasWassersteinLinearDeriv.congr`,
  `MeasureTheory.hasWassersteinLinearDeriv_congr`,
  `MeasureTheory.HasWassersteinLinearDeriv.add_const_measure`.
- `MeasureTheory.schwarz_secondLinearDeriv_fourPoint`,
  `MeasureTheory.schwarz_secondLinearDeriv_centered`,
  `MeasureTheory.schwarz_secondLinearDeriv`,
  `MeasureTheory.separated_eq_of_linearDeriv_indep`,
  `MeasureTheory.exists_add_of_linearDeriv_indep`,
  `MeasureTheory.tendsto_Lp_of_dominated_ae`.

## References

* P. Jameson Graber, *Remarks on potential mean field games*, arXiv:2405.15921 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Convex Mixtures on `TauCeti.WassersteinSpace 2 E` -/

section ConvexComb

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private lemma clamp01_mem_Icc (t : ℝ) : max 0 (min 1 t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma ofReal_one_sub_add_ofReal_clamp01 (t : ℝ) :
    ENNReal.ofReal (1 - max 0 (min 1 t)) + ENNReal.ofReal (max 0 (min 1 t)) = 1 := by
  have ht := clamp01_mem_Icc t
  rw [← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Convex mixture $(1 - s)\mu + s\nu$ in `TauCeti.WassersteinSpace 2 E`, where
$s = \max(0, \min(1, t))$ clamps $t \in \mathbb{R}$ to $[0, 1]$. -/
def wassersteinConvexComb (t : ℝ) (μ ν : TauCeti.WassersteinSpace 2 E) :
    TauCeti.WassersteinSpace 2 E :=
  TauCeti.WassersteinSpace.mk
    (ProbabilityMeasure.convexComb
      (a := ENNReal.ofReal (1 - max 0 (min 1 t))) (b := ENNReal.ofReal (max 0 (min 1 t)))
      (by
        have ht : max 0 (min 1 t) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        rw [← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one])
      (μ : ProbabilityMeasure E) (ν : ProbabilityMeasure E))
    (by
      rw [ProbabilityMeasure.toMeasure_convexComb]
      have := Measure.smul_finite (μ := ((μ : ProbabilityMeasure E) : Measure E))
        (c := ENNReal.ofReal (1 - max 0 (min 1 t))) ENNReal.ofReal_ne_top
      have := Measure.smul_finite (μ := ((ν : ProbabilityMeasure E) : Measure E))
        (c := ENNReal.ofReal (max 0 (min 1 t))) ENNReal.ofReal_ne_top
      exact (μ.hasFiniteMoment.smul_measure ENNReal.ofReal_ne_top).add_measure
        (ν.hasFiniteMoment.smul_measure ENNReal.ofReal_ne_top))

/-- Underlying Borel measure of `wassersteinConvexComb t μ ν`. -/
theorem wassersteinConvexComb_def (t : ℝ) (μ ν : TauCeti.WassersteinSpace 2 E) :
    ((wassersteinConvexComb t μ ν : ProbabilityMeasure E) : Measure E) =
      ENNReal.ofReal (1 - max 0 (min 1 t)) • ((μ : ProbabilityMeasure E) : Measure E) +
        ENNReal.ofReal (max 0 (min 1 t)) • ((ν : ProbabilityMeasure E) : Measure E) := by
  rw [wassersteinConvexComb, TauCeti.WassersteinSpace.coe_mk,
    ProbabilityMeasure.toMeasure_convexComb]

@[simp, grind =]
theorem wassersteinConvexComb_toMeasure (t : ℝ) (μ ν : TauCeti.WassersteinSpace 2 E) :
    ((wassersteinConvexComb t μ ν : ProbabilityMeasure E) : Measure E) =
      ENNReal.ofReal (1 - max 0 (min 1 t)) • ((μ : ProbabilityMeasure E) : Measure E) +
        ENNReal.ofReal (max 0 (min 1 t)) • ((ν : ProbabilityMeasure E) : Measure E) :=
  wassersteinConvexComb_def t μ ν

/-- For $t \in [0, 1]$, `wassersteinConvexComb t μ ν` has measure $(1 - t)\mu + t\nu$. -/
theorem wassersteinConvexComb_toMeasure_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    ((wassersteinConvexComb t μ ν : ProbabilityMeasure E) : Measure E) =
      ENNReal.ofReal (1 - t) • ((μ : ProbabilityMeasure E) : Measure E) +
        ENNReal.ofReal t • ((ν : ProbabilityMeasure E) : Measure E) := by
  rw [wassersteinConvexComb_toMeasure, min_eq_right ht.2, max_eq_right ht.1]

@[simp]
theorem wassersteinConvexComb_zero (μ ν : TauCeti.WassersteinSpace 2 E) :
    wassersteinConvexComb 0 μ ν = μ := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  simp [wassersteinConvexComb_toMeasure]

@[simp]
theorem wassersteinConvexComb_one (μ ν : TauCeti.WassersteinSpace 2 E) :
    wassersteinConvexComb 1 μ ν = ν := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  simp [wassersteinConvexComb_toMeasure]

@[simp]
theorem wassersteinConvexComb_self (t : ℝ) (μ : TauCeti.WassersteinSpace 2 E) :
    wassersteinConvexComb t μ μ = μ := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [wassersteinConvexComb_toMeasure, ← add_smul, ofReal_one_sub_add_ofReal_clamp01 t, one_smul]

/-- Associativity of nested convex combinations along a common segment in $\mathcal{P}_2(E)$. -/
theorem wassersteinConvexComb_convexComb {s t₁ t₂ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    wassersteinConvexComb s (wassersteinConvexComb t₁ μ ν) (wassersteinConvexComb t₂ μ ν) =
      wassersteinConvexComb ((1 - s) * t₁ + s * t₂) μ ν := by
  have hst : (1 - s) * t₁ + s * t₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) ht₁.1) (mul_nonneg hs.1 ht₂.1),
      by nlinarith [hs.1, hs.2, ht₁.2, ht₂.2]⟩
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [wassersteinConvexComb_toMeasure_of_mem_Icc hs, wassersteinConvexComb_toMeasure_of_mem_Icc ht₁,
    wassersteinConvexComb_toMeasure_of_mem_Icc ht₂, wassersteinConvexComb_toMeasure_of_mem_Icc hst]
  simp only [smul_add, smul_smul]; rw [add_add_add_comm, ← add_smul, ← add_smul]; congr 1
  · rw [← ENNReal.ofReal_mul (sub_nonneg.2 hs.2), ← ENNReal.ofReal_mul hs.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 ht₁.2))
        (mul_nonneg hs.1 (sub_nonneg.2 ht₂.2))]; congr 2; ring
  · rw [← ENNReal.ofReal_mul (sub_nonneg.2 hs.2), ← ENNReal.ofReal_mul hs.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hs.2) ht₁.1) (mul_nonneg hs.1 ht₂.1)]

/-- Integrability of $\varphi$ against `wassersteinConvexComb t μ ν` from endpoint integrability. -/
theorem integrable_wassersteinConvexComb {t : ℝ} {μ ν : TauCeti.WassersteinSpace 2 E} {φ : E → ℝ}
    (hμ : Integrable φ ((μ : ProbabilityMeasure E) : Measure E))
    (hν : Integrable φ ((ν : ProbabilityMeasure E) : Measure E)) :
    Integrable φ ((wassersteinConvexComb t μ ν : ProbabilityMeasure E) : Measure E) := by
  rw [wassersteinConvexComb_toMeasure]
  exact (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure (hν.smul_measure ENNReal.ofReal_ne_top)

/-- Expectation against `wassersteinConvexComb t μ ν` on `[0, 1]` is `(1-t)∫μ + t∫ν`. -/
theorem integral_wassersteinConvexComb {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {μ ν : TauCeti.WassersteinSpace 2 E} {φ : E → ℝ}
    (hμ : Integrable φ ((μ : ProbabilityMeasure E) : Measure E))
    (hν : Integrable φ ((ν : ProbabilityMeasure E) : Measure E)) :
    ∫ x, φ x ∂((wassersteinConvexComb t μ ν : ProbabilityMeasure E) : Measure E) =
      (1 - t) * ∫ x, φ x ∂((μ : ProbabilityMeasure E) : Measure E) +
        t * ∫ x, φ x ∂((ν : ProbabilityMeasure E) : Measure E) := by
  rw [wassersteinConvexComb_toMeasure_of_mem_Icc ht,
    integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
      (hν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht.2), ENNReal.toReal_ofReal ht.1, smul_eq_mul, smul_eq_mul]

section Metric

variable [SecondCountableTopology E] [StandardBorelSpace E]

private lemma dist_wassersteinConvexComb_le_aux (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1) (hle : s₁ ≤ s₂) (μ ν : TauCeti.WassersteinSpace 2 E) :
    dist (wassersteinConvexComb s₁ μ ν) (wassersteinConvexComb s₂ μ ν) ^ 2 ≤
      (s₂ - s₁) * dist μ ν ^ 2 := by
  let m₁ := ((μ : ProbabilityMeasure E) : Measure E)
  let m₂ := ((ν : ProbabilityMeasure E) : Measure E)
  let a : Fin 3 → ℝ≥0∞ := ![ENNReal.ofReal (1 - s₂), ENNReal.ofReal (s₂ - s₁), ENNReal.ofReal s₁]
  let ρ₁ : Fin 3 → Measure E := ![m₁, m₁, m₂]; let ρ₂ : Fin 3 → Measure E := ![m₁, m₂, m₂]
  have ha_top : ∀ i ∈ (Finset.univ : Finset (Fin 3)), a i ≠ ∞ := fun i _ ↦ by
    fin_cases i <;> exact ENNReal.ofReal_ne_top
  have hsum₁ : ∑ i : Fin 3, a i • ρ₁ i =
      ((wassersteinConvexComb s₁ μ ν : ProbabilityMeasure E) : Measure E) := by
    rw [Fin.sum_univ_three, wassersteinConvexComb_toMeasure_of_mem_Icc hs₁]
    simp only [a, ρ₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.2 hs₂.2) (sub_nonneg.2 hle)]; congr 2; ring_nf
  have hsum₂ : ∑ i : Fin 3, a i • ρ₂ i =
      ((wassersteinConvexComb s₂ μ ν : ProbabilityMeasure E) : Measure E) := by
    rw [Fin.sum_univ_three, wassersteinConvexComb_toMeasure_of_mem_Icc hs₂]
    simp only [a, ρ₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [add_assoc, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.2 hle) hs₁.1]; congr 2; ring_nf
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (p := 2) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top Finset.univ ha_top ρ₁ ρ₂
  simp only [ENNReal.toReal_ofNat] at hmix; rw [hsum₁, hsum₂, Fin.sum_univ_three] at hmix
  simp only [a, ρ₁, ρ₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    TauCeti.wassersteinEDist_self, ENNReal.zero_rpow_of_pos two_pos, mul_zero, zero_add,
    add_zero] at hmix
  have hne₂ := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hne₂)) hmix
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_nonneg.2 hle)] at htoReal
  simpa [Real.rpow_two, TauCeti.WassersteinSpace.dist_def, m₁, m₂] using htoReal

/-- Quantitative $W_2$ bound from the left endpoint: for $t \in [0, 1]$,
$\mathrm{dist}((1-t)\mu + t\nu, \mu)^2 \le t \, \mathrm{dist}(\nu, \mu)^2$. -/
theorem dist_wassersteinConvexComb_left_sq_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    dist (wassersteinConvexComb t μ ν) μ ^ 2 ≤ t * dist ν μ ^ 2 := by
  have h := dist_wassersteinConvexComb_le_aux 0 t ⟨le_rfl, zero_le_one⟩ ht ht.1 μ ν
  rwa [wassersteinConvexComb_zero, dist_comm μ (wassersteinConvexComb t μ ν),
    dist_comm μ ν, sub_zero] at h

/-- Quantitative $W_2$ Hölder-$1/2$ bound in the mixture parameter $t \in \mathbb{R}$. -/
theorem dist_wassersteinConvexComb_time_sq_le (t₁ t₂ : ℝ) (μ ν : TauCeti.WassersteinSpace 2 E) :
    dist (wassersteinConvexComb t₁ μ ν) (wassersteinConvexComb t₂ μ ν) ^ 2 ≤
      |t₁ - t₂| * dist μ ν ^ 2 := by
  let s₁ := max 0 (min 1 t₁); let s₂ := max 0 (min 1 t₂)
  have heq : ∀ t : ℝ, wassersteinConvexComb t μ ν =
      wassersteinConvexComb (max 0 (min 1 t)) μ ν := fun t ↦ by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [wassersteinConvexComb_toMeasure,
      wassersteinConvexComb_toMeasure_of_mem_Icc (clamp01_mem_Icc t)]
  rw [heq t₁, heq t₂]
  have hs_abs : |s₁ - s₂| ≤ |t₁ - t₂| := by
    have hle : ∀ a b : ℝ, max 0 (min 1 a) - max 0 (min 1 b) ≤ |a - b| := fun a b ↦ by
      have h1 : min 1 a ≤ max 0 (min 1 b) + |a - b| := by
        rcases le_total 1 b with hb | hb
        · exact (min_le_left 1 a).trans
            (by linarith [le_max_right 0 (min 1 b), min_eq_left hb, abs_nonneg (a - b)])
        · exact (min_le_right 1 a).trans
            (by linarith [le_max_right 0 (min 1 b), min_eq_right hb, le_abs_self (a - b)])
      linarith [max_le (add_nonneg (le_max_left 0 (min 1 b)) (abs_nonneg (a - b))) h1]
    exact abs_sub_le_iff.2 ⟨hle t₁ t₂, abs_sub_comm t₂ t₁ ▸ hle t₂ t₁⟩
  rcases le_total s₁ s₂ with hle | hle
  · refine (dist_wassersteinConvexComb_le_aux s₁ s₂ (clamp01_mem_Icc t₁) (clamp01_mem_Icc t₂)
      hle μ ν).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rwa [← abs_of_nonneg (sub_nonneg.2 hle), abs_sub_comm]
  · rw [dist_comm]
    refine (dist_wassersteinConvexComb_le_aux s₂ s₁ (clamp01_mem_Icc t₂) (clamp01_mem_Icc t₁)
      hle μ ν).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rwa [← abs_of_nonneg (sub_nonneg.2 hle)]

/-- Quantitative $W_2$ contraction in the measure arguments at fixed mixture weight $t$. -/
theorem dist_wassersteinConvexComb_measure_sq_le (t : ℝ)
    (μ₁ μ₂ ν₁ ν₂ : TauCeti.WassersteinSpace 2 E) :
    dist (wassersteinConvexComb t μ₁ ν₁) (wassersteinConvexComb t μ₂ ν₂) ^ 2 ≤
      dist μ₁ μ₂ ^ 2 + dist ν₁ ν₂ ^ 2 := by
  let s := max 0 (min 1 t); have hs := clamp01_mem_Icc t
  let a : Fin 2 → ℝ≥0∞ := ![ENNReal.ofReal (1 - s), ENNReal.ofReal s]
  let ρ₁ : Fin 2 → Measure E :=
    ![((μ₁ : ProbabilityMeasure E) : Measure E), ((ν₁ : ProbabilityMeasure E) : Measure E)]
  let ρ₂ : Fin 2 → Measure E :=
    ![((μ₂ : ProbabilityMeasure E) : Measure E), ((ν₂ : ProbabilityMeasure E) : Measure E)]
  have ha_top : ∀ i ∈ (Finset.univ : Finset (Fin 2)), a i ≠ ∞ := fun i _ ↦ by
    fin_cases i <;> exact ENNReal.ofReal_ne_top
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (p := 2) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top Finset.univ ha_top ρ₁ ρ₂
  simp only [ENNReal.toReal_ofNat, Fin.sum_univ_two, a, ρ₁, ρ₂, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hmix
  rw [(wassersteinConvexComb_toMeasure t μ₁ ν₁).symm,
    (wassersteinConvexComb_toMeasure t μ₂ ν₂).symm] at hmix
  have hne₁ := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₁ μ₂
  have hne₂ := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist ν₁ ν₂
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hne₁),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hne₂)⟩)
    hmix
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hne₁))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hne₂)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_nonneg.2 hs.2), ENNReal.toReal_ofReal hs.1] at htoReal
  simp only [Real.rpow_two, ← TauCeti.WassersteinSpace.dist_def] at htoReal
  exact htoReal.trans (add_le_add (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self 1 hs.1))
    (mul_le_of_le_one_left (sq_nonneg _) hs.2))

/-- Joint continuity of the convex mixture map `(t, μ, ν) ↦ wassersteinConvexComb t μ ν`. -/
theorem continuous_wassersteinConvexComb :
    Continuous (fun p : ℝ × TauCeti.WassersteinSpace 2 E × TauCeti.WassersteinSpace 2 E ↦
      wassersteinConvexComb p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, μ₀, ν₀⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  let D := dist μ₀ ν₀ + 1; have hD : 0 < D := by positivity
  let δ := min (ε / 4) (min (ε ^ 2 / (4 * D ^ 2)) (1 : ℝ))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) one_pos)
  refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩; rcases p with ⟨t, μ, ν⟩
  have hpt : |t - t₀| < δ := by rw [Prod.dist_eq] at hp; exact (le_max_left _ _).trans_lt hp
  have hpμ : dist μ μ₀ < δ := by
    rw [Prod.dist_eq, Prod.dist_eq] at hp
    exact (le_max_left _ _ |>.trans (le_max_right _ _)).trans_lt hp
  have hpν : dist ν ν₀ < δ := by
    rw [Prod.dist_eq, Prod.dist_eq] at hp
    exact (le_max_right _ _ |>.trans (le_max_right _ _)).trans_lt hp
  have h1 : dist (wassersteinConvexComb t μ ν) (wassersteinConvexComb t μ₀ ν₀) < ε / 2 :=
    (sq_lt_sq₀ dist_nonneg (by positivity)).1 <| by
      calc dist (wassersteinConvexComb t μ ν) (wassersteinConvexComb t μ₀ ν₀) ^ 2
          ≤ dist μ μ₀ ^ 2 + dist ν ν₀ ^ 2 := dist_wassersteinConvexComb_measure_sq_le t μ μ₀ ν ν₀
        _ < δ ^ 2 + δ ^ 2 :=
            add_lt_add (sq_lt_sq' (by linarith [dist_nonneg (x := μ) (y := μ₀)]) hpμ)
              (sq_lt_sq' (by linarith [dist_nonneg (x := ν) (y := ν₀)]) hpν)
        _ ≤ (ε / 4) ^ 2 + (ε / 4) ^ 2 := by have hδ1 : δ ≤ ε / 4 := min_le_left _ _; gcongr
        _ < (ε / 2) ^ 2 := by nlinarith
  have h2 : dist (wassersteinConvexComb t μ₀ ν₀) (wassersteinConvexComb t₀ μ₀ ν₀) < ε / 2 :=
    (sq_lt_sq₀ dist_nonneg (by positivity)).1 <| by
      calc dist (wassersteinConvexComb t μ₀ ν₀) (wassersteinConvexComb t₀ μ₀ ν₀) ^ 2
          ≤ |t - t₀| * dist μ₀ ν₀ ^ 2 := dist_wassersteinConvexComb_time_sq_le t t₀ μ₀ ν₀
        _ ≤ |t - t₀| * D ^ 2 := by
            have hμν : dist μ₀ ν₀ ≤ D := by dsimp [D]; linarith
            exact mul_le_mul_of_nonneg_left (by gcongr) (abs_nonneg _)
        _ < δ * D ^ 2 := mul_lt_mul_of_pos_right hpt (sq_pos_of_pos hD)
        _ ≤ (ε ^ 2 / (4 * D ^ 2)) * D ^ 2 :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
        _ = (ε / 2) ^ 2 := by field_simp; ring
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end Metric

end ConvexComb

/-! ### Section 2: Linear (Flat) Derivative on `TauCeti.WassersteinSpace 2 E` -/

section LinearDeriv

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- A functional $F : \mathcal{P}_2(E) \to \mathbb{R}$ has **linear (flat) derivative**
$f : \mathcal{P}_2(E) \to E \to \mathbb{R}$ if along every convex mixture
$\mu_s = (1 - s)\mu + s\nu$, $f(\mu_s, \cdot)$ is $\mu$- and $\nu$-integrable for all $s \in [0,1]$,
$s \mapsto \int f(\mu_s, x)\,d(\nu - \mu)(x)$ is interval integrable on $[0, 1]$, and
$F(\nu) - F(\mu) = \int_0^1 (\int f(\mu_s, x)\,d\nu(x) - \int f(\mu_s, x)\,d\mu(x))\,ds$. -/
def HasWassersteinLinearDeriv (F : TauCeti.WassersteinSpace 2 E → ℝ)
    (f : TauCeti.WassersteinSpace 2 E → E → ℝ) : Prop :=
  ∀ μ ν : TauCeti.WassersteinSpace 2 E,
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable (f (wassersteinConvexComb s μ ν)) ((μ : ProbabilityMeasure E) : Measure E) ∧
      Integrable (f (wassersteinConvexComb s μ ν)) ((ν : ProbabilityMeasure E) : Measure E)) ∧
    IntervalIntegrable
      (fun s ↦ ∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E))
      volume 0 1 ∧
    F ν - F μ = ∫ s in (0 : ℝ)..1,
      (∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
       ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E))

/-- Definitional unfolding of `HasWassersteinLinearDeriv`. -/
theorem hasWassersteinLinearDeriv_def (F : TauCeti.WassersteinSpace 2 E → ℝ)
    (f : TauCeti.WassersteinSpace 2 E → E → ℝ) :
    HasWassersteinLinearDeriv F f = ∀ μ ν : TauCeti.WassersteinSpace 2 E,
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Integrable (f (wassersteinConvexComb s μ ν)) ((μ : ProbabilityMeasure E) : Measure E) ∧
        Integrable (f (wassersteinConvexComb s μ ν)) ((ν : ProbabilityMeasure E) : Measure E)) ∧
      IntervalIntegrable
        (fun s ↦ ∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
          ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E))
        volume 0 1 ∧
      F ν - F μ = ∫ s in (0 : ℝ)..1,
        (∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
         ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)) := rfl

@[simp, grind =]
theorem hasWassersteinLinearDeriv_iff (F : TauCeti.WassersteinSpace 2 E → ℝ)
    (f : TauCeti.WassersteinSpace 2 E → E → ℝ) :
    HasWassersteinLinearDeriv F f ↔ ∀ μ ν : TauCeti.WassersteinSpace 2 E,
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Integrable (f (wassersteinConvexComb s μ ν)) ((μ : ProbabilityMeasure E) : Measure E) ∧
        Integrable (f (wassersteinConvexComb s μ ν)) ((ν : ProbabilityMeasure E) : Measure E)) ∧
      IntervalIntegrable
        (fun s ↦ ∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
          ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E))
        volume 0 1 ∧
      F ν - F μ = ∫ s in (0 : ℝ)..1,
        (∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
         ∫ x, f (wassersteinConvexComb s μ ν) x
           ∂((μ : ProbabilityMeasure E) : Measure E)) := Iff.rfl

/-- Integrability of `f ((1 - s)μ + sν)` against `μ` for `s ∈ [0, 1]`. -/
theorem HasWassersteinLinearDeriv.integrable_left {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (μ ν : TauCeti.WassersteinSpace 2 E) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (f (wassersteinConvexComb s μ ν)) ((μ : ProbabilityMeasure E) : Measure E) :=
  ((hF μ ν).1 s hs).1

/-- Integrability of `f ((1 - s)μ + sν)` against `ν` for `s ∈ [0, 1]`. -/
theorem HasWassersteinLinearDeriv.integrable_right {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (μ ν : TauCeti.WassersteinSpace 2 E) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (f (wassersteinConvexComb s μ ν)) ((ν : ProbabilityMeasure E) : Measure E) :=
  ((hF μ ν).1 s hs).2

/-- Pointwise integrability of `f μ` against any `ν ∈ P₂(E)`. -/
theorem HasWassersteinLinearDeriv.integrable_eval {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    Integrable (f μ) ((ν : ProbabilityMeasure E) : Measure E) := by
  simpa using hF.integrable_right μ ν ⟨le_rfl, zero_le_one⟩

/-- Interval integrability of the mixture variation along `[0, 1]`. -/
theorem HasWassersteinLinearDeriv.intervalIntegrable {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    IntervalIntegrable
      (fun s ↦ ∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E))
      volume 0 1 :=
  (hF μ ν).2.1

/-- Fundamental variation formula along any subinterval `[t₁, t₂] ⊆ [0, 1]` of a convex mixture. -/
theorem HasWassersteinLinearDeriv.sub_eq_intervalIntegral {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (μ ν : TauCeti.WassersteinSpace 2 E) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    F (wassersteinConvexComb t₂ μ ν) - F (wassersteinConvexComb t₁ μ ν) =
      ∫ s in t₁..t₂,
        (∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
         ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)) := by
  let g : ℝ → ℝ := fun s ↦
    ∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
      ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)
  by_cases hEq : t₁ = t₂
  · subst hEq; simp
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ x, f (wassersteinConvexComb ((1 - s) * t₁ + s * t₂) μ ν) x
          ∂((wassersteinConvexComb t₂ μ ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb ((1 - s) * t₁ + s * t₂) μ ν) x
          ∂((wassersteinConvexComb t₁ μ ν : ProbabilityMeasure E) : Measure E) =
      (t₂ - t₁) * g ((1 - s) * t₁ + s * t₂) := fun s hs ↦ by
    have hst : (1 - s) * t₁ + s * t₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) ht₁.1) (mul_nonneg hs.1 ht₂.1),
        by nlinarith [hs.1, hs.2, ht₁.2, ht₂.2]⟩
    rw [integral_wassersteinConvexComb ht₂ (hF.integrable_left μ ν hst)
        (hF.integrable_right μ ν hst),
      integral_wassersteinConvexComb ht₁ (hF.integrable_left μ ν hst)
        (hF.integrable_right μ ν hst)]
    dsimp [g]; ring
  have hF12 := (hF (wassersteinConvexComb t₁ μ ν) (wassersteinConvexComb t₂ μ ν)).2.2
  have hcongr : ∫ s in (0 : ℝ)..1,
      (∫ x, f (wassersteinConvexComb s (wassersteinConvexComb t₁ μ ν)
          (wassersteinConvexComb t₂ μ ν)) x
          ∂((wassersteinConvexComb t₂ μ ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb s (wassersteinConvexComb t₁ μ ν)
          (wassersteinConvexComb t₂ μ ν)) x
          ∂((wassersteinConvexComb t₁ μ ν : ProbabilityMeasure E) : Measure E)) =
      ∫ s in (0 : ℝ)..1, (t₂ - t₁) * g ((t₂ - t₁) * s + t₁) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [wassersteinConvexComb_convexComb hs ht₁ ht₂, hsub s hs]; congr 2; ring
  rw [hcongr] at hF12
  rw [hF12, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add g (sub_ne_zero.2 (Ne.symm hEq)) t₁]
  simp [g, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hEq))]

/-- Directional derivative of $s \mapsto F((1 - s)\mu + s\nu)$ within $[0, 1]$ whenever the
expectation difference is continuous within $[0, 1]$ at $t$. -/
theorem HasWassersteinLinearDeriv.hasDerivWithinAt_convexComb
    {F : TauCeti.WassersteinSpace 2 E → ℝ} {f : TauCeti.WassersteinSpace 2 E → E → ℝ}
    (hF : HasWassersteinLinearDeriv F f) (μ ν : TauCeti.WassersteinSpace 2 E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcont : ContinuousWithinAt
      (fun s ↦ ∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E))
      (Set.Icc (0 : ℝ) 1) t) :
    HasDerivWithinAt (fun s ↦ F (wassersteinConvexComb s μ ν))
      (∫ x, f (wassersteinConvexComb t μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb t μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E))
      (Set.Icc (0 : ℝ) 1) t := by
  let g : ℝ → ℝ := fun s ↦
    ∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
      ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)
  change HasDerivWithinAt (fun s ↦ F (wassersteinConvexComb s μ ν)) (g t) (Set.Icc (0 : ℝ) 1) t
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.1 hcont c hc
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs hsmem
  have huIcc : Set.uIcc t s ⊆ Set.uIcc (0 : ℝ) 1 :=
    Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le zero_le_one]) (by rwa [Set.uIcc_of_le zero_le_one])
  have huIcc' : Set.uIcc t s ⊆ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at huIcc
  rw [show F (wassersteinConvexComb s μ ν) - F (wassersteinConvexComb t μ ν) - (s - t) • g t =
      ∫ u in t..s, (g u - g t) by
    rw [hF.sub_eq_intervalIntegral μ ν ht hsmem,
      intervalIntegral.integral_sub ((hF.intervalIntegrable μ ν).mono_set huIcc)
        intervalIntegrable_const, intervalIntegral.integral_const]]
  have hbound : ‖∫ u in t..s, (g u - g t)‖ ≤ c * |s - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := c) fun u hu ↦ ?_
    have hu' := Set.uIoc_subset_uIcc hu
    have hu_dist : dist u t < δ := (?_ : dist u t ≤ dist s t).trans_lt (Metric.mem_ball.1 hs)
    · rw [← dist_eq_norm]; exact (hnear (huIcc' hu') hu_dist).le
    · rcases le_total t s with hts | hst
      · rw [Set.uIcc_of_le hts] at hu'
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu'.1),
          abs_of_nonneg (sub_nonneg.2 hts)]; linarith [hu'.2]
      · rw [Set.uIcc_of_ge hst] at hu'
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu'.2),
          abs_of_nonpos (sub_nonpos.2 hst)]; linarith [hu'.1]
  simpa [Real.norm_eq_abs] using hbound

/-- A constant functional on `TauCeti.WassersteinSpace 2 E` has zero linear derivative. -/
theorem hasWassersteinLinearDeriv_const (c : ℝ) :
    HasWassersteinLinearDeriv (fun _ : TauCeti.WassersteinSpace 2 E ↦ c) (fun _ _ ↦ 0) :=
  fun _ _ ↦ ⟨fun _ _ ↦ ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩, by simp, by simp⟩

private lemma intervalIntegrable_congr_Icc {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s = g s) :
    IntervalIntegrable g volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hf).congr_fun
      (fun s hs ↦ h s (Set.Ioc_subset_Icc_self hs)) measurableSet_Ioc

/-- Sum rule for the Wasserstein linear derivative. -/
theorem HasWassersteinLinearDeriv.add {F G : TauCeti.WassersteinSpace 2 E → ℝ}
    {f g : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (hG : HasWassersteinLinearDeriv G g) :
    HasWassersteinLinearDeriv (fun μ ↦ F μ + G μ) (fun μ x ↦ f μ x + g μ x) := by
  intro μ ν
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∫ x, (f (wassersteinConvexComb s μ ν) x + g (wassersteinConvexComb s μ ν) x)
          ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, (f (wassersteinConvexComb s μ ν) x + g (wassersteinConvexComb s μ ν) x)
          ∂((μ : ProbabilityMeasure E) : Measure E)) =
      (∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)) +
      (∫ x, g (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, g (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)) :=
    fun s hs ↦ by
      rw [integral_add (hF.integrable_right μ ν hs) (hG.integrable_right μ ν hs),
        integral_add (hF.integrable_left μ ν hs) (hG.integrable_left μ ν hs)]; ring
  refine ⟨fun s hs ↦ ⟨(hF.integrable_left μ ν hs).add (hG.integrable_left μ ν hs),
    (hF.integrable_right μ ν hs).add (hG.integrable_right μ ν hs)⟩,
    intervalIntegrable_congr_Icc ((hF.intervalIntegrable μ ν).add (hG.intervalIntegrable μ ν))
      (fun s hs ↦ (heq s hs).symm), ?_⟩
  rw [intervalIntegral.integral_congr
        (fun s hs ↦ heq s (by rwa [Set.uIcc_of_le zero_le_one] at hs)),
    intervalIntegral.integral_add (hF.intervalIntegrable μ ν) (hG.intervalIntegrable μ ν),
    ← (hF μ ν).2.2, ← (hG μ ν).2.2]; ring

/-- Scalar multiplication rule for the Wasserstein linear derivative. -/
theorem HasWassersteinLinearDeriv.const_mul {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f) (c : ℝ) :
    HasWassersteinLinearDeriv (fun μ ↦ c * F μ) (fun μ x ↦ c * f μ x) := by
  intro μ ν
  have heq : ∀ s : ℝ,
      (∫ x, c * f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, c * f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)) =
      c * (∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)) :=
    fun _ ↦ by rw [integral_const_mul, integral_const_mul, ← mul_sub]
  refine ⟨fun s hs ↦ ⟨(hF.integrable_left μ ν hs).const_mul c,
    (hF.integrable_right μ ν hs).const_mul c⟩, ?_, ?_⟩
  · simp_rw [heq]; exact (hF.intervalIntegrable μ ν).const_mul c
  · simp_rw [heq]; rw [intervalIntegral.integral_const_mul, ← (hF μ ν).2.2]; ring

/-- Negation rule for the Wasserstein linear derivative. -/
theorem HasWassersteinLinearDeriv.neg {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f) :
    HasWassersteinLinearDeriv (fun μ ↦ -F μ) (fun μ x ↦ -f μ x) := by simpa using hF.const_mul (-1)

/-- Difference rule for the Wasserstein linear derivative. -/
theorem HasWassersteinLinearDeriv.sub {F G : TauCeti.WassersteinSpace 2 E → ℝ}
    {f g : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (hG : HasWassersteinLinearDeriv G g) :
    HasWassersteinLinearDeriv (fun μ ↦ F μ - G μ) (fun μ x ↦ f μ x - g μ x) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- Congruence rule for the Wasserstein linear derivative. -/
theorem HasWassersteinLinearDeriv.congr {F G : TauCeti.WassersteinSpace 2 E → ℝ}
    {f g : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (hFG : ∀ μ, F μ = G μ) (hfg : ∀ μ x, f μ x = g μ x) : HasWassersteinLinearDeriv G g := by
  rwa [← funext hFG, ← funext fun μ ↦ funext (hfg μ)]

/-- Equivalence of `HasWassersteinLinearDeriv` under pointwise equality. -/
theorem hasWassersteinLinearDeriv_congr {F G : TauCeti.WassersteinSpace 2 E → ℝ}
    {f g : TauCeti.WassersteinSpace 2 E → E → ℝ}
    (hFG : ∀ μ, F μ = G μ) (hfg : ∀ μ x, f μ x = g μ x) :
    HasWassersteinLinearDeriv F f ↔ HasWassersteinLinearDeriv G g :=
  ⟨fun h ↦ h.congr hFG hfg, fun h ↦ h.congr (fun μ ↦ (hFG μ).symm) (fun μ x ↦ (hfg μ x).symm)⟩

/-- Measure-dependent constant shift invariance for `HasWassersteinLinearDeriv`. -/
theorem HasWassersteinLinearDeriv.add_const_measure {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (c : TauCeti.WassersteinSpace 2 E → ℝ) :
    HasWassersteinLinearDeriv F (fun μ x ↦ f μ x + c μ) := by
  intro μ ν
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∫ x, (f (wassersteinConvexComb s μ ν) x + c (wassersteinConvexComb s μ ν))
          ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, (f (wassersteinConvexComb s μ ν) x + c (wassersteinConvexComb s μ ν))
          ∂((μ : ProbabilityMeasure E) : Measure E)) =
      (∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E)) :=
    fun s hs ↦ by
      rw [integral_add (hF.integrable_right μ ν hs) (integrable_const _),
        integral_add (hF.integrable_left μ ν hs) (integrable_const _),
        integral_const, integral_const]; simp [Measure.real]
  refine ⟨fun s hs ↦ ⟨(hF.integrable_left μ ν hs).add (integrable_const _),
    (hF.integrable_right μ ν hs).add (integrable_const _)⟩,
    intervalIntegrable_congr_Icc (hF.intervalIntegrable μ ν) (fun s hs ↦ (heq s hs).symm), ?_⟩
  rw [intervalIntegral.integral_congr
      (fun s hs ↦ heq s (by rwa [Set.uIcc_of_le zero_le_one] at hs)), (hF μ ν).2.2]

end LinearDeriv

/-! ### Section 3: Second Linear Derivative Symmetry and Separated-Form Criterion -/

section SecondLinearDeriv

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

section Symmetry

private def wassersteinQuadMixture (h : ℝ) (μ α β : TauCeti.WassersteinSpace 2 E) :
    TauCeti.WassersteinSpace 2 E :=
  wassersteinConvexComb (2 * h) μ (wassersteinConvexComb (1 / 2) α β)

private lemma wassersteinQuadMixture_toMeasure {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) (1 / 2))
    (μ α β : TauCeti.WassersteinSpace 2 E) :
    ((wassersteinQuadMixture h μ α β : ProbabilityMeasure E) : Measure E) =
      ENNReal.ofReal (1 - 2 * h) • ((μ : ProbabilityMeasure E) : Measure E) +
        ENNReal.ofReal h • ((α : ProbabilityMeasure E) : Measure E) +
        ENNReal.ofReal h • ((β : ProbabilityMeasure E) : Measure E) := by
  have h2h : 2 * h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  unfold wassersteinQuadMixture
  rw [wassersteinConvexComb_toMeasure_of_mem_Icc h2h,
    wassersteinConvexComb_toMeasure_of_mem_Icc hhalf]
  simp only [smul_add, smul_smul, ← add_assoc]
  rw [show ENNReal.ofReal (2 * h) * ENNReal.ofReal (1 - 1 / 2) = ENNReal.ofReal h by
      rw [← ENNReal.ofReal_mul h2h.1]; congr 1; ring,
    show ENNReal.ofReal (2 * h) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal h by
      rw [← ENNReal.ofReal_mul h2h.1]; congr 1; ring]

private lemma wassersteinQuadMixture_zero (μ α β : TauCeti.WassersteinSpace 2 E) :
    wassersteinQuadMixture 0 μ α β = μ := by
  unfold wassersteinQuadMixture; simp [wassersteinConvexComb_zero]

private lemma wassersteinQuadMixture_swap {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) (1 / 2))
    (μ α β : TauCeti.WassersteinSpace 2 E) :
    wassersteinQuadMixture h μ α β = wassersteinQuadMixture h μ β α := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [wassersteinQuadMixture_toMeasure hh, wassersteinQuadMixture_toMeasure hh,
    add_assoc, add_assoc]
  exact congrArg _ (add_comm _ _)

private lemma wassersteinConvexComb_quadMixture_left {h u : ℝ}
    (hh : h ∈ Set.Icc (0 : ℝ) (1 / 2)) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (μ α₁ α₂ β : TauCeti.WassersteinSpace 2 E) :
    wassersteinConvexComb u (wassersteinQuadMixture h μ α₁ β) (wassersteinQuadMixture h μ α₂ β) =
      wassersteinQuadMixture h μ (wassersteinConvexComb u α₁ α₂) β := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [wassersteinConvexComb_toMeasure_of_mem_Icc hu,
    wassersteinQuadMixture_toMeasure hh, wassersteinQuadMixture_toMeasure hh,
    wassersteinQuadMixture_toMeasure hh, wassersteinConvexComb_toMeasure_of_mem_Icc hu]
  simp only [smul_add, smul_smul]
  let M := ((μ : ProbabilityMeasure E) : Measure E)
  let A₁ := ((α₁ : ProbabilityMeasure E) : Measure E)
  let A₂ := ((α₂ : ProbabilityMeasure E) : Measure E)
  let B := ((β : ProbabilityMeasure E) : Measure E)
  have hM : (ENNReal.ofReal (1 - u) * ENNReal.ofReal (1 - 2 * h)) • M +
      (ENNReal.ofReal u * ENNReal.ofReal (1 - 2 * h)) • M = ENNReal.ofReal (1 - 2 * h) • M := by
    rw [← add_smul, ← ENNReal.ofReal_mul (sub_nonneg.2 hu.2), ← ENNReal.ofReal_mul hu.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hu.2) (by linarith [hh.2]))
        (mul_nonneg hu.1 (by linarith [hh.2]))]; congr 2; ring
  have hB : (ENNReal.ofReal (1 - u) * ENNReal.ofReal h) • B +
      (ENNReal.ofReal u * ENNReal.ofReal h) • B = ENNReal.ofReal h • B := by
    rw [← add_smul, ← ENNReal.ofReal_mul (sub_nonneg.2 hu.2), ← ENNReal.ofReal_mul hu.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hu.2) hh.1) (mul_nonneg hu.1 hh.1)]
    congr 2; ring
  change ((ENNReal.ofReal (1 - u) * ENNReal.ofReal (1 - 2 * h)) • M +
        (ENNReal.ofReal (1 - u) * ENNReal.ofReal h) • A₁ +
        (ENNReal.ofReal (1 - u) * ENNReal.ofReal h) • B) +
      ((ENNReal.ofReal u * ENNReal.ofReal (1 - 2 * h)) • M +
        (ENNReal.ofReal u * ENNReal.ofReal h) • A₂ +
        (ENNReal.ofReal u * ENNReal.ofReal h) • B) =
    ENNReal.ofReal (1 - 2 * h) • M + ((ENNReal.ofReal h * ENNReal.ofReal (1 - u)) • A₁ +
      (ENNReal.ofReal h * ENNReal.ofReal u) • A₂) + ENNReal.ofReal h • B
  rw [mul_comm (ENNReal.ofReal (1 - u)) (ENNReal.ofReal h),
    mul_comm (ENNReal.ofReal u) (ENNReal.ofReal h), ← hM, ← hB]; ac_rfl

private lemma integral_wassersteinQuadMixture {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) (1 / 2))
    {μ α β : TauCeti.WassersteinSpace 2 E} {φ : E → ℝ}
    (hμ : Integrable φ ((μ : ProbabilityMeasure E) : Measure E))
    (hα : Integrable φ ((α : ProbabilityMeasure E) : Measure E))
    (hβ : Integrable φ ((β : ProbabilityMeasure E) : Measure E)) :
    ∫ x, φ x ∂((wassersteinQuadMixture h μ α β : ProbabilityMeasure E) : Measure E) =
      (1 - 2 * h) * ∫ x, φ x ∂((μ : ProbabilityMeasure E) : Measure E) +
        h * ∫ x, φ x ∂((α : ProbabilityMeasure E) : Measure E) +
        h * ∫ x, φ x ∂((β : ProbabilityMeasure E) : Measure E) := by
  rw [wassersteinQuadMixture_toMeasure hh,
    integral_add_measure
      ((hμ.smul_measure ENNReal.ofReal_ne_top).add_measure (hα.smul_measure ENNReal.ofReal_ne_top))
      (hβ.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
      (hα.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [hh.2]), ENNReal.toReal_ofReal hh.1]
  simp only [smul_eq_mul]

private lemma quadMixture_dirac_sub {G : TauCeti.WassersteinSpace 2 E → ℝ}
    {g : TauCeti.WassersteinSpace 2 E → E → ℝ} (hG : HasWassersteinLinearDeriv G g)
    {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) (1 / 2)) (μ β : TauCeti.WassersteinSpace 2 E) (a b : E) :
    let δ : E → TauCeti.WassersteinSpace 2 E := PaperLib.ProbabilityTheory.wassersteinDirac
    IntervalIntegrable
      (fun u ↦ h * (g (wassersteinQuadMixture h μ (wassersteinConvexComb u (δ b) (δ a)) β) a -
        g (wassersteinQuadMixture h μ (wassersteinConvexComb u (δ b) (δ a)) β) b)) volume 0 1 ∧
    G (wassersteinQuadMixture h μ (δ a) β) - G (wassersteinQuadMixture h μ (δ b) β) =
      ∫ u in (0 : ℝ)..1,
        h * (g (wassersteinQuadMixture h μ (wassersteinConvexComb u (δ b) (δ a)) β) a -
          g (wassersteinQuadMixture h μ (wassersteinConvexComb u (δ b) (δ a)) β) b) := by
  intro δ
  have hint : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∫ x, g (wassersteinConvexComb u (wassersteinQuadMixture h μ (δ b) β)
          (wassersteinQuadMixture h μ (δ a) β)) x
          ∂((wassersteinQuadMixture h μ (δ a) β : ProbabilityMeasure E) : Measure E) -
        ∫ x, g (wassersteinConvexComb u (wassersteinQuadMixture h μ (δ b) β)
          (wassersteinQuadMixture h μ (δ a) β)) x
          ∂((wassersteinQuadMixture h μ (δ b) β : ProbabilityMeasure E) : Measure E)) =
      h * (g (wassersteinQuadMixture h μ (wassersteinConvexComb u (δ b) (δ a)) β) a -
        g (wassersteinQuadMixture h μ (wassersteinConvexComb u (δ b) (δ a)) β) b) := fun u hu ↦ by
    let ρ := wassersteinConvexComb u (wassersteinQuadMixture h μ (δ b) β)
      (wassersteinQuadMixture h μ (δ a) β)
    rw [integral_wassersteinQuadMixture hh (hG.integrable_eval ρ μ) (hG.integrable_eval ρ (δ a))
        (hG.integrable_eval ρ β),
      integral_wassersteinQuadMixture hh (hG.integrable_eval ρ μ) (hG.integrable_eval ρ (δ b))
        (hG.integrable_eval ρ β),
      PaperLib.ProbabilityTheory.wassersteinDirac_toMeasure,
      PaperLib.ProbabilityTheory.wassersteinDirac_toMeasure,
      integral_dirac, integral_dirac,
      show ρ = wassersteinQuadMixture h μ (wassersteinConvexComb u (δ b) (δ a)) β from
        wassersteinConvexComb_quadMixture_left hh hu μ (δ b) (δ a) β]; ring
  exact ⟨intervalIntegrable_congr_Icc (hG.intervalIntegrable _ _) hint,
    (hG _ _).2.2.trans <| intervalIntegral.integral_congr fun u hu ↦
      hint u (by rwa [Set.uIcc_of_le zero_le_one] at hu)⟩

variable [SecondCountableTopology E] [StandardBorelSpace E]

/-- **Four-point Schwarz symmetry of the second linear derivative**: if $F : \mathcal{P}_2(E) \to
\mathbb{R}$ has linear derivative $L$ and $\mu \mapsto L(\mu, w)$ has jointly continuous linear
derivative $D^2 L(\cdot, w, \cdot)$, then
$D^2 L(\mu, z_1, z'_1) - D^2 L(\mu, z_1, z'_2) - D^2 L(\mu, z_2, z'_1) + D^2 L(\mu, z_2, z'_2)$
is invariant under $(z_1, z_2) \leftrightarrow (z'_1, z'_2)$. -/
theorem schwarz_secondLinearDeriv_fourPoint {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {L : TauCeti.WassersteinSpace 2 E → E → ℝ}
    {D2L : TauCeti.WassersteinSpace 2 E → E → E → ℝ}
    (hF : HasWassersteinLinearDeriv F L)
    (hL : ∀ w : E, HasWassersteinLinearDeriv (fun μ ↦ L μ w) (fun μ w' ↦ D2L μ w w'))
    (hD2L_cont : Continuous (fun p : TauCeti.WassersteinSpace 2 E × E × E ↦ D2L p.1 p.2.1 p.2.2))
    (μ : TauCeti.WassersteinSpace 2 E) (z₁ z₂ z₁' z₂' : E) :
    D2L μ z₁ z₁' - D2L μ z₁ z₂' - D2L μ z₂ z₁' + D2L μ z₂ z₂' =
      D2L μ z₁' z₁ - D2L μ z₁' z₂ - D2L μ z₂' z₁ + D2L μ z₂' z₂ := by
  let δ : E → TauCeti.WassersteinSpace 2 E := PaperLib.ProbabilityTheory.wassersteinDirac
  let M : E → E → E → E → ℝ → ℝ → ℝ → TauCeti.WassersteinSpace 2 E := fun a b c d h u v ↦
    wassersteinQuadMixture h μ (wassersteinConvexComb u (δ b) (δ a))
      (wassersteinConvexComb v (δ d) (δ c))
  have hM_cont3 : ∀ a b c d : E, Continuous (fun p : (ℝ × ℝ) × ℝ ↦ M a b c d p.1.1 p.1.2 p.2) :=
    fun a b c d ↦ by
      dsimp only [M]; unfold wassersteinQuadMixture
      have hc1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ wassersteinConvexComb p.1.2 (δ b) (δ a)) :=
        continuous_wassersteinConvexComb.comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_const (y := (δ b, δ a))))
      have hc2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ wassersteinConvexComb p.2 (δ d) (δ c)) :=
        continuous_wassersteinConvexComb.comp
          (continuous_snd.prodMk (continuous_const (y := (δ d, δ c))))
      exact continuous_wassersteinConvexComb.comp
        ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_const (y := μ)).prodMk (continuous_wassersteinConvexComb.comp
            ((continuous_const (y := (1 / 2 : ℝ))).prodMk (hc1.prodMk hc2)))))
  let Q : E → E → E → E → ℝ → ℝ := fun a b c d h ↦
    (F (wassersteinQuadMixture h μ (δ a) (δ c)) - F (wassersteinQuadMixture h μ (δ b) (δ c))) -
      (F (wassersteinQuadMixture h μ (δ a) (δ d)) - F (wassersteinQuadMixture h μ (δ b) (δ d)))
  have hQ_symm : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 2), Q z₁ z₂ z₁' z₂' h = Q z₁' z₂' z₁ z₂ h :=
    fun h hh ↦ by
      dsimp only [Q]
      rw [wassersteinQuadMixture_swap hh μ (δ z₁) (δ z₁'),
        wassersteinQuadMixture_swap hh μ (δ z₂) (δ z₁'),
        wassersteinQuadMixture_swap hh μ (δ z₁) (δ z₂'),
        wassersteinQuadMixture_swap hh μ (δ z₂) (δ z₂')]; ring
  have hQ_eq : ∀ a b c d : E, ∀ h ∈ Set.Icc (0 : ℝ) (1 / 2),
      Q a b c d h = h ^ 2 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        (D2L (M a b c d h u v) a c - D2L (M a b c d h u v) a d -
          D2L (M a b c d h u v) b c + D2L (M a b c d h u v) b d) := by
    intro a b c d h hh
    obtain ⟨hII_c, hFc⟩ := quadMixture_dirac_sub hF hh μ (δ c) a b
    obtain ⟨hII_d, hFd⟩ := quadMixture_dirac_sub hF hh μ (δ d) a b
    dsimp only [Q]
    rw [hFc, hFd, ← intervalIntegral.integral_sub hII_c hII_d,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    let α := wassersteinConvexComb u (δ b) (δ a)
    have hL_diff : ∀ w : E,
        IntervalIntegrable (fun v ↦ h * (D2L (M a b c d h u v) w c - D2L (M a b c d h u v) w d))
          volume 0 1 ∧
        L (wassersteinQuadMixture h μ α (δ c)) w - L (wassersteinQuadMixture h μ α (δ d)) w =
          ∫ v in (0 : ℝ)..1, h * (D2L (M a b c d h u v) w c - D2L (M a b c d h u v) w d) :=
      fun w ↦ by
        obtain ⟨hII_w, hw⟩ := quadMixture_dirac_sub (hL w) hh μ α c d
        have hswap : ∀ v ∈ Set.Icc (0 : ℝ) 1,
            wassersteinQuadMixture h μ (wassersteinConvexComb v (δ d) (δ c)) α = M a b c d h u v :=
          fun v _ ↦ wassersteinQuadMixture_swap hh μ _ α
        rw [wassersteinQuadMixture_swap hh μ α (δ c), wassersteinQuadMixture_swap hh μ α (δ d)]
        exact ⟨intervalIntegrable_congr_Icc hII_w fun v hv ↦ by rw [hswap v hv],
          hw.trans <| intervalIntegral.integral_congr fun v hv ↦ by
            rw [hswap v (by rwa [Set.uIcc_of_le zero_le_one] at hv)]⟩
    rw [show h * (L (wassersteinQuadMixture h μ α (δ c)) a -
            L (wassersteinQuadMixture h μ α (δ c)) b) -
          h * (L (wassersteinQuadMixture h μ α (δ d)) a -
            L (wassersteinQuadMixture h μ α (δ d)) b) =
        h * ((L (wassersteinQuadMixture h μ α (δ c)) a -
            L (wassersteinQuadMixture h μ α (δ d)) a) -
          (L (wassersteinQuadMixture h μ α (δ c)) b -
            L (wassersteinQuadMixture h μ α (δ d)) b)) by ring,
      (hL_diff a).2, (hL_diff b).2, ← intervalIntegral.integral_sub (hL_diff a).1 (hL_diff b).1,
      ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans
      (intervalIntegral.integral_const_mul _ _)
  have hlim : ∀ a b c d : E,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2 * Q a b c d (1 / ((n : ℝ) + 2))) atTop
        (𝓝 (D2L μ a c - D2L μ a d - D2L μ b c + D2L μ b d)) := fun a b c d ↦ by
    let ψ : ℝ → ℝ → ℝ → ℝ := fun h u v ↦
      D2L (M a b c d h u v) a c - D2L (M a b c d h u v) a d -
        D2L (M a b c d h u v) b c + D2L (M a b c d h u v) b d
    let Φ : ℝ → ℝ := fun h ↦ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ψ h u v
    have hΦ_zero : Φ 0 = D2L μ a c - D2L μ a d - D2L μ b c + D2L μ b d := by
      simp [Φ, ψ, M, wassersteinQuadMixture_zero]
    have hψ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ψ p.1.1 p.1.2 p.2) :=
      (((hD2L_cont.comp ((hM_cont3 a b c d).prodMk (continuous_const (y := (a, c))))).sub
          (hD2L_cont.comp ((hM_cont3 a b c d).prodMk (continuous_const (y := (a, d)))))).sub
        (hD2L_cont.comp ((hM_cont3 a b c d).prodMk (continuous_const (y := (b, c)))))).add
        (hD2L_cont.comp ((hM_cont3 a b c d).prodMk (continuous_const (y := (b, d)))))
    have hΦ_cont : Continuous Φ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hψ_cont 0 1) 0 1
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        |>.congr fun n ↦ by dsimp; push_cast; ring
    refine (hΦ_zero ▸ hΦ_cont.continuousAt.tendsto.comp hseq).congr fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [hQ_eq a b c d _ ⟨by positivity, by rw [div_le_div_iff₀ hn_pos two_pos]; linarith⟩]
    dsimp only [Function.comp_apply, Φ, ψ]; field_simp [hn_pos.ne']
  have h1 := (hlim z₁ z₂ z₁' z₂').congr fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [hQ_symm _ ⟨by positivity, by rw [div_le_div_iff₀ hn_pos two_pos]; linarith⟩]
  exact tendsto_nhds_unique h1 (hlim z₁' z₂' z₁ z₂)

/-- **Doubly centered Schwarz symmetry of the second linear derivative** in $(z, z')$. -/
theorem schwarz_secondLinearDeriv_centered {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {L : TauCeti.WassersteinSpace 2 E → E → ℝ}
    {D2L : TauCeti.WassersteinSpace 2 E → E → E → ℝ}
    (hF : HasWassersteinLinearDeriv F L)
    (hL : ∀ w : E, HasWassersteinLinearDeriv (fun μ ↦ L μ w) (fun μ w' ↦ D2L μ w w'))
    (hD2L_cont : Continuous (fun p : TauCeti.WassersteinSpace 2 E × E × E ↦ D2L p.1 p.2.1 p.2.2))
    (μ : TauCeti.WassersteinSpace 2 E)
    (hint_left : ∀ w : E,
      Integrable (fun x ↦ D2L μ x w) ((μ : ProbabilityMeasure E) : Measure E))
    (hint_prod : Integrable (fun p : E × E ↦ D2L μ p.1 p.2)
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)))
    (z z' : E) :
    D2L μ z z' - ∫ y, D2L μ z y ∂((μ : ProbabilityMeasure E) : Measure E) -
        ∫ x, D2L μ x z' ∂((μ : ProbabilityMeasure E) : Measure E) +
        ∫ x, ∫ y, D2L μ x y ∂((μ : ProbabilityMeasure E) : Measure E)
          ∂((μ : ProbabilityMeasure E) : Measure E) =
      D2L μ z' z - ∫ y, D2L μ z' y ∂((μ : ProbabilityMeasure E) : Measure E) -
        ∫ x, D2L μ x z ∂((μ : ProbabilityMeasure E) : Measure E) +
        ∫ x, ∫ y, D2L μ x y ∂((μ : ProbabilityMeasure E) : Measure E)
          ∂((μ : ProbabilityMeasure E) : Measure E) := by
  let M := ((μ : ProbabilityMeasure E) : Measure E)
  have h1 : Integrable (fun _ : E × E ↦ D2L μ z z') (M.prod M) := integrable_const _
  have h2 : Integrable (fun p : E × E ↦ D2L μ z p.2) (M.prod M) :=
    ((hL z).integrable_eval μ μ).comp_snd M
  have h3 : Integrable (fun p : E × E ↦ D2L μ p.1 z') (M.prod M) := (hint_left z').comp_fst M
  have h4 : Integrable (fun _ : E × E ↦ D2L μ z' z) (M.prod M) := integrable_const _
  have h5 : Integrable (fun p : E × E ↦ D2L μ z' p.1) (M.prod M) :=
    ((hL z').integrable_eval μ μ).comp_fst M
  have h6 : Integrable (fun p : E × E ↦ D2L μ p.2 z) (M.prod M) := (hint_left z).comp_snd M
  have h7 : Integrable (fun p : E × E ↦ D2L μ p.2 p.1) (M.prod M) := hint_prod.swap
  have heq : ∫ p : E × E,
      ((D2L μ z z' - D2L μ z p.2 - D2L μ p.1 z') + D2L μ p.1 p.2) ∂(M.prod M) =
      ∫ p : E × E,
        ((D2L μ z' z - D2L μ z' p.1 - D2L μ p.2 z) + D2L μ p.2 p.1) ∂(M.prod M) :=
    integral_congr_ae (.of_forall fun p ↦
      schwarz_secondLinearDeriv_fourPoint hF hL hD2L_cont μ z p.1 z' p.2)
  have hlhs : ∫ p : E × E,
      ((D2L μ z z' - D2L μ z p.2 - D2L μ p.1 z') + D2L μ p.1 p.2) ∂(M.prod M) =
      D2L μ z z' - ∫ y, D2L μ z y ∂M - ∫ x, D2L μ x z' ∂M + ∫ x, ∫ y, D2L μ x y ∂M ∂M := by
    have ha := integral_add ((h1.sub h2).sub h3) hint_prod
    have hb := integral_sub (h1.sub h2) h3; have hc := integral_sub h1 h2
    simp only [Pi.sub_apply] at ha hb hc
    rw [ha, hb, hc, integral_const, integral_prod _ h2, integral_prod _ h3,
      integral_prod _ hint_prod]; simp [M, Measure.real]
  have hrhs : ∫ p : E × E,
      ((D2L μ z' z - D2L μ z' p.1 - D2L μ p.2 z) + D2L μ p.2 p.1) ∂(M.prod M) =
      D2L μ z' z - ∫ y, D2L μ z' y ∂M - ∫ x, D2L μ x z ∂M + ∫ x, ∫ y, D2L μ x y ∂M ∂M := by
    have ha := integral_add ((h4.sub h5).sub h6) h7
    have hb := integral_sub (h4.sub h5) h6; have hc := integral_sub h4 h5
    simp only [Pi.sub_apply] at ha hb hc
    rw [ha, hb, hc, integral_const, integral_prod _ h5, integral_prod _ h6,
      integral_prod_symm _ h7, integral_integral hint_prod]; simp [M, Measure.real]
  linarith

/-- **Schwarz symmetry of the second linear derivative**: when
$\int D^2 L(\mu, x, z')\,d\mu(x) = \int D^2 L(\mu, x, z)\,d\mu(x)$, one has
$D^2 L(\mu, z, z') - \int D^2 L(\mu, z, y)\,d\mu(y) =
 D^2 L(\mu, z', z) - \int D^2 L(\mu, z', y)\,d\mu(y)$. -/
theorem schwarz_secondLinearDeriv {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {L : TauCeti.WassersteinSpace 2 E → E → ℝ}
    {D2L : TauCeti.WassersteinSpace 2 E → E → E → ℝ}
    (hF : HasWassersteinLinearDeriv F L)
    (hL : ∀ w : E, HasWassersteinLinearDeriv (fun μ ↦ L μ w) (fun μ w' ↦ D2L μ w w'))
    (hD2L_cont : Continuous (fun p : TauCeti.WassersteinSpace 2 E × E × E ↦ D2L p.1 p.2.1 p.2.2))
    (μ : TauCeti.WassersteinSpace 2 E)
    (hint_left : ∀ w : E,
      Integrable (fun x ↦ D2L μ x w) ((μ : ProbabilityMeasure E) : Measure E))
    (hint_prod : Integrable (fun p : E × E ↦ D2L μ p.1 p.2)
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)))
    {z z' : E}
    (hconst_left : ∫ x, D2L μ x z' ∂((μ : ProbabilityMeasure E) : Measure E) =
      ∫ x, D2L μ x z ∂((μ : ProbabilityMeasure E) : Measure E)) :
    D2L μ z z' - ∫ y, D2L μ z y ∂((μ : ProbabilityMeasure E) : Measure E) =
      D2L μ z' z - ∫ y, D2L μ z' y ∂((μ : ProbabilityMeasure E) : Measure E) := by
  linarith [schwarz_secondLinearDeriv_centered hF hL hD2L_cont μ hint_left hint_prod z z']

end Symmetry

section SeparatedForm

/-- **Separated-form identity for control-independent linear derivatives**. -/
theorem separated_eq_of_linearDeriv_indep {V : Type*}
    {ℓ : TauCeti.WassersteinSpace 2 E → E → V → ℝ}
    {dℓ : TauCeti.WassersteinSpace 2 E → E → V → E → ℝ}
    (hℓ : ∀ x v, HasWassersteinLinearDeriv (fun m ↦ ℓ m x v) (fun m x' ↦ dℓ m x v x'))
    (hindep : ∀ m x v v' x', dℓ m x v x' = dℓ m x v' x')
    (m₀ : TauCeti.WassersteinSpace 2 E) (v₀ : V)
    (m : TauCeti.WassersteinSpace 2 E) (x : E) (v : V) :
    ℓ m x v = ℓ m₀ x v + (ℓ m x v₀ - ℓ m₀ x v₀) := by
  have hv := ((hℓ x v) m₀ m).2.2; have hv₀ := ((hℓ x v₀) m₀ m).2.2
  have hcongr : ∫ s in (0 : ℝ)..1,
      (∫ x', dℓ (wassersteinConvexComb s m₀ m) x v x' ∂((m : ProbabilityMeasure E) : Measure E) -
        ∫ x', dℓ (wassersteinConvexComb s m₀ m) x v x'
          ∂((m₀ : ProbabilityMeasure E) : Measure E)) =
      ∫ s in (0 : ℝ)..1,
      (∫ x', dℓ (wassersteinConvexComb s m₀ m) x v₀ x' ∂((m : ProbabilityMeasure E) : Measure E) -
        ∫ x', dℓ (wassersteinConvexComb s m₀ m) x v₀ x'
          ∂((m₀ : ProbabilityMeasure E) : Measure E)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp_rw [hindep _ x v v₀]
  linarith [hv.trans (hcongr.trans hv₀.symm)]

/-- **Existence of separated-form decomposition**: $\ell(m, x, v) = l(x, v) + f(m, x)$. -/
theorem exists_add_of_linearDeriv_indep {V : Type*} [Nonempty V]
    {ℓ : TauCeti.WassersteinSpace 2 E → E → V → ℝ}
    {dℓ : TauCeti.WassersteinSpace 2 E → E → V → E → ℝ}
    (hℓ : ∀ x v, HasWassersteinLinearDeriv (fun m ↦ ℓ m x v) (fun m x' ↦ dℓ m x v x'))
    (hindep : ∀ m x v v' x', dℓ m x v x' = dℓ m x v' x')
    (m₀ : TauCeti.WassersteinSpace 2 E) :
    ∃ (l : E → V → ℝ) (f : TauCeti.WassersteinSpace 2 E → E → ℝ),
      (∀ x v, l x v = ℓ m₀ x v) ∧ (∀ m x v, ℓ m x v = l x v + f m x) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨fun x v ↦ ℓ m₀ x v, fun m x ↦ ℓ m x v₀ - ℓ m₀ x v₀, fun _ _ ↦ rfl,
    separated_eq_of_linearDeriv_indep hℓ hindep m₀ v₀⟩

end SeparatedForm

end SecondLinearDeriv

section LpConvergence

/-- Dominated $L^2$ convergence from an $L^2$-integrable envelope and almost-everywhere
pointwise convergence on a probability space. -/
theorem tendsto_Lp_of_dominated_ae {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ_fn : ℕ → Ω → E} (hmem : ∀ k, MemLp (θ_fn k) 2 P)
    {θ₀_fn : Ω → E} (hmem₀ : MemLp θ₀_fn 2 P) {g : Ω → ℝ} (hg : MemLp g 2 P)
    (hbdd : ∀ k, ∀ᵐ ω ∂P, ‖θ_fn k ω - θ₀_fn ω‖ ≤ g ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ θ_fn k ω) atTop (𝓝 (θ₀_fn ω))) :
    Tendsto (fun k ↦ (hmem k).toLp (θ_fn k)) atTop (𝓝 (hmem₀.toLp θ₀_fn)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' θ_fn hmem θ₀_fn hmem₀]
  simp_rw [show ∀ k, eLpNorm (θ_fn k - θ₀_fn) 2 P =
      (∫⁻ ω, ‖θ_fn k ω - θ₀_fn ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) from fun k ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hmem k).sub hmem₀).aestronglyMeasurable]; simp]
  have hbound_int : ∫⁻ ω, (‖g ω‖ₑ ^ (2 : ℝ)) ∂P ≠ ∞ := by
    have hlt := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat] at hlt
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
  have hF_meas : ∀ k, AEMeasurable (fun ω ↦ ‖θ_fn k ω - θ₀_fn ω‖ₑ ^ (2 : ℝ)) P := fun k ↦
    ((continuous_eNorm.comp_aestronglyMeasurable
      ((hmem k).sub hmem₀).aestronglyMeasurable).aemeasurable).pow_const (2 : ℝ)
  have hl_zero : Tendsto (fun k ↦ ∫⁻ ω, ‖θ_fn k ω - θ₀_fn ω‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence'
      (bound := fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) (f := fun _ ↦ 0) hF_meas
      (fun k ↦ (hbdd k).mono fun ω hω ↦ ENNReal.rpow_le_rpow
        ((ofReal_norm _).symm.le.trans ((ENNReal.ofReal_le_ofReal hω).trans <| by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm)))
        (by norm_num))
      hbound_int
      (hlim.mono fun ω hω ↦ by
        have hnorm : Tendsto (fun k ↦ ‖θ_fn k ω - θ₀_fn ω‖) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            continuous_norm.continuousAt.tendsto.comp (tendsto_sub_nhds_zero_iff.2 hω)
        have henorm : Tendsto (fun k ↦ ‖θ_fn k ω - θ₀_fn ω‖ₑ) atTop (𝓝 0) :=
          ((ENNReal.continuous_ofReal.tendsto 0).comp hnorm).congr'
            (.of_forall fun _ ↦ by simp [ofReal_norm]) |>.trans_eq (by simp)
        have hr2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp henorm
        rw [ENNReal.zero_rpow_of_pos two_pos] at hr2; exact hr2)
  have hrpow := (ENNReal.continuous_rpow_const (y := (1 / (2 : ℝ)))).tendsto 0 |>.comp hl_zero
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow; exact hrpow

end LpConvergence

end MeasureTheory
