/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Analysis.ODE.PiecewiseGluing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Piecewise Scalar ODEs, Two-Zone Poincaré Maps, and Melnikov Expansions

Smooth two-zone Poincaré return maps and first- and second-order Melnikov variational expansions
for two-zone `T`-periodic scalar ODEs on open spatial domains `Ω ⊆ ℝ`, under standard Lean axioms.

## Main declarations

* `ODE.IsPiecewiseScalarODESolOn`, `ODE.IsPiecewisePeriodicClosedOrbit`,
  `ODE.IsPiecewiseIsolatedLimitCycle`, and `ODE.periodicExtendIco` bridges.
* `ODE.cutoffVectorField`, `ODE.twoZoneCutoffFlow`, `ODE.twoZoneCutoffReturn`,
  `ODE.contDiffOn_and_continuousOn_iteratedFDeriv_quadraticEps`,
  `ODE.contDiff_twoZoneCutoffReturn`, and `ODE.exists_twoZonePoincareReturn_contDiff`.
* `ODE.piecewiseMelnikovM1`, `ODE.piecewiseVariationalShift`, `ODE.piecewiseMelnikovM2`,
  `ODE.piecewisePoincare_deriv_zero_general`, `ODE.piecewisePoincare_deriv_zero_of_unpert_indep`,
  `ODE.piecewisePoincare_second_deriv_zero_of_unpert_indep`, and
  `ODE.twoZonePoincare_melnikov_expansion_poly`.

## References

* Haihua Liang, Jianfeng Huang, *Bifurcation of limit cycles in a class of piecewise smooth
  generalized Abel equations with two asymmetric zones*, arXiv:2603.25149 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ### 1. Two-Zone Piecewise Scalar ODEs, Closed Orbits, and Periodic Gluing -/

section PiecewisePredicates

/-- Two-zone piecewise ODE solution on `[0, T]` with separation time `t₁`. -/
def IsPiecewiseScalarODESolOn (t₁ T : ℝ) (fPlus fMinus : ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ IsNonautODESolOn fPlus x (Icc 0 t₁) ∧
    IsNonautODESolOn fMinus x (Icc t₁ T)

/-- Defining equality for `ODE.IsPiecewiseScalarODESolOn`. -/
theorem isPiecewiseScalarODESolOn_def (t₁ T : ℝ) (fPlus fMinus : ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    IsPiecewiseScalarODESolOn t₁ T fPlus fMinus x = (ContinuousOn x (Icc 0 T) ∧
      IsNonautODESolOn fPlus x (Icc 0 t₁) ∧ IsNonautODESolOn fMinus x (Icc t₁ T)) := by rfl

/-- Characterization of `ODE.IsPiecewiseScalarODESolOn`. -/
@[simp, grind =]
theorem isPiecewiseScalarODESolOn_iff {t₁ T : ℝ} {fPlus fMinus : ℝ → ℝ → ℝ} {x : ℝ → ℝ} :
    IsPiecewiseScalarODESolOn t₁ T fPlus fMinus x ↔ ContinuousOn x (Icc 0 T) ∧
      IsNonautODESolOn fPlus x (Icc 0 t₁) ∧ IsNonautODESolOn fMinus x (Icc t₁ T) := Iff.rfl

/-- `ODE.IsNonautODESolOn` holds automatically on any singleton `[T, T]`. -/
theorem isNonautODESolOn_Icc_self (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (T : ℝ) :
    IsNonautODESolOn f x (Icc T T) := fun t ht ↦ by
  obtain rfl : t = T := le_antisymm ht.2 ht.1
  rw [Icc_self, hasDerivWithinAt_iff_isLittleO, nhdsWithin_singleton]; simp

/-- Any two-zone piecewise solution is continuous on `[0, T]`. -/
theorem IsPiecewiseScalarODESolOn.continuousOn {t₁ T : ℝ} {fPlus fMinus : ℝ → ℝ → ℝ}
    {x : ℝ → ℝ} (hx : IsPiecewiseScalarODESolOn t₁ T fPlus fMinus x) :
    ContinuousOn x (Icc 0 T) := hx.1

/-- On `(0, t₁)`, a two-zone piecewise solution has derivative `fPlus t (x t)`. -/
theorem IsPiecewiseScalarODESolOn.hasDerivAt_left {t₁ T : ℝ} {fPlus fMinus : ℝ → ℝ → ℝ}
    {x : ℝ → ℝ} (hx : IsPiecewiseScalarODESolOn t₁ T fPlus fMinus x) {t : ℝ}
    (ht : t ∈ Ioo 0 t₁) : HasDerivAt x (fPlus t (x t)) t :=
  hx.2.1.hasDerivAt_of_mem_interior (by rwa [interior_Icc])

/-- On `(t₁, T)`, a two-zone piecewise solution has derivative `fMinus t (x t)`. -/
theorem IsPiecewiseScalarODESolOn.hasDerivAt_right {t₁ T : ℝ} {fPlus fMinus : ℝ → ℝ → ℝ}
    {x : ℝ → ℝ} (hx : IsPiecewiseScalarODESolOn t₁ T fPlus fMinus x) {t : ℝ}
    (ht : t ∈ Ioo t₁ T) : HasDerivAt x (fMinus t (x t)) t :=
  hx.2.2.hasDerivAt_of_mem_interior (by rwa [interior_Icc])

/-- Two-zone piecewise periodic closed orbit on `[0, T]`: solution with `x T = x 0`. -/
def IsPiecewisePeriodicClosedOrbit (t₁ T : ℝ) (fPlus fMinus : ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  IsPiecewiseScalarODESolOn t₁ T fPlus fMinus x ∧ x T = x 0

/-- Defining equality for `ODE.IsPiecewisePeriodicClosedOrbit`. -/
theorem isPiecewisePeriodicClosedOrbit_def (t₁ T : ℝ) (fPlus fMinus : ℝ → ℝ → ℝ)
    (x : ℝ → ℝ) : IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x =
      (IsPiecewiseScalarODESolOn t₁ T fPlus fMinus x ∧ x T = x 0) := by rfl

/-- Characterization of `ODE.IsPiecewisePeriodicClosedOrbit`. -/
@[simp, grind =]
theorem isPiecewisePeriodicClosedOrbit_iff {t₁ T : ℝ} {fPlus fMinus : ℝ → ℝ → ℝ}
    {x : ℝ → ℝ} : IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x ↔
      IsPiecewiseScalarODESolOn t₁ T fPlus fMinus x ∧ x T = x 0 := Iff.rfl

/-- Isolated two-zone periodic limit cycle at initial value `ρ₀`. -/
def IsPiecewiseIsolatedLimitCycle (t₁ T : ℝ) (fPlus fMinus : ℝ → ℝ → ℝ) (ρ₀ : ℝ) : Prop :=
  (∃ x, IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x ∧ x 0 = ρ₀) ∧
    ∃ δ > 0, ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ),
      (∃ y, IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus y ∧ y 0 = ρ) → ρ = ρ₀

/-- Defining equality for `ODE.IsPiecewiseIsolatedLimitCycle`. -/
theorem isPiecewiseIsolatedLimitCycle_def (t₁ T : ℝ) (fPlus fMinus : ℝ → ℝ → ℝ) (ρ₀ : ℝ) :
    IsPiecewiseIsolatedLimitCycle t₁ T fPlus fMinus ρ₀ =
      ((∃ x, IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x ∧ x 0 = ρ₀) ∧
        ∃ δ > 0, ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ),
          (∃ y, IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus y ∧ y 0 = ρ) → ρ = ρ₀) := by rfl

/-- Characterization of `ODE.IsPiecewiseIsolatedLimitCycle`. -/
theorem isPiecewiseIsolatedLimitCycle_iff {t₁ T : ℝ} {fPlus fMinus : ℝ → ℝ → ℝ} {ρ₀ : ℝ} :
    IsPiecewiseIsolatedLimitCycle t₁ T fPlus fMinus ρ₀ ↔
      (∃ x, IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x ∧ x 0 = ρ₀) ∧
        ∃ δ > 0, ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ),
          (∃ y, IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus y ∧ y 0 = ρ) → ρ = ρ₀ := Iff.rfl

/-- `periodicExtendIco T x` of any closed orbit is `T`-periodic. -/
theorem IsPiecewisePeriodicClosedOrbit.periodic_periodicExtendIco {t₁ T : ℝ}
    {fPlus fMinus : ℝ → ℝ → ℝ} {x : ℝ → ℝ} (hT : 0 < T)
    (_hx : IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x) :
    Function.Periodic (periodicExtendIco T x) T := ODE.periodic_periodicExtendIco hT x

/-- `periodicExtendIco T x` of any closed orbit is continuous on `ℝ`. -/
theorem IsPiecewisePeriodicClosedOrbit.continuous_periodicExtendIco {t₁ T : ℝ}
    {fPlus fMinus : ℝ → ℝ → ℝ} {x : ℝ → ℝ} (hT : 0 < T)
    (hx : IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x) :
    Continuous (periodicExtendIco T x) :=
  ODE.continuous_periodicExtendIco hT hx.1.continuousOn hx.2.symm

/-- On `[0, T]`, `periodicExtendIco T x` coincides with `x`. -/
theorem IsPiecewisePeriodicClosedOrbit.periodicExtendIco_eqOn {t₁ T : ℝ}
    {fPlus fMinus : ℝ → ℝ → ℝ} {x : ℝ → ℝ} (hT : 0 < T)
    (hx : IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x) :
    EqOn (periodicExtendIco T x) x (Icc 0 T) := fun _ ht ↦
  ODE.periodicExtendIco_eq_of_mem_Icc hT hx.2.symm ht

/-- Away from `{0, t₁}` modulo `T`, `periodicExtendIco T x` solves the zone ODE on `ℝ`. -/
theorem IsPiecewisePeriodicClosedOrbit.hasDerivAt_periodicExtendIco_of_not_mem {t₁ T : ℝ}
    {fPlus fMinus : ℝ → ℝ → ℝ} {x : ℝ → ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T)
    (hx : IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x) {t : ℝ}
    (hs0 : t - (⌊t / T⌋ : ℝ) * T ≠ 0) (hst₁ : t - (⌊t / T⌋ : ℝ) * T ≠ t₁) :
    let s := t - (⌊t / T⌋ : ℝ) * T
    HasDerivAt (periodicExtendIco T x)
      (if s < t₁ then fPlus s (periodicExtendIco T x t)
        else fMinus s (periodicExtendIco T x t)) t := by
  have hT := ht₁.trans_le ht₁T; set n : ℤ := ⌊t / T⌋; set s : ℝ := t - (n : ℝ) * T
  have hs := sub_floor_div_mul_mem_Ico hT t; have hs_pos : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
  have hev : (fun u : ℝ ↦ x (u - (n : ℝ) * T)) =ᶠ[𝓝 t] periodicExtendIco T x := by
    filter_upwards [Ioo_mem_nhds (sub_pos.mp hs_pos) (by linarith [hs.2] : t < ((n : ℝ) + 1) * T)]
      with u hu
    rw [periodicExtendIco_def, Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hT).mpr hu.1.le, (div_lt_iff₀ hT).mpr hu.2⟩]
  have hsh {d : ℝ} (hd : HasDerivAt x d s) := ((hd.comp t ((hasDerivAt_id' t).sub_const
    ((n : ℝ) * T))).congr_deriv (mul_one _)).congr_of_eventuallyEq hev.symm
  dsimp only; rw [periodicExtendIco_def T x t]; rcases lt_or_gt_of_ne hst₁ with hlt | hgt
  · simpa [hlt] using hsh (hx.1.hasDerivAt_left ⟨hs_pos, hlt⟩)
  · simpa [not_lt.mpr hgt.le] using hsh (hx.1.hasDerivAt_right ⟨hgt, hs.2⟩)

private lemma eq_periodicExtendIco_of_periodic {T : ℝ} {x y : ℝ → ℝ} (hT : 0 < T)
    (hy_per : Function.Periodic y T) (hy_eq : EqOn y x (Icc 0 (0 + T))) :
    y = periodicExtendIco T x := by
  ext t; set n : ℤ := ⌊t / T⌋; have hs := sub_floor_div_mul_mem_Ico hT t
  have hp := periodicExtendIco_add_int_mul hT x (t - (n : ℝ) * T) n; rw [sub_add_cancel] at hp
  rw [show y t = y (t - (n : ℝ) * T) by
      simpa [sub_eq_add_neg, neg_mul, Int.cast_neg] using (hy_per.int_mul (-n) t).symm,
    hp, hy_eq (by simpa only [zero_add] using Ico_subset_Icc_self hs),
    periodicExtendIco_eq_of_mem_Ico hT x hs]

/-- When `t₁ = T` and `fPlus` is `T`-periodic in time, `periodicExtendIco T x` is a global
`IsNonautPeriodicODESol T fPlus`. -/
theorem IsPiecewisePeriodicClosedOrbit.isNonautPeriodicODESol_of_t1_eq_T {T : ℝ}
    {fPlus fMinus : ℝ → ℝ → ℝ} {x : ℝ → ℝ} (hT : 0 < T)
    (hf_per : ∀ t y, fPlus (t + T) y = fPlus t y)
    (hx : IsPiecewisePeriodicClosedOrbit T T fPlus fMinus x) :
    IsNonautPeriodicODESol T fPlus (periodicExtendIco T x) := by
  obtain ⟨y, hy_sol, hy_eq, _⟩ := exists_isNonautPeriodicODESol_of_eq_endpoint (K := univ)
    (t₀ := (0 : ℝ)) hT hf_per (fun _ _ ↦ mem_univ _)
    (by rw [zero_add]; exact hx.1.2.1) (by rw [zero_add]; exact hx.2)
  exact eq_periodicExtendIco_of_periodic hT hy_sol.1 hy_eq ▸ hy_sol

/-- When one-sided vector field values match across `t₁` (if `t₁ < T`) and `0 ≡ T`,
`periodicExtendIco T x` is a global `IsNonautPeriodicODESol` for the `T`-periodic extension. -/
theorem IsPiecewisePeriodicClosedOrbit.isNonautPeriodicODESol_of_match {t₁ T : ℝ}
    {fPlus fMinus : ℝ → ℝ → ℝ} {x : ℝ → ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T)
    (hx : IsPiecewisePeriodicClosedOrbit t₁ T fPlus fMinus x)
    (hmatch₁ : t₁ < T → fPlus t₁ (x t₁) = fMinus t₁ (x t₁))
    (hmatch₀ : (if t₁ < T then fMinus T (x T) else fPlus T (x T)) = fPlus 0 (x 0)) :
    let fZone : ℝ → ℝ → ℝ := fun s y ↦ if s < t₁ then fPlus s y else fMinus s y
    let fPer : ℝ → ℝ → ℝ := fun t y ↦ fZone (t - (⌊t / T⌋ : ℝ) * T) y
    IsNonautPeriodicODESol T fPer (periodicExtendIco T x) := by
  intro fZone fPer; have hT := ht₁.trans_le ht₁T
  have hfl₀ u (hu : u ∈ Ico 0 T) : ⌊u / T⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simp [div_nonneg hu.1 hT.le], by simp [(div_lt_one hT).mpr hu.2]⟩
  have hEqT : fPer T (x T) = fPlus 0 (x 0) := by simp [fPer, fZone, div_self hT.ne', ht₁, hx.2]
  have hx_sol : IsNonautODESolOn fPer x (Icc 0 T) := fun t ht ↦ by
    rcases lt_trichotomy t t₁ with hlt | rfl | hgt
    · rw [show fPer t (x t) = fPlus t (x t) by
          simp [fPer, fZone, hfl₀ t ⟨ht.1, hlt.trans_le ht₁T⟩, hlt]]
      exact (hx.1.2.1 t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc 0 T) (Iio_mem_nhds hlt)) fun _ hu ↦ ⟨hu.1.1, hu.2.le⟩)
    · rcases eq_or_lt_of_le ht₁T with rfl | hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl t)] at hmatch₀
        rw [hEqT, ← hmatch₀]; exact hx.1.2.1 t ⟨hT.le, le_rfl⟩
      · rw [show fPer t (x t) = fMinus t (x t) by simp [fPer, fZone, hfl₀ t ⟨ht₁.le, hlt⟩]]
        have hL : HasDerivWithinAt x (fMinus t (x t)) (Icc 0 t) t := by
          rw [← hmatch₁ hlt]; exact hx.1.2.1 t ⟨ht₁.le, le_rfl⟩
        simpa only [Icc_union_Icc_eq_Icc ht₁.le ht₁T] using hL.union (hx.1.2.2 t ⟨le_rfl, ht₁T⟩)
    · refine ((hx.1.2.2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc 0 T) (Ioi_mem_nhds hgt))
        fun _ hu ↦ ⟨hu.2.le, hu.1.2⟩)).congr_deriv ?_
      rcases eq_or_lt_of_le ht.2 with rfl | hltT
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h] at hmatch₀; rw [hEqT, ← hmatch₀]
      · simp [fPer, fZone, hfl₀ t ⟨ht.1, hltT⟩, not_lt.mpr hgt.le]
  obtain ⟨y, hy_sol, hy_eq, _⟩ := exists_isNonautPeriodicODESol_of_eq_endpoint (K := univ)
    (f := fPer) (t₀ := (0 : ℝ)) hT (fun t y ↦ by dsimp only [fPer]; rw [add_div, div_self hT.ne',
      Int.floor_add_one, Int.cast_add, Int.cast_one]; congr 1; ring)
    (fun _ _ ↦ mem_univ _) (by rwa [zero_add]) (by rw [zero_add]; exact hx.2)
  exact eq_periodicExtendIco_of_periodic hT hy_sol.1 hy_eq ▸ hy_sol

end PiecewisePredicates

/-! ### 2. Smooth Cutoff Extension, Two-Zone Poincaré Map, and Regularity -/

section SmoothPoincare

/-- Smoothly localized 2D vector field `(t, (y, ε)) ↦ (χ(y, ε) * f t y ε, 0)` on `ℝ × ℝ`. -/
def cutoffVectorField (χ : ℝ × ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (χ p * f t p.1 p.2, 0)

/-- Defining equality for `ODE.cutoffVectorField`. -/
theorem cutoffVectorField_def (χ : ℝ × ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    cutoffVectorField χ f t p = (χ p * f t p.1 p.2, 0) := by rfl

/-- Evaluation identity for `ODE.cutoffVectorField`. -/
@[simp, grind =]
theorem cutoffVectorField_apply (χ : ℝ × ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    cutoffVectorField χ f t p = (χ p * f t p.1 p.2, 0) := by rfl

/-- Two-zone cutoff state trajectory `y(t; ρ, ε)` on `[0, T]` glued at `t₁`. -/
def twoZoneCutoffFlow (t₁ T : ℝ) (G₁ G₂ : ℝ → ℝ × ℝ → ℝ × ℝ) (ρ ε t : ℝ) : ℝ :=
  if t ≤ t₁ then (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t).1
  else (nonautFlow G₂ t₁ T t₁ (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t₁) t).1

/-- Defining equality for `ODE.twoZoneCutoffFlow`. -/
theorem twoZoneCutoffFlow_def (t₁ T : ℝ) (G₁ G₂ : ℝ → ℝ × ℝ → ℝ × ℝ) (ρ ε t : ℝ) :
    twoZoneCutoffFlow t₁ T G₁ G₂ ρ ε t = if t ≤ t₁ then (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t).1
      else (nonautFlow G₂ t₁ T t₁ (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t₁) t).1 := by rfl

/-- Evaluation identity for `ODE.twoZoneCutoffFlow`. -/
@[simp, grind =]
theorem twoZoneCutoffFlow_apply (t₁ T : ℝ) (G₁ G₂ : ℝ → ℝ × ℝ → ℝ × ℝ) (ρ ε t : ℝ) :
    twoZoneCutoffFlow t₁ T G₁ G₂ ρ ε t = if t ≤ t₁ then (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t).1
      else (nonautFlow G₂ t₁ T t₁ (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t₁) t).1 := by rfl

/-- Two-zone cutoff Poincaré return map `(ρ, ε) ↦ y(T; ρ, ε)`. -/
def twoZoneCutoffReturn (t₁ T : ℝ) (G₁ G₂ : ℝ → ℝ × ℝ → ℝ × ℝ) (ρ ε : ℝ) : ℝ :=
  (nonautFlow G₂ t₁ T t₁ (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t₁) T).1

/-- Defining equality for `ODE.twoZoneCutoffReturn`. -/
theorem twoZoneCutoffReturn_def (t₁ T : ℝ) (G₁ G₂ : ℝ → ℝ × ℝ → ℝ × ℝ) (ρ ε : ℝ) :
    twoZoneCutoffReturn t₁ T G₁ G₂ ρ ε =
      (nonautFlow G₂ t₁ T t₁ (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t₁) T).1 := by rfl

/-- Evaluation identity for `ODE.twoZoneCutoffReturn`. -/
@[simp, grind =]
theorem twoZoneCutoffReturn_apply (t₁ T : ℝ) (G₁ G₂ : ℝ → ℝ × ℝ → ℝ × ℝ) (ρ ε : ℝ) :
    twoZoneCutoffReturn t₁ T G₁ G₂ ρ ε =
      (nonautFlow G₂ t₁ T t₁ (nonautFlow G₁ 0 t₁ 0 (ρ, ε) t₁) T).1 := by rfl

private abbrev ZoneFieldC (m : ℕ) (S : Set ℝ) (U : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ S, ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ f t p.1 p.2) U) ∧ ∀ j ≤ m, ContinuousOn
    (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j (fun p : ℝ × ℝ ↦ f q.1 p.1 p.2) q.2) (S ×ˢ U)

private abbrev ScalarFieldC (m : ℕ) (S Ω : Set ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ S, ContDiffOn ℝ (m : ℕ) (F t) Ω) ∧
    ∀ j ≤ m, ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F q.1) q.2) (S ×ˢ Ω)

private lemma continuousOn_uncurry_of_iter0 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set ℝ} {U : Set E} {G : ℝ → E → F}
    (hG0 : ContinuousOn (fun q : ℝ × E ↦ iteratedFDeriv ℝ 0 (G q.1) q.2) (S ×ˢ U)) :
    ContinuousOn (uncurry G) (S ×ˢ U) :=
  ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn hG0).congr
    fun _ _ ↦ by simp [uncurry]

private lemma continuousOn_fderiv_of_iter1 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set ℝ} {U : Set E} {G : ℝ → E → F}
    (hG1 : ContinuousOn (fun q : ℝ × E ↦ iteratedFDeriv ℝ 1 (G q.1) q.2) (S ×ˢ U)) :
    ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ (G q.1) q.2) (S ×ˢ U) :=
  ((continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn hG1).congr
    fun _ _ ↦ by ext _; simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]

private lemma continuousOn_iteratedFDeriv_bilinear {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set ℝ} {U : Set E} (hU : IsOpen U) :
    ∀ (k : ℕ) {F₁ F₂ F₃ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
      (L : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (A : ℝ → E → F₁) (B : ℝ → E → F₂),
      (∀ t ∈ S, ContDiffOn ℝ k (A t) U) → (∀ t ∈ S, ContDiffOn ℝ k (B t) U) →
      (∀ j ≤ k, ContinuousOn (fun q : ℝ × E ↦ iteratedFDeriv ℝ j (A q.1) q.2) (S ×ˢ U)) →
      (∀ j ≤ k, ContinuousOn (fun q : ℝ × E ↦ iteratedFDeriv ℝ j (B q.1) q.2) (S ×ˢ U)) →
      ContinuousOn (fun q : ℝ × E ↦ iteratedFDeriv ℝ k (fun y ↦ L (A q.1 y) (B q.1 y)) q.2)
        (S ×ˢ U)
  | 0, _, _, _, _, _, _, _, _, _, L, A, B, _, _, hAc, hBc =>
    ((continuousMultilinearCurryFin0 ℝ E _).symm.continuous.comp_continuousOn
      (L.isBoundedBilinearMap.continuous.comp_continuousOn
        (((continuousMultilinearCurryFin0 ℝ E _).continuous.comp_continuousOn
          (hAc 0 le_rfl)).prodMk ((continuousMultilinearCurryFin0 ℝ E _).continuous
            |>.comp_continuousOn (hBc 0 le_rfl))))).congr fun _ _ ↦ by ext _; simp
  | k + 1, _, _, _, _, _, _, _, _, _, L, A, B, hAs, hBs, hAc, hBc => by
    let dA t y := fderiv ℝ (A t) y; let dB t y := fderiv ℝ (B t) y
    have hc {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (A' : ℝ → E → G)
        (h : ∀ j ≤ k + 1, ContinuousOn (fun q ↦ iteratedFDeriv ℝ j (A' q.1) q.2) (S ×ˢ U))
        j (hj : j ≤ k) : ContinuousOn
          (fun q : ℝ × E ↦ iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (A' q.1) y) q.2) (S ×ˢ U) :=
      ((continuousMultilinearCurryRightEquiv' ℝ j E _).continuous.comp_continuousOn
        (h (j + 1) (Nat.succ_le_succ hj))).congr fun _ _ ↦ by
        ext _; simp [iteratedFDeriv_succ_eq_comp_right]
    have hA's t ht := (hAs t ht).fderiv_of_isOpen hU (m := (k : ℕ∞ω)) (by norm_cast)
    have hB's t ht := (hBs t ht).fderiv_of_isOpen hU (m := (k : ℕ∞ω)) (by norm_cast)
    have hle : (k : ℕ∞ω) ≤ (k + 1 : ℕ) := by norm_cast; omega
    refine ((continuousMultilinearCurryRightEquiv' ℝ k E _).symm.continuous.comp_continuousOn
      ((continuousOn_iteratedFDeriv_bilinear hU k (L.precompR E) A dB
        (fun t ht ↦ (hAs t ht).of_le hle) hB's (fun j hj ↦ hAc j (hj.trans (Nat.le_succ k)))
        (hc B hBc)).add (continuousOn_iteratedFDeriv_bilinear hU k (L.precompL E) dA B hA's
        (fun t ht ↦ (hBs t ht).of_le hle) (hc A hAc)
        (fun j hj ↦ hBc j (hj.trans (Nat.le_succ k)))))).congr fun q hq ↦ ?_
    have hq2 := hU.mem_nhds hq.2
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ L (A q.1 z) (B q.1 z)) y) =ᶠ[𝓝 q.2]
        (fun y ↦ L.precompR E (A q.1 y) (dB q.1 y)) +
          fun y ↦ L.precompL E (dA q.1 y) (B q.1 y) :=
      Filter.eventually_of_mem hq2 fun y hy ↦ L.fderiv_of_bilinear
        (((hAs q.1 hq.1).differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy))
        (((hBs q.1 hq.1).differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy))
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      (hev.iteratedFDeriv ℝ k).eq_of_nhds]
    change (continuousMultilinearCurryRightEquiv' ℝ k E _).symm (iteratedFDeriv ℝ k
      ((fun y ↦ (L.precompR E ∘ A q.1) y (dB q.1 y)) +
        fun y ↦ (L.precompL E ∘ dA q.1) y (B q.1 y)) q.2) = _
    rw [iteratedFDeriv_add_apply (((L.precompR E).contDiff.contDiffAt.comp q.2
        (((hAs q.1 hq.1).of_le hle).contDiffAt hq2)).clm_apply ((hB's q.1 hq.1).contDiffAt hq2))
      (((L.precompL E).contDiff.contDiffAt.comp q.2 ((hA's q.1 hq.1).contDiffAt hq2)).clm_apply
        (((hBs q.1 hq.1).of_le hle).contDiffAt hq2))]; rfl

private lemma continuousOn_iteratedFDeriv_epsPow_mul {S Ω V : Set ℝ} (hΩ : IsOpen Ω)
    (hV : IsOpen V) {m : ℕ} (d : ℕ) {F : ℝ → ℝ → ℝ} (hF : ScalarFieldC m S Ω F) :
    ∀ j ≤ m, ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
      iteratedFDeriv ℝ j (fun p : ℝ × ℝ ↦ p.2 ^ d * F q.1 p.1) q.2) (S ×ˢ (Ω ×ˢ V)) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hmk k : Continuous (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) : ℝ → ℝ [×k]→L[ℝ] ℝ) :=
    (continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦
      ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ))).congr fun _ ↦
      ContinuousMultilinearMap.ext fun _ ↦ by simp [mul_comm]
  intro j hj; have hpow : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 ^ d) := contDiff_snd.pow d
  refine continuousOn_iteratedFDeriv_bilinear (hΩ.prod hV) j (ContinuousLinearMap.mul ℝ ℝ)
    (fun _ p ↦ p.2 ^ d) (fun t p ↦ F t p.1) (fun _ _ ↦ (hpow.of_le le_top).contDiffOn)
    (fun t ht ↦ ((hF.1 t ht).comp contDiffOn_fst (prod_subset_preimage_fst _ _)).of_le
      (by exact_mod_cast hj : (j : ℕ∞ω) ≤ m))
    (fun r _ ↦ ((hpow.continuous_iteratedFDeriv (le_top : (r : ℕ∞ω) ≤ ⊤)).comp
      continuous_snd).continuousOn) fun r hr ↦ ?_
  let Lc := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin r ↦ fstL)
  refine ((Lc.continuous.comp (hmk r)).comp_continuousOn ((hF.2 r (hr.trans hj)).comp
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn)
    fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ S ×ˢ (Ω ×ˢ V)) ↦ ⟨hq.1, hq.2.1⟩)).congr fun q hq ↦ ?_
  have hpre : fstL ⁻¹' Ω = Ω ×ˢ univ := by ext ⟨_, _⟩; simp [fstL]
  have hO : IsOpen (Ω ×ˢ univ : Set (ℝ × ℝ)) := hΩ.prod isOpen_univ
  have h1 := ContinuousLinearMap.iteratedFDerivWithin_comp_right fstL
    ((hF.1 q.1 hq.1).of_le (by exact_mod_cast hr.trans hj : (r : ℕ∞ω) ≤ m)) hΩ.uniqueDiffOn
    (hpre ▸ hO.uniqueDiffOn) (by simpa [fstL] using hq.2.1) (le_rfl : (r : ℕ∞ω) ≤ r)
  rw [hpre] at h1; dsimp only [Function.comp_apply] at h1 ⊢
  rw [show (fun p : ℝ × ℝ ↦ F q.1 p.1) = F q.1 ∘ fstL from rfl,
    ← iteratedFDerivWithin_of_isOpen r hO ⟨hq.2.1, mem_univ _⟩, h1,
    show fstL q.2 = q.2.1 from rfl, iteratedFDerivWithin_of_isOpen r hΩ hq.2.1]
  refine ContinuousMultilinearMap.ext fun v ↦ ?_
  have hpi : (fun i ↦ fstL (v i)) = fun i ↦ fstL (v i) • (1 : ℝ) := funext fun _ ↦ by simp
  simp only [Lc, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]
  conv_lhs => rw [hpi, ContinuousMultilinearMap.map_smul_univ]
  simp [iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul]

/-- Verifies `ContDiffOn` and joint `iteratedFDeriv` continuity hypotheses for quadratic-in-`ε`
vector fields `f(t, y, ε) = f₀(t) + ε F₁(t, y) + ε² F₂(t, y)`
on `Icc a b ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)`. -/
theorem contDiffOn_and_continuousOn_iteratedFDeriv_quadraticEps {a b ε₀ : ℝ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) {m : ℕ} {f₀ : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ} (hf₀ : ContinuousOn f₀ (Icc a b))
    (hF₁_sm : ∀ t ∈ Icc a b, ContDiffOn ℝ m (F₁ t) Ω)
    (hF₁_cont : ∀ j ≤ m, ContinuousOn (fun q ↦ iteratedDeriv j (F₁ q.1) q.2) (Icc a b ×ˢ Ω))
    (hF₂_sm : ∀ t ∈ Icc a b, ContDiffOn ℝ m (F₂ t) Ω)
    (hF₂_cont : ∀ j ≤ m, ContinuousOn (fun q ↦ iteratedDeriv j (F₂ q.1) q.2) (Icc a b ×ˢ Ω)) :
    let f : ℝ → ℝ → ℝ → ℝ := fun t y ε ↦ f₀ t + ε * F₁ t y + ε ^ 2 * F₂ t y
    (∀ t ∈ Icc a b, ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ f t p.1 p.2) (Ω ×ˢ Ioo (-ε₀) ε₀)) ∧
    (∀ j ≤ m, ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j (fun p : ℝ × ℝ ↦ f q.1 p.1 p.2) q.2)
      (Icc a b ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀))) := by
  intro f; let U := Ω ×ˢ Ioo (-ε₀) ε₀; have hU : IsOpen U := hΩ.prod isOpen_Ioo
  have hsm {F : ℝ → ℝ → ℝ} (hFs : ∀ t ∈ Icc a b, ContDiffOn ℝ m (F t) Ω) t ht :
      ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ F t p.1) U :=
    (hFs t ht).comp contDiffOn_fst (prod_subset_preimage_fst Ω (Ioo (-ε₀) ε₀))
  refine ⟨fun t ht ↦ (contDiffOn_const.add (contDiffOn_snd.mul (hsm hF₁_sm t ht))).add
      ((contDiffOn_snd.pow 2).mul (hsm hF₂_sm t ht)), fun j hj ↦ ?_⟩
  have h0_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
      iteratedFDeriv ℝ j (fun _ : ℝ × ℝ ↦ f₀ q.1) q.2) (Icc a b ×ˢ U) := by
    cases j with
    | zero =>
      exact ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm.continuous.comp_continuousOn
        (hf₀.comp continuousOn_fst (prod_subset_preimage_fst _ _))).congr fun _ _ ↦ by
        ext _; simp
    | succ k =>
      simpa [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)] using (continuousOn_const :
        ContinuousOn (fun _ : ℝ × (ℝ × ℝ) ↦ (0 : (ℝ × ℝ) [×k + 1]→L[ℝ] ℝ)) (Icc a b ×ˢ U))
  refine ((h0_c.add (continuousOn_iteratedFDeriv_epsPow_mul hΩ isOpen_Ioo 1 ⟨hF₁_sm, hF₁_cont⟩
    j hj)).add (continuousOn_iteratedFDeriv_epsPow_mul hΩ isOpen_Ioo 2 ⟨hF₂_sm, hF₂_cont⟩
    j hj)).congr fun q hq ↦ ?_
  have hj' : (j : ℕ∞ω) ≤ m := by exact_mod_cast hj
  have hq1 := contDiffAt_snd.mul (((hsm hF₁_sm q.1 hq.1).of_le hj').contDiffAt (hU.mem_nhds hq.2))
  have hq2 := (contDiffAt_snd.pow 2).mul
    (((hsm hF₂_sm q.1 hq.1).of_le hj').contDiffAt (hU.mem_nhds hq.2))
  change iteratedFDeriv ℝ j ((fun p : ℝ × ℝ ↦ f₀ q.1 + p.2 * F₁ q.1 p.1) +
    fun p : ℝ × ℝ ↦ p.2 ^ 2 * F₂ q.1 p.1) q.2 = _
  simp only [Pi.add_apply]; rw [iteratedFDeriv_add_apply (contDiffAt_const.add hq1) hq2,
    show (fun p : ℝ × ℝ ↦ f₀ q.1 + p.2 * F₁ q.1 p.1) =
      (fun _ : ℝ × ℝ ↦ f₀ q.1) + fun p : ℝ × ℝ ↦ p.2 * F₁ q.1 p.1 from rfl,
    iteratedFDeriv_add_apply contDiffAt_const hq1]; simp [pow_one]

private lemma cutoffVectorField_global_props {a b ε₀ : ℝ} {Ω : Set ℝ} (hΩ : IsOpen Ω)
    {c₁ : ℝ} (χ₁ : ContDiffBump c₁) (χ₂ : ContDiffBump (0 : ℝ))
    (hχ₁ : closedBall c₁ χ₁.rOut ⊆ Ω) (hχ₂ : closedBall (0 : ℝ) χ₂.rOut ⊆ Ioo (-ε₀) ε₀)
    {m : ℕ} {f : ℝ → ℝ → ℝ → ℝ} (hf : ZoneFieldC (m + 1) (Icc a b) (Ω ×ˢ Ioo (-ε₀) ε₀) f) :
    let χ : ℝ × ℝ → ℝ := fun p ↦ χ₁ p.1 * χ₂ p.2; let G := cutoffVectorField χ f
    (∀ t ∈ Icc a b, ContDiff ℝ (m + 1 : ℕ) (G t)) ∧ (∀ j ≤ m + 1,
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j (G q.1) q.2) (Icc a b ×ˢ univ)) ∧
    (∃ K : ℝ, ∀ t ∈ Icc a b, ∀ p₁ p₂, ‖G t p₁ - G t p₂‖ ≤ K * ‖p₁ - p₂‖) ∧
    (∀ t y ε, y ∈ closedBall c₁ χ₁.rIn → ε ∈ closedBall (0 : ℝ) χ₂.rIn →
      G t (y, ε) = (f t y ε, 0)) := by
  intro χ G; let U := Ω ×ˢ Ioo (-ε₀) ε₀; have hU : IsOpen U := hΩ.prod isOpen_Ioo
  let Kb := closedBall c₁ χ₁.rOut ×ˢ closedBall (0 : ℝ) χ₂.rOut
  have hKc := (isCompact_closedBall c₁ χ₁.rOut).prod (isCompact_closedBall (0 : ℝ) χ₂.rOut)
  have hKs : Kb ⊆ U := prod_mono hχ₁ hχ₂
  have hχ : ContDiff ℝ (m + 1 : ℕ) χ := (χ₁.contDiff.comp contDiff_fst).mul
    (χ₂.contDiff.comp contDiff_snd)
  have hev0 t z (hz : z ∉ Kb) : G t =ᶠ[𝓝 z] 0 :=
    Filter.eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hz) fun p hp ↦ by
      simp only [mem_compl_iff, mem_prod, mem_closedBall, not_and_or, not_le] at hp
      rcases hp with h | h
      exacts [by simp [G, χ, χ₁.zero_of_le_dist h.le], by simp [G, χ, χ₂.zero_of_le_dist h.le]]
  let inlL := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hGsm t (ht : t ∈ Icc a b) : ContDiff ℝ (m + 1 : ℕ) (G t) := contDiff_iff_contDiffAt.mpr
    fun p ↦ by
      by_cases hp : p ∈ U
      · exact inlL.contDiff.contDiffAt.comp p
          (hχ.contDiffAt.mul ((hf.1 t ht).contDiffAt (hU.mem_nhds hp)))
      · exact (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq
          (hev0 t p fun h ↦ hp (hKs h))
  have hGc j (hj : j ≤ m + 1) : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
      iteratedFDeriv ℝ j (G q.1) q.2) (Icc a b ×ˢ univ) := by
    have hj' : (j : ℕ∞ω) ≤ (m + 1 : ℕ) := by exact_mod_cast hj
    have hgl {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hWc : ContinuousOn
        (fun q ↦ iteratedFDeriv ℝ j (G q.1) q.2) (Icc a b ×ˢ W)) t p ht hpW :=
      (hWc (t, p) ⟨ht, hpW⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc a b ×ˢ univ) ((isOpen_univ.prod hW).mem_nhds ⟨trivial, hpW⟩))
        fun _ hq ↦ ⟨hq.1.1, hq.2.2⟩)
    intro ⟨t, p⟩ ⟨ht, _⟩; by_cases hp : p ∈ U
    · refine hgl hU (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin j ↦ ℝ × ℝ) ℝ (ℝ × ℝ) inlL).continuous.comp_continuousOn
        (continuousOn_iteratedFDeriv_bilinear hU j (ContinuousLinearMap.mul ℝ ℝ) (fun _ ↦ χ)
          (fun t p ↦ f t p.1 p.2) (fun _ _ ↦ (hχ.of_le hj').contDiffOn)
          (fun t ht ↦ (hf.1 t ht).of_le hj')
          (fun r hr ↦ ((hχ.continuous_iteratedFDeriv (by exact_mod_cast hr.trans hj :
            (r : ℕ∞ω) ≤ (m + 1 : ℕ))).comp continuous_snd).continuousOn)
          fun r hr ↦ hf.2 r (hr.trans hj))).congr fun q hq ↦ ?_) t p ht hp
      change iteratedFDeriv ℝ j (⇑inlL ∘ fun p : ℝ × ℝ ↦ χ p * f q.1 p.1 p.2) q.2 = _
      rw [inlL.iteratedFDeriv_comp_left ((hχ.of_le hj').contDiffAt.mul
        (((hf.1 q.1 hq.1).of_le hj').contDiffAt (hU.mem_nhds hq.2)))
        (le_rfl : (j : ℕ∞ω) ≤ j)]; rfl
    · refine hgl hKc.isClosed.isOpen_compl ((continuousOn_const : ContinuousOn
        (fun _ : ℝ × (ℝ × ℝ) ↦ (0 : (ℝ × ℝ) [×j]→L[ℝ] (ℝ × ℝ))) _).congr fun q hq ↦ ?_)
        t p ht fun h ↦ hp (hKs h)
      rw [((hev0 q.1 q.2 hq.2).iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with | zero => ext _ <;> simp | succ _ => simp
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod hKc).exists_bound_of_continuousOn
    ((continuousOn_fderiv_of_iter1 (hGc 1 (by omega))).mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨hGsm, hGc, ⟨max K₀ 0, fun t ht p₁ p₂ ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hGsm t ht).differentiable (by simp) z) (fun z _ ↦ by
      by_cases hz : z ∈ Kb
      · exact (hK₀ (t, z) ⟨ht, hz⟩).trans (le_max_left _ _)
      · rw [(hev0 t z hz).fderiv_eq]; simp)
    (mem_univ _) (mem_univ _)⟩,
    fun t y ε hy hε ↦ by simp [G, χ, χ₁.one_of_mem_closedBall hy, χ₂.one_of_mem_closedBall hε]⟩

private lemma nonautFlow_snd_eq {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {K : ℝ} {G : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hGc : ContinuousOn (uncurry G) (Icc a b ×ˢ univ))
    (hGl : ∀ t ∈ Icc a b, ∀ p₁ p₂, ‖G t p₁ - G t p₂‖ ≤ K * ‖p₁ - p₂‖)
    (hGs : ∀ t p, (G t p).2 = 0) (y₀ ε : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    (nonautFlow G a b t₀ (y₀, ε) t).2 = ε := by
  have hi : IntervalIntegrable (fun s ↦ G s (nonautFlow G a b t₀ (y₀, ε) s)) volume t₀ t :=
    ((hGc.comp (continuousOn_id.prodMk (continuousOn_nonautFlow ht₀ hGc hGl (y₀, ε)))
      fun s hs ↦ ⟨hs, mem_univ _⟩).mono (uIcc_subset_Icc ht₀ ht)).intervalIntegrable
  have hs := congrArg Prod.snd (nonautFlow_eq_integral ht₀ hGc hGl (y₀, ε) ht)
  change _ = ε + (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (∫ s in t₀..t, G s (nonautFlow G a b t₀ (y₀, ε) s)) at hs
  rw [← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi] at hs; simpa [hGs] using hs

private def twoZonePathBase {a b K : ℝ} (hab : a ≤ b) (G : ℝ → ℝ × ℝ → ℝ × ℝ)
    (hGc : ContinuousOn (uncurry G) (Icc a b ×ˢ univ))
    (hGl : ∀ t ∈ Icc a b, ∀ p₁ p₂, ‖G t p₁ - G t p₂‖ ≤ K * ‖p₁ - p₂‖) (q : ℝ × ℝ) :
    C(Icc a b, ℝ × ℝ) :=
  ⟨fun t ↦ nonautFlow G a b a q t, (continuousOn_nonautFlow (left_mem_Icc.mpr hab) hGc hGl q
    |>.comp_continuous continuous_subtypeVal fun t ↦ t.property)⟩

private lemma contDiff_nonautFlow_path_nat {m : ℕ} {a b K : ℝ} (hab : a ≤ b)
    {G : ℝ → ℝ × ℝ → ℝ × ℝ} (hGc : ContinuousOn (uncurry G) (Icc a b ×ˢ univ))
    (hGsm : ∀ t ∈ Icc a b, ContDiff ℝ (m + 1 : ℕ) (G t))
    (hGit : ∀ k : ℕ, (k : ℕ∞) ≤ (m + 1 : ℕ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (G q.1) q.2) (Icc a b ×ˢ univ))
    (hGl : ∀ t ∈ Icc a b, ∀ p₁ p₂, ‖G t p₁ - G t p₂‖ ≤ K * ‖p₁ - p₂‖) :
    ContDiff ℝ (m + 1 : ℕ) (twoZonePathBase hab G hGc hGl) := by
  exact_mod_cast contDiff_nonautFlow_path (n := (m : ℕ∞)) (left_mem_Icc.mpr hab) hGc
    (fun t ht ↦ by exact_mod_cast hGsm t ht) (fun k hk ↦ hGit k (by exact_mod_cast hk)) hGl

/-- If `G₁` (on `[0, t₁]`) and `G₂` (on `[t₁, T]`) are `C^{m+1}` with jointly continuous iterated
derivatives and globally Lipschitz in `ℝ × ℝ`, then `ODE.twoZoneCutoffReturn` is globally
`C^{m+1}` on `ℝ × ℝ`. -/
theorem contDiff_twoZoneCutoffReturn {t₁ T K₁ K₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    {m : ℕ} {G₁ G₂ : ℝ → ℝ × ℝ → ℝ × ℝ} (hG₁_sm : ∀ t ∈ Icc 0 t₁, ContDiff ℝ (m + 1 : ℕ) (G₁ t))
    (hG₁_it : ∀ k : ℕ, (k : ℕ∞) ≤ (m + 1 : ℕ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (G₁ q.1) q.2) (Icc 0 t₁ ×ˢ univ))
    (hG₁_lip : ∀ t ∈ Icc 0 t₁, ∀ p₁ p₂, ‖G₁ t p₁ - G₁ t p₂‖ ≤ K₁ * ‖p₁ - p₂‖)
    (hG₂_sm : ∀ t ∈ Icc t₁ T, ContDiff ℝ (m + 1 : ℕ) (G₂ t))
    (hG₂_it : ∀ k : ℕ, (k : ℕ∞) ≤ (m + 1 : ℕ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (G₂ q.1) q.2) (Icc t₁ T ×ˢ univ))
    (hG₂_lip : ∀ t ∈ Icc t₁ T, ∀ p₁ p₂, ‖G₂ t p₁ - G₂ t p₂‖ ≤ K₂ * ‖p₁ - p₂‖) :
    ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ twoZoneCutoffReturn t₁ T G₁ G₂ p.1 p.2) :=
  let c₁ := continuousOn_uncurry_of_iter0 (hG₁_it 0 (by simp))
  let c₂ := continuousOn_uncurry_of_iter0 (hG₂_it 0 (by simp))
  contDiff_fst.comp (((ContinuousMap.evalCLM ℝ ⟨T, right_mem_Icc.mpr ht₁T⟩ :
      C(Icc t₁ T, ℝ × ℝ) →L[ℝ] ℝ × ℝ).contDiff.comp
    (contDiff_nonautFlow_path_nat ht₁T c₂ hG₂_sm hG₂_it hG₂_lip)).comp
    (((ContinuousMap.evalCLM ℝ ⟨t₁, right_mem_Icc.mpr ht₁⟩ :
        C(Icc 0 t₁, ℝ × ℝ) →L[ℝ] ℝ × ℝ).contDiff.comp
      (contDiff_nonautFlow_path_nat ht₁ c₁ hG₁_sm hG₁_it hG₁_lip))))

private lemma nonautFlow_eqOn_of_sub {G : ℝ → ℝ × ℝ → ℝ × ℝ} {a b c K : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hGc : ContinuousOn (uncurry G) (Icc a b ×ˢ univ))
    (hGl : ∀ t ∈ Icc a b, ∀ p₁ p₂, ‖G t p₁ - G t p₂‖ ≤ K * ‖p₁ - p₂‖)
    {x₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} (hγc : ContinuousOn γ (Icc a c)) (hγi : γ a = x₀)
    (hγd : ∀ s ∈ Ioo a c, HasDerivAt γ (G s (γ s)) s) :
    EqOn γ (nonautFlow G a b a x₀) (Icc a c) := fun s hs ↦ by
  have hsub := Icc_subset_Icc_right (b := a) hcb; have h0 := left_mem_Icc.mpr (hac.trans hcb)
  have hGc' := hGc.mono (prod_mono hsub Subset.rfl); have ha := left_mem_Icc.mpr hac
  exact (eq_nonautFlow_of_hasDerivAt (K := K) ha hGc' (fun t ht ↦ hGl t (hsub ht)) hγc hγi hγd
    hs).trans (eq_nonautFlow_of_hasDerivAt (K := K) ha hGc' (fun t ht ↦ hGl t (hsub ht))
      ((continuousOn_nonautFlow h0 hGc hGl x₀).mono hsub) (nonautFlow_init G h0 x₀)
      (fun u hu ↦ hasDerivAt_nonautFlow h0 hGc hGl x₀ ⟨hu.1, hu.2.trans_le hcb⟩) hs).symm

private lemma cutoffFlow_eqOn_of_closedBall {t₁ T c₁ K₁ K₂ b ρ ε : ℝ}
    {χ₁ : ContDiffBump c₁} {χ₂ : ContDiffBump (0 : ℝ)} {fPlus fMinus : ℝ → ℝ → ℝ → ℝ}
    {G₁ G₂ : ℝ → ℝ × ℝ → ℝ × ℝ} (ht₁ : 0 ≤ t₁)
    (hG₁c : ContinuousOn (uncurry G₁) (Icc 0 t₁ ×ˢ univ))
    (hG₁l : ∀ t ∈ Icc 0 t₁, ∀ p₁ p₂, ‖G₁ t p₁ - G₁ t p₂‖ ≤ K₁ * ‖p₁ - p₂‖)
    (hG₁e : ∀ t y ε, y ∈ closedBall c₁ χ₁.rIn → ε ∈ closedBall (0 : ℝ) χ₂.rIn →
      G₁ t (y, ε) = (fPlus t y ε, 0))
    (hG₂c : ContinuousOn (uncurry G₂) (Icc t₁ T ×ˢ univ))
    (hG₂l : ∀ t ∈ Icc t₁ T, ∀ p₁ p₂, ‖G₂ t p₁ - G₂ t p₂‖ ≤ K₂ * ‖p₁ - p₂‖)
    (hG₂e : ∀ t y ε, y ∈ closedBall c₁ χ₁.rIn → ε ∈ closedBall (0 : ℝ) χ₂.rIn →
      G₂ t (y, ε) = (fMinus t y ε, 0))
    (hεc : ε ∈ closedBall (0 : ℝ) χ₂.rIn) (hb : b ∈ Icc 0 T) {z : ℝ → ℝ} (hz₀ : z 0 = ρ)
    (hzc : ContinuousOn z (Icc 0 b))
    (hzL : ∀ s ∈ Ioo 0 (min b t₁), HasDerivAt z (fPlus s (z s) ε) s)
    (hzR : ∀ s ∈ Ioo t₁ b, HasDerivAt z (fMinus s (z s) ε) s)
    (hzB : ∀ s ∈ Icc 0 b, z s ∈ closedBall c₁ χ₁.rIn) :
    EqOn z (twoZoneCutoffFlow t₁ T G₁ G₂ ρ ε) (Icc 0 b) := by
  have hz₁ := nonautFlow_eqOn_of_sub (x₀ := (ρ, ε)) (le_min hb.1 ht₁) (min_le_right b t₁) hG₁c
    hG₁l ((hzc.mono (Icc_subset_Icc_right (min_le_left b t₁))).prodMk (continuousOn_const (c := ε)))
    (by simp [hz₀]) fun s hs ↦ by
      rw [hG₁e s (z s) ε (hzB s ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩) hεc]
      exact (hzL s hs).prodMk (hasDerivAt_const s ε)
  intro s hs; by_cases hle : s ≤ t₁
  · rw [twoZoneCutoffFlow_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    exact congrArg Prod.fst (hz₁ ⟨hs.1, le_min hs.2 hle⟩)
  · have hgt : t₁ < b := (not_le.mp hle).trans_le hs.2
    have hz₂ := nonautFlow_eqOn_of_sub (γ := fun u ↦ (z u, ε))
      (x₀ := nonautFlow G₁ 0 t₁ 0 (ρ, ε) t₁) hgt.le hb.2 hG₂c hG₂l
      ((hzc.mono (Icc_subset_Icc_left ht₁)).prodMk (continuousOn_const (c := ε)))
      (hz₁ ⟨ht₁, (min_eq_right hgt.le).ge⟩) fun u hu ↦ by
        rw [hG₂e u (z u) ε (hzB u ⟨ht₁.trans hu.1.le, hu.2.le⟩) hεc]
        exact (hzR u hu).prodMk (hasDerivAt_const u ε)
    rw [twoZoneCutoffFlow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    exact congrArg Prod.fst (hz₂ ⟨(not_le.mp hle).le, hs.2⟩)

private lemma exists_contDiffBump_covering_Icc_image {T : ℝ} (hT : 0 ≤ T) {Ω : Set ℝ}
    (hΩ : IsOpen Ω) {x₀ : ℝ → ℝ} (hx₀c : ContinuousOn x₀ (Icc 0 T))
    (hx₀m : ∀ t ∈ Icc 0 T, x₀ t ∈ Ω) :
    ∃ (c₁ R₀ δ_Ω : ℝ) (χ₁ : ContDiffBump c₁), 0 ≤ R₀ ∧ 0 < δ_Ω ∧
      χ₁.rIn = R₀ + δ_Ω / 2 ∧ χ₁.rOut = R₀ + δ_Ω ∧
      closedBall c₁ χ₁.rOut ⊆ Ω ∧ ∀ t ∈ Icc 0 T, dist (x₀ t) c₁ ≤ R₀ := by
  let K := x₀ '' Icc 0 T; have hKc := isCompact_Icc.image_of_continuousOn hx₀c
  have hKs : K ⊆ Ω := by rintro _ ⟨t, ht, rfl⟩; exact hx₀m t ht
  let m_x := sInf K; let M_x := sSup K
  have hm := hKc.isClosed.csInf_mem ⟨x₀ 0, 0, ⟨le_rfl, hT⟩, rfl⟩ hKc.bddBelow
  have hM := hKc.isClosed.csSup_mem ⟨x₀ 0, 0, ⟨le_rfl, hT⟩, rfl⟩ hKc.bddAbove
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hΩ m_x (hKs hm)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hΩ M_x (hKs hM)
  let δ_Ω := min δ₁ δ₂ / 2; let c₁ := (m_x + M_x) / 2; let R₀ := (M_x - m_x) / 2
  have hmM := csInf_le hKc.bddBelow hM
  refine ⟨c₁, R₀, δ_Ω, ⟨R₀ + δ_Ω / 2, R₀ + δ_Ω, by dsimp [R₀, δ_Ω]; positivity,
      by dsimp [δ_Ω]; linarith [lt_min hδ₁ hδ₂]⟩,
    by dsimp [R₀]; linarith, div_pos (lt_min hδ₁ hδ₂) two_pos, rfl, rfl, fun z hz ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [mem_closedBall, Real.dist_eq, abs_le] at hz
    rcases lt_or_ge z m_x with hlt | hge
    · exact hb₁ (by rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
                    dsimp [c₁, R₀, δ_Ω] at *; linarith [min_le_left δ₁ δ₂])
    · rcases le_or_gt z M_x with hle | hgt
      exacts [hKs ((isPreconnected_Icc.image x₀ hx₀c).ordConnected.out hm hM ⟨hge, hle⟩),
        hb₂ (by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
                dsimp [c₁, R₀, δ_Ω] at *; linarith [min_le_right δ₁ δ₂])]
  · have h1 := csInf_le hKc.bddBelow ⟨t, ht, rfl⟩; have h2 := le_csSup hKc.bddAbove ⟨t, ht, rfl⟩
    rw [Real.dist_eq, abs_le]; dsimp [c₁, R₀]; constructor <;> linarith

private lemma twoZone_continuousOn_glue {H : ℝ → ℝ → ℝ} {δ t₁ T : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₁T : t₁ ≤ T) {A₁ : ℝ → C(Icc 0 t₁, ℝ × ℝ)} {A₂ : ℝ → C(Icc t₁ T, ℝ × ℝ)}
    (c₁ : Continuous A₁) (c₂ : Continuous A₂)
    (e₁ : ∀ e t (ht : t ∈ Icc 0 t₁), H e t = (A₁ e ⟨t, ht⟩).1)
    (e₂ : ∀ e t (ht : t ∈ Icc t₁ T), H e t = (A₂ e ⟨t, ht⟩).1) :
    ContinuousOn (uncurry H) (Ioo (-δ) δ ×ˢ Icc 0 T) := by
  have hseg {a b : ℝ} (hab : a ≤ b) {A : ℝ → C(Icc a b, ℝ × ℝ)} (c : Continuous A)
      (e : ∀ x t (ht : t ∈ Icc a b), H x t = (A x ⟨t, ht⟩).1) :
      ContinuousOn (uncurry H) (univ ×ˢ Icc a b) :=
    ((continuous_fst.comp (continuous_eval.comp (c.prodMap (continuous_projIcc (h := hab)))))
      |>.continuousOn).congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ (e x t ht).trans (by simp [projIcc_of_mem hab ht])
  have hu := (hseg ht₁ c₁ e₁).union_of_isClosed (hseg ht₁T c₂ e₂)
    (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  rw [← prod_union, Icc_union_Icc_eq_Icc ht₁ ht₁T] at hu
  exact hu.mono (prod_mono (subset_univ _) Subset.rfl)

private lemma hasDerivAt_c1_cm_fst {a b : ℝ} {Ψ : ℝ → C(Icc a b, ℝ × ℝ)} (hΨ : ContDiff ℝ 1 Ψ)
    (s : Icc a b) (ε : ℝ) : HasDerivAt (fun e ↦ (Ψ e s).1) (deriv Ψ ε s).1 ε :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousMap.evalCLM ℝ s)).hasFDerivAt.comp_hasDerivAt ε
    (hΨ.differentiable one_ne_zero ε).hasDerivAt

private lemma exists_twoZonePoincare_core {t₁ T ε₀ ρ₀ : ℝ} {Ω : Set ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hε₀ : 0 < ε₀) (hΩ : IsOpen Ω) {m : ℕ}
    {fPlus fMinus : ℝ → ℝ → ℝ → ℝ}
    (hfPlus : ZoneFieldC (m + 1) (Icc 0 t₁) (Ω ×ˢ Ioo (-ε₀) ε₀) fPlus)
    (hfMinus : ZoneFieldC (m + 1) (Icc t₁ T) (Ω ×ˢ Ioo (-ε₀) ε₀) fMinus)
    {x₀ : ℝ → ℝ} (hx₀_init : x₀ 0 = ρ₀) (hx₀_mem : ∀ t ∈ Icc 0 T, x₀ t ∈ Ω)
    (hx₀_sol : IsPiecewiseScalarODESolOn t₁ T
      (fun t y ↦ fPlus t y 0) (fun t y ↦ fMinus t y 0) x₀) :
    ∃ (P : ℝ → ℝ → ℝ) (y : ℝ → ℝ → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ ε₀ ∧
      ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2) ∧
      (∀ ρ ∈ ball ρ₀ δ, ∀ ε ∈ ball 0 δ, ρ ∈ Ω ∧ ε ∈ Ioo (-ε₀) ε₀ ∧
        y ρ ε 0 = ρ ∧ y ρ ε T = P ρ ε ∧ (∀ t ∈ Icc 0 T, y ρ ε t ∈ Ω) ∧
        IsPiecewiseScalarODESolOn t₁ T
          (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) (y ρ ε) ∧
        (∀ z, IsPiecewiseScalarODESolOn t₁ T (fun t u ↦ fPlus t u ε)
          (fun t u ↦ fMinus t u ε) z → z 0 = ρ → EqOn z (y ρ ε) (Icc 0 T)) ∧
        ((∃ z, IsPiecewisePeriodicClosedOrbit t₁ T (fun t u ↦ fPlus t u ε)
          (fun t u ↦ fMinus t u ε) z ∧ z 0 = ρ) ↔ P ρ ε = ρ)) ∧
      EqOn (y ρ₀ 0) x₀ (Icc 0 T) ∧
      (∀ ρ, ContinuousOn (uncurry (y ρ)) (Ioo (-δ) δ ×ˢ Icc 0 T) ∧ ∃ v : ℝ → ℝ → ℝ,
        (∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, HasDerivAt (fun e ↦ y ρ e t) (v ε t) ε) ∧
        ContinuousOn (uncurry v) (Ioo (-δ) δ ×ˢ Icc 0 T)) := by
  have hT := ht₁.trans_le ht₁T
  obtain ⟨c₁, R₀, δ_Ω, χ₁, -, hδ_Ω, hrIn, _, hχ₁, hx₀_dist⟩ :=
    exists_contDiffBump_covering_Icc_image hT.le hΩ hx₀_sol.continuousOn hx₀_mem
  let χ₂ : ContDiffBump (0 : ℝ) := ⟨ε₀ / 3, ε₀ / 2, by positivity, by linarith⟩
  have hχ₂ : closedBall (0 : ℝ) χ₂.rOut ⊆ Ioo (-ε₀) ε₀ := (closedBall_subset_ball
    (by linarith : ε₀ / 2 < ε₀)).trans fun x hx ↦ by simpa [Real.dist_eq, abs_lt] using hx
  let χ (p : ℝ × ℝ) := χ₁ p.1 * χ₂ p.2
  let G₁ := cutoffVectorField χ fPlus; let G₂ := cutoffVectorField χ fMinus
  obtain ⟨hG₁_sm, hG₁_it, ⟨K₁, hG₁_lip⟩, hG₁_eq⟩ :=
    cutoffVectorField_global_props hΩ χ₁ χ₂ hχ₁ hχ₂ hfPlus
  obtain ⟨hG₂_sm, hG₂_it, ⟨K₂, hG₂_lip⟩, hG₂_eq⟩ :=
    cutoffVectorField_global_props hΩ χ₁ χ₂ hχ₁ hχ₂ hfMinus
  have hG₁_c := continuousOn_uncurry_of_iter0 (hG₁_it 0 (Nat.zero_le _))
  have hG₂_c := continuousOn_uncurry_of_iter0 (hG₂_it 0 (Nat.zero_le _))
  let y := twoZoneCutoffFlow t₁ T G₁ G₂; let P := twoZoneCutoffReturn t₁ T G₁ G₂
  have hx₀_eq : EqOn x₀ (y ρ₀ 0) (Icc 0 T) := cutoffFlow_eqOn_of_closedBall ht₁.le hG₁_c
    hG₁_lip hG₁_eq hG₂_c hG₂_lip hG₂_eq (by simp [χ₂.rIn_pos.le]) ⟨hT.le, le_rfl⟩ hx₀_init
    hx₀_sol.continuousOn (fun s hs ↦ hx₀_sol.hasDerivAt_left ⟨hs.1, hs.2.trans_le
      (min_le_right _ _)⟩) (fun s hs ↦ hx₀_sol.hasDerivAt_right hs)
    fun t ht ↦ (hx₀_dist t ht).trans (by rw [hrIn]; linarith)
  let t₁_L : Icc 0 t₁ := ⟨t₁, right_mem_Icc.mpr ht₁.le⟩
  let Φ₁ := twoZonePathBase ht₁.le G₁ hG₁_c hG₁_lip
  let Φ₂ : ℝ × ℝ → C(Icc t₁ T, ℝ × ℝ) := fun p ↦ twoZonePathBase ht₁T G₂ hG₂_c hG₂_lip (Φ₁ p t₁_L)
  have b₁ := contDiff_nonautFlow_path_nat ht₁.le hG₁_c hG₁_sm
    (fun k hk ↦ hG₁_it k (by exact_mod_cast hk)) hG₁_lip
  have hΦ₂_sm : ContDiff ℝ (m + 1 : ℕ) Φ₂ := (contDiff_nonautFlow_path_nat ht₁T hG₂_c hG₂_sm
    (fun k hk ↦ hG₂_it k (by exact_mod_cast hk)) hG₂_lip).comp
    ((ContinuousMap.evalCLM ℝ t₁_L : C(Icc 0 t₁, ℝ × ℝ) →L[ℝ] ℝ × ℝ).contDiff.comp b₁)
  have hy_Φ₁ p t (ht : t ∈ Icc 0 t₁) : y p.1 p.2 t = (Φ₁ p ⟨t, ht⟩).1 := by
    simp [y, twoZoneCutoffFlow_apply, ht.2, Φ₁, twoZonePathBase]
  have hy_Φ₂ p t (ht : t ∈ Icc t₁ T) : y p.1 p.2 t = (Φ₂ p ⟨t, ht⟩).1 := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [y, Φ₂, Φ₁, twoZonePathBase, t₁_L, nonautFlow_init _ (left_mem_Icc.mpr ht₁T)]
    · simp [y, Φ₂, Φ₁, twoZonePathBase, t₁_L, not_le.mpr hlt]
  obtain ⟨δ₁, hδ₁, hbΦ₁⟩ := Metric.continuousAt_iff.mp
    (b₁.continuous.continuousAt (x := (ρ₀, 0))) (δ_Ω / 2) (half_pos hδ_Ω)
  obtain ⟨δ₂, hδ₂, hbΦ₂⟩ := Metric.continuousAt_iff.mp
    (hΦ₂_sm.continuous.continuousAt (x := (ρ₀, 0))) (δ_Ω / 2) (half_pos hδ_Ω)
  let δ := min (min δ₁ δ₂) (min χ₂.rIn (δ_Ω / 2))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min χ₂.rIn_pos (half_pos hδ_Ω))
  have hδχ : δ ≤ χ₂.rIn := (min_le_right _ _).trans (min_le_left _ _)
  have hε_sub : ball (0 : ℝ) δ ⊆ closedBall (0 : ℝ) χ₂.rIn := fun _ hε ↦
    ball_subset_closedBall ((mem_ball.mp hε).trans_le hδχ)
  have hy_ball ρ (hρ : ρ ∈ ball ρ₀ δ) ε (hε : ε ∈ ball 0 δ) t (ht : t ∈ Icc 0 T) :
      y ρ ε t ∈ ball c₁ χ₁.rIn := by
    have hlt d (hd : δ ≤ d) := max_lt ((mem_ball.mp hρ).trans_le hd) ((mem_ball.mp hε).trans_le hd)
    have hdx : dist (y ρ ε t) (x₀ t) < δ_Ω / 2 := by
      rw [hx₀_eq ht]; by_cases hle : t ≤ t₁
      · rw [hy_Φ₁ (ρ, ε) t ⟨ht.1, hle⟩, hy_Φ₁ (ρ₀, 0) t ⟨ht.1, hle⟩]
        exact (le_max_left _ _).trans_lt ((ContinuousMap.dist_apply_le_dist _).trans_lt
          (hbΦ₁ (hlt δ₁ ((min_le_left _ _).trans (min_le_left _ _)))))
      · have hm : t ∈ Icc t₁ T := ⟨(not_le.mp hle).le, ht.2⟩
        rw [hy_Φ₂ (ρ, ε) t hm, hy_Φ₂ (ρ₀, 0) t hm]
        exact (le_max_left _ _).trans_lt ((ContinuousMap.dist_apply_le_dist _).trans_lt
          (hbΦ₂ (hlt δ₂ ((min_le_left _ _).trans (min_le_right _ _)))))
    rw [mem_ball, hrIn]; linarith [hx₀_dist t ht, dist_triangle (y ρ ε t) (x₀ t) c₁]
  have hsol ρ (hρ : ρ ∈ ball ρ₀ δ) ε (hε : ε ∈ ball 0 δ) : IsPiecewiseScalarODESolOn t₁ T
      (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) (y ρ ε) := by
    have hseg {a b K : ℝ} {G : ℝ → ℝ × ℝ → ℝ × ℝ} {F : ℝ → ℝ → ℝ → ℝ} {q₀ : ℝ × ℝ} (hab : a ≤ b)
        (hs : Icc a b ⊆ Icc 0 T) (hGc : ContinuousOn (uncurry G) (Icc a b ×ˢ univ))
        (hGl : ∀ t ∈ Icc a b, ∀ p₁ p₂, ‖G t p₁ - G t p₂‖ ≤ K * ‖p₁ - p₂‖)
        (hGe : ∀ t y ε, y ∈ closedBall c₁ χ₁.rIn → ε ∈ closedBall (0 : ℝ) χ₂.rIn →
          G t (y, ε) = (F t y ε, 0)) (hq₂ : q₀.2 = ε) (hGs : ∀ t p, (G t p).2 = 0)
        (hEq : EqOn (y ρ ε) (fun t ↦ (nonautFlow G a b a q₀ t).1) (Icc a b)) :
        IsNonautODESolOn (fun t z ↦ F t z ε) (y ρ ε) (Icc a b) := fun t ht ↦ by
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_nonautFlow (left_mem_Icc.mpr hab) hGc hGl q₀ ht)
      rw [show nonautFlow G a b a q₀ t = (y ρ ε t, ε) from Prod.ext (hEq ht).symm (hq₂ ▸
          nonautFlow_snd_eq (left_mem_Icc.mpr hab) hGc hGl hGs q₀.1 q₀.2 ht),
        hGe t (y ρ ε t) ε (ball_subset_closedBall (hy_ball ρ hρ ε hε t (hs ht)))
          (hε_sub hε)] at hd
      exact hd.congr_of_eventuallyEq_of_mem (eventuallyEq_nhdsWithin_of_eqOn hEq) ht
    exact ⟨(twoZone_continuousOn_glue (H := fun _ t ↦ y ρ ε t) (δ := 1) ht₁.le ht₁T
        continuous_const continuous_const (fun _ ↦ hy_Φ₁ (ρ, ε)) (fun _ ↦ hy_Φ₂ (ρ, ε))).comp
        (continuousOn_const (c := (0 : ℝ)).prodMk continuousOn_id)
        fun _ ht ↦ ⟨⟨by norm_num, by norm_num⟩, ht⟩,
      hseg ht₁.le (Icc_subset_Icc_right ht₁T) hG₁_c hG₁_lip hG₁_eq rfl (fun _ _ ↦ rfl)
        (hy_Φ₁ (ρ, ε)),
      hseg ht₁T (Icc_subset_Icc_left ht₁.le) hG₂_c hG₂_lip hG₂_eq (nonautFlow_snd_eq
        (left_mem_Icc.mpr ht₁.le) hG₁_c hG₁_lip (fun _ _ ↦ rfl) ρ ε
        (right_mem_Icc.mpr ht₁.le)) (fun _ _ ↦ rfl) (hy_Φ₂ (ρ, ε))⟩
  have h_uniq ρ (hρ : ρ ∈ ball ρ₀ δ) ε (hε : ε ∈ ball 0 δ) z
      (hz_sol : IsPiecewiseScalarODESolOn t₁ T (fun t u ↦ fPlus t u ε)
        (fun t u ↦ fMinus t u ε) z) (hz_init : z 0 = ρ) : EqOn z (y ρ ε) (Icc 0 T) := by
    have h_eq {b : ℝ} (hb : b ∈ Icc 0 T) (hb_b : ∀ s ∈ Icc 0 b, z s ∈ closedBall c₁ χ₁.rIn) :=
      cutoffFlow_eqOn_of_closedBall ht₁.le hG₁_c hG₁_lip hG₁_eq hG₂_c hG₂_lip hG₂_eq (hε_sub hε)
        hb hz_init (hz_sol.continuousOn.mono (Icc_subset_Icc_right hb.2))
        (fun s hs ↦ hz_sol.hasDerivAt_left ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)
        (fun s hs ↦ hz_sol.hasDerivAt_right ⟨hs.1, hs.2.trans_le hb.2⟩) hb_b
    refine h_eq ⟨hT.le, le_rfl⟩ fun t ht ↦ ball_subset_closedBall ?_
    let S := {u ∈ Icc 0 T | χ₁.rIn ≤ dist (z u) c₁}; by_contra hnot
    have hSc : IsClosed S := (continuous_dist.comp_continuousOn (hz_sol.continuousOn.prodMk
      continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let τ := sInf S; have hSb : BddBelow S := ⟨0, fun _ (h : _ ∈ S) ↦ h.1.1⟩
    have hτ := hSc.csInf_mem ⟨t, ht, not_lt.mp hnot⟩ hSb
    have hτp : 0 < τ := lt_of_le_of_ne hτ.1.1 fun h0 ↦ (by simpa [τ, ← h0] using hτ :
      (0 : ℝ) ∈ S).2.not_gt (by simpa [hz_init, y, twoZoneCutoffFlow_apply, ht₁.le,
        nonautFlow_init] using hy_ball ρ hρ ε hε 0 ⟨le_rfl, hT.le⟩)
    have hno {u : ℝ} (hu : u ∈ Icc 0 τ) (hlt : u < τ) : z u ∈ closedBall c₁ χ₁.rIn := by_contra
      fun hnm ↦ (csInf_le hSb ⟨⟨hu.1, hu.2.trans hτ.1.2⟩, (not_le.mp hnm).le⟩).not_gt hlt
    refine hτ.2.not_gt (h_eq hτ.1 (fun s hs ↦ ?_) (right_mem_Icc.mpr hτp.le) ▸
      hy_ball ρ hρ ε hε τ hτ.1)
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have : (𝓝[Ioo 0 τ] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hτp.ne]; exact right_mem_Icc.mpr hτp.le)
      exact isClosed_closedBall.mem_of_tendsto ((hz_sol.continuousOn.continuousWithinAt
        hτ.1).mono_left (nhdsWithin_mono τ fun (u : ℝ) (hu : u ∈ Ioo 0 τ) ↦
          ⟨hu.1.le, hu.2.le.trans hτ.1.2⟩))
        (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ hno ⟨hu.1.le, hu.2.le⟩ hu.2)
    · exact hno hs hlt
  refine ⟨P, y, δ, hδ, by linarith [show δ ≤ ε₀ / 3 from hδχ],
    contDiff_twoZoneCutoffReturn ht₁.le ht₁T hG₁_sm (fun k hk ↦ hG₁_it k (by exact_mod_cast hk))
      hG₁_lip hG₂_sm (fun k hk ↦ hG₂_it k (by exact_mod_cast hk)) hG₂_lip,
    fun ρ hρ ε hε ↦ ?_, hx₀_eq.symm, fun ρ ↦ ?_⟩
  · have hy0 : y ρ ε 0 = ρ := by simp [y, twoZoneCutoffFlow_apply, ht₁.le, nonautFlow_init]
    have hyT : y ρ ε T = P ρ ε := by rw [hy_Φ₂ (ρ, ε) T ⟨ht₁T, le_rfl⟩]; simp [P, Φ₂, Φ₁,
      twoZoneCutoffReturn_apply, t₁_L, twoZonePathBase]
    have hm_in {c : ℝ} {χb : ContDiffBump c} {z : ℝ} (hz : z ∈ closedBall c χb.rIn) :=
      closedBall_subset_closedBall χb.rIn_lt_rOut.le hz
    refine ⟨hχ₁ (hm_in (ball_subset_closedBall (by
        simpa [hy0] using hy_ball ρ hρ ε hε 0 ⟨le_rfl, hT.le⟩))),
      hχ₂ (hm_in (hε_sub hε)), hy0, hyT, fun t ht ↦ hχ₁ (hm_in (ball_subset_closedBall
        (hy_ball ρ hρ ε hε t ht))), hsol ρ hρ ε hε, h_uniq ρ hρ ε hε,
      ⟨fun ⟨z, hz, hz0⟩ ↦ by rw [← hyT, ← h_uniq ρ hρ ε hε z hz.1 hz0 ⟨hT.le, le_rfl⟩, hz.2, hz0],
       fun hP ↦ ⟨y ρ ε, ⟨hsol ρ hρ ε hε, hyT.trans (hP.trans hy0.symm)⟩, hy0⟩⟩⟩
  · let Ψ₁ : ℝ → C(Icc 0 t₁, ℝ × ℝ) := fun ε ↦ Φ₁ (ρ, ε)
    let Ψ₂ : ℝ → C(Icc t₁ T, ℝ × ℝ) := fun ε ↦ Φ₂ (ρ, ε)
    have hΨ₁ : ContDiff ℝ 1 Ψ₁ := (b₁.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
    have hΨ₂ : ContDiff ℝ 1 Ψ₂ :=
      (hΦ₂_sm.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
    let t₁_R : Icc t₁ T := ⟨t₁, left_mem_Icc.mpr ht₁T⟩
    let π₁ := projIcc 0 t₁ ht₁.le; let π₂ := projIcc t₁ T ht₁T
    let v : ℝ → ℝ → ℝ := fun ε t ↦ if t ≤ t₁ then (deriv Ψ₁ ε (π₁ t)).1 else (deriv Ψ₂ ε (π₂ t)).1
    refine ⟨twoZone_continuousOn_glue ht₁.le ht₁T hΨ₁.continuous hΨ₂.continuous
        (fun e ↦ hy_Φ₁ (ρ, e)) (fun e ↦ hy_Φ₂ (ρ, e)), v, fun ε _ t ht ↦ ?_,
      twoZone_continuousOn_glue ht₁.le ht₁T (hΨ₁.continuous_deriv le_rfl)
        (hΨ₂.continuous_deriv le_rfl) (fun e t ht ↦ by simp [v, ht.2, π₁, projIcc_of_mem ht₁.le ht])
        fun e t ht ↦ ?_⟩
    · by_cases hle : t ≤ t₁
      · exact ((hasDerivAt_c1_cm_fst hΨ₁ ⟨t, ht.1, hle⟩ ε).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun e ↦ hy_Φ₁ (ρ, e) t ⟨ht.1, hle⟩)).congr_deriv
          (by simp [v, hle, π₁, projIcc_of_mem ht₁.le ⟨ht.1, hle⟩])
      · have hm : t ∈ Icc t₁ T := ⟨(not_le.mp hle).le, ht.2⟩
        exact ((hasDerivAt_c1_cm_fst hΨ₂ ⟨t, hm⟩ ε).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun e ↦ hy_Φ₂ (ρ, e) t hm)).congr_deriv
          (by simp [v, hle, π₂, projIcc_of_mem ht₁T hm])
    · dsimp [v, π₂]; rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          show π₁ t₁ = t₁_L from projIcc_of_mem ht₁.le (right_mem_Icc.mpr ht₁.le)]
        exact (hasDerivAt_c1_cm_fst hΨ₁ t₁_L e).unique ((hasDerivAt_c1_cm_fst hΨ₂ t₁_R e)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
            simp [Ψ₁, Ψ₂, Φ₁, Φ₂, twoZonePathBase, t₁_L, t₁_R,
              nonautFlow_init _ (left_mem_Icc.mpr ht₁T)]))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge, projIcc_of_mem ht₁T ht]

/-- **Existence and `C^{m+1}` smoothness of the two-zone Poincaré return map** near an unperturbed
orbit `x₀` in an arbitrary open spatial domain `Ω ⊆ ℝ`. -/
theorem exists_twoZonePoincareReturn_contDiff {t₁ T ε₀ ρ₀ : ℝ} {Ω : Set ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hε₀ : 0 < ε₀) (hΩ : IsOpen Ω) {m : ℕ}
    {fPlus fMinus : ℝ → ℝ → ℝ → ℝ}
    (hfPlus_sm : ∀ t ∈ Icc 0 t₁,
      ContDiffOn ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ fPlus t p.1 p.2) (Ω ×ˢ Ioo (-ε₀) ε₀))
    (hfPlus_cont : ∀ j ≤ m + 1, ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j
      (fun p : ℝ × ℝ ↦ fPlus q.1 p.1 p.2) q.2) (Icc 0 t₁ ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)))
    (hfMinus_sm : ∀ t ∈ Icc t₁ T,
      ContDiffOn ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ fMinus t p.1 p.2) (Ω ×ˢ Ioo (-ε₀) ε₀))
    (hfMinus_cont : ∀ j ≤ m + 1, ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j
      (fun p : ℝ × ℝ ↦ fMinus q.1 p.1 p.2) q.2) (Icc t₁ T ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)))
    {x₀ : ℝ → ℝ} (hx₀_init : x₀ 0 = ρ₀) (hx₀_mem : ∀ t ∈ Icc 0 T, x₀ t ∈ Ω)
    (hx₀_sol : IsPiecewiseScalarODESolOn t₁ T
      (fun t y ↦ fPlus t y 0) (fun t y ↦ fMinus t y 0) x₀) :
    ∃ (P : ℝ → ℝ → ℝ) (y : ℝ → ℝ → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2) ∧
      (∀ ρ ∈ ball ρ₀ δ, ∀ ε ∈ ball 0 δ, ρ ∈ Ω ∧ ε ∈ Ioo (-ε₀) ε₀ ∧
        y ρ ε 0 = ρ ∧ y ρ ε T = P ρ ε ∧ (∀ t ∈ Icc 0 T, y ρ ε t ∈ Ω) ∧
        IsPiecewiseScalarODESolOn t₁ T (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) (y ρ ε) ∧
        (∀ z, IsPiecewiseScalarODESolOn t₁ T (fun t u ↦ fPlus t u ε)
          (fun t u ↦ fMinus t u ε) z → z 0 = ρ → EqOn z (y ρ ε) (Icc 0 T)) ∧
        ((∃ z, IsPiecewisePeriodicClosedOrbit t₁ T (fun t u ↦ fPlus t u ε)
          (fun t u ↦ fMinus t u ε) z ∧ z 0 = ρ) ↔ P ρ ε = ρ)) ∧
      EqOn (y ρ₀ 0) x₀ (Icc 0 T) := by
  obtain ⟨P, y, δ, hδ, -, hP_sm, hcap, heq, -⟩ := exists_twoZonePoincare_core ht₁ ht₁T hε₀ hΩ
    ⟨hfPlus_sm, hfPlus_cont⟩ ⟨hfMinus_sm, hfMinus_cont⟩ hx₀_init hx₀_mem hx₀_sol
  exact ⟨P, y, δ, hδ, hP_sm, hcap, heq⟩

end SmoothPoincare

/-! ### 3. First- and Second-Order Piecewise Melnikov Variational Expansions -/

section MelnikovExpansion

/-- First-order piecewise Melnikov integral along the unperturbed family `x₀`. -/
def piecewiseMelnikovM1 (t₁ T : ℝ) (F₁Plus F₁Minus : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..t₁, F₁Plus t (x₀ ρ t)) + ∫ t in t₁..T, F₁Minus t (x₀ ρ t)

/-- Defining equality for `ODE.piecewiseMelnikovM1`. -/
theorem piecewiseMelnikovM1_def (t₁ T : ℝ) (F₁Plus F₁Minus : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ → ℝ)
    (ρ : ℝ) : piecewiseMelnikovM1 t₁ T F₁Plus F₁Minus x₀ ρ =
      (∫ t in (0 : ℝ)..t₁, F₁Plus t (x₀ ρ t)) + ∫ t in t₁..T, F₁Minus t (x₀ ρ t) := by rfl

/-- Evaluation identity for `ODE.piecewiseMelnikovM1`. -/
@[simp, grind =]
theorem piecewiseMelnikovM1_apply (t₁ T : ℝ) (F₁Plus F₁Minus : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ → ℝ)
    (ρ : ℝ) : piecewiseMelnikovM1 t₁ T F₁Plus F₁Minus x₀ ρ =
      (∫ t in (0 : ℝ)..t₁, F₁Plus t (x₀ ρ t)) + ∫ t in t₁..T, F₁Minus t (x₀ ρ t) := by rfl

/-- First-order variational shift `Ŝ₁(t, ρ)` for perturbations of a `y`-independent flow `f₀`. -/
def piecewiseVariationalShift (t₁ : ℝ) (F₁Plus F₁Minus : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ → ℝ)
    (ρ t : ℝ) : ℝ :=
  if t ≤ t₁ then ∫ s in (0 : ℝ)..t, F₁Plus s (x₀ ρ s)
  else (∫ s in (0 : ℝ)..t₁, F₁Plus s (x₀ ρ s)) + ∫ s in t₁..t, F₁Minus s (x₀ ρ s)

/-- Defining equality for `ODE.piecewiseVariationalShift`. -/
theorem piecewiseVariationalShift_def (t₁ : ℝ) (F₁Plus F₁Minus : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ → ℝ)
    (ρ t : ℝ) : piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ t =
      if t ≤ t₁ then ∫ s in (0 : ℝ)..t, F₁Plus s (x₀ ρ s)
      else (∫ s in (0 : ℝ)..t₁, F₁Plus s (x₀ ρ s)) + ∫ s in t₁..t, F₁Minus s (x₀ ρ s) := by rfl

/-- Evaluation identity for `ODE.piecewiseVariationalShift`. -/
@[simp, grind =]
theorem piecewiseVariationalShift_apply (t₁ : ℝ) (F₁Plus F₁Minus : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ → ℝ)
    (ρ t : ℝ) : piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ t =
      if t ≤ t₁ then ∫ s in (0 : ℝ)..t, F₁Plus s (x₀ ρ s)
      else (∫ s in (0 : ℝ)..t₁, F₁Plus s (x₀ ρ s)) + ∫ s in t₁..t, F₁Minus s (x₀ ρ s) := by rfl

/-- Second-order piecewise Melnikov integral `M₂(ρ)` for `y`-independent unperturbed flow. -/
def piecewiseMelnikovM2 (t₁ T : ℝ) (F₁Plus F₁Minus F₂Plus F₂Minus : ℝ → ℝ → ℝ)
    (x₀ : ℝ → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..t₁, F₂Plus t (x₀ ρ t) +
      deriv (F₁Plus t) (x₀ ρ t) * piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ t) +
    ∫ t in t₁..T, F₂Minus t (x₀ ρ t) +
      deriv (F₁Minus t) (x₀ ρ t) * piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ t

/-- Defining equality for `ODE.piecewiseMelnikovM2`. -/
theorem piecewiseMelnikovM2_def (t₁ T : ℝ) (F₁Plus F₁Minus F₂Plus F₂Minus : ℝ → ℝ → ℝ)
    (x₀ : ℝ → ℝ → ℝ) (ρ : ℝ) : piecewiseMelnikovM2 t₁ T F₁Plus F₁Minus F₂Plus F₂Minus x₀ ρ =
      (∫ t in (0 : ℝ)..t₁, F₂Plus t (x₀ ρ t) +
          deriv (F₁Plus t) (x₀ ρ t) * piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ t) +
        ∫ t in t₁..T, F₂Minus t (x₀ ρ t) +
          deriv (F₁Minus t) (x₀ ρ t) *
            piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ t := by rfl

/-- Evaluation identity for `ODE.piecewiseMelnikovM2`. -/
@[simp, grind =]
theorem piecewiseMelnikovM2_apply (t₁ T : ℝ) (F₁Plus F₁Minus F₂Plus F₂Minus : ℝ → ℝ → ℝ)
    (x₀ : ℝ → ℝ → ℝ) (ρ : ℝ) : piecewiseMelnikovM2 t₁ T F₁Plus F₁Minus F₂Plus F₂Minus x₀ ρ =
      (∫ t in (0 : ℝ)..t₁, F₂Plus t (x₀ ρ t) +
          deriv (F₁Plus t) (x₀ ρ t) * piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ t) +
        ∫ t in t₁..T, F₂Minus t (x₀ ρ t) +
          deriv (F₁Minus t) (x₀ ρ t) *
            piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ t := by rfl

private lemma eq_add_integral_of_isNonautODESolOn {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {a b t : ℝ}
    (ha : a ≤ t) (ht : t ≤ b) (hx : IsNonautODESolOn f x (Icc a b))
    (hc : ContinuousOn (fun s ↦ f s (x s)) (Icc a b)) : x t = x a + ∫ s in a..t, f s (x s) := by
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
    (hx.continuousOn.mono (Icc_subset_Icc_right ht)) (fun s hs ↦ hx.hasDerivAt_of_mem_interior
      (by rw [interior_Icc]; exact ⟨hs.1, hs.2.trans_le ht⟩))
    ((hc.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right ht)).intervalIntegrable)]

private lemma deriv_prod_fst {g : ℝ × ℝ → ℝ} {y ε : ℝ} (hg : DifferentiableAt ℝ g (y, ε)) :
    fderiv ℝ g (y, ε) (1, 0) = deriv (fun z ↦ g (z, ε)) y := by
  simpa [Function.comp_def] using (hg.hasFDerivAt.comp y (f := fun z ↦ (z, ε))
    ((hasDerivAt_id y).hasFDerivAt.prodMk
      (hasDerivAt_const y ε).hasFDerivAt)).hasDerivAt.deriv.symm

private lemma deriv_prod_snd {g : ℝ × ℝ → ℝ} {y ε : ℝ} (hg : DifferentiableAt ℝ g (y, ε)) :
    fderiv ℝ g (y, ε) (0, 1) = deriv (fun e ↦ g (y, e)) ε := by
  simpa [Function.comp_def] using (hg.hasFDerivAt.comp ε (f := fun e ↦ (y, e))
    ((hasDerivAt_const ε y).hasFDerivAt.prodMk
      (hasDerivAt_id ε).hasFDerivAt)).hasDerivAt.deriv.symm

private lemma fderiv_prod_apply_eq {g : ℝ × ℝ → ℝ} {y ε v : ℝ} (hg : DifferentiableAt ℝ g (y, ε)) :
    fderiv ℝ g (y, ε) (v, 1) = deriv (fun z ↦ g (z, ε)) y * v + deriv (fun e ↦ g (y, e)) ε := by
  rw [show (v, (1 : ℝ)) = v • ((1 : ℝ), 0) + (0, (1 : ℝ)) by ext <;> simp, map_add, map_smul,
    smul_eq_mul, deriv_prod_fst hg, deriv_prod_snd hg, mul_comm]

private lemma zoneFieldC_diffAt {a b ε₀ δ : ℝ} {Ω : Set ℝ} (hΩ : IsOpen Ω) (hδε₀ : δ ≤ ε₀)
    {F : ℝ → ℝ → ℝ → ℝ} (hF : ZoneFieldC 1 (Icc a b) (Ω ×ˢ Ioo (-ε₀) ε₀) F)
    {s y e : ℝ} (hs : s ∈ Icc a b) (hy : y ∈ Ω) (he : e ∈ Ioo (-δ) δ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F s p.1 p.2) (y, e) :=
  have hU : (y, e) ∈ Ω ×ˢ Ioo (-ε₀) ε₀ := ⟨hy, by linarith [he.1], by linarith [he.2]⟩
  ((hF.1 s hs).differentiableOn one_ne_zero _ hU).differentiableAt
    ((hΩ.prod isOpen_Ioo).mem_nhds hU)

private lemma hasDerivAt_intervalIntegral_flow {a b t δ ε₀ : ℝ} (ha : a ≤ t) (ht : t ≤ b)
    (hδε₀ : δ ≤ ε₀) {Ω : Set ℝ} (hΩ : IsOpen Ω) {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ZoneFieldC 1 (Icc a b) (Ω ×ˢ Ioo (-ε₀) ε₀) F) {y v : ℝ → ℝ → ℝ}
    (hy_mem : ∀ ε ∈ Ioo (-δ) δ, ∀ s ∈ Icc a b, y ε s ∈ Ω)
    (hy_cont : ContinuousOn (uncurry y) (Ioo (-δ) δ ×ˢ Icc a b))
    (hv_deriv : ∀ ε ∈ Ioo (-δ) δ, ∀ s ∈ Icc a b, HasDerivAt (fun e ↦ y e s) (v ε s) ε)
    (hv_cont : ContinuousOn (uncurry v) (Ioo (-δ) δ ×ˢ Icc a b)) :
    ∀ ε ∈ Ioo (-δ) δ, HasDerivAt (fun e ↦ ∫ s in a..t, F s (y e s) e)
      (∫ s in a..t, deriv (fun z ↦ F s z ε) (y ε s) * v ε s +
        deriv (fun e ↦ F s (y ε s) e) ε) ε := by
  intro ε₀' hε₀'; obtain ⟨r₀, hr₀, hrb⟩ := Metric.isOpen_iff.mp isOpen_Ioo ε₀' hε₀'
  have hsub := (closedBall_subset_ball (half_lt_self hr₀)).trans hrb
  let G e s := F s (y e s) e
  let G' e s := fderiv ℝ (fun p : ℝ × ℝ ↦ F s p.1 p.2) (y e s, e) (v e s, 1)
  have hm : MapsTo (fun q : ℝ × ℝ ↦ (q.2, y q.1 q.2, q.1)) (Ioo (-δ) δ ×ˢ Icc a b)
      (Icc a b ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)) := fun q hq ↦
    ⟨hq.2, hy_mem q.1 hq.1 q.2 hq.2, ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩⟩
  have hGc : ContinuousOn (uncurry G) (Ioo (-δ) δ ×ˢ Icc a b) :=
    (continuousOn_uncurry_of_iter0 (G := fun s (p : ℝ × ℝ) ↦ F s p.1 p.2)
      (hF.2 0 (by omega))).comp (continuousOn_snd.prodMk (hy_cont.prodMk continuousOn_fst)) hm
  have hG'c : ContinuousOn (uncurry G') (Ioo (-δ) δ ×ˢ Icc a b) :=
    ((continuousOn_fderiv_of_iter1 (G := fun s (p : ℝ × ℝ) ↦ F s p.1 p.2) (hF.2 1 le_rfl)).comp
      (continuousOn_snd.prodMk (hy_cont.prodMk continuousOn_fst)) hm).clm_apply
      (hv_cont.prodMk (continuousOn_const (c := (1 : ℝ))))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall ε₀' (r₀ / 2)).prod isCompact_Icc)
    |>.exists_bound_of_continuousOn (hG'c.mono (prod_mono hsub Subset.rfl))
  have hsl {H : ℝ → ℝ → ℝ} (hH : ContinuousOn (uncurry H) (Ioo (-δ) δ ×ˢ Icc a b)) {e : ℝ}
      (he : e ∈ Ioo (-δ) δ) : ContinuousOn (H e) (uIcc a t) :=
    (hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨he, hs⟩).mono
      (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right ht)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := G) (F' := G') (bound := fun _ ↦ C) (closedBall_mem_nhds ε₀' (half_pos hr₀))
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hε₀') fun e he ↦
      ((hsl hGc he).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hsl hGc hε₀').intervalIntegrable
    (((hsl hG'c hε₀').mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun s hs e he ↦ by
      rw [uIoc_of_le ha] at hs; exact hC (e, s) ⟨he, hs.1.le, hs.2.trans ht⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun s hs e he ↦ by
      rw [uIoc_of_le ha] at hs; have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht⟩
      exact (((zoneFieldC_diffAt hΩ hδε₀ hF hsI (hy_mem e (hsub he) s hsI)
        (hsub he)).hasFDerivAt.comp e (f := fun x ↦ (y x s, x))
        ((hv_deriv e (hsub he) s hsI).hasFDerivAt.prodMk
          (hasDerivAt_id e).hasFDerivAt)).hasDerivAt).congr_deriv (by simp [G']))).2.congr_deriv
    (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ha] at hs; exact fderiv_prod_apply_eq (zoneFieldC_diffAt hΩ hδε₀ hF
        ⟨hs.1, hs.2.trans ht⟩ (hy_mem ε₀' hε₀' s ⟨hs.1, hs.2.trans ht⟩) hε₀'))

private lemma continuousAt_intervalIntegral_param {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Ioo (-δ) δ ×ˢ Icc a b)) :
    ContinuousAt (fun ε ↦ ∫ s in a..b, H (ε, s)) 0 := by
  have hsub : closedBall (0 : ℝ) (δ / 2) ⊆ Ioo (-δ) δ := (closedBall_subset_ball
    (half_lt_self hδ)).trans fun ε hε ↦ by simpa [Real.dist_eq, abs_lt] using hε
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) (δ / 2)).prod isCompact_Icc)
    |>.exists_bound_of_continuousOn (hH.mono (prod_mono hsub Subset.rfl))
  exact intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C)
    (Filter.eventually_of_mem (closedBall_mem_nhds 0 (half_pos hδ)) fun ε hε ↦
      ((hH.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hsub hε, hs⟩).mono
        (uIoc_subset_uIcc.trans (by rw [uIcc_of_le hab]))).aestronglyMeasurable
        measurableSet_uIoc)
    (Filter.eventually_of_mem (closedBall_mem_nhds 0 (half_pos hδ)) fun ε hε ↦
      Filter.Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le hab] at hs; exact hC (ε, s) ⟨hε, hs.1.le, hs.2⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hab] at hs; exact (hH.comp (continuousOn_id.prodMk continuousOn_const)
        fun ε (hε : ε ∈ Ioo (-δ) δ) ↦ ⟨hε, hs.1.le, hs.2⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩))

private lemma linear_integral_ode_endpoint {a b : ℝ} (hab : a ≤ b) {p q v : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hv_cont : ContinuousOn v (Icc a b))
    (hv_eq : ∀ t ∈ Icc a b, v t = v a + ∫ s in a..t, (p s * v s + q s)) :
    let P := fun t ↦ ∫ s in a..t, p s
    v b = Real.exp (P b) * (v a + ∫ s in a..b, Real.exp (-P s) * q s) := by
  intro P
  have hPc : ContinuousOn P (Icc a b) := (intervalIntegral.continuousOn_primitive_interval
    (by rw [uIcc_of_le hab]; exact hp.integrableOn_Icc)).mono (by rw [uIcc_of_le hab])
  have hder {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) t (ht : t ∈ Ioo a b) :=
    intervalIntegral.integral_hasDerivAt_right ((hg.mono (Icc_subset_Icc_right
      ht.2.le)).intervalIntegrable_of_Icc ht.1.le) (ContinuousAt.stronglyMeasurableAtFilter
      isOpen_Ioo (fun u hu ↦ (hg u ⟨hu.1.le, hu.2.le⟩).continuousAt (Icc_mem_nhds hu.1 hu.2))
      t ht) ((hg t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hint : ∫ s in a..b, Real.exp (-P s) * q s = Real.exp (-P b) * v b - Real.exp (-P a) * v a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      ((Real.continuous_exp.comp_continuousOn hPc.neg).mul hv_cont)
      (fun t ht ↦ (((hder hp t ht).neg.exp).mul (((hder ((hp.mul hv_cont).add hq) t ht).const_add
        (v a)).congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2)
          fun u hu ↦ hv_eq u hu))).congr_deriv (by simp; ring))
      (((Real.continuous_exp.comp_continuousOn hPc.neg).mul hq).intervalIntegrable_of_Icc hab)
  rw [show P a = 0 from intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at hint
  rw [hint, add_sub_cancel, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **General first-order piecewise Melnikov variational derivative formula** at `ε = 0`. -/
theorem piecewisePoincare_deriv_zero_general {t₁ T ε₀ ρ₀ δ : ℝ} {Ω : Set ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hδε₀ : δ ≤ ε₀)
    (hΩ : IsOpen Ω) {fPlus fMinus : ℝ → ℝ → ℝ → ℝ}
    (hfPlus_sm : ∀ t ∈ Icc 0 t₁,
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fPlus t p.1 p.2) (Ω ×ˢ Ioo (-ε₀) ε₀))
    (hfPlus_cont : ∀ j ≤ 1, ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j (fun p : ℝ × ℝ ↦ fPlus q.1 p.1 p.2) q.2)
      (Icc 0 t₁ ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)))
    (hfMinus_sm : ∀ t ∈ Icc t₁ T,
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fMinus t p.1 p.2) (Ω ×ˢ Ioo (-ε₀) ε₀))
    (hfMinus_cont : ∀ j ≤ 1, ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j (fun p : ℝ × ℝ ↦ fMinus q.1 p.1 p.2) q.2)
      (Icc t₁ T ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)))
    {y v : ℝ → ℝ → ℝ} (hy_init : ∀ ε ∈ Ioo (-δ) δ, y ε 0 = ρ₀)
    (hy_mem : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, y ε t ∈ Ω)
    (hy_sol : ∀ ε ∈ Ioo (-δ) δ,
      IsPiecewiseScalarODESolOn t₁ T (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) (y ε))
    (hy_cont : ContinuousOn (uncurry y) (Ioo (-δ) δ ×ˢ Icc 0 T))
    (hv_deriv : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, HasDerivAt (fun e ↦ y e t) (v ε t) ε)
    (hv_cont : ContinuousOn (uncurry v) (Ioo (-δ) δ ×ˢ Icc 0 T)) :
    let a₁ := fun s ↦ deriv (fun z ↦ fPlus s z 0) (y 0 s)
    let b₁ := fun s ↦ deriv (fun e ↦ fPlus s (y 0 s) e) 0
    let a₂ := fun s ↦ deriv (fun z ↦ fMinus s z 0) (y 0 s)
    let b₂ := fun s ↦ deriv (fun e ↦ fMinus s (y 0 s) e) 0
    let A₁ := fun t ↦ ∫ s in (0 : ℝ)..t, a₁ s
    let A₂ := fun t ↦ ∫ s in t₁..t, a₂ s
    let v₁ := Real.exp (A₁ t₁) * ∫ s in (0 : ℝ)..t₁, Real.exp (-A₁ s) * b₁ s
    deriv (fun e ↦ y e T) 0 =
      Real.exp (A₂ T) * (v₁ + ∫ s in t₁..T, Real.exp (-A₂ s) * b₂ s) := by
  intro a₁ b₁ a₂ b₂ A₁ A₂ v₁; have _ := hε₀
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩; have hT := ht₁.le.trans ht₁T
  have hz {a b : ℝ} {F : ℝ → ℝ → ℝ → ℝ} (hF : ZoneFieldC 1 (Icc a b) (Ω ×ˢ Ioo (-ε₀) ε₀) F)
      (hs : Icc a b ⊆ Icc 0 T)
      (hsol : ∀ ε ∈ Ioo (-δ) δ, IsNonautODESolOn (fun t z ↦ F t z ε) (y ε) (Icc a b)) :
      (∀ t ∈ Icc a b, v 0 t = v 0 a + ∫ s in a..t,
        (deriv (fun z ↦ F s z 0) (y 0 s) * v 0 s + deriv (fun e ↦ F s (y 0 s) e) 0)) ∧
      ContinuousOn (fun s ↦ deriv (fun z ↦ F s z 0) (y 0 s)) (Icc a b) ∧
      ContinuousOn (fun s ↦ deriv (fun e ↦ F s (y 0 s) e) 0) (Icc a b) := by
    have hm e (he : e ∈ Ioo (-δ) δ) : MapsTo (fun s ↦ (s, y e s, e)) (Icc a b)
        (Icc a b ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)) := fun s h ↦
      ⟨h, hy_mem e he s (hs h), ⟨by linarith [he.1], by linarith [he.2]⟩⟩
    have hy0c := hy_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s h ↦ ⟨hδ0, hs h⟩
    have hfd := (continuousOn_fderiv_of_iter1 (G := fun s (p : ℝ × ℝ) ↦ F s p.1 p.2)
      (hF.2 1 le_rfl)).comp (continuousOn_id.prodMk
        (hy0c.prodMk (continuousOn_const (c := (0 : ℝ))))) (hm 0 hδ0)
    refine ⟨fun t ht ↦ ((hv_deriv 0 hδ0 t (hs ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hδ0) fun e he ↦
        (eq_add_integral_of_isNonautODESolOn ht.1 ht.2 (hsol e he)
          ((continuousOn_uncurry_of_iter0 (G := fun s (p : ℝ × ℝ) ↦ F s p.1 p.2)
            (hF.2 0 (by omega))).comp (continuousOn_id.prodMk ((hy_cont.comp
              (continuousOn_const.prodMk continuousOn_id) fun s h ↦ ⟨he, hs h⟩).prodMk
              (continuousOn_const (c := e)))) (hm e he))).symm)).unique
      ((hv_deriv 0 hδ0 a (hs ⟨le_rfl, ht.1.trans ht.2⟩)).add (hasDerivAt_intervalIntegral_flow
        ht.1 ht.2 hδε₀ hΩ hF (fun e he s h ↦ hy_mem e he s (hs h))
        (hy_cont.mono (prod_mono Subset.rfl hs)) (fun e he s h ↦ hv_deriv e he s (hs h))
        (hv_cont.mono (prod_mono Subset.rfl hs)) 0 hδ0)),
      (hfd.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun s h ↦
        (deriv_prod_fst (zoneFieldC_diffAt hΩ hδε₀ hF h (hy_mem 0 hδ0 s (hs h)) hδ0)).symm,
      (hfd.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun s h ↦
        (deriv_prod_snd (zoneFieldC_diffAt hΩ hδε₀ hF h (hy_mem 0 hδ0 s (hs h)) hδ0)).symm⟩
  obtain ⟨hv₁, ha₁, hb₁⟩ := hz ⟨hfPlus_sm, hfPlus_cont⟩ (Icc_subset_Icc_right ht₁T)
    fun ε hε ↦ (hy_sol ε hε).2.1
  obtain ⟨hv₂, ha₂, hb₂⟩ := hz ⟨hfMinus_sm, hfMinus_cont⟩ (Icc_subset_Icc_left ht₁.le)
    fun ε hε ↦ (hy_sol ε hε).2.2
  have hvc {a b : ℝ} (hs : Icc a b ⊆ Icc 0 T) : ContinuousOn (fun t ↦ v 0 t) (Icc a b) :=
    hv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s h ↦ ⟨hδ0, hs h⟩
  have h1 := linear_integral_ode_endpoint ht₁.le ha₁ hb₁ (hvc (Icc_subset_Icc_right ht₁T)) hv₁
  have hv0 : v 0 0 = 0 := (hv_deriv 0 hδ0 0 ⟨le_rfl, hT⟩).unique ((hasDerivAt_const 0 ρ₀)
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hδ0) hy_init))
  dsimp only at h1; rw [hv0, zero_add] at h1
  have h2 := linear_integral_ode_endpoint ht₁T ha₂ hb₂ (hvc (Icc_subset_Icc_left ht₁.le)) hv₂
  rw [h1] at h2; exact (hv_deriv 0 hδ0 T ⟨hT, le_rfl⟩).deriv.trans h2

/-- First-order derivative of the return value at `ε = 0` when `∂_y f^±(t, y₀(t), 0) = 0`. -/
theorem piecewisePoincare_deriv_zero_of_unpert_indep {t₁ T ε₀ ρ₀ δ : ℝ} {Ω : Set ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hδε₀ : δ ≤ ε₀)
    (hΩ : IsOpen Ω) {fPlus fMinus : ℝ → ℝ → ℝ → ℝ}
    (hfPlus_sm : ∀ t ∈ Icc 0 t₁,
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fPlus t p.1 p.2) (Ω ×ˢ Ioo (-ε₀) ε₀))
    (hfPlus_cont : ∀ j ≤ 1, ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j (fun p : ℝ × ℝ ↦ fPlus q.1 p.1 p.2) q.2)
      (Icc 0 t₁ ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)))
    (hfMinus_sm : ∀ t ∈ Icc t₁ T,
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fMinus t p.1 p.2) (Ω ×ˢ Ioo (-ε₀) ε₀))
    (hfMinus_cont : ∀ j ≤ 1, ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ j (fun p : ℝ × ℝ ↦ fMinus q.1 p.1 p.2) q.2)
      (Icc t₁ T ×ˢ (Ω ×ˢ Ioo (-ε₀) ε₀)))
    {y v : ℝ → ℝ → ℝ} (hy_init : ∀ ε ∈ Ioo (-δ) δ, y ε 0 = ρ₀)
    (hy_mem : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, y ε t ∈ Ω)
    (hy_sol : ∀ ε ∈ Ioo (-δ) δ,
      IsPiecewiseScalarODESolOn t₁ T (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) (y ε))
    (hy_cont : ContinuousOn (uncurry y) (Ioo (-δ) δ ×ˢ Icc 0 T))
    (hv_deriv : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, HasDerivAt (fun e ↦ y e t) (v ε t) ε)
    (hv_cont : ContinuousOn (uncurry v) (Ioo (-δ) δ ×ˢ Icc 0 T))
    (hdy₁ : ∀ s ∈ Icc 0 t₁, deriv (fun z ↦ fPlus s z 0) (y 0 s) = 0)
    (hdy₂ : ∀ s ∈ Icc t₁ T, deriv (fun z ↦ fMinus s z 0) (y 0 s) = 0) :
    deriv (fun e ↦ y e T) 0 =
      (∫ s in (0 : ℝ)..t₁, deriv (fun e ↦ fPlus s (y 0 s) e) 0) +
        ∫ s in t₁..T, deriv (fun e ↦ fMinus s (y 0 s) e) 0 := by
  have h := piecewisePoincare_deriv_zero_general ht₁ ht₁T hε₀ hδ hδε₀ hΩ hfPlus_sm hfPlus_cont
    hfMinus_sm hfMinus_cont hy_init hy_mem hy_sol hy_cont hv_deriv hv_cont
  have h0 {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ → ℝ}
      (hdy : ∀ s ∈ Icc a b, deriv (fun z ↦ F s z 0) (y 0 s) = 0) :
      (∫ s in a..b, deriv (fun z ↦ F s z 0) (y 0 s)) = 0 ∧
      (∫ s in a..b, Real.exp (-∫ u in a..s, deriv (fun z ↦ F u z 0) (y 0 u)) *
        deriv (fun e ↦ F s (y 0 s) e) 0) = ∫ s in a..b, deriv (fun e ↦ F s (y 0 s) e) 0 := by
    have hz {c d : ℝ} (hcd : c ≤ d) (hs : Icc c d ⊆ Icc a b) :
        (∫ s in c..d, deriv (fun z ↦ F s z 0) (y 0 s)) = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
        rw [uIcc_of_le hcd] at hu; exact hdy u (hs hu)).trans intervalIntegral.integral_zero
    exact ⟨hz hab Subset.rfl, intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      rw [hz hs.1 (Icc_subset_Icc_right hs.2), neg_zero, Real.exp_zero, one_mul]⟩
  obtain ⟨h1a, h1b⟩ := h0 ht₁.le hdy₁; obtain ⟨h2a, h2b⟩ := h0 ht₁T hdy₂
  dsimp only at h; rw [h1a, h2a, Real.exp_zero, one_mul, h1b, h2b] at h; linarith

private lemma hasDerivAt_id_mul_continuousAt {h : ℝ → ℝ} (hh : ContinuousAt h 0) :
    HasDerivAt (fun e ↦ e * h e) (h 0) 0 :=
  hasDerivAt_iff_tendsto_slope.mpr ((hh.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun e (he : e ∈ ({0}ᶜ : Set ℝ)) ↦ by
      have h0 : e ≠ 0 := he; simp [slope_def_field, h0]))

private lemma deriv2_quadratic_add {δ c : ℝ} (hδ : 0 < δ) {g₁ g₁' g₂ g₂' φ : ℝ → ℝ}
    (hg₁ : ∀ e ∈ Ioo (-δ) δ, HasDerivAt g₁ (g₁' e) e)
    (hg₂ : ∀ e ∈ Ioo (-δ) δ, HasDerivAt g₂ (g₂' e) e)
    (hc₁' : ContinuousAt g₁' 0) (hc₂ : ContinuousAt g₂ 0) (hc₂' : ContinuousAt g₂' 0)
    (hφ : ∀ e ∈ Ioo (-δ) δ, φ e = c + e * g₁ e + e ^ 2 * g₂ e) :
    iteratedDeriv 2 φ 0 = 2 * (g₁' 0 + g₂ 0) := by
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hd : HasDerivAt (fun e ↦ g₁ e + e * g₁' e + (2 * e * g₂ e + e ^ 2 * g₂' e))
      (2 * (g₁' 0 + g₂ 0)) 0 := (((hg₁ 0 hδ0).add (hasDerivAt_id_mul_continuousAt hc₁')).add
    ((by simpa [mul_assoc] using (hasDerivAt_id_mul_continuousAt hc₂).const_mul 2 :
        HasDerivAt (fun e ↦ 2 * e * g₂ e) (2 * g₂ 0) 0).add
      (by simpa [pow_two, mul_assoc] using (hasDerivAt_id_mul_continuousAt
          (continuousAt_id.mul hc₂')).congr_deriv (zero_mul _) :
        HasDerivAt (fun e ↦ e ^ 2 * g₂' e) 0 0))).congr_deriv (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hδ0) fun e he ↦
    ((((hasDerivAt_const e c).add ((hasDerivAt_id' e).mul (hg₁ e he))).add
      ((hasDerivAt_pow 2 e).mul (hg₂ e he))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds he) hφ)).congr_deriv
      (by simp) |>.deriv)).deriv

private lemma zone_poly_integral_rep {a b δ ε₀ T : ℝ} (hδ : 0 < δ) (hδε₀ : δ ≤ ε₀)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T)
    {f₀ : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ} (hf₀ : ContinuousOn f₀ (Icc 0 T))
    (hF₁ : ScalarFieldC 1 (Icc a b) Ω F₁) (hF₂ : ScalarFieldC 1 (Icc a b) Ω F₂)
    {y v : ℝ → ℝ → ℝ} (hy_mem : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, y ε t ∈ Ω)
    (hy_sol : ∀ ε ∈ Ioo (-δ) δ,
      IsNonautODESolOn (fun t z ↦ f₀ t + ε * F₁ t z + ε ^ 2 * F₂ t z) (y ε) (Icc a b))
    (hy_cont : ContinuousOn (uncurry y) (Ioo (-δ) δ ×ˢ Icc 0 T))
    (hv_deriv : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, HasDerivAt (fun e ↦ y e t) (v ε t) ε)
    (hv_cont : ContinuousOn (uncurry v) (Ioo (-δ) δ ×ˢ Icc 0 T)) :
    (∀ e ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, y e t = y e a + (∫ s in a..t, f₀ s) +
      e * (∫ s in a..t, F₁ s (y e s)) + e ^ 2 * (∫ s in a..t, F₂ s (y e s))) ∧
    (∀ t ∈ Icc a b, deriv (fun e ↦ y e t) 0 =
      deriv (fun e ↦ y e a) 0 + ∫ s in a..t, F₁ s (y 0 s)) ∧
    (∀ t ∈ Icc a b, ∀ e ∈ Ioo (-δ) δ, HasDerivAt (fun u ↦ ∫ s in a..t, F₁ s (y u s))
      (∫ s in a..t, deriv (F₁ s) (y e s) * v e s) e) ∧
    (∀ e ∈ Ioo (-δ) δ, HasDerivAt (fun u ↦ ∫ s in a..b, F₂ s (y u s))
      (∫ s in a..b, deriv (F₂ s) (y e s) * v e s) e) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (F₁ q.2) (y q.1 q.2) * v q.1 q.2)
      (Ioo (-δ) δ ×ˢ Icc a b) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ F₂ q.2 (y q.1 q.2)) (Ioo (-δ) δ ×ˢ Icc a b) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (F₂ q.2) (y q.1 q.2) * v q.1 q.2)
      (Ioo (-δ) δ ×ˢ Icc a b) := by
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hm : MapsTo (fun q : ℝ × ℝ ↦ (q.2, y q.1 q.2)) (Ioo (-δ) δ ×ˢ Icc a b) (Icc a b ×ˢ Ω) :=
    fun q hq ↦ ⟨hq.2, hy_mem q.1 hq.1 q.2 (hsub hq.2)⟩
  have hym := hy_cont.mono (prod_mono Subset.rfl hsub)
  have hvm := hv_cont.mono (prod_mono Subset.rfl hsub)
  have hz {F : ℝ → ℝ → ℝ} (hF : ScalarFieldC 1 (Icc a b) Ω F) :
      (∀ t ∈ Icc a b, ∀ ε ∈ Ioo (-δ) δ, HasDerivAt (fun e ↦ ∫ s in a..t, F s (y e s))
        (∫ s in a..t, deriv (F s) (y ε s) * v ε s) ε) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.2 (y q.1 q.2)) (Ioo (-δ) δ ×ˢ Icc a b) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv (F q.2) (y q.1 q.2) * v q.1 q.2)
        (Ioo (-δ) δ ×ˢ Icc a b) :=
    ⟨fun t ht ε hε ↦ by
      simpa only [deriv_const', add_zero] using hasDerivAt_intervalIntegral_flow
        (F := fun s z _ ↦ F s z) ht.1 ht.2 hδε₀ hΩ
        ⟨fun s hs ↦ (hF.1 s hs).comp contDiffOn_fst (prod_subset_preimage_fst _ _),
         fun j hj ↦ (continuousOn_iteratedFDeriv_epsPow_mul (V := Ioo (-ε₀) ε₀) hΩ isOpen_Ioo 0
          hF j hj).congr fun _ _ ↦ by simp only [pow_zero, one_mul]⟩
        (fun e he s hs ↦ hy_mem e he s (hsub hs)) hym (fun e he s hs ↦ hv_deriv e he s (hsub hs))
        hvm ε hε,
    ((hF.2 0 (by omega)).congr (g := fun q : ℝ × ℝ ↦ F q.1 q.2) fun _ _ ↦ by simp).comp
      (continuousOn_snd.prodMk hym) hm,
    (((hF.2 1 le_rfl).congr (g := fun q : ℝ × ℝ ↦ deriv (F q.1) q.2) fun _ _ ↦ by simp).comp
      (continuousOn_snd.prodMk hym) hm).mul hvm⟩
  obtain ⟨h1d, h1c, h1dc⟩ := hz hF₁; obtain ⟨h2d, h2c, h2dc⟩ := hz hF₂
  have hy_eq e (he : e ∈ Ioo (-δ) δ) t (ht : t ∈ Icc a b) : y e t = y e a + (∫ s in a..t, f₀ s) +
      e * (∫ s in a..t, F₁ s (y e s)) + e ^ 2 * (∫ s in a..t, F₂ s (y e s)) := by
    have hsl {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Ioo (-δ) δ ×ˢ Icc a b)) :
        ContinuousOn (fun s ↦ H (e, s)) (Icc a b) :=
      hH.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨he, hs⟩
    have iic {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) : IntervalIntegrable g volume a t :=
      (hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [eq_add_integral_of_isNonautODESolOn ht.1 ht.2 (hy_sol e he) (((hf₀.mono hsub).add
        (continuousOn_const.mul (hsl h1c))).add (continuousOn_const.mul (hsl h2c))),
      intervalIntegral.integral_add ((iic (hf₀.mono hsub)).add ((iic (hsl h1c)).const_mul _))
        ((iic (hsl h2c)).const_mul _),
      intervalIntegral.integral_add (iic (hf₀.mono hsub)) ((iic (hsl h1c)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  refine ⟨hy_eq, fun t ht ↦ ?_, h1d, h2d b ⟨hab, le_rfl⟩, h1dc, h2c, h2dc⟩
  have had := hv_deriv 0 hδ0 a (hsub ⟨le_rfl, hab⟩)
  have hcp {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Ioo (-δ) δ ×ˢ Icc a b)) :=
    continuousAt_intervalIntegral_param ht.1 hδ
      (hH.mono (prod_mono Subset.rfl (Icc_subset_Icc_right ht.2)))
  have hsq : HasDerivAt (fun e ↦ e ^ 2 * ∫ s in a..t, F₂ s (y e s)) 0 0 := by
    simpa [pow_two, mul_assoc] using hasDerivAt_id_mul_continuousAt (continuousAt_id.mul (hcp h2c))
  exact (((((had.add_const (∫ s in a..t, f₀ s)).add (hasDerivAt_id_mul_continuousAt (hcp h1c))).add
      hsq).congr_deriv (by rw [had.deriv]; ring)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hδ0) fun e he ↦ hy_eq e he t ht)).deriv

/-- **First- and second-order piecewise Melnikov formulas** for polynomial-in-`ε` perturbations
`f^±(t, y, ε) = f₀(t) + ε F₁^±(t, y) + ε² F₂^±(t, y)` with `y`-independent unperturbed field. -/
theorem piecewisePoincare_second_deriv_zero_of_unpert_indep {t₁ T ε₀ ρ₀ δ : ℝ} {Ω : Set ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hδ : 0 < δ) (hδε₀ : δ ≤ ε₀) (hΩ : IsOpen Ω)
    {f₀ : ℝ → ℝ} {F₁Plus F₁Minus F₂Plus F₂Minus : ℝ → ℝ → ℝ} (hf₀ : ContinuousOn f₀ (Icc 0 T))
    (hF₁P_sm : ∀ t ∈ Icc 0 t₁, ContDiffOn ℝ 1 (F₁Plus t) Ω)
    (hF₁P_cont : ∀ j ≤ 1,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁Plus q.1) q.2) (Icc 0 t₁ ×ˢ Ω))
    (hF₁M_sm : ∀ t ∈ Icc t₁ T, ContDiffOn ℝ 1 (F₁Minus t) Ω)
    (hF₁M_cont : ∀ j ≤ 1,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁Minus q.1) q.2) (Icc t₁ T ×ˢ Ω))
    (hF₂P_sm : ∀ t ∈ Icc 0 t₁, ContDiffOn ℝ 1 (F₂Plus t) Ω)
    (hF₂P_cont : ∀ j ≤ 1,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₂Plus q.1) q.2) (Icc 0 t₁ ×ˢ Ω))
    (hF₂M_sm : ∀ t ∈ Icc t₁ T, ContDiffOn ℝ 1 (F₂Minus t) Ω)
    (hF₂M_cont : ∀ j ≤ 1,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₂Minus q.1) q.2) (Icc t₁ T ×ˢ Ω))
    {x₀ y v : ℝ → ℝ → ℝ} (hy_init : ∀ ε ∈ Ioo (-δ) δ, y ε 0 = ρ₀)
    (hy_mem : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, y ε t ∈ Ω)
    (hy_sol : ∀ ε ∈ Ioo (-δ) δ, IsPiecewiseScalarODESolOn t₁ T
      (fun t z ↦ f₀ t + ε * F₁Plus t z + ε ^ 2 * F₂Plus t z)
      (fun t z ↦ f₀ t + ε * F₁Minus t z + ε ^ 2 * F₂Minus t z) (y ε))
    (hy_cont : ContinuousOn (uncurry y) (Ioo (-δ) δ ×ˢ Icc 0 T))
    (hv_deriv : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 T, HasDerivAt (fun e ↦ y e t) (v ε t) ε)
    (hv_cont : ContinuousOn (uncurry v) (Ioo (-δ) δ ×ˢ Icc 0 T))
    (hx₀_eq : EqOn (y 0) (x₀ ρ₀) (Icc 0 T)) :
    deriv (fun e ↦ y e T) 0 = piecewiseMelnikovM1 t₁ T F₁Plus F₁Minus x₀ ρ₀ ∧
    (∀ t ∈ Icc 0 T, deriv (fun e ↦ y e t) 0 =
      piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ₀ t) ∧
    iteratedDeriv 2 (fun e ↦ y e T) 0 =
      2 * piecewiseMelnikovM2 t₁ T F₁Plus F₁Minus F₂Plus F₂Minus x₀ ρ₀ := by
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  obtain ⟨hyL, hdL, h1PL, h2PL, h1Pdc, h2Pc, h2Pdc⟩ := zone_poly_integral_rep hδ hδε₀ hΩ ht₁.le
    (Icc_subset_Icc_right ht₁T) hf₀ ⟨hF₁P_sm, hF₁P_cont⟩ ⟨hF₂P_sm, hF₂P_cont⟩
    hy_mem (fun ε hε ↦ (hy_sol ε hε).2.1) hy_cont hv_deriv hv_cont
  obtain ⟨hyR, hdR, h1MR, h2MR, h1Mdc, h2Mc, h2Mdc⟩ := zone_poly_integral_rep hδ hδε₀ hΩ ht₁T
    (Icc_subset_Icc_left ht₁.le) hf₀ ⟨hF₁M_sm, hF₁M_cont⟩ ⟨hF₂M_sm, hF₂M_cont⟩
    hy_mem (fun ε hε ↦ (hy_sol ε hε).2.2) hy_cont hv_deriv hv_cont
  have hd0 : deriv (fun e ↦ y e 0) 0 = 0 := ((hasDerivAt_const 0 ρ₀).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hδ0) hy_init)).deriv
  have hcg {a b : ℝ} (hab : a ≤ b) {K₁ K₂ : ℝ → ℝ} (h : ∀ s ∈ Icc a b, K₁ s = K₂ s) :
      (∫ s in a..b, K₁ s) = ∫ s in a..b, K₂ s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le hab] at hs; exact h s hs
  let S₁ := piecewiseVariationalShift t₁ F₁Plus F₁Minus x₀ ρ₀
  have hv_shift : ∀ t ∈ Icc 0 T, deriv (fun e ↦ y e t) 0 = S₁ t := fun t ht ↦ by
    dsimp only [S₁]; rw [piecewiseVariationalShift_apply]; split_ifs with hle
    · rw [hdL t ⟨ht.1, hle⟩, hd0, zero_add]
      exact hcg ht.1 fun s hs ↦ by rw [hx₀_eq ⟨hs.1, hs.2.trans (hle.trans ht₁T)⟩]
    · have hgt := not_le.mp hle; rw [hdR t ⟨hgt.le, ht.2⟩, hdL t₁ ⟨ht₁.le, le_rfl⟩, hd0, zero_add]
      exact congrArg₂ (· + ·) (hcg ht₁.le fun s hs ↦ by rw [hx₀_eq ⟨hs.1, hs.2.trans ht₁T⟩])
        (hcg hgt.le fun s hs ↦ by rw [hx₀_eq ⟨ht₁.le.trans hs.1, hs.2.trans ht.2⟩])
  refine ⟨?_, hv_shift, ?_⟩
  · rw [hv_shift T ⟨ht₁.le.trans ht₁T, le_rfl⟩]; dsimp only [S₁]
    rw [piecewiseVariationalShift_apply]
    rcases eq_or_lt_of_le ht₁T with rfl | hlt
    · simp [piecewiseMelnikovM1_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt), piecewiseMelnikovM1_apply]
  have hca {H₁ H₂ : ℝ × ℝ → ℝ} (h1 : ContinuousOn H₁ (Ioo (-δ) δ ×ˢ Icc 0 t₁))
      (h2 : ContinuousOn H₂ (Ioo (-δ) δ ×ˢ Icc t₁ T)) :=
    (continuousAt_intervalIntegral_param ht₁.le hδ h1).add
      (continuousAt_intervalIntegral_param ht₁T hδ h2)
  have hd2 := deriv2_quadratic_add hδ (φ := fun e ↦ y e T)
    (g₁ := fun e ↦ (∫ s in (0 : ℝ)..t₁, F₁Plus s (y e s)) + ∫ s in t₁..T, F₁Minus s (y e s))
    (g₂ := fun e ↦ (∫ s in (0 : ℝ)..t₁, F₂Plus s (y e s)) + ∫ s in t₁..T, F₂Minus s (y e s))
    (c := ρ₀ + (∫ s in (0 : ℝ)..t₁, f₀ s) + ∫ s in t₁..T, f₀ s)
    (fun e he ↦ (h1PL t₁ ⟨ht₁.le, le_rfl⟩ e he).add (h1MR T ⟨ht₁T, le_rfl⟩ e he))
    (fun e he ↦ (h2PL e he).add (h2MR e he)) (hca h1Pdc h1Mdc) (hca h2Pc h2Mc) (hca h2Pdc h2Mdc)
    fun e he ↦ by
      have hL := hyL e he t₁ ⟨ht₁.le, le_rfl⟩; have hR := hyR e he T ⟨ht₁T, le_rfl⟩
      rw [hy_init e he] at hL; rw [hL] at hR; rw [hR]; ring
  have hz2 {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T) {G₁ G₂ : ℝ → ℝ → ℝ}
      (h1 : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (G₂ q.2) (y q.1 q.2) * v q.1 q.2)
        (Ioo (-δ) δ ×ˢ Icc a b))
      (h2 : ContinuousOn (fun q : ℝ × ℝ ↦ G₁ q.2 (y q.1 q.2)) (Ioo (-δ) δ ×ˢ Icc a b)) :
      (∫ s in a..b, deriv (G₂ s) (y 0 s) * v 0 s) + (∫ s in a..b, G₁ s (y 0 s)) =
        ∫ s in a..b, G₁ s (x₀ ρ₀ s) + deriv (G₂ s) (x₀ ρ₀ s) * S₁ s := by
    have hI {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Ioo (-δ) δ ×ˢ Icc a b)) :
        IntervalIntegrable (fun s ↦ H (0, s)) volume a b :=
      (hH.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hδ0, hs⟩)
        |>.intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add (hI h1) (hI h2)]
    exact hcg hab fun s hs ↦ by
      rw [hx₀_eq (hsub hs),
        ((hv_deriv 0 hδ0 s (hsub hs)).deriv.symm).trans (hv_shift s (hsub hs)), add_comm]
  rw [hd2, piecewiseMelnikovM2_apply]
  linarith [hz2 ht₁.le (Icc_subset_Icc_right ht₁T) h1Pdc h2Pc,
    hz2 ht₁T (Icc_subset_Icc_left ht₁.le) h1Mdc h2Mc]

/-- **Two-zone `C^3` Poincaré return map with explicit first- and second-order Melnikov
expansion** on a neighborhood `ball ρ₀ δ` for polynomial-in-`ε` perturbations of `x' = f₀(t)`. -/
theorem twoZonePoincare_melnikov_expansion_poly {t₁ T ε₀ ρ₀ : ℝ} {Ω : Set ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hε₀ : 0 < ε₀) (hΩ : IsOpen Ω)
    {f₀ : ℝ → ℝ} {F₁Plus F₁Minus F₂Plus F₂Minus : ℝ → ℝ → ℝ} (hf₀ : ContinuousOn f₀ (Icc 0 T))
    (hF₁P_sm : ∀ t ∈ Icc 0 t₁, ContDiffOn ℝ (3 : ℕ) (F₁Plus t) Ω)
    (hF₁P_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁Plus q.1) q.2) (Icc 0 t₁ ×ˢ Ω))
    (hF₁M_sm : ∀ t ∈ Icc t₁ T, ContDiffOn ℝ (3 : ℕ) (F₁Minus t) Ω)
    (hF₁M_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁Minus q.1) q.2) (Icc t₁ T ×ˢ Ω))
    (hF₂P_sm : ∀ t ∈ Icc 0 t₁, ContDiffOn ℝ (3 : ℕ) (F₂Plus t) Ω)
    (hF₂P_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₂Plus q.1) q.2) (Icc 0 t₁ ×ˢ Ω))
    (hF₂M_sm : ∀ t ∈ Icc t₁ T, ContDiffOn ℝ (3 : ℕ) (F₂Minus t) Ω)
    (hF₂M_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₂Minus q.1) q.2) (Icc t₁ T ×ˢ Ω))
    {x₀ : ℝ → ℝ → ℝ} (hx₀_init : ∀ ρ, x₀ ρ 0 = ρ)
    (hx₀_sol : ∀ ρ, IsNonautODESolOn (fun t _ ↦ f₀ t) (x₀ ρ) (Icc 0 T))
    (hx₀_mem : ∀ t ∈ Icc 0 T, x₀ ρ₀ t ∈ Ω) (hx₀_per : x₀ ρ₀ T = ρ₀) :
    let fPlus : ℝ → ℝ → ℝ → ℝ := fun t z ε ↦ f₀ t + ε * F₁Plus t z + ε ^ 2 * F₂Plus t z
    let fMinus : ℝ → ℝ → ℝ → ℝ := fun t z ε ↦ f₀ t + ε * F₁Minus t z + ε ^ 2 * F₂Minus t z
    ∃ (P : ℝ → ℝ → ℝ) (y : ℝ → ℝ → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2) ∧
      (∀ ρ ∈ ball ρ₀ δ, ∀ ε ∈ ball 0 δ, ρ ∈ Ω ∧ ε ∈ Ioo (-ε₀) ε₀ ∧
        y ρ ε 0 = ρ ∧ y ρ ε T = P ρ ε ∧ (∀ t ∈ Icc 0 T, y ρ ε t ∈ Ω) ∧
        IsPiecewiseScalarODESolOn t₁ T
          (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) (y ρ ε) ∧
        (∀ z, IsPiecewiseScalarODESolOn t₁ T
          (fun t u ↦ fPlus t u ε) (fun t u ↦ fMinus t u ε) z →
          z 0 = ρ → EqOn z (y ρ ε) (Icc 0 T)) ∧
        ((∃ z, IsPiecewisePeriodicClosedOrbit t₁ T
          (fun t u ↦ fPlus t u ε) (fun t u ↦ fMinus t u ε) z ∧ z 0 = ρ) ↔ P ρ ε = ρ)) ∧
      (∀ ρ ∈ ball ρ₀ δ, P ρ 0 = ρ ∧
        deriv (fun ε ↦ P ρ ε) 0 = piecewiseMelnikovM1 t₁ T F₁Plus F₁Minus x₀ ρ ∧
        iteratedDeriv 2 (fun ε ↦ P ρ ε) 0 =
          2 * piecewiseMelnikovM2 t₁ T F₁Plus F₁Minus F₂Plus F₂Minus x₀ ρ) := by
  intro fPlus fMinus; have hT : 0 ≤ T := ht₁.le.trans ht₁T
  have hx₀_pw (r : ℝ) : IsPiecewiseScalarODESolOn t₁ T
      (fun t z ↦ fPlus t z 0) (fun t z ↦ fMinus t z 0) (x₀ r) :=
    ⟨(hx₀_sol r).continuousOn,
      by simpa [fPlus] using (hx₀_sol r).mono (Icc_subset_Icc_right ht₁T),
      by simpa [fMinus] using (hx₀_sol r).mono (Icc_subset_Icc_left ht₁.le)⟩
  obtain ⟨P, y, δ, hδ, hδε₀, hP_sm, hcap, -, hflow⟩ := exists_twoZonePoincare_core (m := 2)
    ht₁ ht₁T hε₀ hΩ
    (contDiffOn_and_continuousOn_iteratedFDeriv_quadraticEps (ε₀ := ε₀) hΩ
      (hf₀.mono (Icc_subset_Icc_right ht₁T)) hF₁P_sm hF₁P_cont hF₂P_sm hF₂P_cont)
    (contDiffOn_and_continuousOn_iteratedFDeriv_quadraticEps (ε₀ := ε₀) hΩ
      (hf₀.mono (Icc_subset_Icc_left ht₁.le)) hF₁M_sm hF₁M_cont hF₂M_sm hF₂M_cont)
    (hx₀_init ρ₀) hx₀_mem (hx₀_pw ρ₀)
  refine ⟨P, y, δ, hδ, hP_sm, hcap, fun ρ hρ ↦ ?_⟩
  obtain ⟨-, -, -, hPT, -, -, huniq₀, -⟩ := hcap ρ hρ 0 (mem_ball_self hδ)
  have hy0_eq : EqOn (y ρ 0) (x₀ ρ) (Icc 0 T) := (huniq₀ (x₀ ρ) (hx₀_pw ρ) (hx₀_init ρ)).symm
  have hx₀_int r t (ht : t ∈ Icc 0 T) :=
    by simpa [hx₀_init r] using eq_add_integral_of_isNonautODESolOn ht.1 ht.2 (hx₀_sol r) hf₀
  obtain ⟨hy_c, v, hv_d, hv_c⟩ := hflow ρ
  have hm {ε : ℝ} (hε : ε ∈ Ioo (-δ) δ) : ε ∈ ball (0 : ℝ) δ := by
    simpa [Real.dist_eq, abs_lt] using hε
  obtain ⟨hM1, _, hM2⟩ := piecewisePoincare_second_deriv_zero_of_unpert_indep ht₁ ht₁T hδ hδε₀ hΩ
    hf₀ (fun t ht ↦ (hF₁P_sm t ht).of_le (by norm_num)) (fun j hj ↦ hF₁P_cont j (by omega))
    (fun t ht ↦ (hF₁M_sm t ht).of_le (by norm_num)) (fun j hj ↦ hF₁M_cont j (by omega))
    (fun t ht ↦ (hF₂P_sm t ht).of_le (by norm_num)) (fun j hj ↦ hF₂P_cont j (by omega))
    (fun t ht ↦ (hF₂M_sm t ht).of_le (by norm_num)) (fun j hj ↦ hF₂M_cont j (by omega))
    (fun ε hε ↦ (hcap ρ hρ ε (hm hε)).2.2.1) (fun ε hε t ht ↦ (hcap ρ hρ ε (hm hε)).2.2.2.2.1 t ht)
    (fun ε hε ↦ (hcap ρ hρ ε (hm hε)).2.2.2.2.2.1) hy_c hv_d hv_c hy0_eq
  have hev : (fun ε ↦ P ρ ε) =ᶠ[𝓝 0] (fun ε ↦ y ρ ε T) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hδ) fun ε hε ↦ (hcap ρ hρ ε hε).2.2.2.1.symm
  refine ⟨by rw [← hPT, hy0_eq ⟨hT, le_rfl⟩, hx₀_int ρ T ⟨hT, le_rfl⟩]
             linarith [hx₀_int ρ₀ T ⟨hT, le_rfl⟩, hx₀_per],
    (Filter.EventuallyEq.deriv_eq hev).trans hM1, ?_⟩
  simpa only [iteratedDeriv_eq_iteratedFDeriv] using (congrArg (fun D ↦ D (fun _ ↦ (1 : ℝ)))
    (hev.iteratedFDeriv ℝ 2).eq_of_nhds).trans
    (by simpa only [iteratedDeriv_eq_iteratedFDeriv] using hM2)

end MelnikovExpansion

end ODE
