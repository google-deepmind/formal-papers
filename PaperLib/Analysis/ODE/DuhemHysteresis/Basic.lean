/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Foundational Spaces and Differential Equations for Scalar Duhem Hysteresis

This module provides the foundational analytic spaces, input shift and continuation operators,
switched Duhem vector fields, and Grönwall comparison and uniqueness theory for scalar Duhem
hysteresis systems driven by locally absolutely continuous inputs on $[0, \infty)$:

1. **Locally absolutely continuous functions (`LocallyACOnNonneg`, `LocallyACOn`)**: continuity on
   $[0, \infty)$ and $\mathbb{R}$, algebraic closure, and invariance under affine shifts.
2. **Shift and continuation operators (`rightShift`, `rightContinuation`)**: preservation of local
   absolute continuity, semigroup and idempotence identities, monotonicity preservation, and
   almost-everywhere derivative formulas.
3. **Scalar Duhem equation and one-sided Lipschitz uniqueness**: `duhemField`, `IsDuhemSolution`,
   `IsDuhemOneSidedLipschitz`, quadratic Grönwall comparison `sq_sub_le_of_duhem_perturbation`,
   and global uniqueness `eqOn_Ici_of_isDuhemSolution`.

## Main declarations

* `DuhemHysteresis.LocallyACOnNonneg`, `DuhemHysteresis.LocallyACOn`: local absolute continuity on
  $[0, \infty)$ and $\mathbb{R}$.
* `DuhemHysteresis.rightShift`, `DuhemHysteresis.rightContinuation`: time-shift and constant right
  continuation operators.
* `DuhemHysteresis.duhemField`, `DuhemHysteresis.IsDuhemSolution`,
  `DuhemHysteresis.IsDuhemOneSidedLipschitz`: Duhem vector field, solution predicate, and
  one-sided Lipschitz hypothesis.
* `DuhemHysteresis.sq_sub_le_of_duhem_perturbation`,
  `DuhemHysteresis.eqOn_Ici_of_isDuhemSolution`: Grönwall comparison estimate and uniqueness.

## References

* M. A. Vasquez-Beltran, B. Jayawardhana, R. Peletier, *Modeling and analysis of Duhem
  hysteresis operators with butterfly loops*, arXiv:2107.10101 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace DuhemHysteresis

/-! ### Locally absolutely continuous functions on $[0, \infty)$ and $\mathbb{R}$ -/

section LocallyAC

/-- A real function `u : ℝ → ℝ` is locally absolutely continuous on `[0, ∞)` if it is
absolutely continuous on every compact subinterval `[a, b]` with `0 ≤ a ≤ b`. -/
@[expose] def LocallyACOnNonneg (u : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b

/-- Definitional unfolding of `DuhemHysteresis.LocallyACOnNonneg`. -/
theorem locallyACOnNonneg_def (u : ℝ → ℝ) :
    LocallyACOnNonneg u = ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b := rfl

@[simp, grind =]
theorem locallyACOnNonneg_iff (u : ℝ → ℝ) :
    LocallyACOnNonneg u ↔ ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b :=
  Iff.rfl

/-- A real function `u : ℝ → ℝ` is locally absolutely continuous on `ℝ` if it is absolutely
continuous on every compact interval `[a, b]`. -/
@[expose] def LocallyACOn (u : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval u a b

/-- Definitional unfolding of `DuhemHysteresis.LocallyACOn`. -/
theorem locallyACOn_def (u : ℝ → ℝ) :
    LocallyACOn u = ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval u a b := rfl

@[simp, grind =]
theorem locallyACOn_iff (u : ℝ → ℝ) :
    LocallyACOn u ↔ ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval u a b := Iff.rfl

/-- A locally absolutely continuous function on `ℝ` is locally absolutely continuous on
`[0, ∞)`. -/
theorem LocallyACOn.locallyACOnNonneg {u : ℝ → ℝ} (hu : LocallyACOn u) : LocallyACOnNonneg u :=
  fun a b _ hab ↦ hu a b hab

/-- Unordered-endpoint version of `LocallyACOnNonneg`. -/
theorem LocallyACOnNonneg.absolutelyContinuousOnInterval {u : ℝ → ℝ} (hu : LocallyACOnNonneg u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : AbsolutelyContinuousOnInterval u a b :=
  (le_total a b).elim (hu a b ha) fun h ↦ (hu b a hb h).symm

/-- Unordered-endpoint version of `LocallyACOn`. -/
theorem LocallyACOn.absolutelyContinuousOnInterval {u : ℝ → ℝ} (hu : LocallyACOn u)
    (a b : ℝ) : AbsolutelyContinuousOnInterval u a b :=
  (le_total a b).elim (hu a b) fun h ↦ (hu b a h).symm

/-- A function that is locally absolutely continuous on `[0, ∞)` is continuous on `[0, ∞)`. -/
theorem LocallyACOnNonneg.continuousOn_Ici {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) :
    ContinuousOn u (Ici 0) := by
  intro t ht
  have hc : ContinuousWithinAt u (Icc 0 (t + 1)) t := by
    have hcon := (hu 0 (t + 1) le_rfl (by linarith [mem_Ici.mp ht])).continuousOn
    rw [uIcc_of_le (by linarith [mem_Ici.mp ht])] at hcon
    exact hcon t ⟨ht, by linarith⟩
  exact hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (t + 1), isOpen_Iio, by simp, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)

/-- A function that is locally absolutely continuous on `ℝ` is continuous everywhere. -/
theorem LocallyACOn.continuous {u : ℝ → ℝ} (hu : LocallyACOn u) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro t
  have hcon := (hu (t - 1) (t + 1) (by linarith)).continuousOn
  rw [uIcc_of_le (by linarith)] at hcon
  exact hcon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem LocallyACOnNonneg.add {u v : ℝ → ℝ} (hu : LocallyACOnNonneg u)
    (hv : LocallyACOnNonneg v) : LocallyACOnNonneg (u + v) :=
  fun a b ha hab ↦ (hu a b ha hab).add (hv a b ha hab)

theorem LocallyACOnNonneg.neg {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) : LocallyACOnNonneg (-u) :=
  fun a b ha hab ↦ (hu a b ha hab).neg

theorem LocallyACOnNonneg.sub {u v : ℝ → ℝ} (hu : LocallyACOnNonneg u)
    (hv : LocallyACOnNonneg v) : LocallyACOnNonneg (u - v) :=
  fun a b ha hab ↦ (hu a b ha hab).sub (hv a b ha hab)

theorem LocallyACOnNonneg.const_mul {u : ℝ → ℝ} (c : ℝ) (hu : LocallyACOnNonneg u) :
    LocallyACOnNonneg (fun t ↦ c * u t) := fun a b ha hab ↦ (hu a b ha hab).const_mul c

theorem LocallyACOnNonneg.mul {u v : ℝ → ℝ} (hu : LocallyACOnNonneg u)
    (hv : LocallyACOnNonneg v) : LocallyACOnNonneg (u * v) :=
  fun a b ha hab ↦ (hu a b ha hab).mul (hv a b ha hab)

theorem LocallyACOn.add {u v : ℝ → ℝ} (hu : LocallyACOn u) (hv : LocallyACOn v) :
    LocallyACOn (u + v) := fun a b hab ↦ (hu a b hab).add (hv a b hab)

theorem LocallyACOn.neg {u : ℝ → ℝ} (hu : LocallyACOn u) : LocallyACOn (-u) :=
  fun a b hab ↦ (hu a b hab).neg

theorem LocallyACOn.sub {u v : ℝ → ℝ} (hu : LocallyACOn u) (hv : LocallyACOn v) :
    LocallyACOn (u - v) := fun a b hab ↦ (hu a b hab).sub (hv a b hab)

theorem LocallyACOn.const_mul {u : ℝ → ℝ} (c : ℝ) (hu : LocallyACOn u) :
    LocallyACOn (fun t ↦ c * u t) := fun a b hab ↦ (hu a b hab).const_mul c

theorem LocallyACOn.mul {u v : ℝ → ℝ} (hu : LocallyACOn u) (hv : LocallyACOn v) :
    LocallyACOn (u * v) := fun a b hab ↦ (hu a b hab).mul (hv a b hab)

private lemma mem_uIcc_add_const {x a b τ : ℝ} (hx : x ∈ uIcc a b) :
    x + τ ∈ uIcc (a + τ) (b + τ) := by
  simp only [uIcc, mem_Icc, min_add_add_right, max_add_add_right] at hx ⊢
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma disjoint_uIoc_add_const {x₁ y₁ x₂ y₂ τ : ℝ}
    (hdisj : Disjoint (uIoc x₁ y₁) (uIoc x₂ y₂)) :
    Disjoint (uIoc (x₁ + τ) (y₁ + τ)) (uIoc (x₂ + τ) (y₂ + τ)) := by
  rw [Set.disjoint_left] at hdisj ⊢; intro z hz₁ hz₂
  simp only [uIoc, mem_Ioc, min_add_add_right, max_add_add_right] at hz₁ hz₂
  exact @hdisj (z - τ) ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩
    ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩

/-- Translation on the right preserves `AbsolutelyContinuousOnInterval`. -/
theorem absolutelyContinuousOnInterval_comp_add_right {f : ℝ → ℝ} {a b τ : ℝ}
    (hf : AbsolutelyContinuousOnInterval f (a + τ) (b + τ)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (t + τ)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε; obtain ⟨δ, hδ, hspec⟩ := hf ε hε
  refine ⟨δ, hδ, fun (n, I) hmem hlen ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (n, fun i ↦ ((I i).1 + τ, (I i).2 + τ))
  have hmem' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (a + τ) (b + τ) :=
    ⟨fun i hi ↦ ⟨mem_uIcc_add_const (hmem.1 i hi).1, mem_uIcc_add_const (hmem.1 i hi).2⟩,
      fun i hi j hj hij ↦ disjoint_uIoc_add_const (hmem.2 hi hj hij)⟩
  simpa only [E'] using hspec E' hmem' (by simpa only [E', dist_add_right] using hlen)

private lemma mem_uIcc_const_sub {x a b c : ℝ} (hx : x ∈ uIcc a b) :
    c - x ∈ uIcc (c - b) (c - a) := by
  simp only [uIcc, mem_Icc, min_sub_sub_left, max_sub_sub_left] at hx ⊢
  rw [min_comm b a, max_comm b a]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma disjoint_uIoc_const_sub {x₁ y₁ x₂ y₂ c : ℝ}
    (hdisj : Disjoint (uIoc x₁ y₁) (uIoc x₂ y₂)) :
    Disjoint (uIoc (c - x₁) (c - y₁)) (uIoc (c - x₂) (c - y₂)) := by
  rw [Set.disjoint_left] at hdisj ⊢; intro z hz₁ hz₂
  simp only [uIoc, mem_Ioc, min_sub_sub_left, max_sub_sub_left] at hz₁ hz₂
  set a₁ := min x₁ y₁; set b₁ := max x₁ y₁; set a₂ := min x₂ y₂; set b₂ := max x₂ y₂
  exact hdisj ⟨lt_min (by linarith [hz₁.1, hz₁.2]) (by linarith [hz₁.2, hz₂.1]), min_le_left _ _⟩
    ⟨lt_min (by linarith [hz₁.1, hz₂.2]) (by linarith [hz₂.1, hz₂.2]), min_le_right _ _⟩

/-- Reflection `t ↦ c - t` preserves `AbsolutelyContinuousOnInterval`. -/
theorem absolutelyContinuousOnInterval_comp_sub_left {f : ℝ → ℝ} {a b c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f (c - b) (c - a)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (c - t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε; obtain ⟨δ, hδ, hspec⟩ := hf ε hε
  refine ⟨δ, hδ, fun (n, I) hmem hlen ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (n, fun i ↦ (c - (I i).1, c - (I i).2))
  have hmem' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (c - b) (c - a) :=
    ⟨fun i hi ↦ ⟨mem_uIcc_const_sub (hmem.1 i hi).1, mem_uIcc_const_sub (hmem.1 i hi).2⟩,
      fun i hi j hj hij ↦ disjoint_uIoc_const_sub (hmem.2 hi hj hij)⟩
  simpa only [E'] using hspec E' hmem' (by simpa only [E', dist_sub_left] using hlen)

/-- Right translation by `τ ≥ 0` preserves `LocallyACOnNonneg`. -/
theorem LocallyACOnNonneg.comp_add_right {u : ℝ → ℝ} (hu : LocallyACOnNonneg u)
    {τ : ℝ} (hτ : 0 ≤ τ) : LocallyACOnNonneg (fun t ↦ u (t + τ)) :=
  fun a b ha hab ↦ absolutelyContinuousOnInterval_comp_add_right
    (hu (a + τ) (b + τ) (by linarith) (by linarith))

/-- Right translation preserves `LocallyACOn`. -/
theorem LocallyACOn.comp_add_right {u : ℝ → ℝ} (hu : LocallyACOn u) (τ : ℝ) :
    LocallyACOn (fun t ↦ u (t + τ)) :=
  fun a b hab ↦ absolutelyContinuousOnInterval_comp_add_right (hu (a + τ) (b + τ) (by linarith))

/-- Affine reflection `t ↦ c - t` preserves `LocallyACOn`. -/
theorem LocallyACOn.comp_sub_left {u : ℝ → ℝ} (hu : LocallyACOn u) (c : ℝ) :
    LocallyACOn (fun t ↦ u (c - t)) :=
  fun a b hab ↦ absolutelyContinuousOnInterval_comp_sub_left (hu (c - b) (c - a) (by linarith))

/-- Constant functions are locally absolutely continuous on `ℝ`. -/
theorem locallyACOn_const (c : ℝ) : LocallyACOn (fun _ : ℝ ↦ c) :=
  fun _ _ _ ↦ (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The identity function is locally absolutely continuous on `ℝ`. -/
theorem locallyACOn_id : LocallyACOn (fun t : ℝ ↦ t) :=
  fun _ _ _ ↦ LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Affine shifts `t ↦ v₀ + t` are locally absolutely continuous on `ℝ`. -/
theorem locallyACOn_const_add (v₀ : ℝ) : LocallyACOn (fun t : ℝ ↦ v₀ + t) :=
  (locallyACOn_const v₀).add locallyACOn_id

/-- Affine reflections `t ↦ v₀ - t` are locally absolutely continuous on `ℝ`. -/
theorem locallyACOn_const_sub (v₀ : ℝ) : LocallyACOn (fun t : ℝ ↦ v₀ - t) :=
  (locallyACOn_const v₀).sub locallyACOn_id

end LocallyAC

/-! ### Right shift and right continuation operators -/

section ShiftAndContinuation

/-- Right time-shift `(rightShift τ v) t = v (t + τ)`. -/
@[expose] def rightShift (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ := v (t + τ)

/-- Definitional unfolding of `DuhemHysteresis.rightShift`. -/
theorem rightShift_def (τ : ℝ) (v : ℝ → ℝ) : rightShift τ v = fun t ↦ v (t + τ) := rfl

@[simp, grind =]
theorem rightShift_apply (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) : rightShift τ v t = v (t + τ) := rfl

/-- Right shift by `τ ≥ 0` preserves continuity on `[0, ∞)`. -/
theorem continuousOn_Ici_rightShift {τ : ℝ} (hτ : 0 ≤ τ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) : ContinuousOn (rightShift τ v) (Ici 0) :=
  hv.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦ by
    change 0 ≤ t at ht; change 0 ≤ t + τ; linarith

/-- Right shift by `τ ≥ 0` preserves `LocallyACOnNonneg`. -/
theorem locallyACOnNonneg_rightShift {τ : ℝ} (hτ : 0 ≤ τ) {v : ℝ → ℝ}
    (hv : LocallyACOnNonneg v) : LocallyACOnNonneg (rightShift τ v) := hv.comp_add_right hτ

/-- Pointwise derivative of `rightShift τ v`. -/
theorem deriv_rightShift (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    deriv (rightShift τ v) t = deriv v (t + τ) := deriv_comp_add_const v τ t

/-- Constant right continuation after time `τ`:
`rightContinuation τ v t = v t` for `t ≤ τ` and `v τ` for `τ < t`. -/
@[expose] noncomputable def rightContinuation (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ τ then v t else v τ

/-- Definitional unfolding of `DuhemHysteresis.rightContinuation`. -/
theorem rightContinuation_def (τ : ℝ) (v : ℝ → ℝ) :
    rightContinuation τ v = fun t ↦ if t ≤ τ then v t else v τ := rfl

@[simp, grind =]
theorem rightContinuation_apply (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    rightContinuation τ v t = if t ≤ τ then v t else v τ := rfl

/-- Evaluation of `rightContinuation τ v` for `t ≤ τ`. -/
theorem rightContinuation_of_le {τ t : ℝ} (v : ℝ → ℝ) (h : t ≤ τ) :
    rightContinuation τ v t = v t := ite_eq_left h

/-- Evaluation of `rightContinuation τ v` for `τ ≤ t`. -/
theorem rightContinuation_of_ge {τ t : ℝ} (v : ℝ → ℝ) (h : τ ≤ t) :
    rightContinuation τ v t = v τ := by
  rw [rightContinuation_apply]; split_ifs with h'
  · rw [le_antisymm h' h]
  · rfl

/-- `rightContinuation τ v` equals `t ↦ v (min t τ)` everywhere on `ℝ`. -/
theorem rightContinuation_eq_comp_min (τ : ℝ) (v : ℝ → ℝ) :
    rightContinuation τ v = fun t ↦ v (min t τ) := by
  ext t; rw [rightContinuation_apply]; split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h)]

/-- Continuity of `rightContinuation τ v` on `[0, ∞)` when `0 ≤ τ` and `v` is continuous on
`[0, τ]`. -/
theorem continuousOn_Ici_rightContinuation {τ : ℝ} (hτ : 0 ≤ τ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 τ)) : ContinuousOn (rightContinuation τ v) (Ici 0) := by
  rw [rightContinuation_eq_comp_min]
  exact hv.comp (continuous_id.min continuous_const).continuousOn fun t ht ↦
    ⟨le_min ht hτ, min_le_right t τ⟩

/-- Global continuity of `rightContinuation τ v` when `v` is continuous on `ℝ`. -/
theorem continuous_rightContinuation (τ : ℝ) {v : ℝ → ℝ} (hv : Continuous v) :
    Continuous (rightContinuation τ v) := by
  rw [rightContinuation_eq_comp_min]; exact hv.comp (continuous_id.min continuous_const)

private lemma rightContinuation_eq_integral {τ : ℝ} (hτ : 0 ≤ τ) {v : ℝ → ℝ}
    (hv : LocallyACOnNonneg v) {t : ℝ} (ht : 0 ≤ t) :
    rightContinuation τ v t = v 0 + ∫ s in 0..t, (Iic τ).indicator (deriv v) s := by
  have hint : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable ((Iic τ).indicator (deriv v)) volume 0 T :=
    fun T hT ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
        (hv 0 T le_rfl hT).intervalIntegrable_deriv).indicator measurableSet_Iic)
  have hcongr_le : ∀ r : ℝ, 0 ≤ r → r ≤ τ →
      (∫ s in 0..r, (Iic τ).indicator (deriv v) s) = v r - v 0 := by
    intro r hr0 hrτ
    have hcongr : EqOn ((Iic τ).indicator (deriv v)) (deriv v) (uIcc 0 r) := fun s hs ↦ by
      rw [uIcc_of_le hr0] at hs; exact Set.indicator_of_mem (hs.2.trans hrτ) _
    rw [intervalIntegral.integral_congr hcongr, (hv 0 r le_rfl hr0).integral_deriv_eq_sub]
  rcases le_total t τ with htτ | hτt
  · rw [rightContinuation_of_le v htτ, hcongr_le t ht htτ, add_sub_cancel]
  · rw [rightContinuation_of_ge v hτt]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hint t ht).mono_set (by rw [uIcc_of_le hτ, uIcc_of_le ht]; exact Icc_subset_Icc_right hτt))
      ((hint t ht).mono_set (by rw [uIcc_of_le hτt, uIcc_of_le ht]; exact Icc_subset_Icc_left hτ))
    have hzero : (∫ s in τ..t, (Iic τ).indicator (deriv v) s) = 0 := by
      rw [← intervalIntegral.integral_zero (a := τ) (b := t)]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hτt] at hs; exact Set.indicator_of_notMem (not_le_of_gt hs.1) _
    rw [← hsplit, hzero, add_zero, hcongr_le τ hτ le_rfl, add_sub_cancel]

/-- Right continuation at `τ ≥ 0` preserves `LocallyACOnNonneg`. -/
theorem locallyACOnNonneg_rightContinuation {τ : ℝ} (hτ : 0 ≤ τ) {v : ℝ → ℝ}
    (hv : LocallyACOnNonneg v) : LocallyACOnNonneg (rightContinuation τ v) := by
  intro a b ha hab
  have hb : 0 ≤ b := ha.trans hab
  have hint : IntervalIntegrable ((Iic τ).indicator (deriv v)) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp
        (hv 0 b le_rfl hb).intervalIntegrable_deriv).indicator measurableSet_Iic)
  have hac := ((LipschitzWith.const (v 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hint.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hsub : uIcc a b ⊆ uIcc 0 b := by
    rw [uIcc_of_le hab, uIcc_of_le hb]; exact Icc_subset_Icc_left ha
  refine (hac.mono hsub).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht; exact (rightContinuation_eq_integral hτ hv (ha.trans ht.1)).symm

/-- Derivative of `rightContinuation τ v` away from `t = τ`. -/
theorem deriv_rightContinuation_of_ne {τ t : ℝ} (v : ℝ → ℝ) (ht : t ≠ τ) :
    deriv (rightContinuation τ v) t = if t ≤ τ then deriv v t else 0 := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [ite_eq_left hlt.le]
    exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Iio_mem_nhds hlt] with s hs; exact rightContinuation_of_le v (le_of_lt hs))
  · rw [ite_eq_right (not_le_of_gt hgt)]
    have heq : rightContinuation τ v =ᶠ[𝓝 t] fun _ ↦ v τ := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs; exact rightContinuation_of_ge v (le_of_lt hs)
    rw [heq.deriv_eq, deriv_const]

/-- Almost-everywhere derivative of `rightContinuation τ v` on `ℝ`. -/
theorem ae_deriv_rightContinuation (τ : ℝ) (v : ℝ → ℝ) :
    ∀ᵐ t, deriv (rightContinuation τ v) t = if t ≤ τ then deriv v t else 0 := by
  have hne : ∀ᵐ t : ℝ, t ≠ τ := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with t ht; exact deriv_rightContinuation_of_ne v ht

/-- Right continuation preserves `HasDerivAt` strictly to the left of `τ`. -/
theorem hasDerivAt_rightContinuation_of_lt {τ t d : ℝ} {v : ℝ → ℝ}
    (ht : t < τ) (hv : HasDerivAt v d t) : HasDerivAt (rightContinuation τ v) d t :=
  hv.congr_of_eventuallyEq (by
    filter_upwards [Iio_mem_nhds ht] with s hs; exact rightContinuation_of_le v (le_of_lt hs))

/-- Right continuation has zero derivative strictly to the right of `τ`. -/
theorem hasDerivAt_rightContinuation_of_gt {τ t : ℝ} (v : ℝ → ℝ) (ht : τ < t) :
    HasDerivAt (rightContinuation τ v) 0 t :=
  (hasDerivAt_const t (v τ)).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact rightContinuation_of_ge v (le_of_lt hs))

/-- Right continuation extends a monotone function on `[0, τ]` to a monotone function on
`[0, ∞)`. -/
theorem monotoneOn_Ici_rightContinuation {τ : ℝ} (hτ : 0 ≤ τ) {v : ℝ → ℝ}
    (hv : MonotoneOn v (Icc 0 τ)) : MonotoneOn (rightContinuation τ v) (Ici 0) := by
  intro s hs t ht hst; rw [rightContinuation_eq_comp_min]
  exact hv ⟨le_min hs hτ, min_le_right s τ⟩ ⟨le_min ht hτ, min_le_right t τ⟩
    (min_le_min_right τ hst)

/-- Right continuation extends an antitone function on `[0, τ]` to an antitone function on
`[0, ∞)`. -/
theorem antitoneOn_Ici_rightContinuation {τ : ℝ} (hτ : 0 ≤ τ) {v : ℝ → ℝ}
    (hv : AntitoneOn v (Icc 0 τ)) : AntitoneOn (rightContinuation τ v) (Ici 0) := by
  intro s hs t ht hst; rw [rightContinuation_eq_comp_min]
  exact hv ⟨le_min hs hτ, min_le_right s τ⟩ ⟨le_min ht hτ, min_le_right t τ⟩
    (min_le_min_right τ hst)

@[simp]
theorem rightShift_zero (v : ℝ → ℝ) : rightShift 0 v = v := by
  ext t; simp only [rightShift_apply, add_zero]

theorem rightShift_rightShift (τ σ : ℝ) (v : ℝ → ℝ) :
    rightShift τ (rightShift σ v) = rightShift (τ + σ) v := by
  ext t; simp only [rightShift_apply]; ring_nf

theorem rightContinuation_rightContinuation (τ σ : ℝ) (v : ℝ → ℝ) :
    rightContinuation τ (rightContinuation σ v) = rightContinuation (min τ σ) v := by
  ext t
  simp only [rightContinuation_eq_comp_min, min_assoc, min_comm τ σ]

@[simp]
theorem rightContinuation_idem (τ : ℝ) (v : ℝ → ℝ) :
    rightContinuation τ (rightContinuation τ v) = rightContinuation τ v := by
  rw [rightContinuation_rightContinuation, min_self]

theorem rightShift_rightContinuation_self (τ : ℝ) (v : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    rightShift τ (rightContinuation τ v) t = v τ :=
  rightContinuation_of_ge v (by linarith)

end ShiftAndContinuation

/-! ### Scalar Duhem hysteresis equation and one-sided Lipschitz uniqueness -/

section DuhemEquation

/-- The scalar Duhem vector field:
`duhemField f₁ f₂ u t γ = (if 0 ≤ deriv u t then f₁ (u t) γ else f₂ (u t) γ) * deriv u t`. -/
@[expose] noncomputable def duhemField (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t γ : ℝ) : ℝ :=
  (if 0 ≤ deriv u t then f₁ (u t) γ else f₂ (u t) γ) * deriv u t

/-- Definitional unfolding of `DuhemHysteresis.duhemField`. -/
theorem duhemField_def (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t γ : ℝ) :
    duhemField f₁ f₂ u t γ = (if 0 ≤ deriv u t then f₁ (u t) γ else f₂ (u t) γ) * deriv u t := rfl

@[simp, grind =]
theorem duhemField_apply (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t γ : ℝ) :
    duhemField f₁ f₂ u t γ = (if 0 ≤ deriv u t then f₁ (u t) γ else f₂ (u t) γ) * deriv u t := rfl

/-- Evaluation of `duhemField` when `0 ≤ deriv u t`. -/
theorem duhemField_of_nonneg (f₁ f₂ : ℝ → ℝ → ℝ) {u : ℝ → ℝ} {t : ℝ} (γ : ℝ)
    (h : 0 ≤ deriv u t) : duhemField f₁ f₂ u t γ = f₁ (u t) γ * deriv u t := by
  rw [duhemField_apply, ite_eq_left h]

/-- Evaluation of `duhemField` when `deriv u t ≤ 0`. -/
theorem duhemField_of_nonpos (f₁ f₂ : ℝ → ℝ → ℝ) {u : ℝ → ℝ} {t : ℝ} (γ : ℝ)
    (h : deriv u t ≤ 0) : duhemField f₁ f₂ u t γ = f₂ (u t) γ * deriv u t := by
  rcases h.eq_or_lt with h0 | hlt
  · simp [duhemField_apply, h0]
  · rw [duhemField_apply, ite_eq_right (not_le_of_gt hlt)]

/-- A function `y : ℝ → ℝ` is a solution of the scalar Duhem hysteresis ODE driven by `u` with
initial state `y₀` if `y 0 = y₀`, `y` is locally absolutely continuous on `[0, ∞)`, and
`HasDerivAt y (duhemField f₁ f₂ u t (y t)) t` holds almost everywhere on `[0, ∞)`. -/
@[expose] def IsDuhemSolution (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = y₀ ∧ LocallyACOnNonneg y ∧
    ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt y (duhemField f₁ f₂ u t (y t)) t

/-- Definitional unfolding of `DuhemHysteresis.IsDuhemSolution`. -/
theorem isDuhemSolution_def (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) :
    IsDuhemSolution f₁ f₂ u y₀ y =
      (y 0 = y₀ ∧ LocallyACOnNonneg y ∧
        ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt y (duhemField f₁ f₂ u t (y t)) t) := rfl

@[simp, grind =]
theorem isDuhemSolution_iff (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) :
    IsDuhemSolution f₁ f₂ u y₀ y ↔
      y 0 = y₀ ∧ LocallyACOnNonneg y ∧
        ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt y (duhemField f₁ f₂ u t (y t)) t := Iff.rfl

theorem IsDuhemSolution.initial {f₁ f₂ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {y₀ : ℝ} {y : ℝ → ℝ}
    (h : IsDuhemSolution f₁ f₂ u y₀ y) : y 0 = y₀ := h.1

theorem IsDuhemSolution.locallyACOnNonneg {f₁ f₂ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {y₀ : ℝ} {y : ℝ → ℝ}
    (h : IsDuhemSolution f₁ f₂ u y₀ y) : LocallyACOnNonneg y := h.2.1

theorem IsDuhemSolution.ae_hasDerivAt {f₁ f₂ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {y₀ : ℝ} {y : ℝ → ℝ}
    (h : IsDuhemSolution f₁ f₂ u y₀ y) :
    ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt y (duhemField f₁ f₂ u t (y t)) t := h.2.2

/-- One-sided Lipschitz condition for the scalar Duhem pair `(f₁, f₂)` with state-dependent
rates `(μ₁, μ₂)`: `f₁(v, ·)` is upper one-sided `μ₁(v)`-Lipschitz (for increasing input) and
`f₂(v, ·)` is lower one-sided `-μ₂(v)`-Lipschitz (for decreasing input). -/
@[expose] def IsDuhemOneSidedLipschitz (f₁ f₂ : ℝ → ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) : Prop :=
  (∀ v γ₁ γ₂, (f₁ v γ₁ - f₁ v γ₂) * (γ₁ - γ₂) ≤ μ₁ v * (γ₁ - γ₂) ^ 2) ∧
    (∀ v γ₁ γ₂, (f₂ v γ₁ - f₂ v γ₂) * (γ₁ - γ₂) ≥ -μ₂ v * (γ₁ - γ₂) ^ 2)

/-- Definitional unfolding of `DuhemHysteresis.IsDuhemOneSidedLipschitz`. -/
theorem isDuhemOneSidedLipschitz_def (f₁ f₂ : ℝ → ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) :
    IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂ =
      ((∀ v γ₁ γ₂, (f₁ v γ₁ - f₁ v γ₂) * (γ₁ - γ₂) ≤ μ₁ v * (γ₁ - γ₂) ^ 2) ∧
        (∀ v γ₁ γ₂, (f₂ v γ₁ - f₂ v γ₂) * (γ₁ - γ₂) ≥ -μ₂ v * (γ₁ - γ₂) ^ 2)) := rfl

@[simp, grind =]
theorem isDuhemOneSidedLipschitz_iff (f₁ f₂ : ℝ → ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) :
    IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂ ↔
      (∀ v γ₁ γ₂, (f₁ v γ₁ - f₁ v γ₂) * (γ₁ - γ₂) ≤ μ₁ v * (γ₁ - γ₂) ^ 2) ∧
        (∀ v γ₁ γ₂, (f₂ v γ₁ - f₂ v γ₂) * (γ₁ - γ₂) ≥ -μ₂ v * (γ₁ - γ₂) ^ 2) := Iff.rfl

/-- Key one-sided Lipschitz quadratic estimate for `duhemField`. -/
theorem duhemField_sub_mul_le {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (u : ℝ → ℝ) (t γ₁ γ₂ : ℝ) {Λ : ℝ}
    (hΛ₁ : μ₁ (u t) ≤ Λ) (hΛ₂ : μ₂ (u t) ≤ Λ) :
    (duhemField f₁ f₂ u t γ₁ - duhemField f₁ f₂ u t γ₂) * (γ₁ - γ₂) ≤
      Λ * |deriv u t| * (γ₁ - γ₂) ^ 2 := by
  have hsq : 0 ≤ (γ₁ - γ₂) ^ 2 := sq_nonneg _
  by_cases hdu : 0 ≤ deriv u t
  · rw [duhemField_of_nonneg f₁ f₂ γ₁ hdu, duhemField_of_nonneg f₁ f₂ γ₂ hdu, abs_of_nonneg hdu]
    rw [show (f₁ (u t) γ₁ * deriv u t - f₁ (u t) γ₂ * deriv u t) * (γ₁ - γ₂) =
        deriv u t * ((f₁ (u t) γ₁ - f₁ (u t) γ₂) * (γ₁ - γ₂)) by ring]
    calc deriv u t * ((f₁ (u t) γ₁ - f₁ (u t) γ₂) * (γ₁ - γ₂))
      _ ≤ deriv u t * (μ₁ (u t) * (γ₁ - γ₂) ^ 2) :=
          mul_le_mul_of_nonneg_left (hLip.1 (u t) γ₁ γ₂) hdu
      _ ≤ deriv u t * (Λ * (γ₁ - γ₂) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛ₁ hsq) hdu
      _ = Λ * deriv u t * (γ₁ - γ₂) ^ 2 := by ring
  · have hdu' : deriv u t < 0 := not_le.mp hdu
    rw [duhemField_of_nonpos f₁ f₂ γ₁ hdu'.le, duhemField_of_nonpos f₁ f₂ γ₂ hdu'.le,
      abs_of_neg hdu']
    rw [show (f₂ (u t) γ₁ * deriv u t - f₂ (u t) γ₂ * deriv u t) * (γ₁ - γ₂) =
        (-deriv u t) * (-((f₂ (u t) γ₁ - f₂ (u t) γ₂) * (γ₁ - γ₂))) by ring]
    calc (-deriv u t) * (-((f₂ (u t) γ₁ - f₂ (u t) γ₂) * (γ₁ - γ₂)))
      _ ≤ (-deriv u t) * (μ₂ (u t) * (γ₁ - γ₂) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hLip.2 (u t) γ₁ γ₂]) (neg_nonneg.mpr hdu'.le)
      _ ≤ (-deriv u t) * (Λ * (γ₁ - γ₂) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛ₂ hsq) (neg_nonneg.mpr hdu'.le)
      _ = Λ * -deriv u t * (γ₁ - γ₂) ^ 2 := by ring

/-- Uniform nonnegative upper bound on `[0, T]` for `(μ₁ ∘ u, μ₂ ∘ u)`. -/
theorem exists_nonneg_bound_on_Icc {μ₁ μ₂ u : ℝ → ℝ} {T : ℝ}
    (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂) (hu : ContinuousOn u (Icc 0 T)) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ t ∈ Icc 0 T, μ₁ (u t) ≤ Λ ∧ μ₂ (u t) ≤ Λ := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hμ₁.comp_continuousOn hu)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hμ₂.comp_continuousOn hu)
  exact ⟨max 0 (max M₁ M₂), le_max_left _ _, fun t ht ↦
    ⟨(le_abs_self _).trans ((hM₁ t ht).trans ((le_max_left M₁ M₂).trans (le_max_right _ _))),
     (le_abs_self _).trans ((hM₂ t ht).trans ((le_max_right M₁ M₂).trans (le_max_right _ _)))⟩⟩

/-- Quadratic Grönwall comparison bound for scalar functions on `[0, T]`. -/
theorem sq_le_of_ae_deriv_le {z z' a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hdz : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt z (z' s) s)
    (ha_int : IntegrableOn a (Icc 0 T)) (hb_int : IntegrableOn b (Icc 0 T))
    (ha_nn : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ a s)
    (hb_nn : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ b s)
    (hineq : ∀ᵐ s ∂volume.restrict (Icc 0 T), 2 * z s * z' s ≤ a s * z s ^ 2 + b s) :
    ∀ t ∈ Icc 0 T, z t ^ 2 ≤ (z 0 ^ 2 + ∫ s in 0..T, b s) * Real.exp (∫ s in 0..t, a s) := by
  let w : ℝ → ℝ := fun s ↦ z s ^ 2
  have hw_ac : AbsolutelyContinuousOnInterval w 0 T := by
    convert hz.mul hz using 1; ext s; exact sq (z s)
  have hw_cont : ContinuousOn w (Icc 0 T) := by simpa only [uIcc_of_le hT] using hw_ac.continuousOn
  have hderiv_w : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv w s ≤ a s * w s + b s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdz,
      (ae_restrict_iff' measurableSet_Icc).mp hineq] with s hs_dz hs_in hs
    have hdw : HasDerivAt w (2 * z s * z' s) s := by
      convert (hs_dz hs).mul (hs_dz hs) using 1
      · ext r; exact sq (z r)
      · ring
    rw [hdw.deriv]; exact hs_in hs
  have hgr : ∀ t ∈ Icc 0 T, w t ≤ (z 0 ^ 2 + ∫ s in 0..T, b s) + ∫ s in 0..t, a s * w s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hw_sub := hw_ac.mono hsub
    have haw_i : IntervalIntegrable (fun s ↦ a s * w s) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
      refine ((ha_int.mono_set (Icc_subset_Icc_right ht.2)).norm.mul_const (max M 0)).mono'
        ((ha_int.mono_set (Icc_subset_Icc_right ht.2)).aestronglyMeasurable.mul
          ((hw_cont.mono (Icc_subset_Icc_right ht.2)).aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left
        ((hM s (Icc_subset_Icc_right ht.2 hs)).trans (le_max_left M 0)) (norm_nonneg _)
    have hb_i : IntervalIntegrable b volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hb_int.mono_set (Icc_subset_Icc_right ht.2))
    have hint_le : (∫ s in 0..t, deriv w s) ≤ ∫ s in 0..t, (a s * w s + b s) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1 hw_sub.intervalIntegrable_deriv
        (haw_i.add hb_i) ?_
      exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hderiv_w
    rw [hw_sub.integral_deriv_eq_sub, intervalIntegral.integral_add haw_i hb_i] at hint_le
    have hb_mon : (∫ s in 0..t, b s) ≤ ∫ s in 0..T, b s :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hb_nn)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hb_int)
    linarith [show w 0 = z 0 ^ 2 from rfl]
  exact ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hw_cont ha_int ha_nn hgr

/-- Quadratic Grönwall comparison estimate for perturbed Duhem equations on `[0, T]`. -/
theorem sq_sub_le_of_duhem_perturbation {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : AbsolutelyContinuousOnInterval u 0 T) {Λ : ℝ} (hΛ₀ : 0 ≤ Λ)
    (hΛ : ∀ t ∈ Icc 0 T, μ₁ (u t) ≤ Λ ∧ μ₂ (u t) ≤ Λ)
    {y₁ y₂ r₁ r₂ : ℝ → ℝ} {δ₁ δ₂ E_err : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hy₁ : AbsolutelyContinuousOnInterval y₁ 0 T) (hy₂ : AbsolutelyContinuousOnInterval y₂ 0 T)
    (hd₁ : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y₁ (duhemField f₁ f₂ u t (y₁ t) + r₁ t) t)
    (hd₂ : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y₂ (duhemField f₁ f₂ u t (y₂ t) + r₂ t) t)
    (hr₁ : ∀ t ∈ Icc 0 T, |r₁ t| ≤ δ₁ * |deriv u t|)
    (hr₂ : ∀ t ∈ Icc 0 T, |r₂ t| ≤ δ₂ * |deriv u t|)
    (hE : ∀ t ∈ Icc 0 T, (δ₁ + δ₂) * |y₁ t - y₂ t| ≤ E_err) :
    ∀ t ∈ Icc 0 T, (y₁ t - y₂ t) ^ 2 ≤
      ((y₁ 0 - y₂ 0) ^ 2 + 2 * E_err * ∫ s in 0..T, |deriv u s|) *
        Real.exp (2 * Λ * ∫ s in 0..t, |deriv u s|) := by
  have hu_int : IntegrableOn (fun s ↦ |deriv u s|) (Icc 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hu.intervalIntegrable_deriv).norm
  have hE0 : 0 ≤ E_err := by
    have h0 := hE 0 (left_mem_Icc.mpr hT)
    have hnn : 0 ≤ (δ₁ + δ₂) * |y₁ 0 - y₂ 0| := by positivity
    linarith
  have hdz : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (y₁ - y₂)
        ((duhemField f₁ f₂ u s (y₁ s) - duhemField f₁ f₂ u s (y₂ s)) + (r₁ s - r₂ s)) s := by
    filter_upwards [hd₁, hd₂] with s hs₁ hs₂
    exact (hs₁.sub hs₂).congr_deriv (by ring)
  have hineq : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      2 * (y₁ - y₂) s *
        ((duhemField f₁ f₂ u s (y₁ s) - duhemField f₁ f₂ u s (y₂ s)) + (r₁ s - r₂ s)) ≤
      (2 * Λ * |deriv u s|) * (y₁ - y₂) s ^ 2 + (2 * E_err * |deriv u s|) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with s hs
    have hmain := duhemField_sub_mul_le hLip u s (y₁ s) (y₂ s) (hΛ s hs).1 (hΛ s hs).2
    have hrem : 2 * (y₁ s - y₂ s) * (r₁ s - r₂ s) ≤ 2 * E_err * |deriv u s| :=
      calc 2 * (y₁ s - y₂ s) * (r₁ s - r₂ s)
        _ ≤ |2 * (y₁ s - y₂ s) * (r₁ s - r₂ s)| := le_abs_self _
        _ = 2 * |y₁ s - y₂ s| * |r₁ s - r₂ s| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 2 * |y₁ s - y₂ s| * (|r₁ s| + |r₂ s|) := by gcongr; exact abs_sub _ _
        _ ≤ 2 * |y₁ s - y₂ s| * ((δ₁ + δ₂) * |deriv u s|) := by
            gcongr; linarith [hr₁ s hs, hr₂ s hs]
        _ = 2 * ((δ₁ + δ₂) * |y₁ s - y₂ s|) * |deriv u s| := by ring
        _ ≤ 2 * E_err * |deriv u s| := by gcongr; exact hE s hs
    have hmain2 : 2 * (y₁ s - y₂ s) *
        (duhemField f₁ f₂ u s (y₁ s) - duhemField f₁ f₂ u s (y₂ s)) ≤
        (2 * Λ * |deriv u s|) * (y₁ - y₂) s ^ 2 := by
      change 2 * (y₁ s - y₂ s) *
        (duhemField f₁ f₂ u s (y₁ s) - duhemField f₁ f₂ u s (y₂ s)) ≤
        (2 * Λ * |deriv u s|) * (y₁ s - y₂ s) ^ 2
      linarith
    change 2 * (y₁ s - y₂ s) *
      ((duhemField f₁ f₂ u s (y₁ s) - duhemField f₁ f₂ u s (y₂ s)) + (r₁ s - r₂ s)) ≤
      (2 * Λ * |deriv u s|) * (y₁ s - y₂ s) ^ 2 + (2 * E_err * |deriv u s|)
    linarith
  have hres := sq_le_of_ae_deriv_le hT (hy₁.sub hy₂) hdz
    (hu_int.const_mul (2 * Λ)) (hu_int.const_mul (2 * E_err))
    (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) hΛ₀) (abs_nonneg _))
    (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) hE0) (abs_nonneg _))
    hineq
  intro t ht
  have h := hres t ht
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  exact h

/-- **Uniqueness of Duhem hysteresis solutions** under the one-sided Lipschitz condition. -/
theorem eqOn_Ici_of_isDuhemSolution {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) {y₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsDuhemSolution f₁ f₂ u y₀ y₁) (hy₂ : IsDuhemSolution f₁ f₂ u y₀ y₂) :
    EqOn y₁ y₂ (Ici 0) := by
  intro t ht
  have hT : 0 ≤ t := mem_Ici.mp ht
  have hu_cont : ContinuousOn u (Icc 0 t) := by
    simpa only [uIcc_of_le hT] using (hu 0 t le_rfl hT).continuousOn
  obtain ⟨Λ, hΛ₀, hΛ⟩ := exists_nonneg_bound_on_Icc hμ₁ hμ₂ hu_cont
  have hsq := sq_sub_le_of_duhem_perturbation hLip hT (hu 0 t le_rfl hT) hΛ₀ hΛ
    (δ₁ := 0) (δ₂ := 0) (E_err := 0) le_rfl le_rfl
    (hy₁.locallyACOnNonneg 0 t le_rfl hT) (hy₂.locallyACOnNonneg 0 t le_rfl hT)
    (r₁ := 0) (r₂ := 0)
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      (by simpa only [Pi.zero_apply, add_zero] using hy₁.ae_hasDerivAt))
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      (by simpa only [Pi.zero_apply, add_zero] using hy₂.ae_hasDerivAt))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) t (right_mem_Icc.mpr hT)
  rw [hy₁.initial, hy₂.initial] at hsq
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, add_zero] at hsq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

end DuhemEquation

end DuhemHysteresis

