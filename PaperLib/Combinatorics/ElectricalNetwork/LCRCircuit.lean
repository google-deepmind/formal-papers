/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.LCRNetwork
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inductive LCR Circuits, Series-Parallel Duality, and Realization Theorems

Inductive two-terminal LCR circuits `LCRCircuit F` built from resistors, capacitors, inductors,
series/parallel compositions, and unbalanced Wheatstone multiplier bridges over an arbitrary field
`F`, together with component counts, frequency-domain impedance in `RatFunc F`, non-canceling
parallel admissibility (`ParallelNonzero`), series-parallel duality, finite `LCRNetwork`
realization, and concrete circuit witnesses over `ℝ`.

## Main declarations

- `ElectricalNetwork.LCRCircuit`, `LCRCircuit.count`, `LCRCircuit.impedance`,
  `LCRCircuit.ParallelNonzero`, `LCRCircuit.IsSeriesParallel`, `LCRCircuit.IsInvertible`,
  `LCRCircuit.impedance_ne_zero`, `LCRCircuit.IsInvertible.parallelNonzero`: inductive LCR
  circuits, component counts, impedances, parallel admissibility, and invertibility.
- `ElectricalNetwork.LCRCircuit.neg`, `LCRCircuit.neg_count`, `LCRCircuit.neg_impedance`,
  `LCRCircuit.neg_parallelNonzero`, `LCRCircuit.scale`, `LCRCircuit.scale_count`,
  `LCRCircuit.scale_impedance`, `LCRCircuit.scale_parallelNonzero`, `LCRCircuit.dual`,
  `LCRCircuit.dual_count`, `LCRCircuit.dual_isSeriesParallel`, `LCRCircuit.dual_isInvertible`,
  `LCRCircuit.dual_impedance_eq`, `LCRCircuit.dual_impedance`: negation, scaling, and
  impedance-to-admittance duality for invertible series-parallel circuits.
- `ElectricalNetwork.LCRCircuit.exists_fin_lcrNetwork_of_isSeriesParallel`,
  `ElectricalNetwork.LCRCircuit.exists_fin_lcrNetwork`: realization of every parallel-admissible
  `LCRCircuit` by a concrete finite `LCRNetwork (Fin nV) (Fin c.count) F`.
- `ElectricalNetwork.lcr_parallelRC_hasImpedance`,
  `ElectricalNetwork.lcr_wheatstone_sq_hasImpedance`: concrete witnesses over `ℝ`.

## References

* Andrew Mackay, *Representation of arbitrary rational functions and polynomials by non-Foster
  resistor-capacitor-inductor networks*, arXiv:2609.06047 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace ElectricalNetwork

universe u

section LCRCircuits

/-- Inductive syntax of two-terminal LCR circuits built from single elements, series/parallel
connections, and unbalanced Wheatstone bridges with reference resistor `r₀ ≠ 0`. -/
inductive LCRCircuit (F : Type u) [Zero F] where
  /-- Single LCR element. -/
  | elem (e : LCRElement F)
  /-- Series combination of two subcircuits. -/
  | series (c₁ c₂ : LCRCircuit F)
  /-- Parallel combination of two subcircuits. -/
  | parallel (c₁ c₂ : LCRCircuit F)
  /-- Special Wheatstone bridge with reference resistor `r₀ ≠ 0`, bridge subcircuit `cb`, and
  cross-arm load subcircuit `cL`, realizing `(Z(cb) / r₀) ^ 2 * Z(cL)`. -/
  | wheatstone (r₀ : F) (hr₀ : r₀ ≠ 0) (cb cL : LCRCircuit F)

namespace LCRCircuit

/-- Total number of LCR component edges in a circuit. -/
def count {F : Type u} [Zero F] : LCRCircuit F → ℕ
  | .elem _ => 1
  | .series c₁ c₂ => c₁.count + c₂.count
  | .parallel c₁ c₂ => c₁.count + c₂.count
  | .wheatstone _ _ cb cL => 4 + 4 * cb.count + cL.count

@[simp, grind =] theorem count_elem {F : Type u} [Zero F] (e : LCRElement F) :
    (LCRCircuit.elem e).count = 1 := by rfl

@[simp, grind =] theorem count_series {F : Type u} [Zero F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.series c₁ c₂).count = c₁.count + c₂.count := by rfl

@[simp, grind =] theorem count_parallel {F : Type u} [Zero F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.parallel c₁ c₂).count = c₁.count + c₂.count := by rfl

@[simp, grind =] theorem count_wheatstone {F : Type u} [Zero F] (r₀ : F) (hr₀ : r₀ ≠ 0)
    (cb cL : LCRCircuit F) :
    (LCRCircuit.wheatstone r₀ hr₀ cb cL).count = 4 + 4 * cb.count + cL.count := by rfl

/-- Symbolic two-terminal impedance in `RatFunc F` assigned to an `LCRCircuit`. -/
noncomputable def impedance {F : Type u} [Field F] : LCRCircuit F → RatFunc F
  | .elem e => e.impedance
  | .series c₁ c₂ => c₁.impedance + c₂.impedance
  | .parallel c₁ c₂ => (c₁.impedance * c₂.impedance) / (c₁.impedance + c₂.impedance)
  | .wheatstone r₀ _ cb cL => (cb.impedance / RatFunc.C r₀) ^ 2 * cL.impedance

@[simp, grind =] theorem impedance_elem {F : Type u} [Field F] (e : LCRElement F) :
    (LCRCircuit.elem e).impedance = e.impedance := by rfl

@[simp, grind =] theorem impedance_series {F : Type u} [Field F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.series c₁ c₂).impedance = c₁.impedance + c₂.impedance := by rfl

@[simp, grind =] theorem impedance_parallel {F : Type u} [Field F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.parallel c₁ c₂).impedance =
      (c₁.impedance * c₂.impedance) / (c₁.impedance + c₂.impedance) := by rfl

@[simp, grind =] theorem impedance_wheatstone {F : Type u} [Field F] (r₀ : F) (hr₀ : r₀ ≠ 0)
    (cb cL : LCRCircuit F) : (LCRCircuit.wheatstone r₀ hr₀ cb cL).impedance =
      (cb.impedance / RatFunc.C r₀) ^ 2 * cL.impedance := by rfl

/-- Predicate requiring `c₁.impedance + c₂.impedance ≠ 0` at every parallel composition node. -/
def ParallelNonzero {F : Type u} [Field F] : LCRCircuit F → Prop
  | .elem _ => True
  | .series c₁ c₂ => c₁.ParallelNonzero ∧ c₂.ParallelNonzero
  | .parallel c₁ c₂ => c₁.ParallelNonzero ∧ c₂.ParallelNonzero ∧ c₁.impedance + c₂.impedance ≠ 0
  | .wheatstone _ _ cb cL => cb.ParallelNonzero ∧ cL.ParallelNonzero

@[simp, grind =] theorem parallelNonzero_elem {F : Type u} [Field F] (e : LCRElement F) :
    (LCRCircuit.elem e).ParallelNonzero ↔ True := by rfl

@[simp, grind =] theorem parallelNonzero_series {F : Type u} [Field F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.series c₁ c₂).ParallelNonzero ↔ c₁.ParallelNonzero ∧ c₂.ParallelNonzero := by rfl

@[simp, grind =] theorem parallelNonzero_parallel {F : Type u} [Field F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.parallel c₁ c₂).ParallelNonzero ↔
      c₁.ParallelNonzero ∧ c₂.ParallelNonzero ∧ c₁.impedance + c₂.impedance ≠ 0 := by rfl

@[simp, grind =] theorem parallelNonzero_wheatstone {F : Type u} [Field F] (r₀ : F) (hr₀ : r₀ ≠ 0)
    (cb cL : LCRCircuit F) :
    (LCRCircuit.wheatstone r₀ hr₀ cb cL).ParallelNonzero ↔
      cb.ParallelNonzero ∧ cL.ParallelNonzero := by rfl

/-- Predicate selecting purely series-parallel LCR circuits (with no Wheatstone nodes). -/
def IsSeriesParallel {F : Type u} [Zero F] : LCRCircuit F → Prop
  | .elem _ => True
  | .series c₁ c₂ => c₁.IsSeriesParallel ∧ c₂.IsSeriesParallel
  | .parallel c₁ c₂ => c₁.IsSeriesParallel ∧ c₂.IsSeriesParallel
  | .wheatstone _ _ _ _ => False

@[simp, grind =] theorem isSeriesParallel_elem {F : Type u} [Zero F] (e : LCRElement F) :
    (LCRCircuit.elem e).IsSeriesParallel ↔ True := by rfl

@[simp, grind =] theorem isSeriesParallel_series {F : Type u} [Zero F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.series c₁ c₂).IsSeriesParallel ↔ c₁.IsSeriesParallel ∧ c₂.IsSeriesParallel := by
  rfl

@[simp, grind =] theorem isSeriesParallel_parallel {F : Type u} [Zero F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.parallel c₁ c₂).IsSeriesParallel ↔
      c₁.IsSeriesParallel ∧ c₂.IsSeriesParallel := by rfl

@[simp, grind =] theorem isSeriesParallel_wheatstone {F : Type u} [Zero F] (r₀ : F) (hr₀ : r₀ ≠ 0)
    (cb cL : LCRCircuit F) :
    (LCRCircuit.wheatstone r₀ hr₀ cb cL).IsSeriesParallel ↔ False := by rfl

/-- Predicate asserting that every component and every subcircuit impedance in `c` is nonzero. -/
def IsInvertible {F : Type u} [Field F] : LCRCircuit F → Prop
  | .elem e => e.IsInvertible
  | .series c₁ c₂ => c₁.IsInvertible ∧ c₂.IsInvertible ∧ c₁.impedance + c₂.impedance ≠ 0
  | .parallel c₁ c₂ => c₁.IsInvertible ∧ c₂.IsInvertible ∧ c₁.impedance + c₂.impedance ≠ 0
  | .wheatstone _ _ cb cL => cb.IsInvertible ∧ cL.IsInvertible

@[simp, grind =] theorem isInvertible_elem {F : Type u} [Field F] (e : LCRElement F) :
    (LCRCircuit.elem e).IsInvertible ↔ e.IsInvertible := by rfl

@[simp, grind =] theorem isInvertible_series {F : Type u} [Field F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.series c₁ c₂).IsInvertible ↔
      c₁.IsInvertible ∧ c₂.IsInvertible ∧ c₁.impedance + c₂.impedance ≠ 0 := by rfl

@[simp, grind =] theorem isInvertible_parallel {F : Type u} [Field F] (c₁ c₂ : LCRCircuit F) :
    (LCRCircuit.parallel c₁ c₂).IsInvertible ↔
      c₁.IsInvertible ∧ c₂.IsInvertible ∧ c₁.impedance + c₂.impedance ≠ 0 := by rfl

@[simp, grind =] theorem isInvertible_wheatstone {F : Type u} [Field F] (r₀ : F) (hr₀ : r₀ ≠ 0)
    (cb cL : LCRCircuit F) :
    (LCRCircuit.wheatstone r₀ hr₀ cb cL).IsInvertible ↔ cb.IsInvertible ∧ cL.IsInvertible := by rfl

/-- An invertible LCR circuit has nonzero impedance. -/
theorem impedance_ne_zero {F : Type u} [Field F] {c : LCRCircuit F} (h : c.IsInvertible) :
    c.impedance ≠ 0 := by
  induction c with
  | elem e => exact e.impedance_ne_zero h
  | series c₁ c₂ _ _ => exact h.2.2
  | parallel c₁ c₂ ih₁ ih₂ =>
    exact div_ne_zero (mul_ne_zero (ih₁ h.1) (ih₂ h.2.1)) h.2.2
  | wheatstone r₀ hr₀ cb cL ihb ihL =>
    have hr₀C : RatFunc.C r₀ ≠ 0 := by
      rw [← map_zero RatFunc.C]; exact RatFunc.C_injective.ne hr₀
    exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero (ihb h.1) hr₀C)) (ihL h.2)

/-- Every invertible LCR circuit satisfies `ParallelNonzero`. -/
theorem IsInvertible.parallelNonzero {F : Type u} [Field F] {c : LCRCircuit F}
    (h : c.IsInvertible) : c.ParallelNonzero := by
  induction c with
  | elem _ => trivial
  | series _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2.1⟩
  | parallel _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2.1, h.2.2⟩
  | wheatstone _ _ _ _ ihb ihL => exact ⟨ihb h.1, ihL h.2⟩

/-- Negate every LCR element in a circuit. -/
def neg {F : Type u} [SubtractionMonoid F] : LCRCircuit F → LCRCircuit F
  | .elem e => .elem e.neg
  | .series c₁ c₂ => .series c₁.neg c₂.neg
  | .parallel c₁ c₂ => .parallel c₁.neg c₂.neg
  | .wheatstone r₀ hr₀ cb cL => .wheatstone r₀ hr₀ cb.neg cL.neg

@[simp, grind =] theorem neg_count {F : Type u} [SubtractionMonoid F] (c : LCRCircuit F) :
    c.neg.count = c.count := by
  induction c <;> simp [neg, *]

@[simp, grind =] theorem neg_impedance {F : Type u} [Field F] (c : LCRCircuit F) :
    c.neg.impedance = -c.impedance := by
  induction c with
  | elem e => simp [neg]
  | series c₁ c₂ ih₁ ih₂ => simp [neg, ih₁, ih₂]; ring
  | parallel c₁ c₂ ih₁ ih₂ =>
    simp only [neg, impedance_parallel, ih₁, ih₂]; by_cases h : c₁.impedance + c₂.impedance = 0
    · have h' : -c₁.impedance + -c₂.impedance = 0 := by linear_combination -h
      simp [h, h']
    · have h' : -c₁.impedance + -c₂.impedance ≠ 0 := fun e ↦ h (by linear_combination -e)
      field_simp [h, h']; ring
  | wheatstone r₀ hr₀ cb cL ihb ihL => simp only [neg, impedance_wheatstone, ihb, ihL]; ring

/-- Negating a circuit preserves `ParallelNonzero`. -/
theorem neg_parallelNonzero {F : Type u} [Field F] {c : LCRCircuit F} (hc : c.ParallelNonzero) :
    c.neg.ParallelNonzero := by
  induction c with
  | elem _ => trivial
  | series _ _ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | parallel c₁ c₂ ih₁ ih₂ =>
    refine ⟨ih₁ hc.1, ih₂ hc.2.1, ?_⟩
    rw [neg_impedance, neg_impedance]; exact fun h ↦ hc.2.2 (by linear_combination -h)
  | wheatstone _ _ _ _ ihb ihL => exact ⟨ihb hc.1, ihL hc.2⟩

/-- Scale every LCR element in a circuit by `a ≠ 0` (leaving Wheatstone bridge arms unchanged and
scaling only the load arm `cL`). -/
def scale {F : Type u} [Field F] {a : F} (ha : a ≠ 0) : LCRCircuit F → LCRCircuit F
  | .elem e => .elem (e.scale ha)
  | .series c₁ c₂ => .series (c₁.scale ha) (c₂.scale ha)
  | .parallel c₁ c₂ => .parallel (c₁.scale ha) (c₂.scale ha)
  | .wheatstone r₀ hr₀ cb cL => .wheatstone r₀ hr₀ cb (cL.scale ha)

@[simp, grind =] theorem scale_count {F : Type u} [Field F] {a : F} (ha : a ≠ 0)
    (c : LCRCircuit F) : (c.scale ha).count = c.count := by
  induction c <;> simp [scale, *]

@[simp, grind =] theorem scale_impedance {F : Type u} [Field F] {a : F} (ha : a ≠ 0)
    (c : LCRCircuit F) : (c.scale ha).impedance = RatFunc.C a * c.impedance := by
  have haC : RatFunc.C a ≠ 0 := by
    rw [← map_zero RatFunc.C]; exact RatFunc.C_injective.ne ha
  induction c with
  | elem e => simp [scale]
  | series c₁ c₂ ih₁ ih₂ => simp only [scale, impedance_series, ih₁, ih₂]; ring
  | parallel c₁ c₂ ih₁ ih₂ =>
    simp only [scale, impedance_parallel, ih₁, ih₂]
    by_cases h : c₁.impedance + c₂.impedance = 0
    · have h' : RatFunc.C a * c₁.impedance + RatFunc.C a * c₂.impedance = 0 := by
        linear_combination RatFunc.C a * h
      simp [h, h']
    · have h' : RatFunc.C a * c₁.impedance + RatFunc.C a * c₂.impedance ≠ 0 :=
        fun e ↦ h ((mul_eq_zero.mp (by linear_combination e)).resolve_left haC)
      field_simp [haC, h, h']
  | wheatstone r₀ hr₀ cb cL _ ihL =>
    simp only [scale, impedance_wheatstone, ihL]; ring

/-- Scaling a circuit preserves `ParallelNonzero`. -/
theorem scale_parallelNonzero {F : Type u} [Field F] {a : F} (ha : a ≠ 0) {c : LCRCircuit F}
    (hc : c.ParallelNonzero) : (c.scale ha).ParallelNonzero := by
  have haC : RatFunc.C a ≠ 0 := by
    rw [← map_zero RatFunc.C]; exact RatFunc.C_injective.ne ha
  induction c with
  | elem _ => trivial
  | series _ _ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | parallel c₁ c₂ ih₁ ih₂ =>
    refine ⟨ih₁ hc.1, ih₂ hc.2.1, ?_⟩
    rw [scale_impedance, scale_impedance]
    exact fun h ↦ hc.2.2 ((mul_eq_zero.mp (by linear_combination h)).resolve_left haC)
  | wheatstone _ _ _ _ _ ihL => exact ⟨hc.1, ihL hc.2⟩

/-- Impedance-to-admittance dual of an invertible series-parallel LCR circuit, exchanging series
with parallel and elements with their duals. -/
def dual {F : Type u} [Field F] : (c : LCRCircuit F) → c.IsSeriesParallel → c.IsInvertible →
    LCRCircuit F
  | .elem e, _, h => .elem (e.dual h)
  | .series c₁ c₂, hsp, hinv => .parallel (c₁.dual hsp.1 hinv.1) (c₂.dual hsp.2 hinv.2.1)
  | .parallel c₁ c₂, hsp, hinv => .series (c₁.dual hsp.1 hinv.1) (c₂.dual hsp.2 hinv.2.1)
  | .wheatstone _ _ _ _, hsp, _ => False.elim hsp

/-- Dualizing preserves component count. -/
@[simp, grind =] theorem dual_count {F : Type u} [Field F] (c : LCRCircuit F)
    (hsp : c.IsSeriesParallel) (hinv : c.IsInvertible) : (c.dual hsp hinv).count = c.count := by
  induction c with
  | elem _ => rfl
  | series c₁ c₂ ih₁ ih₂ => simp [dual, ih₁ hsp.1 hinv.1, ih₂ hsp.2 hinv.2.1]
  | parallel c₁ c₂ ih₁ ih₂ => simp [dual, ih₁ hsp.1 hinv.1, ih₂ hsp.2 hinv.2.1]
  | wheatstone _ _ _ _ => exact False.elim hsp

/-- Dualizing preserves `IsSeriesParallel`. -/
@[simp] theorem dual_isSeriesParallel {F : Type u} [Field F] (c : LCRCircuit F)
    (hsp : c.IsSeriesParallel) (hinv : c.IsInvertible) :
    (c.dual hsp hinv).IsSeriesParallel := by
  induction c with
  | elem _ => trivial
  | series _ _ ih₁ ih₂ => exact ⟨ih₁ hsp.1 hinv.1, ih₂ hsp.2 hinv.2.1⟩
  | parallel _ _ ih₁ ih₂ => exact ⟨ih₁ hsp.1 hinv.1, ih₂ hsp.2 hinv.2.1⟩
  | wheatstone _ _ _ _ => exact False.elim hsp

/-- Dualizing inverts the impedance to `(c.impedance)⁻¹`. -/
@[simp, grind =] theorem dual_impedance_eq {F : Type u} [Field F] (c : LCRCircuit F)
    (hsp : c.IsSeriesParallel) (hinv : c.IsInvertible) :
    (c.dual hsp hinv).impedance = (c.impedance)⁻¹ := by
  induction c with
  | elem e =>
    change e.IsInvertible at hinv
    exact e.dual_impedance hinv
  | series c₁ c₂ ih₁ ih₂ =>
    have e₁ := ih₁ hsp.1 hinv.1
    have e₂ := ih₂ hsp.2 hinv.2.1
    have h₁ : c₁.impedance ≠ 0 := c₁.impedance_ne_zero hinv.1
    have h₂ : c₂.impedance ≠ 0 := c₂.impedance_ne_zero hinv.2.1
    simp only [dual, impedance_parallel, e₁, e₂, impedance_series]
    field_simp [h₁, h₂, hinv.2.2]
    rw [add_comm c₂.impedance c₁.impedance, div_self hinv.2.2]
  | parallel c₁ c₂ ih₁ ih₂ =>
    have e₁ := ih₁ hsp.1 hinv.1
    have e₂ := ih₂ hsp.2 hinv.2.1
    have h₁ : c₁.impedance ≠ 0 := c₁.impedance_ne_zero hinv.1
    have h₂ : c₂.impedance ≠ 0 := c₂.impedance_ne_zero hinv.2.1
    simp only [dual, impedance_series, e₁, e₂, impedance_parallel]
    field_simp [h₁, h₂, hinv.2.2]
    ring
  | wheatstone _ _ _ _ => exact False.elim hsp

/-- Dualizing preserves `IsInvertible`. -/
@[simp] theorem dual_isInvertible {F : Type u} [Field F] (c : LCRCircuit F)
    (hsp : c.IsSeriesParallel) (hinv : c.IsInvertible) :
    (c.dual hsp hinv).IsInvertible := by
  induction c with
  | elem e =>
    change e.IsInvertible at hinv
    dsimp only [dual]
    rw [isInvertible_elem]
    cases e with
    | resistor r =>
      rw [LCRElement.dual_resistor, LCRElement.isInvertible_resistor_iff]
      exact inv_ne_zero ((LCRElement.isInvertible_resistor_iff r).mp hinv)
    | capacitor _ hc =>
      rw [LCRElement.dual_capacitor, LCRElement.isInvertible_inductor_iff]
      exact hc
    | inductor _ =>
      rw [LCRElement.dual_inductor, LCRElement.isInvertible_capacitor_iff]
      trivial
  | series c₁ c₂ ih₁ ih₂ =>
    refine ⟨ih₁ hsp.1 hinv.1, ih₂ hsp.2 hinv.2.1, ?_⟩
    rw [dual_impedance_eq, dual_impedance_eq]
    have h₁ : c₁.impedance ≠ 0 := c₁.impedance_ne_zero hinv.1
    have h₂ : c₂.impedance ≠ 0 := c₂.impedance_ne_zero hinv.2.1
    intro h
    have hz : c₁.impedance + c₂.impedance = 0 := by
      calc c₁.impedance + c₂.impedance =
          (c₁.impedance * c₂.impedance) * ((c₁.impedance)⁻¹ + (c₂.impedance)⁻¹) := by
            field_simp [h₁, h₂]; ring
        _ = 0 := by rw [h, mul_zero]
    exact hinv.2.2 hz
  | parallel c₁ c₂ ih₁ ih₂ =>
    refine ⟨ih₁ hsp.1 hinv.1, ih₂ hsp.2 hinv.2.1, ?_⟩
    rw [dual_impedance_eq, dual_impedance_eq]
    have h₁ : c₁.impedance ≠ 0 := c₁.impedance_ne_zero hinv.1
    have h₂ : c₂.impedance ≠ 0 := c₂.impedance_ne_zero hinv.2.1
    intro h
    have hz : c₁.impedance + c₂.impedance = 0 := by
      calc c₁.impedance + c₂.impedance =
          (c₁.impedance * c₂.impedance) * ((c₁.impedance)⁻¹ + (c₂.impedance)⁻¹) := by
            field_simp [h₁, h₂]; ring
        _ = 0 := by rw [h, mul_zero]
    exact hinv.2.2 hz
  | wheatstone _ _ _ _ => exact False.elim hsp

/-- Dualizing preserves `IsSeriesParallel`, `IsInvertible`, and inverts the impedance to
`(c.impedance)⁻¹`. -/
theorem dual_impedance {F : Type u} [Field F] (c : LCRCircuit F) (hsp : c.IsSeriesParallel)
    (hinv : c.IsInvertible) :
    (c.dual hsp hinv).impedance = (c.impedance)⁻¹ ∧
      (c.dual hsp hinv).IsSeriesParallel ∧ (c.dual hsp hinv).IsInvertible :=
  ⟨c.dual_impedance_eq hsp hinv, c.dual_isSeriesParallel hsp hinv, c.dual_isInvertible hsp hinv⟩

private lemma exists_fin_lcrNetwork_aux {F : Type u} [Field F]
    (c : LCRCircuit F) (hc : c.ParallelNonzero) (hW : c.IsSeriesParallel ∨ (2 : F) ≠ 0) :
    ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) F),
      N.HasImpedance c.impedance := by
  classical
  induction c with
  | elem e =>
    let eV : Bool ≃ Fin 2 :=
      { toFun := fun b ↦ if b then 1 else 0
        invFun := fun i ↦ i == 1
        left_inv := fun b ↦ by cases b <;> decide
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let eE₀ : Unit ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun i ↦ by fin_cases i; rfl }
    let eE := eE₀.trans (finCongr (count_elem e).symm)
    refine ⟨2, (LCRNetwork.singleEdge e).reindex eV eE, ?_⟩
    rw [LCRNetwork.reindex_hasImpedance_iff]
    exact LCRNetwork.hasImpedance_singleEdge e
  | series c₁ c₂ ih₁ ih₂ =>
    have hw₁ : c₁.IsSeriesParallel ∨ (2 : F) ≠ 0 := hW.elim (fun h ↦ .inl h.1) .inr
    have hw₂ : c₂.IsSeriesParallel ∨ (2 : F) ≠ 0 := hW.elim (fun h ↦ .inl h.2) .inr
    obtain ⟨n₁, N₁, hN₁⟩ := ih₁ hc.1 hw₁
    obtain ⟨n₂, N₂, hN₂⟩ := ih₂ hc.2 hw₂
    let N := N₁.series N₂
    have : Fintype (Fin n₁ ⊕ {v : Fin n₂ // v ≠ N₂.source}) := Fintype.ofFinite _
    let eV := Fintype.equivFin (Fin n₁ ⊕ {v : Fin n₂ // v ≠ N₂.source})
    let eE := finSumFinEquiv.trans (finCongr (count_series c₁ c₂).symm)
    refine ⟨_, N.reindex eV eE, ?_⟩
    rw [LCRNetwork.reindex_hasImpedance_iff]
    exact hN₁.series hN₂
  | parallel c₁ c₂ ih₁ ih₂ =>
    have hw₁ : c₁.IsSeriesParallel ∨ (2 : F) ≠ 0 := hW.elim (fun h ↦ .inl h.1) .inr
    have hw₂ : c₂.IsSeriesParallel ∨ (2 : F) ≠ 0 := hW.elim (fun h ↦ .inl h.2) .inr
    obtain ⟨n₁, N₁, hN₁⟩ := ih₁ hc.1 hw₁
    obtain ⟨n₂, N₂, hN₂⟩ := ih₂ hc.2.1 hw₂
    let N := N₁.parallel N₂
    have : Fintype (Fin n₁ ⊕ {v : Fin n₂ // v ≠ N₂.source ∧ v ≠ N₂.sink}) := Fintype.ofFinite _
    let eV := Fintype.equivFin (Fin n₁ ⊕ {v : Fin n₂ // v ≠ N₂.source ∧ v ≠ N₂.sink})
    let eE := finSumFinEquiv.trans (finCongr (count_parallel c₁ c₂).symm)
    refine ⟨_, N.reindex eV eE, ?_⟩
    rw [LCRNetwork.reindex_hasImpedance_iff]
    exact hN₁.parallel hN₂ hc.2.2
  | wheatstone r₀ hr₀ cb cL ihb ihL =>
    rcases hW with hsp | h2
    · exact False.elim hsp
    · obtain ⟨nb, Nb, hNb⟩ := ihb hc.1 (.inr h2)
      obtain ⟨nL, NL, hNL⟩ := ihL hc.2 (.inr h2)
      let N := LCRNetwork.specialWheatstone r₀ Nb NL
      have : Fintype (Fin 4 ⊕ ImpedanceNetwork.WheatstoneInt
          ((LCRNetwork.singleEdge (.resistor r₀)).series Nb).toImpedanceNetwork
          ((LCRNetwork.singleEdge (.resistor r₀)).series Nb.negImp).toImpedanceNetwork
          ((LCRNetwork.singleEdge (.resistor (-r₀))).series Nb).toImpedanceNetwork
          ((LCRNetwork.singleEdge (.resistor (-r₀))).series Nb.negImp).toImpedanceNetwork
          NL.toImpedanceNetwork) := Fintype.ofFinite _
      let eV := Fintype.equivFin (Fin 4 ⊕ ImpedanceNetwork.WheatstoneInt
        ((LCRNetwork.singleEdge (.resistor r₀)).series Nb).toImpedanceNetwork
        ((LCRNetwork.singleEdge (.resistor r₀)).series Nb.negImp).toImpedanceNetwork
        ((LCRNetwork.singleEdge (.resistor (-r₀))).series Nb).toImpedanceNetwork
        ((LCRNetwork.singleEdge (.resistor (-r₀))).series Nb.negImp).toImpedanceNetwork
        NL.toImpedanceNetwork)
      have hcard : Fintype.card ((Unit ⊕ Fin cb.count) ⊕ (Unit ⊕ Fin cb.count) ⊕
          (Unit ⊕ Fin cb.count) ⊕ (Unit ⊕ Fin cb.count) ⊕ Fin cL.count) =
          (LCRCircuit.wheatstone r₀ hr₀ cb cL).count := by
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, count_wheatstone]
        ring
      let eE := (Fintype.equivFin ((Unit ⊕ Fin cb.count) ⊕ (Unit ⊕ Fin cb.count) ⊕
        (Unit ⊕ Fin cb.count) ⊕ (Unit ⊕ Fin cb.count) ⊕ Fin cL.count)).trans (finCongr hcard)
      refine ⟨_, N.reindex eV eE, ?_⟩
      rw [LCRNetwork.reindex_hasImpedance_iff]
      exact LCRNetwork.HasImpedance.specialWheatstone hr₀ h2 hNb hNL

/-- Every parallel-admissible series-parallel `LCRCircuit` over any field `F` is realized by a
concrete finite `LCRNetwork` on `Fin nV` vertices and `Fin c.count` edges. -/
theorem exists_fin_lcrNetwork_of_isSeriesParallel {F : Type u} [Field F]
    {c : LCRCircuit F} (hc : c.ParallelNonzero) (hsp : c.IsSeriesParallel) :
    ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) F),
      N.HasImpedance c.impedance :=
  exists_fin_lcrNetwork_aux c hc (.inl hsp)

/-- Over any field `F` with `(2 : F) ≠ 0`, every parallel-admissible `LCRCircuit` (including
iterated Wheatstone bridges) is realized by a concrete finite `LCRNetwork` on `Fin nV` vertices and
`Fin c.count` edges. -/
theorem exists_fin_lcrNetwork {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    {c : LCRCircuit F} (hc : c.ParallelNonzero) :
    ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) F),
      N.HasImpedance c.impedance :=
  exists_fin_lcrNetwork_aux c hc (.inr h2)

end LCRCircuit

end LCRCircuits

section Witnesses

/-- Concrete 2-component non-Foster parallel RC circuit realizing `1 / (X + 1)` over `ℝ`. -/
theorem lcr_parallelRC_hasImpedance :
    let c : LCRCircuit ℝ :=
      .parallel (.elem (.capacitor 1 one_ne_zero)) (.elem (.resistor 1))
    c.count = 2 ∧ c.IsSeriesParallel ∧ c.IsInvertible ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin 2) ℝ),
        N.HasImpedance (1 / (RatFunc.X + 1)) := by
  let c : LCRCircuit ℝ :=
    .parallel (.elem (.capacitor 1 one_ne_zero)) (.elem (.resistor 1))
  have hsum : (RatFunc.X * RatFunc.C (1 : ℝ))⁻¹ + RatFunc.C (1 : ℝ) ≠ 0 := by
    intro h
    have hmul : (1 + RatFunc.X : RatFunc ℝ) = 0 := by
      have := congrArg (· * RatFunc.X) h
      simp only [map_one, mul_one, add_mul, inv_mul_cancel₀ (RatFunc.X_ne_zero (K := ℝ)),
        one_mul, zero_mul] at this
      exact this
    have hpoly := congrArg RatFunc.num hmul
    have hX1 : (1 + RatFunc.X : RatFunc ℝ) =
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (1 + Polynomial.X) := by
      simp
    rw [hX1, RatFunc.num_algebraMap, RatFunc.num_zero] at hpoly
    have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hpoly
    simp [Polynomial.coeff_one] at hc1
  have hinv : c.IsInvertible := by
    refine ⟨(LCRElement.isInvertible_capacitor_iff 1 one_ne_zero).mpr trivial,
      (LCRElement.isInvertible_resistor_iff 1).mpr one_ne_zero, ?_⟩
    simpa [LCRCircuit.impedance_elem] using hsum
  have himp : c.impedance = 1 / (RatFunc.X + 1) := by
    simp only [c, LCRCircuit.impedance_parallel, LCRCircuit.impedance_elem,
      LCRElement.impedance_capacitor, LCRElement.impedance_resistor, map_one, mul_one]
    field_simp [RatFunc.X_ne_zero, hsum]; rw [add_comm]
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork_of_isSeriesParallel hinv.parallelNonzero
    ⟨trivial, trivial⟩
  exact ⟨rfl, ⟨trivial, trivial⟩, hinv, nV, N, himp ▸ hN⟩

/-- Concrete 9-component unbalanced Wheatstone bridge witness realizing `X ^ 2` (superinductance)
over `ℝ`. -/
theorem lcr_wheatstone_sq_hasImpedance :
    let c : LCRCircuit ℝ :=
      .wheatstone 1 one_ne_zero (.elem (.inductor 1)) (.elem (.resistor 1))
    c.count = 9 ∧ c.ParallelNonzero ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin 9) ℝ),
        N.HasImpedance (RatFunc.X ^ 2) := by
  let c : LCRCircuit ℝ :=
    .wheatstone 1 one_ne_zero (.elem (.inductor 1)) (.elem (.resistor 1))
  have hc : c.ParallelNonzero := ⟨trivial, trivial⟩
  have himp : c.impedance = RatFunc.X ^ 2 := by
    simp [c]
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hc
  exact ⟨rfl, hc, nV, N, himp ▸ hN⟩

end Witnesses

end ElectricalNetwork
