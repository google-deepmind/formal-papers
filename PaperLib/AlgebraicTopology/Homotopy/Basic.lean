module

public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Order.ProjIcc

/-!
# Unit-Interval Half-Rescaling Maps

Canonical continuous half-rescaling endomorphisms `unitInterval.firstHalf` and
`unitInterval.secondHalf` of the unit interval `I = Set.Icc (0 : ℝ) 1`, defined by clamping
`t ↦ 2 * t` and `t ↦ 2 * t - 1` via `Set.projIcc 0 1 zero_le_one`. Together they provide the
shared reparametrization API used across reduced suspension comultiplications, cofiber-sequence
homotopies, and cubical concatenations.

## Main declarations

* `unitInterval.firstHalf`, `unitInterval.firstHalf_def`, `unitInterval.coe_firstHalf`,
  `unitInterval.continuous_firstHalf`, `unitInterval.firstHalf_zero`, `unitInterval.firstHalf_one`,
  `unitInterval.firstHalf_of_ge_half`, `unitInterval.coe_firstHalf_of_le_half`: first-half
  rescaling `t ↦ min 1 (2 * t)` on `I`, its endpoint values, and its half-interval formulas.
* `unitInterval.secondHalf`, `unitInterval.secondHalf_def`, `unitInterval.coe_secondHalf`,
  `unitInterval.continuous_secondHalf`, `unitInterval.secondHalf_zero`,
  `unitInterval.secondHalf_one`, `unitInterval.secondHalf_of_le_half`,
  `unitInterval.coe_secondHalf_of_ge_half`: second-half rescaling `t ↦ max 0 (2 * t - 1)` on `I`,
  its endpoint values, and its half-interval formulas.
* `unitInterval.firstHalf_symm`, `unitInterval.secondHalf_symm`,
  `unitInterval.firstHalf_ne_secondHalf`: reflection symmetry under `unitInterval.symm` (`σ`) and
  separation on `I`.
-/

public section

noncomputable section

open scoped unitInterval

namespace unitInterval

/-- The continuous first-half rescaling map `I → I`, sending `t ↦ min 1 (2 * t)` by clamping
`2 * t` to `[0, 1]` via `Set.projIcc 0 1 zero_le_one`. -/
def firstHalf : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩

/-- Definitional formula for `unitInterval.firstHalf` in terms of `Set.projIcc`. -/
theorem firstHalf_def (t : I) :
    firstHalf t = Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) := by
  rfl

/-- Real coercion formula `(firstHalf t : ℝ) = min 1 (2 * t)` on `I`. -/
@[grind =]
theorem coe_firstHalf (t : I) : (firstHalf t : ℝ) = min 1 (2 * (t : ℝ)) := by
  rw [firstHalf_def, Set.coe_projIcc,
    max_eq_right (le_min zero_le_one (by linarith [t.property.1]))]

/-- Continuity of `unitInterval.firstHalf`. -/
@[fun_prop]
theorem continuous_firstHalf : Continuous firstHalf :=
  firstHalf.continuous

/-- `unitInterval.firstHalf` fixes the left endpoint `0`. -/
@[simp, grind =]
theorem firstHalf_zero : firstHalf 0 = 0 :=
  Subtype.ext (by simp [coe_firstHalf])

/-- `unitInterval.firstHalf` fixes the right endpoint `1`. -/
@[simp, grind =]
theorem firstHalf_one : firstHalf 1 = 1 :=
  Subtype.ext (by norm_num [coe_firstHalf])

/-- `unitInterval.firstHalf` is constantly `1` on the second half `[1 / 2, 1]`. -/
theorem firstHalf_of_ge_half {t : I} (h : 1 / 2 ≤ (t : ℝ)) : firstHalf t = 1 := by
  rw [firstHalf_def, projIcc_eq_one]
  linarith

/-- On the first half `[0, 1 / 2]`, `unitInterval.firstHalf` doubles the real coordinate. -/
theorem coe_firstHalf_of_le_half {t : I} (h : (t : ℝ) ≤ 1 / 2) :
    (firstHalf t : ℝ) = 2 * (t : ℝ) := by
  rw [coe_firstHalf, min_eq_right (by linarith)]

/-- The continuous second-half rescaling map `I → I`, sending `t ↦ max 0 (2 * t - 1)` by
clamping `2 * t - 1` to `[0, 1]` via `Set.projIcc 0 1 zero_le_one`. -/
def secondHalf : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), by fun_prop⟩

/-- Definitional formula for `unitInterval.secondHalf` in terms of `Set.projIcc`. -/
theorem secondHalf_def (t : I) :
    secondHalf t = Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) := by
  rfl

/-- Real coercion formula `(secondHalf t : ℝ) = max 0 (2 * t - 1)` on `I`. -/
@[grind =]
theorem coe_secondHalf (t : I) : (secondHalf t : ℝ) = max 0 (2 * (t : ℝ) - 1) := by
  rw [secondHalf_def, Set.coe_projIcc, min_eq_right (by linarith [t.property.2])]

/-- Continuity of `unitInterval.secondHalf`. -/
@[fun_prop]
theorem continuous_secondHalf : Continuous secondHalf :=
  secondHalf.continuous

/-- `unitInterval.secondHalf` fixes the left endpoint `0`. -/
@[simp, grind =]
theorem secondHalf_zero : secondHalf 0 = 0 :=
  Subtype.ext (by norm_num [coe_secondHalf])

/-- `unitInterval.secondHalf` fixes the right endpoint `1`. -/
@[simp, grind =]
theorem secondHalf_one : secondHalf 1 = 1 :=
  Subtype.ext (by norm_num [coe_secondHalf])

/-- `unitInterval.secondHalf` is constantly `0` on the first half `[0, 1 / 2]`. -/
theorem secondHalf_of_le_half {t : I} (h : (t : ℝ) ≤ 1 / 2) : secondHalf t = 0 := by
  rw [secondHalf_def, projIcc_eq_zero]
  linarith

/-- On the second half `[1 / 2, 1]`, `unitInterval.secondHalf` acts as `t ↦ 2 * t - 1`. -/
theorem coe_secondHalf_of_ge_half {t : I} (h : 1 / 2 ≤ (t : ℝ)) :
    (secondHalf t : ℝ) = 2 * (t : ℝ) - 1 := by
  rw [coe_secondHalf, max_eq_right (by linarith)]

/-- Reflecting the input swaps `unitInterval.firstHalf` with the reflection of
`unitInterval.secondHalf`: `firstHalf (σ t) = σ (secondHalf t)`. -/
theorem firstHalf_symm (t : I) : firstHalf (σ t) = σ (secondHalf t) := by
  rw [firstHalf_def, secondHalf_def, symm_projIcc, coe_symm_eq]
  congr 1
  ring

/-- Reflecting the input swaps `unitInterval.secondHalf` with the reflection of
`unitInterval.firstHalf`: `secondHalf (σ t) = σ (firstHalf t)`. -/
theorem secondHalf_symm (t : I) : secondHalf (σ t) = σ (firstHalf t) := by
  rw [← symm_symm (secondHalf (σ t)), ← firstHalf_symm, symm_symm]

/-- `unitInterval.firstHalf` and `unitInterval.secondHalf` are distinct continuous maps `I → I`,
witnessed at the midpoint `1 / 2 ∈ I`. -/
theorem firstHalf_ne_secondHalf : firstHalf ≠ secondHalf := by
  intro h
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid : firstHalf mid = secondHalf mid := DFunLike.congr_fun h mid
  have h1 : firstHalf mid = 1 := firstHalf_of_ge_half le_rfl
  have h0 : secondHalf mid = 0 := secondHalf_of_le_half le_rfl
  rw [h1, h0] at hmid
  exact one_ne_zero (congrArg Subtype.val hmid)

end unitInterval
