/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Filippov Sliding-Mode Geometry and Piecewise-Smooth Equilibrium Classification

Domain-agnostic Filippov sliding-mode classification, sliding vector field construction, switching-
manifold region decompositions, and piecewise-smooth equilibrium taxonomy on real vector spaces
`E` equipped with linear normal functionals `ν : E →ₗ[ℝ] ℝ`:

1. **Pointwise Filippov regime classification**: `ODE.IsFilippovCrossing`, `ODE.IsFilippovSliding`,
   `ODE.IsFilippovAttracting`, `ODE.IsFilippovEscaping`, and `ODE.IsFilippovTangent`, with
   definitional `_def` and `@[simp, grind =]` `_iff` APIs, mutual exclusivity, exhaustiveness
   trichotomy, attracting/escaping decomposition, swapping and normal-negation/scaling symmetries,
   and sign-constrained reductions when `ν v₂ < 0` or `0 < ν v₂`.
2. **Filippov convex-combination weight and sliding vector field**: `ODE.filippovWeight` and
   `ODE.filippovSlidingVec`, with domain-guarded theorems (`ν v₁ ≠ ν v₂` or `IsFilippovSliding`):
   strict open-unit-interval bounds `filippovWeight ∈ (0, 1)`, tangency
   `ν (filippovSlidingVec) = 0`, uniqueness among affine combinations lying in `ker ν`, membership
   in `openSegment ℝ v₁ v₂`, swap symmetry, and nonzero normal-scaling invariance.
3. **Switching-manifold regions & pseudo-equilibria**: `ODE.filippovSlidingRegion`,
   `ODE.filippovAttractingRegion`, `ODE.filippovEscapingRegion`, `ODE.filippovCrossingRegion`,
   `ODE.filippovTangentSet`, and `ODE.IsFilippovPseudoEquilibrium`, together with membership APIs,
   union and disjointness decompositions, one-sided normal-sign reductions, and explicit planar
   (`ℝ × ℝ`) coordinate-normal formulas for `LinearMap.fst ℝ ℝ ℝ` and `LinearMap.snd ℝ ℝ ℝ`.
4. **General piecewise-smooth equilibrium taxonomy**: `ODE.IsRegularEquilibrium`,
   `ODE.IsVirtualEquilibrium`, and `ODE.IsBoundaryEquilibrium` for arbitrary indexed regions
   `R : ι → Set E`, vector fields `f : ι → E → E`, and switching boundary `S : Set E`, with `_def`,
   `@[simp, grind =]` `_iff`, and mutual disjointness lemmas under pairwise disjoint regions.
5. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` witnesses on `ℝ × ℝ`
   exhibiting positive and negative instances of every Filippov and equilibrium predicate.

## Main declarations

* `ODE.IsFilippovCrossing`, `ODE.IsFilippovSliding`, `ODE.IsFilippovAttracting`,
  `ODE.IsFilippovEscaping`, `ODE.IsFilippovTangent`, `ODE.filippov_trichotomy`,
  `ODE.isFilippovSliding_iff_attracting_or_escaping`, `ODE.isFilippovSliding_iff_escaping_of_neg`.
* `ODE.filippovWeight`, `ODE.filippovSlidingVec`, `ODE.filippovWeight_mem_Ioo_of_sliding`,
  `ODE.map_filippovSlidingVec_eq_zero`, `ODE.filippovSlidingVec_unique`,
  `ODE.filippovSlidingVec_mem_openSegment`, `ODE.filippovWeight_swap`,
  `ODE.filippovSlidingVec_swap`, `ODE.filippovWeight_smul_normal`,
  `ODE.filippovSlidingVec_smul_normal`.
* `ODE.filippovSlidingRegion`, `ODE.filippovAttractingRegion`, `ODE.filippovEscapingRegion`,
  `ODE.filippovCrossingRegion`, `ODE.filippovTangentSet`, `ODE.IsFilippovPseudoEquilibrium`,
  `ODE.filippovSlidingRegion_eq_union`, `ODE.filippovAttractingRegion_eq_empty_of_neg`,
  `ODE.filippovSlidingRegion_eq_escaping_of_neg`, `ODE.filippovWeight_fst`,
  `ODE.filippovSlidingVec_fst`, `ODE.filippovWeight_snd`, `ODE.filippovSlidingVec_snd`.
* `ODE.IsRegularEquilibrium`, `ODE.IsVirtualEquilibrium`, `ODE.IsBoundaryEquilibrium`,
  `ODE.not_isRegularEquilibrium_of_isBoundaryEquilibrium`,
  `ODE.not_isVirtualEquilibrium_of_isBoundaryEquilibrium`,
  `ODE.not_isVirtualEquilibrium_of_isRegularEquilibrium`.
* `ODE.filippov_regime_witnesses`, `ODE.filippovSlidingVec_and_pseudoEquilibrium_witnesses`,
  `ODE.piecewiseSmooth_equilibrium_witnesses`.

## References

* Radoslaw Pytlak, Damian Suski, *Numerical procedure for optimal control of hybrid systems with
  sliding modes, Part I*, arXiv:2101.05829 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace ODE

/-! ### 1. Pointwise Filippov Regime Classification -/

section PointwiseRegimes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A pair of vectors `v₁, v₂ : E` is in the *Filippov crossing* regime relative to a linear normal
functional `ν : E →ₗ[ℝ] ℝ` when `ν v₁` and `ν v₂` have the same strict sign (`0 < ν v₁ * ν v₂`). -/
def IsFilippovCrossing (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  0 < ν v₁ * ν v₂

theorem isFilippovCrossing_def (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsFilippovCrossing ν v₁ v₂ = (0 < ν v₁ * ν v₂) := rfl

@[simp, grind =]
theorem isFilippovCrossing_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovCrossing ν v₁ v₂ ↔ 0 < ν v₁ * ν v₂ := Iff.rfl

/-- A pair of vectors `v₁, v₂ : E` is in the *Filippov sliding* regime relative to `ν : E →ₗ[ℝ] ℝ`
when `ν v₁` and `ν v₂` have strictly opposite signs (`ν v₁ * ν v₂ < 0`). -/
def IsFilippovSliding (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  ν v₁ * ν v₂ < 0

theorem isFilippovSliding_def (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsFilippovSliding ν v₁ v₂ = (ν v₁ * ν v₂ < 0) := rfl

@[simp, grind =]
theorem isFilippovSliding_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovSliding ν v₁ v₂ ↔ ν v₁ * ν v₂ < 0 := Iff.rfl

/-- A pair of vectors `v₁, v₂ : E` is in the *Filippov attracting sliding* regime relative to
`ν : E →ₗ[ℝ] ℝ` when `v₁` (on the positive side `ν > 0`) points inward (`ν v₁ < 0`) and `v₂` (on
the negative side `ν < 0`) points inward (`0 < ν v₂`). -/
def IsFilippovAttracting (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  ν v₁ < 0 ∧ 0 < ν v₂

theorem isFilippovAttracting_def (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsFilippovAttracting ν v₁ v₂ = (ν v₁ < 0 ∧ 0 < ν v₂) := rfl

@[simp, grind =]
theorem isFilippovAttracting_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovAttracting ν v₁ v₂ ↔ ν v₁ < 0 ∧ 0 < ν v₂ := Iff.rfl

/-- A pair of vectors `v₁, v₂ : E` is in the *Filippov escaping sliding* regime relative to
`ν : E →ₗ[ℝ] ℝ` when `v₁` points outward (`0 < ν v₁`) and `v₂` points outward (`ν v₂ < 0`). -/
def IsFilippovEscaping (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  0 < ν v₁ ∧ ν v₂ < 0

theorem isFilippovEscaping_def (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsFilippovEscaping ν v₁ v₂ = (0 < ν v₁ ∧ ν v₂ < 0) := rfl

@[simp, grind =]
theorem isFilippovEscaping_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovEscaping ν v₁ v₂ ↔ 0 < ν v₁ ∧ ν v₂ < 0 := Iff.rfl

/-- A pair of vectors `v₁, v₂ : E` is in the *Filippov tangent* regime relative to `ν : E →ₗ[ℝ] ℝ`
when at least one normal component vanishes (`ν v₁ * ν v₂ = 0`). -/
def IsFilippovTangent (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  ν v₁ * ν v₂ = 0

theorem isFilippovTangent_def (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsFilippovTangent ν v₁ v₂ = (ν v₁ * ν v₂ = 0) := rfl

@[simp, grind =]
theorem isFilippovTangent_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovTangent ν v₁ v₂ ↔ ν v₁ * ν v₂ = 0 := Iff.rfl

/-- Tangency holds if and only if at least one of the two normal components vanishes. -/
theorem isFilippovTangent_iff_eq_zero {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovTangent ν v₁ v₂ ↔ ν v₁ = 0 ∨ ν v₂ = 0 := by
  simp only [isFilippovTangent_iff, mul_eq_zero]

/-- **Exhaustiveness trichotomy**: every pair `(v₁, v₂)` is either crossing, sliding, or tangent
relative to `ν`. -/
theorem filippov_trichotomy (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsFilippovCrossing ν v₁ v₂ ∨ IsFilippovSliding ν v₁ v₂ ∨ IsFilippovTangent ν v₁ v₂ := by
  rcases lt_trichotomy (ν v₁ * ν v₂) 0 with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

theorem IsFilippovCrossing.not_sliding {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovCrossing ν v₁ v₂) : ¬ IsFilippovSliding ν v₁ v₂ :=
  not_lt.mpr (le_of_lt h)

theorem IsFilippovCrossing.not_tangent {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovCrossing ν v₁ v₂) : ¬ IsFilippovTangent ν v₁ v₂ :=
  ne_of_gt h

theorem IsFilippovSliding.not_crossing {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovSliding ν v₁ v₂) : ¬ IsFilippovCrossing ν v₁ v₂ :=
  not_lt.mpr (le_of_lt h)

theorem IsFilippovSliding.not_tangent {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovSliding ν v₁ v₂) : ¬ IsFilippovTangent ν v₁ v₂ :=
  ne_of_lt h

theorem IsFilippovTangent.not_crossing {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovTangent ν v₁ v₂) : ¬ IsFilippovCrossing ν v₁ v₂ :=
  fun hc ↦ (ne_of_gt hc) h

theorem IsFilippovTangent.not_sliding {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovTangent ν v₁ v₂) : ¬ IsFilippovSliding ν v₁ v₂ :=
  fun hs ↦ (ne_of_lt hs) h

theorem IsFilippovAttracting.not_escaping {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovAttracting ν v₁ v₂) : ¬ IsFilippovEscaping ν v₁ v₂ :=
  fun he ↦ lt_asymm h.1 he.1

theorem IsFilippovEscaping.not_attracting {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovEscaping ν v₁ v₂) : ¬ IsFilippovAttracting ν v₁ v₂ :=
  fun ha ↦ lt_asymm ha.1 h.1

theorem IsFilippovAttracting.isFilippovSliding {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovAttracting ν v₁ v₂) : IsFilippovSliding ν v₁ v₂ :=
  mul_neg_of_neg_of_pos h.1 h.2

theorem IsFilippovEscaping.isFilippovSliding {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovEscaping ν v₁ v₂) : IsFilippovSliding ν v₁ v₂ :=
  mul_neg_of_pos_of_neg h.1 h.2

/-- A pair `(v₁, v₂)` is in the sliding regime if and only if it is either attracting or
escaping. -/
theorem isFilippovSliding_iff_attracting_or_escaping {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovSliding ν v₁ v₂ ↔ IsFilippovAttracting ν v₁ v₂ ∨ IsFilippovEscaping ν v₁ v₂ := by
  simp only [isFilippovSliding_iff, isFilippovAttracting_iff, isFilippovEscaping_iff,
    mul_neg_iff, or_comm]

/-- A pair `(v₁, v₂)` is in the crossing regime if and only if both normal components are strictly
positive or both are strictly negative. -/
theorem isFilippovCrossing_iff_same_sign {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovCrossing ν v₁ v₂ ↔ (0 < ν v₁ ∧ 0 < ν v₂) ∨ (ν v₁ < 0 ∧ ν v₂ < 0) := by
  simp only [isFilippovCrossing_iff, mul_pos_iff]

/-- In the sliding regime, the two normal components are strictly distinct (`ν v₁ ≠ ν v₂`). -/
theorem IsFilippovSliding.map_ne {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovSliding ν v₁ v₂) : ν v₁ ≠ ν v₂ := by
  intro heq
  have hsq : 0 ≤ ν v₁ * ν v₂ := heq ▸ mul_self_nonneg (ν v₁)
  exact not_lt.mpr hsq h

/-- In the sliding regime, `ν v₂ - ν v₁ ≠ 0`. -/
theorem IsFilippovSliding.sub_map_ne_zero {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovSliding ν v₁ v₂) : ν v₂ - ν v₁ ≠ 0 :=
  sub_ne_zero.mpr h.map_ne.symm

/-- Swapping `(v₁, v₂)` preserves the crossing regime. -/
theorem isFilippovCrossing_swap {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovCrossing ν v₂ v₁ ↔ IsFilippovCrossing ν v₁ v₂ := by
  simp only [isFilippovCrossing_iff, mul_comm]

/-- Swapping `(v₁, v₂)` preserves the sliding regime. -/
theorem isFilippovSliding_swap {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovSliding ν v₂ v₁ ↔ IsFilippovSliding ν v₁ v₂ := by
  simp only [isFilippovSliding_iff, mul_comm]

/-- Swapping `(v₁, v₂)` preserves the tangent regime. -/
theorem isFilippovTangent_swap {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovTangent ν v₂ v₁ ↔ IsFilippovTangent ν v₁ v₂ := by
  simp only [isFilippovTangent_iff, mul_comm]

/-- Swapping `(v₁, v₂)` interchanges attracting and escaping regimes. -/
theorem isFilippovAttracting_swap {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovAttracting ν v₂ v₁ ↔ IsFilippovEscaping ν v₁ v₂ := by
  simp only [isFilippovAttracting_iff, isFilippovEscaping_iff, and_comm]

/-- Swapping `(v₁, v₂)` interchanges escaping and attracting regimes. -/
theorem isFilippovEscaping_swap {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovEscaping ν v₂ v₁ ↔ IsFilippovAttracting ν v₁ v₂ := by
  simp only [isFilippovAttracting_iff, isFilippovEscaping_iff, and_comm]

/-- Negating the normal functional `ν` preserves the crossing regime. -/
theorem isFilippovCrossing_neg_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovCrossing (-ν) v₁ v₂ ↔ IsFilippovCrossing ν v₁ v₂ := by
  simp only [isFilippovCrossing_iff, LinearMap.neg_apply, neg_mul_neg]

/-- Negating the normal functional `ν` preserves the sliding regime. -/
theorem isFilippovSliding_neg_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovSliding (-ν) v₁ v₂ ↔ IsFilippovSliding ν v₁ v₂ := by
  simp only [isFilippovSliding_iff, LinearMap.neg_apply, neg_mul_neg]

/-- Negating the normal functional `ν` preserves the tangent regime. -/
theorem isFilippovTangent_neg_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovTangent (-ν) v₁ v₂ ↔ IsFilippovTangent ν v₁ v₂ := by
  simp only [isFilippovTangent_iff, LinearMap.neg_apply, neg_mul_neg]

/-- Negating the normal functional `ν` interchanges attracting and escaping regimes. -/
theorem isFilippovAttracting_neg_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovAttracting (-ν) v₁ v₂ ↔ IsFilippovEscaping ν v₁ v₂ := by
  simp only [isFilippovAttracting_iff, isFilippovEscaping_iff, LinearMap.neg_apply, neg_lt_zero,
    neg_pos]

/-- Negating the normal functional `ν` interchanges escaping and attracting regimes. -/
theorem isFilippovEscaping_neg_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsFilippovEscaping (-ν) v₁ v₂ ↔ IsFilippovAttracting ν v₁ v₂ := by
  simp only [isFilippovAttracting_iff, isFilippovEscaping_iff, LinearMap.neg_apply, neg_lt_zero,
    neg_pos]

/-- Scaling the normal functional `ν` by any `c ≠ 0` preserves crossing, sliding, and tangency. -/
theorem isFilippovCrossing_smul_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} {c : ℝ} (hc : c ≠ 0) :
    IsFilippovCrossing (c • ν) v₁ v₂ ↔ IsFilippovCrossing ν v₁ v₂ := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isFilippovCrossing_iff, LinearMap.smul_apply, smul_eq_mul]
  rw [show c * ν v₁ * (c * ν v₂) = c * c * (ν v₁ * ν v₂) by ring, mul_pos_iff_of_pos_left hc2]

theorem isFilippovSliding_smul_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} {c : ℝ} (hc : c ≠ 0) :
    IsFilippovSliding (c • ν) v₁ v₂ ↔ IsFilippovSliding ν v₁ v₂ := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isFilippovSliding_iff, LinearMap.smul_apply, smul_eq_mul]
  rw [show c * ν v₁ * (c * ν v₂) = c * c * (ν v₁ * ν v₂) by ring]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

theorem isFilippovTangent_smul_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} {c : ℝ} (hc : c ≠ 0) :
    IsFilippovTangent (c • ν) v₁ v₂ ↔ IsFilippovTangent ν v₁ v₂ := by
  simp only [isFilippovTangent_iff, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

/-- When `ν v₂ < 0`, attracting sliding is impossible. -/
theorem not_isFilippovAttracting_of_neg {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (hv₂ : ν v₂ < 0) :
    ¬ IsFilippovAttracting ν v₁ v₂ :=
  fun h ↦ lt_asymm hv₂ h.2

/-- When `ν v₂ < 0`, sliding is equivalent to escaping sliding. -/
theorem isFilippovSliding_iff_escaping_of_neg {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (hv₂ : ν v₂ < 0) :
    IsFilippovSliding ν v₁ v₂ ↔ IsFilippovEscaping ν v₁ v₂ := by
  rw [isFilippovSliding_iff_attracting_or_escaping]
  exact ⟨fun h ↦ h.resolve_left (not_isFilippovAttracting_of_neg hv₂), Or.inr⟩

/-- When `ν v₂ < 0`, escaping sliding holds if and only if `0 < ν v₁`. -/
theorem isFilippovEscaping_iff_of_neg {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (hv₂ : ν v₂ < 0) :
    IsFilippovEscaping ν v₁ v₂ ↔ 0 < ν v₁ := by
  simp only [isFilippovEscaping_iff, hv₂, and_true]

/-- When `ν v₂ < 0`, sliding holds if and only if `0 < ν v₁`. -/
theorem isFilippovSliding_iff_of_neg {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (hv₂ : ν v₂ < 0) :
    IsFilippovSliding ν v₁ v₂ ↔ 0 < ν v₁ :=
  (isFilippovSliding_iff_escaping_of_neg hv₂).trans (isFilippovEscaping_iff_of_neg hv₂)

/-- When `0 < ν v₂`, escaping sliding is impossible. -/
theorem not_isFilippovEscaping_of_pos {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (hv₂ : 0 < ν v₂) :
    ¬ IsFilippovEscaping ν v₁ v₂ :=
  fun h ↦ lt_asymm hv₂ h.2

/-- When `0 < ν v₂`, sliding is equivalent to attracting sliding, i.e., `ν v₁ < 0`. -/
theorem isFilippovSliding_iff_attracting_of_pos {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (hv₂ : 0 < ν v₂) :
    IsFilippovSliding ν v₁ v₂ ↔ IsFilippovAttracting ν v₁ v₂ := by
  rw [isFilippovSliding_iff_attracting_or_escaping]
  exact ⟨fun h ↦ h.resolve_right (not_isFilippovEscaping_of_pos hv₂), Or.inl⟩

theorem isFilippovAttracting_iff_of_pos {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (hv₂ : 0 < ν v₂) :
    IsFilippovAttracting ν v₁ v₂ ↔ ν v₁ < 0 := by
  simp only [isFilippovAttracting_iff, hv₂, and_true]

end PointwiseRegimes

/-! ### 2. Filippov Convex-Combination Weight and Sliding Vector Field -/

section SlidingVector

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Filippov convex-combination weight `λ = ν(v₂) / (ν(v₂) - ν(v₁))` selecting the unique
affine combination `λ • v₁ + (1 - λ) • v₂` tangent to `ker ν` whenever `ν v₁ ≠ ν v₂`. -/
noncomputable def filippovWeight (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : ℝ :=
  ν v₂ / (ν v₂ - ν v₁)

theorem filippovWeight_def (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    filippovWeight ν v₁ v₂ = ν v₂ / (ν v₂ - ν v₁) := rfl

/-- The Filippov sliding vector `filippovWeight ν v₁ v₂ • v₁ + (1 - filippovWeight ν v₁ v₂) • v₂`,
which lies in `ker ν ∩ openSegment ℝ v₁ v₂` whenever `IsFilippovSliding ν v₁ v₂`. -/
noncomputable def filippovSlidingVec (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : E :=
  filippovWeight ν v₁ v₂ • v₁ + (1 - filippovWeight ν v₁ v₂) • v₂

theorem filippovSlidingVec_def (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    filippovSlidingVec ν v₁ v₂ =
      filippovWeight ν v₁ v₂ • v₁ + (1 - filippovWeight ν v₁ v₂) • v₂ := rfl

/-- Complementary weight identity `1 - filippovWeight ν v₁ v₂ = -ν v₁ / (ν v₂ - ν v₁)` when
`ν v₁ ≠ ν v₂`. -/
theorem one_sub_filippovWeight {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : ν v₁ ≠ ν v₂) :
    1 - filippovWeight ν v₁ v₂ = -ν v₁ / (ν v₂ - ν v₁) := by
  have hsub : ν v₂ - ν v₁ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [filippovWeight_def]
  field_simp [hsub]
  ring

/-- In the sliding regime, the Filippov weight lies strictly in the open interval `(0, 1)`. -/
theorem filippovWeight_mem_Ioo_of_sliding {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovSliding ν v₁ v₂) :
    0 < filippovWeight ν v₁ v₂ ∧ filippovWeight ν v₁ v₂ < 1 := by
  rw [filippovWeight_def]
  rcases isFilippovSliding_iff_attracting_or_escaping.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpos : 0 < ν v₂ - ν v₁ := by linarith
    exact ⟨div_pos h2 hpos, (div_lt_one hpos).mpr (by linarith)⟩
  · have hneg : ν v₂ - ν v₁ < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg h2 hneg, by
      rw [div_lt_iff_of_neg hneg]; linarith⟩

/-- Tangency: whenever `ν v₁ ≠ ν v₂`, the Filippov sliding vector lies in `ker ν`. -/
theorem map_filippovSlidingVec_eq_zero {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : ν v₁ ≠ ν v₂) :
    ν (filippovSlidingVec ν v₁ v₂) = 0 := by
  have hsub : ν v₂ - ν v₁ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [filippovSlidingVec_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    filippovWeight_def]
  field_simp [hsub]
  ring

/-- Tangency corollary under `IsFilippovSliding`. -/
theorem IsFilippovSliding.map_filippovSlidingVec_eq_zero {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovSliding ν v₁ v₂) : ν (filippovSlidingVec ν v₁ v₂) = 0 :=
  ODE.map_filippovSlidingVec_eq_zero h.map_ne

/-- **Uniqueness of the Filippov affine combination**: if `ν v₁ ≠ ν v₂` and
`ν (lam • v₁ + (1 - lam) • v₂) = 0`, then `lam = filippovWeight ν v₁ v₂` and
`lam • v₁ + (1 - lam) • v₂ = filippovSlidingVec ν v₁ v₂`. -/
theorem filippovSlidingVec_unique {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} {lam : ℝ}
    (h : ν v₁ ≠ ν v₂) (htan : ν (lam • v₁ + (1 - lam) • v₂) = 0) :
    lam = filippovWeight ν v₁ v₂ ∧ lam • v₁ + (1 - lam) • v₂ = filippovSlidingVec ν v₁ v₂ := by
  have hsub : ν v₂ - ν v₁ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at htan
  have hlam : lam = filippovWeight ν v₁ v₂ := by
    rw [filippovWeight_def, eq_div_iff hsub]
    linarith
  exact ⟨hlam, by rw [hlam, filippovSlidingVec_def]⟩

/-- In the sliding regime, `filippovSlidingVec ν v₁ v₂` lies in the open segment joining `v₁` and
`v₂`. -/
theorem filippovSlidingVec_mem_openSegment {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsFilippovSliding ν v₁ v₂) :
    filippovSlidingVec ν v₁ v₂ ∈ openSegment ℝ v₁ v₂ := by
  obtain ⟨hpos, hlt⟩ := filippovWeight_mem_Ioo_of_sliding h
  exact ⟨filippovWeight ν v₁ v₂, 1 - filippovWeight ν v₁ v₂, hpos, sub_pos.mpr hlt,
    add_sub_cancel _ _, rfl⟩

/-- Swapping `(v₁, v₂)` replaces `filippovWeight` by `1 - filippovWeight` whenever `ν v₁ ≠ ν v₂`. -/
theorem filippovWeight_swap {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : ν v₁ ≠ ν v₂) :
    filippovWeight ν v₂ v₁ = 1 - filippovWeight ν v₁ v₂ := by
  have hsub₁ : ν v₂ - ν v₁ ≠ 0 := sub_ne_zero.mpr h.symm
  have hsub₂ : ν v₁ - ν v₂ ≠ 0 := sub_ne_zero.mpr h
  rw [filippovWeight_def, filippovWeight_def]
  field_simp [hsub₁, hsub₂]
  ring

/-- Swapping `(v₁, v₂)` preserves `filippovSlidingVec` whenever `ν v₁ ≠ ν v₂`. -/
theorem filippovSlidingVec_swap {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : ν v₁ ≠ ν v₂) :
    filippovSlidingVec ν v₂ v₁ = filippovSlidingVec ν v₁ v₂ := by
  rw [filippovSlidingVec_def, filippovSlidingVec_def, filippovWeight_swap h, sub_sub_cancel,
    add_comm]

/-- Scaling the normal functional `ν` by any `c ≠ 0` leaves `filippovWeight` invariant. -/
theorem filippovWeight_smul_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} {c : ℝ} (hc : c ≠ 0) :
    filippovWeight (c • ν) v₁ v₂ = filippovWeight ν v₁ v₂ := by
  simp only [filippovWeight_def, LinearMap.smul_apply, smul_eq_mul, ← mul_sub]
  exact mul_div_mul_left (ν v₂) (ν v₂ - ν v₁) hc

/-- Scaling the normal functional `ν` by any `c ≠ 0` leaves `filippovSlidingVec` invariant. -/
theorem filippovSlidingVec_smul_normal {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} {c : ℝ} (hc : c ≠ 0) :
    filippovSlidingVec (c • ν) v₁ v₂ = filippovSlidingVec ν v₁ v₂ := by
  simp only [filippovSlidingVec_def, filippovWeight_smul_normal hc]

/-- Negating the normal functional `ν` leaves `filippovWeight` invariant. -/
theorem filippovWeight_neg_normal (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    filippovWeight (-ν) v₁ v₂ = filippovWeight ν v₁ v₂ := by
  simpa using
    filippovWeight_smul_normal (ν := ν) (v₁ := v₁) (v₂ := v₂) (c := (-1 : ℝ)) (by norm_num)

/-- Negating the normal functional `ν` leaves `filippovSlidingVec` invariant. -/
theorem filippovSlidingVec_neg_normal (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    filippovSlidingVec (-ν) v₁ v₂ = filippovSlidingVec ν v₁ v₂ := by
  simp only [filippovSlidingVec_def, filippovWeight_neg_normal]

/-- Exact vanishing criterion for the Filippov sliding vector when `ν v₁ ≠ ν v₂`:
`filippovSlidingVec ν v₁ v₂ = 0` iff `ν v₂ • v₁ = ν v₁ • v₂`. -/
theorem filippovSlidingVec_eq_zero_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : ν v₁ ≠ ν v₂) :
    filippovSlidingVec ν v₁ v₂ = 0 ↔ ν v₂ • v₁ = ν v₁ • v₂ := by
  have hsub : ν v₂ - ν v₁ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [filippovSlidingVec_def, one_sub_filippovWeight h, filippovWeight_def]
  constructor
  · intro hz
    have hmul := congrArg (fun w : E ↦ (ν v₂ - ν v₁) • w) hz
    simp only [smul_add, smul_smul, smul_zero, mul_div_cancel₀ _ hsub] at hmul
    rw [neg_smul] at hmul
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hmul)
  · intro heq
    have hzero :
        (ν v₂ - ν v₁) • ((ν v₂ / (ν v₂ - ν v₁)) • v₁ + (-ν v₁ / (ν v₂ - ν v₁)) • v₂) = 0 := by
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hsub, neg_smul, heq, add_neg_cancel]
    exact (smul_eq_zero.mp hzero).resolve_left hsub

end SlidingVector

/-! ### 3. Switching-Manifold Regions, Pseudo-Equilibria, and Planar Coordinate Formulas -/

section SwitchingRegions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *Filippov sliding region* on a switching set `S : Set E` for vector fields `f₁, f₂ : E → E`
and pointwise normal functionals `ν : E → E →ₗ[ℝ] ℝ`. -/
def filippovSlidingRegion (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) : Set E :=
  {x ∈ S | IsFilippovSliding (ν x) (f₁ x) (f₂ x)}

theorem filippovSlidingRegion_def (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) :
    filippovSlidingRegion S ν f₁ f₂ = {x ∈ S | IsFilippovSliding (ν x) (f₁ x) (f₂ x)} := rfl

@[simp, grind =]
theorem mem_filippovSlidingRegion_iff {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E} {x : E} :
    x ∈ filippovSlidingRegion S ν f₁ f₂ ↔ x ∈ S ∧ IsFilippovSliding (ν x) (f₁ x) (f₂ x) :=
  Iff.rfl

/-- The *Filippov attracting sliding region* on `S`. -/
def filippovAttractingRegion (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) : Set E :=
  {x ∈ S | IsFilippovAttracting (ν x) (f₁ x) (f₂ x)}

theorem filippovAttractingRegion_def (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) :
    filippovAttractingRegion S ν f₁ f₂ = {x ∈ S | IsFilippovAttracting (ν x) (f₁ x) (f₂ x)} := rfl

@[simp, grind =]
theorem mem_filippovAttractingRegion_iff {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E} {x : E} :
    x ∈ filippovAttractingRegion S ν f₁ f₂ ↔ x ∈ S ∧ IsFilippovAttracting (ν x) (f₁ x) (f₂ x) :=
  Iff.rfl

/-- The *Filippov escaping sliding region* on `S`. -/
def filippovEscapingRegion (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) : Set E :=
  {x ∈ S | IsFilippovEscaping (ν x) (f₁ x) (f₂ x)}

theorem filippovEscapingRegion_def (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) :
    filippovEscapingRegion S ν f₁ f₂ = {x ∈ S | IsFilippovEscaping (ν x) (f₁ x) (f₂ x)} := rfl

@[simp, grind =]
theorem mem_filippovEscapingRegion_iff {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E} {x : E} :
    x ∈ filippovEscapingRegion S ν f₁ f₂ ↔ x ∈ S ∧ IsFilippovEscaping (ν x) (f₁ x) (f₂ x) :=
  Iff.rfl

/-- The *Filippov crossing region* on `S`. -/
def filippovCrossingRegion (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) : Set E :=
  {x ∈ S | IsFilippovCrossing (ν x) (f₁ x) (f₂ x)}

theorem filippovCrossingRegion_def (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) :
    filippovCrossingRegion S ν f₁ f₂ = {x ∈ S | IsFilippovCrossing (ν x) (f₁ x) (f₂ x)} := rfl

@[simp, grind =]
theorem mem_filippovCrossingRegion_iff {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E} {x : E} :
    x ∈ filippovCrossingRegion S ν f₁ f₂ ↔ x ∈ S ∧ IsFilippovCrossing (ν x) (f₁ x) (f₂ x) :=
  Iff.rfl

/-- The *Filippov tangency set* on `S`. -/
def filippovTangentSet (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) : Set E :=
  {x ∈ S | IsFilippovTangent (ν x) (f₁ x) (f₂ x)}

theorem filippovTangentSet_def (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) :
    filippovTangentSet S ν f₁ f₂ = {x ∈ S | IsFilippovTangent (ν x) (f₁ x) (f₂ x)} := rfl

@[simp, grind =]
theorem mem_filippovTangentSet_iff {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E} {x : E} :
    x ∈ filippovTangentSet S ν f₁ f₂ ↔ x ∈ S ∧ IsFilippovTangent (ν x) (f₁ x) (f₂ x) :=
  Iff.rfl

/-- A *Filippov pseudo-equilibrium* is a point in the sliding region at which the Filippov sliding
vector vanishes. -/
def IsFilippovPseudoEquilibrium (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) (x : E) : Prop :=
  x ∈ filippovSlidingRegion S ν f₁ f₂ ∧ filippovSlidingVec (ν x) (f₁ x) (f₂ x) = 0

theorem isFilippovPseudoEquilibrium_def (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) (x : E) :
    IsFilippovPseudoEquilibrium S ν f₁ f₂ x =
      (x ∈ filippovSlidingRegion S ν f₁ f₂ ∧ filippovSlidingVec (ν x) (f₁ x) (f₂ x) = 0) := rfl

@[simp, grind =]
theorem isFilippovPseudoEquilibrium_iff {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E} {x : E} :
    IsFilippovPseudoEquilibrium S ν f₁ f₂ x ↔
      x ∈ filippovSlidingRegion S ν f₁ f₂ ∧ filippovSlidingVec (ν x) (f₁ x) (f₂ x) = 0 := Iff.rfl

/-- The sliding region is the union of the attracting and escaping sliding regions. -/
theorem filippovSlidingRegion_eq_union (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) :
    filippovSlidingRegion S ν f₁ f₂ =
      filippovAttractingRegion S ν f₁ f₂ ∪ filippovEscapingRegion S ν f₁ f₂ := by
  ext x
  simp only [mem_filippovSlidingRegion_iff, mem_union, mem_filippovAttractingRegion_iff,
    mem_filippovEscapingRegion_iff, isFilippovSliding_iff_attracting_or_escaping, and_or_left]

/-- The attracting and escaping sliding regions are disjoint. -/
theorem disjoint_filippovAttractingRegion_escapingRegion (S : Set E) (ν : E → E →ₗ[ℝ] ℝ)
    (f₁ f₂ : E → E) :
    Disjoint (filippovAttractingRegion S ν f₁ f₂) (filippovEscapingRegion S ν f₁ f₂) :=
  Set.disjoint_left.mpr fun _ ha he ↦ ha.2.not_escaping he.2

/-- The switching set `S` is partitioned into its crossing region, sliding region, and tangency
set. -/
theorem switchingSet_eq_union_filippovRegions (S : Set E) (ν : E → E →ₗ[ℝ] ℝ) (f₁ f₂ : E → E) :
    S = filippovCrossingRegion S ν f₁ f₂ ∪ filippovSlidingRegion S ν f₁ f₂ ∪
      filippovTangentSet S ν f₁ f₂ := by
  ext x
  simp only [mem_union, mem_filippovCrossingRegion_iff, mem_filippovSlidingRegion_iff,
    mem_filippovTangentSet_iff]
  constructor
  · intro hx
    rcases filippov_trichotomy (ν x) (f₁ x) (f₂ x) with hc | hs | ht
    · exact Or.inl (Or.inl ⟨hx, hc⟩)
    · exact Or.inl (Or.inr ⟨hx, hs⟩)
    · exact Or.inr ⟨hx, ht⟩
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

/-- The crossing and sliding regions are disjoint. -/
theorem disjoint_filippovCrossingRegion_slidingRegion (S : Set E) (ν : E → E →ₗ[ℝ] ℝ)
    (f₁ f₂ : E → E) :
    Disjoint (filippovCrossingRegion S ν f₁ f₂) (filippovSlidingRegion S ν f₁ f₂) :=
  Set.disjoint_left.mpr fun _ hc hs ↦ hc.2.not_sliding hs.2

/-- If `ν x (f₂ x) < 0` on all of `S`, then the attracting sliding region is empty. -/
theorem filippovAttractingRegion_eq_empty_of_neg {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E}
    (h : ∀ x ∈ S, ν x (f₂ x) < 0) :
    filippovAttractingRegion S ν f₁ f₂ = ∅ := by
  ext x
  simp only [mem_filippovAttractingRegion_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hx ↦ not_isFilippovAttracting_of_neg (h x hx)

/-- If `ν x (f₂ x) < 0` on all of `S`, then the sliding region coincides with the escaping
region. -/
theorem filippovSlidingRegion_eq_escaping_of_neg {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E}
    (h : ∀ x ∈ S, ν x (f₂ x) < 0) :
    filippovSlidingRegion S ν f₁ f₂ = filippovEscapingRegion S ν f₁ f₂ := by
  rw [filippovSlidingRegion_eq_union, filippovAttractingRegion_eq_empty_of_neg h, empty_union]

/-- If `0 < ν x (f₂ x)` on all of `S`, then the escaping sliding region is empty. -/
theorem filippovEscapingRegion_eq_empty_of_pos {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E}
    (h : ∀ x ∈ S, 0 < ν x (f₂ x)) :
    filippovEscapingRegion S ν f₁ f₂ = ∅ := by
  ext x
  simp only [mem_filippovEscapingRegion_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hx ↦ not_isFilippovEscaping_of_pos (h x hx)

/-- If `0 < ν x (f₂ x)` on all of `S`, then the sliding region coincides with the attracting
region. -/
theorem filippovSlidingRegion_eq_attracting_of_pos {S : Set E} {ν : E → E →ₗ[ℝ] ℝ} {f₁ f₂ : E → E}
    (h : ∀ x ∈ S, 0 < ν x (f₂ x)) :
    filippovSlidingRegion S ν f₁ f₂ = filippovAttractingRegion S ν f₁ f₂ := by
  rw [filippovSlidingRegion_eq_union, filippovEscapingRegion_eq_empty_of_pos h, union_empty]

end SwitchingRegions

section PlanarCoordinates

/-- Explicit `filippovWeight` formula on `ℝ × ℝ` for the horizontal coordinate normal
`LinearMap.fst ℝ ℝ ℝ`. -/
theorem filippovWeight_fst (v₁ v₂ : ℝ × ℝ) :
    filippovWeight (LinearMap.fst ℝ ℝ ℝ) v₁ v₂ = v₂.1 / (v₂.1 - v₁.1) := rfl

/-- Explicit `filippovSlidingVec` formula on `ℝ × ℝ` for `LinearMap.fst ℝ ℝ ℝ` when `v₁.1 ≠ v₂.1`:
the first component vanishes and the second is `(v₂.1 * v₁.2 - v₁.1 * v₂.2) / (v₂.1 - v₁.1)`. -/
theorem filippovSlidingVec_fst {v₁ v₂ : ℝ × ℝ} (h : v₁.1 ≠ v₂.1) :
    filippovSlidingVec (LinearMap.fst ℝ ℝ ℝ) v₁ v₂ =
      (0, (v₂.1 * v₁.2 - v₁.1 * v₂.2) / (v₂.1 - v₁.1)) := by
  have hsub : v₂.1 - v₁.1 ≠ 0 := sub_ne_zero.mpr h.symm
  ext <;> simp only [filippovSlidingVec_def, filippovWeight_fst, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul] <;> field_simp [hsub] <;> ring

/-- Explicit `filippovWeight` formula on `ℝ × ℝ` for the vertical coordinate normal
`LinearMap.snd ℝ ℝ ℝ`. -/
theorem filippovWeight_snd (v₁ v₂ : ℝ × ℝ) :
    filippovWeight (LinearMap.snd ℝ ℝ ℝ) v₁ v₂ = v₂.2 / (v₂.2 - v₁.2) := rfl

/-- Explicit `filippovSlidingVec` formula on `ℝ × ℝ` for `LinearMap.snd ℝ ℝ ℝ` when `v₁.2 ≠ v₂.2`:
the second component vanishes and the first is `(v₂.2 * v₁.1 - v₁.2 * v₂.1) / (v₂.2 - v₁.2)`. -/
theorem filippovSlidingVec_snd {v₁ v₂ : ℝ × ℝ} (h : v₁.2 ≠ v₂.2) :
    filippovSlidingVec (LinearMap.snd ℝ ℝ ℝ) v₁ v₂ =
      ((v₂.2 * v₁.1 - v₁.2 * v₂.1) / (v₂.2 - v₁.2), 0) := by
  have hsub : v₂.2 - v₁.2 ≠ 0 := sub_ne_zero.mpr h.symm
  ext <;> simp only [filippovSlidingVec_def, filippovWeight_snd, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul] <;> field_simp [hsub] <;> ring

end PlanarCoordinates

/-! ### 4. General Piecewise-Smooth Equilibrium Taxonomy -/

section PiecewiseSmoothEquilibria

variable {E ι : Type*} [Zero E]

/-- A *regular equilibrium* of a piecewise-smooth system with indexed regions `R : ι → Set E` and
vector fields `f : ι → E → E` is a point `x` lying in some region `R i` where its own active field
vanishes (`f i x = 0`). -/
def IsRegularEquilibrium (R : ι → Set E) (f : ι → E → E) (x : E) : Prop :=
  ∃ i, x ∈ R i ∧ f i x = 0

theorem isRegularEquilibrium_def (R : ι → Set E) (f : ι → E → E) (x : E) :
    IsRegularEquilibrium R f x = (∃ i, x ∈ R i ∧ f i x = 0) := rfl

@[simp, grind =]
theorem isRegularEquilibrium_iff {R : ι → Set E} {f : ι → E → E} {x : E} :
    IsRegularEquilibrium R f x ↔ ∃ i, x ∈ R i ∧ f i x = 0 := Iff.rfl

/-- A *virtual equilibrium* of a piecewise-smooth system `(R, f)` is a point `x` lying in a region
`R j` at which a *different* subsystem's vector field `f i` (`i ≠ j`) vanishes. -/
def IsVirtualEquilibrium (R : ι → Set E) (f : ι → E → E) (x : E) : Prop :=
  ∃ i j, i ≠ j ∧ x ∈ R j ∧ f i x = 0

theorem isVirtualEquilibrium_def (R : ι → Set E) (f : ι → E → E) (x : E) :
    IsVirtualEquilibrium R f x = (∃ i j, i ≠ j ∧ x ∈ R j ∧ f i x = 0) := rfl

@[simp, grind =]
theorem isVirtualEquilibrium_iff {R : ι → Set E} {f : ι → E → E} {x : E} :
    IsVirtualEquilibrium R f x ↔ ∃ i j, i ≠ j ∧ x ∈ R j ∧ f i x = 0 := Iff.rfl

/-- A *boundary equilibrium* of a piecewise-smooth system with switching boundary `S : Set E` and
indexed vector fields `f : ι → E → E` is a point `x ∈ S` at which at least one subsystem field
vanishes (`∃ i, f i x = 0`). -/
def IsBoundaryEquilibrium (S : Set E) (f : ι → E → E) (x : E) : Prop :=
  x ∈ S ∧ ∃ i, f i x = 0

theorem isBoundaryEquilibrium_def (S : Set E) (f : ι → E → E) (x : E) :
    IsBoundaryEquilibrium S f x = (x ∈ S ∧ ∃ i, f i x = 0) := rfl

@[simp, grind =]
theorem isBoundaryEquilibrium_iff {S : Set E} {f : ι → E → E} {x : E} :
    IsBoundaryEquilibrium S f x ↔ x ∈ S ∧ ∃ i, f i x = 0 := Iff.rfl

/-- If the switching boundary `S` is disjoint from every region `R i`, then a boundary equilibrium
cannot be a regular equilibrium. -/
theorem not_isRegularEquilibrium_of_isBoundaryEquilibrium {R : ι → Set E} {S : Set E}
    {f : ι → E → E} {x : E} (hdisj : ∀ i, Disjoint S (R i))
    (hb : IsBoundaryEquilibrium S f x) : ¬ IsRegularEquilibrium R f x := by
  rintro ⟨i, hxR, _⟩
  exact Set.disjoint_left.mp (hdisj i) hb.1 hxR

/-- If the switching boundary `S` is disjoint from every region `R i`, then a boundary equilibrium
cannot be a virtual equilibrium. -/
theorem not_isVirtualEquilibrium_of_isBoundaryEquilibrium {R : ι → Set E} {S : Set E}
    {f : ι → E → E} {x : E} (hdisj : ∀ i, Disjoint S (R i))
    (hb : IsBoundaryEquilibrium S f x) : ¬ IsVirtualEquilibrium R f x := by
  rintro ⟨_, j, _, hxR, _⟩
  exact Set.disjoint_left.mp (hdisj j) hb.1 hxR

/-- If the regions `R` are pairwise disjoint and at most one subsystem field vanishes at `x`, then a
regular equilibrium at `x` cannot simultaneously be a virtual equilibrium at `x`. -/
theorem not_isVirtualEquilibrium_of_isRegularEquilibrium {R : ι → Set E} {f : ι → E → E} {x : E}
    (hpair : Pairwise (fun i j ↦ Disjoint (R i) (R j)))
    (huniq : ∀ i j, f i x = 0 → f j x = 0 → i = j)
    (hreg : IsRegularEquilibrium R f x) : ¬ IsVirtualEquilibrium R f x := by
  obtain ⟨k, hxk, hfk⟩ := hreg
  rintro ⟨i, j, hij, hxj, hfi⟩
  have hkj : k = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hpair hne) hxk hxj
  have hik : i = k := huniq i k hfi hfk
  exact hij (hik.trans hkj)

/-- Under pairwise disjoint regions `R`, a point `x ∈ R j` with `f i x = 0` is a regular
equilibrium if `i = j` and a virtual equilibrium if `i ≠ j`. -/
theorem isRegular_or_isVirtual_of_mem_region_zero {R : ι → Set E} {f : ι → E → E} {x : E}
    {i j : ι} (hxj : x ∈ R j) (hfi : f i x = 0) :
    IsRegularEquilibrium R f x ∨ IsVirtualEquilibrium R f x := by
  by_cases hij : i = j
  · exact Or.inl ⟨j, hxj, hij ▸ hfi⟩
  · exact Or.inr ⟨i, j, hij, hxj, hfi⟩

end PiecewiseSmoothEquilibria

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ℝ × ℝ` -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses on `ℝ × ℝ` for every pointwise Filippov regime
predicate (`IsFilippovCrossing`, `IsFilippovSliding`, `IsFilippovAttracting`,
`IsFilippovEscaping`, `IsFilippovTangent`). -/
theorem filippov_regime_witnesses :
    let ν : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
    IsFilippovCrossing ν (1, 0) (2, 1) ∧ ¬ IsFilippovCrossing ν (-1, 0) (1, 0) ∧
    IsFilippovSliding ν (-1, 0) (1, 0) ∧ ¬ IsFilippovSliding ν (1, 0) (2, 1) ∧
    IsFilippovAttracting ν (-1, 2) (1, 0) ∧ ¬ IsFilippovAttracting ν (1, 2) (-1, 0) ∧
    IsFilippovEscaping ν (1, 2) (-1, 0) ∧ ¬ IsFilippovEscaping ν (-1, 2) (1, 0) ∧
    IsFilippovTangent ν (0, 1) (2, 0) ∧ ¬ IsFilippovTangent ν (1, 0) (2, 1) := by
  dsimp only
  simp only [isFilippovCrossing_iff, isFilippovSliding_iff, isFilippovAttracting_iff,
    isFilippovEscaping_iff, isFilippovTangent_iff, LinearMap.fst_apply]
  norm_num

/-- Active and negative witnesses on `ℝ × ℝ` for `filippovWeight`, `filippovSlidingVec`, the
switching-manifold regions, and `IsFilippovPseudoEquilibrium`. -/
theorem filippovSlidingVec_and_pseudoEquilibrium_witnesses :
    let S : Set (ℝ × ℝ) := {p | p.1 = 0}
    let ν : ℝ × ℝ → (ℝ × ℝ →ₗ[ℝ] ℝ) := fun _ ↦ LinearMap.fst ℝ ℝ ℝ
    let f₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-1, p.2)
    let f₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, p.2)
    filippovWeight (ν (0, 0)) (f₁ (0, 0)) (f₂ (0, 0)) = (1 / 2 : ℝ) ∧
    filippovSlidingVec (ν (0, 0)) (f₁ (0, 0)) (f₂ (0, 0)) = (0, 0) ∧
    (0, 0) ∈ filippovAttractingRegion S ν f₁ f₂ ∧
    (0, 0) ∉ filippovEscapingRegion S ν f₁ f₂ ∧
    IsFilippovPseudoEquilibrium S ν f₁ f₂ (0, 0) ∧
    ¬ IsFilippovPseudoEquilibrium S ν f₁ f₂ (0, 1) := by
  dsimp only
  have hw : filippovWeight (LinearMap.fst ℝ ℝ ℝ) (-1, (0 : ℝ)) (1, 0) = (1 / 2 : ℝ) := by
    rw [filippovWeight_fst]; norm_num
  have hv0 : filippovSlidingVec (LinearMap.fst ℝ ℝ ℝ) (-1, (0 : ℝ)) (1, 0) = (0, 0) := by
    rw [filippovSlidingVec_fst (by norm_num)]; ext <;> norm_num
  have hv1 : filippovSlidingVec (LinearMap.fst ℝ ℝ ℝ) (-1, (1 : ℝ)) (1, 1) = (0, 1) := by
    rw [filippovSlidingVec_fst (by norm_num)]; ext <;> norm_num
  refine ⟨hw, hv0, ?_, ?_, ?_, ?_⟩
  · simp only [mem_filippovAttractingRegion_iff, Set.mem_ofPred_eq, isFilippovAttracting_iff,
      LinearMap.fst_apply]
    norm_num
  · simp only [mem_filippovEscapingRegion_iff, Set.mem_ofPred_eq, isFilippovEscaping_iff,
      LinearMap.fst_apply]
    norm_num
  · refine ⟨?_, hv0⟩
    simp only [mem_filippovSlidingRegion_iff, Set.mem_ofPred_eq, isFilippovSliding_iff,
      LinearMap.fst_apply]
    norm_num
  · intro h
    have h0 := h.2
    rw [hv1] at h0
    have : (1 : ℝ) = 0 := congrArg Prod.snd h0
    norm_num at this

/-- Positive and negative `[Nontrivial]` witnesses on `ℝ × ℝ` for `IsRegularEquilibrium`,
`IsVirtualEquilibrium`, and `IsBoundaryEquilibrium`. -/
theorem piecewiseSmooth_equilibrium_witnesses :
    let R : Bool → Set (ℝ × ℝ) := fun b ↦ if b then {p | 0 < p.1} else {p | p.1 < 0}
    let S : Set (ℝ × ℝ) := {p | p.1 = 0}
    let f : Bool → ℝ × ℝ → ℝ × ℝ := fun b p ↦
      if b then (p.1 - 1, p.2) else (p.1 - 2, p.2)
    let g : Bool → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ p
    IsRegularEquilibrium R f (1, 0) ∧ ¬ IsRegularEquilibrium R f (2, 0) ∧
    IsVirtualEquilibrium R f (2, 0) ∧ ¬ IsVirtualEquilibrium R f (1, 0) ∧
    IsBoundaryEquilibrium S g (0, 0) ∧ ¬ IsBoundaryEquilibrium S g (1, 0) := by
  dsimp only
  refine ⟨⟨true, by norm_num, by ext <;> norm_num⟩, ?_,
    ⟨false, true, by decide, by norm_num, by ext <;> norm_num⟩, ?_,
    ⟨by norm_num, ⟨true, rfl⟩⟩, ?_⟩
  · rintro ⟨b, hb, hfb⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hb hfb
    · norm_num at hb
    · have : (2 : ℝ) - 1 = 0 := congrArg Prod.fst hfb
      norm_num at this
  · rintro ⟨i, j, hij, hxj, hfi⟩
    cases i <;> cases j
    · exact hij rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hfi
      have : (1 : ℝ) - 2 = 0 := congrArg Prod.fst hfi
      norm_num at this
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hxj
      norm_num at hxj
    · exact hij rfl
  · rintro ⟨hS, _⟩
    norm_num at hS

end Witnesses

end ODE
