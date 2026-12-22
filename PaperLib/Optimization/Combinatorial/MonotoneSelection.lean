/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Ring.Int

/-!
# Topkis–Sundaram Monotone Selection and Comparative Statics

This module develops Topkis–Sundaram monotone comparative statics (Topkis 1978; Sundaram 1996) for
parametric minimization of an objective `F : T → X → K` over a linearly ordered choice space `X`
indexed by a preordered or partially ordered parameter space `T`, verified under standard Lean
axioms:

1. **Antitone and strictly antitone differences**: subset-scoped predicates
   `Optimization.HasAntitoneDifferencesOn` and `Optimization.HasStrictAntitoneDifferencesOn` (with
   global `Set.univ` specializations `Optimization.HasAntitoneDifferences` and
   `Optimization.HasStrictAntitoneDifferences`), together with choice-difference and 2×2
   submodular cross-sum equivalences over ordered abelian groups.
2. **Structural and algebraic closure**: weakening strict to weak antitone differences over partial
   orders, subset monotonicity, pointwise addition, invariance under choice-only and parameter-only
   additive shifts, and separable bilinear subtraction objectives `fun t x ↦ g x - a t * b x`
   (including the direct scalar-parameter specialization `fun r x ↦ g x - r * b x`) over ordered
   and strictly ordered rings.
3. **Topkis–Sundaram comparative statics and finite extremal selections**:
   - **Strong every-selection monotonicity**: under `HasStrictAntitoneDifferencesOn F S D`, if
     `t₁ < t₂` in `S` and `x₁, x₂ ∈ D` minimize `F t₁` and `F t₂` on `D`, then `x₁ ≤ x₂`; hence
     over a partially ordered parameter space `T`, *every* minimizer selection `x : T → X` on `D`
     is `MonotoneOn x S` (`monotoneOn_of_isMinOn_of_hasStrictAntitoneDifferencesOn`).
   - **Sublattice swap inequality and minimizer lattice closure**: under weak
     `HasAntitoneDifferencesOn F S D`, `F t₁ (min x₁ x₂) + F t₂ (max x₁ x₂) ≤ F t₁ x₁ + F t₂ x₂`
     for `t₁ ≤ t₂` in `S` and `x₁, x₂ ∈ D`, so `min x₁ x₂` minimizes `F t₁` and `max x₁ x₂`
     minimizes `F t₂` on `D`.
   - **Finite extremal minimizer selections**: for `D : Finset X`, the finite minimizer set
     `Optimization.argMinFinset` and the least and greatest minimizers `Optimization.minArgMin` and
     `Optimization.maxArgMin` on nonempty `D`, proving `MonotoneOn` of both extremal selections
     under `HasAntitoneDifferencesOn` and `maxArgMin (F t₁) D hD ≤ minArgMin (F t₂) D hD` for
     `t₁ < t₂` under `HasStrictAntitoneDifferencesOn`.
4. **Concrete non-vacuity and hypothesis-sharpness witnesses**: an explicit integer quadratic
   parametric objective `(x : ℤ) ^ 2 - r * (x : ℤ)` on `Finset.Icc (1 : ℕ) 5` exhibiting strict
   discrete jumps, a two-element tie `{1, 2}` at `r = 3` (`minArgMin < maxArgMin`), and exact
   equality `maxArgMin (F 3) = minArgMin (F 4)` across `3 < 4`; sharpness of strict antitone
   differences for arbitrary selections via `F = 0`; and failure of extremal selection monotonicity
   when antitone differences are reversed to isotone differences `F t x = t * x`.

## Main definitions

- `Optimization.HasAntitoneDifferencesOn`, `Optimization.HasStrictAntitoneDifferencesOn`,
  `Optimization.HasAntitoneDifferences`, `Optimization.HasStrictAntitoneDifferences`.
- `Optimization.argMinFinset`, `Optimization.minArgMin`, `Optimization.maxArgMin`.
- `Optimization.quadParametricObj`.

## Main results

- `Optimization.hasAntitoneDifferencesOn_iff_sub_comm`,
  `Optimization.hasAntitoneDifferencesOn_iff_add_le_add`,
  `Optimization.hasStrictAntitoneDifferencesOn_iff_sub_comm`,
  `Optimization.hasStrictAntitoneDifferencesOn_iff_add_lt_add`,
  `Optimization.HasStrictAntitoneDifferencesOn.hasAntitoneDifferencesOn`.
- `Optimization.hasAntitoneDifferencesOn_sub_mul`,
  `Optimization.hasStrictAntitoneDifferencesOn_sub_mul`.
- `Optimization.HasStrictAntitoneDifferencesOn.le_of_isMinOn`,
  `Optimization.monotoneOn_of_isMinOn_of_hasStrictAntitoneDifferencesOn`,
  `Optimization.HasAntitoneDifferencesOn.min_add_max_le`,
  `Optimization.HasAntitoneDifferencesOn.isMinOn_min`,
  `Optimization.HasAntitoneDifferencesOn.isMinOn_max`.
- `Optimization.HasAntitoneDifferencesOn.monotoneOn_minArgMin`,
  `Optimization.HasAntitoneDifferencesOn.monotoneOn_maxArgMin`,
  `Optimization.HasStrictAntitoneDifferencesOn.maxArgMin_le_minArgMin`,
  `Optimization.monotoneOn_of_mem_argMinFinset_of_hasStrictAntitoneDifferencesOn`.

## References

* D. M. Topkis, *Minimizing a submodular function on a lattice*,
  Operations Research **26** (1978), 305–321.
* D. M. Topkis, *Supermodularity and Complementarity*,
  Princeton University Press, 1998.
* R. K. Sundaram, *A First Course in Optimization Theory*,
  Cambridge University Press, 1996, Ch. 10 (Monotone Comparative Statics).
* Royi Jacobovic, Nikki Levering, *Minimizing the externalities variance in a LCFS-PR $M/G/1$
  queue under various constraints*, arXiv:2308.08189 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Antitone and strictly antitone differences -/

section Defs

variable {T X K : Type*} [Preorder T] [Preorder X] [AddCommGroup K] [PartialOrder K]

/-- A parametric objective `F : T → X → K` has *antitone differences* on `S : Set T` and
`D : Set X` if for all `t₁, t₂ ∈ S` with `t₁ ≤ t₂` and all `x₁, x₂ ∈ D` with `x₁ ≤ x₂`, the
parameter increment satisfies `F t₂ x₂ - F t₁ x₂ ≤ F t₂ x₁ - F t₁ x₁`. -/
@[expose]
def HasAntitoneDifferencesOn (F : T → X → K) (S : Set T) (D : Set X) : Prop :=
  ∀ ⦃t₁⦄, t₁ ∈ S → ∀ ⦃t₂⦄, t₂ ∈ S → t₁ ≤ t₂ →
    ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → x₁ ≤ x₂ → F t₂ x₂ - F t₁ x₂ ≤ F t₂ x₁ - F t₁ x₁

/-- Definitional formula for `Optimization.HasAntitoneDifferencesOn`. -/
theorem hasAntitoneDifferencesOn_def (F : T → X → K) (S : Set T) (D : Set X) :
    HasAntitoneDifferencesOn F S D =
      (∀ ⦃t₁⦄, t₁ ∈ S → ∀ ⦃t₂⦄, t₂ ∈ S → t₁ ≤ t₂ →
        ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → x₁ ≤ x₂ →
          F t₂ x₂ - F t₁ x₂ ≤ F t₂ x₁ - F t₁ x₁) := rfl

theorem hasAntitoneDifferencesOn_iff {F : T → X → K} {S : Set T} {D : Set X} :
    HasAntitoneDifferencesOn F S D ↔
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≤ x₂ →
        F t₂ x₂ - F t₁ x₂ ≤ F t₂ x₁ - F t₁ x₁ := Iff.rfl

/-- A parametric objective `F : T → X → K` has *strictly antitone differences* on `S : Set T` and
`D : Set X` if for all `t₁, t₂ ∈ S` with `t₁ < t₂` and all `x₁, x₂ ∈ D` with `x₁ < x₂`, the
parameter increment satisfies `F t₂ x₂ - F t₁ x₂ < F t₂ x₁ - F t₁ x₁`. -/
@[expose]
def HasStrictAntitoneDifferencesOn (F : T → X → K) (S : Set T) (D : Set X) : Prop :=
  ∀ ⦃t₁⦄, t₁ ∈ S → ∀ ⦃t₂⦄, t₂ ∈ S → t₁ < t₂ →
    ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → x₁ < x₂ → F t₂ x₂ - F t₁ x₂ < F t₂ x₁ - F t₁ x₁

/-- Definitional formula for `Optimization.HasStrictAntitoneDifferencesOn`. -/
theorem hasStrictAntitoneDifferencesOn_def (F : T → X → K) (S : Set T) (D : Set X) :
    HasStrictAntitoneDifferencesOn F S D =
      (∀ ⦃t₁⦄, t₁ ∈ S → ∀ ⦃t₂⦄, t₂ ∈ S → t₁ < t₂ →
        ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → x₁ < x₂ →
          F t₂ x₂ - F t₁ x₂ < F t₂ x₁ - F t₁ x₁) := rfl

theorem hasStrictAntitoneDifferencesOn_iff {F : T → X → K} {S : Set T} {D : Set X} :
    HasStrictAntitoneDifferencesOn F S D ↔
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ < t₂ → ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ < x₂ →
        F t₂ x₂ - F t₁ x₂ < F t₂ x₁ - F t₁ x₁ := Iff.rfl

/-- Global antitone differences of `F : T → X → K` across all parameters and choices. -/
@[expose]
def HasAntitoneDifferences (F : T → X → K) : Prop :=
  ∀ ⦃t₁ t₂⦄, t₁ ≤ t₂ → ∀ ⦃x₁ x₂⦄, x₁ ≤ x₂ → F t₂ x₂ - F t₁ x₂ ≤ F t₂ x₁ - F t₁ x₁

/-- Definitional formula for `Optimization.HasAntitoneDifferences`. -/
theorem hasAntitoneDifferences_def (F : T → X → K) :
    HasAntitoneDifferences F =
      (∀ ⦃t₁ t₂⦄, t₁ ≤ t₂ → ∀ ⦃x₁ x₂⦄, x₁ ≤ x₂ → F t₂ x₂ - F t₁ x₂ ≤ F t₂ x₁ - F t₁ x₁) := rfl

theorem hasAntitoneDifferences_iff {F : T → X → K} :
    HasAntitoneDifferences F ↔
      ∀ t₁ t₂, t₁ ≤ t₂ → ∀ x₁ x₂, x₁ ≤ x₂ → F t₂ x₂ - F t₁ x₂ ≤ F t₂ x₁ - F t₁ x₁ := Iff.rfl

/-- Antitone differences on `Set.univ` and `Set.univ` coincide with global
`Optimization.HasAntitoneDifferences`. -/
@[simp, grind =] theorem hasAntitoneDifferencesOn_univ {F : T → X → K} :
    HasAntitoneDifferencesOn F Set.univ Set.univ ↔ HasAntitoneDifferences F := by
  simp [HasAntitoneDifferencesOn, HasAntitoneDifferences]

/-- Global antitone differences restrict to any subsets `S : Set T` and `D : Set X`. -/
theorem HasAntitoneDifferences.hasAntitoneDifferencesOn {F : T → X → K}
    (h : HasAntitoneDifferences F) (S : Set T) (D : Set X) : HasAntitoneDifferencesOn F S D :=
  fun _ _ _ _ ht _ _ _ _ hx ↦ h ht hx

/-- Global strictly antitone differences of `F : T → X → K` across all parameters and choices. -/
@[expose]
def HasStrictAntitoneDifferences (F : T → X → K) : Prop :=
  ∀ ⦃t₁ t₂⦄, t₁ < t₂ → ∀ ⦃x₁ x₂⦄, x₁ < x₂ → F t₂ x₂ - F t₁ x₂ < F t₂ x₁ - F t₁ x₁

/-- Definitional formula for `Optimization.HasStrictAntitoneDifferences`. -/
theorem hasStrictAntitoneDifferences_def (F : T → X → K) :
    HasStrictAntitoneDifferences F =
      (∀ ⦃t₁ t₂⦄, t₁ < t₂ → ∀ ⦃x₁ x₂⦄, x₁ < x₂ → F t₂ x₂ - F t₁ x₂ < F t₂ x₁ - F t₁ x₁) := rfl

theorem hasStrictAntitoneDifferences_iff {F : T → X → K} :
    HasStrictAntitoneDifferences F ↔
      ∀ t₁ t₂, t₁ < t₂ → ∀ x₁ x₂, x₁ < x₂ → F t₂ x₂ - F t₁ x₂ < F t₂ x₁ - F t₁ x₁ := Iff.rfl

/-- Strictly antitone differences on `Set.univ` and `Set.univ` coincide with global
`Optimization.HasStrictAntitoneDifferences`. -/
@[simp, grind =] theorem hasStrictAntitoneDifferencesOn_univ {F : T → X → K} :
    HasStrictAntitoneDifferencesOn F Set.univ Set.univ ↔ HasStrictAntitoneDifferences F := by
  simp [HasStrictAntitoneDifferencesOn, HasStrictAntitoneDifferences]

/-- Global strictly antitone differences restrict to any subsets `S : Set T` and `D : Set X`. -/
theorem HasStrictAntitoneDifferences.hasStrictAntitoneDifferencesOn {F : T → X → K}
    (h : HasStrictAntitoneDifferences F) (S : Set T) (D : Set X) :
    HasStrictAntitoneDifferencesOn F S D :=
  fun _ _ _ _ ht _ _ _ _ hx ↦ h ht hx

/-- Subset monotonicity of `Optimization.HasAntitoneDifferencesOn` in both parameter and choice
domains. -/
theorem HasAntitoneDifferencesOn.mono {F : T → X → K} {S₁ S₂ : Set T} {D₁ D₂ : Set X}
    (h : HasAntitoneDifferencesOn F S₂ D₂) (hS : S₁ ⊆ S₂) (hD : D₁ ⊆ D₂) :
    HasAntitoneDifferencesOn F S₁ D₁ :=
  fun _ ht₁ _ ht₂ ht _ hx₁ _ hx₂ hx ↦ h (hS ht₁) (hS ht₂) ht (hD hx₁) (hD hx₂) hx

/-- Subset monotonicity of `Optimization.HasStrictAntitoneDifferencesOn` in both parameter and
choice domains. -/
theorem HasStrictAntitoneDifferencesOn.mono {F : T → X → K} {S₁ S₂ : Set T} {D₁ D₂ : Set X}
    (h : HasStrictAntitoneDifferencesOn F S₂ D₂) (hS : S₁ ⊆ S₂) (hD : D₁ ⊆ D₂) :
    HasStrictAntitoneDifferencesOn F S₁ D₁ :=
  fun _ ht₁ _ ht₂ ht _ hx₁ _ hx₂ hx ↦ h (hS ht₁) (hS ht₂) ht (hD hx₁) (hD hx₂) hx

/-- Any parameter-independent objective `fun _ x ↦ g x` has antitone differences on all subsets. -/
theorem hasAntitoneDifferencesOn_const_left (g : X → K) (S : Set T) (D : Set X) :
    HasAntitoneDifferencesOn (fun _ x ↦ g x) S D :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ by simp only [sub_self, le_rfl]

/-- Any choice-independent objective `fun t _ ↦ h t` has antitone differences on all subsets. -/
theorem hasAntitoneDifferencesOn_const_right (h : T → K) (S : Set T) (D : Set X) :
    HasAntitoneDifferencesOn (fun t _ ↦ h t) S D :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ le_rfl

/-- Adding a choice-only term `g : X → K` preserves `Optimization.HasAntitoneDifferencesOn`. -/
theorem HasAntitoneDifferencesOn.add_choice {F : T → X → K} {S : Set T} {D : Set X}
    (hF : HasAntitoneDifferencesOn F S D) (g : X → K) :
    HasAntitoneDifferencesOn (fun t x ↦ F t x + g x) S D :=
  fun _ ht₁ _ ht₂ ht _ hx₁ _ hx₂ hx ↦ by
    simpa only [add_sub_add_right_eq_sub] using hF ht₁ ht₂ ht hx₁ hx₂ hx

/-- Adding a choice-only term `g : X → K` preserves
`Optimization.HasStrictAntitoneDifferencesOn`. -/
theorem HasStrictAntitoneDifferencesOn.add_choice {F : T → X → K} {S : Set T} {D : Set X}
    (hF : HasStrictAntitoneDifferencesOn F S D) (g : X → K) :
    HasStrictAntitoneDifferencesOn (fun t x ↦ F t x + g x) S D :=
  fun _ ht₁ _ ht₂ ht _ hx₁ _ hx₂ hx ↦ by
    simpa only [add_sub_add_right_eq_sub] using hF ht₁ ht₂ ht hx₁ hx₂ hx

end Defs

/-! ### Ordered-group equivalences and closure constructors -/

section StrictToWeak

variable {T X K : Type*} [PartialOrder T] [PartialOrder X] [AddCommGroup K] [PartialOrder K]

/-- Over partially ordered parameter and choice spaces, strictly antitone differences on `S` and
`D` imply weak antitone differences on `S` and `D`. -/
theorem HasStrictAntitoneDifferencesOn.hasAntitoneDifferencesOn
    {F : T → X → K} {S : Set T} {D : Set X} (h : HasStrictAntitoneDifferencesOn F S D) :
    HasAntitoneDifferencesOn F S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  rcases ht.eq_or_lt with rfl | hlt_t
  · simp only [sub_self, le_rfl]
  · rcases hx.eq_or_lt with rfl | hlt_x
    · exact le_rfl
    · exact (h ht₁ ht₂ hlt_t hx₁ hx₂ hlt_x).le

/-- Over partially ordered parameter and choice spaces, global strictly antitone differences imply
global weak antitone differences. -/
theorem HasStrictAntitoneDifferences.hasAntitoneDifferences {F : T → X → K}
    (h : HasStrictAntitoneDifferences F) : HasAntitoneDifferences F := by
  rw [← hasAntitoneDifferencesOn_univ]
  exact (h.hasStrictAntitoneDifferencesOn Set.univ Set.univ).hasAntitoneDifferencesOn

end StrictToWeak

section OrderedGroup

variable {T X K : Type*} [Preorder T] [Preorder X] [AddCommGroup K] [PartialOrder K]
  [IsOrderedAddMonoid K]

/-- Over an ordered abelian group, antitone parameter increments
`F t₂ x₂ - F t₁ x₂ ≤ F t₂ x₁ - F t₁ x₁` are equivalent to antitone choice increments
`F t₂ x₂ - F t₂ x₁ ≤ F t₁ x₂ - F t₁ x₁`. -/
theorem hasAntitoneDifferencesOn_iff_sub_comm {F : T → X → K} {S : Set T} {D : Set X} :
    HasAntitoneDifferencesOn F S D ↔
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≤ x₂ →
        F t₂ x₂ - F t₂ x₁ ≤ F t₁ x₂ - F t₁ x₁ := by
  refine forall₄_congr fun t₁ _ t₂ _ ↦ imp_congr_right fun _ ↦
    forall₄_congr fun x₁ _ x₂ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [sub_le_sub_iff, sub_le_sub_iff, add_comm (F t₂ x₁) (F t₁ x₂)]

/-- Over an ordered abelian group, `Optimization.HasAntitoneDifferencesOn` is equivalent to the
2×2 submodular cross-sum inequality `F t₁ x₁ + F t₂ x₂ ≤ F t₁ x₂ + F t₂ x₁`. -/
theorem hasAntitoneDifferencesOn_iff_add_le_add {F : T → X → K} {S : Set T} {D : Set X} :
    HasAntitoneDifferencesOn F S D ↔
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≤ x₂ →
        F t₁ x₁ + F t₂ x₂ ≤ F t₁ x₂ + F t₂ x₁ := by
  refine forall₄_congr fun t₁ _ t₂ _ ↦ imp_congr_right fun _ ↦
    forall₄_congr fun x₁ _ x₂ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [sub_le_sub_iff, add_comm (F t₂ x₂) (F t₁ x₁), add_comm (F t₂ x₁) (F t₁ x₂)]

/-- Over an ordered abelian group, strictly antitone parameter increments
`F t₂ x₂ - F t₁ x₂ < F t₂ x₁ - F t₁ x₁` are equivalent to strictly antitone choice increments
`F t₂ x₂ - F t₂ x₁ < F t₁ x₂ - F t₁ x₁`. -/
theorem hasStrictAntitoneDifferencesOn_iff_sub_comm {F : T → X → K} {S : Set T} {D : Set X} :
    HasStrictAntitoneDifferencesOn F S D ↔
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ < t₂ → ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ < x₂ →
        F t₂ x₂ - F t₂ x₁ < F t₁ x₂ - F t₁ x₁ := by
  refine forall₄_congr fun t₁ _ t₂ _ ↦ imp_congr_right fun _ ↦
    forall₄_congr fun x₁ _ x₂ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [sub_lt_sub_iff, sub_lt_sub_iff, add_comm (F t₂ x₁) (F t₁ x₂)]

/-- Over an ordered abelian group, `Optimization.HasStrictAntitoneDifferencesOn` is equivalent to
the strict 2×2 submodular cross-sum inequality `F t₁ x₁ + F t₂ x₂ < F t₁ x₂ + F t₂ x₁`. -/
theorem hasStrictAntitoneDifferencesOn_iff_add_lt_add {F : T → X → K} {S : Set T} {D : Set X} :
    HasStrictAntitoneDifferencesOn F S D ↔
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ < t₂ → ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ < x₂ →
        F t₁ x₁ + F t₂ x₂ < F t₁ x₂ + F t₂ x₁ := by
  refine forall₄_congr fun t₁ _ t₂ _ ↦ imp_congr_right fun _ ↦
    forall₄_congr fun x₁ _ x₂ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [sub_lt_sub_iff, add_comm (F t₂ x₂) (F t₁ x₁), add_comm (F t₂ x₁) (F t₁ x₂)]

/-- Pointwise sum of two objectives with antitone differences on `S` and `D`. -/
theorem HasAntitoneDifferencesOn.add {F₁ F₂ : T → X → K} {S : Set T} {D : Set X}
    (h₁ : HasAntitoneDifferencesOn F₁ S D) (h₂ : HasAntitoneDifferencesOn F₂ S D) :
    HasAntitoneDifferencesOn (F₁ + F₂) S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  simpa only [Pi.add_apply, add_sub_add_comm] using
    add_le_add (h₁ ht₁ ht₂ ht hx₁ hx₂ hx) (h₂ ht₁ ht₂ ht hx₁ hx₂ hx)

/-- Pointwise sum of two objectives with strictly antitone differences on `S` and `D`. -/
theorem HasStrictAntitoneDifferencesOn.add {F₁ F₂ : T → X → K} {S : Set T} {D : Set X}
    (h₁ : HasStrictAntitoneDifferencesOn F₁ S D) (h₂ : HasStrictAntitoneDifferencesOn F₂ S D) :
    HasStrictAntitoneDifferencesOn (F₁ + F₂) S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  simpa only [Pi.add_apply, add_sub_add_comm] using
    add_lt_add (h₁ ht₁ ht₂ ht hx₁ hx₂ hx) (h₂ ht₁ ht₂ ht hx₁ hx₂ hx)

/-- Adding an objective with weak antitone differences to one with strictly antitone differences
preserves strictly antitone differences. -/
theorem HasStrictAntitoneDifferencesOn.add_of_hasAntitoneDifferencesOn
    {F₁ F₂ : T → X → K} {S : Set T} {D : Set X}
    (h₁ : HasStrictAntitoneDifferencesOn F₁ S D) (h₂ : HasAntitoneDifferencesOn F₂ S D) :
    HasStrictAntitoneDifferencesOn (F₁ + F₂) S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  simpa only [Pi.add_apply, add_sub_add_comm] using
    add_lt_add_of_lt_of_le (h₁ ht₁ ht₂ ht hx₁ hx₂ hx) (h₂ ht₁ ht₂ ht.le hx₁ hx₂ hx.le)

/-- Adding an objective with strictly antitone differences to one with weak antitone differences
yields strictly antitone differences. -/
theorem HasAntitoneDifferencesOn.add_of_hasStrictAntitoneDifferencesOn
    {F₁ F₂ : T → X → K} {S : Set T} {D : Set X}
    (h₁ : HasAntitoneDifferencesOn F₁ S D) (h₂ : HasStrictAntitoneDifferencesOn F₂ S D) :
    HasStrictAntitoneDifferencesOn (F₁ + F₂) S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  simpa only [Pi.add_apply, add_sub_add_comm] using
    add_lt_add_of_le_of_lt (h₁ ht₁ ht₂ ht.le hx₁ hx₂ hx.le) (h₂ ht₁ ht₂ ht hx₁ hx₂ hx)

/-- Adding a parameter-only term `h : T → K` preserves `Optimization.HasAntitoneDifferencesOn`. -/
theorem HasAntitoneDifferencesOn.add_param {F : T → X → K} {S : Set T} {D : Set X}
    (hF : HasAntitoneDifferencesOn F S D) (h : T → K) :
    HasAntitoneDifferencesOn (fun t x ↦ F t x + h t) S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  simpa only [add_sub_add_comm] using
    add_le_add_left (hF ht₁ ht₂ ht hx₁ hx₂ hx) (h t₂ - h t₁)

/-- Adding a parameter-only term `h : T → K` preserves
`Optimization.HasStrictAntitoneDifferencesOn`. -/
theorem HasStrictAntitoneDifferencesOn.add_param {F : T → X → K} {S : Set T} {D : Set X}
    (hF : HasStrictAntitoneDifferencesOn F S D) (h : T → K) :
    HasStrictAntitoneDifferencesOn (fun t x ↦ F t x + h t) S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  simpa only [add_sub_add_comm] using
    add_lt_add_left (hF ht₁ ht₂ ht hx₁ hx₂ hx) (h t₂ - h t₁)

end OrderedGroup

/-! ### Separable bilinear subtraction constructors -/

section OrderedRing

private lemma sub_mul_diff_eq {T X R : Type*} [Ring R] (g : X → R) (a : T → R) (b : X → R)
    (t₁ t₂ : T) (x₁ x₂ : X) :
    ((g x₁ - a t₂ * b x₁) - (g x₁ - a t₁ * b x₁)) -
      ((g x₂ - a t₂ * b x₂) - (g x₂ - a t₁ * b x₂)) =
      (a t₂ - a t₁) * (b x₂ - b x₁) := by
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, ← sub_mul, ← sub_mul, ← mul_sub,
    ← neg_sub (a t₂) (a t₁), ← neg_sub (b x₂) (b x₁), neg_mul_neg]

section WeakOrderedRing

variable {T X R : Type*} [Preorder T] [Preorder X] [Ring R] [PartialOrder R] [IsOrderedRing R]

/-- Over an ordered ring `R`, if `a : T → R` is monotone on `S` and `b : X → R` is monotone on `D`,
then `fun t x ↦ g x - a t * b x` has antitone differences on `S` and `D` for any `g : X → R`. -/
theorem hasAntitoneDifferencesOn_sub_mul {a : T → R} {b : X → R} {S : Set T} {D : Set X}
    (ha : MonotoneOn a S) (hb : MonotoneOn b D) (g : X → R) :
    HasAntitoneDifferencesOn (fun t x ↦ g x - a t * b x) S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  rw [← sub_nonneg, sub_mul_diff_eq]
  exact mul_nonneg (sub_nonneg.mpr (ha ht₁ ht₂ ht)) (sub_nonneg.mpr (hb hx₁ hx₂ hx))

/-- Over an ordered ring `R`, if `a : T → R` and `b : X → R` are monotone, then
`fun t x ↦ g x - a t * b x` has global antitone differences for any `g : X → R`. -/
theorem hasAntitoneDifferences_sub_mul {a : T → R} {b : X → R}
    (ha : Monotone a) (hb : Monotone b) (g : X → R) :
    HasAntitoneDifferences (fun t x ↦ g x - a t * b x) := by
  rw [← hasAntitoneDifferencesOn_univ]
  exact hasAntitoneDifferencesOn_sub_mul (ha.monotoneOn Set.univ) (hb.monotoneOn Set.univ) g

/-- Over an ordered ring `R`, if `a : T → R` is monotone on `S` and `b : X → R` is monotone on `D`,
then `fun t x ↦ -(a t * b x)` has antitone differences on `S` and `D`. -/
theorem hasAntitoneDifferencesOn_neg_mul {a : T → R} {b : X → R} {S : Set T} {D : Set X}
    (ha : MonotoneOn a S) (hb : MonotoneOn b D) :
    HasAntitoneDifferencesOn (fun t x ↦ -(a t * b x)) S D := by
  simpa only [zero_sub] using hasAntitoneDifferencesOn_sub_mul ha hb fun _ ↦ 0

/-- Direct scalar-parameter specialization (`a = id`): over an ordered ring `R`, if `b : X → R` is
monotone on `D`, then `fun r x ↦ g x - r * b x` has antitone differences on any `S : Set R` and
`D`. -/
theorem hasAntitoneDifferencesOn_sub_id_mul (S : Set R) {b : X → R} {D : Set X}
    (hb : MonotoneOn b D) (g : X → R) :
    HasAntitoneDifferencesOn (fun r x ↦ g x - r * b x) S D :=
  hasAntitoneDifferencesOn_sub_mul monotoneOn_id hb g

/-- Global scalar-parameter specialization (`a = id`): over an ordered ring `R`, if `b : X → R` is
monotone, then `fun r x ↦ g x - r * b x` has global antitone differences. -/
theorem hasAntitoneDifferences_sub_id_mul {b : X → R} (hb : Monotone b) (g : X → R) :
    HasAntitoneDifferences (fun r x ↦ g x - r * b x) :=
  hasAntitoneDifferences_sub_mul monotone_id hb g

end WeakOrderedRing

section StrictOrderedRing

variable {T X R : Type*} [Preorder T] [Preorder X] [Ring R] [PartialOrder R]
  [IsStrictOrderedRing R]

/-- Over a strictly ordered ring `R`, if `a : T → R` is strictly monotone on `S` and `b : X → R`
is strictly monotone on `D`, then `fun t x ↦ g x - a t * b x` has strictly antitone differences on
`S` and `D` for any `g : X → R`. -/
theorem hasStrictAntitoneDifferencesOn_sub_mul {a : T → R} {b : X → R} {S : Set T} {D : Set X}
    (ha : StrictMonoOn a S) (hb : StrictMonoOn b D) (g : X → R) :
    HasStrictAntitoneDifferencesOn (fun t x ↦ g x - a t * b x) S D := by
  intro t₁ ht₁ t₂ ht₂ ht x₁ hx₁ x₂ hx₂ hx
  rw [← sub_pos, sub_mul_diff_eq]
  exact mul_pos (sub_pos.mpr (ha ht₁ ht₂ ht)) (sub_pos.mpr (hb hx₁ hx₂ hx))

/-- Over a strictly ordered ring `R`, if `a : T → R` and `b : X → R` are strictly monotone, then
`fun t x ↦ g x - a t * b x` has global strictly antitone differences for any `g : X → R`. -/
theorem hasStrictAntitoneDifferences_sub_mul {a : T → R} {b : X → R}
    (ha : StrictMono a) (hb : StrictMono b) (g : X → R) :
    HasStrictAntitoneDifferences (fun t x ↦ g x - a t * b x) := by
  rw [← hasStrictAntitoneDifferencesOn_univ]
  exact hasStrictAntitoneDifferencesOn_sub_mul
    (ha.strictMonoOn Set.univ) (hb.strictMonoOn Set.univ) g

/-- Over a strictly ordered ring `R`, if `a : T → R` is strictly monotone on `S` and `b : X → R`
is strictly monotone on `D`, then `fun t x ↦ -(a t * b x)` has strictly antitone differences on `S`
and `D`. -/
theorem hasStrictAntitoneDifferencesOn_neg_mul {a : T → R} {b : X → R} {S : Set T} {D : Set X}
    (ha : StrictMonoOn a S) (hb : StrictMonoOn b D) :
    HasStrictAntitoneDifferencesOn (fun t x ↦ -(a t * b x)) S D := by
  simpa only [zero_sub] using hasStrictAntitoneDifferencesOn_sub_mul ha hb fun _ ↦ 0

/-- Direct scalar-parameter specialization (`a = id`): over a strictly ordered ring `R`, if
`b : X → R` is strictly monotone on `D`, then `fun r x ↦ g x - r * b x` has strictly antitone
differences on any `S : Set R` and `D`. -/
theorem hasStrictAntitoneDifferencesOn_sub_id_mul (S : Set R) {b : X → R} {D : Set X}
    (hb : StrictMonoOn b D) (g : X → R) :
    HasStrictAntitoneDifferencesOn (fun r x ↦ g x - r * b x) S D :=
  hasStrictAntitoneDifferencesOn_sub_mul strictMonoOn_id hb g

/-- Global scalar-parameter specialization (`a = id`): over a strictly ordered ring `R`, if
`b : X → R` is strictly monotone, then `fun r x ↦ g x - r * b x` has global strictly antitone
differences. -/
theorem hasStrictAntitoneDifferences_sub_id_mul {b : X → R} (hb : StrictMono b) (g : X → R) :
    HasStrictAntitoneDifferences (fun r x ↦ g x - r * b x) :=
  hasStrictAntitoneDifferences_sub_mul strictMono_id hb g

end StrictOrderedRing

end OrderedRing

/-! ### Sundaram strong every-selection monotonicity and Topkis swap inequality -/

section ComparativeStaticsPreorder

variable {T X K : Type*} [Preorder T] [LinearOrder X] [AddCommGroup K] [PartialOrder K]
  [IsOrderedAddMonoid K]

/-- **Sundaram's Strict Monotone Selection Inequality**: if `F` has strictly antitone differences
on `S` and `D`, `t₁ < t₂` in `S`, and `x₁, x₂ ∈ D` minimize `F t₁` and `F t₂` on `D`, then
`x₁ ≤ x₂`. -/
theorem HasStrictAntitoneDifferencesOn.le_of_isMinOn {F : T → X → K} {S : Set T} {D : Set X}
    (hF : HasStrictAntitoneDifferencesOn F S D) {t₁ t₂ : T} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (ht : t₁ < t₂) {x₁ x₂ : X} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hmin₁ : IsMinOn (F t₁) D x₁) (hmin₂ : IsMinOn (F t₂) D x₂) : x₁ ≤ x₂ := by
  by_contra hnot
  have hstrict := hF ht₁ ht₂ ht hx₂ hx₁ (lt_of_not_ge hnot)
  have hle := sub_le_sub (isMinOn_iff.mp hmin₂ x₁ hx₁) (isMinOn_iff.mp hmin₁ x₂ hx₂)
  exact (hstrict.trans_le hle).false

/-- Global form of `Optimization.HasStrictAntitoneDifferencesOn.le_of_isMinOn` for unconstrained
minimizers on `D`. -/
theorem HasStrictAntitoneDifferences.le_of_isMinOn {F : T → X → K} {D : Set X}
    (hF : HasStrictAntitoneDifferences F) {t₁ t₂ : T} (ht : t₁ < t₂) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (hmin₁ : IsMinOn (F t₁) D x₁)
    (hmin₂ : IsMinOn (F t₂) D x₂) : x₁ ≤ x₂ :=
  (hF.hasStrictAntitoneDifferencesOn Set.univ D).le_of_isMinOn
    (Set.mem_univ t₁) (Set.mem_univ t₂) ht hx₁ hx₂ hmin₁ hmin₂

/-- **Topkis Sublattice Swap Inequality**: over a linearly ordered choice space `X`, if `F` has
antitone differences on `S` and `D`, `t₁ ≤ t₂` in `S`, and `x₁, x₂ ∈ D`, then
`F t₁ (min x₁ x₂) + F t₂ (max x₁ x₂) ≤ F t₁ x₁ + F t₂ x₂`. -/
theorem HasAntitoneDifferencesOn.min_add_max_le {F : T → X → K} {S : Set T} {D : Set X}
    (hF : HasAntitoneDifferencesOn F S D) {t₁ t₂ : T} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (ht : t₁ ≤ t₂) {x₁ x₂ : X} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) :
    F t₁ (min x₁ x₂) + F t₂ (max x₁ x₂) ≤ F t₁ x₁ + F t₂ x₂ := by
  rcases le_total x₁ x₂ with hx | hx
  · rw [min_eq_left hx, max_eq_right hx]
  · rw [min_eq_right hx, max_eq_left hx]
    exact hasAntitoneDifferencesOn_iff_add_le_add.mp hF t₁ ht₁ t₂ ht₂ ht x₂ hx₂ x₁ hx₁ hx

/-- Under `Optimization.HasAntitoneDifferencesOn`, if `x₁ ∈ D` minimizes `F t₁` on `D` and
`x₂ ∈ D` minimizes `F t₂` on `D` for `t₁ ≤ t₂` in `S`, then `min x₁ x₂` also minimizes `F t₁`
on `D`. -/
theorem HasAntitoneDifferencesOn.isMinOn_min {F : T → X → K} {S : Set T} {D : Set X}
    (hF : HasAntitoneDifferencesOn F S D) {t₁ t₂ : T} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (ht : t₁ ≤ t₂) {x₁ x₂ : X} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hmin₁ : IsMinOn (F t₁) D x₁) (hmin₂ : IsMinOn (F t₂) D x₂) :
    IsMinOn (F t₁) D (min x₁ x₂) := by
  have hle₂ : F t₂ x₂ ≤ F t₂ (max x₁ x₂) := isMinOn_iff.mp hmin₂ _ (max_rec' (· ∈ D) hx₁ hx₂)
  have hle₁ : F t₁ (min x₁ x₂) ≤ F t₁ x₁ := le_of_add_le_add_right <|
    (add_le_add_right hle₂ (F t₁ (min x₁ x₂))).trans (hF.min_add_max_le ht₁ ht₂ ht hx₁ hx₂)
  exact isMinOn_iff.mpr fun y hy ↦ hle₁.trans (isMinOn_iff.mp hmin₁ y hy)

/-- Under `Optimization.HasAntitoneDifferencesOn`, if `x₁ ∈ D` minimizes `F t₁` on `D` and
`x₂ ∈ D` minimizes `F t₂` on `D` for `t₁ ≤ t₂` in `S`, then `max x₁ x₂` also minimizes `F t₂`
on `D`. -/
theorem HasAntitoneDifferencesOn.isMinOn_max {F : T → X → K} {S : Set T} {D : Set X}
    (hF : HasAntitoneDifferencesOn F S D) {t₁ t₂ : T} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (ht : t₁ ≤ t₂) {x₁ x₂ : X} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hmin₁ : IsMinOn (F t₁) D x₁) (hmin₂ : IsMinOn (F t₂) D x₂) :
    IsMinOn (F t₂) D (max x₁ x₂) := by
  have hle₁ : F t₁ x₁ ≤ F t₁ (min x₁ x₂) := isMinOn_iff.mp hmin₁ _ (min_rec' (· ∈ D) hx₁ hx₂)
  have hle₂ : F t₂ (max x₁ x₂) ≤ F t₂ x₂ := le_of_add_le_add_left <|
    (add_le_add_left hle₁ (F t₂ (max x₁ x₂))).trans (hF.min_add_max_le ht₁ ht₂ ht hx₁ hx₂)
  exact isMinOn_iff.mpr fun y hy ↦ hle₂.trans (isMinOn_iff.mp hmin₂ y hy)

end ComparativeStaticsPreorder

section ComparativeStaticsPartialOrder

variable {T X K : Type*} [PartialOrder T] [LinearOrder X] [AddCommGroup K] [PartialOrder K]
  [IsOrderedAddMonoid K]

/-- **Every-Selection Monotonicity**: over a partially ordered parameter space `T` and linearly
ordered choice space `X`, if `F` has strictly antitone differences on `S` and `D`, then *every*
minimizer selection `x : T → X` satisfying `x t ∈ D` and `IsMinOn (F t) D (x t)` for `t ∈ S` is
monotone on `S`. -/
theorem monotoneOn_of_isMinOn_of_hasStrictAntitoneDifferencesOn
    {F : T → X → K} {S : Set T} {D : Set X} {x : T → X}
    (hF : HasStrictAntitoneDifferencesOn F S D)
    (hx : ∀ t ∈ S, x t ∈ D ∧ IsMinOn (F t) D (x t)) : MonotoneOn x S := by
  intro t₁ ht₁ t₂ ht₂ ht
  rcases ht.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hF.le_of_isMinOn ht₁ ht₂ hlt (hx t₁ ht₁).1 (hx t₂ ht₂).1 (hx t₁ ht₁).2 (hx t₂ ht₂).2

/-- Global version of `Optimization.monotoneOn_of_isMinOn_of_hasStrictAntitoneDifferencesOn`. -/
theorem monotone_of_isMinOn_of_hasStrictAntitoneDifferences
    {F : T → X → K} {D : Set X} {x : T → X}
    (hF : HasStrictAntitoneDifferences F)
    (hx : ∀ t, x t ∈ D ∧ IsMinOn (F t) D (x t)) : Monotone x := by
  rw [← monotoneOn_univ]
  exact monotoneOn_of_isMinOn_of_hasStrictAntitoneDifferencesOn
    (hF.hasStrictAntitoneDifferencesOn Set.univ D) fun t _ ↦ hx t

end ComparativeStaticsPartialOrder

/-! ### Finite minimizer sets and extremal minimizer selections -/

section ArgMinFinsetPreorder

variable {X K : Type*} [Preorder K]

/-- The finite set of minimizers `{x ∈ D | IsMinOn f (D : Set X) x}` of `f : X → K` over
`D : Finset X`. -/
@[expose]
noncomputable def argMinFinset (f : X → K) (D : Finset X) : Finset X := by
  classical exact D.filter fun x ↦ IsMinOn f (D : Set X) x

/-- Definitional formula for `Optimization.argMinFinset`. -/
theorem argMinFinset_def (f : X → K) (D : Finset X) :
    argMinFinset f D = (by classical exact D.filter fun x ↦ IsMinOn f (D : Set X) x) := rfl

@[simp, grind =]
theorem mem_argMinFinset_iff {f : X → K} {D : Finset X} {x : X} :
    x ∈ argMinFinset f D ↔ x ∈ D ∧ IsMinOn f (D : Set X) x := by
  classical simp [argMinFinset_def]

/-- Every element of `Optimization.argMinFinset f D` belongs to `D`. -/
theorem argMinFinset_subset (f : X → K) (D : Finset X) : argMinFinset f D ⊆ D :=
  fun _ hx ↦ (mem_argMinFinset_iff.mp hx).1

@[simp]
theorem argMinFinset_empty (f : X → K) : argMinFinset f ∅ = ∅ := by ext x; simp

@[simp]
theorem argMinFinset_singleton (f : X → K) (x : X) : argMinFinset f {x} = {x} := by
  ext y
  simp only [mem_argMinFinset_iff, Finset.mem_singleton, Finset.coe_singleton, isMinOn_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun z hz ↦ by rw [hy, hz]⟩⟩

/-- If `x₀ ∈ D` strictly dominates every other candidate (`∀ y ∈ D, y ≠ x₀ → f x₀ < f y`), then
`Optimization.argMinFinset f D = {x₀}`. -/
theorem argMinFinset_eq_singleton_of_forall_lt {f : X → K} {D : Finset X} {x₀ : X}
    (hx₀ : x₀ ∈ D) (hlt : ∀ y ∈ D, y ≠ x₀ → f x₀ < f y) :
    argMinFinset f D = {x₀} := by
  ext y
  simp only [mem_argMinFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hyD, hyMin⟩ ↦ by_contra fun hne ↦ ?_, ?_⟩
  · exact (hlt y hyD hne).not_ge (isMinOn_iff.mp hyMin x₀ (Finset.mem_coe.mpr hx₀))
  · rintro rfl
    refine ⟨hx₀, isMinOn_iff.mpr fun z hz ↦ ?_⟩
    by_cases hzy : z = y
    · rw [hzy]
    · exact (hlt z (Finset.mem_coe.mp hz) hzy).le

end ArgMinFinsetPreorder

section ArgMinFinsetLinearOrderCodomain

variable {X K : Type*} [LinearOrder K]

/-- Over a linearly ordered codomain `K`, every nonempty finite set `D : Finset X` admits at least
one minimizer of `f : X → K`. -/
theorem argMinFinset_nonempty (f : X → K) {D : Finset X} (hD : D.Nonempty) :
    (argMinFinset f D).Nonempty := by
  obtain ⟨x, hxD, hmin⟩ := Finset.exists_min_image D f hD
  exact ⟨x, mem_argMinFinset_iff.mpr
    ⟨hxD, isMinOn_iff.mpr fun y hy ↦ hmin y (Finset.mem_coe.mp hy)⟩⟩

@[simp]
theorem argMinFinset_nonempty_iff {f : X → K} {D : Finset X} :
    (argMinFinset f D).Nonempty ↔ D.Nonempty :=
  ⟨fun h ↦ h.mono (argMinFinset_subset f D), argMinFinset_nonempty f⟩

end ArgMinFinsetLinearOrderCodomain

section ExtremalArgMin

variable {X K : Type*} [LinearOrder X] [LinearOrder K]

/-- The least minimizer `min (argMinFinset f D)` of `f : X → K` on a nonempty finite choice set
`D : Finset X`. -/
@[expose]
noncomputable def minArgMin (f : X → K) (D : Finset X) (hD : D.Nonempty) : X :=
  (argMinFinset f D).min' (argMinFinset_nonempty f hD)

/-- Definitional formula for `Optimization.minArgMin`. -/
theorem minArgMin_def (f : X → K) (D : Finset X) (hD : D.Nonempty) :
    minArgMin f D hD = (argMinFinset f D).min' (argMinFinset_nonempty f hD) := rfl

/-- The greatest minimizer `max (argMinFinset f D)` of `f : X → K` on a nonempty finite choice set
`D : Finset X`. -/
@[expose]
noncomputable def maxArgMin (f : X → K) (D : Finset X) (hD : D.Nonempty) : X :=
  (argMinFinset f D).max' (argMinFinset_nonempty f hD)

/-- Definitional formula for `Optimization.maxArgMin`. -/
theorem maxArgMin_def (f : X → K) (D : Finset X) (hD : D.Nonempty) :
    maxArgMin f D hD = (argMinFinset f D).max' (argMinFinset_nonempty f hD) := rfl

/-- `Optimization.minArgMin f D hD` belongs to `Optimization.argMinFinset f D`. -/
theorem minArgMin_mem_argMinFinset (f : X → K) (D : Finset X) (hD : D.Nonempty) :
    minArgMin f D hD ∈ argMinFinset f D :=
  Finset.min'_mem (argMinFinset f D) (argMinFinset_nonempty f hD)

/-- `Optimization.minArgMin f D hD` belongs to `D`. -/
theorem minArgMin_mem (f : X → K) (D : Finset X) (hD : D.Nonempty) : minArgMin f D hD ∈ D :=
  (mem_argMinFinset_iff.mp (minArgMin_mem_argMinFinset f D hD)).1

/-- `Optimization.minArgMin f D hD` minimizes `f` on `(D : Set X)`. -/
theorem isMinOn_minArgMin (f : X → K) (D : Finset X) (hD : D.Nonempty) :
    IsMinOn f (D : Set X) (minArgMin f D hD) :=
  (mem_argMinFinset_iff.mp (minArgMin_mem_argMinFinset f D hD)).2

/-- `Optimization.minArgMin f D hD` is bounded above by every member of `argMinFinset f D`. -/
theorem minArgMin_le_of_mem_argMinFinset {f : X → K} {D : Finset X} (hD : D.Nonempty) {x : X}
    (hx : x ∈ argMinFinset f D) : minArgMin f D hD ≤ x :=
  Finset.min'_le (argMinFinset f D) x hx

/-- `Optimization.minArgMin f D hD` is the least minimizer of `f` on `D`. -/
theorem minArgMin_le_of_isMinOn {f : X → K} {D : Finset X} (hD : D.Nonempty) {x : X}
    (hxD : x ∈ D) (hmin : IsMinOn f (D : Set X) x) : minArgMin f D hD ≤ x :=
  minArgMin_le_of_mem_argMinFinset hD (mem_argMinFinset_iff.mpr ⟨hxD, hmin⟩)

/-- `Optimization.maxArgMin f D hD` belongs to `Optimization.argMinFinset f D`. -/
theorem maxArgMin_mem_argMinFinset (f : X → K) (D : Finset X) (hD : D.Nonempty) :
    maxArgMin f D hD ∈ argMinFinset f D :=
  Finset.max'_mem (argMinFinset f D) (argMinFinset_nonempty f hD)

/-- `Optimization.maxArgMin f D hD` belongs to `D`. -/
theorem maxArgMin_mem (f : X → K) (D : Finset X) (hD : D.Nonempty) : maxArgMin f D hD ∈ D :=
  (mem_argMinFinset_iff.mp (maxArgMin_mem_argMinFinset f D hD)).1

/-- `Optimization.maxArgMin f D hD` minimizes `f` on `(D : Set X)`. -/
theorem isMinOn_maxArgMin (f : X → K) (D : Finset X) (hD : D.Nonempty) :
    IsMinOn f (D : Set X) (maxArgMin f D hD) :=
  (mem_argMinFinset_iff.mp (maxArgMin_mem_argMinFinset f D hD)).2

/-- Every member of `argMinFinset f D` is bounded above by `Optimization.maxArgMin f D hD`. -/
theorem le_maxArgMin_of_mem_argMinFinset {f : X → K} {D : Finset X} (hD : D.Nonempty) {x : X}
    (hx : x ∈ argMinFinset f D) : x ≤ maxArgMin f D hD :=
  Finset.le_max' (argMinFinset f D) x hx

/-- `Optimization.maxArgMin f D hD` is the greatest minimizer of `f` on `D`. -/
theorem le_maxArgMin_of_isMinOn {f : X → K} {D : Finset X} (hD : D.Nonempty) {x : X}
    (hxD : x ∈ D) (hmin : IsMinOn f (D : Set X) x) : x ≤ maxArgMin f D hD :=
  le_maxArgMin_of_mem_argMinFinset hD (mem_argMinFinset_iff.mpr ⟨hxD, hmin⟩)

/-- The least minimizer never exceeds the greatest minimizer:
`minArgMin f D hD ≤ maxArgMin f D hD`. -/
theorem minArgMin_le_maxArgMin (f : X → K) (D : Finset X) (hD : D.Nonempty) :
    minArgMin f D hD ≤ maxArgMin f D hD :=
  minArgMin_le_of_mem_argMinFinset hD (maxArgMin_mem_argMinFinset f D hD)

/-- When `argMinFinset f D = {x₀}`, `minArgMin f D hD = x₀`. -/
theorem minArgMin_eq_of_argMinFinset_eq_singleton {f : X → K} {D : Finset X} (hD : D.Nonempty)
    {x₀ : X} (h : argMinFinset f D = {x₀}) : minArgMin f D hD = x₀ :=
  Finset.mem_singleton.mp (h ▸ minArgMin_mem_argMinFinset f D hD)

/-- When `argMinFinset f D = {x₀}`, `maxArgMin f D hD = x₀`. -/
theorem maxArgMin_eq_of_argMinFinset_eq_singleton {f : X → K} {D : Finset X} (hD : D.Nonempty)
    {x₀ : X} (h : argMinFinset f D = {x₀}) : maxArgMin f D hD = x₀ :=
  Finset.mem_singleton.mp (h ▸ maxArgMin_mem_argMinFinset f D hD)

end ExtremalArgMin

section TopkisExtremalComparativeStatics

variable {T X K : Type*} [Preorder T] [LinearOrder X] [AddCommGroup K] [LinearOrder K]
  [IsOrderedAddMonoid K]

/-- **Topkis Smallest-Minimizer Monotonicity**: if `F` has weak antitone differences on `S` and
`(D : Set X)`, then the least minimizer `t ↦ minArgMin (F t) D hD` is monotone on `S`. -/
theorem HasAntitoneDifferencesOn.monotoneOn_minArgMin {F : T → X → K} {S : Set T}
    {D : Finset X} (hD : D.Nonempty) (hF : HasAntitoneDifferencesOn F S (D : Set X)) :
    MonotoneOn (fun t ↦ minArgMin (F t) D hD) S := by
  intro t₁ ht₁ t₂ ht₂ ht
  set x₁ := minArgMin (F t₁) D hD
  set x₂ := minArgMin (F t₂) D hD
  have hminD : min x₁ x₂ ∈ D :=
    min_rec' (· ∈ D) (minArgMin_mem (F t₁) D hD) (minArgMin_mem (F t₂) D hD)
  have hmin₁ : IsMinOn (F t₁) (D : Set X) (min x₁ x₂) :=
    hF.isMinOn_min ht₁ ht₂ ht (Finset.mem_coe.mpr (minArgMin_mem (F t₁) D hD))
      (Finset.mem_coe.mpr (minArgMin_mem (F t₂) D hD))
      (isMinOn_minArgMin (F t₁) D hD) (isMinOn_minArgMin (F t₂) D hD)
  exact (minArgMin_le_of_isMinOn hD hminD hmin₁).trans (min_le_right x₁ x₂)

/-- **Topkis Largest-Minimizer Monotonicity**: if `F` has weak antitone differences on `S` and
`(D : Set X)`, then the greatest minimizer `t ↦ maxArgMin (F t) D hD` is monotone on `S`. -/
theorem HasAntitoneDifferencesOn.monotoneOn_maxArgMin {F : T → X → K} {S : Set T}
    {D : Finset X} (hD : D.Nonempty) (hF : HasAntitoneDifferencesOn F S (D : Set X)) :
    MonotoneOn (fun t ↦ maxArgMin (F t) D hD) S := by
  intro t₁ ht₁ t₂ ht₂ ht
  set y₁ := maxArgMin (F t₁) D hD
  set y₂ := maxArgMin (F t₂) D hD
  have hmaxD : max y₁ y₂ ∈ D :=
    max_rec' (· ∈ D) (maxArgMin_mem (F t₁) D hD) (maxArgMin_mem (F t₂) D hD)
  have hmin₂ : IsMinOn (F t₂) (D : Set X) (max y₁ y₂) :=
    hF.isMinOn_max ht₁ ht₂ ht (Finset.mem_coe.mpr (maxArgMin_mem (F t₁) D hD))
      (Finset.mem_coe.mpr (maxArgMin_mem (F t₂) D hD))
      (isMinOn_maxArgMin (F t₁) D hD) (isMinOn_maxArgMin (F t₂) D hD)
  exact (le_max_left y₁ y₂).trans (le_maxArgMin_of_isMinOn hD hmaxD hmin₂)

/-- Global version of `Optimization.HasAntitoneDifferencesOn.monotoneOn_minArgMin`. -/
theorem HasAntitoneDifferences.monotone_minArgMin {F : T → X → K} {D : Finset X}
    (hD : D.Nonempty) (hF : HasAntitoneDifferences F) :
    Monotone (fun t ↦ minArgMin (F t) D hD) := by
  rw [← monotoneOn_univ]
  exact (hF.hasAntitoneDifferencesOn Set.univ (D : Set X)).monotoneOn_minArgMin hD

/-- Global version of `Optimization.HasAntitoneDifferencesOn.monotoneOn_maxArgMin`. -/
theorem HasAntitoneDifferences.monotone_maxArgMin {F : T → X → K} {D : Finset X}
    (hD : D.Nonempty) (hF : HasAntitoneDifferences F) :
    Monotone (fun t ↦ maxArgMin (F t) D hD) := by
  rw [← monotoneOn_univ]
  exact (hF.hasAntitoneDifferencesOn Set.univ (D : Set X)).monotoneOn_maxArgMin hD

/-- **Sundaram Extremal Cross-Selection Inequality**: under `HasStrictAntitoneDifferencesOn` on
`S` and `(D : Set X)`, for `t₁ < t₂` in `S`, the greatest minimizer at `t₁` is bounded above by
the least minimizer at `t₂`: `maxArgMin (F t₁) D hD ≤ minArgMin (F t₂) D hD`. -/
theorem HasStrictAntitoneDifferencesOn.maxArgMin_le_minArgMin {F : T → X → K} {S : Set T}
    {D : Finset X} (hD : D.Nonempty) (hF : HasStrictAntitoneDifferencesOn F S (D : Set X))
    {t₁ t₂ : T} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht : t₁ < t₂) :
    maxArgMin (F t₁) D hD ≤ minArgMin (F t₂) D hD :=
  hF.le_of_isMinOn ht₁ ht₂ ht
    (Finset.mem_coe.mpr (maxArgMin_mem (F t₁) D hD))
    (Finset.mem_coe.mpr (minArgMin_mem (F t₂) D hD))
    (isMinOn_maxArgMin (F t₁) D hD) (isMinOn_minArgMin (F t₂) D hD)

/-- Global version of `Optimization.HasStrictAntitoneDifferencesOn.maxArgMin_le_minArgMin`. -/
theorem HasStrictAntitoneDifferences.maxArgMin_le_minArgMin {F : T → X → K} {D : Finset X}
    (hD : D.Nonempty) (hF : HasStrictAntitoneDifferences F) {t₁ t₂ : T} (ht : t₁ < t₂) :
    maxArgMin (F t₁) D hD ≤ minArgMin (F t₂) D hD :=
  (hF.hasStrictAntitoneDifferencesOn Set.univ (D : Set X)).maxArgMin_le_minArgMin hD
    (Set.mem_univ t₁) (Set.mem_univ t₂) ht

end TopkisExtremalComparativeStatics

section ArgMinFinsetSelectionPartialOrder

variable {T X K : Type*} [PartialOrder T] [LinearOrder X] [AddCommGroup K] [PartialOrder K]
  [IsOrderedAddMonoid K]

/-- Over a partially ordered parameter space `T`, any tie-breaking rule selecting
`x t ∈ argMinFinset (F t) D` for each `t ∈ S` is monotone on `S` whenever `F` has strictly
antitone differences on `S` and `(D : Set X)`. -/
theorem monotoneOn_of_mem_argMinFinset_of_hasStrictAntitoneDifferencesOn
    {F : T → X → K} {S : Set T} {D : Finset X} {x : T → X}
    (hF : HasStrictAntitoneDifferencesOn F S (D : Set X))
    (hx : ∀ t ∈ S, x t ∈ argMinFinset (F t) D) : MonotoneOn x S :=
  monotoneOn_of_isMinOn_of_hasStrictAntitoneDifferencesOn hF fun t ht ↦
    let ⟨hxD, hmin⟩ := mem_argMinFinset_iff.mp (hx t ht)
    ⟨Finset.mem_coe.mpr hxD, hmin⟩

end ArgMinFinsetSelectionPartialOrder

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete integer quadratic parametric objective `quadParametricObj r x = (x : ℤ) ^ 2 - r * x`
on `ℤ × ℕ`. -/
@[expose]
def quadParametricObj (r : ℤ) (x : ℕ) : ℤ := (x : ℤ) ^ 2 - r * (x : ℤ)

/-- Definitional formula for `Optimization.quadParametricObj`. -/
theorem quadParametricObj_def (r : ℤ) (x : ℕ) :
    quadParametricObj r x = (x : ℤ) ^ 2 - r * (x : ℤ) := rfl

@[simp, grind =]
theorem quadParametricObj_apply (r : ℤ) (x : ℕ) :
    quadParametricObj r x = (x : ℤ) ^ 2 - r * (x : ℤ) := rfl

/-- `Optimization.quadParametricObj` satisfies global strictly antitone differences on `ℤ × ℕ`. -/
theorem hasStrictAntitoneDifferences_quadParametricObj :
    HasStrictAntitoneDifferences quadParametricObj :=
  hasStrictAntitoneDifferences_sub_id_mul
    (fun _ _ h ↦ Int.ofNat_lt.mpr h) fun x : ℕ ↦ (x : ℤ) ^ 2

private lemma argMinFinset_quadParametricObj_three :
    argMinFinset (quadParametricObj 3) (Finset.Icc (1 : ℕ) 5) = {1, 2} := by
  ext x
  simp only [mem_argMinFinset_iff, isMinOn_iff, Finset.mem_coe]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by rw [Finset.mem_Icc] at hx; omega
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;> first
      | decide
      | exact False.elim (by
          have h1 := hmin 1 (by decide)
          simp only [quadParametricObj] at h1
          omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> refine ⟨by decide, fun y hy ↦ ?_⟩ <;> (
      have hy' : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by rw [Finset.mem_Icc] at hy; omega
      rcases hy' with rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Concrete non-vacuity and tightness witness on `D = Finset.Icc 1 5`:
1. The optimal choice jumps strictly across `{1, 2, 4, 5}` at parameters `r = 2, 4, 8, 10`;
2. At `r = 3`, `argMinFinset` is the two-element tie `{1, 2}` with
   `minArgMin = 1 < 2 = maxArgMin`;
3. Across `3 < 4`, `maxArgMin (quadParametricObj 3) D _ = 2 = minArgMin (quadParametricObj 4) D _`,
   showing that Sundaram's bound `maxArgMin (F t₁) D hD ≤ minArgMin (F t₂) D hD` cannot be
   strengthened to `<`. -/
theorem quadParametricObj_jumps_and_tie :
    let D := Finset.Icc (1 : ℕ) 5
    let hD : D.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩⟩
    minArgMin (quadParametricObj 2) D hD = 1 ∧
      argMinFinset (quadParametricObj 3) D = {1, 2} ∧
      minArgMin (quadParametricObj 3) D hD = 1 ∧
      maxArgMin (quadParametricObj 3) D hD = 2 ∧
      minArgMin (quadParametricObj 4) D hD = 2 ∧
      minArgMin (quadParametricObj 8) D hD = 4 ∧
      minArgMin (quadParametricObj 10) D hD = 5 := by
  dsimp only
  set D := Finset.Icc (1 : ℕ) 5
  have hD : D.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩⟩
  have h2 : argMinFinset (quadParametricObj 2) D = {1} :=
    argMinFinset_eq_singleton_of_forall_lt (by decide) (by decide)
  have h3 := argMinFinset_quadParametricObj_three
  have h4 : argMinFinset (quadParametricObj 4) D = {2} :=
    argMinFinset_eq_singleton_of_forall_lt (by decide) (by decide)
  have h8 : argMinFinset (quadParametricObj 8) D = {4} :=
    argMinFinset_eq_singleton_of_forall_lt (by decide) (by decide)
  have h10 : argMinFinset (quadParametricObj 10) D = {5} :=
    argMinFinset_eq_singleton_of_forall_lt (by decide) (by decide)
  have hmin3 : minArgMin (quadParametricObj 3) D hD = 1 := by
    have hmem : minArgMin (quadParametricObj 3) D hD ∈ ({1, 2} : Finset ℕ) :=
      h3 ▸ minArgMin_mem_argMinFinset _ _ _
    have hle : minArgMin (quadParametricObj 3) D hD ≤ 1 :=
      minArgMin_le_of_mem_argMinFinset _ (h3 ▸ by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  have hmax3 : maxArgMin (quadParametricObj 3) D hD = 2 := by
    have hmem : maxArgMin (quadParametricObj 3) D hD ∈ ({1, 2} : Finset ℕ) :=
      h3 ▸ maxArgMin_mem_argMinFinset _ _ _
    have hge : 2 ≤ maxArgMin (quadParametricObj 3) D hD :=
      le_maxArgMin_of_mem_argMinFinset _ (h3 ▸ by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  exact ⟨minArgMin_eq_of_argMinFinset_eq_singleton _ h2, h3, hmin3, hmax3,
    minArgMin_eq_of_argMinFinset_eq_singleton _ h4,
    minArgMin_eq_of_argMinFinset_eq_singleton _ h8,
    minArgMin_eq_of_argMinFinset_eq_singleton _ h10⟩

/-- **Sharpness of Strict Antitone Differences for Arbitrary Selections**: the constant zero
objective `F : ℕ → ℕ → ℤ := fun _ _ ↦ 0` satisfies global `HasAntitoneDifferences` (failing
`HasStrictAntitoneDifferencesOn` on `{0, 1}`), yet admits a valid minimizer selection `x : ℕ → ℕ`
on `D = {0, 1}` that is *not* monotone on `{0, 1}`. -/
theorem exists_nonmonotone_isMinOn_of_hasAntitoneDifferences :
    ∃ (F : ℕ → ℕ → ℤ) (S D : Set ℕ) (x : ℕ → ℕ),
      HasAntitoneDifferences F ∧ ¬ HasStrictAntitoneDifferencesOn F S D ∧
        (∀ t ∈ S, x t ∈ D ∧ IsMinOn (F t) D (x t)) ∧ ¬ MonotoneOn x S := by
  refine ⟨fun _ _ ↦ 0, {0, 1}, {0, 1}, fun t ↦ if t = 0 then 1 else 0,
    fun _ _ _ _ _ _ ↦ by simp, ?_, ?_, ?_⟩
  · intro hstrict
    have hlt := hstrict (show (0 : ℕ) ∈ ({0, 1} : Set ℕ) by simp)
      (show (1 : ℕ) ∈ ({0, 1} : Set ℕ) by simp) Nat.zero_lt_one
      (show (0 : ℕ) ∈ ({0, 1} : Set ℕ) by simp)
      (show (1 : ℕ) ∈ ({0, 1} : Set ℕ) by simp) Nat.zero_lt_one
    simp at hlt
  · intro t ht
    refine ⟨?_, isMinOn_iff.mpr fun _ _ ↦ le_rfl⟩
    rcases ht with rfl | rfl <;> simp
  · intro hmono
    have hle := hmono (show (0 : ℕ) ∈ ({0, 1} : Set ℕ) by simp)
      (show (1 : ℕ) ∈ ({0, 1} : Set ℕ) by simp) (Nat.zero_le 1)
    simp at hle

/-- **Sharpness of Antitone Differences for Extremal Selections**: the supermodular (isotone
differences) objective `F t x = t * x` on `S = {-1, 1}` and `D = {0, 1}` violates
`HasAntitoneDifferencesOn`, and both `minArgMin` and `maxArgMin` strictly decrease from `1` at
`t = -1` to `0` at `t = 1`. -/
theorem exists_not_monotoneOn_minArgMin_of_isotoneDifferences :
    let F : ℤ → ℤ → ℤ := fun t x ↦ t * x
    let S : Set ℤ := {-1, 1}
    let D : Finset ℤ := {0, 1}
    let hD : D.Nonempty := ⟨0, by decide⟩
    ¬ HasAntitoneDifferencesOn F S (D : Set ℤ) ∧
      ¬ MonotoneOn (fun t ↦ minArgMin (F t) D hD) S ∧
      ¬ MonotoneOn (fun t ↦ maxArgMin (F t) D hD) S := by
  dsimp only
  set D : Finset ℤ := {0, 1}
  have hD : D.Nonempty := ⟨0, by decide⟩
  have hneg1 : argMinFinset (fun x : ℤ ↦ (-1 : ℤ) * x) D = {1} :=
    argMinFinset_eq_singleton_of_forall_lt (by decide) (by decide)
  have hpos1 : argMinFinset (fun x : ℤ ↦ (1 : ℤ) * x) D = {0} :=
    argMinFinset_eq_singleton_of_forall_lt (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro hant
    have hle := hant (show (-1 : ℤ) ∈ ({-1, 1} : Set ℤ) by simp)
      (show (1 : ℤ) ∈ ({-1, 1} : Set ℤ) by simp) (by omega)
      (show (0 : ℤ) ∈ (D : Set ℤ) by simp [D])
      (show (1 : ℤ) ∈ (D : Set ℤ) by simp [D]) (by omega)
    dsimp only at hle; omega
  · intro hmono
    have hle := hmono (show (-1 : ℤ) ∈ ({-1, 1} : Set ℤ) by simp)
      (show (1 : ℤ) ∈ ({-1, 1} : Set ℤ) by simp) (by omega)
    dsimp only at hle
    rw [minArgMin_eq_of_argMinFinset_eq_singleton hD hneg1,
      minArgMin_eq_of_argMinFinset_eq_singleton hD hpos1] at hle
    omega
  · intro hmono
    have hle := hmono (show (-1 : ℤ) ∈ ({-1, 1} : Set ℤ) by simp)
      (show (1 : ℤ) ∈ ({-1, 1} : Set ℤ) by simp) (by omega)
    dsimp only at hle
    rw [maxArgMin_eq_of_argMinFinset_eq_singleton hD hneg1,
      maxArgMin_eq_of_argMinFinset_eq_singleton hD hpos1] at hle
    omega

end Witnesses

end Optimization
