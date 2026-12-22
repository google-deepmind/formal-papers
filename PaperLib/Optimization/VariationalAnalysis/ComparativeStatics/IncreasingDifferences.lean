/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Increasing and Decreasing Differences and Monotone Comparative Statics

This module develops the order-theoretic and differential calculus of weak and strict increasing
and decreasing differences for two-variable objectives `f : α → β → γ`, together with Topkis
monotone comparative statics on moving real intervals and finite choice sets (Topkis 1978, 1998;
Milgrom–Shannon 1994; Sundaram 1996; Davey–Priestley 2002), verified under standard Lean axioms:

* **Global and restricted weak/strict predicates**:
  `PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferences`,
  `PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferencesOn`,
  `PaperLib.Optimization.ComparativeStatics.HasDecreasingDifferences`,
  `PaperLib.Optimization.ComparativeStatics.HasDecreasingDifferencesOn`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictIncreasingDifferences`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictIncreasingDifferencesOn`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictDecreasingDifferences`, and
  `PaperLib.Optimization.ComparativeStatics.HasStrictDecreasingDifferencesOn`, together with
  product-subset restrictions (`on`, `mono`), equivalences with `Set.univ × Set.univ`, and
  strict-to-weak implications.
* **Algebraic closure, reparametrization, and duality**: invariance under one-variable functions
  (`const_left`, `const_right`) and argument swapping (`flip`), closure under pointwise addition
  (`add`, `add_left`, `add_right`), finite sums (`sum`), nonnegative and positive scalar
  multiplication (`smul_nonneg`, `smul_pos`, `const_smul`), monotone/antitone parameter
  reparametrization (`comp_mono`, `comp_anti`, `comp_strictMono`, `comp_strictAnti`), ordered-group
  difference characterizations (`_iff_sub_le`, `_iff_lt_sub_le`, `_iff_sub_lt`, `_iff_lt_sub_lt`),
  and negation duality (`_iff_neg`, `_neg_iff`).
* **Discrete unit-step and Mean Value Theorem derivative criteria**: telescoping
  characterizations on `ℕ × ℕ` and `S × ℕ`, and first-order Mean Value Theorem criteria on
  `[a, b] × T₀` (`hasIncreasingDifferencesOn_of_hasDerivAt`,
  `hasDecreasingDifferencesOn_of_hasDerivAt`, `hasStrictIncreasingDifferencesOn_of_hasDerivAt`,
  `hasStrictDecreasingDifferencesOn_of_hasDerivAt`).
* **Topkis monotonicity on moving intervals and first-order strict upgrades**: monotonicity and
  antitonicity of global minimizers over moving intervals `[a t, b t]` without convexity or
  uniqueness hypotheses, strict interior/boundary derivative upgrades
  (`lt_of_isMinOn_of_hasDerivAt_pos`, `lt_of_isMinOn_of_hasDerivAt_neg`), reciprocal and monotone
  transformation equivalences (`isMaxOn_const_div_iff_isMinOn`, `isMaxOn_comp_iff_isMaxOn`), and
  compact-interval attainment.
* **Concrete positive and sharpness examples**: unnamed `example` blocks for bilinear supermodular
  and submodular payoffs on `ℕ × ℕ`, a non-convex quartic payoff on `[0, 10]`, and boundary
  clamping.

## Main definitions

* `PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferences`,
  `PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferencesOn`,
  `PaperLib.Optimization.ComparativeStatics.HasDecreasingDifferences`,
  `PaperLib.Optimization.ComparativeStatics.HasDecreasingDifferencesOn`: global and
  domain-restricted weak increasing and decreasing differences predicates.
* `PaperLib.Optimization.ComparativeStatics.HasStrictIncreasingDifferences`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictIncreasingDifferencesOn`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictDecreasingDifferences`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictDecreasingDifferencesOn`: global and
  domain-restricted strict increasing and decreasing differences predicates.

## Main results

* `PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferences.flip`,
  `PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferences.add`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictIncreasingDifferencesOn.add_left`,
  `PaperLib.Optimization.ComparativeStatics.hasIncreasingDifferences_sum`,
  `PaperLib.Optimization.ComparativeStatics.HasIncreasingDifferences.smul_nonneg`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictIncreasingDifferences.smul_pos`,
  `PaperLib.Optimization.ComparativeStatics.HasStrictIncreasingDifferencesOn.comp_strictMono`,
  `PaperLib.Optimization.ComparativeStatics.hasIncreasingDifferences_iff_sub_le`,
  `PaperLib.Optimization.ComparativeStatics.hasStrictIncreasingDifferencesOn_iff_sub_lt`,
  `PaperLib.Optimization.ComparativeStatics.hasDecreasingDifferences_iff_neg`: closure,
  reparametrization, difference, and negation-duality APIs.
* `PaperLib.Optimization.ComparativeStatics.hasIncreasingDifferences_of_unit_step_nat`,
  `PaperLib.Optimization.ComparativeStatics.hasDecreasingDifferences_of_unit_step_nat`,
  `PaperLib.Optimization.ComparativeStatics.hasIncreasingDifferencesOn_of_unit_step_nat_right`,
  `PaperLib.Optimization.ComparativeStatics.hasDecreasingDifferencesOn_of_unit_step_nat_right`:
  discrete unit-step criteria on `ℕ`.
* `PaperLib.Optimization.ComparativeStatics.hasIncreasingDifferencesOn_of_hasDerivAt`,
  `PaperLib.Optimization.ComparativeStatics.hasDecreasingDifferencesOn_of_hasDerivAt`,
  `PaperLib.Optimization.ComparativeStatics.hasStrictIncreasingDifferencesOn_of_hasDerivAt`,
  `PaperLib.Optimization.ComparativeStatics.hasStrictDecreasingDifferencesOn_of_hasDerivAt`:
  Mean Value Theorem first-order derivative criteria.
* `PaperLib.Optimization.ComparativeStatics.le_of_lt_of_isMinOn_of_hasStrictIncreasingDifferencesOn`
  and `antitoneOn_selector_of_hasStrictIncreasingDifferencesOn`,
  `le_of_lt_of_isMinOn_of_hasStrictDecreasingDifferencesOn`,
  `monotoneOn_selector_of_hasStrictDecreasingDifferencesOn`,
  `lt_of_isMinOn_of_hasDerivAt_pos`, `lt_of_isMinOn_of_hasDerivAt_neg`,
  `isMaxOn_const_div_iff_isMinOn`, `isMaxOn_comp_iff_isMaxOn`,
  `exists_isMinOn_Icc_of_continuousOn`, `exists_isMaxOn_Icc_of_continuousOn`:
  Topkis monotonicity on moving intervals, strict first-order upgrades, fractional reductions, and
  compact attainment.

## References

* D. M. Topkis, *Minimizing a submodular function on a lattice*,
  Operations Research **26** (1978), 305–321.
* P. Milgrom and C. Shannon, *Monotone comparative statics*,
  Econometrica **62** (1994), 157–180.
* R. K. Sundaram, *A First Course in Optimization Theory*,
  Cambridge University Press, 1996.
* D. M. Topkis, *Supermodularity and Complementarity*,
  Princeton University Press, 1998.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*,
  2nd ed., Cambridge University Press, 2002.
* Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, Matteo
  Giaretti, *Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
  Observed Markov Decision Process*, arXiv:2607.06816 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization.ComparativeStatics

/-! ### Global and domain-restricted increasing and decreasing differences -/

section DifferencesBase

variable {α β γ : Type*} [LE α] [LE β] [Add γ] [LE γ]

/-- A function `f : α → β → γ` has *increasing differences* if for all `x₁ ≤ x₂` and `y₁ ≤ y₂`,
`f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂`. -/
@[expose]
def HasIncreasingDifferences (f : α → β → γ) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂

/-- Definitional equality for `HasIncreasingDifferences`. -/
theorem hasIncreasingDifferences_def (f : α → β → γ) :
    HasIncreasingDifferences f =
      (∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂) :=
  rfl

/-- Characterization of `HasIncreasingDifferences` by its defining inequality. -/
@[grind =]
theorem hasIncreasingDifferences_iff {f : α → β → γ} :
    HasIncreasingDifferences f ↔
      ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂ :=
  Iff.rfl

/-- A function `f : α → β → γ` has *increasing differences on* `S × T` if for all `x₁, x₂ ∈ S`
with `x₁ ≤ x₂` and `y₁, y₂ ∈ T` with `y₁ ≤ y₂`, `f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂`. -/
@[expose]
def HasIncreasingDifferencesOn (f : α → β → γ) (S : Set α) (T : Set β) : Prop :=
  ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
    x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂

/-- Definitional equality for `HasIncreasingDifferencesOn`. -/
theorem hasIncreasingDifferencesOn_def (f : α → β → γ) (S : Set α) (T : Set β) :
    HasIncreasingDifferencesOn f S T =
      (∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂) :=
  rfl

/-- Characterization of `HasIncreasingDifferencesOn` by its defining inequality. -/
@[grind =]
theorem hasIncreasingDifferencesOn_iff {f : α → β → γ} {S : Set α} {T : Set β} :
    HasIncreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂ :=
  Iff.rfl

/-- A function `f : α → β → γ` has *decreasing differences* if for all `x₁ ≤ x₂` and `y₁ ≤ y₂`,
`f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁`. -/
@[expose]
def HasDecreasingDifferences (f : α → β → γ) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁

/-- Definitional equality for `HasDecreasingDifferences`. -/
theorem hasDecreasingDifferences_def (f : α → β → γ) :
    HasDecreasingDifferences f =
      (∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁) :=
  rfl

/-- Characterization of `HasDecreasingDifferences` by its defining inequality. -/
@[grind =]
theorem hasDecreasingDifferences_iff {f : α → β → γ} :
    HasDecreasingDifferences f ↔
      ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁ :=
  Iff.rfl

/-- A function `f : α → β → γ` has *decreasing differences on* `S × T` if for all `x₁, x₂ ∈ S`
with `x₁ ≤ x₂` and `y₁, y₂ ∈ T` with `y₁ ≤ y₂`, `f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁`. -/
@[expose]
def HasDecreasingDifferencesOn (f : α → β → γ) (S : Set α) (T : Set β) : Prop :=
  ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
    x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁

/-- Definitional equality for `HasDecreasingDifferencesOn`. -/
theorem hasDecreasingDifferencesOn_def (f : α → β → γ) (S : Set α) (T : Set β) :
    HasDecreasingDifferencesOn f S T =
      (∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁) :=
  rfl

/-- Characterization of `HasDecreasingDifferencesOn` by its defining inequality. -/
@[grind =]
theorem hasDecreasingDifferencesOn_iff {f : α → β → γ} {S : Set α} {T : Set β} :
    HasDecreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁ :=
  Iff.rfl

/-- Global increasing differences restrict to any product subset `S × T`. -/
theorem HasIncreasingDifferences.on {f : α → β → γ} (hf : HasIncreasingDifferences f)
    (S : Set α) (T : Set β) : HasIncreasingDifferencesOn f S T :=
  fun _ _ _ _ _ _ _ _ hx hy ↦ hf hx hy

/-- Global increasing differences are equivalent to increasing differences on `Set.univ × Set.univ`.
-/
theorem hasIncreasingDifferences_iff_on_univ {f : α → β → γ} :
    HasIncreasingDifferences f ↔ HasIncreasingDifferencesOn f Set.univ Set.univ :=
  ⟨fun hf ↦ hf.on Set.univ Set.univ, fun hf _ _ _ _ hx hy ↦
    hf (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hx hy⟩

/-- Increasing differences on `S × T` restrict to any subproduct `S' × T'`. -/
theorem HasIncreasingDifferencesOn.mono {f : α → β → γ} {S S' : Set α} {T T' : Set β}
    (hf : HasIncreasingDifferencesOn f S T) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    HasIncreasingDifferencesOn f S' T' :=
  fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ hx hy ↦ hf (hS hx₁) (hS hx₂) (hT hy₁) (hT hy₂) hx hy

/-- Global decreasing differences restrict to any product subset `S × T`. -/
theorem HasDecreasingDifferences.on {f : α → β → γ} (hf : HasDecreasingDifferences f)
    (S : Set α) (T : Set β) : HasDecreasingDifferencesOn f S T :=
  fun _ _ _ _ _ _ _ _ hx hy ↦ hf hx hy

/-- Global decreasing differences are equivalent to decreasing differences on `Set.univ × Set.univ`.
-/
theorem hasDecreasingDifferences_iff_on_univ {f : α → β → γ} :
    HasDecreasingDifferences f ↔ HasDecreasingDifferencesOn f Set.univ Set.univ :=
  ⟨fun hf ↦ hf.on Set.univ Set.univ, fun hf _ _ _ _ hx hy ↦
    hf (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hx hy⟩

/-- Decreasing differences on `S × T` restrict to any subproduct `S' × T'`. -/
theorem HasDecreasingDifferencesOn.mono {f : α → β → γ} {S S' : Set α} {T T' : Set β}
    (hf : HasDecreasingDifferencesOn f S T) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    HasDecreasingDifferencesOn f S' T' :=
  fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ hx hy ↦ hf (hS hx₁) (hS hx₂) (hT hy₁) (hT hy₂) hx hy

end DifferencesBase

section StrictDifferencesBase

variable {α β γ : Type*} [LT α] [LT β] [Add γ] [LT γ]

/-- A function `f : α → β → γ` has *strict increasing differences* if for all `x₁ < x₂` and
`y₁ < y₂`, `f x₁ y₂ + f x₂ y₁ < f x₁ y₁ + f x₂ y₂`. -/
@[expose]
def HasStrictIncreasingDifferences (f : α → β → γ) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ → f x₁ y₂ + f x₂ y₁ < f x₁ y₁ + f x₂ y₂

/-- Characterization of `HasStrictIncreasingDifferences` by its defining inequality. -/
@[grind =]
theorem hasStrictIncreasingDifferences_iff {f : α → β → γ} :
    HasStrictIncreasingDifferences f ↔
      ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ → f x₁ y₂ + f x₂ y₁ < f x₁ y₁ + f x₂ y₂ :=
  Iff.rfl

/-- A function `f : α → β → γ` has *strict increasing differences on* `S × T` if for all
`x₁, x₂ ∈ S` with `x₁ < x₂` and `y₁, y₂ ∈ T` with `y₁ < y₂`,
`f x₁ y₂ + f x₂ y₁ < f x₁ y₁ + f x₂ y₂`. -/
@[expose]
def HasStrictIncreasingDifferencesOn (f : α → β → γ) (S : Set α) (T : Set β) : Prop :=
  ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
    x₁ < x₂ → y₁ < y₂ → f x₁ y₂ + f x₂ y₁ < f x₁ y₁ + f x₂ y₂

/-- Characterization of `HasStrictIncreasingDifferencesOn` by its defining inequality. -/
@[grind =]
theorem hasStrictIncreasingDifferencesOn_iff {f : α → β → γ} {S : Set α} {T : Set β} :
    HasStrictIncreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ < x₂ → y₁ < y₂ → f x₁ y₂ + f x₂ y₁ < f x₁ y₁ + f x₂ y₂ :=
  Iff.rfl

/-- A function `f : α → β → γ` has *strict decreasing differences* if for all `x₁ < x₂` and
`y₁ < y₂`, `f x₁ y₁ + f x₂ y₂ < f x₁ y₂ + f x₂ y₁`. -/
@[expose]
def HasStrictDecreasingDifferences (f : α → β → γ) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ → f x₁ y₁ + f x₂ y₂ < f x₁ y₂ + f x₂ y₁

/-- Characterization of `HasStrictDecreasingDifferences` by its defining inequality. -/
@[grind =]
theorem hasStrictDecreasingDifferences_iff {f : α → β → γ} :
    HasStrictDecreasingDifferences f ↔
      ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ → f x₁ y₁ + f x₂ y₂ < f x₁ y₂ + f x₂ y₁ :=
  Iff.rfl

/-- A function `f : α → β → γ` has *strict decreasing differences on* `S × T` if for all
`x₁, x₂ ∈ S` with `x₁ < x₂` and `y₁, y₂ ∈ T` with `y₁ < y₂`,
`f x₁ y₁ + f x₂ y₂ < f x₁ y₂ + f x₂ y₁`. -/
@[expose]
def HasStrictDecreasingDifferencesOn (f : α → β → γ) (S : Set α) (T : Set β) : Prop :=
  ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
    x₁ < x₂ → y₁ < y₂ → f x₁ y₁ + f x₂ y₂ < f x₁ y₂ + f x₂ y₁

/-- Characterization of `HasStrictDecreasingDifferencesOn` by its defining inequality. -/
@[grind =]
theorem hasStrictDecreasingDifferencesOn_iff {f : α → β → γ} {S : Set α} {T : Set β} :
    HasStrictDecreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ < x₂ → y₁ < y₂ → f x₁ y₁ + f x₂ y₂ < f x₁ y₂ + f x₂ y₁ :=
  Iff.rfl

/-- Global strict increasing differences restrict to any product subset `S × T`. -/
theorem HasStrictIncreasingDifferences.on {f : α → β → γ} (hf : HasStrictIncreasingDifferences f)
    (S : Set α) (T : Set β) : HasStrictIncreasingDifferencesOn f S T :=
  fun _ _ _ _ _ _ _ _ hx hy ↦ hf hx hy

/-- Global strict increasing differences are equivalent to strict increasing differences on
`Set.univ × Set.univ`. -/
theorem hasStrictIncreasingDifferences_iff_on_univ {f : α → β → γ} :
    HasStrictIncreasingDifferences f ↔ HasStrictIncreasingDifferencesOn f Set.univ Set.univ :=
  ⟨fun hf ↦ hf.on Set.univ Set.univ, fun hf _ _ _ _ hx hy ↦
    hf (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hx hy⟩

/-- Strict increasing differences on `S × T` restrict to any subproduct `S' × T'`. -/
theorem HasStrictIncreasingDifferencesOn.mono {f : α → β → γ} {S S' : Set α} {T T' : Set β}
    (hf : HasStrictIncreasingDifferencesOn f S T) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    HasStrictIncreasingDifferencesOn f S' T' :=
  fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ hx hy ↦ hf (hS hx₁) (hS hx₂) (hT hy₁) (hT hy₂) hx hy

/-- Global strict decreasing differences restrict to any product subset `S × T`. -/
theorem HasStrictDecreasingDifferences.on {f : α → β → γ} (hf : HasStrictDecreasingDifferences f)
    (S : Set α) (T : Set β) : HasStrictDecreasingDifferencesOn f S T :=
  fun _ _ _ _ _ _ _ _ hx hy ↦ hf hx hy

/-- Global strict decreasing differences are equivalent to strict decreasing differences on
`Set.univ × Set.univ`. -/
theorem hasStrictDecreasingDifferences_iff_on_univ {f : α → β → γ} :
    HasStrictDecreasingDifferences f ↔ HasStrictDecreasingDifferencesOn f Set.univ Set.univ :=
  ⟨fun hf ↦ hf.on Set.univ Set.univ, fun hf _ _ _ _ hx hy ↦
    hf (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hx hy⟩

/-- Strict decreasing differences on `S × T` restrict to any subproduct `S' × T'`. -/
theorem HasStrictDecreasingDifferencesOn.mono {f : α → β → γ} {S S' : Set α} {T T' : Set β}
    (hf : HasStrictDecreasingDifferencesOn f S T) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    HasStrictDecreasingDifferencesOn f S' T' :=
  fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ hx hy ↦ hf (hS hx₁) (hS hx₂) (hT hy₁) (hT hy₂) hx hy

end StrictDifferencesBase

section StrictToWeak

variable {α β γ : Type*} [PartialOrder α] [PartialOrder β] [AddCommMagma γ] [Preorder γ]

/-- Global strict increasing differences imply global weak increasing differences. -/
theorem HasStrictIncreasingDifferences.hasIncreasingDifferences {f : α → β → γ}
    (h : HasStrictIncreasingDifferences f) : HasIncreasingDifferences f :=
  fun _ _ _ _ hx hy ↦ (hx.eq_or_lt).elim (fun hxe ↦ hxe ▸ by simp only [add_comm, le_rfl])
    fun hltx ↦ (hy.eq_or_lt).elim (fun hye ↦ hye ▸ le_rfl) fun hlty ↦ (h hltx hlty).le

/-- Strict increasing differences on `S × T` imply weak increasing differences on `S × T`. -/
theorem HasStrictIncreasingDifferencesOn.hasIncreasingDifferencesOn {f : α → β → γ}
    {S : Set α} {T : Set β} (h : HasStrictIncreasingDifferencesOn f S T) :
    HasIncreasingDifferencesOn f S T :=
  fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ hx hy ↦ (hx.eq_or_lt).elim
    (fun hxe ↦ hxe ▸ by simp only [add_comm, le_rfl]) fun hltx ↦ (hy.eq_or_lt).elim
    (fun hye ↦ hye ▸ le_rfl) fun hlty ↦ (h hx₁ hx₂ hy₁ hy₂ hltx hlty).le

/-- Global strict decreasing differences imply global weak decreasing differences. -/
theorem HasStrictDecreasingDifferences.hasDecreasingDifferences {f : α → β → γ}
    (h : HasStrictDecreasingDifferences f) : HasDecreasingDifferences f :=
  fun _ _ _ _ hx hy ↦ (hx.eq_or_lt).elim (fun hxe ↦ hxe ▸ by simp only [add_comm, le_rfl])
    fun hltx ↦ (hy.eq_or_lt).elim (fun hye ↦ hye ▸ le_rfl) fun hlty ↦ (h hltx hlty).le

/-- Strict decreasing differences on `S × T` imply weak decreasing differences on `S × T`. -/
theorem HasStrictDecreasingDifferencesOn.hasDecreasingDifferencesOn {f : α → β → γ}
    {S : Set α} {T : Set β} (h : HasStrictDecreasingDifferencesOn f S T) :
    HasDecreasingDifferencesOn f S T :=
  fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ hx hy ↦ (hx.eq_or_lt).elim
    (fun hxe ↦ hxe ▸ by simp only [add_comm, le_rfl]) fun hltx ↦ (hy.eq_or_lt).elim
    (fun hye ↦ hye ▸ le_rfl) fun hlty ↦ (h hx₁ hx₂ hy₁ hy₂ hltx hlty).le

end StrictToWeak

/-! ### Algebraic closure, reparametrization, difference, and negation-duality properties -/

section DifferencesConstRight

variable {α β γ : Type*} [LE α] [LE β] [Add γ] [Preorder γ]

/-- A function independent of its second argument has increasing differences. -/
theorem hasIncreasingDifferences_const_right (g : α → γ) :
    HasIncreasingDifferences (fun x (_ : β) ↦ g x) :=
  fun _ _ _ _ _ _ ↦ le_rfl

/-- A function independent of its second argument has increasing differences on any `S × T`. -/
theorem hasIncreasingDifferencesOn_const_right (g : α → γ) (S : Set α) (T : Set β) :
    HasIncreasingDifferencesOn (fun x (_ : β) ↦ g x) S T :=
  (hasIncreasingDifferences_const_right g).on S T

/-- A function independent of its second argument has decreasing differences. -/
theorem hasDecreasingDifferences_const_right (g : α → γ) :
    HasDecreasingDifferences (fun x (_ : β) ↦ g x) :=
  fun _ _ _ _ _ _ ↦ le_rfl

/-- A function independent of its second argument has decreasing differences on any `S × T`. -/
theorem hasDecreasingDifferencesOn_const_right (g : α → γ) (S : Set α) (T : Set β) :
    HasDecreasingDifferencesOn (fun x (_ : β) ↦ g x) S T :=
  (hasDecreasingDifferences_const_right g).on S T

end DifferencesConstRight

section DifferencesCommMagma

variable {α β γ : Type*} [LE α] [LE β] [AddCommMagma γ]

/-- Swapping arguments preserves increasing differences when addition on `γ` is commutative. -/
theorem HasIncreasingDifferences.flip [LE γ] {f : α → β → γ} (hf : HasIncreasingDifferences f) :
    HasIncreasingDifferences (fun y x ↦ f x y) :=
  fun _ _ _ _ hy hx ↦ by rw [add_comm (f _ _)]; exact hf hx hy

/-- Swapping arguments preserves increasing differences on `S × T` (to `T × S`). -/
theorem HasIncreasingDifferencesOn.flip [LE γ] {f : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasIncreasingDifferencesOn f S T) :
    HasIncreasingDifferencesOn (fun y x ↦ f x y) T S :=
  fun _ hy₁ _ hy₂ _ hx₁ _ hx₂ hy hx ↦ by rw [add_comm (f _ _)]; exact hf hx₁ hx₂ hy₁ hy₂ hx hy

/-- Swapping arguments preserves decreasing differences when addition on `γ` is commutative. -/
theorem HasDecreasingDifferences.flip [LE γ] {f : α → β → γ} (hf : HasDecreasingDifferences f) :
    HasDecreasingDifferences (fun y x ↦ f x y) :=
  fun y₁ y₂ x₁ x₂ hy hx ↦ by simpa only [add_comm (f x₂ y₁)] using hf hx hy

/-- Swapping arguments preserves decreasing differences on `S × T` (to `T × S`). -/
theorem HasDecreasingDifferencesOn.flip [LE γ] {f : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasDecreasingDifferencesOn f S T) :
    HasDecreasingDifferencesOn (fun y x ↦ f x y) T S :=
  fun y₁ hy₁ y₂ hy₂ x₁ hx₁ x₂ hx₂ hy hx ↦ by
    simpa only [add_comm (f x₂ y₁)] using hf hx₁ hx₂ hy₁ hy₂ hx hy

/-- A function independent of its first argument has increasing differences. -/
theorem hasIncreasingDifferences_const_left [Preorder γ] (h : β → γ) :
    HasIncreasingDifferences (fun (_ : α) y ↦ h y) :=
  fun _ _ _ _ _ _ ↦ le_of_eq (add_comm _ _)

/-- A function independent of its first argument has increasing differences on any `S × T`. -/
theorem hasIncreasingDifferencesOn_const_left [Preorder γ] (h : β → γ) (S : Set α) (T : Set β) :
    HasIncreasingDifferencesOn (fun (_ : α) y ↦ h y) S T :=
  (hasIncreasingDifferences_const_left h).on S T

/-- A function independent of its first argument has decreasing differences. -/
theorem hasDecreasingDifferences_const_left [Preorder γ] (h : β → γ) :
    HasDecreasingDifferences (fun (_ : α) y ↦ h y) :=
  fun _ _ _ _ _ _ ↦ le_of_eq (add_comm _ _)

/-- A function independent of its first argument has decreasing differences on any `S × T`. -/
theorem hasDecreasingDifferencesOn_const_left [Preorder γ] (h : β → γ) (S : Set α) (T : Set β) :
    HasDecreasingDifferencesOn (fun (_ : α) y ↦ h y) S T :=
  (hasDecreasingDifferences_const_left h).on S T

end DifferencesCommMagma

section StrictDifferencesCommMagma

variable {α β γ : Type*} [LT α] [LT β] [AddCommMagma γ] [LT γ]

/-- Swapping arguments preserves strict increasing differences when addition on `γ` is commutative.
-/
theorem HasStrictIncreasingDifferences.flip {f : α → β → γ}
    (hf : HasStrictIncreasingDifferences f) :
    HasStrictIncreasingDifferences (fun y x ↦ f x y) :=
  fun _ _ _ _ hy hx ↦ by rw [add_comm (f _ _)]; exact hf hx hy

/-- Swapping arguments preserves strict increasing differences on `S × T` (to `T × S`). -/
theorem HasStrictIncreasingDifferencesOn.flip {f : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasStrictIncreasingDifferencesOn f S T) :
    HasStrictIncreasingDifferencesOn (fun y x ↦ f x y) T S :=
  fun _ hy₁ _ hy₂ _ hx₁ _ hx₂ hy hx ↦ by rw [add_comm (f _ _)]; exact hf hx₁ hx₂ hy₁ hy₂ hx hy

/-- Swapping arguments preserves strict decreasing differences when addition on `γ` is commutative.
-/
theorem HasStrictDecreasingDifferences.flip {f : α → β → γ}
    (hf : HasStrictDecreasingDifferences f) :
    HasStrictDecreasingDifferences (fun y x ↦ f x y) :=
  fun y₁ y₂ x₁ x₂ hy hx ↦ by simpa only [add_comm (f x₂ y₁)] using hf hx hy

/-- Swapping arguments preserves strict decreasing differences on `S × T` (to `T × S`). -/
theorem HasStrictDecreasingDifferencesOn.flip {f : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasStrictDecreasingDifferencesOn f S T) :
    HasStrictDecreasingDifferencesOn (fun y x ↦ f x y) T S :=
  fun y₁ hy₁ y₂ hy₂ x₁ hx₁ x₂ hx₂ hy hx ↦ by
    simpa only [add_comm (f x₂ y₁)] using hf hx₁ hx₂ hy₁ hy₂ hx hy

end StrictDifferencesCommMagma

section DifferencesAddMonoid

variable {α β γ : Type*} [LE α] [LE β] [AddCommMonoid γ] [Preorder γ] [IsOrderedAddMonoid γ]

/-- Pointwise sums preserve increasing differences. -/
theorem HasIncreasingDifferences.add {f g : α → β → γ}
    (hf : HasIncreasingDifferences f) (hg : HasIncreasingDifferences g) :
    HasIncreasingDifferences (fun x y ↦ f x y + g x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [add_add_add_comm] using add_le_add (hf hx hy) (hg hx hy)

/-- Pointwise sums preserve increasing differences on `S × T`. -/
theorem HasIncreasingDifferencesOn.add {f g : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasIncreasingDifferencesOn f S T) (hg : HasIncreasingDifferencesOn g S T) :
    HasIncreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [add_add_add_comm] using
    add_le_add (hf hx₁ hx₂ hy₁ hy₂ hx hy) (hg hx₁ hx₂ hy₁ hy₂ hx hy)

/-- Pointwise sums preserve decreasing differences. -/
theorem HasDecreasingDifferences.add {f g : α → β → γ}
    (hf : HasDecreasingDifferences f) (hg : HasDecreasingDifferences g) :
    HasDecreasingDifferences (fun x y ↦ f x y + g x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [add_add_add_comm] using add_le_add (hf hx hy) (hg hx hy)

/-- Pointwise sums preserve decreasing differences on `S × T`. -/
theorem HasDecreasingDifferencesOn.add {f g : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasDecreasingDifferencesOn f S T) (hg : HasDecreasingDifferencesOn g S T) :
    HasDecreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [add_add_add_comm] using
    add_le_add (hf hx₁ hx₂ hy₁ hy₂ hx hy) (hg hx₁ hx₂ hy₁ hy₂ hx hy)

/-- Finite sums preserve increasing differences. -/
theorem hasIncreasingDifferences_sum {ι : Type*} (I : Finset ι) {F : ι → α → β → γ}
    (hF : ∀ i ∈ I, HasIncreasingDifferences (F i)) :
    HasIncreasingDifferences (fun x y ↦ ∑ i ∈ I, F i x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [← Finset.sum_add_distrib] using Finset.sum_le_sum fun i hi ↦ hF i hi hx hy

/-- Finite sums preserve increasing differences on `S × T`. -/
theorem hasIncreasingDifferencesOn_sum {ι : Type*} (I : Finset ι) {F : ι → α → β → γ}
    {S : Set α} {T : Set β} (hF : ∀ i ∈ I, HasIncreasingDifferencesOn (F i) S T) :
    HasIncreasingDifferencesOn (fun x y ↦ ∑ i ∈ I, F i x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [← Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i hi ↦ hF i hi hx₁ hx₂ hy₁ hy₂ hx hy

/-- Finite sums preserve decreasing differences. -/
theorem hasDecreasingDifferences_sum {ι : Type*} (I : Finset ι) {F : ι → α → β → γ}
    (hF : ∀ i ∈ I, HasDecreasingDifferences (F i)) :
    HasDecreasingDifferences (fun x y ↦ ∑ i ∈ I, F i x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [← Finset.sum_add_distrib] using Finset.sum_le_sum fun i hi ↦ hF i hi hx hy

/-- Finite sums preserve decreasing differences on `S × T`. -/
theorem hasDecreasingDifferencesOn_sum {ι : Type*} (I : Finset ι) {F : ι → α → β → γ}
    {S : Set α} {T : Set β} (hF : ∀ i ∈ I, HasDecreasingDifferencesOn (F i) S T) :
    HasDecreasingDifferencesOn (fun x y ↦ ∑ i ∈ I, F i x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [← Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i hi ↦ hF i hi hx₁ hx₂ hy₁ hy₂ hx hy

end DifferencesAddMonoid

section StrictDifferencesAddMonoid

section BothStrict

variable {α β γ : Type*} [LT α] [LT β] [AddCommMonoid γ] [Preorder γ]
  [AddLeftStrictMono γ] [AddRightStrictMono γ]

/-- Pointwise sums preserve strict increasing differences. -/
theorem HasStrictIncreasingDifferences.add {f g : α → β → γ}
    (hf : HasStrictIncreasingDifferences f) (hg : HasStrictIncreasingDifferences g) :
    HasStrictIncreasingDifferences (fun x y ↦ f x y + g x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [add_add_add_comm] using add_lt_add (hf hx hy) (hg hx hy)

/-- Pointwise sums preserve strict increasing differences on `S × T`. -/
theorem HasStrictIncreasingDifferencesOn.add {f g : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasStrictIncreasingDifferencesOn f S T)
    (hg : HasStrictIncreasingDifferencesOn g S T) :
    HasStrictIncreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [add_add_add_comm] using
    add_lt_add (hf hx₁ hx₂ hy₁ hy₂ hx hy) (hg hx₁ hx₂ hy₁ hy₂ hx hy)

/-- Pointwise sums preserve strict decreasing differences. -/
theorem HasStrictDecreasingDifferences.add {f g : α → β → γ}
    (hf : HasStrictDecreasingDifferences f) (hg : HasStrictDecreasingDifferences g) :
    HasStrictDecreasingDifferences (fun x y ↦ f x y + g x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [add_add_add_comm] using add_lt_add (hf hx hy) (hg hx hy)

/-- Pointwise sums preserve strict decreasing differences on `S × T`. -/
theorem HasStrictDecreasingDifferencesOn.add {f g : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasStrictDecreasingDifferencesOn f S T)
    (hg : HasStrictDecreasingDifferencesOn g S T) :
    HasStrictDecreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [add_add_add_comm] using
    add_lt_add (hf hx₁ hx₂ hy₁ hy₂ hx hy) (hg hx₁ hx₂ hy₁ hy₂ hx hy)

end BothStrict

section MixedStrictWeak

variable {α β γ : Type*} [PartialOrder α] [PartialOrder β]
  [AddCommMonoid γ] [Preorder γ] [IsOrderedAddMonoid γ] [AddLeftStrictMono γ]

/-- Pointwise sum of strict increasing differences with weak increasing differences is strict. -/
theorem HasStrictIncreasingDifferences.add_left {f g : α → β → γ}
    (hf : HasStrictIncreasingDifferences f) (hg : HasIncreasingDifferences g) :
    HasStrictIncreasingDifferences (fun x y ↦ f x y + g x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [add_add_add_comm] using add_lt_add_of_lt_of_le (hf hx hy) (hg hx.le hy.le)

/-- Pointwise sum of weak increasing differences with strict increasing differences is strict. -/
theorem HasStrictIncreasingDifferences.add_right {f g : α → β → γ}
    (hf : HasIncreasingDifferences f) (hg : HasStrictIncreasingDifferences g) :
    HasStrictIncreasingDifferences (fun x y ↦ f x y + g x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [add_add_add_comm] using add_lt_add_of_le_of_lt (hf hx.le hy.le) (hg hx hy)

/-- Sum of strict increasing differences with weak increasing differences on `S × T` is strict. -/
theorem HasStrictIncreasingDifferencesOn.add_left {f g : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasStrictIncreasingDifferencesOn f S T) (hg : HasIncreasingDifferencesOn g S T) :
    HasStrictIncreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [add_add_add_comm] using
    add_lt_add_of_lt_of_le (hf hx₁ hx₂ hy₁ hy₂ hx hy) (hg hx₁ hx₂ hy₁ hy₂ hx.le hy.le)

/-- Sum of weak increasing differences with strict increasing differences on `S × T` is strict. -/
theorem HasStrictIncreasingDifferencesOn.add_right {f g : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasIncreasingDifferencesOn f S T) (hg : HasStrictIncreasingDifferencesOn g S T) :
    HasStrictIncreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [add_add_add_comm] using
    add_lt_add_of_le_of_lt (hf hx₁ hx₂ hy₁ hy₂ hx.le hy.le) (hg hx₁ hx₂ hy₁ hy₂ hx hy)

/-- Pointwise sum of strict decreasing differences with weak decreasing differences is strict. -/
theorem HasStrictDecreasingDifferences.add_left {f g : α → β → γ}
    (hf : HasStrictDecreasingDifferences f) (hg : HasDecreasingDifferences g) :
    HasStrictDecreasingDifferences (fun x y ↦ f x y + g x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [add_add_add_comm] using add_lt_add_of_lt_of_le (hf hx hy) (hg hx.le hy.le)

/-- Pointwise sum of weak decreasing differences with strict decreasing differences is strict. -/
theorem HasStrictDecreasingDifferences.add_right {f g : α → β → γ}
    (hf : HasDecreasingDifferences f) (hg : HasStrictDecreasingDifferences g) :
    HasStrictDecreasingDifferences (fun x y ↦ f x y + g x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [add_add_add_comm] using add_lt_add_of_le_of_lt (hf hx.le hy.le) (hg hx hy)

/-- Sum of strict decreasing differences with weak decreasing differences on `S × T` is strict. -/
theorem HasStrictDecreasingDifferencesOn.add_left {f g : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasStrictDecreasingDifferencesOn f S T) (hg : HasDecreasingDifferencesOn g S T) :
    HasStrictDecreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [add_add_add_comm] using
    add_lt_add_of_lt_of_le (hf hx₁ hx₂ hy₁ hy₂ hx hy) (hg hx₁ hx₂ hy₁ hy₂ hx.le hy.le)

/-- Sum of weak decreasing differences with strict decreasing differences on `S × T` is strict. -/
theorem HasStrictDecreasingDifferencesOn.add_right {f g : α → β → γ} {S : Set α} {T : Set β}
    (hf : HasDecreasingDifferencesOn f S T) (hg : HasStrictDecreasingDifferencesOn g S T) :
    HasStrictDecreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [add_add_add_comm] using
    add_lt_add_of_le_of_lt (hf hx₁ hx₂ hy₁ hy₂ hx.le hy.le) (hg hx₁ hx₂ hy₁ hy₂ hx hy)

end MixedStrictWeak

end StrictDifferencesAddMonoid

section DifferencesSMul

variable {R α β γ : Type*} [Zero R] [Preorder R] [LE α] [LE β]
  [AddZeroClass γ] [Preorder γ] [DistribSMul R γ] [PosSMulMono R γ]

/-- Nonnegative scalar multiplication preserves increasing differences. -/
theorem HasIncreasingDifferences.smul_nonneg {f : α → β → γ} {c : R} (hc : 0 ≤ c)
    (hf : HasIncreasingDifferences f) :
    HasIncreasingDifferences (fun x y ↦ c • f x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [← smul_add] using smul_le_smul_of_nonneg_left (hf hx hy) hc

/-- Nonnegative scalar multiplication preserves increasing differences on `S × T`. -/
theorem HasIncreasingDifferencesOn.smul_nonneg {f : α → β → γ} {S : Set α} {T : Set β}
    {c : R} (hc : 0 ≤ c) (hf : HasIncreasingDifferencesOn f S T) :
    HasIncreasingDifferencesOn (fun x y ↦ c • f x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [← smul_add] using smul_le_smul_of_nonneg_left (hf hx₁ hx₂ hy₁ hy₂ hx hy) hc

/-- Nonnegative scalar multiplication preserves decreasing differences. -/
theorem HasDecreasingDifferences.smul_nonneg {f : α → β → γ} {c : R} (hc : 0 ≤ c)
    (hf : HasDecreasingDifferences f) :
    HasDecreasingDifferences (fun x y ↦ c • f x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [← smul_add] using smul_le_smul_of_nonneg_left (hf hx hy) hc

/-- Nonnegative scalar multiplication preserves decreasing differences on `S × T`. -/
theorem HasDecreasingDifferencesOn.smul_nonneg {f : α → β → γ} {S : Set α} {T : Set β}
    {c : R} (hc : 0 ≤ c) (hf : HasDecreasingDifferencesOn f S T) :
    HasDecreasingDifferencesOn (fun x y ↦ c • f x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [← smul_add] using smul_le_smul_of_nonneg_left (hf hx₁ hx₂ hy₁ hy₂ hx hy) hc

end DifferencesSMul

section StrictDifferencesSMul

variable {R α β γ : Type*} [Zero R] [Preorder R] [LT α] [LT β]
  [AddZeroClass γ] [Preorder γ] [DistribSMul R γ] [PosSMulStrictMono R γ]

/-- Positive scalar multiplication preserves strict increasing differences. -/
theorem HasStrictIncreasingDifferences.smul_pos {f : α → β → γ} {c : R} (hc : 0 < c)
    (hf : HasStrictIncreasingDifferences f) :
    HasStrictIncreasingDifferences (fun x y ↦ c • f x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [← smul_add] using smul_lt_smul_of_pos_left (hf hx hy) hc

/-- Positive scalar multiplication preserves strict increasing differences on `S × T`. -/
theorem HasStrictIncreasingDifferencesOn.smul_pos {f : α → β → γ} {S : Set α} {T : Set β}
    {c : R} (hc : 0 < c) (hf : HasStrictIncreasingDifferencesOn f S T) :
    HasStrictIncreasingDifferencesOn (fun x y ↦ c • f x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [← smul_add] using smul_lt_smul_of_pos_left (hf hx₁ hx₂ hy₁ hy₂ hx hy) hc

/-- Positive scalar multiplication preserves strict decreasing differences. -/
theorem HasStrictDecreasingDifferences.smul_pos {f : α → β → γ} {c : R} (hc : 0 < c)
    (hf : HasStrictDecreasingDifferences f) :
    HasStrictDecreasingDifferences (fun x y ↦ c • f x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  simpa only [← smul_add] using smul_lt_smul_of_pos_left (hf hx hy) hc

/-- Positive scalar multiplication preserves strict decreasing differences on `S × T`. -/
theorem HasStrictDecreasingDifferencesOn.smul_pos {f : α → β → γ} {S : Set α} {T : Set β}
    {c : R} (hc : 0 < c) (hf : HasStrictDecreasingDifferencesOn f S T) :
    HasStrictDecreasingDifferencesOn (fun x y ↦ c • f x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [← smul_add] using smul_lt_smul_of_pos_left (hf hx₁ hx₂ hy₁ hy₂ hx hy) hc

end StrictDifferencesSMul

section DifferencesConstMul

/-- Nonnegative left multiplication preserves increasing differences on `S × T`. -/
theorem HasIncreasingDifferencesOn.const_smul {α β γ : Type*} [LE α] [LE β]
    [Mul γ] [Zero γ] [Add γ] [Preorder γ] [LeftDistribClass γ] [PosMulMono γ]
    {f : α → β → γ} {S : Set α} {T : Set β} {c : γ} (hc : 0 ≤ c)
    (hf : HasIncreasingDifferencesOn f S T) :
    HasIncreasingDifferencesOn (fun x y ↦ c * f x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [← mul_add] using mul_le_mul_of_nonneg_left (hf hx₁ hx₂ hy₁ hy₂ hx hy) hc

/-- Positive left multiplication preserves strict increasing differences on `S × T`. -/
theorem HasStrictIncreasingDifferencesOn.const_smul {α β γ : Type*} [LT α] [LT β]
    [Mul γ] [Zero γ] [Add γ] [Preorder γ] [LeftDistribClass γ] [PosMulStrictMono γ]
    {f : α → β → γ} {S : Set α} {T : Set β} {c : γ} (hc : 0 < c)
    (hf : HasStrictIncreasingDifferencesOn f S T) :
    HasStrictIncreasingDifferencesOn (fun x y ↦ c * f x y) S T := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  simpa only [← mul_add] using mul_lt_mul_of_pos_left (hf hx₁ hx₂ hy₁ hy₂ hx hy) hc

end DifferencesConstMul

section DifferencesReparametrization

variable {α β γ P : Type*} [Preorder α] [Preorder β] [Preorder P] [Add γ]

/-- Composition with a monotone parameter reparametrization preserves increasing differences. -/
theorem HasIncreasingDifferencesOn.comp_mono [LE γ] {f : α → β → γ}
    {S : Set α} {T : Set β} {P₀ : Set P} {φ : P → β}
    (hf : HasIncreasingDifferencesOn f S T) (hmaps : ∀ p ∈ P₀, φ p ∈ T)
    (hmono : MonotoneOn φ P₀) :
    HasIncreasingDifferencesOn (fun x p ↦ f x (φ p)) S P₀ :=
  fun _ hx₁ _ hx₂ _ hp₁ _ hp₂ hx hp ↦
    hf hx₁ hx₂ (hmaps _ hp₁) (hmaps _ hp₂) hx (hmono hp₁ hp₂ hp)

/-- Composition with an antitone parameter reparametrization turns increasing differences into
decreasing differences. -/
theorem HasIncreasingDifferencesOn.comp_anti [LE γ] {f : α → β → γ}
    {S : Set α} {T : Set β} {P₀ : Set P} {φ : P → β}
    (hf : HasIncreasingDifferencesOn f S T) (hmaps : ∀ p ∈ P₀, φ p ∈ T)
    (hanti : AntitoneOn φ P₀) :
    HasDecreasingDifferencesOn (fun x p ↦ f x (φ p)) S P₀ :=
  fun _ hx₁ _ hx₂ _ hp₁ _ hp₂ hx hp ↦
    hf hx₁ hx₂ (hmaps _ hp₂) (hmaps _ hp₁) hx (hanti hp₁ hp₂ hp)

/-- Composition with a monotone parameter reparametrization preserves decreasing differences. -/
theorem HasDecreasingDifferencesOn.comp_mono [LE γ] {f : α → β → γ}
    {S : Set α} {T : Set β} {P₀ : Set P} {φ : P → β}
    (hf : HasDecreasingDifferencesOn f S T) (hmaps : ∀ p ∈ P₀, φ p ∈ T)
    (hmono : MonotoneOn φ P₀) :
    HasDecreasingDifferencesOn (fun x p ↦ f x (φ p)) S P₀ :=
  fun _ hx₁ _ hx₂ _ hp₁ _ hp₂ hx hp ↦
    hf hx₁ hx₂ (hmaps _ hp₁) (hmaps _ hp₂) hx (hmono hp₁ hp₂ hp)

/-- Composition with an antitone parameter reparametrization turns decreasing differences into
increasing differences. -/
theorem HasDecreasingDifferencesOn.comp_anti [LE γ] {f : α → β → γ}
    {S : Set α} {T : Set β} {P₀ : Set P} {φ : P → β}
    (hf : HasDecreasingDifferencesOn f S T) (hmaps : ∀ p ∈ P₀, φ p ∈ T)
    (hanti : AntitoneOn φ P₀) :
    HasIncreasingDifferencesOn (fun x p ↦ f x (φ p)) S P₀ :=
  fun _ hx₁ _ hx₂ _ hp₁ _ hp₂ hx hp ↦
    hf hx₁ hx₂ (hmaps _ hp₂) (hmaps _ hp₁) hx (hanti hp₁ hp₂ hp)

/-- Composition with a strictly monotone parameter reparametrization preserves strict increasing
differences. -/
theorem HasStrictIncreasingDifferencesOn.comp_strictMono [LT γ] {f : α → β → γ}
    {S : Set α} {T : Set β} {P₀ : Set P} {φ : P → β}
    (hf : HasStrictIncreasingDifferencesOn f S T) (hmaps : ∀ p ∈ P₀, φ p ∈ T)
    (hmono : StrictMonoOn φ P₀) :
    HasStrictIncreasingDifferencesOn (fun x p ↦ f x (φ p)) S P₀ :=
  fun _ hx₁ _ hx₂ _ hp₁ _ hp₂ hx hp ↦
    hf hx₁ hx₂ (hmaps _ hp₁) (hmaps _ hp₂) hx (hmono hp₁ hp₂ hp)

/-- Composition with a strictly antitone parameter reparametrization turns strict increasing
differences into strict decreasing differences. -/
theorem HasStrictIncreasingDifferencesOn.comp_strictAnti [LT γ] {f : α → β → γ}
    {S : Set α} {T : Set β} {P₀ : Set P} {φ : P → β}
    (hf : HasStrictIncreasingDifferencesOn f S T) (hmaps : ∀ p ∈ P₀, φ p ∈ T)
    (hanti : StrictAntiOn φ P₀) :
    HasStrictDecreasingDifferencesOn (fun x p ↦ f x (φ p)) S P₀ :=
  fun _ hx₁ _ hx₂ _ hp₁ _ hp₂ hx hp ↦
    hf hx₁ hx₂ (hmaps _ hp₂) (hmaps _ hp₁) hx (hanti hp₁ hp₂ hp)

/-- Composition with a strictly monotone parameter reparametrization preserves strict decreasing
differences. -/
theorem HasStrictDecreasingDifferencesOn.comp_strictMono [LT γ] {f : α → β → γ}
    {S : Set α} {T : Set β} {P₀ : Set P} {φ : P → β}
    (hf : HasStrictDecreasingDifferencesOn f S T) (hmaps : ∀ p ∈ P₀, φ p ∈ T)
    (hmono : StrictMonoOn φ P₀) :
    HasStrictDecreasingDifferencesOn (fun x p ↦ f x (φ p)) S P₀ :=
  fun _ hx₁ _ hx₂ _ hp₁ _ hp₂ hx hp ↦
    hf hx₁ hx₂ (hmaps _ hp₁) (hmaps _ hp₂) hx (hmono hp₁ hp₂ hp)

/-- Composition with a strictly antitone parameter reparametrization turns strict decreasing
differences into strict increasing differences. -/
theorem HasStrictDecreasingDifferencesOn.comp_strictAnti [LT γ] {f : α → β → γ}
    {S : Set α} {T : Set β} {P₀ : Set P} {φ : P → β}
    (hf : HasStrictDecreasingDifferencesOn f S T) (hmaps : ∀ p ∈ P₀, φ p ∈ T)
    (hanti : StrictAntiOn φ P₀) :
    HasStrictIncreasingDifferencesOn (fun x p ↦ f x (φ p)) S P₀ :=
  fun _ hx₁ _ hx₂ _ hp₁ _ hp₂ hx hp ↦
    hf hx₁ hx₂ (hmaps _ hp₂) (hmaps _ hp₁) hx (hanti hp₁ hp₂ hp)

end DifferencesReparametrization

section DifferencesGroup

variable {α β γ : Type*} [LE α] [LE β] [AddCommGroup γ] [PartialOrder γ] [IsOrderedAddMonoid γ]

private lemma add_le_add_iff_sub_le_sub (a b c d : γ) :
    a + b ≤ c + d ↔ a - c ≤ d - b := by
  rw [sub_le_iff_le_add', ← add_sub_assoc, ← le_sub_iff_add_le]

/-- Difference characterization of `HasIncreasingDifferencesOn` in an ordered abelian group:
`f x₁ y₂ - f x₁ y₁ ≤ f x₂ y₂ - f x₂ y₁`. -/
theorem hasIncreasingDifferencesOn_iff_sub_le {f : α → β → γ} {S : Set α} {T : Set β} :
    HasIncreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ - f x₁ y₁ ≤ f x₂ y₂ - f x₂ y₁ := by
  simp only [hasIncreasingDifferencesOn_iff, add_le_add_iff_sub_le_sub]

/-- Difference characterization of `HasIncreasingDifferences` in an ordered abelian group. -/
theorem hasIncreasingDifferences_iff_sub_le {f : α → β → γ} :
    HasIncreasingDifferences f ↔
      ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ - f x₁ y₁ ≤ f x₂ y₂ - f x₂ y₁ := by
  simp only [hasIncreasingDifferences_iff, add_le_add_iff_sub_le_sub]

/-- Difference characterization of `HasDecreasingDifferencesOn` in an ordered abelian group:
`f x₂ y₂ - f x₂ y₁ ≤ f x₁ y₂ - f x₁ y₁`. -/
theorem hasDecreasingDifferencesOn_iff_sub_le {f : α → β → γ} {S : Set α} {T : Set β} :
    HasDecreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ ≤ x₂ → y₁ ≤ y₂ → f x₂ y₂ - f x₂ y₁ ≤ f x₁ y₂ - f x₁ y₁ := by
  refine ⟨fun h x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy ↦ ?_,
    fun h x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy ↦ ?_⟩
  · have h' := h hx₁ hx₂ hy₁ hy₂ hx hy
    rwa [add_comm (f x₁ y₁), add_comm (f x₁ y₂), add_le_add_iff_sub_le_sub] at h'
  · rw [add_comm (f x₁ y₁), add_comm (f x₁ y₂), add_le_add_iff_sub_le_sub]
    exact h hx₁ hx₂ hy₁ hy₂ hx hy

/-- Difference characterization of `HasDecreasingDifferences` in an ordered abelian group. -/
theorem hasDecreasingDifferences_iff_sub_le {f : α → β → γ} :
    HasDecreasingDifferences f ↔
      ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₂ y₂ - f x₂ y₁ ≤ f x₁ y₂ - f x₁ y₁ := by
  rw [hasDecreasingDifferences_iff_on_univ, hasDecreasingDifferencesOn_iff_sub_le]; simp

/-- Decreasing differences are equivalent to increasing differences of the negation. -/
theorem hasDecreasingDifferences_iff_neg {f : α → β → γ} :
    HasDecreasingDifferences f ↔ HasIncreasingDifferences (fun x y ↦ -f x y) := by
  simp only [hasDecreasingDifferences_iff, hasIncreasingDifferences_iff, ← neg_add, neg_le_neg_iff]

/-- Decreasing differences on `S × T` are equivalent to increasing differences of the negation on
`S × T`. -/
theorem hasDecreasingDifferencesOn_iff_neg {f : α → β → γ} {S : Set α} {T : Set β} :
    HasDecreasingDifferencesOn f S T ↔ HasIncreasingDifferencesOn (fun x y ↦ -f x y) S T := by
  simp only [hasDecreasingDifferencesOn_iff, hasIncreasingDifferencesOn_iff, ← neg_add,
    neg_le_neg_iff]

/-- Negation equivalence for increasing differences on `S × T`. -/
theorem hasIncreasingDifferencesOn_neg_iff {f : α → β → γ} {S : Set α} {T : Set β} :
    HasIncreasingDifferencesOn (fun x y ↦ -f x y) S T ↔ HasDecreasingDifferencesOn f S T :=
  hasDecreasingDifferencesOn_iff_neg.symm

end DifferencesGroup

section StrictDifferencesGroup

variable {α β γ : Type*} [LT α] [LT β] [AddCommGroup γ] [PartialOrder γ] [IsOrderedAddMonoid γ]

private lemma add_lt_add_iff_sub_lt_sub (a b c d : γ) :
    a + b < c + d ↔ a - c < d - b := by
  rw [sub_lt_iff_lt_add', ← add_sub_assoc, ← lt_sub_iff_add_lt]

/-- Difference characterization of `HasStrictIncreasingDifferencesOn` in an ordered abelian group:
`f x₁ y₂ - f x₁ y₁ < f x₂ y₂ - f x₂ y₁`. -/
theorem hasStrictIncreasingDifferencesOn_iff_sub_lt {f : α → β → γ} {S : Set α} {T : Set β} :
    HasStrictIncreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ < x₂ → y₁ < y₂ → f x₁ y₂ - f x₁ y₁ < f x₂ y₂ - f x₂ y₁ := by
  simp only [hasStrictIncreasingDifferencesOn_iff, add_lt_add_iff_sub_lt_sub]

/-- Difference characterization of `HasStrictIncreasingDifferences` in an ordered abelian group.
-/
theorem hasStrictIncreasingDifferences_iff_sub_lt {f : α → β → γ} :
    HasStrictIncreasingDifferences f ↔
      ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ →
        f x₁ y₂ - f x₁ y₁ < f x₂ y₂ - f x₂ y₁ := by
  simp only [hasStrictIncreasingDifferences_iff, add_lt_add_iff_sub_lt_sub]

/-- Difference characterization of `HasStrictDecreasingDifferencesOn` in an ordered abelian group:
`f x₂ y₂ - f x₂ y₁ < f x₁ y₂ - f x₁ y₁`. -/
theorem hasStrictDecreasingDifferencesOn_iff_sub_lt {f : α → β → γ} {S : Set α} {T : Set β} :
    HasStrictDecreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T →
        x₁ < x₂ → y₁ < y₂ → f x₂ y₂ - f x₂ y₁ < f x₁ y₂ - f x₁ y₁ := by
  refine ⟨fun h x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy ↦ ?_,
    fun h x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy ↦ ?_⟩
  · have h' := h hx₁ hx₂ hy₁ hy₂ hx hy
    rwa [add_comm (f x₁ y₁), add_comm (f x₁ y₂), add_lt_add_iff_sub_lt_sub] at h'
  · rw [add_comm (f x₁ y₁), add_comm (f x₁ y₂), add_lt_add_iff_sub_lt_sub]
    exact h hx₁ hx₂ hy₁ hy₂ hx hy

/-- Difference characterization of `HasStrictDecreasingDifferences` in an ordered abelian group.
-/
theorem hasStrictDecreasingDifferences_iff_sub_lt {f : α → β → γ} :
    HasStrictDecreasingDifferences f ↔
      ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ →
        f x₂ y₂ - f x₂ y₁ < f x₁ y₂ - f x₁ y₁ := by
  rw [hasStrictDecreasingDifferences_iff_on_univ, hasStrictDecreasingDifferencesOn_iff_sub_lt]; simp

/-- Strict decreasing differences are equivalent to strict increasing differences of the negation.
-/
theorem hasStrictDecreasingDifferences_iff_neg {f : α → β → γ} :
    HasStrictDecreasingDifferences f ↔ HasStrictIncreasingDifferences (fun x y ↦ -f x y) := by
  simp only [hasStrictDecreasingDifferences_iff, hasStrictIncreasingDifferences_iff, ← neg_add,
    neg_lt_neg_iff]

/-- Strict decreasing differences on `S × T` are equivalent to strict increasing differences of
the negation on `S × T`. -/
theorem hasStrictDecreasingDifferencesOn_iff_neg {f : α → β → γ} {S : Set α} {T : Set β} :
    HasStrictDecreasingDifferencesOn f S T ↔
      HasStrictIncreasingDifferencesOn (fun x y ↦ -f x y) S T := by
  simp only [hasStrictDecreasingDifferencesOn_iff, hasStrictIncreasingDifferencesOn_iff,
    ← neg_add, neg_lt_neg_iff]

/-- Negation equivalence for strict increasing differences on `S × T`. -/
theorem hasStrictIncreasingDifferencesOn_neg_iff {f : α → β → γ} {S : Set α} {T : Set β} :
    HasStrictIncreasingDifferencesOn (fun x y ↦ -f x y) S T ↔
      HasStrictDecreasingDifferencesOn f S T :=
  hasStrictDecreasingDifferencesOn_iff_neg.symm

end StrictDifferencesGroup

section DifferencesGroupPartialOrder

variable {α β γ : Type*} [PartialOrder α] [PartialOrder β]
  [AddCommGroup γ] [PartialOrder γ] [IsOrderedAddMonoid γ]

private lemma add_le_add_iff_sub_le_sub' (a b c d : γ) :
    a + b ≤ c + d ↔ b - c ≤ d - a := by
  rw [add_comm a b, add_le_add_iff_sub_le_sub]

private lemma add_lt_add_iff_sub_lt_sub' (a b c d : γ) :
    a + b < c + d ↔ b - c < d - a := by
  rw [add_comm a b, add_lt_add_iff_sub_lt_sub]

/-- Strict-pair difference characterization of `HasIncreasingDifferencesOn`:
`f x₂ y₁ - f x₁ y₁ ≤ f x₂ y₂ - f x₁ y₂` for all `x₁ < x₂` in `S` and `y₁ < y₂` in `T`. -/
theorem hasIncreasingDifferencesOn_iff_lt_sub_le {f : α → β → γ} {S : Set α} {T : Set β} :
    HasIncreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → x₁ < x₂ →
        ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T → y₁ < y₂ →
          f x₂ y₁ - f x₁ y₁ ≤ f x₂ y₂ - f x₁ y₂ := by
  refine ⟨fun hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy ↦ ?_,
    fun hf x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy ↦ ?_⟩
  · have h := hf hx₁ hx₂ hy₁ hy₂ hx.le hy.le
    rwa [add_le_add_iff_sub_le_sub'] at h
  · rcases hx.eq_or_lt with rfl | hlt_x
    · simp only [add_comm, le_rfl]
    · rcases hy.eq_or_lt with rfl | hlt_y
      · exact le_rfl
      · rw [add_le_add_iff_sub_le_sub']
        exact hf hx₁ hx₂ hlt_x hy₁ hy₂ hlt_y

/-- Strict-pair difference characterization of `HasDecreasingDifferencesOn`:
`f x₂ y₂ - f x₁ y₂ ≤ f x₂ y₁ - f x₁ y₁` for all `x₁ < x₂` in `S` and `y₁ < y₂` in `T`. -/
theorem hasDecreasingDifferencesOn_iff_lt_sub_le {f : α → β → γ} {S : Set α} {T : Set β} :
    HasDecreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → x₁ < x₂ →
        ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T → y₁ < y₂ →
          f x₂ y₂ - f x₁ y₂ ≤ f x₂ y₁ - f x₁ y₁ := by
  refine ⟨fun hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy ↦ ?_,
    fun hf x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy ↦ ?_⟩
  · have h := hf hx₁ hx₂ hy₁ hy₂ hx.le hy.le
    rwa [add_le_add_iff_sub_le_sub'] at h
  · rcases hx.eq_or_lt with rfl | hlt_x
    · simp only [add_comm, le_rfl]
    · rcases hy.eq_or_lt with rfl | hlt_y
      · exact le_rfl
      · rw [add_le_add_iff_sub_le_sub']
        exact hf hx₁ hx₂ hlt_x hy₁ hy₂ hlt_y

/-- Strict-pair difference characterization of `HasStrictIncreasingDifferencesOn`:
`f x₂ y₁ - f x₁ y₁ < f x₂ y₂ - f x₁ y₂` for all `x₁ < x₂` in `S` and `y₁ < y₂` in `T`. -/
theorem hasStrictIncreasingDifferencesOn_iff_lt_sub_lt {f : α → β → γ} {S : Set α} {T : Set β} :
    HasStrictIncreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → x₁ < x₂ →
        ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T → y₁ < y₂ →
          f x₂ y₁ - f x₁ y₁ < f x₂ y₂ - f x₁ y₂ := by
  refine ⟨fun hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy ↦ ?_,
    fun hf x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy ↦ ?_⟩
  · have h := hf hx₁ hx₂ hy₁ hy₂ hx hy
    rwa [add_lt_add_iff_sub_lt_sub'] at h
  · rw [add_lt_add_iff_sub_lt_sub']
    exact hf hx₁ hx₂ hx hy₁ hy₂ hy

/-- Strict-pair difference characterization of `HasStrictDecreasingDifferencesOn`:
`f x₂ y₂ - f x₁ y₂ < f x₂ y₁ - f x₁ y₁` for all `x₁ < x₂` in `S` and `y₁ < y₂` in `T`. -/
theorem hasStrictDecreasingDifferencesOn_iff_lt_sub_lt {f : α → β → γ} {S : Set α} {T : Set β} :
    HasStrictDecreasingDifferencesOn f S T ↔
      ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → x₁ < x₂ →
        ∀ ⦃y₁ : β⦄, y₁ ∈ T → ∀ ⦃y₂ : β⦄, y₂ ∈ T → y₁ < y₂ →
          f x₂ y₂ - f x₁ y₂ < f x₂ y₁ - f x₁ y₁ := by
  refine ⟨fun hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy ↦ ?_,
    fun hf x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy ↦ ?_⟩
  · have h := hf hx₁ hx₂ hy₁ hy₂ hx hy
    rwa [add_lt_add_iff_sub_lt_sub'] at h
  · rw [add_lt_add_iff_sub_lt_sub']
    exact hf hx₁ hx₂ hx hy₁ hy₂ hy

end DifferencesGroupPartialOrder

/-! ### Discrete unit-step characterizations on `ℕ` -/

section UnitStepNat

variable {γ : Type*} [AddCommGroup γ] [PartialOrder γ] [IsOrderedAddMonoid γ]

private lemma sub_le_sub_of_unit_step_nat_right {g₁ g₂ : ℕ → γ}
    (hstep : ∀ a : ℕ, g₁ (a + 1) - g₁ a ≤ g₂ (a + 1) - g₂ a) {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) :
    g₁ y₂ - g₁ y₁ ≤ g₂ y₂ - g₂ y₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
  clear hy
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum := add_le_add (hstep (y₁ + k)) ih
    simpa only [← Nat.add_assoc, sub_add_sub_cancel] using hsum

/-- Unit-step characterization of increasing differences on `ℕ × ℕ`: if every unit rectangle has
nondecreasing increments `f s (a + 1) - f s a ≤ f (s + 1) (a + 1) - f (s + 1) a`, then `f` has
increasing differences. -/
theorem hasIncreasingDifferences_of_unit_step_nat {f : ℕ → ℕ → γ}
    (hstep : ∀ s a : ℕ, f s (a + 1) - f s a ≤ f (s + 1) (a + 1) - f (s + 1) a) :
    HasIncreasingDifferences f := by
  rw [hasIncreasingDifferences_iff_sub_le]
  intro x₁ x₂ y₁ y₂ hx hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction m with
  | zero => simp
  | succ m ih =>
    exact ih.trans (sub_le_sub_of_unit_step_nat_right (hstep (x₁ + m)) hy)

/-- Unit-step characterization of decreasing differences on `ℕ × ℕ`. -/
theorem hasDecreasingDifferences_of_unit_step_nat {f : ℕ → ℕ → γ}
    (hstep : ∀ s a : ℕ, f (s + 1) (a + 1) - f (s + 1) a ≤ f s (a + 1) - f s a) :
    HasDecreasingDifferences f := by
  rw [hasDecreasingDifferences_iff_neg]
  refine hasIncreasingDifferences_of_unit_step_nat fun s a ↦ ?_
  have h := neg_le_neg (hstep s a)
  calc
    -f s (a + 1) - -f s a = -(f s (a + 1) - f s a) := by abel
    _ ≤ -(f (s + 1) (a + 1) - f (s + 1) a) := h
    _ = -f (s + 1) (a + 1) - -f (s + 1) a := by abel

/-- Unit-step characterization of increasing differences in the second argument on `S × ℕ`. -/
theorem hasIncreasingDifferencesOn_of_unit_step_nat_right {α : Type*} [Preorder α]
    {f : α → ℕ → γ} {S : Set α}
    (hstep : ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → x₁ ≤ x₂ →
      ∀ a : ℕ, f x₁ (a + 1) - f x₁ a ≤ f x₂ (a + 1) - f x₂ a) :
    HasIncreasingDifferencesOn f S Set.univ := by
  rw [hasIncreasingDifferencesOn_iff_sub_le]
  intro x₁ hx₁ x₂ hx₂ y₁ _ y₂ _ hx hy
  exact sub_le_sub_of_unit_step_nat_right (hstep hx₁ hx₂ hx) hy

/-- Unit-step characterization of decreasing differences in the second argument on `S × ℕ`:
if `x₁ ≤ x₂` in `S` implies `f x₂ (a + 1) - f x₂ a ≤ f x₁ (a + 1) - f x₁ a` for all `a : ℕ`,
then `f` has decreasing differences on `S × Set.univ`. -/
theorem hasDecreasingDifferencesOn_of_unit_step_nat_right {α : Type*} [Preorder α]
    {f : α → ℕ → γ} {S : Set α}
    (hstep : ∀ ⦃x₁ : α⦄, x₁ ∈ S → ∀ ⦃x₂ : α⦄, x₂ ∈ S → x₁ ≤ x₂ →
      ∀ a : ℕ, f x₂ (a + 1) - f x₂ a ≤ f x₁ (a + 1) - f x₁ a) :
    HasDecreasingDifferencesOn f S Set.univ := by
  rw [hasDecreasingDifferencesOn_iff_sub_le]
  intro x₁ hx₁ x₂ hx₂ y₁ _ y₂ _ hx hy
  exact sub_le_sub_of_unit_step_nat_right (hstep hx₁ hx₂ hx) hy

end UnitStepNat

/-! ### Mean Value Theorem first-order derivative criteria -/

section CalculusCriteria

private lemma exists_deriv_diff_eq_slope {T : Type*} {f f' : ℝ → T → ℝ} {a b : ℝ} {T₀ : Set T}
    (hcont : ∀ t ∈ T₀, ContinuousOn (fun x ↦ f x t) (Set.Icc a b))
    (hderiv : ∀ t ∈ T₀, ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y ↦ f y t) (f' x t) x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc a b) (hx₂ : x₂ ∈ Set.Icc a b) (hx : x₁ < x₂)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) :
    ∃ ξ ∈ Set.Ioo a b,
      (f x₂ t₂ - f x₁ t₂) - (f x₂ t₁ - f x₁ t₁) =
        (x₂ - x₁) * (f' ξ t₂ - f' ξ t₁) := by
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hx₁.1 hx₂.2
  have hsub_oo : Set.Ioo x₁ x₂ ⊆ Set.Ioo a b :=
    fun z hz ↦ ⟨lt_of_le_of_lt hx₁.1 hz.1, lt_of_lt_of_le hz.2 hx₂.2⟩
  have hgc : ContinuousOn (fun x ↦ f x t₂ - f x t₁) (Set.Icc x₁ x₂) :=
    ((hcont t₂ ht₂).mono hsub).sub ((hcont t₁ ht₁).mono hsub)
  have hgd : ∀ x ∈ Set.Ioo x₁ x₂,
      HasDerivAt (fun y ↦ f y t₂ - f y t₁) (f' x t₂ - f' x t₁) x :=
    fun x hxoo ↦ (hderiv t₂ ht₂ x (hsub_oo hxoo)).sub (hderiv t₁ ht₁ x (hsub_oo hxoo))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f x t₂ - f x t₁)
    (fun x ↦ f' x t₂ - f' x t₁) hx hgc hgd
  refine ⟨ξ, hsub_oo hξ, ?_⟩
  have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.ne'
  rw [eq_div_iff hne] at hslope
  linarith

variable {T : Type*} [Preorder T]

/-- First-order Mean Value Theorem criterion for increasing differences on `[a, b] × T₀`. -/
theorem hasIncreasingDifferencesOn_of_hasDerivAt {f f' : ℝ → T → ℝ} {a b : ℝ} {T₀ : Set T}
    (hcont : ∀ t ∈ T₀, ContinuousOn (fun x ↦ f x t) (Set.Icc a b))
    (hderiv : ∀ t ∈ T₀, ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y ↦ f y t) (f' x t) x)
    (hmono : ∀ x ∈ Set.Ioo a b, MonotoneOn (f' x) T₀) :
    HasIncreasingDifferencesOn f (Set.Icc a b) T₀ := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  rcases eq_or_lt_of_le hx with rfl | hxlt
  · simp only [add_comm, le_rfl]
  · obtain ⟨ξ, hξ, heq⟩ := exists_deriv_diff_eq_slope hcont hderiv hx₁ hx₂ hxlt hy₁ hy₂
    have hle : f' ξ y₁ ≤ f' ξ y₂ := hmono ξ hξ hy₁ hy₂ hy
    have hmul : 0 ≤ (x₂ - x₁) * (f' ξ y₂ - f' ξ y₁) :=
      mul_nonneg (sub_pos.mpr hxlt).le (sub_nonneg.mpr hle)
    linarith

/-- First-order Mean Value Theorem criterion for decreasing differences on `[a, b] × T₀`. -/
theorem hasDecreasingDifferencesOn_of_hasDerivAt {f f' : ℝ → T → ℝ} {a b : ℝ} {T₀ : Set T}
    (hcont : ∀ t ∈ T₀, ContinuousOn (fun x ↦ f x t) (Set.Icc a b))
    (hderiv : ∀ t ∈ T₀, ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y ↦ f y t) (f' x t) x)
    (hanti : ∀ x ∈ Set.Ioo a b, AntitoneOn (f' x) T₀) :
    HasDecreasingDifferencesOn f (Set.Icc a b) T₀ := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  rcases eq_or_lt_of_le hx with rfl | hxlt
  · simp only [add_comm, le_rfl]
  · obtain ⟨ξ, hξ, heq⟩ := exists_deriv_diff_eq_slope hcont hderiv hx₁ hx₂ hxlt hy₁ hy₂
    have hle : f' ξ y₂ ≤ f' ξ y₁ := hanti ξ hξ hy₁ hy₂ hy
    have hmul : 0 ≤ (x₂ - x₁) * (f' ξ y₁ - f' ξ y₂) :=
      mul_nonneg (sub_pos.mpr hxlt).le (sub_nonneg.mpr hle)
    linarith

/-- First-order Mean Value Theorem criterion for strict increasing differences on `[a, b] × T₀`.
-/
theorem hasStrictIncreasingDifferencesOn_of_hasDerivAt {f f' : ℝ → T → ℝ} {a b : ℝ} {T₀ : Set T}
    (hcont : ∀ t ∈ T₀, ContinuousOn (fun x ↦ f x t) (Set.Icc a b))
    (hderiv : ∀ t ∈ T₀, ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y ↦ f y t) (f' x t) x)
    (hmono : ∀ x ∈ Set.Ioo a b, StrictMonoOn (f' x) T₀) :
    HasStrictIncreasingDifferencesOn f (Set.Icc a b) T₀ := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  obtain ⟨ξ, hξ, heq⟩ := exists_deriv_diff_eq_slope hcont hderiv hx₁ hx₂ hx hy₁ hy₂
  have hlt : f' ξ y₁ < f' ξ y₂ := hmono ξ hξ hy₁ hy₂ hy
  have hmul : 0 < (x₂ - x₁) * (f' ξ y₂ - f' ξ y₁) :=
    mul_pos (sub_pos.mpr hx) (sub_pos.mpr hlt)
  linarith

/-- First-order Mean Value Theorem criterion for strict decreasing differences on `[a, b] × T₀`.
-/
theorem hasStrictDecreasingDifferencesOn_of_hasDerivAt {f f' : ℝ → T → ℝ} {a b : ℝ} {T₀ : Set T}
    (hcont : ∀ t ∈ T₀, ContinuousOn (fun x ↦ f x t) (Set.Icc a b))
    (hderiv : ∀ t ∈ T₀, ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y ↦ f y t) (f' x t) x)
    (hanti : ∀ x ∈ Set.Ioo a b, StrictAntiOn (f' x) T₀) :
    HasStrictDecreasingDifferencesOn f (Set.Icc a b) T₀ := by
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  obtain ⟨ξ, hξ, heq⟩ := exists_deriv_diff_eq_slope hcont hderiv hx₁ hx₂ hx hy₁ hy₂
  have hlt : f' ξ y₂ < f' ξ y₁ := hanti ξ hξ hy₁ hy₂ hy
  have hmul : 0 < (x₂ - x₁) * (f' ξ y₁ - f' ξ y₂) :=
    mul_pos (sub_pos.mpr hx) (sub_pos.mpr hlt)
  linarith

end CalculusCriteria

/-! ### Topkis monotonicity on moving intervals -/

section TopkisMonotonicity

variable {X T γ : Type*} [LinearOrder X] [PartialOrder T]
  [AddCommMonoid γ] [Preorder γ] [IsOrderedAddMonoid γ]

/-- Topkis monotonicity on moving intervals (antitone case): if `a` and `b` are antitone on `T₀`,
`[a t, b t] ⊆ D_X` for all `t ∈ T₀`, and `f` has strict increasing differences on `D_X × T₀`, then
for any `t₁ < t₂` in `T₀`, every global minimizer `x₂` at `t₂` satisfies `x₂ ≤ x₁` for every
global minimizer `x₁` at `t₁`. -/
theorem le_of_lt_of_isMinOn_of_hasStrictIncreasingDifferencesOn
    {f : X → T → γ} {a b : T → X} {D_X : Set X} {T₀ : Set T}
    (ha : AntitoneOn a T₀) (hb : AntitoneOn b T₀)
    (hsub : ∀ t ∈ T₀, Set.Icc (a t) (b t) ⊆ D_X)
    (hf : HasStrictIncreasingDifferencesOn f D_X T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ < t₂)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ Set.Icc (a t₁) (b t₁)) (hx₂ : x₂ ∈ Set.Icc (a t₂) (b t₂))
    (hmin₁ : IsMinOn (fun x ↦ f x t₁) (Set.Icc (a t₁) (b t₁)) x₁)
    (hmin₂ : IsMinOn (fun x ↦ f x t₂) (Set.Icc (a t₂) (b t₂)) x₂) :
    x₂ ≤ x₁ := by
  by_contra! hlt
  have hx₂_in₁ : x₂ ∈ Set.Icc (a t₁) (b t₁) :=
    ⟨hx₁.1.trans hlt.le, hx₂.2.trans (hb ht₁ ht₂ ht.le)⟩
  have hx₁_in₂ : x₁ ∈ Set.Icc (a t₂) (b t₂) :=
    ⟨(ha ht₁ ht₂ ht.le).trans hx₁.1, hlt.le.trans hx₂.2⟩
  have hsum_lt : f x₁ t₂ + f x₂ t₁ < f x₁ t₁ + f x₂ t₂ :=
    hf (hsub t₁ ht₁ hx₁) (hsub t₁ ht₁ hx₂_in₁) ht₁ ht₂ hlt ht
  have hcontra : f x₁ t₂ + f x₂ t₁ < f x₂ t₁ + f x₁ t₂ :=
    lt_of_lt_of_le hsum_lt (add_le_add (hmin₁ hx₂_in₁) (hmin₂ hx₁_in₂))
  rw [add_comm (f x₁ t₂) (f x₂ t₁)] at hcontra
  exact lt_irrefl _ hcontra

/-- Every global-minimizer selector over antitone intervals `[a t, b t]` for an objective with
strict increasing differences is antitone on `T₀`. -/
theorem antitoneOn_selector_of_hasStrictIncreasingDifferencesOn
    {f : X → T → γ} {a b : T → X} {D_X : Set X} {T₀ : Set T} {xStar : T → X}
    (ha : AntitoneOn a T₀) (hb : AntitoneOn b T₀)
    (hsub : ∀ t ∈ T₀, Set.Icc (a t) (b t) ⊆ D_X)
    (hf : HasStrictIncreasingDifferencesOn f D_X T₀)
    (hmem : ∀ t ∈ T₀, xStar t ∈ Set.Icc (a t) (b t))
    (hmin : ∀ t ∈ T₀, IsMinOn (fun x ↦ f x t) (Set.Icc (a t) (b t)) (xStar t)) :
    AntitoneOn xStar T₀ :=
  fun _ ht₁ _ ht₂ hle ↦ (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    le_of_lt_of_isMinOn_of_hasStrictIncreasingDifferencesOn
      ha hb hsub hf ht₁ ht₂ hlt (hmem _ ht₁) (hmem _ ht₂) (hmin _ ht₁) (hmin _ ht₂)

/-- Topkis monotonicity on moving intervals (monotone case): if `a` and `b` are monotone on `T₀`,
`[a t, b t] ⊆ D_X` for all `t ∈ T₀`, and `f` has strict decreasing differences on `D_X × T₀`, then
for any `t₁ < t₂` in `T₀`, every global minimizer `x₁` at `t₁` satisfies `x₁ ≤ x₂` for every
global minimizer `x₂` at `t₂`. -/
theorem le_of_lt_of_isMinOn_of_hasStrictDecreasingDifferencesOn
    {f : X → T → γ} {a b : T → X} {D_X : Set X} {T₀ : Set T}
    (ha : MonotoneOn a T₀) (hb : MonotoneOn b T₀)
    (hsub : ∀ t ∈ T₀, Set.Icc (a t) (b t) ⊆ D_X)
    (hf : HasStrictDecreasingDifferencesOn f D_X T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ < t₂)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ Set.Icc (a t₁) (b t₁)) (hx₂ : x₂ ∈ Set.Icc (a t₂) (b t₂))
    (hmin₁ : IsMinOn (fun x ↦ f x t₁) (Set.Icc (a t₁) (b t₁)) x₁)
    (hmin₂ : IsMinOn (fun x ↦ f x t₂) (Set.Icc (a t₂) (b t₂)) x₂) :
    x₁ ≤ x₂ := by
  by_contra! hlt
  have hx₂_in₁ : x₂ ∈ Set.Icc (a t₁) (b t₁) :=
    ⟨(ha ht₁ ht₂ ht.le).trans hx₂.1, hlt.le.trans hx₁.2⟩
  have hx₁_in₂ : x₁ ∈ Set.Icc (a t₂) (b t₂) :=
    ⟨hx₂.1.trans hlt.le, hx₁.2.trans (hb ht₁ ht₂ ht.le)⟩
  have hsum_le : f x₁ t₁ + f x₂ t₂ ≤ f x₂ t₁ + f x₁ t₂ :=
    add_le_add (hmin₁ hx₂_in₁) (hmin₂ hx₁_in₂)
  have hsum_lt : f x₂ t₁ + f x₁ t₂ < f x₂ t₂ + f x₁ t₁ :=
    hf (hsub t₁ ht₁ hx₂_in₁) (hsub t₁ ht₁ hx₁) ht₁ ht₂ hlt ht
  have hcontra : f x₂ t₁ + f x₁ t₂ < f x₂ t₁ + f x₁ t₂ :=
    hsum_lt.trans_le ((add_comm _ _).trans_le hsum_le)
  exact lt_irrefl _ hcontra

/-- Every global-minimizer selector over monotone intervals `[a t, b t]` for an objective with
strict decreasing differences is monotone on `T₀`. -/
theorem monotoneOn_selector_of_hasStrictDecreasingDifferencesOn
    {f : X → T → γ} {a b : T → X} {D_X : Set X} {T₀ : Set T} {xStar : T → X}
    (ha : MonotoneOn a T₀) (hb : MonotoneOn b T₀)
    (hsub : ∀ t ∈ T₀, Set.Icc (a t) (b t) ⊆ D_X)
    (hf : HasStrictDecreasingDifferencesOn f D_X T₀)
    (hmem : ∀ t ∈ T₀, xStar t ∈ Set.Icc (a t) (b t))
    (hmin : ∀ t ∈ T₀, IsMinOn (fun x ↦ f x t) (Set.Icc (a t) (b t)) (xStar t)) :
    MonotoneOn xStar T₀ :=
  fun _ ht₁ _ ht₂ hle ↦ (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    le_of_lt_of_isMinOn_of_hasStrictDecreasingDifferencesOn
      ha hb hsub hf ht₁ ht₂ hlt (hmem _ ht₁) (hmem _ ht₂) (hmin _ ht₁) (hmin _ ht₂)

end TopkisMonotonicity

/-! ### First-order strict upgrades, fractional reductions, and compact attainment -/

section StrictAndFractional

/-- First-order strict decrease upgrade: if `x₂ ≤ x₁`, `a₂ < x₁ ≤ b₂`, `x₂` minimizes `f` on
`[a₂, b₂]`, and `f` has a strictly positive derivative `d₂ > 0` at `x₁`, then `x₂ < x₁`. -/
theorem lt_of_isMinOn_of_hasDerivAt_pos {f : ℝ → ℝ} {a₂ b₂ x₁ x₂ d₂ : ℝ}
    (hle : x₂ ≤ x₁) (ha : a₂ < x₁) (hb : x₁ ≤ b₂)
    (hmin : IsMinOn f (Set.Icc a₂ b₂) x₂) (hderiv : HasDerivAt f d₂ x₁) (hd : 0 < d₂) :
    x₂ < x₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exfalso
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) d₂ hd
    set s := min ((x₂ - a₂) / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
    set y := x₂ - s
    have hy_ne : y ≠ x₂ := by linarith
    have hy_dist : dist y x₂ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [min_le_right ((x₂ - a₂) / 2) (δ / 2)]
    have hslope := hball hy_ne hy_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at hslope
    have hpos_slope : 0 < slope f x₂ y := by linarith [hslope.2]
    rw [slope_def_field] at hpos_slope
    have hdiv := mul_lt_mul_of_neg_right hpos_slope (show y - x₂ < 0 by linarith)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy_ne), zero_mul] at hdiv
    have hopt : f x₂ ≤ f y := hmin ⟨by linarith [min_le_left ((x₂ - a₂) / 2) (δ / 2)], by linarith⟩
    linarith
  · exact hlt

/-- First-order strict increase upgrade: if `x₁ ≤ x₂`, `a₂ ≤ x₁ < b₂`, `x₂` minimizes `f` on
`[a₂, b₂]`, and `f` has a strictly negative derivative `d₂ < 0` at `x₁`, then `x₁ < x₂`. -/
theorem lt_of_isMinOn_of_hasDerivAt_neg {f : ℝ → ℝ} {a₂ b₂ x₁ x₂ d₂ : ℝ}
    (hle : x₁ ≤ x₂) (ha : a₂ ≤ x₁) (hb : x₁ < b₂)
    (hmin : IsMinOn f (Set.Icc a₂ b₂) x₂) (hderiv : HasDerivAt f d₂ x₁) (hd : d₂ < 0) :
    x₁ < x₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exfalso
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) (-d₂) (by linarith)
    set s := min ((b₂ - x₁) / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
    set y := x₁ + s
    have hy_ne : y ≠ x₁ := by linarith
    have hy_dist : dist y x₁ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_right ((b₂ - x₁) / 2) (δ / 2)]
    have hslope := hball hy_ne hy_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at hslope
    have hneg_slope : slope f x₁ y < 0 := by linarith [hslope.1]
    rw [slope_def_field] at hneg_slope
    have hdiv := mul_lt_mul_of_pos_right hneg_slope (show 0 < y - x₁ by linarith)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy_ne), zero_mul] at hdiv
    have hopt : f x₁ ≤ f y := hmin ⟨by linarith, by linarith [min_le_left ((b₂ - x₁) / 2) (δ / 2)]⟩
    linarith
  · exact hlt

/-- Reciprocal maximization-to-minimization equivalence: for `N > 0` and `g > 0` on `S`,
maximizing `N / g x` on `S` is equivalent to minimizing `g x` on `S`. -/
theorem isMaxOn_const_div_iff_isMinOn {X : Type*} {N : ℝ} {g : X → ℝ} {S : Set X}
    (hN : 0 < N) (hg : ∀ x ∈ S, 0 < g x) {x₀ : X} (hx₀ : x₀ ∈ S) :
    IsMaxOn (fun x ↦ N / g x) S x₀ ↔ IsMinOn g S x₀ :=
  ⟨fun hmax y hy ↦ (div_le_div_iff_of_pos_left hN (hg y hy) (hg x₀ hx₀)).mp (hmax hy),
    fun hmin y hy ↦ (div_le_div_iff_of_pos_left hN (hg y hy) (hg x₀ hx₀)).mpr (hmin hy)⟩

/-- Composition with a strictly increasing outer function preserves global maximizers. -/
theorem isMaxOn_comp_iff_isMaxOn {X α β : Type*} [LinearOrder α] [Preorder β]
    {φ : α → β} {h : X → α} {S : Set X} {U : Set α}
    (hφ : StrictMonoOn φ U) (hmaps : ∀ x ∈ S, h x ∈ U) {x₀ : X} (hx₀ : x₀ ∈ S) :
    IsMaxOn (fun x ↦ φ (h x)) S x₀ ↔ IsMaxOn h S x₀ :=
  ⟨fun hmax y hy ↦ (hφ.le_iff_le (hmaps y hy) (hmaps x₀ hx₀)).mp (hmax hy),
    fun hmax y hy ↦ (hφ.le_iff_le (hmaps y hy) (hmaps x₀ hx₀)).mpr (hmax hy)⟩

/-- Existence of a global minimizer on any nonempty compact real interval `[a, b]` for a
continuous objective. -/
theorem exists_isMinOn_Icc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, IsMinOn f (Set.Icc a b) x :=
  isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hcont

/-- Existence of a global maximizer on any nonempty compact real interval `[a, b]` for a
continuous objective. -/
theorem exists_isMaxOn_Icc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, IsMaxOn f (Set.Icc a b) x :=
  isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hcont

end StrictAndFractional

/-! ### Concrete positive and sharpness examples -/

section Witnesses

/-- Positive example: the bilinear payoff `(s, a) ↦ (s * a : ℝ)` on `ℕ × ℕ` has increasing
differences. -/
example : HasIncreasingDifferences (fun s a : ℕ ↦ (s * a : ℝ)) := by
  refine hasIncreasingDifferences_of_unit_step_nat fun s a ↦ ?_
  push_cast; linarith

/-- Sharpness example: `(s, a) ↦ (a : ℝ) - (s * a : ℝ)` fails `HasIncreasingDifferences`. -/
example : ¬ HasIncreasingDifferences (fun s a : ℕ ↦ (a : ℝ) - (s * a : ℝ)) := by
  intro hf
  have h := hf (x₁ := 0) (x₂ := 1) (y₁ := 0) (y₂ := 1) (by omega) (by omega)
  norm_num at h

/-- Decreasing-differences example: `(s, a) ↦ (a : ℝ) - (s * a : ℝ)` has decreasing differences on
`ℕ × ℕ`. -/
example : HasDecreasingDifferences (fun s a : ℕ ↦ (a : ℝ) - (s * a : ℝ)) := by
  refine hasDecreasingDifferences_of_unit_step_nat fun s a ↦ ?_
  push_cast; linarith

/-- Non-convex quartic example: `x ↦ x^2 + (10 - x)^2 + x^2 * (10 - x)^2` is not convex on
`[0, 10]`, showing Topkis's theorem applies without convexity. -/
example :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 10)
      (fun x ↦ x ^ 2 + (10 - x) ^ 2 + x ^ 2 * (10 - x) ^ 2) := by
  intro hconv
  have h := hconv.2 (show (0 : ℝ) ∈ Set.Icc 0 10 by norm_num)
    (show (10 : ℝ) ∈ Set.Icc 0 10 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  norm_num at h

/-- Strict increasing differences of the parametric non-convex quartic
`q(x, t) = t * x^2 + (10 - x)^2 + x^2 * (10 - x)^2` on `[0, 10] × ℝ`. -/
example :
    HasStrictIncreasingDifferencesOn
      (fun x t ↦ t * x ^ 2 + (10 - x) ^ 2 + x ^ 2 * (10 - x) ^ 2)
      (Set.Icc (0 : ℝ) 10) Set.univ := by
  intro x₁ hx₁ x₂ hx₂ y₁ _ y₂ _ hx hy
  have hsq : x₁ ^ 2 < x₂ ^ 2 := by nlinarith [hx₁.1, hx₂.1]
  have hdiff : 0 < (y₂ - y₁) * (x₂ ^ 2 - x₁ ^ 2) := mul_pos (sub_pos.mpr hy) (sub_pos.mpr hsq)
  linarith

/-- Boundary-clamping sharpness example: for `f(x, t) = t * x` on `[1, 2]`, `f` has strict
increasing differences on `[1, 2] × (0, ∞)` and `x⋆(t) = 1` minimizes `f(·, t)` for every `t > 0`,
showing weak antitonicity holds while strict antitonicity fails when clamped at the boundary. -/
example :
    HasStrictIncreasingDifferencesOn (fun x t : ℝ ↦ t * x) (Set.Icc 1 2) (Set.Ioi 0) ∧
      ∀ t ∈ Set.Ioi (0 : ℝ), IsMinOn (fun x ↦ t * x) (Set.Icc 1 2) 1 := by
  refine ⟨fun x₁ _ x₂ _ y₁ _ y₂ _ hx hy ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have hmul : 0 < (y₂ - y₁) * (x₂ - x₁) := mul_pos (sub_pos.mpr hy) (sub_pos.mpr hx)
    linarith
  · exact mul_le_mul_of_nonneg_left hx.1 (le_of_lt ht)

end Witnesses

end PaperLib.Optimization.ComparativeStatics
