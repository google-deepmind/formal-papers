module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.ProgressionFree

/-!
# Ruzsa's Genus Conjecture, Linear-Equation Avoidance, and Simultaneous Shift Averaging

This module develops the extremal combinatorics of translation-invariant linear equations and finite
systems of linear equations of genus one over `ℤ`, together with Ruzsa's genus conjecture and
unconditional base cases under standard Lean axioms and sharpness witnesses:

1. **Single linear equations (`IsTranslationInvariantEq`, `IsGenusOneEq`, `AvoidsLinearEq`,
   `avoidingEqNum`)**: translation-invariance (`∑ i, a i = 0`), Ruzsa's genus-one condition (no
   nonempty proper subcollection of coefficients sums to `0`), nontrivial solutions (not all
   coordinates equal), avoidance on finite integer sets, and the extremal function
   `avoidingEqNum a m`.
2. **Ruzsa's genus conjecture (`RuzsaGenusConjecture`)**: the canonical `Prop` statement asserting
   that every genus-one linear equation admits `m ^ (1 - ε) ≤ avoidingEqNum a m` for all
   sufficiently large `m`, together with equivalences on `Set.Ioo 0 1` and arbitrary exponents
   `δ < 1`.
3. **Finite systems and simultaneous random-shift averaging (`IsGenusOneSystem`,
   `AvoidsLinearSystem`, `avoidingSystemNum`,
   `RuzsaGenusConjecture.rpow_le_avoidingSystemNum`, `exists_finset_avoiding_systems_of_sub`,
   `RuzsaGenusConjecture.exists_finset_avoiding_systems`)**: extension to finite systems of
   translation-invariant equations, linear-combination reduction from genus-one systems to single
   genus-one equations, and unconditional modular shift-averaging over `ZMod (2 * m + 1)` avoiding
   multiple systems simultaneously.
4. **Unconditional base cases under standard Lean axioms and sharpness witnesses (`threeAPEq`,
   `rpow_le_avoidingEqNum_threeAPEq`)**: unconditional Behrend lower bound for the three-term
   arithmetic progression equation `x - 2 * y + z = 0`, together with explicit translation-invariant
   non-genus-one counterexamples `![1, -1, 0]` and `![1, -1, 1, -1]` failing sub-linear growth.

## Main declarations

* `Additive.IsTranslationInvariantEq`, `Additive.IsGenusOneEq`, `Additive.SatisfiesLinearEq`,
  `Additive.IsNontrivialEqSolution`, `Additive.AvoidsLinearEq`, `Additive.avoidingEqNum`:
  single-equation predicates and extremal avoidance numbers.
* `Additive.RuzsaGenusConjecture`, `Additive.ruzsaGenusConjecture_iff_Ioo`,
  `Additive.ruzsaGenusConjecture_iff_lt_one`: canonical conjecture `Prop` and exponent equivalences.
* `Additive.IsTranslationInvariantSystem`, `Additive.IsGenusOneSystem`,
  `Additive.SatisfiesLinearSystem`, `Additive.IsNontrivialSystemSolution`,
  `Additive.AvoidsLinearSystem`, `Additive.avoidingSystemNum`: finite-system predicates and
  extremal avoidance numbers.
* `Additive.RuzsaGenusConjecture.rpow_le_avoidingSystemNum`,
  `Additive.exists_finset_avoiding_systems_of_sub`,
  `Additive.RuzsaGenusConjecture.exists_finset_avoiding_systems`: conditional system bound,
  unconditional modular shift-averaging, and simultaneous avoidance.
* `Additive.threeAPEq`, `Additive.isGenusOneEq_threeAPEq`,
  `Additive.rpow_le_avoidingEqNum_threeAPEq`,
  `Additive.avoidingEqNum_one_neg_one_zero_le_one`,
  `Additive.avoidingEqNum_one_neg_one_one_neg_one_lt`: Behrend base case and sharpness witnesses.

## References

* Lior Gishboliner, Asaf Shapira, Yuval Wigderson, *An efficient asymmetric removal lemma and
  its limitations*, arXiv:2301.07693 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive

/-! ### 1. Single linear equations and avoidance numbers -/

section SingleEquation

/-- A linear equation with integer coefficients `a : Fin k → ℤ` is translation-invariant if the
sum of its coefficients equals `0`. -/
def IsTranslationInvariantEq {k : ℕ} (a : Fin k → ℤ) : Prop := ∑ i : Fin k, a i = 0

lemma isTranslationInvariantEq_def {k : ℕ} (a : Fin k → ℤ) :
    IsTranslationInvariantEq a = (∑ i : Fin k, a i = 0) := rfl

@[simp, grind =]
lemma isTranslationInvariantEq_iff {k : ℕ} (a : Fin k → ℤ) :
    IsTranslationInvariantEq a ↔ ∑ i : Fin k, a i = 0 := Iff.rfl

/-- A linear equation with integer coefficients `a : Fin k → ℤ` has genus one if it is
translation-invariant and no nonempty proper subset of its coefficients sums to `0`. -/
def IsGenusOneEq {k : ℕ} (a : Fin k → ℤ) : Prop :=
  (∑ i : Fin k, a i = 0) ∧
    ∀ T : Finset (Fin k), T.Nonempty → T ≠ Finset.univ → ∑ i ∈ T, a i ≠ 0

lemma isGenusOneEq_def {k : ℕ} (a : Fin k → ℤ) :
    IsGenusOneEq a =
      ((∑ i : Fin k, a i = 0) ∧
        ∀ T : Finset (Fin k), T.Nonempty → T ≠ Finset.univ → ∑ i ∈ T, a i ≠ 0) := rfl

@[simp, grind =]
lemma isGenusOneEq_iff {k : ℕ} (a : Fin k → ℤ) :
    IsGenusOneEq a ↔
      (∑ i : Fin k, a i = 0) ∧
        ∀ T : Finset (Fin k), T.Nonempty → T ≠ Finset.univ → ∑ i ∈ T, a i ≠ 0 := Iff.rfl

/-- Every genus-one linear equation is translation-invariant. -/
lemma IsGenusOneEq.isTranslationInvariantEq {k : ℕ} {a : Fin k → ℤ} (ha : IsGenusOneEq a) :
    IsTranslationInvariantEq a := ha.1

/-- An integer tuple `y : Fin k → ℤ` satisfies the linear equation `a` if `∑ i, a i * y i = 0`. -/
def SatisfiesLinearEq {k : ℕ} (a y : Fin k → ℤ) : Prop := ∑ i : Fin k, a i * y i = 0

lemma satisfiesLinearEq_def {k : ℕ} (a y : Fin k → ℤ) :
    SatisfiesLinearEq a y = (∑ i : Fin k, a i * y i = 0) := rfl

@[simp, grind =]
lemma satisfiesLinearEq_iff {k : ℕ} (a y : Fin k → ℤ) :
    SatisfiesLinearEq a y ↔ ∑ i : Fin k, a i * y i = 0 := Iff.rfl

/-- Shifting a tuple by a constant preserves `Additive.SatisfiesLinearEq` when the equation is
translation-invariant. -/
lemma SatisfiesLinearEq.add_const_iff {k : ℕ} {a : Fin k → ℤ}
    (ha : IsTranslationInvariantEq a) (y : Fin k → ℤ) (c : ℤ) :
    SatisfiesLinearEq a (fun i ↦ y i + c) ↔ SatisfiesLinearEq a y := by
  have h0 : ∑ i : Fin k, a i = 0 := ha
  have hsum : ∑ i : Fin k, a i * (y i + c) = ∑ i : Fin k, a i * y i := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, add_zero]
  simp only [satisfiesLinearEq_iff, hsum]

/-- An integer tuple `y : Fin k → ℤ` is a nontrivial solution to the linear equation `a` if it
satisfies `a` and not all coordinates of `y` are equal. -/
def IsNontrivialEqSolution {k : ℕ} (a y : Fin k → ℤ) : Prop :=
  SatisfiesLinearEq a y ∧ ∃ i j : Fin k, y i ≠ y j

lemma isNontrivialEqSolution_def {k : ℕ} (a y : Fin k → ℤ) :
    IsNontrivialEqSolution a y = (SatisfiesLinearEq a y ∧ ∃ i j : Fin k, y i ≠ y j) := rfl

@[simp, grind =]
lemma isNontrivialEqSolution_iff {k : ℕ} (a y : Fin k → ℤ) :
    IsNontrivialEqSolution a y ↔ SatisfiesLinearEq a y ∧ ∃ i j : Fin k, y i ≠ y j := Iff.rfl

/-- Shifting a tuple by a constant preserves `Additive.IsNontrivialEqSolution` when the equation is
translation-invariant. -/
lemma IsNontrivialEqSolution.add_const_iff {k : ℕ} {a : Fin k → ℤ}
    (ha : IsTranslationInvariantEq a) (y : Fin k → ℤ) (c : ℤ) :
    IsNontrivialEqSolution a (fun i ↦ y i + c) ↔ IsNontrivialEqSolution a y := by
  rw [isNontrivialEqSolution_iff, isNontrivialEqSolution_iff, SatisfiesLinearEq.add_const_iff ha]
  simp

/-- A finite set `R : Finset ℤ` avoids nontrivial solutions to `a` if no tuple with all entries
in `R` is a nontrivial solution to `a`. -/
def AvoidsLinearEq {k : ℕ} (R : Finset ℤ) (a : Fin k → ℤ) : Prop :=
  ∀ y : Fin k → ℤ, (∀ i : Fin k, y i ∈ R) → ¬ IsNontrivialEqSolution a y

lemma avoidsLinearEq_def {k : ℕ} (R : Finset ℤ) (a : Fin k → ℤ) :
    AvoidsLinearEq R a = (∀ y : Fin k → ℤ, (∀ i : Fin k, y i ∈ R) → ¬ IsNontrivialEqSolution a y) :=
  rfl

@[simp, grind =]
lemma avoidsLinearEq_iff {k : ℕ} (R : Finset ℤ) (a : Fin k → ℤ) :
    AvoidsLinearEq R a ↔ ∀ y : Fin k → ℤ, (∀ i : Fin k, y i ∈ R) → ¬ IsNontrivialEqSolution a y :=
  Iff.rfl

/-- Subset monotonicity for `Additive.AvoidsLinearEq`. -/
lemma AvoidsLinearEq.mono {k : ℕ} {R₁ R₂ : Finset ℤ} {a : Fin k → ℤ} (hsub : R₁ ⊆ R₂)
    (h : AvoidsLinearEq R₂ a) : AvoidsLinearEq R₁ a :=
  fun y hy hsol ↦ h y (fun i ↦ hsub (hy i)) hsol

/-- The empty set avoids nontrivial solutions to every linear equation. -/
lemma avoidsLinearEq_empty {k : ℕ} (a : Fin k → ℤ) : AvoidsLinearEq ∅ a := fun y hy hsol ↦
  let ⟨i, _, _⟩ := hsol.2; notMem_empty (y i) (hy i)

/-- Every subset of cardinality at most `1` avoids nontrivial solutions to every linear equation. -/
lemma avoidsLinearEq_of_card_le_one {k : ℕ} {R : Finset ℤ} (hR : #R ≤ 1) (a : Fin k → ℤ) :
    AvoidsLinearEq R a := fun y hy hsol ↦
  let ⟨i, j, hij⟩ := hsol.2
  hij (Finset.card_le_one.mp hR (y i) (hy i) (y j) (hy j))

/-- Every set avoids nontrivial solutions to any linear equation in at most `1` variable. -/
lemma avoidsLinearEq_of_le_one {k : ℕ} (hk : k ≤ 1) (R : Finset ℤ) (a : Fin k → ℤ) :
    AvoidsLinearEq R a := fun y _ hsol ↦
  let ⟨i, j, hij⟩ := hsol.2
  hij (congrArg y (Fin.ext (by omega)))

/-- The maximum cardinality of a subset `R ⊆ Finset.Icc (1 : ℤ) m` avoiding nontrivial solutions
to the linear equation `a`. -/
noncomputable def avoidingEqNum {k : ℕ} (a : Fin k → ℤ) (m : ℕ) : ℕ :=
  (@Finset.filter (Finset ℤ) (fun R ↦ AvoidsLinearEq R a) (Classical.decPred _)
    (Finset.Icc (1 : ℤ) m).powerset).sup Finset.card

lemma avoidingEqNum_def {k : ℕ} (a : Fin k → ℤ) (m : ℕ) :
    avoidingEqNum a m =
      (@Finset.filter (Finset ℤ) (fun R ↦ AvoidsLinearEq R a) (Classical.decPred _)
        (Finset.Icc (1 : ℤ) m).powerset).sup Finset.card := rfl

private lemma card_Icc_one_int (m : ℕ) : #(Finset.Icc (1 : ℤ) m) = m := by
  rw [Int.card_Icc]; omega

/-- Any `R ⊆ Finset.Icc (1 : ℤ) m` avoiding `a` has cardinality at most `avoidingEqNum a m`. -/
theorem le_avoidingEqNum_of_subset {k : ℕ} {a : Fin k → ℤ} {m : ℕ} {R : Finset ℤ}
    (hsub : R ⊆ Finset.Icc (1 : ℤ) m) (hav : AvoidsLinearEq R a) :
    #R ≤ avoidingEqNum a m := by
  classical
  rw [avoidingEqNum_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hav⟩)

/-- There exists a subset `R ⊆ Finset.Icc (1 : ℤ) m` avoiding `a` of cardinality
`avoidingEqNum a m`. -/
theorem exists_subset_avoidingEqNum {k : ℕ} (a : Fin k → ℤ) (m : ℕ) :
    ∃ R ⊆ Finset.Icc (1 : ℤ) m, AvoidsLinearEq R a ∧ #R = avoidingEqNum a m := by
  classical
  let ℱ := @Finset.filter (Finset ℤ) (fun R ↦ AvoidsLinearEq R a) (Classical.decPred _)
    (Finset.Icc (1 : ℤ) m).powerset
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), avoidsLinearEq_empty a⟩⟩
  obtain ⟨R, hRmem, hRsup⟩ := Finset.exists_mem_eq_sup ℱ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hRmem
  exact ⟨R, hRmem.1, hRmem.2, hRsup.symm⟩

/-- Upper bound `avoidingEqNum a m ≤ m`. -/
theorem avoidingEqNum_le {k : ℕ} (a : Fin k → ℤ) (m : ℕ) : avoidingEqNum a m ≤ m := by
  obtain ⟨R, hRsub, _, hRcard⟩ := exists_subset_avoidingEqNum a m
  exact hRcard ▸ (Finset.card_le_card hRsub).trans_eq (card_Icc_one_int m)

/-- Monotonicity of `avoidingEqNum a m` in `m`. -/
theorem avoidingEqNum_mono_m {k : ℕ} (a : Fin k → ℤ) {m m' : ℕ} (hmm' : m ≤ m') :
    avoidingEqNum a m ≤ avoidingEqNum a m' := by
  obtain ⟨R, hRsub, hRav, hRcard⟩ := exists_subset_avoidingEqNum a m
  exact hRcard ▸ le_avoidingEqNum_of_subset
    (hRsub.trans (Finset.Icc_subset_Icc_right (by exact_mod_cast hmm'))) hRav

@[simp]
lemma avoidingEqNum_zero {k : ℕ} (a : Fin k → ℤ) : avoidingEqNum a 0 = 0 :=
  Nat.eq_zero_of_le_zero (avoidingEqNum_le a 0)

/-- For `k ≤ 1`, every subset of `{1, ..., m}` avoids nontrivial solutions, so
`avoidingEqNum a m = m`. -/
theorem avoidingEqNum_of_le_one {k : ℕ} (hk : k ≤ 1) (a : Fin k → ℤ) (m : ℕ) :
    avoidingEqNum a m = m := by
  have hle := le_avoidingEqNum_of_subset (R := Finset.Icc (1 : ℤ) m) Subset.rfl
    (avoidsLinearEq_of_le_one hk _ a)
  rw [card_Icc_one_int] at hle
  exact le_antisymm (avoidingEqNum_le a m) hle

/-- For `1 ≤ m`, `1 ≤ avoidingEqNum a m` via a singleton subset. -/
theorem one_le_avoidingEqNum {k : ℕ} (a : Fin k → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ avoidingEqNum a m := by
  have hsub : ({1} : Finset ℤ) ⊆ Finset.Icc (1 : ℤ) m := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx, Finset.mem_Icc]; exact ⟨le_rfl, by exact_mod_cast hm⟩
  simpa using le_avoidingEqNum_of_subset hsub (avoidsLinearEq_of_card_le_one (by simp) a)

end SingleEquation

/-! ### 2. Canonical `RuzsaGenusConjecture` (`Prop`) -/

section Conjecture

/-- **Ruzsa's genus conjecture**: for every linear equation `a : Fin k → ℤ` of genus one and every
`ε > 0`, every sufficiently large integer `m` satisfies `m ^ (1 - ε) ≤ avoidingEqNum a m`. -/
def RuzsaGenusConjecture : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℤ), IsGenusOneEq a → ∀ ε : ℝ, 0 < ε →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (m : ℝ) ^ (1 - ε) ≤ (avoidingEqNum a m : ℝ)

lemma ruzsaGenusConjecture_def :
    RuzsaGenusConjecture =
      (∀ (k : ℕ) (a : Fin k → ℤ), IsGenusOneEq a → ∀ ε : ℝ, 0 < ε →
        ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (m : ℝ) ^ (1 - ε) ≤ (avoidingEqNum a m : ℝ)) := rfl

/-- Equivalence restricting `ε` in `Additive.RuzsaGenusConjecture` to `Set.Ioo 0 1`. -/
theorem ruzsaGenusConjecture_iff_Ioo :
    RuzsaGenusConjecture ↔
      ∀ (k : ℕ) (a : Fin k → ℤ), IsGenusOneEq a → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (m : ℝ) ^ (1 - ε) ≤ (avoidingEqNum a m : ℝ) := by
  refine ⟨fun h k a ha ε hε ↦ h k a ha ε hε.1, fun h k a ha ε hε ↦ ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε' : ε' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨m₀, hm₀⟩ := h k a ha ε' hε'
  refine ⟨max m₀ 1, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right m₀ 1) hm
  exact (Real.rpow_le_rpow_of_exponent_le hm1 (sub_le_sub_left (min_le_left _ _) 1)).trans
    (hm₀ m (le_trans (le_max_left m₀ 1) hm))

/-- Equivalence phrasing `Additive.RuzsaGenusConjecture` with arbitrary exponents `δ < 1`. -/
theorem ruzsaGenusConjecture_iff_lt_one :
    RuzsaGenusConjecture ↔
      ∀ (k : ℕ) (a : Fin k → ℤ), IsGenusOneEq a → ∀ δ : ℝ, δ < 1 →
        ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (m : ℝ) ^ δ ≤ (avoidingEqNum a m : ℝ) := by
  refine ⟨fun h k a ha δ hδ ↦ ?_, fun h k a ha ε hε ↦ h k a ha (1 - ε) (sub_lt_self 1 hε)⟩
  obtain ⟨m₀, hm₀⟩ := h k a ha (1 - δ) (sub_pos.mpr hδ)
  exact ⟨m₀, fun m hm ↦ by simpa [sub_sub_cancel] using hm₀ m hm⟩

end Conjecture

/-! ### 3. Finite systems of equations and simultaneous shift averaging -/

section Systems

/-- A finite system of linear equations `S : Fin s → Fin k → ℤ` is translation-invariant if
each constituent equation is translation-invariant. -/
def IsTranslationInvariantSystem {s k : ℕ} (S : Fin s → Fin k → ℤ) : Prop :=
  ∀ j : Fin s, IsTranslationInvariantEq (S j)

lemma isTranslationInvariantSystem_def {s k : ℕ} (S : Fin s → Fin k → ℤ) :
    IsTranslationInvariantSystem S = (∀ j : Fin s, IsTranslationInvariantEq (S j)) := rfl

@[simp, grind =]
lemma isTranslationInvariantSystem_iff {s k : ℕ} (S : Fin s → Fin k → ℤ) :
    IsTranslationInvariantSystem S ↔ ∀ j : Fin s, ∑ i : Fin k, S j i = 0 := Iff.rfl

/-- A finite system of linear equations `S : Fin s → Fin k → ℤ` has genus one if every equation
in `S` is translation-invariant and for every nonempty proper subset `T` of variables, some
equation in `S` has nonzero coefficient sum over `T`. -/
def IsGenusOneSystem {s k : ℕ} (S : Fin s → Fin k → ℤ) : Prop :=
  (∀ j : Fin s, ∑ i : Fin k, S j i = 0) ∧
    ∀ T : Finset (Fin k), T.Nonempty → T ≠ Finset.univ → ∃ j : Fin s, ∑ i ∈ T, S j i ≠ 0

lemma isGenusOneSystem_def {s k : ℕ} (S : Fin s → Fin k → ℤ) :
    IsGenusOneSystem S =
      ((∀ j : Fin s, ∑ i : Fin k, S j i = 0) ∧
        ∀ T : Finset (Fin k), T.Nonempty → T ≠ Finset.univ → ∃ j : Fin s, ∑ i ∈ T, S j i ≠ 0) :=
  rfl

@[simp, grind =]
lemma isGenusOneSystem_iff {s k : ℕ} (S : Fin s → Fin k → ℤ) :
    IsGenusOneSystem S ↔
      (∀ j : Fin s, ∑ i : Fin k, S j i = 0) ∧
        ∀ T : Finset (Fin k), T.Nonempty → T ≠ Finset.univ → ∃ j : Fin s, ∑ i ∈ T, S j i ≠ 0 :=
  Iff.rfl

/-- Every genus-one system of equations is translation-invariant. -/
lemma IsGenusOneSystem.isTranslationInvariantSystem {s k : ℕ} {S : Fin s → Fin k → ℤ}
    (hS : IsGenusOneSystem S) : IsTranslationInvariantSystem S := hS.1

lemma isGenusOneSystem_singleton_iff {k : ℕ} (a : Fin k → ℤ) :
    IsGenusOneSystem (fun _ : Fin 1 ↦ a) ↔ IsGenusOneEq a := by
  simp [isGenusOneSystem_iff, isGenusOneEq_iff]

/-- An integer tuple `y : Fin k → ℤ` satisfies the system `S : Fin s → Fin k → ℤ` if it
satisfies every equation in `S`. -/
def SatisfiesLinearSystem {s k : ℕ} (S : Fin s → Fin k → ℤ) (y : Fin k → ℤ) : Prop :=
  ∀ j : Fin s, SatisfiesLinearEq (S j) y

lemma satisfiesLinearSystem_def {s k : ℕ} (S : Fin s → Fin k → ℤ) (y : Fin k → ℤ) :
    SatisfiesLinearSystem S y = (∀ j : Fin s, SatisfiesLinearEq (S j) y) := rfl

@[simp, grind =]
lemma satisfiesLinearSystem_iff {s k : ℕ} (S : Fin s → Fin k → ℤ) (y : Fin k → ℤ) :
    SatisfiesLinearSystem S y ↔ ∀ j : Fin s, ∑ i : Fin k, S j i * y i = 0 := Iff.rfl

/-- Shifting a tuple by a constant preserves `Additive.SatisfiesLinearSystem` when the system is
translation-invariant. -/
lemma SatisfiesLinearSystem.add_const_iff {s k : ℕ} {S : Fin s → Fin k → ℤ}
    (hS : IsTranslationInvariantSystem S) (y : Fin k → ℤ) (c : ℤ) :
    SatisfiesLinearSystem S (fun i ↦ y i + c) ↔ SatisfiesLinearSystem S y := by
  simp_rw [satisfiesLinearSystem_def, SatisfiesLinearEq.add_const_iff (hS _)]

/-- An integer tuple `y : Fin k → ℤ` is a nontrivial solution to the system `S` if it satisfies
every equation in `S` and not all coordinates of `y` are equal. -/
def IsNontrivialSystemSolution {s k : ℕ} (S : Fin s → Fin k → ℤ) (y : Fin k → ℤ) : Prop :=
  SatisfiesLinearSystem S y ∧ ∃ i j : Fin k, y i ≠ y j

lemma isNontrivialSystemSolution_def {s k : ℕ} (S : Fin s → Fin k → ℤ) (y : Fin k → ℤ) :
    IsNontrivialSystemSolution S y = (SatisfiesLinearSystem S y ∧ ∃ i j : Fin k, y i ≠ y j) := rfl

@[simp, grind =]
lemma isNontrivialSystemSolution_iff {s k : ℕ} (S : Fin s → Fin k → ℤ) (y : Fin k → ℤ) :
    IsNontrivialSystemSolution S y ↔ SatisfiesLinearSystem S y ∧ ∃ i j : Fin k, y i ≠ y j :=
  Iff.rfl

/-- A finite set `R : Finset ℤ` avoids nontrivial solutions to `S` if no tuple with all entries
in `R` is a nontrivial solution to `S`. -/
def AvoidsLinearSystem {s k : ℕ} (R : Finset ℤ) (S : Fin s → Fin k → ℤ) : Prop :=
  ∀ y : Fin k → ℤ, (∀ i : Fin k, y i ∈ R) → ¬ IsNontrivialSystemSolution S y

lemma avoidsLinearSystem_def {s k : ℕ} (R : Finset ℤ) (S : Fin s → Fin k → ℤ) :
    AvoidsLinearSystem R S =
      (∀ y : Fin k → ℤ, (∀ i : Fin k, y i ∈ R) → ¬ IsNontrivialSystemSolution S y) := rfl

@[simp, grind =]
lemma avoidsLinearSystem_iff {s k : ℕ} (R : Finset ℤ) (S : Fin s → Fin k → ℤ) :
    AvoidsLinearSystem R S ↔
      ∀ y : Fin k → ℤ, (∀ i : Fin k, y i ∈ R) → ¬ IsNontrivialSystemSolution S y := Iff.rfl

/-- Subset monotonicity for `Additive.AvoidsLinearSystem`. -/
lemma AvoidsLinearSystem.mono {s k : ℕ} {R₁ R₂ : Finset ℤ} {S : Fin s → Fin k → ℤ}
    (hsub : R₁ ⊆ R₂) (h : AvoidsLinearSystem R₂ S) : AvoidsLinearSystem R₁ S :=
  fun y hy hsol ↦ h y (fun i ↦ hsub (hy i)) hsol

/-- The empty set avoids nontrivial solutions to every linear equation system. -/
lemma avoidsLinearSystem_empty {s k : ℕ} (S : Fin s → Fin k → ℤ) : AvoidsLinearSystem ∅ S :=
  fun y hy hsol ↦ let ⟨i, _, _⟩ := hsol.2; notMem_empty (y i) (hy i)

/-- Every subset of cardinality at most `1` avoids nontrivial solutions to every system. -/
lemma avoidsLinearSystem_of_card_le_one {s k : ℕ} {R : Finset ℤ} (hR : #R ≤ 1)
    (S : Fin s → Fin k → ℤ) : AvoidsLinearSystem R S := fun y hy hsol ↦
  let ⟨i, j, hij⟩ := hsol.2
  hij (Finset.card_le_one.mp hR (y i) (hy i) (y j) (hy j))

/-- Every set avoids nontrivial solutions to any system in at most `1` variable. -/
lemma avoidsLinearSystem_of_le_one {s k : ℕ} (hk : k ≤ 1) (R : Finset ℤ)
    (S : Fin s → Fin k → ℤ) : AvoidsLinearSystem R S := fun y _ hsol ↦
  let ⟨i, j, hij⟩ := hsol.2
  hij (congrArg y (Fin.ext (by omega)))

/-- Any subset avoiding a linear combination of the equations in `S` also avoids `S`. -/
lemma avoidsLinearSystem_of_avoidsLinearEq_sum {s k : ℕ} {R : Finset ℤ} {S : Fin s → Fin k → ℤ}
    (b : Fin s → ℤ) (h : AvoidsLinearEq R (fun i ↦ ∑ j : Fin s, b j * S j i)) :
    AvoidsLinearSystem R S := by
  intro y hy hsol
  refine h y hy ⟨?_, hsol.2⟩
  rw [satisfiesLinearEq_iff]
  calc
    ∑ i : Fin k, (∑ j : Fin s, b j * S j i) * y i
      = ∑ i : Fin k, ∑ j : Fin s, b j * (S j i * y i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin s, b j * (∑ i : Fin k, S j i * y i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hsol.1 j, mul_zero]

/-- The maximum cardinality of a subset `R ⊆ Finset.Icc (1 : ℤ) m` avoiding nontrivial solutions
to the system of linear equations `S`. -/
noncomputable def avoidingSystemNum {s k : ℕ} (S : Fin s → Fin k → ℤ) (m : ℕ) : ℕ :=
  (@Finset.filter (Finset ℤ) (fun R ↦ AvoidsLinearSystem R S) (Classical.decPred _)
    (Finset.Icc (1 : ℤ) m).powerset).sup Finset.card

lemma avoidingSystemNum_def {s k : ℕ} (S : Fin s → Fin k → ℤ) (m : ℕ) :
    avoidingSystemNum S m =
      (@Finset.filter (Finset ℤ) (fun R ↦ AvoidsLinearSystem R S) (Classical.decPred _)
        (Finset.Icc (1 : ℤ) m).powerset).sup Finset.card := rfl

/-- Any `R ⊆ Finset.Icc (1 : ℤ) m` avoiding `S` has cardinality at most `avoidingSystemNum S m`. -/
theorem le_avoidingSystemNum_of_subset {s k : ℕ} {S : Fin s → Fin k → ℤ} {m : ℕ} {R : Finset ℤ}
    (hsub : R ⊆ Finset.Icc (1 : ℤ) m) (hav : AvoidsLinearSystem R S) :
    #R ≤ avoidingSystemNum S m := by
  classical
  rw [avoidingSystemNum_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hav⟩)

/-- There exists a subset `R ⊆ Finset.Icc (1 : ℤ) m` avoiding `S` of cardinality
`avoidingSystemNum S m`. -/
theorem exists_subset_avoidingSystemNum {s k : ℕ} (S : Fin s → Fin k → ℤ) (m : ℕ) :
    ∃ R ⊆ Finset.Icc (1 : ℤ) m, AvoidsLinearSystem R S ∧ #R = avoidingSystemNum S m := by
  classical
  let ℱ := @Finset.filter (Finset ℤ) (fun R ↦ AvoidsLinearSystem R S) (Classical.decPred _)
    (Finset.Icc (1 : ℤ) m).powerset
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), avoidsLinearSystem_empty S⟩⟩
  obtain ⟨R, hRmem, hRsup⟩ := Finset.exists_mem_eq_sup ℱ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hRmem
  exact ⟨R, hRmem.1, hRmem.2, hRsup.symm⟩

/-- Upper bound `avoidingSystemNum S m ≤ m`. -/
theorem avoidingSystemNum_le {s k : ℕ} (S : Fin s → Fin k → ℤ) (m : ℕ) :
    avoidingSystemNum S m ≤ m := by
  obtain ⟨R, hRsub, _, hRcard⟩ := exists_subset_avoidingSystemNum S m
  exact hRcard ▸ (Finset.card_le_card hRsub).trans_eq (card_Icc_one_int m)

/-- Monotonicity of `avoidingSystemNum S m` in `m`. -/
theorem avoidingSystemNum_mono_m {s k : ℕ} (S : Fin s → Fin k → ℤ) {m m' : ℕ} (hmm' : m ≤ m') :
    avoidingSystemNum S m ≤ avoidingSystemNum S m' := by
  obtain ⟨R, hRsub, hRav, hRcard⟩ := exists_subset_avoidingSystemNum S m
  exact hRcard ▸ le_avoidingSystemNum_of_subset
    (hRsub.trans (Finset.Icc_subset_Icc_right (by exact_mod_cast hmm'))) hRav

/-- At `m = 0`, `avoidingSystemNum S 0 = 0`. -/
@[simp]
lemma avoidingSystemNum_zero {s k : ℕ} (S : Fin s → Fin k → ℤ) : avoidingSystemNum S 0 = 0 :=
  Nat.eq_zero_of_le_zero (avoidingSystemNum_le S 0)

/-- For `k ≤ 1`, `avoidingSystemNum S m = m`. -/
theorem avoidingSystemNum_of_le_one {s k : ℕ} (hk : k ≤ 1) (S : Fin s → Fin k → ℤ) (m : ℕ) :
    avoidingSystemNum S m = m := by
  have hle := le_avoidingSystemNum_of_subset (R := Finset.Icc (1 : ℤ) m) Subset.rfl
    (avoidsLinearSystem_of_le_one hk _ S)
  rw [card_Icc_one_int] at hle
  exact le_antisymm (avoidingSystemNum_le S m) hle

/-- Avoidance number of any integer linear combination of `S` bounds `avoidingSystemNum S m`
from below. -/
theorem avoidingEqNum_le_avoidingSystemNum {s k : ℕ} (S : Fin s → Fin k → ℤ) (b : Fin s → ℤ)
    (m : ℕ) : avoidingEqNum (fun i ↦ ∑ j : Fin s, b j * S j i) m ≤ avoidingSystemNum S m := by
  obtain ⟨R, hRsub, hRav, hRcard⟩ :=
    exists_subset_avoidingEqNum (fun i ↦ ∑ j : Fin s, b j * S j i) m
  exact hRcard ▸
    le_avoidingSystemNum_of_subset hRsub (avoidsLinearSystem_of_avoidsLinearEq_sum b hRav)

/-- Counting the fiber `{b : Fin s → Fin M | b j₀ = 0}` gives `M ^ (s - 1)`. -/
private lemma card_filter_apply_eq_zero {s M : ℕ} [NeZero M] (j₀ : Fin s) :
    #(Finset.univ.filter (fun b : Fin s → Fin M ↦ b j₀ = 0)) = M ^ (s - 1) := by
  rw [← Fintype.card_subtype]
  have e : {b : Fin s → Fin M // b j₀ = 0} ≃ ({j : Fin s // j ≠ j₀} → Fin M) :=
    { toFun := fun b j ↦ b.val j.val
      invFun := fun f ↦ ⟨fun j ↦ if hj : j = j₀ then 0 else f ⟨j, hj⟩, by simp⟩
      left_inv := fun b ↦
        Subtype.ext (funext fun j ↦ by by_cases hj : j = j₀ <;> simp [hj, b.property])
      right_inv := fun f ↦ funext fun j ↦ by simp [j.property] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_subtype_eq]

/-- **Ruzsa's conjecture for systems of equations**: assuming `RuzsaGenusConjecture`, every
genus-one system `S : Fin s → Fin k → ℤ` satisfies `m ^ (1 - ε) ≤ avoidingSystemNum S m` for
all sufficiently large `m`. -/
theorem RuzsaGenusConjecture.rpow_le_avoidingSystemNum (hconj : RuzsaGenusConjecture)
    {s k : ℕ} {S : Fin s → Fin k → ℤ} (hS : IsGenusOneSystem S) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (m : ℝ) ^ (1 - ε) ≤ (avoidingSystemNum S m : ℝ) := by
  by_cases hk : k ≤ 1
  · refine ⟨1, fun m hm ↦ ?_⟩
    rw [avoidingSystemNum_of_le_one hk S m]
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (sub_le_self 1 hε.le)
  · have hs : 1 ≤ s := by
      have h01 : ({⟨0, by omega⟩} : Finset (Fin k)) ≠ Finset.univ := fun heq ↦ by
        have := congrArg (fun U : Finset (Fin k) ↦ (⟨1, by omega⟩ : Fin k) ∈ U) heq
        simp at this
      obtain ⟨j₀, _⟩ := hS.2 _ ⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩ h01
      exact Nat.succ_le_of_lt (Fin.pos j₀)
    let M : ℕ := 2 ^ k
    have hM_pos : 0 < M := by positivity
    have : NeZero M := ⟨hM_pos.ne'⟩
    let 𝒯 : Finset (Finset (Fin k)) :=
      Finset.univ.filter fun T : Finset (Fin k) ↦ T.Nonempty ∧ T ≠ Finset.univ
    let bad : Finset (Fin k) → Finset (Fin s → Fin M) := fun T ↦
      Finset.univ.filter fun b : Fin s → Fin M ↦
        ∑ i ∈ T, (∑ j : Fin s, (b j : ℤ) * S j i) = 0
    have hbad_card : ∀ T ∈ 𝒯, #(bad T) ≤ M ^ (s - 1) := fun T hT ↦ by
      rw [Finset.mem_filter] at hT
      obtain ⟨j₀, hj₀⟩ := hS.2 T hT.2.1 hT.2.2
      rw [← card_filter_apply_eq_zero j₀]
      refine Finset.card_le_card_of_injOn (fun b ↦ Function.update b j₀ 0)
        (fun b _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Function.update_self j₀ 0 b⟩)) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_)
      have hswap : ∀ b : Fin s → Fin M,
          ∑ i ∈ T, (∑ j : Fin s, (b j : ℤ) * S j i) =
            ∑ j : Fin s, (b j : ℤ) * (∑ i ∈ T, S j i) := fun b ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₂)).2
      rw [hswap b₁] at h1; rw [hswap b₂] at h2
      have hdiff : ∑ j : Fin s, ((b₁ j : ℤ) - (b₂ j : ℤ)) * (∑ i ∈ T, S j i) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
        have hbj : b₁ j = b₂ j := by simpa [Function.update_of_ne hj] using congrFun heq j
        rw [hbj, sub_self, zero_mul]) (fun h ↦ absurd (Finset.mem_univ j₀) h)] at hdiff
      have hb0 : (b₁ j₀ : ℤ) = (b₂ j₀ : ℤ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hj₀)
      funext j
      by_cases hj : j = j₀
      · subst hj; exact Fin.ext (by exact_mod_cast hb0)
      · simpa [Function.update_of_ne hj] using congrFun heq j
    have hT_card : #𝒯 < M := by
      have hsub : 𝒯 ⊆ Finset.univ.erase (∅ : Finset (Fin k)) := fun T hT ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hT).2.1.ne_empty, Finset.mem_univ _⟩
      have hcard_erase : #(Finset.univ.erase (∅ : Finset (Fin k))) = M - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
          Fintype.card_fin]
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (by omega)
    have hbi_lt : #(𝒯.biUnion bad) < #(Finset.univ : Finset (Fin s → Fin M)) := by
      calc #(𝒯.biUnion bad) ≤ ∑ T ∈ 𝒯, #(bad T) := Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ 𝒯, M ^ (s - 1) := Finset.sum_le_sum fun T hT ↦ hbad_card T hT
        _ = #𝒯 * M ^ (s - 1) := by simp
        _ < M * M ^ (s - 1) := Nat.mul_lt_mul_of_pos_right hT_card (by positivity)
        _ = M ^ s := by conv_rhs => rw [← Nat.sub_add_cancel hs, Nat.pow_add', pow_one]
        _ = #(Finset.univ : Finset (Fin s → Fin M)) := by simp
    have hdiff_ne : (Finset.univ \ 𝒯.biUnion bad).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; omega
    obtain ⟨b, hb⟩ := hdiff_ne
    let a : Fin k → ℤ := fun i ↦ ∑ j : Fin s, (b j : ℤ) * S j i
    have ha : IsGenusOneEq a := by
      refine ⟨?_, fun T hTne hTuniv hzero ↦ (Finset.mem_sdiff.mp hb).2
        (Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTne, hTuniv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩)⟩
      simp only [a]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, hS.1 j, mul_zero]
    obtain ⟨m₀, hm₀⟩ := hconj k a ha ε hε
    exact ⟨m₀, fun m hm ↦ (hm₀ m hm).trans
      (by exact_mod_cast avoidingEqNum_le_avoidingSystemNum S (fun j ↦ b j) m)⟩

/-- An integer `z` congruent to `0` modulo `M > 0` with `|z| < M` must equal `0`. -/
private lemma int_eq_zero_of_zmod_eq_zero {M : ℕ} (hM : 0 < M) {z : ℤ}
    (hz : (z : ZMod M) = 0) (hlt : |z| < (M : ℤ)) : z = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨q, hq⟩ := hz
  by_contra hne
  have hq_abs : (1 : ℤ) ≤ |q| := Int.one_le_abs fun h ↦ hne (by rw [hq, h, mul_zero])
  have hle : (M : ℤ) ≤ |z| := by
    rw [hq, abs_mul, abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hq_abs
  omega

/-- Auxiliary shift-set inside `R r₀` avoiding all translation-invariant systems `S r`. -/
private lemma avoidsLinearSystem_shift {t : ℕ} (ht : 1 ≤ t) {s k : Fin t → ℕ}
    (S : ∀ r : Fin t, Fin (s r) → Fin (k r) → ℤ)
    (hS : ∀ r : Fin t, IsTranslationInvariantSystem (S r))
    {m : ℕ} {R : Fin t → Finset ℤ}
    (hR_sub : ∀ r : Fin t, R r ⊆ Finset.Icc (1 : ℤ) m)
    (hR_av : ∀ r : Fin t, AvoidsLinearSystem (R r) (S r))
    (b : {r : Fin t // r ≠ ⟨0, ht⟩} → ZMod (2 * m + 1)) (r : Fin t) :
    AvoidsLinearSystem
      ((R ⟨0, ht⟩).filter fun x ↦
        ∀ h : r ≠ ⟨0, ht⟩, ∃ y ∈ R r, (x : ZMod (2 * m + 1)) - (y : ZMod (2 * m + 1)) = b ⟨r, h⟩)
      (S r) := by
  by_cases hr : r = ⟨0, ht⟩
  · subst hr; exact (hR_av _).mono (Finset.filter_subset _ _)
  · intro x hx hsol
    choose y hy_mem hy_eq using fun i ↦ (Finset.mem_filter.mp (hx i)).2 hr
    by_cases hk0 : k r = 0
    · obtain ⟨i, _, _⟩ := hsol.2; exact absurd i.isLt (by omega)
    · let i₀ : Fin (k r) := ⟨0, Nat.pos_of_ne_zero hk0⟩
      let c : ℤ := x i₀ - y i₀
      have hdiff_eq : ∀ i : Fin (k r), x i - y i = c := fun i ↦ by
        have := Finset.mem_Icc.mp (hR_sub ⟨0, ht⟩ (Finset.mem_filter.mp (hx i)).1)
        have := Finset.mem_Icc.mp (hR_sub ⟨0, ht⟩ (Finset.mem_filter.mp (hx i₀)).1)
        have := Finset.mem_Icc.mp (hR_sub r (hy_mem i))
        have := Finset.mem_Icc.mp (hR_sub r (hy_mem i₀))
        have hzmod : (((x i - y i) - (x i₀ - y i₀) : ℤ) : ZMod (2 * m + 1)) = 0 := by
          push_cast; rw [hy_eq i, hy_eq i₀, sub_self]
        have hlt : |(x i - y i) - (x i₀ - y i₀)| < ((2 * m + 1 : ℕ) : ℤ) := by rw [abs_lt]; omega
        exact sub_eq_zero.mp (int_eq_zero_of_zmod_eq_zero (by positivity) hzmod hlt)
      refine hR_av r y hy_mem ⟨fun j ↦ ?_, ?_⟩
      · have hy_fn : y = fun i ↦ x i - c := funext fun i ↦ by linarith [hdiff_eq i]
        rw [hy_fn]
        simpa [sub_eq_add_neg] using
          (SatisfiesLinearEq.add_const_iff (hS r j) x (-c)).mpr (hsol.1 j)
      · obtain ⟨i, j, hij⟩ := hsol.2
        exact ⟨i, j, fun heq ↦ hij (by linarith [hdiff_eq i, hdiff_eq j])⟩

/-- **Unconditional modular shift-averaging lemma**: given subsets `R r ⊆ Finset.Icc (1 : ℤ) m`
avoiding translation-invariant systems `S r`, there exists a single subset
`A ⊆ Finset.Icc (1 : ℤ) m` avoiding every `S r` with
`∏ r, #(R r) ≤ #A * (2 * m + 1) ^ (t - 1)` whenever `1 ≤ t` (and `A = Finset.Icc (1 : ℤ) m`
when `t = 0`). -/
theorem exists_finset_avoiding_systems_of_sub {t : ℕ} {s k : Fin t → ℕ}
    (S : ∀ r : Fin t, Fin (s r) → Fin (k r) → ℤ)
    (hS : ∀ r : Fin t, IsTranslationInvariantSystem (S r))
    {m : ℕ} {R : Fin t → Finset ℤ}
    (hR_sub : ∀ r : Fin t, R r ⊆ Finset.Icc (1 : ℤ) m)
    (hR_av : ∀ r : Fin t, AvoidsLinearSystem (R r) (S r)) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) m ∧
      (∀ r : Fin t, AvoidsLinearSystem A (S r)) ∧
      ((1 ≤ t → ∏ r : Fin t, (#(R r) : ℝ) ≤ (#A : ℝ) * (2 * (m : ℝ) + 1) ^ (t - 1)) ∧
        (t = 0 → A = Finset.Icc (1 : ℤ) m)) := by
  by_cases ht : 1 ≤ t
  · let r₀ : Fin t := ⟨0, ht⟩
    let M : ℕ := 2 * m + 1
    have hM_pos : 0 < M := by positivity
    have : NeZero M := ⟨hM_pos.ne'⟩
    let ι := {r : Fin t // r ≠ r₀}
    let A : (ι → ZMod M) → Finset ℤ := fun b ↦
      (R r₀).filter fun x ↦ ∀ r : ι, ∃ y ∈ R r.val, (x : ZMod M) - (y : ZMod M) = b r
    have hA_sub : ∀ b, A b ⊆ Finset.Icc (1 : ℤ) m := fun b ↦
      (Finset.filter_subset _ _).trans (hR_sub r₀)
    have hA_av : ∀ b r, AvoidsLinearSystem (A b) (S r) := fun b r ↦
      (avoidsLinearSystem_shift ht S hS hR_sub hR_av b r).mono fun x hx ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          fun h ↦ (Finset.mem_filter.mp hx).2 ⟨r, h⟩⟩
    have hsum_card : ∑ b : ι → ZMod M, #(A b) = ∏ r : Fin t, #(R r) := by
      calc
        ∑ b : ι → ZMod M, #(A b)
          = ∑ b : ι → ZMod M, ∑ x ∈ R r₀,
              if (∀ r : ι, ∃ y ∈ R r.val, (x : ZMod M) - (y : ZMod M) = b r) then 1 else 0 :=
            Finset.sum_congr rfl fun b _ ↦ Finset.card_filter _ _
        _ = ∑ x ∈ R r₀, ∑ b : ι → ZMod M,
              if (∀ r : ι, ∃ y ∈ R r.val, (x : ZMod M) - (y : ZMod M) = b r) then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ x ∈ R r₀, ∏ r : ι, #(R r.val) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            let T : ι → Finset (ZMod M) := fun r ↦
              (R r.val).image (fun y : ℤ ↦ (x : ZMod M) - (y : ZMod M))
            have hT_card : ∀ r : ι, #(T r) = #(R r.val) := fun r ↦ by
              refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq ↦ ?_
              have := Finset.mem_Icc.mp (hR_sub r.val hy₁)
              have := Finset.mem_Icc.mp (hR_sub r.val hy₂)
              have hzmod : ((y₁ - y₂ : ℤ) : ZMod M) = 0 := by
                push_cast
                exact sub_eq_zero.mpr (by simpa using congrArg (fun z ↦ (x : ZMod M) - z) heq)
              have hlt : |y₁ - y₂| < (M : ℤ) := by rw [abs_lt]; omega
              exact sub_eq_zero.mp (int_eq_zero_of_zmod_eq_zero hM_pos hzmod hlt)
            have hfilter_eq :
                (Finset.univ.filter fun b : ι → ZMod M ↦
                  ∀ r : ι, ∃ y ∈ R r.val, (x : ZMod M) - (y : ZMod M) = b r) =
                Fintype.piFinset T := by
              ext b; simp [Fintype.mem_piFinset, T]
            rw [← Finset.card_filter, hfilter_eq, Fintype.card_piFinset]
            exact Finset.prod_congr rfl fun r _ ↦ hT_card r
        _ = #(R r₀) * ∏ r : ι, #(R r.val) := by simp
        _ = ∏ r : Fin t, #(R r) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ #(R r)) (Finset.mem_univ r₀)]
            congr 1
            exact (Finset.prod_subtype (Finset.univ.erase r₀) (fun _ ↦ by simp)
              (fun r ↦ #(R r))).symm
    have hcard_univ : #(Finset.univ : Finset (ι → ZMod M)) = M ^ (t - 1) := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
        Fintype.card_fin]
      simp
    have hex_b : ∃ b : ι → ZMod M, ∏ r : Fin t, #(R r) ≤ #(A b) * M ^ (t - 1) := by
      by_contra hno; push Not at hno
      have hlt :
          ∑ b ∈ (Finset.univ : Finset (ι → ZMod M)), #(A b) * M ^ (t - 1) <
            ∑ _b ∈ (Finset.univ : Finset (ι → ZMod M)), ∏ r : Fin t, #(R r) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hno b
      rw [← Finset.sum_mul, hsum_card] at hlt
      simp only [Finset.sum_const, smul_eq_mul, hcard_univ] at hlt
      rw [mul_comm (M ^ (t - 1))] at hlt; exact lt_irrefl _ hlt
    obtain ⟨b, hb⟩ := hex_b
    refine ⟨A b, hA_sub b, hA_av b, fun _ ↦ ?_, fun ht0 ↦ absurd ht0 (by omega)⟩
    have hbR : ((∏ r : Fin t, #(R r) : ℕ) : ℝ) ≤ ((#(A b) * M ^ (t - 1) : ℕ) : ℝ) := by
      exact_mod_cast hb
    simpa [M] using hbR
  · have ht0 : t = 0 := by omega
    subst ht0
    exact ⟨Finset.Icc (1 : ℤ) m, Subset.rfl, fun r ↦ r.elim0,
      fun ht1 ↦ absurd ht1 (by omega), fun _ ↦ rfl⟩

/-- **Simultaneous avoiding set under `RuzsaGenusConjecture`**: assuming `RuzsaGenusConjecture`,
for any finite family of genus-one systems `S r`, every sufficiently large `m` admits a subset
`R ⊆ Finset.Icc (1 : ℤ) m` of size at least `m ^ (1 - ε)` avoiding every `S r`. -/
theorem RuzsaGenusConjecture.exists_finset_avoiding_systems (hconj : RuzsaGenusConjecture)
    {t : ℕ} {s k : Fin t → ℕ} (S : ∀ r : Fin t, Fin (s r) → Fin (k r) → ℤ)
    (hS : ∀ r : Fin t, IsGenusOneSystem (S r)) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ R ⊆ Finset.Icc (1 : ℤ) m,
        (m : ℝ) ^ (1 - ε) ≤ (#R : ℝ) ∧ ∀ r, AvoidsLinearSystem R (S r) := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨1, fun m hm ↦ ⟨Finset.Icc (1 : ℤ) m, Subset.rfl, ?_, fun r ↦ r.elim0⟩⟩
    rw [card_Icc_one_int]
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (sub_le_self 1 hε.le)
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    let ε' : ℝ := ε / (2 * (t : ℝ))
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hε' : 0 < ε' := by positivity
    choose m₀ hm₀ using fun r : Fin t ↦ hconj.rpow_le_avoidingSystemNum (hS r) ε' hε'
    refine ⟨max 1 (max (Finset.univ.sup m₀)
      (Nat.ceil ((3 : ℝ) ^ (2 * ((t - 1 : ℕ) : ℝ) / ε)))), fun m hm ↦ ?_⟩
    have hm_ge_one : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge_one
    have hm_ge_sup : Finset.univ.sup m₀ ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm_ge_pow : (3 : ℝ) ^ (2 * ((t - 1 : ℕ) : ℝ) / ε) ≤ (m : ℝ) :=
      Nat.ceil_le.mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
    choose R hR_sub hR_av hR_card using fun r : Fin t ↦ exists_subset_avoidingSystemNum (S r) m
    obtain ⟨A, hA_sub, hA_av, hA_bound, _⟩ := exists_finset_avoiding_systems_of_sub S
      (fun r ↦ (hS r).isTranslationInvariantSystem) hR_sub hR_av
    refine ⟨A, hA_sub, ?_, hA_av⟩
    have hprod_lb : (m : ℝ) ^ ((t : ℝ) * (1 - ε')) ≤ ∏ r : Fin t, (#(R r) : ℝ) := by
      calc
        (m : ℝ) ^ ((t : ℝ) * (1 - ε')) = ∏ _r : Fin t, (m : ℝ) ^ (1 - ε') := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
              ← Real.rpow_mul hm_pos.le, mul_comm]
        _ ≤ ∏ r : Fin t, (#(R r) : ℝ) := by
            gcongr with r; rw [hR_card r]
            exact hm₀ r m (le_trans (Finset.le_sup (Finset.mem_univ r)) hm_ge_sup)
    have hbase_le : (2 * (m : ℝ) + 1) ^ (t - 1) ≤ (3 : ℝ) ^ (t - 1) * (m : ℝ) ^ (t - 1) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_one
      calc (2 * (m : ℝ) + 1) ^ (t - 1) ≤ (3 * (m : ℝ)) ^ (t - 1) := by gcongr; linarith
        _ = (3 : ℝ) ^ (t - 1) * (m : ℝ) ^ (t - 1) := mul_pow _ _ _
    have hpow_eps : (3 : ℝ) ^ (t - 1) ≤ (m : ℝ) ^ (ε / 2) := by
      calc (3 : ℝ) ^ (t - 1) = (3 : ℝ) ^ (((t - 1 : ℕ) : ℝ)) := (Real.rpow_natCast 3 (t - 1)).symm
        _ = (3 : ℝ) ^ ((2 * ((t - 1 : ℕ) : ℝ) / ε) * (ε / 2)) := by congr 1; field_simp
        _ = ((3 : ℝ) ^ (2 * ((t - 1 : ℕ) : ℝ) / ε)) ^ (ε / 2) := Real.rpow_mul (by norm_num) _ _
        _ ≤ (m : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hm_ge_pow (by positivity)
    have hmain : (m : ℝ) ^ (1 - ε) * ((3 : ℝ) ^ (t - 1) * (m : ℝ) ^ (t - 1)) ≤
        (m : ℝ) ^ ((t : ℝ) * (1 - ε')) := by
      have hexp : 1 - ε + (ε / 2) + ((t - 1 : ℕ) : ℝ) = (t : ℝ) * (1 - ε') := by
        have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
        dsimp only [ε']; rw [hcast]; field_simp; ring
      calc (m : ℝ) ^ (1 - ε) * ((3 : ℝ) ^ (t - 1) * (m : ℝ) ^ (t - 1))
          ≤ (m : ℝ) ^ (1 - ε) * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (t - 1)) := by gcongr
        _ = (m : ℝ) ^ (1 - ε) * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (((t - 1 : ℕ) : ℝ))) := by
            rw [Real.rpow_natCast]
        _ = (m : ℝ) ^ (1 - ε + (ε / 2) + ((t - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, add_assoc]
        _ = (m : ℝ) ^ ((t : ℝ) * (1 - ε')) := by rw [hexp]
    have hden_pos : (0 : ℝ) < (3 : ℝ) ^ (t - 1) * (m : ℝ) ^ (t - 1) := by positivity
    exact le_of_mul_le_mul_right (calc
      (m : ℝ) ^ (1 - ε) * ((3 : ℝ) ^ (t - 1) * (m : ℝ) ^ (t - 1))
        ≤ ∏ r : Fin t, (#(R r) : ℝ) := hmain.trans hprod_lb
      _ ≤ (#A : ℝ) * (2 * (m : ℝ) + 1) ^ (t - 1) := hA_bound ht1
      _ ≤ (#A : ℝ) * ((3 : ℝ) ^ (t - 1) * (m : ℝ) ^ (t - 1)) := by gcongr) hden_pos

end Systems

/-! ### 4. Unconditional base cases and sharpness witnesses -/

section BaseCasesAndSharpness

/-- The three-term arithmetic progression equation `x - 2 * y + z = 0`. -/
def threeAPEq : Fin 3 → ℤ := ![1, -2, 1]

lemma threeAPEq_def : threeAPEq = ![1, -2, 1] := rfl

@[simp, grind =]
lemma threeAPEq_apply (i : Fin 3) : threeAPEq i = (![1, -2, 1] : Fin 3 → ℤ) i := rfl

/-- The three-term arithmetic progression equation `x - 2 * y + z = 0` has genus one. -/
theorem isGenusOneEq_threeAPEq : IsGenusOneEq threeAPEq := by
  rw [isGenusOneEq_iff]; refine ⟨by decide, by decide⟩

/-- **Unconditional Behrend base case**: the genus-one equation `x - 2 * y + z = 0` satisfies
`m ^ (1 - ε) ≤ avoidingEqNum threeAPEq m` for all sufficiently large `m`. -/
theorem rpow_le_avoidingEqNum_threeAPEq (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (m : ℝ) ^ (1 - ε) ≤ (avoidingEqNum threeAPEq m : ℝ) := by
  obtain ⟨C, _, hbeh⟩ := Finset.exists_behrend_sphere_subset 2 (by decide)
  refine ⟨max 1 (Nat.ceil (Real.exp ((C / ε) ^ 2))), fun m hm ↦ ?_⟩
  have hm_ge_one : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge_one
  have hm_ge_exp : Real.exp ((C / ε) ^ 2) ≤ (m : ℝ) :=
    Nat.ceil_le.mp (le_trans (le_max_right _ _) hm)
  obtain ⟨d, n, R, S, _, _, hS, hIcc, hinj, hcard⟩ := hbeh m hm_ge_one
  let Φ : (Fin n → ℕ) → ℤ := fun v ↦ ((1 + ∑ j : Fin n, v j * (2 * d) ^ j.val : ℕ) : ℤ)
  let A : Finset ℤ := S.image Φ
  have hA_sub : A ⊆ Finset.Icc (1 : ℤ) m := fun z hz ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    have hvIcc := Finset.mem_Icc.mp (hIcc v hv)
    dsimp only [Φ]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hvIcc.1, by exact_mod_cast hvIcc.2⟩
  have hA_card : #A = #S := Finset.card_image_of_injOn fun u hu v hv heq ↦
    hinj hu hv (by dsimp only [Φ] at heq; exact_mod_cast heq)
  have hA_av : AvoidsLinearEq A threeAPEq := by
    intro y hy hsol
    choose v hv hΦv using fun i : Fin 3 ↦ Finset.mem_image.mp (hy i)
    have heq0 : y 0 - 2 * y 1 + y 2 = 0 := by
      have hs := hsol.1
      rw [satisfiesLinearEq_iff, Fin.sum_univ_three] at hs
      simp only [threeAPEq_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs
      linarith
    have hsumZ :
        ∑ j : Fin n, ((v 0 j : ℤ) + (v 2 j : ℤ) - 2 * (v 1 j : ℤ)) *
          ((2 * d : ℕ) : ℤ) ^ j.val = 0 := by
      have hsub : Φ (v 0) + Φ (v 2) - 2 * Φ (v 1) = 0 := by rw [hΦv 0, hΦv 1, hΦv 2]; linarith
      dsimp only [Φ] at hsub; push_cast at hsub
      have h1 :
          ∑ j : Fin n, ((v 0 j : ℤ) + (v 2 j : ℤ) - 2 * (v 1 j : ℤ)) *
              ((2 * d : ℕ) : ℤ) ^ j.val =
            (∑ j : Fin n, (v 0 j : ℤ) * (2 * (d : ℤ)) ^ j.val +
              ∑ j : Fin n, (v 2 j : ℤ) * (2 * (d : ℤ)) ^ j.val) -
              2 * ∑ j : Fin n, (v 1 j : ℤ) * (2 * (d : ℤ)) ^ j.val := by
        push_cast; rw [Finset.mul_sum]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]; linarith
    have hbound :
        ∀ j : Fin n, |(v 0 j : ℤ) + (v 2 j : ℤ) - 2 * (v 1 j : ℤ)| < ((2 * d : ℕ) : ℤ) := fun j ↦ by
      have := (hS (v 0) (hv 0)).1 j
      have := (hS (v 1) (hv 1)).1 j
      have := (hS (v 2) (hv 2)).1 j
      rw [abs_lt]; omega
    have hcoord : ∀ j : Fin n, (v 0 j : ℤ) + (v 2 j : ℤ) = 2 * (v 1 j : ℤ) := fun j ↦
      sub_eq_zero.mp (Finset.eq_zero_of_sum_mul_pow_eq_zero hbound hsumZ j)
    have hsq_sum : ∑ j : Fin n, ((v 0 j : ℤ) - (v 2 j : ℤ)) ^ 2 = 0 := by
      have hr : ∀ i : Fin 3, ∑ j : Fin n, (v i j : ℤ) ^ 2 = (R : ℤ) :=
        fun i ↦ by exact_mod_cast (hS (v i) (hv i)).2
      calc ∑ j : Fin n, ((v 0 j : ℤ) - (v 2 j : ℤ)) ^ 2
          = ∑ j : Fin n, 2 * ((v 0 j : ℤ) ^ 2 + (v 2 j : ℤ) ^ 2 - 2 * (v 1 j : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by
              linear_combination -((v 0 j : ℤ) + (v 2 j : ℤ) + 2 * (v 1 j : ℤ)) * hcoord j
        _ = 2 * (∑ j : Fin n, (v 0 j : ℤ) ^ 2 + ∑ j : Fin n, (v 2 j : ℤ) ^ 2 -
              2 * ∑ j : Fin n, (v 1 j : ℤ) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 0 := by rw [hr 0, hr 1, hr 2]; ring
    have heach : ∀ j : Fin n, v 0 j = v 2 j ∧ v 1 j = v 0 j := fun j ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsq_sum
      have hsq := sq_eq_zero_iff.mp (h0 j (Finset.mem_univ j))
      have hc := hcoord j; omega
    have hy02 : y 0 = y 2 := by rw [← hΦv 0, ← hΦv 2, funext fun j ↦ (heach j).1]
    have hy10 : y 1 = y 0 := by rw [← hΦv 1, ← hΦv 0, funext fun j ↦ (heach j).2]
    obtain ⟨i, j, hij⟩ := hsol.2
    fin_cases i <;> fin_cases j <;> simp_all
  have hlog_ge : (C / ε) ^ 2 ≤ Real.log (m : ℝ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hm_ge_exp)
  have hsqrt_ge : C / ε ≤ Real.sqrt (Real.log (m : ℝ)) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hlog_ge)
  have hexp_cmp : (m : ℝ) ^ (-ε) ≤ Real.exp (-C * Real.sqrt (Real.log (m : ℝ))) := by
    rw [Real.rpow_def_of_pos hm_pos, Real.exp_le_exp]
    have hmul : C * Real.sqrt (Real.log (m : ℝ)) ≤ ε * Real.log (m : ℝ) := by
      calc C * Real.sqrt (Real.log (m : ℝ))
          = (ε * (C / ε)) * Real.sqrt (Real.log (m : ℝ)) := by field_simp
        _ ≤ (ε * Real.sqrt (Real.log (m : ℝ))) * Real.sqrt (Real.log (m : ℝ)) := by gcongr
        _ = ε * Real.log (m : ℝ) := by
            rw [mul_assoc, Real.mul_self_sqrt (le_trans (sq_nonneg _) hlog_ge)]
    linarith
  calc
    (m : ℝ) ^ (1 - ε) = (m : ℝ) * (m : ℝ) ^ (-ε) := by
      rw [sub_eq_add_neg, Real.rpow_add hm_pos, Real.rpow_one]
    _ ≤ (m : ℝ) * Real.exp (-C * Real.sqrt (Real.log (m : ℝ))) := by gcongr
    _ ≤ (#S : ℝ) := hcard
    _ = (#A : ℝ) := by rw [hA_card]
    _ ≤ (avoidingEqNum threeAPEq m : ℝ) := by exact_mod_cast le_avoidingEqNum_of_subset hA_sub hA_av

/-- **General sharpness dichotomy**: any translation-invariant linear equation `a` that does not
have genus one satisfies `avoidingEqNum a m ≤ 1` for every `m`. -/
theorem avoidingEqNum_le_one_of_not_isGenusOneEq {k : ℕ} {a : Fin k → ℤ}
    (htr : IsTranslationInvariantEq a) (hnot : ¬ IsGenusOneEq a) (m : ℕ) :
    avoidingEqNum a m ≤ 1 := by
  rw [isGenusOneEq_iff] at hnot; push Not at hnot
  obtain ⟨T, ⟨i₀, hi₀⟩, hTuniv, hTsum⟩ := hnot htr
  have hTcompl_sum : ∑ i ∈ Tᶜ, a i = 0 := by
    have hadd := Finset.sum_add_sum_compl T a
    rw [hTsum, zero_add, htr] at hadd; exact hadd
  obtain ⟨R, _, hRav, hRcard⟩ := exists_subset_avoidingEqNum a m
  rw [← hRcard]; by_contra hgt
  obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #R)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∉ T := by
    by_contra h; exact hTuniv (Finset.eq_univ_iff_forall.mpr (by simpa using h))
  let y : Fin k → ℤ := fun i ↦ if i ∈ T then u else v
  refine hRav y (fun i ↦ by dsimp only [y]; split_ifs <;> assumption) ⟨?_, i₀, j₀, ?_⟩
  · rw [satisfiesLinearEq_iff, ← Finset.sum_add_sum_compl T (fun i ↦ a i * y i)]
    have hT : ∑ i ∈ T, a i * y i = (∑ i ∈ T, a i) * u := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by simp [y, hi]
    have hTc : ∑ i ∈ Tᶜ, a i * y i = (∑ i ∈ Tᶜ, a i) * v := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [y, Finset.mem_compl.mp hi]
    rw [hT, hTc, hTsum, hTcompl_sum, zero_mul, zero_mul, add_zero]
  · simpa [y, hi₀, hj₀] using huv

/-- Non-translation-invariant witness: `![1, 1]` fails `IsTranslationInvariantEq`. -/
theorem not_isTranslationInvariantEq_one_one :
    ¬ IsTranslationInvariantEq (![1, 1] : Fin 2 → ℤ) := by rw [isTranslationInvariantEq_iff]; decide

/-- Sharpness witness 1: `![1, -1, 0]` is translation-invariant. -/
theorem isTranslationInvariantEq_one_neg_one_zero :
    IsTranslationInvariantEq (![1, -1, 0] : Fin 3 → ℤ) := by
  rw [isTranslationInvariantEq_iff]; decide

/-- `![1, -1, 0]` does not have genus one. -/
theorem not_isGenusOneEq_one_neg_one_zero :
    ¬ IsGenusOneEq (![1, -1, 0] : Fin 3 → ℤ) := by rw [isGenusOneEq_iff]; decide

/-- Every subset avoiding `![1, -1, 0]` has size at most `1`. -/
theorem avoidingEqNum_one_neg_one_zero_le_one (m : ℕ) :
    avoidingEqNum (![1, -1, 0] : Fin 3 → ℤ) m ≤ 1 :=
  avoidingEqNum_le_one_of_not_isGenusOneEq isTranslationInvariantEq_one_neg_one_zero
    not_isGenusOneEq_one_neg_one_zero m

/-- Sharpness witness 2: `![1, -1, 1, -1]` is translation-invariant. -/
theorem isTranslationInvariantEq_one_neg_one_one_neg_one :
    IsTranslationInvariantEq (![1, -1, 1, -1] : Fin 4 → ℤ) := by
  rw [isTranslationInvariantEq_iff]; decide

/-- `![1, -1, 1, -1]` does not have genus one. -/
theorem not_isGenusOneEq_one_neg_one_one_neg_one :
    ¬ IsGenusOneEq (![1, -1, 1, -1] : Fin 4 → ℤ) := by rw [isGenusOneEq_iff]; decide

/-- For every `m ≥ 16`, `avoidingEqNum ![1, -1, 1, -1] m < m ^ (3 / 4 : ℝ)`. -/
theorem avoidingEqNum_one_neg_one_one_neg_one_lt (m : ℕ) (hm : 16 ≤ m) :
    (avoidingEqNum (![1, -1, 1, -1] : Fin 4 → ℤ) m : ℝ) < (m : ℝ) ^ (3 / 4 : ℝ) := by
  have hle : (avoidingEqNum (![1, -1, 1, -1] : Fin 4 → ℤ) m : ℝ) ≤ 1 := by
    exact_mod_cast avoidingEqNum_le_one_of_not_isGenusOneEq
      isTranslationInvariantEq_one_neg_one_one_neg_one not_isGenusOneEq_one_neg_one_one_neg_one m
  have h16 : (1 : ℝ) < (16 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hm16 : (16 : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm) (by norm_num)
  linarith

/-- Positive witness for `IsGenusOneSystem`. -/
theorem isGenusOneSystem_threeAPEq : IsGenusOneSystem (fun _ : Fin 1 ↦ threeAPEq) :=
  (isGenusOneSystem_singleton_iff threeAPEq).mpr isGenusOneEq_threeAPEq

/-- Negative witness for `IsGenusOneSystem`. -/
theorem not_isGenusOneSystem_one_neg_one_zero :
    ¬ IsGenusOneSystem (fun _ : Fin 1 ↦ (![1, -1, 0] : Fin 3 → ℤ)) := by
  rw [isGenusOneSystem_singleton_iff]; exact not_isGenusOneEq_one_neg_one_zero

end BaseCasesAndSharpness

end Additive
