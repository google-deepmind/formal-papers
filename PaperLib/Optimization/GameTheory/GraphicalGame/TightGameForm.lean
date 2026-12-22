module

public import PaperLib.Optimization.GameTheory.GraphicalGame.GameForm

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tight Two-Player Game Forms, Zero-Sum Duality, and Gurvich's Equivalence Theorem

This module develops tight two-person strategic game forms, pure-strategy zero-sum saddle-point
solvability, and Gurvich's equivalence theorem over arbitrary strategy and outcome types under
standard Lean axioms:

1. **Tightness and zero-sum solvability**: combinatorial tightness (`GameTheory.IsTightTwo`),
   pure-strategy zero-sum saddle-point solvability (`GameTheory.IsZeroSumSolvableTwo`), and
   two-player preference Nash equilibria (`GameTheory.IsNashEquilibriumTwo`), together with
   transpose symmetry, outcome-merging invariance, and the unconditional implication from zero-sum
   solvability to tightness (`GameTheory.isTightTwo_of_isZeroSumSolvableTwo`).
2. **Two-player profile bridges**: dependent pairing on `Fin 2` (`GameTheory.finTwoPair`),
   heterogeneous strategy-family uncurrying (`GameTheory.uncurryFinTwo`), and player-index
   transport along equivalences `e : ι ≃ ι'` and `e : ι ≃ Fin 2` (`GameTheory.equivFinTwoPair`,
   `GameTheory.isNashSolvable_comp_piCongrLeft'_symm_iff`).
3. **Gurvich's equivalence theorem**: existence of pure preference Nash equilibria on finite
   nonempty tight two-person game forms via lexicographic row-range minimization
   (`GameTheory.exists_isNashEquilibriumTwo_of_isTightTwo`) and pairwise equivalence of tightness,
   zero-sum saddle-point solvability, and Nash-solvability
   (`GameTheory.isNashSolvable_of_isTightTwo`, `GameTheory.isZeroSumSolvableTwo_of_isNashSolvable`,
   `GameTheory.isTightTwo_iff_isNashSolvable`, `GameTheory.isZeroSumSolvableTwo_iff_isNashSolvable`,
   `GameTheory.isTightTwo_iff_isZeroSumSolvableTwo`).
4. **Concrete witnesses and sharpness**: a surjective three-outcome $2 \times 2$ tight game form
   (`GameTheory.sequentialTwoGameForm`) and non-tightness / non-Nash-solvability of both the free
   $2 \times 2$ bijection game form (`GameTheory.freeTwoByTwoGameForm`) and the $2 \times 2$
   Matching Pennies parity game form (`GameTheory.matchingPenniesGameForm`).

## Main declarations

- `GameTheory.IsTightTwo`, `GameTheory.IsZeroSumSolvableTwo`, `GameTheory.IsNashEquilibriumTwo`
- `GameTheory.finTwoPair`, `GameTheory.uncurryFinTwo`, `GameTheory.equivFinTwoPair`
- `GameTheory.exists_isNashEquilibriumTwo_of_isTightTwo`,
  `GameTheory.isNashSolvable_of_isTightTwo`,
  `GameTheory.isZeroSumSolvableTwo_of_isNashSolvable`,
  `GameTheory.isTightTwo_of_isZeroSumSolvableTwo`,
  `GameTheory.isTightTwo_iff_isNashSolvable`,
  `GameTheory.isZeroSumSolvableTwo_iff_isNashSolvable`,
  `GameTheory.isTightTwo_iff_isZeroSumSolvableTwo`
- `GameTheory.sequentialTwoGameForm`, `GameTheory.freeTwoByTwoGameForm`,
  `GameTheory.matchingPenniesGameForm`

- Edmonds and Fulkerson (1970), *J. Combin. Theory* 8, 299–306; Gurvich (1975), *USSR Comput.
  Math. Math. Phys.* 15(2), 74–87; Gurvich (1989), *Soviet Math. Dokl.* 38(3), 597–602; Danilov
  and Sotskov (2002), *Social Choice Mechanisms*, Springer

## References

* Bogdan Butyrin, Vladimir Gurvich, Anton Lutsenko, Mariya Naumova, Maxim Peskin, *A
  counterexample to conjecture "Catch 22"*, arXiv:2406.14587 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function

namespace GameTheory

section TightAndZeroSumDefs

variable {X₁ X₂ Ω Ω' : Type*}

/-- A two-person game form `g : X₁ → X₂ → Ω` is tight if for every subset `A : Set Ω`, either row
player 1 has a strategy forcing `A` or column player 2 has a strategy avoiding `A`. -/
def IsTightTwo (g : X₁ → X₂ → Ω) : Prop :=
  ∀ A : Set Ω, (∃ x₁ : X₁, ∀ x₂ : X₂, g x₁ x₂ ∈ A) ∨ (∃ x₂ : X₂, ∀ x₁ : X₁, g x₁ x₂ ∉ A)

/-- Definitional equality for `IsTightTwo`. -/
theorem isTightTwo_def (g : X₁ → X₂ → Ω) :
    IsTightTwo g =
      (∀ A : Set Ω, (∃ x₁ : X₁, ∀ x₂ : X₂, g x₁ x₂ ∈ A) ∨
        (∃ x₂ : X₂, ∀ x₁ : X₁, g x₁ x₂ ∉ A)) := by
  rfl

/-- Logical characterization of `IsTightTwo`. -/
@[simp, grind =]
theorem isTightTwo_iff {g : X₁ → X₂ → Ω} :
    IsTightTwo g ↔
      ∀ A : Set Ω, (∃ x₁ : X₁, ∀ x₂ : X₂, g x₁ x₂ ∈ A) ∨
        (∃ x₂ : X₂, ∀ x₁ : X₁, g x₁ x₂ ∉ A) :=
  Iff.rfl

/-- Transpose of a tight two-person game form is tight. -/
theorem IsTightTwo.swap {g : X₁ → X₂ → Ω} (hg : IsTightTwo g) :
    IsTightTwo (Function.swap g) := by
  intro A
  rcases hg Aᶜ with ⟨x₁, hx₁⟩ | ⟨x₂, hx₂⟩
  · exact Or.inr ⟨x₁, hx₁⟩
  · exact Or.inl ⟨x₂, fun x₁ ↦ Set.notMem_compl_iff.mp (hx₂ x₁)⟩

theorem isTightTwo_swap_iff {g : X₁ → X₂ → Ω} :
    IsTightTwo (Function.swap g) ↔ IsTightTwo g :=
  ⟨fun h ↦ h.swap, fun h ↦ h.swap⟩

/-- Merging outcomes along any map `φ : Ω → Ω'` preserves `IsTightTwo`. -/
theorem IsTightTwo.map_outcomes {g : X₁ → X₂ → Ω} (φ : Ω → Ω') (hg : IsTightTwo g) :
    IsTightTwo (fun x₁ x₂ ↦ φ (g x₁ x₂)) :=
  fun A ↦ hg (φ ⁻¹' A)

/-- Any row-dictatorial game form over a nonempty column space is tight. -/
theorem isTightTwo_fst [Nonempty X₂] (f : X₁ → Ω) :
    IsTightTwo (fun x₁ (_ : X₂) ↦ f x₁) := by
  intro A
  by_cases h : ∃ x₁ : X₁, f x₁ ∈ A
  · obtain ⟨x₁, hx₁⟩ := h
    exact Or.inl ⟨x₁, fun _ ↦ hx₁⟩
  · push Not at h
    exact Or.inr ⟨Classical.arbitrary X₂, h⟩

/-- Any column-dictatorial game form over a nonempty row space is tight. -/
theorem isTightTwo_snd [Nonempty X₁] (f : X₂ → Ω) :
    IsTightTwo (fun (_ : X₁) x₂ ↦ f x₂) :=
  (isTightTwo_fst f).swap

/-- Pure-strategy zero-sum saddle-point solvability of a two-person game form `g : X₁ → X₂ → Ω`:
for every real outcome evaluation `u : Ω → ℝ`, there exists a pure saddle point `(x₁, x₂)` where
player 1 maximizes `u` and player 2 minimizes `u`. -/
def IsZeroSumSolvableTwo (g : X₁ → X₂ → Ω) : Prop :=
  ∀ u : Ω → ℝ, ∃ (x₁ : X₁) (x₂ : X₂),
    (∀ x₁' : X₁, u (g x₁' x₂) ≤ u (g x₁ x₂)) ∧ (∀ x₂' : X₂, u (g x₁ x₂) ≤ u (g x₁ x₂'))

/-- Definitional equality for `IsZeroSumSolvableTwo`. -/
theorem isZeroSumSolvableTwo_def (g : X₁ → X₂ → Ω) :
    IsZeroSumSolvableTwo g =
      (∀ u : Ω → ℝ, ∃ (x₁ : X₁) (x₂ : X₂),
        (∀ x₁' : X₁, u (g x₁' x₂) ≤ u (g x₁ x₂)) ∧
          (∀ x₂' : X₂, u (g x₁ x₂) ≤ u (g x₁ x₂'))) := by
  rfl

/-- Logical characterization of `IsZeroSumSolvableTwo`. -/
@[grind =]
theorem isZeroSumSolvableTwo_iff {g : X₁ → X₂ → Ω} :
    IsZeroSumSolvableTwo g ↔
      ∀ u : Ω → ℝ, ∃ (x₁ : X₁) (x₂ : X₂),
        (∀ x₁' : X₁, u (g x₁' x₂) ≤ u (g x₁ x₂)) ∧
          (∀ x₂' : X₂, u (g x₁ x₂) ≤ u (g x₁ x₂')) :=
  Iff.rfl

/-- Transpose of a zero-sum solvable two-person game form is zero-sum solvable. -/
theorem IsZeroSumSolvableTwo.swap {g : X₁ → X₂ → Ω} (hg : IsZeroSumSolvableTwo g) :
    IsZeroSumSolvableTwo (Function.swap g) := by
  intro u
  obtain ⟨x₁, x₂, h₁, h₂⟩ := hg (-u)
  exact ⟨x₂, x₁, fun x₂' ↦ neg_le_neg_iff.mp (h₂ x₂'), fun x₁' ↦ neg_le_neg_iff.mp (h₁ x₁')⟩

@[simp]
theorem isZeroSumSolvableTwo_swap_iff {g : X₁ → X₂ → Ω} :
    IsZeroSumSolvableTwo (Function.swap g) ↔ IsZeroSumSolvableTwo g :=
  ⟨fun h ↦ h.swap, fun h ↦ h.swap⟩

/-- Merging outcomes along `φ : Ω → Ω'` preserves `IsZeroSumSolvableTwo`. -/
theorem IsZeroSumSolvableTwo.map_outcomes {g : X₁ → X₂ → Ω} (φ : Ω → Ω')
    (hg : IsZeroSumSolvableTwo g) : IsZeroSumSolvableTwo (fun x₁ x₂ ↦ φ (g x₁ x₂)) :=
  fun u' ↦ hg (u' ∘ φ)

/-- Zero-sum saddle-point solvability implies combinatorial tightness with no finiteness
assumptions: for any `A : Set Ω`, apply zero-sum solvability to the indicator payoff of `A`. -/
theorem isTightTwo_of_isZeroSumSolvableTwo {g : X₁ → X₂ → Ω} (hg : IsZeroSumSolvableTwo g) :
    IsTightTwo g := by
  classical
  intro A
  let u : Ω → ℝ := fun ω ↦ if ω ∈ A then 1 else 0
  obtain ⟨x₁, x₂, h₁, h₂⟩ := hg u
  by_cases hmem : g x₁ x₂ ∈ A
  · refine Or.inl ⟨x₁, fun x₂' ↦ ?_⟩
    by_contra hnot
    have hle := h₂ x₂'
    have hu₁ : u (g x₁ x₂) = 1 := ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
    have hu₂ : u (g x₁ x₂') = 0 := ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    linarith
  · refine Or.inr ⟨x₂, fun x₁' hin ↦ ?_⟩
    have hle := h₁ x₁'
    have hu₁ : u (g x₁' x₂) = 1 := ite_eq_left_iff.mpr fun h ↦ (h hin).elim
    have hu₂ : u (g x₁ x₂) = 0 := ite_eq_right_iff.mpr fun h ↦ (hmem h).elim
    linarith

/-- Pure Nash equilibrium of a two-person game form `g : X₁ → X₂ → Ω` under strict linear
preference orders `(L₁, L₂)`. -/
def IsNashEquilibriumTwo (g : X₁ → X₂ → Ω) (L₁ L₂ : LinearOrder Ω)
    (x₁ : X₁) (x₂ : X₂) : Prop :=
  (∀ x₁' : X₁, L₁.le (g x₁' x₂) (g x₁ x₂)) ∧ (∀ x₂' : X₂, L₂.le (g x₁ x₂') (g x₁ x₂))

/-- Definitional equality for `IsNashEquilibriumTwo`. -/
theorem isNashEquilibriumTwo_def (g : X₁ → X₂ → Ω) (L₁ L₂ : LinearOrder Ω)
    (x₁ : X₁) (x₂ : X₂) :
    IsNashEquilibriumTwo g L₁ L₂ x₁ x₂ =
      ((∀ x₁' : X₁, L₁.le (g x₁' x₂) (g x₁ x₂)) ∧
        (∀ x₂' : X₂, L₂.le (g x₁ x₂') (g x₁ x₂))) := by
  rfl

/-- Logical characterization of `IsNashEquilibriumTwo`. -/
@[simp, grind =]
theorem isNashEquilibriumTwo_iff {g : X₁ → X₂ → Ω} {L₁ L₂ : LinearOrder Ω}
    {x₁ : X₁} {x₂ : X₂} :
    IsNashEquilibriumTwo g L₁ L₂ x₁ x₂ ↔
      (∀ x₁' : X₁, L₁.le (g x₁' x₂) (g x₁ x₂)) ∧ (∀ x₂' : X₂, L₂.le (g x₁ x₂') (g x₁ x₂)) :=
  Iff.rfl

theorem isNashEquilibriumTwo_swap_iff {g : X₁ → X₂ → Ω} {L₁ L₂ : LinearOrder Ω}
    {x₁ : X₁} {x₂ : X₂} :
    IsNashEquilibriumTwo (Function.swap g) L₂ L₁ x₂ x₁ ↔ IsNashEquilibriumTwo g L₁ L₂ x₁ x₂ :=
  and_comm

end TightAndZeroSumDefs

section TwoPlayerProfileBridges

universe u

variable {Ω : Type*}

/-- Dependent strategy profile on `Fin 2` pairing `x₀ : X 0` and `x₁ : X 1`. -/
def finTwoPair {X : Fin 2 → Type*} (x₀ : X 0) (x₁ : X 1) : ∀ i : Fin 2, X i
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁

@[simp, grind =]
theorem finTwoPair_zero {X : Fin 2 → Type*} (x₀ : X 0) (x₁ : X 1) :
    finTwoPair x₀ x₁ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem finTwoPair_one {X : Fin 2 → Type*} (x₀ : X 0) (x₁ : X 1) :
    finTwoPair x₀ x₁ 1 = x₁ := by
  rfl

theorem finTwoPair_eta {X : Fin 2 → Type*} (x : ∀ i : Fin 2, X i) :
    finTwoPair (x 0) (x 1) = x := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem update_finTwoPair_zero {X : Fin 2 → Type*} (x₀ y₀ : X 0) (x₁ : X 1) :
    Function.update (finTwoPair x₀ x₁) 0 y₀ = finTwoPair y₀ x₁ := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem update_finTwoPair_one {X : Fin 2 → Type*} (x₀ : X 0) (x₁ y₁ : X 1) :
    Function.update (finTwoPair x₀ x₁) 1 y₁ = finTwoPair x₀ y₁ := by
  funext i
  fin_cases i <;> rfl

/-- Preference Nash equilibrium on `Fin 2` coincides with `IsNashEquilibriumTwo` via
`finTwoPair`. -/
theorem isNashEquilibriumPref_finTwoPair_iff {X : Fin 2 → Type*} {g : (∀ i : Fin 2, X i) → Ω}
    {pref : Fin 2 → LinearOrder Ω} {x₀ : X 0} {x₁ : X 1} :
    IsNashEquilibriumPref g pref (finTwoPair x₀ x₁) ↔
      IsNashEquilibriumTwo (fun y₀ y₁ ↦ g (finTwoPair y₀ y₁)) (pref 0) (pref 1) x₀ x₁ := by
  rw [isNashEquilibriumPref_iff, Fin.forall_fin_two, isNashEquilibriumTwo_iff]
  simp only [update_finTwoPair_zero, update_finTwoPair_one]

/-- Uncurrying a curried two-player game form `g : X₁ → X₂ → Ω` onto the heterogeneous `Fin 2`
strategy family `Fin.cases (motive := fun _ ↦ Type u) X₁ (fun _ ↦ X₂)`. -/
def uncurryFinTwo {X₁ X₂ : Type u} (g : X₁ → X₂ → Ω)
    (x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) X₁ (fun _ ↦ X₂) i) : Ω :=
  g (x 0) (x 1)

/-- Definitional equality for `uncurryFinTwo`. -/
theorem uncurryFinTwo_def {X₁ X₂ : Type u} (g : X₁ → X₂ → Ω) :
    uncurryFinTwo g = fun x ↦ g (x 0) (x 1) := by
  rfl

@[simp, grind =]
theorem uncurryFinTwo_apply {X₁ X₂ : Type u} (g : X₁ → X₂ → Ω)
    (x : ∀ i : Fin 2, Fin.cases (motive := fun _ ↦ Type u) X₁ (fun _ ↦ X₂) i) :
    uncurryFinTwo g x = g (x 0) (x 1) := by
  rfl

theorem uncurryFinTwo_finTwoPair {X₁ X₂ : Type u} (g : X₁ → X₂ → Ω) (x₁ : X₁) (x₂ : X₂) :
    uncurryFinTwo g
      (finTwoPair (X := Fin.cases (motive := fun _ ↦ Type u) X₁ (fun _ ↦ X₂)) x₁ x₂) =
      g x₁ x₂ := by
  rfl

/-- Transport of pure Nash equilibria across a player-index equivalence `e : ι ≃ ι'`. -/
theorem isNashEquilibrium_comp_piCongrLeft'_symm_iff {ι ι' : Type*} [DecidableEq ι]
    [DecidableEq ι'] {X : ι → Type*} (e : ι ≃ ι') {u : ι → (∀ i : ι, X i) → ℝ}
    {y : ∀ j : ι', X (e.symm j)} :
    IsNashEquilibrium (fun j y' ↦ u (e.symm j) ((Equiv.piCongrLeft' X e).symm y')) y ↔
      IsNashEquilibrium u ((Equiv.piCongrLeft' X e).symm y) := by
  rw [isNashEquilibrium_iff, isNashEquilibrium_iff]
  constructor
  · intro hy i z
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    rw [← Function.piCongrLeft'_symm_update X e y j z]
    exact hy j z
  · intro hx j z
    rw [Function.piCongrLeft'_symm_update X e y j z]
    exact hx (e.symm j) z

/-- Transport of preference Nash equilibria across a player-index equivalence `e : ι ≃ ι'`. -/
theorem isNashEquilibriumPref_comp_piCongrLeft'_symm_iff {ι ι' : Type*} [DecidableEq ι]
    [DecidableEq ι'] {X : ι → Type*} (e : ι ≃ ι') {g : (∀ i : ι, X i) → Ω}
    {pref : ι → LinearOrder Ω} {y : ∀ j : ι', X (e.symm j)} :
    IsNashEquilibriumPref (g ∘ (Equiv.piCongrLeft' X e).symm) (fun j ↦ pref (e.symm j)) y ↔
      IsNashEquilibriumPref g pref ((Equiv.piCongrLeft' X e).symm y) := by
  rw [isNashEquilibriumPref_iff, isNashEquilibriumPref_iff]
  constructor
  · intro hy i z
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    simpa only [Function.comp_apply, Function.piCongrLeft'_symm_update] using hy j z
  · intro hx j z
    simpa only [Function.comp_apply, Function.piCongrLeft'_symm_update] using hx (e.symm j) z

/-- Nash-solvability is invariant under player-index equivalences `e : ι ≃ ι'`. -/
theorem isNashSolvable_comp_piCongrLeft'_symm_iff {ι ι' : Type*} [DecidableEq ι]
    [DecidableEq ι'] {X : ι → Type*} (e : ι ≃ ι') {g : (∀ i : ι, X i) → Ω} :
    IsNashSolvable (g ∘ (Equiv.piCongrLeft' X e).symm) ↔ IsNashSolvable g := by
  rw [isNashSolvable_iff, isNashSolvable_iff]
  constructor
  · intro hsol u
    obtain ⟨y, hy⟩ := hsol (fun j ω ↦ u (e.symm j) ω)
    exact ⟨(Equiv.piCongrLeft' X e).symm y,
      (isNashEquilibrium_comp_piCongrLeft'_symm_iff e).mp hy⟩
  · intro hsol u'
    obtain ⟨x, hx⟩ := hsol (fun i ω ↦ u' (e i) ω)
    refine ⟨Equiv.piCongrLeft' X e x, ?_⟩
    have hx' : IsNashEquilibrium (fun i z ↦ u' (e i) (g z))
        ((Equiv.piCongrLeft' X e).symm (Equiv.piCongrLeft' X e x)) := by
      rwa [Equiv.symm_apply_apply]
    have hy := (isNashEquilibrium_comp_piCongrLeft'_symm_iff e).mpr hx'
    simpa only [Equiv.apply_symm_apply, Function.comp_apply] using hy

/-- Pairing strategies on any two-element player index type `e : ι ≃ Fin 2` into `∀ i : ι, X i`. -/
def equivFinTwoPair {ι : Type*} {X : ι → Type*} (e : ι ≃ Fin 2)
    (x₀ : X (e.symm 0)) (x₁ : X (e.symm 1)) : ∀ i : ι, X i :=
  (Equiv.piCongrLeft' X e).symm (finTwoPair x₀ x₁)

/-- Definitional equality for `equivFinTwoPair`. -/
theorem equivFinTwoPair_def {ι : Type*} {X : ι → Type*} (e : ι ≃ Fin 2)
    (x₀ : X (e.symm 0)) (x₁ : X (e.symm 1)) :
    equivFinTwoPair e x₀ x₁ = (Equiv.piCongrLeft' X e).symm (finTwoPair x₀ x₁) := by
  rfl

@[simp]
theorem equivFinTwoPair_symm_zero {ι : Type*} {X : ι → Type*} (e : ι ≃ Fin 2)
    (x₀ : X (e.symm 0)) (x₁ : X (e.symm 1)) :
    equivFinTwoPair e x₀ x₁ (e.symm 0) = x₀ := by
  change Equiv.piCongrLeft' X e ((Equiv.piCongrLeft' X e).symm (finTwoPair x₀ x₁)) 0 = x₀
  simp only [Equiv.apply_symm_apply, finTwoPair_zero]

@[simp]
theorem equivFinTwoPair_symm_one {ι : Type*} {X : ι → Type*} (e : ι ≃ Fin 2)
    (x₀ : X (e.symm 0)) (x₁ : X (e.symm 1)) :
    equivFinTwoPair e x₀ x₁ (e.symm 1) = x₁ := by
  change Equiv.piCongrLeft' X e ((Equiv.piCongrLeft' X e).symm (finTwoPair x₀ x₁)) 1 = x₁
  simp only [Equiv.apply_symm_apply, finTwoPair_one]

theorem equivFinTwoPair_eta {ι : Type*} {X : ι → Type*} (e : ι ≃ Fin 2)
    (x : ∀ i : ι, X i) :
    equivFinTwoPair e (x (e.symm 0)) (x (e.symm 1)) = x := by
  change (Equiv.piCongrLeft' X e).symm
    (finTwoPair (Equiv.piCongrLeft' X e x 0) (Equiv.piCongrLeft' X e x 1)) = x
  rw [finTwoPair_eta, Equiv.symm_apply_apply]

end TwoPlayerProfileBridges

section GurvichEquivalence

variable {X₁ X₂ Ω : Type*}

private def ltLex [DecidableEq Ω] (L : LinearOrder Ω) (R₁ R₂ : Finset Ω) : Prop :=
  ∃ ω ∈ R₂ \ R₁, ∀ ω' ∈ R₁ \ R₂, L.lt ω ω'

private theorem ltLex_irrefl [DecidableEq Ω] (L : LinearOrder Ω) (R : Finset Ω) :
    ¬ ltLex L R R := by
  rintro ⟨ω, hω, _⟩
  rw [Finset.sdiff_self] at hω
  exact Finset.notMem_empty ω hω

private theorem ltLex_trans [DecidableEq Ω] (L : LinearOrder Ω) {R₁ R₂ R₃ : Finset Ω}
    (h₁₂ : ltLex L R₁ R₂) (h₂₃ : ltLex L R₂ R₃) : ltLex L R₁ R₃ := by
  obtain ⟨a, ha, ha_lt⟩ := h₁₂
  obtain ⟨b, hb, hb_lt⟩ := h₂₃
  rw [Finset.mem_sdiff] at ha hb
  rcases ha with ⟨ha₂, ha₁⟩
  rcases hb with ⟨hb₃, hb₂⟩
  have hab_ne : a ≠ b := fun heq ↦ hb₂ (heq ▸ ha₂)
  rcases L.le_total a b with hab_le | hba_le
  · have hab : L.lt a b := (L.lt_iff_le_not_ge a b).mpr
      ⟨hab_le, fun hba ↦ hab_ne (L.le_antisymm a b hab_le hba)⟩
    have ha₃ : a ∈ R₃ := by
      by_contra ha₃
      exact @lt_asymm _ L.toPreorder a b hab (hb_lt a (Finset.mem_sdiff.mpr ⟨ha₂, ha₃⟩))
    refine ⟨a, Finset.mem_sdiff.mpr ⟨ha₃, ha₁⟩, fun x hx ↦ ?_⟩
    rw [Finset.mem_sdiff] at hx
    by_cases hx₂ : x ∈ R₂
    · exact @lt_trans _ L.toPreorder a b x hab (hb_lt x (Finset.mem_sdiff.mpr ⟨hx₂, hx.2⟩))
    · exact ha_lt x (Finset.mem_sdiff.mpr ⟨hx.1, hx₂⟩)
  · have hba : L.lt b a := (L.lt_iff_le_not_ge b a).mpr
      ⟨hba_le, fun hab ↦ hab_ne (L.le_antisymm b a hba_le hab).symm⟩
    have hb₁ : b ∉ R₁ := fun hb₁ ↦
      @lt_asymm _ L.toPreorder b a hba (ha_lt b (Finset.mem_sdiff.mpr ⟨hb₁, hb₂⟩))
    refine ⟨b, Finset.mem_sdiff.mpr ⟨hb₃, hb₁⟩, fun x hx ↦ ?_⟩
    rw [Finset.mem_sdiff] at hx
    by_cases hx₂ : x ∈ R₂
    · exact hb_lt x (Finset.mem_sdiff.mpr ⟨hx₂, hx.2⟩)
    · exact @lt_trans _ L.toPreorder b a x hba (ha_lt x (Finset.mem_sdiff.mpr ⟨hx.1, hx₂⟩))

private theorem exists_minimal_of_irrefl_trans {α : Type*} (r : α → α → Prop)
    (hirrefl : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    {s : Finset α} (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, ¬ r x m := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih ht
      by_cases ham : r a m
      · refine ⟨a, Finset.mem_cons_self a t, fun x hx hxa ↦ ?_⟩
        rcases Finset.mem_cons.mp hx with rfl | hxt
        · exact hirrefl x hxa
        · exact hmin x hxt (htrans x a m hxa ham)
      · refine ⟨m, Finset.mem_cons_of_mem hm, fun x hx hxm ↦ ?_⟩
        rcases Finset.mem_cons.mp hx with rfl | hxt
        · exact ham hxm
        · exact hmin x hxt hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦
        (Finset.mem_singleton.mp hx) ▸ hirrefl a⟩

private theorem exists_max_of_linearOrder {α : Type*} (L : LinearOrder α)
    {s : Finset α} (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, L.le x m := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih ht
      rcases L.le_total a m with ham | hma
      · refine ⟨m, Finset.mem_cons_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_cons.mp hx with rfl | hxt
        · exact ham
        · exact hmax x hxt
      · refine ⟨a, Finset.mem_cons_self a t, fun x hx ↦ ?_⟩
        rcases Finset.mem_cons.mp hx with rfl | hxt
        · exact L.le_refl x
        · exact L.le_trans x m a (hmax x hxt) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦
        (Finset.mem_singleton.mp hx) ▸ L.le_refl a⟩

/-- Gurvich (1975) and Danilov–Sotskov (2002): every tight two-person game form on finite nonempty
strategy spaces admits a pure Nash equilibrium for every pair of strict linear preference orders. -/
theorem exists_isNashEquilibriumTwo_of_isTightTwo [Finite X₁] [Nonempty X₁]
    [Finite X₂] [Nonempty X₂] {g : X₁ → X₂ → Ω} (hg : IsTightTwo g)
    (L₁ L₂ : LinearOrder Ω) :
    ∃ (x₁ : X₁) (x₂ : X₂), IsNashEquilibriumTwo g L₁ L₂ x₁ x₂ := by
  classical
  let _ : Fintype X₁ := Fintype.ofFinite X₁
  let _ : Fintype X₂ := Fintype.ofFinite X₂
  let rowRange : X₁ → Finset Ω := fun x₁ ↦ Finset.univ.image (g x₁)
  have hrow_ne : (Finset.univ.image rowRange).Nonempty :=
    ⟨rowRange (Classical.arbitrary X₁), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨Rstar, hRstar_mem, hRstar_min⟩ :=
    exists_minimal_of_irrefl_trans (ltLex L₁) (ltLex_irrefl L₁)
      (fun _ _ _ ↦ ltLex_trans L₁) hrow_ne
  obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp hRstar_mem
  have hx₁_ne : (rowRange x₁).Nonempty :=
    ⟨g x₁ (Classical.arbitrary X₂), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨ωstar, hωstar_mem, hωstar_max⟩ := exists_max_of_linearOrder L₂ hx₁_ne
  obtain ⟨x₂, -, hx₂_eq⟩ := Finset.mem_image.mp hωstar_mem
  by_cases hne : ∃ y₂ : X₂, g x₁ y₂ = ωstar ∧ ∀ y₁ : X₁, L₁.le (g y₁ y₂) ωstar
  · obtain ⟨y₂, hy₂_eq, hy₂_max⟩ := hne
    refine ⟨x₁, y₂, fun y₁ ↦ hy₂_eq ▸ hy₂_max y₁, fun y₂' ↦ ?_⟩
    rw [hy₂_eq]
    exact hωstar_max (g x₁ y₂') (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · push Not at hne
    let B : Set Ω := {ω | (ω ∈ rowRange x₁ ∧ ω ≠ ωstar) ∨ L₁.lt ωstar ω}
    have hno_col : ¬ ∃ y₂ : X₂, ∀ y₁ : X₁, g y₁ y₂ ∉ B := by
      rintro ⟨y₂, hy₂⟩
      by_cases hy₂_eq : g x₁ y₂ = ωstar
      · obtain ⟨y₁, hy₁_not⟩ := hne y₂ hy₂_eq
        have hy₁_lt : L₁.lt ωstar (g y₁ y₂) :=
          (L₁.lt_iff_le_not_ge ωstar (g y₁ y₂)).mpr
            ⟨(L₁.le_total (g y₁ y₂) ωstar).resolve_left hy₁_not, hy₁_not⟩
        exact hy₂ y₁ (Or.inr hy₁_lt)
      · exact hy₂ x₁ (Or.inl ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hy₂_eq⟩)
    obtain ⟨x₁', hx₁'⟩ := (hg B).resolve_right hno_col
    have hlt : ltLex L₁ (rowRange x₁') (rowRange x₁) := by
      have hωstar_not_mem : ωstar ∉ rowRange x₁' := by
        intro hmem
        obtain ⟨y₂, -, hy₂⟩ := Finset.mem_image.mp hmem
        have hmemB : ωstar ∈ B := hy₂ ▸ hx₁' y₂
        rcases hmemB with ⟨_, hne'⟩ | hlt'
        · exact hne' rfl
        · exact @lt_irrefl _ L₁.toPreorder ωstar hlt'
      refine ⟨ωstar, Finset.mem_sdiff.mpr ⟨hωstar_mem, hωstar_not_mem⟩, fun ω' hω' ↦ ?_⟩
      rw [Finset.mem_sdiff] at hω'
      obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.mp hω'.1
      rcases hx₁' y₂ with ⟨hmem1, _⟩ | hlt1
      · exact (hω'.2 hmem1).elim
      · exact hlt1
    exact (hRstar_min (rowRange x₁') (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hlt).elim

/-- Every tight two-person game form on finite nonempty strategy spaces is zero-sum saddle-point
solvable. -/
theorem isZeroSumSolvableTwo_of_isTightTwo [Finite X₁] [Nonempty X₁]
    [Finite X₂] [Nonempty X₂] {g : X₁ → X₂ → Ω} (hg : IsTightTwo g) :
    IsZeroSumSolvableTwo g := by
  classical
  intro u
  let uc : X₁ × X₂ → Ω := fun p ↦ g p.1 p.2
  let _ : Finite (Set.range uc) :=
    Finite.of_surjective (fun p : X₁ × X₂ ↦ (⟨uc p, p, rfl⟩ : Set.range uc))
      fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩
  let _ : Fintype (Set.range uc) := Fintype.ofFinite (Set.range uc)
  let gRange : X₁ → X₂ → Set.range uc := fun x₁ x₂ ↦ ⟨g x₁ x₂, ⟨(x₁, x₂), rfl⟩⟩
  have hgRange : IsTightTwo gRange := by
    intro A'
    rcases hg (Subtype.val '' A') with ⟨x₁, hx₁⟩ | ⟨x₂, hx₂⟩
    · exact Or.inl ⟨x₁, fun x₂ ↦ Subtype.val_injective.mem_set_image.mp (hx₁ x₂)⟩
    · exact Or.inr ⟨x₂, fun x₁ hmem ↦ hx₂ x₁ ⟨_, hmem, rfl⟩⟩
  let e := Fintype.equivFin (Set.range uc)
  let base : LinearOrder (Set.range uc) := LinearOrder.lift' e e.injective
  obtain ⟨x₁, x₂, h₁, h₂⟩ := exists_isNashEquilibriumTwo_of_isTightTwo hgRange
    (tieBreakLinearOrder base (fun z ↦ u z.val))
    (tieBreakLinearOrder base (fun z ↦ -u z.val))
  exact ⟨x₁, x₂,
    fun x₁' ↦ le_of_tieBreakLinearOrder_le (f := fun z : Set.range uc ↦ u z.val) (h₁ x₁'),
    fun x₂' ↦ neg_le_neg_iff.mp
      (le_of_tieBreakLinearOrder_le (f := fun z : Set.range uc ↦ -u z.val) (h₂ x₂'))⟩

/-- Tightness and pure-strategy zero-sum solvability are equivalent for finite nonempty two-person
game forms (Edmonds and Fulkerson, 1970; Gurvich, 1975). -/
theorem isTightTwo_iff_isZeroSumSolvableTwo [Finite X₁] [Nonempty X₁]
    [Finite X₂] [Nonempty X₂] {g : X₁ → X₂ → Ω} :
    IsTightTwo g ↔ IsZeroSumSolvableTwo g :=
  ⟨isZeroSumSolvableTwo_of_isTightTwo, isTightTwo_of_isZeroSumSolvableTwo⟩

/-- Every tight two-person game form over `Fin 2` on finite nonempty strategy sets is Nash-solvable
over real payoffs (Gurvich, 1975, 1989). -/
theorem isNashSolvable_of_isTightTwo {X : Fin 2 → Type*} [Finite (X 0)] [Nonempty (X 0)]
    [Finite (X 1)] [Nonempty (X 1)] {g : (∀ i : Fin 2, X i) → Ω}
    (hg : IsTightTwo (fun x₀ x₁ ↦ g (finTwoPair x₀ x₁))) :
    IsNashSolvable g := by
  have : ∀ i : Fin 2, Finite (X i) := fun i ↦ by fin_cases i <;> assumption
  let _ : Finite (Set.range g) :=
    Finite.of_surjective (fun x : ∀ i : Fin 2, X i ↦ (⟨g x, x, rfl⟩ : Set.range g))
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let gRange : (∀ i : Fin 2, X i) → Set.range g := fun x ↦ ⟨g x, x, rfl⟩
  have hgRange : IsTightTwo (fun x₀ x₁ ↦ gRange (finTwoPair x₀ x₁)) := by
    intro A'
    rcases hg (Subtype.val '' A') with ⟨x₀, hx₀⟩ | ⟨x₁, hx₁⟩
    · exact Or.inl ⟨x₀, fun x₁ ↦ Subtype.val_injective.mem_set_image.mp (hx₀ x₁)⟩
    · exact Or.inr ⟨x₁, fun x₀ hmem ↦ hx₁ x₀ ⟨_, hmem, rfl⟩⟩
  have hsolRange : IsNashSolvable gRange := by
    rw [isNashSolvable_iff_forall_linearOrder]
    intro pref
    obtain ⟨x₀, x₁, hne⟩ := exists_isNashEquilibriumTwo_of_isTightTwo hgRange (pref 0) (pref 1)
    exact ⟨finTwoPair x₀ x₁, isNashEquilibriumPref_finTwoPair_iff.mpr hne⟩
  exact isNashSolvable_map_outcomes Subtype.val hsolRange

/-- Nash-solvability of a two-person game form over `Fin 2` implies pure-strategy zero-sum
saddle-point solvability (with no finiteness assumptions). -/
theorem isZeroSumSolvableTwo_of_isNashSolvable {X : Fin 2 → Type*} {g : (∀ i : Fin 2, X i) → Ω}
    (hg : IsNashSolvable g) :
    IsZeroSumSolvableTwo (fun x₀ x₁ ↦ g (finTwoPair x₀ x₁)) := by
  rw [isNashSolvable_iff] at hg
  intro u
  obtain ⟨x, hx⟩ := hg (Fin.cases (motive := fun _ ↦ Ω → ℝ) u (fun _ ↦ -u))
  rw [isNashEquilibrium_iff] at hx
  refine ⟨x 0, x 1, fun x₀' ↦ ?_, fun x₁' ↦ ?_⟩
  · have h₀ := hx 0 x₀'
    rw [← finTwoPair_eta x, update_finTwoPair_zero] at h₀
    exact h₀
  · have h₁ := hx 1 x₁'
    rw [← finTwoPair_eta x, update_finTwoPair_one] at h₁
    exact neg_le_neg_iff.mp h₁

/-- Gurvich (1989): a two-person game form on finite nonempty strategy sets is tight if and only if
it is Nash-solvable. -/
theorem isTightTwo_iff_isNashSolvable {X : Fin 2 → Type*} [Finite (X 0)] [Nonempty (X 0)]
    [Finite (X 1)] [Nonempty (X 1)] {g : (∀ i : Fin 2, X i) → Ω} :
    IsTightTwo (fun x₀ x₁ ↦ g (finTwoPair x₀ x₁)) ↔ IsNashSolvable g :=
  ⟨isNashSolvable_of_isTightTwo,
    fun hg ↦ isTightTwo_of_isZeroSumSolvableTwo (isZeroSumSolvableTwo_of_isNashSolvable hg)⟩

/-- Gurvich (1989): a two-person game form on finite nonempty strategy sets is zero-sum
saddle-point solvable if and only if it is Nash-solvable. -/
theorem isZeroSumSolvableTwo_iff_isNashSolvable {X : Fin 2 → Type*} [Finite (X 0)]
    [Nonempty (X 0)] [Finite (X 1)] [Nonempty (X 1)] {g : (∀ i : Fin 2, X i) → Ω} :
    IsZeroSumSolvableTwo (fun x₀ x₁ ↦ g (finTwoPair x₀ x₁)) ↔ IsNashSolvable g :=
  ⟨fun h ↦ isNashSolvable_of_isTightTwo (isTightTwo_of_isZeroSumSolvableTwo h),
    isZeroSumSolvableTwo_of_isNashSolvable⟩

/-- Equivalence of tightness and Nash-solvability for a two-element player index type
`e : ι ≃ Fin 2`. -/
theorem isTightTwo_iff_isNashSolvable_of_equiv {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (e : ι ≃ Fin 2) [Finite (X (e.symm 0))] [Nonempty (X (e.symm 0))]
    [Finite (X (e.symm 1))] [Nonempty (X (e.symm 1))] {g : (∀ i : ι, X i) → Ω} :
    IsTightTwo (fun x₀ x₁ ↦ g (equivFinTwoPair e x₀ x₁)) ↔ IsNashSolvable g :=
  isTightTwo_iff_isNashSolvable.trans (isNashSolvable_comp_piCongrLeft'_symm_iff e)

end GurvichEquivalence

section ConcreteWitnessesAndSharpness

/-- Three-outcome $2 \times 2$ sequential game form: row `0` yields outcome `0`, while row `1`
lets player `1` select between outcomes `1` and `2`. -/
def sequentialTwoGameForm (x : Fin 2 → Fin 2) : Fin 3 :=
  if x 0 = 0 then 0 else if x 1 = 0 then 1 else 2

/-- Definitional equality for `sequentialTwoGameForm`. -/
theorem sequentialTwoGameForm_def :
    sequentialTwoGameForm = fun x ↦ if x 0 = 0 then (0 : Fin 3) else if x 1 = 0 then 1 else 2 := by
  rfl

@[simp, grind =]
theorem sequentialTwoGameForm_apply (x : Fin 2 → Fin 2) :
    sequentialTwoGameForm x = if x 0 = 0 then (0 : Fin 3) else if x 1 = 0 then 1 else 2 := by
  rfl

/-- `sequentialTwoGameForm` attains all three outcomes in `Fin 3`. -/
theorem surjective_sequentialTwoGameForm : Function.Surjective sequentialTwoGameForm := by
  intro ω
  fin_cases ω
  · exact ⟨finTwoPair 0 0, rfl⟩
  · exact ⟨finTwoPair 1 0, rfl⟩
  · exact ⟨finTwoPair 1 1, rfl⟩

/-- `sequentialTwoGameForm` is tight. -/
theorem isTightTwo_sequentialTwoGameForm :
    IsTightTwo (fun x₀ x₁ ↦ sequentialTwoGameForm (finTwoPair x₀ x₁)) := by
  intro A
  by_cases h0 : (0 : Fin 3) ∈ A
  · exact Or.inl ⟨0, fun x₁ ↦ h0⟩
  · by_cases h1 : (1 : Fin 3) ∈ A
    · by_cases h2 : (2 : Fin 3) ∈ A
      · refine Or.inl ⟨1, fun x₁ ↦ ?_⟩
        fin_cases x₁
        · exact h1
        · exact h2
      · refine Or.inr ⟨1, fun x₀ ↦ ?_⟩
        fin_cases x₀
        · exact h0
        · exact h2
    · refine Or.inr ⟨0, fun x₀ ↦ ?_⟩
      fin_cases x₀
      · exact h0
      · exact h1

/-- `sequentialTwoGameForm` is Nash-solvable. -/
theorem isNashSolvable_sequentialTwoGameForm : IsNashSolvable sequentialTwoGameForm :=
  isNashSolvable_of_isTightTwo isTightTwo_sequentialTwoGameForm

/-- Free $2 \times 2$ bijection game form assigning each profile `(x 0, x 1)` to its distinct cell
outcome in `Fin 2 × Fin 2`. -/
def freeTwoByTwoGameForm (x : Fin 2 → Fin 2) : Fin 2 × Fin 2 :=
  (x 0, x 1)

/-- Definitional equality for `freeTwoByTwoGameForm`. -/
theorem freeTwoByTwoGameForm_def :
    freeTwoByTwoGameForm = fun x : Fin 2 → Fin 2 ↦ (x 0, x 1) := by
  rfl

@[simp, grind =]
theorem freeTwoByTwoGameForm_apply (x : Fin 2 → Fin 2) :
    freeTwoByTwoGameForm x = (x 0, x 1) := by
  rfl

/-- `freeTwoByTwoGameForm` is a bijection between `Fin 2 → Fin 2` and `Fin 2 × Fin 2`. -/
theorem bijective_freeTwoByTwoGameForm : Function.Bijective freeTwoByTwoGameForm := by
  refine ⟨fun x y hxy ↦ ?_, fun ⟨a, b⟩ ↦ ⟨finTwoPair a b, rfl⟩⟩
  have h0 : x 0 = y 0 := congrArg Prod.fst hxy
  have h1 : x 1 = y 1 := congrArg Prod.snd hxy
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Two-outcome $2 \times 2$ Matching Pennies parity game form, obtained by merging the diagonal
and off-diagonal outcomes of `freeTwoByTwoGameForm`. -/
def matchingPenniesGameForm (x : Fin 2 → Fin 2) : Fin 2 :=
  if x 0 = x 1 then 0 else 1

/-- Definitional equality for `matchingPenniesGameForm`. -/
theorem matchingPenniesGameForm_def :
    matchingPenniesGameForm = fun x : Fin 2 → Fin 2 ↦ if x 0 = x 1 then (0 : Fin 2) else 1 := by
  rfl

@[simp, grind =]
theorem matchingPenniesGameForm_apply (x : Fin 2 → Fin 2) :
    matchingPenniesGameForm x = if x 0 = x 1 then (0 : Fin 2) else 1 := by
  rfl

/-- `matchingPenniesGameForm` is NOT tight (witnessed by the singleton outcome set `{0}`). -/
theorem not_isTightTwo_matchingPenniesGameForm :
    ¬ IsTightTwo (fun x₀ x₁ ↦ matchingPenniesGameForm (finTwoPair x₀ x₁)) := by
  intro hg
  rcases hg {0} with ⟨x₀, hx₀⟩ | ⟨x₁, hx₁⟩
  · fin_cases x₀
    · exact absurd (hx₀ 1) (by decide)
    · exact absurd (hx₀ 0) (by decide)
  · fin_cases x₁
    · exact hx₁ 0 rfl
    · exact hx₁ 1 rfl

/-- `matchingPenniesGameForm` is NOT Nash-solvable. -/
theorem not_isNashSolvable_matchingPenniesGameForm :
    ¬ IsNashSolvable matchingPenniesGameForm :=
  mt isTightTwo_iff_isNashSolvable.mpr not_isTightTwo_matchingPenniesGameForm

/-- The $2 \times 2$ bijection game form `freeTwoByTwoGameForm` is NOT tight. -/
theorem not_isTightTwo_freeTwoByTwoGameForm :
    ¬ IsTightTwo (fun x₀ x₁ ↦ freeTwoByTwoGameForm (finTwoPair x₀ x₁)) := by
  intro hg
  have hmerged : IsTightTwo (fun x₀ x₁ ↦ matchingPenniesGameForm (finTwoPair x₀ x₁)) :=
    hg.map_outcomes (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (0 : Fin 2) else 1)
  exact not_isTightTwo_matchingPenniesGameForm hmerged

/-- The $2 \times 2$ bijection game form `freeTwoByTwoGameForm` is NOT Nash-solvable. -/
theorem not_isNashSolvable_freeTwoByTwoGameForm :
    ¬ IsNashSolvable freeTwoByTwoGameForm :=
  mt isTightTwo_iff_isNashSolvable.mpr not_isTightTwo_freeTwoByTwoGameForm

end ConcreteWitnessesAndSharpness

end GameTheory
