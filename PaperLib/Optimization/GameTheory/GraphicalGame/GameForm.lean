module

public import PaperLib.Optimization.GameTheory.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Strategic Game Forms, Preference Equilibria, Tie-Breaking, and Outcome Merging

This module develops outcome-valued strategic game forms `g : (∀ j, X j) → Ω` over arbitrary
player index types `ι`, strategy types `X : ι → Type*`, and outcome types `Ω` under standard Lean
axioms:

1. **Preference Nash equilibria and Nash-solvability**: pure Nash equilibria under strict linear
   preference profiles (`GameTheory.IsNashEquilibriumPref`) and Nash-solvability over real payoffs
   (`GameTheory.IsNashSolvable`).
2. **Order-rank utilities and tie-breaking**: finite order-rank embeddings (`GameTheory.orderRank`,
   `GameTheory.prefUtility`), lexicographic tie-breaking of real payoffs
   (`GameTheory.tieBreakLinearOrder`), equivalence between real-payoff Nash-solvability and
   preference Nash-solvability (`GameTheory.isNashSolvable_iff_forall_linearOrder`), and
   arbitrarily small tie-free perturbations preserving absence of pure Nash equilibria
   (`GameTheory.exists_tieFree_perturbation_ne_free`).
3. **Outcome merging and bijections**: preservation of pure Nash equilibria and Nash-solvability
   under outcome maps (`GameTheory.isNashEquilibrium_map_outcomes`,
   `GameTheory.isNashEquilibriumPref_of_monotone_map`, `GameTheory.isNashSolvable_map_outcomes`)
   and transport of linear orders across outcome equivalences (`GameTheory.transferLinearOrder`,
   `GameTheory.isNashEquilibriumPref_congr`).

## Main declarations

- `GameTheory.IsNashEquilibriumPref`, `GameTheory.IsNashSolvable`
- `GameTheory.orderRank`, `GameTheory.prefUtility`, `GameTheory.tieBreakLinearOrder`
- `GameTheory.isNashEquilibrium_of_tieBreakLinearOrder`,
  `GameTheory.isNashSolvable_iff_forall_linearOrder`,
  `GameTheory.exists_tieFree_perturbation_ne_free`
- `GameTheory.isNashEquilibrium_map_outcomes`,
  `GameTheory.isNashEquilibriumPref_of_monotone_map`, `GameTheory.isNashSolvable_map_outcomes`,
  `GameTheory.transferLinearOrder`, `GameTheory.isNashEquilibriumPref_congr`

- Gurvich (1975), *USSR Comput. Math. Math. Phys.* 15(2), 74–87; Gurvich (1989), *Soviet Math.
  Dokl.* 38(3), 597–602; Danilov and Sotskov (2002), *Social Choice Mechanisms*, Springer

## References

* Bogdan Butyrin, Vladimir Gurvich, Anton Lutsenko, Mariya Naumova, Maxim Peskin, *A
  counterexample to conjecture "Catch 22"*, arXiv:2406.14587 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function

namespace GameTheory

section StrategicGameForms

variable {ι : Type*} {X : ι → Type*} {Ω Ω' : Type*}

/-- A strategy profile `x` is a pure Nash equilibrium of the game form `g` under strict linear
preference orders `pref` if no player `i` can strictly improve their realized outcome by a
unilateral deviation. -/
def IsNashEquilibriumPref [DecidableEq ι] (g : (∀ j, X j) → Ω) (pref : ι → LinearOrder Ω)
    (x : ∀ j, X j) : Prop :=
  ∀ i (y : X i), (pref i).le (g (Function.update x i y)) (g x)

/-- Definitional equality for `IsNashEquilibriumPref`. -/
theorem isNashEquilibriumPref_def [DecidableEq ι] (g : (∀ j, X j) → Ω)
    (pref : ι → LinearOrder Ω) (x : ∀ j, X j) :
    IsNashEquilibriumPref g pref x =
      (∀ i (y : X i), (pref i).le (g (Function.update x i y)) (g x)) := by
  rfl

/-- Logical characterization of `IsNashEquilibriumPref`. -/
@[simp, grind =]
theorem isNashEquilibriumPref_iff [DecidableEq ι] {g : (∀ j, X j) → Ω}
    {pref : ι → LinearOrder Ω} {x : ∀ j, X j} :
    IsNashEquilibriumPref g pref x ↔
      ∀ i (y : X i), (pref i).le (g (Function.update x i y)) (g x) :=
  Iff.rfl

/-- A game form `g : (∀ j, X j) → Ω` is Nash-solvable if `(g, u)` admits a pure Nash equilibrium
for every real payoff function `u : ι → Ω → ℝ`. -/
def IsNashSolvable [DecidableEq ι] (g : (∀ j, X j) → Ω) : Prop :=
  ∀ u : ι → Ω → ℝ, ∃ x : ∀ j, X j, IsNashEquilibrium (fun i y ↦ u i (g y)) x

/-- Definitional equality for `IsNashSolvable`. -/
theorem isNashSolvable_def [DecidableEq ι] (g : (∀ j, X j) → Ω) :
    IsNashSolvable g =
      (∀ u : ι → Ω → ℝ, ∃ x : ∀ j, X j, IsNashEquilibrium (fun i y ↦ u i (g y)) x) := by
  rfl

/-- Logical characterization of `IsNashSolvable`. -/
@[grind =]
theorem isNashSolvable_iff [DecidableEq ι] {g : (∀ j, X j) → Ω} :
    IsNashSolvable g ↔
      ∀ u : ι → Ω → ℝ, ∃ x : ∀ j, X j, IsNashEquilibrium (fun i y ↦ u i (g y)) x :=
  Iff.rfl

/-- Number of elements strictly below `ω` in a finite linear order `L`. -/
def orderRank [Fintype Ω] (L : LinearOrder Ω) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun ω' ↦ L.lt ω' ω).card

/-- Definitional equality for `orderRank`. -/
theorem orderRank_def [Fintype Ω] (L : LinearOrder Ω) :
    orderRank L = fun ω ↦ (Finset.univ.filter fun ω' ↦ L.lt ω' ω).card := by
  rfl

/-- Every `orderRank L ω` is bounded by `Fintype.card Ω`. -/
theorem orderRank_le_card [Fintype Ω] (L : LinearOrder Ω) (ω : Ω) :
    orderRank L ω ≤ Fintype.card Ω := by
  simpa only [orderRank, Finset.card_univ] using
    Finset.card_filter_le Finset.univ (fun ω' ↦ L.lt ω' ω)

/-- `orderRank L` strictly preserves and reflects a finite linear order `L`. -/
theorem orderRank_le_iff [Fintype Ω] (L : LinearOrder Ω) {ω₁ ω₂ : Ω} :
    orderRank L ω₁ ≤ orderRank L ω₂ ↔ L.le ω₁ ω₂ := by
  let _ := L
  constructor
  · intro hle
    by_contra hnot
    have hlt : ω₂ < ω₁ := lt_of_not_ge hnot
    have hsub : (Finset.univ.filter fun ω' ↦ ω' < ω₂) ⊂
        (Finset.univ.filter fun ω' ↦ ω' < ω₁) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨ω₂, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
      · intro ω' hω'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω' ⊢
        exact lt_trans hω' hlt
    exact Nat.not_lt_of_ge hle (Finset.card_lt_card hsub)
  · intro hle
    refine Finset.card_le_card fun ω' hω' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω' ⊢
    exact lt_of_lt_of_le hω' hle

/-- Strict-inequality reflection and preservation for `orderRank L`. -/
theorem orderRank_lt_iff [Fintype Ω] (L : LinearOrder Ω) {ω₁ ω₂ : Ω} :
    orderRank L ω₁ < orderRank L ω₂ ↔ L.lt ω₁ ω₂ := by
  rw [← not_le, orderRank_le_iff, L.lt_iff_le_not_ge]
  exact ⟨fun h ↦ ⟨(L.le_total ω₁ ω₂).resolve_right h, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- `orderRank L` is injective on a finite type `Ω`. -/
theorem orderRank_injective [Fintype Ω] (L : LinearOrder Ω) :
    Function.Injective (orderRank L) := by
  intro ω₁ ω₂ heq
  exact L.le_antisymm ω₁ ω₂
    ((orderRank_le_iff L).mp (le_of_eq heq))
    ((orderRank_le_iff L).mp (le_of_eq heq.symm))

/-- Real-valued utility realization of a preference profile `pref` on a finite outcome set. -/
def prefUtility [Fintype Ω] (pref : ι → LinearOrder Ω) (i : ι) (ω : Ω) : ℝ :=
  (orderRank (pref i) ω : ℝ)

/-- Definitional equality for `prefUtility`. -/
theorem prefUtility_def [Fintype Ω] (pref : ι → LinearOrder Ω) :
    prefUtility pref = fun i ω ↦ (orderRank (pref i) ω : ℝ) := by
  rfl

@[simp]
theorem prefUtility_le_iff [Fintype Ω] (pref : ι → LinearOrder Ω) (i : ι) {ω₁ ω₂ : Ω} :
    prefUtility pref i ω₁ ≤ prefUtility pref i ω₂ ↔ (pref i).le ω₁ ω₂ := by
  simp only [prefUtility, Nat.cast_le, orderRank_le_iff]

@[simp]
theorem prefUtility_lt_iff [Fintype Ω] (pref : ι → LinearOrder Ω) (i : ι) {ω₁ ω₂ : Ω} :
    prefUtility pref i ω₁ < prefUtility pref i ω₂ ↔ (pref i).lt ω₁ ω₂ := by
  simp only [prefUtility, Nat.cast_lt, orderRank_lt_iff]

/-- `IsNashEquilibriumPref` coincides with `GameTheory.IsNashEquilibrium` under `prefUtility`. -/
theorem isNashEquilibriumPref_iff_isNashEquilibrium [DecidableEq ι] [Fintype Ω]
    {g : (∀ j, X j) → Ω} {pref : ι → LinearOrder Ω} {x : ∀ j, X j} :
    IsNashEquilibriumPref g pref x ↔
      IsNashEquilibrium (fun i y ↦ prefUtility pref i (g y)) x := by
  simp only [isNashEquilibriumPref_iff, isNashEquilibrium_iff, prefUtility_le_iff]

/-- Breaking ties in a real-valued payoff `f : Ω → ℝ` using a baseline linear order `base`. -/
@[instance_reducible]
noncomputable def tieBreakLinearOrder (base : LinearOrder Ω) (f : Ω → ℝ) : LinearOrder Ω where
  le ω₁ ω₂ := f ω₁ < f ω₂ ∨ (f ω₁ = f ω₂ ∧ base.le ω₁ ω₂)
  lt ω₁ ω₂ := f ω₁ < f ω₂ ∨ (f ω₁ = f ω₂ ∧ base.lt ω₁ ω₂)
  le_refl _ := Or.inr ⟨rfl, base.le_refl _⟩
  le_trans := by
    rintro a b c (hab | ⟨hab, hab'⟩) (hbc | ⟨hbc, hbc'⟩)
    · exact Or.inl (lt_trans hab hbc)
    · exact Or.inl (hbc ▸ hab)
    · exact Or.inl (hab ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc, base.le_trans a b c hab' hbc'⟩
  le_antisymm := by
    rintro a b (hab | ⟨hab, hab'⟩) (hba | ⟨hba, hba'⟩)
    · exact (lt_asymm hab hba).elim
    · exact (ne_of_lt hab hba.symm).elim
    · exact (ne_of_lt hba hab.symm).elim
    · exact base.le_antisymm a b hab' hba'
  le_total a b := by
    rcases lt_trichotomy (f a) (f b) with hab | hab | hba
    · exact Or.inl (Or.inl hab)
    · rcases base.le_total a b with hab' | hba'
      · exact Or.inl (Or.inr ⟨hab, hab'⟩)
      · exact Or.inr (Or.inr ⟨hab.symm, hba'⟩)
    · exact Or.inr (Or.inl hba)
  lt_iff_le_not_ge a b := by
    have hlt_iff := base.lt_iff_le_not_ge a b
    constructor
    · rintro (hab | ⟨hab, hab'⟩)
      · refine ⟨Or.inl hab, ?_⟩
        rintro (hba | ⟨hba, _⟩)
        · exact lt_asymm hab hba
        · exact ne_of_lt hab hba.symm
      · refine ⟨Or.inr ⟨hab, (hlt_iff.mp hab').1⟩, ?_⟩
        rintro (hba | ⟨hba, hba'⟩)
        · exact ne_of_lt hba hab.symm
        · exact (hlt_iff.mp hab').2 hba'
    · rintro ⟨hab | ⟨hab, hab'⟩, hnot⟩
      · exact Or.inl hab
      · exact Or.inr ⟨hab, hlt_iff.mpr ⟨hab', fun hba' ↦ hnot (Or.inr ⟨hab.symm, hba'⟩)⟩⟩
  min a b :=
    @ite _ (f a < f b ∨ (f a = f b ∧ base.le a b)) (Classical.propDecidable _) a b
  max a b :=
    @ite _ (f a < f b ∨ (f a = f b ∧ base.le a b)) (Classical.propDecidable _) b a
  min_def a b := by split_ifs <;> rfl
  max_def a b := by split_ifs <;> rfl
  compare a b :=
    @ite _ (f a < f b ∨ (f a = f b ∧ base.lt a b)) (Classical.propDecidable _) .lt
      (@ite _ (a = b) (Classical.propDecidable _) .eq .gt)
  compare_eq_compareOfLessAndEq a b := by simp only [compareOfLessAndEq]
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

@[simp]
theorem tieBreakLinearOrder_le_iff (base : LinearOrder Ω) (f : Ω → ℝ) {ω₁ ω₂ : Ω} :
    (tieBreakLinearOrder base f).le ω₁ ω₂ ↔
      f ω₁ < f ω₂ ∨ (f ω₁ = f ω₂ ∧ base.le ω₁ ω₂) :=
  Iff.rfl

@[simp]
theorem tieBreakLinearOrder_lt_iff (base : LinearOrder Ω) (f : Ω → ℝ) {ω₁ ω₂ : Ω} :
    (tieBreakLinearOrder base f).lt ω₁ ω₂ ↔
      f ω₁ < f ω₂ ∨ (f ω₁ = f ω₂ ∧ base.lt ω₁ ω₂) :=
  Iff.rfl

/-- `tieBreakLinearOrder base f` refines the weak preorder induced by `f`. -/
theorem le_of_tieBreakLinearOrder_le {base : LinearOrder Ω} {f : Ω → ℝ} {ω₁ ω₂ : Ω}
    (h : (tieBreakLinearOrder base f).le ω₁ ω₂) : f ω₁ ≤ f ω₂ := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Any Nash equilibrium after tie-breaking is already a Nash equilibrium of the original real
payoff game. -/
theorem isNashEquilibrium_of_tieBreakLinearOrder [DecidableEq ι] {g : (∀ j, X j) → Ω}
    {base : LinearOrder Ω} {u : ι → Ω → ℝ} {x : ∀ j, X j}
    (hx : IsNashEquilibriumPref g (fun i ↦ tieBreakLinearOrder base (u i)) x) :
    IsNashEquilibrium (fun i y ↦ u i (g y)) x := by
  rw [isNashEquilibrium_iff]
  intro i y
  exact le_of_tieBreakLinearOrder_le (hx i y)

/-- A game form into a finite outcome type is Nash-solvable over real payoffs if and only if it
admits a pure Nash equilibrium for every profile of strict linear preference orders. -/
theorem isNashSolvable_iff_forall_linearOrder [DecidableEq ι] [Finite Ω]
    (g : (∀ j, X j) → Ω) :
    IsNashSolvable g ↔
      ∀ pref : ι → LinearOrder Ω, ∃ x : ∀ j, X j, IsNashEquilibriumPref g pref x := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  constructor
  · intro hsol pref
    obtain ⟨x, hx⟩ := hsol (prefUtility pref)
    exact ⟨x, isNashEquilibriumPref_iff_isNashEquilibrium.mpr hx⟩
  · intro hpref u
    classical
    let e := Fintype.equivFin Ω
    let base : LinearOrder Ω := LinearOrder.lift' e e.injective
    obtain ⟨x, hx⟩ := hpref (fun i ↦ tieBreakLinearOrder base (u i))
    exact ⟨x, isNashEquilibrium_of_tieBreakLinearOrder hx⟩

/-- Every game `(g, u)` without pure Nash equilibria on a finite outcome set admits, within any
prescribed tolerance `ε > 0`, a tie-free real payoff `u'` and an order-isomorphic strict linear
preference profile `pref` such that both `(g, u')` and `(g, pref)` have no pure Nash equilibria. -/
theorem exists_tieFree_perturbation_ne_free [DecidableEq ι] [Finite Ω]
    (g : (∀ j, X j) → Ω) (u : ι → Ω → ℝ)
    (hne : ∀ x : ∀ j, X j, ¬ IsNashEquilibrium (fun i y ↦ u i (g y)) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u' : ι → Ω → ℝ) (pref : ι → LinearOrder Ω),
      (∀ i ω, |u' i ω - u i ω| < ε) ∧
      (∀ i, Function.Injective (u' i)) ∧
      (∀ i ω₁ ω₂, (pref i).lt ω₁ ω₂ ↔ u' i ω₁ < u' i ω₂) ∧
      (∀ x : ∀ j, X j, ¬ IsNashEquilibrium (fun i y ↦ u' i (g y)) x) ∧
      (∀ x : ∀ j, X j, ¬ IsNashEquilibriumPref g pref x) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let e := Fintype.equivFin Ω
  let base : LinearOrder Ω := LinearOrder.lift' e e.injective
  let pref : ι → LinearOrder Ω := fun i ↦ tieBreakLinearOrder base (u i)
  have hpref_ne : ∀ x : ∀ j, X j, ¬ IsNashEquilibriumPref g pref x := fun x hx ↦
    hne x (isNashEquilibrium_of_tieBreakLinearOrder hx)
  let δ : ℝ := ε / ((Fintype.card Ω : ℝ) + 1)
  have hdenom_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := div_pos hε hdenom_pos
  let u' : ι → Ω → ℝ := fun i ω ↦ u i ω + δ * (orderRank (pref i) ω : ℝ)
  have hlt_iff : ∀ i ω₁ ω₂, (pref i).lt ω₁ ω₂ ↔ u' i ω₁ < u' i ω₂ := by
    intro i ω₁ ω₂
    constructor
    · intro hlt
      have hle_u : u i ω₁ ≤ u i ω₂ :=
        le_of_tieBreakLinearOrder_le (((pref i).lt_iff_le_not_ge ω₁ ω₂).mp hlt).1
      have hlt_r : (orderRank (pref i) ω₁ : ℝ) < (orderRank (pref i) ω₂ : ℝ) := by
        exact_mod_cast (orderRank_lt_iff (pref i)).mpr hlt
      dsimp only [u']
      linarith [mul_lt_mul_of_pos_left hlt_r hδ_pos]
    · intro hlt
      by_contra hnot
      have hge : (pref i).le ω₂ ω₁ := ((pref i).le_total ω₁ ω₂).resolve_left fun hle ↦
        hnot (((pref i).lt_iff_le_not_ge ω₁ ω₂).mpr ⟨hle, fun hba ↦ by
          have heq : ω₁ = ω₂ := (pref i).le_antisymm ω₁ ω₂ hle hba
          subst heq
          exact lt_irrefl _ hlt⟩)
      have hle_u : u i ω₂ ≤ u i ω₁ := le_of_tieBreakLinearOrder_le hge
      have hle_r : (orderRank (pref i) ω₂ : ℝ) ≤ (orderRank (pref i) ω₁ : ℝ) := by
        exact_mod_cast (orderRank_le_iff (pref i)).mpr hge
      dsimp only [u'] at hlt
      linarith [mul_le_mul_of_nonneg_left hle_r (le_of_lt hδ_pos)]
  have hle_iff : ∀ i ω₁ ω₂, (pref i).le ω₁ ω₂ ↔ u' i ω₁ ≤ u' i ω₂ := by
    intro i ω₁ ω₂
    rw [← not_lt]
    constructor
    · intro hle hlt
      exact (((pref i).lt_iff_le_not_ge ω₂ ω₁).mp ((hlt_iff i ω₂ ω₁).mpr hlt)).2 hle
    · intro hnot_lt
      rcases (pref i).le_total ω₁ ω₂ with hle | hge
      · exact hle
      · by_cases heq : ω₁ = ω₂
        · subst heq; exact (pref i).le_refl _
        · have hlt : (pref i).lt ω₂ ω₁ :=
            ((pref i).lt_iff_le_not_ge ω₂ ω₁).mpr
              ⟨hge, fun hle ↦ heq ((pref i).le_antisymm _ _ hle hge)⟩
          exact (hnot_lt ((hlt_iff i ω₂ ω₁).mp hlt)).elim
  refine ⟨u', pref, ?_, ?_, hlt_iff, ?_, hpref_ne⟩
  · intro i ω
    have hr_nonneg : (0 : ℝ) ≤ (orderRank (pref i) ω : ℝ) := Nat.cast_nonneg _
    have hr_lt : (orderRank (pref i) ω : ℝ) < (Fintype.card Ω : ℝ) + 1 := by
      have hle : (orderRank (pref i) ω : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        exact_mod_cast orderRank_le_card (pref i) ω
      linarith
    have hdiff : u' i ω - u i ω = δ * (orderRank (pref i) ω : ℝ) := by dsimp only [u']; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (le_of_lt hδ_pos) hr_nonneg)]
    calc
      δ * (orderRank (pref i) ω : ℝ) < δ * ((Fintype.card Ω : ℝ) + 1) :=
        mul_lt_mul_of_pos_left hr_lt hδ_pos
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hdenom_pos)
  · intro i ω₁ ω₂ heq
    rcases (pref i).le_total ω₁ ω₂ with hle | hge
    · by_cases h : ω₁ = ω₂
      · exact h
      · have hlt : (pref i).lt ω₁ ω₂ :=
          ((pref i).lt_iff_le_not_ge ω₁ ω₂).mpr
            ⟨hle, fun hba ↦ h ((pref i).le_antisymm _ _ hle hba)⟩
        exact (ne_of_lt ((hlt_iff i ω₁ ω₂).mp hlt) heq).elim
    · by_cases h : ω₁ = ω₂
      · exact h
      · have hlt : (pref i).lt ω₂ ω₁ :=
          ((pref i).lt_iff_le_not_ge ω₂ ω₁).mpr
            ⟨hge, fun hab ↦ h ((pref i).le_antisymm _ _ hab hge)⟩
        exact (ne_of_lt ((hlt_iff i ω₂ ω₁).mp hlt) heq.symm).elim
  · intro x hx
    apply hpref_ne x
    rw [isNashEquilibriumPref_iff]
    rw [isNashEquilibrium_iff] at hx
    intro i y
    exact (hle_iff i _ _).mpr (hx i y)

/-- Openness of absence of pure Nash equilibria on finite strategy spaces: if `(g, u)` has no pure
Nash equilibrium, there exists `δ > 0` such that every perturbed payoff `u'` within uniform
distance `δ` of `u` also has no pure Nash equilibrium. -/
theorem exists_pos_perturbation_ne_free [Finite ι] [DecidableEq ι] [∀ i, Finite (X i)]
    (g : (∀ j, X j) → Ω) (u : ι → Ω → ℝ)
    (hne : ∀ x : ∀ j, X j, ¬ IsNashEquilibrium (fun i y ↦ u i (g y)) x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u' : ι → Ω → ℝ,
      (∀ i ω, |u' i ω - u i ω| < δ) →
      ∀ x : ∀ j, X j, ¬ IsNashEquilibrium (fun i y ↦ u' i (g y)) x := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  by_cases hX : Nonempty (∀ j, X j)
  · have hex : ∀ x : ∀ j, X j, ∃ p : Σ i : ι, X i,
        0 < u p.1 (g (Function.update x p.1 p.2)) - u p.1 (g x) := by
      intro x
      have hx := hne x
      rw [isNashEquilibrium_iff] at hx
      push Not at hx
      obtain ⟨i, y, hlt⟩ := hx
      exact ⟨⟨i, y⟩, sub_pos.mpr hlt⟩
    choose dev hdev using hex
    let gap : (∀ j, X j) → ℝ := fun x ↦
      u (dev x).1 (g (Function.update x (dev x).1 (dev x).2)) - u (dev x).1 (g x)
    have huniv : (Finset.univ : Finset (∀ j, X j)).Nonempty := ⟨hX.some, Finset.mem_univ _⟩
    let m : ℝ := Finset.univ.inf' huniv gap
    have hm_pos : 0 < m := (Finset.lt_inf'_iff huniv).mpr fun x _ ↦ hdev x
    refine ⟨m / 2, half_pos hm_pos, fun u' hu' x hx ↦ ?_⟩
    rw [isNashEquilibrium_iff] at hx
    have hle : u' (dev x).1 (g (Function.update x (dev x).1 (dev x).2)) ≤ u' (dev x).1 (g x) :=
      hx (dev x).1 (dev x).2
    have hm_le : m ≤ gap x := Finset.inf'_le gap (Finset.mem_univ x)
    have h₁ := abs_lt.mp (hu' (dev x).1 (g (Function.update x (dev x).1 (dev x).2)))
    have h₂ := abs_lt.mp (hu' (dev x).1 (g x))
    dsimp only [gap] at hm_le
    linarith
  · refine ⟨1, zero_lt_one, fun _ _ x _ ↦ hX ⟨x⟩⟩

/-- Merging outcomes along `φ : Ω → Ω'` preserves pure Nash equilibria of the pulled-back
payoff. -/
theorem isNashEquilibrium_map_outcomes [DecidableEq ι] {g : (∀ j, X j) → Ω} (φ : Ω → Ω')
    {u' : ι → Ω' → ℝ} {x : ∀ j, X j}
    (hx : IsNashEquilibrium (fun i y ↦ u' i (φ (g y))) x) :
    IsNashEquilibrium (fun i y ↦ u' i ((φ ∘ g) y)) x :=
  hx

/-- If `φ : Ω → Ω'` is order-preserving from `pref i` to `pref' i` for every player `i`, then
every preference Nash equilibrium of `(g, pref)` is a preference Nash equilibrium of
`(φ ∘ g, pref')`. -/
theorem isNashEquilibriumPref_of_monotone_map [DecidableEq ι] {g : (∀ j, X j) → Ω}
    {pref : ι → LinearOrder Ω} {pref' : ι → LinearOrder Ω'} (φ : Ω → Ω')
    (hmono : ∀ i {ω₁ ω₂ : Ω}, (pref i).le ω₁ ω₂ → (pref' i).le (φ ω₁) (φ ω₂))
    {x : ∀ j, X j} (hx : IsNashEquilibriumPref g pref x) :
    IsNashEquilibriumPref (φ ∘ g) pref' x :=
  fun i y ↦ hmono i (hx i y)

/-- Merging outcomes along any map `φ : Ω → Ω'` preserves Nash-solvability. -/
theorem isNashSolvable_map_outcomes [DecidableEq ι] {g : (∀ j, X j) → Ω} (φ : Ω → Ω')
    (hg : IsNashSolvable g) : IsNashSolvable (φ ∘ g) := by
  intro u'
  obtain ⟨x, hx⟩ := hg (fun i ω ↦ u' i (φ ω))
  exact ⟨x, isNashEquilibrium_map_outcomes φ hx⟩

/-- Transporting a `LinearOrder` across an equivalence `e : Ω ≃ Ω'`. -/
@[instance_reducible]
def transferLinearOrder (e : Ω ≃ Ω') (L : LinearOrder Ω') : LinearOrder Ω :=
  let _ := L
  LinearOrder.lift' e e.injective

@[simp]
theorem transferLinearOrder_le_iff (e : Ω ≃ Ω') (L : LinearOrder Ω') {a b : Ω} :
    (transferLinearOrder e L).le a b ↔ L.le (e a) (e b) :=
  Iff.rfl

@[simp]
theorem transferLinearOrder_lt_iff (e : Ω ≃ Ω') (L : LinearOrder Ω') {a b : Ω} :
    (transferLinearOrder e L).lt a b ↔ L.lt (e a) (e b) :=
  Iff.rfl

/-- Transporting `IsNashEquilibriumPref` across a bijection `e : Ω ≃ Ω'` of outcomes. -/
theorem isNashEquilibriumPref_congr [DecidableEq ι] {g : (∀ j, X j) → Ω} (e : Ω ≃ Ω')
    {pref' : ι → LinearOrder Ω'} {x : ∀ j, X j} :
    IsNashEquilibriumPref (e ∘ g) pref' x ↔
      IsNashEquilibriumPref g (fun i ↦ transferLinearOrder e (pref' i)) x :=
  Iff.rfl

end StrategicGameForms

end GameTheory
