module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Sum.Order

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Canonical Genetic Algorithms and Violation-Count Penalization

Domain-agnostic evolutionary operators, elitist generational dynamics, and parameter-free
constraint-violation count penalization on canonical `Mathlib` carriers:

1. **Tournament selection**: `PaperLib.GeneticAlgorithm.tournamentWinnerIdx`,
   `PaperLib.GeneticAlgorithm.bestPopIdx`, `PaperLib.GeneticAlgorithm.tournamentSelect`, and
   `PaperLib.GeneticAlgorithm.bestPopVal` over `[LinearOrder ι]`.
2. **Crossover and swap mutation**: `PaperLib.GeneticAlgorithm.crossoverLeft`,
   `PaperLib.GeneticAlgorithm.swapMutate`, `PaperLib.GeneticAlgorithm.crossoverRight`, and
   `PaperLib.GeneticAlgorithm.swapMutateEquiv` on `Fin L → α`.
3. **Elitist dynamics**: `PaperLib.GeneticAlgorithm.IsElitistTransition`,
   `PaperLib.GeneticAlgorithm.elitistSurvivor`, and `PaperLib.GeneticAlgorithm.gaTrajectory`,
   with antitone descent, sublevel persistence, and consensus.
4. **Violation-count penalization**: `PaperLib.GeneticAlgorithm.IsConstraintFeasible`,
   `PaperLib.GeneticAlgorithm.violationCount`, and `PaperLib.GeneticAlgorithm.penalizedFitness`,
   with feasibility persistence and `PaperLib.GeneticAlgorithm.isMinOn_penalizedFitness_iff`.
5. **Witnesses**: sharpness on `Fin 2 → Bool` and two-generation active GA trace on `Fin 4 → Bool`.

## Main declarations

- `PaperLib.GeneticAlgorithm.tournamentWinnerIdx`, `PaperLib.GeneticAlgorithm.tournamentSelect`,
  `PaperLib.GeneticAlgorithm.bestPopIdx`, `PaperLib.GeneticAlgorithm.bestPopVal`,
  `PaperLib.GeneticAlgorithm.fit_tournamentSelect_eq_inf'`,
  `PaperLib.GeneticAlgorithm.fit_tournamentSelect_le`,
  `PaperLib.GeneticAlgorithm.fit_tournamentSelect_mono_bracket`,
  `PaperLib.GeneticAlgorithm.tournamentWinnerIdx_comp_strictMono`,
  `PaperLib.GeneticAlgorithm.tournamentSelect_comp_strictMono`,
  `PaperLib.GeneticAlgorithm.crossoverLeft`, `PaperLib.GeneticAlgorithm.crossoverRight`,
  `PaperLib.GeneticAlgorithm.crossoverRight_eq_crossoverLeft_swap`,
  `PaperLib.GeneticAlgorithm.crossoverLeft_crossoverLeft_crossoverRight`,
  `PaperLib.GeneticAlgorithm.sum_crossoverLeft_add_sum_crossoverRight`,
  `PaperLib.GeneticAlgorithm.card_true_crossoverLeft_add_crossoverRight`,
  `PaperLib.GeneticAlgorithm.swapMutate`, `PaperLib.GeneticAlgorithm.swapMutateEquiv`,
  `PaperLib.GeneticAlgorithm.swapMutate_swapMutate`, `PaperLib.GeneticAlgorithm.sum_swapMutate`,
  `PaperLib.GeneticAlgorithm.card_true_swapMutate`.
- `PaperLib.GeneticAlgorithm.IsElitistTransition`, `PaperLib.GeneticAlgorithm.elitistSurvivor`,
  `PaperLib.GeneticAlgorithm.gaTrajectory`,
  `PaperLib.GeneticAlgorithm.bestPopVal_elitistSurvivor_eq_min`,
  `PaperLib.GeneticAlgorithm.bestPopVal_elitistSurvivor_le_left`,
  `PaperLib.GeneticAlgorithm.bestPopVal_elitistSurvivor_le_offspring`,
  `PaperLib.GeneticAlgorithm.antitone_bestPopVal_gaTrajectory`,
  `PaperLib.GeneticAlgorithm.bestPopVal_gaTrajectory_lt_of_lt`,
  `PaperLib.GeneticAlgorithm.gaTrajectory_eq_initPop_of_consensus`,
  `PaperLib.GeneticAlgorithm.IsConstraintFeasible`, `PaperLib.GeneticAlgorithm.violationCount`,
  `PaperLib.GeneticAlgorithm.penalizedFitness`,
  `PaperLib.GeneticAlgorithm.violationCount_eq_zero_iff`,
  `PaperLib.GeneticAlgorithm.one_le_violationCount_iff`,
  `PaperLib.GeneticAlgorithm.violationCount_le_card`,
  `PaperLib.GeneticAlgorithm.penalizedFitness_of_isConstraintFeasible`,
  `PaperLib.GeneticAlgorithm.add_one_le_penalizedFitness_of_not_isConstraintFeasible`,
  `PaperLib.GeneticAlgorithm.penalizedFitness_lt_of_feasible_of_infeasible`,
  `PaperLib.GeneticAlgorithm.penalizedFitness_le_of_feasible_of_infeasible`,
  `PaperLib.GeneticAlgorithm.isConstraintFeasible_bestPopIdx_gaTrajectory`,
  `PaperLib.GeneticAlgorithm.f_bestPopIdx_gaTrajectory_antitone_from`,
  `PaperLib.GeneticAlgorithm.isMinOn_penalizedFitness_iff`,
  `PaperLib.GeneticAlgorithm.penalizedFitness_sharpFeas_eq_sharpInfeas`,
  `PaperLib.GeneticAlgorithm.isConstraintFeasible_traceOffspring_zero`,
  `PaperLib.GeneticAlgorithm.bestPopVal_tracePop_strict_descent`,
  `PaperLib.GeneticAlgorithm.isMinOn_traceObj_tracePop_two`.

## References

* Mansoor Davoodi, Ana Batista, Abhishek Senapati, Justin M. Calabrese, *Personnel Scheduling
  and Testing Strategy during Pandemics: The case of COVID-19*, arXiv:2301.03382 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.GeneticAlgorithm

/-! ### Tournament selection and canonical population argmin -/

section Selection
variable {ι E : Type*} [LinearOrder ι]
/-- Canonical tournament winner index: least index `i ∈ B` attaining
`B.inf' hB (fun j ↦ fit (P j))`. -/
@[expose] noncomputable def tournamentWinnerIdx (fit : E → ℝ) (P : ι → E) (B : Finset ι)
    (hB : B.Nonempty) : ι :=
  (B.filter fun i ↦ fit (P i) = B.inf' hB (fun j ↦ fit (P j))).min' (by
    obtain ⟨i, hiB, hi⟩ := Finset.exists_mem_eq_inf' hB (fun j ↦ fit (P j))
    exact ⟨i, Finset.mem_filter.mpr ⟨hiB, hi.symm⟩⟩)

/-- Definitional formula for `PaperLib.GeneticAlgorithm.tournamentWinnerIdx`. -/
theorem tournamentWinnerIdx_def (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    tournamentWinnerIdx fit P B hB =
      (B.filter fun i ↦ fit (P i) = B.inf' hB (fun j ↦ fit (P j))).min' (by
        obtain ⟨i, hiB, hi⟩ := Finset.exists_mem_eq_inf' hB (fun j ↦ fit (P j))
        exact ⟨i, Finset.mem_filter.mpr ⟨hiB, hi.symm⟩⟩) := rfl

/-- Tournament selection operator returning `P (tournamentWinnerIdx fit P B hB)`. -/
@[expose] noncomputable def tournamentSelect (fit : E → ℝ) (P : ι → E) (B : Finset ι)
    (hB : B.Nonempty) : E :=
  P (tournamentWinnerIdx fit P B hB)

/-- Definitional formula for `PaperLib.GeneticAlgorithm.tournamentSelect`. -/
theorem tournamentSelect_def (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    tournamentSelect fit P B hB = P (tournamentWinnerIdx fit P B hB) := rfl

/-- The tournament winner index belongs to the tournament bracket `B`. -/
theorem tournamentWinnerIdx_mem (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    tournamentWinnerIdx fit P B hB ∈ B := (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- The tournament-selected individual belongs to the bracket image `P '' (B : Set ι)`. -/
theorem tournamentSelect_mem_image (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    tournamentSelect fit P B hB ∈ P '' (B : Set ι) :=
  ⟨tournamentWinnerIdx fit P B hB, tournamentWinnerIdx_mem fit P B hB, rfl⟩

/-- Fitness at `tournamentWinnerIdx` equals `B.inf' hB (fun j ↦ fit (P j))`. -/
theorem fit_tournamentWinnerIdx_eq_inf' (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    fit (P (tournamentWinnerIdx fit P B hB)) = B.inf' hB (fun j ↦ fit (P j)) := by
  have hmem := Finset.min'_mem (B.filter fun i ↦ fit (P i) = B.inf' hB (fun j ↦ fit (P j))) (by
    obtain ⟨i, hiB, hi⟩ := Finset.exists_mem_eq_inf' hB (fun j ↦ fit (P j))
    exact ⟨i, Finset.mem_filter.mpr ⟨hiB, hi.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Fitness of `tournamentSelect` equals the bracket minimum `B.inf' hB (fun j ↦ fit (P j))`. -/
theorem fit_tournamentSelect_eq_inf' (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    fit (tournamentSelect fit P B hB) = B.inf' hB (fun j ↦ fit (P j)) :=
  fit_tournamentWinnerIdx_eq_inf' fit P B hB

/-- Fitness at `tournamentWinnerIdx` is at most `fit (P j)` for every `j ∈ B`. -/
theorem fit_tournamentWinnerIdx_le (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty)
    {j : ι} (hj : j ∈ B) : fit (P (tournamentWinnerIdx fit P B hB)) ≤ fit (P j) := by
  rw [fit_tournamentWinnerIdx_eq_inf' fit P B hB]
  exact Finset.inf'_le (fun i ↦ fit (P i)) hj

/-- Fitness of `tournamentSelect` is at most `fit (P j)` for every `j ∈ B`. -/
theorem fit_tournamentSelect_le (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty)
    {j : ι} (hj : j ∈ B) : fit (tournamentSelect fit P B hB) ≤ fit (P j) :=
  fit_tournamentWinnerIdx_le fit P B hB hj

/-- Any minimizer `i ∈ B` of `fit ∘ P` on `B` satisfies `tournamentWinnerIdx fit P B hB ≤ i`. -/
theorem tournamentWinnerIdx_le_of_forall_le {fit : E → ℝ} {P : ι → E} {B : Finset ι}
    (hB : B.Nonempty) {i : ι} (hiB : i ∈ B) (hmin : ∀ j ∈ B, fit (P i) ≤ fit (P j)) :
    tournamentWinnerIdx fit P B hB ≤ i := by
  refine Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hiB, ?_⟩)
  exact le_antisymm (Finset.le_inf' hB (fun j ↦ fit (P j)) hmin)
    (Finset.inf'_le (fun j ↦ fit (P j)) hiB)

/-- Any bracket member strictly smaller than `tournamentWinnerIdx` has strictly worse fitness. -/
theorem fit_tournamentWinnerIdx_lt_of_lt {fit : E → ℝ} {P : ι → E} {B : Finset ι}
    (hB : B.Nonempty) {j : ι} (hjB : j ∈ B) (hj : j < tournamentWinnerIdx fit P B hB) :
    fit (P (tournamentWinnerIdx fit P B hB)) < fit (P j) := by
  by_contra hle; push Not at hle
  exact (not_le_of_gt hj) (tournamentWinnerIdx_le_of_forall_le hB hjB fun k hkB ↦
    hle.trans (fit_tournamentWinnerIdx_le fit P B hB hkB))

/-- `tournamentWinnerIdx` is the least minimizing index of `fit ∘ P` in `B`. -/
theorem isLeast_tournamentWinnerIdx (fit : E → ℝ) (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    IsLeast {i : ι | i ∈ B ∧ ∀ j ∈ B, fit (P i) ≤ fit (P j)}
      (tournamentWinnerIdx fit P B hB) :=
  ⟨⟨tournamentWinnerIdx_mem fit P B hB, fun _ hj ↦ fit_tournamentWinnerIdx_le fit P B hB hj⟩,
    fun _ ⟨hiB, hmin⟩ ↦ tournamentWinnerIdx_le_of_forall_le hB hiB hmin⟩

/-- Unique characterization of `PaperLib.GeneticAlgorithm.tournamentWinnerIdx`. -/
theorem tournamentWinnerIdx_eq_iff {fit : E → ℝ} {P : ι → E} {B : Finset ι} (hB : B.Nonempty)
    {i : ι} : tournamentWinnerIdx fit P B hB = i ↔
      i ∈ B ∧ (∀ j ∈ B, fit (P i) ≤ fit (P j)) ∧ ∀ j ∈ B, j < i → fit (P i) < fit (P j) := by
  refine ⟨?_, fun ⟨hiB, hmin, hstrict⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨tournamentWinnerIdx_mem fit P B hB,
      fun _ hj ↦ fit_tournamentWinnerIdx_le fit P B hB hj,
      fun _ hjB hj ↦ fit_tournamentWinnerIdx_lt_of_lt hB hjB hj⟩
  · apply le_antisymm (tournamentWinnerIdx_le_of_forall_le hB hiB hmin)
    by_contra hlt; push Not at hlt
    exact (not_le_of_gt (hstrict _ (tournamentWinnerIdx_mem fit P B hB) hlt))
      (fit_tournamentWinnerIdx_le fit P B hB hiB)

/-- Tournament winner on a singleton bracket `{i}` is `i`. -/
@[simp, grind =] theorem tournamentWinnerIdx_singleton (fit : E → ℝ) (P : ι → E) (i : ι) :
    tournamentWinnerIdx fit P {i} (Finset.singleton_nonempty i) = i :=
  Finset.mem_singleton.mp (tournamentWinnerIdx_mem fit P {i} (Finset.singleton_nonempty i))

/-- Tournament selection on a singleton bracket `{i}` returns `P i`. -/
@[simp, grind =] theorem tournamentSelect_singleton (fit : E → ℝ) (P : ι → E) (i : ι) :
    tournamentSelect fit P {i} (Finset.singleton_nonempty i) = P i := by
  rw [tournamentSelect_def, tournamentWinnerIdx_singleton]

/-- Bracket monotonicity: enlarging a tournament bracket can only decrease or preserve the
selected fitness value. -/
theorem fit_tournamentSelect_mono_bracket (fit : E → ℝ) (P : ι → E) {B₁ B₂ : Finset ι}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hsub : B₁ ⊆ B₂) :
    fit (tournamentSelect fit P B₂ hB₂) ≤ fit (tournamentSelect fit P B₁ hB₁) :=
  fit_tournamentSelect_le fit P B₂ hB₂ (hsub (tournamentWinnerIdx_mem fit P B₁ hB₁))

/-- Strictly increasing post-composition of fitness preserves `tournamentWinnerIdx`. -/
theorem tournamentWinnerIdx_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) (fit : E → ℝ)
    (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    tournamentWinnerIdx (φ ∘ fit) P B hB = tournamentWinnerIdx fit P B hB :=
  (tournamentWinnerIdx_eq_iff hB).mpr ⟨tournamentWinnerIdx_mem fit P B hB,
    fun _ hj ↦ hφ.monotone (fit_tournamentWinnerIdx_le fit P B hB hj),
    fun _ hjB hj ↦ hφ (fit_tournamentWinnerIdx_lt_of_lt hB hjB hj)⟩

/-- Strictly increasing post-composition of fitness preserves `tournamentSelect`. -/
theorem tournamentSelect_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) (fit : E → ℝ)
    (P : ι → E) (B : Finset ι) (hB : B.Nonempty) :
    tournamentSelect (φ ∘ fit) P B hB = tournamentSelect fit P B hB := by
  rw [tournamentSelect_def, tournamentSelect_def, tournamentWinnerIdx_comp_strictMono hφ]

section FinitePopulation
variable [Fintype ι] [Nonempty ι]
/-- Canonical population-best index over `Finset.univ` with least-index tie-breaking. -/
@[expose] noncomputable def bestPopIdx (fit : E → ℝ) (P : ι → E) : ι :=
  tournamentWinnerIdx fit P Finset.univ Finset.univ_nonempty

/-- Definitional formula for `PaperLib.GeneticAlgorithm.bestPopIdx`. -/
theorem bestPopIdx_def (fit : E → ℝ) (P : ι → E) :
    bestPopIdx fit P = tournamentWinnerIdx fit P Finset.univ Finset.univ_nonempty := rfl

/-- Minimum fitness value attained across a finite nonempty population `P : ι → E`. -/
@[expose] noncomputable def bestPopVal (fit : E → ℝ) (P : ι → E) : ℝ := fit (P (bestPopIdx fit P))

/-- Definitional formula for `PaperLib.GeneticAlgorithm.bestPopVal`. -/
theorem bestPopVal_def (fit : E → ℝ) (P : ι → E) :
    bestPopVal fit P = fit (P (bestPopIdx fit P)) := rfl

/-- `bestPopVal fit P` equals `Finset.univ.inf' Finset.univ_nonempty (fun i ↦ fit (P i))`. -/
theorem bestPopVal_eq_inf' (fit : E → ℝ) (P : ι → E) :
    bestPopVal fit P = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ fit (P i)) :=
  fit_tournamentWinnerIdx_eq_inf' fit P Finset.univ Finset.univ_nonempty

/-- `bestPopVal fit P` bounds `fit (P i)` from below for every `i : ι`. -/
theorem bestPopVal_le (fit : E → ℝ) (P : ι → E) (i : ι) : bestPopVal fit P ≤ fit (P i) :=
  fit_tournamentWinnerIdx_le fit P Finset.univ Finset.univ_nonempty (Finset.mem_univ i)

/-- Universal lower-bound equivalence for `PaperLib.GeneticAlgorithm.bestPopVal`. -/
@[grind =] theorem le_bestPopVal_iff {fit : E → ℝ} {P : ι → E} {b : ℝ} :
    b ≤ bestPopVal fit P ↔ ∀ i : ι, b ≤ fit (P i) := by
  rw [bestPopVal_eq_inf', Finset.le_inf'_iff]; simp

/-- Existential strict upper-bound equivalence for `PaperLib.GeneticAlgorithm.bestPopVal`. -/
@[grind =] theorem bestPopVal_lt_iff {fit : E → ℝ} {P : ι → E} {b : ℝ} :
    bestPopVal fit P < b ↔ ∃ i : ι, fit (P i) < b := by
  rw [bestPopVal_eq_inf', Finset.inf'_lt_iff]; simp

/-- Unique characterization of `PaperLib.GeneticAlgorithm.bestPopIdx`. -/
theorem bestPopIdx_eq_iff {fit : E → ℝ} {P : ι → E} {i : ι} :
    bestPopIdx fit P = i ↔ (∀ j : ι, fit (P i) ≤ fit (P j)) ∧ ∀ j < i, fit (P i) < fit (P j) := by
  simpa [bestPopIdx_def] using
    (tournamentWinnerIdx_eq_iff (fit := fit) (P := P) Finset.univ_nonempty (i := i))

/-- Strictly increasing post-composition of fitness preserves `bestPopIdx`. -/
theorem bestPopIdx_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) (fit : E → ℝ) (P : ι → E) :
    bestPopIdx (φ ∘ fit) P = bestPopIdx fit P :=
  tournamentWinnerIdx_comp_strictMono hφ fit P Finset.univ Finset.univ_nonempty

/-- Strictly increasing post-composition commutes with `bestPopVal`. -/
theorem bestPopVal_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) (fit : E → ℝ) (P : ι → E) :
    bestPopVal (φ ∘ fit) P = φ (bestPopVal fit P) := by
  rw [bestPopVal_def, bestPopIdx_comp_strictMono hφ]; rfl

/-- `bestPopVal` on a constant population `fun _ ↦ x` equals `fit x`. -/
@[simp] theorem bestPopVal_const (fit : E → ℝ) (x : E) :
    bestPopVal fit (fun _ : ι ↦ x) = fit x := rfl

end FinitePopulation
end Selection

/-! ### Single-point crossover and two-locus swap mutation on chromosomes `Fin L → α` -/

section Variation
variable {L : ℕ} {α : Type*}
/-- Left single-point crossover offspring taking `x k` for `k.1 < c` and `y k` for `c ≤ k.1`. -/
@[expose] def crossoverLeft (c : ℕ) (x y : Fin L → α) : Fin L → α :=
  fun k ↦ if k.val < c then x k else y k

/-- Definitional formula for `PaperLib.GeneticAlgorithm.crossoverLeft`. -/
theorem crossoverLeft_def (c : ℕ) (x y : Fin L → α) :
    crossoverLeft c x y = fun k ↦ if k.val < c then x k else y k := rfl

/-- Locuswise evaluation of `PaperLib.GeneticAlgorithm.crossoverLeft`. -/
@[simp, grind =] lemma crossoverLeft_apply (c : ℕ) (x y : Fin L → α) (k : Fin L) :
    crossoverLeft c x y k = if k.val < c then x k else y k := rfl

/-- Left crossover inherits from parent `x` strictly before cut `c`. -/
lemma crossoverLeft_apply_of_lt {c : ℕ} (x y : Fin L → α) {k : Fin L} (hk : k.val < c) :
    crossoverLeft c x y k = x k := by simp [hk]

/-- Left crossover inherits from parent `y` at and after cut `c`. -/
lemma crossoverLeft_apply_of_le {c : ℕ} (x y : Fin L → α) {k : Fin L} (hk : c ≤ k.val) :
    crossoverLeft c x y k = y k := by simp [not_lt.mpr hk]

/-- Right single-point crossover offspring taking `y k` for `k.1 < c` and `x k` for `c ≤ k.1`. -/
@[expose] def crossoverRight (c : ℕ) (x y : Fin L → α) : Fin L → α :=
  fun k ↦ if k.val < c then y k else x k

/-- Definitional formula for `PaperLib.GeneticAlgorithm.crossoverRight`. -/
theorem crossoverRight_def (c : ℕ) (x y : Fin L → α) :
    crossoverRight c x y = fun k ↦ if k.val < c then y k else x k := rfl

/-- Locuswise evaluation of `PaperLib.GeneticAlgorithm.crossoverRight`. -/
@[simp, grind =] lemma crossoverRight_apply (c : ℕ) (x y : Fin L → α) (k : Fin L) :
    crossoverRight c x y k = if k.val < c then y k else x k := rfl

/-- Right crossover inherits from parent `y` strictly before cut `c`. -/
lemma crossoverRight_apply_of_lt {c : ℕ} (x y : Fin L → α) {k : Fin L} (hk : k.val < c) :
    crossoverRight c x y k = y k := by simp [hk]

/-- Right crossover inherits from parent `x` at and after cut `c`. -/
lemma crossoverRight_apply_of_le {c : ℕ} (x y : Fin L → α) {k : Fin L} (hk : c ≤ k.val) :
    crossoverRight c x y k = x k := by simp [not_lt.mpr hk]

/-- Parent-swap duality between right and left single-point crossover. -/
theorem crossoverRight_eq_crossoverLeft_swap (c : ℕ) (x y : Fin L → α) :
    crossoverRight c x y = crossoverLeft c y x := rfl

/-- Crossing a chromosome with itself via `crossoverLeft` is the identity. -/
@[simp, grind =] theorem crossoverLeft_self (c : ℕ) (x : Fin L → α) :
    crossoverLeft c x x = x := by ext k; simp

/-- Crossing a chromosome with itself via `crossoverRight` is the identity. -/
@[simp, grind =] theorem crossoverRight_self (c : ℕ) (x : Fin L → α) :
    crossoverRight c x x = x := by ext k; simp

/-- Left crossover at cut `0` returns the second parent `y`. -/
@[simp, grind =] theorem crossoverLeft_zero (x y : Fin L → α) : crossoverLeft 0 x y = y := by
  ext k; simp

/-- Right crossover at cut `0` returns the first parent `x`. -/
@[simp, grind =] theorem crossoverRight_zero (x y : Fin L → α) : crossoverRight 0 x y = x := by
  ext k; simp

/-- Left crossover at any cut `c ≥ L` returns the first parent `x`. -/
theorem crossoverLeft_of_le {c : ℕ} (hc : L ≤ c) (x y : Fin L → α) :
    crossoverLeft c x y = x := by ext k; exact crossoverLeft_apply_of_lt x y (k.isLt.trans_le hc)

/-- Right crossover at any cut `c ≥ L` returns the second parent `y`. -/
theorem crossoverRight_of_le {c : ℕ} (hc : L ≤ c) (x y : Fin L → α) :
    crossoverRight c x y = y := by ext k; exact crossoverRight_apply_of_lt x y (k.isLt.trans_le hc)

/-- Recombining the complementary crossover children at cut `c` via `crossoverLeft` recovers `x`. -/
@[simp, grind =] theorem crossoverLeft_crossoverLeft_crossoverRight (c : ℕ) (x y : Fin L → α) :
    crossoverLeft c (crossoverLeft c x y) (crossoverRight c x y) = x := by
  ext k; by_cases hk : k.val < c <;> simp [hk]

/-- Recombining the complementary crossover children at cut `c` via `crossoverRight` recovers
`y`. -/
@[simp, grind =] theorem crossoverRight_crossoverLeft_crossoverRight (c : ℕ) (x y : Fin L → α) :
    crossoverRight c (crossoverLeft c x y) (crossoverRight c x y) = y := by
  ext k; by_cases hk : k.val < c <;> simp [hk]

/-- Pointwise additive conservation of alleles under complementary single-point crossover. -/
theorem crossoverLeft_add_crossoverRight_apply [AddCommMonoid α] (c : ℕ) (x y : Fin L → α)
    (k : Fin L) : crossoverLeft c x y k + crossoverRight c x y k = x k + y k := by
  by_cases hk : k.val < c <;> simp [hk, add_comm]

/-- Total locus-sum conservation across complementary single-point crossover offspring. -/
theorem sum_crossoverLeft_add_sum_crossoverRight [AddCommMonoid α] (c : ℕ) (x y : Fin L → α) :
    (∑ k, crossoverLeft c x y k) + (∑ k, crossoverRight c x y k) =
      (∑ k, x k) + (∑ k, y k) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ crossoverLeft_add_crossoverRight_apply c x y k

/-- Active-allele (`true`-count) conservation across complementary boolean crossover offspring. -/
theorem card_true_crossoverLeft_add_crossoverRight (c : ℕ) (x y : Fin L → Bool) :
    (Finset.univ.filter fun k ↦ crossoverLeft c x y k).card +
        (Finset.univ.filter fun k ↦ crossoverRight c x y k).card =
      (Finset.univ.filter fun k ↦ x k).card + (Finset.univ.filter fun k ↦ y k).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.val < c <;> simp [hk, add_comm]

/-- Two-locus swap mutation reindexing chromosome `x` along `Equiv.swap i j`. -/
@[expose] def swapMutate (i j : Fin L) (x : Fin L → α) : Fin L → α :=
  fun k ↦ x (Equiv.swap i j k)

/-- Definitional formula for `PaperLib.GeneticAlgorithm.swapMutate`. -/
theorem swapMutate_def (i j : Fin L) (x : Fin L → α) :
    swapMutate i j x = fun k ↦ x (Equiv.swap i j k) := rfl

/-- Locuswise evaluation of `PaperLib.GeneticAlgorithm.swapMutate`. -/
@[simp, grind =] lemma swapMutate_apply (i j : Fin L) (x : Fin L → α) (k : Fin L) :
    swapMutate i j x k = x (Equiv.swap i j k) := rfl

/-- At locus `i`, `swapMutate i j x` evaluates to `x j`. -/
lemma swapMutate_apply_left (i j : Fin L) (x : Fin L → α) : swapMutate i j x i = x j := by simp

/-- At locus `j`, `swapMutate i j x` evaluates to `x i`. -/
lemma swapMutate_apply_right (i j : Fin L) (x : Fin L → α) : swapMutate i j x j = x i := by simp

/-- Outside `{i, j}`, `swapMutate i j x` leaves locus `k` unchanged. -/
lemma swapMutate_apply_of_ne {i j k : Fin L} (x : Fin L → α) (hki : k ≠ i) (hkj : k ≠ j) :
    swapMutate i j x k = x k := by simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Swapping a locus with itself fixes every chromosome. -/
@[simp, grind =] theorem swapMutate_self (i : Fin L) (x : Fin L → α) : swapMutate i i x = x := by
  ext k; simp

/-- Two-locus swap mutation is an involution. -/
@[simp, grind =] theorem swapMutate_swapMutate (i j : Fin L) (x : Fin L → α) :
    swapMutate i j (swapMutate i j x) = x := by ext k; simp

/-- Two-locus swap mutation is symmetric in the swapped loci `i` and `j`. -/
theorem swapMutate_comm (i j : Fin L) (x : Fin L → α) :
    swapMutate i j x = swapMutate j i x := by ext k; simp [Equiv.swap_comm]

/-- Self-inverse equivalence `(Fin L → α) ≃ (Fin L → α)` induced by `swapMutate i j`. -/
@[expose] def swapMutateEquiv (i j : Fin L) : (Fin L → α) ≃ (Fin L → α) where
  toFun := swapMutate i j
  invFun := swapMutate i j
  left_inv := swapMutate_swapMutate i j
  right_inv := swapMutate_swapMutate i j

/-- Forward evaluation of `PaperLib.GeneticAlgorithm.swapMutateEquiv`. -/
@[simp, grind =] lemma swapMutateEquiv_apply (i j : Fin L) (x : Fin L → α) :
    swapMutateEquiv i j x = swapMutate i j x := rfl

/-- `PaperLib.GeneticAlgorithm.swapMutateEquiv` is its own inverse. -/
@[simp, grind =] lemma swapMutateEquiv_symm (i j : Fin L) :
    (swapMutateEquiv i j : (Fin L → α) ≃ (Fin L → α)).symm = swapMutateEquiv i j := rfl

/-- Locus-sum conservation under two-locus swap mutation. -/
theorem sum_swapMutate [AddCommMonoid α] (i j : Fin L) (x : Fin L → α) :
    (∑ k, swapMutate i j x k) = ∑ k, x k := Equiv.sum_comp (Equiv.swap i j) x

/-- Boolean Hamming-weight (`true`-count) conservation under two-locus swap mutation. -/
theorem card_true_swapMutate (i j : Fin L) (x : Fin L → Bool) :
    (Finset.univ.filter fun k ↦ swapMutate i j x k).card =
      (Finset.univ.filter fun k ↦ x k).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp (Equiv.swap i j) (fun k ↦ if x k = true then 1 else 0)

end Variation

/-! ### Elitist generational transitions, concrete survivor operator, and GA trajectories -/

section ElitistDynamics

section AbstractElitism
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
/-- Abstract elitist generational transition: population `P'` preserves or improves upon the
best fitness value of parent population `P`. -/
@[expose] def IsElitistTransition (fit : E → ℝ) (P P' : ι → E) : Prop :=
  bestPopVal fit P' ≤ bestPopVal fit P

/-- Definitional equality for `PaperLib.GeneticAlgorithm.IsElitistTransition`. -/
lemma isElitistTransition_def (fit : E → ℝ) (P P' : ι → E) :
    IsElitistTransition fit P P' = (bestPopVal fit P' ≤ bestPopVal fit P) := rfl

/-- Logical equivalence unfolding `PaperLib.GeneticAlgorithm.IsElitistTransition`. -/
@[simp, grind =] lemma isElitistTransition_iff {fit : E → ℝ} {P P' : ι → E} :
    IsElitistTransition fit P P' ↔ bestPopVal fit P' ≤ bestPopVal fit P := Iff.rfl

/-- Reflexivity of `PaperLib.GeneticAlgorithm.IsElitistTransition`. -/
theorem IsElitistTransition.refl (fit : E → ℝ) (P : ι → E) : IsElitistTransition fit P P := le_rfl

/-- Transitivity of `PaperLib.GeneticAlgorithm.IsElitistTransition`. -/
theorem IsElitistTransition.trans {fit : E → ℝ} {P₁ P₂ P₃ : ι → E}
    (h₁₂ : IsElitistTransition fit P₁ P₂) (h₂₃ : IsElitistTransition fit P₂ P₃) :
    IsElitistTransition fit P₁ P₃ := le_trans h₂₃ h₁₂

/-- Any sequence of elitist generational transitions produces an antitone `bestPopVal` sequence. -/
theorem antitone_bestPopVal_of_forall_isElitistTransition {fit : E → ℝ} {seq : ℕ → ι → E}
    (h : ∀ k, IsElitistTransition fit (seq k) (seq (k + 1))) :
    Antitone (fun k ↦ bestPopVal fit (seq k)) := antitone_nat_of_succ_le h

end AbstractElitism

section ConcreteSurvivor
variable {p : ℕ} {E : Type*}
/-- Combined parent-offspring pool over the lexicographic disjoint union
`Fin (p + 1) ⊕ₗ Fin (p + 1)`, ordering every parent slot `inl i` before every offspring slot
`inr j`. -/
@[expose] def parentOffspringPool (P C : Fin (p + 1) → E) : Fin (p + 1) ⊕ₗ Fin (p + 1) → E :=
  Sum.elim P C ∘ ofLex

/-- Definitional formula for `PaperLib.GeneticAlgorithm.parentOffspringPool`. -/
theorem parentOffspringPool_def (P C : Fin (p + 1) → E) :
    parentOffspringPool P C = Sum.elim P C ∘ ofLex := rfl

/-- Left (parent) slot evaluation of `PaperLib.GeneticAlgorithm.parentOffspringPool`. -/
@[simp, grind =] lemma parentOffspringPool_inl (P C : Fin (p + 1) → E) (i : Fin (p + 1)) :
    parentOffspringPool P C (toLex (Sum.inl i)) = P i := rfl

/-- Right (offspring) slot evaluation of `PaperLib.GeneticAlgorithm.parentOffspringPool`. -/
@[simp, grind =] lemma parentOffspringPool_inr (P C : Fin (p + 1) → E) (j : Fin (p + 1)) :
    parentOffspringPool P C (toLex (Sum.inr j)) = C j := rfl

/-- Concrete elitist survivor operator: places the global winner of `parentOffspringPool P C` at
slot `0`, and at slots `i ≠ 0` adopts `C i` iff `fit (C i) < fit (P i)`. -/
@[expose] noncomputable def elitistSurvivor (fit : E → ℝ) (P C : Fin (p + 1) → E) :
    Fin (p + 1) → E :=
  fun i ↦
    if i = 0 then parentOffspringPool P C (bestPopIdx fit (parentOffspringPool P C))
    else if fit (C i) < fit (P i) then C i else P i

/-- Definitional formula for `PaperLib.GeneticAlgorithm.elitistSurvivor`. -/
theorem elitistSurvivor_def (fit : E → ℝ) (P C : Fin (p + 1) → E) :
    elitistSurvivor fit P C = fun i ↦
      if i = 0 then parentOffspringPool P C (bestPopIdx fit (parentOffspringPool P C))
      else if fit (C i) < fit (P i) then C i else P i := rfl

/-- Elite slot `0` of `elitistSurvivor` holds the global winner of `parentOffspringPool P C`. -/
@[simp, grind =] lemma elitistSurvivor_zero (fit : E → ℝ) (P C : Fin (p + 1) → E) :
    elitistSurvivor fit P C 0 =
      parentOffspringPool P C (bestPopIdx fit (parentOffspringPool P C)) := rfl

/-- Non-elite slot `i ≠ 0` of `elitistSurvivor` performs greedy pairwise selection between `C i`
and `P i`. -/
lemma elitistSurvivor_of_ne_zero (fit : E → ℝ) (P C : Fin (p + 1) → E) {i : Fin (p + 1)}
    (hi : i ≠ 0) :
    elitistSurvivor fit P C i = if fit (C i) < fit (P i) then C i else P i := by
  simp [elitistSurvivor_def, hi]

/-- Fitness at slot `0` of `elitistSurvivor` equals `min (bestPopVal fit P) (bestPopVal fit C)`. -/
theorem fit_elitistSurvivor_zero_eq_min (fit : E → ℝ) (P C : Fin (p + 1) → E) :
    fit (elitistSurvivor fit P C 0) = min (bestPopVal fit P) (bestPopVal fit C) := by
  rw [elitistSurvivor_zero]
  change bestPopVal fit (parentOffspringPool P C) = _
  apply le_antisymm
  · refine le_min (le_bestPopVal_iff.mpr fun i ↦ ?_) (le_bestPopVal_iff.mpr fun j ↦ ?_)
    · simpa using bestPopVal_le fit (parentOffspringPool P C) (toLex (Sum.inl i))
    · simpa using bestPopVal_le fit (parentOffspringPool P C) (toLex (Sum.inr j))
  · refine le_bestPopVal_iff.mpr fun z ↦ ?_
    rw [← toLex_ofLex z]; rcases ofLex z with i | j
    · exact (min_le_left _ _).trans (bestPopVal_le fit P i)
    · exact (min_le_right _ _).trans (bestPopVal_le fit C j)

/-- Elite slot `0` of `elitistSurvivor` dominates every parent `P j`. -/
theorem fit_elitistSurvivor_zero_le_parent (fit : E → ℝ) (P C : Fin (p + 1) → E)
    (j : Fin (p + 1)) : fit (elitistSurvivor fit P C 0) ≤ fit (P j) :=
  (fit_elitistSurvivor_zero_eq_min fit P C).trans_le
    ((min_le_left _ _).trans (bestPopVal_le fit P j))

/-- Elite slot `0` of `elitistSurvivor` dominates every candidate offspring `C j`. -/
theorem fit_elitistSurvivor_zero_le_offspring (fit : E → ℝ) (P C : Fin (p + 1) → E)
    (j : Fin (p + 1)) : fit (elitistSurvivor fit P C 0) ≤ fit (C j) :=
  (fit_elitistSurvivor_zero_eq_min fit P C).trans_le
    ((min_le_right _ _).trans (bestPopVal_le fit C j))

/-- At non-elite slot `i ≠ 0`, `fit (elitistSurvivor fit P C i) = min (fit (C i)) (fit (P i))`. -/
theorem fit_elitistSurvivor_of_ne_zero_eq_min (fit : E → ℝ) (P C : Fin (p + 1) → E)
    {i : Fin (p + 1)} (hi : i ≠ 0) :
    fit (elitistSurvivor fit P C i) = min (fit (C i)) (fit (P i)) := by
  rw [elitistSurvivor_of_ne_zero fit P C hi]
  split_ifs with hlt
  · exact (min_eq_left hlt.le).symm
  · exact (min_eq_right (not_lt.mp hlt)).symm

/-- Every slot `i` of `elitistSurvivor` has fitness at most `fit (P i)`. -/
theorem fit_elitistSurvivor_le_parent (fit : E → ℝ) (P C : Fin (p + 1) → E) (i : Fin (p + 1)) :
    fit (elitistSurvivor fit P C i) ≤ fit (P i) := by
  by_cases hi : i = 0
  · subst hi; exact fit_elitistSurvivor_zero_le_parent fit P C 0
  · exact (fit_elitistSurvivor_of_ne_zero_eq_min fit P C hi).trans_le (min_le_right _ _)

/-- Exact population-best formula for `elitistSurvivor`:
`bestPopVal fit (elitistSurvivor fit P C) = min (bestPopVal fit P) (bestPopVal fit C)`. -/
@[simp, grind =] theorem bestPopVal_elitistSurvivor_eq_min (fit : E → ℝ) (P C : Fin (p + 1) → E) :
    bestPopVal fit (elitistSurvivor fit P C) = min (bestPopVal fit P) (bestPopVal fit C) := by
  apply le_antisymm
  · exact (bestPopVal_le fit (elitistSurvivor fit P C) 0).trans_eq
      (fit_elitistSurvivor_zero_eq_min fit P C)
  · refine le_bestPopVal_iff.mpr fun i ↦ ?_
    by_cases hi : i = 0
    · subst hi; exact (fit_elitistSurvivor_zero_eq_min fit P C).ge
    · rw [fit_elitistSurvivor_of_ne_zero_eq_min fit P C hi]
      exact le_min ((min_le_right _ _).trans (bestPopVal_le fit C i))
        ((min_le_left _ _).trans (bestPopVal_le fit P i))

/-- `elitistSurvivor` never worsens `bestPopVal` relative to parent population `P`. -/
theorem bestPopVal_elitistSurvivor_le_left (fit : E → ℝ) (P C : Fin (p + 1) → E) :
    bestPopVal fit (elitistSurvivor fit P C) ≤ bestPopVal fit P :=
  (bestPopVal_elitistSurvivor_eq_min fit P C).trans_le (min_le_left _ _)

/-- `elitistSurvivor` achieves `bestPopVal` at most `fit (C j)` for every offspring `j`. -/
theorem bestPopVal_elitistSurvivor_le_offspring (fit : E → ℝ) (P C : Fin (p + 1) → E)
    (j : Fin (p + 1)) : bestPopVal fit (elitistSurvivor fit P C) ≤ fit (C j) :=
  (bestPopVal_elitistSurvivor_eq_min fit P C).trans_le
    ((min_le_right _ _).trans (bestPopVal_le fit C j))

/-- `elitistSurvivor` always defines an elitist transition from `P`. -/
theorem isElitistTransition_elitistSurvivor (fit : E → ℝ) (P C : Fin (p + 1) → E) :
    IsElitistTransition fit P (elitistSurvivor fit P C) :=
  bestPopVal_elitistSurvivor_le_left fit P C

/-- `elitistSurvivor` preserves membership in any subset `S : Set E` shared by `P` and `C`. -/
theorem elitistSurvivor_mem {S : Set E} (fit : E → ℝ) {P C : Fin (p + 1) → E}
    (hP : ∀ i, P i ∈ S) (hC : ∀ i, C i ∈ S) (i : Fin (p + 1)) :
    elitistSurvivor fit P C i ∈ S := by
  by_cases hi : i = 0
  · subst hi; rw [elitistSurvivor_zero]
    obtain ⟨j | j, hidx⟩ : ∃ s, toLex s = bestPopIdx fit (parentOffspringPool P C) := ⟨_, rfl⟩
    · rw [← hidx, parentOffspringPool_inl]; exact hP j
    · rw [← hidx, parentOffspringPool_inr]; exact hC j
  · rw [elitistSurvivor_of_ne_zero fit P C hi]
    split_ifs
    · exact hC i
    · exact hP i

/-- Consensus stability of `elitistSurvivor`: if `P` is constant at `x₀` and no offspring strictly
beats `x₀`, then `elitistSurvivor fit P C = P`. -/
theorem elitistSurvivor_eq_self_of_consensus (fit : E → ℝ) {P C : Fin (p + 1) → E} {x₀ : E}
    (hP : ∀ i, P i = x₀) (hC : ∀ j, fit x₀ ≤ fit (C j)) :
    elitistSurvivor fit P C = P := by
  have hwin : bestPopIdx fit (parentOffspringPool P C) = toLex (Sum.inl 0) := by
    refine bestPopIdx_eq_iff.mpr ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨j | j, rfl⟩ : ∃ s, toLex s = z := ⟨ofLex z, rfl⟩
      · rw [parentOffspringPool_inl, parentOffspringPool_inl, hP 0, hP j]
      · simpa [hP 0] using hC j
    · obtain ⟨j | j, rfl⟩ : ∃ s, toLex s = z := ⟨ofLex z, rfl⟩
      · exact absurd (Sum.Lex.inl_lt_inl_iff.mp hz) (Fin.not_lt_zero j)
      · exact absurd hz Sum.Lex.not_inr_lt_inl
  ext i
  by_cases hi : i = 0
  · subst hi; rw [elitistSurvivor_zero, hwin, parentOffspringPool_inl]
  · have hnot : ¬ fit (C i) < fit (P i) := not_lt.mpr (hP i ▸ hC i)
    simp [elitistSurvivor_of_ne_zero fit P C hi, hnot]

/-- `elitistSurvivor` fixes a shared constant parent and offspring population `fun _ ↦ x₀`. -/
@[simp] theorem elitistSurvivor_const (fit : E → ℝ) (x₀ : E) :
    elitistSurvivor fit (fun _ : Fin (p + 1) ↦ x₀) (fun _ : Fin (p + 1) ↦ x₀) =
      fun _ ↦ x₀ := elitistSurvivor_eq_self_of_consensus fit (fun _ ↦ rfl) (fun _ ↦ le_rfl)

/-- Elitist GA generational trajectory generated from `initPop` by iterating `elitistSurvivor`
with generation-indexed offspring generator `offspringGen`. -/
@[expose] noncomputable def gaTrajectory (fit : E → ℝ) (initPop : Fin (p + 1) → E)
    (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E)) : ℕ → Fin (p + 1) → E
  | 0 => initPop
  | k + 1 =>
    let pop := gaTrajectory fit initPop offspringGen k
    elitistSurvivor fit pop (offspringGen k pop)

/-- Generation `0` of `PaperLib.GeneticAlgorithm.gaTrajectory` equals `initPop`. -/
@[simp, grind =] lemma gaTrajectory_zero (fit : E → ℝ) (initPop : Fin (p + 1) → E)
    (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E)) :
    gaTrajectory fit initPop offspringGen 0 = initPop := rfl

/-- Generation `k + 1` of `PaperLib.GeneticAlgorithm.gaTrajectory` applies `elitistSurvivor`. -/
@[simp, grind =] lemma gaTrajectory_succ (fit : E → ℝ) (initPop : Fin (p + 1) → E)
    (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E)) (k : ℕ) :
    gaTrajectory fit initPop offspringGen (k + 1) =
      elitistSurvivor fit (gaTrajectory fit initPop offspringGen k)
        (offspringGen k (gaTrajectory fit initPop offspringGen k)) := rfl

/-- Every generational transition along `gaTrajectory` satisfies `IsElitistTransition`. -/
theorem isElitistTransition_gaTrajectory_succ (fit : E → ℝ) (initPop : Fin (p + 1) → E)
    (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E)) (k : ℕ) :
    IsElitistTransition fit (gaTrajectory fit initPop offspringGen k)
      (gaTrajectory fit initPop offspringGen (k + 1)) := by
  rw [gaTrajectory_succ]; exact isElitistTransition_elitistSurvivor fit _ _

/-- `bestPopVal` is antitone across generations along `PaperLib.GeneticAlgorithm.gaTrajectory`. -/
theorem antitone_bestPopVal_gaTrajectory (fit : E → ℝ) (initPop : Fin (p + 1) → E)
    (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E)) :
    Antitone (fun k ↦ bestPopVal fit (gaTrajectory fit initPop offspringGen k)) :=
  antitone_bestPopVal_of_forall_isElitistTransition
    (isElitistTransition_gaTrajectory_succ fit initPop offspringGen)

/-- Strict sublevel persistence: `bestPopVal < B` at generation `k` persists for all `k' ≥ k`. -/
theorem bestPopVal_gaTrajectory_lt_of_lt (fit : E → ℝ) (initPop : Fin (p + 1) → E)
    (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E)) {k k' : ℕ} {B : ℝ}
    (hkk' : k ≤ k') (hB : bestPopVal fit (gaTrajectory fit initPop offspringGen k) < B) :
    bestPopVal fit (gaTrajectory fit initPop offspringGen k') < B :=
  (antitone_bestPopVal_gaTrajectory fit initPop offspringGen hkk').trans_lt hB

/-- Non-strict sublevel persistence: `bestPopVal ≤ B` at step `k` persists for all `k' ≥ k`. -/
theorem bestPopVal_gaTrajectory_le_of_le (fit : E → ℝ) (initPop : Fin (p + 1) → E)
    (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E)) {k k' : ℕ} {B : ℝ}
    (hkk' : k ≤ k') (hB : bestPopVal fit (gaTrajectory fit initPop offspringGen k) ≤ B) :
    bestPopVal fit (gaTrajectory fit initPop offspringGen k') ≤ B :=
  (antitone_bestPopVal_gaTrajectory fit initPop offspringGen hkk').trans hB

/-- Consensus stability along `gaTrajectory`: if `initPop` is constant at `x₀` and `offspringGen`
never strictly beats `fit x₀` from `initPop`, every generation equals `initPop`. -/
theorem gaTrajectory_eq_initPop_of_consensus (fit : E → ℝ) {initPop : Fin (p + 1) → E}
    {offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E)} {x₀ : E}
    (hP : ∀ i, initPop i = x₀) (hC : ∀ k j, fit x₀ ≤ fit (offspringGen k initPop j)) (k : ℕ) :
    gaTrajectory fit initPop offspringGen k = initPop := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gaTrajectory_succ, ih]
    exact elitistSurvivor_eq_self_of_consensus fit hP (hC k)

end ConcreteSurvivor
end ElitistDynamics

/-! ### Constraint-violation count penalization and constrained minimizer equivalence -/

section Penalization
variable {κ E : Type*}
/-- Point `x` is constraint-feasible for `cs : κ → E → Prop` when every constraint `c : κ` holds at
`x`. -/
@[expose] def IsConstraintFeasible (cs : κ → E → Prop) (x : E) : Prop := ∀ c : κ, cs c x

/-- Definitional equality for `PaperLib.GeneticAlgorithm.IsConstraintFeasible`. -/
lemma isConstraintFeasible_def (cs : κ → E → Prop) (x : E) :
    IsConstraintFeasible cs x = ∀ c : κ, cs c x := rfl

/-- Logical equivalence unfolding `PaperLib.GeneticAlgorithm.IsConstraintFeasible`. -/
@[grind =] lemma isConstraintFeasible_iff {cs : κ → E → Prop} {x : E} :
    IsConstraintFeasible cs x ↔ ∀ c : κ, cs c x := Iff.rfl
variable [Fintype κ]
/-- Cardinality of the set of constraints in `κ` violated by `x`. -/
@[expose] noncomputable def violationCount (cs : κ → E → Prop) (x : E) : ℕ :=
  (@Finset.filter κ (fun c ↦ ¬ cs c x) (Classical.decPred _) Finset.univ).card

/-- Definitional formula for `PaperLib.GeneticAlgorithm.violationCount`. -/
theorem violationCount_def (cs : κ → E → Prop) (x : E) : violationCount cs x =
      (@Finset.filter κ (fun c ↦ ¬ cs c x) (Classical.decPred _) Finset.univ).card := rfl

/-- Computable-filter bridge for `PaperLib.GeneticAlgorithm.violationCount` when `c ↦ cs c x` is
decidable. -/
theorem violationCount_eq_card_filter (cs : κ → E → Prop) (x : E) [DecidablePred fun c ↦ cs c x] :
    violationCount cs x = (Finset.univ.filter fun c ↦ ¬ cs c x).card := by
  rw [violationCount_def]; congr 1; ext c; simp only [Finset.mem_filter]

/-- Parameter-free violation-penalized fitness `f x + violationCount cs x`. -/
@[expose] noncomputable def penalizedFitness (f : E → ℝ) (cs : κ → E → Prop) (x : E) : ℝ :=
  f x + (violationCount cs x : ℝ)

/-- Definitional formula for `PaperLib.GeneticAlgorithm.penalizedFitness`. -/
theorem penalizedFitness_def (f : E → ℝ) (cs : κ → E → Prop) (x : E) :
    penalizedFitness f cs x = f x + (violationCount cs x : ℝ) := rfl

/-- Evaluation formula for `PaperLib.GeneticAlgorithm.penalizedFitness`. -/
@[simp, grind =] lemma penalizedFitness_apply (f : E → ℝ) (cs : κ → E → Prop) (x : E) :
    penalizedFitness f cs x = f x + (violationCount cs x : ℝ) := rfl

/-- `violationCount cs x = 0` if and only if `x` is constraint-feasible. -/
@[simp, grind =] theorem violationCount_eq_zero_iff {cs : κ → E → Prop} {x : E} :
    violationCount cs x = 0 ↔ IsConstraintFeasible cs x := by
  classical
  rw [violationCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [isConstraintFeasible_iff]

/-- `0 < violationCount cs x` if and only if `x` is constraint-infeasible. -/
theorem violationCount_pos_iff {cs : κ → E → Prop} {x : E} :
    0 < violationCount cs x ↔ ¬ IsConstraintFeasible cs x := by
  rw [Nat.pos_iff_ne_zero, ne_eq, violationCount_eq_zero_iff]

/-- `1 ≤ violationCount cs x` if and only if `x` is constraint-infeasible. -/
@[simp, grind =] theorem one_le_violationCount_iff {cs : κ → E → Prop} {x : E} :
    1 ≤ violationCount cs x ↔ ¬ IsConstraintFeasible cs x := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, violationCount_pos_iff]

/-- `violationCount cs x` never exceeds the total number of constraints `Fintype.card κ`. -/
theorem violationCount_le_card (cs : κ → E → Prop) (x : E) :
    violationCount cs x ≤ Fintype.card κ := by
  classical rw [violationCount_eq_card_filter]; exact Finset.card_filter_le Finset.univ _

/-- On constraint-feasible points, `penalizedFitness f cs x` coincides with `f x`. -/
theorem penalizedFitness_of_isConstraintFeasible {f : E → ℝ} {cs : κ → E → Prop} {x : E}
    (hx : IsConstraintFeasible cs x) : penalizedFitness f cs x = f x := by
  rw [penalizedFitness_apply, violationCount_eq_zero_iff.mpr hx, Nat.cast_zero, add_zero]

/-- `penalizedFitness f cs x` always bounds `f x` from above. -/
theorem le_penalizedFitness (f : E → ℝ) (cs : κ → E → Prop) (x : E) :
    f x ≤ penalizedFitness f cs x := by
  rw [penalizedFitness_apply]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- On any constraint-infeasible point `x`, `f x + 1 ≤ penalizedFitness f cs x`. -/
theorem add_one_le_penalizedFitness_of_not_isConstraintFeasible {f : E → ℝ}
    {cs : κ → E → Prop} {x : E} (hx : ¬ IsConstraintFeasible cs x) :
    f x + 1 ≤ penalizedFitness f cs x := by
  have hcount : (1 : ℝ) ≤ (violationCount cs x : ℝ) := by
    exact_mod_cast one_le_violationCount_iff.mpr hx
  linarith [penalizedFitness_apply f cs x]

/-- Any point with `0 ≤ f x` and `penalizedFitness f cs x < 1` is constraint-feasible. -/
theorem isConstraintFeasible_of_penalizedFitness_lt_one {f : E → ℝ} {cs : κ → E → Prop} {x : E}
    (hfx : 0 ≤ f x) (hpen : penalizedFitness f cs x < 1) : IsConstraintFeasible cs x := by
  by_contra hx
  linarith [add_one_le_penalizedFitness_of_not_isConstraintFeasible (f := f) hx]

/-- Strict feasibility-first separation: under `f x < 1` and `0 ≤ f y`, every constraint-feasible
point `x` has strictly smaller `penalizedFitness` than every infeasible point `y`. -/
theorem penalizedFitness_lt_of_feasible_of_infeasible {f : E → ℝ} {cs : κ → E → Prop} {x y : E}
    (hx : IsConstraintFeasible cs x) (hy : ¬ IsConstraintFeasible cs y)
    (hfx : f x < 1) (hfy : 0 ≤ f y) :
    penalizedFitness f cs x < penalizedFitness f cs y := by
  linarith [penalizedFitness_of_isConstraintFeasible (f := f) hx,
    add_one_le_penalizedFitness_of_not_isConstraintFeasible (f := f) hy]

/-- Weak feasibility-first separation: under `f x ≤ 1` and `0 ≤ f y`, every constraint-feasible
point `x` has `penalizedFitness` at most that of any infeasible point `y`. -/
theorem penalizedFitness_le_of_feasible_of_infeasible {f : E → ℝ} {cs : κ → E → Prop} {x y : E}
    (hx : IsConstraintFeasible cs x) (hy : ¬ IsConstraintFeasible cs y)
    (hfx : f x ≤ 1) (hfy : 0 ≤ f y) :
    penalizedFitness f cs x ≤ penalizedFitness f cs y := by
  linarith [penalizedFitness_of_isConstraintFeasible (f := f) hx,
    add_one_le_penalizedFitness_of_not_isConstraintFeasible (f := f) hy]
section PenalizedTrajectory
local notation:max "penTraj" f:arg cs:arg P₀:arg G:arg k:arg =>
  gaTrajectory (penalizedFitness f cs) P₀ G k
/-- Feasibility persistence along elitist GA: once generation `k₀` contains a constraint-feasible
individual, the `bestPopIdx` winner at every generation `k ≥ k₀` is constraint-feasible. -/
theorem isConstraintFeasible_bestPopIdx_gaTrajectory {p : ℕ} {f : E → ℝ} {cs : κ → E → Prop}
    (hnonneg : ∀ z, 0 ≤ f z) (hunit : ∀ z, IsConstraintFeasible cs z → f z < 1)
    (initPop : Fin (p + 1) → E) (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E))
    {k₀ k : ℕ} (hfeas₀ : ∃ i, IsConstraintFeasible cs (penTraj f cs initPop offspringGen k₀ i))
    (hk : k₀ ≤ k) : IsConstraintFeasible cs (penTraj f cs initPop offspringGen k
      (bestPopIdx (penalizedFitness f cs) (penTraj f cs initPop offspringGen k))) := by
  obtain ⟨i₀, hi₀⟩ := hfeas₀
  have hlt₀ : bestPopVal (penalizedFitness f cs) (penTraj f cs initPop offspringGen k₀) < 1 :=
    (bestPopVal_le (penalizedFitness f cs) _ i₀).trans_lt
      ((penalizedFitness_of_isConstraintFeasible hi₀).trans_lt (hunit _ hi₀))
  have hltk := bestPopVal_gaTrajectory_lt_of_lt (penalizedFitness f cs) initPop offspringGen hk hlt₀
  rw [bestPopVal_def] at hltk
  exact isConstraintFeasible_of_penalizedFitness_lt_one (hnonneg _) hltk

/-- From generation `k₀` onward, `f` at `bestPopIdx` equals `bestPopVal (penalizedFitness f cs)`. -/
theorem f_bestPopIdx_gaTrajectory_eq_bestPopVal {p : ℕ} {f : E → ℝ} {cs : κ → E → Prop}
    (hnonneg : ∀ z, 0 ≤ f z) (hunit : ∀ z, IsConstraintFeasible cs z → f z < 1)
    (initPop : Fin (p + 1) → E) (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E))
    {k₀ k : ℕ} (hfeas₀ : ∃ i, IsConstraintFeasible cs (penTraj f cs initPop offspringGen k₀ i))
    (hk : k₀ ≤ k) : f (penTraj f cs initPop offspringGen k
      (bestPopIdx (penalizedFitness f cs) (penTraj f cs initPop offspringGen k))) =
      bestPopVal (penalizedFitness f cs) (penTraj f cs initPop offspringGen k) :=
  (penalizedFitness_of_isConstraintFeasible
    (isConstraintFeasible_bestPopIdx_gaTrajectory hnonneg hunit initPop offspringGen hfeas₀
      hk)).symm

/-- True-objective antitonicity along elitist GA after first feasibility at generation `k₀`. -/
theorem f_bestPopIdx_gaTrajectory_antitone_from {p : ℕ} {f : E → ℝ} {cs : κ → E → Prop}
    (hnonneg : ∀ z, 0 ≤ f z) (hunit : ∀ z, IsConstraintFeasible cs z → f z < 1)
    (initPop : Fin (p + 1) → E) (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E))
    {k₀ k₁ k₂ : ℕ} (hfeas₀ : ∃ i, IsConstraintFeasible cs (penTraj f cs initPop offspringGen k₀ i))
    (hk₁ : k₀ ≤ k₁) (hk₁₂ : k₁ ≤ k₂) :
    f (penTraj f cs initPop offspringGen k₂
        (bestPopIdx (penalizedFitness f cs) (penTraj f cs initPop offspringGen k₂))) ≤
      f (penTraj f cs initPop offspringGen k₁
        (bestPopIdx (penalizedFitness f cs) (penTraj f cs initPop offspringGen k₁))) := by
  rw [f_bestPopIdx_gaTrajectory_eq_bestPopVal hnonneg hunit initPop offspringGen hfeas₀
      (hk₁.trans hk₁₂),
    f_bestPopIdx_gaTrajectory_eq_bestPopVal hnonneg hunit initPop offspringGen hfeas₀ hk₁]
  exact antitone_bestPopVal_gaTrajectory (penalizedFitness f cs) initPop offspringGen hk₁₂

/-- `AntitoneOn` formulation of true-objective descent on `Set.Ici k₀`. -/
theorem antitoneOn_f_bestPopIdx_gaTrajectory {p : ℕ} {f : E → ℝ} {cs : κ → E → Prop}
    (hnonneg : ∀ z, 0 ≤ f z) (hunit : ∀ z, IsConstraintFeasible cs z → f z < 1)
    (initPop : Fin (p + 1) → E) (offspringGen : ℕ → (Fin (p + 1) → E) → (Fin (p + 1) → E))
    {k₀ : ℕ} (hfeas₀ : ∃ i, IsConstraintFeasible cs (penTraj f cs initPop offspringGen k₀ i)) :
    AntitoneOn (fun k ↦ f (penTraj f cs initPop offspringGen k
      (bestPopIdx (penalizedFitness f cs) (penTraj f cs initPop offspringGen k)))) (Set.Ici k₀) :=
  fun _ hk₁ _ _ hk₁₂ ↦
    f_bestPopIdx_gaTrajectory_antitone_from hnonneg hunit initPop offspringGen hfeas₀ hk₁ hk₁₂
end PenalizedTrajectory
/-- Exact global-minimizer equivalence: on any domain `S` containing a constraint-feasible point
with `0 ≤ f` on `S` and `f < 1` on feasible points of `S`, minimizing `penalizedFitness f cs` on
`S` is equivalent to constraint feasibility plus minimizing `f` on feasible points of `S`. -/
theorem isMinOn_penalizedFitness_iff {f : E → ℝ} {cs : κ → E → Prop} {S : Set E}
    (hfeas : ∃ x₀ ∈ S, IsConstraintFeasible cs x₀)
    (hS : ∀ z ∈ S, 0 ≤ f z ∧ (IsConstraintFeasible cs z → f z < 1))
    {x : E} (hx : x ∈ S) :
    IsMinOn (penalizedFitness f cs) S x ↔
      IsConstraintFeasible cs x ∧ IsMinOn f {z ∈ S | IsConstraintFeasible cs z} x := by
  simp only [isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hxfeas, hminf⟩ y hyS ↦ ?_⟩
  · obtain ⟨x₀, hx₀S, hx₀feas⟩ := hfeas
    have hlt : penalizedFitness f cs x < 1 :=
      (hmin x₀ hx₀S).trans_lt
        ((penalizedFitness_of_isConstraintFeasible hx₀feas).trans_lt ((hS x₀ hx₀S).2 hx₀feas))
    have hxfeas := isConstraintFeasible_of_penalizedFitness_lt_one (hS x hx).1 hlt
    refine ⟨hxfeas, fun y ⟨hyS, hyfeas⟩ ↦ ?_⟩
    rw [← penalizedFitness_of_isConstraintFeasible (f := f) hxfeas,
      ← penalizedFitness_of_isConstraintFeasible (f := f) hyfeas]
    exact hmin y hyS
  · by_cases hyfeas : IsConstraintFeasible cs y
    · rw [penalizedFitness_of_isConstraintFeasible hxfeas,
        penalizedFitness_of_isConstraintFeasible hyfeas]
      exact hminf y ⟨hyS, hyfeas⟩
    · exact (penalizedFitness_lt_of_feasible_of_infeasible hxfeas hyfeas
        ((hS x hx).2 hxfeas) (hS y hyS).1).le

/-- Unconstrained (`Set.univ`) specialization of
`PaperLib.GeneticAlgorithm.isMinOn_penalizedFitness_iff`. -/
theorem isMinOn_univ_penalizedFitness_iff {f : E → ℝ} {cs : κ → E → Prop}
    (hfeas : ∃ x₀, IsConstraintFeasible cs x₀)
    (hnonneg : ∀ z, 0 ≤ f z) (hunit : ∀ z, IsConstraintFeasible cs z → f z < 1) (x : E) :
    IsMinOn (penalizedFitness f cs) Set.univ x ↔
      IsConstraintFeasible cs x ∧ IsMinOn f {z | IsConstraintFeasible cs z} x := by
  simpa using isMinOn_penalizedFitness_iff (S := Set.univ)
    (by obtain ⟨x₀, hx₀⟩ := hfeas; exact ⟨x₀, Set.mem_univ x₀, hx₀⟩)
    (fun z _ ↦ ⟨hnonneg z, hunit z⟩) (Set.mem_univ x)

end Penalization

/-! ### Boundary sharpness and two-generation active GA trace witnesses -/

section Witnesses

/-- Coordinate constraints `z c = true` on `Fin 2 → Bool` for unit-boundary sharpness. -/
@[expose] def sharpConstraints (c : Fin 2) (z : Fin 2 → Bool) : Prop := z c = true

instance instDecidableSharpConstraints (c : Fin 2) (z : Fin 2 → Bool) :
    Decidable (sharpConstraints c z) := by unfold sharpConstraints; infer_instance

/-- Boundary-normalized objective `f z = 1` on `![true, true]` and `0` elsewhere on
`Fin 2 → Bool`. -/
@[expose] def sharpObj (z : Fin 2 → Bool) : ℝ := if z 0 && z 1 then 1 else 0

/-- Feasible witness chromosome `![true, true]` on `Fin 2 → Bool`. -/
@[expose] def sharpFeas : Fin 2 → Bool := ![true, true]

/-- Single-violation chromosome `![true, false]` on `Fin 2 → Bool`. -/
@[expose] def sharpInfeas : Fin 2 → Bool := ![true, false]

/-- `sharpFeas` satisfies all constraints in `sharpConstraints`. -/
theorem isConstraintFeasible_sharpFeas : IsConstraintFeasible sharpConstraints sharpFeas := by
  intro c; fin_cases c <;> rfl

/-- `sharpInfeas` violates `sharpConstraints`. -/
theorem not_isConstraintFeasible_sharpInfeas :
    ¬ IsConstraintFeasible sharpConstraints sharpInfeas := by
  intro h; have h1 := h 1; simp [sharpConstraints, sharpInfeas] at h1

/-- `sharpInfeas` violates exactly `1` constraint in `sharpConstraints`. -/
theorem violationCount_sharpInfeas : violationCount sharpConstraints sharpInfeas = 1 := by
  rw [violationCount_eq_card_filter]; decide

/-- `sharpObj` is nonnegative on `Fin 2 → Bool`. -/
theorem sharpObj_nonneg (z : Fin 2 → Bool) : 0 ≤ sharpObj z := by
  unfold sharpObj; split_ifs <;> norm_num

/-- `sharpObj` is bounded above by `1` on `Fin 2 → Bool`. -/
theorem sharpObj_le_one (z : Fin 2 → Bool) : sharpObj z ≤ 1 := by
  unfold sharpObj; split_ifs <;> norm_num

/-- `sharpObj` equals `1` at `sharpFeas` and `0` at `sharpInfeas`. -/
theorem sharpObj_sharpFeas_and_sharpInfeas : sharpObj sharpFeas = 1 ∧ sharpObj sharpInfeas = 0 :=
  ⟨by norm_num [sharpObj, sharpFeas], by norm_num [sharpObj, sharpInfeas]⟩

/-- Boundary sharpness witness: when `f x = 1` on feasible `sharpFeas` and `f y = 0` on
single-violation `sharpInfeas`, both have `penalizedFitness = 1`, refuting strict `<`. -/
theorem penalizedFitness_sharpFeas_eq_sharpInfeas :
    penalizedFitness sharpObj sharpConstraints sharpFeas = 1 ∧
      penalizedFitness sharpObj sharpConstraints sharpInfeas = 1 := by
  refine ⟨?_, ?_⟩
  · rw [penalizedFitness_of_isConstraintFeasible isConstraintFeasible_sharpFeas]
    exact sharpObj_sharpFeas_and_sharpInfeas.1
  · rw [penalizedFitness_apply, violationCount_sharpInfeas, sharpObj_sharpFeas_and_sharpInfeas.2]
    norm_num

/-- Sharpness for `isMinOn_penalizedFitness_iff`: under `f ≤ 1`, the infeasible chromosome
`sharpInfeas` globally minimizes `penalizedFitness sharpObj sharpConstraints` on `Set.univ`. -/
theorem isMinOn_univ_penalizedFitness_sharpInfeas :
    IsMinOn (penalizedFitness sharpObj sharpConstraints) Set.univ sharpInfeas := by
  rw [isMinOn_iff]
  intro z _
  rw [penalizedFitness_sharpFeas_eq_sharpInfeas.2]
  by_cases hz : IsConstraintFeasible sharpConstraints z
  · have h0 := hz 0; have h1 := hz 1
    rw [penalizedFitness_of_isConstraintFeasible hz]
    simp [sharpConstraints] at h0 h1
    simp [sharpObj, h0, h1]
  · linarith [add_one_le_penalizedFitness_of_not_isConstraintFeasible (f := sharpObj) hz,
      sharpObj_nonneg z]

/-- Two-constraint family on `Fin 4 → Bool`: exact active-allele count `2` and active locus `0`. -/
@[expose] def traceConstraints (c : Fin 2) (z : Fin 4 → Bool) : Prop :=
  if c = 0 then (Finset.univ.filter fun k : Fin 4 ↦ z k).card = 2 else z 0 = true

instance instDecidableTraceConstraints (c : Fin 2) (z : Fin 4 → Bool) :
    Decidable (traceConstraints c z) := by unfold traceConstraints; infer_instance

/-- Normalized linear objective `(z 0 + 4 * z 1 + 2 * z 2 + 3 * z 3) / 16` on `Fin 4 → Bool`. -/
@[expose] noncomputable def traceObj (z : Fin 4 → Bool) : ℝ :=
  ((if z 0 then (1 : ℝ) else 0) + (if z 1 then 4 else 0) +
    (if z 2 then 2 else 0) + (if z 3 then 3 else 0)) / 16

/-- Penalized fitness functional `penalizedFitness traceObj traceConstraints` on `Fin 4 → Bool`. -/
@[expose] noncomputable def traceFit (z : Fin 4 → Bool) : ℝ :=
  penalizedFitness traceObj traceConstraints z

/-- Definitional formula for `PaperLib.GeneticAlgorithm.traceFit`. -/
theorem traceFit_def (z : Fin 4 → Bool) :
    traceFit z = penalizedFitness traceObj traceConstraints z := rfl

/-- Initial two-chromosome population on `Fin 4 → Bool`, consisting of two infeasible parents. -/
@[expose] def traceInitPop : Fin 2 → (Fin 4 → Bool)
  | 0 => ![true, false, false, false]
  | 1 => ![false, true, false, true]

/-- Time-homogeneous evolutionary offspring generator on `Fin 4 → Bool`:
slot `0` applies `crossoverLeft 2` followed by `swapMutate 1 3`, while slot `1` applies
`swapMutate 1 2` to the elite slot `P 0`. -/
@[expose] def traceOffspringGen (_ : ℕ) (P : Fin 2 → (Fin 4 → Bool)) : Fin 2 → (Fin 4 → Bool)
  | 0 => swapMutate 1 3 (crossoverLeft 2 (P 0) (P 1))
  | 1 => swapMutate 1 2 (P 0)

/-- Active elitist GA trajectory on `Fin 4 → Bool`. -/
@[expose] noncomputable def tracePop : ℕ → Fin 2 → (Fin 4 → Bool) :=
  gaTrajectory traceFit traceInitPop traceOffspringGen

/-- `traceObj` is nonnegative on every chromosome in `Fin 4 → Bool`. -/
theorem traceObj_nonneg (z : Fin 4 → Bool) : 0 ≤ traceObj z := by
  unfold traceObj; cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> norm_num

/-- `traceObj` is strictly less than `1` on every chromosome in `Fin 4 → Bool`. -/
theorem traceObj_lt_one (z : Fin 4 → Bool) : traceObj z < 1 := by
  unfold traceObj; cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> norm_num

/-- Neither initial parent in `traceInitPop` is constraint-feasible. -/
theorem not_isConstraintFeasible_traceInitPop (i : Fin 2) :
    ¬ IsConstraintFeasible traceConstraints (traceInitPop i) := by
  fin_cases i
  · intro h; exact absurd (h 0) (by decide)
  · intro h; exact absurd (h 1) (by decide)

private lemma traceOffspring0_eq :
    traceOffspringGen 0 traceInitPop 0 = ![true, true, false, false] := by
  ext k; fin_cases k <;> decide

private lemma traceOffspring1_eq :
    traceOffspringGen 0 traceInitPop 1 = ![true, false, false, false] := by
  ext k; fin_cases k <;> decide

/-- Single-point crossover + swap mutation turns the two infeasible parents in `traceInitPop`
into a zero-penalty constraint-feasible child `![true, true, false, false]`. -/
theorem isConstraintFeasible_traceOffspring_zero :
    IsConstraintFeasible traceConstraints (traceOffspringGen 0 traceInitPop 0) := by
  rw [traceOffspring0_eq]; intro c; fin_cases c <;> decide

private lemma traceFit_eq_of_card {z : Fin 4 → Bool} {n : ℕ}
    (hc : (Finset.univ.filter fun i : Fin 2 ↦ ¬ traceConstraints i z).card = n) :
    traceFit z = traceObj z + (n : ℝ) := by
  rw [traceFit_def, penalizedFitness_apply, violationCount_eq_card_filter, hc]

private lemma traceFit_1000 : traceFit ![true, false, false, false] = 17 / 16 := by
  rw [traceFit_eq_of_card (n := 1) (by decide)]; norm_num [traceObj]

private lemma traceFit_0101 : traceFit ![false, true, false, true] = 23 / 16 := by
  rw [traceFit_eq_of_card (n := 1) (by decide)]; norm_num [traceObj]

private lemma traceFit_1100 : traceFit ![true, true, false, false] = 5 / 16 := by
  rw [traceFit_eq_of_card (n := 0) (by decide)]; norm_num [traceObj]

private lemma traceFit_1001 : traceFit ![true, false, false, true] = 4 / 16 := by
  rw [traceFit_eq_of_card (n := 0) (by decide)]; norm_num [traceObj]

private lemma traceFit_1010 : traceFit ![true, false, true, false] = 3 / 16 := by
  rw [traceFit_eq_of_card (n := 0) (by decide)]; norm_num [traceObj]

private lemma bestPopVal_fin2 (fit : (Fin 4 → Bool) → ℝ) (P : Fin 2 → (Fin 4 → Bool)) :
    bestPopVal fit P = min (fit (P 0)) (fit (P 1)) := by
  apply le_antisymm (le_min (bestPopVal_le fit P 0) (bestPopVal_le fit P 1))
  refine le_bestPopVal_iff.mpr fun i ↦ ?_
  fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma bestPopIdx_pool_inr {P C : Fin 2 → (Fin 4 → Bool)} {m : Fin 2}
    (hP0 : traceFit (C m) < traceFit (P 0)) (hP1 : traceFit (C m) < traceFit (P 1))
    (hCm0 : traceFit (C m) ≤ traceFit (C 0)) (hCm1 : traceFit (C m) ≤ traceFit (C 1))
    (hlt : ∀ j < m, traceFit (C m) < traceFit (C j)) :
    bestPopIdx traceFit (parentOffspringPool P C) = toLex (Sum.inr m) := by
  refine bestPopIdx_eq_iff.mpr ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨j | j, rfl⟩ : ∃ s, toLex s = z := ⟨ofLex z, rfl⟩
    · fin_cases j <;> [exact hP0.le; exact hP1.le]
    · fin_cases j <;> [exact hCm0; exact hCm1]
  · obtain ⟨j | j, rfl⟩ : ∃ s, toLex s = z := ⟨ofLex z, rfl⟩
    · fin_cases j <;> [exact hP0; exact hP1]
    · exact hlt j (Sum.Lex.inr_lt_inr_iff.mp hz)

/-- Generation-0 best penalized fitness of `tracePop` equals `17 / 16`. -/
theorem bestPopVal_tracePop_zero : bestPopVal traceFit (tracePop 0) = 17 / 16 := by
  rw [tracePop, gaTrajectory_zero, bestPopVal_fin2]
  change min (traceFit ![true, false, false, false]) (traceFit ![false, true, false, true]) = _
  rw [traceFit_1000, traceFit_0101]; norm_num

private lemma tracePop_one_eq : tracePop 1 = fun i : Fin 2 ↦
    if i = 0 then ![true, true, false, false] else ![true, false, false, false] := by
  have hP0 : traceFit (traceInitPop 0) = 17 / 16 := traceFit_1000
  have hP1 : traceFit (traceInitPop 1) = 23 / 16 := traceFit_0101
  have hC0 : traceFit (traceOffspringGen 0 traceInitPop 0) = 5 / 16 :=
    traceOffspring0_eq.symm ▸ traceFit_1100
  have hC1 : traceFit (traceOffspringGen 0 traceInitPop 1) = 17 / 16 :=
    traceOffspring1_eq.symm ▸ traceFit_1000
  have hwin : bestPopIdx traceFit
      (parentOffspringPool traceInitPop (traceOffspringGen 0 traceInitPop)) = toLex (Sum.inr 0) :=
    bestPopIdx_pool_inr (by linarith) (by linarith) le_rfl (by linarith)
      (fun j hj ↦ absurd hj (Fin.not_lt_zero j))
  ext i k; fin_cases i
  · change elitistSurvivor traceFit traceInitPop (traceOffspringGen 0 traceInitPop) 0 k = _
    rw [elitistSurvivor_zero, hwin, parentOffspringPool_inr, traceOffspring0_eq]; simp
  · change elitistSurvivor traceFit traceInitPop (traceOffspringGen 0 traceInitPop) 1 k = _
    have hlt : traceFit (traceOffspringGen 0 traceInitPop 1) < traceFit (traceInitPop 1) := by
      linarith
    rw [elitistSurvivor_of_ne_zero traceFit traceInitPop _ (by decide)]
    simp only [hlt, ↓reduceIte]; rw [traceOffspring1_eq]; simp

/-- Generation-1 best penalized fitness of `tracePop` equals `5 / 16`. -/
theorem bestPopVal_tracePop_one : bestPopVal traceFit (tracePop 1) = 5 / 16 := by
  have h0 : tracePop 1 0 = ![true, true, false, false] := by rw [tracePop_one_eq]; rfl
  have h1 : tracePop 1 1 = ![true, false, false, false] := by rw [tracePop_one_eq]; rfl
  rw [bestPopVal_fin2, h0, h1, traceFit_1100, traceFit_1000]; norm_num

/-- Every generation `k ≥ 1` along `tracePop` has a constraint-feasible `bestPopIdx` elite. -/
theorem isConstraintFeasible_tracePop_best_from_one {k : ℕ} (hk : 1 ≤ k) :
    IsConstraintFeasible traceConstraints (tracePop k (bestPopIdx traceFit (tracePop k))) := by
  have hfit : traceFit = penalizedFitness traceObj traceConstraints := rfl
  rw [tracePop, hfit]
  refine isConstraintFeasible_bestPopIdx_gaTrajectory traceObj_nonneg
    (fun z _ ↦ traceObj_lt_one z) traceInitPop traceOffspringGen (k₀ := 1) ⟨0, ?_⟩ hk
  rw [← hfit, ← tracePop, tracePop_one_eq]
  simpa [traceOffspring0_eq] using isConstraintFeasible_traceOffspring_zero

private lemma traceGen1Offspring0_eq :
    traceOffspringGen 1 (tracePop 1) 0 = ![true, false, false, true] := by
  rw [tracePop_one_eq]; ext k; fin_cases k <;> decide

private lemma traceGen1Offspring1_eq :
    traceOffspringGen 1 (tracePop 1) 1 = ![true, false, true, false] := by
  rw [tracePop_one_eq]; ext k; fin_cases k <;> decide

/-- Generation-2 best penalized fitness of `tracePop` equals `3 / 16`. -/
theorem bestPopVal_tracePop_two : bestPopVal traceFit (tracePop 2) = 3 / 16 := by
  change bestPopVal traceFit (elitistSurvivor traceFit (tracePop 1)
    (traceOffspringGen 1 (tracePop 1))) = 3 / 16
  rw [bestPopVal_elitistSurvivor_eq_min, bestPopVal_tracePop_one, bestPopVal_fin2,
    traceGen1Offspring0_eq, traceGen1Offspring1_eq, traceFit_1001, traceFit_1010]; norm_num

/-- Strict two-generation descent: `bestPopVal` drops `17 / 16 → 5 / 16 → 3 / 16`. -/
theorem bestPopVal_tracePop_strict_descent :
    bestPopVal traceFit (tracePop 2) < bestPopVal traceFit (tracePop 1) ∧
      bestPopVal traceFit (tracePop 1) < bestPopVal traceFit (tracePop 0) := by
  rw [bestPopVal_tracePop_zero, bestPopVal_tracePop_one, bestPopVal_tracePop_two]; norm_num

/-- At generation `2`, `tracePop 2 0` globally minimizes `traceObj` over feasible chromosomes. -/
theorem isMinOn_traceObj_tracePop_two :
    IsMinOn traceObj {z : Fin 4 → Bool | IsConstraintFeasible traceConstraints z}
      (tracePop 2 0) := by
  have hpop2_zero : tracePop 2 0 = ![true, false, true, false] := by
    have hP0 : traceFit (tracePop 1 0) = 5 / 16 := by rw [tracePop_one_eq]; exact traceFit_1100
    have hP1 : traceFit (tracePop 1 1) = 17 / 16 := by rw [tracePop_one_eq]; exact traceFit_1000
    have hC0 := traceGen1Offspring0_eq.symm ▸ traceFit_1001
    have hC1 := traceGen1Offspring1_eq.symm ▸ traceFit_1010
    have hwin : bestPopIdx traceFit
        (parentOffspringPool (tracePop 1) (traceOffspringGen 1 (tracePop 1))) = toLex (Sum.inr 1) :=
      bestPopIdx_pool_inr (by linarith) (by linarith) (by linarith) le_rfl (fun j hj ↦ by
        fin_cases j <;> [dsimp; exact absurd hj (by decide)]; linarith)
    change elitistSurvivor traceFit (tracePop 1) (traceOffspringGen 1 (tracePop 1)) 0 = _
    rw [elitistSurvivor_zero, hwin, parentOffspringPool_inr, traceGen1Offspring1_eq]
  rw [hpop2_zero, isMinOn_iff]; intro z hz
  have hz_eq : z = ![z 0, z 1, z 2, z 3] := by ext k; fin_cases k <;> rfl
  have hz0 : z 0 = true := hz 1; have hzcard : traceConstraints 0 z := hz 0
  rw [hz_eq, hz0] at hzcard ⊢
  cases b1 : z 1 <;> cases b2 : z 2 <;> cases b3 : z 3 <;> rw [b1, b2, b3] at hzcard
  all_goals first | exact absurd hzcard (by decide) | (simp [traceObj]; norm_num)

end Witnesses

end PaperLib.GeneticAlgorithm

end
