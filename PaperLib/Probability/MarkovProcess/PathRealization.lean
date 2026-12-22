module

public import PaperLib.Probability.MarkovProcess.RateEvolution
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension

import PaperLib.Probability.MarkovProcess.ContinuousMixing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Continuous-Time Path-Space Realization of Finite-State Markov Processes

This module bridges `Matrix.markovEvolution` (`PaperLib.Probability.MarkovProcess.RateEvolution`)
and `MeasureTheory.projectiveLimitExtension`
(`PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension`) to construct the
continuous-time path-space probability measure of any time-inhomogeneous finite-state Markov jump
process on `∀ s : Set.Ici t₀, S` (`0 ≤ t₀`), prove its finite-dimensional and one-time marginal
laws, and establish the general Markovian coupling path-law projection theorem:

1. **Sorted-Time Cylinder Weights & Projective Family**: transition chain products
   `Matrix.markovChainProd`, initial-weighted finite-dimensional weights `Matrix.markovListWeight`,
   the finite-dimensional marginal family `Matrix.markovProjectiveFamily` along `I.sort (· ≤ ·)`,
   nonnegativity, `isProjectiveMeasureFamily_markovProjectiveFamily` (by induction on `(J \ I).card`
   reducing to one-point marginalization `insert u I`), and
   `isProbabilityMeasure_markovProjectiveFamily`.
2. **Path-Space Measure & Marginal Laws**: `Matrix.markovPathLaw` via
   `MeasureTheory.projectiveLimitExtension`, `isProbabilityMeasure_markovPathLaw`,
   finite-dimensional marginal law `map_restrict_markovPathLaw`, one-time marginal evaluation
   `map_eval_markovPathLaw_singleton`, Dirac marginal identity
   `markovPathLaw_eval_singleton_dirac`, and Dirac coordinate expectation
   `integral_eval_markovPathLaw_dirac`.
3. **General Markovian Coupling Path-Law Projection Theorem**: transition-evolution coordinate
   projections `Matrix.markovEvolution_proj_fst` and `Matrix.markovEvolution_proj_snd` via
   `Matrix.eqOn_markovFlow_of_ac`, and path-space law projections `Matrix.markovPathLaw_map_fst_eq`
   and `Matrix.markovPathLaw_map_snd_eq` via
   `MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit`.
4. **Non-Vacuity & Sharpness Witnesses on `Fin 2`**: explicit flip-process path evaluation
   `Matrix.markovPathLaw_flipGeneratorFinTwo_eval`, nontrivial synchronous coupling witness
   `Matrix.exists_markovPathLaw_coupling_fin_two`, and projection-hypothesis sharpness witness
   `Matrix.not_markovPathLaw_map_fst_eq_zero_vs_flip`.

## Main declarations

* `Matrix.markovChainProd`, `Matrix.markovChainProd_def`, `Matrix.markovChainProd_nil`,
  `Matrix.markovChainProd_cons`, `Matrix.markovChainProd_nonneg`.
* `Matrix.markovListWeight`, `Matrix.markovListWeight_def`, `Matrix.markovListWeight_nil`,
  `Matrix.markovListWeight_cons`, `Matrix.markovListWeight_nonneg`.
* `Matrix.markovProjectiveFamily`, `Matrix.markovProjectiveFamily_def`,
  `Matrix.markovProjectiveFamily_apply`, `Matrix.markovProjectiveFamily_singleton`,
  `Matrix.markovProjectiveFamily_real_singleton`,
  `Matrix.isProjectiveMeasureFamily_markovProjectiveFamily`,
  `Matrix.isProbabilityMeasure_markovProjectiveFamily`.
* `Matrix.markovPathLaw`, `Matrix.markovPathLaw_def`, `Matrix.markovPathLaw_of_not`,
  `Matrix.isProjectiveLimit_markovPathLaw`, `Matrix.isProbabilityMeasure_markovPathLaw`,
  `Matrix.map_restrict_markovPathLaw`, `Matrix.markovPathLaw_cylinder`,
  `Matrix.map_eval_markovPathLaw_singleton`, `Matrix.markovPathLaw_eval_singleton`,
  `Matrix.markovPathLaw_eval_singleton_dirac`, `Matrix.integral_eval_markovPathLaw`,
  `Matrix.integral_eval_markovPathLaw_dirac`.
* `Matrix.markovEvolution_proj_fst`, `Matrix.markovEvolution_proj_snd`,
  `Matrix.markovPathLaw_map_fst_eq`, `Matrix.markovPathLaw_map_snd_eq`.
* `Matrix.markovPathLaw_flipGeneratorFinTwo_eval`,
  `Matrix.exists_markovPathLaw_coupling_fin_two`,
  `Matrix.not_markovPathLaw_map_fst_eq_zero_vs_flip`.

## References

* Alekos Cecchin, Luca Di Persio, Nicola Fraccarolo, *A uniqueness result for finite-state mean
  field games with non-separable Hamiltonian*, arXiv:2607.22537 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix

namespace Matrix

/-! ### 1. Sorted-time cylinder weights and projective family -/

section ListHelpers

private noncomputable def sortedPathPairs {S : Type*} {t₀ : ℝ}
    (I : Finset (Set.Ici t₀)) (y : ∀ _ : I, S) : List (Set.Ici t₀ × S) :=
  (I.sort (· ≤ ·)).attach.map fun s ↦ (s.val, y ⟨s.val, (Finset.mem_sort (· ≤ ·)).mp s.property⟩)

private lemma sortedPathPairs_map_fst {S : Type*} {t₀ : ℝ}
    (I : Finset (Set.Ici t₀)) (y : ∀ _ : I, S) :
    (sortedPathPairs I y).map Prod.fst = I.sort (· ≤ ·) := by
  refine List.ext_getElem (by simp [sortedPathPairs]) fun i hi₁ hi₂ ↦ ?_
  simp [sortedPathPairs]

private lemma sortedPathPairs_isChain {S : Type*} {t₀ : ℝ}
    (I : Finset (Set.Ici t₀)) (y : ∀ _ : I, S) :
    ((sortedPathPairs I y).map Prod.fst).IsChain (· ≤ ·) := by
  rw [sortedPathPairs_map_fst]
  exact (I.sortedLT_sort.sortedLE).isChain

private lemma mem_sortedPathPairs {S : Type*} {t₀ : ℝ} {I : Finset (Set.Ici t₀)}
    {y : ∀ _ : I, S} {p : Set.Ici t₀ × S} :
    p ∈ sortedPathPairs I y ↔ ∃ h : p.1 ∈ I, p.2 = y ⟨p.1, h⟩ := by
  simp only [sortedPathPairs, List.mem_map, List.mem_attach, true_and]
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩
    exact ⟨(Finset.mem_sort (· ≤ ·)).mp hs, rfl⟩
  · rintro ⟨h, hp2⟩
    refine ⟨⟨p.1, (Finset.mem_sort (· ≤ ·)).mpr h⟩, ?_⟩
    exact Prod.ext rfl hp2.symm

private noncomputable def insertTimeState {S : Type*} {t₀ : ℝ}
    (u : Set.Ici t₀) (x : S) : List (Set.Ici t₀ × S) → List (Set.Ici t₀ × S)
  | [] => [(u, x)]
  | (v, y) :: l => if u ≤ v then (u, x) :: (v, y) :: l else (v, y) :: insertTimeState u x l

private lemma insertTimeState_map_fst {S : Type*} {t₀ : ℝ}
    (u : Set.Ici t₀) (x : S) (l : List (Set.Ici t₀ × S)) :
    (insertTimeState u x l).map Prod.fst = (l.map Prod.fst).orderedInsert (· ≤ ·) u := by
  induction l with
  | nil => simp [insertTimeState]
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    dsimp only [insertTimeState, List.map_cons]
    split_ifs with h
    · simp [List.orderedInsert_cons, h]
    · simp [List.orderedInsert_cons, h, ih]

private lemma mem_insertTimeState {S : Type*} {t₀ : ℝ} {u : Set.Ici t₀} {x : S}
    {l : List (Set.Ici t₀ × S)} {p : Set.Ici t₀ × S} :
    p ∈ insertTimeState u x l ↔ p = (u, x) ∨ p ∈ l := by
  induction l with
  | nil => simp [insertTimeState]
  | cons q rest ih =>
    rcases q with ⟨v, y⟩
    dsimp only [insertTimeState]
    split_ifs
    · simp [or_left_comm, or_comm]
    · simp only [List.mem_cons, ih]
      tauto

private lemma finset_sort_insert {α : Type*} [LinearOrder α] {I : Finset α} {u : α}
    (hu : u ∉ I) :
    (insert u I).sort (· ≤ ·) = (I.sort (· ≤ ·)).orderedInsert (· ≤ ·) u := by
  refine ((Finset.sort_perm_toList (insert u I) (· ≤ ·)).trans ?_).eq_of_pairwise'
    (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort I (· ≤ ·)).orderedInsert u _)
  have hperm : List.Perm (insert u I).toList (u :: I.toList) := by
    rw [← Multiset.coe_eq_coe, Finset.coe_toList]
    change (insert u I).val = u ::ₘ (I.toList : Multiset α)
    rw [Finset.coe_toList, Finset.insert_val_of_notMem hu]
  exact hperm.trans (((Finset.sort_perm_toList I (· ≤ ·)).symm.cons u).trans
    (List.perm_orderedInsert (· ≤ ·) u (I.sort (· ≤ ·))).symm)

private lemma list_pair_eq_of_map_fst_eq {S : Type*} {t₀ : ℝ} {L₁ L₂ : List (Set.Ici t₀ × S)}
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsnd : ∀ p ∈ L₁, ∀ q ∈ L₂, p.1 = q.1 → p.2 = q.2) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at hfst
  | cons p₁ rest₁ ih =>
    cases L₂ with
    | nil => simp at hfst
    | cons p₂ rest₂ =>
      simp only [List.map_cons, List.cons.injEq] at hfst
      have hp : p₁ = p₂ :=
        Prod.ext hfst.1 (hsnd p₁ (by simp) p₂ (by simp) hfst.1)
      have hrest : rest₁ = rest₂ :=
        ih hfst.2 fun p hp1 q hq2 heq ↦
          hsnd p (List.mem_cons_of_mem _ hp1) q (List.mem_cons_of_mem _ hq2) heq
      rw [hp, hrest]

private noncomputable def insertPathVal {S : Type*} {t₀ : ℝ} {I : Finset (Set.Ici t₀)}
    (u : Set.Ici t₀) (y : ∀ _ : I, S) (x : S) : ∀ _ : ↥(insert u I), S :=
  fun s ↦ if h : s.val = u then x else y ⟨s.val, (Finset.mem_insert.mp s.property).resolve_left h⟩

private lemma sortedPathPairs_insert {S : Type*} {t₀ : ℝ} {I : Finset (Set.Ici t₀)}
    {u : Set.Ici t₀} (hu : u ∉ I) (y : ∀ _ : I, S) (x : S) :
    sortedPathPairs (insert u I) (insertPathVal u y x) =
      insertTimeState u x (sortedPathPairs I y) := by
  refine list_pair_eq_of_map_fst_eq ?_ ?_
  · rw [sortedPathPairs_map_fst, insertTimeState_map_fst, sortedPathPairs_map_fst]
    convert finset_sort_insert hu
  · intro p hp q hq hpq
    obtain ⟨hpI, hp2⟩ := mem_sortedPathPairs.mp hp
    rw [hp2]
    rcases mem_insertTimeState.mp hq with rfl | hqI
    · simp [insertPathVal, show p.1 = u from hpq]
    · obtain ⟨hqI, hq2⟩ := mem_sortedPathPairs.mp hqI
      have hne : p.1 ≠ u := fun heq ↦ hu (heq ▸ hpq ▸ hqI)
      simp only [insertPathVal]
      rw [dite_eq_right hne, hq2]
      congr 1
      exact Subtype.ext hpq

private noncomputable def piInsertEquiv {S : Type*} {t₀ : ℝ} {I : Finset (Set.Ici t₀)}
    {u : Set.Ici t₀} (hu : u ∉ I) :
    (∀ _ : ↥(insert u I), S) ≃ S × (∀ _ : I, S) where
  toFun z := (z ⟨u, Finset.mem_insert_self u I⟩,
    Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u) z)
  invFun p := insertPathVal u p.2 p.1
  left_inv z := by
    ext s
    dsimp only [insertPathVal, Finset.restrict₂_def]
    split_ifs with h
    · exact congrArg z (Subtype.ext h.symm)
    · rfl
  right_inv p := by
    rcases p with ⟨x, y⟩
    apply Prod.ext
    · simp [insertPathVal]
    · ext s
      have hs : s.val ≠ u := fun h ↦ hu (h ▸ s.property)
      simp [insertPathVal, hs]

end ListHelpers

section CylinderWeights

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Product of forward transition probabilities `∏ P(tᵢ, tᵢ₊₁)_{xᵢ, xᵢ₊₁}` along a list of
`(time, state)` pairs in `Set.Ici t₀` starting from `(s, x)`. -/
noncomputable def markovChainProd (a : ℝ → Matrix S S ℝ) {t₀ : ℝ} (s : Set.Ici t₀) (x : S) :
    List (Set.Ici t₀ × S) → ℝ
  | [] => 1
  | (u, y) :: l => markovEvolution a s.val u.val x y * markovChainProd a u y l

/-- Definitional unfolding of `Matrix.markovChainProd`. -/
theorem markovChainProd_def (a : ℝ → Matrix S S ℝ) {t₀ : ℝ} (s : Set.Ici t₀) (x : S)
    (l : List (Set.Ici t₀ × S)) :
    markovChainProd a s x l = match l with
      | [] => 1
      | (u, y) :: rest => markovEvolution a s.val u.val x y * markovChainProd a u y rest := by
  cases l <;> rfl

/-- Base evaluation of `Matrix.markovChainProd` on the empty list. -/
@[simp, grind =]
theorem markovChainProd_nil (a : ℝ → Matrix S S ℝ) {t₀ : ℝ} (s : Set.Ici t₀) (x : S) :
    markovChainProd a s x [] = 1 := rfl

/-- Recursive evaluation of `Matrix.markovChainProd` on `(u, y) :: l`. -/
@[simp, grind =]
theorem markovChainProd_cons (a : ℝ → Matrix S S ℝ) {t₀ : ℝ} (s u : Set.Ici t₀) (x y : S)
    (l : List (Set.Ici t₀ × S)) :
    markovChainProd a s x ((u, y) :: l) =
      markovEvolution a s.val u.val x y * markovChainProd a u y l := rfl

/-- Nonnegativity of `Matrix.markovChainProd` along nondecreasing lists of times in `Set.Ici t₀`. -/
theorem markovChainProd_nonneg {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (s : Set.Ici t₀) (x : S) {l : List (Set.Ici t₀ × S)}
    (hl : (s :: l.map Prod.fst).IsChain (· ≤ ·)) :
    0 ≤ markovChainProd a s x l := by
  induction l generalizing s x with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨u, y⟩
    simp only [List.map_cons, List.isChain_cons_cons] at hl
    rw [markovChainProd_cons]
    refine mul_nonneg ?_ (ih u y hl.2)
    exact (isStochasticMatrix_markovEvolution ha (ht₀.trans s.property) hl.1).nonneg x y

variable [MeasurableSpace S]

/-- Finite-dimensional cylinder weight along a list of `(time, state)` pairs in `Set.Ici t₀`
starting from initial measure `ν₀` at time `t₀`. -/
noncomputable def markovListWeight (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S) :
    List (Set.Ici t₀ × S) → ℝ
  | [] => 1
  | (s, x) :: l =>
      (∑ x₀ : S, ν₀.real {x₀} * markovEvolution a t₀ s.val x₀ x) * markovChainProd a s x l

/-- Definitional unfolding of `Matrix.markovListWeight`. -/
theorem markovListWeight_def (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (l : List (Set.Ici t₀ × S)) :
    markovListWeight a t₀ ν₀ l = match l with
      | [] => 1
      | (s, x) :: rest =>
          (∑ x₀ : S, ν₀.real {x₀} * markovEvolution a t₀ s.val x₀ x) *
            markovChainProd a s x rest := by
  cases l <;> rfl

/-- Base evaluation of `Matrix.markovListWeight` on the empty list. -/
@[simp, grind =]
theorem markovListWeight_nil (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S) :
    markovListWeight a t₀ ν₀ [] = 1 := rfl

/-- Recursive evaluation of `Matrix.markovListWeight` on `(s, x) :: l`. -/
@[simp, grind =]
theorem markovListWeight_cons (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (s : Set.Ici t₀) (x : S) (l : List (Set.Ici t₀ × S)) :
    markovListWeight a t₀ ν₀ ((s, x) :: l) =
      (∑ x₀ : S, ν₀.real {x₀} * markovEvolution a t₀ s.val x₀ x) * markovChainProd a s x l := rfl

/-- Nonnegativity of `Matrix.markovListWeight` along nondecreasing lists of times in `Set.Ici t₀`.
-/
theorem markovListWeight_nonneg {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) {l : List (Set.Ici t₀ × S)}
    (hl : (l.map Prod.fst).IsChain (· ≤ ·)) :
    0 ≤ markovListWeight a t₀ ν₀ l := by
  cases l with
  | nil => simp
  | cons p rest =>
    rcases p with ⟨s, x⟩
    simp only [List.map_cons] at hl
    rw [markovListWeight_cons]
    refine mul_nonneg (Finset.sum_nonneg fun x₀ _ ↦ mul_nonneg measureReal_nonneg ?_)
      (markovChainProd_nonneg ha ht₀ s x hl)
    exact (isStochasticMatrix_markovEvolution ha ht₀ s.property).nonneg x₀ x

/-- Finite-dimensional marginal measure on `∀ s : I, S` (`I : Finset (Set.Ici t₀)`) of the
time-inhomogeneous Markov jump process with generator `a` started at time `t₀` from `ν₀`,
constructed from `Matrix.markovListWeight` along `I.sort (· ≤ ·)`. -/
noncomputable def markovProjectiveFamily (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (I : Finset (Set.Ici t₀)) : Measure (∀ _ : I, S) :=
  Measure.sum fun y : (∀ _ : I, S) ↦
    ENNReal.ofReal (markovListWeight a t₀ ν₀
      ((I.sort (· ≤ ·)).attach.map fun s ↦
        (s.val, y ⟨s.val, (Finset.mem_sort (· ≤ ·)).mp s.property⟩))) • Measure.dirac y

/-- Definitional unfolding of `Matrix.markovProjectiveFamily`. -/
theorem markovProjectiveFamily_def (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (I : Finset (Set.Ici t₀)) :
    markovProjectiveFamily a t₀ ν₀ I =
      Measure.sum fun y : (∀ _ : I, S) ↦
        ENNReal.ofReal (markovListWeight a t₀ ν₀
          ((I.sort (· ≤ ·)).attach.map fun s ↦
            (s.val, y ⟨s.val, (Finset.mem_sort (· ≤ ·)).mp s.property⟩))) • Measure.dirac y := rfl

/-- Nonnegativity of the sorted cylinder weight defining `Matrix.markovProjectiveFamily`. -/
theorem markovListWeight_sorted_nonneg {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    (I : Finset (Set.Ici t₀)) (y : ∀ _ : I, S) :
    0 ≤ markovListWeight a t₀ ν₀
      ((I.sort (· ≤ ·)).attach.map fun s ↦
        (s.val, y ⟨s.val, (Finset.mem_sort (· ≤ ·)).mp s.property⟩)) :=
  markovListWeight_nonneg ha ht₀ ν₀ (sortedPathPairs_isChain I y)

variable [DiscreteMeasurableSpace S]

/-- Set evaluation of `Matrix.markovProjectiveFamily` on any subset `A : Set (∀ _ : I, S)`. -/
theorem markovProjectiveFamily_apply (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (I : Finset (Set.Ici t₀)) (A : Set (∀ _ : I, S)) :
    markovProjectiveFamily a t₀ ν₀ I A =
      ∑ y : (∀ _ : I, S), A.indicator (fun y ↦ ENNReal.ofReal (markovListWeight a t₀ ν₀
        ((I.sort (· ≤ ·)).attach.map fun s ↦
          (s.val, y ⟨s.val, (Finset.mem_sort (· ≤ ·)).mp s.property⟩)))) y := by
  classical
  rw [markovProjectiveFamily_def, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Set.indicator_apply]
  by_cases hy : y ∈ A <;> simp [hy]

/-- Singleton evaluation of `Matrix.markovProjectiveFamily`. -/
@[simp, grind =]
theorem markovProjectiveFamily_singleton (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S)
    (I : Finset (Set.Ici t₀)) (y : ∀ _ : I, S) :
    markovProjectiveFamily a t₀ ν₀ I {y} =
      ENNReal.ofReal (markovListWeight a t₀ ν₀
        ((I.sort (· ≤ ·)).attach.map fun s ↦
          (s.val, y ⟨s.val, (Finset.mem_sort (· ≤ ·)).mp s.property⟩))) := by
  rw [markovProjectiveFamily_def]
  exact Measure.sum_smul_dirac_singleton

/-- Real-valued singleton mass of `Matrix.markovProjectiveFamily`. -/
@[grind =]
theorem markovProjectiveFamily_real_singleton {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    (I : Finset (Set.Ici t₀)) (y : ∀ _ : I, S) :
    (markovProjectiveFamily a t₀ ν₀ I).real {y} =
      markovListWeight a t₀ ν₀
        ((I.sort (· ≤ ·)).attach.map fun s ↦
          (s.val, y ⟨s.val, (Finset.mem_sort (· ≤ ·)).mp s.property⟩)) := by
  rw [Measure.real, markovProjectiveFamily_singleton,
    ENNReal.toReal_ofReal (markovListWeight_sorted_nonneg ha ht₀ ν₀ I y)]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma sum_markovChainProd_insertTimeState {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (s u : Set.Ici t₀)
    (hsu : s ≤ u) (x : S) (l : List (Set.Ici t₀ × S))
    (hl : (s :: l.map Prod.fst).IsChain (· ≤ ·)) :
    ∑ z : S, markovChainProd a s x (insertTimeState u z l) = markovChainProd a s x l := by
  induction l generalizing s x hsu with
  | nil =>
    simp only [insertTimeState, markovChainProd_cons, markovChainProd_nil, mul_one]
    exact (isStochasticMatrix_markovEvolution ha (ht₀.trans s.property) hsu).row_sum x
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    simp only [List.map_cons, List.isChain_cons_cons] at hl
    dsimp only [insertTimeState]
    split_ifs with huv
    · simp only [markovChainProd_cons]
      have hmul : ∑ z : S,
          markovEvolution a s.val u.val x z *
            (markovEvolution a u.val v.val z y * markovChainProd a v y rest) =
          (∑ z : S, markovEvolution a s.val u.val x z * markovEvolution a u.val v.val z y) *
            markovChainProd a v y rest := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [hmul, ← Matrix.mul_apply,
        markovEvolution_comp ha (ht₀.trans s.property) hsu huv]
    · have hvu : v ≤ u := le_of_not_ge huv
      simp only [markovChainProd_cons, ← Finset.mul_sum]
      rw [ih v hvu y hl.2]

private lemma sum_markovListWeight_insertTimeState {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ν₀ : Measure S}
    [IsProbabilityMeasure ν₀] (u : Set.Ici t₀) (l : List (Set.Ici t₀ × S))
    (hl : (l.map Prod.fst).IsChain (· ≤ ·)) :
    ∑ z : S, markovListWeight a t₀ ν₀ (insertTimeState u z l) = markovListWeight a t₀ ν₀ l := by
  cases l with
  | nil =>
    simp only [insertTimeState, markovListWeight_cons, markovChainProd_nil, mul_one,
      markovListWeight_nil]
    rw [Finset.sum_comm]
    have hstoch : ∀ x₀ : S,
        ∑ z : S, ν₀.real {x₀} * markovEvolution a t₀ u.val x₀ z = ν₀.real {x₀} := fun x₀ ↦ by
      rw [← Finset.mul_sum,
          (isStochasticMatrix_markovEvolution ha ht₀ u.property).row_sum x₀, mul_one]
    simp_rw [hstoch]
    have huniv_eq : (⋃ x₀ ∈ (Finset.univ : Finset S), ({x₀} : Set S)) = Set.univ := by
      ext z; simp
    have hsum : (∑ x₀ : S, ν₀ {x₀}) = 1 := by
      rw [← measure_biUnion_finset (fun x₁ _ x₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun x₀ _ ↦ measurableSet_singleton x₀), huniv_eq, measure_univ]
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν₀ _), hsum, ENNReal.toReal_one]
  | cons p rest =>
    rcases p with ⟨s, x⟩
    simp only [List.map_cons] at hl
    dsimp only [insertTimeState]
    split_ifs with hus
    · simp only [markovListWeight_cons, markovChainProd_cons]
      have hswap : ∑ z : S,
          (∑ x₀ : S, ν₀.real {x₀} * markovEvolution a t₀ u.val x₀ z) *
            (markovEvolution a u.val s.val z x * markovChainProd a s x rest) =
          (∑ x₀ : S, ν₀.real {x₀} *
            ∑ z : S, markovEvolution a t₀ u.val x₀ z * markovEvolution a u.val s.val z x) *
            markovChainProd a s x rest := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hswap]
      have hcomp (x₀ : S) :
          ∑ z : S, markovEvolution a t₀ u.val x₀ z * markovEvolution a u.val s.val z x =
            markovEvolution a t₀ s.val x₀ x := by
        rw [← Matrix.mul_apply, markovEvolution_comp ha ht₀ u.property hus]
      simp_rw [hcomp]
    · have hsu : s ≤ u := le_of_not_ge hus
      simp only [markovListWeight_cons, ← Finset.mul_sum]
      rw [sum_markovChainProd_insertTimeState ha ht₀ s u hsu x rest hl]

private lemma markovProjectiveFamily_insert {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ν₀ : Measure S}
    [IsProbabilityMeasure ν₀] (I : Finset (Set.Ici t₀)) {u : Set.Ici t₀} (hu : u ∉ I) :
    markovProjectiveFamily a t₀ ν₀ I =
      (markovProjectiveFamily a t₀ ν₀ (insert u I)).map
        (Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u)) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hm : Measurable (Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u)) :=
    Finset.measurable_restrict₂ (I.subset_insert u)
  rw [markovProjectiveFamily_singleton, Measure.map_apply hm (measurableSet_singleton y),
    markovProjectiveFamily_def, Measure.sum_apply _ (hm (measurableSet_singleton y)),
    tsum_fintype]
  simp only [smul_apply, smul_eq_mul]
  have hpre : ∀ z : (∀ _ : ↥(insert u I), S),
      (Measure.dirac z) (Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u) ⁻¹'
        {y}) =
        if Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u) z = y
          then 1 else 0 := fun z ↦ by
    rw [Measure.dirac_apply' _ (hm (measurableSet_singleton y))]
    by_cases h : Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u) z = y <;>
      simp [h]
  simp_rw [hpre, mul_ite, mul_one, mul_zero]
  rw [← (piInsertEquiv hu).symm.sum_comp, Fintype.sum_prod_type]
  have hcond : ∀ x : S,
      ∑ y' : (∀ _ : I, S),
        (if Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u)
            ((piInsertEquiv hu).symm (x, y')) = y
          then ENNReal.ofReal (markovListWeight a t₀ ν₀
            (sortedPathPairs (insert u I) ((piInsertEquiv hu).symm (x, y'))))
          else 0) =
        ENNReal.ofReal (markovListWeight a t₀ ν₀
          (sortedPathPairs (insert u I) (insertPathVal u y x))) := fun x ↦ by
    have hrest : ∀ y' : (∀ _ : I, S),
        Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u)
          ((piInsertEquiv hu).symm (x, y')) = y' :=
      fun y' ↦ congrArg Prod.snd ((piInsertEquiv hu).right_inv (x, y'))
    simp_rw [hrest]
    rw [Finset.sum_ite_eq' Finset.univ y]
    change (if y ∈ Finset.univ then _ else 0) = _
    rw [ite_eq_left (Finset.mem_univ y)]
    rfl
  have hsum_cond :
      (∑ x : S, ∑ y' : (∀ _ : I, S),
        if Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (I.subset_insert u)
            ((piInsertEquiv hu).symm (x, y')) = y
        then ENNReal.ofReal (markovListWeight a t₀ ν₀
          (((insert u I).sort (· ≤ ·)).attach.map fun s ↦
            (s.val, (piInsertEquiv hu).symm (x, y') ⟨s.val, (Finset.mem_sort (· ≤
                ·)).mp s.property⟩)))
        else 0) =
      ∑ x : S, ENNReal.ofReal (markovListWeight a t₀ ν₀
        (sortedPathPairs (insert u I) (insertPathVal u y x))) :=
    Finset.sum_congr rfl fun x _ ↦ hcond x
  rw [hsum_cond]
  have hnn : ∀ x : S, 0 ≤ markovListWeight a t₀ ν₀
      (sortedPathPairs (insert u I) (insertPathVal u y x)) := fun x ↦
    markovListWeight_sorted_nonneg ha ht₀ ν₀ (insert u I) (insertPathVal u y x)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x)]
  congr 1
  symm
  change ∑ x : S, markovListWeight a t₀ ν₀
    (sortedPathPairs (insert u I) (insertPathVal u y x)) =
    markovListWeight a t₀ ν₀ (sortedPathPairs I y)
  simp_rw [sortedPathPairs_insert hu y]
  exact sum_markovListWeight_insertTimeState ha ht₀ u (sortedPathPairs I y)
    (sortedPathPairs_isChain I y)

/-- **Projectivity of `Matrix.markovProjectiveFamily`**: for any locally integrable Markov
generator `a`, initial time `0 ≤ t₀`, and initial probability measure `ν₀`, the sorted-time
marginal family `markovProjectiveFamily a t₀ ν₀` satisfies `IsProjectiveMeasureFamily`. -/
theorem isProjectiveMeasureFamily_markovProjectiveFamily {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ν₀ : Measure S}
    [IsProbabilityMeasure ν₀] :
    IsProjectiveMeasureFamily (α := fun _ : Set.Ici t₀ ↦ S)
      (markovProjectiveFamily a t₀ ν₀) := by
  intro I J hJI
  have hrec : ∀ n : ℕ, ∀ J I : Finset (Set.Ici t₀), ∀ hJI : J ⊆ I, (I \ J).card = n →
      markovProjectiveFamily a t₀ ν₀ J =
        (markovProjectiveFamily a t₀ ν₀ I).map
          (Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) hJI) := by
    intro n
    induction n with
    | zero =>
      intro J I hJI hcard
      have hsdiff : I \ J = ∅ := Finset.card_eq_zero.mp hcard
      have hIJ : I ⊆ J := Finset.sdiff_eq_empty_iff_subset.mp hsdiff
      obtain rfl : J = I := Finset.Subset.antisymm hJI hIJ
      have hrid : Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) hJI = id := by
        ext x s
        rfl
      rw [hrid, Measure.map_id]
    | succ n ih =>
      intro J I hJI hcard
      have hne : (I \ J).Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
      obtain ⟨u, hu⟩ := hne
      rw [Finset.mem_sdiff] at hu
      have hins_sub : insert u J ⊆ I := Finset.insert_subset hu.1 hJI
      have hcard_ins : (I \ insert u J).card = n := by
        have h1 : I \ J = insert u (I \ insert u J) := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · intro ⟨hvI, hvJ⟩
            by_cases hvu : v = u
            · exact Or.inl hvu
            · exact Or.inr ⟨hvI, fun h ↦ by rcases h with rfl | h <;> contradiction⟩
          · rintro (rfl | ⟨hvI, hv⟩)
            · exact hu
            · exact ⟨hvI, fun h ↦ hv (Or.inr h)⟩
        have hu_not : u ∉ I \ insert u J := by simp
        rw [h1, Finset.card_insert_of_notMem hu_not] at hcard
        exact Nat.succ.inj hcard
      have ih_step := ih (insert u J) I hins_sub hcard_ins
      have hcomp : Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) hJI =
          Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) (J.subset_insert u) ∘
            Finset.restrict₂ (π := fun _ : Set.Ici t₀ ↦ S) hins_sub := by
        ext x s
        rfl
      rw [markovProjectiveFamily_insert ha ht₀ J hu.2, ih_step]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
  exact hrec (I \ J).card J I hJI rfl

/-- Every finite-dimensional marginal `markovProjectiveFamily a t₀ ν₀ I` is a probability measure
when `a` is a locally integrable generator, `0 ≤ t₀`, and `ν₀` is a probability measure. -/
theorem isProbabilityMeasure_markovProjectiveFamily {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ν₀ : Measure S}
    [IsProbabilityMeasure ν₀] (I : Finset (Set.Ici t₀)) :
    IsProbabilityMeasure (markovProjectiveFamily a t₀ ν₀ I) := by
  refine ⟨?_⟩
  rw [(isProjectiveMeasureFamily_markovProjectiveFamily ha ht₀).measure_univ_eq_of_subset
    (Finset.empty_subset I)]
  let y₀ : ∀ _ : (∅ : Finset (Set.Ici t₀)), S :=
    fun s ↦ (Finset.notMem_empty s.val s.property).elim
  have huniv : (Set.univ : Set (∀ _ : (∅ : Finset (Set.Ici t₀)), S)) = {y₀} := by
    ext y
    simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
    ext s
    exact (Finset.notMem_empty s.val s.property).elim
  have hempty : sortedPathPairs (S := S) (∅ : Finset (Set.Ici t₀)) y₀ = [] := by
    rw [← List.length_eq_zero_iff]
    simp [sortedPathPairs]
  rw [huniv, markovProjectiveFamily_singleton]
  change ENNReal.ofReal (markovListWeight a t₀ ν₀ (sortedPathPairs ∅ y₀)) = 1
  rw [hempty, markovListWeight_nil, ENNReal.ofReal_one]

end CylinderWeights

/-! ### 2. Continuous-time path-space measure and marginal laws -/

section PathLaw

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **Continuous-time path-space probability measure** on `∀ s : Set.Ici t₀, S` of the
time-inhomogeneous finite-state Markov jump process with generator `a`, initial time `t₀ ≥ 0`,
and initial probability measure `ν₀`, constructed via `MeasureTheory.projectiveLimitExtension`
(and equal to `0` outside its domain). -/
noncomputable def markovPathLaw (a : ℝ → Matrix S S ℝ) (t₀ : ℝ) (ν₀ : Measure S) :
    Measure (∀ _ : Set.Ici t₀, S) := by
  classical
  exact if h : IsLocallyIntegrableGenerator a ∧ 0 ≤ t₀ ∧ IsProbabilityMeasure ν₀ then
    have : IsProbabilityMeasure ν₀ := h.2.2
    have : StandardBorelSpace S := by
      let _ : TopologicalSpace S := ⊥
      have : DiscreteTopology S := ⟨rfl⟩
      have : BorelSpace S := inferInstance
      infer_instance
    have (I : Finset (Set.Ici t₀)) : IsProbabilityMeasure (markovProjectiveFamily a t₀ ν₀ I) :=
      isProbabilityMeasure_markovProjectiveFamily h.1 h.2.1 I
    MeasureTheory.projectiveLimitExtension (α := fun _ : Set.Ici t₀ ↦ S)
      (markovProjectiveFamily a t₀ ν₀)
      (isProjectiveMeasureFamily_markovProjectiveFamily h.1 h.2.1)
  else 0

/-- Definitional unfolding of `Matrix.markovPathLaw` when `IsLocallyIntegrableGenerator a`,
`0 ≤ t₀`, and `IsProbabilityMeasure ν₀` hold. -/
theorem markovPathLaw_def {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [hν : IsProbabilityMeasure ν₀] :
    markovPathLaw a t₀ ν₀ =
      let _ : StandardBorelSpace S := by
        let _ : TopologicalSpace S := ⊥
        have : DiscreteTopology S := ⟨rfl⟩
        have : BorelSpace S := inferInstance
        infer_instance
      let _ (I : Finset (Set.Ici t₀)) :
          IsProbabilityMeasure (markovProjectiveFamily a t₀ ν₀ I) :=
        isProbabilityMeasure_markovProjectiveFamily ha ht₀ I
      MeasureTheory.projectiveLimitExtension (α := fun _ : Set.Ici t₀ ↦ S)
        (markovProjectiveFamily a t₀ ν₀)
        (isProjectiveMeasureFamily_markovProjectiveFamily ha ht₀) := by
  dsimp only [markovPathLaw]
  exact dite_eq_left ⟨ha, ht₀, hν⟩

private theorem markovPathLaw_eq_projectiveLimit {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] [StandardBorelSpace S]
    [∀ I : Finset (Set.Ici t₀), IsFiniteMeasure (markovProjectiveFamily a t₀ ν₀ I)] :
    markovPathLaw a t₀ ν₀ =
      MeasureTheory.projectiveLimitExtension (α := fun _ : Set.Ici t₀ ↦ S)
        (markovProjectiveFamily a t₀ ν₀)
        (isProjectiveMeasureFamily_markovProjectiveFamily ha ht₀) := by
  rw [markovPathLaw_def ha ht₀ ν₀]

/-- `Matrix.markovPathLaw` vanishes outside its domain of definition. -/
theorem markovPathLaw_of_not {a : ℝ → Matrix S S ℝ} {t₀ : ℝ} {ν₀ : Measure S}
    (h : ¬ (IsLocallyIntegrableGenerator a ∧ 0 ≤ t₀ ∧ IsProbabilityMeasure ν₀)) :
    markovPathLaw a t₀ ν₀ = 0 := by
  dsimp only [markovPathLaw]
  exact dite_eq_right h

/-- `Matrix.markovPathLaw a t₀ ν₀` is a projective limit of `Matrix.markovProjectiveFamily`. -/
theorem isProjectiveLimit_markovPathLaw {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] :
    IsProjectiveLimit (α := fun _ : Set.Ici t₀ ↦ S)
      (markovPathLaw a t₀ ν₀) (markovProjectiveFamily a t₀ ν₀) := by
  have : StandardBorelSpace S := by
    let _ : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    have : BorelSpace S := inferInstance
    infer_instance
  have (I : Finset (Set.Ici t₀)) : IsProbabilityMeasure (markovProjectiveFamily a t₀ ν₀ I) :=
    isProbabilityMeasure_markovProjectiveFamily ha ht₀ I
  rw [markovPathLaw_eq_projectiveLimit ha ht₀ ν₀]
  exact isProjectiveLimit_projectiveLimit_extension _ _

/-- Pushing `Matrix.markovPathLaw a t₀ ν₀` forward along `I.restrict` recovers
`Matrix.markovProjectiveFamily a t₀ ν₀ I`. -/
@[grind =]
theorem map_restrict_markovPathLaw {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] (I : Finset (Set.Ici t₀)) :
    (markovPathLaw a t₀ ν₀).map I.restrict = markovProjectiveFamily a t₀ ν₀ I :=
  isProjectiveLimit_markovPathLaw ha ht₀ ν₀ I

/-- `Matrix.markovPathLaw a t₀ ν₀` is a probability measure on `∀ s : Set.Ici t₀, S`. -/
theorem isProbabilityMeasure_markovPathLaw {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] :
    IsProbabilityMeasure (markovPathLaw a t₀ ν₀) := by
  have (I : Finset (Set.Ici t₀)) : IsProbabilityMeasure (markovProjectiveFamily a t₀ ν₀ I) :=
    isProbabilityMeasure_markovProjectiveFamily ha ht₀ I
  exact (isProjectiveLimit_markovPathLaw ha ht₀ ν₀).isProbabilityMeasure

/-- Evaluation of `Matrix.markovPathLaw a t₀ ν₀` on a measurable cylinder `cylinder I A`. -/
theorem markovPathLaw_cylinder {a : ℝ → Matrix S S ℝ} (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    (I : Finset (Set.Ici t₀)) {A : Set (∀ _ : I, S)} (hA : MeasurableSet A) :
    markovPathLaw a t₀ ν₀ (cylinder I A) = markovProjectiveFamily a t₀ ν₀ I A :=
  (isProjectiveLimit_markovPathLaw ha ht₀ ν₀).measure_cylinder I hA

/-- One-time marginal singleton law under `Matrix.markovPathLaw a t₀ ν₀`. -/
theorem map_eval_markovPathLaw_singleton {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] (s : Set.Ici t₀) (y : S) :
    ((markovPathLaw a t₀ ν₀).map (fun ω ↦ ω s)) {y} =
      ENNReal.ofReal (∑ x₀ : S, ν₀.real {x₀} * markovEvolution a t₀ s.val x₀ y) := by
  have hev : Measurable (fun x : ({s} : Finset (Set.Ici t₀)) → S ↦
      x ⟨s, Finset.mem_singleton_self s⟩) := measurable_pi_apply _
  have hcomp : (fun ω : (∀ _ : Set.Ici t₀, S) ↦ ω s) =
      (fun x : ({s} : Finset (Set.Ici t₀)) → S ↦ x ⟨s, Finset.mem_singleton_self s⟩) ∘
        ({s} : Finset (Set.Ici t₀)).restrict := rfl
  rw [hcomp, ← Measure.map_map hev (Finset.measurable_restrict {s}),
    map_restrict_markovPathLaw ha ht₀ ν₀ {s},
    Measure.map_apply hev (measurableSet_singleton y)]
  have hpre : (fun x : ({s} : Finset (Set.Ici t₀)) → S ↦
      x ⟨s, Finset.mem_singleton_self s⟩) ⁻¹' {y} = {fun _ ↦ y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun h i ↦ by
      have hi : i = ⟨s, Finset.mem_singleton_self s⟩ :=
          Subtype.ext (Finset.mem_singleton.mp i.property)
      rw [hi]; exact h,
      fun h ↦ h ⟨s, Finset.mem_singleton_self s⟩⟩
  have hsingle : sortedPathPairs ({s} : Finset (Set.Ici t₀)) (fun _ ↦ y) = [(s, y)] := by
    refine list_pair_eq_of_map_fst_eq ?_ ?_
    · rw [sortedPathPairs_map_fst, List.map_singleton,
        Finset.sort_singleton (r := fun a b : Set.Ici t₀ ↦ a ≤ b)]
    · intro p hp q hq _
      obtain ⟨_, rfl⟩ := mem_sortedPathPairs.mp hp
      simp only [List.mem_singleton] at hq
      rw [hq]
  rw [hpre, markovProjectiveFamily_singleton]
  change ENNReal.ofReal (markovListWeight a t₀ ν₀
    (sortedPathPairs ({s} : Finset (Set.Ici t₀)) (fun _ ↦ y))) = _
  rw [hsingle, markovListWeight_cons, markovChainProd_nil, mul_one]

/-- One-time singleton event probability under `Matrix.markovPathLaw a t₀ ν₀`. -/
theorem markovPathLaw_eval_singleton {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] (s : Set.Ici t₀) (y : S) :
    markovPathLaw a t₀ ν₀ {ω | ω s = y} =
      ENNReal.ofReal (∑ x₀ : S, ν₀.real {x₀} * markovEvolution a t₀ s.val x₀ y) := by
  rw [← map_eval_markovPathLaw_singleton ha ht₀ ν₀ s y,
    Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton y)]
  rfl

/-- **One-time Dirac marginal law**: starting from a deterministic initial state `x₀`, the
real-valued probability under `Matrix.markovPathLaw` that `ω s = y` equals
`markovEvolution a t₀ s.1 x₀ y`. -/
theorem markovPathLaw_eval_singleton_dirac {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : S)
    (s : Set.Ici t₀) (y : S) :
    (markovPathLaw a t₀ (Measure.dirac x₀)).real {ω | ω s = y} =
      markovEvolution a t₀ s.val x₀ y := by
  rw [Measure.real, markovPathLaw_eval_singleton ha ht₀ (Measure.dirac x₀) s y]
  have hsum : ∑ x : S, (Measure.dirac x₀).real {x} * markovEvolution a t₀ s.val x y =
      markovEvolution a t₀ s.val x₀ y := by
    rw [Finset.sum_eq_single x₀]
    · simp [Measure.real]
    · intro x _ hx
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x), hx]
    · simp
  rw [hsum, ENNReal.toReal_ofReal
      ((isStochasticMatrix_markovEvolution ha ht₀ s.property).nonneg x₀ y)]

/-- **One-time observable expectation from an arbitrary initial probability measure**: integrating
`ω ↦ φ (ω s)` against `markovPathLaw a t₀ ν₀` yields
`∑ y, (∑ x₀, ν₀.real {x₀} * markovEvolution a t₀ s.1 x₀ y) * φ y`. -/
theorem integral_eval_markovPathLaw {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν₀ : Measure S)
    [IsProbabilityMeasure ν₀] (s : Set.Ici t₀) (φ : S → ℝ) :
    ∫ ω, φ (ω s) ∂(markovPathLaw a t₀ ν₀) =
      ∑ y : S, (∑ x₀ : S, ν₀.real {x₀} * markovEvolution a t₀ s.val x₀ y) * φ y := by
  have _ : IsProbabilityMeasure (markovPathLaw a t₀ ν₀) :=
    isProbabilityMeasure_markovPathLaw ha ht₀ ν₀
  have hev : Measurable (fun ω : (∀ _ : Set.Ici t₀, S) ↦ ω s) := measurable_pi_apply s
  have hφ : StronglyMeasurable φ := StronglyMeasurable.of_discrete
  rw [← integral_map hev.aemeasurable hφ.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, map_measureReal_apply hev (measurableSet_singleton y)]
  have hpre : (fun ω : (∀ _ : Set.Ici t₀, S) ↦ ω s) ⁻¹' {y} = {ω | ω s = y} := rfl
  rw [hpre, Measure.real, markovPathLaw_eval_singleton ha ht₀ ν₀ s y, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x₀ _ ↦
    mul_nonneg measureReal_nonneg
        ((isStochasticMatrix_markovEvolution ha ht₀ s.property).nonneg x₀ y)

/-- **One-time observable expectation from a Dirac initial state**: integrating `ω ↦ φ (ω s)`
against `markovPathLaw a t₀ (Measure.dirac x₀)` recovers `∑ y, markovEvolution a t₀ s.1 x₀ y * φ y`.
-/
theorem integral_eval_markovPathLaw_dirac {a : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator a) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : S)
    (s : Set.Ici t₀) (φ : S → ℝ) :
    ∫ ω, φ (ω s) ∂(markovPathLaw a t₀ (Measure.dirac x₀)) =
      ∑ y : S, markovEvolution a t₀ s.val x₀ y * φ y := by
  rw [integral_eval_markovPathLaw ha ht₀ (Measure.dirac x₀) s φ]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single x₀]
  · simp [Measure.real]
  · intro x _ hx
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x), hx]
  · simp

end PathLaw

/-! ### 3. General Markovian coupling path-law projection theorem -/

section CouplingEvolutionProjection

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def projFiberCLM {S S' : Type*} [Fintype S] [DecidableEq S'] (π : S → S') (x : S) :
    Matrix S S ℝ →L[ℝ] EuclideanSpace ℝ S' :=
  { toFun := fun M ↦ WithLp.toLp 2 (fun z' ↦ ∑ y ∈ Finset.univ.filter (fun y ↦ π y = z'), M x y)
    map_add' := fun M N ↦ by
      ext z'
      simp [Finset.sum_add_distrib]
    map_smul' := fun c M ↦ by
      ext z'
      simp [Finset.mul_sum]
    cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun z' ↦
      continuous_finsetSum _ fun y _ ↦ continuous_apply_apply x y) }

private lemma projFiberCLM_apply {S S' : Type*} [Fintype S] [DecidableEq S'] (π : S → S')
    (x : S) (M : Matrix S S ℝ) (z' : S') :
    projFiberCLM π x M z' = ∑ y ∈ Finset.univ.filter (fun y ↦ π y = z'), M x y := rfl

private lemma projFiberCLM_one {S S' : Type*} [Fintype S] [DecidableEq S] [DecidableEq S']
    (π : S → S') (x : S) :
    projFiberCLM π x 1 = WithLp.toLp 2 (fun z' ↦ if π x = z' then 1 else 0) := by
  ext z'
  rw [projFiberCLM_apply, PiLp.toLp_apply, Finset.sum_filter]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Matrix.one_apply_ne (Ne.symm hyx)])
    (by simp)]
  simp

private lemma projFiberCLM_mul_deriv {S S' : Type*} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] {Q : ℝ → Matrix S S ℝ} {a : ℝ → Matrix S' S' ℝ}
    {t₀ s u : ℝ} (ht₀ : t₀ ≤ s + u) (π : S → S')
    (hproj : ∀ t, t₀ ≤ t → ∀ x : S, ∀ y' : S',
      ∑ y ∈ Finset.univ.filter (fun y ↦ π y = y'), Q t x y = a t (π x) y')
    (x : S) :
    projFiberCLM π x (markovEvolution (shiftGenerator Q s) 0 u * shiftGenerator Q s u) =
      WithLp.toLp 2 (fun z' ↦
        ∑ w', projFiberCLM π x (markovEvolution (shiftGenerator Q s) 0 u) w' *
          shiftGenerator a s u w' z') := by
  ext z'
  rw [projFiberCLM_apply, PiLp.toLp_apply]
  simp only [Matrix.mul_apply, shiftGenerator_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ z : S,
      ∑ y ∈ Finset.univ.filter (fun y ↦ π y = z'),
        markovEvolution (shiftGenerator Q s) 0 u x z * Q (s + u) z y =
      markovEvolution (shiftGenerator Q s) 0 u x z * a (s + u) (π z) z' := fun z ↦ by
    rw [← Finset.mul_sum, hproj (s + u) ht₀ z z']
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w' _ ↦ ?_
  rw [projFiberCLM_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [(Finset.mem_filter.mp hz).2]

private lemma markovEvolution_proj_map {S S' : Type*} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] {Q : ℝ → Matrix S S ℝ} {a : ℝ → Matrix S' S' ℝ}
    (hQ : IsLocallyIntegrableGenerator Q) (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (π : S → S')
    (hproj : ∀ t, t₀ ≤ t → ∀ x : S, ∀ y' : S',
      ∑ y ∈ Finset.univ.filter (fun y ↦ π y = y'), Q t x y = a t (π x) y')
    {s t : ℝ} (hts : t₀ ≤ s) (hst : s ≤ t) (x : S) (y' : S') :
    ∑ y ∈ Finset.univ.filter (fun y ↦ π y = y'), markovEvolution Q s t x y =
      markovEvolution a s t (π x) y' := by
  have hs : 0 ≤ s := ht₀.trans hts
  let T : ℝ := t - s
  have hT : 0 ≤ T := sub_nonneg.mpr hst
  have hQs : IsLocallyIntegrableGenerator (shiftGenerator Q s) := hQ.shiftGenerator hs
  have has_ : IsLocallyIntegrableGenerator (shiftGenerator a s) := ha.shiftGenerator hs
  let η : ℝ → EuclideanSpace ℝ S' :=
    fun u ↦ projFiberCLM π x (markovEvolution (shiftGenerator Q s) 0 u)
  let η₀ : EuclideanSpace ℝ S' := WithLp.toLp 2 (fun z' ↦ if π x = z' then 1 else 0)
  have hη_ac : AbsolutelyContinuousOnInterval η 0 T :=
    (projFiberCLM π x).lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_markovEvolution hQs le_rfl hT)
  have hη0 : η 0 = η₀ := by
    dsimp only [η]
    rw [markovEvolution_self, projFiberCLM_one]
  have hη_deriv : ∀ᵐ u ∂volume.restrict (Icc 0 T),
      HasDerivAt η (WithLp.toLp 2 (fun z' ↦ ∑ w', η u w' * shiftGenerator a s u w' z')) u := by
    filter_upwards [ae_hasDerivAt_markovEvolution hQs le_rfl hT,
      ae_restrict_mem measurableSet_Icc] with u hdu hu
    refine ((projFiberCLM π x).hasFDerivAt.comp_hasDerivAt u hdu).congr_deriv ?_
    exact projFiberCLM_mul_deriv (by linarith [hts, hu.1]) π hproj x
  have heq := eqOn_markovFlow_of_ac has_ hT hη_ac hη0 hη_deriv ⟨hT, le_rfl⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ S' ↦ v y') heq
  change projFiberCLM π x (markovEvolution (shiftGenerator Q s) 0 (t - s)) y' =
    markovFlow (shiftGenerator a s) η₀ (t - s) y' at hcoord
  rw [projFiberCLM_apply] at hcoord
  have hrhs : markovFlow (shiftGenerator a s) η₀ (t - s) y' = markovEvolution a s t (π x) y' := by
    rw [markovFlow_apply, Finset.sum_eq_single (π x)]
    · rw [markovEvolution_shiftGenerator ha hs le_rfl hT, add_zero, show s + (t - s) = t by ring]
      simp [η₀]
    · intro w' _ hw
      simp [η₀, hw.symm]
    · simp
  have hlhs : ∑ y ∈ Finset.univ.filter (fun y ↦ π y = y'),
        markovEvolution (shiftGenerator Q s) 0 (t - s) x y =
      ∑ y ∈ Finset.univ.filter (fun y ↦ π y = y'), markovEvolution Q s t x y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [markovEvolution_shiftGenerator hQ hs le_rfl hT, add_zero, show s + (t - s) = t by ring]
  rw [← hlhs, hcoord, hrhs]

variable {S₁ S₂ : Type*} [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]

/-- **First-coordinate evolution projection**: if a joint locally integrable generator `Q` on
`S₁ × S₂` projects its first-coordinate marginal rates to `a₁` on `[t₀, ∞)` (`0 ≤ t₀`), then
the transition evolution of `Q` sums over the second coordinate to `markovEvolution a₁`. -/
theorem markovEvolution_proj_fst {Q : ℝ → Matrix (S₁ × S₂) (S₁ × S₂) ℝ}
    {a₁ : ℝ → Matrix S₁ S₁ ℝ} (hQ : IsLocallyIntegrableGenerator Q)
    (ha₁ : IsLocallyIntegrableGenerator a₁) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hproj : ∀ t, t₀ ≤ t → ∀ x₁ x₂ y₁, ∑ y₂ : S₂, Q t (x₁, x₂) (y₁, y₂) = a₁ t x₁ y₁)
    {s t : ℝ} (hts : t₀ ≤ s) (hst : s ≤ t) (x₁ : S₁) (x₂ : S₂) (y₁ : S₁) :
    ∑ y₂ : S₂, markovEvolution Q s t (x₁, x₂) (y₁, y₂) = markovEvolution a₁ s t x₁ y₁ := by
  have hsum_eq (M : Matrix (S₁ × S₂) (S₁ × S₂) ℝ) (p : S₁ × S₂) (z₁ : S₁) :
      ∑ q ∈ Finset.univ.filter (fun q : S₁ × S₂ ↦ q.1 = z₁), M p q =
        ∑ y₂ : S₂, M p (z₁, y₂) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z₁]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  have hproj' : ∀ t, t₀ ≤ t → ∀ p : S₁ × S₂, ∀ z₁ : S₁,
      ∑ q ∈ Finset.univ.filter (fun q : S₁ × S₂ ↦ q.1 = z₁), Q t p q = a₁ t p.1 z₁ := by
    intro t ht ⟨u₁, u₂⟩ z₁
    rw [hsum_eq (Q t) (u₁, u₂) z₁]
    exact hproj t ht u₁ u₂ z₁
  rw [← hsum_eq (markovEvolution Q s t) (x₁, x₂) y₁]
  exact markovEvolution_proj_map hQ ha₁ ht₀ Prod.fst hproj' hts hst (x₁, x₂) y₁

/-- **Second-coordinate evolution projection**: if a joint locally integrable generator `Q` on
`S₁ × S₂` projects its second-coordinate marginal rates to `a₂` on `[t₀, ∞)` (`0 ≤ t₀`), then
the transition evolution of `Q` sums over the first coordinate to `markovEvolution a₂`. -/
theorem markovEvolution_proj_snd {Q : ℝ → Matrix (S₁ × S₂) (S₁ × S₂) ℝ}
    {a₂ : ℝ → Matrix S₂ S₂ ℝ} (hQ : IsLocallyIntegrableGenerator Q)
    (ha₂ : IsLocallyIntegrableGenerator a₂) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hproj : ∀ t, t₀ ≤ t → ∀ x₁ x₂ y₂, ∑ y₁ : S₁, Q t (x₁, x₂) (y₁, y₂) = a₂ t x₂ y₂)
    {s t : ℝ} (hts : t₀ ≤ s) (hst : s ≤ t) (x₁ : S₁) (x₂ : S₂) (y₂ : S₂) :
    ∑ y₁ : S₁, markovEvolution Q s t (x₁, x₂) (y₁, y₂) = markovEvolution a₂ s t x₂ y₂ := by
  have hsum_eq (M : Matrix (S₁ × S₂) (S₁ × S₂) ℝ) (p : S₁ × S₂) (z₂ : S₂) :
      ∑ q ∈ Finset.univ.filter (fun q : S₁ × S₂ ↦ q.2 = z₂), M p q =
        ∑ y₁ : S₁, M p (y₁, z₂) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_eq_single z₂ (fun z _ hz ↦ by simp [hz]) (by simp)]
    simp
  have hproj' : ∀ t, t₀ ≤ t → ∀ p : S₁ × S₂, ∀ z₂ : S₂,
      ∑ q ∈ Finset.univ.filter (fun q : S₁ × S₂ ↦ q.2 = z₂), Q t p q = a₂ t p.2 z₂ := by
    intro t ht ⟨u₁, u₂⟩ z₂
    rw [hsum_eq (Q t) (u₁, u₂) z₂]
    exact hproj t ht u₁ u₂ z₂
  rw [← hsum_eq (markovEvolution Q s t) (x₁, x₂) y₂]
  exact markovEvolution_proj_map hQ ha₂ ht₀ Prod.snd hproj' hts hst (x₁, x₂) y₂

end CouplingEvolutionProjection

section CouplingPathProjection

private def pairList {A B C : Type*} {t₀ : ℝ} (mk : A → B → C) :
    ∀ L : List (Set.Ici t₀ × A), (Fin L.length → B) → List (Set.Ici t₀ × C)
  | [], _ => []
  | (s, x) :: rest, f => (s, mk x (f 0)) :: pairList mk rest (fun i ↦ f i.succ)

private noncomputable def sortedFiberEquiv {A B : Type*} {t₀ : ℝ} (I : Finset (Set.Ici t₀))
    (z : ∀ _ : I, A) : (∀ _ : I, B) ≃ (Fin (sortedPathPairs I z).length → B) :=
  let hlen : (sortedPathPairs I z).length = I.card := by simp [sortedPathPairs]
  { toFun := fun y i ↦ y (I.orderIsoOfFin hlen.symm i)
    invFun := fun f s ↦ f ((I.orderIsoOfFin hlen.symm).symm s)
    left_inv := fun y ↦ by ext s; simp
    right_inv := fun f ↦ by ext i; simp }

private lemma sortedPathPairs_comp_eq_pairList {A B C : Type*} {t₀ : ℝ}
    (I : Finset (Set.Ici t₀)) (mk : A → B → C) (z : ∀ _ : I, A) (y : ∀ _ : I, B) :
    sortedPathPairs I (fun s ↦ mk (z s) (y s)) =
      pairList mk (sortedPathPairs I z) (sortedFiberEquiv I z y) := by
  let hlen : (sortedPathPairs I z).length = I.card := by simp [sortedPathPairs]
  have hlen_pair : ∀ (L : List (Set.Ici t₀ × A)) (f : Fin L.length → B),
      (pairList mk L f).length = L.length := fun L ↦ by
    induction L with
    | nil => intro _; simp [pairList]
    | cons _ _ ih => intro _; simp [pairList, ih]
  have hlen2 : (sortedPathPairs I (fun s ↦ mk (z s) (y s))).length =
      (pairList mk (sortedPathPairs I z) (sortedFiberEquiv I z y)).length := by
    rw [hlen_pair, sortedPathPairs, sortedPathPairs, List.length_map, List.length_attach,
      List.length_map, List.length_attach]
  refine List.ext_getElem hlen2 fun i hi₁ hi₂ ↦ ?_
  have hpair_get : ∀ (L : List (Set.Ici t₀ × A)) (f : Fin L.length → B)
      (j : ℕ) (hj : j < (pairList mk L f).length) (hjL : j < L.length),
      (pairList mk L f)[j]'hj = ((L[j]'hjL).1, mk (L[j]'hjL).2 (f ⟨j, hjL⟩)) := by
    intro L
    induction L with
    | nil => intro _ _ hj; simp [pairList] at hj
    | cons p rest ih =>
      rcases p with ⟨s, x⟩
      intro f j hj hjL
      cases j with
      | zero => rfl
      | succ k =>
        have hk : k < (pairList mk rest fun r ↦ f r.succ).length := by
          simpa [pairList] using hj
        have hkL : k < rest.length := Nat.lt_of_succ_lt_succ hjL
        exact ih (fun r ↦ f r.succ) k hk hkL
  have hi_len : i < (sortedPathPairs I z).length := by
    simpa [sortedPathPairs] using hi₁
  rw [hpair_get (sortedPathPairs I z) (sortedFiberEquiv I z y) i hi₂ hi_len]
  have hord : (sortedPathPairs I z)[i]'hi_len =
      ((I.sort (· ≤ ·))[i]'(by simpa [sortedPathPairs] using hi_len),
        z (I.orderIsoOfFin hlen.symm ⟨i, hi_len⟩)) := by
    simp only [sortedPathPairs, List.getElem_map, List.getElem_attach]
    refine Prod.ext rfl (congrArg z (Subtype.ext ?_))
    exact (Finset.orderEmbOfFin_apply I hlen.symm ⟨i, hi_len⟩).symm
  have hord2 : (sortedPathPairs I (fun s ↦ mk (z s) (y s)))[i]'hi₁ =
      ((I.sort (· ≤ ·))[i]'(by simpa [sortedPathPairs] using hi_len),
        mk (z (I.orderIsoOfFin hlen.symm ⟨i, hi_len⟩))
          (y (I.orderIsoOfFin hlen.symm ⟨i, hi_len⟩))) := by
    simp only [sortedPathPairs, List.getElem_map, List.getElem_attach]
    refine Prod.ext rfl (congrArg₂ mk (congrArg z (Subtype.ext ?_))
      (congrArg y (Subtype.ext ?_))) <;>
      exact (Finset.orderEmbOfFin_apply I hlen.symm ⟨i, hi_len⟩).symm
  rw [hord, hord2]
  rfl

private lemma sum_markovChainProd_pairList {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C]
    {Q : ℝ → Matrix C C ℝ} {a : ℝ → Matrix A A ℝ} {t₀ : ℝ} (e : C ≃ A × B)
    (h_ev : ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t → ∀ (x₁ : A) (x₂ : B) (y₁ : A),
      ∑ y₂ : B, markovEvolution Q s t (e.symm (x₁, x₂)) (e.symm (y₁, y₂)) =
        markovEvolution a s t x₁ y₁)
    (s : Set.Ici t₀) (x₁ : A) (x₂ : B) (L : List (Set.Ici t₀ × A))
    (hL : (s :: L.map Prod.fst).IsChain (· ≤ ·)) :
    ∑ f : Fin L.length → B,
        markovChainProd Q s (e.symm (x₁, x₂)) (pairList (fun x y ↦ e.symm (x, y)) L f) =
      markovChainProd a s x₁ L := by
  induction L generalizing s x₁ x₂ with
  | nil =>
    simp [pairList]
  | cons p rest ih =>
    rcases p with ⟨u, y₁⟩
    simp only [List.map_cons, List.isChain_cons_cons] at hL
    let eFin : (Fin ((u, y₁) :: rest).length → B) ≃ B × (Fin rest.length → B) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun f ↦ by
          ext i
          refine Fin.cases (by simp) (fun j ↦ by simp) i
        right_inv := fun q ↦ by
          apply Prod.ext
          · simp
          · ext i; simp }
    rw [← eFin.symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ y₂ : B, ∀ g : Fin rest.length → B,
        markovChainProd Q s (e.symm (x₁, x₂))
          (pairList (fun x y ↦ e.symm (x, y)) ((u, y₁) :: rest) (eFin.symm (y₂, g))) =
          markovEvolution Q s.val u.val (e.symm (x₁, x₂)) (e.symm (y₁, y₂)) *
            markovChainProd Q u (e.symm (y₁, y₂))
              (pairList (fun x y ↦ e.symm (x, y)) rest g) := fun y₂ g ↦ by
      simp [eFin, pairList]
    simp_rw [hterm, ← Finset.mul_sum, ih u y₁ _ hL.2, ← Finset.sum_mul]
    rw [h_ev s.property hL.1 x₁ x₂ y₁]
    rfl

private lemma sum_markovListWeight_pairList {A B C : Type*}
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype B]
    [Fintype C] [DecidableEq C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {Q : ℝ → Matrix C C ℝ} {a : ℝ → Matrix A A ℝ} {t₀ : ℝ}
    (ν : Measure C) [IsProbabilityMeasure ν] (e : C ≃ A × B)
    (h_ev : ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t → ∀ (x₁ : A) (x₂ : B) (y₁ : A),
      ∑ y₂ : B, markovEvolution Q s t (e.symm (x₁, x₂)) (e.symm (y₁, y₂)) =
        markovEvolution a s t x₁ y₁)
    (L : List (Set.Ici t₀ × A)) (hL : (L.map Prod.fst).IsChain (· ≤ ·)) :
    ∑ f : Fin L.length → B,
        markovListWeight Q t₀ ν (pairList (fun x y ↦ e.symm (x, y)) L f) =
      markovListWeight a t₀ (ν.map (fun c ↦ (e c).1)) L := by
  classical
  cases L with
  | nil =>
    simp [pairList]
  | cons p rest =>
    rcases p with ⟨s, x₁⟩
    simp only [List.map_cons] at hL
    let eFin : (Fin ((s, x₁) :: rest).length → B) ≃ B × (Fin rest.length → B) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun f ↦ by
          ext i
          refine Fin.cases (by simp) (fun j ↦ by simp) i
        right_inv := fun q ↦ by
          apply Prod.ext
          · simp
          · ext i; simp }
    rw [← eFin.symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ x₂ : B, ∀ g : Fin rest.length → B,
        markovListWeight Q t₀ ν
          (pairList (fun x y ↦ e.symm (x, y)) ((s, x₁) :: rest) (eFin.symm (x₂, g))) =
          (∑ p₀ : C, ν.real {p₀} * markovEvolution Q t₀ s.val p₀ (e.symm (x₁, x₂))) *
            markovChainProd Q s (e.symm (x₁, x₂))
              (pairList (fun x y ↦ e.symm (x, y)) rest g) := fun x₂ g ↦ by
      simp [eFin, pairList]
    simp_rw [hterm, ← Finset.mul_sum,
      sum_markovChainProd_pairList e h_ev s x₁ _ rest hL, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ p₀ : C,
        ∑ x₂ : B, ν.real {p₀} * markovEvolution Q t₀ s.val p₀ (e.symm (x₁, x₂)) =
          ν.real {p₀} * markovEvolution a t₀ s.val (e p₀).1 x₁ := fun p₀ ↦ by
      have hsum_ev : ∑ x₂ : B, markovEvolution Q t₀ s.val p₀ (e.symm (x₁, x₂)) =
          markovEvolution a t₀ s.val (e p₀).1 x₁ := by
        simpa using h_ev le_rfl s.property (e p₀).1 (e p₀).2 x₁
      rw [← Finset.mul_sum, hsum_ev]
    simp_rw [hinner]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    simp only [Equiv.apply_symm_apply]
    rw [← Finset.sum_mul]
    congr 1
    have hpre : (fun c : C ↦ (e c).1) ⁻¹' ({u₁} : Set A) =
        ⋃ u₂ ∈ (Finset.univ : Finset B), ({e.symm (u₁, u₂)} : Set C) := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
        exists_true_left]
      constructor
      · intro hc
        refine ⟨(e c).2, ?_⟩
        rw [← hc]
        simp
      · rintro ⟨u₂, rfl⟩
        simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset B)
        (fun u₂ ↦ ({e.symm (u₁, u₂)} : Set C)) := fun a _ b _ hab ↦
      Set.disjoint_singleton.mpr fun h ↦ hab (congrArg Prod.snd (e.symm.injective h))
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton u₁),
      hpre, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν _)]
    rfl

private lemma map_equiv_markovProjectiveFamily {A B C : Type*}
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype B]
    [Fintype C] [DecidableEq C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {Q : ℝ → Matrix C C ℝ} {a : ℝ → Matrix A A ℝ}
    (hQ : IsLocallyIntegrableGenerator Q) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (ν : Measure C) [IsProbabilityMeasure ν] (e : C ≃ A × B)
    (h_ev : ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t → ∀ (x₁ : A) (x₂ : B) (y₁ : A),
      ∑ y₂ : B, markovEvolution Q s t (e.symm (x₁, x₂)) (e.symm (y₁, y₂)) =
        markovEvolution a s t x₁ y₁)
    (I : Finset (Set.Ici t₀)) :
    (markovProjectiveFamily Q t₀ ν I).map (fun y s ↦ (e (y s)).1) =
      markovProjectiveFamily a t₀ (ν.map (fun c ↦ (e c).1)) I := by
  classical
  refine Measure.ext_of_singleton fun z ↦ ?_
  have hm : Measurable (fun y : (∀ _ : I, C) ↦ fun s ↦ (e (y s)).1) :=
    Measurable.of_eval fun s ↦
      (Measurable.of_discrete (f := fun c : C ↦ (e c).1)).comp (measurable_pi_apply s)
  rw [Measure.map_apply hm (measurableSet_singleton z), markovProjectiveFamily_def,
    Measure.sum_apply _ (hm (measurableSet_singleton z)), tsum_fintype]
  simp only [smul_apply, smul_eq_mul]
  have hpre : ∀ y : (∀ _ : I, C),
      (Measure.dirac y) ((fun y' : (∀ _ : I, C) ↦ fun s ↦ (e (y' s)).1) ⁻¹' {z}) =
        if (fun s ↦ (e (y s)).1) = z then 1 else 0 := fun y ↦ by
    rw [Measure.dirac_apply' _ (hm (measurableSet_singleton z))]
    by_cases h : (fun s ↦ (e (y s)).1) = z <;> simp [h]
  simp_rw [hpre, mul_ite, mul_one, mul_zero]
  let eProd : (∀ _ : I, C) ≃ (∀ _ : I, A) × (∀ _ : I, B) :=
    { toFun := fun y ↦ (fun s ↦ (e (y s)).1, fun s ↦ (e (y s)).2)
      invFun := fun p s ↦ e.symm (p.1 s, p.2 s)
      left_inv := fun y ↦ by ext s; simp
      right_inv := fun p ↦ by apply Prod.ext <;> (ext s; simp) }
  rw [← eProd.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hcond : ∀ y₂ : (∀ _ : I, B),
      ∑ y₁ : (∀ _ : I, A),
        (if (fun s ↦ (e (eProd.symm (y₁, y₂) s)).1) = z
          then ENNReal.ofReal (markovListWeight Q t₀ ν
            (sortedPathPairs I (eProd.symm (y₁, y₂))))
          else 0) =
        ENNReal.ofReal (markovListWeight Q t₀ ν
          (sortedPathPairs I (fun s ↦ e.symm (z s, y₂ s)))) := fun y₂ ↦ by
    have heq : ∀ y₁ : (∀ _ : I, A),
        (fun s ↦ (e (eProd.symm (y₁, y₂) s)).1) = y₁ := fun y₁ ↦ by
      ext s; simp [eProd]
    simp_rw [heq]
    rw [Finset.sum_ite_eq' Finset.univ z]
    change (if z ∈ Finset.univ then _ else 0) = _
    rw [ite_eq_left (Finset.mem_univ z)]
    rfl
  have hsum_cond :
      (∑ y₂ : (∀ _ : I, B), ∑ y₁ : (∀ _ : I, A),
        if (fun s ↦ (e (eProd.symm (y₁, y₂) s)).1) = z
        then ENNReal.ofReal (markovListWeight Q t₀ ν
          ((I.sort (· ≤ ·)).attach.map fun s ↦
            (s.val, eProd.symm (y₁, y₂) ⟨s.val, (Finset.mem_sort (· ≤ ·)).mp s.property⟩)))
        else 0) =
      ∑ y₂ : (∀ _ : I, B), ENNReal.ofReal (markovListWeight Q t₀ ν
        (sortedPathPairs I (fun s ↦ e.symm (z s, y₂ s)))) :=
    Finset.sum_congr rfl fun y₂ _ ↦ hcond y₂
  rw [hsum_cond]
  have hnn : ∀ y₂ : (∀ _ : I, B),
      0 ≤ markovListWeight Q t₀ ν (sortedPathPairs I (fun s ↦ e.symm (z s, y₂ s))) := fun y₂ ↦
    markovListWeight_sorted_nonneg hQ ht₀ ν I (fun s ↦ e.symm (z s, y₂ s))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y₂ _ ↦ hnn y₂), markovProjectiveFamily_singleton]
  congr 1
  change ∑ y₂ : (∀ _ : I, B),
    markovListWeight Q t₀ ν (sortedPathPairs I (fun s ↦ e.symm (z s, y₂ s))) =
    markovListWeight a t₀ (ν.map (fun c ↦ (e c).1)) (sortedPathPairs I z)
  simp_rw [sortedPathPairs_comp_eq_pairList I (fun x y ↦ e.symm (x, y)) z]
  rw [(sortedFiberEquiv I z).sum_comp
    (fun f ↦ markovListWeight Q t₀ ν (pairList (fun x y ↦ e.symm (x, y)) (sortedPathPairs I z) f))]
  exact sum_markovListWeight_pairList ν e h_ev (sortedPathPairs I z) (sortedPathPairs_isChain I z)

private lemma markovPathLaw_map_equiv_eq {A B C : Type*}
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [Fintype B]
    [Fintype C] [DecidableEq C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {Q : ℝ → Matrix C C ℝ} {a : ℝ → Matrix A A ℝ}
    (hQ : IsLocallyIntegrableGenerator Q) (ha : IsLocallyIntegrableGenerator a)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ν : Measure C) [IsProbabilityMeasure ν] (e : C ≃ A × B)
    (h_ev : ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t → ∀ (x₁ : A) (x₂ : B) (y₁ : A),
      ∑ y₂ : B, markovEvolution Q s t (e.symm (x₁, x₂)) (e.symm (y₁, y₂)) =
        markovEvolution a s t x₁ y₁) :
    (markovPathLaw Q t₀ ν).map (fun ω s ↦ (e (ω s)).1) =
      markovPathLaw a t₀ (ν.map (fun c ↦ (e c).1)) := by
  have : StandardBorelSpace A := by
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    have : BorelSpace A := inferInstance
    infer_instance
  have : IsProbabilityMeasure (ν.map (fun c ↦ (e c).1)) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete .univ, preimage_univ, measure_univ]⟩
  have (I : Finset (Set.Ici t₀)) :
      IsProbabilityMeasure (markovProjectiveFamily a t₀ (ν.map (fun c ↦ (e c).1)) I) :=
    isProbabilityMeasure_markovProjectiveFamily ha ht₀ I
  rw [markovPathLaw_eq_projectiveLimit ha ht₀ (ν.map (fun c ↦ (e c).1))]
  refine projectiveLimit_eq_of_isProjectiveLimit
    (isProjectiveMeasureFamily_markovProjectiveFamily ha ht₀) fun I ↦ ?_
  have hm_map : Measurable (fun ω : (∀ _ : Set.Ici t₀, C) ↦ fun s ↦ (e (ω s)).1) :=
    measurable_pi_iff.mpr fun s ↦
      (Measurable.of_discrete (f := fun c : C ↦ (e c).1)).comp (measurable_pi_apply s)
  have hm_res : Measurable (fun y : (∀ _ : I, C) ↦ fun s ↦ (e (y s)).1) :=
    Measurable.of_eval fun s ↦
      (Measurable.of_discrete (f := fun c : C ↦ (e c).1)).comp (measurable_pi_apply s)
  have hcomp : I.restrict ∘ (fun ω : (∀ _ : Set.Ici t₀, C) ↦ fun s ↦ (e (ω s)).1) =
      (fun y : (∀ _ : I, C) ↦ fun s ↦ (e (y s)).1) ∘ I.restrict := rfl
  rw [Measure.map_map (Finset.measurable_restrict I) hm_map, hcomp,
    ← Measure.map_map hm_res (Finset.measurable_restrict I),
    map_restrict_markovPathLaw hQ ht₀ ν I,
    map_equiv_markovProjectiveFamily hQ ht₀ ν e h_ev I]

variable {S₁ S₂ : Type*}
  [Fintype S₁] [DecidableEq S₁] [MeasurableSpace S₁] [DiscreteMeasurableSpace S₁]
  [Fintype S₂] [DecidableEq S₂] [MeasurableSpace S₂] [DiscreteMeasurableSpace S₂]

/-- **Markovian coupling path-law first-coordinate projection**: if a joint locally integrable
generator `Q` on `S₁ × S₂` has first-coordinate marginal generator `a₁` on `[t₀, ∞)` (`0 ≤ t₀`),
then pushing `markovPathLaw Q t₀ ν` forward along `ω ↦ fun s ↦ (ω s).1` recovers
`markovPathLaw a₁ t₀ ν.fst`. -/
theorem markovPathLaw_map_fst_eq {Q : ℝ → Matrix (S₁ × S₂) (S₁ × S₂) ℝ}
    {a₁ : ℝ → Matrix S₁ S₁ ℝ} (hQ : IsLocallyIntegrableGenerator Q)
    (ha₁ : IsLocallyIntegrableGenerator a₁) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (ν : Measure (S₁ × S₂)) [IsProbabilityMeasure ν]
    (hproj : ∀ t, t₀ ≤ t → ∀ x₁ x₂ y₁, ∑ y₂ : S₂, Q t (x₁, x₂) (y₁, y₂) = a₁ t x₁ y₁) :
    (markovPathLaw Q t₀ ν).map (fun ω s ↦ (ω s).1) = markovPathLaw a₁ t₀ ν.fst := by
  simpa only [Measure.fst, Equiv.refl_apply] using
    markovPathLaw_map_equiv_eq hQ ha₁ ht₀ ν (Equiv.refl (S₁ × S₂))
      (fun hts hst x₁ x₂ y₁ ↦ markovEvolution_proj_fst hQ ha₁ ht₀ hproj hts hst x₁ x₂ y₁)

/-- **Markovian coupling path-law second-coordinate projection**: if a joint locally integrable
generator `Q` on `S₁ × S₂` has second-coordinate marginal generator `a₂` on `[t₀, ∞)` (`0 ≤ t₀`),
then pushing `markovPathLaw Q t₀ ν` forward along `ω ↦ fun s ↦ (ω s).2` recovers
`markovPathLaw a₂ t₀ ν.snd`. -/
theorem markovPathLaw_map_snd_eq {Q : ℝ → Matrix (S₁ × S₂) (S₁ × S₂) ℝ}
    {a₂ : ℝ → Matrix S₂ S₂ ℝ} (hQ : IsLocallyIntegrableGenerator Q)
    (ha₂ : IsLocallyIntegrableGenerator a₂) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (ν : Measure (S₁ × S₂)) [IsProbabilityMeasure ν]
    (hproj : ∀ t, t₀ ≤ t → ∀ x₁ x₂ y₂, ∑ y₁ : S₁, Q t (x₁, x₂) (y₁, y₂) = a₂ t x₂ y₂) :
    (markovPathLaw Q t₀ ν).map (fun ω s ↦ (ω s).2) = markovPathLaw a₂ t₀ ν.snd := by
  simpa only [Measure.snd, Equiv.prodComm_apply, Prod.fst_swap] using
    markovPathLaw_map_equiv_eq hQ ha₂ ht₀ ν (Equiv.prodComm S₁ S₂)
      (fun hts hst x₂ x₁ y₂ ↦ markovEvolution_proj_snd hQ ha₂ ht₀ hproj hts hst x₁ x₂ y₂)

end CouplingPathProjection

/-! ### 4. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- **Positive witness**: explicit closed-form one-time marginal law on path space for the
symmetric two-state flip generator `Matrix.flipGeneratorFinTwo` started at `x₀ : Fin 2`. -/
theorem markovPathLaw_flipGeneratorFinTwo_eval {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (s : Set.Ici t₀)
    (x₀ y : Fin 2) :
    (markovPathLaw (fun _ : ℝ ↦ flipGeneratorFinTwo) t₀ (Measure.dirac x₀)).real
      {ω | ω s = y} =
        if x₀ = y then (1 + Real.exp (-2 * (s.val - t₀))) / 2
        else (1 - Real.exp (-2 * (s.val - t₀))) / 2 := by
  rw [markovPathLaw_eval_singleton_dirac isLocallyIntegrableGenerator_flipGeneratorFinTwo ht₀,
    markovEvolution_flipGeneratorFinTwo ht₀ s.property, exp_smul_flipGeneratorFinTwo_apply]

/-- **Positive coupling witness**: the synchronous simultaneous-flip generator on `Fin 2 × Fin 2`
is a locally integrable Markov generator with nonzero simultaneous-jump rate `(0, 0) → (1, 1)`
whose both coordinate path-space projections recover `markovPathLaw (fun _ ↦ flipGeneratorFinTwo)`.
-/
theorem exists_markovPathLaw_coupling_fin_two {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (ν : Measure (Fin 2 × Fin 2)) [IsProbabilityMeasure ν] :
    ∃ Q : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      IsLocallyIntegrableGenerator Q ∧
      (∀ t, Q t (0, 0) (1, 1) ≠ 0) ∧
      (markovPathLaw Q t₀ ν).map (fun ω s ↦ (ω s).1) =
        markovPathLaw (fun _ ↦ flipGeneratorFinTwo) t₀ ν.fst ∧
      (markovPathLaw Q t₀ ν).map (fun ω s ↦ (ω s).2) =
        markovPathLaw (fun _ ↦ flipGeneratorFinTwo) t₀ ν.snd := by
  let Q₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun p q ↦ if p = q then (-1 : ℝ) else if p.1 ≠ q.1 ∧ p.2 ≠ q.2 then 1 else 0
  have hQ₀ : Q₀.IsMarkovGenerator := by
    rw [isMarkovGenerator_iff, isMetzler_iff]
    refine ⟨fun p q hpq ↦ ?_, fun p ↦ ?_⟩
    · dsimp only [Q₀, Matrix.of_apply]
      rw [ite_eq_right hpq]
      split_ifs <;> norm_num
    · rcases p with ⟨x₁, x₂⟩
      fin_cases x₁ <;> fin_cases x₂ <;>
        norm_num [Q₀, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hQ : IsLocallyIntegrableGenerator (fun _ : ℝ ↦ Q₀) :=
    isLocallyIntegrableGenerator_const hQ₀
  have hproj₁ : ∀ t, t₀ ≤ t → ∀ x₁ x₂ y₁, ∑ y₂ : Fin 2, Q₀ (x₁, x₂) (y₁, y₂) =
      flipGeneratorFinTwo x₁ y₁ := fun _ _ x₁ x₂ y₁ ↦ by
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;>
      norm_num [Q₀, Fin.sum_univ_two, flipGeneratorFinTwo_apply]
  have hproj₂ : ∀ t, t₀ ≤ t → ∀ x₁ x₂ y₂, ∑ y₁ : Fin 2, Q₀ (x₁, x₂) (y₁, y₂) =
      flipGeneratorFinTwo x₂ y₂ := fun _ _ x₁ x₂ y₂ ↦ by
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
      norm_num [Q₀, Fin.sum_univ_two, flipGeneratorFinTwo_apply]
  refine ⟨fun _ ↦ Q₀, hQ, fun _ ↦ by norm_num [Q₀], ?_, ?_⟩
  · exact markovPathLaw_map_fst_eq hQ isLocallyIntegrableGenerator_flipGeneratorFinTwo ht₀ ν hproj₁
  · exact markovPathLaw_map_snd_eq hQ isLocallyIntegrableGenerator_flipGeneratorFinTwo ht₀ ν hproj₂

/-- **Negative sharpness witness**: without the rate-projection condition, the first-coordinate
pushforward of the zero-generator path law on `Fin 2 × Fin 2` differs from the flip-generator
path law on `Fin 2`. -/
theorem not_markovPathLaw_map_fst_eq_zero_vs_flip :
    (markovPathLaw (fun _ : ℝ ↦ (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) 0
        (Measure.dirac ((0, 0) : Fin 2 × Fin 2))).map (fun ω s ↦ (ω s).1) ≠
      markovPathLaw (fun _ : ℝ ↦ flipGeneratorFinTwo) 0 (Measure.dirac (0 : Fin 2)) := by
  intro heq
  let s₁ : Set.Ici (0 : ℝ) := ⟨1, zero_le_one⟩
  have hzero_gen :
      IsLocallyIntegrableGenerator (fun _ : ℝ ↦ (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) :=
    isLocallyIntegrableGenerator_const isMarkovGenerator_zero
  have hzero_gen₁ : IsLocallyIntegrableGenerator (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    isLocallyIntegrableGenerator_const isMarkovGenerator_zero
  have hmap :
      (markovPathLaw (fun _ : ℝ ↦ (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) 0
          (Measure.dirac ((0, 0) : Fin 2 × Fin 2))).map (fun ω s ↦ (ω s).1) =
        markovPathLaw (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0
          (Measure.dirac (0 : Fin 2)) := by
    have hfst : (Measure.dirac ((0, 0) : Fin 2 × Fin 2)).fst = Measure.dirac (0 : Fin 2) := by
      simp [Measure.fst]
    rw [← hfst]
    exact markovPathLaw_map_fst_eq hzero_gen hzero_gen₁ le_rfl
      (Measure.dirac ((0, 0) : Fin 2 × Fin 2)) (fun _ _ _ _ _ ↦ by simp)
  have h01 := congrArg (fun μ : Measure (∀ _ : Set.Ici (0 : ℝ), Fin 2) ↦ μ.real {ω | ω s₁ = 1})
    (hmap.symm.trans heq)
  rw [markovPathLaw_eval_singleton_dirac hzero_gen₁ le_rfl 0 s₁ 1,
    markovPathLaw_flipGeneratorFinTwo_eval le_rfl s₁ 0 1] at h01
  have hleft : markovEvolution (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 0 1 = 0 := by
    open scoped Matrix.Norms.Operator in
    rw [markovEvolution_const isMarkovGenerator_zero le_rfl zero_le_one, sub_zero, smul_zero,
      NormedSpace.exp_zero]
    norm_num
  have hright : (if (0 : Fin 2) = 1 then (1 + Real.exp (-2 * (s₁.val - 0))) / 2
      else (1 - Real.exp (-2 * (s₁.val - 0))) / 2) = (1 - Real.exp (-2)) / 2 := by
    simp [s₁]
  change markovEvolution (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 0 1 = _ at h01
  rw [hleft, hright] at h01
  have hexp : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end Witnesses

end Matrix
