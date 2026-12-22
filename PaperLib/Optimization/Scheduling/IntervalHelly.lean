module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# One-Dimensional Helly Property for Half-Open Execution Intervals

Reusable scheduling infrastructure for half-open execution intervals `[s, s + p)` over
linearly ordered additive structures (`ℕ`, `ℤ`, `ℚ`, `ℝ`, and abstract linearly ordered cancellative
abelian monoids or groups), active operation sets, cumulative active load, and the constructive
one-dimensional Helly intersection theorem with maximum start time as witness.

## Main declarations

- **Execution intervals and pairwise separation**: `Scheduling.execInterval`,
  `Scheduling.execInterval_def`, `Scheduling.mem_execInterval_iff`,
  `Scheduling.disjoint_execInterval_of_le`, `Scheduling.lt_add_of_not_disjoint_execInterval`,
  `Scheduling.execInterval_eq_empty_of_nonpos`, `Scheduling.execInterval_zero`,
  `Scheduling.execInterval_nonempty_iff`, `Scheduling.start_mem_execInterval_of_pos`,
  `Scheduling.execInterval_eq_empty_iff`, `Scheduling.not_disjoint_execInterval_iff`, and
  `Scheduling.disjoint_execInterval_iff`.
- **Active set and cumulative active load**: `Scheduling.activeSet`, `Scheduling.activeSet_def`,
  `Scheduling.mem_activeSet_iff`, `Scheduling.mem_activeSet_iff_execInterval`,
  `Scheduling.activeSet_subset`, `Scheduling.activeSet_mono_subset`, `Scheduling.activeSet_empty`,
  `Scheduling.activeLoad`, `Scheduling.activeLoad_def`, `Scheduling.activeLoad_empty`,
  `Scheduling.activeLoad_mono_subset`, `Scheduling.activeLoad_le_card`,
  `Scheduling.activeLoad_eq_zero_iff`, `Scheduling.activeLoad_eq_zero_of_lt`,
  `Scheduling.activeLoad_eq_zero_of_ge`, and `Scheduling.activeLoad_congr`.
- **One-dimensional Helly property**: `Scheduling.mem_execInterval_sup'_of_pairwise_overlap`,
  `Scheduling.subset_activeSet_sup'_of_pairwise_overlap`,
  `Scheduling.card_le_activeLoad_sup'_of_pairwise_overlap`,
  `Scheduling.exists_mem_forall_execInterval_iff_pairwise`,
  `Scheduling.exists_mem_forall_execInterval_iff_lt_all`,
  `Scheduling.exists_mem_forall_execInterval_iff_lt`, and
  `Scheduling.exists_mem_forall_execInterval_iff_pairwise_ne`.
- **Concrete witnesses and sharpness counterexamples**: `Scheduling.helly_fin3_overlap_witness`
  and `Scheduling.sharpness_zero_procTime_disjoint_and_helly`.

## References

* Roderich Wallrath, *Transformer-Based Flow Shop Scheduling Using MILP-Generated Training
  Data*, arXiv:2608.29690 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Scheduling

/-! ### Execution intervals and pairwise disjointness -/

section ExecIntervalBase

variable {R : Type*} [Add R] [Preorder R]

/-- The half-open execution interval `[s, s + p)` of an operation starting at `s` with processing
time `p`. -/
def execInterval (s p : R) : Set R :=
  Set.Ico s (s + p)

/-- Definitional unfolding of `Scheduling.execInterval`. -/
lemma execInterval_def (s p : R) : execInterval s p = Set.Ico s (s + p) := rfl

/-- Membership characterization of `Scheduling.execInterval`. -/
@[simp, grind =]
lemma mem_execInterval_iff {s p t : R} :
    t ∈ execInterval s p ↔ s ≤ t ∧ t < s + p := Iff.rfl

/-- If operation 1 finishes at or before operation 2 starts (`s₁ + p₁ ≤ s₂`), then their half-open
execution intervals are disjoint. -/
theorem disjoint_execInterval_of_le {s₁ p₁ s₂ p₂ : R} (h : s₁ + p₁ ≤ s₂) :
    Disjoint (execInterval s₁ p₁) (execInterval s₂ p₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_irrefl _ (h₁.2.trans_le (h.trans h₂.1))

/-- If two half-open execution intervals are not disjoint, then each starts strictly before the
other finishes. -/
theorem lt_add_of_not_disjoint_execInterval {s₁ p₁ s₂ p₂ : R}
    (h : ¬ Disjoint (execInterval s₁ p₁) (execInterval s₂ p₂)) :
    s₁ < s₂ + p₂ ∧ s₂ < s₁ + p₁ := by
  obtain ⟨t, ht₁, ht₂⟩ := Set.not_disjoint_iff.mp h
  exact ⟨ht₁.1.trans_lt ht₂.2, ht₂.1.trans_lt ht₁.2⟩

end ExecIntervalBase

section ExecIntervalMonoid

variable {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- A nonpositive processing time produces an empty execution interval. -/
theorem execInterval_eq_empty_of_nonpos {s p : R} (hp : p ≤ 0) :
    execInterval s p = ∅ := by
  rw [execInterval_def]
  exact Set.Ico_eq_empty_of_le (add_le_of_nonpos_right hp)

/-- Zero processing time yields an empty execution interval. -/
@[simp]
theorem execInterval_zero (s : R) : execInterval s 0 = ∅ :=
  execInterval_eq_empty_of_nonpos le_rfl

end ExecIntervalMonoid

section ExecIntervalCancel

variable {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- A half-open execution interval `[s, s + p)` is nonempty if and only if `0 < p`. -/
theorem execInterval_nonempty_iff {s p : R} :
    (execInterval s p).Nonempty ↔ 0 < p := by
  rw [execInterval_def, Set.nonempty_Ico, lt_add_iff_pos_right]

/-- The start time `s` belongs to `execInterval s p` whenever `0 < p`. -/
theorem start_mem_execInterval_of_pos {s p : R} (hp : 0 < p) :
    s ∈ execInterval s p :=
  ⟨le_rfl, lt_add_of_pos_right s hp⟩

/-- A half-open execution interval `[s, s + p)` is empty if and only if `p ≤ 0`. -/
theorem execInterval_eq_empty_iff {s p : R} :
    execInterval s p = ∅ ↔ p ≤ 0 := by
  rw [← Set.not_nonempty_iff_eq_empty, execInterval_nonempty_iff, not_lt]

/-- Two positive-duration execution intervals overlap if and only if each starts strictly before
the other completes. -/
theorem not_disjoint_execInterval_iff {s₁ p₁ s₂ p₂ : R} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ¬ Disjoint (execInterval s₁ p₁) (execInterval s₂ p₂) ↔ s₁ < s₂ + p₂ ∧ s₂ < s₁ + p₁ := by
  refine ⟨lt_add_of_not_disjoint_execInterval, fun ⟨h₁₂, h₂₁⟩ ↦ ?_⟩
  refine Set.not_disjoint_iff.mpr ⟨max s₁ s₂, ?_, ?_⟩
  · exact ⟨le_max_left s₁ s₂, max_lt (lt_add_of_pos_right s₁ hp₁) h₂₁⟩
  · exact ⟨le_max_right s₁ s₂, max_lt h₁₂ (lt_add_of_pos_right s₂ hp₂)⟩

/-- Two positive-duration execution intervals are disjoint if and only if one completes at or
before the other starts. -/
theorem disjoint_execInterval_iff {s₁ p₁ s₂ p₂ : R} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    Disjoint (execInterval s₁ p₁) (execInterval s₂ p₂) ↔ s₁ + p₁ ≤ s₂ ∨ s₂ + p₂ ≤ s₁ := by
  rw [← not_iff_not, not_disjoint_execInterval_iff hp₁ hp₂, not_or, not_le, not_le, and_comm]

end ExecIntervalCancel

/-! ### Active operation set and cumulative active load -/

section ActiveLoad

variable {ι R : Type*} [Add R] [LinearOrder R]

/-- The finite subset of operations in `A` that are actively executing at time `t`, i.e., whose
half-open execution interval `[s i, s i + p i)` contains `t`. -/
def activeSet (A : Finset ι) (s p : ι → R) (t : R) : Finset ι :=
  A.filter (fun i ↦ s i ≤ t ∧ t < s i + p i)

/-- Definitional unfolding of `Scheduling.activeSet`. -/
lemma activeSet_def (A : Finset ι) (s p : ι → R) (t : R) :
    activeSet A s p t = A.filter (fun i ↦ s i ≤ t ∧ t < s i + p i) := rfl

/-- Membership characterization of `Scheduling.activeSet`. -/
@[simp, grind =]
lemma mem_activeSet_iff {A : Finset ι} {s p : ι → R} {t : R} {i : ι} :
    i ∈ activeSet A s p t ↔ i ∈ A ∧ s i ≤ t ∧ t < s i + p i := by
  rw [activeSet_def, Finset.mem_filter]

/-- Membership in `activeSet A s p t` expressed via `execInterval`. -/
lemma mem_activeSet_iff_execInterval {A : Finset ι} {s p : ι → R} {t : R} {i : ι} :
    i ∈ activeSet A s p t ↔ i ∈ A ∧ t ∈ execInterval (s i) (p i) := by
  rw [mem_activeSet_iff, mem_execInterval_iff]

/-- Every active operation at time `t` belongs to `A`. -/
theorem activeSet_subset (A : Finset ι) (s p : ι → R) (t : R) :
    activeSet A s p t ⊆ A :=
  Finset.filter_subset _ A

/-- Monotonicity of `activeSet` under finite subset inclusion. -/
theorem activeSet_mono_subset {A B : Finset ι} (hAB : A ⊆ B) (s p : ι → R) (t : R) :
    activeSet A s p t ⊆ activeSet B s p t :=
  fun _ hi ↦ mem_activeSet_iff.mpr ⟨hAB (mem_activeSet_iff.mp hi).1, (mem_activeSet_iff.mp hi).2⟩

/-- No operations are active in the empty operation set. -/
@[simp]
theorem activeSet_empty (s p : ι → R) (t : R) :
    activeSet (∅ : Finset ι) s p t = ∅ := by
  rw [activeSet_def, Finset.filter_empty]

/-- The cumulative active load at time `t`: the number of operations in `A` executing at `t`. -/
def activeLoad (A : Finset ι) (s p : ι → R) (t : R) : ℕ :=
  (activeSet A s p t).card

/-- Definitional unfolding of `Scheduling.activeLoad`. -/
lemma activeLoad_def (A : Finset ι) (s p : ι → R) (t : R) :
    activeLoad A s p t = (activeSet A s p t).card := rfl

/-- The cumulative active load of the empty operation set is `0`. -/
@[simp]
theorem activeLoad_empty (s p : ι → R) (t : R) :
    activeLoad (∅ : Finset ι) s p t = 0 := by
  rw [activeLoad_def, activeSet_empty, Finset.card_empty]

/-- Monotonicity of `activeLoad` under finite subset inclusion. -/
theorem activeLoad_mono_subset {A B : Finset ι} (hAB : A ⊆ B) (s p : ι → R) (t : R) :
    activeLoad A s p t ≤ activeLoad B s p t :=
  Finset.card_le_card (activeSet_mono_subset hAB s p t)

/-- The active load at any time `t` is bounded above by the total number of operations `A.card`. -/
theorem activeLoad_le_card (A : Finset ι) (s p : ι → R) (t : R) :
    activeLoad A s p t ≤ A.card :=
  Finset.card_le_card (activeSet_subset A s p t)

/-- Characterization of zero active load at time `t`. -/
theorem activeLoad_eq_zero_iff (A : Finset ι) (s p : ι → R) (t : R) :
    activeLoad A s p t = 0 ↔ ∀ i ∈ A, t < s i ∨ s i + p i ≤ t := by
  rw [activeLoad_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun i ↦ ?_
  rw [mem_activeSet_iff, not_and, not_and_or, not_le, not_lt]

/-- If every operation in `A` starts strictly after `t`, then the active load at `t` is `0`. -/
theorem activeLoad_eq_zero_of_lt {A : Finset ι} {s p : ι → R} {t : R}
    (h : ∀ i ∈ A, t < s i) : activeLoad A s p t = 0 :=
  (activeLoad_eq_zero_iff A s p t).mpr fun i hi ↦ Or.inl (h i hi)

/-- If every operation in `A` completes at or before `t`, then the active load at `t` is `0`. -/
theorem activeLoad_eq_zero_of_ge {A : Finset ι} {s p : ι → R} {t : R}
    (h : ∀ i ∈ A, s i + p i ≤ t) : activeLoad A s p t = 0 :=
  (activeLoad_eq_zero_iff A s p t).mpr fun i hi ↦ Or.inr (h i hi)

/-- Pointwise agreement of start and processing times on `A` preserves `activeLoad`. -/
theorem activeLoad_congr {A : Finset ι} {s₁ s₂ p₁ p₂ : ι → R}
    (hs : ∀ i ∈ A, s₁ i = s₂ i) (hp : ∀ i ∈ A, p₁ i = p₂ i) (t : R) :
    activeLoad A s₁ p₁ t = activeLoad A s₂ p₂ t := by
  rw [activeLoad_def, activeLoad_def]
  congr 1
  ext i
  rw [mem_activeSet_iff, mem_activeSet_iff]
  exact and_congr_right fun hi ↦ by rw [hs i hi, hp i hi]

end ActiveLoad

/-! ### One-dimensional Helly property for half-open execution intervals -/

section HellyBase

variable {ι R : Type*} [Add R] [LinearOrder R]

/-- Constructive 1D Helly witness: if `Q` is nonempty and every pair `i, j ∈ Q` satisfies
`s i < s j + p j`, then the maximum start time `Q.sup' hQ s` belongs to every execution interval
`execInterval (s i) (p i)` for `i ∈ Q`. -/
theorem mem_execInterval_sup'_of_pairwise_overlap {Q : Finset ι} (hQ : Q.Nonempty)
    {s p : ι → R} (h : ∀ i ∈ Q, ∀ j ∈ Q, s i < s j + p j) :
    ∀ i ∈ Q, Q.sup' hQ s ∈ execInterval (s i) (p i) := by
  intro i hi
  refine ⟨Finset.le_sup' s hi, ?_⟩
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup' hQ s
  rw [hsup]
  exact h j hj i hi

/-- Under pairwise overlap on a nonempty subset `Q ⊆ A`, every operation in `Q` is active at the
maximum start time `Q.sup' hQ s`. -/
theorem subset_activeSet_sup'_of_pairwise_overlap {A Q : Finset ι} (hQA : Q ⊆ A)
    (hQ : Q.Nonempty) {s p : ι → R} (h : ∀ i ∈ Q, ∀ j ∈ Q, s i < s j + p j) :
    Q ⊆ activeSet A s p (Q.sup' hQ s) := fun i hi ↦
  mem_activeSet_iff_execInterval.mpr
    ⟨hQA hi, mem_execInterval_sup'_of_pairwise_overlap hQ h i hi⟩

/-- Under pairwise overlap on a nonempty subset `Q ⊆ A`, the active load at `Q.sup' hQ s` is at
least `Q.card`. -/
theorem card_le_activeLoad_sup'_of_pairwise_overlap {A Q : Finset ι} (hQA : Q ⊆ A)
    (hQ : Q.Nonempty) {s p : ι → R} (h : ∀ i ∈ Q, ∀ j ∈ Q, s i < s j + p j) :
    Q.card ≤ activeLoad A s p (Q.sup' hQ s) :=
  Finset.card_le_card (subset_activeSet_sup'_of_pairwise_overlap hQA hQ h)

/-- One-dimensional Helly theorem for half-open intervals (pairwise non-disjointness form): a
nonempty finite family of half-open execution intervals has a common point if and only if every
pair (including self-pairs) is non-disjoint. -/
theorem exists_mem_forall_execInterval_iff_pairwise {Q : Finset ι} (hQ : Q.Nonempty)
    (s p : ι → R) :
    (∃ t : R, ∀ i ∈ Q, t ∈ execInterval (s i) (p i)) ↔
      ∀ i ∈ Q, ∀ j ∈ Q, ¬ Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) := by
  refine ⟨fun ⟨t, ht⟩ i hi j hj ↦ Set.not_disjoint_iff.mpr ⟨t, ht i hi, ht j hj⟩, fun h ↦ ?_⟩
  refine ⟨Q.sup' hQ s, mem_execInterval_sup'_of_pairwise_overlap hQ fun i hi j hj ↦ ?_⟩
  exact (lt_add_of_not_disjoint_execInterval (h i hi j hj)).1

/-- One-dimensional Helly theorem (all-pairs endpoint inequality form): a nonempty finite family of
half-open execution intervals has a common point if and only if `s i < s j + p j` for all
`i, j ∈ Q`. -/
theorem exists_mem_forall_execInterval_iff_lt_all {Q : Finset ι} (hQ : Q.Nonempty)
    (s p : ι → R) :
    (∃ t : R, ∀ i ∈ Q, t ∈ execInterval (s i) (p i)) ↔
      ∀ i ∈ Q, ∀ j ∈ Q, s i < s j + p j :=
  ⟨fun ⟨_, ht⟩ i hi j hj ↦ (ht i hi).1.trans_lt (ht j hj).2,
   fun h ↦ ⟨Q.sup' hQ s, mem_execInterval_sup'_of_pairwise_overlap hQ h⟩⟩

end HellyBase

section HellyCancel

variable {ι R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- One-dimensional Helly theorem for positive-duration execution intervals (distinct-pair endpoint
inequality form): when `Q` is nonempty and every `i ∈ Q` satisfies `0 < p i`, the intervals share
a common point if and only if `s i < s j + p j` for all distinct `i, j ∈ Q`. -/
theorem exists_mem_forall_execInterval_iff_lt {Q : Finset ι} (hQ : Q.Nonempty)
    {s p : ι → R} (hp : ∀ i ∈ Q, 0 < p i) :
    (∃ t : R, ∀ i ∈ Q, t ∈ execInterval (s i) (p i)) ↔
      ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → s i < s j + p j := by
  rw [exists_mem_forall_execInterval_iff_lt_all hQ]
  refine ⟨fun h i hi j hj _ ↦ h i hi j hj, fun h i hi j hj ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    exact lt_add_of_pos_right (s i) (hp i hi)
  · exact h i hi j hj hij

/-- One-dimensional Helly theorem for positive-duration execution intervals (distinct-pair
non-disjointness form): when `Q` is nonempty and `0 < p i` for all `i ∈ Q`, the intervals share a
common point if and only if every pair of distinct intervals is non-disjoint. -/
theorem exists_mem_forall_execInterval_iff_pairwise_ne {Q : Finset ι} (hQ : Q.Nonempty)
    {s p : ι → R} (hp : ∀ i ∈ Q, 0 < p i) :
    (∃ t : R, ∀ i ∈ Q, t ∈ execInterval (s i) (p i)) ↔
      ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j →
        ¬ Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) := by
  rw [exists_mem_forall_execInterval_iff_pairwise hQ]
  refine ⟨fun h i hi j hj _ ↦ h i hi j hj, fun h i hi j hj ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    exact Set.not_disjoint_iff.mpr
      ⟨s i, start_mem_execInterval_of_pos (hp i hi), start_mem_execInterval_of_pos (hp i hi)⟩
  · exact h i hi j hj hij

end HellyCancel

/-! ### Concrete Helly witness and zero-duration sharpness counterexample -/

section HellyWitnesses

/-- Concrete `Fin 3` Helly pairwise-overlap witness: `[0, 3)`, `[1, 4)`, and `[2, 5)` pairwise
overlap, their maximum start time `2` lies in all three intervals, and the active load at `t = 2`
equals `3`. -/
theorem helly_fin3_overlap_witness :
    let s : Fin 3 → ℝ := ![0, 1, 2]
    let p : Fin 3 → ℝ := ![3, 3, 3]
    (∀ i : Fin 3, (2 : ℝ) ∈ execInterval (s i) (p i)) ∧
    activeLoad (Finset.univ : Finset (Fin 3)) s p 2 = 3 := by
  dsimp only
  have hmem : ∀ i : Fin 3, (2 : ℝ) ∈ execInterval ((![0, 1, 2] : Fin 3 → ℝ) i)
      ((![3, 3, 3] : Fin 3 → ℝ) i) := by
    intro i
    rw [mem_execInterval_iff]
    fin_cases i <;> norm_num
  refine ⟨hmem, le_antisymm (activeLoad_le_card _ _ _ _) ?_⟩
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆
      activeSet Finset.univ (![0, 1, 2] : Fin 3 → ℝ) ![3, 3, 3] 2 :=
    fun i _ ↦ mem_activeSet_iff_execInterval.mpr ⟨Finset.mem_univ i, hmem i⟩
  simpa [activeLoad_def] using Finset.card_le_card hsub

/-- Sharpness of `0 < p` for `disjoint_execInterval_iff`, `not_disjoint_execInterval_iff`, and
the distinct-pair Helly equivalence `exists_mem_forall_execInterval_iff_lt`: for `[0, 2)` and the
zero-duration interval `[1, 1) = ∅`, the intervals are disjoint and have no common point even
though `0 < 1 + 0` and `1 < 0 + 2` (so neither `0 + 2 ≤ 1` nor `1 + 0 ≤ 0` holds). -/
theorem sharpness_zero_procTime_disjoint_and_helly :
    let s : Fin 2 → ℝ := ![0, 1]
    let p : Fin 2 → ℝ := ![2, 0]
    Disjoint (execInterval (s 0) (p 0)) (execInterval (s 1) (p 1)) ∧
    ¬ (s 0 + p 0 ≤ s 1 ∨ s 1 + p 1 ≤ s 0) ∧
    (∀ i : Fin 2, ∀ j : Fin 2, i ≠ j → s i < s j + p j) ∧
    ¬ ∃ t : ℝ, ∀ i : Fin 2, t ∈ execInterval (s i) (p i) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : execInterval ((![0, 1] : Fin 2 → ℝ) 1) ((![2, 0] : Fin 2 → ℝ) 1) = ∅ := by
      simp
    rw [h1]
    exact disjoint_bot_right
  · norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨t, ht⟩
    have h1 := ht 1
    rw [mem_execInterval_iff] at h1
    norm_num at h1
    linarith

end HellyWitnesses

end Scheduling
