module

public import PaperLib.Optimization.Scheduling.IntervalHelly
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

import PaperLib.Optimization.BigM.IntervalOverlap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cumulative Resource Capacity, Parallel-Slot Coloring, and Workload Makespan Bounds

Reusable scheduling infrastructure building on
`PaperLib.Optimization.Scheduling.IntervalHelly` for cumulative resource capacity feasibility
`Scheduling.RespectsCapacity`, forbidden `(c + 1)`-subset separation characterizations,
`c`-parallel-slot interval-graph coloring equivalence, and real cumulative workload lower bounds
on makespan.

## Main declarations

- **Cumulative capacity predicate**: `Scheduling.RespectsCapacity`,
  `Scheduling.respectsCapacity_def`, `Scheduling.respectsCapacity_iff`,
  `Scheduling.RespectsCapacity.mono_capacity`, `Scheduling.RespectsCapacity.mono_subset`,
  `Scheduling.respectsCapacity_empty`, and `Scheduling.respectsCapacity_of_card_le`.
- **Forbidden `(c + 1)`-subset characterizations**:
  `Scheduling.respectsCapacity_of_forall_card_succ`,
  `Scheduling.respectsCapacity_of_forall_card_succ_disjoint`,
  `Scheduling.respectsCapacity_iff_forall_card_succ_disjoint_of_pos`,
  `Scheduling.respectsCapacity_one_iff_disjoint`,
  `Scheduling.respectsCapacity_iff_forall_card_succ`,
  `Scheduling.respectsCapacity_iff_forall_card_succ_disjoint`,
  `Scheduling.respectsCapacity_one_iff`, and `Scheduling.respectsCapacity_zero_iff`.
- **Parallel-slot interval partitioning**: `Scheduling.respectsCapacity_of_slotAssign`,
  `Scheduling.exists_slotAssign_of_respectsCapacity`, and
  `Scheduling.respectsCapacity_iff_exists_slotAssign`.
- **Real cumulative workload makespan bounds**: `Scheduling.sum_procTime_le_capacity_mul_sub`,
  `Scheduling.sum_procTime_le_capacity_mul_makespan`, and `Scheduling.div_capacity_le_makespan`.
- **Concrete witnesses and sharpness counterexamples**: `Scheduling.respectsCapacity_fin3_witness`,
  `Scheduling.sharpness_zero_procTime_capacity`, and `Scheduling.sharpness_zero_capacity_disjoint`.

## References

* Roderich Wallrath, *Transformer-Based Flow Shop Scheduling Using MILP-Generated Training
  Data*, arXiv:2608.29690 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Scheduling

/-! ### Cumulative capacity characterizations and parallel-slot decomposition -/

section CapacityBase

variable {ι R : Type*} [Add R] [LinearOrder R]

/-- A schedule `(s, p)` on a finite operation set `A` respects cumulative resource capacity `c` if
at most `c` operations execute simultaneously at every time `t`. -/
def RespectsCapacity (A : Finset ι) (s p : ι → R) (c : ℕ) : Prop :=
  ∀ t : R, activeLoad A s p t ≤ c

/-- Definitional unfolding of `Scheduling.RespectsCapacity`. -/
lemma respectsCapacity_def (A : Finset ι) (s p : ι → R) (c : ℕ) :
    RespectsCapacity A s p c = (∀ t : R, activeLoad A s p t ≤ c) := rfl

/-- Equivalence characterization of `Scheduling.RespectsCapacity`. -/
@[simp, grind =]
lemma respectsCapacity_iff {A : Finset ι} {s p : ι → R} {c : ℕ} :
    RespectsCapacity A s p c ↔ ∀ t : R, activeLoad A s p t ≤ c := Iff.rfl

/-- Increasing the capacity bound preserves `RespectsCapacity`. -/
theorem RespectsCapacity.mono_capacity {A : Finset ι} {s p : ι → R} {c₁ c₂ : ℕ}
    (h : RespectsCapacity A s p c₁) (hc : c₁ ≤ c₂) : RespectsCapacity A s p c₂ :=
  fun t ↦ (h t).trans hc

/-- Restricting to a subset of operations preserves `RespectsCapacity`. -/
theorem RespectsCapacity.mono_subset {A B : Finset ι} {s p : ι → R} {c : ℕ}
    (h : RespectsCapacity B s p c) (hAB : A ⊆ B) : RespectsCapacity A s p c :=
  fun t ↦ (activeLoad_mono_subset hAB s p t).trans (h t)

/-- The empty operation set respects every capacity `c`. -/
theorem respectsCapacity_empty (s p : ι → R) (c : ℕ) :
    RespectsCapacity (∅ : Finset ι) s p c :=
  fun _ ↦ by simp

/-- Any set of at most `c` operations trivially respects capacity `c`. -/
theorem respectsCapacity_of_card_le {A : Finset ι} (s p : ι → R) {c : ℕ} (hA : A.card ≤ c) :
    RespectsCapacity A s p c :=
  fun t ↦ (activeLoad_le_card A s p t).trans hA

/-- Sufficient `(c + 1)`-subset separation condition for capacity `c` (requiring no positivity
assumption on processing times): if every `(c + 1)`-element subset `Q ⊆ A` contains two distinct
operations with `s i + p i ≤ s j`, then `(s, p)` respects capacity `c`. -/
theorem respectsCapacity_of_forall_card_succ {A : Finset ι} {s p : ι → R} {c : ℕ}
    (h : ∀ Q ⊆ A, Q.card = c + 1 → ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ s i + p i ≤ s j) :
    RespectsCapacity A s p c := by
  intro t
  by_contra hlt
  have hle : c + 1 ≤ (activeSet A s p t).card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨i, hi, j, hj, _, hij⟩ := h Q (hQsub.trans (activeSet_subset A s p t)) hQcard
  have hi' := (mem_activeSet_iff.mp (hQsub hi)).2
  have hj' := (mem_activeSet_iff.mp (hQsub hj)).2
  exact lt_irrefl _ (hi'.2.trans_le (hij.trans hj'.1))

/-- Sufficient `(c + 1)`-subset disjointness condition for capacity `c`: if every `(c + 1)`-element
subset `Q ⊆ A` contains a disjoint pair of distinct execution intervals, then `(s, p)` respects
capacity `c`. -/
theorem respectsCapacity_of_forall_card_succ_disjoint {A : Finset ι} {s p : ι → R} {c : ℕ}
    (h : ∀ Q ⊆ A, Q.card = c + 1 →
      ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j))) :
    RespectsCapacity A s p c := by
  intro t
  by_contra hlt
  have hle : c + 1 ≤ (activeSet A s p t).card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨i, hi, j, hj, _, hdisj⟩ := h Q (hQsub.trans (activeSet_subset A s p t)) hQcard
  exact Set.disjoint_left.mp hdisj
    (mem_activeSet_iff_execInterval.mp (hQsub hi)).2
    (mem_activeSet_iff_execInterval.mp (hQsub hj)).2

/-- For every positive capacity `c > 0`, `(s, p)` respects capacity `c` if and only if every
`(c + 1)`-element subset of `A` contains two distinct operations with disjoint execution intervals
(without assuming positivity of processing times). -/
theorem respectsCapacity_iff_forall_card_succ_disjoint_of_pos {A : Finset ι} {s p : ι → R}
    {c : ℕ} (hc : 0 < c) :
    RespectsCapacity A s p c ↔
      ∀ Q ⊆ A, Q.card = c + 1 →
        ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧
          Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) := by
  refine ⟨fun hcap Q hQA hQcard ↦ ?_, respectsCapacity_of_forall_card_succ_disjoint⟩
  by_contra hno
  push Not at hno
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hpair : ∀ i ∈ Q, ∀ j ∈ Q,
      ¬ Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
      obtain ⟨k, hk, hki⟩ : ∃ k ∈ Q, k ≠ i := by
        by_cases hxi : x = i
        · exact ⟨y, hy, hxi ▸ hxy.symm⟩
        · exact ⟨x, hx, hxi⟩
      obtain ⟨t, ht, _⟩ := Set.not_disjoint_iff.mp (hno i hi k hk hki.symm)
      exact Set.not_disjoint_iff.mpr ⟨t, ht, ht⟩
    · exact hno i hi j hj hij
  obtain ⟨t, ht⟩ := (exists_mem_forall_execInterval_iff_pairwise hQne s p).mpr hpair
  have hsub : Q ⊆ activeSet A s p t :=
    fun i hi ↦ mem_activeSet_iff_execInterval.mpr ⟨hQA hi, ht i hi⟩
  have hcard_le : Q.card ≤ c := (Finset.card_le_card hsub).trans (hcap t)
  omega

/-- Unit-capacity disjointness characterization (without assuming positivity of processing times):
`(s, p)` respects capacity `1` if and only if distinct operations in `A` have pairwise disjoint
execution intervals. -/
theorem respectsCapacity_one_iff_disjoint {A : Finset ι} {s p : ι → R} :
    RespectsCapacity A s p 1 ↔
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) := by
  constructor
  · intro hcap i hi j hj hij
    refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
    have hi_act : i ∈ activeSet A s p t := mem_activeSet_iff_execInterval.mpr ⟨hi, hti⟩
    have hj_act : j ∈ activeSet A s p t := mem_activeSet_iff_execInterval.mpr ⟨hj, htj⟩
    exact hij (Finset.card_le_one.mp (hcap t) i hi_act j hj_act)
  · intro hdisj t
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    by_contra hij
    obtain ⟨hiA, hti⟩ := mem_activeSet_iff_execInterval.mp hi
    obtain ⟨hjA, htj⟩ := mem_activeSet_iff_execInterval.mp hj
    exact Set.disjoint_left.mp (hdisj i hiA j hjA hij) hti htj

/-- Parallel-slot sufficiency: if `slot : ι → Fin c` assigns every operation in `A` to one of `c`
parallel machine slots so that distinct operations sharing a slot have disjoint execution
intervals, then `(s, p)` respects cumulative capacity `c`. -/
theorem respectsCapacity_of_slotAssign {A : Finset ι} {s p : ι → R} {c : ℕ}
    (slot : ι → Fin c)
    (hslot : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → slot i = slot j →
      Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j))) :
    RespectsCapacity A s p c := by
  intro t
  have hinj : Set.InjOn slot (activeSet A s p t : Set ι) := by
    intro i hi j hj hEq
    by_contra hij
    obtain ⟨hiA, hti⟩ := mem_activeSet_iff_execInterval.mp hi
    obtain ⟨hjA, htj⟩ := mem_activeSet_iff_execInterval.mp hj
    exact Set.disjoint_left.mp (hslot i hiA j hjA hij hEq) hti htj
  simpa [activeLoad_def] using
    Finset.card_le_card_of_injOn slot (fun _ _ ↦ Finset.mem_univ _) hinj

/-- Parallel-slot decomposition (1D interval-graph coloring): if `0 < c` and `(s, p)` respects
cumulative capacity `c` on `A`, then there exists a parallel-slot assignment `slot : ι → Fin c`
such that distinct operations in `A` assigned to the same slot have disjoint execution intervals.
-/
theorem exists_slotAssign_of_respectsCapacity {A : Finset ι} {s p : ι → R} {c : ℕ}
    (hc : 0 < c) (hcap : RespectsCapacity A s p c) :
    ∃ slot : ι → Fin c, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → slot i = slot j →
      Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) := by
  classical
  induction hcard : A.card generalizing A with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hA
    exact ⟨fun _ ↦ ⟨0, hc⟩, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | succ n ih =>
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup' hAne s
    have hA'card : (A.erase i₀).card = n := by
      have h_er := Finset.card_erase_add_one hi₀
      omega
    obtain ⟨slot', hslot'⟩ :=
      ih (hcap.mono_subset (Finset.erase_subset i₀ A)) hA'card
    let B : Finset ι := (A.erase i₀).filter
      (fun j ↦ ¬ Disjoint (execInterval (s j) (p j)) (execInterval (s i₀) (p i₀)))
    have hB_lt : B.card < c := by
      by_cases hne : (execInterval (s i₀) (p i₀)).Nonempty
      · have hi₀_mem : s i₀ ∈ execInterval (s i₀) (p i₀) := by
          obtain ⟨t, ht⟩ := hne
          exact ⟨le_rfl, ht.1.trans_lt ht.2⟩
        have hsub : insert i₀ B ⊆ activeSet A s p (s i₀) := by
          intro j hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hjB
          · exact mem_activeSet_iff_execInterval.mpr ⟨hi₀, hi₀_mem⟩
          · rw [Finset.mem_filter, Finset.mem_erase] at hjB
            refine mem_activeSet_iff_execInterval.mpr ⟨hjB.1.2, ?_, ?_⟩
            · rw [← hsup]; exact Finset.le_sup' s hjB.1.2
            · exact (lt_add_of_not_disjoint_execInterval hjB.2).2
        have hi₀_notB : i₀ ∉ B := fun hm ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
        have hle := (Finset.card_le_card hsub).trans (hcap (s i₀))
        rw [Finset.card_insert_of_notMem hi₀_notB] at hle
        omega
      · have hB_empty : B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rw [Finset.mem_filter] at hj
          exact hj.2 (by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact disjoint_bot_right)
        rw [hB_empty, Finset.card_empty]
        exact hc
    have himg_lt : (B.image slot').card < (Finset.univ : Finset (Fin c)).card := by
      simpa using Finset.card_image_le.trans_lt hB_lt
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
    refine ⟨Function.update slot' i₀ k, fun i hi j hj hij hEq ↦ ?_⟩
    by_cases hi0 : i = i₀
    · subst hi0
      have hj0 : j ≠ i := hij.symm
      rw [Function.update_self, Function.update_of_ne hj0] at hEq
      have hj_notB : j ∉ B := fun hjB ↦ hk (Finset.mem_image.mpr ⟨j, hjB, hEq.symm⟩)
      have hj_er : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hj0, hj⟩
      have hdisj : Disjoint (execInterval (s j) (p j)) (execInterval (s i) (p i)) := by
        by_contra hnd
        exact hj_notB (Finset.mem_filter.mpr ⟨hj_er, hnd⟩)
      exact hdisj.symm
    · by_cases hj0 : j = i₀
      · subst hj0
        rw [Function.update_of_ne hi0, Function.update_self] at hEq
        have hi_notB : i ∉ B := fun hiB ↦ hk (Finset.mem_image.mpr ⟨i, hiB, hEq⟩)
        have hi_er : i ∈ A.erase j := Finset.mem_erase.mpr ⟨hi0, hi⟩
        by_contra hnd
        exact hi_notB (Finset.mem_filter.mpr ⟨hi_er, hnd⟩)
      · rw [Function.update_of_ne hi0, Function.update_of_ne hj0] at hEq
        exact hslot' i (Finset.mem_erase.mpr ⟨hi0, hi⟩)
          j (Finset.mem_erase.mpr ⟨hj0, hj⟩) hij hEq

/-- Equivalence between cumulative capacity `c` and `c`-parallel-slot decomposition for any
positive capacity `c > 0`. -/
theorem respectsCapacity_iff_exists_slotAssign {A : Finset ι} {s p : ι → R} {c : ℕ} (hc : 0 < c) :
    RespectsCapacity A s p c ↔
      ∃ slot : ι → Fin c, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → slot i = slot j →
        Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) :=
  ⟨exists_slotAssign_of_respectsCapacity hc,
   fun ⟨slot, hslot⟩ ↦ respectsCapacity_of_slotAssign slot hslot⟩

end CapacityBase

section CapacityCancel

variable {ι R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- Helly `(c + 1)`-subset separation characterization of cumulative capacity `c`: when every
operation in `A` has strictly positive processing time, `(s, p)` respects capacity `c` if and only
if every `(c + 1)`-element subset `Q ⊆ A` contains distinct operations `i ≠ j` with
`s i + p i ≤ s j`. -/
theorem respectsCapacity_iff_forall_card_succ {A : Finset ι} {s p : ι → R} {c : ℕ}
    (hp : ∀ i ∈ A, 0 < p i) :
    RespectsCapacity A s p c ↔
      ∀ Q ⊆ A, Q.card = c + 1 → ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ s i + p i ≤ s j := by
  refine ⟨fun hcap Q hQA hQcard ↦ ?_, respectsCapacity_of_forall_card_succ⟩
  by_contra hno
  push Not at hno
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := (exists_mem_forall_execInterval_iff_lt hQne (fun i hi ↦ hp i (hQA hi))).mpr
    (fun i hi j hj hij ↦ hno j hj i hi hij.symm)
  have hsub : Q ⊆ activeSet A s p t :=
    fun i hi ↦ mem_activeSet_iff_execInterval.mpr ⟨hQA hi, ht i hi⟩
  have hcard_le : Q.card ≤ c := (Finset.card_le_card hsub).trans (hcap t)
  omega

/-- Symmetric disjointness `(c + 1)`-subset characterization of cumulative capacity `c` for
positive-duration operations (valid for all `c : ℕ`, including `c = 0`). -/
theorem respectsCapacity_iff_forall_card_succ_disjoint {A : Finset ι} {s p : ι → R} {c : ℕ}
    (hp : ∀ i ∈ A, 0 < p i) :
    RespectsCapacity A s p c ↔
      ∀ Q ⊆ A, Q.card = c + 1 →
        ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧
          Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) := by
  rw [respectsCapacity_iff_forall_card_succ hp]
  refine forall_congr' fun Q ↦ imp_congr_right fun hQA ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨i, hi, j, hj, hij, hle⟩
    exact ⟨i, hi, j, hj, hij, disjoint_execInterval_of_le hle⟩
  · rintro ⟨i, hi, j, hj, hij, hdisj⟩
    rcases (disjoint_execInterval_iff (hp i (hQA hi)) (hp j (hQA hj))).mp hdisj with hle | hle
    · exact ⟨i, hi, j, hj, hij, hle⟩
    · exact ⟨j, hj, i, hi, hij.symm, hle⟩

/-- Unit-capacity endpoint-separation characterization for positive-duration operations: `(s, p)`
respects capacity `1` if and only if for all distinct `i, j ∈ A`, either `s i + p i ≤ s j` or
`s j + p j ≤ s i`. -/
theorem respectsCapacity_one_iff {A : Finset ι} {s p : ι → R} (hp : ∀ i ∈ A, 0 < p i) :
    RespectsCapacity A s p 1 ↔
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s i + p i ≤ s j ∨ s j + p j ≤ s i := by
  rw [respectsCapacity_one_iff_disjoint]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦
    forall_congr' fun j ↦ imp_congr_right fun hj ↦ imp_congr_right fun _ ↦ ?_
  exact disjoint_execInterval_iff (hp i hi) (hp j hj)

/-- Zero-capacity characterization for positive-duration operations: `(s, p)` respects capacity `0`
if and only if `A` is empty. -/
theorem respectsCapacity_zero_iff {A : Finset ι} {s p : ι → R} (hp : ∀ i ∈ A, 0 < p i) :
    RespectsCapacity A s p 0 ↔ A = ∅ := by
  refine ⟨fun hcap ↦ Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_,
    fun hA ↦ hA ▸ respectsCapacity_empty s p 0⟩
  have h1 : 1 ≤ activeLoad A s p (s i) :=
    Finset.card_pos.mpr
      ⟨i, mem_activeSet_iff_execInterval.mpr ⟨hi, start_mem_execInterval_of_pos (hp i hi)⟩⟩
  have h0 := hcap (s i)
  omega

end CapacityCancel

/-! ### Real cumulative workload and makespan bounds -/

section RealWorkloadBound

variable {ι : Type*}

/-- Real cumulative workload bound over a general time window `[a, b]`: if every operation in `A`
has nonnegative processing time and executes inside `[a, b]` while respecting cumulative capacity
`c`, then `∑ i ∈ A, p i ≤ c * (b - a)`. -/
theorem sum_procTime_le_capacity_mul_sub {A : Finset ι} {s p : ι → ℝ} {c : ℕ} {a b : ℝ}
    (hab : a ≤ b) (ha : ∀ i ∈ A, a ≤ s i) (hp : ∀ i ∈ A, 0 ≤ p i)
    (hb : ∀ i ∈ A, s i + p i ≤ b) (hcap : RespectsCapacity A s p c) :
    ∑ i ∈ A, p i ≤ (c : ℝ) * (b - a) := by
  classical
  let E : Finset ℝ := ({a, b} : Finset ℝ) ∪ A.image s ∪ A.image (fun i ↦ s i + p i)
  have haE : a ∈ E := by simp [E]
  have hbE : b ∈ E := by simp [E]
  have hE_bounds : ∀ x ∈ E, a ≤ x ∧ x ≤ b := by
    intro x hx
    simp only [E, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hx
    rcases hx with ((rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact ⟨ha i hi, by linarith [hp i hi, hb i hi]⟩
    · exact ⟨by linarith [ha i hi, hp i hi], hb i hi⟩
  have hE_pos : 0 < E.card := Finset.card_pos.mpr ⟨a, haE⟩
  let F : ℕ := E.card - 1
  have hF : E.card = F + 1 := (Nat.sub_add_cancel hE_pos).symm
  let e : Fin (F + 1) ↪o ℝ := E.orderEmbOfFin hF
  let B : Fin (F + 1) → ℝ := fun k ↦ e k
  have hB_strict : StrictMono B := e.strictMono
  have hB_mono : Monotone B := hB_strict.monotone
  have hB_mem : ∀ k : Fin (F + 1), B k ∈ E := fun k ↦ Finset.orderEmbOfFin_mem E hF k
  have hmem_range : ∀ x ∈ E, ∃ k : Fin (F + 1), B k = x := by
    intro x hx
    have hrange : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin E hF]
      exact hx
    exact hrange
  have hB0 : B 0 = a := by
    obtain ⟨k, hk⟩ := hmem_range a haE
    exact le_antisymm (hk ▸ hB_mono (Fin.zero_le k)) (hE_bounds _ (hB_mem 0)).1
  have hBF : B (Fin.last F) = b := by
    obtain ⟨k, hk⟩ := hmem_range b hbE
    exact le_antisymm (hE_bounds _ (hB_mem (Fin.last F))).2 (hk ▸ hB_mono (Fin.le_last k))
  have hno_between : ∀ (f : Fin F) (x : ℝ), x ∈ E → B f.castSucc < x → B f.succ ≤ x := by
    intro f x hx hlt
    obtain ⟨k, rfl⟩ := hmem_range x hx
    have hk : f.castSucc < k := hB_strict.lt_iff_lt.mp hlt
    exact hB_mono (by change f.val + 1 ≤ k.val; exact Nat.succ_le_of_lt hk)
  have hpart_i : ∀ i ∈ A,
      p i = ∑ f : Fin F,
        Optimization.exactOverlapLen (s i) (s i + p i) (B f.castSucc) (B f.succ) := by
    intro i hi
    have hsum := Optimization.sum_exactOverlapLen_partition (a := s i) (b := s i + p i) hB_mono
      (by rw [hB0]; exact ha i hi) (by linarith [hp i hi]) (by rw [hBF]; exact hb i hi)
    linarith
  have hcell_bound : ∀ f : Fin F,
      ∑ i ∈ A, Optimization.exactOverlapLen (s i) (s i + p i) (B f.castSucc) (B f.succ) ≤
        (c : ℝ) * (B f.succ - B f.castSucc) := by
    intro f
    have hcell_le : B f.castSucc ≤ B f.succ := hB_mono (Fin.castSucc_le_succ f)
    have hterm_le : ∀ i ∈ A,
        Optimization.exactOverlapLen (s i) (s i + p i) (B f.castSucc) (B f.succ) ≤
          if i ∈ activeSet A s p (B f.castSucc) then B f.succ - B f.castSucc else 0 := by
      intro i hi
      split_ifs with hact
      · exact Optimization.exactOverlapLen_le_right_sub hcell_le (s i) (s i + p i)
      · rw [mem_activeSet_iff] at hact
        have hnot : ¬ (s i ≤ B f.castSucc ∧ B f.castSucc < s i + p i) :=
          fun h ↦ hact ⟨hi, h⟩
        rw [not_and_or, not_le, not_lt] at hnot
        rcases hnot with hlt | hge
        · have hsE : s i ∈ E :=
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem s hi))
          have hle : B f.succ ≤ s i := hno_between f (s i) hsE hlt
          rw [Optimization.exactOverlapLen_eq_zero_of_le_right hle]
        · rw [Optimization.exactOverlapLen_eq_zero_of_le_left hge]
    calc
      ∑ i ∈ A, Optimization.exactOverlapLen (s i) (s i + p i) (B f.castSucc) (B f.succ)
        ≤ ∑ i ∈ A, (if i ∈ activeSet A s p (B f.castSucc) then B f.succ - B f.castSucc else 0) :=
          Finset.sum_le_sum hterm_le
      _ = ∑ _i ∈ activeSet A s p (B f.castSucc), (B f.succ - B f.castSucc) := by
          rw [← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (activeSet_subset A s p _)]
      _ = (activeLoad A s p (B f.castSucc) : ℝ) * (B f.succ - B f.castSucc) := by
          rw [Finset.sum_const, nsmul_eq_mul, activeLoad_def]
      _ ≤ (c : ℝ) * (B f.succ - B f.castSucc) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap (B f.castSucc)))
            (sub_nonneg.mpr hcell_le)
  have hcell_sum : ∑ f : Fin F, (B f.succ - B f.castSucc) = b - a := by
    have htot := Optimization.sum_exactOverlapLen_partition hB_mono
      (by rw [hB0]) hab (by rw [hBF])
    rw [← htot]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    symm
    exact Optimization.exactOverlapLen_eq_right_sub_of_subset
      (hB_mono (Fin.castSucc_le_succ f))
      (by rw [← hB0]; exact hB_mono (Fin.zero_le f.castSucc))
      (by rw [← hBF]; exact hB_mono (Fin.le_last f.succ))
  calc
    ∑ i ∈ A, p i
      = ∑ i ∈ A, ∑ f : Fin F,
          Optimization.exactOverlapLen (s i) (s i + p i) (B f.castSucc) (B f.succ) :=
        Finset.sum_congr rfl hpart_i
    _ = ∑ f : Fin F, ∑ i ∈ A,
          Optimization.exactOverlapLen (s i) (s i + p i) (B f.castSucc) (B f.succ) :=
        Finset.sum_comm
    _ ≤ ∑ f : Fin F, (c : ℝ) * (B f.succ - B f.castSucc) :=
        Finset.sum_le_sum fun f _ ↦ hcell_bound f
    _ = (c : ℝ) * ∑ f : Fin F, (B f.succ - B f.castSucc) := by
        rw [← Finset.mul_sum]
    _ = (c : ℝ) * (b - a) := by
        rw [hcell_sum]

/-- Real cumulative workload makespan bound: if all operations in `A` start at or after `0`, have
nonnegative processing times, complete by makespan `M ≥ 0`, and respect cumulative capacity `c`,
then `∑ i ∈ A, p i ≤ c * M`. -/
theorem sum_procTime_le_capacity_mul_makespan {A : Finset ι} {s p : ι → ℝ} {c : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hs : ∀ i ∈ A, 0 ≤ s i) (hp : ∀ i ∈ A, 0 ≤ p i)
    (hfin : ∀ i ∈ A, s i + p i ≤ M) (hcap : RespectsCapacity A s p c) :
    ∑ i ∈ A, p i ≤ (c : ℝ) * M := by
  simpa [sub_zero] using sum_procTime_le_capacity_mul_sub hM hs hp hfin hcap

/-- Average-workload makespan lower bound: for positive capacity `c > 0`, any makespan `M ≥ 0`
accommodating nonnegative-start, nonnegative-duration operations in `A` under capacity `c`
satisfies `(∑ i ∈ A, p i) / c ≤ M`. -/
theorem div_capacity_le_makespan {A : Finset ι} {s p : ι → ℝ} {c : ℕ} {M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hs : ∀ i ∈ A, 0 ≤ s i) (hp : ∀ i ∈ A, 0 ≤ p i)
    (hfin : ∀ i ∈ A, s i + p i ≤ M) (hcap : RespectsCapacity A s p c) :
    (∑ i ∈ A, p i) / (c : ℝ) ≤ M := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hc), mul_comm]
  exact sum_procTime_le_capacity_mul_makespan hM hs hp hfin hcap

end RealWorkloadBound

/-! ### Concrete capacity witnesses and zero-duration sharpness counterexamples -/

section CapacityWitnesses

/-- Concrete `Fin 3` capacity-2 witness with tight cumulative workload: operations `[0, 2)`,
`[0, 3)`, and `[2, 3)` respect capacity `2` (via slot assignment `![0, 1, 0]`), fail capacity `1`
(load `2` at `t = 0`), and achieve equality `∑ i, p i = 6 = 2 * 3` in the workload makespan bound.
-/
theorem respectsCapacity_fin3_witness :
    let s : Fin 3 → ℝ := ![0, 0, 2]
    let p : Fin 3 → ℝ := ![2, 3, 1]
    RespectsCapacity (Finset.univ : Finset (Fin 3)) s p 2 ∧
    ¬ RespectsCapacity (Finset.univ : Finset (Fin 3)) s p 1 ∧
    ∑ i : Fin 3, p i = (2 : ℕ) * (3 : ℝ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine respectsCapacity_of_slotAssign (![0, 1, 0] : Fin 3 → Fin 2) fun i _ j _ hij hEq ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp_all only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.reduceFinMk,
        Matrix.cons_val, ne_eq, not_true_eq_false, Fin.reduceEq]
    · exact disjoint_execInterval_of_le (by norm_num)
    · exact (disjoint_execInterval_of_le (by norm_num)).symm
  · intro hcap
    have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆
        activeSet Finset.univ (![0, 0, 2] : Fin 3 → ℝ) ![2, 3, 1] 0 := by
      intro i hi
      rw [mem_activeSet_iff]
      fin_cases i <;> simp at hi ⊢
    have h2 : 2 ≤ activeLoad Finset.univ (![0, 0, 2] : Fin 3 → ℝ) ![2, 3, 1] 0 := by
      simpa [activeLoad_def] using Finset.card_le_card hsub
    have h1 := hcap 0
    omega
  · rw [Fin.sum_univ_three]
    norm_num

/-- Sharpness of `∀ i ∈ A, 0 < p i` in `respectsCapacity_iff_forall_card_succ`: for `s = ![0, 1]`
and `p = ![2, 0]` on `Fin 2`, capacity `1` is respected because `[1, 1) = ∅`, yet the unique
`2`-element subset `Finset.univ` contains no distinct pair `i ≠ j` satisfying `s i + p i ≤ s j`. -/
theorem sharpness_zero_procTime_capacity :
    let s : Fin 2 → ℝ := ![0, 1]
    let p : Fin 2 → ℝ := ![2, 0]
    RespectsCapacity (Finset.univ : Finset (Fin 2)) s p 1 ∧
    ¬ ∀ Q ⊆ (Finset.univ : Finset (Fin 2)), Q.card = 2 →
        ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ s i + p i ≤ s j := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine respectsCapacity_one_iff_disjoint.mpr fun i _ j _ hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    obtain ⟨i, _, j, _, hij, hle⟩ := h Finset.univ (Finset.Subset.refl _) (by simp)
    fin_cases i <;> fin_cases j <;>
      simp_all only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.reduceFinMk,
        Matrix.cons_val, ne_eq, not_true_eq_false] <;>
      norm_num at hle

/-- Sharpness of `0 < p i` (and `0 < c`) in `respectsCapacity_iff_forall_card_succ_disjoint`: at
capacity `c = 0`, the single zero-duration operation `[0, 0) = ∅` on `Fin 1` respects capacity `0`,
yet the `1`-element subset `Finset.univ` contains no distinct pair `i ≠ j`. -/
theorem sharpness_zero_capacity_disjoint :
    let s : Fin 1 → ℝ := ![0]
    let p : Fin 1 → ℝ := ![0]
    RespectsCapacity (Finset.univ : Finset (Fin 1)) s p 0 ∧
    ¬ ∀ Q ⊆ (Finset.univ : Finset (Fin 1)), Q.card = 1 →
        ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧
          Disjoint (execInterval (s i) (p i)) (execInterval (s j) (p j)) := by
  dsimp only
  refine ⟨fun t ↦ ?_, fun h ↦ ?_⟩
  · have hzero : activeLoad (Finset.univ : Finset (Fin 1)) (![0] : Fin 1 → ℝ) ![0] t = 0 := by
      rw [activeLoad_eq_zero_iff]
      intro i _
      fin_cases i
      rcases lt_or_ge t 0 with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (by simpa using hge)
    omega
  · obtain ⟨i, _, j, _, hij, _⟩ := h Finset.univ (Finset.Subset.refl _) (by simp)
    fin_cases i; fin_cases j
    exact hij rfl

end CapacityWitnesses

end Scheduling
