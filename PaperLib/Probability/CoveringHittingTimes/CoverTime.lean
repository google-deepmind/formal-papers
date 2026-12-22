module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.HittingTime
public import TauCeti.Probability.Process.PathLaw.Basic

import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Hitting-Cover Lattice Duality and Pathwise Covering Times

Given a process `u : ι → Ω → β` indexed by a conditionally complete linear order with bottom `ι`,
the subset hitting time `Function.hittingAfter (u · ω) s n` records the earliest time `≥ n` at
which `u` enters `s`. Dualizing over singletons yields the subset covering time
`MeasureTheory.coverAfter u s n ω`, defined as
`(n : WithTop ι) ⊔ sSup ((fun y ↦ Function.hittingAfter (u · ω) {y} n) '' s)`,
and the global state-space covering time `MeasureTheory.coverTime u ω := coverAfter u Set.univ ⊥ ω`.

This module establishes the lattice duality between `hittingAfter` (turning unions into infima) and
`coverAfter` (turning unions into suprema), characterizes finite sublevel events
`{ω | coverAfter u s n ω ≤ t}`, characterizes infinite covering times and unique last-visited state
attainment in discrete time `ι = ℕ`, proves shift-survival and one-step decomposition identities on
coordinate path space `ℕ → β`, proves that `coverAfter` (over finite target sets) and `coverTime`
(over finite state spaces) are stopping times for adapted processes, and exhibits non-vacuity
witnesses on nontrivial state spaces.

## Main declarations

- `MeasureTheory.hittingAfter_iUnion`,
  `MeasureTheory.hittingAfter_sUnion`, `MeasureTheory.hittingAfter_biUnion_eq_sInf_image`,
  `MeasureTheory.hittingAfter_biUnion_finset`, `MeasureTheory.hittingAfter_eq_sInf_image`,
  `MeasureTheory.hittingAfter_singleton_ne_of_ne`: infimum duality of `Function.hittingAfter` over
  arbitrary and finite unions and singletons, and distinctness of finite singleton hitting times.
- `MeasureTheory.coverAfter`, `MeasureTheory.coverTime`: subset covering time after time `n` and
  global covering time from `⊥`, together with empty, singleton, union, `Finset.biUnion`,
  monotonicity, and sample-space composition laws.
- `MeasureTheory.coverAfter_le_coe_iff`, `MeasureTheory.coverTime_le_coe_iff`,
  `MeasureTheory.coverAfter_eq_top_iff`,
  `MeasureTheory.existsUnique_mem_hittingAfter_eq_coverAfter`,
  `MeasureTheory.stoppedValue_coverAfter_mem`: sublevel characterizations, discrete-time finiteness,
  and unique attainment by a last-hit target element.
- `MeasureTheory.hittingAfter_coord_ge_add_iff`, `MeasureTheory.coverAfter_coord_ge_of_ge_add`,
  `MeasureTheory.hittingAfter_coord_zero_eq_one_add_shift`,
  `MeasureTheory.hittingAfter_coord_one_eq_one_add_shift`: coordinate-path shift-survival and
  one-step hitting-time decompositions under `TauCeti.Probability.shift`.
- `MeasureTheory.Adapted.isStoppingTime_coverAfter`,
  `MeasureTheory.Adapted.isStoppingTime_coverTime`,
  `MeasureTheory.measurableSet_coverAfter_coord_ne_top`,
  `MeasureTheory.exists_coord_pos_lt_top_coverAfter`,
  `MeasureTheory.exists_coord_hittingAfter_zero_and_coverAfter_eq_top`: stopping-time measurability
  and nontrivial coordinate-path witnesses.
-/

public section

namespace MeasureTheory

section HittingLatticeDuality

section CCLO

variable {Ω β ι : Type*} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι]

/-- Distinct states cannot share the same finite singleton hitting time along a single sample
path. -/
lemma hittingAfter_singleton_ne_of_ne {u : ι → Ω → β} {y z : β} {n t : ι} {ω : Ω}
    (hyz : y ≠ z) (hy : Function.hittingAfter (u · ω) {y} n = (t : WithTop ι)) :
    Function.hittingAfter (u · ω) {z} n ≠ (t : WithTop ι) := by
  intro hz
  have h1 : u (Function.hittingAfter (u · ω) {y} n).untopA ω ∈ ({y} : Set β) :=
    Function.hittingAfter_mem_of_ne_top (f := (u · ω)) (by simp [hy])
  have h2 : u (Function.hittingAfter (u · ω) {z} n).untopA ω ∈ ({z} : Set β) :=
    Function.hittingAfter_mem_of_ne_top (f := (u · ω)) (by simp [hz])
  have ht1 : (Function.hittingAfter (u · ω) {y} n).untopA = t := by
    rw [hy]
    rfl
  have ht2 : (Function.hittingAfter (u · ω) {z} n).untopA = t := by
    rw [hz]
    rfl
  rw [ht1, Set.mem_singleton_iff] at h1
  rw [ht2, Set.mem_singleton_iff] at h2
  exact hyz (h1.symm.trans h2)

end CCLO

section CCLOBot

section IndexedSort

variable {Ω β ι : Type*} {α : Sort*} [ConditionallyCompleteLinearOrderBot ι] [WellFoundedLT ι]

/-- The hitting time of an indexed union `⋃ a, f a` after time `n` equals the infimum in
`WithTop ι` of the individual hitting times. -/
lemma hittingAfter_iUnion (u : ι → Ω → β) (f : α → Set β) (n : ι) (ω : Ω) :
    Function.hittingAfter (u · ω) (⋃ a, f a) n =
      ⨅ a, Function.hittingAfter (u · ω) (f a) n := by
  refine le_antisymm
    (le_iInf fun a ↦ Function.hittingAfter_set_antitone (u · ω) n (Set.subset_iUnion f a)) ?_
  cases h : Function.hittingAfter (u · ω) (⋃ a, f a) n with
  | top => simp
  | coe t =>
    have hmem : u (Function.hittingAfter (u · ω) (⋃ a, f a) n).untopA ω ∈ ⋃ a, f a :=
      Function.hittingAfter_mem_of_ne_top (f := (u · ω)) (by simp [h])
    have hle : n ≤ t := by
      have h' := Function.start_le_hittingAfter (u · ω) (⋃ a, f a) n
      rw [h] at h'
      exact WithTop.coe_le_coe.mp h'
    have ht : (Function.hittingAfter (u · ω) (⋃ a, f a) n).untopA = t := by
      rw [h]
      rfl
    rw [ht, Set.mem_iUnion] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact (iInf_le (fun i ↦ Function.hittingAfter (u · ω) (f i) n) a).trans
      (Function.hittingAfter_le_of_mem hle ha)

end IndexedSort

section IndexedType

variable {Ω β ι α : Type*} [ConditionallyCompleteLinearOrderBot ι] [WellFoundedLT ι]

/-- The hitting time of a union `⋃₀ S` of a family of sets after time `n` equals the infimum in
`WithTop ι` of the hitting times over `s ∈ S`. -/
lemma hittingAfter_sUnion (u : ι → Ω → β) (S : Set (Set β)) (n : ι) (ω : Ω) :
    Function.hittingAfter (u · ω) (⋃₀ S) n =
      sInf ((fun s ↦ Function.hittingAfter (u · ω) s n) '' S) := by
  rw [Set.sUnion_eq_iUnion, hittingAfter_iUnion, sInf_image']

/-- The hitting time of a bounded union `⋃ a ∈ I, f a` after time `n` equals the infimum in
`WithTop ι` of the hitting times over `a ∈ I`. -/
lemma hittingAfter_biUnion_eq_sInf_image (u : ι → Ω → β) (I : Set α) (f : α → Set β) (n : ι)
    (ω : Ω) :
    Function.hittingAfter (u · ω) (⋃ a ∈ I, f a) n =
      sInf ((fun a ↦ Function.hittingAfter (u · ω) (f a) n) '' I) := by
  rw [← Set.sUnion_image, hittingAfter_sUnion, Set.image_image]

omit [WellFoundedLT ι] in
/-- The hitting time of a finite indexed union `⋃ a ∈ I, f a` after time `n` equals the `Finset.inf`
of the individual hitting times. -/
lemma hittingAfter_biUnion_finset (u : ι → Ω → β) (I : Finset α) (f : α → Set β) (n : ι)
    (ω : Ω) :
    Function.hittingAfter (u · ω) (⋃ a ∈ I, f a) n =
      I.inf fun a ↦ Function.hittingAfter (u · ω) (f a) n := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I _ ih =>
    rw [Finset.set_biUnion_insert, hittingAfter_union_apply, Finset.inf_insert, ih]

/-- The hitting time of a set `s` after time `n` is the infimum in `WithTop ι` of the singleton
hitting times over all `y ∈ s`. -/
lemma hittingAfter_eq_sInf_image (u : ι → Ω → β) (s : Set β) (n : ι) (ω : Ω) :
    Function.hittingAfter (u · ω) s n =
      sInf ((fun y ↦ Function.hittingAfter (u · ω) {y} n) '' s) := by
  simpa only [Set.biUnion_of_singleton] using
    hittingAfter_biUnion_eq_sInf_image u s (fun y ↦ {y}) n ω

end IndexedType

end CCLOBot

end HittingLatticeDuality

section CoverDefs

variable {Ω β ι α : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-- Subset covering time: given a process `u : ι → Ω → β`, a target subset `s : Set β`, and a
starting time `n : ι`, `coverAfter u s n ω` is the earliest time `≥ n` by which `u · ω` has visited
every element of `s` at least once on `[n, ·]` (taking value `n` when `s = ∅` and `⊤` if some
element of `s` is never visited from `n` onward or no finite upper bound exists). -/
noncomputable def coverAfter (u : ι → Ω → β) (s : Set β) (n : ι) (ω : Ω) : WithTop ι :=
  (n : WithTop ι) ⊔ sSup ((fun y ↦ Function.hittingAfter (u · ω) {y} n) '' s)

/-- Global state-space covering time: `coverTime u ω` is the covering time of `Set.univ` starting
from `⊥`. -/
noncomputable def coverTime (u : ι → Ω → β) (ω : Ω) : WithTop ι :=
  coverAfter u Set.univ ⊥ ω

/-- Definitional expansion of `coverAfter`. -/
lemma coverAfter_def (u : ι → Ω → β) (s : Set β) (n : ι) (ω : Ω) :
    coverAfter u s n ω =
      (n : WithTop ι) ⊔ sSup ((fun y ↦ Function.hittingAfter (u · ω) {y} n) '' s) := by
  rfl

/-- Definitional expansion of `coverTime` as `coverAfter u Set.univ ⊥`. -/
lemma coverTime_def (u : ι → Ω → β) (ω : Ω) :
    coverTime u ω = coverAfter u Set.univ ⊥ ω := by
  rfl

/-- Covering the empty set after time `n` occurs immediately at time `n` (pointwise form). -/
@[simp, grind =]
lemma coverAfter_empty_apply (u : ι → Ω → β) (n : ι) (ω : Ω) :
    coverAfter u ∅ n ω = (n : WithTop ι) := by
  simp [coverAfter_def]

/-- Covering the empty set after time `n` is the constant function `n`. -/
lemma coverAfter_empty (u : ι → Ω → β) (n : ι) :
    coverAfter u ∅ n = fun _ ↦ (n : WithTop ι) := by
  ext ω
  exact coverAfter_empty_apply u n ω

/-- Covering a singleton `{y}` after time `n` coincides with `Function.hittingAfter` (pointwise
form). -/
@[simp, grind =]
lemma coverAfter_singleton_apply (u : ι → Ω → β) (y : β) (n : ι) (ω : Ω) :
    coverAfter u {y} n ω = Function.hittingAfter (u · ω) {y} n := by
  simp [coverAfter_def, Function.start_le_hittingAfter]

/-- Covering a singleton `{y}` after time `n` coincides with `Function.hittingAfter`. -/
lemma coverAfter_singleton (u : ι → Ω → β) (y : β) (n : ι) :
    coverAfter u {y} n = fun ω ↦ Function.hittingAfter (u · ω) {y} n := by
  ext ω
  exact coverAfter_singleton_apply u y n ω

/-- For a nonempty target set `s`, the `(n : WithTop ι)` floor in `coverAfter` is absorbed by the
supremum of singleton hitting times. -/
lemma coverAfter_eq_sSup_image_of_nonempty {u : ι → Ω → β} {s : Set β} (hs : s.Nonempty)
    (n : ι) (ω : Ω) :
    coverAfter u s n ω = sSup ((fun y ↦ Function.hittingAfter (u · ω) {y} n) '' s) := by
  obtain ⟨y, hy⟩ := hs
  rw [coverAfter_def, sup_eq_right]
  exact (Function.start_le_hittingAfter (u · ω) {y} n).trans
    (le_sSup (Set.mem_image_of_mem (fun z ↦ Function.hittingAfter (u · ω) {z} n) hy))

/-- Starting from `⊥`, `coverAfter u s ⊥ ω` equals the supremum of singleton hitting times from `⊥`
for every subset `s` (including `s = ∅`). -/
lemma coverAfter_bot_eq_sSup_image (u : ι → Ω → β) (s : Set β) (ω : Ω) :
    coverAfter u s ⊥ ω = sSup ((fun y ↦ Function.hittingAfter (u · ω) {y} ⊥) '' s) := by
  simp [coverAfter_def, WithTop.coe_bot]

/-- The global covering time `coverTime u ω` is the supremum of singleton hitting times from `⊥`
over all states `y : β`. -/
lemma coverTime_eq_sSup_range (u : ι → Ω → β) (ω : Ω) :
    coverTime u ω = sSup (Set.range fun y ↦ Function.hittingAfter (u · ω) {y} ⊥) := by
  rw [coverTime_def, coverAfter_bot_eq_sSup_image, Set.image_univ]

/-- The subset covering time after `n` is bounded below by `n`. -/
lemma le_coverAfter (u : ι → Ω → β) (s : Set β) (n : ι) (ω : Ω) :
    (n : WithTop ι) ≤ coverAfter u s n ω :=
  le_sup_left

/-- For every element `y ∈ s`, the singleton hitting time of `y` after `n` is bounded above by the
subset covering time `coverAfter u s n ω`. -/
lemma hittingAfter_singleton_le_coverAfter {u : ι → Ω → β} {s : Set β} {y : β}
    (hy : y ∈ s) (n : ι) (ω : Ω) :
    Function.hittingAfter (u · ω) {y} n ≤ coverAfter u s n ω :=
  le_sup_of_le_right
    (le_sSup (Set.mem_image_of_mem (fun z ↦ Function.hittingAfter (u · ω) {z} n) hy))

/-- The covering time of a binary union `s ∪ s'` after time `n` is the supremum of the covering
times of `s` and `s'`. -/
@[simp]
lemma coverAfter_union (u : ι → Ω → β) (s s' : Set β) (n : ι) (ω : Ω) :
    coverAfter u (s ∪ s') n ω = coverAfter u s n ω ⊔ coverAfter u s' n ω := by
  simp only [coverAfter_def, Set.image_union, sSup_union]
  ac_rfl

/-- Adjoining an element `y` to `s` takes the supremum with the singleton hitting time of `{y}`. -/
@[simp]
lemma coverAfter_insert (u : ι → Ω → β) (y : β) (s : Set β) (n : ι) (ω : Ω) :
    coverAfter u (insert y s) n ω =
      Function.hittingAfter (u · ω) {y} n ⊔ coverAfter u s n ω := by
  rw [← Set.singleton_union, coverAfter_union, coverAfter_singleton_apply]

/-- The covering time of a finite indexed union `⋃ a ∈ I, f a` after time `n` is `(n : WithTop ι)`
joined with the `Finset.sup` of the individual covering times. -/
lemma coverAfter_biUnion_finset (u : ι → Ω → β) (I : Finset α) (f : α → Set β) (n : ι) (ω : Ω) :
    coverAfter u (⋃ a ∈ I, f a) n ω = (n : WithTop ι) ⊔ I.sup fun a ↦ coverAfter u (f a) n ω := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I _ ih =>
    rw [Finset.set_biUnion_insert, coverAfter_union, Finset.sup_insert, ih]
    refine le_antisymm ?_ ?_
    · exact sup_le (le_sup_of_le_right le_sup_left)
        (sup_le le_sup_left (le_sup_of_le_right le_sup_right))
    · exact sup_le ((le_coverAfter u (f a) n ω).trans le_sup_left)
        (sup_le le_sup_left (le_sup_of_le_right le_sup_right))

/-- Pointwise monotonicity of `coverAfter` in the target subset. -/
lemma coverAfter_apply_mono (u : ι → Ω → β) (n : ι) (ω : Ω) :
    Monotone (coverAfter u · n ω) := by
  intro s s' hss'
  simp only [coverAfter_def]
  exact sup_le_sup_left (sSup_le_sSup (Set.image_mono hss')) _

/-- Monotonicity of `coverAfter` in the target subset. -/
lemma coverAfter_mono (u : ι → Ω → β) (n : ι) :
    Monotone (coverAfter u · n) :=
  fun _ _ hss' ω ↦ coverAfter_apply_mono u n ω hss'

/-- Pointwise monotonicity of `coverAfter` in the starting time. -/
lemma coverAfter_apply_mono_right (u : ι → Ω → β) (s : Set β) (ω : Ω) :
    Monotone (coverAfter u s · ω) := by
  intro n m hnm
  simp only [coverAfter_def]
  refine sup_le ((WithTop.coe_le_coe.mpr hnm).trans le_sup_left) ?_
  refine le_sup_of_le_right (sSup_le ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact (Function.hittingAfter_start_monotone (u · ω) {y} hnm).trans
    (le_sSup (Set.mem_image_of_mem (fun z ↦ Function.hittingAfter (u · ω) {z} m) hy))

/-- Monotonicity of `coverAfter` in the starting time. -/
lemma coverAfter_mono_right (u : ι → Ω → β) (s : Set β) :
    Monotone (coverAfter u s) :=
  fun _ _ hnm ω ↦ coverAfter_apply_mono_right u s ω hnm

/-- Reindexing the sample space along `g : Ω' → Ω` composes cleanly with `coverAfter`. -/
@[simp]
lemma coverAfter_comp {Ω' : Type*} (u : ι → Ω → β) (g : Ω' → Ω) (s : Set β) (n : ι) (ω' : Ω') :
    coverAfter (fun i x ↦ u i (g x)) s n ω' = coverAfter u s n (g ω') := by
  rfl

/-- Reindexing the sample space along `g : Ω' → Ω` composes cleanly with `coverTime`. -/
@[simp]
lemma coverTime_comp {Ω' : Type*} (u : ι → Ω → β) (g : Ω' → Ω) (ω' : Ω') :
    coverTime (fun i x ↦ u i (g x)) ω' = coverTime u (g ω') := by
  simp [coverTime_def]

end CoverDefs

section SublevelAndAttainment

section GeneralOrder

variable {Ω β ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [WellFoundedLT ι]

/-- Under `[WellFoundedLT ι]`, the subset covering time `coverAfter u s n ω` is at most a finite
horizon `t` if and only if `n ≤ t` and every state `y ∈ s` is visited at some time `j ∈ [n, t]`. -/
@[simp, grind =]
lemma coverAfter_le_coe_iff {u : ι → Ω → β} {s : Set β} {n t : ι} {ω : Ω} :
    coverAfter u s n ω ≤ (t : WithTop ι) ↔ n ≤ t ∧ ∀ y ∈ s, ∃ j ∈ Set.Icc n t, u j ω = y := by
  rw [coverAfter_def, sup_le_iff, WithTop.coe_le_coe, sSup_le_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Function.hittingAfter_le_iff, Set.mem_singleton_iff]

/-- Set-inclusion form of `coverAfter_le_coe_iff`: `coverAfter u s n ω ≤ t` holds if and only if
`n ≤ t` and `s` is contained in the path image `(fun j ↦ u j ω) '' Set.Icc n t`. -/
lemma coverAfter_le_coe_iff_subset_image {u : ι → Ω → β} {s : Set β} {n t : ι} {ω : Ω} :
    coverAfter u s n ω ≤ (t : WithTop ι) ↔ n ≤ t ∧ s ⊆ (fun j ↦ u j ω) '' Set.Icc n t := by
  rw [coverAfter_le_coe_iff]
  rfl

/-- Starting from `⊥`, `coverAfter u s ⊥ ω ≤ t` holds if and only if every `y ∈ s` is visited at
some time `j ≤ t`. -/
lemma coverAfter_bot_le_coe_iff {u : ι → Ω → β} {s : Set β} {t : ι} {ω : Ω} :
    coverAfter u s ⊥ ω ≤ (t : WithTop ι) ↔ ∀ y ∈ s, ∃ j ≤ t, u j ω = y := by
  simp [coverAfter_le_coe_iff]

/-- The global covering time `coverTime u ω` is at most a finite horizon `t` if and only if every
state `y : β` is visited at some time `j ≤ t`. -/
@[simp, grind =]
lemma coverTime_le_coe_iff {u : ι → Ω → β} {t : ι} {ω : Ω} :
    coverTime u ω ≤ (t : WithTop ι) ↔ ∀ y : β, ∃ j ≤ t, u j ω = y := by
  simp [coverTime_def, coverAfter_le_coe_iff]

end GeneralOrder

section DiscreteNat

variable {Ω β : Type*}

private lemma coverAfter_nat_le_iff {u : ℕ → Ω → β} {s : Set β} {n t : ℕ} {ω : Ω} :
    coverAfter u s n ω ≤ (t : WithTop ℕ) ↔ n ≤ t ∧ ∀ y ∈ s, ∃ j ∈ Set.Icc n t, u j ω = y := by
  simpa only [Nat.cast_withTop] using
    (coverAfter_le_coe_iff (u := u) (s := s) (n := n) (t := t) (ω := ω))

/-- For a discrete-time process `u : ℕ → Ω → β`, `coverAfter u s n ω = ⊤` if and only if `s` is
infinite or some state `y ∈ s` is never visited at any time `j ≥ n`. -/
lemma coverAfter_eq_top_iff {u : ℕ → Ω → β} {s : Set β} {n : ℕ} {ω : Ω} :
    coverAfter u s n ω = ⊤ ↔ s.Infinite ∨ ∃ y ∈ s, ∀ j, n ≤ j → u j ω ≠ y := by
  constructor
  · intro htop
    by_contra! h
    obtain ⟨hfin, hall⟩ := h
    classical
    choose f hf_le hf_eq using hall
    let t : ℕ := n ⊔ hfin.toFinset.sup fun y ↦ if hy : y ∈ s then f y hy else 0
    have hcov : coverAfter u s n ω ≤ (t : WithTop ℕ) := by
      rw [coverAfter_nat_le_iff]
      refine ⟨le_sup_left, fun y hy ↦ ⟨f y hy, ⟨hf_le y hy, ?_⟩, hf_eq y hy⟩⟩
      refine le_sup_of_le_right ?_
      have hmem : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr hy
      refine le_trans ?_ (Finset.le_sup (f := fun z ↦ if hz : z ∈ s then f z hz else 0) hmem)
      simp [hy]
    rw [htop] at hcov
    exact absurd hcov (by simp)
  · rintro (hinf | ⟨y, hy, hmiss⟩)
    · by_contra hne
      cases h : coverAfter u s n ω with
      | top => exact hne h
      | coe t =>
        have hsub : s ⊆ (fun j ↦ u j ω) '' Set.Icc n t := by
          have hle : coverAfter u s n ω ≤ (t : WithTop ℕ) := by
            rw [h, Nat.cast_withTop]
          exact (coverAfter_nat_le_iff.mp hle).2
        exact hinf (((Set.finite_Icc n t).image (fun j ↦ u j ω)).subset hsub)
    · rw [← top_le_iff]
      have htop : Function.hittingAfter (u · ω) {y} n = ⊤ := by
        rw [Function.hittingAfter_eq_top_iff]
        simpa using hmiss
      simpa [htop] using hittingAfter_singleton_le_coverAfter (u := u) hy n ω

/-- On an infinite state space `β`, no discrete-time trajectory `ℕ → β` can cover `β` in finite
time, so `coverTime u ω = ⊤` identically. -/
lemma coverTime_eq_top_of_infinite [Infinite β] (u : ℕ → Ω → β) (ω : Ω) :
    coverTime u ω = ⊤ := by
  rw [coverTime_def]
  exact coverAfter_eq_top_iff.mpr (Or.inl Set.infinite_univ)

/-- When a nonempty subset `s` has finite covering time `coverAfter u s n ω ≠ ⊤` in discrete time,
some element `y ∈ s` attains `Function.hittingAfter (u · ω) {y} n = coverAfter u s n ω`. -/
lemma exists_mem_hittingAfter_eq_coverAfter {u : ℕ → Ω → β} {s : Set β} {n : ℕ} {ω : Ω}
    (hs : s.Nonempty) (hfin : coverAfter u s n ω ≠ ⊤) :
    ∃ y ∈ s, Function.hittingAfter (u · ω) {y} n = coverAfter u s n ω := by
  cases h : coverAfter u s n ω with
  | top => exact absurd h hfin
  | coe t =>
    have hnt : n ≤ t := by
      have hle := le_coverAfter u s n ω
      rw [h] at hle
      exact WithTop.coe_le_coe.mp hle
    rcases eq_or_lt_of_le hnt with rfl | hlt
    · obtain ⟨y, hy⟩ := hs
      refine ⟨y, hy, le_antisymm ?_ (Function.start_le_hittingAfter (u · ω) {y} n)⟩
      simpa [h] using hittingAfter_singleton_le_coverAfter (u := u) hy n ω
    · have hnle : ¬ coverAfter u s n ω ≤ ((t - 1 : ℕ) : WithTop ℕ) := by
        rw [h, Nat.cast_withTop, WithTop.coe_le_coe]
        omega
      rw [coverAfter_nat_le_iff] at hnle
      have hnt1 : n ≤ t - 1 := by omega
      push Not at hnle
      obtain ⟨y, hy, hmiss⟩ := hnle hnt1
      refine ⟨y, hy, le_antisymm ?_ ?_⟩
      · simpa [h] using hittingAfter_singleton_le_coverAfter (u := u) hy n ω
      · by_contra! hlt_hit
        have hle_t1 : Function.hittingAfter (u · ω) {y} n ≤ (WithTop.some (t - 1)) := by
          cases hh : Function.hittingAfter (u · ω) {y} n with
          | top => simp [hh] at hlt_hit
          | coe k =>
            rw [hh, WithTop.coe_lt_coe] at hlt_hit
            rw [WithTop.coe_le_coe]
            omega
        rw [Function.hittingAfter_le_iff] at hle_t1
        obtain ⟨j, hjIcc, hjy⟩ := hle_t1
        exact hmiss j hjIcc (Set.mem_singleton_iff.mp hjy)

/-- When a nonempty subset `s` has finite covering time `coverAfter u s n ω ≠ ⊤` in discrete time,
there is a unique last-visited state `y ∈ s` attaining
`Function.hittingAfter (u · ω) {y} n = coverAfter u s n ω`. -/
lemma existsUnique_mem_hittingAfter_eq_coverAfter {u : ℕ → Ω → β} {s : Set β} {n : ℕ} {ω : Ω}
    (hs : s.Nonempty) (hfin : coverAfter u s n ω ≠ ⊤) :
    ∃! y, y ∈ s ∧ Function.hittingAfter (u · ω) {y} n = coverAfter u s n ω := by
  obtain ⟨y, hy, hyeq⟩ := exists_mem_hittingAfter_eq_coverAfter hs hfin
  refine ⟨y, ⟨hy, hyeq⟩, ?_⟩
  rintro z ⟨_, hzeq⟩
  cases h : coverAfter u s n ω with
  | top => exact absurd h hfin
  | coe t =>
    rw [h] at hyeq hzeq
    by_contra hzy
    exact hittingAfter_singleton_ne_of_ne (Ne.symm hzy) hyeq hzeq

/-- At a finite discrete covering time of a nonempty set `s`, the process lies in `s`. -/
lemma coverAfter_mem_set_of_ne_top {u : ℕ → Ω → β} {s : Set β} {n : ℕ} {ω : Ω}
    (hs : s.Nonempty) (hfin : coverAfter u s n ω ≠ ⊤) :
    u (coverAfter u s n ω).untopA ω ∈ s := by
  obtain ⟨y, hy, hyeq⟩ := exists_mem_hittingAfter_eq_coverAfter hs hfin
  have hmem : u (Function.hittingAfter (u · ω) {y} n).untopA ω ∈ ({y} : Set β) :=
    Function.hittingAfter_mem_of_ne_top (hyeq.trans_ne hfin)
  rw [Set.mem_singleton_iff, hyeq] at hmem
  exact hmem ▸ hy

/-- Stopped-value formulation of `coverAfter_mem_set_of_ne_top`: when `s` is nonempty and
`coverAfter u s n ω ≠ ⊤`, `stoppedValue u (coverAfter u s n) ω ∈ s`. -/
lemma stoppedValue_coverAfter_mem {u : ℕ → Ω → β} {s : Set β} {n : ℕ} {ω : Ω}
    (hs : s.Nonempty) (hfin : coverAfter u s n ω ≠ ⊤) :
    stoppedValue u (coverAfter u s n) ω ∈ s :=
  coverAfter_mem_set_of_ne_top hs hfin

end DiscreteNat

section ShiftIdentities

variable {β : Type*}

/-- Coordinate hitting-time survival identity: the first visit to `A` on `ℕ → β` occurs at time
`≥ m + k` if and only if it occurs at time `≥ m` and the `m`-shifted path hits `A` at time `≥ k`. -/
lemma hittingAfter_coord_ge_add_iff (A : Set β) (m k : ℕ) (ω : ℕ → β) :
    ((m + k : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω A 0 ↔
      (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0 ∧
        (k : WithTop ℕ) ≤ Function.hittingAfter ((TauCeti.Probability.shift β)^[m] ω) A 0 := by
  have hlt_iff : ∀ (r : ℕ) (w : ℕ → β),
      ((r : ℕ) : WithTop ℕ) ≤ Function.hittingAfter w A 0 ↔ ∀ j < r, w j ∉ A := by
    intro r w
    rw [← not_lt]
    simpa only [Nat.cast_withTop, Set.mem_Ico, Nat.zero_le, true_and, not_exists, not_and] using
      (Function.hittingAfter_lt_iff (f := w) (A := A) (t₀ := 0) (t := r)).not
  rw [hlt_iff, hlt_iff, hlt_iff]
  constructor
  · intro h
    refine ⟨fun j hjm ↦ h j (by omega), fun j hjk ↦ ?_⟩
    rw [TauCeti.Probability.shift_iterate_apply]
    exact h (j + m) (by omega)
  · rintro ⟨hm, hk⟩ j hjmk
    rcases lt_or_ge j m with hjm | hmj
    · exact hm j hjm
    · have hspec := hk (j - m) (by omega)
      rw [TauCeti.Probability.shift_iterate_apply, Nat.sub_add_cancel hmj] at hspec
      exact hspec

/-- Coordinate covering-time submultiplicative shift survival: if `coverAfter` of `A` from `0` is at
least `m + k`, then it is at least `m` and `coverAfter` along the `m`-shifted path is at least
`k`. -/
lemma coverAfter_coord_ge_of_ge_add {A : Set β} {m k : ℕ} {ω : ℕ → β}
    (h : ((m + k : ℕ) : WithTop ℕ) ≤ coverAfter (fun i (w : ℕ → β) ↦ w i) A 0 ω) :
    (m : WithTop ℕ) ≤ coverAfter (fun i (w : ℕ → β) ↦ w i) A 0 ω ∧
      (k : WithTop ℕ) ≤
        coverAfter (fun i (w : ℕ → β) ↦ w i) A 0 ((TauCeti.Probability.shift β)^[m] ω) := by
  have hmk : (m : WithTop ℕ) ≤ ((m + k : ℕ) : WithTop ℕ) := by
    exact_mod_cast Nat.le_add_right m k
  refine ⟨hmk.trans h, ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · exact le_coverAfter _ A 0 _
  · by_contra! hlt
    have hle : coverAfter (fun i (w : ℕ → β) ↦ w i) A 0
        ((TauCeti.Probability.shift β)^[m] ω) ≤ ((k - 1 : ℕ) : WithTop ℕ) := by
      cases hc : coverAfter (fun i (w : ℕ → β) ↦ w i) A 0
          ((TauCeti.Probability.shift β)^[m] ω) with
      | top => simp [hc] at hlt
      | coe t =>
        rw [hc, Nat.cast_withTop, WithTop.coe_lt_coe] at hlt
        rw [Nat.cast_withTop, WithTop.coe_le_coe]
        omega
    rw [coverAfter_nat_le_iff] at hle
    have hcov : coverAfter (fun i (w : ℕ → β) ↦ w i) A 0 ω ≤ ((m + k - 1 : ℕ) : WithTop ℕ) := by
      rw [coverAfter_nat_le_iff]
      refine ⟨Nat.zero_le _, fun y hy ↦ ?_⟩
      obtain ⟨j, ⟨_, hjk1⟩, hjy⟩ := hle.2 y hy
      rw [TauCeti.Probability.shift_iterate_apply] at hjy
      exact ⟨j + m, ⟨Nat.zero_le _, by omega⟩, hjy⟩
    have hcontra : m + k ≤ m + k - 1 := Nat.cast_le (α := WithTop ℕ).mp (h.trans hcov)
    omega

/-- Positive-time coordinate hitting decomposition in `ℝ≥0∞`: hitting `A` at time `≥ 1` along `ω`
equals `1` plus the hitting time of `A` from `0` along `shift β ω`. -/
lemma hittingAfter_coord_one_eq_one_add_shift (A : Set β) (ω : ℕ → β) :
    ENat.toENNReal (Function.hittingAfter ω A 1) =
      1 + ENat.toENNReal (Function.hittingAfter (TauCeti.Probability.shift β ω) A 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, TauCeti.Probability.hittingAfter_coord_succ, add_comm _ 1]
  cases h : Function.hittingAfter (TauCeti.Probability.shift β ω) A 0 with
  | top =>
    change ENat.toENNReal (⊤ : ℕ∞) = 1 + ENat.toENNReal (⊤ : ℕ∞)
    simp
  | coe t =>
    change ENat.toENNReal ((1 + t : ℕ) : ℕ∞) = 1 + ENat.toENNReal ((t : ℕ) : ℕ∞)
    simp [Nat.cast_add]

/-- One-step coordinate hitting decomposition from time `0` when `ω 0 ∉ A`: the hitting time of `A`
equals `1` plus the hitting time of `A` along `shift β ω` in `ℝ≥0∞`. -/
lemma hittingAfter_coord_zero_eq_one_add_shift {A : Set β} {ω : ℕ → β} (h0 : ω 0 ∉ A) :
    ENat.toENNReal (Function.hittingAfter ω A 0) =
      1 + ENat.toENNReal (Function.hittingAfter (TauCeti.Probability.shift β ω) A 0) := by
  have heq : Function.hittingAfter ω A 0 = Function.hittingAfter ω A 1 := by
    refine le_antisymm (Function.hittingAfter_start_monotone ω A (Nat.zero_le 1)) ?_
    cases h : Function.hittingAfter ω A 0 with
    | top => simp
    | coe t =>
      have hm : ω t ∈ A := by
        have hm' := Function.hittingAfter_mem_of_ne_top (f := ω) (A := A) (t₀ := 0) (by simp [h])
        rw [h] at hm'
        exact hm'
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact h0 hm
      exact Function.hittingAfter_le_of_mem (Nat.pos_of_ne_zero ht0) hm
  rw [heq, hittingAfter_coord_one_eq_one_add_shift]

end ShiftIdentities

end SublevelAndAttainment

section StoppingTimeAndWitnesses

section StoppingTime

variable {Ω β ι : Type*} {m : MeasurableSpace Ω}

/-- For an adapted process on a countable well-founded conditionally complete linear order with
bottom, the covering time `coverAfter u s n` of any finite target set `s` with measurable singletons
is a stopping time. -/
theorem Adapted.isStoppingTime_coverAfter [ConditionallyCompleteLinearOrderBot ι]
    [WellFoundedLT ι] [Countable ι] [MeasurableSpace β]
    {f : Filtration ι m} {u : ι → Ω → β} {s : Set β} {n : ι}
    (hu : Adapted f u) (hs : s.Finite) (hsm : ∀ y ∈ s, MeasurableSet ({y} : Set β)) :
    IsStoppingTime f (coverAfter u s n) := by
  intro i
  by_cases hni : n ≤ i
  · have hset : {ω | coverAfter u s n ω ≤ (i : WithTop ι)} =
        ⋂ y ∈ hs.toFinset, {ω | Function.hittingAfter (u · ω) {y} n ≤ (i : WithTop ι)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, coverAfter_le_coe_iff, hni, true_and,
        Set.mem_iInter, Set.Finite.mem_toFinset, Function.hittingAfter_le_iff,
        Set.mem_singleton_iff]
    rw [hset]
    exact MeasurableSet.biInter hs.toFinset.countable_toSet fun y hy ↦
      hu.isStoppingTime_hittingAfter (hsm y (hs.mem_toFinset.mp hy)) i
  · have hset : {ω | coverAfter u s n ω ≤ (i : WithTop ι)} = ∅ := by
      ext ω
      simp [coverAfter_le_coe_iff, hni]
    rw [hset]
    exact @MeasurableSet.empty Ω (f i)

/-- Convenience specialization of `Adapted.isStoppingTime_coverAfter` under
`[MeasurableSingletonClass β]`. -/
theorem Adapted.isStoppingTime_coverAfter_of_finite [ConditionallyCompleteLinearOrderBot ι]
    [WellFoundedLT ι] [Countable ι] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Filtration ι m} {u : ι → Ω → β} {s : Set β} {n : ι}
    (hu : Adapted f u) (hs : s.Finite) :
    IsStoppingTime f (coverAfter u s n) :=
  hu.isStoppingTime_coverAfter hs fun y _ ↦ measurableSet_singleton y

/-- On a finite state space `β` with measurable singletons, the global covering time `coverTime u`
of an adapted process is a stopping time. -/
theorem Adapted.isStoppingTime_coverTime [ConditionallyCompleteLinearOrderBot ι]
    [WellFoundedLT ι] [Countable ι] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Filtration ι m} {u : ι → Ω → β} (hu : Adapted f u) :
    IsStoppingTime f (coverTime u) :=
  hu.isStoppingTime_coverAfter_of_finite Set.finite_univ

/-- On path space `ℕ → β`, the event that a finite target set `A` is covered in finite time from `m`
onward is measurable in the product σ-algebra. -/
theorem measurableSet_coverAfter_coord_ne_top [MeasurableSpace β] [MeasurableSingletonClass β]
    {A : Set β} (hA : A.Finite) (m : ℕ) :
    MeasurableSet {w : ℕ → β | coverAfter (fun k (w : ℕ → β) ↦ w k) A m w ≠ ⊤} :=
  ((Filtration.adapted_piLE.isStoppingTime_coverAfter_of_finite
    (n := m) hA).measurableSet_eq_top).compl

end StoppingTime

section Witnesses

/-- On any nontrivial state space `β`, there exist a coordinate path `ω : ℕ → β` and a subset
`s : Set β` whose covering time from `0` is strictly positive and strictly finite. -/
theorem exists_coord_pos_lt_top_coverAfter (β : Type*) [Nontrivial β] :
    ∃ (ω : ℕ → β) (s : Set β),
      (0 : WithTop ℕ) < coverAfter (fun n w ↦ w n) s 0 ω ∧
        coverAfter (fun n w ↦ w n) s 0 ω < ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne β
  let ω : ℕ → β := fun n ↦ if n = 0 then a else b
  refine ⟨ω, {a, b}, ?_, ?_⟩
  · by_contra! hle
    have h0 : coverAfter (fun n w ↦ w n) {a, b} 0 ω ≤ ((0 : ℕ) : WithTop ℕ) := hle
    rw [coverAfter_nat_le_iff] at h0
    obtain ⟨j, hjIcc, hjb⟩ := h0.2 b (Or.inr (Set.mem_singleton b))
    have hj0 : j = 0 := by
      simp only [Set.mem_Icc, Nat.le_zero] at hjIcc
      exact hjIcc.2
    subst hj0
    exact hab hjb
  · refine lt_of_le_of_lt (b := ((1 : ℕ) : WithTop ℕ)) ?_ (WithTop.coe_lt_top 1)
    rw [coverAfter_nat_le_iff]
    refine ⟨Nat.zero_le 1, fun y hy ↦ ?_⟩
    rcases hy with rfl | hy
    · exact ⟨0, ⟨le_rfl, Nat.zero_le 1⟩, rfl⟩
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨1, ⟨Nat.zero_le 1, le_rfl⟩, rfl⟩

/-- On any nontrivial state space `β`, hitting a multi-element target set `s` does not imply
covering `s`: there exist `ω : ℕ → β` and `s : Set β` with `Function.hittingAfter = 0` and
`coverAfter = ⊤`. -/
theorem exists_coord_hittingAfter_zero_and_coverAfter_eq_top (β : Type*) [Nontrivial β] :
    ∃ (ω : ℕ → β) (s : Set β),
      Function.hittingAfter ω s 0 = 0 ∧
        coverAfter (fun n w ↦ w n) s 0 ω = ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne β
  refine ⟨fun _ ↦ a, {a, b}, ?_, ?_⟩
  · refine le_antisymm ?_ (Function.start_le_hittingAfter _ _ _)
    exact Function.hittingAfter_le_of_mem le_rfl (Or.inl rfl)
  · rw [coverAfter_eq_top_iff]
    exact Or.inr ⟨b, Or.inr (Set.mem_singleton b), fun _ _ ↦ hab⟩

end Witnesses

end StoppingTimeAndWitnesses

end MeasureTheory
