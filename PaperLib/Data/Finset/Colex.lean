/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Colex

/-!
# Colexicographic Well-Orders and Common-Element Invariance

This module establishes that the colexicographic order `Colex` on finite subsets of a well-ordered
type is a well-order, proves maximum monotonicity, the three-way recursive maximum characterization
of strict colexicographic inequality, initial-segment lifting to finite subsets, and common-element
insertion, removal, and dominance laws in `Colex`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Finset.Colex.instWellFoundedLT`, `Finset.Colex.acc_insert_of_forall_lt`,
  `Finset.Colex.acc_of_forall_le`, `Finset.Colex.acc_of_forall_lt`: well-foundedness
  (`WellFoundedLT`) of `Colex (Finset α)` whenever `α` is well-ordered (`LinearOrder α` and
  `WellFoundedLT α`).
* `Finset.Colex.max'_le_max'_of_toColex_le`, `Finset.Colex.toColex_lt_of_max'_lt`,
  `Finset.Colex.toColex_lt_iff_erase_max'_lt_of_max'_eq`,
  `Finset.Colex.toColex_lt_toColex_iff_cases`, `Finset.Colex.toColex_lt_toColex_iff_of_ne`,
  `Finset.Colex.toColex_erase_max'_lt_singleton`: maximum monotonicity, three-way recursive
  characterization, and erased-maximum singleton bound.
* `Finset.Colex.subset_of_toColex_le_of_isLowerSet`, `Finset.Colex.isLowerSet_setOf_coe_subset`,
  `Finset.Colex.isLowerSet_setOf_coe_subset_iff`, `Finset.Colex.toColex_lt_toColex_of_isLowerSet`,
  `Finset.Colex.toColex_lt_toColex_of_subset_of_not_subset`: lifting lower sets (initial segments)
  from `α` to `Colex (Finset α)`.
* `Finset.Colex.toColex_lt_toColex_of_exists_mem_sdiff_forall_lt`,
  `Finset.Colex.toColex_lt_toColex_iff_exists_mem_sdiff_forall_lt`,
  `Finset.Colex.toColex_insert_lt_toColex_insert_iff_of_notMem`,
  `Finset.Colex.toColex_insert_lt_toColex_insert_of_notMem_sdiff`,
  `Finset.Colex.toColex_insert_lt_toColex_insert_of_mem_inter`,
  `Finset.Colex.toColex_lt_toColex_of_sdiff_singleton_lt`,
  `Finset.Colex.toColex_erase_lt_toColex_erase_iff_of_mem`: symmetric-difference dominance and
  common-element insertion and removal laws in `Colex`.
* `Finset.Colex.not_forall_toColex_insert_lt_toColex_insert`,
  `Finset.Colex.not_forall_toColex_lt_of_sdiff_singleton_lt`,
  `Finset.Colex.exists_toColex_lt_of_nontrivial`: sharpness counterexamples and nontrivial strict
  comparison witness.

## References

* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, Ch. 5 (Intersecting Systems and
  Lexicographic Orderings), ISBN 0521330599.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.
* T. Jech, *Set Theory* (2003), Springer-Verlag, Berlin, Ch. 2, ISBN 978-3-540-44085-7.
* Ol'ga Sipacheva, *Extremally Disconnected Groups of Measurable Cardinality*, arXiv:2104.11822
  (2021) (source licensed under CC BY 4.0).

## Tags

colexicographic order, well-order, initial segment, symmetric difference, finset
-/

public section

section Colex

namespace Finset.Colex

variable {α : Type*} [LinearOrder α] {X Y : Finset α} {z : α}

/-! ### Well-Orders on `Colex (Finset α)` -/

private lemma acc_toColex_empty : Acc (· < ·) (toColex (∅ : Finset α)) :=
  Acc.intro (toColex ∅) fun _ hz ↦ (not_lt_bot hz).elim

/-- If all finite subsets bounded strictly above by `b` are accessible (`Acc`) under `<` in `Colex`,
then inserting `b` into any accessible finite subset bounded strictly above by `b` remains
accessible. -/
lemma acc_insert_of_forall_lt {b : α}
    (h_lt : ∀ v : Finset α, (∀ x ∈ v, x < b) → Acc (· < ·) (toColex v))
    {q : Colex (Finset α)} (hq : Acc (· < ·) q) :
    (∀ x ∈ ofColex q, x < b) → Acc (· < ·) (toColex (insert b (ofColex q))) := by
  induction hq with
  | intro q _ ih =>
    intro hq_lt
    refine Acc.intro _ fun y hy ↦ ?_
    let u := ofColex y
    let w := ofColex q
    rw [← toColex_ofColex y] at hy
    have hw_le : ∀ x ∈ insert b w, x ≤ b := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hxw
      · exact le_rfl
      · exact (hq_lt x hxw).le
    have hu_le : ∀ x ∈ u, x ≤ b := forall_le_mono hy.le hw_le
    by_cases hbu : b ∈ u
    · have hbw : b ∉ w := fun h ↦ lt_irrefl b (hq_lt b h)
      have hsdiff : toColex (u \ {b}) < toColex (insert b w \ {b}) :=
        (toColex_sdiff_lt_toColex_sdiff (singleton_subset_iff.2 hbu)
          (singleton_subset_iff.2 (mem_insert_self b w))).2 hy
      rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert hbw] at hsdiff
      have hu_erase_lt : ∀ x ∈ u.erase b, x < b := forall_lt_mono hsdiff.le hq_lt
      have hacc := ih (toColex (u.erase b)) hsdiff hu_erase_lt
      simpa [u, insert_erase hbu] using hacc
    · exact h_lt u fun x hxu ↦ (hu_le x hxu).lt_of_ne (ne_of_mem_of_not_mem hxu hbu)

/-- If all finite subsets bounded strictly above by `b` are accessible in `Colex`, then all finite
subsets bounded weakly above by `b` are accessible. -/
lemma acc_of_forall_le {b : α}
    (h_lt : ∀ v : Finset α, (∀ x ∈ v, x < b) → Acc (· < ·) (toColex v))
    {u : Finset α} (hu : ∀ x ∈ u, x ≤ b) : Acc (· < ·) (toColex u) := by
  by_cases hbu : b ∈ u
  · have hu_erase : ∀ x ∈ u.erase b, x < b := fun x hx ↦
      (hu x (mem_of_mem_erase hx)).lt_of_ne (ne_of_mem_erase hx)
    have hacc := acc_insert_of_forall_lt h_lt (h_lt (u.erase b) hu_erase) hu_erase
    simpa [insert_erase hbu] using hacc
  · exact h_lt u fun x hxu ↦ (hu x hxu).lt_of_ne (ne_of_mem_of_not_mem hxu hbu)

/-- In a well-ordered type `α`, every finite subset bounded strictly above by `b : α` is accessible
in `Colex`. -/
lemma acc_of_forall_lt [WellFoundedLT α] (b : α) :
    ∀ u : Finset α, (∀ x ∈ u, x < b) → Acc (· < ·) (toColex u) := by
  refine wellFounded_lt.induction
    (C := fun b ↦ ∀ u : Finset α, (∀ x ∈ u, x < b) → Acc (· < ·) (toColex u))
    b fun b ih u hu ↦ ?_
  refine Acc.intro _ fun y hy ↦ ?_
  let v := ofColex y
  rw [← toColex_ofColex y] at hy
  have hv_lt : ∀ x ∈ v, x < b := forall_lt_mono hy.le hu
  rcases v.eq_empty_or_nonempty with rfl | hv_ne
  · exact acc_toColex_empty
  · exact acc_of_forall_le (ih _ (hv_lt _ (max'_mem v hv_ne))) fun x hxv ↦ le_max' v x hxv

/-- If `α` is well-ordered (`LinearOrder` and `WellFoundedLT`), then the colexicographic order
`Colex` on `Finset α` is also a well-order (`WellFoundedLT`). -/
instance instWellFoundedLT [WellFoundedLT α] : WellFoundedLT (Colex (Finset α)) :=
  WellFounded.intro fun s ↦ by
    rcases (ofColex s).eq_empty_or_nonempty with h_emp | hu_ne
    · rw [← toColex_ofColex s, h_emp]
      exact acc_toColex_empty
    · rw [← toColex_ofColex s]
      exact acc_of_forall_le (acc_of_forall_lt ((ofColex s).max' hu_ne))
        fun x hxu ↦ le_max' (ofColex s) x hxu

/-! ### Maximum Characterization and Initial-Segment Lifting -/

private lemma toColex_empty_lt_of_nonempty (hY : Y.Nonempty) : toColex ∅ < toColex Y :=
  toColex_lt_toColex_of_ssubset (empty_ssubset.2 hY)

/-- Weak colexicographic inequality between nonempty finite sets implies weak inequality between
their maxima (`Finset.max'`). -/
theorem max'_le_max'_of_toColex_le (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : toColex X ≤ toColex Y) : X.max' hX ≤ Y.max' hY :=
  forall_le_mono h (fun y hy ↦ le_max' Y y hy) (X.max' hX) (max'_mem X hX)

/-- If `X.max' hX < Y.max' hY`, then `toColex X < toColex Y`. -/
lemma toColex_lt_of_max'_lt (hX : X.Nonempty) (hY : Y.Nonempty) (h : X.max' hX < Y.max' hY) :
    toColex X < toColex Y := by
  rw [toColex_lt_toColex_iff_exists_forall_lt]
  refine ⟨Y.max' hY, max'_mem Y hY, fun hmX ↦ h.not_ge (le_max' X _ hmX), fun x hxX _ ↦ ?_⟩
  exact (le_max' X x hxX).trans_lt h

/-- If `X.max' hX = Y.max' hY`, then `toColex X < toColex Y` is equivalent to
`toColex (X.erase (X.max' hX)) < toColex (Y.erase (Y.max' hY))`. -/
lemma toColex_lt_iff_erase_max'_lt_of_max'_eq (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : X.max' hX = Y.max' hY) :
    toColex X < toColex Y ↔ toColex (X.erase (X.max' hX)) < toColex (Y.erase (Y.max' hY)) := by
  have hmY : X.max' hX ∈ Y := h ▸ max'_mem Y hY
  rw [← h, ← sdiff_singleton_eq_erase, ← sdiff_singleton_eq_erase,
    toColex_sdiff_lt_toColex_sdiff (singleton_subset_iff.2 (max'_mem X hX))
      (singleton_subset_iff.2 hmY)]

/-- Three-way recursive characterization of `toColex X < toColex Y`: either `X = ∅` and `Y` is
nonempty, or both are nonempty with `X.max' hX < Y.max' hY`, or both are nonempty with equal maxima
`X.max' hX = Y.max' hY` and `toColex (X \ {X.max' hX}) < toColex (Y \ {X.max' hX})`. -/
theorem toColex_lt_toColex_iff_cases :
    toColex X < toColex Y ↔
      (X = ∅ ∧ Y.Nonempty) ∨
      ∃ (hX : X.Nonempty) (hY : Y.Nonempty),
        X.max' hX < Y.max' hY ∨
        (X.max' hX = Y.max' hY ∧ toColex (X \ {X.max' hX}) < toColex (Y \ {X.max' hX})) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp only [true_and, not_nonempty_empty, IsEmpty.exists_iff, or_false]
    exact ⟨fun h ↦ ne_empty_iff_nonempty.1 fun hY ↦ lt_irrefl _ (hY ▸ h),
      toColex_empty_lt_of_nonempty⟩
  · rcases Y.eq_empty_or_nonempty with rfl | hY
    · simp [hX.ne_empty]
    · simp only [hX.ne_empty, false_and, false_or, hX, hY, exists_true_left]
      rcases lt_trichotomy (X.max' hX) (Y.max' hY) with hlt | heq | hgt
      · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ toColex_lt_of_max'_lt hX hY hlt⟩
      · simp only [heq, lt_irrefl, false_or, true_and]
        have her := toColex_lt_iff_erase_max'_lt_of_max'_eq hX hY heq
        rwa [heq, ← sdiff_singleton_eq_erase, ← sdiff_singleton_eq_erase] at her
      · have hnot : ¬ toColex X < toColex Y := (toColex_lt_of_max'_lt hY hX hgt).asymm
        simp [hnot, hgt.not_gt, hgt.ne']

/-- Three-way recursive characterization of `toColex X < toColex Y` for distinct finite sets
`X ≠ Y`. -/
theorem toColex_lt_toColex_iff_of_ne (hXY : X ≠ Y) :
    toColex X < toColex Y ↔
      X = ∅ ∨
      ∃ (hX : X.Nonempty) (hY : Y.Nonempty),
        X.max' hX < Y.max' hY ∨
        (X.max' hX = Y.max' hY ∧ toColex (X \ {X.max' hX}) < toColex (Y \ {X.max' hX})) := by
  rw [toColex_lt_toColex_iff_cases]
  refine or_congr_left ⟨And.left, fun hX ↦ ⟨hX, ne_empty_iff_nonempty.1 ?_⟩⟩
  rintro rfl
  exact hXY hX

/-- Erasing the maximum element `X.max' hX` of a nonempty finite set `X` yields a finite set
strictly smaller than `{X.max' hX}` in `Colex`. -/
theorem toColex_erase_max'_lt_singleton (hX : X.Nonempty) :
    toColex (X.erase (X.max' hX)) < toColex {X.max' hX} := by
  rw [toColex_lt_singleton]
  intro x hx
  exact (le_max' X x (mem_of_mem_erase hx)).lt_of_ne (ne_of_mem_erase hx)

/-- If `A : Set α` is a lower set, `(Y : Set α) ⊆ A`, and `toColex X ≤ toColex Y`, then
`(X : Set α) ⊆ A`. -/
theorem subset_of_toColex_le_of_isLowerSet {A : Set α} (hA : IsLowerSet A)
    (hY : (Y : Set α) ⊆ A) (hle : toColex X ≤ toColex Y) : (X : Set α) ⊆ A := by
  intro x hxX
  rw [mem_coe] at hxX
  by_cases hxY : x ∈ Y
  · exact hY (mem_coe.2 hxY)
  · obtain ⟨y, hyY, -, hxy⟩ := toColex_le_toColex.1 hle hxX hxY
    exact hA hxy (hY (mem_coe.2 hyY))

/-- If `A : Set α` is a lower set, then the family of finite subsets contained in `A` forms a
lower set in `Colex (Finset α)`. -/
theorem isLowerSet_setOf_coe_subset {A : Set α} (hA : IsLowerSet A) :
    IsLowerSet {s : Colex (Finset α) | (↑(ofColex s) : Set α) ⊆ A} := by
  intro s t hts hs
  refine subset_of_toColex_le_of_isLowerSet hA hs ?_
  rwa [toColex_ofColex, toColex_ofColex]

/-- The family of finite subsets contained in `A : Set α` forms a lower set in `Colex (Finset α)`
if and only if `A` is a lower set in `α`. -/
theorem isLowerSet_setOf_coe_subset_iff {A : Set α} :
    IsLowerSet {s : Colex (Finset α) | (↑(ofColex s) : Set α) ⊆ A} ↔ IsLowerSet A := by
  refine ⟨fun h a b hba ha ↦ ?_, isLowerSet_setOf_coe_subset⟩
  have hle : toColex ({b} : Finset α) ≤ toColex ({a} : Finset α) := singleton_le_singleton.2 hba
  have ha' : (↑({a} : Finset α) : Set α) ⊆ A := by
    rw [coe_singleton, Set.singleton_subset_iff]
    exact ha
  have hb : (↑({b} : Finset α) : Set α) ⊆ A := h hle ha'
  rwa [coe_singleton, Set.singleton_subset_iff] at hb

/-- If `A : Set α` is a lower set, then every finite subset contained in `A` strictly precedes
every finite subset not contained in `A` in `Colex`. -/
theorem toColex_lt_toColex_of_isLowerSet {A : Set α} (hA : IsLowerSet A)
    (hX : (X : Set α) ⊆ A) (hY : ¬ (Y : Set α) ⊆ A) :
    toColex X < toColex Y :=
  lt_of_not_ge fun hYX ↦ hY (subset_of_toColex_le_of_isLowerSet hA hX hYX)

/-- If every element of `A : Set α` strictly precedes every element outside `A`, then every finite
subset contained in `A` strictly precedes every finite subset not contained in `A` in `Colex`. -/
theorem toColex_lt_toColex_of_subset_of_not_subset {A : Set α}
    (hA : ∀ e ∈ A, ∀ f ∉ A, e < f) (hX : (X : Set α) ⊆ A) (hY : ¬ (Y : Set α) ⊆ A) :
    toColex X < toColex Y := by
  have hA_low : IsLowerSet A := fun a b hba ha ↦
    Classical.byContradiction fun hb ↦ not_le_of_gt (hA a ha b hb) hba
  exact toColex_lt_toColex_of_isLowerSet hA_low hX hY

/-! ### Common-Element Invariance and Sharpness -/

/-- Dominance condition in `Colex`: if there exists `z ∈ Y \ X` such that `x < z` for every
`x ∈ X \ Y`, then `toColex X < toColex Y`. -/
theorem toColex_lt_toColex_of_exists_mem_sdiff_forall_lt (hz : z ∈ Y \ X)
    (h : ∀ x ∈ X \ Y, x < z) : toColex X < toColex Y := by
  rw [toColex_lt_toColex_iff_exists_forall_lt]
  exact ⟨z, (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2, fun x hxX hxY ↦ h x (mem_sdiff.2 ⟨hxX, hxY⟩)⟩

/-- Equivalence form of the dominance condition in `Colex`: `toColex X < toColex Y` holds if and
only if there exists `z ∈ Y \ X` strictly greater than every `x ∈ X \ Y`. -/
theorem toColex_lt_toColex_iff_exists_mem_sdiff_forall_lt :
    toColex X < toColex Y ↔ ∃ z ∈ Y \ X, ∀ x ∈ X \ Y, x < z := by
  simp_rw [toColex_lt_toColex_iff_exists_forall_lt, mem_sdiff, and_imp, and_assoc]

private lemma insert_sdiff_insert_of_notMem (hzX : z ∉ X) :
    insert z X \ insert z Y = X \ Y := by
  ext a
  simp only [mem_sdiff, mem_insert]
  exact ⟨fun ⟨ha, hna⟩ ↦ ⟨ha.resolve_left (fun h ↦ hna (Or.inl h)), fun h ↦ hna (Or.inr h)⟩,
    fun ⟨haX, haY⟩ ↦ ⟨Or.inr haX, not_or.2 ⟨fun h ↦ hzX (h ▸ haX), haY⟩⟩⟩

/-- Disjoint insertion equivalence in `Colex`: if `z ∉ X` and `z ∉ Y`, then
`toColex (insert z X) < toColex (insert z Y) ↔ toColex X < toColex Y`. -/
theorem toColex_insert_lt_toColex_insert_iff_of_notMem (hzX : z ∉ X) (hzY : z ∉ Y) :
    toColex (insert z X) < toColex (insert z Y) ↔ toColex X < toColex Y := by
  rw [← toColex_sdiff_lt_toColex_sdiff', insert_sdiff_insert_of_notMem hzX,
    insert_sdiff_insert_of_notMem hzY, toColex_sdiff_lt_toColex_sdiff']

/-- Insertion preservation in `Colex`: if `toColex X < toColex Y` and `z ∉ Y \ X` (in particular,
if `z ∈ X ∩ Y` or `z ∉ X ∪ Y`), then `toColex (insert z X) < toColex (insert z Y)`. -/
theorem toColex_insert_lt_toColex_insert_of_notMem_sdiff (h : toColex X < toColex Y)
    (hz : z ∉ Y \ X) : toColex (insert z X) < toColex (insert z Y) := by
  rw [mem_sdiff, not_and, not_not] at hz
  by_cases hzY : z ∈ Y
  · rw [insert_eq_of_mem (hz hzY), insert_eq_of_mem hzY]
    exact h
  · by_cases hzX : z ∈ X
    · rw [insert_eq_of_mem hzX]
      exact h.trans_le (toColex_mono (subset_insert z Y))
    · exact (toColex_insert_lt_toColex_insert_iff_of_notMem hzX hzY).2 h

/-- Common-element insertion in `Colex`: if `toColex X < toColex Y` and `z ∈ X ∩ Y`, then
`toColex (insert z X) < toColex (insert z Y)`. -/
theorem toColex_insert_lt_toColex_insert_of_mem_inter (h : toColex X < toColex Y)
    (hz : z ∈ X ∩ Y) : toColex (insert z X) < toColex (insert z Y) :=
  toColex_insert_lt_toColex_insert_of_notMem_sdiff h fun h' ↦ (mem_sdiff.1 h').2 (mem_inter.1 hz).1

/-- Singleton removal in `Colex`: if `toColex (X \ {z}) < toColex (Y \ {z})` and `z ∉ X \ Y` (in
particular, if `z ∈ X ∩ Y` or `z ∉ X ∪ Y`), then `toColex X < toColex Y`. -/
theorem toColex_lt_toColex_of_sdiff_singleton_lt (h : toColex (X \ {z}) < toColex (Y \ {z}))
    (hz : z ∉ X \ Y) : toColex X < toColex Y := by
  rw [mem_sdiff, not_and, not_not] at hz
  by_cases hzX : z ∈ X
  · exact (toColex_sdiff_lt_toColex_sdiff (singleton_subset_iff.2 hzX)
      (singleton_subset_iff.2 (hz hzX))).1 h
  · rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hzX] at h
    exact h.trans_le (toColex_mono sdiff_subset)

/-- Common-element removal equivalence in `Colex` via `Finset.erase`: if `z ∈ X` and `z ∈ Y`, then
`toColex (X.erase z) < toColex (Y.erase z) ↔ toColex X < toColex Y`. -/
theorem toColex_erase_lt_toColex_erase_iff_of_mem (hzX : z ∈ X) (hzY : z ∈ Y) :
    toColex (X.erase z) < toColex (Y.erase z) ↔ toColex X < toColex Y := by
  rw [← sdiff_singleton_eq_erase, ← sdiff_singleton_eq_erase,
    toColex_sdiff_lt_toColex_sdiff (singleton_subset_iff.2 hzX) (singleton_subset_iff.2 hzY)]

end Finset.Colex

end Colex

section ColexCounterexamples

namespace Finset.Colex

/-- Counterexample showing that the hypothesis `z ∉ Y \ X` cannot be dropped from
`toColex X < toColex Y → toColex (insert z X) < toColex (insert z Y)`: taking `X = ∅`, `Y = {0}`,
and `z = 0` in `Finset ℕ` gives `toColex X < toColex Y` while `insert z X = insert z Y`. -/
theorem not_forall_toColex_insert_lt_toColex_insert :
    ∃ (X Y : Finset ℕ) (z : ℕ),
      toColex X < toColex Y ∧ ¬ toColex (insert z X) < toColex (insert z Y) :=
  ⟨∅, {0}, 0, toColex_empty_lt_of_nonempty (singleton_nonempty 0), by simp⟩

/-- Counterexample showing that the hypothesis `z ∉ X \ Y` cannot be dropped from
`toColex (X \ {z}) < toColex (Y \ {z}) → toColex X < toColex Y`: taking `X = {1}`, `Y = {0}`, and
`z = 1` in `Finset ℕ` gives `toColex (X \ {z}) < toColex (Y \ {z})` while
`toColex Y ≤ toColex X`. -/
theorem not_forall_toColex_lt_of_sdiff_singleton_lt :
    ∃ (X Y : Finset ℕ) (z : ℕ),
      toColex (X \ {z}) < toColex (Y \ {z}) ∧ ¬ toColex X < toColex Y := by
  refine ⟨{1}, {0}, 1, ?_, ?_⟩
  · rw [sdiff_self, sdiff_singleton_eq_erase, erase_eq_of_notMem (by decide)]
    exact toColex_empty_lt_of_nonempty (singleton_nonempty 0)
  · rw [not_lt, singleton_le_singleton]
    exact Nat.zero_le 1

/-- On any nontrivial linear order `α`, there exist nonempty finite subsets `X, Y : Finset α` such
that `toColex X < toColex Y` and `¬ toColex Y < toColex X`. -/
theorem exists_toColex_lt_of_nontrivial {α : Type*} [LinearOrder α] [Nontrivial α] :
    ∃ X Y : Finset α, X.Nonempty ∧ Y.Nonempty ∧
      toColex X < toColex Y ∧ ¬ toColex Y < toColex X := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  rcases hab.lt_or_gt with hlt | hgt
  · have h : toColex ({a} : Finset α) < toColex {b} := singleton_lt_singleton.2 hlt
    exact ⟨{a}, {b}, singleton_nonempty a, singleton_nonempty b, h, lt_asymm h⟩
  · have h : toColex ({b} : Finset α) < toColex {a} := singleton_lt_singleton.2 hgt
    exact ⟨{b}, {a}, singleton_nonempty b, singleton_nonempty a, h, lt_asymm h⟩

end Finset.Colex

end ColexCounterexamples
