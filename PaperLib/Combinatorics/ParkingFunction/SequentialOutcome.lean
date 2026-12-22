module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.ParkingFunction.Rectangular

import Mathlib.Order.Interval.Finset.Fin

/-!
# Sequential Linear-Probing Parking Outcomes

This module formalizes the deterministic linear-probing sequential parking process for rectangular
preference tuples `x : Fin m → Fin n` (`m` cars arriving sequentially on a one-way street with `n`
parking spots, zero-indexed) and its prefix-threshold success criterion, proved under standard Lean
axioms.

## Main declarations

* **Sequential linear-probing step**:
  `Combinatorics.firstAvailableSpot`, `Combinatorics.firstAvailableSpot_def`,
  `Combinatorics.firstAvailableSpot_eq_some_iff`, `Combinatorics.firstAvailableSpot_eq_none_iff`,
  `Combinatorics.firstAvailableSpot_isSome_iff`,
  `Combinatorics.le_of_firstAvailableSpot_eq_some`,
  `Combinatorics.notMem_of_firstAvailableSpot_eq_some`,
  `Combinatorics.mem_of_firstAvailableSpot_eq_some_of_lt`,
  `Combinatorics.firstAvailableSpot_of_notMem`, `Combinatorics.firstAvailableSpot_empty`,
  `Combinatorics.firstAvailableSpot_univ`,
  `Combinatorics.exists_le_of_subset_of_firstAvailableSpot_eq_some`.
* **Classical sequential outcome and occupied-spot sets**:
  `Combinatorics.classicalOccupiedPrefix`, `Combinatorics.classicalOccupiedBefore`,
  `Combinatorics.classicalOccupiedBefore_def`, `Combinatorics.classicalOutcome`,
  `Combinatorics.classicalOutcome_def`, `Combinatorics.mem_classicalOccupiedBefore`,
  `Combinatorics.classicalOutcome_eq_firstAvailableSpot`,
  `Combinatorics.classicalOutcome_eq_some_iff`, `Combinatorics.classicalOutcome_eq_none_iff`,
  `Combinatorics.classicalOutcome_isSome_iff`, `Combinatorics.classicalOccupiedBefore_zero`,
  `Combinatorics.classicalOutcome_zero`, `Combinatorics.le_of_classicalOutcome_eq_some`,
  `Combinatorics.notMem_classicalOccupiedBefore_of_eq_some`,
  `Combinatorics.classicalOutcome_injective_of_eq_some`,
  `Combinatorics.card_classicalOccupiedBefore_le`,
  `Combinatorics.card_classicalOccupiedBefore_eq_of_isSome`,
  `Combinatorics.classicalOccupiedBefore_mono`,
  `Combinatorics.classicalOccupiedBefore_congr_lt`, `Combinatorics.classicalOutcome_congr_le`,
  `Combinatorics.classicalOccupiedBefore_castLE`, `Combinatorics.classicalOutcome_castLE`.
* **Prefix-threshold characterization of sequential parking success**:
  `Combinatorics.forall_classicalOutcome_isSome_iff`,
  `Combinatorics.forall_classicalOutcome_isSome_iff_isRectParkingFunction`,
  `Combinatorics.forall_classicalOutcome_isSome_iff_isParkingFunction`,
  `Combinatorics.exists_classicalOutcome_eq_some_of_isParkingFunction`,
  `Combinatorics.classicalOutcome_fin3_fin4_fail`.

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton, *Metered Parking Functions*,
  arXiv:2406.12941 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Sequential linear-probing step -/

section FirstAvailableSpot

variable {n : ℕ}

/-- Given a finite set `occ : Finset (Fin n)` of already occupied spots and a preferred spot
`pref : Fin n`, `firstAvailableSpot occ pref` returns `some p` where `p` is the smallest
unoccupied spot `s ≥ pref` when such a spot exists, and `none` when all spots `s ≥ pref` lie in
`occ`. -/
@[expose] def firstAvailableSpot (occ : Finset (Fin n)) (pref : Fin n) : Option (Fin n) :=
  if h : (Finset.univ.filter fun s : Fin n ↦ pref ≤ s ∧ s ∉ occ).Nonempty then
    some ((Finset.univ.filter fun s : Fin n ↦ pref ≤ s ∧ s ∉ occ).min' h)
  else
    none

/-- Definitional unfolding of `Combinatorics.firstAvailableSpot`. -/
theorem firstAvailableSpot_def (occ : Finset (Fin n)) (pref : Fin n) :
    firstAvailableSpot occ pref =
      if h : (Finset.univ.filter fun s : Fin n ↦ pref ≤ s ∧ s ∉ occ).Nonempty then
        some ((Finset.univ.filter fun s : Fin n ↦ pref ≤ s ∧ s ∉ occ).min' h)
      else
        none :=
  rfl

/-- `firstAvailableSpot occ pref = some p` if and only if `pref ≤ p`, `p ∉ occ`, and every spot in
the half-open interval `[pref, p)` is already occupied. -/
theorem firstAvailableSpot_eq_some_iff {occ : Finset (Fin n)} {pref p : Fin n} :
    firstAvailableSpot occ pref = some p ↔
      pref ≤ p ∧ p ∉ occ ∧ ∀ s : Fin n, pref ≤ s → s < p → s ∈ occ := by
  rw [firstAvailableSpot_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := Finset.min'_mem _ h
      obtain ⟨hpref, hnot⟩ := (Finset.mem_filter.mp hmem).2
      refine ⟨hpref, hnot, fun s hsp hslt ↦ ?_⟩
      by_contra hsnot
      have hs : s ∈ Finset.univ.filter fun t : Fin n ↦ pref ≤ t ∧ t ∉ occ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsp, hsnot⟩
      exact not_lt_of_ge (Finset.min'_le _ s hs) hslt
    · rintro ⟨hpref, hnot, hprev⟩
      have hp : p ∈ Finset.univ.filter fun t : Fin n ↦ pref ≤ t ∧ t ∉ occ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpref, hnot⟩
      refine le_antisymm (Finset.min'_le _ p hp) ?_
      have hmin := Finset.min'_mem _ h
      obtain ⟨hm_pref, hm_not⟩ := (Finset.mem_filter.mp hmin).2
      by_contra hlt
      exact hm_not (hprev _ hm_pref (lt_of_not_ge hlt))
  · simp only [false_iff]
    rintro ⟨hpref, hnot, _⟩
    exact h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpref, hnot⟩⟩

/-- `firstAvailableSpot occ pref = none` if and only if every spot `s ≥ pref` belongs to `occ`. -/
theorem firstAvailableSpot_eq_none_iff {occ : Finset (Fin n)} {pref : Fin n} :
    firstAvailableSpot occ pref = none ↔ ∀ s : Fin n, pref ≤ s → s ∈ occ := by
  rw [firstAvailableSpot_def]
  split_ifs with h
  · simp only [false_iff]
    intro hall
    obtain ⟨s, hs⟩ := h
    obtain ⟨hsp, hsnot⟩ := (Finset.mem_filter.mp hs).2
    exact hsnot (hall s hsp)
  · simp only [true_iff]
    intro s hsp
    by_contra hsnot
    exact h ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsp, hsnot⟩⟩

/-- `(firstAvailableSpot occ pref).isSome` holds if and only if there is an unoccupied spot at or
above `pref`. -/
theorem firstAvailableSpot_isSome_iff {occ : Finset (Fin n)} {pref : Fin n} :
    (firstAvailableSpot occ pref).isSome ↔ ∃ s : Fin n, pref ≤ s ∧ s ∉ occ := by
  rw [firstAvailableSpot_def]
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨s, hs⟩ := h
    exact ⟨s, (Finset.mem_filter.mp hs).2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨s, hsp, hsnot⟩
    exact h ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsp, hsnot⟩⟩

/-- Any spot returned by `firstAvailableSpot occ pref` is at least `pref`. -/
theorem le_of_firstAvailableSpot_eq_some {occ : Finset (Fin n)} {pref p : Fin n}
    (h : firstAvailableSpot occ pref = some p) : pref ≤ p :=
  (firstAvailableSpot_eq_some_iff.mp h).1

/-- Any spot returned by `firstAvailableSpot occ pref` lies outside `occ`. -/
theorem notMem_of_firstAvailableSpot_eq_some {occ : Finset (Fin n)} {pref p : Fin n}
    (h : firstAvailableSpot occ pref = some p) : p ∉ occ :=
  (firstAvailableSpot_eq_some_iff.mp h).2.1

/-- Every spot in `[pref, p)` before `firstAvailableSpot occ pref = some p` belongs to `occ`. -/
theorem mem_of_firstAvailableSpot_eq_some_of_lt {occ : Finset (Fin n)} {pref p s : Fin n}
    (h : firstAvailableSpot occ pref = some p) (hsp : pref ≤ s) (hslt : s < p) : s ∈ occ :=
  (firstAvailableSpot_eq_some_iff.mp h).2.2 s hsp hslt

/-- If the preferred spot `pref` is unoccupied, linear probing parks directly at `pref`. -/
theorem firstAvailableSpot_of_notMem {occ : Finset (Fin n)} {pref : Fin n} (h : pref ∉ occ) :
    firstAvailableSpot occ pref = some pref :=
  firstAvailableSpot_eq_some_iff.mpr
    ⟨le_rfl, h, fun _ hge hlt ↦ absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)⟩

/-- Probing into an empty street always selects `some pref`. -/
@[simp, grind =]
theorem firstAvailableSpot_empty (pref : Fin n) :
    firstAvailableSpot ∅ pref = some pref :=
  firstAvailableSpot_of_notMem (Finset.notMem_empty pref)

/-- Probing into a completely full street always returns `none`. -/
@[simp, grind =]
theorem firstAvailableSpot_univ (pref : Fin n) :
    firstAvailableSpot Finset.univ pref = none :=
  firstAvailableSpot_eq_none_iff.mpr fun s _ ↦ Finset.mem_univ s

/-- Shrinking the occupied set `occ₁ ⊆ occ₂` cannot push a successful probing outcome rightward. -/
theorem exists_le_of_subset_of_firstAvailableSpot_eq_some {occ₁ occ₂ : Finset (Fin n)}
    (hsub : occ₁ ⊆ occ₂) {pref p₂ : Fin n} (hp₂ : firstAvailableSpot occ₂ pref = some p₂) :
    ∃ p₁ : Fin n, firstAvailableSpot occ₁ pref = some p₁ ∧ p₁ ≤ p₂ := by
  obtain ⟨hpref₂, hnot₂, _⟩ := firstAvailableSpot_eq_some_iff.mp hp₂
  have hp₂_not₁ : p₂ ∉ occ₁ := fun hm ↦ hnot₂ (hsub hm)
  have hne : (Finset.univ.filter fun s : Fin n ↦ pref ≤ s ∧ s ∉ occ₁).Nonempty :=
    ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, hpref₂, hp₂_not₁⟩⟩
  refine ⟨(Finset.univ.filter fun s : Fin n ↦ pref ≤ s ∧ s ∉ occ₁).min' hne, ?_, ?_⟩
  · simp only [firstAvailableSpot_def, hne, ↓reduceDIte]
  · exact Finset.min'_le _ p₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, hpref₂, hp₂_not₁⟩)

end FirstAvailableSpot

/-! ### Classical sequential outcome map and occupied-spot sets -/

section ClassicalOutcome

variable {m' m n : ℕ}

/-- Set of spots occupied after the first `t` cars (`0 ≤ t`) have sequentially attempted to park
under `x : Fin m → Fin n` (stabilizing once `t ≥ m`). -/
@[expose] def classicalOccupiedPrefix (x : Fin m → Fin n) : ℕ → Finset (Fin n)
  | 0 => ∅
  | t + 1 =>
    if ht : t < m then
      classicalOccupiedPrefix x t ∪
        (firstAvailableSpot (classicalOccupiedPrefix x t) (x ⟨t, ht⟩)).elim ∅ singleton
    else
      classicalOccupiedPrefix x t

/-- The finset of spots already occupied by cars `k < i` before car `i` attempts to park under
`classicalOutcome x`. -/
@[expose] def classicalOccupiedBefore (x : Fin m → Fin n) (i : Fin m) : Finset (Fin n) :=
  classicalOccupiedPrefix x i.val

/-- Definitional unfolding of `Combinatorics.classicalOccupiedBefore`. -/
theorem classicalOccupiedBefore_def (x : Fin m → Fin n) (i : Fin m) :
    classicalOccupiedBefore x i = classicalOccupiedPrefix x i.val :=
  rfl

/-- Sequential parking outcome of a preference tuple `x : Fin m → Fin n`: each car `i : Fin m`
probes from its preferred spot `x i` past all spots already occupied by earlier cars `k < i`. -/
@[expose] def classicalOutcome (x : Fin m → Fin n) (i : Fin m) : Option (Fin n) :=
  firstAvailableSpot (classicalOccupiedBefore x i) (x i)

/-- Definitional unfolding of `Combinatorics.classicalOutcome`. -/
theorem classicalOutcome_def (x : Fin m → Fin n) (i : Fin m) :
    classicalOutcome x i = firstAvailableSpot (classicalOccupiedBefore x i) (x i) :=
  rfl

/-- At step `i`, `classicalOutcome x i` probes from `x i` against `classicalOccupiedBefore x i`. -/
theorem classicalOutcome_eq_firstAvailableSpot (x : Fin m → Fin n) (i : Fin m) :
    classicalOutcome x i = firstAvailableSpot (classicalOccupiedBefore x i) (x i) :=
  rfl

private lemma mem_option_elim_singleton {α : Type*} {o : Option α} {p : α} :
    p ∈ o.elim (∅ : Finset α) singleton ↔ o = some p := by
  cases o <;> simp [eq_comm]

private lemma mem_classicalOccupiedPrefix_of_le (x : Fin m → Fin n) {t : ℕ} (ht : t ≤ m)
    {p : Fin n} :
    p ∈ classicalOccupiedPrefix x t ↔
      ∃ k : Fin m, k.val < t ∧ classicalOutcome x k = some p := by
  induction t with
  | zero =>
    simp [classicalOccupiedPrefix]
  | succ t ih =>
    have htm : t < m := Nat.lt_of_succ_le ht
    simp only [classicalOccupiedPrefix, htm, ↓reduceDIte, Finset.mem_union,
      ih (le_of_lt htm), mem_option_elim_singleton]
    constructor
    · rintro (⟨k, hkt, hkp⟩ | htp)
      · exact ⟨k, Nat.lt_succ_of_lt hkt, hkp⟩
      · exact ⟨⟨t, htm⟩, Nat.lt_succ_self t, htp⟩
    · rintro ⟨k, hkt, hkp⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkt) with hlt | rfl
      · exact Or.inl ⟨k, hlt, hkp⟩
      · exact Or.inr hkp

/-- A spot `p` lies in `classicalOccupiedBefore x i` if and only if some earlier car `k < i` parked
at `p`. -/
@[simp, grind =]
theorem mem_classicalOccupiedBefore {x : Fin m → Fin n} {i : Fin m} {p : Fin n} :
    p ∈ classicalOccupiedBefore x i ↔
      ∃ k : Fin m, k.val < i.val ∧ classicalOutcome x k = some p :=
  mem_classicalOccupiedPrefix_of_le x (le_of_lt i.isLt)

/-- Pointwise characterization of `classicalOutcome x i = some p`: car `i` parks at `p` if and
only if `x i ≤ p`, `p` was unoccupied before car `i`, and every spot in `[x i, p)` was already
occupied before car `i`. -/
theorem classicalOutcome_eq_some_iff {x : Fin m → Fin n} {i : Fin m} {p : Fin n} :
    classicalOutcome x i = some p ↔
      x i ≤ p ∧ p ∉ classicalOccupiedBefore x i ∧
        ∀ s : Fin n, x i ≤ s → s < p → s ∈ classicalOccupiedBefore x i := by
  rw [classicalOutcome_eq_firstAvailableSpot, firstAvailableSpot_eq_some_iff]

/-- Car `i` fails to park (`classicalOutcome x i = none`) if and only if every spot `s ≥ x i` was
already occupied before car `i`. -/
theorem classicalOutcome_eq_none_iff {x : Fin m → Fin n} {i : Fin m} :
    classicalOutcome x i = none ↔ ∀ s : Fin n, x i ≤ s → s ∈ classicalOccupiedBefore x i := by
  rw [classicalOutcome_eq_firstAvailableSpot, firstAvailableSpot_eq_none_iff]

/-- Car `i` successfully parks if and only if some spot `s ≥ x i` is unoccupied before car `i`. -/
theorem classicalOutcome_isSome_iff {x : Fin m → Fin n} {i : Fin m} :
    (classicalOutcome x i).isSome ↔ ∃ s : Fin n, x i ≤ s ∧ s ∉ classicalOccupiedBefore x i := by
  rw [classicalOutcome_eq_firstAvailableSpot, firstAvailableSpot_isSome_iff]

/-- Before car `0` arrives, no spots are occupied. -/
@[simp, grind =]
theorem classicalOccupiedBefore_zero (x : Fin m → Fin n) (hm : 0 < m) :
    classicalOccupiedBefore x ⟨0, hm⟩ = ∅ :=
  rfl

/-- Car `0` always parks at its preferred spot `x ⟨0, hm⟩`. -/
@[simp, grind =]
theorem classicalOutcome_zero (x : Fin m → Fin n) (hm : 0 < m) :
    classicalOutcome x ⟨0, hm⟩ = some (x ⟨0, hm⟩) := by
  rw [classicalOutcome_eq_firstAvailableSpot, classicalOccupiedBefore_zero,
    firstAvailableSpot_empty]

/-- If car `i` parks at spot `p`, then `x i ≤ p`. -/
theorem le_of_classicalOutcome_eq_some {x : Fin m → Fin n} {i : Fin m} {p : Fin n}
    (h : classicalOutcome x i = some p) : x i ≤ p :=
  (classicalOutcome_eq_some_iff.mp h).1

/-- If car `i` parks at spot `p`, then `p` was not occupied before car `i`. -/
theorem notMem_classicalOccupiedBefore_of_eq_some {x : Fin m → Fin n} {i : Fin m} {p : Fin n}
    (h : classicalOutcome x i = some p) : p ∉ classicalOccupiedBefore x i :=
  (classicalOutcome_eq_some_iff.mp h).2.1

/-- No two distinct cars can park in the same spot under `classicalOutcome`. -/
theorem classicalOutcome_injective_of_eq_some {x : Fin m → Fin n} {i j : Fin m} {p : Fin n}
    (hi : classicalOutcome x i = some p) (hj : classicalOutcome x j = some p) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exfalso
    exact notMem_classicalOccupiedBefore_of_eq_some hj
      (mem_classicalOccupiedBefore.mpr ⟨i, hij, hi⟩)
  · rfl
  · exfalso
    exact notMem_classicalOccupiedBefore_of_eq_some hi
      (mem_classicalOccupiedBefore.mpr ⟨j, hji, hj⟩)

private lemma classicalOccupiedBefore_eq_biUnion_Iio (x : Fin m → Fin n) (i : Fin m) :
    classicalOccupiedBefore x i =
      (Finset.Iio i).biUnion fun k ↦ (classicalOutcome x k).elim ∅ singleton := by
  ext p
  simp only [mem_classicalOccupiedBefore, Finset.mem_biUnion, Finset.mem_Iio,
    mem_option_elim_singleton, Fin.lt_def]

private lemma card_biUnion_outcome_le (x : Fin m → Fin n) (s : Finset (Fin m)) :
    (s.biUnion fun k ↦ (classicalOutcome x k).elim (∅ : Finset (Fin n)) singleton).card ≤
      s.card := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ k ∈ s, ((classicalOutcome x k).elim (∅ : Finset (Fin n)) singleton).card
        ≤ ∑ _k ∈ s, 1 := Finset.sum_le_sum fun k _ ↦ by cases classicalOutcome x k <;> simp
    _ = s.card := by simp

/-- At most `i.1` spots are occupied before car `i`. -/
theorem card_classicalOccupiedBefore_le (x : Fin m → Fin n) (i : Fin m) :
    (classicalOccupiedBefore x i).card ≤ i.val := by
  rw [classicalOccupiedBefore_eq_biUnion_Iio]
  exact (card_biUnion_outcome_le x (Finset.Iio i)).trans (Fin.card_Iio i).le

/-- If all cars `k < i` succeed in parking, exactly `i.1` spots are occupied before car `i`. -/
theorem card_classicalOccupiedBefore_eq_of_isSome {x : Fin m → Fin n} {i : Fin m}
    (h : ∀ k : Fin m, k < i → (classicalOutcome x k).isSome) :
    (classicalOccupiedBefore x i).card = i.val := by
  rw [← Fin.card_Iio i]
  refine (Finset.card_bij
    (fun k hk ↦ (classicalOutcome x k).get (h k (Finset.mem_Iio.mp hk)))
    (fun k hk ↦ mem_classicalOccupiedBefore.mpr
      ⟨k, Fin.lt_def.mp (Finset.mem_Iio.mp hk), (Option.some_get _).symm⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun p hp ↦ ?_)).symm
  · have h₁ : classicalOutcome x k₁ =
        some ((classicalOutcome x k₁).get (h k₁ (Finset.mem_Iio.mp hk₁))) :=
      (Option.some_get _).symm
    have h₂ : classicalOutcome x k₂ =
        some ((classicalOutcome x k₂).get (h k₂ (Finset.mem_Iio.mp hk₂))) :=
      (Option.some_get _).symm
    rw [heq] at h₁
    exact classicalOutcome_injective_of_eq_some h₁ h₂
  · obtain ⟨k, hk, hkp⟩ := mem_classicalOccupiedBefore.mp hp
    exact ⟨k, Finset.mem_Iio.mpr (Fin.lt_def.mpr hk), by simp [hkp]⟩

/-- The set of occupied spots grows monotonically with the car index. -/
theorem classicalOccupiedBefore_mono (x : Fin m → Fin n) {i j : Fin m} (hij : i ≤ j) :
    classicalOccupiedBefore x i ⊆ classicalOccupiedBefore x j := by
  intro p hp
  obtain ⟨k, hki, hkp⟩ := mem_classicalOccupiedBefore.mp hp
  exact mem_classicalOccupiedBefore.mpr ⟨k, lt_of_lt_of_le hki hij, hkp⟩

/-- Prefix congruence for `classicalOutcome`: if `x` and `y` agree on all cars `k ≤ i`, then car
`i` receives the same outcome under both preference tuples. -/
theorem classicalOutcome_congr_le {x y : Fin m → Fin n} {i : Fin m}
    (hxy : ∀ k : Fin m, k ≤ i → x k = y k) :
    classicalOutcome x i = classicalOutcome y i := by
  induction hx_ind : i.val using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst hx_ind
    rw [classicalOutcome_eq_firstAvailableSpot, classicalOutcome_eq_firstAvailableSpot,
      hxy i le_rfl]
    congr 1
    ext p
    simp only [mem_classicalOccupiedBefore]
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    rw [ih k.val hk (fun r hr ↦ hxy r (le_trans hr (le_of_lt hk))) rfl]

/-- Strict-prefix congruence for `classicalOccupiedBefore`: agreeing on all cars `k < i` preserves
the set of spots occupied before car `i`. -/
theorem classicalOccupiedBefore_congr_lt {x y : Fin m → Fin n} {i : Fin m}
    (hxy : ∀ k : Fin m, k < i → x k = y k) :
    classicalOccupiedBefore x i = classicalOccupiedBefore y i := by
  ext p
  simp only [mem_classicalOccupiedBefore]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  rw [classicalOutcome_congr_le (fun r hr ↦ hxy r (lt_of_le_of_lt hr hk))]

/-- Prefix invariance for `classicalOutcome` along `Fin.castLE hm`. -/
@[simp, grind =]
theorem classicalOutcome_castLE (hm : m' ≤ m) (x : Fin m → Fin n) (i : Fin m') :
    classicalOutcome (x ∘ Fin.castLE hm) i = classicalOutcome x (Fin.castLE hm i) := by
  induction hd : i.val using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst hd
    rw [classicalOutcome_eq_firstAvailableSpot, classicalOutcome_eq_firstAvailableSpot,
      Function.comp_apply]
    congr 1
    ext p
    simp only [mem_classicalOccupiedBefore]
    constructor
    · rintro ⟨k, hk, hkp⟩
      refine ⟨Fin.castLE hm k, hk, ?_⟩
      rwa [ih k.val hk k rfl] at hkp
    · rintro ⟨k, hk, hkp⟩
      let k' : Fin m' := ⟨k.val, lt_trans hk i.isLt⟩
      have hcast : Fin.castLE hm k' = k := Fin.ext rfl
      refine ⟨k', hk, ?_⟩
      rw [ih k'.val hk k' rfl, hcast]
      exact hkp

/-- Prefix invariance for `classicalOccupiedBefore` along `Fin.castLE hm`. -/
@[simp, grind =]
theorem classicalOccupiedBefore_castLE (hm : m' ≤ m) (x : Fin m → Fin n) (i : Fin m') :
    classicalOccupiedBefore (x ∘ Fin.castLE hm) i =
      classicalOccupiedBefore x (Fin.castLE hm i) := by
  ext p
  simp only [mem_classicalOccupiedBefore]
  constructor
  · rintro ⟨k, hk, hkp⟩
    rw [classicalOutcome_castLE] at hkp
    exact ⟨Fin.castLE hm k, hk, hkp⟩
  · rintro ⟨k, hk, hkp⟩
    let k' : Fin m' := ⟨k.val, lt_trans hk i.isLt⟩
    have hcast : Fin.castLE hm k' = k := Fin.ext rfl
    refine ⟨k', hk, ?_⟩
    rw [classicalOutcome_castLE, hcast]
    exact hkp

end ClassicalOutcome

/-! ### Prefix-threshold characterization of sequential parking success -/

section PrefixThreshold

private lemma card_filter_le_add_card_filter_gt_fin {n : ℕ} (j : Fin n) :
    j.val + 1 + (Finset.univ.filter fun s : Fin n ↦ j < s).card = n := by
  have hle : (Finset.univ.filter fun s : Fin n ↦ s ≤ j).card = j.val + 1 := by
    rw [← Finset.card_range (j.val + 1)]
    refine Finset.card_bij (fun s _ ↦ s.val)
      (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩,
        rfl⟩)
  have hcompl : (Finset.univ.filter fun s : Fin n ↦ j < s) =
      Finset.univ.filter fun s : Fin n ↦ ¬ s ≤ j := by
    ext s
    simp [not_le]
  rw [← hle, hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_le_add_card_filter_gt_car {m n : ℕ} (x : Fin m → Fin n) (j : Fin n) :
    (Finset.univ.filter fun i : Fin m ↦ x i ≤ j).card +
      (Finset.univ.filter fun i : Fin m ↦ j < x i).card = m := by
  have hcompl : (Finset.univ.filter fun i : Fin m ↦ j < x i) =
      Finset.univ.filter fun i : Fin m ↦ ¬ x i ≤ j := by
    ext i; simp [not_le]
  rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- **Fundamental characterization of rectangular sequential parking**: all `m` cars succeed in
parking on an `n`-spot street under `classicalOutcome x` if and only if `m ≤ n` and for every slot
threshold `j : Fin n`, `m + j.1 + 1 ≤ n + #{i : Fin m | x i ≤ j}`. -/
theorem forall_classicalOutcome_isSome_iff {m n : ℕ} (x : Fin m → Fin n) :
    (∀ i : Fin m, (classicalOutcome x i).isSome) ↔
      m ≤ n ∧ ∀ j : Fin n, m + j.val + 1 ≤ n + (Finset.univ.filter fun i : Fin m ↦ x i ≤
          j).card := by
  constructor
  · intro hall
    let f : Fin m → Fin n := fun i ↦ (classicalOutcome x i).get (hall i)
    have hf_eq : ∀ i : Fin m, classicalOutcome x i = some (f i) := fun i ↦
      (Option.some_get (hall i)).symm
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      classicalOutcome_injective_of_eq_some (hf_eq i₁) (by rw [h]; exact hf_eq i₂)
    have hmn : m ≤ n := by
      simpa using Fintype.card_le_of_injective f hf_inj
    refine ⟨hmn, fun j ↦ ?_⟩
    let Lo := Finset.univ.filter fun i : Fin m ↦ x i ≤ j
    let Hi := Finset.univ.filter fun i : Fin m ↦ j < x i
    have hpart : Lo.card + Hi.card = m := card_filter_le_add_card_filter_gt_car x j
    have hHi_le : Hi.card ≤ (Finset.univ.filter fun s : Fin n ↦ j < s).card := by
      refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hf_inj h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (le_of_classicalOutcome_eq_some (hf_eq i))⟩
    have hspots := card_filter_le_add_card_filter_gt_fin j
    change m + j.val + 1 ≤ n + Lo.card
    omega
  · rintro ⟨hmn, hthresh⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀_not⟩ := hnot
    have hi₀ : classicalOutcome x i₀ = none := by
      cases h : classicalOutcome x i₀ with
      | none => rfl
      | some p => exfalso; rw [h] at hi₀_not; exact hi₀_not rfl
    let Occ : Finset (Fin n) :=
      Finset.univ.biUnion fun k : Fin m ↦ (classicalOutcome x k).elim ∅ singleton
    have hmem_Occ : ∀ s : Fin n, s ∈ Occ ↔ ∃ k : Fin m, classicalOutcome x k = some s := fun s ↦ by
      simp only [Occ, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_option_elim_singleton]
    have hOcc_lt : Occ.card < n := by
      have hsub_erase : Occ ⊆
          (Finset.univ.erase i₀).biUnion fun k : Fin m ↦
            (classicalOutcome x k).elim ∅ singleton := by
        intro s hs
        obtain ⟨k, hks⟩ := (hmem_Occ s).mp hs
        have hki₀ : k ≠ i₀ := fun heq ↦ by rw [heq, hi₀] at hks; cases hks
        exact Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_erase.mpr ⟨hki₀, Finset.mem_univ k⟩, mem_option_elim_singleton.mpr hks⟩
      have hcard_le : Occ.card ≤ (Finset.univ.erase i₀).card :=
        (Finset.card_le_card hsub_erase).trans (card_biUnion_outcome_le x (Finset.univ.erase i₀))
      have herase_lt : (Finset.univ.erase i₀).card < m := by
        have hmem : i₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₀
        have hadd := Finset.card_erase_add_one hmem
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        omega
      exact lt_of_le_of_lt hcard_le (lt_of_lt_of_le herase_lt hmn)
    have hne_compl : (Finset.univ \ Occ).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hle := Finset.card_le_card hempty
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    let q : Fin n := (Finset.univ \ Occ).max' hne_compl
    have hq_not_Occ : q ∉ Occ := (Finset.mem_sdiff.mp (Finset.max'_mem _ hne_compl)).2
    have hq_gt_Occ : ∀ s : Fin n, q < s → s ∈ Occ := fun s hqs ↦ by
      by_contra hs_not
      exact not_lt_of_ge
        (Finset.le_max' _ s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs_not⟩)) hqs
    have hlo_parks : ∀ k : Fin m, x k ≤ q →
        ∃ p : Fin n, classicalOutcome x k = some p ∧ p ≤ q := fun k hxk ↦ by
      have hq_not_before : q ∉ classicalOccupiedBefore x k := fun hqb ↦ by
        obtain ⟨r, _, hrq⟩ := mem_classicalOccupiedBefore.mp hqb
        exact hq_not_Occ ((hmem_Occ q).mpr ⟨r, hrq⟩)
      have hne_k :
          (Finset.univ.filter fun s : Fin n ↦ x k ≤ s ∧ s ∉ classicalOccupiedBefore x k).Nonempty :=
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hxk, hq_not_before⟩⟩
      refine ⟨(Finset.univ.filter
        fun s : Fin n ↦ x k ≤ s ∧ s ∉ classicalOccupiedBefore x k).min' hne_k, ?_, ?_⟩
      · simp only [classicalOutcome_eq_firstAvailableSpot, firstAvailableSpot_def, hne_k,
          ↓reduceDIte]
      · exact Finset.min'_le _ q
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hxk, hq_not_before⟩)
    let Lo := Finset.univ.filter fun k : Fin m ↦ x k ≤ q
    let Hi := Finset.univ.filter fun k : Fin m ↦ q < x k
    have hi₀_Hi : i₀ ∈ Hi := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, lt_of_not_ge fun hle ↦ ?_⟩
      obtain ⟨p, hp, _⟩ := hlo_parks i₀ hle
      rw [hi₀] at hp
      cases hp
    let AboveQ := Finset.univ.filter fun s : Fin n ↦ q < s
    have hAbove_sub : AboveQ ⊆
        (Hi.erase i₀).biUnion fun k : Fin m ↦ (classicalOutcome x k).elim ∅ singleton := by
      intro s hs
      have hqs : q < s := (Finset.mem_filter.mp hs).2
      obtain ⟨k, hks⟩ := (hmem_Occ s).mp (hq_gt_Occ s hqs)
      have hki₀ : k ≠ i₀ := fun heq ↦ by rw [heq, hi₀] at hks; cases hks
      have hqk : q < x k := lt_of_not_ge fun hxk ↦ by
        obtain ⟨p, hkp, hpq⟩ := hlo_parks k hxk
        rw [hks] at hkp
        exact not_lt_of_ge (Option.some.inj hkp ▸ hpq) hqs
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_erase.mpr ⟨hki₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hqk⟩⟩,
          mem_option_elim_singleton.mpr hks⟩
    have hAbove_le : AboveQ.card ≤ (Hi.erase i₀).card :=
      (Finset.card_le_card hAbove_sub).trans (card_biUnion_outcome_le x (Hi.erase i₀))
    have hHi_erase : (Hi.erase i₀).card + 1 = Hi.card := Finset.card_erase_add_one hi₀_Hi
    have hpart : Lo.card + Hi.card = m := card_filter_le_add_card_filter_gt_car x q
    have hspots : q.val + 1 + AboveQ.card = n := card_filter_le_add_card_filter_gt_fin q
    have hth_q : m + q.val + 1 ≤ n + Lo.card := hthresh q
    omega

/-- For `n` cars on `n` spots, every car successfully parks under `classicalOutcome x` if and only
if `x` is a classical parking function (`Combinatorics.IsParkingFunction x`). -/
theorem forall_classicalOutcome_isSome_iff_isParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    (∀ i : Fin n, (classicalOutcome x i).isSome) ↔ IsParkingFunction x := by
  rw [forall_classicalOutcome_isSome_iff, isParkingFunction_iff]
  constructor
  · rintro ⟨_, h⟩ j
    have hj := h j
    omega
  · intro h
    refine ⟨le_rfl, fun j ↦ ?_⟩
    have hj := h j
    omega

/-- When `x : Fin n → Fin n` is a parking function, every spot `p : Fin n` is occupied by some car
under `classicalOutcome x`. -/
theorem exists_classicalOutcome_eq_some_of_isParkingFunction {n : ℕ} (x : Fin n → Fin n)
    (hx : IsParkingFunction x) (p : Fin n) :
    ∃ i : Fin n, classicalOutcome x i = some p := by
  have hall := (forall_classicalOutcome_isSome_iff_isParkingFunction x).mpr hx
  let f : Fin n → Fin n := fun i ↦ (classicalOutcome x i).get (hall i)
  have hf_eq : ∀ i : Fin n, classicalOutcome x i = some (f i) := fun i ↦
    (Option.some_get (hall i)).symm
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    classicalOutcome_injective_of_eq_some (hf_eq i₁) (by rw [h]; exact hf_eq i₂)
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hf_inj p
  exact ⟨i, hf_eq i⟩


/-- Every car succeeds in parking under `classicalOutcome x` if and only if `x` is a rectangular
`(m, n)`-parking function. -/
theorem forall_classicalOutcome_isSome_iff_isRectParkingFunction {m n : ℕ} (x : Fin m → Fin n) :
    (∀ i : Fin m, (classicalOutcome x i).isSome) ↔ IsRectParkingFunction x :=
  (forall_classicalOutcome_isSome_iff x).trans isRectParkingFunction_iff.symm

end PrefixThreshold

/-! ### Concrete sequential probing example -/

/-- On `Fin 3 → Fin 4`, the tuple `![3, 3, 2]` parks car `0` at `3`, fails at car `1` (`none`), and
subsequently parks car `2` at `2`. -/
theorem classicalOutcome_fin3_fin4_fail :
    classicalOutcome (![3, 3, 2] : Fin 3 → Fin 4) = ![some 3, none, some 2] := by
  funext i
  fin_cases i <;> decide

end Combinatorics
