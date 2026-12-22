module

public import PaperLib.Combinatorics.ParkingFunction.ParkingSequence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Parking Assortments and Spatial Order Permutations

This module develops the canonical theory of **parking assortments** for cars of varying positive
lengths `y : Fin n → ℕ` on a one-way street of total length `m = ∑ i, y i` (Chen, Harris,
Martínez Mori, Pabón-Cancel, and Sargent, 2022, *Permutation Invariant Parking Assortments*),
proved under standard Lean axioms.

Unlike parking sequences (`Combinatorics.IsParkingSequence`), which require a car of length `y i`
to park only at the single first unoccupied spot `p ≥ x i` and fail if that spot cannot
accommodate the entire car, a **parking assortment** allows each car `i : Fin n` to keep driving
forward from `x i` until it finds the smallest starting spot `p ≥ x i` such that `p + y i ≤ m`
and the entire block `carSpots p (y i) = [p, p + y i)` is unoccupied (`firstFittingSpot`).
Whenever all cars have positive lengths and succeed (`IsParkingAssortment y x`), the occupied
blocks partition `Fin (∑ i, y i)` and induce a unique left-to-right spatial order permutation
`parkingAssortOrderPerm hx : Equiv.Perm (Fin n)` extending `parkingSeqOrderPerm`.

## Main declarations

* **Single-step parking assortment rule**:
  `Combinatorics.firstFittingSpot`, `Combinatorics.firstFittingSpot_def`,
  `Combinatorics.firstFittingSpot_eq_some_iff`, `Combinatorics.firstFittingSpot_eq_none_iff`,
  `Combinatorics.firstFittingSpot_isSome_iff`, `Combinatorics.le_of_firstFittingSpot_eq_some`,
  `Combinatorics.add_le_of_firstFittingSpot_eq_some`,
  `Combinatorics.disjoint_of_firstFittingSpot_eq_some`,
  `Combinatorics.not_fit_of_firstFittingSpot_eq_some_of_lt`,
  `Combinatorics.firstFittingSpot_of_disjoint`,
  `Combinatorics.firstFittingSpot_eq_some_of_parkingSeqSpot?_eq_some`,
  `Combinatorics.firstFittingSpot_one`.
* **Sequential parking assortment simulation**:
  `Combinatorics.parkingAssortOccupiedPrefix`,
  `Combinatorics.parkingAssortOccupiedPrefix_zero`,
  `Combinatorics.parkingAssortOccupiedPrefix_succ`,
  `Combinatorics.parkingAssortOccupiedBefore`,
  `Combinatorics.parkingAssortOccupiedBefore_def`,
  `Combinatorics.parkingAssortOutcome`, `Combinatorics.parkingAssortOutcome_def`,
  `Combinatorics.mem_parkingAssortOccupiedBefore`,
  `Combinatorics.parkingAssortOccupiedBefore_eq_biUnion`,
  `Combinatorics.parkingAssortOutcome_eq_some_iff`,
  `Combinatorics.le_of_parkingAssortOutcome_eq_some`,
  `Combinatorics.add_le_of_parkingAssortOutcome_eq_some`,
  `Combinatorics.disjoint_carSpots_of_parkingAssortOutcome_eq_some`,
  `Combinatorics.pairwise_disjoint_carSpots_of_assort_eq_some`.
* **Parking assortment predicate, finset, and spatial order permutation**:
  `Combinatorics.IsParkingAssortment`, `Combinatorics.isParkingAssortment_def`,
  `Combinatorics.isParkingAssortment_iff`, `Combinatorics.IsParkingAssortment.pos`,
  `Combinatorics.IsParkingAssortment.isSome`,
  `Combinatorics.instDecidablePredIsParkingAssortment`,
  `Combinatorics.parkingAssortments`, `Combinatorics.parkingAssortments_def`,
  `Combinatorics.mem_parkingAssortments`,
  `Combinatorics.parkingAssortOrderPerm`,
  `Combinatorics.parkingAssortOrderPerm_strictMono`,
  `Combinatorics.parkingAssortOutcome_apply_parkingAssortOrderPerm`,
  `Combinatorics.parkingAssortOrderPerm_eq_iff`,
  `Combinatorics.parkingAssortOccupiedBefore_eq_biUnion_orderPerm`.
* **Parking-sequence bridge, unit-length specialization, and `Fin 3` witnesses**:
  `Combinatorics.parkingAssortOutcome_eq_parkingSeqOutcome_of_isParkingSequence`,
  `Combinatorics.IsParkingSequence.isParkingAssortment`,
  `Combinatorics.parkingSequences_subset_parkingAssortments`,
  `Combinatorics.parkingAssortOrderPerm_of_isParkingSequence`,
  `Combinatorics.isParkingAssortment_constOne_iff`,
  `Combinatorics.parkingAssortOrderPerm_constOne_symm`,
  `Combinatorics.isParkingAssortment_witness_fin3`,
  `Combinatorics.mem_parkingAssortments_witness_fin3`,
  `Combinatorics.parkingAssortOutcome_witness_fin3`,
  `Combinatorics.parkingAssortOrderPerm_witness_fin3`,
  `Combinatorics.parkingSequences_ssubset_parkingAssortments_fin3`.

## References

* Spencer J. Franks, Pamela E. Harris, Kimberly Harry, Jan Kretschmann, Megan Vance, *Counting
  Parking Sequences and Parking Assortments Through Permutations*, arXiv:2301.10830 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Single-step parking assortment rule -/

section SingleStep

/-- Single-step parking assortment rule for a car of length `len` preferring `pref : Fin m` given
occupied spots `occ : Finset (Fin m)`: returns `some p` where `p` is the smallest spot `p ≥ pref`
with `p.1 + len ≤ m` and `Disjoint (carSpots p len) occ`, or `none` if no such spot exists. -/
def firstFittingSpot {m : ℕ} (occ : Finset (Fin m)) (len : ℕ) (pref : Fin m) :
    Option (Fin m) :=
  if h : (Finset.univ.filter fun p : Fin m ↦
      pref ≤ p ∧ p.val + len ≤ m ∧ Disjoint (carSpots p len) occ).Nonempty then
    some ((Finset.univ.filter fun p : Fin m ↦
      pref ≤ p ∧ p.val + len ≤ m ∧ Disjoint (carSpots p len) occ).min' h)
  else
    none

/-- Definitional unfolding of `Combinatorics.firstFittingSpot`. -/
theorem firstFittingSpot_def {m : ℕ} (occ : Finset (Fin m)) (len : ℕ) (pref : Fin m) :
    firstFittingSpot occ len pref =
      if h : (Finset.univ.filter fun p : Fin m ↦
          pref ≤ p ∧ p.val + len ≤ m ∧ Disjoint (carSpots p len) occ).Nonempty then
        some ((Finset.univ.filter fun p : Fin m ↦
          pref ≤ p ∧ p.val + len ≤ m ∧ Disjoint (carSpots p len) occ).min' h)
      else
        none := by
  rfl

/-- `firstFittingSpot occ len pref = some p` if and only if `pref ≤ p`, `p.1 + len ≤ m`,
`Disjoint (carSpots p len) occ`, and no earlier spot `q ∈ [pref, p)` fits a block of length
`len` disjoint from `occ`. -/
theorem firstFittingSpot_eq_some_iff {m : ℕ} {occ : Finset (Fin m)} {len : ℕ}
    {pref p : Fin m} :
    firstFittingSpot occ len pref = some p ↔
      pref ≤ p ∧ p.val + len ≤ m ∧ Disjoint (carSpots p len) occ ∧
        ∀ q : Fin m, pref ≤ q → q < p → ¬ (q.val + len ≤ m ∧ Disjoint (carSpots q len) occ) := by
  rw [firstFittingSpot_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := Finset.min'_mem _ h
      obtain ⟨hpref, hbd, hdisj⟩ := (Finset.mem_filter.mp hmem).2
      refine ⟨hpref, hbd, hdisj, fun q hqp hqlt ⟨hqbd, hqdisj⟩ ↦ ?_⟩
      have hq : q ∈ Finset.univ.filter fun r : Fin m ↦
          pref ≤ r ∧ r.val + len ≤ m ∧ Disjoint (carSpots r len) occ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp, hqbd, hqdisj⟩
      exact not_lt_of_ge (Finset.min'_le _ q hq) hqlt
    · rintro ⟨hpref, hbd, hdisj, hprev⟩
      have hp : p ∈ Finset.univ.filter fun r : Fin m ↦
          pref ≤ r ∧ r.val + len ≤ m ∧ Disjoint (carSpots r len) occ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpref, hbd, hdisj⟩
      refine le_antisymm (Finset.min'_le _ p hp) ?_
      have hmin := Finset.min'_mem _ h
      obtain ⟨hm_pref, hm_bd, hm_disj⟩ := (Finset.mem_filter.mp hmin).2
      by_contra hlt
      exact hprev _ hm_pref (lt_of_not_ge hlt) ⟨hm_bd, hm_disj⟩
  · simp only [false_iff]
    rintro ⟨hpref, hbd, hdisj, _⟩
    exact h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpref, hbd, hdisj⟩⟩

/-- `firstFittingSpot occ len pref = none` if and only if no spot `q ≥ pref` satisfies both
`q.1 + len ≤ m` and `Disjoint (carSpots q len) occ`. -/
theorem firstFittingSpot_eq_none_iff {m : ℕ} {occ : Finset (Fin m)} {len : ℕ} {pref : Fin m} :
    firstFittingSpot occ len pref = none ↔
      ∀ q : Fin m, pref ≤ q → ¬ (q.val + len ≤ m ∧ Disjoint (carSpots q len) occ) := by
  rw [firstFittingSpot_def]
  split_ifs with h
  · simp only [false_iff]
    intro hall
    obtain ⟨q, hq⟩ := h
    obtain ⟨hqp, hqbd, hqdisj⟩ := (Finset.mem_filter.mp hq).2
    exact hall q hqp ⟨hqbd, hqdisj⟩
  · simp only [true_iff]
    intro q hqp ⟨hqbd, hqdisj⟩
    exact h ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp, hqbd, hqdisj⟩⟩

/-- `(firstFittingSpot occ len pref).isSome` holds if and only if some spot `p ≥ pref` satisfies
`p.1 + len ≤ m` and `Disjoint (carSpots p len) occ`. -/
theorem firstFittingSpot_isSome_iff {m : ℕ} {occ : Finset (Fin m)} {len : ℕ} {pref : Fin m} :
    (firstFittingSpot occ len pref).isSome ↔
      ∃ p : Fin m, pref ≤ p ∧ p.val + len ≤ m ∧ Disjoint (carSpots p len) occ := by
  rw [firstFittingSpot_def]
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨p, hp⟩ := h
    exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨p, hpref, hbd, hdisj⟩
    exact h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpref, hbd, hdisj⟩⟩

/-- Any spot returned by `firstFittingSpot occ len pref` is at least `pref`. -/
theorem le_of_firstFittingSpot_eq_some {m : ℕ} {occ : Finset (Fin m)} {len : ℕ}
    {pref p : Fin m} (h : firstFittingSpot occ len pref = some p) : pref ≤ p :=
  (firstFittingSpot_eq_some_iff.mp h).1

/-- Any spot returned by `firstFittingSpot occ len pref` satisfies `p.1 + len ≤ m`. -/
theorem add_le_of_firstFittingSpot_eq_some {m : ℕ} {occ : Finset (Fin m)} {len : ℕ}
    {pref p : Fin m} (h : firstFittingSpot occ len pref = some p) : p.val + len ≤ m :=
  (firstFittingSpot_eq_some_iff.mp h).2.1

/-- The block `carSpots p len` placed by `firstFittingSpot occ len pref = some p` is disjoint from
`occ`. -/
theorem disjoint_of_firstFittingSpot_eq_some {m : ℕ} {occ : Finset (Fin m)} {len : ℕ}
    {pref p : Fin m} (h : firstFittingSpot occ len pref = some p) :
    Disjoint (carSpots p len) occ :=
  (firstFittingSpot_eq_some_iff.mp h).2.2.1

/-- No spot `q` with `pref ≤ q < p` fits a block of length `len` disjoint from `occ` when
`firstFittingSpot occ len pref = some p`. -/
theorem not_fit_of_firstFittingSpot_eq_some_of_lt {m : ℕ} {occ : Finset (Fin m)} {len : ℕ}
    {pref p q : Fin m} (h : firstFittingSpot occ len pref = some p) (hpq : pref ≤ q)
    (hqp : q < p) : ¬ (q.val + len ≤ m ∧ Disjoint (carSpots q len) occ) :=
  (firstFittingSpot_eq_some_iff.mp h).2.2.2 q hpq hqp

/-- If the preferred block `carSpots pref len` fits within `m` and is disjoint from `occ`, then
`firstFittingSpot occ len pref` returns `some pref`. -/
theorem firstFittingSpot_of_disjoint {m : ℕ} {occ : Finset (Fin m)} {len : ℕ} {pref : Fin m}
    (hbd : pref.val + len ≤ m) (hdisj : Disjoint (carSpots pref len) occ) :
    firstFittingSpot occ len pref = some pref :=
  firstFittingSpot_eq_some_iff.mpr
    ⟨le_rfl, hbd, hdisj, fun _ hge hlt _ ↦ absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)⟩

/-- Whenever a positive-length car succeeds under the parking-sequence step
`parkingSeqSpot? occ len pref = some p`, the parking-assortment step agrees and yields `some p`.
-/
theorem firstFittingSpot_eq_some_of_parkingSeqSpot?_eq_some {m : ℕ} {occ : Finset (Fin m)}
    {len : ℕ} (hlen : 0 < len) {pref p : Fin m} (h : parkingSeqSpot? occ len pref = some p) :
    firstFittingSpot occ len pref = some p := by
  obtain ⟨hpref, hp_not, hprev, hbd, hdisj⟩ := parkingSeqSpot?_eq_some_iff_full.mp h
  refine firstFittingSpot_eq_some_iff.mpr ⟨hpref, hbd, hdisj, fun q hqp hqlt ⟨_, hqdisj⟩ ↦ ?_⟩
  have hqocc : q ∈ occ := hprev q hqp hqlt
  have hqself : q ∈ carSpots q len := mem_carSpots_self hlen
  exact Finset.disjoint_left.mp hqdisj hqself hqocc

private lemma carSpots_one {m : ℕ} (p : Fin m) : carSpots p 1 = {p} := by
  ext s
  simp only [mem_carSpots, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- For unit car length `len = 1`, `firstFittingSpot occ 1 pref` coincides with classical
linear probing `firstAvailableSpot occ pref`. -/
theorem firstFittingSpot_one {m : ℕ} (occ : Finset (Fin m)) (pref : Fin m) :
    firstFittingSpot occ 1 pref = firstAvailableSpot occ pref := by
  cases h : firstAvailableSpot occ pref with
  | none =>
    rw [firstFittingSpot_eq_none_iff]
    intro q hqp ⟨_, hqdisj⟩
    have hqocc : q ∈ occ := (firstAvailableSpot_eq_none_iff.mp h) q hqp
    exact Finset.disjoint_left.mp hqdisj (mem_carSpots_self Nat.zero_lt_one) hqocc
  | some p =>
    obtain ⟨hpref, hp_not, hprev⟩ := firstAvailableSpot_eq_some_iff.mp h
    refine firstFittingSpot_eq_some_iff.mpr ⟨hpref, p.isLt, ?_, fun q hqp hqlt ⟨_, hqdisj⟩ ↦ ?_⟩
    · rw [carSpots_one, Finset.disjoint_singleton_left]
      exact hp_not
    · exact Finset.disjoint_left.mp hqdisj (mem_carSpots_self Nat.zero_lt_one) (hprev q hqp hqlt)

end SingleStep

/-! ### Sequential parking assortment simulation -/

section SequentialSimulation

/-- Set of spots occupied after the first `t` cars (`0 ≤ t`) have sequentially attempted to park
under the parking assortment rule with car lengths `y : Fin n → ℕ` and preferences
`x : Fin n → Fin (∑ i, y i)`. -/
def parkingAssortOccupiedPrefix {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) :
    ℕ → Finset (Fin (∑ i, y i))
  | 0 => ∅
  | t + 1 =>
    if ht : t < n then
      parkingAssortOccupiedPrefix y x t ∪
        (firstFittingSpot (parkingAssortOccupiedPrefix y x t) (y ⟨t, ht⟩)
          (x ⟨t, ht⟩)).elim ∅ fun p ↦ carSpots p (y ⟨t, ht⟩)
    else
      parkingAssortOccupiedPrefix y x t

/-- Base case of `Combinatorics.parkingAssortOccupiedPrefix` at `t = 0`. -/
@[simp, grind =]
theorem parkingAssortOccupiedPrefix_zero {n : ℕ} (y : Fin n → ℕ)
    (x : Fin n → Fin (∑ i, y i)) :
    parkingAssortOccupiedPrefix y x 0 = ∅ := by
  rfl

/-- Recursive step of `Combinatorics.parkingAssortOccupiedPrefix` at `t + 1`. -/
theorem parkingAssortOccupiedPrefix_succ {n : ℕ} (y : Fin n → ℕ)
    (x : Fin n → Fin (∑ i, y i)) (t : ℕ) :
    parkingAssortOccupiedPrefix y x (t + 1) =
      if ht : t < n then
        parkingAssortOccupiedPrefix y x t ∪
          (firstFittingSpot (parkingAssortOccupiedPrefix y x t) (y ⟨t, ht⟩)
            (x ⟨t, ht⟩)).elim ∅ fun p ↦ carSpots p (y ⟨t, ht⟩)
      else
        parkingAssortOccupiedPrefix y x t := by
  rfl

/-- The finset of spots already occupied by cars `k < i` before car `i` attempts to park under
the parking assortment rule. -/
def parkingAssortOccupiedBefore {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i))
    (i : Fin n) : Finset (Fin (∑ i, y i)) :=
  parkingAssortOccupiedPrefix y x i.val

/-- Definitional unfolding of `Combinatorics.parkingAssortOccupiedBefore`. -/
theorem parkingAssortOccupiedBefore_def {n : ℕ} (y : Fin n → ℕ)
    (x : Fin n → Fin (∑ i, y i)) (i : Fin n) :
    parkingAssortOccupiedBefore y x i = parkingAssortOccupiedPrefix y x i.val := by
  rfl

/-- Sequential parking assortment outcome for car `i : Fin n` with car lengths `y` and
preferences `x`. -/
def parkingAssortOutcome {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) (i : Fin n) :
    Option (Fin (∑ i, y i)) :=
  firstFittingSpot (parkingAssortOccupiedBefore y x i) (y i) (x i)

/-- Definitional unfolding of `Combinatorics.parkingAssortOutcome`. -/
theorem parkingAssortOutcome_def {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i))
    (i : Fin n) :
    parkingAssortOutcome y x i =
      firstFittingSpot (parkingAssortOccupiedBefore y x i) (y i) (x i) := by
  rfl

private lemma mem_option_elim_carSpots {n : ℕ} (y : Fin n → ℕ) {k : Fin n}
    {o : Option (Fin (∑ i, y i))} {s : Fin (∑ i, y i)} :
    s ∈ o.elim (∅ : Finset (Fin (∑ i, y i))) (fun p ↦ carSpots p (y k)) ↔
      ∃ p : Fin (∑ i, y i), o = some p ∧ s ∈ carSpots p (y k) := by
  cases o with
  | none => simp
  | some q =>
    simp only [Option.elim_some, Option.some.injEq]
    exact ⟨fun hs ↦ ⟨q, rfl, hs⟩, fun ⟨p, hp, hs⟩ ↦ hp ▸ hs⟩

private lemma mem_parkingAssortOccupiedPrefix_of_le {n : ℕ} (y : Fin n → ℕ)
    (x : Fin n → Fin (∑ i, y i)) {t : ℕ} (ht : t ≤ n) {s : Fin (∑ i, y i)} :
    s ∈ parkingAssortOccupiedPrefix y x t ↔
      ∃ k : Fin n, k.val < t ∧ ∃ p : Fin (∑ i, y i),
        parkingAssortOutcome y x k = some p ∧ s ∈ carSpots p (y k) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have htm : t < n := Nat.lt_of_succ_le ht
    rw [parkingAssortOccupiedPrefix_succ]
    simp only [htm, ↓reduceDIte, Finset.mem_union, ih (le_of_lt htm)]
    have hstep :
        firstFittingSpot (parkingAssortOccupiedPrefix y x t) (y ⟨t, htm⟩) (x ⟨t, htm⟩) =
          parkingAssortOutcome y x ⟨t, htm⟩ := by
      rfl
    rw [hstep, mem_option_elim_carSpots]
    constructor
    · rintro (⟨k, hkt, p, hkp, hsp⟩ | ⟨p, htp, hsp⟩)
      · exact ⟨k, Nat.lt_succ_of_lt hkt, p, hkp, hsp⟩
      · exact ⟨⟨t, htm⟩, Nat.lt_succ_self t, p, htp, hsp⟩
    · rintro ⟨k, hkt, p, hkp, hsp⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkt) with hlt | heq
      · exact Or.inl ⟨k, hlt, p, hkp, hsp⟩
      · have hkeq : k = ⟨t, htm⟩ := Fin.ext heq
        subst hkeq
        exact Or.inr ⟨p, hkp, hsp⟩

/-- A spot `s` lies in `parkingAssortOccupiedBefore y x i` if and only if some earlier car `k < i`
parked at a spot `p` whose block `carSpots p (y k)` contains `s`. -/
@[simp, grind =]
theorem mem_parkingAssortOccupiedBefore {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    {i : Fin n} {s : Fin (∑ i, y i)} :
    s ∈ parkingAssortOccupiedBefore y x i ↔
      ∃ k : Fin n, k < i ∧ ∃ p : Fin (∑ i, y i),
        parkingAssortOutcome y x k = some p ∧ s ∈ carSpots p (y k) :=
  mem_parkingAssortOccupiedPrefix_of_le y x (le_of_lt i.isLt)

/-- `parkingAssortOccupiedBefore y x i` is the union of the spot blocks occupied by cars `k < i`.
-/
theorem parkingAssortOccupiedBefore_eq_biUnion {n : ℕ} (y : Fin n → ℕ)
    (x : Fin n → Fin (∑ i, y i)) (i : Fin n) :
    parkingAssortOccupiedBefore y x i =
      (Finset.Iio i).biUnion fun k ↦
        (parkingAssortOutcome y x k).elim ∅ fun p ↦ carSpots p (y k) := by
  ext s
  simp only [mem_parkingAssortOccupiedBefore, Finset.mem_biUnion, Finset.mem_Iio,
    mem_option_elim_carSpots]

/-- Pointwise characterization of `parkingAssortOutcome y x i = some p`. -/
theorem parkingAssortOutcome_eq_some_iff {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    {i : Fin n} {p : Fin (∑ i, y i)} :
    parkingAssortOutcome y x i = some p ↔
      x i ≤ p ∧ p.val + y i ≤ ∑ j, y j ∧
        Disjoint (carSpots p (y i)) (parkingAssortOccupiedBefore y x i) ∧
        ∀ q : Fin (∑ i, y i), x i ≤ q → q < p →
          ¬ (q.val + y i ≤ ∑ j, y j ∧
            Disjoint (carSpots q (y i)) (parkingAssortOccupiedBefore y x i)) := by
  rw [parkingAssortOutcome_def, firstFittingSpot_eq_some_iff]

/-- If car `i` parks at spot `p` under `parkingAssortOutcome`, then `x i ≤ p`. -/
theorem le_of_parkingAssortOutcome_eq_some {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    {i : Fin n} {p : Fin (∑ i, y i)} (h : parkingAssortOutcome y x i = some p) : x i ≤ p :=
  (parkingAssortOutcome_eq_some_iff.mp h).1

/-- If car `i` parks at spot `p` under `parkingAssortOutcome`, then `p.1 + y i ≤ ∑ j, y j`. -/
theorem add_le_of_parkingAssortOutcome_eq_some {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} {i : Fin n} {p : Fin (∑ i, y i)}
    (h : parkingAssortOutcome y x i = some p) : p.val + y i ≤ ∑ j, y j :=
  (parkingAssortOutcome_eq_some_iff.mp h).2.1

/-- If car `i` parks at spot `p` under `parkingAssortOutcome`, then its block `carSpots p (y i)`
is disjoint from `parkingAssortOccupiedBefore y x i`. -/
theorem disjoint_carSpots_of_parkingAssortOutcome_eq_some {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} {i : Fin n} {p : Fin (∑ i, y i)}
    (h : parkingAssortOutcome y x i = some p) :
    Disjoint (carSpots p (y i)) (parkingAssortOccupiedBefore y x i) :=
  (parkingAssortOutcome_eq_some_iff.mp h).2.2.1

/-- Distinct cars that successfully park under `parkingAssortOutcome` occupy pairwise disjoint
spot blocks. -/
theorem pairwise_disjoint_carSpots_of_assort_eq_some {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} {i j : Fin n} {pᵢ pⱼ : Fin (∑ i, y i)} (hij : i ≠ j)
    (hi : parkingAssortOutcome y x i = some pᵢ) (hj : parkingAssortOutcome y x j = some pⱼ) :
    Disjoint (carSpots pᵢ (y i)) (carSpots pⱼ (y j)) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hsub : carSpots pᵢ (y i) ⊆ parkingAssortOccupiedBefore y x j := fun s hs ↦
      mem_parkingAssortOccupiedBefore.mpr ⟨i, hlt, pᵢ, hi, hs⟩
    exact (Finset.disjoint_of_subset_right hsub
      (disjoint_carSpots_of_parkingAssortOutcome_eq_some hj)).symm
  · exact absurd rfl hij
  · have hsub : carSpots pⱼ (y j) ⊆ parkingAssortOccupiedBefore y x i := fun s hs ↦
      mem_parkingAssortOccupiedBefore.mpr ⟨j, hgt, pⱼ, hj, hs⟩
    exact Finset.disjoint_of_subset_right hsub
      (disjoint_carSpots_of_parkingAssortOutcome_eq_some hi)

end SequentialSimulation

/-! ### Parking assortment predicate, finset, and spatial order permutation -/

section OrderPermutation

/-- A preference tuple `x : Fin n → Fin (∑ i, y i)` is a *parking assortment* for car lengths
`y : Fin n → ℕ` if every car has positive length (`0 < y i`) and succeeds in parking under
`parkingAssortOutcome y x`. -/
def IsParkingAssortment {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) : Prop :=
  (∀ i : Fin n, 0 < y i) ∧ ∀ i : Fin n, (parkingAssortOutcome y x i).isSome

/-- Definitional unfolding of `Combinatorics.IsParkingAssortment`. -/
theorem isParkingAssortment_def {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) :
    IsParkingAssortment y x =
      ((∀ i : Fin n, 0 < y i) ∧ ∀ i : Fin n, (parkingAssortOutcome y x i).isSome) := by
  rfl

/-- Characterization of `Combinatorics.IsParkingAssortment`. -/
theorem isParkingAssortment_iff {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)} :
    IsParkingAssortment y x ↔
      (∀ i : Fin n, 0 < y i) ∧ ∀ i : Fin n, (parkingAssortOutcome y x i).isSome := by
  rfl

/-- Positivity of car lengths extracted from `Combinatorics.IsParkingAssortment`. -/
theorem IsParkingAssortment.pos {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingAssortment y x) (i : Fin n) : 0 < y i :=
  (isParkingAssortment_iff.mp hx).1 i

/-- Successful parking of every car extracted from `Combinatorics.IsParkingAssortment`. -/
theorem IsParkingAssortment.isSome {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingAssortment y x) (i : Fin n) : (parkingAssortOutcome y x i).isSome :=
  (isParkingAssortment_iff.mp hx).2 i

/-- Decidability instance for `Combinatorics.IsParkingAssortment`. -/
instance instDecidablePredIsParkingAssortment {n : ℕ} (y : Fin n → ℕ) :
    DecidablePred (IsParkingAssortment y) :=
  fun x ↦ decidable_of_iff
    ((∀ i : Fin n, 0 < y i) ∧ ∀ i : Fin n, (parkingAssortOutcome y x i).isSome)
    isParkingAssortment_iff.symm

/-- The finset of all parking assortments for car lengths `y : Fin n → ℕ`. -/
def parkingAssortments {n : ℕ} (y : Fin n → ℕ) : Finset (Fin n → Fin (∑ i, y i)) :=
  Finset.univ.filter (IsParkingAssortment y)

/-- Definitional unfolding of `Combinatorics.parkingAssortments`. -/
theorem parkingAssortments_def {n : ℕ} (y : Fin n → ℕ) :
    parkingAssortments y = Finset.univ.filter (IsParkingAssortment y) := by
  rfl

/-- Membership characterization for `Combinatorics.parkingAssortments`. -/
@[simp, grind =]
theorem mem_parkingAssortments {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)} :
    x ∈ parkingAssortments y ↔ IsParkingAssortment y x := by
  simp [parkingAssortments_def]

private lemma pairwise_carSpots_of_isParkingAssortment {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingAssortment y x) :
    Pairwise fun i j ↦
      Disjoint (carSpots ((parkingAssortOutcome y x i).get (hx.isSome i)) (y i))
        (carSpots ((parkingAssortOutcome y x j).get (hx.isSome j)) (y j)) :=
  fun _ _ hij ↦ pairwise_disjoint_carSpots_of_assort_eq_some hij
    (Option.some_get _).symm (Option.some_get _).symm

/-- The unique spatial order permutation `σ : Equiv.Perm (Fin n)` of a parking assortment
`x : Fin n → Fin (∑ i, y i)`: `σ j` is the index of the `j`-th car from left to right along the
street. -/
def parkingAssortOrderPerm {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingAssortment y x) : Equiv.Perm (Fin n) :=
  disjointBlocksPerm y hx.pos rfl
    (fun i ↦ (parkingAssortOutcome y x i).get (hx.isSome i))
    (fun i ↦ add_le_of_parkingAssortOutcome_eq_some (Option.some_get (hx.isSome i)).symm)
    (pairwise_carSpots_of_isParkingAssortment hx)

private lemma parkingAssortOrderPerm_def {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingAssortment y x) :
    parkingAssortOrderPerm hx =
      disjointBlocksPerm y hx.pos rfl
        (fun i ↦ (parkingAssortOutcome y x i).get (hx.isSome i))
        (fun i ↦ add_le_of_parkingAssortOutcome_eq_some (Option.some_get (hx.isSome i)).symm)
        (pairwise_carSpots_of_isParkingAssortment hx) := by
  rfl

/-- `parkingAssortOrderPerm hx` orders the final parking positions strictly increasingly from
left to right. -/
theorem parkingAssortOrderPerm_strictMono {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingAssortment y x) :
    StrictMono fun j ↦
      (parkingAssortOutcome y x (parkingAssortOrderPerm hx j)).get
        (hx.isSome (parkingAssortOrderPerm hx j)) :=
  disjointBlocksPerm_strictMono y hx.pos rfl
    (fun i ↦ (parkingAssortOutcome y x i).get (hx.isSome i))
    (fun i ↦ add_le_of_parkingAssortOutcome_eq_some (Option.some_get (hx.isSome i)).symm)
    (pairwise_carSpots_of_isParkingAssortment hx)

/-- Under `σ = parkingAssortOrderPerm hx`, car `σ j` parks at the cumulative length
`∑ k ∈ Finset.Iio j, y (σ k)`. -/
theorem parkingAssortOutcome_apply_parkingAssortOrderPerm {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingAssortment y x) (j : Fin n) :
    (parkingAssortOutcome y x (parkingAssortOrderPerm hx j)).map Fin.val =
      some (∑ k ∈ Finset.Iio j, y (parkingAssortOrderPerm hx k)) := by
  have hval := val_apply_disjointBlocksPerm y hx.pos rfl
    (fun i ↦ (parkingAssortOutcome y x i).get (hx.isSome i))
    (fun i ↦ add_le_of_parkingAssortOutcome_eq_some (Option.some_get (hx.isSome i)).symm)
    (pairwise_carSpots_of_isParkingAssortment hx)
    j
  rw [← parkingAssortOrderPerm_def hx] at hval
  have hget :
      parkingAssortOutcome y x (parkingAssortOrderPerm hx j) =
        some ((parkingAssortOutcome y x (parkingAssortOrderPerm hx j)).get
          (hx.isSome (parkingAssortOrderPerm hx j))) :=
    (Option.some_get _).symm
  rw [hget, Option.map_some]
  exact congrArg some hval

/-- Uniqueness characterization of `parkingAssortOrderPerm hx`: `parkingAssortOrderPerm hx = σ` if
and only if each car `σ j` parks at `∑ k ∈ Finset.Iio j, y (σ k)`. -/
theorem parkingAssortOrderPerm_eq_iff {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingAssortment y x) (σ : Equiv.Perm (Fin n)) :
    parkingAssortOrderPerm hx = σ ↔
      ∀ j : Fin n,
        (parkingAssortOutcome y x (σ j)).map Fin.val =
          some (∑ k ∈ Finset.Iio j, y (σ k)) := by
  rw [parkingAssortOrderPerm_def hx, disjointBlocksPerm_eq_iff]
  refine forall_congr' fun j ↦ ?_
  have hget :
      parkingAssortOutcome y x (σ j) =
        some ((parkingAssortOutcome y x (σ j)).get (hx.isSome (σ j))) :=
    (Option.some_get _).symm
  conv_rhs => rw [hget, Option.map_some, Option.some.injEq]

/-- For a parking assortment `x`, the spots occupied before car `i` are the disjoint union of the
blocks `carSpots` of all spatial positions `j` with `parkingAssortOrderPerm hx j < i`. -/
theorem parkingAssortOccupiedBefore_eq_biUnion_orderPerm {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingAssortment y x) (i : Fin n) :
    parkingAssortOccupiedBefore y x i =
      (Finset.univ.filter fun j : Fin n ↦ parkingAssortOrderPerm hx j < i).biUnion fun j ↦
        carSpots
          ⟨∑ r ∈ Finset.Iio j, y (parkingAssortOrderPerm hx r),
            sum_Iio_lt_sum hx.pos (parkingAssortOrderPerm hx) j⟩
          (y (parkingAssortOrderPerm hx j)) := by
  let σ := parkingAssortOrderPerm hx
  rw [parkingAssortOccupiedBefore_eq_biUnion]
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_option_elim_carSpots]
  constructor
  · rintro ⟨k, hki, p, hkp, hsp⟩
    refine ⟨σ.symm k, by simpa [σ] using hki, ?_⟩
    have hval := parkingAssortOutcome_apply_parkingAssortOrderPerm hx (σ.symm k)
    have hσk : σ (σ.symm k) = k := σ.apply_symm_apply k
    have hkp' : parkingAssortOutcome y x (σ (σ.symm k)) = some p := by
      simpa only [hσk] using hkp
    rw [hkp', Option.map_some, Option.some.injEq] at hval
    have hp_eq :
        p = ⟨∑ r ∈ Finset.Iio (σ.symm k), y (σ r), sum_Iio_lt_sum hx.pos σ (σ.symm k)⟩ :=
      Fin.ext hval
    rw [hσk]
    exact hp_eq ▸ hsp
  · rintro ⟨j, hji, hs⟩
    let p : Fin (∑ r, y r) :=
      ⟨∑ r ∈ Finset.Iio j, y (σ r), sum_Iio_lt_sum hx.pos σ j⟩
    have hget :
        parkingAssortOutcome y x (σ j) =
          some ((parkingAssortOutcome y x (σ j)).get (hx.isSome _)) :=
      (Option.some_get _).symm
    have hval := parkingAssortOutcome_apply_parkingAssortOrderPerm hx j
    rw [hget, Option.map_some, Option.some.injEq] at hval
    have hpeq : (parkingAssortOutcome y x (σ j)).get (hx.isSome _) = p := Fin.ext hval
    exact ⟨σ j, hji, p, hpeq ▸ hget, hs⟩

end OrderPermutation

/-! ### Parking-sequence and unit-length bridges with `Fin 3` witnesses -/

section Bridges

private lemma parkingAssortOutcome_eq_parkingSeqOutcome_aux {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingSequence y x) :
    ∀ t : ℕ, ∀ ht : t < n,
      parkingAssortOutcome y x ⟨t, ht⟩ = parkingSeqOutcome y x ⟨t, ht⟩ := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    let i : Fin n := ⟨t, ht⟩
    have hocc : parkingAssortOccupiedBefore y x i = parkingSeqOccupiedBefore y x i := by
      ext s
      simp only [mem_parkingAssortOccupiedBefore, mem_parkingSeqOccupiedBefore]
      constructor
      · rintro ⟨k, hki, p, hkp, hsp⟩
        have hkeq := ih k.val hki k.isLt
        exact ⟨k, hki, p, hkeq ▸ hkp, hsp⟩
      · rintro ⟨k, hki, p, hkp, hsp⟩
        have hkeq := ih k.val hki k.isLt
        exact ⟨k, hki, p, hkeq.symm ▸ hkp, hsp⟩
    let p := (parkingSeqOutcome y x i).get (hx.isSome i)
    have hseq : parkingSeqOutcome y x i = some p := (Option.some_get (hx.isSome i)).symm
    have hseq' : parkingSeqSpot? (parkingSeqOccupiedBefore y x i) (y i) (x i) = some p := by
      rw [← parkingSeqOutcome_def]
      exact hseq
    have hassort : firstFittingSpot (parkingSeqOccupiedBefore y x i) (y i) (x i) = some p :=
      firstFittingSpot_eq_some_of_parkingSeqSpot?_eq_some (hx.pos i) hseq'
    rw [parkingAssortOutcome_def, hocc, hassort, hseq]

/-- Every parking sequence `x` has identical parking assortment and parking sequence outcomes. -/
theorem parkingAssortOutcome_eq_parkingSeqOutcome_of_isParkingSequence {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingSequence y x) :
    parkingAssortOutcome y x = parkingSeqOutcome y x := by
  funext i
  exact parkingAssortOutcome_eq_parkingSeqOutcome_aux hx i.val i.isLt

/-- Every parking sequence is a parking assortment. -/
theorem IsParkingSequence.isParkingAssortment {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingSequence y x) :
    IsParkingAssortment y x := by
  refine ⟨hx.pos, fun i ↦ ?_⟩
  rw [parkingAssortOutcome_eq_parkingSeqOutcome_of_isParkingSequence hx]
  exact hx.isSome i

/-- The finset of parking sequences for `y` is contained in the finset of parking assortments for
`y`. -/
theorem parkingSequences_subset_parkingAssortments {n : ℕ} (y : Fin n → ℕ) :
    parkingSequences y ⊆ parkingAssortments y := fun _ hx ↦
  mem_parkingAssortments.mpr (mem_parkingSequences.mp hx).isParkingAssortment

/-- For any parking sequence `x`, its spatial order permutation as a parking assortment equals
`parkingSeqOrderPerm hx`. -/
theorem parkingAssortOrderPerm_of_isParkingSequence {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingSequence y x) :
    parkingAssortOrderPerm hx.isParkingAssortment = parkingSeqOrderPerm hx := by
  refine (parkingAssortOrderPerm_eq_iff hx.isParkingAssortment (parkingSeqOrderPerm hx)).mpr
    fun j ↦ ?_
  rw [parkingAssortOutcome_eq_parkingSeqOutcome_of_isParkingSequence hx]
  exact parkingSeqOutcome_apply_parkingSeqOrderPerm hx j

private lemma firstAvailableSpot_cast {m n : ℕ} (hmn : m = n) (occ : Finset (Fin m))
    (pref : Fin m) :
    (firstAvailableSpot occ pref).map (Fin.cast hmn) =
      firstAvailableSpot (occ.map (Fin.castOrderIso hmn).toEquiv.toEmbedding)
        (Fin.cast hmn pref) := by
  subst hmn
  simp

private lemma parkingAssortOutcome_constOne_aux {n : ℕ}
    (x : Fin n → Fin (∑ _ : Fin n, 1)) :
    ∀ t : ℕ, ∀ ht : t < n,
      (parkingAssortOutcome (fun _ : Fin n ↦ 1) x ⟨t, ht⟩).map (Fin.cast (by simp)) =
        classicalOutcome (castUnitPref x) ⟨t, ht⟩ := by
  have hsum : (∑ _ : Fin n, 1) = n := by simp
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    let i : Fin n := ⟨t, ht⟩
    have hocc :
        classicalOccupiedBefore (castUnitPref x) i =
          (parkingAssortOccupiedBefore (fun _ : Fin n ↦ 1) x i).map
            (Fin.castOrderIso hsum).toEquiv.toEmbedding := by
      ext p
      simp only [mem_classicalOccupiedBefore, Finset.mem_map, mem_parkingAssortOccupiedBefore,
        RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk, Fin.castOrderIso_apply]
      constructor
      · rintro ⟨k, hkt, hkp⟩
        have hih := ih k.val hkt k.isLt
        rw [← hih] at hkp
        obtain ⟨q, hkq, rfl⟩ := Option.map_eq_some_iff.mp hkp
        exact ⟨q, ⟨k, hkt, q, hkq, mem_carSpots_self Nat.zero_lt_one⟩, rfl⟩
      · rintro ⟨s, ⟨k, hkt, q, hkq, hsq⟩, rfl⟩
        rw [carSpots_one, Finset.mem_singleton] at hsq
        subst hsq
        have hih := ih k.val hkt k.isLt
        refine ⟨k, hkt, ?_⟩
        rw [← hih, hkq, Option.map_some]
    rw [parkingAssortOutcome_def, firstFittingSpot_one, classicalOutcome_eq_firstAvailableSpot,
      hocc]
    have hfas := firstAvailableSpot_cast hsum
      (parkingAssortOccupiedBefore (fun _ : Fin n ↦ 1) x i) (x i)
    simpa [castUnitPref_apply] using hfas

private lemma parkingAssortOutcome_constOne {n : ℕ}
    (x : Fin n → Fin (∑ _ : Fin n, 1)) (i : Fin n) :
    (parkingAssortOutcome (fun _ : Fin n ↦ 1) x i).map (Fin.cast (by simp)) =
      classicalOutcome (castUnitPref x) i :=
  parkingAssortOutcome_constOne_aux x i.val i.isLt

/-- For unit car lengths `y = fun _ ↦ 1`, `x` is a parking assortment if and only if
`castUnitPref x` is a classical parking function. -/
theorem isParkingAssortment_constOne_iff {n : ℕ} (x : Fin n → Fin (∑ _ : Fin n, 1)) :
    IsParkingAssortment (fun _ : Fin n ↦ 1) x ↔ IsParkingFunction (castUnitPref x) := by
  rw [isParkingAssortment_iff, ← forall_classicalOutcome_isSome_iff_isParkingFunction]
  simp only [Nat.zero_lt_one, implies_true, true_and]
  refine forall_congr' fun i ↦ ?_
  rw [← parkingAssortOutcome_constOne x i, Option.isSome_map]

/-- For unit car lengths `y = fun _ ↦ 1`, the inverse of the spatial order permutation
`parkingAssortOrderPerm hx` equals the classical outcome permutation
`parkingOutcomePerm (castUnitPref x) hx'`. -/
theorem parkingAssortOrderPerm_constOne_symm {n : ℕ} {x : Fin n → Fin (∑ _ : Fin n, 1)}
    (hx : IsParkingAssortment (fun _ : Fin n ↦ 1) x) :
    (parkingAssortOrderPerm hx).symm =
      parkingOutcomePerm (castUnitPref x) ((isParkingAssortment_constOne_iff x).mp hx) := by
  let hx' : IsParkingFunction (castUnitPref x) := (isParkingAssortment_constOne_iff x).mp hx
  let π : Equiv.Perm (Fin n) := parkingOutcomePerm (castUnitPref x) hx'
  suffices h : parkingAssortOrderPerm hx = π.symm by
    rw [h, Equiv.symm_symm]
  refine (parkingAssortOrderPerm_eq_iff hx π.symm).mpr fun j ↦ ?_
  have hco := classicalOutcome_parkingOutcomePerm_symm (castUnitPref x) hx' j
  have hout := parkingAssortOutcome_constOne x (π.symm j)
  rw [hco] at hout
  cases hps : parkingAssortOutcome (fun _ : Fin n ↦ 1) x (π.symm j) with
  | none =>
    simp [hps] at hout
  | some p =>
    rw [hps, Option.map_some, Option.some.injEq] at hout
    have hpval : p.val = j.val := congrArg Fin.val hout
    simp [hpval, Fin.card_Iio]

private lemma parkingAssortOutcome_witness_fin3_zero :
    parkingAssortOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] ⟨0, by decide⟩ =
      some ⟨1, by decide⟩ := by
  rw [parkingAssortOutcome_def, parkingAssortOccupiedBefore_def, parkingAssortOccupiedPrefix_zero]
  exact firstFittingSpot_of_disjoint (by decide) disjoint_bot_right

private lemma parkingAssortOutcome_witness_fin3_one :
    parkingAssortOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] ⟨1, by decide⟩ =
      some ⟨2, by decide⟩ := by
  rw [parkingAssortOutcome_eq_some_iff]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun s hs hocc ↦ ?_
    rw [mem_carSpots] at hs
    obtain ⟨k, hkt, p, hkp, hsp⟩ := mem_parkingAssortOccupiedBefore.mp hocc
    have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hkt))
    subst hk0
    rw [parkingAssortOutcome_witness_fin3_zero, Option.some.injEq] at hkp
    subst hkp
    rw [mem_carSpots] at hsp
    change 2 ≤ s.val ∧ s.val < 2 + 2 at hs
    change 1 ≤ s.val ∧ s.val < 1 + 1 at hsp
    omega
  · intro q _ hqlt ⟨_, hqdisj⟩
    have hq_le : q.val ≤ 1 := Nat.lt_succ_iff.mp (Fin.lt_def.mp hqlt)
    have h1_mem : (⟨1, by decide⟩ : Fin (∑ i : Fin 3, (![1, 2, 1] : Fin 3 → ℕ) i)) ∈
        carSpots q ((![1, 2, 1] : Fin 3 → ℕ) ⟨1, by decide⟩) := by
      rw [mem_carSpots]
      change q.val ≤ 1 ∧ 1 < q.val + 2
      omega
    have h1_occ : (⟨1, by decide⟩ : Fin (∑ i : Fin 3, (![1, 2, 1] : Fin 3 → ℕ) i)) ∈
        parkingAssortOccupiedBefore (![1, 2, 1] : Fin 3 → ℕ)
          ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] ⟨1, by decide⟩ := by
      refine mem_parkingAssortOccupiedBefore.mpr
        ⟨⟨0, by decide⟩, by decide, ⟨1, by decide⟩, parkingAssortOutcome_witness_fin3_zero, ?_⟩
      exact mem_carSpots_self (by decide)
    exact Finset.disjoint_left.mp hqdisj h1_mem h1_occ

private lemma parkingAssortOutcome_witness_fin3_two :
    parkingAssortOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] ⟨2, by decide⟩ =
      some ⟨0, by decide⟩ := by
  rw [parkingAssortOutcome_def]
  refine firstFittingSpot_of_disjoint (by decide) ?_
  refine Finset.disjoint_left.mpr fun s hs hocc ↦ ?_
  rw [mem_carSpots] at hs
  obtain ⟨k, hkt, p, hkp, hsp⟩ := mem_parkingAssortOccupiedBefore.mp hocc
  have hkt' : k.val < 2 := Fin.lt_def.mp hkt
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkt') with hk0 | hk1
  · have hk0' : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hk0)
    subst hk0'
    rw [parkingAssortOutcome_witness_fin3_zero, Option.some.injEq] at hkp
    subst hkp
    rw [mem_carSpots] at hsp
    change 0 ≤ s.val ∧ s.val < 0 + 1 at hs
    change 1 ≤ s.val ∧ s.val < 1 + 1 at hsp
    omega
  · have hk1' : k = ⟨1, by decide⟩ := Fin.ext hk1
    subst hk1'
    rw [parkingAssortOutcome_witness_fin3_one, Option.some.injEq] at hkp
    subst hkp
    rw [mem_carSpots] at hsp
    change 0 ≤ s.val ∧ s.val < 0 + 1 at hs
    change 2 ≤ s.val ∧ s.val < 2 + 2 at hsp
    omega

/-- Witness on `Fin 3` with car lengths `y = ![1, 2, 1]`: `(1, 0, 0)` (`(2, 1, 1)` in
`1`-indexing) is a parking assortment even though it fails to be a parking sequence. -/
theorem isParkingAssortment_witness_fin3 :
    IsParkingAssortment (![1, 2, 1] : Fin 3 → ℕ)
      ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ ?_⟩
  fin_cases i
  · rw [parkingAssortOutcome_witness_fin3_zero]; rfl
  · rw [parkingAssortOutcome_witness_fin3_one]; rfl
  · rw [parkingAssortOutcome_witness_fin3_two]; rfl

/-- Membership witness in `parkingAssortments ![1, 2, 1]` for `(1, 0, 0)`. -/
theorem mem_parkingAssortments_witness_fin3 :
    (![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] :
        Fin 3 → Fin (∑ i : Fin 3, ![1, 2, 1] i)) ∈
      parkingAssortments (![1, 2, 1] : Fin 3 → ℕ) :=
  mem_parkingAssortments.mpr isParkingAssortment_witness_fin3

/-- Exact outcome spots for `y = ![1, 2, 1]` and preference tuple `(1, 0, 0)` under the parking
assortment rule: `![some 1, some 2, some 0]`. -/
theorem parkingAssortOutcome_witness_fin3 :
    parkingAssortOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] =
      ![some ⟨1, by decide⟩, some ⟨2, by decide⟩, some ⟨0, by decide⟩] := by
  funext i
  fin_cases i
  · exact parkingAssortOutcome_witness_fin3_zero
  · exact parkingAssortOutcome_witness_fin3_one
  · exact parkingAssortOutcome_witness_fin3_two

/-- Left-to-right spatial order permutation for `y = ![1, 2, 1]` and `(1, 0, 0)`: `![2, 0, 1]`. -/
theorem parkingAssortOrderPerm_witness_fin3 :
    (fun j : Fin 3 ↦ parkingAssortOrderPerm isParkingAssortment_witness_fin3 j) =
      ![2, 0, 1] := by
  let π : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  have hperm : parkingAssortOrderPerm isParkingAssortment_witness_fin3 = π := by
    refine (parkingAssortOrderPerm_eq_iff isParkingAssortment_witness_fin3 π).mpr ?_
    intro j
    fin_cases j
    · change (parkingAssortOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] ⟨2, by decide⟩).map Fin.val = _
      rw [parkingAssortOutcome_witness_fin3_two]
      decide
    · change (parkingAssortOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] ⟨0, by decide⟩).map Fin.val = _
      rw [parkingAssortOutcome_witness_fin3_zero]
      decide
    · change (parkingAssortOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] ⟨1, by decide⟩).map Fin.val = _
      rw [parkingAssortOutcome_witness_fin3_one]
      decide
  funext j
  rw [hperm]
  fin_cases j <;> rfl

/-- On `Fin 3` with car lengths `y = ![1, 2, 1]`, the finset of parking sequences is strictly
contained in the finset of parking assortments. -/
theorem parkingSequences_ssubset_parkingAssortments_fin3 :
    parkingSequences (![1, 2, 1] : Fin 3 → ℕ) ⊂
      parkingAssortments (![1, 2, 1] : Fin 3 → ℕ) :=
  Finset.ssubset_def.mpr ⟨parkingSequences_subset_parkingAssortments (![1, 2, 1] : Fin 3 → ℕ),
    fun hsub ↦ notMem_parkingSequences_collision_fin3 (hsub mem_parkingAssortments_witness_fin3)⟩

end Bridges

end Combinatorics
