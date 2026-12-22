module

public import PaperLib.Combinatorics.ParkingFunction.Excess
public import PaperLib.Combinatorics.ParkingFunction.OutcomeFiber

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sequential Parking Simulation and Unit Interval Parking Functions

This module develops the sequential greedy parking simulation on `Fin n → Fin n` on top of
`Combinatorics.firstAvailableSpot`, `Combinatorics.classicalOutcome`, and
`Combinatorics.parkingOutcomePerm` using zero-indexed slots (`0` through `n - 1`), the induced
outcome permutation `Combinatorics.parkingOutcome`, car displacements and lucky cars, and the
theory of unit interval parking functions.

In the sequential parking process, cars `0, 1, …, n - 1` arrive in order with preferences
`x 0, x 1, …, x (n - 1) : Fin n`. Under the classical greedy rule (`Combinatorics.parkSpot?`),
car `i` takes the least unoccupied slot `s ≥ x i`; all `n` cars succeed if and only if
`IsParkingFunction x`, yielding a permutation `parkingOutcome hx : Equiv.Perm (Fin n)` uniquely
characterized by `x i ≤ σ i` and `(x i ≤ s → s < σ i → σ.symm s < i)`. Under the unit-interval
rule (`Combinatorics.unitIntervalParkSpot?`), car `i` checks only `x i` and `x i + 1` (if `< n`).
We prove that `IsUnitIntervalParkingFunction x` holds if and only if `x` is a parking function
every car of which has displacement `carDisplacement hx i ≤ 1`, derive the monotone and injective
criteria together with Hadaway's multiplicity bound `prefCount x j ≤ 2` and prefix bound
`#{i | (x i : ℕ) ≤ t} ≤ t + 2`, and give nontrivial separating witnesses on `Fin 3`.

## Main declarations

* `Combinatorics.parkSpot?`, `Combinatorics.parkSpot?_def`,
  `Combinatorics.parkSpot?_isSome_iff`, `Combinatorics.parkSpot?_eq_none_iff`,
  `Combinatorics.parkSpot?_eq_some_iff`, `Combinatorics.parkSpot?_eq_some_iff_isLeast`:
  one-step greedy parking spot selection and its exact minimality specification.
* `Combinatorics.parkPrefix`, `Combinatorics.parkCar?`, `Combinatorics.parkPrefix_zero`,
  `Combinatorics.parkPrefix_succ`, `Combinatorics.parkCar?_def`,
  `Combinatorics.parkPrefix_isSome_mono`, `Combinatorics.parkPrefix_isSome_iff_forall`,
  `Combinatorics.mem_parkPrefix_iff`, `Combinatorics.card_parkPrefix_eq`,
  `Combinatorics.parkPrefix_isSome_iff_isParkingFunction`:
  prefix simulation state, per-car outcome option, and equivalence with `IsParkingFunction`.
* `Combinatorics.parkingOutcome`, `Combinatorics.parkCar?_eq_some_parkingOutcome`,
  `Combinatorics.le_parkingOutcome`, `Combinatorics.parkingOutcome_symm_lt_of_lt`,
  `Combinatorics.isLeast_parkingOutcome`, `Combinatorics.parkingOutcome_eq_iff`,
  `Combinatorics.parkingOutcome_eq_refl_of_le`, `Combinatorics.parkingOutcome_of_monotone`,
  `Combinatorics.parkingOutcome_apply_of_monotone`, `Combinatorics.parkingOutcome_zero`:
  induced parking outcome permutation, uniqueness characterization, and monotone/initial values.
* `Combinatorics.carDisplacement`, `Combinatorics.carDisplacement_def`,
  `Combinatorics.add_carDisplacement`, `Combinatorics.carDisplacement_eq_zero_iff`,
  `Combinatorics.carDisplacement_zero`, `Combinatorics.carDisplacement_of_monotone`,
  `Combinatorics.totalDisplacement`, `Combinatorics.totalDisplacement_def`,
  `Combinatorics.sum_coe_add_totalDisplacement_eq_choose_two`,
  `Combinatorics.totalDisplacement_eq_sum_sub`, `Combinatorics.totalDisplacement_le_choose_two`,
  `Combinatorics.IsLuckyCar`, `Combinatorics.isLuckyCar_def`,
  `Combinatorics.isLuckyCar_iff`, `Combinatorics.isLuckyCar_iff_parkingOutcome_eq`,
  `Combinatorics.isLuckyCar_zero`, `Combinatorics.instDecidableIsLuckyCar`:
  individual and total car displacements, conservation identity, and lucky cars.
* `Combinatorics.unitIntervalParkSpot?`, `Combinatorics.unitIntervalParkSpot?_def`,
  `Combinatorics.unitIntervalParkSpot?_eq_some_iff`,
  `Combinatorics.unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some`,
  `Combinatorics.unitIntervalParkSpot?_eq_parkSpot?_iff`:
  one-step unit-interval parking rule and comparison with greedy parking.
* `Combinatorics.unitIntervalParkPrefix`, `Combinatorics.unitIntervalParkPrefix_zero`,
  `Combinatorics.unitIntervalParkPrefix_succ`,
  `Combinatorics.IsUnitIntervalParkingFunction`,
  `Combinatorics.isUnitIntervalParkingFunction_def`,
  `Combinatorics.isUnitIntervalParkingFunction_iff`,
  `Combinatorics.instDecidablePredIsUnitIntervalParkingFunction`,
  `Combinatorics.isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one`,
  `Combinatorics.IsUnitIntervalParkingFunction.isParkingFunction`,
  `Combinatorics.isUnitIntervalParkingFunction_iff_carDisplacement_le_one`,
  `Combinatorics.isUnitIntervalParkingFunction_iff_of_monotone`,
  `Combinatorics.isUnitIntervalParkingFunction_of_injective`,
  `Combinatorics.prefCount_le_two_of_isUnitIntervalParkingFunction`,
  `Combinatorics.card_filter_le_le_add_two_of_isUnitIntervalParkingFunction`,
  `Combinatorics.unitIntervalParkingFunctions`,
  `Combinatorics.unitIntervalParkingFunctions_def`,
  `Combinatorics.mem_unitIntervalParkingFunctions`,
  `Combinatorics.unitIntervalParkingFunctions_subset_parkingFunctions`:
  unit-interval simulation, displacement-at-most-one characterization, monotone and injective
  criteria, multiplicity/prefix bounds, and the finset of unit-interval parking functions.
* `Combinatorics.isParkingFunction_allZeros_fin3`,
  `Combinatorics.two_lt_prefCount_allZeros_fin3`,
  `Combinatorics.not_isUnitIntervalParkingFunction_allZeros_fin3`:
  nontrivial all-zeros witness on `Fin 3`.

## References

* S. Alex Bradt, Jennifer Elder, Pamela E. Harris, Gordon Rojas Kirby, Eva Reutercrona, et al.,
  *Unit interval parking functions and the $r$-Fubini numbers*, arXiv:2401.06937 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Sequential greedy parking simulation -/

section SequentialSimulation

/-- Given a set `occ` of already-occupied parking slots in `Fin n` and a preferred slot `pref`,
`parkSpot? occ pref` returns the smallest unoccupied slot `s ≥ pref`, or `none` if all slots
`≥ pref` are already occupied. Factored onto `Combinatorics.firstAvailableSpot`. -/
@[expose] def parkSpot? {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) : Option (Fin n) :=
  firstAvailableSpot occ pref

/-- `parkSpot? occ pref` succeeds if and only if some unoccupied slot `s ≥ pref` exists. -/
@[grind =]
theorem parkSpot?_isSome_iff {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    (parkSpot? occ pref).isSome ↔ ∃ s : Fin n, pref ≤ s ∧ s ∉ occ :=
  firstAvailableSpot_isSome_iff

/-- `parkSpot? occ pref` returns `none` if and only if every slot `s ≥ pref` is occupied. -/
@[grind =]
theorem parkSpot?_eq_none_iff {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    parkSpot? occ pref = none ↔ ∀ s : Fin n, pref ≤ s → s ∈ occ :=
  firstAvailableSpot_eq_none_iff

/-- `parkSpot? occ pref = some s` if and only if `s` is unoccupied, `pref ≤ s`, and every slot
strictly between `pref` and `s` (inclusive of `pref`) is occupied. -/
theorem parkSpot?_eq_some_iff {n : ℕ} (occ : Finset (Fin n)) (pref s : Fin n) :
    parkSpot? occ pref = some s ↔
      pref ≤ s ∧ s ∉ occ ∧ ∀ t : Fin n, pref ≤ t → t < s → t ∈ occ :=
  firstAvailableSpot_eq_some_iff

/-- List-search unfolding of `Combinatorics.parkSpot?`. -/
theorem parkSpot?_def {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    parkSpot? occ pref = (List.finRange n).find? fun s ↦ decide (pref ≤ s ∧ s ∉ occ) := by
  refine Option.ext fun s ↦ ?_
  rw [parkSpot?_eq_some_iff, List.find?_eq_some_iff_getElem]
  simp only [decide_eq_true_eq, List.length_finRange, List.getElem_finRange]
  constructor
  · rintro ⟨hpref, hnot, hprev⟩
    refine ⟨⟨hpref, hnot⟩, s.val, s.isLt, rfl, fun j hj ↦ ?_⟩
    simpa using (lt_or_ge ⟨j, lt_trans hj s.isLt⟩ pref).imp_right fun hpt ↦
      hprev ⟨j, lt_trans hj s.isLt⟩ hpt hj
  · rintro ⟨⟨hpref, hnot⟩, i, hi, hcast, hprev⟩
    have his : (⟨i, hi⟩ : Fin n) = s := by simpa [Fin.ext_iff] using hcast
    subst his
    refine ⟨hpref, hnot, fun t hpt hts ↦ ?_⟩
    have hnot_true : t < pref ∨ t ∈ occ := by simpa using hprev t.val hts
    exact hnot_true.elim (fun h ↦ absurd hpt (not_le_of_gt h)) id

/-- `parkSpot? occ pref = some s` if and only if `s` is the least unoccupied slot `≥ pref`. -/
theorem parkSpot?_eq_some_iff_isLeast {n : ℕ} (occ : Finset (Fin n)) (pref s : Fin n) :
    parkSpot? occ pref = some s ↔ IsLeast {t : Fin n | pref ≤ t ∧ t ∉ occ} s := by
  rw [parkSpot?_eq_some_iff]
  constructor
  · rintro ⟨hps, hnot, hprev⟩
    refine ⟨⟨hps, hnot⟩, fun t ⟨hpt, htnot⟩ ↦ ?_⟩
    exact not_lt.mp fun hts ↦ htnot (hprev t hpt hts)
  · rintro ⟨⟨hps, hnot⟩, hmin⟩
    refine ⟨hps, hnot, fun t _ hts ↦ ?_⟩
    by_contra htnot
    exact not_le_of_gt hts (hmin ⟨‹pref ≤ t›, htnot⟩)

/-- Sequential simulation of the first `k` cars (`0 ≤ k ≤ n`) under preference vector `x`:
returns `some occ` with the occupied slot set after `k` cars park, or `none` if any of the first
`k` cars fails to find a slot. Factored onto `Combinatorics.classicalOccupiedPrefix` and
`Combinatorics.classicalOutcome`. -/
@[expose] def parkPrefix {n : ℕ} (x : Fin n → Fin n) (k : ℕ) (_hk : k ≤ n) :
    Option (Finset (Fin n)) :=
  if ∀ i : Fin n, i.val < k → (classicalOutcome x i).isSome then
    some (classicalOccupiedPrefix x k)
  else
    none

/-- After cars `0, …, i - 1` have parked, `parkCar? x i` returns the slot assigned to car `i`, or
`none` if car `i` or an earlier car fails to park. -/
@[expose] def parkCar? {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Option (Fin n) :=
  (parkPrefix x i.val i.isLt.le).bind fun occ ↦ parkSpot? occ (x i)

/-- Prefix simulation of `0` cars always returns `some ∅`. -/
@[simp, grind =]
theorem parkPrefix_zero {n : ℕ} (x : Fin n → Fin n) (h0 : 0 ≤ n := Nat.zero_le n) :
    parkPrefix x 0 h0 = some ∅ := by
  rw [parkPrefix, ite_eq_left_iff.mpr fun h ↦ absurd (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) h,
    classicalOccupiedPrefix]

private theorem parkPrefix_eq_some_iff_forall {n : ℕ} {x : Fin n → Fin n} {k : ℕ}
    {hk : k ≤ n} {occ : Finset (Fin n)} :
    parkPrefix x k hk = some occ ↔
      (∀ i : Fin n, i.val < k → (classicalOutcome x i).isSome) ∧
        occ = classicalOccupiedPrefix x k := by
  unfold parkPrefix
  split_ifs with h
  · exact ⟨fun hocc ↦ ⟨h, (Option.some.inj hocc).symm⟩, fun ⟨_, hocc⟩ ↦ congrArg some hocc.symm⟩
  · exact ⟨fun hocc ↦ False.elim hocc, fun ⟨hall, _⟩ ↦ absurd hall h⟩

/-- One-step recursion for `Combinatorics.parkPrefix`. -/
theorem parkPrefix_succ {n : ℕ} (x : Fin n → Fin n) {k : ℕ} (hk : k + 1 ≤ n) :
    parkPrefix x (k + 1) hk =
      (parkPrefix x k (Nat.le_of_succ_le hk)).bind fun occ ↦
        (parkSpot? occ (x ⟨k, hk⟩)).map fun s ↦ insert s occ := by
  by_cases hprev : ∀ i : Fin n, i.val < k → (classicalOutcome x i).isSome
  · have hpk : parkPrefix x k (Nat.le_of_succ_le hk) = some (classicalOccupiedPrefix x k) := by
      rw [parkPrefix, ite_eq_left_iff.mpr fun h ↦ absurd hprev h]
    rw [hpk, Option.bind_some]
    have hfind : parkSpot? (classicalOccupiedPrefix x k) (x ⟨k, hk⟩) =
        classicalOutcome x ⟨k, hk⟩ :=
      rfl
    rw [hfind]
    cases hco : classicalOutcome x ⟨k, hk⟩ with
    | none =>
      have hfail : ¬ ∀ i : Fin n, i.val < k + 1 → (classicalOutcome x i).isSome := fun hall ↦ by
        have h := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
        rw [hco] at h
        exact Bool.false_ne_true h
      rw [parkPrefix, ite_eq_right_iff.mpr fun h ↦ absurd h hfail]
      rfl
    | some s =>
      have hall : ∀ i : Fin n, i.val < k + 1 → (classicalOutcome x i).isSome := fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hprev i hlt
        · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
          rw [hieq, hco]
          rfl
      have hsuc : parkPrefix x (k + 1) hk = some (classicalOccupiedPrefix x (k + 1)) := by
        rw [parkPrefix, ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      rw [hsuc, Option.map_some, Option.some.injEq]
      ext t
      have hkn : k < n := hk
      have hco' : firstAvailableSpot (classicalOccupiedPrefix x k) (x ⟨k, hkn⟩) = some s := hco
      simp only [classicalOccupiedPrefix, hkn, ↓reduceDIte, hco', Option.elim_some,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact or_comm
  · have hpk : parkPrefix x k (Nat.le_of_succ_le hk) = none := by
      rw [parkPrefix, ite_eq_right_iff.mpr fun h ↦ absurd h hprev]
    have hfail : ¬ ∀ i : Fin n, i.val < k + 1 → (classicalOutcome x i).isSome := fun hall ↦
      hprev fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)
    rw [parkPrefix, ite_eq_right_iff.mpr fun h ↦ absurd h hfail, hpk]
    rfl

/-- Definitional unfolding of `Combinatorics.parkCar?`. -/
theorem parkCar?_def {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    parkCar? x i = (parkPrefix x i.val i.isLt.le).bind fun occ ↦ parkSpot? occ (x i) :=
  rfl

private theorem parkCar?_eq_classicalOutcome {n : ℕ} {x : Fin n → Fin n} {i : Fin n}
    (hprev : ∀ j : Fin n, j.val < i.val → (classicalOutcome x j).isSome) :
    parkCar? x i = classicalOutcome x i := by
  have hpk : parkPrefix x i.val i.isLt.le = some (classicalOccupiedPrefix x i.val) := by
    rw [parkPrefix, ite_eq_left_iff.mpr fun h ↦ absurd hprev h]
  rw [parkCar?_def, hpk, Option.bind_some]
  rfl

private theorem parkCar?_eq_some_iff {n : ℕ} {x : Fin n → Fin n} {i s : Fin n} :
    parkCar? x i = some s ↔
      (∀ j : Fin n, j.val < i.val → (classicalOutcome x j).isSome) ∧
        classicalOutcome x i = some s := by
  rw [parkCar?_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨occ, hocc, hspot⟩
    obtain ⟨hprev, rfl⟩ := parkPrefix_eq_some_iff_forall.mp hocc
    exact ⟨hprev, hspot⟩
  · rintro ⟨hprev, hco⟩
    exact ⟨classicalOccupiedPrefix x i.val, parkPrefix_eq_some_iff_forall.mpr ⟨hprev, rfl⟩, hco⟩

/-- Success of `parkPrefix` is downward closed in the prefix length `k`. -/
theorem parkPrefix_isSome_mono {n : ℕ} {x : Fin n → Fin n} {j k : ℕ}
    {hj : j ≤ n} {hk : k ≤ n} (hjk : j ≤ k) :
    (parkPrefix x k hk).isSome → (parkPrefix x j hj).isSome := by
  intro hsucc
  obtain ⟨occ, hocc⟩ := Option.isSome_iff_exists.mp hsucc
  obtain ⟨hall, _⟩ := parkPrefix_eq_some_iff_forall.mp hocc
  rw [parkPrefix, ite_eq_left_iff.mpr fun h ↦ absurd (fun i hi ↦ hall i (lt_of_lt_of_le hi hjk)) h]
  rfl

/-- `parkPrefix x k hk` succeeds if and only if every car `i` with `i < k` successfully parks. -/
theorem parkPrefix_isSome_iff_forall {n : ℕ} (x : Fin n → Fin n) {k : ℕ} (hk : k ≤ n) :
    (parkPrefix x k hk).isSome ↔ ∀ i : Fin n, i.val < k → (parkCar? x i).isSome := by
  constructor
  · intro hsucc i hi
    obtain ⟨occ, hocc⟩ := Option.isSome_iff_exists.mp hsucc
    obtain ⟨hall, _⟩ := parkPrefix_eq_some_iff_forall.mp hocc
    rw [parkCar?_eq_classicalOutcome fun j hj ↦ hall j (hj.trans hi)]
    exact hall i hi
  · intro hfor
    have hall : ∀ i : Fin n, i.val < k → (classicalOutcome x i).isSome := fun i hi ↦ by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hfor i hi)
      rw [(parkCar?_eq_some_iff.mp hs).2]
      rfl
    rw [parkPrefix, ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    rfl

/-- When `parkPrefix x k hk = some occ`, the elements of `occ` are precisely the slots assigned to
cars `i < k`. -/
theorem mem_parkPrefix_iff {n : ℕ} {x : Fin n → Fin n} {k : ℕ} {hk : k ≤ n}
    {occ : Finset (Fin n)} (h : parkPrefix x k hk = some occ) (s : Fin n) :
    s ∈ occ ↔ ∃ i : Fin n, i.val < k ∧ parkCar? x i = some s := by
  induction k generalizing occ with
  | zero =>
    rw [parkPrefix_zero] at h
    injection h with hocc
    subst hocc
    simp
  | succ k ih =>
    rw [parkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have hcar : parkCar? x ⟨k, hk⟩ = some s₀ := by
      rw [parkCar?_def, hocc₀]
      exact hs₀
    rw [Finset.mem_insert, ih hocc₀]
    constructor
    · rintro (rfl | ⟨i, hik, hci⟩)
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hcar⟩
      · exact ⟨i, Nat.lt_succ_of_lt hik, hci⟩
    · rintro ⟨i, hik, hci⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
      · exact Or.inr ⟨i, hlt, hci⟩
      · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hieq
        rw [hcar, Option.some.injEq] at hci
        exact Or.inl hci.symm

/-- When `parkPrefix x k hk = some occ`, exactly `k` slots are occupied. -/
theorem card_parkPrefix_eq {n : ℕ} {x : Fin n → Fin n} {k : ℕ} {hk : k ≤ n}
    {occ : Finset (Fin n)} (h : parkPrefix x k hk = some occ) :
    occ.card = k := by
  induction k generalizing occ with
  | zero =>
    rw [parkPrefix_zero] at h
    injection h with hocc
    subst hocc
    simp
  | succ k ih =>
    rw [parkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have hnot : s₀ ∉ occ₀ := ((parkSpot?_eq_some_iff occ₀ (x ⟨k, hk⟩) s₀).mp hs₀).2.1
    rw [Finset.card_insert_of_notMem hnot, ih hocc₀]

/-- Sequential greedy parking succeeds on all `n` cars if and only if `x` is a parking
function. -/
theorem parkPrefix_isSome_iff_isParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    (parkPrefix x n le_rfl).isSome ↔ IsParkingFunction x := by
  rw [parkPrefix_isSome_iff_forall, ← forall_classicalOutcome_isSome_iff_isParkingFunction]
  constructor
  · intro h i
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (h i i.isLt)
    rw [(parkCar?_eq_some_iff.mp hs).2]
    rfl
  · intro h i _
    rw [parkCar?_eq_classicalOutcome fun j _ ↦ h j]
    exact h i

/-- Every car of a parking function succeeds in finding a parking spot under sequential
simulation. -/
theorem parkCar?_isSome_of_isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    (parkCar? x i).isSome :=
  (parkPrefix_isSome_iff_forall x le_rfl).mp
    ((parkPrefix_isSome_iff_isParkingFunction x).mpr hx) i i.isLt

/-- The permutation `Equiv.Perm (Fin n)` induced by greedy sequential parking of a parking
function `x`: `parkingOutcome hx i` is the slot into which car `i` parks. Factored onto
`Combinatorics.parkingOutcomePerm`. -/
@[expose] noncomputable def parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : Equiv.Perm (Fin n) :=
  parkingOutcomePerm x hx

/-- For a parking function `x`, `parkCar? x i` equals `some (parkingOutcome hx i)`. -/
theorem parkCar?_eq_some_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    parkCar? x i = some (parkingOutcome hx i) := by
  rw [parkCar?_eq_classicalOutcome fun j _ ↦
      (forall_classicalOutcome_isSome_iff_isParkingFunction x).mpr hx j,
    classicalOutcome_eq_some_parkingOutcomePerm x hx i]
  rfl

/-- Every car parks at or after its preferred slot: `x i ≤ parkingOutcome hx i`. -/
theorem le_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    x i ≤ parkingOutcome hx i :=
  le_parkingOutcomePerm_apply x hx i

/-- Every slot strictly between `x i` and `parkingOutcome hx i` (inclusive of `x i`) is taken by
an earlier car `(parkingOutcome hx).symm s < i`. -/
theorem parkingOutcome_symm_lt_of_lt {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) {i s : Fin n}
    (hxs : x i ≤ s) (hslt : s < parkingOutcome hx i) :
    (parkingOutcome hx).symm s < i := by
  have hmem := mem_of_firstAvailableSpot_eq_some_of_lt
    (by rw [← classicalOutcome_eq_firstAvailableSpot,
          classicalOutcome_eq_some_parkingOutcomePerm x hx i]; rfl)
    hxs hslt
  obtain ⟨j, hji, hcj⟩ := mem_classicalOccupiedBefore.mp hmem
  rw [classicalOutcome_eq_some_parkingOutcomePerm x hx j, Option.some.injEq] at hcj
  have hsymm : (parkingOutcome hx).symm s = j := by
    change (parkingOutcomePerm x hx).symm s = j
    rw [← hcj, Equiv.symm_apply_apply]
  exact hsymm ▸ hji

/-- `parkingOutcome hx i` is the least slot `s ≥ x i` not occupied by any earlier car `j < i`. -/
theorem isLeast_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLeast {s : Fin n | x i ≤ s ∧ ∀ j : Fin n, j < i → parkingOutcome hx j ≠ s}
      (parkingOutcome hx i) := by
  refine ⟨⟨le_parkingOutcome hx i, fun j hj hji ↦ ?_⟩, fun s ⟨hxs, hne⟩ ↦ ?_⟩
  · exact ne_of_lt hj ((parkingOutcome hx).injective hji)
  · by_contra hslt
    have hlt := not_le.mp hslt
    exact hne ((parkingOutcome hx).symm s) (parkingOutcome_symm_lt_of_lt hx hxs hlt)
      ((parkingOutcome hx).apply_symm_apply s)

/-- Uniqueness characterization of `Combinatorics.parkingOutcome`: a permutation `σ` equals
`parkingOutcome hx` if and only if `x i ≤ σ i` for all `i` and every slot `s` skipped by car `i`
(`x i ≤ s < σ i`) is occupied by an earlier car `σ.symm s < i`. -/
theorem parkingOutcome_eq_iff {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (σ : Equiv.Perm (Fin n)) :
    parkingOutcome hx = σ ↔
      (∀ i : Fin n, x i ≤ σ i) ∧
        (∀ i s : Fin n, x i ≤ s → s < σ i → σ.symm s < i) := by
  refine ⟨fun h ↦ h ▸ ⟨le_parkingOutcome hx, fun _ _ ↦ parkingOutcome_symm_lt_of_lt hx⟩,
    fun ⟨h₁, h₂⟩ ↦ Equiv.ext fun i ↦ ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (parkingOutcome hx i) (σ i) with hlt | heq | hgt
    · have hj := h₂ i (parkingOutcome hx i) (le_parkingOutcome hx i) hlt
      exact absurd ((ih _ hj).trans (σ.apply_symm_apply _))
        ((parkingOutcome hx).injective.ne hj.ne)
    · exact heq
    · have hj := parkingOutcome_symm_lt_of_lt hx (h₁ i) hgt
      exact absurd ((ih _ hj).symm.trans ((parkingOutcome hx).apply_symm_apply _))
        (σ.injective.ne hj.ne)

/-- If every car satisfies `x i ≤ i`, then the parking outcome is the identity permutation. -/
theorem parkingOutcome_eq_refl_of_le {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hle : ∀ i : Fin n, x i ≤ i) :
    parkingOutcome hx = Equiv.refl (Fin n) :=
  (parkingOutcome_eq_iff hx (Equiv.refl (Fin n))).mpr ⟨hle, fun _ _ _ h ↦ h⟩

/-- A monotone parking function parks every car in its own index:
`parkingOutcome hx = Equiv.refl (Fin n)`. -/
theorem parkingOutcome_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hmono : Monotone x) :
    parkingOutcome hx = Equiv.refl (Fin n) := by
  refine parkingOutcome_eq_refl_of_le hx fun i ↦ ?_
  by_contra hnot
  have hlt : i < x i := lt_of_not_ge hnot
  have hsub : (Finset.univ.filter fun k : Fin n ↦ x k ≤ i) ⊆
      Finset.univ.filter fun k : Fin n ↦ k < i := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hkge
    exact not_lt_of_ge ((hmono (le_of_not_gt hkge)).trans hk) hlt
  have hcard : (Finset.univ.filter fun k : Fin n ↦ x k ≤ i).card ≤
      (Finset.univ.filter fun k : Fin n ↦ k < i).card := Finset.card_le_card hsub
  have hlt_card : (Finset.univ.filter fun k : Fin n ↦ k < i).card = i.val := by
    rw [← Finset.card_range i.val]
    refine Finset.card_bij (fun k _ ↦ k.val)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  have hxi := (isParkingFunction_iff.mp hx) i
  omega

/-- Pointwise evaluation of `Combinatorics.parkingOutcome` for monotone parking functions. -/
theorem parkingOutcome_apply_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hmono : Monotone x) (i : Fin n) :
    parkingOutcome hx i = i := by
  rw [parkingOutcome_of_monotone hx hmono, Equiv.refl_apply]

/-- Car `0` (when `0 < n`) always parks in its preferred slot `x ⟨0, hn⟩`. -/
theorem parkingOutcome_zero {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hn : 0 < n) :
    parkingOutcome hx ⟨0, hn⟩ = x ⟨0, hn⟩ :=
  parkingOutcomePerm_zero x hx hn

end SequentialSimulation

/-! ### Car displacement, total displacement, and lucky cars -/

section Displacement

/-- The displacement of car `i` under sequential greedy parking: the distance
`parkingOutcome hx i - x i` traveled past its preferred slot. -/
@[expose] noncomputable def carDisplacement {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) : ℕ :=
  (parkingOutcome hx i : ℕ) - (x i : ℕ)

/-- Definitional unfolding of `Combinatorics.carDisplacement`. -/
theorem carDisplacement_def {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    carDisplacement hx i = (parkingOutcome hx i : ℕ) - (x i : ℕ) :=
  rfl

/-- Adding `x i` and `carDisplacement hx i` recovers the parked slot `parkingOutcome hx i`. -/
theorem add_carDisplacement {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    (x i : ℕ) + carDisplacement hx i = (parkingOutcome hx i : ℕ) :=
  Nat.add_sub_of_le (le_parkingOutcome hx i)

/-- A car has zero displacement if and only if it parks in its preferred slot. -/
theorem carDisplacement_eq_zero_iff {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    carDisplacement hx i = 0 ↔ parkingOutcome hx i = x i := by
  have hle : (x i : ℕ) ≤ (parkingOutcome hx i : ℕ) := le_parkingOutcome hx i
  rw [carDisplacement_def, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h ↦ Fin.ext (le_antisymm h hle), fun h ↦ by rw [h]⟩

/-- Car `0` (when `0 < n`) always has zero displacement. -/
theorem carDisplacement_zero {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hn : 0 < n) :
    carDisplacement hx ⟨0, hn⟩ = 0 :=
  (carDisplacement_eq_zero_iff hx ⟨0, hn⟩).mpr (parkingOutcome_zero hx hn)

/-- Explicit displacement formula for monotone parking functions. -/
theorem carDisplacement_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hmono : Monotone x) (i : Fin n) :
    carDisplacement hx i = (i : ℕ) - (x i : ℕ) := by
  rw [carDisplacement_def, parkingOutcome_apply_of_monotone hx hmono]

/-- The total displacement of a parking function `x`, defined as `∑ i, carDisplacement hx i`. -/
@[expose] noncomputable def totalDisplacement {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : ℕ :=
  ∑ i : Fin n, carDisplacement hx i

/-- Definitional unfolding of `Combinatorics.totalDisplacement`. -/
theorem totalDisplacement_def {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    totalDisplacement hx = ∑ i : Fin n, carDisplacement hx i :=
  rfl

/-- Conservation of preference sum plus total displacement:
`∑ i, (x i : ℕ) + totalDisplacement hx = n.choose 2`. -/
theorem sum_coe_add_totalDisplacement_eq_choose_two {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    (∑ i : Fin n, (x i : ℕ)) + totalDisplacement hx = n.choose 2 := by
  rw [totalDisplacement_def, ← Finset.sum_add_distrib]
  have hadd : ∑ i : Fin n, ((x i : ℕ) + carDisplacement hx i) =
      ∑ i : Fin n, (parkingOutcome hx i : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦ add_carDisplacement hx i
  rw [hadd, Equiv.sum_comp (parkingOutcome hx) (fun j : Fin n ↦ (j : ℕ)),
    Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id, Nat.choose_two_right]

/-- Exact subtraction formula `totalDisplacement hx = n.choose 2 - ∑ i, (x i : ℕ)`. -/
theorem totalDisplacement_eq_sum_sub {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    totalDisplacement hx = n.choose 2 - ∑ i : Fin n, (x i : ℕ) := by
  have h := sum_coe_add_totalDisplacement_eq_choose_two hx
  omega

/-- The total displacement of any parking function of length `n` is at most `n.choose 2`. -/
theorem totalDisplacement_le_choose_two {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    totalDisplacement hx ≤ n.choose 2 := by
  have h := sum_coe_add_totalDisplacement_eq_choose_two hx
  omega

/-- Car `i` is *lucky* for `x` if it parks in its preferred slot (`carDisplacement hx i = 0`). -/
@[expose] def IsLuckyCar {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) : Prop :=
  carDisplacement hx i = 0

/-- Definitional unfolding of `Combinatorics.IsLuckyCar`. -/
theorem isLuckyCar_def {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLuckyCar hx i = (carDisplacement hx i = 0) :=
  rfl

/-- Characterization of `Combinatorics.IsLuckyCar` by zero displacement. -/
@[simp, grind =]
theorem isLuckyCar_iff {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLuckyCar hx i ↔ carDisplacement hx i = 0 :=
  Iff.rfl

/-- Decidability instance for `Combinatorics.IsLuckyCar`. -/
noncomputable instance instDecidableIsLuckyCar {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    Decidable (IsLuckyCar hx i) :=
  decidable_of_iff (carDisplacement hx i = 0) (isLuckyCar_iff hx i).symm

/-- Car `i` is lucky if and only if `parkingOutcome hx i = x i`. -/
theorem isLuckyCar_iff_parkingOutcome_eq {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    IsLuckyCar hx i ↔ parkingOutcome hx i = x i :=
  (isLuckyCar_iff hx i).trans (carDisplacement_eq_zero_iff hx i)

/-- Car `0` (when `0 < n`) is always lucky. -/
theorem isLuckyCar_zero {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hn : 0 < n) :
    IsLuckyCar hx ⟨0, hn⟩ :=
  (isLuckyCar_iff hx ⟨0, hn⟩).mpr (carDisplacement_zero hx hn)

end Displacement

/-! ### Unit interval parking rule and unit interval parking functions -/

section UnitInterval

/-- One-step unit-interval parking rule: car preferring `pref` tries `pref`, then `(pref : ℕ) + 1`
if `(pref : ℕ) + 1 < n` and unoccupied, and otherwise returns `none`. -/
@[expose] def unitIntervalParkSpot? {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    Option (Fin n) :=
  if pref ∉ occ then some pref
  else if h : (pref : ℕ) + 1 < n then
    let next : Fin n := ⟨(pref : ℕ) + 1, h⟩
    if next ∉ occ then some next else none
  else none

/-- Definitional unfolding of `Combinatorics.unitIntervalParkSpot?`. -/
theorem unitIntervalParkSpot?_def {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    unitIntervalParkSpot? occ pref =
      if pref ∉ occ then some pref
      else if h : (pref : ℕ) + 1 < n then
        let next : Fin n := ⟨(pref : ℕ) + 1, h⟩
        if next ∉ occ then some next else none
      else none :=
  rfl

/-- Exact characterization of when `unitIntervalParkSpot? occ pref = some s`. -/
theorem unitIntervalParkSpot?_eq_some_iff {n : ℕ}
    (occ : Finset (Fin n)) (pref s : Fin n) :
    unitIntervalParkSpot? occ pref = some s ↔
      (s = pref ∧ pref ∉ occ) ∨
        (pref ∈ occ ∧ (s : ℕ) = (pref : ℕ) + 1 ∧ s ∉ occ) := by
  rw [unitIntervalParkSpot?_def]
  by_cases h1 : pref ∈ occ
  · by_cases h2 : (pref : ℕ) + 1 < n
    · by_cases h3 : (⟨(pref : ℕ) + 1, h2⟩ : Fin n) ∈ occ
      · constructor
        · intro h
          simp [h1, h2, h3] at h
        · rintro (⟨_, hnot⟩ | ⟨_, hval, hs⟩)
          · exact absurd h1 hnot
          · exact absurd ((Fin.ext hval.symm : (⟨(pref : ℕ) + 1, h2⟩ : Fin n) = s) ▸ h3) hs
      · constructor
        · intro h
          have hs : (⟨(pref : ℕ) + 1, h2⟩ : Fin n) = s := by simpa [h1, h2, h3] using h
          exact Or.inr ⟨h1, by rw [← hs], fun hm ↦ h3 (hs ▸ hm)⟩
        · rintro (⟨_, hnot⟩ | ⟨_, hval, _⟩)
          · exact absurd h1 hnot
          · simp [h1, h2, h3, Fin.ext_iff, hval]
    · constructor
      · intro h
        simp [h1, h2] at h
      · rintro (⟨_, hnot⟩ | ⟨_, hval, _⟩)
        · exact absurd h1 hnot
        · omega
  · simp [h1, eq_comm]

/-- `unitIntervalParkSpot? occ pref = some s` if and only if `parkSpot? occ pref = some s` and
`(s : ℕ) ≤ (pref : ℕ) + 1`. -/
theorem unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some {n : ℕ}
    (occ : Finset (Fin n)) (pref s : Fin n) :
    unitIntervalParkSpot? occ pref = some s ↔
      parkSpot? occ pref = some s ∧ (s : ℕ) ≤ (pref : ℕ) + 1 := by
  rw [unitIntervalParkSpot?_eq_some_iff, parkSpot?_eq_some_iff]
  constructor
  · rintro (⟨rfl, hnot⟩ | ⟨hmem, hval, hnot⟩)
    · refine ⟨⟨le_rfl, hnot, fun t hpt htp ↦ absurd hpt (not_le_of_gt htp)⟩, Nat.le_succ _⟩
    · have hle : pref ≤ s := Fin.le_def.mpr (by omega)
      refine ⟨⟨hle, hnot, fun t hpt hts ↦ ?_⟩, by omega⟩
      have htp : t = pref :=
        Fin.ext (by have := Fin.le_def.mp hpt; have := Fin.lt_def.mp hts; omega)
      exact htp.symm ▸ hmem
  · rintro ⟨⟨hps, hnot, hprev⟩, hle⟩
    have hps_nat : (pref : ℕ) ≤ (s : ℕ) := hps
    rcases Nat.eq_or_lt_of_le hps_nat with heq | hlt
    · have hsp : s = pref := Fin.ext heq.symm
      exact Or.inl ⟨hsp, hsp ▸ hnot⟩
    · have hval : (s : ℕ) = (pref : ℕ) + 1 := by omega
      exact Or.inr ⟨hprev pref le_rfl (Fin.lt_def.mpr hlt), hval, hnot⟩

/-- The unit-interval parking step agrees with the greedy parking step if and only if any greedy
assignment stays within distance `1` of `pref`. -/
theorem unitIntervalParkSpot?_eq_parkSpot?_iff {n : ℕ}
    (occ : Finset (Fin n)) (pref : Fin n) :
    unitIntervalParkSpot? occ pref = parkSpot? occ pref ↔
      ∀ s : Fin n, parkSpot? occ pref = some s → (s : ℕ) ≤ (pref : ℕ) + 1 := by
  constructor
  · intro heq s hs
    rw [← heq] at hs
    exact ((unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some occ pref s).mp hs).2
  · intro hle
    cases hpark : parkSpot? occ pref with
    | none =>
      have hall : ∀ s : Fin n, pref ≤ s → s ∈ occ := (parkSpot?_eq_none_iff occ pref).mp hpark
      rw [unitIntervalParkSpot?_def]
      have hnot : ¬ pref ∉ occ := not_not.mpr (hall pref le_rfl)
      simp only [hnot, ↓reduceIte]
      by_cases h1 : (pref : ℕ) + 1 < n
      · have hnot2 : ¬ (⟨(pref : ℕ) + 1, h1⟩ : Fin n) ∉ occ :=
          not_not.mpr (hall ⟨(pref : ℕ) + 1, h1⟩ (Fin.le_def.mpr (Nat.le_succ _)))
        simp [h1, hnot2]
      · simp [h1]
    | some s =>
      exact (unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some occ pref s).mpr
        ⟨hpark, hle s hpark⟩

/-- Sequential simulation of the first `k` cars (`0 ≤ k ≤ n`) under the unit-interval parking
rule: returns `some occ` if all `k` cars park within `{x i, x i + 1}`, or `none` otherwise. -/
@[expose] def unitIntervalParkPrefix {n : ℕ} (x : Fin n → Fin n) :
    (k : ℕ) → k ≤ n → Option (Finset (Fin n))
  | 0, _ => some ∅
  | k + 1, hk =>
    (unitIntervalParkPrefix x k (Nat.le_of_succ_le hk)).bind fun occ ↦
      (unitIntervalParkSpot? occ (x ⟨k, hk⟩)).map fun s ↦ insert s occ

/-- Unit-interval prefix simulation of `0` cars always returns `some ∅`. -/
@[simp, grind =]
theorem unitIntervalParkPrefix_zero {n : ℕ} (x : Fin n → Fin n)
    (h0 : 0 ≤ n := Nat.zero_le n) :
    unitIntervalParkPrefix x 0 h0 = some ∅ :=
  rfl

/-- One-step recursion for `Combinatorics.unitIntervalParkPrefix`. -/
theorem unitIntervalParkPrefix_succ {n : ℕ} (x : Fin n → Fin n) {k : ℕ} (hk : k + 1 ≤ n) :
    unitIntervalParkPrefix x (k + 1) hk =
      (unitIntervalParkPrefix x k (Nat.le_of_succ_le hk)).bind fun occ ↦
        (unitIntervalParkSpot? occ (x ⟨k, hk⟩)).map fun s ↦ insert s occ :=
  rfl

/-- A preference vector `x : Fin n → Fin n` is a *unit interval parking function* if all `n` cars
succeed under the unit-interval parking simulation `Combinatorics.unitIntervalParkPrefix`. -/
@[expose] def IsUnitIntervalParkingFunction {n : ℕ} (x : Fin n → Fin n) : Prop :=
  (unitIntervalParkPrefix x n le_rfl).isSome

/-- Definitional unfolding of `Combinatorics.IsUnitIntervalParkingFunction`. -/
theorem isUnitIntervalParkingFunction_def {n : ℕ} (x : Fin n → Fin n) :
    IsUnitIntervalParkingFunction x = (unitIntervalParkPrefix x n le_rfl).isSome :=
  rfl

/-- Characterization of `Combinatorics.IsUnitIntervalParkingFunction`. -/
@[simp, grind =]
theorem isUnitIntervalParkingFunction_iff {n : ℕ} {x : Fin n → Fin n} :
    IsUnitIntervalParkingFunction x ↔ (unitIntervalParkPrefix x n le_rfl).isSome :=
  Iff.rfl

/-- Decidability instance for `Combinatorics.IsUnitIntervalParkingFunction`. -/
instance instDecidablePredIsUnitIntervalParkingFunction {n : ℕ} :
    DecidablePred (@IsUnitIntervalParkingFunction n) :=
  fun x ↦ decidable_of_iff ((unitIntervalParkPrefix x n le_rfl).isSome = true)
    isUnitIntervalParkingFunction_iff.symm

private theorem parkPrefix_eq_of_unitIntervalParkPrefix_eq_some {n : ℕ} {x : Fin n → Fin n} :
    ∀ {k : ℕ} (hk : k ≤ n) {occ : Finset (Fin n)},
      unitIntervalParkPrefix x k hk = some occ →
      parkPrefix x k hk = some occ ∧
        ∀ i : Fin n, i.val < k → ∃ s : Fin n, parkCar? x i = some s ∧ (s : ℕ) ≤ (x i : ℕ) + 1
  | 0, hk, occ, h => by
    rw [unitIntervalParkPrefix_zero] at h
    injection h with hocc
    subst hocc
    exact ⟨parkPrefix_zero x hk, fun i hi ↦ absurd hi (Nat.not_lt_zero i.val)⟩
  | k + 1, hk, occ, h => by
    rw [unitIntervalParkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have ih := parkPrefix_eq_of_unitIntervalParkPrefix_eq_some (Nat.le_of_succ_le hk) hocc₀
    have hspot := (unitIntervalParkSpot?_eq_some_iff_parkSpot?_eq_some occ₀ (x ⟨k, hk⟩) s₀).mp hs₀
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [parkPrefix_succ, ih.1, Option.bind_some, hspot.1, Option.map_some]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih.2 i hlt
      · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hieq
        refine ⟨s₀, ?_, hspot.2⟩
        rw [parkCar?_def, ih.1, Option.bind_some, hspot.1]

private theorem unitIntervalParkPrefix_eq_parkPrefix_of_disp_le_one {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (hdisp : ∀ i : Fin n, carDisplacement hx i ≤ 1) :
    ∀ {k : ℕ} (hk : k ≤ n), unitIntervalParkPrefix x k hk = parkPrefix x k hk
  | 0, hk => by rw [unitIntervalParkPrefix_zero, parkPrefix_zero]
  | k + 1, hk => by
    have ih := unitIntervalParkPrefix_eq_parkPrefix_of_disp_le_one hx hdisp (Nat.le_of_succ_le hk)
    rw [unitIntervalParkPrefix_succ, parkPrefix_succ, ih]
    have hpk : (parkPrefix x k (Nat.le_of_succ_le hk)).isSome :=
      parkPrefix_isSome_mono (Nat.le_of_succ_le hk)
        ((parkPrefix_isSome_iff_isParkingFunction x).mpr hx)
    rcases Option.isSome_iff_exists.mp hpk with ⟨occ, hocc⟩
    rw [hocc, Option.bind_some, Option.bind_some]
    have hcar := parkCar?_eq_some_parkingOutcome hx ⟨k, hk⟩
    rw [parkCar?_def, hocc, Option.bind_some] at hcar
    have hle : (parkingOutcome hx ⟨k, hk⟩ : ℕ) ≤ (x ⟨k, hk⟩ : ℕ) + 1 := by
      have hd := hdisp ⟨k, hk⟩
      have hadd := add_carDisplacement hx ⟨k, hk⟩
      omega
    have heq_spot : unitIntervalParkSpot? occ (x ⟨k, hk⟩) = parkSpot? occ (x ⟨k, hk⟩) :=
      (unitIntervalParkSpot?_eq_parkSpot?_iff occ (x ⟨k, hk⟩)).mpr fun s hs ↦ by
        rw [hcar, Option.some.injEq] at hs
        exact hs ▸ hle
    rw [heq_spot]

/-- **Fundamental characterization of unit interval parking functions**: `x` succeeds under the
unit-interval parking rule if and only if `x` is a classical parking function in which every car has
displacement at most `1`. -/
theorem isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one
    {n : ℕ} {x : Fin n → Fin n} :
    IsUnitIntervalParkingFunction x ↔
      ∃ hx : IsParkingFunction x, ∀ i : Fin n, carDisplacement hx i ≤ 1 := by
  constructor
  · intro hx
    rw [isUnitIntervalParkingFunction_iff] at hx
    rcases Option.isSome_iff_exists.mp hx with ⟨occ, hocc⟩
    obtain ⟨hpark, hstep⟩ := parkPrefix_eq_of_unitIntervalParkPrefix_eq_some le_rfl hocc
    have hpf : IsParkingFunction x :=
      (parkPrefix_isSome_iff_isParkingFunction x).mp (Option.isSome_iff_exists.mpr ⟨occ, hpark⟩)
    refine ⟨hpf, fun i ↦ ?_⟩
    obtain ⟨s, hs, hle⟩ := hstep i i.isLt
    rw [parkCar?_eq_some_parkingOutcome hpf i, Option.some.injEq] at hs
    rw [carDisplacement_def, hs]
    omega
  · rintro ⟨hx, hdisp⟩
    rw [isUnitIntervalParkingFunction_iff,
      unitIntervalParkPrefix_eq_parkPrefix_of_disp_le_one hx hdisp le_rfl]
    exact (parkPrefix_isSome_iff_isParkingFunction x).mpr hx

/-- Every unit interval parking function is a classical parking function. -/
theorem IsUnitIntervalParkingFunction.isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsUnitIntervalParkingFunction x) : IsParkingFunction x :=
  (isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one.mp hx).1

/-- Given a parking function `x`, `x` is a unit interval parking function if and only if every car
has displacement at most `1`. -/
theorem isUnitIntervalParkingFunction_iff_carDisplacement_le_one {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    IsUnitIntervalParkingFunction x ↔ ∀ i : Fin n, carDisplacement hx i ≤ 1 :=
  isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one.trans
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- A monotone vector `x : Fin n → Fin n` is a unit interval parking function if and only if
`x i ≤ i` and `(i : ℕ) ≤ (x i : ℕ) + 1` for every `i : Fin n`
(equivalently `(x i : ℕ) ∈ {i - 1, i}`). -/
theorem isUnitIntervalParkingFunction_iff_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hmono : Monotone x) :
    IsUnitIntervalParkingFunction x ↔
      ∀ i : Fin n, x i ≤ i ∧ (i : ℕ) ≤ (x i : ℕ) + 1 := by
  constructor
  · intro hx i
    have hpf : IsParkingFunction x := hx.isParkingFunction
    have hle : x i ≤ i := by
      have hout := parkingOutcome_apply_of_monotone hpf hmono i
      have hlep := le_parkingOutcome hpf i
      rw [hout] at hlep
      exact hlep
    have hdisp := (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mp hx i
    rw [carDisplacement_of_monotone hpf hmono] at hdisp
    exact ⟨hle, by omega⟩
  · intro h
    have hpf : IsParkingFunction x :=
      (isParkingFunction_iff_exists_perm_le x).mpr ⟨Equiv.refl (Fin n), fun i ↦ (h i).1⟩
    refine (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mpr fun i ↦ ?_
    rw [carDisplacement_of_monotone hpf hmono]
    have h2 := (h i).2
    omega

/-- Every injective preference vector `x : Fin n → Fin n` (i.e., every permutation) is a unit
interval parking function. -/
theorem isUnitIntervalParkingFunction_of_injective {n : ℕ} {x : Fin n → Fin n}
    (hinj : Function.Injective x) :
    IsUnitIntervalParkingFunction x := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective x (Finite.injective_iff_bijective.mp hinj)
  have hpf : IsParkingFunction x :=
    (isParkingFunction_iff_exists_perm_le x).mpr ⟨σ.symm, fun i ↦ by
      change σ (σ.symm i) ≤ i
      simp⟩
  have hout : parkingOutcome hpf = σ := by
    refine (parkingOutcome_eq_iff hpf σ).mpr ⟨fun i ↦ by simp [σ], fun i s hxs hslt ↦ ?_⟩
    have hσi : σ i = x i := rfl
    exact absurd (lt_of_le_of_lt hxs hslt) (hσi ▸ lt_irrefl (x i))
  refine (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mpr fun i ↦ ?_
  rw [carDisplacement_def, hout]
  have hσi : σ i = x i := rfl
  simp [hσi]

/-- **Hadaway's multiplicity bound**: in any unit interval parking function, at most `2` cars can
prefer the same slot `j`. -/
theorem prefCount_le_two_of_isUnitIntervalParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsUnitIntervalParkingFunction x) (j : Fin n) :
    prefCount x j ≤ 2 := by
  have hpf := hx.isParkingFunction
  have hdisp := (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mp hx
  rw [prefCount_def]
  have hle : (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤
      ({(j : ℕ), (j : ℕ) + 1} : Finset ℕ).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ (parkingOutcome hpf i : ℕ))
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (parkingOutcome hpf).injective (Fin.ext h))
    have hxi : x i = j := (Finset.mem_filter.mp hi).2
    have hle_out : (j : ℕ) ≤ (parkingOutcome hpf i : ℕ) := hxi ▸ le_parkingOutcome hpf i
    have hadd := add_carDisplacement hpf i
    have hd := hdisp i
    rw [hxi] at hadd
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact hle.trans (Finset.card_le_two)

/-- Prefix cardinality bound for unit interval parking functions: for every `t : ℕ`, at most
`t + 2` cars prefer a slot `≤ t`. -/
theorem card_filter_le_le_add_two_of_isUnitIntervalParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsUnitIntervalParkingFunction x) (t : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) ≤ t).card ≤ t + 2 := by
  have hpf := hx.isParkingFunction
  have hdisp := (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mp hx
  have hle : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) ≤ t).card ≤
      (Finset.range (t + 2)).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ (parkingOutcome hpf i : ℕ))
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (parkingOutcome hpf).injective (Fin.ext h))
    have hxi : (x i : ℕ) ≤ t := (Finset.mem_filter.mp hi).2
    have hadd := add_carDisplacement hpf i
    have hd := hdisp i
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  simpa using hle

/-- The finset of all unit interval parking functions of length `n`. -/
@[expose] def unitIntervalParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsUnitIntervalParkingFunction

/-- Definitional unfolding of `Combinatorics.unitIntervalParkingFunctions`. -/
theorem unitIntervalParkingFunctions_def (n : ℕ) :
    unitIntervalParkingFunctions n = Finset.univ.filter IsUnitIntervalParkingFunction :=
  rfl

/-- Membership characterization for `Combinatorics.unitIntervalParkingFunctions`. -/
@[simp, grind =]
theorem mem_unitIntervalParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ unitIntervalParkingFunctions n ↔ IsUnitIntervalParkingFunction x := by
  simp [unitIntervalParkingFunctions_def]

/-- Every unit interval parking function belongs to `Combinatorics.parkingFunctions n`. -/
theorem unitIntervalParkingFunctions_subset_parkingFunctions (n : ℕ) :
    unitIntervalParkingFunctions n ⊆ parkingFunctions n := by
  intro x hx
  rw [mem_parkingFunctions]
  exact (mem_unitIntervalParkingFunctions.mp hx).isParkingFunction

end UnitInterval

/-! ### Nontrivial witnesses on `Fin 3` -/

section Witnesses

example :
    IsUnitIntervalParkingFunction (![0, 0, 1] : Fin 3 → Fin 3) := by
  decide

example :
    IsParkingFunction (![1, 0, 0] : Fin 3 → Fin 3) := by
  decide

example :
    ¬ IsUnitIntervalParkingFunction (![1, 0, 0] : Fin 3 → Fin 3) := by
  decide

example :
    ∃ hx : IsParkingFunction (![1, 0, 0] : Fin 3 → Fin 3), carDisplacement hx 2 = 2 := by
  have hx : IsParkingFunction (![1, 0, 0] : Fin 3 → Fin 3) := by decide
  refine ⟨hx, ?_⟩
  have hcar : parkCar? (![1, 0, 0] : Fin 3 → Fin 3) 2 = some 2 := by decide
  rw [parkCar?_eq_some_parkingOutcome hx 2, Option.some.injEq] at hcar
  rw [carDisplacement_def, hcar]
  decide

/-- The all-zeros vector `![0, 0, 0]` on `Fin 3` is a classical parking function. -/
theorem isParkingFunction_allZeros_fin3 :
    IsParkingFunction (![0, 0, 0] : Fin 3 → Fin 3) := by
  decide

/-- `![0, 0, 0]` violates Hadaway's multiplicity bound at slot `0` (`prefCount = 3 > 2`). -/
theorem two_lt_prefCount_allZeros_fin3 :
    2 < prefCount (![0, 0, 0] : Fin 3 → Fin 3) 0 := by
  decide

/-- Negative witness on `Fin 3`: `![0, 0, 0]` is not a unit interval parking function. -/
theorem not_isUnitIntervalParkingFunction_allZeros_fin3 :
    ¬ IsUnitIntervalParkingFunction (![0, 0, 0] : Fin 3 → Fin 3) := by
  decide

end Witnesses

end Combinatorics
