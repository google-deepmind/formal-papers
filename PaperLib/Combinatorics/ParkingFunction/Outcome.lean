module

public import PaperLib.Combinatorics.ParkingFunction.OutcomeFiber
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Greedy Parking Outcomes, Parking Tables, and Outcome-Fiber Enumeration

This module formalizes the greedy sequential parking process on `Fin n → Fin n` on top of
`Combinatorics.firstAvailableSpot`, `Combinatorics.classicalOutcome`, and
`Combinatorics.parkingOutcomePerm`, providing the computable outcome permutation `parkPerm?` /
`parkingPerm`, the parking run-length `parkingRunLength` and parking table `parkingTable` of
Colmenarejo et al., and the product formula for the number of parking functions producing a given
outcome permutation.

## Main declarations

* **Greedy sequential parking process**: `Combinatorics.parkFind?`, `Combinatorics.parkFind?_def`,
  `Combinatorics.parkFind?_eq_some_iff`, `Combinatorics.parkFind?_isSome_iff`,
  `Combinatorics.parkCars?`, `Combinatorics.parkCars?_zero`, `Combinatorics.parkCars?_succ_of_lt`,
  `Combinatorics.parkCarPos?`, `Combinatorics.parkCarPos?_def`,
  `Combinatorics.parkCarPos?_isSome_of_parkCars?_isSome`, `Combinatorics.parkCarPos?_inj`,
  `Combinatorics.parkCars?_isSome_iff_isParkingFunction`,
  `Combinatorics.parkCarPos?_isSome_iff_isParkingFunction`.
* **Parking outcome permutations**: `Combinatorics.parkPerm?`,
  `Combinatorics.parkPerm?_isSome_iff`,
  `Combinatorics.parkCarPos?_eq_some_of_parkPerm?_eq_some`,
  `Combinatorics.parkPerm?_eq_some_iff`, `Combinatorics.parkingPerm`,
  `Combinatorics.parkingPerm_def`, `Combinatorics.parkPerm?_eq_some_parkingPerm`,
  `Combinatorics.parkingPerm_eq_iff`, `Combinatorics.parkingPerm_spec`,
  `Combinatorics.parkPerm?_eq_some_iff_parkingPerm`.
* **Parking run-length and parking table**: `Combinatorics.parkingRunLength`,
  `Combinatorics.parkingRunLength_def`, `Combinatorics.one_le_parkingRunLength`,
  `Combinatorics.parkingRunLength_le`, `Combinatorics.le_of_le_parkingRunLength`,
  `Combinatorics.parkingRunLength_eq_iff`,
  `Combinatorics.parkingRunLength_eq_succ_of_forall_le`,
  `Combinatorics.parkingRunLength_eq_one_of_lt`,
  `Combinatorics.parkingRunLength_eq_one_of_val_eq_zero`,
  `Combinatorics.parkingRunLength_of_isOrderIsomorphic`, `Combinatorics.parkingTable`,
  `Combinatorics.parkingTable_def`, `Combinatorics.one_le_parkingTable`,
  `Combinatorics.parkingTable_le`, `Combinatorics.parkingTable_eq_iff`,
  `Combinatorics.apply_lt_of_le_parkingTable`,
  `Combinatorics.parkingTable_eq_of_isOrderIsomorphic`.
* **Outcome-fiber bijection and enumeration**:
  `Combinatorics.parkPerm?_eq_some_iff_le_parkingTable`,
  `Combinatorics.parkingPermFiberEquiv`, `Combinatorics.parkingPermFiberEquiv_apply`,
  `Combinatorics.parkingPermFiberEquiv_symm_apply`,
  `Combinatorics.card_filter_parkPerm?_eq_some`, `Combinatorics.card_filter_parkingPerm_eq`,
  `Combinatorics.sum_prod_parkingTable`.
* **Nontrivial witnesses**: `Combinatorics.parkCars?_witness_fin2`,
  `Combinatorics.parkCars?_none_witness_fin2`, `Combinatorics.parkPerm?_witness_fin2`,
  `Combinatorics.parkPerm?_swap_witness_fin2`,
  `Combinatorics.parkPerm?_none_witness_fin2`, `Combinatorics.perm23154`,
  `Combinatorics.perm23154_def`, `Combinatorics.parkingTable_perm23154`,
  `Combinatorics.prod_parkingTable_perm23154`,
  `Combinatorics.card_filter_parkPerm?_perm23154`,
  `Combinatorics.parkPerm?_fiber_witness_fin5`.

## References

* Lucy Martinez, Doron Zeilberger, *A parking function analog of the Schröder numbers*,
  arXiv:2609.28650 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Greedy sequential parking process and outcome permutations -/

section GreedyParking

/-- Finds the smallest unoccupied slot `s ≥ p` not in `S`, or `none` if every slot `s ≥ p`
already belongs to `S`. Factored onto `Combinatorics.firstAvailableSpot`. -/
@[expose] def parkFind? {n : ℕ} (S : Finset (Fin n)) (p : Fin n) : Option (Fin n) :=
  firstAvailableSpot S p

/-- Characterization of `Combinatorics.parkFind? S p = some s`. -/
theorem parkFind?_eq_some_iff {n : ℕ} {S : Finset (Fin n)} {p s : Fin n} :
    parkFind? S p = some s ↔ p ≤ s ∧ s ∉ S ∧ ∀ t : Fin n, p ≤ t → t < s → t ∈ S :=
  firstAvailableSpot_eq_some_iff

/-- `Combinatorics.parkFind? S p` succeeds if and only if some slot `s ≥ p` lies outside `S`. -/
theorem parkFind?_isSome_iff {n : ℕ} {S : Finset (Fin n)} {p : Fin n} :
    (parkFind? S p).isSome ↔ ∃ s : Fin n, p ≤ s ∧ s ∉ S :=
  firstAvailableSpot_isSome_iff

/-- List-search unfolding of `Combinatorics.parkFind?`. -/
theorem parkFind?_def {n : ℕ} (S : Finset (Fin n)) (p : Fin n) :
    parkFind? S p = ((List.finRange n).filter fun s ↦ decide (p ≤ s ∧ s ∉ S)).head? := by
  let L := (List.finRange n).filter fun u ↦ decide (p ≤ u ∧ u ∉ S)
  have hpw : L.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h).filter _
  have hmem : ∀ u : Fin n, u ∈ L ↔ p ≤ u ∧ u ∉ S := fun u ↦ by simp [L]
  refine Option.ext fun s ↦ ?_
  rw [parkFind?_eq_some_iff]
  change _ ↔ L.head? = some s
  constructor
  · rintro ⟨hps, hsS, hlt⟩
    have hs_mem : s ∈ L := (hmem s).mpr ⟨hps, hsS⟩
    cases hL : L with
    | nil => exact absurd (hL ▸ hs_mem) (by simp)
    | cons s' l' =>
      obtain ⟨hps', hs'S⟩ := (hmem s').mp (hL ▸ List.mem_cons_self)
      have hss' : s' ≤ s := by
        rw [hL] at hs_mem hpw
        rcases List.mem_cons.mp hs_mem with rfl | hsl
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw).1 s hsl)
      rcases eq_or_lt_of_le hss' with rfl | hlt'
      · rfl
      · exact absurd (hlt s' hps' hlt') hs'S
  · intro h
    obtain ⟨l', hl'⟩ := List.head?_eq_some_iff.mp h
    obtain ⟨hps, hsS⟩ := (hmem s).mp (hl' ▸ List.mem_cons_self)
    refine ⟨hps, hsS, fun t hpt hts ↦ ?_⟩
    by_contra htS
    have ht_mem : t ∈ L := (hmem t).mpr ⟨hpt, htS⟩
    rw [hl'] at ht_mem hpw
    rcases List.mem_cons.mp ht_mem with rfl | htl
    · exact lt_irrefl _ hts
    · exact lt_asymm hts ((List.pairwise_cons.mp hpw).1 t htl)

/-- The finset of occupied slots after the first `k` cars park greedily under preference vector
`x`, returning `none` if `k > n` or any of the first `k` cars fails to find a slot. Factored onto
`Combinatorics.classicalOccupiedPrefix` and `Combinatorics.classicalOutcome`. -/
@[expose] def parkCars? {n : ℕ} (x : Fin n → Fin n) (k : ℕ) : Option (Finset (Fin n)) :=
  if k ≤ n ∧ ∀ i : Fin n, i.val < k → (classicalOutcome x i).isSome then
    some (classicalOccupiedPrefix x k)
  else
    none

/-- `Combinatorics.parkCars? x 0` is `some ∅`. -/
@[simp, grind =]
theorem parkCars?_zero {n : ℕ} (x : Fin n → Fin n) : parkCars? x 0 = some ∅ := by
  rw [parkCars?, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Nat.zero_le n,
    fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩ h), classicalOccupiedPrefix]

private theorem parkCars?_eq_some_iff_forall {n : ℕ} {x : Fin n → Fin n} {k : ℕ}
    {S : Finset (Fin n)} :
    parkCars? x k = some S ↔
      k ≤ n ∧ (∀ i : Fin n, i.val < k → (classicalOutcome x i).isSome) ∧
        S = classicalOccupiedPrefix x k := by
  unfold parkCars?
  split_ifs with h
  · exact ⟨fun hs ↦ ⟨h.1, h.2, (Option.some.inj hs).symm⟩,
      fun ⟨_, _, hs⟩ ↦ congrArg some hs.symm⟩
  · exact ⟨fun hs ↦ False.elim hs, fun ⟨hk, hall, _⟩ ↦ absurd ⟨hk, hall⟩ h⟩

/-- Step equation for `Combinatorics.parkCars?` when `k < n`. -/
theorem parkCars?_succ_of_lt {n : ℕ} (x : Fin n → Fin n) {k : ℕ} (hk : k < n) :
    parkCars? x (k + 1) =
      (parkCars? x k).bind fun S ↦ (parkFind? S (x ⟨k, hk⟩)).map fun s ↦ insert s S := by
  by_cases hprev : ∀ i : Fin n, i.val < k → (classicalOutcome x i).isSome
  · have hpk : parkCars? x k = some (classicalOccupiedPrefix x k) := by
      rw [parkCars?, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.le_of_lt hk, hprev⟩ h]
    rw [hpk, Option.bind_some]
    have hfind : parkFind? (classicalOccupiedPrefix x k) (x ⟨k, hk⟩) =
        classicalOutcome x ⟨k, hk⟩ :=
      rfl
    rw [hfind]
    cases hco : classicalOutcome x ⟨k, hk⟩ with
    | none =>
      have hfail : ¬ (k + 1 ≤ n ∧ ∀ i : Fin n, i.val < k + 1 → (classicalOutcome x i).isSome) :=
        fun ⟨_, hall⟩ ↦ by
          have h := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
          rw [hco] at h
          exact Bool.false_ne_true h
      rw [parkCars?, ite_eq_right_iff.mpr fun h ↦ absurd h hfail]
      rfl
    | some s =>
      have hall : ∀ i : Fin n, i.val < k + 1 → (classicalOutcome x i).isSome := fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hprev i hlt
        · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
          rw [hieq, hco]
          rfl
      have hsuc : parkCars? x (k + 1) = some (classicalOccupiedPrefix x (k + 1)) := by
        rw [parkCars?, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, hall⟩ h]
      rw [hsuc, Option.map_some, Option.some.injEq]
      ext t
      have hco' : firstAvailableSpot (classicalOccupiedPrefix x k) (x ⟨k, hk⟩) = some s := hco
      simp only [classicalOccupiedPrefix, hk, ↓reduceDIte, hco', Option.elim_some,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact or_comm
  · have hpk : parkCars? x k = none := by
      rw [parkCars?, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hprev]
    have hfail : ¬ (k + 1 ≤ n ∧ ∀ i : Fin n, i.val < k + 1 → (classicalOutcome x i).isSome) :=
      fun ⟨_, hall⟩ ↦ hprev fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)
    rw [parkCars?, ite_eq_right_iff.mpr fun h ↦ absurd h hfail, hpk]
    rfl

/-- The slot occupied by car `c : Fin n` under greedy sequential parking for `x`, or `none` if
car `c` or an earlier car fails to find a free slot. -/
@[expose] def parkCarPos? {n : ℕ} (x : Fin n → Fin n) (c : Fin n) : Option (Fin n) :=
  (parkCars? x c.val).bind fun S ↦ parkFind? S (x c)

/-- Definitional unfolding of `Combinatorics.parkCarPos?`. -/
theorem parkCarPos?_def {n : ℕ} (x : Fin n → Fin n) (c : Fin n) :
    parkCarPos? x c = (parkCars? x c.val).bind fun S ↦ parkFind? S (x c) := rfl

private theorem parkCarPos?_eq_classicalOutcome {n : ℕ} {x : Fin n → Fin n} {c : Fin n}
    (hprev : ∀ i : Fin n, i.val < c.val → (classicalOutcome x i).isSome) :
    parkCarPos? x c = classicalOutcome x c := by
  have hpk : parkCars? x c.val = some (classicalOccupiedPrefix x c.val) := by
    rw [parkCars?, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.le_of_lt c.isLt, hprev⟩ h]
  rw [parkCarPos?_def, hpk, Option.bind_some]
  rfl

private theorem parkCarPos?_eq_some_iff {n : ℕ} {x : Fin n → Fin n} {c s : Fin n} :
    parkCarPos? x c = some s ↔
      (∀ i : Fin n, i.val < c.val → (classicalOutcome x i).isSome) ∧
        classicalOutcome x c = some s := by
  rw [parkCarPos?_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨S, hS, hfind⟩
    obtain ⟨_, hprev, rfl⟩ := parkCars?_eq_some_iff_forall.mp hS
    exact ⟨hprev, hfind⟩
  · rintro ⟨hprev, hco⟩
    exact ⟨classicalOccupiedPrefix x c.val,
      parkCars?_eq_some_iff_forall.mpr ⟨Nat.le_of_lt c.isLt, hprev, rfl⟩, hco⟩

/-- If `Combinatorics.parkCars? x n` succeeds, then every car `c : Fin n` obtains a parking slot
under `Combinatorics.parkCarPos? x c`. -/
theorem parkCarPos?_isSome_of_parkCars?_isSome {n : ℕ} {x : Fin n → Fin n}
    (h : (parkCars? x n).isSome) (c : Fin n) : (parkCarPos? x c).isSome := by
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, hall, _⟩ := parkCars?_eq_some_iff_forall.mp hS
  rw [parkCarPos?_eq_classicalOutcome fun i hi ↦ hall i (hi.trans c.isLt)]
  exact hall c c.isLt

/-- Distinct cars cannot park in the same slot under `Combinatorics.parkCarPos?`. -/
theorem parkCarPos?_inj {n : ℕ} {x : Fin n → Fin n} {c₁ c₂ : Fin n} {s : Fin n}
    (h₁ : parkCarPos? x c₁ = some s) (h₂ : parkCarPos? x c₂ = some s) : c₁ = c₂ :=
  classicalOutcome_injective_of_eq_some
    (parkCarPos?_eq_some_iff.mp h₁).2 (parkCarPos?_eq_some_iff.mp h₂).2

/-- The greedy sequential parking process completes for all `n` cars if and only if the preference
vector `x` is a parking function. -/
theorem parkCars?_isSome_iff_isParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    (parkCars? x n).isSome ↔ IsParkingFunction x := by
  rw [← forall_classicalOutcome_isSome_iff_isParkingFunction]
  unfold parkCars?
  split_ifs with h
  · exact ⟨fun _ i ↦ h.2 i i.isLt, fun _ ↦ rfl⟩
  · exact ⟨fun hsome ↦ by simp at hsome,
      fun hall ↦ absurd ⟨le_rfl, fun i _ ↦ hall i⟩ h⟩

/-- Every car `c : Fin n` succeeds in finding a parking slot if and only if `x` is a parking
function. -/
theorem parkCarPos?_isSome_iff_isParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    (∀ c : Fin n, (parkCarPos? x c).isSome) ↔ IsParkingFunction x := by
  rw [← forall_classicalOutcome_isSome_iff_isParkingFunction]
  constructor
  · intro h c
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (h c)
    rw [(parkCarPos?_eq_some_iff.mp hs).2]
    rfl
  · intro h c
    rw [parkCarPos?_eq_classicalOutcome fun i _ ↦ h i]
    exact h c

/-- The parking outcome permutation associated to a parking function `x : Fin n → Fin n`.
Factored onto `Combinatorics.parkingOutcomePerm` (`parkingPerm x hx s` is the car parked at
spot `s`, i.e., `(parkingOutcomePerm x hx).symm`). -/
@[expose] def parkingPerm {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    Equiv.Perm (Fin n) :=
  (parkingOutcomePerm x hx).symm

/-- Computable parking outcome permutation of a preference vector `x : Fin n → Fin n`:
returns `some π` where `π s` is the car that parked in slot `s` whenever `x` is a parking
function, and `none` otherwise. -/
@[expose] def parkPerm? {n : ℕ} (x : Fin n → Fin n) : Option (Equiv.Perm (Fin n)) :=
  if hx : IsParkingFunction x then some (parkingPerm x hx) else none

/-- `Combinatorics.parkPerm? x` succeeds if and only if `x` is a parking function. -/
@[simp, grind =]
theorem parkPerm?_isSome_iff {n : ℕ} (x : Fin n → Fin n) :
    (parkPerm? x).isSome ↔ IsParkingFunction x := by
  unfold parkPerm?
  split_ifs with hx <;> simp [hx]

/-- Definitional unfolding of `Combinatorics.parkingPerm`. -/
theorem parkingPerm_def {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    parkingPerm x hx = (parkPerm? x).get ((parkPerm?_isSome_iff x).mpr hx) := by
  simp [parkPerm?, hx]

/-- `Combinatorics.parkPerm? x` equals `some (Combinatorics.parkingPerm x hx)`. -/
theorem parkPerm?_eq_some_parkingPerm {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : parkPerm? x = some (parkingPerm x hx) := by
  simp [parkPerm?, hx]

/-- When `Combinatorics.parkPerm? x = some π`, car `c` parks at slot `π.symm c`. -/
theorem parkCarPos?_eq_some_of_parkPerm?_eq_some {n : ℕ} {x : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} (h : parkPerm? x = some π) (c : Fin n) :
    parkCarPos? x c = some (π.symm c) := by
  have hx : IsParkingFunction x := (parkPerm?_isSome_iff x).mp (by simp [h])
  rw [parkPerm?_eq_some_parkingPerm hx, Option.some.injEq] at h
  subst h
  rw [parkCarPos?_eq_classicalOutcome fun i _ ↦
      (forall_classicalOutcome_isSome_iff_isParkingFunction x).mpr hx i,
    classicalOutcome_eq_some_parkingOutcomePerm x hx c]
  rfl

/-- Exact characterization of the greedy parking outcome: `parkPerm? x = some π` if and only
if every slot `s` receives a car `π s` with `x (π s) ≤ s`, and every intermediate slot
`x (π s) ≤ t < s` receives an earlier car `π t < π s`. -/
theorem parkPerm?_eq_some_iff {n : ℕ} {x : Fin n → Fin n} {π : Equiv.Perm (Fin n)} :
    parkPerm? x = some π ↔
      ∀ s : Fin n, x (π s) ≤ s ∧ ∀ t : Fin n, x (π s) ≤ t → t < s → π t < π s := by
  constructor
  · intro h s
    have hpos := parkCarPos?_eq_some_of_parkPerm?_eq_some h (π s)
    simp only [Equiv.symm_apply_apply] at hpos
    obtain ⟨_, hco⟩ := parkCarPos?_eq_some_iff.mp hpos
    obtain ⟨hxs, _, hbetween⟩ := classicalOutcome_eq_some_iff.mp hco
    refine ⟨hxs, fun t hxt hts ↦ ?_⟩
    obtain ⟨c, hc_lt, hco_c⟩ := mem_classicalOccupiedBefore.mp (hbetween t hxt hts)
    have hx : IsParkingFunction x := (parkPerm?_isSome_iff x).mp (by simp [h])
    have hc_pos : parkCarPos? x c = some t :=
      (parkCarPos?_eq_classicalOutcome fun i _ ↦
        (forall_classicalOutcome_isSome_iff_isParkingFunction x).mpr hx i).trans hco_c
    rw [parkCarPos?_eq_some_of_parkPerm?_eq_some h c] at hc_pos
    have hct : c = π t := π.symm.injective (by simpa using Option.some.inj hc_pos)
    exact hct ▸ hc_lt
  · intro hcond
    have hout : ∀ i : Fin n, classicalOutcome x i = some (π.symm i) := fun i ↦ by
      induction hd : i.val using Nat.strong_induction_on generalizing i with
      | _ d ih =>
        subst hd
        have hi := hcond (π.symm i)
        rw [π.apply_symm_apply] at hi
        refine classicalOutcome_eq_some_iff.mpr ⟨hi.1, ?_, ?_⟩
        · intro hmem
          obtain ⟨k, hki, hkp⟩ := mem_classicalOccupiedBefore.mp hmem
          rw [ih k.val hki k rfl, Option.some.injEq] at hkp
          exact absurd (π.symm.injective hkp) (ne_of_lt hki)
        · intro t hxt hts
          have hkt : π t < i := hi.2 t hxt hts
          refine mem_classicalOccupiedBefore.mpr ⟨π t, hkt, ?_⟩
          rw [ih (π t).val hkt (π t) rfl, Equiv.symm_apply_apply]
    have hx : IsParkingFunction x :=
      (forall_classicalOutcome_isSome_iff_isParkingFunction x).mp fun i ↦ by
        rw [hout i]; rfl
    have hperm : parkingOutcomePerm x hx = π.symm :=
      (parkingOutcomePerm_eq_iff x hx π.symm).mpr hout
    rw [parkPerm?_eq_some_parkingPerm hx, parkingPerm, hperm, Equiv.symm_symm]

/-- Characterization of `Combinatorics.parkingPerm x hx = π`. -/
theorem parkingPerm_eq_iff {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    {π : Equiv.Perm (Fin n)} :
    parkingPerm x hx = π ↔
      ∀ s : Fin n, x (π s) ≤ s ∧ ∀ t : Fin n, x (π s) ≤ t → t < s → π t < π s := by
  rw [← parkPerm?_eq_some_iff]
  constructor
  · rintro rfl; exact parkPerm?_eq_some_parkingPerm hx
  · intro h; apply Option.some.inj; rw [← parkPerm?_eq_some_parkingPerm hx, h]

/-- The permutation `Combinatorics.parkingPerm x hx` satisfies the greedy parking conditions at
every slot `s`. -/
theorem parkingPerm_spec {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (s : Fin n) :
    x (parkingPerm x hx s) ≤ s ∧
      ∀ t : Fin n, x (parkingPerm x hx s) ≤ t → t < s →
        parkingPerm x hx t < parkingPerm x hx s :=
  (parkingPerm_eq_iff hx).mp rfl s

/-- Bridge between `Combinatorics.parkPerm?` and `Combinatorics.parkingPerm`. -/
theorem parkPerm?_eq_some_iff_parkingPerm {n : ℕ} {x : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} :
    parkPerm? x = some π ↔ ∃ hx : IsParkingFunction x, parkingPerm x hx = π := by
  constructor
  · intro h
    have hx : IsParkingFunction x := (parkPerm?_isSome_iff x).mp (by simp [h])
    refine ⟨hx, Option.some.inj ?_⟩
    rw [← parkPerm?_eq_some_parkingPerm hx, h]
  · rintro ⟨hx, rfl⟩; exact parkPerm?_eq_some_parkingPerm hx

end GreedyParking

/-! ### Parking run-lengths and parking tables -/

section RunLengthAndTable

/-- The parking run-length of a sequence `w : Fin n → α` at index `i : Fin n`: the largest
`k ∈ {1, ..., i.val + 1}` such that `w j ≤ w i` for all indices `j` in `[i.val + 1 - k, i.val]`.
-/
@[expose] def parkingRunLength {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) : ℕ :=
  ((Finset.Icc 1 (i.val + 1)).filter fun k ↦
    ∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → w j ≤ w i).max'
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
      fun j hlo hhi ↦ (Fin.ext (by omega) : j = i) ▸ le_rfl⟩⟩

/-- Definitional unfolding of `Combinatorics.parkingRunLength`. -/
theorem parkingRunLength_def {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) :
    parkingRunLength w i =
      ((Finset.Icc 1 (i.val + 1)).filter fun k ↦
        ∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → w j ≤ w i).max'
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
          fun j hlo hhi ↦ (Fin.ext (by omega) : j = i) ▸ le_rfl⟩⟩ := rfl

/-- Every parking run-length is at least `1`. -/
theorem one_le_parkingRunLength {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) : 1 ≤ parkingRunLength w i :=
  Finset.le_max' _ 1 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
    fun j hlo hhi ↦ (Fin.ext (by omega) : j = i) ▸ le_rfl⟩)

/-- The parking run-length at index `i` is at most `i.val + 1`. -/
theorem parkingRunLength_le {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) : parkingRunLength w i ≤ i.val + 1 := by
  have hmem := Finset.max'_mem ((Finset.Icc 1 (i.val + 1)).filter fun k ↦
    ∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → w j ≤ w i)
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
      fun j hlo hhi ↦ (Fin.ext (by omega) : j = i) ▸ le_rfl⟩⟩
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2

/-- Downward closure of `Combinatorics.parkingRunLength`: if `k ≤ parkingRunLength w i`, then
`w j ≤ w i` for every `j` with `i.val + 1 - k ≤ j.val` and `j ≤ i`. -/
theorem le_of_le_parkingRunLength {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} {i j : Fin n} {k : ℕ} (hk : k ≤ parkingRunLength w i)
    (hlo : i.val + 1 - k ≤ j.val) (hhi : j ≤ i) : w j ≤ w i := by
  have hmem := Finset.max'_mem ((Finset.Icc 1 (i.val + 1)).filter fun m ↦
    ∀ t : Fin n, i.val + 1 - m ≤ t.val → t.val ≤ i.val → w t ≤ w i)
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos i.val⟩,
      fun t hlo' hhi' ↦ (Fin.ext (by omega) : t = i) ▸ le_rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2 j (Nat.le_trans (Nat.sub_le_sub_left hk _) hlo) hhi

/-- Exact characterization of `Combinatorics.parkingRunLength w i = k`. -/
theorem parkingRunLength_eq_iff {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) (k : ℕ) :
    parkingRunLength w i = k ↔
      1 ≤ k ∧ k ≤ i.val + 1 ∧
        (∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → w j ≤ w i) ∧
        (∀ hlt : k < i.val + 1, w i < w ⟨i.val - k, by omega⟩) := by
  constructor
  · rintro rfl
    refine ⟨one_le_parkingRunLength w i, parkingRunLength_le w i,
      fun j hlo hhi ↦ le_of_le_parkingRunLength le_rfl hlo hhi, fun hlt ↦ ?_⟩
    have hnot : parkingRunLength w i + 1 ∉ (Finset.Icc 1 (i.val + 1)).filter fun m ↦
        ∀ j : Fin n, i.val + 1 - m ≤ j.val → j.val ≤ i.val → w j ≤ w i := fun hmem ↦ by
      have hle := Finset.le_max' _ (parkingRunLength w i + 1) hmem
      change parkingRunLength w i + 1 ≤ parkingRunLength w i at hle
      omega
    rw [Finset.mem_filter, Finset.mem_Icc] at hnot
    push Not at hnot
    obtain ⟨j, hlo, hhi, hw⟩ := hnot ⟨by omega, by omega⟩
    have hlt_le : parkingRunLength w i ≤ i.val := Nat.lt_succ_iff.mp hlt
    have hj_lt : j.val < i.val + 1 - parkingRunLength w i := by
      by_contra hge
      exact not_lt_of_ge (le_of_le_parkingRunLength le_rfl (not_lt.mp hge) hhi) hw
    have hj_eq : j = ⟨i.val - parkingRunLength w i, by omega⟩ := by
      ext; dsimp only; omega
    rwa [← hj_eq]
  · rintro ⟨hk1, hki, hle, hlt⟩
    have hk_mem : k ∈ (Finset.Icc 1 (i.val + 1)).filter fun m ↦
        ∀ j : Fin n, i.val + 1 - m ≤ j.val → j.val ≤ i.val → w j ≤ w i :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hki⟩, hle⟩
    refine le_antisymm ?_ (Finset.le_max' _ k hk_mem)
    by_contra hgt
    have hk_lt : k < i.val + 1 := lt_of_lt_of_le (lt_of_not_ge hgt) (parkingRunLength_le w i)
    have hle' := le_of_le_parkingRunLength (j := ⟨i.val - k, by omega⟩)
      (Nat.succ_le_of_lt (lt_of_not_ge hgt)) (by dsimp; omega) (by change i.val - k ≤ i.val; omega)
    exact not_lt_of_ge hle' (hlt hk_lt)

/-- If `w j ≤ w i` for all `j ≤ i`, then `Combinatorics.parkingRunLength w i = i.val + 1`. -/
theorem parkingRunLength_eq_succ_of_forall_le {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} {i : Fin n} (h : ∀ j : Fin n, j ≤ i → w j ≤ w i) :
    parkingRunLength w i = i.val + 1 := by
  refine le_antisymm (parkingRunLength_le w i) (Finset.le_max' _ (i.val + 1) ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩, fun j _ hji ↦ h j hji⟩

/-- If `w i < w j` at the immediately preceding index `j` (`j.val + 1 = i.val`), then
`Combinatorics.parkingRunLength w i = 1`. -/
theorem parkingRunLength_eq_one_of_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} {i j : Fin n} (hj : j.val + 1 = i.val) (h : w i < w j) :
    parkingRunLength w i = 1 := by
  refine le_antisymm ?_ (one_le_parkingRunLength w i)
  by_contra hgt
  have h2 : 2 ≤ parkingRunLength w i := by omega
  exact not_lt_of_ge
    (le_of_le_parkingRunLength (j := j) h2 (by omega) (by change j.val ≤ i.val; omega)) h

/-- At index `i` with `i.val = 0`, the parking run-length is `1`. -/
@[grind =]
theorem parkingRunLength_eq_one_of_val_eq_zero {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) {i : Fin n} (hi : i.val = 0) : parkingRunLength w i = 1 :=
  le_antisymm (by simpa [hi] using parkingRunLength_le w i) (one_le_parkingRunLength w i)

/-- Order-isomorphic sequences have identical parking run-lengths at every index. -/
theorem parkingRunLength_of_isOrderIsomorphic {n : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {w₁ : Fin n → α} {w₂ : Fin n → β}
    (h : IsOrderIsomorphic w₁ w₂) (i : Fin n) :
    parkingRunLength w₁ i = parkingRunLength w₂ i := by
  have hle : ∀ a b : Fin n, w₁ a ≤ w₁ b ↔ w₂ a ≤ w₂ b := fun a b ↦ by
    rw [← not_lt, ← not_lt, (isOrderIsomorphic_def w₁ w₂).mp h b a]
  refine ((parkingRunLength_eq_iff w₂ i (parkingRunLength w₁ i)).mpr ?_).symm
  have h1 := (parkingRunLength_eq_iff w₁ i (parkingRunLength w₁ i)).mp rfl
  refine ⟨h1.1, h1.2.1, fun j hlo hhi ↦ (hle j i).mp (h1.2.2.1 j hlo hhi), fun hlt ↦ ?_⟩
  exact ((isOrderIsomorphic_def w₁ w₂).mp h _ _).mp (h1.2.2.2 hlt)

/-- The parking table of a permutation `π : Equiv.Perm (Fin n)`: at slot `i`, `parkingTable π i`
is `parkingRunLength π i`, counting valid preferences for car `π i`. -/
@[expose] def parkingTable {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  parkingRunLength π i

/-- Definitional unfolding of `Combinatorics.parkingTable`. -/
theorem parkingTable_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    parkingTable π i = parkingRunLength π i := rfl

/-- Every entry of `Combinatorics.parkingTable` is at least `1`. -/
theorem one_le_parkingTable {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    1 ≤ parkingTable π i :=
  one_le_parkingRunLength π i

/-- Every entry of `Combinatorics.parkingTable π` at slot `i` is at most `i.val + 1`. -/
theorem parkingTable_le {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    parkingTable π i ≤ i.val + 1 :=
  parkingRunLength_le π i

/-- Characterization of `Combinatorics.parkingTable π i = k`. -/
theorem parkingTable_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :
    parkingTable π i = k ↔
      1 ≤ k ∧ k ≤ i.val + 1 ∧
        (∀ j : Fin n, i.val + 1 - k ≤ j.val → j.val ≤ i.val → π j ≤ π i) ∧
        (∀ hlt : k < i.val + 1, π i < π ⟨i.val - k, by omega⟩) :=
  parkingRunLength_eq_iff π i k

/-- For any `j < i` within the parking run of `π` at slot `i`, `π j < π i`. -/
theorem apply_lt_of_le_parkingTable {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (hlo : i.val + 1 - parkingTable π i ≤ j.val) (hhi : j < i) : π j < π i :=
  lt_of_le_of_ne
    (le_of_le_parkingRunLength (w := π) le_rfl hlo hhi.le)
    (π.injective.ne (ne_of_lt hhi))

/-- If `π : Equiv.Perm (Fin n)` is order-isomorphic to a sequence `w : Fin n → α`, then the
parking table of `π` agrees with `Combinatorics.parkingRunLength w`. -/
theorem parkingTable_eq_of_isOrderIsomorphic {n : ℕ} {α : Type*} [LinearOrder α]
    (π : Equiv.Perm (Fin n)) (w : Fin n → α) (h : IsOrderIsomorphic π w) (i : Fin n) :
    parkingTable π i = parkingRunLength w i :=
  parkingRunLength_of_isOrderIsomorphic h i

end RunLengthAndTable

/-! ### Colmenarejo et al. outcome-fiber bijection and enumeration -/

section FiberEnumeration

private theorem mem_parkingTable_interval_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i a : Fin n) :
    (a ≤ i ∧ ∀ t : Fin n, a ≤ t → t < i → π t < π i) ↔
      i.val + 1 - parkingTable π i ≤ a.val ∧ a.val ≤ i.val := by
  constructor
  · rintro ⟨hai, hlt⟩
    refine ⟨?_, hai⟩
    by_contra hnot
    have hk_lt : parkingTable π i < i.val + 1 := by omega
    have hk1 : 1 ≤ parkingTable π i := one_le_parkingTable π i
    let t : Fin n := ⟨i.val - parkingTable π i, by omega⟩
    have hat : a ≤ t := by change a.val ≤ i.val - parkingTable π i; omega
    have hti : t < i := by change i.val - parkingTable π i < i.val; omega
    have hlt2 := ((parkingTable_eq_iff π i (parkingTable π i)).mp rfl).2.2.2 hk_lt
    exact lt_asymm (hlt t hat hti) hlt2
  · rintro ⟨hlo, hhi⟩
    exact ⟨hhi, fun t hat hti ↦ apply_lt_of_le_parkingTable (by omega) hti⟩

/-- Coordinate-interval characterization of the outcome fiber: `parkPerm? x = some π` if
and only if for every slot `i`, the preference `(x (π i)).val` satisfies
`i.val + 1 - parkingTable π i ≤ (x (π i)).val ≤ i.val`. -/
theorem parkPerm?_eq_some_iff_le_parkingTable {n : ℕ} {x : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} :
    parkPerm? x = some π ↔
      ∀ i : Fin n, i.val + 1 - parkingTable π i ≤ (x (π i)).val ∧ (x (π i)).val ≤ i.val := by
  rw [parkPerm?_eq_some_iff]
  exact forall_congr' fun i ↦ mem_parkingTable_interval_iff π i (x (π i))

private theorem dep_shift_eq {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : (i : Fin n) → Fin (parkingTable π i)) {j i : Fin n} (hji : j = i) :
    j.val + 1 - parkingTable π j + (f j).val = i.val + 1 - parkingTable π i + (f i).val := by
  subst hji; rfl

/-- **Colmenarejo et al. fiber bijection**: for any permutation `π : Equiv.Perm (Fin n)`, the
fiber `{x : Fin n → Fin n // parkPerm? x = some π}` is in canonical bijection with the
Cartesian box `(i : Fin n) → Fin (parkingTable π i)`. -/
@[expose] def parkingPermFiberEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    {x : Fin n → Fin n // parkPerm? x = some π} ≃
      ((i : Fin n) → Fin (parkingTable π i)) where
  toFun := fun ⟨x, hx⟩ i ↦
    ⟨(x (π i)).val - (i.val + 1 - parkingTable π i), by
      have hcond := (mem_parkingTable_interval_iff π i (x (π i))).mp
        ((parkPerm?_eq_some_iff.mp hx) i)
      have h1 := one_le_parkingTable π i
      have h2 := parkingTable_le π i
      omega⟩
  invFun f :=
    ⟨fun c ↦
      ⟨(π.symm c).val + 1 - parkingTable π (π.symm c) + (f (π.symm c)).val, by
        have hlt := (f (π.symm c)).isLt
        have hle := parkingTable_le π (π.symm c)
        have hci := (π.symm c).isLt
        omega⟩,
      parkPerm?_eq_some_iff.mpr fun i ↦ by
        rw [mem_parkingTable_interval_iff]
        have hsh := dep_shift_eq π f (π.symm_apply_apply i)
        have hlt := (f i).isLt
        have hle := parkingTable_le π i
        dsimp only at hsh ⊢
        omega⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    ext c
    have hcond := (mem_parkingTable_interval_iff π (π.symm c) (x c)).mp
      (by simpa using (parkPerm?_eq_some_iff.mp hx) (π.symm c))
    simp only [Equiv.apply_symm_apply]
    omega
  right_inv f := by
    ext i
    have hsh := dep_shift_eq π f (π.symm_apply_apply i)
    have h1 := one_le_parkingTable π i
    have h2 := parkingTable_le π i
    dsimp only at hsh ⊢
    omega

/-- Forward evaluation of `Combinatorics.parkingPermFiberEquiv`. -/
@[simp, grind =]
theorem parkingPermFiberEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : {x : Fin n → Fin n // parkPerm? x = some π}) (i : Fin n) :
    (parkingPermFiberEquiv π x i).val =
      (x.val (π i)).val - (i.val + 1 - parkingTable π i) := rfl

/-- Inverse evaluation of `Combinatorics.parkingPermFiberEquiv`. -/
@[simp, grind =]
theorem parkingPermFiberEquiv_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : (i : Fin n) → Fin (parkingTable π i)) (c : Fin n) :
    (((parkingPermFiberEquiv π).symm f).val c).val =
      (π.symm c).val + 1 - parkingTable π (π.symm c) + (f (π.symm c)).val := rfl

/-- **Outcome-fiber product formula**: for every `π : Equiv.Perm (Fin n)`, the number of
preference vectors with parking outcome `π` equals `∏ i : Fin n, parkingTable π i`. -/
theorem card_filter_parkPerm?_eq_some {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun x : Fin n → Fin n ↦ parkPerm? x = some π).card =
      ∏ i : Fin n, parkingTable π i := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (parkingPermFiberEquiv π), Fintype.card_pi]
  simp

/-- Variant of `Combinatorics.card_filter_parkPerm?_eq_some` over the subtype
`{x : Fin n → Fin n // IsParkingFunction x}` using `Combinatorics.parkingPerm`. -/
theorem card_filter_parkingPerm_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun x : {x : Fin n → Fin n // IsParkingFunction x} ↦
        parkingPerm x.val x.property = π).card =
      ∏ i : Fin n, parkingTable π i := by
  rw [← card_filter_parkPerm?_eq_some π]
  refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact parkPerm?_eq_some_iff_parkingPerm.mpr ⟨x.property, hx⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hy_pf, hperm⟩ := parkPerm?_eq_some_iff_parkingPerm.mp hy
    exact ⟨⟨y, hy_pf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperm⟩, rfl⟩

/-- Summing the outcome-fiber product `∏ i : Fin n, parkingTable π i` over all permutations
`π : Equiv.Perm (Fin n)` recovers `(n + 1) ^ (n - 1)`. -/
theorem sum_prod_parkingTable (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n), (∏ i : Fin n, parkingTable π i) = (n + 1) ^ (n - 1) := by
  classical
  simp_rw [← card_filter_parkPerm?_eq_some]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun π : Equiv.Perm (Fin n) ↦
        Finset.univ.filter fun x : Fin n → Fin n ↦ parkPerm? x = some π) =
        parkingFunctions n := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        mem_parkingFunctions, ← parkPerm?_isSome_iff, Option.isSome_iff_exists]
    rw [huniv, card_parkingFunctions]
  · intro π₁ _ π₂ _ hne
    exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
      hne (Option.some.inj ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))

end FiberEnumeration

/-! ### Nontrivial concrete witnesses -/

section Witnesses

/-- Positive greedy parking witness on `Fin 2`: `parkCars? ![0, 1] 2` succeeds. -/
theorem parkCars?_witness_fin2 :
    (parkCars? (![0, 1] : Fin 2 → Fin 2) 2).isSome := by decide

/-- Negative greedy parking witness on `Fin 2`: `parkCars? ![1, 1] 2 = none`. -/
theorem parkCars?_none_witness_fin2 :
    parkCars? (![1, 1] : Fin 2 → Fin 2) 2 = none := by decide

/-- Positive outcome witness on `Fin 2`: `![0, 1]` parks to the identity permutation `1`. -/
theorem parkPerm?_witness_fin2 :
    parkPerm? (![0, 1] : Fin 2 → Fin 2) = some 1 := by decide

/-- Positive swap outcome witness on `Fin 2`: `![1, 0]` parks to `Equiv.swap 0 1`. -/
theorem parkPerm?_swap_witness_fin2 :
    parkPerm? (![1, 0] : Fin 2 → Fin 2) = some (Equiv.swap 0 1) := by decide

/-- Negative outcome witness on `Fin 2`: `![1, 1]` fails to park (`none`). -/
theorem parkPerm?_none_witness_fin2 :
    parkPerm? (![1, 1] : Fin 2 → Fin 2) = none := by decide

/-- The permutation `23154` on `Fin 5` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 4, 4 ↦ 3`). -/
@[expose] def perm23154 : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 0, 4, 3]
  invFun := ![2, 0, 1, 4, 3]
  left_inv := by decide
  right_inv := by decide

/-- Definitional unfolding of `Combinatorics.perm23154`. -/
theorem perm23154_def :
    perm23154 =
      ({ toFun := ![1, 2, 0, 4, 3]
         invFun := ![2, 0, 1, 4, 3]
         left_inv := by decide
         right_inv := by decide } : Equiv.Perm (Fin 5)) := rfl

/-- The parking table of `23154` on `Fin 5` is `[1, 2, 1, 4, 1]`. -/
theorem parkingTable_perm23154 :
    (List.finRange 5).map (parkingTable perm23154) = [1, 2, 1, 4, 1] := by decide

/-- The parking table fiber product of `23154` on `Fin 5` equals `8`. -/
theorem prod_parkingTable_perm23154 :
    (∏ i : Fin 5, parkingTable perm23154 i) = 8 := by
  rw [Fin.prod_univ_five]
  have h0 : parkingTable perm23154 0 = 1 := by decide
  have h1 : parkingTable perm23154 1 = 2 := by decide
  have h2 : parkingTable perm23154 2 = 1 := by decide
  have h3 : parkingTable perm23154 3 = 4 := by decide
  have h4 : parkingTable perm23154 4 = 1 := by decide
  rw [h0, h1, h2, h3, h4]
  rfl

/-- Exactly `8` preference vectors in `Fin 5 → Fin 5` park to `23154`. -/
theorem card_filter_parkPerm?_perm23154 :
    (Finset.univ.filter fun x : Fin 5 → Fin 5 ↦ parkPerm? x = some perm23154).card = 8 :=
  (card_filter_parkPerm?_eq_some perm23154).trans prod_parkingTable_perm23154

/-- Concrete parking function `![2, 0, 0, 4, 0]` on `Fin 5` whose outcome is `23154`. -/
theorem parkPerm?_fiber_witness_fin5 :
    parkPerm? (![2, 0, 0, 4, 0] : Fin 5 → Fin 5) = some perm23154 := by decide

end Witnesses

end Combinatorics
