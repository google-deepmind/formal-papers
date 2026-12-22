module

public import PaperLib.Optimization.Scheduling.Preemptive.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Horn's Preemptive Unit-Slot Earliest Deadline First Algorithm

Formalizes W. A. Horn's (1974) preemptive unit-slot Earliest Deadline First (EDF) algorithm for
single-machine deadline feasibility ($1 \mid \mathrm{pmtn}; r_j, p_j, D_j \mid -$) in the presence
of a finite set of blocked/unavailable unit time slots $B \subset \mathbb{N}$:

- **Deadline-and-blocked-slot feasibility (`IsDeadlineFeasibleAvoiding`)**: every blocked slot
  $t \in B$ is idle (`none`), each job $j$ receives exact processing $p_j$, and every slot assigned
  to $j$ satisfies $r_j \le t < D_j$.
- **Online slot-by-slot EDF (`hornEdfSchedule`, `hornEdfSucceeds`)**: sweeps slots
  $t = 0, 1, \dots, H - 1$ sequentially, leaving $t \in B$ idle and otherwise scheduling an
  eligible unfinished job minimizing $(D_j, j)$ lexicographically.
- **Deadline-order earliest-slot EDF (`hornEdfDeadlineOrder`) & equivalence
  (`hornEdfOnline_eq_deadlineOrder`)**: iterates over jobs sorted in ascending lexicographic
  order of $(D_j, j)$ and assigns each job $j$ to its $p_j$ earliest unblocked free slots in
  $[r_j, \min(H, D_j))$, producing the exact same schedule as online EDF.
- **Soundness and completeness (`horn_edf_sound`, `horn_edf_complete`, `horn_edf_iff`)**: proves
  under standard Lean axioms that when $\forall j,\, D_j \le H$, a feasible schedule avoiding $B$
  exists if and only if `hornEdfSucceeds` holds, in which case `hornEdfSchedule` is feasible.

## Main declarations

- `PreemptiveScheduling.IsDeadlineFeasibleAvoiding`,
  `PreemptiveScheduling.isDeadlineFeasibleAvoiding_def`,
  `PreemptiveScheduling.isDeadlineFeasibleAvoiding_iff`.
- `PreemptiveScheduling.isPreemptiveFeasible_ofUnitList_of_isDeadlineFeasibleAvoiding`.
- `PreemptiveScheduling.edfSortedJobs`, `PreemptiveScheduling.hornEdfSchedule`,
  `PreemptiveScheduling.hornEdfSucceeds`, `PreemptiveScheduling.hornEdfSucceeds_def`,
  `PreemptiveScheduling.hornEdfSucceeds_iff`.
- `PreemptiveScheduling.hornEdfDeadlineOrder`,
  `PreemptiveScheduling.hornEdfOnline_eq_deadlineOrder`.
- `PreemptiveScheduling.horn_edf_sound`, `PreemptiveScheduling.horn_edf_complete`,
  `PreemptiveScheduling.horn_edf_iff`.

## Source correspondence

Corresponds to W. A. Horn, *Some simple scheduling algorithms*, Naval Research Logistics Quarterly
21 (1974), 177–185 (Section 2, preemptive unit-slot EDF feasibility with unavailable intervals).

## References

* Artem Fomin, Boris Goldengorin, *An efficient model for the preemptive single machine
  scheduling of equal-length jobs*, arXiv:2012.08152 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PreemptiveScheduling

/-! ### Deadline-and-blocked-slot feasibility -/

section Feasibility

variable {J : Type*}

/-- A discrete unit-slot schedule `u : List (Option J)` is deadline-feasible avoiding blocked
slots `B` for `(r, p, D)` if every slot `t ∈ B` is idle (`none`), every job `j` receives `p j`
unit slots, and every slot assigned to `j` lies in `[r j, D j)`. -/
@[expose]
def IsDeadlineFeasibleAvoiding (r p D : J → ℕ) (B : Finset ℕ) (u : List (Option J)) : Prop :=
  (∀ (t : ℕ) (ht : t < u.length), t ∈ B → u[t] = none) ∧
    (∀ j : J, u.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = p j) ∧
    (∀ (t : ℕ) (ht : t < u.length) (j : J), u[t] = some j → r j ≤ t ∧ t < D j)

lemma isDeadlineFeasibleAvoiding_def (r p D : J → ℕ) (B : Finset ℕ) (u : List (Option J)) :
    IsDeadlineFeasibleAvoiding r p D B u =
      ((∀ (t : ℕ) (ht : t < u.length), t ∈ B → u[t] = none) ∧
        (∀ j : J, u.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = p j) ∧
        (∀ (t : ℕ) (ht : t < u.length) (j : J), u[t] = some j → r j ≤ t ∧ t < D j)) :=
  rfl

lemma isDeadlineFeasibleAvoiding_iff (r p D : J → ℕ) (B : Finset ℕ) (u : List (Option J)) :
    IsDeadlineFeasibleAvoiding r p D B u ↔
      (∀ (t : ℕ) (ht : t < u.length), t ∈ B → u[t] = none) ∧
        (∀ j : J, u.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = p j) ∧
        (∀ (t : ℕ) (ht : t < u.length) (j : J), u[t] = some j → r j ≤ t ∧ t < D j) :=
  Iff.rfl

/-- Any discrete schedule satisfying `IsDeadlineFeasibleAvoiding` induces a continuous-time
`IsPreemptiveFeasible` schedule via `ofUnitList` whose slots all complete by their deadlines. -/
theorem isPreemptiveFeasible_ofUnitList_of_isDeadlineFeasibleAvoiding
    {r p D : J → ℕ} {B : Finset ℕ} {u : List (Option J)}
    (hfeas : IsDeadlineFeasibleAvoiding r p D B u) :
    IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) (ofUnitList u) ∧
      ∀ s ∈ (ofUnitList u).slots, s.stop ≤ (D s.job : ℝ) := by
  rcases hfeas with ⟨_, hcnt, hwin⟩
  refine ⟨⟨fun j ↦ ?_, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
  · rw [procTime_ofUnitList, hcnt j]
  · rw [ofUnitList_slots_mem_iff] at hs
    rcases hs with ⟨t, ht, j, hget, ha, _, hj⟩
    rw [ha, hj]
    dsimp only
    exact_mod_cast (hwin t ht j hget).1
  · rw [ofUnitList_slots_mem_iff] at hs
    rcases hs with ⟨t, ht, j, hget, _, hb, hj⟩
    rw [hb, hj]
    have hlt : t + 1 ≤ D j := (hwin t ht j hget).2
    exact_mod_cast hlt

end Feasibility

/-! ### Canonical lexicographic EDF ordering and online algorithm -/

section Algorithms

variable {J : Type*}

/-- Number of unit slots assigned to `j` in `u`. -/
def slotCount [DecidableEq J] (u : List (Option J)) (j : J) : ℕ :=
  u.countP (fun x ↦ decide (x = some j))

private lemma slotCount_eq_classical [DecidableEq J] (u : List (Option J)) (j : J) :
    slotCount u j = u.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) := by
  refine List.countP_congr fun x _ ↦ ?_
  by_cases h : x = some j <;> simp [h]

private lemma slotCount_append_singleton [DecidableEq J]
    (u : List (Option J)) (x : Option J) (j : J) :
    slotCount (u ++ [x]) j = slotCount u j + if x = some j then 1 else 0 := by
  simp only [slotCount, List.countP_append, List.countP_cons, List.countP_nil, zero_add]
  by_cases hx : x = some j <;> simp [hx]

private lemma slotCount_eq_zero_of_forall_ne [DecidableEq J] {u : List (Option J)} {j : J}
    (h : ∀ x ∈ u, x ≠ some j) : slotCount u j = 0 := by
  rw [slotCount, List.countP_eq_zero]
  intro x hx hd
  exact h x hx (of_decide_eq_true hd)

/-- Jobs of `J` sorted in ascending lexicographic order of `(D j, j)`. -/
@[expose]
def edfSortedJobs [Fintype J] [LinearOrder J] (D : J → ℕ) : List J :=
  ((Finset.univ.image fun j : J ↦ toLex (D j, j)).sort (· ≤ ·)).map fun p ↦ (ofLex p).2

private lemma edfSortedJobs_nodup [Fintype J] [LinearOrder J] (D : J → ℕ) :
    (edfSortedJobs D).Nodup := by
  unfold edfSortedJobs
  refine (Finset.sort_nodup _ _).map_on fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
  rw [Finset.mem_sort, Finset.mem_image] at hp₁ hp₂
  rcases hp₁ with ⟨j₁, _, rfl⟩
  rcases hp₂ with ⟨j₂, _, rfl⟩
  dsimp at heq
  subst heq
  rfl

private lemma mem_edfSortedJobs [Fintype J] [LinearOrder J] (D : J → ℕ) (j : J) :
    j ∈ edfSortedJobs D := by
  unfold edfSortedJobs
  rw [List.mem_map]
  refine ⟨toLex (D j, j), ?_, rfl⟩
  rw [Finset.mem_sort]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

private lemma edfSortedJobs_pairwise [Fintype J] [LinearOrder J] (D : J → ℕ) :
    (edfSortedJobs D).Pairwise (fun a b ↦ D a < D b ∨ (D a = D b ∧ a < b)) := by
  let s := (Finset.univ.image fun j : J ↦ toLex (D j, j)).sort (· ≤ ·)
  have hle : s.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : s.Nodup := Finset.sort_nodup _ _
  rw [edfSortedJobs, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map]
  have hs_le : s[i] ≤ s[j] := (List.pairwise_iff_getElem.mp hle) i j hi hj hij
  have hs_ne : s[i] ≠ s[j] := fun h ↦ hij.ne ((hnd.getElem_inj_iff).mp h)
  have hs_lt : s[i] < s[j] := lt_of_le_of_ne hs_le hs_ne
  have hmem_i : s[i] ∈ Finset.univ.image fun k : J ↦ toLex (D k, k) :=
    (Finset.mem_sort _).mp (List.getElem_mem hi)
  have hmem_j : s[j] ∈ Finset.univ.image fun k : J ↦ toLex (D k, k) :=
    (Finset.mem_sort _).mp (List.getElem_mem hj)
  rcases Finset.mem_image.mp hmem_i with ⟨a, _, ha⟩
  rcases Finset.mem_image.mp hmem_j with ⟨b, _, hb⟩
  rw [← ha, ← hb] at hs_lt ⊢
  exact Prod.Lex.lt_iff.mp hs_lt

/-- Single online EDF step at time `t` with prefix schedule `acc` over priority list `L`. -/
def onlineEdfStep [DecidableEq J] (r p D : J → ℕ) (B : Finset ℕ) (L : List J)
    (acc : List (Option J)) (t : ℕ) : Option J :=
  if t ∈ B then none
  else L.find? fun j ↦ decide (r j ≤ t ∧ t < D j ∧ slotCount acc j < p j)

/-- Online EDF schedule construction of length `n` using priority list `L`. -/
def onlineEdfAux [DecidableEq J] (r p D : J → ℕ) (B : Finset ℕ) (L : List J) :
    ℕ → List (Option J)
  | 0 => []
  | n + 1 =>
    let acc := onlineEdfAux r p D B L n
    acc ++ [onlineEdfStep r p D B L acc n]

private lemma onlineEdfAux_length [DecidableEq J] (r p D : J → ℕ) (B : Finset ℕ)
    (L : List J) (n : ℕ) :
    (onlineEdfAux r p D B L n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [onlineEdfAux, ih]

private lemma onlineEdfAux_take [DecidableEq J] (r p D : J → ℕ) (B : Finset ℕ) (L : List J)
    {k n : ℕ} (hkn : k ≤ n) :
    (onlineEdfAux r p D B L n).take k = onlineEdfAux r p D B L k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    rfl
  | succ n ih =>
    rcases Nat.of_le_succ hkn with hkn' | rfl
    · simp only [onlineEdfAux]
      rw [List.take_append_of_le_length (by rw [onlineEdfAux_length]; exact hkn'), ih hkn']
    · exact List.take_of_length_le (by rw [onlineEdfAux_length])

private lemma onlineEdfAux_getElem [DecidableEq J] (r p D : J → ℕ) (B : Finset ℕ) (L : List J)
    {t n : ℕ} (ht : t < n) :
    (onlineEdfAux r p D B L n)[t]'(by rw [onlineEdfAux_length]; exact ht) =
      onlineEdfStep r p D B L (onlineEdfAux r p D B L t) t := by
  have htake := onlineEdfAux_take r p D B L (Nat.succ_le_of_lt ht)
  have hget : (onlineEdfAux r p D B L n)[t]'(by rw [onlineEdfAux_length]; exact ht) =
      (onlineEdfAux r p D B L (t + 1))[t]'(by
        rw [onlineEdfAux_length]; exact Nat.lt_succ_self t) := by
    simp only [← htake, List.getElem_take]
  rw [hget]
  simp only [onlineEdfAux]
  rw [List.getElem_append_right (by rw [onlineEdfAux_length])]
  simp [onlineEdfAux_length]

private lemma onlineEdfAux_mem_list [DecidableEq J] (r p D : J → ℕ) (B : Finset ℕ) (L : List J)
    {n t : ℕ} (ht : t < n) {j : J}
    (hj : (onlineEdfAux r p D B L n)[t]'(by rw [onlineEdfAux_length]; exact ht) = some j) :
    j ∈ L := by
  rw [onlineEdfAux_getElem r p D B L ht] at hj
  dsimp [onlineEdfStep] at hj
  split_ifs at hj with hB
  exact List.mem_of_find?_eq_some hj

/-- Online slot-by-slot Earliest Deadline First (EDF) schedule over horizon `H` avoiding
blocked slots `B`: at each slot `t = 0, …, H - 1`, leaves `t ∈ B` idle (`none`) and otherwise
schedules an eligible unfinished job minimizing `(D j, j)` lexicographically. -/
@[expose]
def hornEdfSchedule [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ)
    (H : ℕ) : List (Option J) :=
  onlineEdfAux r p D B (edfSortedJobs D) H

lemma hornEdfSchedule_length [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ)
    (H : ℕ) : (hornEdfSchedule r p D B H).length = H :=
  onlineEdfAux_length r p D B (edfSortedJobs D) H

/-- Predicate asserting that online EDF completes all processing requirements `p` within
horizon `H`. -/
@[expose]
def hornEdfSucceeds [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ)
    (H : ℕ) : Prop :=
  ∀ j : J, (hornEdfSchedule r p D B H).countP
    (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = p j

lemma hornEdfSucceeds_def [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ) :
    hornEdfSucceeds r p D B H =
      (∀ j : J, (hornEdfSchedule r p D B H).countP
        (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = p j) :=
  rfl

lemma hornEdfSucceeds_iff [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ) :
    hornEdfSucceeds r p D B H ↔
      ∀ j : J, (hornEdfSchedule r p D B H).countP
        (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = p j :=
  Iff.rfl

/-- Greedily assigns up to `rem` units of job `j` to the earliest unblocked free slots starting at
index `t` within `[rj, Dj)`. -/
def assignEarliestSlots (B : Finset ℕ) (rj Dj : ℕ) (j : J) :
    ℕ → ℕ → List (Option J) → List (Option J)
  | _, _, [] => []
  | _, 0, x :: xs => x :: xs
  | t, rem + 1, x :: xs =>
    match x with
    | some k => some k :: assignEarliestSlots B rj Dj j (t + 1) (rem + 1) xs
    | none =>
      if t ∉ B ∧ rj ≤ t ∧ t < Dj then
        some j :: assignEarliestSlots B rj Dj j (t + 1) rem xs
      else
        none :: assignEarliestSlots B rj Dj j (t + 1) (rem + 1) xs

private lemma assignEarliestSlots_length (B : Finset ℕ) (rj Dj : ℕ) (j : J)
    (t rem : ℕ) (u : List (Option J)) :
    (assignEarliestSlots B rj Dj j t rem u).length = u.length := by
  induction u generalizing t rem with
  | nil => rfl
  | cons x xs ih =>
    cases rem with
    | zero => rfl
    | succ rem =>
      cases x with
      | some k => simp [assignEarliestSlots, ih]
      | none =>
        dsimp [assignEarliestSlots]
        split_ifs <;> simp [ih]

private lemma assignEarliestSlots_getElem [DecidableEq J] (B : Finset ℕ) (rj Dj : ℕ) (j : J)
    {u : List (Option J)} (hno : ∀ x ∈ u, x ≠ some j) (t rem k : ℕ) (hk : k < u.length) :
    (assignEarliestSlots B rj Dj j t rem u)[k]'(by
      rw [assignEarliestSlots_length]; exact hk) =
      match u[k] with
      | some c => some c
      | none =>
        if t + k ∉ B ∧ rj ≤ t + k ∧ t + k < Dj ∧
            slotCount ((assignEarliestSlots B rj Dj j t rem u).take k) j < rem then
          some j
        else
          none := by
  induction u generalizing t rem k with
  | nil => simp at hk
  | cons x xs ih =>
    have hno_xs : ∀ y ∈ xs, y ≠ some j := fun y hy ↦ hno y (List.mem_cons_of_mem x hy)
    cases k with
    | zero =>
      cases rem with
      | zero =>
        cases x <;> simp [assignEarliestSlots]
      | succ rem =>
        cases x with
        | some c => simp [assignEarliestSlots]
        | none =>
          dsimp [assignEarliestSlots]
          by_cases hc : t ∉ B ∧ rj ≤ t ∧ t < Dj <;> simp [hc, slotCount]
    | succ k' =>
      have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
      cases rem with
      | zero =>
        have hzero : slotCount ((x :: xs).take (k' + 1)) j = 0 :=
          slotCount_eq_zero_of_forall_ne fun y hy ↦ hno y (List.mem_of_mem_take hy)
        have hhead : assignEarliestSlots B rj Dj j t 0 (x :: xs) = x :: xs := rfl
        simp only [hhead, List.getElem_cons_succ, hzero]
        cases xs[k'] <;> simp
      | succ rem' =>
        cases x with
        | some c =>
          have hne : some c ≠ some j := hno (some c) List.mem_cons_self
          have hhead : assignEarliestSlots B rj Dj j t (rem' + 1) (some c :: xs) =
              some c :: assignEarliestSlots B rj Dj j (t + 1) (rem' + 1) xs := rfl
          have hsc : slotCount
              ((some c :: assignEarliestSlots B rj Dj j (t + 1) (rem' + 1) xs).take (k' + 1)) j =
              slotCount ((assignEarliestSlots B rj Dj j (t + 1) (rem' + 1) xs).take k') j := by
            simp [List.take_succ_cons, slotCount, hne]
          have hidx : t + 1 + k' = t + (k' + 1) := by omega
          simp only [hhead, List.getElem_cons_succ, hsc]
          rw [ih hno_xs (t + 1) (rem' + 1) k' hk', hidx]
        | none =>
          have hidx : t + 1 + k' = t + (k' + 1) := by omega
          by_cases hc : t ∉ B ∧ rj ≤ t ∧ t < Dj
          · have hhead : assignEarliestSlots B rj Dj j t (rem' + 1) (none :: xs) =
                some j :: assignEarliestSlots B rj Dj j (t + 1) rem' xs := by
              simp [assignEarliestSlots, hc]
            have hsc : slotCount
                ((some j :: assignEarliestSlots B rj Dj j (t + 1) rem' xs).take (k' + 1)) j =
                slotCount ((assignEarliestSlots B rj Dj j (t + 1) rem' xs).take k') j + 1 := by
              simp [List.take_succ_cons, slotCount]
            simp only [hhead, List.getElem_cons_succ, hsc]
            rw [ih hno_xs (t + 1) rem' k' hk', hidx]
            cases xs[k'] <;> simp
          · have hhead : assignEarliestSlots B rj Dj j t (rem' + 1) (none :: xs) =
                none :: assignEarliestSlots B rj Dj j (t + 1) (rem' + 1) xs := by
              simp [assignEarliestSlots, hc]
            have hsc : slotCount
                ((none :: assignEarliestSlots B rj Dj j (t + 1) (rem' + 1) xs).take (k' + 1)) j =
                slotCount ((assignEarliestSlots B rj Dj j (t + 1) (rem' + 1) xs).take k') j := by
              simp [List.take_succ_cons, slotCount]
            simp only [hhead, List.getElem_cons_succ, hsc]
            rw [ih hno_xs (t + 1) (rem' + 1) k' hk', hidx]

/-- Deadline-order greedy EDF schedule construction over priority list `L`. -/
@[expose]
def deadlineOrderAux (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ) (L : List J) :
    List (Option J) :=
  L.foldl (fun u j ↦ assignEarliestSlots B (r j) (D j) j 0 (p j) u) (List.replicate H none)

/-- Unfolding lemma for `deadlineOrderAux`. -/
lemma deadlineOrderAux_def (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ) (L : List J) :
    deadlineOrderAux r p D B H L =
      L.foldl (fun u j ↦ assignEarliestSlots B (r j) (D j) j 0 (p j) u) (List.replicate H none) :=
  rfl

/-- Deadline-order earliest-slot EDF schedule: iterates through jobs in ascending lexicographic
order of `(D j, j)` and assigns each job `j` to its `p j` earliest unblocked free slots in
`[r j, min H (D j))`. -/
@[expose]
def hornEdfDeadlineOrder [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ)
    (H : ℕ) : List (Option J) :=
  deadlineOrderAux r p D B H (edfSortedJobs D)

/-- Unfolding lemma for `hornEdfDeadlineOrder`. -/
lemma hornEdfDeadlineOrder_def [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ)
    (H : ℕ) :
    hornEdfDeadlineOrder r p D B H = deadlineOrderAux r p D B H (edfSortedJobs D) :=
  rfl

private lemma deadlineOrderAux_eq_onlineEdfAux [DecidableEq J]
    (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ) {L : List J} (hnd : L.Nodup) :
    deadlineOrderAux r p D B H L = onlineEdfAux r p D B L H := by
  induction L using List.reverseRecOn with
  | nil =>
    dsimp [deadlineOrderAux]
    induction H with
    | zero => rfl
    | succ n ih =>
      simp [onlineEdfAux, onlineEdfStep, ih, List.replicate_succ']
  | append_singleton L j ih =>
    rw [List.nodup_append] at hnd
    have hndL : L.Nodup := hnd.1
    have hjL : j ∉ L := fun hj ↦ hnd.2.2 j hj j List.mem_cons_self rfl
    dsimp [deadlineOrderAux]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change assignEarliestSlots B (r j) (D j) j 0 (p j) (deadlineOrderAux r p D B H L) =
      onlineEdfAux r p D B (L ++ [j]) H
    rw [ih hndL]
    let uL := onlineEdfAux r p D B L H
    let uR := onlineEdfAux r p D B (L ++ [j]) H
    have hlenL : uL.length = H := onlineEdfAux_length r p D B L H
    have hlenR : uR.length = H := onlineEdfAux_length r p D B (L ++ [j]) H
    have hno_j : ∀ x ∈ uL, x ≠ some j := by
      intro x hx hxj
      subst hxj
      obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hx
      rw [hlenL] at ht
      exact hjL (onlineEdfAux_mem_list r p D B L ht hget)
    refine List.ext_getElem (by rw [assignEarliestSlots_length, hlenL, hlenR])
      fun t ht₁ ht₂ ↦ ?_
    have htH : t < H := by rw [assignEarliestSlots_length, hlenL] at ht₁; exact ht₁
    revert ht₁ ht₂
    induction t using Nat.strongRecOn with
    | ind t ih_t =>
      intro ht₁ ht₂
      have htake_eq :
          (assignEarliestSlots B (r j) (D j) j 0 (p j) uL).take t = uR.take t := by
        refine List.ext_getElem
          (by simp [assignEarliestSlots_length, hlenL, hlenR, Nat.min_eq_left htH.le])
          fun s hs₁ hs₂ ↦ ?_
        simp only [List.getElem_take]
        have hst : s < t := (List.length_take_le t _).trans_lt' hs₁
        exact ih_t s hst (hst.trans htH)
          (by rw [assignEarliestSlots_length, hlenL]; exact hst.trans htH)
          (by rw [hlenR]; exact hst.trans htH)
      have htake_uL : uL.take t = onlineEdfAux r p D B L t :=
        onlineEdfAux_take r p D B L htH.le
      have htake_uR : uR.take t = onlineEdfAux r p D B (L ++ [j]) t :=
        onlineEdfAux_take r p D B (L ++ [j]) htH.le
      have hcnt_L : ∀ c ∈ L, slotCount (uR.take t) c = slotCount (uL.take t) c := by
        intro c hcL
        rw [← htake_eq]
        have hcj : c ≠ j := fun h ↦ hjL (h ▸ hcL)
        have haux : ∀ (k : ℕ) (hk : k ≤ H),
            slotCount ((assignEarliestSlots B (r j) (D j) j 0 (p j) uL).take k) c =
              slotCount (uL.take k) c := by
          intro k hk
          induction k with
          | zero => simp [slotCount]
          | succ k ihk =>
            have hkH : k < H := Nat.lt_of_succ_le hk
            rw [List.take_add_one,
              List.getElem?_eq_getElem (by rw [assignEarliestSlots_length, hlenL]; exact hkH),
              List.take_add_one,
              List.getElem?_eq_getElem (by rw [hlenL]; exact hkH)]
            simp only [Option.toList_some, slotCount_append_singleton, ihk hkH.le]
            congr 1
            rw [assignEarliestSlots_getElem B (r j) (D j) j hno_j 0 (p j) k
              (by rw [hlenL]; exact hkH)]
            cases uL[k]'(by rw [hlenL]; exact hkH) with
            | some d => simp
            | none =>
              split_ifs <;> simp_all
        exact haux t htH.le
      rw [assignEarliestSlots_getElem B (r j) (D j) j hno_j 0 (p j) t (by rw [hlenL]; exact htH)]
      rw [onlineEdfAux_getElem r p D B (L ++ [j]) htH]
      dsimp only [uL]
      have huLt : uL[t]'(by rw [hlenL]; exact htH) =
          onlineEdfStep r p D B L (onlineEdfAux r p D B L t) t :=
        onlineEdfAux_getElem r p D B L htH
      change (match uL[t]'(by rw [hlenL]; exact htH) with
        | some c => some c
        | none =>
          if 0 + t ∉ B ∧ r j ≤ 0 + t ∧ 0 + t < D j ∧
              slotCount ((assignEarliestSlots B (r j) (D j) j 0 (p j) uL).take t) j < p j then
            some j
          else none) = _
      rw [huLt, zero_add]
      dsimp [onlineEdfStep]
      by_cases hB : t ∈ B
      · simp [hB]
      · simp only [hB, ↓reduceIte, List.find?_append]
        have hfind_eq :
            (L.find? fun c ↦ decide (r c ≤ t ∧ t < D c ∧
              slotCount (onlineEdfAux r p D B L t) c < p c)) =
            (L.find? fun c ↦ decide (r c ≤ t ∧ t < D c ∧
              slotCount (onlineEdfAux r p D B (L ++ [j]) t) c < p c)) := by
          have hcongr : ∀ (M : List J) (p₁ p₂ : J → Bool),
              (∀ x ∈ M, p₁ x = p₂ x) → M.find? p₁ = M.find? p₂ := by
            intro M p₁ p₂ hp
            induction M with
            | nil => rfl
            | cons a M ihM =>
              simp only [List.find?_cons, hp a List.mem_cons_self]
              cases p₂ a <;> simp [ihM fun x hx ↦ hp x (List.mem_cons_of_mem a hx)]
          refine hcongr L _ _ fun c hcL ↦ ?_
          have hcnt_eq := hcnt_L c hcL
          rw [htake_uL, htake_uR] at hcnt_eq
          simp [hcnt_eq]
        rw [← hfind_eq]
        cases hfind : L.find? fun c ↦
            decide (r c ≤ t ∧ t < D c ∧ slotCount (onlineEdfAux r p D B L t) c < p c) with
        | some c => simp
        | none =>
          have hcnt_j :
              slotCount ((assignEarliestSlots B (r j) (D j) j 0 (p j) uL).take t) j =
                slotCount (onlineEdfAux r p D B (L ++ [j]) t) j := by
            rw [htake_eq, htake_uR]
          rw [hcnt_j]
          by_cases helig : r j ≤ t ∧ t < D j ∧
              slotCount (onlineEdfAux r p D B (L ++ [j]) t) j < p j <;> simp [helig]

/-- **Equivalence of online and deadline-order EDF**: for every job instance `(r, p, D)`,
blocked-slot set `B`, and horizon `H`, iterating through jobs in ascending `(D j, j)` order and
assigning each job to its earliest available slots produces the exact same schedule as online
slot-by-slot EDF. -/
theorem hornEdfOnline_eq_deadlineOrder [Fintype J] [LinearOrder J]
    (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ) :
    hornEdfDeadlineOrder r p D B H = hornEdfSchedule r p D B H :=
  deadlineOrderAux_eq_onlineEdfAux r p D B H (edfSortedJobs_nodup D)

end Algorithms

/-! ### Soundness and completeness (exchange argument) -/

section SoundnessCompleteness

variable {J : Type*}

private lemma hornEdfSchedule_slot_props [Fintype J] [LinearOrder J]
    (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ) :
    (∀ (t : ℕ) (ht : t < (hornEdfSchedule r p D B H).length),
      t ∈ B → (hornEdfSchedule r p D B H)[t] = none) ∧
    (∀ (t : ℕ) (ht : t < (hornEdfSchedule r p D B H).length) (j : J),
      (hornEdfSchedule r p D B H)[t] = some j →
        r j ≤ t ∧ t < D j ∧ slotCount ((hornEdfSchedule r p D B H).take t) j < p j) := by
  refine ⟨fun t ht hB ↦ ?_, fun t ht j hj ↦ ?_⟩
  · have htH : t < H := by rw [hornEdfSchedule_length] at ht; exact ht
    have hget : (hornEdfSchedule r p D B H)[t] =
        (onlineEdfAux r p D B (edfSortedJobs D) H)[t]'(by
          rw [onlineEdfAux_length]; exact htH) := rfl
    rw [hget, onlineEdfAux_getElem r p D B (edfSortedJobs D) htH]
    simp [onlineEdfStep, hB]
  · have htH : t < H := by rw [hornEdfSchedule_length] at ht; exact ht
    have hj' : (onlineEdfAux r p D B (edfSortedJobs D) H)[t]'(by
        rw [onlineEdfAux_length]; exact htH) = some j := hj
    rw [onlineEdfAux_getElem r p D B (edfSortedJobs D) htH] at hj'
    dsimp [onlineEdfStep] at hj'
    split_ifs at hj' with hB
    have hprop := of_decide_eq_true (List.find?_eq_some_iff_append.mp hj').1
    change r j ≤ t ∧ t < D j ∧
      slotCount ((onlineEdfAux r p D B (edfSortedJobs D) H).take t) j < p j
    rw [onlineEdfAux_take r p D B (edfSortedJobs D) htH.le]
    exact hprop

/-- **Soundness of Horn's EDF algorithm**: whenever `hornEdfSucceeds` holds, `hornEdfSchedule`
is deadline-feasible and avoids all blocked slots `B`. -/
theorem horn_edf_sound [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ)
    (hs : hornEdfSucceeds r p D B H) :
    IsDeadlineFeasibleAvoiding r p D B (hornEdfSchedule r p D B H) := by
  have hprops := hornEdfSchedule_slot_props r p D B H
  exact ⟨hprops.1, hs, fun t ht j hj ↦ ⟨(hprops.2 t ht j hj).1, (hprops.2 t ht j hj).2.1⟩⟩

private lemma hornEdfSchedule_min_deadline [Fintype J] [LinearOrder J]
    {r p D : J → ℕ} {B : Finset ℕ} {H t : ℕ} (ht : t < H) {j k : J}
    (hj : (hornEdfSchedule r p D B H)[t]'(by rw [hornEdfSchedule_length]; exact ht) = some j)
    (hk_elig : r k ≤ t ∧ t < D k ∧ slotCount ((hornEdfSchedule r p D B H).take t) k < p k) :
    D j ≤ D k := by
  have hj' : (onlineEdfAux r p D B (edfSortedJobs D) H)[t]'(by
      rw [onlineEdfAux_length]; exact ht) = some j := hj
  rw [onlineEdfAux_getElem r p D B (edfSortedJobs D) ht] at hj'
  have hk_elig' : r k ≤ t ∧ t < D k ∧
      slotCount ((onlineEdfAux r p D B (edfSortedJobs D) H).take t) k < p k := hk_elig
  rw [onlineEdfAux_take r p D B (edfSortedJobs D) ht.le] at hk_elig'
  dsimp [onlineEdfStep] at hj'
  split_ifs at hj' with hB
  rcases List.find?_eq_some_iff_append.mp hj' with ⟨_, l₁, l₂, hsplit, hbefore⟩
  have hpw := edfSortedJobs_pairwise D
  rw [hsplit] at hpw
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · have hkmem : k ∈ l₁ ++ j :: l₂ := hsplit ▸ mem_edfSortedJobs D k
    simp only [List.mem_append, List.mem_cons, hkj, false_or] at hkmem
    rcases hkmem with hkl₁ | hkl₂
    · exfalso
      have hfalse := hbefore k hkl₁
      simp [hk_elig'] at hfalse
    · have hjk := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 k hkl₂
      rcases hjk with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le

private lemma normalize_feasible {r p D : J → ℕ} {B : Finset ℕ} {H : ℕ}
    (hH : ∀ j : J, D j ≤ H) {u : List (Option J)}
    (hfeas : IsDeadlineFeasibleAvoiding r p D B u) :
    let u₀ := (u ++ List.replicate H none).take H
    IsDeadlineFeasibleAvoiding r p D B u₀ ∧ u₀.length = H := by
  classical
  rcases hfeas with ⟨hB, hcnt, hwin⟩
  intro u₀
  have hlen : u₀.length = H := by
    simp [u₀]
  refine ⟨⟨fun t ht hB' ↦ ?_, fun j ↦ ?_, fun t ht j hj ↦ ?_⟩, hlen⟩
  · rw [hlen] at ht
    by_cases htu : t < u.length
    · have heq : u₀[t] = u[t] := by
        simp [u₀, List.getElem_take, List.getElem_append_left htu]
      rw [heq]
      exact hB t htu hB'
    · have heq : u₀[t] = none := by
        simp [u₀, List.getElem_take, List.getElem_append_right (Nat.not_lt.mp htu)]
      exact heq
  · rw [← hcnt j]
    have htake_append : u₀ = u.take H ++ List.replicate (H - u.length) none := by
      simp [u₀, List.take_append, List.take_replicate]
    rw [htake_append, List.countP_append]
    have hrep : (List.replicate (H - u.length) (none : Option J)).countP
        (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      rw [List.mem_replicate] at hx
      simp [hx.2]
    rw [hrep, add_zero]
    conv_rhs => rw [← List.take_append_drop H u]
    rw [List.countP_append]
    have hdrop : (u.drop H).countP
        (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop] at hi
      rw [List.getElem_drop] at hd
      have hlt : H + i < D j :=
        (hwin (H + i) (by omega) j (@of_decide_eq_true _ (Classical.propDecidable _) hd)).2
      have hDj : D j ≤ H := hH j
      omega
    rw [hdrop, add_zero]
  · rw [hlen] at ht
    by_cases htu : t < u.length
    · have heq : u₀[t] = u[t] := by
        simp [u₀, List.getElem_take, List.getElem_append_left htu]
      rw [heq] at hj
      exact hwin t htu j hj
    · exfalso
      have heq : u₀[t] = none := by
        simp [u₀, List.getElem_take, List.getElem_append_right (Nat.not_lt.mp htu)]
      rw [heq] at hj
      simp at hj

private def swapAt {α : Type*} (u : List α) (t₀ t₁ : ℕ) (ht₀ : t₀ < u.length)
    (ht₁ : t₁ < u.length) : List α :=
  List.ofFn fun i : Fin u.length ↦
    if (i : ℕ) = t₀ then u[t₁]
    else if (i : ℕ) = t₁ then u[t₀]
    else u[i]

private lemma swapAt_length {α : Type*} (u : List α) (t₀ t₁ : ℕ)
    (ht₀ : t₀ < u.length) (ht₁ : t₁ < u.length) :
    (swapAt u t₀ t₁ ht₀ ht₁).length = u.length := by
  simp [swapAt]

private lemma swapAt_getElem {α : Type*} (u : List α) (t₀ t₁ : ℕ)
    (ht₀ : t₀ < u.length) (ht₁ : t₁ < u.length) {i : ℕ} (hi : i < u.length) :
    (swapAt u t₀ t₁ ht₀ ht₁)[i]'(by rw [swapAt_length]; exact hi) =
      if i = t₀ then u[t₁] else if i = t₁ then u[t₀] else u[i] := by
  simp [swapAt]

private lemma swapAt_take {α : Type*} (u : List α) {t₀ t₁ : ℕ}
    (ht₀ : t₀ < u.length) (ht₁ : t₁ < u.length) (hlt : t₀ < t₁) :
    (swapAt u t₀ t₁ ht₀ ht₁).take t₀ = u.take t₀ := by
  refine List.ext_getElem
    (by simp [swapAt_length, Nat.min_eq_left ht₀.le]) fun s hs₁ hs₂ ↦ ?_
  simp only [List.getElem_take]
  have hst₀ : s < t₀ := (List.length_take_le t₀ _).trans_lt' hs₁
  rw [swapAt_getElem u t₀ t₁ ht₀ ht₁ (hst₀.trans ht₀)]
  simp [Nat.ne_of_lt hst₀, Nat.ne_of_lt (hst₀.trans hlt)]

private lemma swapAt_countP {α : Type*} (u : List α) (t₀ t₁ : ℕ)
    (ht₀ : t₀ < u.length) (ht₁ : t₁ < u.length) (q : α → Bool) :
    (swapAt u t₀ t₁ ht₀ ht₁).countP q = u.countP q := by
  let σ : Fin u.length ≃ Fin u.length := Equiv.swap ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩
  have hmap : swapAt u t₀ t₁ ht₀ ht₁ = List.ofFn fun i : Fin u.length ↦ u[σ i] := by
    refine List.ext_getElem (by simp [swapAt_length]) fun s hs₁ hs₂ ↦ ?_
    simp only [List.length_ofFn] at hs₂
    rw [swapAt_getElem u t₀ t₁ ht₀ ht₁ hs₂, List.getElem_ofFn]
    have hσ1 : σ ⟨t₀, ht₀⟩ = ⟨t₁, ht₁⟩ := Equiv.swap_apply_left _ _
    have hσ2 : σ ⟨t₁, ht₁⟩ = ⟨t₀, ht₀⟩ := Equiv.swap_apply_right _ _
    split_ifs with h1 h2
    · have hi : (⟨s, hs₂⟩ : Fin u.length) = ⟨t₀, ht₀⟩ := Fin.ext h1
      exact congrArg (fun idx : Fin u.length ↦ u[idx]) ((congrArg σ hi).trans hσ1).symm
    · have hi : (⟨s, hs₂⟩ : Fin u.length) = ⟨t₁, ht₁⟩ := Fin.ext h2
      exact congrArg (fun idx : Fin u.length ↦ u[idx]) ((congrArg σ hi).trans hσ2).symm
    · have hne1 : (⟨s, hs₂⟩ : Fin u.length) ≠ ⟨t₀, ht₀⟩ := fun h ↦ h1 (congrArg Fin.val h)
      have hne2 : (⟨s, hs₂⟩ : Fin u.length) ≠ ⟨t₁, ht₁⟩ := fun h ↦ h2 (congrArg Fin.val h)
      exact congrArg (fun idx : Fin u.length ↦ u[idx])
        (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
  have hu_ofFn : u = List.ofFn fun i : Fin u.length ↦ u[i] := List.ofFn_getElem.symm
  rw [hmap]
  conv_rhs => rw [hu_ofFn]
  have hofFn_card : ∀ (f : Fin u.length → α),
      (List.ofFn f).countP q = (Finset.univ.filter fun i : Fin u.length ↦ q (f i)).card := by
    intro f
    have hfn : List.ofFn f = (List.finRange u.length).map f := by
      refine List.ext_getElem (by simp) fun s hs₁ hs₂ ↦ by simp
    rw [hfn, List.countP_map, List.countP_eq_length_filter]
    have hnd_flt : ((List.finRange u.length).filter (q ∘ f)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd_flt]
    congr 1
    ext i
    simp
  rw [hofFn_card, hofFn_card]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

private lemma exists_later_slot_of_prefix_count_lt [DecidableEq J]
    {u : List (Option J)} {H t₀ : ℕ} (hlen : u.length = H) (ht₀ : t₀ < H) {j : J}
    (hne : u[t₀]'(by rw [hlen]; exact ht₀) ≠ some j)
    (hlt : slotCount (u.take t₀) j < slotCount u j) :
    ∃ (t₁ : ℕ) (ht₁ : t₁ < H), t₀ < t₁ ∧ u[t₁]'(by rw [hlen]; exact ht₁) = some j := by
  by_contra hnone
  push Not at hnone
  have hdrop : slotCount (u.drop t₀) j = 0 := by
    rw [slotCount, List.countP_eq_zero]
    intro x hx hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_drop, hlen] at hi
    rw [List.getElem_drop] at hd
    have hval := of_decide_eq_true hd
    cases i with
    | zero => exact hne hval
    | succ i => exact hnone (t₀ + (i + 1)) (by omega) (by omega) hval
  have hsplit : slotCount u j = slotCount (u.take t₀) j + slotCount (u.drop t₀) j := by
    dsimp only [slotCount]
    conv_lhs => rw [← List.take_append_drop t₀ u]
    exact List.countP_append
  omega

/-- **Completeness of Horn's EDF algorithm**: if all deadlines satisfy `D j ≤ H` and there exists
some feasible schedule avoiding `B`, then `hornEdfSucceeds r p D B H` holds (and consequently
`hornEdfSchedule r p D B H` is deadline-feasible avoiding `B`). -/
theorem horn_edf_complete [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ)
    (hH : ∀ j : J, D j ≤ H)
    (hex : ∃ u : List (Option J), IsDeadlineFeasibleAvoiding r p D B u) :
    hornEdfSucceeds r p D B H := by
  classical
  obtain ⟨u_raw, hfeas_raw⟩ := hex
  have hnorm := normalize_feasible hH hfeas_raw
  let u₀ := (u_raw ++ List.replicate H none).take H
  have hu₀_feas : IsDeadlineFeasibleAvoiding r p D B u₀ := hnorm.1
  have hu₀_len : u₀.length = H := hnorm.2
  let edf := hornEdfSchedule r p D B H
  have hedf_len : edf.length = H := hornEdfSchedule_length r p D B H
  let P : ℕ → Prop := fun m ↦
    ∃ u : List (Option J), IsDeadlineFeasibleAvoiding r p D B u ∧ u.length = H ∧
      u.take m = edf.take m
  let S : Finset ℕ := (Finset.range (H + 1)).filter P
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ H, u₀, hu₀_feas, hu₀_len, rfl⟩
  let m := S.max' ⟨0, h0S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  rw [Finset.mem_filter, Finset.mem_range] at hmS
  obtain ⟨hm_le, u, hu_feas, hu_len, hu_take⟩ := hmS
  have hmH : m = H := by
    by_contra hm_ne
    have ht₀ : m < H := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm_le) hm_ne
    have hdiff : u[m]'(by rw [hu_len]; exact ht₀) ≠ edf[m]'(by rw [hedf_len]; exact ht₀) := by
      intro heq
      have htake1 : u.take (m + 1) = edf.take (m + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hu_len]; exact ht₀),
          List.take_add_one, List.getElem?_eq_getElem (by rw [hedf_len]; exact ht₀),
          hu_take, heq]
      have hm1S : m + 1 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.succ_lt_succ ht₀, u, hu_feas, hu_len, htake1⟩
      have hle' := Finset.le_max' S (m + 1) hm1S
      change m + 1 ≤ m at hle'
      omega
    have hmB : m ∉ B := by
      intro hmB
      have h1 := hu_feas.1 m (by rw [hu_len]; exact ht₀) hmB
      have h2 := (hornEdfSchedule_slot_props r p D B H).1 m (by rw [hedf_len]; exact ht₀) hmB
      exact hdiff (h1.trans h2.symm)
    generalize hedf_m : edf[m]'(by rw [hedf_len]; exact ht₀) = res
    cases res with
    | none =>
      generalize hu_m : u[m]'(by rw [hu_len]; exact ht₀) = ures
      cases ures with
      | none => exact hdiff (hu_m.trans hedf_m.symm)
      | some k =>
        have hk_win := hu_feas.2.2 m (by rw [hu_len]; exact ht₀) k hu_m
        have hk_cnt_lt : slotCount (u.take m) k < p k := by
          have h1 : slotCount (u.take (m + 1)) k = slotCount (u.take m) k + 1 := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hu_len]; exact ht₀)]
            simp [slotCount_append_singleton, hu_m]
          have h2 : slotCount (u.take (m + 1)) k ≤ slotCount u k :=
            (List.take_sublist (m + 1) u).countP_le
          have h3 : slotCount u k = p k := (slotCount_eq_classical u k).trans (hu_feas.2.1 k)
          omega
        rw [hu_take] at hk_cnt_lt
        have hedf_step : (onlineEdfAux r p D B (edfSortedJobs D) H)[m]'(by
            rw [onlineEdfAux_length]; exact ht₀) =
            onlineEdfStep r p D B (edfSortedJobs D) (edf.take m) m := by
          rw [onlineEdfAux_getElem r p D B (edfSortedJobs D) ht₀]
          dsimp [edf, hornEdfSchedule]
          rw [onlineEdfAux_take r p D B (edfSortedJobs D) ht₀.le]
        have hstep_eq : onlineEdfStep r p D B (edfSortedJobs D) (edf.take m) m = none :=
          hedf_step.symm.trans hedf_m
        dsimp [onlineEdfStep] at hstep_eq
        rw [ite_eq_right hmB, List.find?_eq_none] at hstep_eq
        have hfalse := hstep_eq k (mem_edfSortedJobs D k)
        simp [hk_win, hk_cnt_lt] at hfalse
    | some jstar =>
      have hjstar_prop := (hornEdfSchedule_slot_props r p D B H).2 m
        (by rw [hedf_len]; exact ht₀) jstar hedf_m
      have hu_m_ne : u[m]'(by rw [hu_len]; exact ht₀) ≠ some jstar := by
        rw [← hedf_m]; exact hdiff
      have hcnt_lt : slotCount (u.take m) jstar < slotCount u jstar := by
        rw [hu_take, (slotCount_eq_classical u jstar).trans (hu_feas.2.1 jstar)]
        exact hjstar_prop.2.2
      obtain ⟨t₁, ht₁, hmt₁, hu_t₁⟩ :=
        exists_later_slot_of_prefix_count_lt hu_len ht₀ hu_m_ne hcnt_lt
      have ht₁B : t₁ ∉ B := by
        intro ht₁B
        have h1 := hu_feas.1 t₁ (by rw [hu_len]; exact ht₁) ht₁B
        rw [hu_t₁] at h1
        simp at h1
      have hjstar_win_t₁ := hu_feas.2.2 t₁ (by rw [hu_len]; exact ht₁) jstar hu_t₁
      let u' := swapAt u m t₁ (by rw [hu_len]; exact ht₀) (by rw [hu_len]; exact ht₁)
      have hu'_len : u'.length = H := (swapAt_length u m t₁ _ _).trans hu_len
      have hu'_feas : IsDeadlineFeasibleAvoiding r p D B u' := by
        refine ⟨fun t ht hB ↦ ?_, fun j ↦ ?_, fun t ht j hj ↦ ?_⟩
        · rw [hu'_len] at ht
          rw [swapAt_getElem u m t₁ _ _ (by rw [hu_len]; exact ht)]
          split_ifs with h1 h2
          · subst h1; exact absurd hB hmB
          · subst h2; exact absurd hB ht₁B
          · exact hu_feas.1 t (by rw [hu_len]; exact ht) hB
        · rw [← slotCount_eq_classical]
          dsimp only [slotCount]
          rw [swapAt_countP]
          change slotCount u j = p j
          rw [slotCount_eq_classical]
          exact hu_feas.2.1 j
        · rw [hu'_len] at ht
          rw [swapAt_getElem u m t₁ _ _ (by rw [hu_len]; exact ht)] at hj
          split_ifs at hj with h1 h2
          · subst h1
            rw [hu_t₁, Option.some.injEq] at hj
            subst hj
            exact ⟨hjstar_prop.1, hjstar_prop.2.1⟩
          · subst h2
            have hk_win := hu_feas.2.2 m (by rw [hu_len]; exact ht₀) j hj
            have hk_cnt_lt : slotCount (edf.take m) j < p j := by
              rw [← hu_take]
              have h1 : slotCount (u.take (m + 1)) j = slotCount (u.take m) j + 1 := by
                rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hu_len]; exact ht₀)]
                simp [slotCount_append_singleton, hj]
              have h2 : slotCount (u.take (m + 1)) j ≤ slotCount u j :=
                (List.take_sublist (m + 1) u).countP_le
              have h3 : slotCount u j = p j := (slotCount_eq_classical u j).trans (hu_feas.2.1 j)
              omega
            have hD_le : D jstar ≤ D j := hornEdfSchedule_min_deadline ht₀ hedf_m
              ⟨hk_win.1, hk_win.2, hk_cnt_lt⟩
            exact ⟨hk_win.1.trans hmt₁.le, hjstar_win_t₁.2.trans_le hD_le⟩
          · exact hu_feas.2.2 t (by rw [hu_len]; exact ht) j hj
      have hu'_take1 : u'.take (m + 1) = edf.take (m + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hu'_len]; exact ht₀),
          List.take_add_one, List.getElem?_eq_getElem (by rw [hedf_len]; exact ht₀)]
        have htake_m : u'.take m = edf.take m :=
          (swapAt_take u (by rw [hu_len]; exact ht₀) (by rw [hu_len]; exact ht₁) hmt₁).trans hu_take
        have hget_m :
            u'[m]'(by rw [hu'_len]; exact ht₀) = edf[m]'(by rw [hedf_len]; exact ht₀) := by
          rw [swapAt_getElem u m t₁ _ _ (by rw [hu_len]; exact ht₀),
            ite_eq_left (rfl : m = m), hu_t₁, hedf_m]
        rw [htake_m, hget_m]
      have hm1S : m + 1 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.succ_lt_succ ht₀, u', hu'_feas, hu'_len, hu'_take1⟩
      have hle' := Finset.le_max' S (m + 1) hm1S
      change m + 1 ≤ m at hle'
      omega
  rw [hmH] at hu_take
  have h_eq : u = edf := by
    have h1 := List.take_of_length_le (Nat.le_of_eq hu_len)
    have h2 := List.take_of_length_le (Nat.le_of_eq hedf_len)
    rw [← h1, ← h2, hu_take]
  rw [h_eq] at hu_feas
  exact hu_feas.2.1

/-- **Horn's EDF theorem (necessity and sufficiency)**: when all deadlines satisfy `D j ≤ H`, a
deadline-feasible schedule avoiding `B` exists if and only if `hornEdfSucceeds r p D B H` holds
(equivalently, `hornEdfSchedule r p D B H` is itself deadline-feasible avoiding `B`). -/
theorem horn_edf_iff [Fintype J] [LinearOrder J] (r p D : J → ℕ) (B : Finset ℕ) (H : ℕ)
    (hH : ∀ j : J, D j ≤ H) :
    (∃ u : List (Option J), IsDeadlineFeasibleAvoiding r p D B u) ↔
      hornEdfSucceeds r p D B H :=
  ⟨horn_edf_complete r p D B H hH,
    fun hs ↦ ⟨hornEdfSchedule r p D B H, horn_edf_sound r p D B H hs⟩⟩

end SoundnessCompleteness

/-! ### Concrete non-vacuity witness -/

section Witness

/-- Concrete 3-job instance on `Fin 3` with blocked slot `B = {1}` and horizon `H = 4`:
job `0` has `(r, p, D) = (0, 1, 4)`, job `1` has `(0, 1, 3)`, and job `2` has `(2, 1, 4)`.
Horn's online and deadline-order EDF algorithms both produce `[some 1, none, some 0, some 2]`,
satisfying `hornEdfSucceeds` and `IsDeadlineFeasibleAvoiding`. -/
theorem horn_edf_witness_fin3 :
    let r : Fin 3 → ℕ := fun | 0 => 0 | 1 => 0 | 2 => 2
    let p : Fin 3 → ℕ := fun | 0 => 1 | 1 => 1 | 2 => 1
    let D : Fin 3 → ℕ := fun | 0 => 4 | 1 => 3 | 2 => 4
    let B : Finset ℕ := {1}
    hornEdfSchedule r p D B 4 = [some 1, none, some 0, some 2] ∧
      hornEdfDeadlineOrder r p D B 4 = [some 1, none, some 0, some 2] ∧
      hornEdfSucceeds r p D B 4 ∧
      IsDeadlineFeasibleAvoiding r p D B [some 1, none, some 0, some 2] := by
  intro r p D B
  have hsort : edfSortedJobs D = [1, 0, 2] := by
    have hnd := edfSortedJobs_nodup D
    have hpw := edfSortedJobs_pairwise D
    have h0 : (0 : Fin 3) ∈ edfSortedJobs D := mem_edfSortedJobs D 0
    have h1 : (1 : Fin 3) ∈ edfSortedJobs D := mem_edfSortedJobs D 1
    have h2 : (2 : Fin 3) ∈ edfSortedJobs D := mem_edfSortedJobs D 2
    have hsub : ∀ x ∈ edfSortedJobs D, x ∈ ([1, 0, 2] : List (Fin 3)) := by
      intro x _
      fin_cases x <;> simp
    have hlen : (edfSortedJobs D).length = 3 := by
      have hperm : (edfSortedJobs D).Perm [1, 0, 2] :=
        (List.perm_ext_iff_of_nodup hnd (by decide)).mpr fun x ↦ by
          fin_cases x <;> simp [h0, h1, h2]
      exact hperm.length_eq
    rcases hL : edfSortedJobs D with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | rest⟩⟩⟩ <;>
      simp [hL] at hlen
    rw [hL] at hnd hpw h0 h1 h2
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [List.pairwise_cons, D]
  have hsched : hornEdfSchedule r p D B 4 = [some 1, none, some 0, some 2] := by
    rw [hornEdfSchedule, hsort]
    decide
  have hdord : hornEdfDeadlineOrder r p D B 4 = [some 1, none, some 0, some 2] :=
    (hornEdfOnline_eq_deadlineOrder r p D B 4).trans hsched
  have hsuc : hornEdfSucceeds r p D B 4 := by
    intro j
    rw [hsched, ← slotCount_eq_classical]
    fin_cases j <;> decide
  exact ⟨hsched, hdord, hsuc, hsched ▸ horn_edf_sound r p D B 4 hsuc⟩

end Witness

end PreemptiveScheduling
