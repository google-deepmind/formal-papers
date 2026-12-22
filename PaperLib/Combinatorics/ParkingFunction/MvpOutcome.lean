module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.ParkingFunction.Outcome
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.FinCases

/-!
# Classical and MVP Parking Outcome Maps and Outcome Fibres

This module formalizes the sequential street dynamics, outcome permutations, and outcome fibres of
the classical Konheim–Weiss parking rule and the Most Valuable Player (MVP) parking rule on
`Fin n → Fin n` under standard Lean axioms.

Cars `0, …, n - 1` arrive sequentially with preferred spots `p : Fin n → Fin n`: under classical
parking an arriving car parks in the first unoccupied spot `≥ p i`, whereas under MVP parking an
arriving car parks directly at `p i` and, if `p i` was occupied by `c`, bumps `c` to the first
unoccupied spot strictly beyond `p i`. We prove prefix occupied-spot equivalence, the
`IsParkingFunction` characterization for both processes, total guarded and `Option`-valued outcome
maps (bridging classical outcomes to `Combinatorics.parkPerm?` and `Combinatorics.parkingPerm`),
fibre partition identities, forward-movement and bumped-car inversion inequalities, collision-free
prefix transposition equivariance, first-collision bump invariance, and the open maximum-fibre
conjecture `MvpLargestFibreConjecture` of Harris, Kamau, Martínez Mori, and Tian (2023) with a
concrete `n = 3` threshold-sharpness witness.

## Main declarations

* `Combinatorics.firstFreeSpotFrom`, `Combinatorics.classicalParkStep`,
  `Combinatorics.mvpParkStep`, `Combinatorics.classicalParkPrefix`,
  `Combinatorics.mvpParkPrefix`, `Combinatorics.classicalParkProcess`,
  `Combinatorics.mvpParkProcess`: computable street steps, prefixes, and full processes.
* `Combinatorics.isSome_mvpParkPrefix_iff_classicalParkPrefix`,
  `Combinatorics.mvpParkPrefix_eq_none_iff_classicalParkPrefix`,
  `Combinatorics.isSome_classicalParkProcess_iff`, `Combinatorics.isSome_mvpParkProcess_iff`:
  occupied-spot invariance and `IsParkingFunction` characterizations.
* `Combinatorics.extractOutcomePerm`, `Combinatorics.classicalOutcomePerm?`,
  `Combinatorics.mvpOutcome?`, `Combinatorics.classicalOutcomePerm`, `Combinatorics.mvpOutcome`,
  `Combinatorics.classicalFibre`, `Combinatorics.mvpFibre`,
  `Combinatorics.sum_card_classicalFibre`, `Combinatorics.sum_card_mvpFibre`,
  `Combinatorics.classicalOutcomePerm?_eq_parkPerm?`,
  `Combinatorics.classicalOutcomePerm_eq_parkingPerm`,
  `Combinatorics.classicalFibre_eq_filter_parkPerm?`, `Combinatorics.card_classicalFibre`,
  `Combinatorics.isParkingFunction_symm_coe`, `Combinatorics.mvpOutcome?_symm_coe`,
  `Combinatorics.classicalOutcomePerm?_symm_coe`, `Combinatorics.symm_coe_mem_mvpFibre`:
  computable outcomes, fibres, upstream `parkPerm?` bridges, fibre-sum identities, and
  zero-collision witnesses.
* `Combinatorics.apply_mvpOutcome_le`, `Combinatorics.lt_mvpOutcome_of_apply_lt`,
  `Combinatorics.mvpOutcome_eq_of_forall_apply_eq`,
  `Combinatorics.mvpOutcome?_comp_swap_of_injective_le`,
  `Combinatorics.mvpOutcome?_update_firstCollision`,
  `Combinatorics.classicalOutcomePerm?_update_firstCollision`:
  forward movement, inversion property, prefix-swap equivariance, and first-collision invariance.
* `Combinatorics.decPerm`, `Combinatorics.splitRightPerm`, `Combinatorics.splitRightTwoPerm`,
  `Combinatorics.MvpLargestFibreConjecture`,
  `Combinatorics.card_mvpFibre_splitRightTwoPerm_lt_decPerm_three`:
  decreasing and split permutations, open maximum-fibre conjecture, and `n = 3` witnesses.
-/

public section

namespace Combinatorics

local macro "fin_index" : tactic =>
  `(tactic| (
    try simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_mk, Fin.val_castSucc, Fin.val_succ,
      Fin.val_zero, Fin.val_last, Fin.val_rev, Fin.val_cast, Fin.val_castLT, Fin.val_pred,
      Fin.val_subNat, Fin.val_natAdd, Fin.val_addNat, ne_eq, Bool.false_eq_true,
      ite_true, ite_false] at *
    all_goals try dsimp only at *
    all_goals (try split_ifs at *) <;> try omega))

local macro "fin_index" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_mk, Fin.val_castSucc, Fin.val_succ,
      Fin.val_zero, Fin.val_last, Fin.val_rev, Fin.val_cast, Fin.val_castLT, Fin.val_pred,
      Fin.val_subNat, Fin.val_natAdd, Fin.val_addNat, ne_eq, Bool.false_eq_true,
      ite_true, ite_false, $xs,*] at *
    all_goals try dsimp only at *
    all_goals (try split_ifs at *) <;> try omega))

private lemma upd_eq {α β : Type*} [DecidableEq α] {f : α → β} {a b : α} {v : β}
    (h : b = a) : Function.update f a v b = v := by subst h; exact Function.update_self _ _ _

private lemma upd_ne {α β : Type*} [DecidableEq α] {f : α → β} {a b : α} {v : β}
    (h : b ≠ a) : Function.update f a v b = f b := Function.update_of_ne h v f

local macro "update_simp" : tactic =>
  `(tactic| (
    repeat first
      | (rw [upd_eq]; rotate_left 1;
          first | rfl | assumption | exact Eq.symm ‹_›
                | (dsimp only at *; simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def] at *;
                    omega))
      | (rw [upd_ne]; rotate_left 1;
          first | assumption | exact Ne.symm ‹_›
                | (dsimp only at *; simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def] at *;
                    omega))
    try rfl))

local macro "update_simp" " at " colGt h:ident : tactic =>
  `(tactic| (
    repeat first
      | ((rw [upd_eq] at $h:ident); rotate_left 1;
          first | rfl | assumption | exact Eq.symm ‹_›
                | (dsimp only at *; simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def] at *;
                    omega))
      | ((rw [upd_ne] at $h:ident); rotate_left 1;
          first | assumption | exact Ne.symm ‹_›
                | (dsimp only at *; simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def] at *;
                    omega))))

local macro "update_simp" " at " colGt h1:ident colGt h2:ident : tactic =>
  `(tactic| (update_simp at $h1; update_simp at $h2))

/-! ### Sequential street states and classical / MVP parking steps -/

/-- Minimum unoccupied spot `s ≥ start` (`spots s = none`), or `none` if none exists. -/
def firstFreeSpotFrom {n : ℕ} (spots : Fin n → Option (Fin n)) (start : Fin n) : Option (Fin n) :=
  let free := Finset.univ.filter fun s : Fin n ↦ start ≤ s ∧ spots s = none
  if h : free.Nonempty then some (free.min' h) else none

theorem firstFreeSpotFrom_def {n : ℕ} (spots : Fin n → Option (Fin n)) (start : Fin n) :
    firstFreeSpotFrom spots start =
      let free := Finset.univ.filter fun s : Fin n ↦ start ≤ s ∧ spots s = none
      if h : free.Nonempty then some (free.min' h) else none := by rfl

@[simp, grind =]
theorem firstFreeSpotFrom_eq_some_iff {n : ℕ} {spots : Fin n → Option (Fin n)} {start s : Fin n} :
    firstFreeSpotFrom spots start = some s ↔
      start ≤ s ∧ spots s = none ∧ ∀ t : Fin n, start ≤ t → t < s → spots t ≠ none := by
  rw [firstFreeSpotFrom_def]; dsimp only; split_ifs with h
  · simp only [Option.some.injEq]; constructor
    · rintro rfl
      obtain ⟨_, hst, hs⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
      exact ⟨hst, hs, fun t h1 h2 ht ↦
        not_le_of_gt h2 (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, ht⟩))⟩
    · rintro ⟨hst, hs, hmin⟩
      have hsmem : s ∈ Finset.univ.filter fun t : Fin n ↦ start ≤ t ∧ spots t = none :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hst, hs⟩
      refine le_antisymm (Finset.min'_le _ s hsmem) (Finset.le_min' _ _ _ fun t ht ↦ ?_)
      obtain ⟨_, ht1, ht2⟩ := Finset.mem_filter.mp ht
      by_contra hlt; exact hmin t ht1 (lt_of_not_ge hlt) ht2
  · simp only [false_iff, not_and]
    exact fun hst hs _ ↦ h ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hst, hs⟩⟩

@[simp, grind =]
theorem firstFreeSpotFrom_eq_none_iff {n : ℕ} {spots : Fin n → Option (Fin n)} {start : Fin n} :
    firstFreeSpotFrom spots start = none ↔ ∀ s : Fin n, start ≤ s → spots s ≠ none := by
  rw [firstFreeSpotFrom_def]; dsimp only; split_ifs with h
  · obtain ⟨s, hs⟩ := h; obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hs
    simp only [false_iff, not_forall]; exact ⟨s, h1, not_not.mpr h2⟩
  · exact ⟨fun _ s hst hs ↦ h ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hst, hs⟩⟩,
      fun _ ↦ rfl⟩

private theorem firstFreeSpotFrom_congr_eq_none {n : ℕ} {spots₁ spots₂ : Fin n → Option (Fin n)}
    (h : ∀ s : Fin n, spots₁ s = none ↔ spots₂ s = none) (start : Fin n) :
    firstFreeSpotFrom spots₁ start = firstFreeSpotFrom spots₂ start := by
  simp only [firstFreeSpotFrom_def, h]

/-- One step of classical parking: `car` parks at the first unoccupied spot `≥ pref`. -/
def classicalParkStep {n : ℕ} (spots : Fin n → Option (Fin n)) (car pref : Fin n) :
    Option (Fin n → Option (Fin n)) :=
  (firstFreeSpotFrom spots pref).map fun s ↦ Function.update spots s (some car)

theorem classicalParkStep_def {n : ℕ} (spots : Fin n → Option (Fin n)) (car pref : Fin n) :
    classicalParkStep spots car pref =
      (firstFreeSpotFrom spots pref).map fun s ↦ Function.update spots s (some car) := by rfl

/-- One step of MVP parking: `car` parks at `pref`, bumping any occupant forward. -/
def mvpParkStep {n : ℕ} (spots : Fin n → Option (Fin n)) (car pref : Fin n) :
    Option (Fin n → Option (Fin n)) :=
  match spots pref with
  | none => some (Function.update spots pref (some car))
  | some bumped =>
    let spots₁ := Function.update spots pref (some car)
    (firstFreeSpotFrom spots₁ pref).map fun s ↦ Function.update spots₁ s (some bumped)

theorem mvpParkStep_def {n : ℕ} (spots : Fin n → Option (Fin n)) (car pref : Fin n) :
    mvpParkStep spots car pref =
      match spots pref with
      | none => some (Function.update spots pref (some car))
      | some bumped =>
        let spots₁ := Function.update spots pref (some car)
        (firstFreeSpotFrom spots₁ pref).map fun s ↦ Function.update spots₁ s (some bumped) := by
  rfl

/-- Prefix execution of classical parking for the first `k ≤ n` cars from an empty street. -/
def classicalParkPrefix {n : ℕ} (p : Fin n → Fin n) :
    (k : ℕ) → k ≤ n → Option (Fin n → Option (Fin n))
  | 0, _ => some fun _ ↦ none
  | k + 1, hk =>
    (classicalParkPrefix p k (Nat.le_of_succ_le hk)).bind fun spots ↦
      classicalParkStep spots ⟨k, hk⟩ (p ⟨k, hk⟩)

@[simp] theorem classicalParkPrefix_zero {n : ℕ} (p : Fin n → Fin n) (h0 : 0 ≤ n := Nat.zero_le n) :
    classicalParkPrefix p 0 h0 = some fun _ ↦ none := by rfl

@[simp] theorem classicalParkPrefix_succ {n : ℕ} (p : Fin n → Fin n) (k : ℕ) (hk : k + 1 ≤ n) :
    classicalParkPrefix p (k + 1) hk =
      (classicalParkPrefix p k (Nat.le_of_succ_le hk)).bind fun spots ↦
        classicalParkStep spots ⟨k, hk⟩ (p ⟨k, hk⟩) := by rfl

/-- Prefix execution of MVP parking for the first `k ≤ n` cars from an empty street. -/
def mvpParkPrefix {n : ℕ} (p : Fin n → Fin n) :
    (k : ℕ) → k ≤ n → Option (Fin n → Option (Fin n))
  | 0, _ => some fun _ ↦ none
  | k + 1, hk =>
    (mvpParkPrefix p k (Nat.le_of_succ_le hk)).bind fun spots ↦
      mvpParkStep spots ⟨k, hk⟩ (p ⟨k, hk⟩)

@[simp] theorem mvpParkPrefix_zero {n : ℕ} (p : Fin n → Fin n) (h0 : 0 ≤ n := Nat.zero_le n) :
    mvpParkPrefix p 0 h0 = some fun _ ↦ none := by rfl

@[simp] theorem mvpParkPrefix_succ {n : ℕ} (p : Fin n → Fin n) (k : ℕ) (hk : k + 1 ≤ n) :
    mvpParkPrefix p (k + 1) hk =
      (mvpParkPrefix p k (Nat.le_of_succ_le hk)).bind fun spots ↦
        mvpParkStep spots ⟨k, hk⟩ (p ⟨k, hk⟩) := by rfl

/-- Full `n`-car execution of the classical parking process. -/
def classicalParkProcess {n : ℕ} (p : Fin n → Fin n) : Option (Fin n → Option (Fin n)) :=
  classicalParkPrefix p n le_rfl

theorem classicalParkProcess_def {n : ℕ} (p : Fin n → Fin n) :
    classicalParkProcess p = classicalParkPrefix p n le_rfl := by rfl

/-- Full `n`-car execution of the MVP parking process. -/
def mvpParkProcess {n : ℕ} (p : Fin n → Fin n) : Option (Fin n → Option (Fin n)) :=
  mvpParkPrefix p n le_rfl

theorem mvpParkProcess_def {n : ℕ} (p : Fin n → Fin n) :
    mvpParkProcess p = mvpParkPrefix p n le_rfl := by rfl

/-! ### Occupied-spot equivalence and `IsParkingFunction` characterization -/

private theorem mvpParkStep_occupied_iff {n : ℕ} (spots : Fin n → Option (Fin n))
    (car pref : Fin n) :
    ((mvpParkStep spots car pref).isSome ↔ (firstFreeSpotFrom spots pref).isSome) ∧
      ∀ s spots', mvpParkStep spots car pref = some spots' →
        firstFreeSpotFrom spots pref = some s →
        ∀ t : Fin n, spots' t = none ↔ spots t = none ∧ t ≠ s := by
  rw [mvpParkStep_def]
  rcases hsp : spots pref with _ | bumped
  · have hff : firstFreeSpotFrom spots pref = some pref :=
      firstFreeSpotFrom_eq_some_iff.mpr ⟨le_rfl, hsp, fun _ hle hlt ↦ absurd hle (not_le_of_gt hlt)⟩
    dsimp only; rw [hff]; refine ⟨by simp, fun s spots' hm hs t ↦ ?_⟩
    cases Option.some.inj hm; cases Option.some.inj hs
    by_cases ht : t = pref <;> simp [ht]
  · dsimp only
    have hcong : firstFreeSpotFrom (Function.update spots pref (some car)) pref =
        firstFreeSpotFrom spots pref :=
      firstFreeSpotFrom_congr_eq_none (fun t ↦ by by_cases ht : t = pref <;> simp [ht, hsp]) pref
    rw [hcong]; refine ⟨by simp, fun s spots' hm hs t ↦ ?_⟩
    rw [hs, Option.map_some, Option.some.injEq] at hm; subst hm
    have hs_none : spots s = none := (firstFreeSpotFrom_eq_some_iff.mp hs).2.1
    have hne : s ≠ pref := fun h ↦ by simp [h, hsp] at hs_none
    by_cases hts : t = s
    · simp [hts]
    · by_cases htp : t = pref <;> simp [hts, htp, hsp, hne.symm]

private theorem prefix_occupied_sync {n : ℕ} (p : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ((mvpParkPrefix p k hk).isSome ↔ (classicalParkPrefix p k hk).isSome) ∧
        ∀ spots₁ spots₂, classicalParkPrefix p k hk = some spots₁ →
          mvpParkPrefix p k hk = some spots₂ → ∀ t : Fin n, spots₂ t = none ↔ spots₁ t = none
  | 0, _ => ⟨Iff.rfl, fun _ _ h₁ h₂ _ ↦ by cases h₁; cases h₂; rfl⟩
  | k + 1, hk => by
    obtain ⟨hiso, hocc⟩ := prefix_occupied_sync p k (Nat.le_of_succ_le hk)
    simp only [classicalParkPrefix_succ, mvpParkPrefix_succ]
    rcases hc : classicalParkPrefix p k (Nat.le_of_succ_le hk) with _ | spots₁
    · have hm : mvpParkPrefix p k (Nat.le_of_succ_le hk) = none := by simpa [hc] using hiso
      simp [hm]
    · obtain ⟨spots₂, hm⟩ := Option.isSome_iff_exists.mp (hiso.mpr (by simp [hc]))
      rw [hm]; simp only [Option.bind_some]
      have hff := firstFreeSpotFrom_congr_eq_none (hocc spots₁ spots₂ hc hm) (p ⟨k, hk⟩)
      obtain ⟨hmsome, hmupd⟩ := mvpParkStep_occupied_iff spots₂ ⟨k, hk⟩ (p ⟨k, hk⟩)
      refine ⟨by rw [hmsome, hff, classicalParkStep_def, Option.isSome_map],
        fun s₁' s₂' hc' hm' t ↦ ?_⟩
      rw [classicalParkStep_def, Option.map_eq_some_iff] at hc'
      obtain ⟨s, hs, rfl⟩ := hc'
      rw [hmupd s s₂' hm' (hff.trans hs) t, hocc spots₁ spots₂ hc hm t]
      by_cases hts : t = s <;> simp [hts]

/-- At every prefix `k ≤ n`, MVP parking succeeds if and only if classical parking succeeds. -/
theorem isSome_mvpParkPrefix_iff_classicalParkPrefix {n : ℕ} (p : Fin n → Fin n) (k : ℕ)
    (hk : k ≤ n) : (mvpParkPrefix p k hk).isSome ↔ (classicalParkPrefix p k hk).isSome :=
  (prefix_occupied_sync p k hk).1

/-- Whenever both `k`-car prefixes succeed, classical and MVP parking leave the exact same spots
unoccupied. -/
theorem mvpParkPrefix_eq_none_iff_classicalParkPrefix {n : ℕ} {p : Fin n → Fin n} {k : ℕ}
    {hk : k ≤ n} {spots₁ spots₂ : Fin n → Option (Fin n)}
    (h₁ : classicalParkPrefix p k hk = some spots₁)
    (h₂ : mvpParkPrefix p k hk = some spots₂) (s : Fin n) :
    spots₂ s = none ↔ spots₁ s = none :=
  (prefix_occupied_sync p k hk).2 spots₁ spots₂ h₁ h₂ s

private def IsPrefixCarState {n : ℕ} (k : ℕ) (spots : Fin n → Option (Fin n)) : Prop :=
  (∀ s c, spots s = some c → c.val < k) ∧
    (∀ c : Fin n, c.val < k → ∃ s, spots s = some c) ∧
    ∀ s₁ s₂ c, spots s₁ = some c → spots s₂ = some c → s₁ = s₂

private theorem isPrefixCarState_update_none {n k : ℕ} (hk : k + 1 ≤ n)
    {spots : Fin n → Option (Fin n)} (hst : IsPrefixCarState k spots) {s₀ : Fin n}
    (hs₀ : spots s₀ = none) :
    IsPrefixCarState (k + 1) (Function.update spots s₀ (some ⟨k, hk⟩)) := by
  obtain ⟨hlt, hex, hinj⟩ := hst
  refine ⟨fun s c hs ↦ ?_, fun c hc ↦ ?_, fun s₁ s₂ c hs₁ hs₂ ↦ ?_⟩
  · by_cases h : s = s₀ <;> update_simp at hs
    · cases hs; exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_lt (hlt s c hs)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | heq
    · obtain ⟨s, hs⟩ := hex c hck
      have hne : s ≠ s₀ := fun h ↦ by simp [h, hs₀] at hs
      exact ⟨s, by update_simp; exact hs⟩
    · exact ⟨s₀, by rw [show c = ⟨k, hk⟩ from Fin.ext heq]; update_simp⟩
  · by_cases h₁ : s₁ = s₀ <;> by_cases h₂ : s₂ = s₀ <;> update_simp at hs₁ hs₂
    · exact h₁.trans h₂.symm
    · cases hs₁; exact absurd (hlt s₂ _ hs₂) (Nat.lt_irrefl k)
    · cases hs₂; exact absurd (hlt s₁ _ hs₁) (Nat.lt_irrefl k)
    · exact hinj s₁ s₂ c hs₁ hs₂

private theorem isPrefixCarState_classical {n : ℕ} (p : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) {spots : Fin n → Option (Fin n)},
      classicalParkPrefix p k hk = some spots →
      IsPrefixCarState k spots ∧ (∀ s c, spots s = some c → p c ≤ s) ∧
        ∀ u s c, spots u = none → u < s → spots s = some c → u < p c
  | 0, _, _, h => by
    cases h; exact ⟨⟨by simp, fun _ hc ↦ absurd hc (Nat.not_lt_zero _), by simp⟩, by simp, by simp⟩
  | k + 1, hk, _, h => by
    rw [classicalParkPrefix_succ, Option.bind_eq_some_iff] at h
    obtain ⟨spots, hprev, hstep⟩ := h
    obtain ⟨hst, hle, hgap⟩ := isPrefixCarState_classical p k (Nat.le_of_succ_le hk) hprev
    rw [classicalParkStep_def, Option.map_eq_some_iff] at hstep
    obtain ⟨s₀, hs₀, rfl⟩ := hstep
    obtain ⟨hpref_le, hs₀_none, hs₀_min⟩ := firstFreeSpotFrom_eq_some_iff.mp hs₀
    refine ⟨isPrefixCarState_update_none hk hst hs₀_none, fun s c hs ↦ ?_, fun u s c hu hus hs ↦ ?_⟩
    · by_cases hss : s = s₀ <;> update_simp at hs
      · subst hss; cases hs; exact hpref_le
      · exact hle s c hs
    · have hu_ne : u ≠ s₀ := fun hh ↦ by subst hh; simp at hu
      update_simp at hu
      by_cases hss : s = s₀ <;> update_simp at hs
      · subst hss; cases hs; by_contra hnot; exact hs₀_min u (le_of_not_gt hnot) hus hu
      · exact hgap u s c hu hus hs

private theorem mvp_prefix_invariants {n : ℕ} (p : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) {spots : Fin n → Option (Fin n)},
      mvpParkPrefix p k hk = some spots →
      (∀ s c, spots s = some c → c.val < k) ∧
        (∀ c : Fin n, c.val < k → ∃ s, spots s = some c) ∧
        (∀ s c, spots s = some c → p c ≤ s) ∧
        ∀ s c, spots s = some c → p c < s → ∃ c', spots (p c) = some c' ∧ c < c'
  | 0, _, _, h => by
    cases h; exact ⟨by simp, fun _ hc ↦ absurd hc (Nat.not_lt_zero _), by simp, by simp⟩
  | k + 1, hk, _, h => by
    rw [mvpParkPrefix_succ, Option.bind_eq_some_iff] at h
    obtain ⟨spots, hprev, hstep⟩ := h
    obtain ⟨hlt, hex, hle, hinv⟩ := mvp_prefix_invariants p k (Nat.le_of_succ_le hk) hprev
    let car : Fin n := ⟨k, hk⟩; let pref : Fin n := p car
    rw [mvpParkStep_def] at hstep
    rcases hsp : spots pref with _ | bumped
    · simp only [show spots (p ⟨k, hk⟩) = none from hsp] at hstep
      rw [Option.some.injEq] at hstep; subst hstep
      refine ⟨fun s c hs ↦ ?_, fun c hc ↦ ?_, fun s c hs ↦ ?_, fun s c hs hps ↦ ?_⟩
      · by_cases hss : s = pref <;> update_simp at hs
        · cases hs; exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hlt s c hs)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | heq
        · obtain ⟨s, hs⟩ := hex c hck
          have hne : s ≠ pref := fun hh ↦ by simp [hh, hsp] at hs
          exact ⟨s, by update_simp; exact hs⟩
        · exact ⟨pref, by rw [show c = car from Fin.ext heq]; update_simp⟩
      · by_cases hss : s = pref <;> update_simp at hs
        · subst hss; cases hs; exact le_rfl
        · exact hle s c hs
      · by_cases hss : s = pref <;> update_simp at hs
        · subst hss; cases hs; exact absurd hps (lt_irrefl _)
        · obtain ⟨c', hc', hcc'⟩ := hinv s c hs hps
          have hne : p c ≠ pref := fun hh ↦ by simp [hh, hsp] at hc'
          exact ⟨c', by update_simp; exact hc', hcc'⟩
    · simp only [show spots (p ⟨k, hk⟩) = some bumped from hsp] at hstep
      rw [Option.map_eq_some_iff] at hstep
      obtain ⟨s₀, hs₀, rfl⟩ := hstep
      obtain ⟨hpref_le, hs₀_none₁, _⟩ := firstFreeSpotFrom_eq_some_iff.mp hs₀
      have hs₀_ne : s₀ ≠ pref := fun hh ↦ by subst hh; simp [pref, car] at hs₀_none₁
      have hs₀_none : spots s₀ = none := by update_simp at hs₀_none₁; exact hs₀_none₁
      have hp_b : p bumped ≤ pref := hle pref bumped hsp
      refine ⟨fun s c hs ↦ ?_, fun c hc ↦ ?_, fun s c hs ↦ ?_, fun s c hs hps ↦ ?_⟩
      · by_cases h1 : s = s₀ <;> update_simp at hs
        · cases hs; exact Nat.lt_succ_of_lt (hlt pref bumped hsp)
        · by_cases h2 : s = pref <;> update_simp at hs
          · cases hs; exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt (hlt s c hs)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | heq
        · by_cases hcb : c = bumped
          · exact ⟨s₀, by rw [hcb]; update_simp⟩
          · obtain ⟨s, hs⟩ := hex c hck
            have h1 : s ≠ s₀ := fun hh ↦ by simp [hh, hs₀_none] at hs
            have h2 : s ≠ pref := fun hh ↦ hcb (Option.some.inj (hs.symm.trans (hh ▸ hsp)))
            exact ⟨s, by update_simp; exact hs⟩
        · exact ⟨pref, by rw [show c = car from Fin.ext heq]; update_simp⟩
      · by_cases h1 : s = s₀ <;> update_simp at hs
        · subst h1; cases hs; exact hp_b.trans hpref_le
        · by_cases h2 : s = pref <;> update_simp at hs
          · subst h2; cases hs; exact le_rfl
          · exact hle s c hs
      · by_cases h1 : s = s₀ <;> update_simp at hs
        · cases hs
          rcases eq_or_lt_of_le hp_b with hpb_eq | hpb_lt
          · exact ⟨car, by rw [hpb_eq]; update_simp, Fin.lt_def.mpr (hlt pref bumped hsp)⟩
          · obtain ⟨c', hc', hbc'⟩ := hinv pref bumped hsp hpb_lt
            exact ⟨c', by
              rw [Function.update_of_ne (ne_of_lt (hpb_lt.trans_le hpref_le)),
                Function.update_of_ne (ne_of_lt hpb_lt)]
              exact hc', hbc'⟩
        · by_cases h2 : s = pref <;> update_simp at hs
          · subst h2; cases hs; exact absurd hps (lt_irrefl _)
          · obtain ⟨c', hc', hcc'⟩ := hinv s c hs hps
            have hn1 : p c ≠ s₀ := fun hh ↦ by simp [hh, hs₀_none] at hc'
            by_cases hpc : p c = pref
            · exact ⟨car, by rw [hpc]; update_simp, Fin.lt_def.mpr (hlt s c hs)⟩
            · exact ⟨c', by update_simp; exact hc', hcc'⟩

private theorem bijective_of_forall_exists_spot {n : ℕ} {spots : Fin n → Option (Fin n)}
    (hex : ∀ c : Fin n, c.val < n → ∃ s, spots s = some c) :
    ∃ π : Equiv.Perm (Fin n), ∀ s : Fin n, spots s = some (π s) := by
  let g : Fin n → Fin n := fun c ↦ Classical.choose (hex c c.isLt)
  have hg : ∀ c : Fin n, spots (g c) = some c := fun c ↦ Classical.choose_spec (hex c c.isLt)
  have hinj : Function.Injective g := fun c₁ c₂ h ↦
    Option.some.inj ((hg c₁).symm.trans ((congrArg spots h).trans (hg c₂)))
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
  exact ⟨e.symm, fun s ↦ by
    have he : g (e.symm s) = s := e.apply_symm_apply s
    simpa [he] using hg (e.symm s)⟩

private theorem card_occupied_of_isPrefixCarState {n k : ℕ} {spots : Fin n → Option (Fin n)}
    (hk : k ≤ n) (hst : IsPrefixCarState k spots) :
    (Finset.univ.filter fun s : Fin n ↦ spots s ≠ none).card = k := by
  obtain ⟨hlt, hex, hinj⟩ := hst
  rw [← Finset.card_range k]
  refine Finset.card_bij
    (fun s hs ↦ ((spots s).get (Option.ne_none_iff_isSome.mp (Finset.mem_filter.mp hs).2)).val)
    (fun s hs ↦ Finset.mem_range.mpr (hlt s _ (Option.some_get _).symm))
    (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
    fun m hm ↦ ?_
  · have h1 : spots s₁ = some ((spots s₁).get
        (Option.ne_none_iff_isSome.mp (Finset.mem_filter.mp hs₁).2)) := (Option.some_get _).symm
    have h2 : spots s₂ = some ((spots s₂).get
        (Option.ne_none_iff_isSome.mp (Finset.mem_filter.mp hs₂).2)) := (Option.some_get _).symm
    exact hinj s₁ s₂ _ h1 (h2.trans (congrArg some (Fin.ext heq.symm)))
  · obtain ⟨s, hs⟩ := hex ⟨m, (Finset.mem_range.mp hm).trans_le hk⟩ (Finset.mem_range.mp hm)
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, by simp [hs]⟩, by simp [hs]⟩

private theorem isSome_classicalParkPrefix_of_isParkingFunction {n : ℕ} {p : Fin n → Fin n}
    (hp : IsParkingFunction p) :
    ∀ (k : ℕ) (hk : k ≤ n), (classicalParkPrefix p k hk).isSome
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨spots, hprev⟩ := Option.isSome_iff_exists.mp
      (isSome_classicalParkPrefix_of_isParkingFunction hp k (Nat.le_of_succ_le hk))
    rw [classicalParkPrefix_succ, hprev, Option.bind_some, classicalParkStep_def, Option.isSome_map]
    by_contra hnot
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnot
    have hnone_from := firstFreeSpotFrom_eq_none_iff.mp hnot
    obtain ⟨hst, _, hgap⟩ := isPrefixCarState_classical p k (Nat.le_of_succ_le hk) hprev
    have hcard_occ := card_occupied_of_isPrefixCarState (Nat.le_of_succ_le hk) hst
    let E := Finset.univ.filter fun s : Fin n ↦ spots s = none
    have hE_ne : E.Nonempty := by
      dsimp only [E]
      have hpart : (Finset.univ.filter fun s : Fin n ↦ spots s = none).card +
          (Finset.univ.filter fun s : Fin n ↦ spots s ≠ none).card = n := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
        have hu : (Finset.univ.filter fun s : Fin n ↦ spots s = none) ∪
            (Finset.univ.filter fun s : Fin n ↦ spots s ≠ none) = Finset.univ := by
          ext s; simp [em]
        rw [hu, Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    let e : Fin n := E.max' hE_ne
    have he_none : spots e = none := (Finset.mem_filter.mp (Finset.max'_mem E hE_ne)).2
    have he_lt_pk : e < p ⟨k, hk⟩ := lt_of_not_ge fun hle ↦ hnone_from e hle he_none
    let S := Finset.univ.filter fun s : Fin n ↦ e < s
    have hS_occ : ∀ s ∈ S, (spots s).isSome := fun s hs ↦ Option.isSome_iff_ne_none.mpr fun hsn ↦
      not_le_of_gt (Finset.mem_filter.mp hs).2
        (Finset.le_max' E s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsn⟩))
    let dflt : Fin n := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le hk)⟩
    have hS_le : S.card ≤ ((Finset.univ.filter fun i : Fin n ↦ ¬ p i ≤ e) \ {⟨k, hk⟩}).card :=
      Finset.card_le_card_of_injOn (fun s ↦ (spots s).getD dflt)
        (fun s hs ↦ by
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hS_occ s hs)
          dsimp only; rw [hc, Option.getD_some]
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _,
                  not_le.mpr (hgap e s c he_none (Finset.mem_filter.mp hs).right hc)⟩,
              Finset.notMem_singleton.mpr fun heq ↦
                Nat.ne_of_lt (hst.left s c hc) (congrArg Fin.val heq)⟩)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp (hS_occ s₁ hs₁)
          obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp (hS_occ s₂ hs₂)
          dsimp only at heq; rw [hc₁, hc₂, Option.getD_some, Option.getD_some] at heq
          exact hst.2.2 s₁ s₂ c₁ hc₁ (heq ▸ hc₂))
    have hS_card : S.card = n - 1 - e.val := by
      rw [← Finset.card_range (n - 1 - e.val)]
      refine Finset.card_bij (fun s _ ↦ s.val - (e.val + 1))
        (fun s hs ↦ by
          have := (Finset.mem_filter.mp hs).right; have := s.isLt
          simp only [Finset.mem_range, Fin.lt_def] at *; omega)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          have := (Finset.mem_filter.mp hs₁).right; have := (Finset.mem_filter.mp hs₂).right
          fin_index)
        (fun m hm ↦ by
          have hm' : m < n - 1 - e.val := Finset.mem_range.mp hm
          have he : e.val < n := e.isLt
          exact ⟨⟨e.val + 1 + m, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by fin_index⟩, by dsimp only; omega⟩)
    have hmem : (⟨k, hk⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n ↦ ¬ p i ≤ e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mpr he_lt_pk⟩
    have hpf := isParkingFunction_iff.mp hp e
    have he_lt : e.val < n := e.isLt
    clear_value e; clear hcard_occ hE_ne hS_occ
    have hpart : (Finset.univ.filter fun i : Fin n ↦ p i ≤ e).card +
        (Finset.univ.filter fun i : Fin n ↦ ¬ p i ≤ e).card = n := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      have hu : (Finset.univ.filter fun i : Fin n ↦ p i ≤ e) ∪
          (Finset.univ.filter fun i : Fin n ↦ ¬ p i ≤ e) = Finset.univ := by
        ext i; simp [le_or_gt]
      rw [hu, Finset.card_univ, Fintype.card_fin]
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hmem)
    simp only [Finset.card_singleton] at hsdiff
    omega

/-- The classical parking process parks all `n` cars if and only if `p` is a parking function. -/
theorem isSome_classicalParkProcess_iff {n : ℕ} {p : Fin n → Fin n} :
    (classicalParkProcess p).isSome ↔ IsParkingFunction p := by
  refine ⟨fun h ↦ ?_, fun hp ↦ isSome_classicalParkPrefix_of_isParkingFunction hp n le_rfl⟩
  obtain ⟨spots, hs⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hst, hle, _⟩ := isPrefixCarState_classical p n le_rfl hs
  obtain ⟨π, hπ⟩ := bijective_of_forall_exists_spot hst.2.1
  exact (isParkingFunction_iff_exists_perm_le p).mpr ⟨π, fun s ↦ hle s (π s) (hπ s)⟩

/-- The MVP parking process parks all `n` cars if and only if `p` is a parking function. -/
theorem isSome_mvpParkProcess_iff {n : ℕ} {p : Fin n → Fin n} :
    (mvpParkProcess p).isSome ↔ IsParkingFunction p := by
  rw [mvpParkProcess_def, isSome_mvpParkPrefix_iff_classicalParkPrefix, ← classicalParkProcess_def,
    isSome_classicalParkProcess_iff]

/-! ### Computable outcome maps and outcome fibres -/

/-- Extracts `some π` from a street state `spots` when `spots s = some (π s)` for a permutation
`π : Equiv.Perm (Fin n)`, and returns `none` otherwise. -/
def extractOutcomePerm {n : ℕ} (spots : Fin n → Option (Fin n)) : Option (Equiv.Perm (Fin n)) :=
  if h₁ : ∀ s : Fin n, (spots s).isSome then
    if h₂ : ∀ c : Fin n, (Finset.univ.filter fun s : Fin n ↦ spots s = some c).Nonempty then
      if h₃ : ∀ s₁ s₂ : Fin n, spots s₁ = spots s₂ → s₁ = s₂ then
        some
          { toFun := fun s ↦ (spots s).get (h₁ s)
            invFun := fun c ↦ (Finset.univ.filter fun s : Fin n ↦ spots s = some c).min' (h₂ c)
            left_inv := fun s ↦ by
              have hm := (Finset.mem_filter.mp (Finset.min'_mem _ (h₂ ((spots s).get (h₁ s))))).2
              exact h₃ _ s (hm.trans (Option.some_get (h₁ s)))
            right_inv := fun c ↦ by
              have hm := (Finset.mem_filter.mp (Finset.min'_mem _ (h₂ c))).2
              exact Option.some.inj ((Option.some_get (h₁ _)).trans hm) }
      else none
    else none
  else none

private theorem extractOutcomePerm_eq_some_iff {n : ℕ} {spots : Fin n → Option (Fin n)}
    {π : Equiv.Perm (Fin n)} :
    extractOutcomePerm spots = some π ↔ ∀ s : Fin n, spots s = some (π s) := by
  unfold extractOutcomePerm; refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · split_ifs at h with h₁ h₂ h₃; cases Option.some.inj h; exact (Option.some_get (h₁ s)).symm
  · have h₁ : ∀ s : Fin n, (spots s).isSome := fun s ↦ by rw [h s]; rfl
    have h₂ : ∀ c : Fin n, (Finset.univ.filter fun s : Fin n ↦ spots s = some c).Nonempty :=
      fun c ↦ ⟨π.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩⟩
    have h₃ : ∀ s₁ s₂ : Fin n, spots s₁ = spots s₂ → s₁ = s₂ := fun s₁ s₂ hs ↦
      π.injective (Option.some.inj ((h s₁).symm.trans (hs.trans (h s₂))))
    split_ifs
    rw [Option.some.injEq]; ext s
    exact congrArg Fin.val (Option.some.inj ((Option.some_get (h₁ s)).trans (h s)))

/-- Computable partial classical parking outcome (`some π` on parking functions, `none` else). -/
def classicalOutcomePerm? {n : ℕ} (p : Fin n → Fin n) : Option (Equiv.Perm (Fin n)) :=
  (classicalParkProcess p).bind extractOutcomePerm

theorem classicalOutcomePerm?_def {n : ℕ} (p : Fin n → Fin n) :
    classicalOutcomePerm? p = (classicalParkProcess p).bind extractOutcomePerm := by rfl

/-- Computable partial MVP parking outcome (`some π` on parking functions, `none` else). -/
def mvpOutcome? {n : ℕ} (p : Fin n → Fin n) : Option (Equiv.Perm (Fin n)) :=
  (mvpParkProcess p).bind extractOutcomePerm

theorem mvpOutcome?_def {n : ℕ} (p : Fin n → Fin n) :
    mvpOutcome? p = (mvpParkProcess p).bind extractOutcomePerm := by rfl

theorem classicalOutcomePerm?_eq_some_iff_classicalParkProcess {n : ℕ} {p : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} :
    classicalOutcomePerm? p = some π ↔ classicalParkProcess p = some fun s ↦ some (π s) := by
  rw [classicalOutcomePerm?_def, Option.bind_eq_some_iff]
  exact ⟨fun ⟨_, hs, hp⟩ ↦ hs.trans (congrArg some (funext (extractOutcomePerm_eq_some_iff.mp hp))),
    fun hs ↦ ⟨_, hs, extractOutcomePerm_eq_some_iff.mpr fun _ ↦ rfl⟩⟩

theorem mvpOutcome?_eq_some_iff_mvpParkProcess {n : ℕ} {p : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} :
    mvpOutcome? p = some π ↔ mvpParkProcess p = some fun s ↦ some (π s) := by
  rw [mvpOutcome?_def, Option.bind_eq_some_iff]
  exact ⟨fun ⟨_, hs, hp⟩ ↦ hs.trans (congrArg some (funext (extractOutcomePerm_eq_some_iff.mp hp))),
    fun hs ↦ ⟨_, hs, extractOutcomePerm_eq_some_iff.mpr fun _ ↦ rfl⟩⟩

@[simp, grind =]
theorem isSome_classicalOutcomePerm?_iff {n : ℕ} {p : Fin n → Fin n} :
    (classicalOutcomePerm? p).isSome ↔ IsParkingFunction p := by
  rw [← isSome_classicalParkProcess_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
  refine ⟨fun ⟨π, hπ⟩ ↦ ⟨_, classicalOutcomePerm?_eq_some_iff_classicalParkProcess.mp hπ⟩,
    fun ⟨spots, hs⟩ ↦ ?_⟩
  obtain ⟨π, hπ⟩ :=
    bijective_of_forall_exists_spot (isPrefixCarState_classical p n le_rfl hs).1.2.1
  exact ⟨π, classicalOutcomePerm?_eq_some_iff_classicalParkProcess.mpr
    (hs.trans (congrArg some (funext hπ)))⟩

@[simp, grind =]
theorem isSome_mvpOutcome?_iff {n : ℕ} {p : Fin n → Fin n} :
    (mvpOutcome? p).isSome ↔ IsParkingFunction p := by
  rw [← isSome_mvpParkProcess_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
  refine ⟨fun ⟨π, hπ⟩ ↦ ⟨_, mvpOutcome?_eq_some_iff_mvpParkProcess.mp hπ⟩, fun ⟨spots, hs⟩ ↦ ?_⟩
  obtain ⟨π, hπ⟩ := bijective_of_forall_exists_spot (mvp_prefix_invariants p n le_rfl hs).2.1
  exact ⟨π, mvpOutcome?_eq_some_iff_mvpParkProcess.mpr (hs.trans (congrArg some (funext hπ)))⟩

/-- Total classical parking outcome permutation guarded by `hp : IsParkingFunction p`. -/
def classicalOutcomePerm {n : ℕ} (p : Fin n → Fin n) (hp : IsParkingFunction p) :
    Equiv.Perm (Fin n) :=
  (classicalOutcomePerm? p).get (isSome_classicalOutcomePerm?_iff.mpr hp)

theorem classicalOutcomePerm_def {n : ℕ} (p : Fin n → Fin n) (hp : IsParkingFunction p) :
    classicalOutcomePerm p hp =
      (classicalOutcomePerm? p).get (isSome_classicalOutcomePerm?_iff.mpr hp) := by
  rfl

/-- Total MVP parking outcome permutation guarded by `hp : IsParkingFunction p`. -/
def mvpOutcome {n : ℕ} (p : Fin n → Fin n) (hp : IsParkingFunction p) : Equiv.Perm (Fin n) :=
  (mvpOutcome? p).get (isSome_mvpOutcome?_iff.mpr hp)

theorem mvpOutcome_def {n : ℕ} (p : Fin n → Fin n) (hp : IsParkingFunction p) :
    mvpOutcome p hp = (mvpOutcome? p).get (isSome_mvpOutcome?_iff.mpr hp) := by rfl

@[simp, grind =]
theorem classicalOutcomePerm?_of_isParkingFunction {n : ℕ} {p : Fin n → Fin n}
    (hp : IsParkingFunction p) : classicalOutcomePerm? p = some (classicalOutcomePerm p hp) := by
  rw [classicalOutcomePerm_def]; exact (Option.some_get _).symm

@[simp, grind =]
theorem mvpOutcome?_of_isParkingFunction {n : ℕ} {p : Fin n → Fin n} (hp : IsParkingFunction p) :
    mvpOutcome? p = some (mvpOutcome p hp) := by
  rw [mvpOutcome_def]; exact (Option.some_get _).symm

theorem classicalOutcomePerm?_eq_some_iff {n : ℕ} {p : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} :
    classicalOutcomePerm? p = some π ↔
      ∃ hp : IsParkingFunction p, classicalOutcomePerm p hp = π := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp : IsParkingFunction p := isSome_classicalOutcomePerm?_iff.mp (by simp [h])
    exact ⟨hp, Option.some.inj ((classicalOutcomePerm?_of_isParkingFunction hp).symm.trans h)⟩
  · rintro ⟨hp, rfl⟩; exact classicalOutcomePerm?_of_isParkingFunction hp

theorem mvpOutcome?_eq_some_iff {n : ℕ} {p : Fin n → Fin n} {π : Equiv.Perm (Fin n)} :
    mvpOutcome? p = some π ↔ ∃ hp : IsParkingFunction p, mvpOutcome p hp = π := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp : IsParkingFunction p := isSome_mvpOutcome?_iff.mp (by simp [h])
    exact ⟨hp, Option.some.inj ((mvpOutcome?_of_isParkingFunction hp).symm.trans h)⟩
  · rintro ⟨hp, rfl⟩; exact mvpOutcome?_of_isParkingFunction hp

@[simp, grind =]
theorem classicalOutcomePerm?_eq_none_iff {n : ℕ} {p : Fin n → Fin n} :
    classicalOutcomePerm? p = none ↔ ¬ IsParkingFunction p := by
  rw [← Option.not_isSome_iff_eq_none, isSome_classicalOutcomePerm?_iff]

@[simp, grind =]
theorem mvpOutcome?_eq_none_iff {n : ℕ} {p : Fin n → Fin n} :
    mvpOutcome? p = none ↔ ¬ IsParkingFunction p := by
  rw [← Option.not_isSome_iff_eq_none, isSome_mvpOutcome?_iff]

theorem classicalParkProcess_eq_some_iff {n : ℕ} {p : Fin n → Fin n}
    {spots : Fin n → Option (Fin n)} :
    classicalParkProcess p = some spots ↔
      ∃ hp : IsParkingFunction p, ∀ s : Fin n, spots s = some (classicalOutcomePerm p hp s) := by
  refine ⟨fun hs ↦ ?_, fun ⟨hp, hspots⟩ ↦ ?_⟩
  · have hp : IsParkingFunction p := isSome_classicalParkProcess_iff.mp (by simp [hs])
    have heq := Option.some.inj (hs.symm.trans
      (classicalOutcomePerm?_eq_some_iff_classicalParkProcess.mp
        (classicalOutcomePerm?_of_isParkingFunction hp)))
    exact ⟨hp, congrFun heq⟩
  · rw [funext hspots]
    exact classicalOutcomePerm?_eq_some_iff_classicalParkProcess.mp
      (classicalOutcomePerm?_of_isParkingFunction hp)

theorem mvpParkProcess_eq_some_iff {n : ℕ} {p : Fin n → Fin n} {spots : Fin n → Option (Fin n)} :
    mvpParkProcess p = some spots ↔
      ∃ hp : IsParkingFunction p, ∀ s : Fin n, spots s = some (mvpOutcome p hp s) := by
  refine ⟨fun hs ↦ ?_, fun ⟨hp, hspots⟩ ↦ ?_⟩
  · have hp : IsParkingFunction p := isSome_mvpParkProcess_iff.mp (by simp [hs])
    have heq := Option.some.inj (hs.symm.trans
      (mvpOutcome?_eq_some_iff_mvpParkProcess.mp (mvpOutcome?_of_isParkingFunction hp)))
    exact ⟨hp, congrFun heq⟩
  · rw [funext hspots]
    exact mvpOutcome?_eq_some_iff_mvpParkProcess.mp (mvpOutcome?_of_isParkingFunction hp)

/-- The fibre of parking functions producing outcome `π` under classical parking. -/
def classicalFibre {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter fun p ↦ classicalOutcomePerm? p = some π

theorem classicalFibre_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    classicalFibre π =
      (parkingFunctions n).filter fun p ↦ classicalOutcomePerm? p = some π := by
  rfl

/-- The fibre of parking functions producing outcome `π` under MVP parking. -/
def mvpFibre {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter fun p ↦ mvpOutcome? p = some π

theorem mvpFibre_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mvpFibre π = (parkingFunctions n).filter fun p ↦ mvpOutcome? p = some π := by rfl

@[simp, grind =]
theorem mem_classicalFibre {n : ℕ} {p : Fin n → Fin n} {π : Equiv.Perm (Fin n)} :
    p ∈ classicalFibre π ↔ classicalOutcomePerm? p = some π := by
  rw [classicalFibre_def, Finset.mem_filter, mem_parkingFunctions, and_iff_right_iff_imp]
  exact fun h ↦ (classicalOutcomePerm?_eq_some_iff.mp h).1

theorem mem_classicalFibre_of_isParkingFunction {n : ℕ} {p : Fin n → Fin n}
    (hp : IsParkingFunction p) {π : Equiv.Perm (Fin n)} :
    p ∈ classicalFibre π ↔ classicalOutcomePerm p hp = π := by simp [hp]

@[simp, grind =]
theorem mem_mvpFibre {n : ℕ} {p : Fin n → Fin n} {π : Equiv.Perm (Fin n)} :
    p ∈ mvpFibre π ↔ mvpOutcome? p = some π := by
  rw [mvpFibre_def, Finset.mem_filter, mem_parkingFunctions, and_iff_right_iff_imp]
  exact fun h ↦ (mvpOutcome?_eq_some_iff.mp h).1

theorem mem_mvpFibre_of_isParkingFunction {n : ℕ} {p : Fin n → Fin n} (hp : IsParkingFunction p)
    {π : Equiv.Perm (Fin n)} :
    p ∈ mvpFibre π ↔ mvpOutcome p hp = π := by simp [hp]

/-- The classical outcome fibres partition `parkingFunctions n`. -/
theorem sum_card_classicalFibre (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n), (classicalFibre π).card = (parkingFunctions n).card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_biUnion, mem_classicalFibre, mem_parkingFunctions,
      classicalOutcomePerm?_eq_some_iff]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨classicalOutcomePerm p hp, Finset.mem_univ _, hp, rfl⟩⟩
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (Option.some.inj ((mem_classicalFibre.mp h₁).symm.trans (mem_classicalFibre.mp h₂)))

/-- The MVP outcome fibres partition `parkingFunctions n`. -/
theorem sum_card_mvpFibre (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n), (mvpFibre π).card = (parkingFunctions n).card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_biUnion, mem_mvpFibre, mem_parkingFunctions, mvpOutcome?_eq_some_iff]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨mvpOutcome p hp, Finset.mem_univ _, hp, rfl⟩⟩
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (Option.some.inj ((mem_mvpFibre.mp h₁).symm.trans (mem_mvpFibre.mp h₂)))

private theorem firstFreeSpotFrom_eq_parkFind? {n : ℕ} (spots : Fin n → Option (Fin n))
    (start : Fin n) :
    firstFreeSpotFrom spots start =
      parkFind? (Finset.univ.filter fun s : Fin n ↦ spots s ≠ none) start := by
  refine Option.ext fun s ↦ ?_
  rw [firstFreeSpotFrom_eq_some_iff, parkFind?_eq_some_iff]
  simp

private theorem parkCars?_eq_map_classicalParkPrefix {n : ℕ} (p : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      parkCars? p k =
        (classicalParkPrefix p k hk).map fun spots ↦
          Finset.univ.filter fun s : Fin n ↦ spots s ≠ none
  | 0, _ => by simp
  | k + 1, hk => by
    rw [parkCars?_succ_of_lt p hk, classicalParkPrefix_succ,
      parkCars?_eq_map_classicalParkPrefix p k (Nat.le_of_succ_le hk)]
    rcases classicalParkPrefix p k (Nat.le_of_succ_le hk) with _ | spots
    · rfl
    · simp only [Option.map_some, Option.bind_some, classicalParkStep_def,
        ← firstFreeSpotFrom_eq_parkFind?]
      rcases firstFreeSpotFrom spots (p ⟨k, hk⟩) with _ | s₀
      · rfl
      · simp only [Option.map_some, Option.some.injEq]
        ext t
        by_cases hts : t = s₀ <;> simp [hts]

private theorem classicalParkPrefix_mono_some {n : ℕ} {p : Fin n → Fin n} :
    ∀ {m k : ℕ} (hk : k ≤ n) (hm : m ≤ n), k ≤ m →
      ∀ {spotsₘ : Fin n → Option (Fin n)},
      classicalParkPrefix p m hm = some spotsₘ →
      ∃ spotsₖ : Fin n → Option (Fin n),
        classicalParkPrefix p k hk = some spotsₖ ∧ ∀ s c, spotsₖ s = some c → spotsₘ s = some c
  | 0, k, hk, _, hkm, spotsₘ, hsm => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
    exact ⟨spotsₘ, hsm, fun _ _ h ↦ h⟩
  | m + 1, k, hk, hm, hkm, spotsₘ, hsm => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact ⟨spotsₘ, hsm, fun _ _ h ↦ h⟩
    · rw [classicalParkPrefix_succ, Option.bind_eq_some_iff] at hsm
      obtain ⟨spots', hprev, hstep⟩ := hsm
      rw [classicalParkStep_def, Option.map_eq_some_iff] at hstep
      obtain ⟨s₀, hs₀, rfl⟩ := hstep
      have hs₀_none : spots' s₀ = none := (firstFreeSpotFrom_eq_some_iff.mp hs₀).2.1
      obtain ⟨spotsₖ, hk_eq, hsub⟩ :=
        classicalParkPrefix_mono_some hk (Nat.le_of_succ_le hm) (Nat.lt_succ_iff.mp hlt) hprev
      refine ⟨spotsₖ, hk_eq, fun s c hsc ↦ ?_⟩
      have hsp := hsub s c hsc
      have hne : s ≠ s₀ := fun h ↦ by simp [h, hs₀_none] at hsp
      rw [Function.update_of_ne hne]
      exact hsp

private theorem parkCarPos?_eq_some_of_classicalOutcomePerm? {n : ℕ} {p : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} (h : classicalOutcomePerm? p = some π) (c : Fin n) :
    parkCarPos? p c = some (π.symm c) := by
  have hproc : classicalParkPrefix p n le_rfl = some fun s ↦ some (π s) :=
    classicalOutcomePerm?_eq_some_iff_classicalParkProcess.mp h
  obtain ⟨spots₁, hsucc, hsub⟩ := classicalParkPrefix_mono_some c.isLt le_rfl c.isLt hproc
  rw [classicalParkPrefix_succ, Option.bind_eq_some_iff] at hsucc
  obtain ⟨spots₀, hprev, hstep⟩ := hsucc
  rw [classicalParkStep_def, Option.map_eq_some_iff] at hstep
  obtain ⟨s₀, hs₀, rfl⟩ := hstep
  have hpi_s₀ : some (π s₀) = some c := hsub s₀ c (Function.update_self _ _ _)
  have hs₀_eq : s₀ = π.symm c := by
    apply π.injective
    simpa using Option.some.inj hpi_s₀
  rw [parkCarPos?_def, parkCars?_eq_map_classicalParkPrefix p c.val (Nat.le_of_lt c.isLt),
    hprev, Option.map_some, Option.bind_some, ← firstFreeSpotFrom_eq_parkFind?]
  simpa [hs₀_eq] using hs₀

/-- `Combinatorics.classicalOutcomePerm?` agrees identically with `Combinatorics.parkPerm?`. -/
theorem classicalOutcomePerm?_eq_parkPerm? {n : ℕ} (p : Fin n → Fin n) :
    classicalOutcomePerm? p = parkPerm? p := by
  by_cases hp : IsParkingFunction p
  · obtain ⟨π, hπ⟩ : ∃ π, classicalOutcomePerm? p = some π :=
      Option.isSome_iff_exists.mp (isSome_classicalOutcomePerm?_iff.mpr hp)
    obtain ⟨τ, hτ⟩ : ∃ τ, parkPerm? p = some τ :=
      Option.isSome_iff_exists.mp ((parkPerm?_isSome_iff p).mpr hp)
    have heq : π = τ := by
      apply Equiv.symm_bijective.injective
      ext c
      have h1 : parkCarPos? p c = some (π.symm c) :=
        parkCarPos?_eq_some_of_classicalOutcomePerm? hπ c
      have h2 : parkCarPos? p c = some (τ.symm c) :=
        parkCarPos?_eq_some_of_parkPerm?_eq_some hτ c
      exact congrArg Fin.val (Option.some.inj (h1.symm.trans h2))
    rw [hπ, hτ, heq]
  · have h2 : parkPerm? p = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      intro τ hτ
      exact hp ((parkPerm?_isSome_iff p).mp (by simp [hτ]))
    rw [classicalOutcomePerm?_eq_none_iff.mpr hp, h2]

/-- `Combinatorics.classicalOutcomePerm` agrees with `Combinatorics.parkingPerm`. -/
theorem classicalOutcomePerm_eq_parkingPerm {n : ℕ} (p : Fin n → Fin n)
    (hp : IsParkingFunction p) :
    classicalOutcomePerm p hp = parkingPerm p hp := by
  apply Option.some.inj
  rw [← classicalOutcomePerm?_of_isParkingFunction hp,
    ← parkPerm?_eq_some_parkingPerm hp,
    classicalOutcomePerm?_eq_parkPerm?]

/-- `Combinatorics.classicalFibre` equals the `parkPerm?` fibre over `π`. -/
theorem classicalFibre_eq_filter_parkPerm? {n : ℕ} (π : Equiv.Perm (Fin n)) :
    classicalFibre π =
      Finset.univ.filter fun p : Fin n → Fin n ↦ parkPerm? p = some π := by
  ext p
  simp [mem_classicalFibre, classicalOutcomePerm?_eq_parkPerm?]

/-- The classical outcome fibre over `π` has cardinality `∏ i, parkingTable π i`. -/
theorem card_classicalFibre {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (classicalFibre π).card = ∏ i : Fin n, parkingTable π i := by
  rw [classicalFibre_eq_filter_parkPerm?, card_filter_parkPerm?_eq_some]

private theorem parkPrefix_of_injOn_lt {n : ℕ} {p : Fin n → Fin n} :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ a b : Fin n, a.val < k → b.val < k → p a = p b → a = b) →
      ∃ spots : Fin n → Option (Fin n),
        classicalParkPrefix p k hk = some spots ∧ mvpParkPrefix p k hk = some spots ∧
          (∀ c : Fin n, c.val < k → spots (p c) = some c) ∧
          ∀ s : Fin n, (∀ c : Fin n, c.val < k → p c ≠ s) → spots s = none
  | 0, _, _ => ⟨fun _ ↦ none, rfl, rfl, fun _ hc ↦ absurd hc (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | k + 1, hk, hinj => by
    obtain ⟨spots, hcl, hmvp, hsome, hnone⟩ := parkPrefix_of_injOn_lt k (Nat.le_of_succ_le hk)
      fun a b ha hb ↦ hinj a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb)
    let c₀ : Fin n := ⟨k, hk⟩
    have hp_none : spots (p c₀) = none := hnone (p c₀) fun c hc hpc ↦
      Nat.ne_of_lt hc (congrArg Fin.val (hinj c c₀ (Nat.lt_succ_of_lt hc) (Nat.lt_succ_self k) hpc))
    have hff : firstFreeSpotFrom spots (p c₀) = some (p c₀) :=
      firstFreeSpotFrom_eq_some_iff.mpr
        ⟨le_rfl, hp_none, fun _ hle hlt ↦ absurd hle (not_le_of_gt hlt)⟩
    refine ⟨Function.update spots (p c₀) (some c₀),
      by rw [classicalParkPrefix_succ, hcl, Option.bind_some, classicalParkStep_def, hff,
        Option.map_some],
      by rw [mvpParkPrefix_succ, hmvp, Option.bind_some, mvpParkStep_def, hp_none],
      fun c hc ↦ ?_, fun s hs ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | heq
      · have hne : p c ≠ p c₀ := fun hh ↦ Nat.ne_of_lt hck
          (congrArg Fin.val (hinj c c₀ (Nat.lt_succ_of_lt hck) (Nat.lt_succ_self k) hh))
        rw [Function.update_of_ne hne, hsome c hck]
      · rw [show c = c₀ from Fin.ext heq, Function.update_self]
    · rw [Function.update_of_ne (hs c₀ (Nat.lt_succ_self k)).symm]
      exact hnone s fun c hc ↦ hs c (Nat.lt_succ_of_lt hc)

/-- Every inverse permutation `⇑π⁻¹ : Fin n → Fin n` is a parking function. -/
theorem isParkingFunction_symm_coe {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsParkingFunction (⇑π⁻¹ : Fin n → Fin n) :=
  (isParkingFunction_iff_exists_perm_le _).mpr ⟨π, fun _ ↦ by simp⟩

@[simp, grind =]
theorem mvpOutcome?_coe_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mvpOutcome? (⇑π.symm : Fin n → Fin n) = some π := by
  obtain ⟨spots, _, hmvp, hsome, _⟩ := parkPrefix_of_injOn_lt (p := (⇑π.symm : Fin n → Fin n))
    n le_rfl fun _ _ _ _ h ↦ π.symm.injective h
  rw [mvpOutcome?_eq_some_iff_mvpParkProcess, mvpParkProcess_def, hmvp, Option.some.injEq]
  funext s; simpa using hsome (π s) (π s).isLt

/-- When car `i` prefers spot `π⁻¹ i`, zero collisions occur and MVP parking yields `π`. -/
theorem mvpOutcome?_symm_coe {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mvpOutcome? (⇑π⁻¹ : Fin n → Fin n) = some π := by simp

@[simp, grind =]
theorem classicalOutcomePerm?_coe_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    classicalOutcomePerm? (⇑π.symm : Fin n → Fin n) = some π := by
  obtain ⟨spots, hcl, _, hsome, _⟩ := parkPrefix_of_injOn_lt (p := (⇑π.symm : Fin n → Fin n))
    n le_rfl fun _ _ _ _ h ↦ π.symm.injective h
  rw [classicalOutcomePerm?_eq_some_iff_classicalParkProcess, classicalParkProcess_def, hcl,
    Option.some.injEq]
  funext s; simpa using hsome (π s) (π s).isLt

/-- When car `i` prefers spot `π⁻¹ i`, zero collisions occur and classical parking yields `π`. -/
theorem classicalOutcomePerm?_symm_coe {n : ℕ} (π : Equiv.Perm (Fin n)) :
    classicalOutcomePerm? (⇑π⁻¹ : Fin n → Fin n) = some π := by simp

/-- Every MVP outcome fibre contains `⇑π⁻¹` and is therefore nonempty. -/
theorem symm_coe_mem_mvpFibre {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (⇑π⁻¹ : Fin n → Fin n) ∈ mvpFibre π := by simp

theorem mvpFibre_nonempty {n : ℕ} (π : Equiv.Perm (Fin n)) : (mvpFibre π).Nonempty :=
  ⟨⇑π⁻¹, symm_coe_mem_mvpFibre π⟩

/-! ### Forward-movement, prefix-swap equivariance, and first-collision invariance -/

/-- Under MVP parking, every car `mvpOutcome p hp s` parks at or beyond its preferred spot. -/
theorem apply_mvpOutcome_le {n : ℕ} {p : Fin n → Fin n} (hp : IsParkingFunction p) (s : Fin n) :
    p (mvpOutcome p hp s) ≤ s :=
  (mvp_prefix_invariants p n le_rfl
    (mvpOutcome?_eq_some_iff_mvpParkProcess.mp (mvpOutcome?_of_isParkingFunction hp))).2.2.1
    s (mvpOutcome p hp s) rfl

/-- Under MVP parking, if `p (mvpOutcome p hp s) < s`, then `p (mvpOutcome p hp s)` is occupied
by a strictly later-arriving car. -/
theorem lt_mvpOutcome_of_apply_lt {n : ℕ} {p : Fin n → Fin n} (hp : IsParkingFunction p)
    {s : Fin n} (h : p (mvpOutcome p hp s) < s) :
    mvpOutcome p hp s < mvpOutcome p hp (p (mvpOutcome p hp s)) := by
  obtain ⟨c', hc', hlt⟩ := (mvp_prefix_invariants p n le_rfl
    (mvpOutcome?_eq_some_iff_mvpParkProcess.mp (mvpOutcome?_of_isParkingFunction hp))).2.2.2
    s (mvpOutcome p hp s) rfl h
  cases Option.some.inj hc'; exact hlt

/-- If `p (π s) = s` for every spot `s : Fin n`, then `mvpOutcome p hp = π`. -/
theorem mvpOutcome_eq_of_forall_apply_eq {n : ℕ} {p : Fin n → Fin n} (hp : IsParkingFunction p)
    {π : Equiv.Perm (Fin n)} (h : ∀ s : Fin n, p (π s) = s) : mvpOutcome p hp = π := by
  have hp_eq : p = (⇑π⁻¹ : Fin n → Fin n) := funext fun c ↦ by simpa using h (π⁻¹ c)
  have hm : mvpOutcome? p = some π := hp_eq ▸ mvpOutcome?_symm_coe π
  exact Option.some.inj ((mvpOutcome?_of_isParkingFunction hp).symm.trans hm)

private theorem mvpParkStep_map_perm {n : ℕ} {spots₁ spots₂ : Fin n → Option (Fin n)}
    (τ : Equiv.Perm (Fin n)) (hspots : ∀ s : Fin n, spots₂ s = (spots₁ s).map τ)
    {car : Fin n} (hcar : τ car = car) (pref : Fin n) :
    mvpParkStep spots₂ car pref =
      (mvpParkStep spots₁ car pref).map fun spots s ↦ (spots s).map τ := by
  rw [mvpParkStep_def, mvpParkStep_def, hspots pref]
  rcases hsp : spots₁ pref with _ | bumped
  · simp only [Option.map_none, Option.map_some, Option.some.injEq]
    funext s; by_cases hs : s = pref <;> simp [hs, hspots s, hcar]
  · dsimp only
    have hmid : ∀ s : Fin n, Function.update spots₂ pref (some car) s =
        (Function.update spots₁ pref (some car) s).map τ := fun s ↦ by
      by_cases hs : s = pref <;> simp [hs, hspots s, hcar]
    have hff : firstFreeSpotFrom (Function.update spots₂ pref (some car)) pref =
        firstFreeSpotFrom (Function.update spots₁ pref (some car)) pref :=
      firstFreeSpotFrom_congr_eq_none (fun s ↦ by rw [hmid s]; simp) pref
    rw [hff, Option.map_map]
    exact Option.map_congr fun s₀ _ ↦ funext fun s ↦ by by_cases hs : s = s₀ <;> simp [hs, hmid s]

private theorem mvpParkPrefix_suffix_map {n : ℕ} {p₁ p₂ : Fin n → Fin n} (τ : Equiv.Perm (Fin n))
    {k : ℕ} (hk : k ≤ n)
    (hinit : mvpParkPrefix p₂ k hk = (mvpParkPrefix p₁ k hk).map fun spots s ↦ (spots s).map τ)
    (hfix : ∀ c : Fin n, k ≤ c.val → τ c = c) (hp : ∀ c : Fin n, k ≤ c.val → p₂ c = p₁ c)
    (m : ℕ) (hm : m ≤ n) (hkm : k ≤ m) :
    mvpParkPrefix p₂ m hm = (mvpParkPrefix p₁ m hm).map fun spots s ↦ (spots s).map τ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hinit
  | succ d ih =>
    have hkd : k + d ≤ n := Nat.le_of_succ_le hm
    simp only [Nat.add_succ, mvpParkPrefix_succ, ih hkd (Nat.le_add_right k d)]
    rcases mvpParkPrefix p₁ (k + d) hkd with _ | spots₁
    · rfl
    · simp only [Option.map_some, Option.bind_some, hp ⟨k + d, hm⟩ (Nat.le_add_right k d)]
      exact mvpParkStep_map_perm τ (fun _ ↦ rfl) (hfix ⟨k + d, hm⟩ (Nat.le_add_right k d)) _

private theorem classicalParkPrefix_suffix_congr {n : ℕ} {p₁ p₂ : Fin n → Fin n} {k : ℕ}
    (hk : k ≤ n) (hinit : classicalParkPrefix p₁ k hk = classicalParkPrefix p₂ k hk)
    (hp : ∀ c : Fin n, k ≤ c.val → p₁ c = p₂ c) (m : ℕ) (hm : m ≤ n) (hkm : k ≤ m) :
    classicalParkPrefix p₁ m hm = classicalParkPrefix p₂ m hm := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hinit
  | succ d ih =>
    simp only [Nat.add_succ, classicalParkPrefix_succ,
      ih (Nat.le_of_succ_le hm) (Nat.le_add_right k d), hp ⟨k + d, hm⟩ (Nat.le_add_right k d)]

/-- **Collision-free prefix transposition equivariance**: if `p` is injective on `{c | c ≤ j}` and
`i ≤ j`, then `mvpOutcome? (p ∘ Equiv.swap i j) = (mvpOutcome? p).map (Equiv.swap i j * ·)`. -/
theorem mvpOutcome?_comp_swap_of_injective_le {n : ℕ} {p : Fin n → Fin n} {i j : Fin n}
    (hij : i ≤ j) (hinj : ∀ a ≤ j, ∀ b ≤ j, p a = p b → a = b) :
    mvpOutcome? (p ∘ Equiv.swap i j) = (mvpOutcome? p).map (Equiv.swap i j * ·) := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hτ_le : ∀ c : Fin n, c ≤ j → τ c ≤ j := fun c hc ↦ by
    by_cases hci : c = i
    · subst hci; simp [τ]
    · by_cases hcj : c = j
      · subst hcj; simp [τ, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne hci hcj]; exact hc
  obtain ⟨spots₁, _, hm₁, hsome₁, hnone₁⟩ := parkPrefix_of_injOn_lt (p := p) (j.val + 1) j.isLt
    fun a b ha hb ↦ hinj a (Nat.lt_succ_iff.mp ha) b (Nat.lt_succ_iff.mp hb)
  obtain ⟨spots₂, _, hm₂, hsome₂, hnone₂⟩ := parkPrefix_of_injOn_lt (p := p ∘ τ) (j.val + 1) j.isLt
    fun a b ha hb hab ↦ τ.injective
      (hinj (τ a) (hτ_le a (Nat.lt_succ_iff.mp ha)) (τ b) (hτ_le b (Nat.lt_succ_iff.mp hb)) hab)
  have hinit : mvpParkPrefix (p ∘ τ) (j.val + 1) j.isLt =
      (mvpParkPrefix p (j.val + 1) j.isLt).map fun spots s ↦ (spots s).map τ := by
    rw [hm₁, hm₂, Option.map_some, Option.some.injEq]; funext s
    by_cases hs : ∃ c : Fin n, c.val < j.val + 1 ∧ p c = s
    · obtain ⟨c, hc, rfl⟩ := hs
      have hτc : (τ c).val < j.val + 1 := Nat.lt_succ_iff.mpr (hτ_le c (Nat.lt_succ_iff.mp hc))
      rw [hsome₁ c hc, ← show (p ∘ τ) (τ c) = p c by simp [τ], hsome₂ (τ c) hτc, Option.map_some]
    · push Not at hs
      rw [hnone₁ s hs, hnone₂ s fun c hc ↦
        hs (τ c) (Nat.lt_succ_iff.mpr (hτ_le c (Nat.lt_succ_iff.mp hc))), Option.map_none]
  have hfix : ∀ c : Fin n, j.val + 1 ≤ c.val → τ c = c := fun c hc ↦
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_gt (lt_of_le_of_lt hij hc)) (Fin.ne_of_gt hc)
  have hfull := mvpParkPrefix_suffix_map τ j.isLt hinit hfix
    (fun c hc ↦ by simp [Function.comp_apply, hfix c hc]) n le_rfl j.isLt
  rcases hm : mvpOutcome? p with _ | π
  · exact mvpOutcome?_eq_none_iff.mpr fun h ↦
      mvpOutcome?_eq_none_iff.mp hm ((isParkingFunction_comp_equiv p τ).mp h)
  · rw [Option.map_some, mvpOutcome?_eq_some_iff_mvpParkProcess, mvpParkProcess_def, hfull,
      ← mvpParkProcess_def, mvpOutcome?_eq_some_iff_mvpParkProcess.mp hm, Option.map_some]; rfl

/-- Guarded total-outcome form of `Combinatorics.mvpOutcome?_comp_swap_of_injective_le`. -/
theorem mvpOutcome_comp_swap_of_injective_le {n : ℕ} {p : Fin n → Fin n}
    (hp : IsParkingFunction p) {i j : Fin n} (hij : i ≤ j)
    (hinj : ∀ a ≤ j, ∀ b ≤ j, p a = p b → a = b) :
    mvpOutcome (p ∘ Equiv.swap i j) ((isParkingFunction_comp_equiv p _).mpr hp) =
      Equiv.swap i j * mvpOutcome p hp := by
  have h := mvpOutcome?_comp_swap_of_injective_le hij hinj
  rw [mvpOutcome?_of_isParkingFunction ((isParkingFunction_comp_equiv p _).mpr hp),
    mvpOutcome?_of_isParkingFunction hp, Option.map_some, Option.some.injEq] at h
  exact h

private theorem injOn_lt_of_firstCollision {n : ℕ} {p : Fin n → Fin n} {j : Fin n}
    (hfirst : ∀ a b : Fin n, a < b → b < j → p a ≠ p b) :
    ∀ a b : Fin n, a.val < j.val → b.val < j.val → p a = p b → a = b := fun a b ha hb hab ↦ by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (hfirst a b hlt hb)
  · rfl
  · exact absurd hab.symm (hfirst b a hgt ha)

/-- **MVP first-collision bump invariance**: if `j` is the first car colliding with an earlier car
`i < j` (`p i = p j`), and `s'` is the minimum spot `> p j` outside `{p k | k ≤ j}`, then
updating `p i` to `s'` preserves `mvpOutcome?`. -/
theorem mvpOutcome?_update_firstCollision {n : ℕ} {p : Fin n → Fin n} {i j s' : Fin n}
    (hij : i < j) (hpij : p i = p j) (hfirst : ∀ a b : Fin n, a < b → b < j → p a ≠ p b)
    (hs'_gt : p j < s') (hs'_free : ∀ k ≤ j, p k ≠ s')
    (hs'_min : ∀ t : Fin n, p j < t → t < s' → ∃ k ≤ j, p k = t) :
    mvpOutcome? (Function.update p i s') = mvpOutcome? p := by
  have hinj_lt := injOn_lt_of_firstCollision hfirst
  obtain ⟨spots₀, _, hm₀, hsome₀, hnone₀⟩ :=
    parkPrefix_of_injOn_lt (p := p) j.val (le_of_lt j.isLt) hinj_lt
  have hff : firstFreeSpotFrom (Function.update spots₀ (p j) (some j)) (p j) = some s' := by
    refine firstFreeSpotFrom_eq_some_iff.mpr ⟨le_of_lt hs'_gt, ?_, fun t hle hlt ↦ ?_⟩
    · rw [Function.update_of_ne (ne_of_gt hs'_gt)]
      exact hnone₀ s' fun c hc ↦ hs'_free c (le_of_lt hc)
    · rcases eq_or_lt_of_le hle with rfl | hgt
      · simp
      · rw [Function.update_of_ne (ne_of_gt hgt)]
        obtain ⟨k, hkj, rfl⟩ := hs'_min t hgt hlt
        have hkj_lt : k < j := lt_of_le_of_ne hkj fun hk ↦ ne_of_gt hgt (congrArg p hk)
        simp [hsome₀ k hkj_lt]
  let p' := Function.update p i s'
  have hinj' : ∀ a b : Fin n, a.val < j.val + 1 → b.val < j.val + 1 → p' a = p' b → a = b := by
    intro a b ha hb hab
    have hal : a ≤ j := Nat.lt_succ_iff.mp ha; have hbl : b ≤ j := Nat.lt_succ_iff.mp hb
    dsimp only [p'] at hab
    by_cases hai : a = i <;> by_cases hbi : b = i <;> update_simp at hab
    · exact hai.trans hbi.symm
    · exact absurd hab.symm (hs'_free b hbl)
    · exact absurd hab (hs'_free a hal)
    · rcases eq_or_lt_of_le hal with rfl | ha_lt <;> rcases eq_or_lt_of_le hbl with rfl | hb_lt
      · rfl
      · exact absurd (hinj_lt i b hij hb_lt (hpij.trans hab)) (Ne.symm hbi)
      · exact absurd (hinj_lt a i ha_lt hij (hab.trans hpij.symm)) hai
      · exact hinj_lt a b ha_lt hb_lt hab
  obtain ⟨spots', _, hm', hsome', hnone'⟩ := parkPrefix_of_injOn_lt (p :=
    p') (j.val + 1) j.isLt hinj'
  have hprefix_eq : mvpParkPrefix p' (j.val + 1) j.isLt = mvpParkPrefix p (j.val + 1) j.isLt := by
    rw [hm', mvpParkPrefix_succ, hm₀, Option.bind_some, mvpParkStep_def,
      show (⟨j.val, j.isLt⟩ : Fin n) = j from rfl, show spots₀ (p j) =
        some i from hpij ▸ hsome₀ i hij]
    dsimp only; rw [hff, Option.map_some, Option.some.injEq]; funext s
    by_cases hss : s = s'
    · subst hss; rw [Function.update_self]
      have hi' := hsome' i (Nat.lt_succ_of_lt hij)
      dsimp only [p'] at hi'; rw [Function.update_self] at hi'; exact hi'
    · rw [Function.update_of_ne hss]; by_cases hspj : s = p j
      · subst hspj; rw [Function.update_self]
        have hj' := hsome' j (Nat.lt_succ_self j.val)
        dsimp only [p'] at hj'; rw [Function.update_of_ne (ne_of_gt hij)] at hj'; exact hj'
      · rw [Function.update_of_ne hspj]
        by_cases hex : ∃ c : Fin n, c < j ∧ c ≠ i ∧ p c = s
        · obtain ⟨c, hcj, hci, rfl⟩ := hex
          rw [hsome₀ c hcj]
          have hc' := hsome' c (Nat.lt_succ_of_lt hcj)
          dsimp only [p'] at hc'; rw [Function.update_of_ne hci] at hc'; exact hc'
        · push Not at hex
          rw [hnone' s, hnone₀ s]
          · intro c hcj; by_cases hci : c = i
            · subst hci; exact hpij ▸ Ne.symm hspj
            · exact hex c hcj hci
          · intro c hcj; dsimp only [p']
            rcases Nat.lt_succ_iff_lt_or_eq.mp hcj with hclt | hceq
            · by_cases hci : c = i
              · subst hci; rw [Function.update_self]; exact Ne.symm hss
              · rw [Function.update_of_ne hci]; exact hex c hclt hci
            · rw [show c = j from Fin.ext hceq, Function.update_of_ne (ne_of_gt hij)]
              exact Ne.symm hspj
  have hproc : mvpParkProcess p' = mvpParkProcess p := by
    simpa [mvpParkProcess_def] using mvpParkPrefix_suffix_map (Equiv.refl _) j.isLt
      (by simpa using hprefix_eq) (fun _ _ ↦ rfl)
      (fun c hc ↦ by
        dsimp only [p']
        exact Function.update_of_ne
          (fun h ↦ by subst h; exact not_lt_of_ge hc (Nat.lt_succ_of_lt hij)) _ _)
      n le_rfl j.isLt
  rw [mvpOutcome?_def, mvpOutcome?_def, hproc]

/-- **Classical first-collision bump invariance**: under the same first-collision hypotheses
(`i < j`, `p i = p j`), updating `p j` to `s'` preserves `classicalOutcomePerm?`. -/
theorem classicalOutcomePerm?_update_firstCollision {n : ℕ} {p : Fin n → Fin n} {i j s' : Fin n}
    (hij : i < j) (hpij : p i = p j) (hfirst : ∀ a b : Fin n, a < b → b < j → p a ≠ p b)
    (hs'_gt : p j < s') (hs'_free : ∀ k ≤ j, p k ≠ s')
    (hs'_min : ∀ t : Fin n, p j < t → t < s' → ∃ k ≤ j, p k = t) :
    classicalOutcomePerm? (Function.update p j s') = classicalOutcomePerm? p := by
  have hinj_lt := injOn_lt_of_firstCollision hfirst
  obtain ⟨spots₀, hcl₀, _, hsome₀, hnone₀⟩ :=
    parkPrefix_of_injOn_lt (p := p) j.val (le_of_lt j.isLt) hinj_lt
  have hff : firstFreeSpotFrom spots₀ (p j) = some s' := by
    refine firstFreeSpotFrom_eq_some_iff.mpr ⟨le_of_lt hs'_gt,
      hnone₀ s' (fun c hc ↦ hs'_free c (le_of_lt hc)), fun t hle hlt ↦ ?_⟩
    rcases eq_or_lt_of_le hle with rfl | hgt
    · simp [← hpij, hsome₀ i hij]
    · obtain ⟨k, hkj, rfl⟩ := hs'_min t hgt hlt
      have hkj_lt : k < j := lt_of_le_of_ne hkj fun hk ↦ ne_of_gt hgt (congrArg p hk)
      simp [hsome₀ k hkj_lt]
  let p' := Function.update p j s'
  have hinj' : ∀ a b : Fin n, a.val < j.val + 1 → b.val < j.val + 1 → p' a = p' b → a = b := by
    intro a b ha hb hab
    dsimp only [p'] at hab
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha_lt | ha_eq <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb_lt | hb_eq
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt ha_lt)),
        Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hb_lt))] at hab
      exact hinj_lt a b ha_lt hb_lt hab
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt ha_lt)),
        show b = j from Fin.ext hb_eq, Function.update_self] at hab
      exact absurd hab (hs'_free a (le_of_lt ha_lt))
    · rw [show a = j from Fin.ext ha_eq, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hb_lt))] at hab
      exact absurd hab.symm (hs'_free b (le_of_lt hb_lt))
    · exact Fin.ext (ha_eq.trans hb_eq.symm)
  obtain ⟨spots', hcl', _, hsome', hnone'⟩ := parkPrefix_of_injOn_lt (p :=
    p') (j.val + 1) j.isLt hinj'
  have hprefix_eq : classicalParkPrefix p' (j.val + 1) j.isLt =
    classicalParkPrefix p (j.val + 1) j.isLt := by
    rw [hcl', classicalParkPrefix_succ, hcl₀, Option.bind_some, classicalParkStep_def,
      show (⟨j.val, j.isLt⟩ : Fin n) =
        j from rfl, hff, Option.map_some, Option.some.injEq]; funext s
    by_cases hss : s = s'
    · subst hss; rw [Function.update_self]
      have hj' := hsome' j (Nat.lt_succ_self j.val)
      dsimp only [p'] at hj'; rw [Function.update_self] at hj'; exact hj'
    · rw [Function.update_of_ne hss]
      by_cases hex : ∃ c : Fin n, c < j ∧ p c = s
      · obtain ⟨c, hcj, rfl⟩ := hex
        rw [hsome₀ c hcj]
        have hc' := hsome' c (Nat.lt_succ_of_lt hcj)
        dsimp only [p'] at hc'; rw [Function.update_of_ne (ne_of_lt hcj)] at hc'; exact hc'
      · push Not at hex; rw [hnone' s, hnone₀ s hex]; intro c hc
        dsimp only [p']
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hclt | hceq
        · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hclt))]
          exact hex c hclt
        · rw [show c = j from Fin.ext hceq, Function.update_self]
          exact Ne.symm hss
  rw [classicalOutcomePerm?_def, classicalOutcomePerm?_def,
    show classicalParkProcess p' = classicalParkProcess p from
      classicalParkPrefix_suffix_congr j.isLt hprefix_eq
        (fun c hc ↦ by
          dsimp only [p']
          exact Function.update_of_ne (fun h ↦ by subst h; omega) _ _)
        n le_rfl j.isLt]

/-! ### Decreasing and split permutations, `MvpLargestFibreConjecture`, and `n = 3` witnesses -/

/-- The decreasing (order-reversing) permutation on `Fin n`, mapping `i ↦ n - 1 - i`. -/
def decPerm (n : ℕ) : Equiv.Perm (Fin n) := Fin.revPerm

theorem decPerm_def (n : ℕ) : decPerm n = Fin.revPerm := by rfl

@[simp, grind =]
theorem decPerm_apply {n : ℕ} (i : Fin n) : (decPerm n i).val = n - 1 - i.val := by
  rw [decPerm_def, Fin.revPerm_apply, Fin.val_rev]; omega

@[simp]
theorem decPerm_symm (n : ℕ) : (decPerm n).symm = decPerm n := by
  rw [decPerm_def]; exact Fin.revPerm_symm

/-- The split permutation `split^{m, n}` on `Fin (m + n)` placing `n, …, m + n - 1` first in
increasing order followed by `n - 1, …, 0` in decreasing order. -/
def splitRightPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) where
  toFun i :=
    if h : i.val < m then ⟨n + i.val, by omega⟩ else ⟨m + n - 1 - i.val, by have := i.isLt; omega⟩
  invFun v :=
    if h : v.val < n then ⟨m + n - 1 - v.val, by omega⟩ else ⟨v.val - n, by have := v.isLt; omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases hi : i.val < m
    · have hnot : ¬ n + i.val < n := by omega
      simp [hi, hnot]
    · have hlt : m + n - 1 - i.val < n := by have := i.isLt; omega
      simp [hi, hlt]; have := i.isLt; omega
  right_inv v := by
    ext; dsimp only
    by_cases hv : v.val < n
    · have hnot : ¬ m + n - 1 - v.val < m := by omega
      simp [hv, hnot]; omega
    · have hlt : v.val - n < m := by have := v.isLt; omega
      simp [hv, hlt]; have := v.isLt; omega

theorem splitRightPerm_apply_of_lt {m n : ℕ} {i : Fin (m + n)} (hi : i.val < m) :
    (splitRightPerm m n i).val = n + i.val := by simp [splitRightPerm, hi]

theorem splitRightPerm_apply_of_ge {m n : ℕ} {i : Fin (m + n)} (hi : m ≤ i.val) :
    (splitRightPerm m n i).val = m + n - 1 - i.val := by simp [splitRightPerm, not_lt_of_ge hi]

/-- The split permutation `split^{2, n - 2}` directly on `Fin n` (`n ≥ 2`). -/
def splitRightTwoPerm (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < 2 then ⟨n - 2 + i.val, by omega⟩ else ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  invFun v :=
    if h : v.val < n - 2 then ⟨n - 1 - v.val, by omega⟩
    else ⟨v.val - (n - 2), by have := v.isLt; omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases hi : i.val < 2
    · have hnot : ¬ n - 2 + i.val < n - 2 := by omega
      simp [hi, hnot]
    · have hlt : n - 1 - i.val < n - 2 := by have := i.isLt; omega
      simp [hi, hlt]; have := i.isLt; omega
  right_inv v := by
    ext; dsimp only
    by_cases hv : v.val < n - 2
    · have hnot : ¬ n - 1 - v.val < 2 := by omega
      simp [hv, hnot]; omega
    · have hlt : v.val - (n - 2) < 2 := by have := v.isLt; omega
      simp [hv, hlt]; have := v.isLt; omega

theorem splitRightTwoPerm_eq_permCongr (n : ℕ) (hn : 2 ≤ n) :
    splitRightTwoPerm n hn =
      (finCongr (by omega : 2 + (n - 2) = n)).permCongr (splitRightPerm 2 (n - 2)) := by
  ext i
  simp only [splitRightTwoPerm, splitRightPerm, Equiv.permCongr_apply, finCongr_apply,
    finCongr_symm, Equiv.coe_fn_mk, Fin.val_cast]
  by_cases hi : i.val < 2
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    omega

/-- Conjecture (Harris, Kamau, Martínez Mori, and Tian, *Enumer. Comb. Appl.* 3(2),
Paper No. S2R11, 2023): for every `n ≥ 6`, `splitRightTwoPerm n` attains the maximum MVP outcome
fibre cardinality over `Equiv.Perm (Fin n)`. -/
def MvpLargestFibreConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (hn : 6 ≤ n) (π : Equiv.Perm (Fin n)),
    (mvpFibre π).card ≤ (mvpFibre (splitRightTwoPerm n (by omega))).card

theorem mvpLargestFibreConjecture_def :
    MvpLargestFibreConjecture =
      ∀ ⦃n : ℕ⦄ (hn : 6 ≤ n) (π : Equiv.Perm (Fin n)),
        (mvpFibre π).card ≤ (mvpFibre (splitRightTwoPerm n (by omega))).card := by rfl

@[simp, grind =]
theorem mvpLargestFibreConjecture_iff :
    MvpLargestFibreConjecture ↔
      ∀ ⦃n : ℕ⦄ (hn : 6 ≤ n) (π : Equiv.Perm (Fin n)),
        (mvpFibre π).card ≤ (mvpFibre (splitRightTwoPerm n (by omega))).card := by rfl

/-- Conditional specialization of `Combinatorics.MvpLargestFibreConjecture`. -/
theorem card_mvpFibre_le_of_mvpLargestFibreConjecture (h : MvpLargestFibreConjecture) {n : ℕ}
    (hn : 6 ≤ n) (π : Equiv.Perm (Fin n)) :
    (mvpFibre π).card ≤ (mvpFibre (splitRightTwoPerm n (by omega))).card := h hn π

private theorem card_mvpFibre_three_eq (π : Equiv.Perm (Fin 3)) :
    (mvpFibre π).card =
      (Finset.univ.filter fun q : Fin 3 × Fin 3 × Fin 3 ↦
        mvpParkProcess ![q.1, q.2.1, q.2.2] = some fun s ↦ some (π s)).card := by
  refine Finset.card_bij (fun p _ ↦ (p 0, p 1, p 2))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have heta : ![p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
      rw [heta]; exact mvpOutcome?_eq_some_iff_mvpParkProcess.mp (mem_mvpFibre.mp hp)⟩)
    (fun p₁ _ p₂ _ h ↦ funext fun i ↦ by
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg (Prod.fst ∘ Prod.snd) h
      · exact congrArg (Prod.snd ∘ Prod.snd) h)
    fun ⟨a, b, c⟩ hq ↦ ⟨![a, b, c], mem_mvpFibre.mpr
      (mvpOutcome?_eq_some_iff_mvpParkProcess.mpr (Finset.mem_filter.mp hq).2), rfl⟩

/-- On `Fin 3`, the split permutation `splitRightTwoPerm 3` has MVP outcome fibre of size `3`. -/
theorem card_mvpFibre_splitRightTwoPerm_three :
    (mvpFibre (splitRightTwoPerm 3 (by decide))).card = 3 := by
  rw [card_mvpFibre_three_eq]; decide

/-- On `Fin 3`, the decreasing permutation `decPerm 3` has MVP outcome fibre of size `4`. -/
theorem card_mvpFibre_decPerm_three : (mvpFibre (decPerm 3)).card = 4 := by
  rw [card_mvpFibre_three_eq]; decide

/-- Unconditional sharpness witness for the threshold in `Combinatorics.MvpLargestFibreConjecture`:
at `n = 3`, `splitRightTwoPerm 3` has strictly smaller MVP fibre cardinality than `decPerm 3`. -/
theorem card_mvpFibre_splitRightTwoPerm_lt_decPerm_three :
    (mvpFibre (splitRightTwoPerm 3 (by decide))).card < (mvpFibre (decPerm 3)).card := by
  rw [card_mvpFibre_splitRightTwoPerm_three, card_mvpFibre_decPerm_three]; decide

/-- Concrete `Fin 3` witness where MVP parking and classical parking produce distinct outcome
permutations on `![0, 0, 0]`. -/
theorem mvpOutcome?_ne_classicalOutcomePerm?_fin3 :
    mvpOutcome? (![0, 0, 0] : Fin 3 → Fin 3) ≠
      classicalOutcomePerm? (![0, 0, 0] : Fin 3 → Fin 3) := by
  intro h
  have hp : IsParkingFunction (![0, 0, 0] : Fin 3 → Fin 3) :=
    (isParkingFunction_iff_exists_perm_le _).mpr ⟨1, fun s ↦ by fin_cases s <;> decide⟩
  have hm := mvpOutcome?_eq_some_iff_mvpParkProcess.mp (mvpOutcome?_of_isParkingFunction hp)
  have hc := classicalOutcomePerm?_eq_some_iff_classicalParkProcess.mp
    (h ▸ mvpOutcome?_of_isParkingFunction hp)
  have heq : mvpParkProcess (![0, 0, 0] : Fin 3 → Fin 3) =
      classicalParkProcess (![0, 0, 0] : Fin 3 → Fin 3) := hm.trans hc.symm
  revert heq; decide

end Combinatorics
