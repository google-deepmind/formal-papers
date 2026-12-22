/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.BalancedPath

/-!
# The Chung–Feller Theorem via Callan's and Chen's Bijections

First positive excursion decomposition on `List DyckStep`, Callan's (1995) single-step and Chen's
(2008) two-step path-swapping flaw-shift bijections, the Chung–Feller equi-distribution theorem
for balanced lattice paths by flaw count (`Fintype.card (FlawSlice n k) = catalan n` for
`k ≤ n`), equivalence with subdiagonal Dyck paths (`(2 * n).choose n / (n + 1)`), and witnesses.

## Main declarations

- `Combinatorics.splitFirstAboveAux`, `Combinatorics.splitFirstReturnAux`,
  `Combinatorics.firstPosExcursion`, `Combinatorics.firstPosExcursion_spec`,
  `Combinatorics.firstPosExcursion_append`, `Combinatorics.firstPosExcursion_isNegDyckList`,
  `Combinatorics.firstPosExcursion_isDyckList`, `Combinatorics.firstPosExcursion_dyckHeight_thd`,
  `Combinatorics.posUpCount_of_firstPosExcursion`,
  `Combinatorics.negDownCount_of_firstPosExcursion`, `Combinatorics.firstPosExcursion_unique`.
- `Combinatorics.callanDownList`, `Combinatorics.callanUpList`,
  `Combinatorics.callanUpList_of_decomp`, `Combinatorics.count_U_callanDownList`,
  `Combinatorics.count_D_callanDownList`, `Combinatorics.count_U_callanUpList`,
  `Combinatorics.count_D_callanUpList`, `Combinatorics.posUpCount_callanDownList`,
  `Combinatorics.posUpCount_callanUpList`, `Combinatorics.callanDownList_callanUpList`,
  `Combinatorics.callanUpList_callanDownList`, `Combinatorics.callanBalancedEquiv`,
  `Combinatorics.callanEquiv`.
- `Combinatorics.MountainStepSlice`, `Combinatorics.MountainFlawSlice`,
  `Combinatorics.chenUpList`, `Combinatorics.chenDownList`,
  `Combinatorics.chenDownList_of_decomp`, `Combinatorics.count_U_chenUpList`,
  `Combinatorics.count_D_chenUpList`, `Combinatorics.count_U_chenDownList`,
  `Combinatorics.count_D_chenDownList`, `Combinatorics.negDownCount_chenUpList`,
  `Combinatorics.negDownCount_chenDownList`, `Combinatorics.posUpCount_chenUpList`,
  `Combinatorics.posUpCount_chenDownList`, `Combinatorics.chenDownList_chenUpList`,
  `Combinatorics.chenUpList_chenDownList`, `Combinatorics.chenMountainStepEquiv`,
  `Combinatorics.chenMountainEquiv`, `Combinatorics.mountainStepSliceEquivFlawSlice`,
  `Combinatorics.chenEquiv`.
- `Combinatorics.card_staircaseDyck`, `Combinatorics.card_staircaseDyck_eq_choose_div`,
  `Combinatorics.card_flawSlice_zero`, `Combinatorics.card_flawSlice`,
  `Combinatorics.card_flawSlice_eq_choose_div`, `Combinatorics.card_mountainStepSlice`,
  `Combinatorics.card_mountainFlawSlice`, `Combinatorics.isEmpty_flawSlice_of_lt`,
  `Combinatorics.exists_callanEquiv_ne_chenEquiv`, `Combinatorics.card_flawSlice_three_one`,
  `Combinatorics.card_mountainStepSlice_three_two`, `Combinatorics.isEmpty_flawSlice_three_four`.

## References

* Muhammad Adam Dombrowski, *Mirror Variations on Catalan Multijections*, arXiv:2608.00431
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open DyckStep (U D)

namespace Combinatorics

/-! ### First Positive Excursion Decomposition on `List DyckStep` -/

/-- Splits a step list starting at height `h : ℤ` right before the first `U`-step
starting at height `≥ 0`, returning `(prefix, suffixAfterU)`. -/
def splitFirstAboveAux (h : ℤ) : List DyckStep → List DyckStep × List DyckStep
  | [] => ([], [])
  | U :: t =>
    if 0 ≤ h then ([], t)
    else let p := splitFirstAboveAux (h + 1) t; (U :: p.1, p.2)
  | D :: t => let p := splitFirstAboveAux (h - 1) t; (D :: p.1, p.2)

/-- `splitFirstAboveAux` on the empty list returns `([], [])`. -/
@[simp, grind =] theorem splitFirstAboveAux_nil (h : ℤ) :
    splitFirstAboveAux h [] = ([], []) := rfl

/-- Recurrence for `splitFirstAboveAux` on `U :: t`. -/
@[simp, grind =] theorem splitFirstAboveAux_cons_U (h : ℤ) (t : List DyckStep) :
    splitFirstAboveAux h (U :: t) =
      if 0 ≤ h then ([], t)
      else let p := splitFirstAboveAux (h + 1) t; (U :: p.1, p.2) := rfl

/-- Recurrence for `splitFirstAboveAux` on `D :: t`. -/
@[simp, grind =] theorem splitFirstAboveAux_cons_D (h : ℤ) (t : List DyckStep) :
    splitFirstAboveAux h (D :: t) =
      let p := splitFirstAboveAux (h - 1) t; (D :: p.1, p.2) := rfl

/-- Splits a step list starting at height `h : ℤ` right before the first `D`-step
starting at height `≤ 0`, returning `(prefix, suffixAfterD)`. -/
def splitFirstReturnAux (h : ℤ) : List DyckStep → List DyckStep × List DyckStep
  | [] => ([], [])
  | U :: t => let p := splitFirstReturnAux (h + 1) t; (U :: p.1, p.2)
  | D :: t =>
    if h ≤ 0 then ([], t)
    else let p := splitFirstReturnAux (h - 1) t; (D :: p.1, p.2)

/-- `splitFirstReturnAux` on the empty list returns `([], [])`. -/
@[simp, grind =] theorem splitFirstReturnAux_nil (h : ℤ) :
    splitFirstReturnAux h [] = ([], []) := rfl

/-- Recurrence for `splitFirstReturnAux` on `U :: t`. -/
@[simp, grind =] theorem splitFirstReturnAux_cons_U (h : ℤ) (t : List DyckStep) :
    splitFirstReturnAux h (U :: t) =
      let p := splitFirstReturnAux (h + 1) t; (U :: p.1, p.2) := rfl

/-- Recurrence for `splitFirstReturnAux` on `D :: t`. -/
@[simp, grind =] theorem splitFirstReturnAux_cons_D (h : ℤ) (t : List DyckStep) :
    splitFirstReturnAux h (D :: t) =
      if h ≤ 0 then ([], t)
      else let p := splitFirstReturnAux (h - 1) t; (D :: p.1, p.2) := rfl

/-- First positive excursion decomposition `(B, A, C)` of a step list `l`. When
`dyckHeight l = 0` and `0 < posUpCount 0 l`, `l = B ++ [U] ++ A ++ [D] ++ C` with
`IsNegDyckList B`, `IsDyckList A`, and `dyckHeight C = 0`. -/
def firstPosExcursion (l : List DyckStep) :
    List DyckStep × List DyckStep × List DyckStep :=
  let p := splitFirstAboveAux 0 l
  let q := splitFirstReturnAux 0 p.2
  (p.1, q.1, q.2)

/-- Definitional characterization of `firstPosExcursion`. -/
theorem firstPosExcursion_def (l : List DyckStep) :
    firstPosExcursion l =
      let p := splitFirstAboveAux 0 l
      let q := splitFirstReturnAux 0 p.2
      (p.1, q.1, q.2) := rfl

private theorem splitFirstAboveAux_spec {h : ℤ} {l : List DyckStep} (hh : h ≤ 0)
    (hpos : 0 < posUpCount h l) :
    (splitFirstAboveAux h l).1 ++ [U] ++ (splitFirstAboveAux h l).2 = l ∧
      h + dyckHeight (splitFirstAboveAux h l).1 = 0 ∧
      ∀ i : ℕ, h + dyckHeight ((splitFirstAboveAux h l).1.take i) ≤ 0 := by
  induction l generalizing h with
  | nil => simp at hpos
  | cons s t ih =>
    cases s with
    | U =>
      by_cases h0 : 0 ≤ h
      · simp only [splitFirstAboveAux_cons_U, h0, ↓reduceIte, List.nil_append,
          List.singleton_append, dyckHeight_nil, List.take_nil, add_zero]
        exact ⟨trivial, by omega, fun _ ↦ hh⟩
      · have hpos' : 0 < posUpCount (h + 1) t := by
          simp only [posUpCount_cons_U, h0, ↓reduceIte, zero_add] at hpos; exact hpos
        obtain ⟨hcat, hdy, hpre⟩ := ih (by omega) hpos'
        simp only [splitFirstAboveAux_cons_U, h0, ↓reduceIte, List.cons_append,
          dyckHeight_cons_U]
        refine ⟨congrArg (U :: ·) hcat, by omega, fun i ↦ ?_⟩
        cases i with
        | zero => simp [hh]
        | succ i => simp only [List.take_succ_cons, dyckHeight_cons_U]; have := hpre i; omega
    | D =>
      have hpos' : 0 < posUpCount (h - 1) t := by rwa [posUpCount_cons_D] at hpos
      obtain ⟨hcat, hdy, hpre⟩ := ih (by omega) hpos'
      simp only [splitFirstAboveAux_cons_D, List.cons_append, dyckHeight_cons_D]
      refine ⟨congrArg (D :: ·) hcat, by omega, fun i ↦ ?_⟩
      cases i with
      | zero => simp [hh]
      | succ i => simp only [List.take_succ_cons, dyckHeight_cons_D]; have := hpre i; omega

private theorem splitFirstReturnAux_spec {h : ℤ} {l : List DyckStep} (hh : 0 ≤ h)
    (hret : h + dyckHeight l = -1) :
    (splitFirstReturnAux h l).1 ++ [D] ++ (splitFirstReturnAux h l).2 = l ∧
      h + dyckHeight (splitFirstReturnAux h l).1 = 0 ∧
      (∀ i : ℕ, 0 ≤ h + dyckHeight ((splitFirstReturnAux h l).1.take i)) ∧
      dyckHeight (splitFirstReturnAux h l).2 = 0 := by
  induction l generalizing h with
  | nil => simp only [dyckHeight_nil, add_zero] at hret; omega
  | cons s t ih =>
    cases s with
    | U =>
      have hret' : h + 1 + dyckHeight t = -1 := by rw [dyckHeight_cons_U] at hret; omega
      obtain ⟨hcat, hdy, hpre, hc⟩ := ih (by omega) hret'
      simp only [splitFirstReturnAux_cons_U, List.cons_append, dyckHeight_cons_U]
      refine ⟨congrArg (U :: ·) hcat, by omega, fun i ↦ ?_, hc⟩
      cases i with
      | zero => simp [hh]
      | succ i => simp only [List.take_succ_cons, dyckHeight_cons_U]; have := hpre i; omega
    | D =>
      by_cases h0 : h ≤ 0
      · have hdy_t : dyckHeight t = 0 := by rw [dyckHeight_cons_D] at hret; omega
        simp only [splitFirstReturnAux_cons_D, h0, ↓reduceIte, List.nil_append,
          List.singleton_append, dyckHeight_nil, List.take_nil, add_zero]
        exact ⟨trivial, by omega, fun _ ↦ hh, hdy_t⟩
      · have hret' : h - 1 + dyckHeight t = -1 := by rw [dyckHeight_cons_D] at hret; omega
        obtain ⟨hcat, hdy, hpre, hc⟩ := ih (by omega) hret'
        simp only [splitFirstReturnAux_cons_D, h0, ↓reduceIte, List.cons_append,
          dyckHeight_cons_D]
        refine ⟨congrArg (D :: ·) hcat, by omega, fun i ↦ ?_, hc⟩
        cases i with
        | zero => simp [hh]
        | succ i => simp only [List.take_succ_cons, dyckHeight_cons_D]; have := hpre i; omega

private theorem splitFirstAboveAux_unique {h : ℤ} (hh : h ≤ 0) {B : List DyckStep}
    (hBdy : h + dyckHeight B = 0) (hBpre : ∀ i : ℕ, h + dyckHeight (B.take i) ≤ 0)
    (r : List DyckStep) : splitFirstAboveAux h (B ++ [U] ++ r) = (B, r) := by
  induction B generalizing h with
  | nil =>
    have h0 : h = 0 := by simp only [dyckHeight_nil, add_zero] at hBdy; exact hBdy
    subst h0; simp
  | cons s B' ih =>
    cases s with
    | U =>
      have h1 := hBpre 1
      simp only [List.take_succ_cons, List.take_zero, dyckHeight_cons_U, dyckHeight_nil,
        zero_add] at h1
      have h0 : ¬ 0 ≤ h := by omega
      have hBdy' : h + 1 + dyckHeight B' = 0 := by rw [dyckHeight_cons_U] at hBdy; omega
      have hBpre' : ∀ i : ℕ, h + 1 + dyckHeight (B'.take i) ≤ 0 := fun i ↦ by
        have hi := hBpre (i + 1)
        simp only [List.take_succ_cons, dyckHeight_cons_U] at hi; omega
      simp only [List.cons_append, splitFirstAboveAux_cons_U, h0, ↓reduceIte,
        ih (by omega) hBdy' hBpre']
    | D =>
      have hBdy' : h - 1 + dyckHeight B' = 0 := by rw [dyckHeight_cons_D] at hBdy; omega
      have hBpre' : ∀ i : ℕ, h - 1 + dyckHeight (B'.take i) ≤ 0 := fun i ↦ by
        have hi := hBpre (i + 1)
        simp only [List.take_succ_cons, dyckHeight_cons_D] at hi; omega
      simp only [List.cons_append, splitFirstAboveAux_cons_D, ih (by omega) hBdy' hBpre']

private theorem splitFirstReturnAux_unique {h : ℤ} (hh : 0 ≤ h) {A : List DyckStep}
    (hAdy : h + dyckHeight A = 0) (hApre : ∀ i : ℕ, 0 ≤ h + dyckHeight (A.take i))
    (C : List DyckStep) : splitFirstReturnAux h (A ++ [D] ++ C) = (A, C) := by
  induction A generalizing h with
  | nil =>
    have h0 : h = 0 := by simp only [dyckHeight_nil, add_zero] at hAdy; exact hAdy
    subst h0; simp
  | cons s A' ih =>
    cases s with
    | U =>
      have hAdy' : h + 1 + dyckHeight A' = 0 := by rw [dyckHeight_cons_U] at hAdy; omega
      have hApre' : ∀ i : ℕ, 0 ≤ h + 1 + dyckHeight (A'.take i) := fun i ↦ by
        have hi := hApre (i + 1)
        simp only [List.take_succ_cons, dyckHeight_cons_U] at hi; omega
      simp only [List.cons_append, splitFirstReturnAux_cons_U, ih (by omega) hAdy' hApre']
    | D =>
      have h1 := hApre 1
      simp only [List.take_succ_cons, List.take_zero, dyckHeight_cons_D, dyckHeight_nil,
        zero_sub] at h1
      have h0 : ¬ h ≤ 0 := by omega
      have hAdy' : h - 1 + dyckHeight A' = 0 := by rw [dyckHeight_cons_D] at hAdy; omega
      have hApre' : ∀ i : ℕ, 0 ≤ h - 1 + dyckHeight (A'.take i) := fun i ↦ by
        have hi := hApre (i + 1)
        simp only [List.take_succ_cons, dyckHeight_cons_D] at hi; omega
      simp only [List.cons_append, splitFirstReturnAux_cons_D, h0, ↓reduceIte,
        ih (by omega) hAdy' hApre']

private theorem posUpCount_buadc {B A C : List DyckStep} (hB : IsNegDyckList B)
    (hA : IsDyckList A) :
    posUpCount 0 (B ++ [U] ++ A ++ [D] ++ C) = A.count U + posUpCount 0 C + 1 := by
  have hBdy := (isNegDyckList_def B).mp hB |>.1
  have hAdy := (isDyckList_def A).mp hA |>.1
  have hU1 : dyckHeight [U] = 1 := by simp [dyckHeight_cons_U]
  have hD1 : dyckHeight [D] = -1 := by simp [dyckHeight_cons_D]
  simp only [List.append_assoc, posUpCount_append, hBdy, hAdy, hU1, hD1, add_zero, zero_add]
  rw [posUpCount_eq_zero_of_isNegDyckList hB le_rfl,
    posUpCount_eq_count_U_of_isDyckList hA (by omega),
    show (1 : ℤ) + -1 = 0 by omega]
  simp only [posUpCount_cons_U, posUpCount_cons_D, posUpCount_nil]
  split_ifs <;> omega

private theorem negDownCount_buadc {B A C : List DyckStep} (hB : IsNegDyckList B)
    (hA : IsDyckList A) :
    negDownCount 0 (B ++ [U] ++ A ++ [D] ++ C) = B.count D + negDownCount 0 C := by
  have hBdy := (isNegDyckList_def B).mp hB |>.1
  have hAdy := (isDyckList_def A).mp hA |>.1
  have hU1 : dyckHeight [U] = 1 := by simp [dyckHeight_cons_U]
  have hD1 : dyckHeight [D] = -1 := by simp [dyckHeight_cons_D]
  simp only [List.append_assoc, negDownCount_append, hBdy, hAdy, hU1, hD1, add_zero, zero_add]
  rw [negDownCount_eq_count_D_of_isNegDyckList hB le_rfl,
    negDownCount_eq_zero_of_isDyckList hA (by omega),
    show (1 : ℤ) + -1 = 0 by omega]
  simp only [negDownCount_cons_U, negDownCount_cons_D, negDownCount_nil]
  split_ifs <;> omega

private theorem posUpCount_cdbuac {B A C : List DyckStep} (hB : IsNegDyckList B)
    (hA : IsDyckList A) (hC : dyckHeight C = 0) :
    posUpCount 0 (C ++ [D] ++ B ++ [U] ++ A) = A.count U + posUpCount 0 C := by
  have hBdy := (isNegDyckList_def B).mp hB |>.1
  have hU1 : dyckHeight [U] = 1 := by simp [dyckHeight_cons_U]
  have hD1 : dyckHeight [D] = -1 := by simp [dyckHeight_cons_D]
  simp only [List.append_assoc, posUpCount_append, hC, hBdy, hU1, hD1, add_zero, zero_add]
  rw [posUpCount_eq_zero_of_isNegDyckList hB (by omega),
    show (-1 : ℤ) + 1 = 0 by omega,
    posUpCount_eq_count_U_of_isDyckList hA le_rfl]
  simp only [posUpCount_cons_U, posUpCount_cons_D, posUpCount_nil]
  split_ifs <;> omega

private theorem negDownCount_adbuc {A B C : List DyckStep} (hA : IsDyckList A)
    (hB : IsNegDyckList B) :
    negDownCount 0 (A ++ [D] ++ B ++ [U] ++ C) = B.count D + negDownCount 0 C + 1 := by
  have hAdy := (isDyckList_def A).mp hA |>.1
  have hBdy := (isNegDyckList_def B).mp hB |>.1
  have hU1 : dyckHeight [U] = 1 := by simp [dyckHeight_cons_U]
  have hD1 : dyckHeight [D] = -1 := by simp [dyckHeight_cons_D]
  simp only [List.append_assoc, negDownCount_append, hAdy, hBdy, hU1, hD1, add_zero, zero_add]
  rw [negDownCount_eq_zero_of_isDyckList hA le_rfl,
    negDownCount_eq_count_D_of_isNegDyckList hB (by omega),
    show (-1 : ℤ) + 1 = 0 by omega]
  simp only [negDownCount_cons_U, negDownCount_cons_D, negDownCount_nil]
  split_ifs <;> omega

private theorem posUpCount_adbuc {A B C : List DyckStep} (hA : IsDyckList A)
    (hB : IsNegDyckList B) :
    posUpCount 0 (A ++ [D] ++ B ++ [U] ++ C) = A.count U + posUpCount 0 C := by
  have hAdy := (isDyckList_def A).mp hA |>.1
  have hBdy := (isNegDyckList_def B).mp hB |>.1
  have hU1 : dyckHeight [U] = 1 := by simp [dyckHeight_cons_U]
  have hD1 : dyckHeight [D] = -1 := by simp [dyckHeight_cons_D]
  simp only [List.append_assoc, posUpCount_append, hAdy, hBdy, hU1, hD1, add_zero, zero_add]
  rw [posUpCount_eq_count_U_of_isDyckList hA le_rfl,
    posUpCount_eq_zero_of_isNegDyckList hB (by omega),
    show (-1 : ℤ) + 1 = 0 by omega]
  simp only [posUpCount_cons_U, posUpCount_cons_D, posUpCount_nil]
  split_ifs <;> omega

/-- Specification of `firstPosExcursion` for any balanced step list `l` with
`0 < posUpCount 0 l`. -/
theorem firstPosExcursion_spec {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) :
    let p := firstPosExcursion l
    p.1 ++ [U] ++ p.2.1 ++ [D] ++ p.2.2 = l ∧
      IsNegDyckList p.1 ∧
      IsDyckList p.2.1 ∧
      dyckHeight p.2.2 = 0 ∧
      posUpCount 0 l = p.2.1.count U + posUpCount 0 p.2.2 + 1 ∧
      negDownCount 0 l = p.1.count D + negDownCount 0 p.2.2 := by
  dsimp only
  obtain ⟨hcat1, hBdy, hBpre⟩ := splitFirstAboveAux_spec (h := 0) le_rfl hpos
  have hB : IsNegDyckList (firstPosExcursion l).1 :=
    (isNegDyckList_def _).mpr ⟨by rw [firstPosExcursion_def]; dsimp only; omega,
      fun i ↦ by rw [firstPosExcursion_def]; dsimp only; have := hBpre i; omega⟩
  have hret : (0 : ℤ) + dyckHeight (splitFirstAboveAux 0 l).2 = -1 := by
    have hl' := congrArg dyckHeight hcat1
    simp only [dyckHeight_append, dyckHeight_cons_U, dyckHeight_nil, zero_add] at hl'
    omega
  obtain ⟨hcat2, hAdy, hApre, hC⟩ := splitFirstReturnAux_spec (h := 0) le_rfl hret
  have hA : IsDyckList (firstPosExcursion l).2.1 :=
    (isDyckList_def _).mpr ⟨by rw [firstPosExcursion_def]; dsimp only; omega,
      fun i ↦ by rw [firstPosExcursion_def]; dsimp only; have := hApre i; omega⟩
  have hcat : (firstPosExcursion l).1 ++ [U] ++ (firstPosExcursion l).2.1 ++ [D] ++
      (firstPosExcursion l).2.2 = l := by
    calc (firstPosExcursion l).1 ++ [U] ++ (firstPosExcursion l).2.1 ++ [D] ++
          (firstPosExcursion l).2.2
      _ = (splitFirstAboveAux 0 l).1 ++ [U] ++
          ((splitFirstReturnAux 0 (splitFirstAboveAux 0 l).2).1 ++ [D] ++
            (splitFirstReturnAux 0 (splitFirstAboveAux 0 l).2).2) := by
          simp only [firstPosExcursion_def, List.append_assoc]
      _ = (splitFirstAboveAux 0 l).1 ++ [U] ++ (splitFirstAboveAux 0 l).2 := by
          rw [hcat2]
      _ = l := hcat1
  have hpu := posUpCount_buadc (C := (firstPosExcursion l).2.2) hB hA
  have hnd := negDownCount_buadc (C := (firstPosExcursion l).2.2) hB hA
  rw [hcat] at hpu hnd
  exact ⟨hcat, hB, hA, hC, hpu, hnd⟩

/-- Reassembly identity for `firstPosExcursion`: `B ++ [U] ++ A ++ [D] ++ C = l`. -/
theorem firstPosExcursion_append {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) :
    (firstPosExcursion l).1 ++ [U] ++ (firstPosExcursion l).2.1 ++ [D] ++
      (firstPosExcursion l).2.2 = l :=
  (firstPosExcursion_spec hl hpos).1

/-- The prefix `B` of `firstPosExcursion l` is a negative Dyck list. -/
theorem firstPosExcursion_isNegDyckList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : IsNegDyckList (firstPosExcursion l).1 :=
  (firstPosExcursion_spec hl hpos).2.1

/-- The inner excursion `A` of `firstPosExcursion l` is a Dyck list. -/
theorem firstPosExcursion_isDyckList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : IsDyckList (firstPosExcursion l).2.1 :=
  (firstPosExcursion_spec hl hpos).2.2.1

/-- The suffix `C` of `firstPosExcursion l` has net height `0`. -/
theorem firstPosExcursion_dyckHeight_thd {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : dyckHeight (firstPosExcursion l).2.2 = 0 :=
  (firstPosExcursion_spec hl hpos).2.2.2.1

/-- Flaw count `posUpCount 0 l` expressed via `firstPosExcursion l`. -/
theorem posUpCount_of_firstPosExcursion {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) :
    posUpCount 0 l = (firstPosExcursion l).2.1.count U +
      posUpCount 0 (firstPosExcursion l).2.2 + 1 :=
  (firstPosExcursion_spec hl hpos).2.2.2.2.1

/-- Negative down-step count `negDownCount 0 l` expressed via `firstPosExcursion l`. -/
theorem negDownCount_of_firstPosExcursion {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) :
    negDownCount 0 l = (firstPosExcursion l).1.count D +
      negDownCount 0 (firstPosExcursion l).2.2 :=
  (firstPosExcursion_spec hl hpos).2.2.2.2.2

/-- Uniqueness of the first positive excursion decomposition: whenever `B` is a negative Dyck
list and `A` is a Dyck list, `firstPosExcursion (B ++ [U] ++ A ++ [D] ++ C) = (B, A, C)`. -/
theorem firstPosExcursion_unique {B A C : List DyckStep} (hB : IsNegDyckList B)
    (hA : IsDyckList A) :
    firstPosExcursion (B ++ [U] ++ A ++ [D] ++ C) = (B, A, C) := by
  have hB' := (isNegDyckList_def B).mp hB
  have hA' := (isDyckList_def A).mp hA
  have hp : splitFirstAboveAux 0 (B ++ [U] ++ A ++ [D] ++ C) = (B, A ++ [D] ++ C) := by
    rw [show B ++ [U] ++ A ++ [D] ++ C = B ++ [U] ++ (A ++ [D] ++ C) by
      simp only [List.append_assoc]]
    exact splitFirstAboveAux_unique le_rfl (by omega) (fun i ↦ by have := hB'.2 i; omega)
      (A ++ [D] ++ C)
  have hq : splitFirstReturnAux 0 (A ++ [D] ++ C) = (A, C) :=
    splitFirstReturnAux_unique le_rfl (by omega) (fun i ↦ by have := hA'.2 i; omega) C
  rw [firstPosExcursion_def, hp]; dsimp only; rw [hq]

/-! ### Callan's (1995) Single-Step Path-Swapping Bijection -/

/-- Callan's flaw-decreasing transformation `B ++ [U] ++ A ++ [D] ++ C ↦ C ++ [D] ++ B ++ [U] ++ A`
where `(B, A, C) = firstPosExcursion l`. -/
def callanDownList (l : List DyckStep) : List DyckStep :=
  let p := firstPosExcursion l
  p.2.2 ++ [D] ++ p.1 ++ [U] ++ p.2.1

/-- Definitional characterization of `callanDownList`. -/
theorem callanDownList_def (l : List DyckStep) :
    callanDownList l =
      let p := firstPosExcursion l
      p.2.2 ++ [D] ++ p.1 ++ [U] ++ p.2.1 := rfl

/-- Callan's flaw-increasing transformation `(callanDownList l.reverse).reverse`, sending
`C ++ [D] ++ B ++ [U] ++ A ↦ B ++ [U] ++ A ++ [D] ++ C`. -/
def callanUpList (l : List DyckStep) : List DyckStep :=
  (callanDownList l.reverse).reverse

/-- Definitional characterization of `callanUpList`. -/
theorem callanUpList_def (l : List DyckStep) :
    callanUpList l = (callanDownList l.reverse).reverse := rfl

/-- Evaluation of `callanDownList` on a decomposed step list `B ++ [U] ++ A ++ [D] ++ C`. -/
theorem callanDownList_of_decomp {B A C : List DyckStep} (hB : IsNegDyckList B)
    (hA : IsDyckList A) :
    callanDownList (B ++ [U] ++ A ++ [D] ++ C) = C ++ [D] ++ B ++ [U] ++ A := by
  rw [callanDownList_def, firstPosExcursion_unique hB hA]

/-- Evaluation of `callanUpList` on a decomposed step list `C ++ [D] ++ B ++ [U] ++ A`. -/
theorem callanUpList_of_decomp {B A C : List DyckStep} (hB : IsNegDyckList B)
    (hA : IsDyckList A) :
    callanUpList (C ++ [D] ++ B ++ [U] ++ A) = B ++ [U] ++ A ++ [D] ++ C := by
  rw [callanUpList_def, callanDownList_def]
  have hrev : (C ++ [D] ++ B ++ [U] ++ A).reverse =
      A.reverse ++ [U] ++ B.reverse ++ [D] ++ C.reverse := by
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc]
  rw [hrev, firstPosExcursion_unique ((isNegDyckList_reverse A).mpr hA)
    ((isDyckList_reverse B).mpr hB)]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.reverse_reverse, List.append_assoc]

private theorem exists_cdbuac_of_negUpCount_pos {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negUpCount 0 l) :
    ∃ B A C : List DyckStep, IsNegDyckList B ∧ IsDyckList A ∧ dyckHeight C = 0 ∧
      l = C ++ [D] ++ B ++ [U] ++ A := by
  have hrev_hl : dyckHeight l.reverse = 0 := by rw [dyckHeight_reverse, hl]
  have hrev_pos : 0 < posUpCount 0 l.reverse := by
    rw [posUpCount_reverse, hl, add_zero, neg_zero]; exact hneg
  obtain ⟨hcat, hB', hA', hC', _, _⟩ := firstPosExcursion_spec hrev_hl hrev_pos
  refine ⟨(firstPosExcursion l.reverse).2.1.reverse, (firstPosExcursion l.reverse).1.reverse,
    (firstPosExcursion l.reverse).2.2.reverse, (isNegDyckList_reverse _).mpr hA',
    (isDyckList_reverse _).mpr hB', by rw [dyckHeight_reverse, hC'], ?_⟩
  have hl' := congrArg List.reverse hcat
  rw [List.reverse_reverse] at hl'
  simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc] using hl'.symm

/-- `callanDownList` preserves the count of `U`-steps when `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem count_U_callanDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : (callanDownList l).count U = l.count U := by
  obtain ⟨hcat, _, _, _, _, _⟩ := firstPosExcursion_spec hl hpos
  rw [callanDownList_def]; nth_rw 2 [← hcat]; simp only [List.count_append]; omega

/-- `callanDownList` preserves the count of `D`-steps when `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem count_D_callanDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : (callanDownList l).count D = l.count D := by
  obtain ⟨hcat, _, _, _, _, _⟩ := firstPosExcursion_spec hl hpos
  rw [callanDownList_def]; nth_rw 2 [← hcat]; simp only [List.count_append]; omega

/-- `callanUpList` preserves the count of `U`-steps when `dyckHeight l = 0` and
`0 < negUpCount 0 l`. -/
theorem count_U_callanUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negUpCount 0 l) : (callanUpList l).count U = l.count U := by
  obtain ⟨B, A, C, hB, hA, _, rfl⟩ := exists_cdbuac_of_negUpCount_pos hl hneg
  rw [callanUpList_of_decomp hB hA]; simp only [List.count_append]; omega

/-- `callanUpList` preserves the count of `D`-steps when `dyckHeight l = 0` and
`0 < negUpCount 0 l`. -/
theorem count_D_callanUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negUpCount 0 l) : (callanUpList l).count D = l.count D := by
  obtain ⟨B, A, C, hB, hA, _, rfl⟩ := exists_cdbuac_of_negUpCount_pos hl hneg
  rw [callanUpList_of_decomp hB hA]; simp only [List.count_append]; omega

/-- Callan's downward bijection decreases `posUpCount 0` by `1` whenever `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem posUpCount_callanDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : posUpCount 0 (callanDownList l) = posUpCount 0 l - 1 := by
  obtain ⟨_, hB, hA, hC, hpu, _⟩ := firstPosExcursion_spec hl hpos
  rw [callanDownList_def, posUpCount_cdbuac hB hA hC, hpu]; omega

/-- Callan's upward bijection increases `posUpCount 0` by `1` whenever `dyckHeight l = 0` and
`0 < negUpCount 0 l`. -/
theorem posUpCount_callanUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negUpCount 0 l) : posUpCount 0 (callanUpList l) = posUpCount 0 l + 1 := by
  obtain ⟨B, A, C, hB, hA, hC, rfl⟩ := exists_cdbuac_of_negUpCount_pos hl hneg
  rw [callanUpList_of_decomp hB hA, posUpCount_buadc hB hA, posUpCount_cdbuac hB hA hC]

/-- `callanDownList` is a left inverse to `callanUpList` when `dyckHeight l = 0` and
`0 < negUpCount 0 l`. -/
theorem callanDownList_callanUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negUpCount 0 l) : callanDownList (callanUpList l) = l := by
  obtain ⟨B, A, C, hB, hA, _, rfl⟩ := exists_cdbuac_of_negUpCount_pos hl hneg
  rw [callanUpList_of_decomp hB hA, callanDownList_of_decomp hB hA]

/-- `callanUpList` is a left inverse to `callanDownList` when `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem callanUpList_callanDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : callanUpList (callanDownList l) = l := by
  obtain ⟨hcat, hB, hA, _, _, _⟩ := firstPosExcursion_spec hl hpos
  rw [callanDownList_def, callanUpList_of_decomp hB hA, hcat]

private theorem dyckHeight_balanced {n : ℕ} (l : BalancedStepList n) : dyckHeight l.val = 0 := by
  rw [dyckHeight_def, l.property.1, l.property.2, sub_self]

private theorem negUpCount_pos_of_posUpCount_lt {n k : ℕ} (hk : k < n) {l : BalancedStepList n}
    (hl : posUpCount 0 l.val = k) : 0 < negUpCount 0 l.val := by
  have h := posUpCount_add_negUpCount 0 l.val
  rw [hl, l.property.1] at h; omega

/-- Callan's bijection between balanced step lists of semilength `n` with `k` and `k + 1`
up-steps at height `≥ 0` (`k < n`). -/
def callanBalancedEquiv (n k : ℕ) (hk : k < n) :
    {l : BalancedStepList n // posUpCount 0 l.val = k} ≃
      {l : BalancedStepList n // posUpCount 0 l.val = k + 1} where
  toFun l :=
    ⟨⟨callanUpList l.val.val,
      (by
        exact (count_U_callanUpList (dyckHeight_balanced l.val)
          (negUpCount_pos_of_posUpCount_lt hk l.property)).trans l.val.property.1),
      (by
        exact (count_D_callanUpList (dyckHeight_balanced l.val)
          (negUpCount_pos_of_posUpCount_lt hk l.property)).trans l.val.property.2)⟩,
      (by
        exact (posUpCount_callanUpList (dyckHeight_balanced l.val)
          (negUpCount_pos_of_posUpCount_lt hk l.property)).trans (congrArg (· + 1) l.property))⟩
  invFun l :=
    ⟨⟨callanDownList l.val.val,
      (by
        exact (count_U_callanDownList (dyckHeight_balanced l.val)
          (by rw [l.property]; omega)).trans l.val.property.1),
      (by
        exact (count_D_callanDownList (dyckHeight_balanced l.val)
          (by rw [l.property]; omega)).trans l.val.property.2)⟩,
      (by
        exact (posUpCount_callanDownList (dyckHeight_balanced l.val)
          (by rw [l.property]; omega)).trans (by rw [l.property]; omega))⟩
  left_inv l := by
    exact Subtype.ext (Subtype.ext (callanDownList_callanUpList
      (dyckHeight_balanced l.val) (negUpCount_pos_of_posUpCount_lt hk l.property)))
  right_inv l := by
    exact Subtype.ext (Subtype.ext (callanUpList_callanDownList
      (dyckHeight_balanced l.val) (by rw [l.property]; omega)))

/-- Underlying step list formula for `callanBalancedEquiv`. -/
@[simp, grind =] theorem coe_callanBalancedEquiv_apply (n k : ℕ) (hk : k < n)
    (l : {l : BalancedStepList n // posUpCount 0 l.val = k}) :
    (callanBalancedEquiv n k hk l).val.val = callanUpList l.val.val := rfl

/-- Underlying step list formula for `(callanBalancedEquiv n k hk).symm`. -/
@[simp, grind =] theorem coe_callanBalancedEquiv_symm_apply (n k : ℕ) (hk : k < n)
    (l : {l : BalancedStepList n // posUpCount 0 l.val = k + 1}) :
    ((callanBalancedEquiv n k hk).symm l).val.val = callanDownList l.val.val := rfl

/-- Callan's bijection `FlawSlice n k ≃ FlawSlice n (k + 1)` on balanced East–North lattice
paths from `(0, 0)` to `(n, n)` (`k < n`). -/
def callanEquiv (n k : ℕ) (hk : k < n) : FlawSlice n k ≃ FlawSlice n (k + 1) :=
  (Equiv.subtypeEquiv (latticePathEquivBalancedStepList n) fun P ↦ by
    rw [staircaseFlaws_def, latticePathEquivBalancedStepList_apply_val]).trans
    ((callanBalancedEquiv n k hk).trans
      (Equiv.subtypeEquiv (latticePathEquivBalancedStepList n) fun P ↦ by
        rw [staircaseFlaws_def, latticePathEquivBalancedStepList_apply_val]).symm)

/-- Definitional characterization of `callanEquiv`. -/
theorem callanEquiv_def (n k : ℕ) (hk : k < n) :
    callanEquiv n k hk =
      (Equiv.subtypeEquiv (latticePathEquivBalancedStepList n) fun P ↦ by
        rw [staircaseFlaws_def, latticePathEquivBalancedStepList_apply_val]).trans
        ((callanBalancedEquiv n k hk).trans
          (Equiv.subtypeEquiv (latticePathEquivBalancedStepList n) fun P ↦ by
            rw [staircaseFlaws_def, latticePathEquivBalancedStepList_apply_val]).symm) := rfl

/-- Forward step-list formula for `callanEquiv`. -/
@[simp, grind =] theorem callanEquiv_apply_steps (n k : ℕ) (hk : k < n) (P : FlawSlice n k) :
    (callanEquiv n k hk P).val.steps =
      (callanUpList (P.val.steps.map staircaseToDyckStep)).map dyckToStaircaseStep := rfl

/-- Inverse step-list formula for `callanEquiv`. -/
@[simp, grind =] theorem callanEquiv_symm_apply_steps (n k : ℕ) (hk : k < n)
    (P : FlawSlice n (k + 1)) :
    ((callanEquiv n k hk).symm P).val.steps =
      (callanDownList (P.val.steps.map staircaseToDyckStep)).map dyckToStaircaseStep := rfl

/-! ### Chen's (2008) Two-Step Path-Swapping Bijection -/

/-- Slice of balanced step lists of semilength `n` having `negDownCount 0 l.1 = k`. -/
abbrev MountainStepSlice (n k : ℕ) : Type :=
  {l : BalancedStepList n // negDownCount 0 l.val = k}

/-- Slice of balanced mountain paths of semilength `n` having `k` negative down-steps. -/
abbrev MountainFlawSlice (n k : ℕ) : Type :=
  {γ : MountainGridPath n // negDownCount 0 (mountainGridEquivBalancedStepList n γ).val = k}

/-- Chen's transformation `B ++ [U] ++ A ++ [D] ++ C ↦ A ++ [D] ++ B ++ [U] ++ C` where
`(B, A, C) = firstPosExcursion l`, increasing `negDownCount 0` by `1` (and decreasing
`posUpCount 0` by `1`). -/
def chenUpList (l : List DyckStep) : List DyckStep :=
  let p := firstPosExcursion l
  p.2.1 ++ [D] ++ p.1 ++ [U] ++ p.2.2

/-- Definitional characterization of `chenUpList`. -/
theorem chenUpList_def (l : List DyckStep) :
    chenUpList l =
      let p := firstPosExcursion l
      p.2.1 ++ [D] ++ p.1 ++ [U] ++ p.2.2 := rfl

/-- Chen's dual transformation
`(chenUpList (l.map PaperLib.DyckStep.flip)).map PaperLib.DyckStep.flip`,
sending `A ++ [D] ++ B ++ [U] ++ C ↦ B ++ [U] ++ A ++ [D] ++ C`, decreasing `negDownCount 0` by
`1` (and increasing `posUpCount 0` by `1`). -/
def chenDownList (l : List DyckStep) : List DyckStep :=
  (chenUpList (l.map PaperLib.DyckStep.flip)).map PaperLib.DyckStep.flip

/-- Definitional characterization of `chenDownList`. -/
theorem chenDownList_def (l : List DyckStep) :
    chenDownList l = (chenUpList (l.map PaperLib.DyckStep.flip)).map PaperLib.DyckStep.flip :=
  rfl

/-- Evaluation of `chenUpList` on a decomposed step list `B ++ [U] ++ A ++ [D] ++ C`. -/
theorem chenUpList_of_decomp {B A C : List DyckStep} (hB : IsNegDyckList B)
    (hA : IsDyckList A) :
    chenUpList (B ++ [U] ++ A ++ [D] ++ C) = A ++ [D] ++ B ++ [U] ++ C := by
  rw [chenUpList_def, firstPosExcursion_unique hB hA]

/-- Evaluation of `chenDownList` on a decomposed step list `A ++ [D] ++ B ++ [U] ++ C`. -/
theorem chenDownList_of_decomp {A B C : List DyckStep} (hA : IsDyckList A)
    (hB : IsNegDyckList B) :
    chenDownList (A ++ [D] ++ B ++ [U] ++ C) = B ++ [U] ++ A ++ [D] ++ C := by
  rw [chenDownList_def]
  have hmap : (A ++ [D] ++ B ++ [U] ++ C).map PaperLib.DyckStep.flip =
      A.map PaperLib.DyckStep.flip ++ [U] ++ B.map PaperLib.DyckStep.flip ++ [D] ++
        C.map PaperLib.DyckStep.flip := by
    simp only [List.map_append, List.map_cons, List.map_nil,
      PaperLib.DyckStep.flip_D, PaperLib.DyckStep.flip_U]
  rw [hmap, chenUpList_of_decomp ((isNegDyckList_map_flip A).mpr hA)
    ((isDyckList_map_flip B).mpr hB)]
  simp only [List.map_append, List.map_cons, List.map_nil,
    PaperLib.DyckStep.flip_D, PaperLib.DyckStep.flip_U,
    List.map_map, Function.comp_def, PaperLib.DyckStep.flip_flip, List.map_id']

private theorem exists_adbuc_of_negDownCount_pos {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negDownCount 0 l) :
    ∃ A B C : List DyckStep, IsDyckList A ∧ IsNegDyckList B ∧ dyckHeight C = 0 ∧
      l = A ++ [D] ++ B ++ [U] ++ C := by
  have hfl_hl : dyckHeight (l.map PaperLib.DyckStep.flip) = 0 := by
    rw [dyckHeight_map_flip, hl, neg_zero]
  have hfl_pos : 0 < posUpCount 0 (l.map PaperLib.DyckStep.flip) := by
    rw [posUpCount_map_flip, neg_zero]; exact hneg
  obtain ⟨hcat, hB', hA', hC', _, _⟩ := firstPosExcursion_spec hfl_hl hfl_pos
  refine ⟨(firstPosExcursion (l.map PaperLib.DyckStep.flip)).1.map PaperLib.DyckStep.flip,
    (firstPosExcursion (l.map PaperLib.DyckStep.flip)).2.1.map PaperLib.DyckStep.flip,
    (firstPosExcursion (l.map PaperLib.DyckStep.flip)).2.2.map PaperLib.DyckStep.flip,
    (isDyckList_map_flip _).mpr hB', (isNegDyckList_map_flip _).mpr hA',
    by rw [dyckHeight_map_flip, hC', neg_zero], ?_⟩
  have hl' := congrArg (List.map PaperLib.DyckStep.flip) hcat
  simp only [List.map_append, List.map_cons, List.map_nil,
    PaperLib.DyckStep.flip_U, PaperLib.DyckStep.flip_D,
    List.map_map, Function.comp_def, PaperLib.DyckStep.flip_flip, List.map_id'] at hl'
  exact hl'.symm

/-- `chenUpList` preserves the count of `U`-steps when `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem count_U_chenUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : (chenUpList l).count U = l.count U := by
  obtain ⟨hcat, _, _, _, _, _⟩ := firstPosExcursion_spec hl hpos
  rw [chenUpList_def]; nth_rw 2 [← hcat]; simp only [List.count_append]; omega

/-- `chenUpList` preserves the count of `D`-steps when `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem count_D_chenUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : (chenUpList l).count D = l.count D := by
  obtain ⟨hcat, _, _, _, _, _⟩ := firstPosExcursion_spec hl hpos
  rw [chenUpList_def]; nth_rw 2 [← hcat]; simp only [List.count_append]; omega

/-- `chenDownList` preserves the count of `U`-steps when `dyckHeight l = 0` and
`0 < negDownCount 0 l`. -/
theorem count_U_chenDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negDownCount 0 l) : (chenDownList l).count U = l.count U := by
  obtain ⟨A, B, C, hA, hB, _, rfl⟩ := exists_adbuc_of_negDownCount_pos hl hneg
  rw [chenDownList_of_decomp hA hB]; simp only [List.count_append]; omega

/-- `chenDownList` preserves the count of `D`-steps when `dyckHeight l = 0` and
`0 < negDownCount 0 l`. -/
theorem count_D_chenDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negDownCount 0 l) : (chenDownList l).count D = l.count D := by
  obtain ⟨A, B, C, hA, hB, _, rfl⟩ := exists_adbuc_of_negDownCount_pos hl hneg
  rw [chenDownList_of_decomp hA hB]; simp only [List.count_append]; omega

/-- `chenUpList` increases `negDownCount 0` by `1` whenever `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem negDownCount_chenUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : negDownCount 0 (chenUpList l) = negDownCount 0 l + 1 := by
  obtain ⟨_, hB, hA, _, _, hnd⟩ := firstPosExcursion_spec hl hpos
  rw [chenUpList_def, negDownCount_adbuc hA hB, hnd]

/-- `chenDownList` decreases `negDownCount 0` by `1` whenever `dyckHeight l = 0` and
`0 < negDownCount 0 l`. -/
theorem negDownCount_chenDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negDownCount 0 l) : negDownCount 0 (chenDownList l) = negDownCount 0 l - 1 := by
  obtain ⟨A, B, C, hA, hB, _, rfl⟩ := exists_adbuc_of_negDownCount_pos hl hneg
  rw [chenDownList_of_decomp hA hB, negDownCount_buadc hB hA, negDownCount_adbuc hA hB]; omega

/-- `chenUpList` decreases `posUpCount 0` by `1` whenever `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem posUpCount_chenUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : posUpCount 0 (chenUpList l) = posUpCount 0 l - 1 := by
  obtain ⟨_, hB, hA, _, hpu, _⟩ := firstPosExcursion_spec hl hpos
  rw [chenUpList_def, posUpCount_adbuc hA hB, hpu]; omega

/-- `chenDownList` increases `posUpCount 0` by `1` whenever `dyckHeight l = 0` and
`0 < negDownCount 0 l`. -/
theorem posUpCount_chenDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negDownCount 0 l) : posUpCount 0 (chenDownList l) = posUpCount 0 l + 1 := by
  obtain ⟨A, B, C, hA, hB, _, rfl⟩ := exists_adbuc_of_negDownCount_pos hl hneg
  rw [chenDownList_of_decomp hA hB, posUpCount_buadc hB hA, posUpCount_adbuc hA hB]

/-- `chenDownList` is a left inverse to `chenUpList` when `dyckHeight l = 0` and
`0 < posUpCount 0 l`. -/
theorem chenDownList_chenUpList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hpos : 0 < posUpCount 0 l) : chenDownList (chenUpList l) = l := by
  obtain ⟨hcat, hB, hA, _, _, _⟩ := firstPosExcursion_spec hl hpos
  rw [chenUpList_def, chenDownList_of_decomp hA hB, hcat]

/-- `chenUpList` is a left inverse to `chenDownList` when `dyckHeight l = 0` and
`0 < negDownCount 0 l`. -/
theorem chenUpList_chenDownList {l : List DyckStep} (hl : dyckHeight l = 0)
    (hneg : 0 < negDownCount 0 l) : chenUpList (chenDownList l) = l := by
  obtain ⟨A, B, C, hA, hB, _, rfl⟩ := exists_adbuc_of_negDownCount_pos hl hneg
  rw [chenDownList_of_decomp hA hB, chenUpList_of_decomp hB hA]

private theorem posUpCount_pos_of_negDownCount_lt {n k : ℕ} (hk : k < n) {l : BalancedStepList n}
    (hl : negDownCount 0 l.val = k) : 0 < posUpCount 0 l.val := by
  have h1 := posDownCount_add_negDownCount 0 l.val
  have h2 := posUpCount_eq_posDownCount_of_dyckHeight_eq_zero (h₀ := 0) (dyckHeight_balanced l)
  rw [hl, l.property.2] at h1; omega

/-- Chen's bijection between `MountainStepSlice n k` and `MountainStepSlice n (k + 1)` (`k < n`). -/
def chenMountainStepEquiv (n k : ℕ) (hk : k < n) :
    MountainStepSlice n k ≃ MountainStepSlice n (k + 1) where
  toFun l :=
    ⟨⟨chenUpList l.val.val,
      (by
        exact (count_U_chenUpList (dyckHeight_balanced l.val)
          (posUpCount_pos_of_negDownCount_lt hk l.property)).trans l.val.property.1),
      (by
        exact (count_D_chenUpList (dyckHeight_balanced l.val)
          (posUpCount_pos_of_negDownCount_lt hk l.property)).trans l.val.property.2)⟩,
      (by
        exact (negDownCount_chenUpList (dyckHeight_balanced l.val)
          (posUpCount_pos_of_negDownCount_lt hk l.property)).trans (congrArg (· + 1) l.property))⟩
  invFun l :=
    ⟨⟨chenDownList l.val.val,
      (by
        exact (count_U_chenDownList (dyckHeight_balanced l.val)
          (by rw [l.property]; omega)).trans l.val.property.1),
      (by
        exact (count_D_chenDownList (dyckHeight_balanced l.val)
          (by rw [l.property]; omega)).trans l.val.property.2)⟩,
      (by
        exact (negDownCount_chenDownList (dyckHeight_balanced l.val)
          (by rw [l.property]; omega)).trans (by rw [l.property]; omega))⟩
  left_inv l := by
    exact Subtype.ext (Subtype.ext (chenDownList_chenUpList
      (dyckHeight_balanced l.val) (posUpCount_pos_of_negDownCount_lt hk l.property)))
  right_inv l := by
    exact Subtype.ext (Subtype.ext (chenUpList_chenDownList
      (dyckHeight_balanced l.val) (by rw [l.property]; omega)))

/-- Underlying step list formula for `chenMountainStepEquiv`. -/
@[simp, grind =] theorem coe_chenMountainStepEquiv_apply (n k : ℕ) (hk : k < n)
    (l : MountainStepSlice n k) :
    (chenMountainStepEquiv n k hk l).val.val = chenUpList l.val.val := rfl

/-- Underlying step list formula for `(chenMountainStepEquiv n k hk).symm`. -/
@[simp, grind =] theorem coe_chenMountainStepEquiv_symm_apply (n k : ℕ) (hk : k < n)
    (l : MountainStepSlice n (k + 1)) :
    ((chenMountainStepEquiv n k hk).symm l).val.val = chenDownList l.val.val := rfl

/-- Chen's bijection `MountainFlawSlice n k ≃ MountainFlawSlice n (k + 1)` on balanced mountain
grid paths of semilength `n` (`k < n`). -/
def chenMountainEquiv (n k : ℕ) (hk : k < n) :
    MountainFlawSlice n k ≃ MountainFlawSlice n (k + 1) :=
  (Equiv.subtypeEquiv (mountainGridEquivBalancedStepList n) fun _ ↦ Iff.rfl).trans
    ((chenMountainStepEquiv n k hk).trans
      (Equiv.subtypeEquiv (mountainGridEquivBalancedStepList n) fun _ ↦ Iff.rfl).symm)

/-- Definitional characterization of `chenMountainEquiv`. -/
theorem chenMountainEquiv_def (n k : ℕ) (hk : k < n) :
    chenMountainEquiv n k hk =
      (Equiv.subtypeEquiv (mountainGridEquivBalancedStepList n) fun _ ↦ Iff.rfl).trans
        ((chenMountainStepEquiv n k hk).trans
          (Equiv.subtypeEquiv (mountainGridEquivBalancedStepList n) fun _ ↦ Iff.rfl).symm) := rfl

/-- Step-list formula for `chenMountainEquiv`. -/
theorem chenMountainEquiv_apply_list (n k : ℕ) (hk : k < n)
    (γ : MountainFlawSlice n k) :
    (mountainGridEquivBalancedStepList n (chenMountainEquiv n k hk γ).val).val =
      chenUpList (mountainGridEquivBalancedStepList n γ.val).val := by
  change (mountainGridEquivBalancedStepList n ((mountainGridEquivBalancedStepList n).symm
    (chenMountainStepEquiv n k hk ⟨mountainGridEquivBalancedStepList n γ.val,
        γ.property⟩).val)).val = _
  rw [Equiv.apply_symm_apply, coe_chenMountainStepEquiv_apply]

/-- Step-list formula for `(chenMountainEquiv n k hk).symm`. -/
theorem chenMountainEquiv_symm_apply_list (n k : ℕ) (hk : k < n)
    (γ : MountainFlawSlice n (k + 1)) :
    (mountainGridEquivBalancedStepList n ((chenMountainEquiv n k hk).symm γ).val).val =
      chenDownList (mountainGridEquivBalancedStepList n γ.val).val := by
  change (mountainGridEquivBalancedStepList n ((mountainGridEquivBalancedStepList n).symm
    ((chenMountainStepEquiv n k hk).symm
      ⟨mountainGridEquivBalancedStepList n γ.val, γ.property⟩).val)).val = _
  rw [Equiv.apply_symm_apply, coe_chenMountainStepEquiv_symm_apply]

/-- Canonical equivalence `MountainStepSlice n k ≃ FlawSlice n k` induced by
`PaperLib.DyckStep.flip`. -/
def mountainStepSliceEquivFlawSlice (n k : ℕ) : MountainStepSlice n k ≃ FlawSlice n k where
  toFun l :=
    ⟨(latticePathEquivBalancedStepList n).symm
      ⟨l.val.val.map PaperLib.DyckStep.flip, by rw [count_U_map_flip, l.val.property.2],
        by rw [count_D_map_flip, l.val.property.1]⟩,
      by rw [staircaseFlaws_def, latticePathEquivBalancedStepList_symm_apply_steps]
         simp only [List.map_map, Function.comp_def, staircaseToDyckStep_dyckToStaircaseStep,
           posUpCount_map_flip, neg_zero, l.property]⟩
  invFun P :=
    ⟨⟨(P.val.steps.map staircaseToDyckStep).map PaperLib.DyckStep.flip,
      by rw [count_U_map_flip, count_D_map_staircaseToDyckStep]; have := P.val.count_false; omega,
      by rw [count_D_map_flip, count_U_map_staircaseToDyckStep]; have := P.val.count_true; omega⟩,
      by rw [negDownCount_map_flip, neg_zero, ← staircaseFlaws_def]; exact P.property⟩
  left_inv l := Subtype.ext (Subtype.ext (by
    simp only [latticePathEquivBalancedStepList_symm_apply_steps, List.map_map,
      Function.comp_def, staircaseToDyckStep_dyckToStaircaseStep, PaperLib.DyckStep.flip_flip,
      List.map_id']))
  right_inv P := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext (by
    simp only [latticePathEquivBalancedStepList_symm_apply_steps, List.map_map,
      Function.comp_def, PaperLib.DyckStep.flip_flip, dyckToStaircaseStep_staircaseToDyckStep,
      List.map_id']))

/-- Forward step-list formula for `mountainStepSliceEquivFlawSlice`. -/
@[simp, grind =] theorem mountainStepSliceEquivFlawSlice_apply_steps (n k : ℕ)
    (l : MountainStepSlice n k) :
    (mountainStepSliceEquivFlawSlice n k l).val.steps =
      (l.val.val.map PaperLib.DyckStep.flip).map dyckToStaircaseStep := rfl

/-- Inverse step-list formula for `mountainStepSliceEquivFlawSlice`. -/
@[simp, grind =] theorem mountainStepSliceEquivFlawSlice_symm_apply_val (n k : ℕ)
    (P : FlawSlice n k) :
    ((mountainStepSliceEquivFlawSlice n k).symm P).val.val =
      (P.val.steps.map staircaseToDyckStep).map PaperLib.DyckStep.flip := rfl

/-- Chen's bijection `FlawSlice n k ≃ FlawSlice n (k + 1)` on balanced East–North lattice paths
from `(0, 0)` to `(n, n)` (`k < n`), obtained by conjugating `chenMountainStepEquiv` by
`mountainStepSliceEquivFlawSlice`. -/
def chenEquiv (n k : ℕ) (hk : k < n) : FlawSlice n k ≃ FlawSlice n (k + 1) :=
  (mountainStepSliceEquivFlawSlice n k).symm.trans
    ((chenMountainStepEquiv n k hk).trans (mountainStepSliceEquivFlawSlice n (k + 1)))

/-- Definitional characterization of `chenEquiv`. -/
theorem chenEquiv_def (n k : ℕ) (hk : k < n) :
    chenEquiv n k hk =
      (mountainStepSliceEquivFlawSlice n k).symm.trans
        ((chenMountainStepEquiv n k hk).trans (mountainStepSliceEquivFlawSlice n (k + 1))) := rfl

/-- Forward step-list formula for `chenEquiv`: sends `P` via `chenDownList`. -/
@[simp, grind =] theorem chenEquiv_apply_steps (n k : ℕ) (hk : k < n) (P : FlawSlice n k) :
    (chenEquiv n k hk P).val.steps =
      (chenDownList (P.val.steps.map staircaseToDyckStep)).map dyckToStaircaseStep := rfl

/-- Inverse step-list formula for `chenEquiv`: sends `P` via `chenUpList`. -/
@[simp, grind =] theorem chenEquiv_symm_apply_steps (n k : ℕ) (hk : k < n)
    (P : FlawSlice n (k + 1)) :
    ((chenEquiv n k hk).symm P).val.steps =
      (chenUpList (P.val.steps.map staircaseToDyckStep)).map dyckToStaircaseStep := by
  simp [chenEquiv_def, chenDownList_def, List.map_map, Function.comp_def]

/-! ### The Chung–Feller Theorem and Witnesses -/

/-- Decidability of `IsStaircaseDyck` via `staircaseFlaws P = 0`. -/
instance instDecidableIsStaircaseDyck {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n)) : Decidable (IsStaircaseDyck P) :=
  decidable_of_iff (staircaseFlaws P = 0) (isStaircaseDyck_iff_flaws_eq_zero P).symm

/-- Subdiagonal Dyck paths from `(0, 0)` to `(n, n)` are counted by `catalan n`. -/
theorem card_staircaseDyck (n : ℕ) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) // IsStaircaseDyck P} =
      catalan n :=
  (Fintype.card_congr (staircaseDyckEquivDyckWord n)).trans
    (DyckWord.card_dyckWord_semilength_eq_catalan n)

/-- Closed-form Catalan count of subdiagonal Dyck paths from `(0, 0)` to `(n, n)`. -/
theorem card_staircaseDyck_eq_choose_div (n : ℕ) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) // IsStaircaseDyck P} =
      (2 * n).choose n / (n + 1) := by
  rw [card_staircaseDyck, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

/-- The zero-flaw slice `FlawSlice n 0` has cardinality `catalan n`. -/
theorem card_flawSlice_zero (n : ℕ) : Fintype.card (FlawSlice n 0) = catalan n := by
  have e : FlawSlice n 0 ≃
      {P : PaperLib.CylindricPartition.LatticePath (0, 0) (n, n) // IsStaircaseDyck P} :=
    Equiv.subtypeEquivRight fun P ↦ (isStaircaseDyck_iff_flaws_eq_zero P).symm
  exact (Fintype.card_congr e).trans (card_staircaseDyck n)

/-- **The Chung–Feller theorem**: for every `k ≤ n`, the slice of balanced East–North lattice
paths from `(0, 0)` to `(n, n)` with `k` flaws has cardinality `catalan n`. -/
theorem card_flawSlice (n k : ℕ) (hk : k ≤ n) : Fintype.card (FlawSlice n k) = catalan n := by
  induction k with
  | zero => exact card_flawSlice_zero n
  | succ k ih =>
    exact (Fintype.card_congr (callanEquiv n k hk).symm).trans (ih (Nat.le_of_succ_le hk))

/-- Closed-form Chung–Feller count: for every `k ≤ n`, `Fintype.card (FlawSlice n k)` equals
`(2 * n).choose n / (n + 1)`. -/
theorem card_flawSlice_eq_choose_div (n k : ℕ) (hk : k ≤ n) :
    Fintype.card (FlawSlice n k) = (2 * n).choose n / (n + 1) := by
  rw [card_flawSlice n k hk, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

/-- For every `k ≤ n`, the mountain step slice `MountainStepSlice n k` has cardinality
`catalan n`. -/
theorem card_mountainStepSlice (n k : ℕ) (hk : k ≤ n) :
    Fintype.card (MountainStepSlice n k) = catalan n :=
  (Fintype.card_congr (mountainStepSliceEquivFlawSlice n k)).trans (card_flawSlice n k hk)

/-- For every `k ≤ n`, the mountain flaw slice `MountainFlawSlice n k` has cardinality
`catalan n`. -/
theorem card_mountainFlawSlice (n k : ℕ) (hk : k ≤ n) :
    Fintype.card (MountainFlawSlice n k) = catalan n :=
  (Fintype.card_congr (Equiv.subtypeEquiv (mountainGridEquivBalancedStepList n) fun _ ↦
    Iff.rfl)).trans (card_mountainStepSlice n k hk)

/-- Sharpness of `k ≤ n`: `FlawSlice n k` is empty whenever `n < k`. -/
theorem isEmpty_flawSlice_of_lt {n k : ℕ} (hk : n < k) : IsEmpty (FlawSlice n k) :=
  ⟨fun P ↦ by have := staircaseFlaws_le P.val; omega⟩

/-- Separation witness on `n = 3`: Callan's bijection `callanEquiv 3 0` and Chen's bijection
`chenEquiv 3 0` disagree on the `0`-flaw path `[false, true, false, false, true, true]`. -/
theorem exists_callanEquiv_ne_chenEquiv :
    ∃ (P : FlawSlice 3 0),
      P.val.steps = [false, true, false, false, true, true] ∧
      (callanEquiv 3 0 (by omega) P).val.steps = [false, true, true, false, false, true] ∧
      (chenEquiv 3 0 (by omega) P).val.steps = [true, false, false, false, true, true] ∧
      callanEquiv 3 0 (by omega) P ≠ chenEquiv 3 0 (by omega) P := by
  let P : FlawSlice 3 0 :=
    ⟨⟨[false, true, false, false, true, true], by decide⟩, by rw [staircaseFlaws_def]; decide⟩
  have h1 : (callanEquiv 3 0 (by omega) P).val.steps = [false, true, true, false, false, true] := by
    rw [callanEquiv_apply_steps]; decide
  have h2 : (chenEquiv 3 0 (by omega) P).val.steps = [true, false, false, false, true, true] := by
    simp [P, chenEquiv_apply_steps, chenDownList_def, chenUpList_def, firstPosExcursion_def]
  refine ⟨P, rfl, h1, h2, fun h ↦ ?_⟩
  have hs := congrArg (fun Q : FlawSlice 3 1 ↦ Q.val.steps) h
  rw [h1, h2] at hs
  cases hs

/-- Concrete Chung–Feller count on `n = 3`, `k = 1`: `Fintype.card (FlawSlice 3 1) = 5`. -/
theorem card_flawSlice_three_one : Fintype.card (FlawSlice 3 1) = 5 := by
  rw [card_flawSlice 3 1 (by omega), catalan_three]

/-- Concrete mountain-slice count on `n = 3`, `k = 2`:
`Fintype.card (MountainStepSlice 3 2) = 5`. -/
theorem card_mountainStepSlice_three_two : Fintype.card (MountainStepSlice 3 2) = 5 := by
  rw [card_mountainStepSlice 3 2 (by omega), catalan_three]

/-- Sharpness witness on `n = 3`, `k = 4`: `FlawSlice 3 4` is empty. -/
theorem isEmpty_flawSlice_three_four : IsEmpty (FlawSlice 3 4) :=
  isEmpty_flawSlice_of_lt (by omega)

end Combinatorics
