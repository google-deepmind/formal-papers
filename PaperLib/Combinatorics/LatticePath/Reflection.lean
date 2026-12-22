/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.BalancedPath

/-!
# Unrestricted Step Paths, Extrema Splittings, and André's Reflection Principle

Prefix height extrema (`minPrefixHeight` and `maxPrefixHeight`) on `List DyckStep`, unrestricted
`{U, D}` step paths `StepPath a b` and their binomial enumeration, canonical leftmost and rightmost
minimum-height splittings with master mirror-factor decomposition equivalences on marked Dyck
lists, André's lower and upper reflection equivalences with strict ballot-type subtraction
identities, and concrete non-vacuity and sharpness witnesses.

## Main declarations

- `Combinatorics.minPrefixHeight`, `Combinatorics.maxPrefixHeight`,
  `Combinatorics.minPrefixHeight_append`, `Combinatorics.maxPrefixHeight_append`,
  `Combinatorics.le_minPrefixHeight_iff`, `Combinatorics.maxPrefixHeight_le_iff`,
  `Combinatorics.minPrefixHeight_le_iff_exists`, `Combinatorics.le_maxPrefixHeight_iff_exists`,
  `Combinatorics.minPrefixHeight_mirrorList`, `Combinatorics.maxPrefixHeight_mirrorList`,
  `Combinatorics.isDyckList_iff_minPrefixHeight`, `Combinatorics.isNegDyckList_iff_maxPrefixHeight`.
- `Combinatorics.StepPath`, `Combinatorics.instFintypeStepPath`,
  `Combinatorics.stepPathEquivMountainLatticePath`, `Combinatorics.card_stepPath_of_add_eq`,
  `Combinatorics.card_stepPath_of_add_eq_down`, `Combinatorics.card_stepPath`,
  `Combinatorics.card_stepPath_eq_choose_down`, `Combinatorics.card_stepPath_eq_choose_up`,
  `Combinatorics.mirrorStepPathEquiv`, `Combinatorics.flipStepPathEquiv`,
  `Combinatorics.dyckWordSemilengthEquivStepPath`.
- `Combinatorics.splitLeftmostMin`, `Combinatorics.splitLeftmostMin_eq_of_spec`,
  `Combinatorics.exists_eq_append_D_of_minPrefixHeight_lt_zero`,
  `Combinatorics.splitRightmostMin`, `Combinatorics.splitRightmostMin_eq_of_spec`,
  `Combinatorics.markedFactorLeftmostMinEquiv`, `Combinatorics.markedFactorRightmostMinEquiv`.
- `Combinatorics.reflectFrom`, `Combinatorics.reflectAfterHit`,
  `Combinatorics.reflectBelowEquiv`, `Combinatorics.reflectAboveEquiv`,
  `Combinatorics.card_stepPath_minPrefixHeight_le`,
  `Combinatorics.card_stepPath_lt_minPrefixHeight`,
  `Combinatorics.card_stepPath_le_minPrefixHeight`,
  `Combinatorics.card_stepPath_le_maxPrefixHeight`,
  `Combinatorics.card_stepPath_maxPrefixHeight_lt`,
  `Combinatorics.card_stepPath_maxPrefixHeight_le`.
- `Combinatorics.card_stepPath_four_two_minPrefixHeight_le_neg_one`,
  `Combinatorics.card_stepPath_four_zero_neg_one_le_minPrefixHeight`,
  `Combinatorics.exists_stepPath_four_two_minPrefixHeight_le_neg_one`,
  `Combinatorics.isEmpty_stepPath_four_one`.

## References

* Mark Shattuck, *Combinatorial proofs of totals of some statistics on Catalan words*,
  arXiv:2512.07008 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open DyckStep (U D)

namespace Combinatorics

/-! ### Prefix Height Extrema on `List DyckStep` -/

/-- Minimum prefix height `min_{0 ≤ i ≤ l.length} dyckHeight (l.take i)` of a step list `l`. -/
def minPrefixHeight : List DyckStep → ℤ
  | [] => 0 | U :: l => min 0 (minPrefixHeight l + 1) | D :: l => min 0 (minPrefixHeight l - 1)

/-- Definitional characterization of `minPrefixHeight`. -/
theorem minPrefixHeight_def (l : List DyckStep) : minPrefixHeight l = match l with
    | [] => 0 | U :: t => min 0 (minPrefixHeight t + 1)
    | D :: t => min 0 (minPrefixHeight t - 1) := by cases l with | nil => rfl | cons s _ =>
  cases s <;> rfl

/-- `minPrefixHeight` of the empty list is `0`. -/
@[simp, grind =] theorem minPrefixHeight_nil : minPrefixHeight [] = 0 := rfl

/-- Recurrence for `minPrefixHeight` on `U :: l`. -/
@[simp, grind =] theorem minPrefixHeight_cons_U (l : List DyckStep) :
    minPrefixHeight (U :: l) = min 0 (minPrefixHeight l + 1) := rfl

/-- Recurrence for `minPrefixHeight` on `D :: l`. -/
@[simp, grind =] theorem minPrefixHeight_cons_D (l : List DyckStep) :
    minPrefixHeight (D :: l) = min 0 (minPrefixHeight l - 1) := rfl

/-- Maximum prefix height `max_{0 ≤ i ≤ l.length} dyckHeight (l.take i)` of a step list `l`. -/
def maxPrefixHeight : List DyckStep → ℤ
  | [] => 0 | U :: l => max 0 (maxPrefixHeight l + 1) | D :: l => max 0 (maxPrefixHeight l - 1)

/-- Definitional characterization of `maxPrefixHeight`. -/
theorem maxPrefixHeight_def (l : List DyckStep) : maxPrefixHeight l = match l with
    | [] => 0 | U :: t => max 0 (maxPrefixHeight t + 1)
    | D :: t => max 0 (maxPrefixHeight t - 1) := by cases l with | nil => rfl | cons s _ =>
  cases s <;> rfl

/-- `maxPrefixHeight` of the empty list is `0`. -/
@[simp, grind =] theorem maxPrefixHeight_nil : maxPrefixHeight [] = 0 := rfl

/-- Recurrence for `maxPrefixHeight` on `U :: l`. -/
@[simp, grind =] theorem maxPrefixHeight_cons_U (l : List DyckStep) :
    maxPrefixHeight (U :: l) = max 0 (maxPrefixHeight l + 1) := rfl

/-- Recurrence for `maxPrefixHeight` on `D :: l`. -/
@[simp, grind =] theorem maxPrefixHeight_cons_D (l : List DyckStep) :
    maxPrefixHeight (D :: l) = max 0 (maxPrefixHeight l - 1) := rfl

private theorem map_flip_involutive (l : List DyckStep) :
    (l.map PaperLib.DyckStep.flip).map PaperLib.DyckStep.flip = l := by simp [Function.comp_def]

/-- Flipping every step sends `minPrefixHeight` to `-maxPrefixHeight`. -/
@[simp, grind =] theorem minPrefixHeight_map_flip (l : List DyckStep) :
    minPrefixHeight (l.map PaperLib.DyckStep.flip) = -maxPrefixHeight l := by
  induction l with | nil => rfl | cons s t ih => cases s <;> simp only [List.map_cons,
    PaperLib.DyckStep.flip_U, PaperLib.DyckStep.flip_D, minPrefixHeight_cons_U,
    minPrefixHeight_cons_D, maxPrefixHeight_cons_U, maxPrefixHeight_cons_D, ih] <;> omega

/-- Flipping every step sends `maxPrefixHeight` to `-minPrefixHeight`. -/
@[simp, grind =] theorem maxPrefixHeight_map_flip (l : List DyckStep) :
    maxPrefixHeight (l.map PaperLib.DyckStep.flip) = -minPrefixHeight l := by
  have h := minPrefixHeight_map_flip (l.map PaperLib.DyckStep.flip)
  rw [map_flip_involutive] at h; omega

/-- Every step list has `minPrefixHeight l ≤ 0`. -/
theorem minPrefixHeight_le_zero (l : List DyckStep) : minPrefixHeight l ≤ 0 := by
  cases l with | nil => exact le_rfl | cons s _ => cases s <;> simp

/-- Every step list has `0 ≤ maxPrefixHeight l`. -/
theorem zero_le_maxPrefixHeight (l : List DyckStep) : 0 ≤ maxPrefixHeight l := by
  cases l with | nil => exact le_rfl | cons s _ => cases s <;> simp

/-- Concatenation formula for `minPrefixHeight`. -/
@[simp, grind =] theorem minPrefixHeight_append (l₁ l₂ : List DyckStep) :
    minPrefixHeight (l₁ ++ l₂) = min (minPrefixHeight l₁) (dyckHeight l₁ + minPrefixHeight l₂) := by
  induction l₁ with
  | nil => have := minPrefixHeight_le_zero l₂; simp; omega
  | cons s t ih => cases s <;> simp only [List.cons_append, minPrefixHeight_cons_U,
      minPrefixHeight_cons_D, dyckHeight_cons_U, dyckHeight_cons_D, ih] <;> omega

/-- Concatenation formula for `maxPrefixHeight`. -/
@[simp, grind =] theorem maxPrefixHeight_append (l₁ l₂ : List DyckStep) :
    maxPrefixHeight (l₁ ++ l₂) = max (maxPrefixHeight l₁) (dyckHeight l₁ + maxPrefixHeight l₂) := by
  induction l₁ with
  | nil => have := zero_le_maxPrefixHeight l₂; simp; omega
  | cons s t ih => cases s <;> simp only [List.cons_append, maxPrefixHeight_cons_U,
      maxPrefixHeight_cons_D, dyckHeight_cons_U, dyckHeight_cons_D, ih] <;> omega

/-- `minPrefixHeight l` is a lower bound on every prefix height `dyckHeight (l.take i)`. -/
theorem minPrefixHeight_le_dyckHeight_take (l : List DyckStep) (i : ℕ) :
    minPrefixHeight l ≤ dyckHeight (l.take i) := by
  induction l generalizing i with | nil => simp | cons s t ih => cases i with
    | zero => simpa using minPrefixHeight_le_zero (s :: t)
    | succ i => have := ih i; cases s <;> simp only [List.take_succ_cons, minPrefixHeight_cons_U,
        minPrefixHeight_cons_D, dyckHeight_cons_U, dyckHeight_cons_D] <;> omega

/-- `maxPrefixHeight l` is an upper bound on every prefix height `dyckHeight (l.take i)`. -/
theorem dyckHeight_take_le_maxPrefixHeight (l : List DyckStep) (i : ℕ) :
    dyckHeight (l.take i) ≤ maxPrefixHeight l := by
  have h := minPrefixHeight_le_dyckHeight_take (l.map PaperLib.DyckStep.flip) i
  rw [minPrefixHeight_map_flip, ← List.map_take, dyckHeight_map_flip] at h; omega

/-- `minPrefixHeight l` is bounded above by the total height `dyckHeight l`. -/
theorem minPrefixHeight_le_dyckHeight (l : List DyckStep) : minPrefixHeight l ≤ dyckHeight l := by
  simpa using minPrefixHeight_le_dyckHeight_take l l.length

/-- The total height `dyckHeight l` is bounded above by `maxPrefixHeight l`. -/
theorem dyckHeight_le_maxPrefixHeight (l : List DyckStep) : dyckHeight l ≤ maxPrefixHeight l := by
  simpa using dyckHeight_take_le_maxPrefixHeight l l.length

/-- Some prefix `l.take i` (`i ≤ l.length`) attains `minPrefixHeight l`. -/
theorem exists_dyckHeight_take_eq_minPrefixHeight (l : List DyckStep) :
    ∃ i ≤ l.length, dyckHeight (l.take i) = minPrefixHeight l := by
  induction l with | nil => exact ⟨0, le_rfl, rfl⟩ | cons s t ih =>
    obtain ⟨i, hi, heq⟩ := ih
    cases s with
    | U => by_cases h0 : 0 ≤ minPrefixHeight t + 1
           · exact ⟨0, Nat.zero_le _, by simp; omega⟩
           · exact ⟨i + 1, Nat.succ_le_succ hi, by simp [heq]; omega⟩
    | D => have := minPrefixHeight_le_zero t
           exact ⟨i + 1, Nat.succ_le_succ hi, by simp [heq]; omega⟩

/-- Some prefix `l.take i` (`i ≤ l.length`) attains `maxPrefixHeight l`. -/
theorem exists_dyckHeight_take_eq_maxPrefixHeight (l : List DyckStep) :
    ∃ i ≤ l.length, dyckHeight (l.take i) = maxPrefixHeight l := by
  obtain ⟨i, hi, heq⟩ := exists_dyckHeight_take_eq_minPrefixHeight (l.map PaperLib.DyckStep.flip)
  rw [List.length_map] at hi
  rw [← List.map_take, dyckHeight_map_flip, minPrefixHeight_map_flip] at heq
  exact ⟨i, hi, by omega⟩

/-- Greatest-lower-bound characterization of `minPrefixHeight l` over all prefix heights. -/
theorem le_minPrefixHeight_iff {c : ℤ} {l : List DyckStep} :
    c ≤ minPrefixHeight l ↔ ∀ i : ℕ, c ≤ dyckHeight (l.take i) :=
  ⟨fun hc i ↦ hc.trans (minPrefixHeight_le_dyckHeight_take l i), fun h ↦ by
    obtain ⟨i, _, hi⟩ := exists_dyckHeight_take_eq_minPrefixHeight l; exact hi ▸ h i⟩

/-- Least-upper-bound characterization of `maxPrefixHeight l` over all prefix heights. -/
theorem maxPrefixHeight_le_iff {c : ℤ} {l : List DyckStep} :
    maxPrefixHeight l ≤ c ↔ ∀ i : ℕ, dyckHeight (l.take i) ≤ c :=
  ⟨fun hc i ↦ (dyckHeight_take_le_maxPrefixHeight l i).trans hc, fun h ↦ by
    obtain ⟨i, _, hi⟩ := exists_dyckHeight_take_eq_maxPrefixHeight l; exact hi ▸ h i⟩

/-- Discrete intermediate-value characterization of `minPrefixHeight l ≤ c` for `c ≤ 0`. -/
theorem minPrefixHeight_le_iff_exists {c : ℤ} {l : List DyckStep} (hc : c ≤ 0) :
    minPrefixHeight l ≤ c ↔ ∃ i ≤ l.length, dyckHeight (l.take i) = c := by
  refine ⟨fun hmin ↦ ?_, fun ⟨i, _, hi⟩ ↦ hi ▸ minPrefixHeight_le_dyckHeight_take l i⟩
  induction l generalizing c with
  | nil => exact ⟨0, le_rfl, by simp at hmin ⊢; omega⟩
  | cons s t ih =>
    by_cases hc0 : c = 0
    · exact ⟨0, Nat.zero_le _, by simp [hc0]⟩
    · cases s with
      | U => simp only [minPrefixHeight_cons_U] at hmin
             obtain ⟨i, hi, heq⟩ := ih (c := c - 1) (by omega) (by omega)
             exact ⟨i + 1, Nat.succ_le_succ hi, by simp [heq]⟩
      | D => simp only [minPrefixHeight_cons_D] at hmin
             obtain ⟨i, hi, heq⟩ := ih (c := c + 1) (by omega) (by omega)
             exact ⟨i + 1, Nat.succ_le_succ hi, by simp [heq]⟩

/-- Discrete intermediate-value characterization of `c ≤ maxPrefixHeight l` for `0 ≤ c`. -/
theorem le_maxPrefixHeight_iff_exists {c : ℤ} {l : List DyckStep} (hc : 0 ≤ c) :
    c ≤ maxPrefixHeight l ↔ ∃ i ≤ l.length, dyckHeight (l.take i) = c := by
  have h := minPrefixHeight_le_iff_exists (c := -c) (l := l.map PaperLib.DyckStep.flip) (by omega)
  rw [minPrefixHeight_map_flip, List.length_map] at h
  refine ⟨fun hle ↦ ?_, fun ⟨i, hi, heq⟩ ↦ ?_⟩
  · obtain ⟨i, hi, heq⟩ := h.mp (by omega)
    rw [← List.map_take, dyckHeight_map_flip] at heq; exact ⟨i, hi, by omega⟩
  · have := h.mpr ⟨i, hi, by rw [← List.map_take, dyckHeight_map_flip]; omega⟩; omega

/-- Mirror reversal shifts `minPrefixHeight` by `-dyckHeight l`. -/
@[simp, grind =] theorem minPrefixHeight_mirrorList (l : List DyckStep) :
    minPrefixHeight (mirrorList l) = minPrefixHeight l - dyckHeight l := by
  induction l with | nil => simp | cons s t ih =>
    have := minPrefixHeight_le_zero t
    cases s <;> simp only [mirrorList_cons, PaperLib.DyckStep.flip_U, PaperLib.DyckStep.flip_D,
      minPrefixHeight_append, minPrefixHeight_cons_U, minPrefixHeight_cons_D, minPrefixHeight_nil,
      dyckHeight_mirrorList, dyckHeight_cons_U, dyckHeight_cons_D, ih] <;> omega

/-- Mirror reversal shifts `maxPrefixHeight` by `-dyckHeight l`. -/
@[simp, grind =] theorem maxPrefixHeight_mirrorList (l : List DyckStep) :
    maxPrefixHeight (mirrorList l) = maxPrefixHeight l - dyckHeight l := by
  induction l with | nil => simp | cons s t ih =>
    have := zero_le_maxPrefixHeight t
    cases s <;> simp only [mirrorList_cons, PaperLib.DyckStep.flip_U, PaperLib.DyckStep.flip_D,
      maxPrefixHeight_append, maxPrefixHeight_cons_U, maxPrefixHeight_cons_D, maxPrefixHeight_nil,
      dyckHeight_mirrorList, dyckHeight_cons_U, dyckHeight_cons_D, ih] <;> omega

/-- A step list is a Dyck list iff `dyckHeight l = 0` and `minPrefixHeight l = 0`. -/
theorem isDyckList_iff_minPrefixHeight {l : List DyckStep} :
    IsDyckList l ↔ dyckHeight l = 0 ∧ minPrefixHeight l = 0 := by
  rw [isDyckList_def, ← le_minPrefixHeight_iff]; have := minPrefixHeight_le_zero l
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- A step list is a negative Dyck list iff `dyckHeight l = 0` and `maxPrefixHeight l = 0`. -/
theorem isNegDyckList_iff_maxPrefixHeight {l : List DyckStep} :
    IsNegDyckList l ↔ dyckHeight l = 0 ∧ maxPrefixHeight l = 0 := by
  rw [isNegDyckList_def, ← maxPrefixHeight_le_iff]; have := zero_le_maxPrefixHeight l
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-! ### Unrestricted `{U, D}` Step Paths and Binomial Enumeration -/

/-- Unrestricted `{U, D}` step paths of length `a` and net height change `b`. -/
abbrev StepPath (a : ℕ) (b : ℤ) : Type :=
  {l : List DyckStep // l.length = a ∧ dyckHeight l = b}

/-- Computable `Fintype` instance on `StepPath a b`. -/
instance instFintypeStepPath (a : ℕ) (b : ℤ) : Fintype (StepPath a b) :=
  Fintype.ofEquiv {v : Fin a → Bool // dyckHeight ((List.ofFn v).map staircaseToDyckStep) = b}
    { toFun := fun v ↦ ⟨(List.ofFn v.val).map staircaseToDyckStep, by simp, v.property⟩
      invFun := fun p ↦
        ⟨fun i ↦ dyckToStaircaseStep (p.val[i.val]'(by have := p.property.1; omega)), by
        have hl : (List.ofFn fun i : Fin a ↦ dyckToStaircaseStep
            (p.val[i.val]'(by have := p.property.1; omega))).map staircaseToDyckStep = p.val :=
          List.ext_getElem (by simp [p.property.1]) fun j _ _ ↦ by simp
        rw [hl, p.property.2]⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun p ↦
        Subtype.ext (List.ext_getElem (by simp [p.property.1]) fun j _ _ ↦ by simp) }

private theorem dyckHeight_take_succ_sub_step (l : List DyckStep) {j : ℕ} (hj : j < l.length) :
    dyckHeight (l.take (j + 1)) - dyckHeight (l.take j) = if l[j] = U then 1 else -1 := by
  rw [List.take_succ_eq_append_getElem hj, dyckHeight_append]; cases l[j] <;> simp [dyckHeight_def]

private theorem mountain_stepVec_eq_step (l : List DyckStep) {i : ℕ} (hi : i < l.length) :
    ![((i + 1 : ℕ) : ℤ), dyckHeight (l.take (i + 1))] - ![(i : ℤ), dyckHeight (l.take i)] =
      if l[i]'hi = U then ![1, 1] else ![1, -1] := by
  have hd := dyckHeight_take_succ_sub_step l hi
  cases hs : l[i]'hi <;>
    (rw [hs] at hd; simp only [reduceCtorEq, ↓reduceIte] at hd ⊢; ext a; revert a
     rw [Fin.forall_fin_two]; simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Nat.cast_add, Nat.cast_one]; exact ⟨by omega, by omega⟩)

private theorem mountainLattice_vertex_eq {a : ℕ} {b : ℤ}
    (γ : {γ : LatticeStepPath mountainStepSet a //
      γ.vertex 0 = ![0, 0] ∧ γ.vertex (Fin.last a) = ![(a : ℤ), b]}) :
    let l := List.ofFn fun i : Fin a ↦ if γ.val.stepVec i 1 = 1 then U else D
    ∀ j (hj : j ≤ a), γ.val.vertex ⟨j, Nat.lt_succ_of_le hj⟩ 0 = (j : ℤ) ∧
      γ.val.vertex ⟨j, Nat.lt_succ_of_le hj⟩ 1 = dyckHeight (l.take j) := by
  intro l j; induction j with | zero => exact fun _ ↦ by simp [γ.property.1] | succ j ih =>
    intro hj; obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le hj); let i : Fin a := ⟨j, hj⟩
    have hjlt : j < l.length := by simp only [l, List.length_ofFn]; omega
    have hv0 := congrFun (γ.val.vertex_succ_eq_add_stepVec i) 0
    have hv1 := congrFun (γ.val.vertex_succ_eq_add_stepVec i) 1
    simp only [Pi.add_apply] at hv0 hv1
    rw [show i.castSucc = ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ from rfl,
      show i.succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ from rfl] at hv0 hv1
    have hs1 : γ.val.stepVec i 0 = 1 ∧
        (if l[j]'hjlt = U then (1 : ℤ) else -1) = γ.val.stepVec i 1 := by
      rcases (mem_mountainStepSet_iff.mp (γ.val.stepVec_mem i)) with hs | hs <;> simp [l, hs, i]
    rw [hv0, hv1, hs1.1, ← hs1.2, ← dyckHeight_take_succ_sub_step l hjlt]
    exact ⟨by omega, by omega⟩

/-- Canonical equivalence between `StepPath a b` and `LatticeStepPath mountainStepSet a` from
`![0, 0]` to `![(a : ℤ), b]`. -/
def stepPathEquivMountainLatticePath (a : ℕ) (b : ℤ) :
    StepPath a b ≃ {γ : LatticeStepPath mountainStepSet a //
      γ.vertex 0 = ![0, 0] ∧ γ.vertex (Fin.last a) = ![(a : ℤ), b]} where
  toFun p := ⟨⟨fun t ↦ ![(t.val : ℤ), dyckHeight (p.val.take t.val)], fun i ↦ by
      have hlen := p.property.1
      change ![((i.succ.val : ℕ) : ℤ), _] - ![(i.castSucc.val : ℤ), _] ∈ mountainStepSet
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [mountain_stepVec_eq_step p.val (by omega), mem_mountainStepSet_iff]; split_ifs <;> simp⟩,
    by simp, by simp [Fin.val_last, List.take_of_length_le p.property.1.le, p.property.2]⟩
  invFun γ := ⟨List.ofFn fun i : Fin a ↦ if γ.val.stepVec i 1 = 1 then U else D,
    List.length_ofFn, by
      have hlast := mountainLattice_vertex_eq γ a le_rfl
      rw [List.take_of_length_le List.length_ofFn.le,
        show (⟨a, _⟩ : Fin (a + 1)) = Fin.last a from rfl, γ.property.2] at hlast
      simpa using hlast.2.symm⟩
  left_inv p := Subtype.ext (List.ext_getElem (by simp [p.property.1]) fun j _ hj₂ ↦ by
    dsimp only; rw [List.getElem_ofFn, LatticeStepPath.stepVec_def]; dsimp only
    simp only [Fin.val_succ, Fin.val_castSucc]; simp_rw [mountain_stepVec_eq_step p.val hj₂]
    cases p.val[j]'hj₂ <;> simp)
  right_inv γ := Subtype.ext (LatticeStepPath.ext_start_stepVec (by simp [γ.property.1]) fun i ↦ by
    rw [LatticeStepPath.stepVec_def]; dsimp only; simp only [Fin.val_succ, Fin.val_castSucc]
    rw [mountain_stepVec_eq_step _ (by simp)]; simp only [List.getElem_ofFn, Fin.eta]
    rcases (mem_mountainStepSet_iff.mp (γ.val.stepVec_mem i)) with hs | hs <;> simp [hs])

/-- Forward vertex formula for `stepPathEquivMountainLatticePath`. -/
@[simp, grind =] theorem stepPathEquivMountainLatticePath_apply_vertex (a : ℕ) (b : ℤ)
    (p : StepPath a b) (t : Fin (a + 1)) :
    (stepPathEquivMountainLatticePath a b p).val.vertex t =
      ![(t.val : ℤ), dyckHeight (p.val.take t.val)] := rfl

/-- Inverse step-list formula for `stepPathEquivMountainLatticePath`. -/
@[simp, grind =] theorem stepPathEquivMountainLatticePath_symm_apply_val (a : ℕ) (b : ℤ)
    (γ : {γ : LatticeStepPath mountainStepSet a //
      γ.vertex 0 = ![0, 0] ∧ γ.vertex (Fin.last a) = ![(a : ℤ), b]}) :
    ((stepPathEquivMountainLatticePath a b).symm γ).val =
      List.ofFn fun i : Fin a ↦ if γ.val.stepVec i 1 = 1 then U else D := rfl

/-- Twice the `U`-step count of `p : StepPath a b` equals `(a : ℤ) + b`. -/
theorem two_mul_count_U_stepPath {a : ℕ} {b : ℤ} (p : StepPath a b) :
    (2 : ℤ) * (p.val.count U : ℤ) = (a : ℤ) + b := by
  have h1 := count_U_add_count_D p.val; have h2 := p.property.2
  rw [p.property.1] at h1; rw [dyckHeight_def] at h2; omega

/-- Twice the `D`-step count of `p : StepPath a b` equals `(a : ℤ) - b`. -/
theorem two_mul_count_D_stepPath {a : ℕ} {b : ℤ} (p : StepPath a b) :
    (2 : ℤ) * (p.val.count D : ℤ) = (a : ℤ) - b := by
  have h1 := count_U_add_count_D p.val; have h2 := p.property.2
  rw [p.property.1] at h1; rw [dyckHeight_def] at h2; omega

/-- Endpoint height bound `|b| ≤ a` for any `p : StepPath a b`. -/
theorem abs_le_of_stepPath {a : ℕ} {b : ℤ} (p : StepPath a b) : |b| ≤ (a : ℤ) := by
  rw [abs_le]; have := two_mul_count_U_stepPath p; have := two_mul_count_D_stepPath p
  exact ⟨by omega, by omega⟩

/-- Parity conservation `Even ((a : ℤ) - b)` for any `p : StepPath a b`. -/
theorem even_sub_of_stepPath {a : ℕ} {b : ℤ} (p : StepPath a b) : Even ((a : ℤ) - b) :=
  ⟨(p.val.count D : ℤ), by have := two_mul_count_D_stepPath p; omega⟩

/-- Parity conservation `Even ((a : ℤ) + b)` for any `p : StepPath a b`. -/
theorem even_add_of_stepPath {a : ℕ} {b : ℤ} (p : StepPath a b) : Even ((a : ℤ) + b) :=
  ⟨(p.val.count U : ℤ), by have := two_mul_count_U_stepPath p; omega⟩

/-- `StepPath a b` is empty whenever `|b| ≤ a ∧ Even ((a : ℤ) - b)` fails. -/
theorem isEmpty_stepPath_of_not {a : ℕ} {b : ℤ} (h : ¬(|b| ≤ (a : ℤ) ∧ Even ((a : ℤ) - b))) :
    IsEmpty (StepPath a b) :=
  ⟨fun p ↦ h ⟨abs_le_of_stepPath p, even_sub_of_stepPath p⟩⟩

private def latticePathEquivStepPathOfAdd {a u d : ℕ} (had : u + d = a) :
    PaperLib.CylindricPartition.LatticePath (0, 0) (d, u) ≃ StepPath a ((u : ℤ) - (d : ℤ)) where
  toFun P := ⟨P.steps.map staircaseToDyckStep,
    by rw [List.length_map]; have := P.length_eq; omega,
    by rw [dyckHeight_def, count_U_map_staircaseToDyckStep, count_D_map_staircaseToDyckStep]
       have := P.count_true; have := P.count_false; omega⟩
  invFun p := ⟨p.val.map dyckToStaircaseStep, by
    have hsum := count_U_add_count_D p.val; have hdiff := p.property.2
    rw [p.property.1] at hsum; rw [dyckHeight_def] at hdiff
    rw [PaperLib.CylindricPartition.endPoint_def, count_false_map_dyckToStaircaseStep,
      count_true_map_dyckToStaircaseStep]
    ext <;> dsimp only <;> omega⟩
  left_inv P := PaperLib.CylindricPartition.LatticePath.ext (by simp [List.map_map,
    Function.comp_def])
  right_inv p := Subtype.ext (by simp [List.map_map, Function.comp_def])

/-- Number of step paths of length `a = u + d` and height `u - d` equals `a.choose d`. -/
theorem card_stepPath_of_add_eq_down {a u d : ℕ} (had : u + d = a) :
    Fintype.card (StepPath a ((u : ℤ) - (d : ℤ))) = a.choose d := by
  rw [← Fintype.card_congr (latticePathEquivStepPathOfAdd had), card_latticePath_eq_choose,
    show d + u = a by omega]

/-- Number of step paths of length `a = u + d` and height `u - d` equals `a.choose u`. -/
theorem card_stepPath_of_add_eq {a u d : ℕ} (had : u + d = a) :
    Fintype.card (StepPath a ((u : ℤ) - (d : ℤ))) = a.choose u := by
  rw [card_stepPath_of_add_eq_down had, ← had, Nat.add_comm u d, Nat.choose_symm_add]

/-- Binomial formula for `Fintype.card (StepPath a b)` in terms of the down-step count
`((a : ℤ) - b).toNat / 2` when `|b| ≤ a` and `Even ((a : ℤ) - b)`. -/
theorem card_stepPath_eq_choose_down {a : ℕ} {b : ℤ} (hb : |b| ≤ (a : ℤ))
    (hpar : Even ((a : ℤ) - b)) :
    Fintype.card (StepPath a b) = a.choose (((a : ℤ) - b).toNat / 2) := by
  obtain ⟨k, hk⟩ := hpar; have hba := abs_le.mp hb
  let d : ℕ := ((a : ℤ) - b).toNat / 2; let u : ℕ := a - d
  have hrel : u + d = a ∧ b = (u : ℤ) - (d : ℤ) := by omega
  calc Fintype.card (StepPath a b) = Fintype.card (StepPath a ((u : ℤ) - (d : ℤ))) := by
        rw [← hrel.2]
    _ = a.choose d := card_stepPath_of_add_eq_down hrel.1

/-- Binomial formula for `Fintype.card (StepPath a b)` in terms of the up-step count
`((a : ℤ) + b).toNat / 2` when `|b| ≤ a` and `Even ((a : ℤ) - b)`. -/
theorem card_stepPath_eq_choose_up {a : ℕ} {b : ℤ} (hb : |b| ≤ (a : ℤ))
    (hpar : Even ((a : ℤ) - b)) :
    Fintype.card (StepPath a b) = a.choose (((a : ℤ) + b).toNat / 2) := by
  obtain ⟨k, hk⟩ := hpar; have hba := abs_le.mp hb
  let u : ℕ := ((a : ℤ) + b).toNat / 2; let d : ℕ := a - u
  have hrel : u + d = a ∧ b = (u : ℤ) - (d : ℤ) := by omega
  calc Fintype.card (StepPath a b) = Fintype.card (StepPath a ((u : ℤ) - (d : ℤ))) := by
        rw [← hrel.2]
    _ = a.choose u := card_stepPath_of_add_eq hrel.1

/-- Complete closed-form cardinality of `StepPath a b` for arbitrary `(a, b) : ℕ × ℤ`. -/
theorem card_stepPath (a : ℕ) (b : ℤ) :
    Fintype.card (StepPath a b) =
      if |b| ≤ (a : ℤ) ∧ Even ((a : ℤ) - b) then a.choose (((a : ℤ) - b).toNat / 2) else 0 := by
  split_ifs with h
  · exact card_stepPath_eq_choose_down h.1 h.2
  · have := isEmpty_stepPath_of_not h; exact Fintype.card_eq_zero

/-- Mirror-reversal equivalence `StepPath a b ≃ StepPath a (-b)` induced by `mirrorList`. -/
def mirrorStepPathEquiv (a : ℕ) (b : ℤ) : StepPath a b ≃ StepPath a (-b) where
  toFun p := ⟨mirrorList p.val, by rw [mirrorList_length, p.property.1],
    by rw [dyckHeight_mirrorList, p.property.2]⟩
  invFun p := ⟨mirrorList p.val, by rw [mirrorList_length, p.property.1],
    by rw [dyckHeight_mirrorList, p.property.2, neg_neg]⟩
  left_inv p := Subtype.ext (mirrorList_mirrorList p.val)
  right_inv p := Subtype.ext (mirrorList_mirrorList p.val)

/-- Forward underlying-list formula for `mirrorStepPathEquiv`. -/
@[simp, grind =] theorem coe_mirrorStepPathEquiv_apply (a : ℕ) (b : ℤ) (p : StepPath a b) :
    (mirrorStepPathEquiv a b p).val = mirrorList p.val := rfl

/-- Inverse underlying-list formula for `mirrorStepPathEquiv`. -/
@[simp, grind =] theorem coe_mirrorStepPathEquiv_symm_apply (a : ℕ) (b : ℤ)
    (p : StepPath a (-b)) : ((mirrorStepPathEquiv a b).symm p).val = mirrorList p.val := rfl

/-- Step-flip equivalence `StepPath a b ≃ StepPath a (-b)` induced by
`List.map PaperLib.DyckStep.flip`. -/
def flipStepPathEquiv (a : ℕ) (b : ℤ) : StepPath a b ≃ StepPath a (-b) where
  toFun p := ⟨p.val.map PaperLib.DyckStep.flip, by rw [List.length_map, p.property.1],
    by rw [dyckHeight_map_flip, p.property.2]⟩
  invFun p := ⟨p.val.map PaperLib.DyckStep.flip, by rw [List.length_map, p.property.1],
    by rw [dyckHeight_map_flip, p.property.2, neg_neg]⟩
  left_inv p := Subtype.ext (by exact map_flip_involutive p.val)
  right_inv p := Subtype.ext (by exact map_flip_involutive p.val)

/-- Forward underlying-list formula for `flipStepPathEquiv`. -/
@[simp, grind =] theorem coe_flipStepPathEquiv_apply (a : ℕ) (b : ℤ) (p : StepPath a b) :
    (flipStepPathEquiv a b p).val = p.val.map PaperLib.DyckStep.flip := rfl

/-- Inverse underlying-list formula for `flipStepPathEquiv`. -/
@[simp, grind =] theorem coe_flipStepPathEquiv_symm_apply (a : ℕ) (b : ℤ) (p : StepPath a (-b)) :
    ((flipStepPathEquiv a b).symm p).val = p.val.map PaperLib.DyckStep.flip := rfl

/-- Canonical equivalence between Mathlib `DyckWord`s of semilength `n` and balanced step paths of
length `2 * n` staying in `{y ≥ 0}`. -/
def dyckWordSemilengthEquivStepPath (n : ℕ) :
    {p : DyckWord // p.semilength = n} ≃ {p : StepPath (2 * n) 0 // 0 ≤ minPrefixHeight p.val} where
  toFun p := ⟨⟨p.val.toList, by rw [← p.val.two_mul_semilength_eq_length, p.property],
    ((isDyckList_def _).mp (isDyckList_toList p.val)).1⟩,
    by dsimp only
       have := (isDyckList_iff_minPrefixHeight.mp (isDyckList_toList p.val)).2; omega⟩
  invFun q := ⟨⟨q.val.val, by have := q.val.property.2; rw [dyckHeight_def] at this; omega,
    fun i ↦ by have := le_minPrefixHeight_iff.mp q.property i; rw [dyckHeight_def] at this; omega⟩,
    by change q.val.val.count U = n
       have h1 := count_U_add_count_D q.val.val; have h2 := q.val.property.2
       rw [q.val.property.1] at h1; rw [dyckHeight_def] at h2; omega⟩
  left_inv p := Subtype.ext (DyckWord.ext rfl)
  right_inv q := Subtype.ext (Subtype.ext rfl)

/-- Forward step-list formula for `dyckWordSemilengthEquivStepPath`. -/
@[simp, grind =] theorem dyckWordSemilengthEquivStepPath_apply_val (n : ℕ)
    (p : {p : DyckWord // p.semilength = n}) :
    (dyckWordSemilengthEquivStepPath n p).val.val = p.val.toList := rfl

/-- Inverse `toList` formula for `dyckWordSemilengthEquivStepPath`. -/
@[simp, grind =] theorem dyckWordSemilengthEquivStepPath_symm_apply_toList (n : ℕ)
    (q : {p : StepPath (2 * n) 0 // 0 ≤ minPrefixHeight p.val}) :
    ((dyckWordSemilengthEquivStepPath n).symm q).val.toList = q.val.val := rfl

/-- Number of step paths in `StepPath (2 * n) 0` with `0 ≤ minPrefixHeight` equals `catalan n`. -/
theorem card_stepPath_zero_minPrefixHeight_nonneg (n : ℕ) :
    Fintype.card {p : StepPath (2 * n) 0 // 0 ≤ minPrefixHeight p.val} = catalan n := by
  rw [← Fintype.card_congr (dyckWordSemilengthEquivStepPath n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-! ### Leftmost and Rightmost Minimum-Height Splittings & Mirror-Factor Equivalences -/

/-- Splits `l : List DyckStep` at the first vertex attaining `minPrefixHeight l`. -/
def splitLeftmostMin : List DyckStep → List DyckStep × List DyckStep
  | [] => ([], [])
  | U :: t =>
    if 0 ≤ minPrefixHeight t + 1 then ([], U :: t)
    else let p := splitLeftmostMin t; (U :: p.1, p.2)
  | D :: t => let p := splitLeftmostMin t; (D :: p.1, p.2)

/-- Definitional characterization of `splitLeftmostMin`. -/
theorem splitLeftmostMin_def (l : List DyckStep) : splitLeftmostMin l = match l with
    | [] => ([], [])
    | U :: t =>
      if 0 ≤ minPrefixHeight t + 1 then ([], U :: t)
      else let p := splitLeftmostMin t; (U :: p.1, p.2)
    | D :: t => let p := splitLeftmostMin t; (D :: p.1, p.2) := by
  cases l with | nil => rfl | cons s _ => cases s <;> rfl

/-- `splitLeftmostMin` on the empty list returns `([], [])`. -/
@[simp, grind =] theorem splitLeftmostMin_nil : splitLeftmostMin [] = ([], []) := rfl

/-- Recurrence for `splitLeftmostMin` on `U :: t`. -/
@[simp, grind =] theorem splitLeftmostMin_cons_U (t : List DyckStep) :
    splitLeftmostMin (U :: t) = if 0 ≤ minPrefixHeight t + 1 then ([], U :: t)
      else (U :: (splitLeftmostMin t).1, (splitLeftmostMin t).2) := rfl

/-- Recurrence for `splitLeftmostMin` on `D :: t`. -/
@[simp, grind =] theorem splitLeftmostMin_cons_D (t : List DyckStep) :
    splitLeftmostMin (D :: t) = (D :: (splitLeftmostMin t).1, (splitLeftmostMin t).2) := rfl

/-- Concatenating the two parts of `splitLeftmostMin l` recovers `l`. -/
@[simp, grind =] theorem splitLeftmostMin_append_eq (l : List DyckStep) :
    (splitLeftmostMin l).1 ++ (splitLeftmostMin l).2 = l := by
  induction l with | nil => rfl | cons s t ih => cases s with
    | U => simp only [splitLeftmostMin_cons_U]; split_ifs <;> simp [ih]
    | D => simp [ih]

/-- The first factor of `splitLeftmostMin l` ends at height `minPrefixHeight l`. -/
@[simp, grind =] theorem dyckHeight_splitLeftmostMin_fst (l : List DyckStep) :
    dyckHeight (splitLeftmostMin l).1 = minPrefixHeight l := by
  induction l with | nil => rfl | cons s t ih => cases s with
    | U => simp only [splitLeftmostMin_cons_U, minPrefixHeight_cons_U]; split_ifs <;> simp [ih] <;>
        omega
    | D => have := minPrefixHeight_le_zero t
           simp only [splitLeftmostMin_cons_D, dyckHeight_cons_D, minPrefixHeight_cons_D, ih]; omega

/-- Every strict prefix of `(splitLeftmostMin l).1` has height strictly above
`minPrefixHeight l`. -/
theorem lt_dyckHeight_take_splitLeftmostMin_fst (l : List DyckStep) {i : ℕ}
    (hi : i < (splitLeftmostMin l).1.length) :
    minPrefixHeight l < dyckHeight ((splitLeftmostMin l).1.take i) := by
  induction l generalizing i with | nil => simp at hi | cons s t ih => cases s with
    | U =>
      simp only [splitLeftmostMin_cons_U] at hi ⊢; split_ifs at hi ⊢ with h0
      · simp at hi
      · simp only [List.length_cons] at hi
        cases i with
        | zero => simp; omega
        | succ j =>
          have hj := ih (Nat.lt_of_succ_lt_succ hi)
          simp only [List.take_succ_cons, dyckHeight_cons_U, minPrefixHeight_cons_U]; omega
    | D =>
      have hm := minPrefixHeight_le_zero t
      simp only [splitLeftmostMin_cons_D, List.length_cons] at hi ⊢
      cases i with
      | zero => simp; omega
      | succ j =>
        have hj := ih (Nat.lt_of_succ_lt_succ hi)
        simp only [List.take_succ_cons, dyckHeight_cons_D, minPrefixHeight_cons_D]; omega

/-- The second factor `(splitLeftmostMin l).2` has nonnegative `minPrefixHeight`. -/
theorem zero_le_minPrefixHeight_splitLeftmostMin_snd (l : List DyckStep) :
    0 ≤ minPrefixHeight (splitLeftmostMin l).2 := by
  induction l with | nil => simp | cons s t ih => cases s with
    | U => simp only [splitLeftmostMin_cons_U]; split_ifs with h0
           · simp [h0]
           · exact ih
    | D => simpa using ih

/-- Uniqueness characterization of `splitLeftmostMin`: if `l = l₁ ++ l₂` where every strict
prefix of `l₁` lies strictly above `dyckHeight l₁` and `0 ≤ minPrefixHeight l₂`, then
`splitLeftmostMin l = (l₁, l₂)`. -/
theorem splitLeftmostMin_eq_of_spec {l l₁ l₂ : List DyckStep} (hl : l = l₁ ++ l₂)
    (h₁ : ∀ i < l₁.length, dyckHeight l₁ < dyckHeight (l₁.take i))
    (h₂ : 0 ≤ minPrefixHeight l₂) : splitLeftmostMin l = (l₁, l₂) := by
  have hm₁ : dyckHeight l₁ ≤ minPrefixHeight l₁ := le_minPrefixHeight_iff.mpr fun i ↦ by
    by_cases hi : i < l₁.length
    · exact (h₁ i hi).le
    · rw [List.take_of_length_le (by omega)]
  have hm₂ := minPrefixHeight_le_zero l₂
  have hmin : minPrefixHeight l = dyckHeight l₁ := by
    have := minPrefixHeight_le_dyckHeight l₁; rw [hl, minPrefixHeight_append]; omega
  have happ : (splitLeftmostMin l).1 ++ (splitLeftmostMin l).2 = l₁ ++ l₂ := by
    rw [splitLeftmostMin_append_eq, hl]
  have hlen : (splitLeftmostMin l).1.length = l₁.length := by
    rcases lt_trichotomy (splitLeftmostMin l).1.length l₁.length with hlt | heq | hgt
    · have ht := congrArg (fun x ↦ dyckHeight (x.take (splitLeftmostMin l).1.length)) happ
      rw [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_append_of_le_length hlt.le, dyckHeight_splitLeftmostMin_fst, hmin] at ht
      exact absurd ht (h₁ _ hlt).ne
    · exact heq
    · have ht := congrArg (fun x ↦ dyckHeight (x.take l₁.length)) happ
      rw [List.take_append_of_le_length hgt.le, List.take_append_of_le_length le_rfl,
        List.take_length] at ht
      have hstrict := lt_dyckHeight_take_splitLeftmostMin_fst l hgt
      rw [ht, hmin] at hstrict; exact absurd rfl hstrict.ne
  obtain ⟨e₁, e₂⟩ := List.append_inj happ hlen
  exact Prod.ext e₁ e₂

/-- Whenever `minPrefixHeight l < 0`, `(splitLeftmostMin l).1` ends with a down-step `D`. -/
theorem exists_eq_append_D_of_minPrefixHeight_lt_zero {l : List DyckStep}
    (hl : minPrefixHeight l < 0) : ∃ u : List DyckStep, (splitLeftmostMin l).1 = u ++ [D] := by
  induction l with | nil => simp at hl | cons s t ih => cases s with
    | U =>
      simp only [minPrefixHeight_cons_U] at hl
      have hnot : ¬(0 ≤ minPrefixHeight t + 1) := by omega
      obtain ⟨u, hu⟩ := ih (by omega); exact ⟨U :: u, by simp [hnot, hu]⟩
    | D =>
      by_cases ht : minPrefixHeight t < 0
      · obtain ⟨u, hu⟩ := ih ht; exact ⟨D :: u, by simp [hu]⟩
      · have ht0 : minPrefixHeight t = 0 := by have := minPrefixHeight_le_zero t; omega
        have hemp : (splitLeftmostMin t).1 = [] := by
          cases hfst : (splitLeftmostMin t).1 with
          | nil => rfl
          | cons a r =>
            have hlt := lt_dyckHeight_take_splitLeftmostMin_fst t (i := 0) (by simp [hfst])
            simp [ht0] at hlt
        exact ⟨[], by simp [hemp]⟩

/-- Splits `l : List DyckStep` at the last vertex attaining `minPrefixHeight l`. -/
def splitRightmostMin : List DyckStep → List DyckStep × List DyckStep
  | [] => ([], [])
  | U :: t =>
    if 0 < minPrefixHeight t + 1 then ([], U :: t)
    else let p := splitRightmostMin t; (U :: p.1, p.2)
  | D :: t => let p := splitRightmostMin t; (D :: p.1, p.2)

/-- Definitional characterization of `splitRightmostMin`. -/
theorem splitRightmostMin_def (l : List DyckStep) : splitRightmostMin l = match l with
    | [] => ([], [])
    | U :: t =>
      if 0 < minPrefixHeight t + 1 then ([], U :: t)
      else let p := splitRightmostMin t; (U :: p.1, p.2)
    | D :: t => let p := splitRightmostMin t; (D :: p.1, p.2) := by
  cases l with | nil => rfl | cons s _ => cases s <;> rfl

/-- `splitRightmostMin` on the empty list returns `([], [])`. -/
@[simp, grind =] theorem splitRightmostMin_nil : splitRightmostMin [] = ([], []) := rfl

/-- Recurrence for `splitRightmostMin` on `U :: t`. -/
@[simp, grind =] theorem splitRightmostMin_cons_U (t : List DyckStep) :
    splitRightmostMin (U :: t) = if 0 < minPrefixHeight t + 1 then ([], U :: t)
      else (U :: (splitRightmostMin t).1, (splitRightmostMin t).2) := rfl

/-- Recurrence for `splitRightmostMin` on `D :: t`. -/
@[simp, grind =] theorem splitRightmostMin_cons_D (t : List DyckStep) :
    splitRightmostMin (D :: t) = (D :: (splitRightmostMin t).1, (splitRightmostMin t).2) := rfl

/-- Concatenating the two parts of `splitRightmostMin l` recovers `l`. -/
@[simp, grind =] theorem splitRightmostMin_append_eq (l : List DyckStep) :
    (splitRightmostMin l).1 ++ (splitRightmostMin l).2 = l := by
  induction l with | nil => rfl | cons s t ih => cases s with
    | U => simp only [splitRightmostMin_cons_U]; split_ifs <;> simp [ih]
    | D => simp [ih]

/-- The first factor of `splitRightmostMin l` ends at height `minPrefixHeight l`. -/
@[simp, grind =] theorem dyckHeight_splitRightmostMin_fst (l : List DyckStep) :
    dyckHeight (splitRightmostMin l).1 = minPrefixHeight l := by
  induction l with | nil => rfl | cons s t ih => cases s with
    | U => simp only [splitRightmostMin_cons_U, minPrefixHeight_cons_U]; split_ifs <;> simp [ih] <;>
        omega
    | D =>
      have := minPrefixHeight_le_zero t
      simp only [splitRightmostMin_cons_D, dyckHeight_cons_D, minPrefixHeight_cons_D, ih]
      omega

/-- Every prefix of `(splitRightmostMin l).1` has height at least
`dyckHeight (splitRightmostMin l).1`. -/
theorem dyckHeight_le_minPrefixHeight_splitRightmostMin_fst (l : List DyckStep) :
    dyckHeight (splitRightmostMin l).1 ≤ minPrefixHeight (splitRightmostMin l).1 := by
  rw [dyckHeight_splitRightmostMin_fst, le_minPrefixHeight_iff]; intro i
  have happ := splitRightmostMin_append_eq l
  by_cases hi : i ≤ (splitRightmostMin l).1.length
  · rw [← List.take_append_of_le_length (l₂ := (splitRightmostMin l).2) hi, happ]
    exact minPrefixHeight_le_dyckHeight_take l i
  · rw [List.take_of_length_le (by omega), dyckHeight_splitRightmostMin_fst]

/-- Every nonempty prefix of `(splitRightmostMin l).2` has strictly positive height. -/
theorem pos_dyckHeight_take_splitRightmostMin_snd (l : List DyckStep) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ (splitRightmostMin l).2.length) :
    0 < dyckHeight ((splitRightmostMin l).2.take i) := by
  induction l generalizing i with | nil => simp at hi2; omega | cons s t ih => cases s with
    | U =>
      simp only [splitRightmostMin_cons_U] at hi2 ⊢; split_ifs at hi2 ⊢ with h0
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have := minPrefixHeight_le_dyckHeight_take t j
        simp only [List.take_succ_cons, dyckHeight_cons_U]; omega
      · exact ih hi1 hi2
    | D => exact ih hi1 hi2

/-- Uniqueness characterization of `splitRightmostMin`: if `l = l₁ ++ l₂` where
`dyckHeight l₁ ≤ minPrefixHeight l₁` and every nonempty prefix of `l₂` has strictly positive
height, then `splitRightmostMin l = (l₁, l₂)`. -/
theorem splitRightmostMin_eq_of_spec {l l₁ l₂ : List DyckStep} (hl : l = l₁ ++ l₂)
    (h₁ : dyckHeight l₁ ≤ minPrefixHeight l₁)
    (h₂ : ∀ i, 1 ≤ i → i ≤ l₂.length → 0 < dyckHeight (l₂.take i)) :
    splitRightmostMin l = (l₁, l₂) := by
  have hm₂ : 0 ≤ minPrefixHeight l₂ := le_minPrefixHeight_iff.mpr fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · by_cases hi : i ≤ l₂.length
      · exact (h₂ i (by omega) hi).le
      · rw [List.take_of_length_le (by omega)]
        rcases eq_or_ne l₂.length 0 with hlen0 | hlen0
        · rw [List.eq_nil_of_length_eq_zero hlen0]; simp
        · simpa using (h₂ l₂.length (by omega) le_rfl).le
  have hmin : minPrefixHeight l = dyckHeight l₁ := by
    have := minPrefixHeight_le_dyckHeight l₁; have := minPrefixHeight_le_zero l₂
    rw [hl, minPrefixHeight_append]; omega
  have happ : (splitRightmostMin l).1 ++ (splitRightmostMin l).2 = l₁ ++ l₂ := by
    rw [splitRightmostMin_append_eq, hl]
  have hlen : (splitRightmostMin l).1.length = l₁.length := by
    rcases lt_trichotomy (splitRightmostMin l).1.length l₁.length with hlt | heq | hgt
    · let k := l₁.length - (splitRightmostMin l).1.length
      have hk_le : k ≤ (splitRightmostMin l).2.length := by
        have := congrArg List.length happ; simp only [List.length_append] at this; omega
      have ht := congrArg (fun x ↦ dyckHeight (x.take l₁.length)) happ
      have hLHS : ((splitRightmostMin l).1 ++ (splitRightmostMin l).2).take l₁.length =
          (splitRightmostMin l).1 ++ (splitRightmostMin l).2.take k := by
        rw [show l₁.length = (splitRightmostMin l).1.length + k by omega, List.take_append,
          List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [hLHS, List.take_append_of_le_length le_rfl, List.take_length, dyckHeight_append,
        dyckHeight_splitRightmostMin_fst, hmin] at ht
      have hpos := pos_dyckHeight_take_splitRightmostMin_snd l (by omega : 1 ≤ k) hk_le; omega
    · exact heq
    · let k := (splitRightmostMin l).1.length - l₁.length
      have hk_le : k ≤ l₂.length := by
        have := congrArg List.length happ; simp only [List.length_append] at this; omega
      have ht := congrArg (fun x ↦ dyckHeight (x.take (splitRightmostMin l).1.length)) happ
      have hRHS : (l₁ ++ l₂).take (splitRightmostMin l).1.length = l₁ ++ l₂.take k := by
        rw [show (splitRightmostMin l).1.length = l₁.length + k by omega, List.take_append,
          List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [List.take_append_of_le_length le_rfl, List.take_length, hRHS, dyckHeight_append,
        dyckHeight_splitRightmostMin_fst, hmin] at ht
      have hpos := h₂ k (by omega) hk_le; omega
  obtain ⟨e₁, e₂⟩ := List.append_inj happ hlen
  exact Prod.ext e₁ e₂

/-- Whenever `minPrefixHeight l < dyckHeight l`, `(splitRightmostMin l).2` is nonempty. -/
theorem splitRightmostMin_snd_ne_nil_of_lt {l : List DyckStep}
    (hl : minPrefixHeight l < dyckHeight l) : (splitRightmostMin l).2 ≠ [] := by
  intro hemp; have happ := splitRightmostMin_append_eq l; rw [hemp, List.append_nil] at happ
  have hd := dyckHeight_splitRightmostMin_fst l; rw [happ] at hd; omega

/-- Whenever `(splitRightmostMin l).2` is nonempty, it begins with an up-step `U`. -/
theorem exists_splitRightmostMin_snd_eq_cons_U {l : List DyckStep}
    (hne : (splitRightmostMin l).2 ≠ []) :
    ∃ v : List DyckStep, (splitRightmostMin l).2 = U :: v := by
  cases hsnd : (splitRightmostMin l).2 with
  | nil => exact absurd hsnd hne
  | cons s v =>
    have hpos := pos_dyckHeight_take_splitRightmostMin_snd l (i := 1) le_rfl (by simp [hsnd])
    rw [hsnd] at hpos; cases s with | U => exact ⟨v, rfl⟩ | D => simp at hpos

private theorem markedFactor_dyck_props {τ α' α'' : List DyckStep}
    (hD : IsDyckList (α' ++ τ ++ α'')) :
    minPrefixHeight α' = 0 ∧ minPrefixHeight α'' = dyckHeight α'' ∧
      dyckHeight α' + dyckHeight τ + dyckHeight α'' = 0 := by
  obtain ⟨hh, hm⟩ := isDyckList_iff_minPrefixHeight.mp hD
  simp only [dyckHeight_append, minPrefixHeight_append] at hh hm
  have := minPrefixHeight_le_zero α'; have := minPrefixHeight_le_dyckHeight α''
  exact ⟨by omega, by omega, hh⟩

private theorem markedFactor_isDyckList_of_mirror {h₀ : ℕ} {τ u v : List DyckStep}
    (hτ : 0 ≤ (h₀ : ℤ) + minPrefixHeight τ) (hu : minPrefixHeight u = dyckHeight u)
    (hv : minPrefixHeight v = 0) (hh : dyckHeight u + dyckHeight v = dyckHeight τ)
    (hle : dyckHeight u ≤ -(h₀ : ℤ)) :
    IsDyckList (mirrorList u ++ τ ++ mirrorList v) ∧ (h₀ : ℤ) ≤ dyckHeight (mirrorList u) := by
  refine ⟨isDyckList_iff_minPrefixHeight.mpr ⟨?_, ?_⟩, by rw [dyckHeight_mirrorList]; omega⟩
  · simp only [dyckHeight_append, dyckHeight_mirrorList]; omega
  · simp only [minPrefixHeight_append, minPrefixHeight_mirrorList, dyckHeight_append,
      dyckHeight_mirrorList]; omega

/-- Master leftmost-minimum mirror-factor equivalence: pairs `(α', α'')` of total length `m` such
that `α' ++ τ ++ α''` is a Dyck list with `(h₀ : ℤ) ≤ dyckHeight α'` correspond bijectively via
`(α', α'') ↦ mirrorList α' ++ [D] ++ mirrorList α''` to step paths in
`StepPath (m + 1) (dyckHeight τ - 1)` with `minPrefixHeight ≤ -(h₀ : ℤ) - 1`. -/
def markedFactorLeftmostMinEquiv (m h₀ : ℕ) (τ : List DyckStep)
    (hτ : 0 ≤ (h₀ : ℤ) + minPrefixHeight τ) :
    {p : List DyckStep × List DyckStep //
      p.1.length + p.2.length = m ∧ IsDyckList (p.1 ++ τ ++ p.2) ∧ (h₀ : ℤ) ≤ dyckHeight p.1} ≃
      {w : StepPath (m + 1) (dyckHeight τ - 1) // minPrefixHeight w.val ≤ -(h₀ : ℤ) - 1} where
  toFun p := ⟨⟨mirrorList p.val.1 ++ [D] ++ mirrorList p.val.2,
    by have := p.property.1
       simp only [List.length_append, List.length_singleton, mirrorList_length]
       omega,
    by obtain ⟨_, _, hsum⟩ := markedFactor_dyck_props p.property.2.1
       simp only [dyckHeight_append, dyckHeight_mirrorList, dyckHeight_cons_D, dyckHeight_nil]
       omega⟩,
    by dsimp only
       obtain ⟨hm1, hm2, _⟩ := markedFactor_dyck_props p.property.2.1
       simp only [minPrefixHeight_append, minPrefixHeight_mirrorList, minPrefixHeight_cons_D,
         minPrefixHeight_nil, dyckHeight_append, dyckHeight_mirrorList, dyckHeight_cons_D,
         dyckHeight_nil]
       have := p.property.2.2; omega⟩
  invFun w := ⟨(mirrorList (splitLeftmostMin w.val.val).1.dropLast,
      mirrorList (splitLeftmostMin w.val.val).2), by
    dsimp only
    obtain ⟨u, hu⟩ := exists_eq_append_D_of_minPrefixHeight_lt_zero (l := w.val.val)
      (by have := w.property; omega)
    have hdrop : (splitLeftmostMin w.val.val).1.dropLast = u := by rw [hu, List.dropLast_concat]
    have happ : u ++ [D] ++ (splitLeftmostMin w.val.val).2 = w.val.val := by
      have := splitLeftmostMin_append_eq w.val.val; simpa [hu, List.append_assoc] using this
    have hfst : dyckHeight u - 1 = minPrefixHeight w.val.val := by
      have := dyckHeight_splitLeftmostMin_fst w.val.val
      rw [hu, dyckHeight_append] at this; simp at this; omega
    have hu_min : minPrefixHeight u = dyckHeight u := by
      refine le_antisymm (minPrefixHeight_le_dyckHeight u) (le_minPrefixHeight_iff.mpr fun i ↦ ?_)
      by_cases hi : i ≤ u.length
      · have hlt := lt_dyckHeight_take_splitLeftmostMin_fst w.val.val (i := i)
          (by simp [hu]; omega)
        rw [hu, List.take_append_of_le_length hi] at hlt; omega
      · rw [List.take_of_length_le (by omega)]
    have hv_min : minPrefixHeight (splitLeftmostMin w.val.val).2 = 0 :=
      le_antisymm (minPrefixHeight_le_zero _)
        (zero_le_minPrefixHeight_splitLeftmostMin_snd w.val.val)
    have htot : dyckHeight u + dyckHeight (splitLeftmostMin w.val.val).2 = dyckHeight τ := by
      have := w.val.property.2; rw [← happ] at this
      simp only [dyckHeight_append, dyckHeight_cons_D, dyckHeight_nil] at this; omega
    have hlen : (mirrorList u).length + (mirrorList (splitLeftmostMin w.val.val).2).length = m := by
      have := w.val.property.1; rw [← happ] at this
      simp only [mirrorList_length, List.length_append, List.length_singleton] at this ⊢; omega
    rw [hdrop]
    exact ⟨hlen, markedFactor_isDyckList_of_mirror hτ hu_min hv_min htot
      (by have := w.property; omega)⟩⟩
  left_inv p := by
    obtain ⟨hm1, hm2, _⟩ := markedFactor_dyck_props p.property.2.1
    have hspec : splitLeftmostMin (mirrorList p.val.1 ++ [D] ++ mirrorList p.val.2) =
        (mirrorList p.val.1 ++ [D], mirrorList p.val.2) := by
      refine splitLeftmostMin_eq_of_spec rfl (fun i hi ↦ ?_) ?_
      · simp only [List.length_append, List.length_singleton] at hi
        rw [List.take_append_of_le_length (by omega), dyckHeight_append, dyckHeight_mirrorList]
        have hle := minPrefixHeight_le_dyckHeight_take (mirrorList p.val.1) i
        rw [minPrefixHeight_mirrorList, hm1] at hle
        simp only [dyckHeight_cons_D, dyckHeight_nil]; omega
      · rw [minPrefixHeight_mirrorList, hm2, sub_self]
    apply Subtype.ext; dsimp only; rw [hspec]; simp
  right_inv w := by
    obtain ⟨u, hu⟩ := exists_eq_append_D_of_minPrefixHeight_lt_zero (l := w.val.val)
      (by have := w.property; omega)
    apply Subtype.ext; apply Subtype.ext; dsimp only
    have happ := splitLeftmostMin_append_eq w.val.val
    rw [hu, List.dropLast_concat, mirrorList_mirrorList, mirrorList_mirrorList]
    simpa [hu, List.append_assoc] using happ

/-- Forward step-list formula for `markedFactorLeftmostMinEquiv`. -/
@[simp, grind =] theorem coe_markedFactorLeftmostMinEquiv_apply (m h₀ : ℕ) (τ : List DyckStep)
    (hτ : 0 ≤ (h₀ : ℤ) + minPrefixHeight τ)
    (p : {p : List DyckStep × List DyckStep //
      p.1.length + p.2.length = m ∧ IsDyckList (p.1 ++ τ ++ p.2) ∧ (h₀ : ℤ) ≤ dyckHeight p.1}) :
    (markedFactorLeftmostMinEquiv m h₀ τ hτ p).val.val =
      mirrorList p.val.1 ++ [D] ++ mirrorList p.val.2 := rfl

/-- Inverse pair formula for `markedFactorLeftmostMinEquiv`. -/
@[simp, grind =] theorem markedFactorLeftmostMinEquiv_symm_apply_val (m h₀ : ℕ) (τ : List DyckStep)
    (hτ : 0 ≤ (h₀ : ℤ) + minPrefixHeight τ)
    (w : {w : StepPath (m + 1) (dyckHeight τ - 1) // minPrefixHeight w.val ≤ -(h₀ : ℤ) - 1}) :
    ((markedFactorLeftmostMinEquiv m h₀ τ hτ).symm w).val =
      (mirrorList (splitLeftmostMin w.val.val).1.dropLast,
        mirrorList (splitLeftmostMin w.val.val).2) := rfl

/-- Master rightmost-minimum mirror-factor equivalence: pairs `(α', α'')` of total length `m` such
that `α' ++ τ ++ α''` is a Dyck list with `(h₀ : ℤ) ≤ dyckHeight α'` correspond bijectively via
`(α', α'') ↦ mirrorList α' ++ [U] ++ mirrorList α''` to step paths in
`StepPath (m + 1) (dyckHeight τ + 1)` with `minPrefixHeight ≤ -(h₀ : ℤ)`. -/
def markedFactorRightmostMinEquiv (m h₀ : ℕ) (τ : List DyckStep)
    (hτ : 0 ≤ (h₀ : ℤ) + minPrefixHeight τ) :
    {p : List DyckStep × List DyckStep //
      p.1.length + p.2.length = m ∧ IsDyckList (p.1 ++ τ ++ p.2) ∧ (h₀ : ℤ) ≤ dyckHeight p.1} ≃
      {w : StepPath (m + 1) (dyckHeight τ + 1) // minPrefixHeight w.val ≤ -(h₀ : ℤ)} where
  toFun p := ⟨⟨mirrorList p.val.1 ++ [U] ++ mirrorList p.val.2,
    by have := p.property.1
       simp only [List.length_append, List.length_singleton, mirrorList_length]
       omega,
    by obtain ⟨_, _, hsum⟩ := markedFactor_dyck_props p.property.2.1
       simp only [dyckHeight_append, dyckHeight_mirrorList, dyckHeight_cons_U, dyckHeight_nil]
       omega⟩,
    by dsimp only
       obtain ⟨hm1, hm2, _⟩ := markedFactor_dyck_props p.property.2.1
       simp only [minPrefixHeight_append, minPrefixHeight_mirrorList, minPrefixHeight_cons_U,
         minPrefixHeight_nil, dyckHeight_append, dyckHeight_mirrorList, dyckHeight_cons_U,
         dyckHeight_nil]
       have := p.property.2.2; omega⟩
  invFun w := ⟨(mirrorList (splitRightmostMin w.val.val).1,
      mirrorList (splitRightmostMin w.val.val).2.tail), by
    dsimp only
    have hlt_h : minPrefixHeight w.val.val < dyckHeight w.val.val := by
      have := minPrefixHeight_le_dyckHeight τ; have := w.property; have := w.val.property.2; omega
    obtain ⟨v, hv⟩ := exists_splitRightmostMin_snd_eq_cons_U
      (splitRightmostMin_snd_ne_nil_of_lt hlt_h)
    have htail : (splitRightmostMin w.val.val).2.tail = v := by rw [hv, List.tail_cons]
    have happ : (splitRightmostMin w.val.val).1 ++ [U] ++ v = w.val.val := by
      have := splitRightmostMin_append_eq w.val.val; simpa [hv, List.append_assoc] using this
    have hu_min : minPrefixHeight (splitRightmostMin w.val.val).1 =
        dyckHeight (splitRightmostMin w.val.val).1 :=
      le_antisymm (minPrefixHeight_le_dyckHeight _)
        (dyckHeight_le_minPrefixHeight_splitRightmostMin_fst w.val.val)
    have hv_min : minPrefixHeight v = 0 := by
      refine le_antisymm (minPrefixHeight_le_zero v) (le_minPrefixHeight_iff.mpr fun j ↦ ?_)
      by_cases hj : j ≤ v.length
      · have hpos := pos_dyckHeight_take_splitRightmostMin_snd w.val.val (i := j + 1) (by omega)
          (by simp [hv]; omega)
        rw [hv, List.take_succ_cons, dyckHeight_cons_U] at hpos; omega
      · rw [List.take_of_length_le (by omega)]
        have hpos := pos_dyckHeight_take_splitRightmostMin_snd w.val.val (i := v.length + 1)
          (by omega) (by simp [hv])
        rw [hv, List.take_succ_cons, List.take_length, dyckHeight_cons_U] at hpos; omega
    have htot : dyckHeight (splitRightmostMin w.val.val).1 + dyckHeight v = dyckHeight τ := by
      have := w.val.property.2; rw [← happ] at this
      simp only [dyckHeight_append, dyckHeight_cons_U, dyckHeight_nil] at this; omega
    have hlen :
        (mirrorList (splitRightmostMin w.val.val).1).length + (mirrorList v).length = m := by
      have := w.val.property.1; rw [← happ] at this
      simp only [mirrorList_length, List.length_append, List.length_singleton] at this ⊢; omega
    rw [htail]
    exact ⟨hlen, markedFactor_isDyckList_of_mirror hτ hu_min hv_min htot (by
      have := dyckHeight_splitRightmostMin_fst w.val.val; have := w.property; omega)⟩⟩
  left_inv p := by
    obtain ⟨hm1, hm2, _⟩ := markedFactor_dyck_props p.property.2.1
    have hspec : splitRightmostMin (mirrorList p.val.1 ++ [U] ++ mirrorList p.val.2) =
        (mirrorList p.val.1, U :: mirrorList p.val.2) := by
      refine splitRightmostMin_eq_of_spec (by simp [List.append_assoc]) ?_ fun i hi1 hi2 ↦ ?_
      · rw [minPrefixHeight_mirrorList, dyckHeight_mirrorList, hm1]; omega
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hle := minPrefixHeight_le_dyckHeight_take (mirrorList p.val.2) j
        rw [minPrefixHeight_mirrorList, hm2, sub_self] at hle
        simp only [List.take_succ_cons, dyckHeight_cons_U]; omega
    apply Subtype.ext; dsimp only; rw [hspec]; simp
  right_inv w := by
    have hlt_h : minPrefixHeight w.val.val < dyckHeight w.val.val := by
      have := minPrefixHeight_le_dyckHeight τ; have := w.property; have := w.val.property.2; omega
    obtain ⟨v, hv⟩ := exists_splitRightmostMin_snd_eq_cons_U
      (splitRightmostMin_snd_ne_nil_of_lt hlt_h)
    apply Subtype.ext; apply Subtype.ext; dsimp only
    have happ := splitRightmostMin_append_eq w.val.val
    rw [hv, List.tail_cons, mirrorList_mirrorList, mirrorList_mirrorList]
    simpa [hv, List.append_assoc] using happ

/-- Forward step-list formula for `markedFactorRightmostMinEquiv`. -/
@[simp, grind =] theorem coe_markedFactorRightmostMinEquiv_apply (m h₀ : ℕ) (τ : List DyckStep)
    (hτ : 0 ≤ (h₀ : ℤ) + minPrefixHeight τ)
    (p : {p : List DyckStep × List DyckStep //
      p.1.length + p.2.length = m ∧ IsDyckList (p.1 ++ τ ++ p.2) ∧ (h₀ : ℤ) ≤ dyckHeight p.1}) :
    (markedFactorRightmostMinEquiv m h₀ τ hτ p).val.val =
      mirrorList p.val.1 ++ [U] ++ mirrorList p.val.2 := rfl

/-- Inverse pair formula for `markedFactorRightmostMinEquiv`. -/
@[simp, grind =] theorem markedFactorRightmostMinEquiv_symm_apply_val (m h₀ : ℕ) (τ : List DyckStep)
    (hτ : 0 ≤ (h₀ : ℤ) + minPrefixHeight τ)
    (w : {w : StepPath (m + 1) (dyckHeight τ + 1) // minPrefixHeight w.val ≤ -(h₀ : ℤ)}) :
    ((markedFactorRightmostMinEquiv m h₀ τ hτ).symm w).val =
      (mirrorList (splitRightmostMin w.val.val).1,
        mirrorList (splitRightmostMin w.val.val).2.tail) := rfl

/-! ### André's Reflection Principle -/

/-- Auxiliary step-reflection recursion starting at current height `h`: once `h = c`, flips all
remaining steps via `PaperLib.DyckStep.flip`. -/
def reflectFrom (h c : ℤ) : List DyckStep → List DyckStep
  | [] => []
  | U :: t =>
    if h = c then D :: t.map PaperLib.DyckStep.flip else U :: reflectFrom (h + 1) c t
  | D :: t =>
    if h = c then U :: t.map PaperLib.DyckStep.flip else D :: reflectFrom (h - 1) c t

/-- Definitional characterization of `reflectFrom`. -/
theorem reflectFrom_def (h c : ℤ) (l : List DyckStep) : reflectFrom h c l = match l with
    | [] => []
    | U :: t =>
      if h = c then D :: t.map PaperLib.DyckStep.flip else U :: reflectFrom (h + 1) c t
    | D :: t =>
      if h = c then U :: t.map PaperLib.DyckStep.flip else D :: reflectFrom (h - 1) c t := by
  cases l with | nil => rfl | cons s _ => cases s <;> rfl

/-- `reflectFrom` on the empty list returns `[]`. -/
@[simp, grind =] theorem reflectFrom_nil (h c : ℤ) : reflectFrom h c [] = [] := rfl

/-- Recurrence for `reflectFrom` on `U :: t`. -/
@[simp, grind =] theorem reflectFrom_cons_U (h c : ℤ) (t : List DyckStep) :
    reflectFrom h c (U :: t) =
      if h = c then D :: t.map PaperLib.DyckStep.flip else U :: reflectFrom (h + 1) c t := rfl

/-- Recurrence for `reflectFrom` on `D :: t`. -/
@[simp, grind =] theorem reflectFrom_cons_D (h c : ℤ) (t : List DyckStep) :
    reflectFrom h c (D :: t) =
      if h = c then U :: t.map PaperLib.DyckStep.flip else D :: reflectFrom (h - 1) c t := rfl

private theorem reflectFrom_self (c : ℤ) (l : List DyckStep) :
    reflectFrom c c l = l.map PaperLib.DyckStep.flip := by
  cases l with | nil => rfl | cons s _ => cases s <;> simp

private theorem reflectFrom_length (h c : ℤ) (l : List DyckStep) :
    (reflectFrom h c l).length = l.length := by
  induction l generalizing h with | nil => rfl | cons s _ ih =>
    cases s <;> simp only [reflectFrom_cons_U, reflectFrom_cons_D] <;> split_ifs <;> simp [ih]

private theorem reflectFrom_involutive (h c : ℤ) (l : List DyckStep) :
    reflectFrom h c (reflectFrom h c l) = l := by
  induction l generalizing h with | nil => rfl | cons s t ih =>
    by_cases hhc : h = c
    · subst hhc; rw [reflectFrom_self, reflectFrom_self, map_flip_involutive]
    · cases s <;> simp [hhc, ih]

private theorem reflectFrom_map_flip (h c : ℤ) (l : List DyckStep) :
    reflectFrom h c (l.map PaperLib.DyckStep.flip) =
      (reflectFrom (-h) (-c) l).map PaperLib.DyckStep.flip := by
  induction l generalizing h with | nil => rfl | cons s t ih =>
    by_cases hhc : h = c
    · subst hhc; rw [reflectFrom_self, reflectFrom_self]
    · have hneg : -h ≠ -c := by omega
      cases s with
      | U => simp only [List.map_cons, PaperLib.DyckStep.flip_U, reflectFrom_cons_D,
               reflectFrom_cons_U, hhc, hneg, ↓reduceIte, ih, show -(h - 1) = -h + 1 by omega]
      | D => simp only [List.map_cons, PaperLib.DyckStep.flip_D, reflectFrom_cons_U,
               reflectFrom_cons_D, hhc, hneg, ↓reduceIte, ih, show -(h + 1) = -h - 1 by omega]

private theorem dyckHeight_reflectFrom_of_le {h c : ℤ} {l : List DyckStep} (hc : c ≤ h)
    (hmin : h + minPrefixHeight l ≤ c) :
    dyckHeight (reflectFrom h c l) = 2 * (c - h) - dyckHeight l := by
  induction l generalizing h with | nil => simp at hmin ⊢; omega | cons s t ih =>
    by_cases hhc : h = c
    · subst hhc; rw [reflectFrom_self, dyckHeight_map_flip]; omega
    · cases s with
      | U => simp only [minPrefixHeight_cons_U] at hmin
             have hi := ih (h := h + 1) (by omega) (by omega)
             simp only [reflectFrom_cons_U, hhc, ↓reduceIte, dyckHeight_cons_U, hi]; omega
      | D => simp only [minPrefixHeight_cons_D] at hmin
             have hi := ih (h := h - 1) (by omega) (by omega)
             simp only [reflectFrom_cons_D, hhc, ↓reduceIte, dyckHeight_cons_D, hi]; omega

private theorem minPrefixHeight_reflectFrom_le {h c : ℤ} {l : List DyckStep} (hc : c ≤ h)
    (hmin : h + minPrefixHeight l ≤ c) :
    h + minPrefixHeight (reflectFrom h c l) ≤ c := by
  induction l generalizing h with | nil => simp at hmin ⊢; omega | cons s t ih =>
    by_cases hhc : h = c
    · subst hhc; have := minPrefixHeight_le_zero (reflectFrom h h (s :: t)); omega
    · cases s with
      | U => simp only [minPrefixHeight_cons_U] at hmin
             have := ih (h := h + 1) (by omega) (by omega)
             simp only [reflectFrom_cons_U, hhc, ↓reduceIte, minPrefixHeight_cons_U]; omega
      | D => simp only [minPrefixHeight_cons_D] at hmin
             have := ih (h := h - 1) (by omega) (by omega)
             simp only [reflectFrom_cons_D, hhc, ↓reduceIte, minPrefixHeight_cons_D]; omega

/-- Reflects all steps of `l` strictly after the first vertex at which prefix height hits `c`. -/
def reflectAfterHit (c : ℤ) (l : List DyckStep) : List DyckStep := reflectFrom 0 c l

/-- Definitional characterization of `reflectAfterHit`. -/
theorem reflectAfterHit_def (c : ℤ) (l : List DyckStep) :
    reflectAfterHit c l = reflectFrom 0 c l := rfl

/-- `reflectAfterHit c` preserves list length. -/
@[simp, grind =] theorem reflectAfterHit_length (c : ℤ) (l : List DyckStep) :
    (reflectAfterHit c l).length = l.length := reflectFrom_length 0 c l

/-- Applying `reflectAfterHit c` twice returns the original step list. -/
@[simp, grind =] theorem reflectAfterHit_involutive (c : ℤ) (l : List DyckStep) :
    reflectAfterHit c (reflectAfterHit c l) = l := reflectFrom_involutive 0 c l

/-- `reflectAfterHit c` is an involution on `List DyckStep`. -/
theorem involutive_reflectAfterHit (c : ℤ) : Function.Involutive (reflectAfterHit c) :=
  reflectAfterHit_involutive c

/-- Step flipping conjugates `reflectAfterHit c` into `reflectAfterHit (-c)`. -/
theorem reflectAfterHit_map_flip (c : ℤ) (l : List DyckStep) :
    reflectAfterHit c (l.map PaperLib.DyckStep.flip) =
      (reflectAfterHit (-c) l).map PaperLib.DyckStep.flip := by
  simpa [reflectAfterHit_def] using reflectFrom_map_flip 0 c l

/-- If `c ≤ 0` and `minPrefixHeight l ≤ c`, reflecting `l` after hitting `c` sends total height
`dyckHeight l` to `2 * c - dyckHeight l`. -/
theorem dyckHeight_reflectAfterHit_of_minPrefixHeight_le {c : ℤ} {l : List DyckStep} (hc : c ≤ 0)
    (hmin : minPrefixHeight l ≤ c) :
    dyckHeight (reflectAfterHit c l) = 2 * c - dyckHeight l := by
  have h := dyckHeight_reflectFrom_of_le hc (by simpa using hmin)
  rw [reflectAfterHit_def, h]; omega

/-- If `c ≤ 0` and `minPrefixHeight l ≤ c`, then `reflectAfterHit c l` also hits `c`. -/
theorem minPrefixHeight_reflectAfterHit_le {c : ℤ} {l : List DyckStep} (hc : c ≤ 0)
    (hmin : minPrefixHeight l ≤ c) : minPrefixHeight (reflectAfterHit c l) ≤ c := by
  simpa [reflectAfterHit_def] using minPrefixHeight_reflectFrom_le hc (by simpa using hmin)

/-- If `0 ≤ c` and `c ≤ maxPrefixHeight l`, reflecting `l` after hitting `c` sends total height
`dyckHeight l` to `2 * c - dyckHeight l`. -/
theorem dyckHeight_reflectAfterHit_of_le_maxPrefixHeight {c : ℤ} {l : List DyckStep} (hc : 0 ≤ c)
    (hmax : c ≤ maxPrefixHeight l) :
    dyckHeight (reflectAfterHit c l) = 2 * c - dyckHeight l := by
  have h := dyckHeight_reflectAfterHit_of_minPrefixHeight_le (c := -c)
    (l := l.map PaperLib.DyckStep.flip) (by omega) (by rw [minPrefixHeight_map_flip]; omega)
  rw [reflectAfterHit_map_flip, neg_neg, dyckHeight_map_flip, dyckHeight_map_flip] at h; omega

/-- If `0 ≤ c` and `c ≤ maxPrefixHeight l`, then `reflectAfterHit c l` also hits `c`. -/
theorem le_maxPrefixHeight_reflectAfterHit {c : ℤ} {l : List DyckStep} (hc : 0 ≤ c)
    (hmax : c ≤ maxPrefixHeight l) : c ≤ maxPrefixHeight (reflectAfterHit c l) := by
  have h := minPrefixHeight_reflectAfterHit_le (c := -c) (l := l.map PaperLib.DyckStep.flip)
    (by omega) (by rw [minPrefixHeight_map_flip]; omega)
  rw [reflectAfterHit_map_flip, neg_neg, minPrefixHeight_map_flip] at h; omega

/-- **André's Lower Reflection Equivalence**: for `c ≤ 0` and `c ≤ b`, step paths of length `a`
ending at `b` that visit `{y ≤ c}` correspond bijectively via `reflectAfterHit c` to unrestricted
step paths in `StepPath a (2 * c - b)`. -/
def reflectBelowEquiv (a : ℕ) (b c : ℤ) (hc : c ≤ 0) (hcb : c ≤ b) :
    {p : StepPath a b // minPrefixHeight p.val ≤ c} ≃ StepPath a (2 * c - b) where
  toFun p := ⟨reflectAfterHit c p.val.val, by rw [reflectAfterHit_length, p.val.property.1],
    by rw [dyckHeight_reflectAfterHit_of_minPrefixHeight_le hc p.property, p.val.property.2]⟩
  invFun q := ⟨⟨reflectAfterHit c q.val, by rw [reflectAfterHit_length, q.property.1], by
      have hq : minPrefixHeight q.val ≤ c := by
        have := minPrefixHeight_le_dyckHeight q.val; rw [q.property.2] at this; omega
      rw [dyckHeight_reflectAfterHit_of_minPrefixHeight_le hc hq, q.property.2]; omega⟩, by
    dsimp only; refine minPrefixHeight_reflectAfterHit_le hc ?_
    have := minPrefixHeight_le_dyckHeight q.val; rw [q.property.2] at this; omega⟩
  left_inv p := Subtype.ext (Subtype.ext (reflectAfterHit_involutive c p.val.val))
  right_inv q := Subtype.ext (reflectAfterHit_involutive c q.val)

/-- Forward underlying-list formula for `reflectBelowEquiv`. -/
@[simp, grind =] theorem coe_reflectBelowEquiv_apply (a : ℕ) (b c : ℤ) (hc : c ≤ 0) (hcb : c ≤ b)
    (p : {p : StepPath a b // minPrefixHeight p.val ≤ c}) :
    (reflectBelowEquiv a b c hc hcb p).val = reflectAfterHit c p.val.val := rfl

/-- Inverse underlying-list formula for `reflectBelowEquiv`. -/
@[simp, grind =] theorem coe_reflectBelowEquiv_symm_apply (a : ℕ) (b c : ℤ) (hc : c ≤ 0)
    (hcb : c ≤ b) (q : StepPath a (2 * c - b)) :
    ((reflectBelowEquiv a b c hc hcb).symm q).val.val = reflectAfterHit c q.val := rfl

/-- **André's Upper Reflection Equivalence**: for `0 ≤ c` and `b ≤ c`, step paths of length `a`
ending at `b` that visit `{y ≥ c}` correspond bijectively via `reflectAfterHit c` to unrestricted
step paths in `StepPath a (2 * c - b)`. -/
def reflectAboveEquiv (a : ℕ) (b c : ℤ) (hc : 0 ≤ c) (hbc : b ≤ c) :
    {p : StepPath a b // c ≤ maxPrefixHeight p.val} ≃ StepPath a (2 * c - b) where
  toFun p := ⟨reflectAfterHit c p.val.val, by rw [reflectAfterHit_length, p.val.property.1],
    by rw [dyckHeight_reflectAfterHit_of_le_maxPrefixHeight hc p.property, p.val.property.2]⟩
  invFun q := ⟨⟨reflectAfterHit c q.val, by rw [reflectAfterHit_length, q.property.1], by
      have hq : c ≤ maxPrefixHeight q.val := by
        have := dyckHeight_le_maxPrefixHeight q.val; rw [q.property.2] at this; omega
      rw [dyckHeight_reflectAfterHit_of_le_maxPrefixHeight hc hq, q.property.2]; omega⟩, by
    dsimp only; refine le_maxPrefixHeight_reflectAfterHit hc ?_
    have := dyckHeight_le_maxPrefixHeight q.val; rw [q.property.2] at this; omega⟩
  left_inv p := Subtype.ext (Subtype.ext (reflectAfterHit_involutive c p.val.val))
  right_inv q := Subtype.ext (reflectAfterHit_involutive c q.val)

/-- Forward underlying-list formula for `reflectAboveEquiv`. -/
@[simp, grind =] theorem coe_reflectAboveEquiv_apply (a : ℕ) (b c : ℤ) (hc : 0 ≤ c) (hbc : b ≤ c)
    (p : {p : StepPath a b // c ≤ maxPrefixHeight p.val}) :
    (reflectAboveEquiv a b c hc hbc p).val = reflectAfterHit c p.val.val := rfl

/-- Inverse underlying-list formula for `reflectAboveEquiv`. -/
@[simp, grind =] theorem coe_reflectAboveEquiv_symm_apply (a : ℕ) (b c : ℤ) (hc : 0 ≤ c)
    (hbc : b ≤ c) (q : StepPath a (2 * c - b)) :
    ((reflectAboveEquiv a b c hc hbc).symm q).val.val = reflectAfterHit c q.val := rfl

/-- Number of step paths in `StepPath a b` visiting `{y ≤ c}` (`c ≤ 0`, `c ≤ b`) equals
`Fintype.card (StepPath a (2 * c - b))`. -/
theorem card_stepPath_minPrefixHeight_le {a : ℕ} {b c : ℤ} (hc : c ≤ 0) (hcb : c ≤ b) :
    Fintype.card {p : StepPath a b // minPrefixHeight p.val ≤ c} =
      Fintype.card (StepPath a (2 * c - b)) :=
  Fintype.card_congr (reflectBelowEquiv a b c hc hcb)

/-- Reflected-endpoint step-path count is at most `Fintype.card (StepPath a b)` when `c ≤ 0` and
`c ≤ b`. -/
theorem card_stepPath_le_of_reflectBelow {a : ℕ} {b c : ℤ} (hc : c ≤ 0) (hcb : c ≤ b) :
    Fintype.card (StepPath a (2 * c - b)) ≤ Fintype.card (StepPath a b) := by
  rw [← card_stepPath_minPrefixHeight_le hc hcb]; exact Fintype.card_subtype_le _

/-- **André's Strict Lower Ballot Formula**: for `c < 0` and `c < b`, the number of step paths in
`StepPath a b` staying strictly above `y = c` equals
`Fintype.card (StepPath a b) - Fintype.card (StepPath a (2 * c - b))`. -/
theorem card_stepPath_lt_minPrefixHeight {a : ℕ} {b c : ℤ} (hc : c < 0) (hcb : c < b) :
    Fintype.card {p : StepPath a b // c < minPrefixHeight p.val} =
      Fintype.card (StepPath a b) - Fintype.card (StepPath a (2 * c - b)) := by
  have heq : Fintype.card {p : StepPath a b // c < minPrefixHeight p.val} =
      Fintype.card {p : StepPath a b // ¬ minPrefixHeight p.val ≤ c} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_le.symm)
  rw [heq, Fintype.card_subtype_compl, card_stepPath_minPrefixHeight_le hc.le hcb.le]

/-- Weak lower ballot formula: for `c ≤ 0` and `c ≤ b`, the number of step paths in `StepPath a b`
staying weakly above `y = c` equals
`Fintype.card (StepPath a b) - Fintype.card (StepPath a (2 * c - 2 - b))`. -/
theorem card_stepPath_le_minPrefixHeight {a : ℕ} {b c : ℤ} (hc : c ≤ 0) (hcb : c ≤ b) :
    Fintype.card {p : StepPath a b // c ≤ minPrefixHeight p.val} =
      Fintype.card (StepPath a b) - Fintype.card (StepPath a (2 * c - 2 - b)) := by
  have heq : Fintype.card {p : StepPath a b // c ≤ minPrefixHeight p.val} =
      Fintype.card {p : StepPath a b // c - 1 < minPrefixHeight p.val} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩)
  rw [heq, card_stepPath_lt_minPrefixHeight (by omega) (by omega),
    show 2 * (c - 1) - b = 2 * c - 2 - b by omega]

/-- Number of step paths in `StepPath a b` visiting `{y ≥ c}` (`0 ≤ c`, `b ≤ c`) equals
`Fintype.card (StepPath a (2 * c - b))`. -/
theorem card_stepPath_le_maxPrefixHeight {a : ℕ} {b c : ℤ} (hc : 0 ≤ c) (hbc : b ≤ c) :
    Fintype.card {p : StepPath a b // c ≤ maxPrefixHeight p.val} =
      Fintype.card (StepPath a (2 * c - b)) :=
  Fintype.card_congr (reflectAboveEquiv a b c hc hbc)

/-- Reflected-endpoint step-path count is at most `Fintype.card (StepPath a b)` when `0 ≤ c` and
`b ≤ c`. -/
theorem card_stepPath_le_of_reflectAbove {a : ℕ} {b c : ℤ} (hc : 0 ≤ c) (hbc : b ≤ c) :
    Fintype.card (StepPath a (2 * c - b)) ≤ Fintype.card (StepPath a b) := by
  rw [← card_stepPath_le_maxPrefixHeight hc hbc]; exact Fintype.card_subtype_le _

/-- **André's Strict Upper Ballot Formula**: for `0 < c` and `b < c`, the number of step paths in
`StepPath a b` staying strictly below `y = c` equals
`Fintype.card (StepPath a b) - Fintype.card (StepPath a (2 * c - b))`. -/
theorem card_stepPath_maxPrefixHeight_lt {a : ℕ} {b c : ℤ} (hc : 0 < c) (hbc : b < c) :
    Fintype.card {p : StepPath a b // maxPrefixHeight p.val < c} =
      Fintype.card (StepPath a b) - Fintype.card (StepPath a (2 * c - b)) := by
  have heq : Fintype.card {p : StepPath a b // maxPrefixHeight p.val < c} =
      Fintype.card {p : StepPath a b // ¬ c ≤ maxPrefixHeight p.val} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_le.symm)
  rw [heq, Fintype.card_subtype_compl, card_stepPath_le_maxPrefixHeight hc.le hbc.le]

/-- Weak upper ballot formula: for `0 ≤ c` and `b ≤ c`, the number of step paths in `StepPath a b`
staying weakly below `y = c` equals
`Fintype.card (StepPath a b) - Fintype.card (StepPath a (2 * c + 2 - b))`. -/
theorem card_stepPath_maxPrefixHeight_le {a : ℕ} {b c : ℤ} (hc : 0 ≤ c) (hbc : b ≤ c) :
    Fintype.card {p : StepPath a b // maxPrefixHeight p.val ≤ c} =
      Fintype.card (StepPath a b) - Fintype.card (StepPath a (2 * c + 2 - b)) := by
  have heq : Fintype.card {p : StepPath a b // maxPrefixHeight p.val ≤ c} =
      Fintype.card {p : StepPath a b // maxPrefixHeight p.val < c + 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩)
  rw [heq, card_stepPath_maxPrefixHeight_lt (by omega) (by omega),
    show 2 * (c + 1) - b = 2 * c + 2 - b by omega]

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Among the `4` step paths in `StepPath 4 2`, exactly `1` visits `{y ≤ -1}` (matching
`Fintype.card (StepPath 4 (-4)) = 4.choose 4 = 1` via `reflectBelowEquiv`). -/
theorem card_stepPath_four_two_minPrefixHeight_le_neg_one :
    Fintype.card {p : StepPath 4 2 // minPrefixHeight p.val ≤ -1} = 1 := by
  rw [card_stepPath_minPrefixHeight_le (by omega) (by omega),
    show (2 : ℤ) * (-1) - 2 = -4 by omega,
    card_stepPath_eq_choose_down (by decide) ⟨4, by omega⟩]
  decide

/-- Among the `6` balanced step paths in `StepPath 4 0`, exactly `5` stay in `{y ≥ -1}`
(`6 - 1 = 5` by subtracting `StepPath 4 (-4)`). -/
theorem card_stepPath_four_zero_neg_one_le_minPrefixHeight :
    Fintype.card {p : StepPath 4 0 // -1 ≤ minPrefixHeight p.val} = 5 := by
  rw [card_stepPath_le_minPrefixHeight (by omega) (by omega),
    show (2 : ℤ) * (-1) - 2 - 0 = -4 by omega,
    card_stepPath_eq_choose_down (by decide) ⟨2, by omega⟩,
    card_stepPath_eq_choose_down (by decide) ⟨4, by omega⟩]
  decide

/-- Explicit reflection witness on `StepPath 4 2`: `[D, U, U, U]` hits `-1` and reflects under
`reflectAfterHit (-1)` to `[D, D, D, D]`. -/
theorem exists_stepPath_four_two_minPrefixHeight_le_neg_one :
    ∃ p : {p : StepPath 4 2 // minPrefixHeight p.val ≤ -1},
      p.val.val = [D, U, U, U] ∧ (reflectBelowEquiv 4 2 (-1) (by omega) (by omega) p).val =
        [D, D, D, D] :=
  ⟨⟨⟨[D, U, U, U], rfl, by rw [dyckHeight_def]; decide⟩, by decide⟩, rfl,
    by simp [reflectAfterHit_def]⟩

/-- Parity sharpness witness: `StepPath 4 1` is empty since `4 - 1 = 3` is odd despite `|1| ≤ 4`. -/
theorem isEmpty_stepPath_four_one : IsEmpty (StepPath 4 1) :=
  isEmpty_stepPath_of_not fun ⟨_, ⟨k, hk⟩⟩ ↦ by omega

end Combinatorics
