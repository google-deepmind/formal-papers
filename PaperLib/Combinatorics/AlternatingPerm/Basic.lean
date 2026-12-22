module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.PermutationPattern.Defs

import Mathlib.Tactic.Linarith

/-!
# Alternating Permutations, Euler Zigzag Numbers, Descent Words, and Block Standardization

This module develops foundational combinatorics of zigzag sequences, alternating (up-down and
down-up) permutations, Euler zigzag numbers, binary descent words and their maximal constant runs,
permutation standardization, and exact factorization counting for consecutive blocks of a
permutation.

## Main declarations

* `IsZigzag`, `isZigzag_def`, `isZigzag_iff_mul_lt_zero`: zigzag (strictly alternating) finite
  sequences over a strict order and their product-of-differences sign characterization over a
  strictly ordered ring.
* `Equiv.Perm.IsUpDown`, `Equiv.Perm.IsDownUp`, `Equiv.Perm.IsAlternatingPerm`,
  `Equiv.Perm.upDownPerms`, `Equiv.Perm.downUpPerms`, `Equiv.Perm.alternatingPerms`,
  `Equiv.Perm.isAlternatingPerm_iff_isZigzag`, `Equiv.Perm.isUpDown_iff_isDownUp_revPerm_mul`,
  `Equiv.Perm.disjoint_upDownPerms_downUpPerms`,
  `Equiv.Perm.card_downUpPerms_eq_card_upDownPerms`: up-down, down-up, and alternating
  permutations on `Fin n`, order-reversal duality, and disjointness for $n \ge 2$.
* `Nat.eulerZigzag`, `Equiv.Perm.card_alternatingPerms_eq_two_mul_eulerZigzag`,
  `Nat.eulerZigzag_zero`, `Nat.eulerZigzag_one`, `Nat.eulerZigzag_two`, `Nat.eulerZigzag_three`,
  `Nat.eulerZigzag_four`: Euler zigzag numbers $E_n$, the factor-of-$2$ count of alternating
  permutations for $n \ge 2$, and initial evaluations $E_0 = E_1 = E_2 = 1$, $E_3 = 2$, $E_4 = 5$.
* `Equiv.Perm.descentWord`, `Equiv.Perm.descentWord_eq_true_iff`,
  `Equiv.Perm.descentWord_eq_false_iff`, `Equiv.Perm.descentWord_eq_false_iff_isDescentAt`:
  boolean ascent/descent words of permutations and their bridge to `Equiv.Perm.IsDescentAt`.
* `IsWordRun`, `IsInteriorWordRun`, `IsInteriorWordRun.shift_of_slice`: maximal constant runs and
  interior runs of finite words, and shift invariance under contiguous subword slices.
* `Equiv.Perm.standardize`, `Equiv.Perm.isOrderIsomorphic_standardize`,
  `Equiv.Perm.standardize_lt_iff`, `Equiv.Perm.val_standardize_eq_card_lt`,
  `Equiv.Perm.val_standardize_add_one_eq_card_le`, `Equiv.Perm.standardize_eq_of_isOrderIsomorphic`,
  `Equiv.Perm.blockStandardize`, `Equiv.Perm.blockStandardize_lt_iff`,
  `Equiv.Perm.descentWord_blockStandardize`: standardization of injective tuples and contiguous
  blocks of permutations.
* `Equiv.Perm.card_filter_blockStandardize_two`,
  `Equiv.Perm.card_filter_blockStandardize_blocks`: exact two-block and uniform $m$-block
  factorization counting identities.

## References

* Sittipong Thamrongpairoj, Jeffrey B. Remmel, *Positional Marked Patterns in Permutations*,
  arXiv:2102.03867 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Zigzag sequences -/

section Zigzag

/-- A finite sequence `t : Fin m → α` into a type with `<` is *zigzag* (strictly alternating) if
every three consecutive entries satisfy either `t j < t (j + 1) ∧ t (j + 2) < t (j + 1)` or
`t (j + 1) < t j ∧ t (j + 1) < t (j + 2)`. -/
def IsZigzag {m : ℕ} {α : Type*} [LT α] (t : Fin m → α) : Prop :=
  ∀ j : ℕ, (hj : j + 2 < m) →
    (t ⟨j, by omega⟩ < t ⟨j + 1, by omega⟩ ∧
      t ⟨j + 2, hj⟩ < t ⟨j + 1, by omega⟩) ∨
      (t ⟨j + 1, by omega⟩ < t ⟨j, by omega⟩ ∧
        t ⟨j + 1, by omega⟩ < t ⟨j + 2, hj⟩)

/-- Definitional characterization of `IsZigzag`. -/
theorem isZigzag_def {m : ℕ} {α : Type*} [LT α] (t : Fin m → α) :
    IsZigzag t ↔
      ∀ j : ℕ, (hj : j + 2 < m) →
        (t ⟨j, by omega⟩ < t ⟨j + 1, by omega⟩ ∧
          t ⟨j + 2, hj⟩ < t ⟨j + 1, by omega⟩) ∨
          (t ⟨j + 1, by omega⟩ < t ⟨j, by omega⟩ ∧
            t ⟨j + 1, by omega⟩ < t ⟨j + 2, hj⟩) :=
  Iff.rfl

/-- Over a strictly ordered ring, a finite sequence is zigzag if and only if every product of
consecutive first differences is strictly negative. -/
theorem isZigzag_iff_mul_lt_zero {m : ℕ} {α : Type*} [Ring α] [LinearOrder α]
    [IsStrictOrderedRing α] (t : Fin m → α) :
    IsZigzag t ↔
      ∀ j : ℕ, (hj : j + 2 < m) →
        (t ⟨j + 1, by omega⟩ - t ⟨j, by omega⟩) *
          (t ⟨j + 2, hj⟩ - t ⟨j + 1, by omega⟩) < 0 := by
  simp only [isZigzag_def, mul_neg_iff, sub_pos, sub_neg]

end Zigzag

/-! ### Alternating permutations and Euler zigzag numbers -/

namespace Equiv.Perm

section Alternating

/-- A permutation `σ : Perm (Fin n)` is *up-down* if `σ j < σ (j + 1)` for every even `j` with
`j + 1 < n` and `σ (j + 1) < σ j` for every odd `j` with `j + 1 < n`. -/
def IsUpDown {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ j : ℕ, (hj : j + 1 < n) →
    if Even j then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
    else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩

/-- Definitional characterization of `IsUpDown`. -/
theorem isUpDown_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsUpDown ↔
      ∀ j : ℕ, (hj : j + 1 < n) →
        if Even j then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
        else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩ :=
  Iff.rfl

/-- A permutation `σ : Perm (Fin n)` is *down-up* if `σ (j + 1) < σ j` for every even `j` with
`j + 1 < n` and `σ j < σ (j + 1)` for every odd `j` with `j + 1 < n`. -/
def IsDownUp {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ j : ℕ, (hj : j + 1 < n) →
    if Even j then σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩
    else σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩

/-- Definitional characterization of `IsDownUp`. -/
theorem isDownUp_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsDownUp ↔
      ∀ j : ℕ, (hj : j + 1 < n) →
        if Even j then σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩
        else σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩ :=
  Iff.rfl

/-- A permutation `σ : Perm (Fin n)` is *alternating* if it is either up-down or down-up. -/
def IsAlternatingPerm {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  σ.IsUpDown ∨ σ.IsDownUp

/-- Definitional characterization of `IsAlternatingPerm`. -/
@[simp, grind =] theorem isAlternatingPerm_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsAlternatingPerm ↔ σ.IsUpDown ∨ σ.IsDownUp := Iff.rfl

/-- Computable decidability of `IsUpDown` on `Perm (Fin n)`. -/
@[instance_reducible]
def instDecidablePredIsUpDown (n : ℕ) : DecidablePred (@IsUpDown n) := fun σ ↦
  decidable_of_iff
    (∀ j : Fin (n - 1),
      if Even j.val then σ ⟨j.val, by omega⟩ < σ ⟨j.val + 1, by omega⟩
      else σ ⟨j.val + 1, by omega⟩ < σ ⟨j.val, by omega⟩)
    ⟨fun h j hj ↦ h ⟨j, by omega⟩, fun h j ↦ h j.val (by omega)⟩

/-- Computable decidability of `IsDownUp` on `Perm (Fin n)`. -/
@[instance_reducible]
def instDecidablePredIsDownUp (n : ℕ) : DecidablePred (@IsDownUp n) := fun σ ↦
  decidable_of_iff
    (∀ j : Fin (n - 1),
      if Even j.val then σ ⟨j.val + 1, by omega⟩ < σ ⟨j.val, by omega⟩
      else σ ⟨j.val, by omega⟩ < σ ⟨j.val + 1, by omega⟩)
    ⟨fun h j hj ↦ h ⟨j, by omega⟩, fun h j ↦ h j.val (by omega)⟩

/-- Computable decidability of `IsAlternatingPerm` on `Perm (Fin n)`. -/
@[instance_reducible]
def instDecidablePredIsAlternatingPerm (n : ℕ) :
    DecidablePred (@IsAlternatingPerm n) := fun σ ↦
  let _ := instDecidablePredIsUpDown n
  let _ := instDecidablePredIsDownUp n
  inferInstanceAs (Decidable (σ.IsUpDown ∨ σ.IsDownUp))

attribute [local instance] instDecidablePredIsUpDown instDecidablePredIsDownUp
  instDecidablePredIsAlternatingPerm

/-- The finset of all up-down permutations in `Perm (Fin n)`. -/
def upDownPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  let _ := instDecidablePredIsUpDown n
  Finset.univ.filter IsUpDown

/-- Filtering representation of `upDownPerms`. -/
theorem upDownPerms_def (n : ℕ) :
    upDownPerms n = Finset.univ.filter IsUpDown := rfl

/-- Membership in `upDownPerms n` is equivalent to `IsUpDown`. -/
@[simp, grind =] theorem mem_upDownPerms_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ upDownPerms n ↔ σ.IsUpDown := by simp [upDownPerms_def]

/-- The finset of all down-up permutations in `Perm (Fin n)`. -/
def downUpPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  let _ := instDecidablePredIsDownUp n
  Finset.univ.filter IsDownUp

/-- Filtering representation of `downUpPerms`. -/
theorem downUpPerms_def (n : ℕ) :
    downUpPerms n = Finset.univ.filter IsDownUp := rfl

/-- Membership in `downUpPerms n` is equivalent to `IsDownUp`. -/
@[simp, grind =] theorem mem_downUpPerms_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ downUpPerms n ↔ σ.IsDownUp := by simp [downUpPerms_def]

/-- The finset of all alternating permutations in `Perm (Fin n)`. -/
def alternatingPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  let _ := instDecidablePredIsAlternatingPerm n
  Finset.univ.filter IsAlternatingPerm

/-- Filtering representation of `alternatingPerms`. -/
theorem alternatingPerms_def (n : ℕ) :
    alternatingPerms n = Finset.univ.filter IsAlternatingPerm := rfl

/-- Membership in `alternatingPerms n` is equivalent to `IsAlternatingPerm`. -/
@[simp, grind =] theorem mem_alternatingPerms_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ alternatingPerms n ↔ σ.IsAlternatingPerm := by simp [alternatingPerms_def]

private lemma isZigzag_of_alt {n : ℕ} (σ : Perm (Fin n)) (b : Bool)
    (halt : ∀ j : ℕ, (hj : j + 1 < n) →
      if (Even j ↔ b = true) then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
      else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩) :
    IsZigzag (fun i : Fin n ↦ σ i) := by
  intro j hj
  have h1 := halt j (by omega)
  have h2 := halt (j + 1) hj
  by_cases h : Even j ↔ b = true
  · left
    have h' : ¬ (Even (j + 1) ↔ b = true) := by simp [Nat.even_add_one, h]
    simp only [h, h', ↓reduceIte] at h1 h2
    exact ⟨h1, h2⟩
  · right
    have h' : Even (j + 1) ↔ b = true := by
      simp only [Nat.even_add_one]
      tauto
    simp only [h, h', ↓reduceIte] at h1 h2
    exact ⟨h1, h2⟩

private lemma alt_of_isZigzag {n : ℕ} (σ : Perm (Fin n)) (b : Bool)
    (hzig : IsZigzag (fun i : Fin n ↦ σ i))
    (h0 : ∀ h1 : 1 < n, if b = true then σ ⟨0, by omega⟩ < σ ⟨1, h1⟩
      else σ ⟨1, h1⟩ < σ ⟨0, by omega⟩) :
    ∀ j : ℕ, (hj : j + 1 < n) →
      if (Even j ↔ b = true) then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
      else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩ := by
  intro j hj
  induction j with
  | zero => simpa [Even.zero] using h0 hj
  | succ k ih =>
    have hprev := ih (by omega)
    rcases hzig k hj with ⟨hka, hkb⟩ | ⟨hka, hkb⟩
    · by_cases h : Even k ↔ b = true
      · have h' : ¬ (Even (k + 1) ↔ b = true) := by simp [Nat.even_add_one, h]
        simpa [h'] using hkb
      · simp only [h, ↓reduceIte] at hprev
        exact absurd hka (not_lt_of_gt hprev)
    · by_cases h : Even k ↔ b = true
      · simp only [h, ↓reduceIte] at hprev
        exact absurd hka (not_lt_of_gt hprev)
      · have h' : Even (k + 1) ↔ b = true := by
          simp only [Nat.even_add_one]
          tauto
        simpa [h'] using hkb

/-- A permutation `σ : Perm (Fin n)` is alternating if and only if its sequence of values
`fun i : Fin n ↦ σ i` is zigzag. -/
theorem isAlternatingPerm_iff_isZigzag {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsAlternatingPerm ↔ IsZigzag (fun i : Fin n ↦ σ i) := by
  constructor
  · rintro (hud | hdu)
    · exact isZigzag_of_alt σ true fun j hj ↦ by simpa using hud j hj
    · exact isZigzag_of_alt σ false fun j hj ↦ by
        by_cases hev : Even j <;> simpa [hev] using hdu j hj
  · intro hzig
    by_cases hn : 1 < n
    · have hne : σ ⟨0, by omega⟩ ≠ σ ⟨1, hn⟩ := fun h ↦ by
        have h01 := congrArg Fin.val (σ.injective h)
        dsimp only at h01
        omega
      rcases lt_or_gt_of_ne hne with h01 | h10
      · left
        have h := alt_of_isZigzag σ true hzig fun _ ↦ by simpa using h01
        exact fun j hj ↦ by simpa using h j hj
      · right
        have h := alt_of_isZigzag σ false hzig fun _ ↦ by simpa using h10
        exact fun j hj ↦ by by_cases hev : Even j <;> simpa [hev] using h j hj
    · exact Or.inl fun j hj ↦ by omega

/-- Postcomposing `σ : Perm (Fin n)` with value reversal `Fin.revPerm` exchanges up-down and
down-up permutations: `σ.IsUpDown ↔ (Fin.revPerm * σ).IsDownUp`. -/
theorem isUpDown_iff_isDownUp_revPerm_mul {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsUpDown ↔ (Fin.revPerm * σ).IsDownUp := by
  simp only [isUpDown_iff, isDownUp_iff, Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- For `n ≥ 2`, no permutation of `Fin n` is both up-down and down-up. -/
theorem disjoint_upDownPerms_downUpPerms {n : ℕ} (hn : 2 ≤ n) :
    _root_.Disjoint (upDownPerms n) (downUpPerms n) := by
  rw [Finset.disjoint_left]
  intro σ h1 h2
  have hu := (mem_upDownPerms_iff.mp h1) 0 (by omega)
  have hd := (mem_downUpPerms_iff.mp h2) 0 (by omega)
  simp only [Even.zero, ↓reduceIte] at hu hd
  exact lt_asymm hu hd

private lemma revPerm_mul_revPerm_cancel {n : ℕ} (σ : Perm (Fin n)) :
    Fin.revPerm * (Fin.revPerm * σ) = σ := by
  ext i
  simp

/-- Value reversal gives a bijection between up-down and down-up permutations of `Fin n`. -/
theorem card_downUpPerms_eq_card_upDownPerms (n : ℕ) :
    (downUpPerms n).card = (upDownPerms n).card := by
  refine Finset.card_bij (fun σ _ ↦ Fin.revPerm * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
  · intro σ hσ
    rw [mem_upDownPerms_iff, isUpDown_iff_isDownUp_revPerm_mul, revPerm_mul_revPerm_cancel]
    exact mem_downUpPerms_iff.mp hσ
  · intro τ hτ
    exact ⟨Fin.revPerm * τ, mem_downUpPerms_iff.mpr ((isUpDown_iff_isDownUp_revPerm_mul τ).mp
      (mem_upDownPerms_iff.mp hτ)), revPerm_mul_revPerm_cancel τ⟩

end Alternating

end Equiv.Perm

namespace Nat

/-- The $n$-th Euler zigzag number $E_n$, counting up-down permutations in `Equiv.Perm (Fin n)`. -/
def eulerZigzag (n : ℕ) : ℕ := (Equiv.Perm.upDownPerms n).card

/-- Definitional equality `Nat.eulerZigzag n = (Equiv.Perm.upDownPerms n).card`. -/
theorem eulerZigzag_def (n : ℕ) : eulerZigzag n = (Equiv.Perm.upDownPerms n).card := rfl

end Nat

namespace Equiv.Perm

section EulerZigzagEval

/-- For `n ≥ 2`, the number of alternating permutations of `Fin n` is `2 * Nat.eulerZigzag n`. -/
theorem card_alternatingPerms_eq_two_mul_eulerZigzag {n : ℕ} (hn : 2 ≤ n) :
    (alternatingPerms n).card = 2 * Nat.eulerZigzag n := by
  have hunion : alternatingPerms n = upDownPerms n ∪ downUpPerms n := by
    ext σ
    simp only [mem_alternatingPerms_iff, isAlternatingPerm_iff, Finset.mem_union,
      mem_upDownPerms_iff, mem_downUpPerms_iff]
  rw [hunion, Finset.card_union_of_disjoint (disjoint_upDownPerms_downUpPerms hn),
    card_downUpPerms_eq_card_upDownPerms, Nat.eulerZigzag_def, two_mul]

end EulerZigzagEval

end Equiv.Perm

namespace Nat

/-- Base evaluation $E_0 = 1$. -/
@[simp, grind =] theorem eulerZigzag_zero : eulerZigzag 0 = 1 := by decide

/-- Base evaluation $E_1 = 1$. -/
@[simp, grind =] theorem eulerZigzag_one : eulerZigzag 1 = 1 := by decide

/-- Initial evaluation $E_2 = 1$. -/
@[simp, grind =] theorem eulerZigzag_two : eulerZigzag 2 = 1 := by decide

/-- Initial evaluation $E_3 = 2$. -/
@[simp, grind =] theorem eulerZigzag_three : eulerZigzag 3 = 2 := by decide

/-- Initial evaluation $E_4 = 5$. -/
@[simp, grind =] theorem eulerZigzag_four : eulerZigzag 4 = 5 := by decide

end Nat

/-! ### Descent words and constant runs -/

namespace Equiv.Perm

section DescentWord

/-- The binary ascent/descent word of `σ : Perm (Fin n)` of length `n - 1`, recording `true` at
index `j` if `σ j < σ (j + 1)` (an ascent) and `false` otherwise (a descent). -/
def descentWord {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n - 1)) : Bool :=
  decide (σ ⟨j.val, by omega⟩ < σ ⟨j.val + 1, by omega⟩)

/-- Definitional formula for `descentWord`. -/
theorem descentWord_def {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    σ.descentWord j = decide (σ ⟨j.val, by omega⟩ < σ ⟨j.val + 1, by omega⟩) := rfl

/-- `σ.descentWord j = true` if and only if `σ j < σ (j + 1)`. -/
@[simp, grind =] theorem descentWord_eq_true_iff {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    σ.descentWord j = true ↔ σ ⟨j.val, by omega⟩ < σ ⟨j.val + 1, by omega⟩ := by
  simp [descentWord_def]

/-- `σ.descentWord j = false` if and only if `σ (j + 1) < σ j`. -/
@[simp, grind =] theorem descentWord_eq_false_iff {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    σ.descentWord j = false ↔ σ ⟨j.val + 1, by omega⟩ < σ ⟨j.val, by omega⟩ := by
  rw [descentWord_def, decide_eq_false_iff_not, not_lt]
  refine ⟨fun h ↦ lt_of_le_of_ne h fun heq ↦ ?_, le_of_lt⟩
  have hfin := congrArg Fin.val (σ.injective heq)
  dsimp only at hfin
  omega

/-- Bridge between `descentWord` and `IsDescentAt`: `σ.descentWord j = false` if and only if
`σ.IsDescentAt ⟨j.val, _⟩`. -/
theorem descentWord_eq_false_iff_isDescentAt {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n - 1)) :
    σ.descentWord j = false ↔ σ.IsDescentAt ⟨j.val, by omega⟩ := by
  rw [descentWord_eq_false_iff, isDescentAt_iff]
  exact ⟨fun h ↦ ⟨by dsimp only; omega, h⟩, fun ⟨_, h⟩ ↦ h⟩

end DescentWord

end Equiv.Perm

section WordRuns

/-- A maximal constant run `[a, b]` of a finite word `w : Fin m → α`: the indices satisfy
`a ≤ b < m`, `w` is constant on `{i | a ≤ i ≤ b}`, and whenever `a > 0` or `b + 1 < m`, the
adjacent boundary letters differ from the run value. -/
def IsWordRun {m : ℕ} {α : Type*} (w : Fin m → α) (a b : ℕ) : Prop :=
  ∃ (hab : a ≤ b) (hbm : b < m),
    (∀ i : Fin m, a ≤ i.val → i.val ≤ b → w i = w ⟨a, by omega⟩) ∧
    (∀ ha : 0 < a, w ⟨a - 1, by omega⟩ ≠ w ⟨a, by omega⟩) ∧
    (∀ hb : b + 1 < m, w ⟨b + 1, hb⟩ ≠ w ⟨b, hbm⟩)

/-- Definitional characterization of `IsWordRun`. -/
theorem isWordRun_def {m : ℕ} {α : Type*} (w : Fin m → α) (a b : ℕ) :
    IsWordRun w a b ↔
      ∃ (hab : a ≤ b) (hbm : b < m),
        (∀ i : Fin m, a ≤ i.val → i.val ≤ b → w i = w ⟨a, by omega⟩) ∧
        (∀ ha : 0 < a, w ⟨a - 1, by omega⟩ ≠ w ⟨a, by omega⟩) ∧
        (∀ hb : b + 1 < m, w ⟨b + 1, hb⟩ ≠ w ⟨b, hbm⟩) :=
  Iff.rfl

/-- An interior maximal constant run `[a, b]` of `w : Fin m → α`, meaning `IsWordRun w a b` with
strictly positive left endpoint `0 < a` and strictly interior right endpoint `b + 1 < m`. -/
def IsInteriorWordRun {m : ℕ} {α : Type*} (w : Fin m → α) (a b : ℕ) : Prop :=
  IsWordRun w a b ∧ 0 < a ∧ b + 1 < m

/-- Definitional characterization of `IsInteriorWordRun`. -/
@[simp, grind =]
theorem isInteriorWordRun_def {m : ℕ} {α : Type*} (w : Fin m → α) (a b : ℕ) :
    IsInteriorWordRun w a b ↔ IsWordRun w a b ∧ 0 < a ∧ b + 1 < m := Iff.rfl

/-- Computable decidability of `IsWordRun` when equality on `α` is decidable. -/
@[instance_reducible]
def instDecidableIsWordRun {m : ℕ} {α : Type*} [DecidableEq α] (w : Fin m → α) (a b : ℕ) :
    Decidable (IsWordRun w a b) :=
  if hab : a ≤ b then
    if hbm : b < m then
      let Q : Prop :=
        (∀ i : Fin m, a ≤ i.val → i.val ≤ b → w i = w ⟨a, by omega⟩) ∧
          (∀ ha : 0 < a, w ⟨a - 1, by omega⟩ ≠ w ⟨a, by omega⟩) ∧
          (∀ hb : b + 1 < m, w ⟨b + 1, hb⟩ ≠ w ⟨b, hbm⟩)
      have hiff : Q ↔ IsWordRun w a b :=
        ⟨fun h ↦ ⟨hab, hbm, h.1, h.2.1, h.2.2⟩,
          fun ⟨_, _, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
      decidable_of_iff Q hiff
    else isFalse fun ⟨_, hbm', _⟩ ↦ hbm hbm'
  else isFalse fun ⟨hab', _⟩ ↦ hab hab'

/-- Computable decidability of `IsInteriorWordRun` when equality on `α` is decidable. -/
@[instance_reducible]
def instDecidableIsInteriorWordRun {m : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin m → α) (a b : ℕ) : Decidable (IsInteriorWordRun w a b) :=
  let _ := instDecidableIsWordRun w a b
  inferInstanceAs (Decidable (IsWordRun w a b ∧ 0 < a ∧ b + 1 < m))

/-- An interior maximal constant run `[a, b]` of a contiguous slice `w'` starting at offset `p` in
`w` shifts to an interior maximal constant run `[p + a, p + b]` of `w`. -/
theorem IsInteriorWordRun.shift_of_slice {m k p a b : ℕ} {α : Type*} {w : Fin m → α}
    {w' : Fin k → α} (hpk : p + k ≤ m)
    (hslice : ∀ l : Fin k, w' l = w ⟨p + l.val, by omega⟩)
    (hrun : IsInteriorWordRun w' a b) :
    IsInteriorWordRun w (p + a) (p + b) := by
  rcases hrun with ⟨⟨hab, hbk, hconst, hleft, hright⟩, ha0, hbk1⟩
  refine ⟨⟨by omega, by omega, ?_, ?_, ?_⟩, by omega, by omega⟩
  · intro i hia hib
    have hi' : i = ⟨p + (i.val - p), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hi', ← hslice ⟨i.val - p, by omega⟩, ← hslice ⟨a, by omega⟩]
    exact hconst ⟨i.val - p, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  · intro _
    have hl : (⟨p + a - 1, by omega⟩ : Fin m) = ⟨p + (a - 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hl, ← hslice ⟨a - 1, by omega⟩, ← hslice ⟨a, by omega⟩]
    exact hleft ha0
  · intro _
    have hr : (⟨p + b + 1, by omega⟩ : Fin m) = ⟨p + (b + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hr, ← hslice ⟨b + 1, hbk1⟩, ← hslice ⟨b, hbk⟩]
    exact hright hbk1

end WordRuns

/-! ### Standardization and exact consecutive-block factorization counting -/

namespace Equiv.Perm

section Standardization

/-- Standardize an injective tuple `f : Fin k → α` into the unique permutation of `Fin k`
order-isomorphic to `f`. Reuses `PatternPerm.ofTuple` for `0 < k` and returns `1` for `k = 0`. -/
def standardize {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α)
    (hf : Function.Injective f) : Perm (Fin k) :=
  if hk : 0 < k then (PatternPerm.ofTuple hk f hf).perm else 1

/-- The standardization `standardize f hf` is order-isomorphic to `f`. -/
theorem isOrderIsomorphic_standardize {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α)
    (hf : Function.Injective f) : IsOrderIsomorphic (standardize f hf) f := by
  by_cases hk : 0 < k
  · simp only [standardize, hk, ↓reduceDIte]
    exact PatternPerm.isOrderIsomorphic_ofTuple hk f hf
  · exact fun i _ ↦ absurd i.isLt (by omega)

/-- Strict comparison under `standardize f hf` agrees with strict comparison under `f`. -/
@[simp, grind =]
theorem standardize_lt_iff {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α)
    (hf : Function.Injective f) (i j : Fin k) :
    standardize f hf i < standardize f hf j ↔ f i < f j :=
  isOrderIsomorphic_standardize f hf i j

/-- The `ℕ`-value of `standardize f hf i` equals the number of indices `j` with `f j < f i`. -/
theorem val_standardize_eq_card_lt {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α)
    (hf : Function.Injective f) (i : Fin k) :
    (standardize f hf i : ℕ) = (Finset.univ.filter fun j : Fin k ↦ f j < f i).card := by
  have hmap : (Finset.univ.filter fun j : Fin k ↦ f j < f i).map (standardize f hf).toEmbedding =
      Finset.univ.filter fun x : Fin k ↦ x < standardize f hf i := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    refine ⟨fun ⟨j, hlt, hx⟩ ↦ hx ▸ (standardize_lt_iff f hf j i).mpr hlt, fun hx ↦
      ⟨(standardize f hf).symm x, (standardize_lt_iff f hf _ i).mp (by simpa using hx),
        (standardize f hf).apply_symm_apply x⟩⟩
  have hfin : (Finset.univ.filter fun x : Fin k ↦ x < standardize f hf i).map Fin.valEmbedding =
      Finset.range (standardize f hf i : ℕ) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨x, hx, hm⟩ ↦ hm ▸ hx,
      fun hm ↦ ⟨⟨m, hm.trans (standardize f hf i).isLt⟩, hm, rfl⟩⟩
  rw [← Finset.card_range (standardize f hf i : ℕ), ← hfin, Finset.card_map, ← hmap,
    Finset.card_map]

/-- `(standardize f hf i : ℕ) + 1` equals the number of indices `j` with `f j ≤ f i`. -/
theorem val_standardize_add_one_eq_card_le {k : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin k → α) (hf : Function.Injective f) (i : Fin k) :
    (standardize f hf i : ℕ) + 1 = (Finset.univ.filter fun j : Fin k ↦ f j ≤ f i).card := by
  rw [val_standardize_eq_card_lt f hf i]
  have hins : insert i (Finset.univ.filter fun j : Fin k ↦ f j < f i) =
      Finset.univ.filter fun j : Fin k ↦ f j ≤ f i := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (· ▸ le_rfl) le_of_lt,
      fun h ↦ (lt_or_eq_of_le h).elim Or.inr (fun heq ↦ Or.inl (hf heq))⟩
  rw [← hins, Finset.card_insert_of_notMem (by simp)]

/-- Uniqueness of standardization: any permutation `π : Perm (Fin k)` order-isomorphic to an
injective tuple `f : Fin k → α` equals `standardize f hf`. -/
theorem standardize_eq_of_isOrderIsomorphic {k : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin k → α} (hf : Function.Injective f) {π : Perm (Fin k)}
    (hiso : IsOrderIsomorphic π f) :
    π = standardize f hf :=
  IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
    (hiso.trans (isOrderIsomorphic_standardize f hf).symm)

private lemma blockFun_injective {n p k : ℕ} (σ : Perm (Fin n)) (hpk : p + k ≤ n) :
    Function.Injective (fun i : Fin k ↦ σ ⟨p + i.val, by omega⟩) := fun _ _ h ↦ by
  have hfin := congrArg Fin.val (σ.injective h)
  dsimp only at hfin
  exact Fin.ext (by omega)

/-- Standardize the contiguous length-`k` block of `σ : Perm (Fin n)` starting at index `p`
(assuming `p + k ≤ n`) into a permutation of `Fin k`. -/
def blockStandardize {n : ℕ} (σ : Perm (Fin n)) (p k : ℕ) (hpk : p + k ≤ n) : Perm (Fin k) :=
  standardize (fun i : Fin k ↦ σ ⟨p + i.val, by omega⟩)
    (fun _ _ h ↦ by
      have hfin := congrArg Fin.val (σ.injective h)
      dsimp only at hfin
      exact Fin.ext (by omega))

/-- Strict comparison under `σ.blockStandardize p k hpk` agrees with strict comparison of the
corresponding block entries of `σ`. -/
@[simp, grind =] theorem blockStandardize_lt_iff {n : ℕ} (σ : Perm (Fin n)) (p k : ℕ)
    (hpk : p + k ≤ n) (i j : Fin k) :
    σ.blockStandardize p k hpk i < σ.blockStandardize p k hpk j ↔
      σ ⟨p + i.val, by omega⟩ < σ ⟨p + j.val, by omega⟩ :=
  standardize_lt_iff _ _ i j

/-- The descent word of `σ.blockStandardize p k hpk` is the contiguous slice of `σ.descentWord`
starting at offset `p`. -/
theorem descentWord_blockStandardize {n : ℕ} (σ : Perm (Fin n)) (p k : ℕ) (hpk : p + k ≤ n)
    (l : Fin (k - 1)) :
    (σ.blockStandardize p k hpk).descentWord l = σ.descentWord ⟨p + l.val, by omega⟩ := by
  simp only [descentWord_def, blockStandardize_lt_iff]
  have h1 : (⟨p + l.val + 1, by omega⟩ : Fin n) = ⟨p + (l.val + 1), by omega⟩ :=
    Fin.ext (Nat.add_assoc p l.val 1)
  simp only [h1]

/-! ### Exact consecutive-block factorization counting -/

private lemma card_compl_eq_of_card_eq {k l : ℕ} {A : Finset (Fin (k + l))} (hA : A.card = k) :
    Aᶜ.card = l := by
  have h := Finset.card_compl A
  rw [Fintype.card_fin, hA] at h
  omega

private noncomputable def twoBlockCombine {k l : ℕ} (A : Finset (Fin (k + l)))
    (hA : A.card = k) (π : Perm (Fin k)) (ρ : Perm (Fin l)) : Perm (Fin (k + l)) :=
  let hAc : Aᶜ.card = l := card_compl_eq_of_card_eq hA
  let f : Fin (k + l) → Fin (k + l) := fun x ↦
    if hx : x.val < k then (A.orderIsoOfFin hA (π ⟨x.val, hx⟩) : Fin (k + l))
    else (Aᶜ.orderIsoOfFin hAc (ρ ⟨x.val - k, by omega⟩) : Fin (k + l))
  Equiv.ofBijective f <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, rfl⟩
    dsimp only [f] at hxy
    by_cases hx : x.val < k <;> by_cases hy : y.val < k <;>
      simp only [hx, hy, ↓reduceDIte] at hxy
    · have h2 := congrArg Fin.val (π.injective ((A.orderIsoOfFin hA).injective (Subtype.ext hxy)))
      exact Fin.ext h2
    · exact absurd (hxy ▸ (A.orderIsoOfFin hA _).property)
        (Finset.mem_compl.mp (Aᶜ.orderIsoOfFin hAc _).property)
    · exact absurd (hxy.symm ▸ (A.orderIsoOfFin hA _).property)
        (Finset.mem_compl.mp (Aᶜ.orderIsoOfFin hAc _).property)
    · have h2 := congrArg Fin.val
        (ρ.injective ((Aᶜ.orderIsoOfFin hAc).injective (Subtype.ext hxy)))
      dsimp only at h2
      exact Fin.ext (by omega)

private lemma twoBlockCombine_apply_left {k l : ℕ} (A : Finset (Fin (k + l)))
    (hA : A.card = k) (π : Perm (Fin k)) (ρ : Perm (Fin l)) (i : Fin k) :
    twoBlockCombine A hA π ρ ⟨i.val, by omega⟩ =
      (A.orderIsoOfFin hA (π i) : Fin (k + l)) := by
  change (if hx : i.val < k then (A.orderIsoOfFin hA (π ⟨i.val, hx⟩) : Fin (k + l)) else _) = _
  simp only [i.isLt, ↓reduceDIte]

private lemma twoBlockCombine_apply_right {k l : ℕ} (A : Finset (Fin (k + l)))
    (hA : A.card = k) (π : Perm (Fin k)) (ρ : Perm (Fin l)) (j : Fin l) :
    twoBlockCombine A hA π ρ ⟨k + j.val, by omega⟩ =
      (Aᶜ.orderIsoOfFin (card_compl_eq_of_card_eq hA) (ρ j) : Fin (k + l)) := by
  change (if hx : k + j.val < k then _
    else (Aᶜ.orderIsoOfFin (card_compl_eq_of_card_eq hA) (ρ ⟨k + j.val - k, by omega⟩) :
      Fin (k + l))) = _
  have hnot : ¬ k + j.val < k := by omega
  simp only [hnot, ↓reduceDIte]
  rw [show (⟨k + j.val - k, by omega⟩ : Fin l) = j from
    Fin.ext (Nat.add_sub_cancel_left k j.val)]

private lemma blockStandardize_twoBlockCombine_left {k l : ℕ} (A : Finset (Fin (k + l)))
    (hA : A.card = k) (π : Perm (Fin k)) (ρ : Perm (Fin l)) :
    (twoBlockCombine A hA π ρ).blockStandardize 0 k (by omega) = π := by
  symm
  refine standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
  rw [show (⟨0 + i.val, by omega⟩ : Fin (k + l)) = ⟨i.val, by omega⟩ from
      Fin.ext (Nat.zero_add _),
    show (⟨0 + j.val, by omega⟩ : Fin (k + l)) = ⟨j.val, by omega⟩ from
      Fin.ext (Nat.zero_add _),
    twoBlockCombine_apply_left, twoBlockCombine_apply_left]
  exact ((A.orderIsoOfFin hA).lt_iff_lt).symm

private lemma blockStandardize_twoBlockCombine_right {k l : ℕ} (A : Finset (Fin (k + l)))
    (hA : A.card = k) (π : Perm (Fin k)) (ρ : Perm (Fin l)) :
    (twoBlockCombine A hA π ρ).blockStandardize k l le_rfl = ρ := by
  symm
  refine standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
  rw [twoBlockCombine_apply_right, twoBlockCombine_apply_right]
  exact ((Aᶜ.orderIsoOfFin (card_compl_eq_of_card_eq hA)).lt_iff_lt).symm

private lemma leftImage_twoBlockCombine {k l : ℕ} (A : Finset (Fin (k + l)))
    (hA : A.card = k) (π : Perm (Fin k)) (ρ : Perm (Fin l)) :
    Finset.univ.image (fun i : Fin k ↦ twoBlockCombine A hA π ρ ⟨i.val, by omega⟩) = A := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦
      hi ▸ twoBlockCombine_apply_left A hA π ρ i ▸ (A.orderIsoOfFin hA (π i)).property,
    fun hx ↦ ⟨π.symm ((A.orderIsoOfFin hA).symm ⟨x, hx⟩), ?_⟩⟩
  rw [twoBlockCombine_apply_left, Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨x, hx⟩)

private lemma orderIsoOfFin_standardize_eq {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k)
    (f : Fin k → Fin n) (hf : Function.Injective f) (himg : Finset.univ.image f = A)
    (i : Fin k) :
    (A.orderIsoOfFin hA (standardize f hf i) : Fin n) = f i := by
  let g : Perm (Fin k) :=
    Equiv.ofBijective (fun j : Fin k ↦ (A.orderIsoOfFin hA).symm
      ⟨f j, himg ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩) <| by
      rw [Nat.bijective_iff_injective_and_card]
      exact ⟨fun _ _ h ↦ hf (congrArg Subtype.val
        ((A.orderIsoOfFin hA).symm.injective h)), rfl⟩
  have hg : g = standardize f hf :=
    standardize_eq_of_isOrderIsomorphic hf fun _ _ ↦ (A.orderIsoOfFin hA).symm.lt_iff_lt
  rw [← hg]
  exact congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply _)

private lemma card_prefixImage {k l : ℕ} (σ : Perm (Fin (k + l))) :
    (Finset.univ.image fun i : Fin k ↦ σ ⟨i.val, by omega⟩).card = k := by
  have hinj : Function.Injective (fun i : Fin k ↦ σ ⟨i.val, by omega⟩) := fun _ _ h ↦ by
    have hval := congrArg Fin.val (σ.injective h)
    exact Fin.ext hval
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma twoBlockCombine_recover {k l : ℕ} (σ : Perm (Fin (k + l))) :
    twoBlockCombine (Finset.univ.image fun i : Fin k ↦ σ ⟨i.val, by omega⟩)
      (card_prefixImage σ)
      (σ.blockStandardize 0 k (by omega)) (σ.blockStandardize k l le_rfl) = σ := by
  let A : Finset (Fin (k + l)) := Finset.univ.image fun i : Fin k ↦ σ ⟨i.val, by omega⟩
  have hAc_img : Finset.univ.image (fun j : Fin l ↦ σ ⟨k + j.val, by omega⟩) = Aᶜ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, A]
    refine ⟨fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
      have hval := congrArg Fin.val (σ.injective (hi.trans hj.symm))
      dsimp only at hval
      omega, fun hnot ↦ ?_⟩
    have hge : k ≤ (σ.symm x).val := by
      by_contra hlt; push Not at hlt
      exact hnot ⟨⟨(σ.symm x).val, hlt⟩, σ.apply_symm_apply x⟩
    refine ⟨⟨(σ.symm x).val - k, by omega⟩, ?_⟩
    rw [show (⟨k + ((σ.symm x).val - k), by omega⟩ : Fin (k + l)) = σ.symm x from
      Fin.ext (Nat.add_sub_of_le hge), σ.apply_symm_apply]
  have hleft_img : Finset.univ.image (fun i : Fin k ↦ σ ⟨0 + i.val, by omega⟩) = A := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, A]
    constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, congrArg σ (Fin.ext (by simp))⟩
  ext x
  by_cases hx : x.val < k
  · let i : Fin k := ⟨x.val, hx⟩
    rw [show x = ⟨i.val, by omega⟩ from rfl, twoBlockCombine_apply_left]
    have h1 := orderIsoOfFin_standardize_eq (card_prefixImage σ)
      (fun i : Fin k ↦ σ ⟨0 + i.val, by omega⟩) (blockFun_injective σ (by omega))
      hleft_img i
    exact congrArg Fin.val (h1.trans (congrArg σ (Fin.ext (Nat.zero_add i.val))))
  · let j : Fin l := ⟨x.val - k, by omega⟩
    rw [show x = ⟨k + j.val, by omega⟩ from Fin.ext (by dsimp only [j]; omega),
      twoBlockCombine_apply_right]
    exact congrArg Fin.val (orderIsoOfFin_standardize_eq
      (card_compl_eq_of_card_eq (card_prefixImage σ))
      (fun j : Fin l ↦ σ ⟨k + j.val, by omega⟩) (blockFun_injective σ le_rfl) hAc_img j)

/-- Exact two-block factorization count: the number of permutations `σ : Perm (Fin (k + l))`
whose prefix block of length `k` standardizes into `S` and whose suffix block of length `l`
standardizes into `T` equals `(k + l).choose k * S.card * T.card`. -/
theorem card_filter_blockStandardize_two {k l : ℕ} (S : Finset (Perm (Fin k)))
    (T : Finset (Perm (Fin l))) :
    (Finset.univ.filter fun σ : Perm (Fin (k + l)) ↦
        σ.blockStandardize 0 k (by omega) ∈ S ∧
          σ.blockStandardize k l le_rfl ∈ T).card =
      (k + l).choose k * S.card * T.card := by
  classical
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin (k + l)))
  have hcardP : P.card = (k + l).choose k := by simp [P, Finset.card_powersetCard]
  rw [← hcardP, ← Finset.card_product, ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun (x : (Finset (Fin (k + l)) × Perm (Fin k)) × Perm (Fin l)) hx ↦
      twoBlockCombine x.1.1
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1).2
        x.1.2 x.2) ?_ ?_ ?_
  · intro x hx
    have hx1 := Finset.mem_product.mp (Finset.mem_product.mp hx).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [blockStandardize_twoBlockCombine_left]; exact hx1.2
    · rw [blockStandardize_twoBlockCombine_right]; exact (Finset.mem_product.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ heq
    have hA1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp
      (Finset.mem_product.mp hx₁).1).1).2
    have hA2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp
      (Finset.mem_product.mp hx₂).1).1).2
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rw [← leftImage_twoBlockCombine x₁.1.1 hA1 x₁.1.2 x₁.2,
        ← leftImage_twoBlockCombine x₂.1.1 hA2 x₂.1.2 x₂.2, heq]
    · rw [← blockStandardize_twoBlockCombine_left x₁.1.1 hA1 x₁.1.2 x₁.2,
        ← blockStandardize_twoBlockCombine_left x₂.1.1 hA2 x₂.1.2 x₂.2, heq]
    · rw [← blockStandardize_twoBlockCombine_right x₁.1.1 hA1 x₁.1.2 x₁.2,
        ← blockStandardize_twoBlockCombine_right x₂.1.1 hA2 x₂.1.2 x₂.2, heq]
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hS, hT⟩
    exact ⟨((Finset.univ.image fun i : Fin k ↦ σ ⟨i.val, by omega⟩,
        σ.blockStandardize 0 k (by omega)), σ.blockStandardize k l le_rfl),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, card_prefixImage σ⟩, hS⟩, hT⟩,
      twoBlockCombine_recover σ⟩

private lemma blockStandardize_blockStandardize {n p k q l : ℕ} (σ : Perm (Fin n))
    (hpk : p + k ≤ n) (hql : q + l ≤ k) :
    (σ.blockStandardize p k hpk).blockStandardize q l hql =
      σ.blockStandardize (p + q) l (by omega) := by
  symm
  refine standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
  simp only [blockStandardize_lt_iff]
  rw [show (⟨p + (q + i.val), by omega⟩ : Fin n) = ⟨p + q + i.val, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨p + (q + j.val), by omega⟩ : Fin n) = ⟨p + q + j.val, by omega⟩ from
      Fin.ext (by dsimp only; omega)]

/-- Exact uniform $m$-block factorization count: for $m k \le n$ and any target subset
`S : Finset (Perm (Fin k))`, the number of permutations `σ : Perm (Fin n)` whose first $m$
disjoint contiguous length-$k$ blocks all standardize into `S` satisfies
`#{σ | ∀ r < m, blockStandardize σ (r * k) k ∈ S} * (k!)^m = n! * |S|^m`. -/
theorem card_filter_blockStandardize_blocks {n k m : ℕ} (hmk : m * k ≤ n)
    (S : Finset (Perm (Fin k))) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦
        ∀ r : Fin m,
          σ.blockStandardize (r.val * k) k (by have := r.isLt; nlinarith) ∈ S).card *
      k.factorial ^ m = n.factorial * S.card ^ m := by
  classical
  induction m generalizing n with
  | zero =>
    simp only [IsEmpty.forall_iff, Finset.filter_true, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, pow_zero, mul_one]
  | succ m ih =>
    have hkn : k ≤ n := by
      have : 1 * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (Nat.succ_pos m)
      omega
    obtain ⟨l, rfl⟩ : ∃ l, n = k + l := ⟨n - k, by omega⟩
    have hml : m * k ≤ l := by
      have : (m + 1) * k = m * k + k := Nat.succ_mul m k
      omega
    let T : Finset (Perm (Fin l)) := Finset.univ.filter fun ρ : Perm (Fin l) ↦
      ∀ r : Fin m, ρ.blockStandardize (r.val * k) k (by have := r.isLt; nlinarith) ∈ S
    have hfilter :
        (Finset.univ.filter fun σ : Perm (Fin (k + l)) ↦
          ∀ r : Fin (m + 1),
            σ.blockStandardize (r.val * k) k (by have := r.isLt; nlinarith) ∈ S) =
        (Finset.univ.filter fun σ : Perm (Fin (k + l)) ↦
          σ.blockStandardize 0 k (by omega) ∈ S ∧
            σ.blockStandardize k l le_rfl ∈ T) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
      refine ⟨fun h ↦ ⟨by simpa only [Fin.val_zero, zero_mul] using h 0, fun r ↦ ?_⟩,
        fun ⟨h0, htail⟩ r ↦ Fin.cases
          (by simpa only [Fin.val_zero, zero_mul] using h0) (fun r' ↦ ?_) r⟩
      · rw [blockStandardize_blockStandardize]
        have hidx : k + r.val * k = r.succ.val * k := by
          simp only [Fin.val_succ, Nat.succ_mul]; omega
        simpa only [hidx] using h r.succ
      · have hr := htail r'
        rw [blockStandardize_blockStandardize] at hr
        have hidx : k + r'.val * k = r'.succ.val * k := by
          simp only [Fin.val_succ, Nat.succ_mul]; omega
        simpa only [hidx] using hr
    rw [hfilter, card_filter_blockStandardize_two S T]
    have hch : (k + l).choose k * k.factorial * l.factorial = (k + l).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    calc
      (k + l).choose k * S.card * T.card * k.factorial ^ (m + 1)
          = (k + l).choose k * k.factorial * (T.card * k.factorial ^ m) * S.card := by
            rw [pow_succ]; ring
      _ = (k + l).choose k * k.factorial * (l.factorial * S.card ^ m) * S.card := by rw [ih hml]
      _ = ((k + l).choose k * k.factorial * l.factorial) * (S.card ^ m * S.card) := by ring
      _ = (k + l).factorial * S.card ^ (m + 1) := by rw [hch, pow_succ]

end Standardization

end Equiv.Perm

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsZigzag` on `Fin 3 → ℕ`. -/
theorem exists_isZigzag : ∃ t : Fin 3 → ℕ, IsZigzag t :=
  ⟨![0, 2, 1], fun j hj ↦ by
    have hj0 : j = 0 := by omega
    subst hj0
    exact Or.inl ⟨by simp, by simp⟩⟩

/-- Non-tautology witness for `IsZigzag` on `Fin 3 → ℕ`. -/
theorem exists_not_isZigzag : ∃ t : Fin 3 → ℕ, ¬ IsZigzag t :=
  ⟨![0, 1, 2], fun h ↦ (h 0 (by omega)).elim (fun ⟨_, h2⟩ ↦ absurd h2 (by decide))
    (fun ⟨h1, _⟩ ↦ absurd h1 (by decide))⟩

/-- Non-vacuity witness for `IsWordRun` on `Fin 4 → Bool`. -/
theorem exists_isWordRun : ∃ (w : Fin 4 → Bool) (a b : ℕ), IsWordRun w a b :=
  ⟨![false, true, true, false], 1, 2, ⟨by omega, by omega,
    fun i hi1 hi2 ↦ by fin_cases i <;> simp at hi1 hi2 ⊢,
    fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- Non-tautology witness for `IsWordRun` on `Fin 4 → Bool`. -/
theorem exists_not_isWordRun : ∃ (w : Fin 4 → Bool) (a b : ℕ), ¬ IsWordRun w a b :=
  ⟨![false, true, true, false], 1, 1, fun ⟨_, _, _, _, hr⟩ ↦ hr (by omega) rfl⟩

/-- Non-vacuity witness for `IsInteriorWordRun` on `Fin 4 → Bool`. -/
theorem exists_isInteriorWordRun : ∃ (w : Fin 4 → Bool) (a b : ℕ), IsInteriorWordRun w a b :=
  ⟨![false, true, true, false], 1, 2, ⟨⟨by omega, by omega,
    fun i hi1 hi2 ↦ by fin_cases i <;> simp at hi1 hi2 ⊢,
    fun _ ↦ by simp, fun _ ↦ by simp⟩, by omega, by omega⟩⟩

/-- Non-tautology witness for `IsInteriorWordRun` on `Fin 4 → Bool`. -/
theorem exists_not_isInteriorWordRun :
    ∃ (w : Fin 4 → Bool) (a b : ℕ), ¬ IsInteriorWordRun w a b :=
  ⟨![true, true, false, false], 0, 1, fun ⟨_, ha, _⟩ ↦ by omega⟩

end Witnesses

namespace Equiv.Perm

section PermWitnesses

/-- Non-vacuity witness for `IsUpDown` on the nontrivial carrier `Perm (Fin 3)`. -/
theorem exists_isUpDown : ∃ σ : Perm (Fin 3), σ.IsUpDown :=
  ⟨Equiv.swap 1 2, by let _ := instDecidablePredIsUpDown 3; decide⟩

/-- Non-tautology witness for `IsUpDown` on the nontrivial carrier `Perm (Fin 3)`. -/
theorem exists_not_isUpDown : ∃ σ : Perm (Fin 3), ¬ σ.IsUpDown :=
  ⟨1, fun h ↦ absurd (h 1 (by omega)) (by decide)⟩

/-- Non-vacuity witness for `IsDownUp` on the nontrivial carrier `Perm (Fin 3)`. -/
theorem exists_isDownUp : ∃ σ : Perm (Fin 3), σ.IsDownUp :=
  ⟨Equiv.swap 0 1, by let _ := instDecidablePredIsDownUp 3; decide⟩

/-- Non-tautology witness for `IsDownUp` on the nontrivial carrier `Perm (Fin 3)`. -/
theorem exists_not_isDownUp : ∃ σ : Perm (Fin 3), ¬ σ.IsDownUp :=
  ⟨1, fun h ↦ absurd (h 0 (by omega)) (by decide)⟩

/-- Non-vacuity witness for `IsAlternatingPerm` on the nontrivial carrier `Perm (Fin 4)`. -/
theorem exists_isAlternatingPerm : ∃ σ : Perm (Fin 4), σ.IsAlternatingPerm :=
  ⟨Equiv.swap 1 2, by let _ := instDecidablePredIsAlternatingPerm 4; decide⟩

/-- Non-tautology witness for `IsAlternatingPerm` on the nontrivial carrier `Perm (Fin 4)`. -/
theorem exists_not_isAlternatingPerm : ∃ σ : Perm (Fin 4), ¬ σ.IsAlternatingPerm :=
  ⟨1, fun h ↦ h.elim (fun hud ↦ absurd (hud 1 (by omega)) (by decide))
    (fun hdu ↦ absurd (hdu 0 (by omega)) (by decide))⟩

end PermWitnesses

end Equiv.Perm
