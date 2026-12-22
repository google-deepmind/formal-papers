/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Motzkin and Dyck Excursion Area, First-Return Decomposition, and Enumerative Identifications

Step-displacement (`±1, 0`) sequence characterizations of Motzkin and Dyck excursions,
canonical equivalence with Mathlib's `DyckWord`, path concatenation, height-lifting, elevation,
first-return decompositions, exact Motzkin and Catalan factorial formulas, path area with its
trapezoidal geometric identity, and first-return recurrences for `r`-th area power sums.

## Main declarations

- `Combinatorics.MotzkinStep.delta`, `Combinatorics.MotzkinPath.height_succ_eq_add_delta`,
  `Combinatorics.MotzkinPath.height_eq_add_sum_delta`: signed step displacement `±1, 0` and
  prefix-sum height formula.
- `Combinatorics.IsMotzkinStepSeq`, `Combinatorics.MotzkinStepSeq`,
  `Combinatorics.motzkinPathEquivStepSeq`, `Combinatorics.IsDyckStepSeq`,
  `Combinatorics.DyckStepSeq`, `Combinatorics.dyckPathEquivStepSeq`: bijections between
  excursions and non-negative signed step sequences.
- `Combinatorics.dyckPathEquivDyckWord`, `Combinatorics.dyckPath_height_eq_count_U_sub_count_D`,
  `Combinatorics.card_dyckPath_zero`, `Combinatorics.catalan_mul_factorial_mul_factorial_succ`,
  `Combinatorics.catalan_cast_eq_factorial_div`: bijection between Dyck excursions and `DyckWord`,
  prefix-count height correspondence, and Catalan cardinality/factorial identities.
- `Combinatorics.MotzkinPath.cast`, `Combinatorics.MotzkinPath.append`,
  `Combinatorics.MotzkinPath.liftHeight`, `Combinatorics.MotzkinPath.elevate`,
  `Combinatorics.motzkinFirstReturnEquiv`, `Combinatorics.dyckFirstReturnEquiv`,
  `Combinatorics.card_motzkinPath_zero`, `Combinatorics.motzkin_cast_eq_sum_factorial_div`:
  path operations, first-return decompositions, and Motzkin cardinality/factorial identities.
- `Combinatorics.MotzkinPath.area`, `Combinatorics.MotzkinPath.sum_trapezoid_eq_area`,
  `Combinatorics.sum_dyckPath_area_pow_succ`, `Combinatorics.sum_motzkinPath_area_pow_succ`,
  `Combinatorics.exists_dyckPath_area_ne`, `Combinatorics.exists_motzkinPath_area_ne`:
  path area, trapezoidal geometric identity, area power-sum recurrences, and non-degeneracy
  witnesses.

## References

* AJ Bu, Shalosh B. Ekhad, Doron Zeilberger, *Explicit Expressions for the First 20 Moments of
  the Area Under Dyck and Motzkin Paths*, arXiv:2405.03079 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Nat

namespace Combinatorics

/-! ### Step displacement and height prefix sums -/

namespace MotzkinStep

/-- Signed vertical displacement of a `MotzkinStep`: `1` for up, `0` for level, `-1` for down. -/
def delta : MotzkinStep → ℤ
  | .up => 1
  | .level => 0
  | .down => -1

@[simp, grind =] theorem delta_up : delta .up = 1 := rfl

@[simp, grind =] theorem delta_level : delta .level = 0 := rfl

@[simp, grind =] theorem delta_down : delta .down = -1 := rfl

@[simp, grind =] theorem delta_reverse (s : MotzkinStep) : s.reverse.delta = -s.delta := by
  cases s <;> simp

@[simp] theorem delta_eq_zero_iff (s : MotzkinStep) : s.delta = 0 ↔ s = .level := by
  cases s <;> simp

/-- `MotzkinStep.delta` is injective on `MotzkinStep`. -/
theorem delta_injective : Function.Injective delta :=
  fun a b h ↦ by cases a <;> cases b <;> simp_all

/-- Every `MotzkinStep` has displacement in `{-1, 0, 1}`. -/
theorem delta_mem_values (s : MotzkinStep) : s.delta = -1 ∨ s.delta = 0 ∨ s.delta = 1 := by
  cases s <;> simp

/-- Shifting both heights by `d` preserves `MotzkinStep.nextHeight?`. -/
theorem add_right_nextHeight? {j k : ℕ} (d : ℕ) {s : MotzkinStep}
    (h : s.nextHeight? j = some k) : s.nextHeight? (j + d) = some (k + d) := by
  cases s with
  | up => rw [nextHeight?_up] at h ⊢; obtain rfl := Option.some.inj h; rw [add_right_comm]
  | level => rw [nextHeight?_level] at h ⊢; obtain rfl := Option.some.inj h; rfl
  | down =>
    cases j with
    | zero => simp at h
    | succ j' =>
      rw [nextHeight?_down_succ] at h; obtain rfl := Option.some.inj h
      rw [Nat.succ_add, nextHeight?_down_succ]

end MotzkinStep

namespace MotzkinPath

/-- One-step height transition expressed via the signed displacement `MotzkinStep.delta`. -/
theorem height_succ_eq_add_delta {p j l : ℕ} (ω : MotzkinPath p j l) (t : Fin p) :
    (ω.height t.succ : ℤ) = (ω.height t.castSucc : ℤ) + (ω.step t).delta := by
  have h := ω.nextHeight?_height_castSucc t
  cases hs : ω.step t with
  | up =>
    rw [hs, MotzkinStep.nextHeight?_up] at h; rw [← Option.some.inj h, MotzkinStep.delta_up]; omega
  | level =>
    rw [hs, MotzkinStep.nextHeight?_level] at h
    rw [← Option.some.inj h, MotzkinStep.delta_level]; omega
  | down =>
    rw [hs] at h
    cases hy : ω.height t.castSucc with
    | zero => rw [hy, MotzkinStep.nextHeight?_down_zero] at h; cases h
    | succ y' =>
      rw [hy, MotzkinStep.nextHeight?_down_succ] at h
      rw [← Option.some.inj h, MotzkinStep.delta_down]; omega

private lemma filter_lt_succ_eq_insert {p : ℕ} (t : Fin p) :
    Finset.univ.filter (fun i : Fin p ↦ i.val < t.succ.val) =
      insert t (Finset.univ.filter (fun i : Fin p ↦ i.val < t.castSucc.val)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega

/-- Prefix-sum height formula: the height at step `k` equals `j` plus the sum of displacements of
all preceding steps. -/
theorem height_eq_add_sum_delta {p j l : ℕ} (ω : MotzkinPath p j l) (k : Fin (p + 1)) :
    (ω.height k : ℤ) =
      (j : ℤ) + ∑ t ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < k.val), (ω.step t).delta := by
  induction k using Fin.induction with
  | zero =>
    rw [height_zero, show Finset.univ.filter (fun i : Fin p ↦ i.val < (0 : Fin (p + 1)).val) = ∅ by
      ext i; simp, Finset.sum_empty, add_zero]
  | succ t ih =>
    rw [height_succ_eq_add_delta, ih, filter_lt_succ_eq_insert,
      Finset.sum_insert (by simp [Fin.val_castSucc])]; ring

/-- Total displacement along a Motzkin path from `j` to `l`. -/
theorem sum_delta_eq_sub {p j l : ℕ} (ω : MotzkinPath p j l) :
    ∑ t : Fin p, (ω.step t).delta = (l : ℤ) - (j : ℤ) := by
  have h := ω.height_eq_add_sum_delta (Fin.last p)
  rw [height_last, show Finset.univ.filter (fun i : Fin p ↦ i.val < (Fin.last p).val) =
      Finset.univ by
    ext i; simp] at h; omega

end MotzkinPath

/-! ### Step-sequence characterizations and `DyckWord` bijection -/

/-- A signed sequence `s : Fin n → ℤ` is a Motzkin step sequence if all values lie in
`{-1, 0, 1}`, its total sum vanishes, and all prefix sums are non-negative. -/
def IsMotzkinStepSeq {n : ℕ} (s : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, s i = -1 ∨ s i = 0 ∨ s i = 1) ∧ (∑ i : Fin n, s i = 0) ∧
    ∀ k : ℕ, k ≤ n → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), s i

@[simp, grind =] theorem isMotzkinStepSeq_iff {n : ℕ} (s : Fin n → ℤ) :
    IsMotzkinStepSeq s ↔ (∀ i : Fin n, s i = -1 ∨ s i = 0 ∨ s i = 1) ∧ (∑ i : Fin n, s i = 0) ∧
      ∀ k : ℕ, k ≤ n → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), s i := Iff.rfl

/-- Type of length-`n` Motzkin step sequences. -/
abbrev MotzkinStepSeq (n : ℕ) : Type := { s : Fin n → ℤ // IsMotzkinStepSeq s }

private lemma sum_filter_lt_succ {p : ℕ} (s : Fin (p + 1) → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ i.val < k + 1), s i =
      s 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < k), s i.succ := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_lt_succ,
    ↓reduceIte, Fin.val_succ, Nat.add_lt_add_iff_right]

private lemma pos_of_pref_neg_one {p j : ℕ} {s : Fin (p + 1) → ℤ} (hs0 : s 0 = -1)
    (hpref : ∀ k : ℕ, k ≤ p + 1 →
      0 ≤ (j : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ i.val < k), s i) : 1 ≤ j := by
  have h1 := hpref 1 (Nat.succ_le_succ (Nat.zero_le p))
  have hf1 : Finset.univ.filter (fun i : Fin (p + 1) ↦ i.val < 1) = {0} := by
    ext i; rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    simp only [Finset.mem_univ, true_and, Fin.val_zero, Nat.lt_one_iff]
  rw [hf1, Finset.sum_singleton, hs0] at h1; omega

/-- Construct a `MotzkinPath p j l` from a sequence of step displacements `s : Fin p → ℤ`
in `{-1, 0, 1}` whose cumulative prefix sums stay non-negative starting from `j`. -/
def MotzkinPath.ofDeltaSeq : ∀ (p j l : ℕ) (s : Fin p → ℤ),
    (∀ i : Fin p, s i = -1 ∨ s i = 0 ∨ s i = 1) → ((j : ℤ) + ∑ i : Fin p, s i = l) →
    (∀ k : ℕ, k ≤ p → 0 ≤ (j : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < k), s i) →
    MotzkinPath p j l
  | 0, j, l, _, _, hsum, _ => (show j = l by simp at hsum; omega) ▸ .nil j
  | p + 1, j, l, s, hvals, hsum, hpref =>
    let s' : Fin p → ℤ := fun i ↦ s i.succ
    have hvals' : ∀ i : Fin p, s' i = -1 ∨ s' i = 0 ∨ s' i = 1 := fun i ↦ hvals i.succ
    have hsum' : (j : ℤ) + s 0 + ∑ i : Fin p, s' i = l := by
      rw [Fin.sum_univ_succ] at hsum; dsimp [s']; omega
    have hpref' : ∀ k : ℕ, k ≤ p →
        0 ≤ (j : ℤ) + s 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < k), s' i := by
      intro k hk; have h := hpref (k + 1) (Nat.succ_le_succ hk)
      rw [sum_filter_lt_succ] at h; dsimp [s']; omega
    if h0 : s 0 = 1 then
      .cons .up (MotzkinStep.nextHeight?_up j)
        (MotzkinPath.ofDeltaSeq p (j + 1) l s' hvals' (by rw [h0] at hsum'; push_cast; omega)
          (fun k hk ↦ by have h := hpref' k hk; rw [h0] at h; push_cast; omega))
    else if h0' : s 0 = 0 then
      .cons .level (MotzkinStep.nextHeight?_level j)
        (MotzkinPath.ofDeltaSeq p j l s' hvals' (by rw [h0'] at hsum'; omega)
          (fun k hk ↦ by have h := hpref' k hk; rw [h0'] at h; omega))
    else
      have hs0 : s 0 = -1 := by rcases hvals 0 with h | h | h <;> first | exact h | contradiction
      have hjEq : j = (j - 1) + 1 := by have := pos_of_pref_neg_one hs0 hpref; omega
      hjEq ▸ .cons .down (MotzkinStep.nextHeight?_down_succ (j - 1))
        (MotzkinPath.ofDeltaSeq p (j - 1) l s' hvals' (by rw [hs0] at hsum'; omega)
          (fun k hk ↦ by have h := hpref' k hk; rw [hs0] at h; omega))

private theorem delta_step_ofDeltaSeq :
    ∀ (p j l : ℕ) (s : Fin p → ℤ) (hvals : ∀ i : Fin p, s i = -1 ∨ s i = 0 ∨ s i = 1)
      (hsum : (j : ℤ) + ∑ i : Fin p, s i = l)
      (hpref : ∀ k : ℕ, k ≤ p →
        0 ≤ (j : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < k), s i) (i : Fin p),
      ((MotzkinPath.ofDeltaSeq p j l s hvals hsum hpref).step i).delta = s i
  | 0, _, _, _, _, _, _, i => i.elim0
  | p + 1, j, l, s, hvals, hsum, hpref, i => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> dsimp only [MotzkinPath.ofDeltaSeq] <;>
      split_ifs with h0 h0'
    · simp [h0]
    · simp [h0']
    · have hs0 : s 0 = -1 := by rcases hvals 0 with h | h | h <;> first | exact h | contradiction
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 :=
        ⟨j - 1, by have := pos_of_pref_neg_one hs0 hpref; omega⟩; simp [hs0]
    · exact delta_step_ofDeltaSeq p (j + 1) l (fun x ↦ s x.succ) _ _ _ i'
    · exact delta_step_ofDeltaSeq p j l (fun x ↦ s x.succ) _ _ _ i'
    · have hs0 : s 0 = -1 := by rcases hvals 0 with h | h | h <;> first | exact h | contradiction
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 :=
        ⟨j - 1, by have := pos_of_pref_neg_one hs0 hpref; omega⟩
      exact delta_step_ofDeltaSeq p j' l (fun x ↦ s x.succ) _ _ _ i'

/-- Construct a `MotzkinPath n 0 0` from a `MotzkinStepSeq n`. -/
def MotzkinPath.ofStepSeq {n : ℕ} (s : MotzkinStepSeq n) : MotzkinPath n 0 0 :=
  MotzkinPath.ofDeltaSeq n 0 0 s.val s.property.1 (by simpa using s.property.2.1)
    (fun k hk ↦ by simpa using s.property.2.2 k hk)

@[simp] theorem MotzkinPath.delta_step_ofStepSeq {n : ℕ} (s : MotzkinStepSeq n) (i : Fin n) :
    ((MotzkinPath.ofStepSeq s).step i).delta = s.val i :=
  delta_step_ofDeltaSeq n 0 0 s.val s.property.1 _ _ i

/-- Equivalence between `MotzkinPath n 0 0` and `MotzkinStepSeq n`. -/
def motzkinPathEquivStepSeq (n : ℕ) : MotzkinPath n 0 0 ≃ MotzkinStepSeq n where
  toFun ω := ⟨fun i ↦ (ω.step i).delta, fun i ↦ (ω.step i).delta_mem_values,
    by simpa using ω.sum_delta_eq_sub, fun k hk ↦ by
      have h := ω.height_eq_add_sum_delta ⟨k, Nat.lt_succ_of_le hk⟩
      simp only [Nat.cast_zero, zero_add] at h; dsimp only; omega⟩
  invFun := MotzkinPath.ofStepSeq
  left_inv ω := MotzkinPath.step_injective (funext fun i ↦
    MotzkinStep.delta_injective (MotzkinPath.delta_step_ofStepSeq _ i))
  right_inv s := Subtype.ext (funext fun i ↦ MotzkinPath.delta_step_ofStepSeq s i)

@[simp] theorem motzkinPathEquivStepSeq_apply (n : ℕ) (ω : MotzkinPath n 0 0) :
    (motzkinPathEquivStepSeq n ω).val = fun i ↦ (ω.step i).delta := rfl

@[simp] theorem motzkinPathEquivStepSeq_symm_apply (n : ℕ) (s : MotzkinStepSeq n) :
    (motzkinPathEquivStepSeq n).symm s = MotzkinPath.ofStepSeq s := rfl

/-- A signed sequence `s : Fin (2 * n) → ℤ` is a Dyck step sequence if all values lie in
`{1, -1}`, its total sum vanishes, and all prefix sums are non-negative. -/
def IsDyckStepSeq {n : ℕ} (s : Fin (2 * n) → ℤ) : Prop :=
  (∀ i : Fin (2 * n), s i = 1 ∨ s i = -1) ∧ (∑ i : Fin (2 * n), s i = 0) ∧
    ∀ k : ℕ, k ≤ 2 * n → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < k), s i

@[simp, grind =] theorem isDyckStepSeq_iff {n : ℕ} (s : Fin (2 * n) → ℤ) :
    IsDyckStepSeq s ↔ (∀ i : Fin (2 * n), s i = 1 ∨ s i = -1) ∧ (∑ i : Fin (2 * n), s i = 0) ∧
      ∀ k : ℕ, k ≤ 2 * n → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < k), s i :=
  Iff.rfl

/-- Type of length-`2 * n` Dyck step sequences. -/
abbrev DyckStepSeq (n : ℕ) : Type := { s : Fin (2 * n) → ℤ // IsDyckStepSeq s }

/-- Every `DyckStepSeq n` is in particular a `MotzkinStepSeq (2 * n)`. -/
def DyckStepSeq.toMotzkinStepSeq {n : ℕ} (s : DyckStepSeq n) : MotzkinStepSeq (2 * n) :=
  ⟨s.val, fun i ↦ (s.property.1 i).elim (fun h ↦ Or.inr (Or.inr h))
      (fun h ↦ Or.inl h), s.property.2⟩

/-- Construct a `DyckPath (2 * n) 0 0` from a `DyckStepSeq n`. -/
def dyckPathOfStepSeq {n : ℕ} (s : DyckStepSeq n) : DyckPath (2 * n) 0 0 :=
  ⟨MotzkinPath.ofStepSeq s.toMotzkinStepSeq, fun t hlev ↦ by
    have hd := MotzkinPath.delta_step_ofStepSeq s.toMotzkinStepSeq t
    rw [hlev, MotzkinStep.delta_level] at hd
    rcases s.property.1 t with h | h <;> simp [DyckStepSeq.toMotzkinStepSeq, h] at hd⟩

@[simp] theorem coe_dyckPathOfStepSeq {n : ℕ} (s : DyckStepSeq n) :
    (dyckPathOfStepSeq s).val = MotzkinPath.ofStepSeq s.toMotzkinStepSeq := rfl

/-- Equivalence between `DyckPath (2 * n) 0 0` and `DyckStepSeq n`. -/
def dyckPathEquivStepSeq (n : ℕ) : DyckPath (2 * n) 0 0 ≃ DyckStepSeq n where
  toFun ω := ⟨fun i ↦ (ω.val.step i).delta, fun i ↦ by
      have hne := ω.property i
      cases hs : ω.val.step i with
      | up => exact Or.inl (by simp [hs])
      | level => exact False.elim (hne hs)
      | down => exact Or.inr (by simp [hs]),
    (motzkinPathEquivStepSeq (2 * n) ω.val).property.2.1, (motzkinPathEquivStepSeq
        (2 * n) ω.val).property.2.2⟩
  invFun := dyckPathOfStepSeq
  left_inv ω := Subtype.ext (MotzkinPath.step_injective (funext fun i ↦
    MotzkinStep.delta_injective (MotzkinPath.delta_step_ofStepSeq _ i)))
  right_inv s := Subtype.ext (funext fun i ↦ MotzkinPath.delta_step_ofStepSeq s.toMotzkinStepSeq i)

@[simp] theorem dyckPathEquivStepSeq_apply (n : ℕ) (ω : DyckPath (2 * n) 0 0) :
    (dyckPathEquivStepSeq n ω).val = fun i ↦ (ω.val.step i).delta := rfl

@[simp] theorem dyckPathEquivStepSeq_symm_apply (n : ℕ) (s : DyckStepSeq n) :
    (dyckPathEquivStepSeq n).symm s = dyckPathOfStepSeq s := rfl

private lemma count_U_sub_count_D_ofFn {m : ℕ} (g : Fin m → DyckStep) :
    ((List.ofFn g).count DyckStep.U : ℤ) - ((List.ofFn g).count DyckStep.D : ℤ) =
      ∑ i : Fin m, (if g i = DyckStep.U then (1 : ℤ) else -1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]; have ih' := ih (fun i ↦ g i.succ)
    cases hg : g 0 with
    | U =>
      simp only [List.count_cons_self, List.count_cons_of_ne (by simp : DyckStep.U ≠ .D),
        ↓reduceIte]; push_cast at ih' ⊢; omega
    | D =>
      simp only [List.count_cons_self, List.count_cons_of_ne (by simp : DyckStep.D ≠ .U),
        reduceCtorEq, ↓reduceIte]; push_cast at ih' ⊢; omega

private lemma count_U_sub_count_D_take_ofFn {m : ℕ} (f : Fin m → DyckStep) (k : ℕ) :
    ((List.ofFn f).take k |>.count DyckStep.U : ℤ) -
        ((List.ofFn f).take k |>.count DyckStep.D : ℤ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k),
        (if f i = DyckStep.U then (1 : ℤ) else -1) := by
  have htake : (List.ofFn f).take k = List.ofFn (fun i : Fin (min k m) ↦ f ⟨i.val, by omega⟩) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [htake, count_U_sub_count_D_ofFn]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun i _ ↦ by simp [lt_min_iff.mp i.isLt])
    (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.val, lt_min_iff.mpr ⟨hj, j.isLt⟩⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Convert a `DyckPath (2 * n) 0 0` into a `DyckWord` of semilength `n`. -/
def dyckPathToDyckWord {n : ℕ} (ω : DyckPath (2 * n) 0 0) :
    { p : DyckWord // p.semilength = n } :=
  let f : Fin (2 * n) → DyckStep := fun i ↦ if ω.val.step i = .up then DyckStep.U else DyckStep.D
  have hdelta : ∀ i : Fin (2 * n),
      (if f i = DyckStep.U then (1 : ℤ) else -1) = (ω.val.step i).delta := fun i ↦ by
    have hne := ω.property i; cases hs : ω.val.step i <;> simp [f, hs] at hne ⊢
  have hpref : ∀ k : ℕ,
      ((List.ofFn f).take k).count DyckStep.D ≤ ((List.ofFn f).take k).count DyckStep.U :=
    fun k ↦ by
      have hsub := count_U_sub_count_D_take_ofFn f k; simp_rw [hdelta] at hsub
      rw [show Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < k) =
        Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < min k
            (2 * n)) by ext i; simp [lt_min_iff]]
        at hsub
      have hnonneg := (dyckPathEquivStepSeq n ω).property.2.2 (min k (2 * n)) (min_le_right _ _)
      change 0 ≤ ∑ i ∈ _, (ω.val.step i).delta at hnonneg; omega
  have htot : (List.ofFn f).count DyckStep.U = (List.ofFn f).count DyckStep.D := by
    have hsub := count_U_sub_count_D_ofFn f; simp_rw [hdelta] at hsub
    have hzero := (dyckPathEquivStepSeq n ω).property.2.1
    change ∑ i : Fin (2 * n), (ω.val.step i).delta = 0 at hzero; omega
  let p : DyckWord := ⟨List.ofFn f, htot, hpref⟩
  ⟨p, by have h := p.two_mul_semilength_eq_length; change 2 * _ = (List.ofFn f).length at h
         rw [List.length_ofFn] at h; omega⟩

@[simp] theorem toList_dyckPathToDyckWord {n : ℕ} (ω : DyckPath (2 * n) 0 0) :
    (dyckPathToDyckWord ω).val.toList =
      List.ofFn (fun i : Fin (2 * n) ↦ if ω.val.step i = .up then DyckStep.U else DyckStep.D) := rfl

/-- Convert a `DyckWord` of semilength `n` into a `DyckPath (2 * n) 0 0`. -/
def dyckWordToDyckPath {n : ℕ} (p : { p : DyckWord // p.semilength = n }) :
    DyckPath (2 * n) 0 0 :=
  have hlen : p.val.toList.length = 2 * n := by
      rw [← p.val.two_mul_semilength_eq_length, p.property]
  let f : Fin (2 * n) → DyckStep := fun i ↦ p.val.toList[i.val]'(by omega)
  have hofFn : List.ofFn f = p.val.toList :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [f]
  let s : Fin (2 * n) → ℤ := fun i ↦ if f i = DyckStep.U then 1 else -1
  dyckPathOfStepSeq ⟨s, fun i ↦ by dsimp [s]; split_ifs <;> simp,
    by have hsub := count_U_sub_count_D_ofFn f
       rw [hofFn, p.val.count_U_eq_count_D, sub_self] at hsub; exact hsub.symm,
    fun k _ ↦ by
      have hsub := count_U_sub_count_D_take_ofFn f k; rw [hofFn] at hsub
      have hle := p.val.count_D_le_count_U k; dsimp [s]; omega⟩

/-- Step displacement of `dyckWordToDyckPath p` at index `i`. -/
theorem delta_step_dyckWordToDyckPath {n : ℕ}
    (p : { p : DyckWord // p.semilength = n }) (i : Fin (2 * n)) :
    ((dyckWordToDyckPath p).val.step i).delta =
      if p.val.toList[i.val]'(by rw [← p.val.two_mul_semilength_eq_length, p.property]; exact
          i.isLt) =
          DyckStep.U then (1 : ℤ) else -1 := by
  simp [dyckWordToDyckPath, DyckStepSeq.toMotzkinStepSeq]

@[simp] theorem step_dyckWordToDyckPath {n : ℕ}
    (p : { p : DyckWord // p.semilength = n }) (i : Fin (2 * n)) :
    (dyckWordToDyckPath p).val.step i =
      if p.val.toList[i.val]'(by rw [← p.val.two_mul_semilength_eq_length, p.property]; exact
          i.isLt) =
          DyckStep.U then .up else .down := by
  apply MotzkinStep.delta_injective; rw [delta_step_dyckWordToDyckPath]; split_ifs <;> simp

/-- Equivalence between `DyckPath (2 * n) 0 0` and `{ p : DyckWord // p.semilength = n }`. -/
def dyckPathEquivDyckWord (n : ℕ) :
    DyckPath (2 * n) 0 0 ≃ { p : DyckWord // p.semilength = n } where
  toFun := dyckPathToDyckWord
  invFun := dyckWordToDyckPath
  left_inv ω := Subtype.ext <| MotzkinPath.step_injective <| funext fun i ↦ by
    rw [step_dyckWordToDyckPath]; simp only [toList_dyckPathToDyckWord, List.getElem_ofFn]
    have hne := ω.property i; cases hs : ω.val.step i <;> simp [hs] at hne ⊢
  right_inv p := Subtype.ext <| DyckWord.ext <| by
    have hlen : p.val.toList.length = 2 * n := by
        rw [← p.val.two_mul_semilength_eq_length, p.property]
    refine List.ext_getElem (by simp [hlen]) fun i _ hi₂ ↦ ?_
    simp only [toList_dyckPathToDyckWord, List.getElem_ofFn, step_dyckWordToDyckPath]
    cases p.val.toList[i]'hi₂ <;> simp

@[simp] theorem dyckPathEquivDyckWord_apply (n : ℕ) (ω : DyckPath (2 * n) 0 0) :
    dyckPathEquivDyckWord n ω = dyckPathToDyckWord ω := rfl

@[simp] theorem dyckPathEquivDyckWord_symm_apply (n : ℕ)
    (p : { p : DyckWord // p.semilength = n }) :
    (dyckPathEquivDyckWord n).symm p = dyckWordToDyckPath p := rfl

/-- Height of a Dyck excursion at time `k` equals the excess of `U`s over `D`s in the first
`k` steps of the corresponding `DyckWord`. -/
theorem dyckPath_height_eq_count_U_sub_count_D {n : ℕ} (ω : DyckPath (2 * n) 0 0)
    (k : Fin (2 * n + 1)) :
    ω.val.height k =
      ((dyckPathEquivDyckWord n ω).val.toList.take k.val).count DyckStep.U -
        ((dyckPathEquivDyckWord n ω).val.toList.take k.val).count DyckStep.D := by
  have h1 := ω.val.height_eq_add_sum_delta k; simp only [Nat.cast_zero, zero_add] at h1
  have h2 := count_U_sub_count_D_take_ofFn
    (fun i : Fin (2 * n) ↦ if ω.val.step i = .up then DyckStep.U else DyckStep.D) k.val
  have hstep : ∀ i : Fin (2 * n),
      (if (if ω.val.step i = .up then DyckStep.U else DyckStep.D) = DyckStep.U
        then (1 : ℤ) else -1) = (ω.val.step i).delta := fun i ↦ by
    have hne := ω.property i; cases hs : ω.val.step i <;> simp [hs] at hne ⊢
  simp_rw [hstep] at h2; rw [dyckPathEquivDyckWord_apply, toList_dyckPathToDyckWord]; omega

/-- Exact cardinality of Dyck excursions of length `2 * n`: `catalan n`. -/
theorem card_dyckPath_zero (n : ℕ) : Fintype.card (DyckPath (2 * n) 0 0) = catalan n := by
  rw [Fintype.card_congr (dyckPathEquivDyckWord n), DyckWord.card_dyckWord_semilength_eq_catalan]

/-- Factorial-product identity for Catalan numbers in `ℕ`. -/
theorem catalan_mul_factorial_mul_factorial_succ (n : ℕ) :
    catalan n * n ! * (n + 1)! = (2 * n)! := by
  calc
    catalan n * n ! * (n + 1)! = ((n + 1) * catalan n) * n ! * n ! := by
      rw [Nat.factorial_succ]; ring
    _ = (2 * n).choose n * n ! * (2 * n - n)! := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose,
        show 2 * n - n = n by omega]
    _ = (2 * n)! := Nat.choose_mul_factorial_mul_factorial (by omega)

/-- Closed factorial formula for Catalan numbers over `ℚ`. -/
theorem catalan_cast_eq_factorial_div (n : ℕ) :
    (catalan n : ℚ) = ((2 * n)! : ℚ) / ((n ! : ℚ) * ((n + 1)! : ℚ)) := by
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))))]
  exact_mod_cast (by simpa [mul_assoc] using catalan_mul_factorial_mul_factorial_succ n)

/-! ### Concatenation, lifting, elevation, and first-return decompositions -/

namespace MotzkinPath

/-- Cast a `MotzkinPath` along a length equality `p = p'`. -/
def cast {p p' j l : ℕ} (h : p = p') (ω : MotzkinPath p j l) : MotzkinPath p' j l := h ▸ ω

@[simp] theorem cast_rfl {p j l : ℕ} (ω : MotzkinPath p j l) : ω.cast rfl = ω := rfl

@[simp] theorem cast_cast {p p' p'' j l : ℕ} (h₁ : p = p') (h₂ : p' = p'')
    (ω : MotzkinPath p j l) : (ω.cast h₁).cast h₂ = ω.cast (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

@[simp] theorem step_cast {p p' j l : ℕ} (h : p = p') (ω : MotzkinPath p j l) (i : Fin p') :
    (ω.cast h).step i = ω.step (Fin.cast h.symm i) := by subst h; rfl

@[simp] theorem height_cast {p p' j l : ℕ} (h : p = p') (ω : MotzkinPath p j l)
    (t : Fin (p' + 1)) :
    (ω.cast h).height t = ω.height (Fin.cast (congrArg (· + 1) h.symm) t) := by subst h; rfl

@[simp, grind =] theorem isDyck_cast_iff {p p' j l : ℕ} (h : p = p') (ω : MotzkinPath p j l) :
    (ω.cast h).IsDyck ↔ ω.IsDyck := by subst h; rfl

/-- Concatenate two Motzkin paths `ω₁ : MotzkinPath p j k` and `ω₂ : MotzkinPath q k l` into a
path of length `p + q` from `j` to `l`. -/
def append {p q j k l : ℕ} :
    MotzkinPath p j k → MotzkinPath q k l → MotzkinPath (p + q) j l
  | .nil _, ω₂ => ω₂.cast (Nat.zero_add q).symm
  | .cons s hs tail, ω₂ => (cons s hs (tail.append ω₂)).cast (Nat.succ_add _ q).symm

@[simp] theorem append_nil_left {q k l : ℕ} (ω₂ : MotzkinPath q k l) :
    (nil k).append ω₂ = ω₂.cast (Nat.zero_add q).symm := rfl

@[simp] theorem append_cons_left {p q j k m l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k m) (ω₂ : MotzkinPath q m l) :
    (cons s hs tail).append ω₂ = (cons s hs (tail.append ω₂)).cast (Nat.succ_add p q).symm := rfl

@[simp] theorem append_nil_right {p j l : ℕ} (ω : MotzkinPath p j l) : ω.append (nil l) = ω := by
  induction ω with | nil _ => rfl | cons _ _ _ ih => rw [append_cons_left, ih]; rfl

/-- Steps of `ω₁.append ω₂` on the left half `[0, p)` come from `ω₁`. -/
theorem step_append_left {p q j k l : ℕ} (ω₁ : MotzkinPath p j k) (ω₂ : MotzkinPath q k l)
    (i : Fin p) : (ω₁.append ω₂).step (Fin.castAdd q i) = ω₁.step i := by
  induction ω₁ with
  | nil _ => exact i.elim0
  | @cons p' _ _ _ _ _ _ ih =>
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [append_cons_left, step_cast,
        show Fin.cast (Nat.succ_add p' q) (Fin.castAdd q (0 : Fin (p' + 1))) = 0 from rfl,
        step_cons_zero, step_cons_zero]
    · rw [append_cons_left, step_cast,
        show Fin.cast (Nat.succ_add p' q) (Fin.castAdd q i'.succ) = (Fin.castAdd q i').succ from
          rfl, step_cons_succ, step_cons_succ, ih]

/-- Steps of `ω₁.append ω₂` on the right half `[p, p + q)` come from `ω₂`. -/
theorem step_append_right {p q j k l : ℕ} (ω₁ : MotzkinPath p j k) (ω₂ : MotzkinPath q k l)
    (i : Fin q) : (ω₁.append ω₂).step (Fin.natAdd p i) = ω₂.step i := by
  induction ω₁ with
  | nil _ => rw [append_nil_left, step_cast,
      show Fin.cast (Nat.zero_add q) (Fin.natAdd 0 i) = i from Fin.ext (by simp)]
  | @cons p' _ _ _ _ _ _ ih =>
    rw [append_cons_left, step_cast,
      show Fin.cast (Nat.succ_add p' q) (Fin.natAdd (p' + 1) i) = (Fin.natAdd p' i).succ from
        Fin.ext (by simp; omega), step_cons_succ, ih]

/-- Heights of `ω₁.append ω₂` on `[0, p]` agree with `ω₁.height`. -/
theorem height_append_left {p q j k l : ℕ} (ω₁ : MotzkinPath p j k) (ω₂ : MotzkinPath q k l)
    (t : Fin (p + 1)) : (ω₁.append ω₂).height ⟨t.val, by omega⟩ = ω₁.height t := by
  induction ω₁ with
  | nil _ =>
    rw [Fin.eq_zero t, append_nil_left, height_cast, height_nil,
      show Fin.cast (congrArg (· + 1) (Nat.zero_add q))
        (⟨(0 : Fin 1).val, by omega⟩ : Fin (0 + q + 1)) = 0 from rfl, height_zero]
  | @cons p' _ _ _ _ _ _ ih =>
    refine Fin.cases ?_ (fun t' ↦ ?_) t
    · rw [append_cons_left, height_cast, height_cons_zero,
        show Fin.cast (congrArg (· + 1) (Nat.succ_add p' q))
          (⟨(0 : Fin (p' + 2)).val, by omega⟩ : Fin (p' + 1 + q + 1)) =
              0 from rfl, height_cons_zero]
    · rw [append_cons_left, height_cast, height_cons_succ,
        show Fin.cast (congrArg (· + 1) (Nat.succ_add p' q))
          (⟨t'.succ.val, by omega⟩ : Fin (p' + 1 + q + 1)) =
          (⟨t'.val, by omega⟩ : Fin (p' + q + 1)).succ from rfl, height_cons_succ, ih ω₂ t']

/-- Heights of `ω₁.append ω₂` on `[p, p + q]` agree with `ω₂.height`. -/
theorem height_append_right {p q j k l : ℕ} (ω₁ : MotzkinPath p j k) (ω₂ : MotzkinPath q k l)
    (t : Fin (q + 1)) : (ω₁.append ω₂).height ⟨p + t.val, by omega⟩ = ω₂.height t := by
  induction ω₁ with
  | nil _ =>
    rw [append_nil_left, height_cast, show Fin.cast (congrArg (· + 1) (Nat.zero_add q))
      (⟨0 + t.val, by omega⟩ : Fin (0 + q + 1)) = t from Fin.ext (by simp)]
  | @cons p' _ _ _ _ _ _ ih =>
    rw [append_cons_left, height_cast, show Fin.cast (congrArg (· + 1) (Nat.succ_add p' q))
      (⟨(p' + 1) + t.val, by omega⟩ : Fin (p' + 1 + q + 1)) =
      (⟨p' + t.val, by omega⟩ : Fin (p' + q + 1)).succ from Fin.ext (by simp; omega),
      height_cons_succ, ih ω₂]

@[simp, grind =] theorem isDyck_append_iff {p q j k l : ℕ} (ω₁ : MotzkinPath p j k)
    (ω₂ : MotzkinPath q k l) : (ω₁.append ω₂).IsDyck ↔ ω₁.IsDyck ∧ ω₂.IsDyck := by
  simp only [isDyck_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ step_append_left ω₁ ω₂ i ▸ h _,
    fun i ↦ step_append_right ω₁ ω₂ i ▸ h _⟩, fun ⟨h₁, h₂⟩ t ↦ ?_⟩
  rcases lt_or_ge t.val p with hlt | hge
  · rw [show t = Fin.castAdd q ⟨t.val, hlt⟩ from rfl, step_append_left]; exact h₁ _
  · rw [show t = Fin.natAdd p ⟨t.val - p, by omega⟩ from Fin.ext (by simp; omega),
      step_append_right]; exact h₂ _

/-- Shift every height of a Motzkin path upwards by `d`. -/
def liftHeight (d : ℕ) : ∀ {p j l : ℕ}, MotzkinPath p j l → MotzkinPath p (j + d) (l + d)
  | _, _, _, .nil j => .nil (j + d)
  | _, _, _, .cons s hs tail =>
    .cons s (MotzkinStep.add_right_nextHeight? d hs) (tail.liftHeight d)

@[simp, grind =] theorem step_liftHeight (d : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l)
    (i : Fin p) : (ω.liftHeight d).step i = ω.step i := by
  induction ω with | nil _ => exact i.elim0 | cons _ _ _ ih => exact Fin.cases rfl ih i

@[simp, grind =] theorem height_liftHeight (d : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l)
    (t : Fin (p + 1)) : (ω.liftHeight d).height t = ω.height t + d := by
  induction ω with | nil _ => simp [liftHeight] | cons _ _ _ ih => exact Fin.cases rfl ih t

@[simp, grind =] theorem isDyck_liftHeight_iff (d : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) :
    (ω.liftHeight d).IsDyck ↔ ω.IsDyck := by simp [isDyck_iff]

@[simp] theorem step_snoc_castSucc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) (i : Fin p) : (ω.snoc s hs).step i.castSucc = ω.step i := by
  induction ω with
  | nil _ => exact i.elim0
  | cons _ _ _ ih =>
    exact Fin.cases (by rw [snoc_cons]; rfl) (fun i' ↦ by rw [snoc_cons]; exact ih hs i') i

@[simp] theorem step_snoc_last {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) : (ω.snoc s hs).step (Fin.last p) = s := by
  induction ω with
  | nil _ => rw [snoc_nil]; rfl
  | cons _ _ _ ih => rw [snoc_cons, ← Fin.succ_last, step_cons_succ]; exact ih hs

@[simp] theorem height_snoc_castSucc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) (t : Fin (p + 1)) :
    (ω.snoc s hs).height t.castSucc = ω.height t := by
  induction ω with
  | nil _ => rw [Fin.eq_zero t, snoc_nil]; rfl
  | cons _ _ _ ih =>
    exact Fin.cases (by rw [snoc_cons]; rfl) (fun t' ↦ by rw [snoc_cons]; exact ih hs t') t

/-- Final height of `ω.snoc s hs`. -/
theorem height_snoc_last {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) : (ω.snoc s hs).height (Fin.last (p + 1)) = l := height_last _

@[simp, grind =] theorem isDyck_snoc_iff {p j k l : ℕ} (ω : MotzkinPath p j k)
    (s : MotzkinStep) (hs : s.nextHeight? k = some l) :
    (ω.snoc s hs).IsDyck ↔ ω.IsDyck ∧ s ≠ .level := by
  induction ω with | nil _ => simp [snoc_nil] | cons _ _ _ ih => simp [snoc_cons, ih, and_assoc]

/-- Elevate an excursion `ω : MotzkinPath p 0 0` by prepending an up-step, lifting all heights
by `1`, and appending a down-step: `U · ω · D`. -/
def elevate {p : ℕ} (ω : MotzkinPath p 0 0) : MotzkinPath (p + 2) 0 0 :=
  cons .up (MotzkinStep.nextHeight?_up 0)
    ((ω.liftHeight 1).snoc .down (MotzkinStep.nextHeight?_down_succ 0))

/-- Defining equation for `MotzkinPath.elevate`. -/
theorem elevate_def {p : ℕ} (ω : MotzkinPath p 0 0) :
    ω.elevate = cons .up (MotzkinStep.nextHeight?_up 0)
      ((ω.liftHeight 1).snoc .down (MotzkinStep.nextHeight?_down_succ 0)) := rfl

@[simp] theorem step_elevate_zero {p : ℕ} (ω : MotzkinPath p 0 0) : ω.elevate.step 0 = .up := rfl

@[simp] theorem step_elevate_last {p : ℕ} (ω : MotzkinPath p 0 0) :
    ω.elevate.step (Fin.last (p + 1)) = .down := by
  rw [elevate_def, ← Fin.succ_last, step_cons_succ, step_snoc_last]

@[simp] theorem step_elevate_succ_castSucc {p : ℕ} (ω : MotzkinPath p 0 0) (i : Fin p) :
    ω.elevate.step i.castSucc.succ = ω.step i := by
  rw [elevate_def, step_cons_succ, step_snoc_castSucc, step_liftHeight]

@[simp] theorem height_elevate_zero {p : ℕ} (ω : MotzkinPath p 0 0) : ω.elevate.height 0 = 0 := rfl

/-- Final height of `ω.elevate`. -/
theorem height_elevate_last {p : ℕ} (ω : MotzkinPath p 0 0) :
    ω.elevate.height (Fin.last (p + 2)) = 0 := height_last _

@[simp] theorem height_elevate_succ_castSucc {p : ℕ} (ω : MotzkinPath p 0 0)
    (t : Fin (p + 1)) : ω.elevate.height t.castSucc.succ = ω.height t + 1 := by
  rw [elevate_def, height_cons_succ, height_snoc_castSucc, height_liftHeight]

@[simp, grind =] theorem isDyck_elevate_iff {p : ℕ} (ω : MotzkinPath p 0 0) :
    ω.elevate.IsDyck ↔ ω.IsDyck := by
  rw [elevate_def, isDyck_cons, isDyck_snoc_iff, isDyck_liftHeight_iff]; simp

private lemma sum_subpath_delta' {p j l : ℕ} (ω : MotzkinPath p j l) {a b k : ℕ}
    (hab : a ≤ b) (hb : b ≤ p) (hk : k ≤ b - a) :
    (ω.height ⟨a, by omega⟩ : ℤ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (b - a) ↦ i.val < k),
          (ω.step ⟨a + i.val, by omega⟩).delta =
      (ω.height ⟨a + k, by omega⟩ : ℤ) := by
  have ha := ω.height_eq_add_sum_delta ⟨a, by omega⟩
  have hak := ω.height_eq_add_sum_delta ⟨a + k, by omega⟩
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (b - a) ↦ i.val < k),
      (ω.step ⟨a + i.val, by omega⟩).delta =
      ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ a ≤ t.val ∧ t.val < a + k), (ω.step t).delta := by
    refine Finset.sum_bij (fun i _ ↦ ⟨a + i.val, by omega⟩)
      (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
      (fun _ _ _ _ heq ↦ Fin.ext (by have := Fin.mk.inj heq; omega)) (fun t ht ↦ ?_)
      (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨⟨t.val - a, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
  have hunion : Finset.univ.filter (fun t : Fin p ↦ t.val < a + k) =
      Finset.univ.filter (fun t : Fin p ↦ t.val < a) ∪
        Finset.univ.filter (fun t : Fin p ↦ a ≤ t.val ∧ t.val < a + k) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun t : Fin p ↦ t.val < a))
      (Finset.univ.filter (fun t : Fin p ↦ a ≤ t.val ∧ t.val < a + k)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  rw [hunion, Finset.sum_union hdisj] at hak
  rw [hbij, ha, hak]; ring

/-- Extract the contiguous subpath of `ω : MotzkinPath p j l` between step indices `a` and `b`. -/
def subpath {p j l : ℕ} (ω : MotzkinPath p j l) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p) :
    MotzkinPath (b - a) (ω.height ⟨a, by omega⟩) (ω.height ⟨b, by omega⟩) :=
  MotzkinPath.ofDeltaSeq (b - a) (ω.height ⟨a, by omega⟩) (ω.height ⟨b, by omega⟩)
    (fun i ↦ (ω.step ⟨a + i.val, by omega⟩).delta) (fun _ ↦ (ω.step _).delta_mem_values)
    (by
      rw [show (Finset.univ : Finset (Fin (b - a))) =
        Finset.univ.filter (fun i : Fin (b - a) ↦ i.val < b - a) by ext i; simp]
      have hsp := sum_subpath_delta' ω hab hb le_rfl
      have habk : a + (b - a) = b := by omega
      simpa [habk] using hsp)
    (fun k hk ↦ by rw [sum_subpath_delta' ω hab hb hk]; exact Int.natCast_nonneg _)

@[simp] theorem step_subpath {p j l : ℕ} (ω : MotzkinPath p j l) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ p) (i : Fin (b - a)) :
    (ω.subpath a b hab hb).step i = ω.step ⟨a + i.val, by omega⟩ := by
  apply MotzkinStep.delta_injective; rw [subpath, delta_step_ofDeltaSeq]

/-- Height along `MotzkinPath.subpath` equals the shifted height of the ambient path. -/
theorem height_subpath {p j l : ℕ} (ω : MotzkinPath p j l) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ p) (t : Fin (b - a + 1)) :
    (ω.subpath a b hab hb).height t = ω.height ⟨a + t.val, by omega⟩ := by
  have h1 := (ω.subpath a b hab hb).height_eq_add_sum_delta t; simp_rw [step_subpath] at h1
  have h2 := sum_subpath_delta' ω hab hb (Nat.le_of_lt_succ t.isLt); omega

/-- Cast the start and end heights of a `MotzkinPath` along equalities. -/
def castHeight {p j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (ω : MotzkinPath p j₁ l₁) : MotzkinPath p j₂ l₂ := hl ▸ hj ▸ ω

@[simp] theorem castHeight_rfl {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.castHeight rfl rfl = ω := rfl

@[simp] theorem step_castHeight {p j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (ω : MotzkinPath p j₁ l₁) (i : Fin p) : (ω.castHeight hj hl).step i = ω.step i := by
  subst hj; subst hl; rfl

@[simp] theorem height_castHeight {p j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (ω : MotzkinPath p j₁ l₁) (t : Fin (p + 1)) : (ω.castHeight hj hl).height t = ω.height t := by
  subst hj; subst hl; rfl

/-- Transition lemma for `MotzkinStep.nextHeight?` after subtracting `d` from endpoints. -/
theorem sub_of_le_nextHeight? {j k d : ℕ} {s : MotzkinStep} (hdj : d ≤ j) (hdk : d ≤ k)
    (hs : s.nextHeight? j = some k) : s.nextHeight? (j - d) = some (k - d) := by
  cases s with
  | up => rw [MotzkinStep.nextHeight?_up] at hs ⊢; obtain rfl := Option.some.inj hs; congr 1; omega
  | level => rw [MotzkinStep.nextHeight?_level] at hs ⊢; obtain rfl := Option.some.inj hs; rfl
  | down =>
    cases j with
    | zero => simp at hs
    | succ j' =>
      rw [MotzkinStep.nextHeight?_down_succ] at hs; obtain rfl := Option.some.inj hs
      rw [show j' + 1 - d = (j' - d) + 1 by omega, MotzkinStep.nextHeight?_down_succ]

/-- Lower every height of a Motzkin path by `d` when all intermediate heights are at least `d`. -/
def lowerHeight (d : ℕ) : ∀ {p j' l' : ℕ} (ω : MotzkinPath p j' l'),
    (∀ t : Fin (p + 1), d ≤ ω.height t) → MotzkinPath p (j' - d) (l' - d)
  | _, j', _, .nil _, _ => .nil (j' - d)
  | _, _, _, .cons (k := k') s hs tail, h =>
    have h1 : d ≤ k' := by have ht := h (0 : Fin _).succ; rwa [height_cons_succ, height_zero] at ht
    .cons s (sub_of_le_nextHeight? (by simpa using h 0) h1 hs)
      (lowerHeight d tail (fun t ↦ by simpa using h t.succ))

@[simp] theorem step_lowerHeight (d : ℕ) :
    ∀ {p j' l' : ℕ} (ω : MotzkinPath p j' l') (h : ∀ t : Fin (p + 1), d ≤ ω.height t) (i : Fin p),
      (lowerHeight d ω h).step i = ω.step i
  | _, _, _, .nil _, _, i => i.elim0
  | _, _, _, .cons _ _ tail, h, i =>
    Fin.cases (by rfl) (fun i' ↦ step_lowerHeight d tail (fun t ↦ by simpa using h t.succ) i') i

/-- First-return index set is nonempty for a path from `1` to `0`. -/
theorem firstReturn_aux_nonempty {n : ℕ} (rest : MotzkinPath n 1 0) :
    (Finset.univ.filter (fun t : Fin n ↦ rest.height t.succ = 0)).Nonempty := by
  cases n with
  | zero => cases rest
  | succ m => exact ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rest.height_last⟩⟩

/-- Properties of the first return to `0` of a path `rest : MotzkinPath n 1 0`. -/
theorem firstReturn_step_down {n : ℕ} (rest : MotzkinPath n 1 0) :
    let S := Finset.univ.filter (fun t : Fin n ↦ rest.height t.succ = 0)
    let k := S.min' (firstReturn_aux_nonempty rest)
    rest.height k.succ = 0 ∧ (∀ t : Fin (k.val + 1), 1 ≤ rest.height ⟨t.val, by omega⟩) ∧
      rest.height k.castSucc = 1 ∧ rest.step k = .down := by
  intro S k
  have hk_mem : rest.height k.succ = 0 := (Finset.mem_filter.mp (Finset.min'_mem S _)).2
  have hge1 : ∀ t : Fin (k.val + 1), 1 ≤ rest.height ⟨t.val, by omega⟩ := fun t ↦ by
    rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
    · rw [show (⟨t.val, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext ht0, height_zero]
    · let u : Fin n := ⟨t.val - 1, by have := t.isLt; omega⟩
      have hu_not : u ∉ S := fun hm ↦
        not_lt_of_ge (Finset.min'_le S _ hm) (Fin.lt_def.mpr (by have := t.isLt; dsimp [u]; omega))
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu_not
      rw [show (⟨t.val, by omega⟩ : Fin (n + 1)) = u.succ from Fin.ext (by simp [u]; omega)]
      exact Nat.pos_of_ne_zero hu_not
  have hcast_ge : 1 ≤ rest.height k.castSucc := hge1 ⟨k.val, Nat.lt_succ_self k.val⟩
  have htrans := rest.nextHeight?_height_castSucc k; rw [hk_mem] at htrans
  cases hs : rest.step k with
  | up => rw [hs, MotzkinStep.nextHeight?_up] at htrans; cases htrans
  | level => rw [hs, MotzkinStep.nextHeight?_level] at htrans; have := Option.some.inj htrans; omega
  | down =>
    rw [hs] at htrans
    cases hy : rest.height k.castSucc with
    | zero => omega
    | succ y' =>
      rw [hy, MotzkinStep.nextHeight?_down_succ] at htrans
      have := Option.some.inj htrans; exact ⟨hk_mem, hge1, by omega, rfl⟩

/-- Split a path `rest : MotzkinPath n 1 0` at its first visit to height `0`. -/
def firstReturnSplit {n : ℕ} (rest : MotzkinPath n 1 0) :
    Σ k : Fin n, MotzkinPath k.val 0 0 × MotzkinPath (n - 1 - k.val) 0 0 :=
  let k := (Finset.univ.filter (fun t : Fin n ↦ rest.height t.succ = 0)).min'
    (firstReturn_aux_nonempty rest)
  have hinfo := firstReturn_step_down rest
  have h0 : rest.height ⟨0, by omega⟩ = 1 := by
    rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (by simp), rest.height_zero]
  let ω₁ := ((rest.subpath 0 k.val
      (Nat.zero_le _) k.isLt.le).castHeight h0 hinfo.2.2.1).lowerHeight 1
    fun t ↦ by rw [height_castHeight, height_subpath]; simpa only [zero_add] using hinfo.2.1 t
  let ω₂ := ((rest.subpath (k.val + 1) n k.isLt le_rfl).castHeight hinfo.1 rest.height_last).cast
    (by omega)
  ⟨k, ω₁, ω₂⟩

end MotzkinPath

/-- Injectivity of `MotzkinStep.nextHeight? j .level`. -/
theorem nextHeight?_level_inj {j k : ℕ} (h : MotzkinStep.nextHeight? j .level = some k) : j = k :=
  Option.some.inj (by rwa [MotzkinStep.nextHeight?_level] at h)

/-- Injectivity of `MotzkinStep.nextHeight? j .up`. -/
theorem nextHeight?_up_inj {j k : ℕ} (h : MotzkinStep.nextHeight? j .up = some k) : j + 1 = k :=
  Option.some.inj (by rwa [MotzkinStep.nextHeight?_up] at h)

private lemma sigma_motzkin_ext {n : ℕ} {k₁ k₂ : Fin n} (hk : k₁ = k₂)
    {a₁ : MotzkinPath k₁.val 0 0} {b₁ : MotzkinPath (n - 1 - k₁.val) 0 0}
    {a₂ : MotzkinPath k₂.val 0 0} {b₂ : MotzkinPath (n - 1 - k₂.val) 0 0}
    (ha : a₁ = a₂.cast (by rw [hk])) (hb : b₁ = b₂.cast (by rw [hk])) :
    (⟨k₁, a₁, b₁⟩ : Σ k : Fin n, MotzkinPath k.val 0 0 × MotzkinPath (n - 1 - k.val) 0 0) =
      ⟨k₂, a₂, b₂⟩ := by
  subst hk; simp only [MotzkinPath.cast_rfl] at ha hb; subst ha hb; rfl

/-- Forward map for `motzkinFirstReturnEquiv`. -/
def motzkinFirstReturnFwd (n : ℕ) :
    MotzkinPath (n + 1) 0 0 →
      MotzkinPath n 0 0 ⊕ Σ k : Fin n, MotzkinPath k.val 0 0 × MotzkinPath (n - 1 - k.val) 0 0
  | .cons .level hs tail => Sum.inl (tail.castHeight (nextHeight?_level_inj hs).symm rfl)
  | .cons .down hs _ => False.elim (by simp at hs)
  | .cons .up hs tail =>
    Sum.inr (MotzkinPath.firstReturnSplit (tail.castHeight (nextHeight?_up_inj hs).symm rfl))

@[simp] theorem motzkinFirstReturnFwd_cons_level {n m : ℕ}
    (hs : MotzkinStep.nextHeight? 0 .level = some m) (tail : MotzkinPath n m 0) :
    motzkinFirstReturnFwd n (.cons .level hs tail) =
      Sum.inl (tail.castHeight (nextHeight?_level_inj hs).symm rfl) := rfl

@[simp] theorem motzkinFirstReturnFwd_cons_up {n m : ℕ}
    (hs : MotzkinStep.nextHeight? 0 .up = some m) (tail : MotzkinPath n m 0) :
    motzkinFirstReturnFwd n (.cons .up hs tail) =
      Sum.inr (MotzkinPath.firstReturnSplit (tail.castHeight (nextHeight?_up_inj hs).symm rfl)) :=
  rfl

/-- First-return decomposition for Motzkin excursions of length `n + 1`: either the path starts
with a level step followed by a length-`n` excursion, or it starts with an up-step and first
returns to height `0` after `k + 2` steps (`k : Fin n`), splitting into an elevated excursion of
length `k` and a trailing excursion of length `n - 1 - k`. -/
def motzkinFirstReturnEquiv (n : ℕ) :
    MotzkinPath (n + 1) 0 0 ≃
      MotzkinPath n 0 0 ⊕ Σ k : Fin n, MotzkinPath k.val 0 0 × MotzkinPath (n - 1 - k.val) 0 0 where
  toFun := motzkinFirstReturnFwd n
  invFun x := match x with
    | Sum.inl tail => .cons .level (MotzkinStep.nextHeight?_level 0) tail
    | Sum.inr ⟨k, ω₁, ω₂⟩ => (ω₁.elevate.append ω₂).cast (by have := k.isLt; omega)
  left_inv ω := by
    cases ω with
    | @cons _ _ m _ s hs tail =>
      cases s with
      | level => obtain rfl : m = 0 := (nextHeight?_level_inj hs).symm; rfl
      | down => simp at hs
      | up =>
        obtain rfl : m = 1 := (nextHeight?_up_inj hs).symm
        dsimp only; rw [motzkinFirstReturnFwd_cons_up, MotzkinPath.castHeight_rfl]
        dsimp only [MotzkinPath.firstReturnSplit]
        let k := (Finset.univ.filter (fun t : Fin n ↦ tail.height t.succ = 0)).min'
          (MotzkinPath.firstReturn_aux_nonempty tail)
        have hlen' : n + 1 = k.val + 2 + (n - 1 - k.val) := by have := k.isLt; omega
        have hinfo := MotzkinPath.firstReturn_step_down tail
        refine MotzkinPath.step_injective (funext fun i ↦ Fin.cases ?_ (fun i' ↦ ?_) i)
        · simp only [MotzkinPath.step_cast, MotzkinPath.step_cons_zero]
          rw [show Fin.cast hlen' 0 = Fin.castAdd (n - 1 - k.val) 0 from rfl,
            MotzkinPath.step_append_left, MotzkinPath.step_elevate_zero]
        · simp only [MotzkinPath.step_cast, MotzkinPath.step_cons_succ]
          rcases lt_trichotomy i'.val k.val with hlt | heq | hgt
          · rw [show Fin.cast hlen' i'.succ =
              Fin.castAdd (n - 1 - k.val) (⟨i'.val, hlt⟩ : Fin k.val).castSucc.succ from rfl,
              MotzkinPath.step_append_left, MotzkinPath.step_elevate_succ_castSucc,
              MotzkinPath.step_lowerHeight, MotzkinPath.step_castHeight, MotzkinPath.step_subpath]
            congr 1; exact Fin.ext (zero_add _)
          · rw [show Fin.cast hlen' i'.succ =
              Fin.castAdd (n - 1 - k.val) (Fin.last (k.val + 1)) from
              Fin.ext (by simp [heq]), MotzkinPath.step_append_left, MotzkinPath.step_elevate_last]
            have hk_down : tail.step k = .down := hinfo.2.2.2
            exact hk_down ▸ congrArg tail.step (Fin.ext heq.symm)
          · rw [show Fin.cast hlen' i'.succ =
              Fin.natAdd (k.val + 2) ⟨i'.val - k.val - 1, by omega⟩ from
              Fin.ext (by simp; omega), MotzkinPath.step_append_right, MotzkinPath.step_cast,
              MotzkinPath.step_castHeight, MotzkinPath.step_subpath]
            congr 1; exact Fin.ext (by dsimp [k]; omega)
  right_inv := fun
    | Sum.inl _ => rfl
    | Sum.inr ⟨k, ω₁, ω₂⟩ => by
      have hlen : k.val + 2 + (n - 1 - k.val) = n + 1 := by have := k.isLt; omega
      let ω := (ω₁.elevate.append ω₂).cast hlen
      have h0 : ω.step 0 = .up := by
        dsimp [ω]; rw [MotzkinPath.step_cast,
          show Fin.cast hlen.symm 0 = Fin.castAdd (n - 1 - k.val) 0 from rfl,
          MotzkinPath.step_append_left, MotzkinPath.step_elevate_zero]
      obtain ⟨rest, hrest⟩ : ∃ rest : MotzkinPath n 1 0,
          ω = MotzkinPath.cons .up (MotzkinStep.nextHeight?_up 0) rest := by
        cases hω : ω with
        | @cons _ _ m _ s hs tail =>
          have hs0 : s = .up := by rw [← MotzkinPath.step_cons_zero s hs tail, ← hω, h0]
          subst hs0; obtain rfl : 1 = m := Option.some.inj hs; exact ⟨tail, rfl⟩
      change motzkinFirstReturnFwd n ω = Sum.inr ⟨k, ω₁, ω₂⟩
      rw [hrest, motzkinFirstReturnFwd_cons_up, MotzkinPath.castHeight_rfl]
      dsimp only [MotzkinPath.firstReturnSplit]
      have hht : ∀ t : Fin n, rest.height t.succ =
          (ω₁.elevate.append ω₂).height ⟨t.val + 2, by have := k.isLt; omega⟩ := fun t ↦ by
        have h1 : rest.height t.succ = ω.height t.succ.succ := by
          rw [hrest, MotzkinPath.height_cons_succ]
        rw [h1]; dsimp [ω]; rw [MotzkinPath.height_cast]; rfl
      set S := Finset.univ.filter (fun t : Fin n ↦ rest.height t.succ = 0)
      set k' := S.min' (MotzkinPath.firstReturn_aux_nonempty rest)
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hht k, show (⟨k.val + 2, by omega⟩ : Fin (k.val + 2 + (n - 1 - k.val) + 1)) =
          ⟨(k.val + 2) + (0 : Fin (n - 1 - k.val + 1)).val, by omega⟩ from rfl,
          MotzkinPath.height_append_right, MotzkinPath.height_zero]⟩
      have hk_le : k ≤ k' := by
        by_contra! hlt
        have hmem' := (Finset.mem_filter.mp
          (Finset.min'_mem S (MotzkinPath.firstReturn_aux_nonempty rest))).2
        have hlt2 : k'.val + 2 < k.val + 2 + 1 :=
          Nat.lt_succ_of_lt (Nat.add_lt_add_right (Fin.lt_def.mp hlt) 2)
        have hk'_lt_k : k'.val + 1 < k.val + 1 := Nat.add_lt_add_right (Fin.lt_def.mp hlt) 1
        rw [hht k', show (⟨k'.val + 2, by have := k.isLt; omega⟩ :
          Fin (k.val + 2 + (n - 1 - k.val) + 1)) =
              ⟨(⟨k'.val + 2, hlt2⟩ : Fin (k.val + 3)).val, by omega⟩
          from rfl, MotzkinPath.height_append_left,
          show (⟨k'.val + 2, hlt2⟩ : Fin (k.val + 3)) =
            (⟨k'.val + 1, hk'_lt_k⟩ : Fin (k.val + 1)).castSucc.succ from rfl,
          MotzkinPath.height_elevate_succ_castSucc] at hmem'
        omega
      have hk_eq : k' = k := le_antisymm (Finset.min'_le S k hk_mem) hk_le
      have hstep_rest : ∀ i : Fin n, rest.step i =
          (ω₁.elevate.append ω₂).step (Fin.cast hlen.symm i.succ) := fun i ↦ by
        have h1 : rest.step i = ω.step i.succ := by rw [hrest, MotzkinPath.step_cons_succ]
        rw [h1]; dsimp [ω]; rw [MotzkinPath.step_cast]
      congr 1
      have hk_val : ((Finset.univ.filter (fun t : Fin n ↦ rest.height t.succ = 0)).min'
          (MotzkinPath.firstReturn_aux_nonempty rest)).val = k.val := congrArg Fin.val hk_eq
      refine sigma_motzkin_ext hk_eq ?_ ?_ <;> refine MotzkinPath.step_injective (funext fun i ↦ ?_)
      · rw [MotzkinPath.step_lowerHeight, MotzkinPath.step_castHeight, MotzkinPath.step_subpath,
          hstep_rest, MotzkinPath.step_cast,
          ← MotzkinPath.step_elevate_succ_castSucc ω₁ (Fin.cast hk_val i),
          ← MotzkinPath.step_append_left ω₁.elevate ω₂]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [MotzkinPath.step_cast, MotzkinPath.step_castHeight, MotzkinPath.step_subpath,
          hstep_rest, MotzkinPath.step_cast, ← MotzkinPath.step_append_right ω₁.elevate ω₂]
        congr 1; exact Fin.ext (by dsimp; omega)

@[simp] theorem motzkinFirstReturnEquiv_symm_inl (n : ℕ) (tail : MotzkinPath n 0 0) :
    (motzkinFirstReturnEquiv n).symm (Sum.inl tail) =
      MotzkinPath.cons .level (MotzkinStep.nextHeight?_level 0) tail := rfl

@[simp] theorem motzkinFirstReturnEquiv_symm_inr (n : ℕ) (k : Fin n) (ω₁ : MotzkinPath k.val 0 0)
    (ω₂ : MotzkinPath (n - 1 - k.val) 0 0) :
    (motzkinFirstReturnEquiv n).symm (Sum.inr ⟨k, ω₁, ω₂⟩) =
      (ω₁.elevate.append ω₂).cast (by have := k.isLt; omega) := rfl

private lemma cast_elevate_append_cast {a a' b b' c : ℕ} (ha : a = a') (hb : b = b')
    (hc : a' + 2 + b' = c) (hc' : a + 2 + b = c)
    (p : MotzkinPath a 0 0) (q : MotzkinPath b 0 0) :
    ((p.cast ha).elevate.append (q.cast hb)).cast hc = (p.elevate.append q).cast hc' := by
  subst ha; subst hb; rfl

/-- A Dyck excursion cannot take the level-step branch of `motzkinFirstReturnEquiv`. -/
theorem motzkinFirstReturn_ne_inl {n : ℕ} (ω : DyckPath (n + 1) 0 0) (tail : MotzkinPath n 0 0)
    (h : motzkinFirstReturnEquiv n ω.val = Sum.inl tail) : False := by
  have hs := congrArg (motzkinFirstReturnEquiv n).symm h
  rw [Equiv.symm_apply_apply, motzkinFirstReturnEquiv_symm_inl] at hs
  have h0 := ω.property 0; rw [hs, MotzkinPath.step_cons_zero] at h0; exact h0 rfl

/-- Auxiliary function extracting the Dyck first-return triple from a `motzkinFirstReturnEquiv`
branch. -/
def dyckFirstReturnAux {n : ℕ} (ω : DyckPath (2 * (n + 1)) 0 0) :
    ∀ x, motzkinFirstReturnEquiv (2 * n + 1) ω.val = x →
      Σ k : Fin (n + 1), DyckPath (2 * k.val) 0 0 × DyckPath (2 * (n - k.val)) 0 0
  | Sum.inl tail, h => False.elim (motzkinFirstReturn_ne_inl ω tail h)
  | Sum.inr ⟨k_m, ω₁_m, ω₂_m⟩, h =>
    have hsymm : ω.val = (ω₁_m.elevate.append ω₂_m).cast (by have := k_m.isLt; omega) := by
      have hs := congrArg (motzkinFirstReturnEquiv (2 * n + 1)).symm h
      rwa [Equiv.symm_apply_apply, motzkinFirstReturnEquiv_symm_inr] at hs
    have hdyck : ω₁_m.IsDyck ∧ ω₂_m.IsDyck := by
      have hd := ω.property
      rwa [hsymm, MotzkinPath.isDyck_cast_iff, MotzkinPath.isDyck_append_iff,
        MotzkinPath.isDyck_elevate_iff] at hd
    have heven : Even k_m.val := by simpa using MotzkinPath.even_add_of_isDyck hdyck.1
    have hk_mul : 2 * (k_m.val / 2) = k_m.val := by obtain ⟨m, hm⟩ := heven; omega
    have hk_eq2 : 2 * (n - k_m.val / 2) = (2 * n + 1) - 1 - k_m.val := by have := k_m.isLt; omega
    ⟨⟨k_m.val / 2, by have := k_m.isLt; omega⟩,
      ⟨ω₁_m.cast hk_mul.symm, (MotzkinPath.isDyck_cast_iff _ _).mpr hdyck.1⟩,
      ⟨ω₂_m.cast hk_eq2.symm, (MotzkinPath.isDyck_cast_iff _ _).mpr hdyck.2⟩⟩

private lemma dyckFirstReturnAux_inr {n : ℕ} (ω : DyckPath (2 * (n + 1)) 0 0)
    {k_m : Fin (2 * n + 1)} {ω₁_m : MotzkinPath k_m.val 0 0}
    {ω₂_m : MotzkinPath (2 * n + 1 - 1 - k_m.val) 0 0}
    (h : motzkinFirstReturnEquiv (2 * n + 1) ω.val = Sum.inr ⟨k_m, ω₁_m, ω₂_m⟩) :
    ∀ x (hx : motzkinFirstReturnEquiv (2 * n + 1) ω.val = x),
      x = Sum.inr ⟨k_m, ω₁_m, ω₂_m⟩ →
      dyckFirstReturnAux ω x hx = dyckFirstReturnAux ω (Sum.inr ⟨k_m, ω₁_m, ω₂_m⟩) h := by
  rintro x hx rfl; rfl

private lemma sigma_dyck_ext {n : ℕ} {k₁ k₂ : Fin (n + 1)} (hk : k₁ = k₂)
    {a₁ : DyckPath (2 * k₁.val) 0 0} {b₁ : DyckPath (2 * (n - k₁.val)) 0 0}
    {a₂ : DyckPath (2 * k₂.val) 0 0} {b₂ : DyckPath (2 * (n - k₂.val)) 0 0}
    (ha : a₁.val = a₂.val.cast (by rw [hk])) (hb : b₁.val = b₂.val.cast (by rw [hk])) :
    (⟨k₁, a₁, b₁⟩ : Σ k : Fin (n + 1), DyckPath (2 * k.val) 0 0 × DyckPath (2 * (n - k.val)) 0 0) =
      ⟨k₂, a₂, b₂⟩ := by
  subst hk; rcases a₁ with ⟨a₁, _⟩; rcases a₂ with ⟨a₂, _⟩
  rcases b₁ with ⟨b₁, _⟩; rcases b₂ with ⟨b₂, _⟩
  simp only [MotzkinPath.cast_rfl] at ha hb; subst ha hb; rfl

/-- First-return decomposition for Dyck excursions of length `2 * (n + 1)`: splitting at the
first return to height `0` decomposes a path into `k : Fin (n + 1)` and a pair of Dyck excursions
of lengths `2 * k` and `2 * (n - k)`. -/
def dyckFirstReturnEquiv (n : ℕ) :
    DyckPath (2 * (n + 1)) 0 0 ≃
      Σ k : Fin (n + 1), DyckPath (2 * k.val) 0 0 × DyckPath (2 * (n - k.val)) 0 0 where
  toFun ω := dyckFirstReturnAux ω _ rfl
  invFun x := ⟨(x.2.1.val.elevate.append x.2.2.val).cast (by have := x.1.isLt; omega), by
    rw [MotzkinPath.isDyck_cast_iff, MotzkinPath.isDyck_append_iff, MotzkinPath.isDyck_elevate_iff]
    exact ⟨x.2.1.property, x.2.2.property⟩⟩
  left_inv ω := Subtype.ext <| by
    rcases h : motzkinFirstReturnEquiv (2 * n + 1) ω.val with tail | ⟨k_m, ω₁_m, ω₂_m⟩
    · exact False.elim (motzkinFirstReturn_ne_inl ω tail h)
    · have hs := congrArg (motzkinFirstReturnEquiv (2 * n + 1)).symm h
      rw [Equiv.symm_apply_apply, motzkinFirstReturnEquiv_symm_inr] at hs
      dsimp only; rw [dyckFirstReturnAux_inr ω h _ rfl h]; unfold dyckFirstReturnAux
      have hdiv : 2 * (k_m.val / 2) = k_m.val := by
        have hd := ω.property
        rw [hs, MotzkinPath.isDyck_cast_iff, MotzkinPath.isDyck_append_iff,
          MotzkinPath.isDyck_elevate_iff] at hd
        obtain ⟨m, hm⟩ := by simpa using MotzkinPath.even_add_of_isDyck hd.1
        omega
      have hsub : (2 * n + 1) - 1 - k_m.val = 2 * (n - k_m.val / 2) := by
        have := k_m.isLt; omega
      exact (cast_elevate_append_cast hdiv.symm hsub
        (by have := k_m.isLt; omega) (by have := k_m.isLt; omega) ω₁_m ω₂_m).trans hs.symm
  right_inv := fun ⟨k, ω₁, ω₂⟩ ↦ by
    dsimp only
    let k_m : Fin (2 * n + 1) := ⟨2 * k.val, by have := k.isLt; omega⟩
    have hk_sub : 2 * (n - k.val) = (2 * n + 1) - 1 - k_m.val := by
        have := k.isLt; dsimp [k_m]; omega
    have hmap : motzkinFirstReturnEquiv (2 * n + 1)
        ((ω₁.val.elevate.append ω₂.val).cast (by have := k.isLt; omega)) =
        Sum.inr ⟨k_m, ω₁.val, ω₂.val.cast hk_sub⟩ := by
      rw [← (motzkinFirstReturnEquiv (2 * n + 1)).eq_symm_apply, motzkinFirstReturnEquiv_symm_inr]
      exact (cast_elevate_append_cast rfl hk_sub
        (by have := k.isLt; dsimp [k_m]; omega) (by have := k.isLt; omega) ω₁.val ω₂.val).symm
    rw [dyckFirstReturnAux_inr _ hmap _ rfl hmap]; unfold dyckFirstReturnAux
    refine sigma_dyck_ext (Fin.ext (by simp [k_m])) ?_ ?_ <;> simp

@[simp] theorem coe_dyckFirstReturnEquiv_symm_apply (n : ℕ) (k : Fin (n + 1))
    (ω₁ : DyckPath (2 * k.val) 0 0) (ω₂ : DyckPath (2 * (n - k.val)) 0 0) :
    ((dyckFirstReturnEquiv n).symm ⟨k, ω₁, ω₂⟩).val =
      (ω₁.val.elevate.append ω₂.val).cast (by have := k.isLt; omega) := rfl

/-- Exact cardinality of Motzkin excursions of length `n`: `Nat.motzkin n`. -/
theorem card_motzkinPath_zero (n : ℕ) : Fintype.card (MotzkinPath n 0 0) = Nat.motzkin n := by
  have h0 : Fintype.card (MotzkinPath 0 0 0) = 1 := by
    have : Unique (MotzkinPath 0 0 0) := ⟨⟨MotzkinPath.nil 0⟩, fun ω ↦ by cases ω; rfl⟩
    exact Fintype.card_unique
  refine Nat.eq_motzkin_of_rec (f := fun m ↦ Fintype.card (MotzkinPath m 0 0)) h0 ?_ (fun m ↦ ?_) n
  · rw [Fintype.card_congr (motzkinFirstReturnEquiv 0), Fintype.card_sum, Fintype.card_sigma, h0]
    simp
  · rw [Fintype.card_congr (motzkinFirstReturnEquiv (m + 1)), Fintype.card_sum, Fintype.card_sigma]
    congr 1; simp only [Fintype.card_prod]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (MotzkinPath k 0 0) *
      Fintype.card (MotzkinPath (m + 1 - 1 - k) 0 0))]
    exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Explicit factorial-sum formula for Motzkin numbers over `ℚ`. -/
theorem motzkin_cast_eq_sum_factorial_div (n : ℕ) :
    (Nat.motzkin n : ℚ) = ∑ r ∈ Finset.range (n / 2 + 1),
      (n ! : ℚ) / ((r ! : ℚ) * ((r + 1)! : ℚ) * ((n - 2 * r)! : ℚ)) := by
  rw [Nat.motzkin_eq_sum_choose_mul_catalan n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hchoose : (n.choose (2 * r) : ℚ) * ((2 * r)! : ℚ) * ((n - 2 * r)! : ℚ) = (n ! : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by have := Finset.mem_range.mp hr; omega)
  have h2r : ((2 * r)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnr : ((n - 2 * r)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr0 : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr1 : ((r + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_mul, catalan_cast_eq_factorial_div r]; field_simp; linear_combination hchoose

/-! ### Path area, trapezoidal identity, power-sum recurrences, and witnesses -/

namespace MotzkinPath

/-- Path area (sum of vertex heights) of a `MotzkinPath`. -/
def area {p j l : ℕ} (ω : MotzkinPath p j l) : ℕ := ∑ t : Fin (p + 1), ω.height t

/-- Defining equation for `MotzkinPath.area`. -/
theorem area_def {p j l : ℕ} (ω : MotzkinPath p j l) : ω.area = ∑ t : Fin (p + 1), ω.height t := rfl

@[simp, grind =] theorem area_nil (j : ℕ) : (nil j).area = j := by simp [area_def]

@[simp, grind =] theorem area_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    (cons s hs tail).area = j + tail.area := by simp [area_def, Fin.sum_univ_succ]

@[simp, grind =] theorem area_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) : (ω.snoc s hs).area = ω.area + l := by
  rw [area_def, Fin.sum_univ_castSucc, height_snoc_last]
  exact congrArg (· + l) (Finset.sum_congr rfl fun t _ ↦ height_snoc_castSucc ω s hs t)

@[simp, grind =] theorem area_liftHeight (d : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) :
    (ω.liftHeight d).area = ω.area + (p + 1) * d := by simp [area_def, Finset.sum_add_distrib]

@[simp, grind =] theorem area_cast {p p' j l : ℕ} (h : p = p') (ω : MotzkinPath p j l) :
    (ω.cast h).area = ω.area := by subst h; rfl

/-- Area of a concatenated path `ω₁.append ω₂` meeting at height `k`. -/
theorem area_append {p q j k l : ℕ} (ω₁ : MotzkinPath p j k) (ω₂ : MotzkinPath q k l) :
    (ω₁.append ω₂).area + k = ω₁.area + ω₂.area := by
  induction ω₁ with
  | nil _ => rw [append_nil_left, area_cast, area_nil, add_comm]
  | cons _ _ _ ih => rw [append_cons_left, area_cast, area_cons, area_cons, add_assoc, ih ω₂]; ring

@[simp, grind =] theorem area_append_zero {p q : ℕ} (ω₁ : MotzkinPath p 0 0)
    (ω₂ : MotzkinPath q 0 0) : (ω₁.append ω₂).area = ω₁.area + ω₂.area := by
  simpa using area_append ω₁ ω₂

@[simp, grind =] theorem area_elevate {p : ℕ} (ω : MotzkinPath p 0 0) :
    ω.elevate.area = ω.area + p + 1 := by
  rw [elevate_def, area_cons, area_snoc, area_liftHeight]; omega

private lemma sum_height_castSucc_add_succ {p j l : ℕ} (ω : MotzkinPath p j l) :
    (∑ t : Fin p, (ω.height t.castSucc + ω.height t.succ)) + j + l = 2 * ω.area := by
  have h1 : ω.area = (∑ t : Fin p, ω.height t.castSucc) + l := by
    rw [area_def, Fin.sum_univ_castSucc, height_last]
  have h2 : ω.area = j + ∑ t : Fin p, ω.height t.succ := by
    rw [area_def, Fin.sum_univ_succ, height_zero]
  rw [Finset.sum_add_distrib]; omega

/-- Trapezoidal geometric area identity: for any Motzkin excursion `ω : MotzkinPath p 0 0` and
any field `R` of characteristic zero, the sum of trapezoidal strip areas
`((y_t + y_{t+1}) / 2)` equals `(ω.area : R)`. -/
theorem sum_trapezoid_eq_area {R : Type*} [Field R] [CharZero R] {p : ℕ}
    (ω : MotzkinPath p 0 0) :
    (∑ t : Fin p, ((ω.height t.castSucc : R) + (ω.height t.succ : R)) / 2) = (ω.area : R) := by
  have hR : (∑ t : Fin p, ((ω.height t.castSucc : R) + (ω.height t.succ : R))) =
      2 * (ω.area : R) := by exact_mod_cast (by simpa using sum_height_castSucc_add_succ ω)
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hR, ← div_eq_mul_inv, mul_div_cancel_left₀ _ two_ne_zero]

end MotzkinPath

/-- First-return recurrence for the `r`-th area power sum over Dyck excursions of length
`2 * (n + 1)`. -/
theorem sum_dyckPath_area_pow_succ (r n : ℕ) :
    (∑ ω : DyckPath (2 * (n + 1)) 0 0, ω.val.area ^ r) =
      ∑ k : Fin (n + 1), ∑ ω₁ : DyckPath (2 * k.val) 0 0, ∑ ω₂ : DyckPath (2 * (n - k.val)) 0 0,
        (ω₁.val.area + ω₂.val.area + (2 * k.val + 1)) ^ r := by
  rw [← Fintype.sum_equiv (dyckFirstReturnEquiv n).symm _ (fun ω ↦ ω.val.area ^ r) (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ ↦ Finset.sum_congr rfl fun ω₂ _ ↦ ?_
  rw [coe_dyckFirstReturnEquiv_symm_apply, MotzkinPath.area_cast, MotzkinPath.area_append_zero,
    MotzkinPath.area_elevate]; ring_nf

/-- First-return recurrence for the `r`-th area power sum over Motzkin excursions of length
`n + 1`. -/
theorem sum_motzkinPath_area_pow_succ (r n : ℕ) :
    (∑ ω : MotzkinPath (n + 1) 0 0, ω.area ^ r) = (∑ ω : MotzkinPath n 0 0, ω.area ^ r) +
      ∑ k : Fin n, ∑ ω₁ : MotzkinPath k.val 0 0, ∑ ω₂ : MotzkinPath (n - 1 - k.val) 0 0,
        (ω₁.area + ω₂.area + (k.val + 1)) ^ r := by
  rw [← Fintype.sum_equiv (motzkinFirstReturnEquiv n).symm _ (fun ω ↦ ω.area ^ r) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp) ?_; rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ ↦ Finset.sum_congr rfl fun ω₂ _ ↦ ?_
  rw [motzkinFirstReturnEquiv_symm_inr, MotzkinPath.area_cast, MotzkinPath.area_append_zero,
    MotzkinPath.area_elevate]; ring_nf

private def dyckZigZag : (m : ℕ) → DyckPath (2 * m) 0 0
  | 0 => ⟨.nil 0, MotzkinPath.isDyck_nil 0⟩
  | m + 1 =>
    ⟨.cons .up (MotzkinStep.nextHeight?_up 0)
        (.cons .down (MotzkinStep.nextHeight?_down_succ 0) (dyckZigZag m).val),
      by rw [MotzkinPath.isDyck_cons, MotzkinPath.isDyck_cons]
         exact ⟨by decide, by decide, (dyckZigZag m).property⟩⟩

private theorem area_dyckZigZag (m : ℕ) : (dyckZigZag m).val.area = m := by
  induction m with | zero => simp [dyckZigZag] | succ _ ih => simp [dyckZigZag, ih]; omega

/-- Non-degeneracy witness for Dyck area variance: for every `n ≥ 2`, there exist two Dyck
excursions of length `2 * n` with distinct path areas. -/
theorem exists_dyckPath_area_ne {n : ℕ} (hn : 2 ≤ n) :
    ∃ ω₁ ω₂ : DyckPath (2 * n) 0 0, ω₁.val.area ≠ ω₂.val.area := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let uudd : DyckPath 4 0 0 :=
    ⟨(dyckZigZag 1).val.elevate, (MotzkinPath.isDyck_elevate_iff _).mpr (dyckZigZag 1).property⟩
  let ω₂ : DyckPath (2 * (m + 2)) 0 0 :=
    ⟨(uudd.val.append (dyckZigZag m).val).cast (by ring), by
      rw [MotzkinPath.isDyck_cast_iff, MotzkinPath.isDyck_append_iff]
      exact ⟨uudd.property, (dyckZigZag m).property⟩⟩
  refine ⟨dyckZigZag (m + 2), ω₂, ?_⟩
  have h1 := area_dyckZigZag (m + 2)
  have h2 : ω₂.val.area = m + 4 := by
    dsimp [ω₂, uudd]; rw [MotzkinPath.area_cast, MotzkinPath.area_append_zero,
      MotzkinPath.area_elevate, area_dyckZigZag 1, area_dyckZigZag m]; omega
  omega

private def motzkinFlat : (m : ℕ) → MotzkinPath m 0 0
  | 0 => .nil 0
  | m + 1 => .cons .level (MotzkinStep.nextHeight?_level 0) (motzkinFlat m)

private theorem area_motzkinFlat (m : ℕ) : (motzkinFlat m).area = 0 := by
  induction m with | zero => simp [motzkinFlat] | succ _ ih => simp [motzkinFlat, ih]

/-- Non-degeneracy witness for Motzkin area variance: for every `n ≥ 2`, there exist two Motzkin
excursions of length `n` with distinct path areas. -/
theorem exists_motzkinPath_area_ne {n : ℕ} (hn : 2 ≤ n) :
    ∃ ω₁ ω₂ : MotzkinPath n 0 0, ω₁.area ≠ ω₂.area := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let ω₂ : MotzkinPath (m + 2) 0 0 := .cons .up (MotzkinStep.nextHeight?_up 0)
    (.cons .down (MotzkinStep.nextHeight?_down_succ 0) (motzkinFlat m))
  refine ⟨motzkinFlat (m + 2), ω₂, ?_⟩
  have h1 := area_motzkinFlat (m + 2)
  have h2 : ω₂.area = 1 := by
    dsimp [ω₂]; rw [MotzkinPath.area_cons, MotzkinPath.area_cons, area_motzkinFlat m]
  omega

end Combinatorics
