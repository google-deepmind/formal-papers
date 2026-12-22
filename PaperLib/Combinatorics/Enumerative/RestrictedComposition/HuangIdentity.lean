module

public import PaperLib.Combinatorics.Enumerative.RestrictedComposition.Basic

import PaperLib.Combinatorics.Enumerative.RestrictedComposition.GeneratingSeries
import Mathlib.Tactic.Ring

/-!
# Restricted Compositions: Huang's and Munagi's Identities

This module proves the two classical enumeration theorems comparing integer compositions
(`Composition n`) with modular and part-size restrictions, together with explicit non-vacuity
and sharpness witnesses:

- **Huang's composition identity (2020)**: for all `1 ≤ n`, `1 ≤ m`, and `k : ℕ`,
  `(Composition.huangLeft n m k).card = (Composition.huangRight n m k).card`.
- **Munagi's theorem (2012)**: at `k = 0`, for `1 ≤ n` and `1 ≤ m`, compositions of `n` with
  all parts congruent to `1` modulo `m` are equinumerous with compositions of `n + m - 1` with
  all parts at least `m`.

Both theorems are proved unconditionally under standard Lean axioms by combining the rational
generating-series identities in `GeneratingSeries` with unit cancellation in `PowerSeries ℤ`.

## Main declarations

- `Composition.card_huangLeft_eq_card_huangRight`: Huang's equinumerosity theorem for all
  `1 ≤ n`, `1 ≤ m`, and `k : ℕ`.
- `Composition.card_modEq_one_eq_card_ge`: Munagi's equinumerosity theorem (`k = 0`).
- `Composition.card_modEq_one_eq_card_ge_five_three`,
  `Composition.card_huangLeft_eq_card_huangRight_six_three_one`,
  `Composition.card_huangLeft_eq_card_huangRight_eight_two_two`: concrete non-vacuity witnesses.
- `Composition.card_huangLeft_ne_card_huangRight_zero_two_zero`: sharpness witness at `n = 0`.

## References

* Hunter Waldron, *A combinatorial proof of a partition perimeter inequality*, arXiv:2302.00645
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Composition

/-! ### Unit Cancellation Helpers -/

private lemma isUnit_one_sub_X : IsUnit (1 - PowerSeries.X : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, PowerSeries.constantCoeff_X,
    sub_zero]
  exact isUnit_one

private lemma isUnit_one_sub_X_pow {m : ℕ} (hm : 0 < m) :
    IsUnit (1 - PowerSeries.X ^ m : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
    PowerSeries.constantCoeff_X, zero_pow hm.ne', sub_zero]
  exact isUnit_one

private lemma isUnit_one_sub_X_sub_X_pow {m : ℕ} (hm : 0 < m) :
    IsUnit (1 - PowerSeries.X - PowerSeries.X ^ m : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_sub, map_one, map_pow,
    PowerSeries.constantCoeff_X, zero_pow hm.ne', sub_zero, sub_zero]
  exact isUnit_one

/-! ### Main Theorems -/

/-- **Huang's composition identity (2020, Theorem 1.6)**: for all `1 ≤ n`, `1 ≤ m`, and `k : ℕ`,
the number of compositions of `n` in `Composition.huangLeft n m k` equals the number of
compositions of `n + m - 1` in `Composition.huangRight n m k`. -/
theorem card_huangLeft_eq_card_huangRight (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (huangLeft n m k).card = (huangRight n m k).card := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · cases k with
    | zero => rw [huangLeft_one_zero, huangRight_one_zero]
    | succ k' => rw [huangLeft_one_succ, huangRight_one_succ]
  · have hm2' : 2 ≤ m := hm2
    have hcoeffL : PowerSeries.coeff n (generatingSeries (HuangLeftList m k)) =
        ((huangLeft n m k).card : ℤ) := by
      rw [coeff_generatingSeries]
      congr 2; ext c
      simp [mem_filteredFinset, mem_huangLeft, huangLeftList_iff]
    have hcoeffR : PowerSeries.coeff (n + m - 1) (generatingSeries (HuangRightList m k)) =
        ((huangRight n m k).card : ℤ) := by
      rw [coeff_generatingSeries]
      congr 2; ext c
      simp [mem_filteredFinset, huangRightList_blocks_iff_mem_huangRight]
    refine Nat.cast_injective (R := ℤ) ?_
    rw [← hcoeffL, ← hcoeffR]
    cases k with
    | zero =>
      have hG_sub :
          (generatingSeries (AllModEqOne m) - 1) * (1 - PowerSeries.X - PowerSeries.X ^ m) =
            PowerSeries.X := by
        rw [sub_mul, one_mul, generatingSeries_modEqOne_eq m hm2']; ring
      have hLHS :
          (PowerSeries.X ^ (m - 1) * (generatingSeries (AllModEqOne m) - 1)) *
              (1 - PowerSeries.X - PowerSeries.X ^ m) = PowerSeries.X ^ m := by
        rw [mul_assoc, hG_sub, ← pow_succ]; congr 1; omega
      have hPge_eq :
          PowerSeries.X ^ (m - 1) * (generatingSeries (AllModEqOne m) - 1) =
            generatingSeries (NeNilAndAllGe m) :=
        (isUnit_one_sub_X_sub_X_pow hm).mul_right_cancel
          (by rw [hLHS, generatingSeries_neNilAndAllGe_eq m hm])
      rw [generatingSeries_huangLeft_zero, generatingSeries_huangRight_zero, map_add,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : n + m - 1 ≠ 0)),
        zero_add, ← hPge_eq, show n + m - 1 = n + (m - 1) by omega,
        PowerSeries.coeff_X_pow_mul, map_sub, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : n ≠ 0)), sub_zero]
    | succ k' =>
      set A := generatingSeries (HuangLeftList m (k' + 1))
      set B := generatingSeries (HuangRightList m (k' + 1))
      set U := (1 - PowerSeries.X : PowerSeries ℤ) ^ (k' + 1) *
        (1 - PowerSeries.X ^ m : PowerSeries ℤ) ^ (k' + 1) *
        (1 - PowerSeries.X - PowerSeries.X ^ m : PowerSeries ℤ) ^ (k' + 2)
      have hU : IsUnit U :=
        ((isUnit_one_sub_X.pow (k' + 1)).mul ((isUnit_one_sub_X_pow hm).pow (k' + 1))).mul
          ((isUnit_one_sub_X_sub_X_pow hm).pow (k' + 2))
      have hA_mul : U * (PowerSeries.X ^ (m - 1) * A) =
          PowerSeries.X ^ (m - 1 + (k' + 1) * (m + 2)) *
            (1 - PowerSeries.X ^ m) ^ (k' + 2) * (1 - PowerSeries.X ^ (m - 1)) ^ (k' + 1) := by
        dsimp [A, U]; rw [generatingSeries_huangLeft_eq]
        have hrearr :
            ((1 - PowerSeries.X) ^ (k' + 1) * (1 - PowerSeries.X ^ m) ^ (k' + 1) *
                (1 - PowerSeries.X - PowerSeries.X ^ m) ^ (k' + 2)) *
              (PowerSeries.X ^ (m - 1) *
                (generatingSeries (AllModEqOne m) ^ (k' + 1 + 1) *
                  generatingSeries
                    (SingleBlock fun x ↦ m < x ∧ ¬ x ≡ 1 [MOD m]) ^ (k' + 1))) =
              PowerSeries.X ^ (m - 1) *
                (generatingSeries (AllModEqOne m) *
                  (1 - PowerSeries.X - PowerSeries.X ^ m)) ^ (k' + 2) *
                ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ m) *
                  generatingSeries
                    (SingleBlock fun x ↦ m < x ∧ ¬ x ≡ 1 [MOD m])) ^ (k' + 1) := by
          rw [show k' + 1 + 1 = k' + 2 by rfl, mul_pow, mul_pow, mul_pow]; ring
        rw [hrearr, generatingSeries_modEqOne_eq m hm2', generatingSeries_specialBlock_eq m hm2',
          mul_pow, ← pow_mul]
        have hpow :
            (PowerSeries.X : PowerSeries ℤ) ^ (m - 1) * PowerSeries.X ^ ((m + 2) * (k' + 1)) =
              PowerSeries.X ^ (m - 1 + (k' + 1) * (m + 2)) := by
          rw [← pow_add]; congr 1; ring
        rw [← hpow]; ring
      have hB_mul : U * B =
          PowerSeries.X ^ (m - 1 + (k' + 1) * (m + 2)) *
            (1 - PowerSeries.X ^ m) ^ (k' + 2) * (1 - PowerSeries.X ^ (m - 1)) ^ (k' + 1) := by
        dsimp [B, U]; rw [generatingSeries_huangRight_succ]
        have hrearr :
            ((1 - PowerSeries.X) ^ (k' + 1) * (1 - PowerSeries.X ^ m) ^ (k' + 1) *
                (1 - PowerSeries.X - PowerSeries.X ^ m) ^ (k' + 2)) *
              (generatingSeries (NeNilAndAllGe m) * generatingSeries (SingleBlock fun x ↦ x < m) *
                generatingSeries (HuangTailList m k')) =
              (1 - PowerSeries.X ^ m) ^ (k' + 1) *
                (generatingSeries (NeNilAndAllGe m) * (1 - PowerSeries.X - PowerSeries.X ^ m)) *
                ((1 - PowerSeries.X) * generatingSeries (SingleBlock fun x ↦ x < m)) *
                (((1 - PowerSeries.X) ^ k' * (1 - PowerSeries.X - PowerSeries.X ^ m) ^ (k' + 1)) *
                  generatingSeries (HuangTailList m k')) := by ring
        rw [hrearr, generatingSeries_neNilAndAllGe_eq m hm,
          generatingSeries_singleBlock_lt_eq m hm, generatingSeries_huangTail_formula m k' hm2']
        have hpow :
            (PowerSeries.X : PowerSeries ℤ) ^ m * PowerSeries.X *
                PowerSeries.X ^ (m + k' * (m + 2)) =
              PowerSeries.X ^ (m - 1 + (k' + 1) * (m + 2)) := by
          rw [← pow_succ, ← pow_add]; congr 1
          have hmul : (k' + 1) * (m + 2) = k' * (m + 2) + (m + 2) := by ring
          omega
        rw [← hpow]; ring
      have hAB : PowerSeries.X ^ (m - 1) * A = B := hU.mul_left_cancel (hA_mul.trans hB_mul.symm)
      rw [← hAB, show n + m - 1 = n + (m - 1) by omega, PowerSeries.coeff_X_pow_mul]

/-- **Munagi's composition identity (2012, Theorem 1.2)**: for all `1 ≤ n` and `1 ≤ m`,
compositions of `n` whose parts are all congruent to `1` modulo `m` are equinumerous with
compositions of `n + m - 1` whose parts are all at least `m`. -/
theorem card_modEq_one_eq_card_ge (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    #{c : Composition n | ∀ x ∈ c.blocks, x ≡ 1 [MOD m]} =
      #{c : Composition (n + m - 1) | ∀ x ∈ c.blocks, m ≤ x} := by
  rw [← huangLeft_zero_eq, ← huangRight_zero_eq]
  exact card_huangLeft_eq_card_huangRight n m 0 hn hm

/-! ### Non-Vacuity and Sharpness Witnesses -/

private lemma sum_ge_of_countP (p : ℕ → Bool) (C : ℕ) (l : List ℕ)
    (h1 : ∀ x ∈ l, 1 ≤ x) (hC : ∀ x ∈ l, p x = true → C ≤ x) :
    C * l.countP p + l.countP (fun x ↦ !p x) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy ↦ h1 y (List.mem_cons_of_mem x hy))
      (fun y hy hpy ↦ hC y (List.mem_cons_of_mem x hy) hpy)
    have hx1 := h1 x List.mem_cons_self
    by_cases hpx : p x = true
    · have hxC := hC x List.mem_cons_self hpx
      simp only [List.countP_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.sum_cons]
      rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [List.countP_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.sum_cons, add_zero]
      omega

private lemma length_eq_countP_add_countP (p : ℕ → Bool) (l : List ℕ) :
    l.length = l.countP p + l.countP (fun x ↦ !p x) := by
  induction l with
  | nil => simp
  | cons x xs ih => by_cases hx : p x <;> simp [hx, ih] <;> omega

private lemma list_eq_replicate_of_all_one {l : List ℕ} (h : ∀ x ∈ l, x = 1) :
    l = List.replicate l.sum 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [h x List.mem_cons_self, List.sum_cons, add_comm 1 xs.sum, List.replicate_succ,
      ← ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private lemma list_eq_nil_of_sum_zero {l : List ℕ} (h1 : ∀ x ∈ l, 1 ≤ x) (hs : l.sum = 0) :
    l = [] := by
  rcases l with - | ⟨x, xs⟩ <;> [rfl; (have := h1 x List.mem_cons_self; simp at hs; omega)]

private lemma list_eq_singleton_of_sum_one {l : List ℕ} (h1 : ∀ x ∈ l, 1 ≤ x) (hs : l.sum = 1) :
    l = [1] := by
  rcases l with - | ⟨x, xs⟩
  · simp at hs
  · have hx := h1 x List.mem_cons_self; simp only [List.sum_cons] at hs
    have hxs := list_eq_nil_of_sum_zero (fun y hy ↦ h1 y (List.mem_cons_of_mem x hy)) (by omega)
    subst hxs; simp at hs; simp [hs]

private lemma card_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hbc]
  · simp [hab, hac]

/-- Non-vacuity witness for `Composition.card_modEq_one_eq_card_ge` at `(n = 5, m = 3)`:
both sides count exactly `3` compositions (`[1, 1, 1, 1, 1]`, `[4, 1]`, `[1, 4]` on the left,
corresponding to `[7]`, `[3, 4]`, `[4, 3]` on the right). -/
theorem card_modEq_one_eq_card_ge_five_three :
    #{c : Composition 5 | ∀ x ∈ c.blocks, x ≡ 1 [MOD 3]} = 3 ∧
      #{c : Composition (5 + 3 - 1) | ∀ x ∈ c.blocks, 3 ≤ x} = 3 := by
  let c₁ : Composition 5 := ⟨[1, 1, 1, 1, 1], by simp, by norm_num⟩
  let c₂ : Composition 5 := ⟨[4, 1], by simp, by norm_num⟩
  let c₃ : Composition 5 := ⟨[1, 4], by simp, by norm_num⟩
  have hset :
      (Finset.univ.filter fun c : Composition 5 ↦ ∀ x ∈ c.blocks, x ≡ 1 [MOD 3]) =
        {c₁, c₂, c₃} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hmod
      have h14 : ∀ x ∈ c.blocks, x = 1 ∨ x = 4 := fun x hx ↦ by
        have := c.one_le_blocks hx; have := c.blocks_le hx
        have := hmod x hx; rw [Nat.ModEq] at this; omega
      by_cases hall1 : ∀ x ∈ c.blocks, x = 1
      · left
        exact Composition.ext (by rw [list_eq_replicate_of_all_one hall1, c.blocks_sum]; rfl)
      · push Not at hall1
        rcases hall1 with ⟨z, hz, hne1⟩
        have h4 : 4 ∈ c.blocks := (h14 z hz).resolve_left hne1 ▸ hz
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h4
        have hsum : l₁.sum + 4 + l₂.sum = 5 := by
          have := c.blocks_sum; rw [hl, List.sum_append, List.sum_cons] at this; omega
        have hl₁ : ∀ x ∈ l₁, 1 ≤ x := fun x hx ↦
          c.one_le_blocks (hl ▸ List.mem_append_left _ hx)
        have hl₂ : ∀ x ∈ l₂, 1 ≤ x := fun x hx ↦
          c.one_le_blocks (hl ▸ List.mem_append_right _ (List.mem_cons_of_mem 4 hx))
        rcases show l₁.sum = 0 ∧ l₂.sum = 1 ∨ l₁.sum = 1 ∧ l₂.sum = 0 by omega with
            ⟨h0, h1⟩ | ⟨h1, h0⟩
        · right; left; exact Composition.ext (by
            rw [hl, list_eq_nil_of_sum_zero hl₁ h0, list_eq_singleton_of_sum_one hl₂ h1]; rfl)
        · right; right; exact Composition.ext (by
            rw [hl, list_eq_singleton_of_sum_one hl₁ h1, list_eq_nil_of_sum_zero hl₂ h0]; rfl)
    · rintro (rfl | rfl | rfl) <;> intro x hx <;>
        (simp only [c₁, c₂, c₃, List.mem_cons, List.not_mem_nil, or_false] at hx
         rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hcard : #{c : Composition 5 | ∀ x ∈ c.blocks, x ≡ 1 [MOD 3]} = 3 := by
    rw [hset]
    exact card_triple
      (fun h ↦ by have := congrArg Composition.blocks h; simp [c₁, c₂] at this)
      (fun h ↦ by have := congrArg Composition.blocks h; simp [c₁, c₃] at this)
      (fun h ↦ by have := congrArg Composition.blocks h; simp [c₂, c₃] at this)
  exact ⟨hcard, (card_modEq_one_eq_card_ge 5 3 (by decide) (by decide)).symm.trans hcard⟩

/-- Non-vacuity witness for `Composition.card_huangLeft_eq_card_huangRight` at `(n = 6, m = 3,
k = 1)`: both sets have cardinality `3` (`[6]`, `[5, 1]`, `[1, 5]` on the left, matching
`[3, 2, 3]`, `[3, 1, 4]`, `[4, 1, 3]` on the right). -/
theorem card_huangLeft_eq_card_huangRight_six_three_one :
    (huangLeft 6 3 1).card = 3 ∧ (huangRight 6 3 1).card = 3 := by
  let c₁ : Composition 6 := ⟨[6], by simp, by norm_num⟩
  let c₂ : Composition 6 := ⟨[5, 1], by simp, by norm_num⟩
  let c₃ : Composition 6 := ⟨[1, 5], by simp, by norm_num⟩
  have hset : huangLeft 6 3 1 = {c₁, c₂, c₃} := by
    ext c
    simp only [mem_huangLeft, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hcnt⟩
      let p : ℕ → Bool := fun x ↦ decide (¬ x ≡ 1 [MOD 3])
      have h5 : ∀ x ∈ c.blocks, p x = true → 5 ≤ x := fun x hx hpx ↦ by
        simp only [p, decide_eq_true_eq] at hpx
        have hgt := (hmem x hx).resolve_left hpx
        rw [Nat.ModEq] at hpx; omega
      have hbound := sum_ge_of_countP p 5 c.blocks (fun x hx ↦ c.one_le_blocks hx) h5
      rw [c.blocks_sum, show c.blocks.countP p = 1 from hcnt] at hbound
      have hlen := length_eq_countP_add_countP p c.blocks
      rw [show c.blocks.countP p = 1 from hcnt] at hlen
      have hlen_le : c.blocks.length ≤ 2 := by omega
      have hsum := c.blocks_sum
      rcases hbl : c.blocks with - | ⟨a, - | ⟨b, - | ⟨z, zs⟩⟩⟩
      · simp [hbl] at hlen
      · simp only [hbl, List.sum_cons, List.sum_nil, add_zero] at hsum
        subst hsum; left; exact Composition.ext (by simp [hbl, c₁])
      · simp only [hbl, List.sum_cons, List.sum_nil, add_zero] at hsum
        have ha1 := c.one_le_blocks (i := a) (by simp [hbl])
        have hb1 := c.one_le_blocks (i := b) (by simp [hbl])
        have hcnt2 : [a, b].countP p = 1 := by simpa [hbl, p] using hcnt
        by_cases ha : p a = true
        · have ha5 := h5 a (by simp [hbl]) ha
          right; left; exact Composition.ext (by
            simp [hbl, show a = 5 by omega, show b = 1 by omega, c₂])
        · have hb : p b = true := by by_contra hnot; simp [ha, hnot] at hcnt2
          have hb5 := h5 b (by simp [hbl]) hb
          right; right; exact Composition.ext (by
            simp [hbl, show a = 1 by omega, show b = 5 by omega, c₃])
      · simp [hbl] at hlen_le
    · rintro (rfl | rfl | rfl) <;> refine ⟨fun x hx ↦ ?_, by simp [c₁, c₂, c₃, Nat.ModEq]⟩ <;>
        (simp only [c₁, c₂, c₃, List.mem_cons, List.not_mem_nil, or_false] at hx
         rcases hx with rfl | rfl <;> decide)
  have hcard : (huangLeft 6 3 1).card = 3 := by
    rw [hset]
    exact card_triple
      (fun h ↦ by have := congrArg Composition.blocks h; simp [c₁, c₂] at this)
      (fun h ↦ by have := congrArg Composition.blocks h; simp [c₁, c₃] at this)
      (fun h ↦ by have := congrArg Composition.blocks h; simp [c₂, c₃] at this)
  exact ⟨hcard,
    (card_huangLeft_eq_card_huangRight 6 3 1 (by decide) (by decide)).symm.trans hcard⟩

/-- Non-vacuity witness for `Composition.card_huangLeft_eq_card_huangRight` at `(n = 8, m = 2,
k = 2)`: both sets are singletons (`[4, 4]` on the left and `[2, 1, 3, 1, 2]` on the right). -/
theorem card_huangLeft_eq_card_huangRight_eight_two_two :
    (huangLeft 8 2 2).card = 1 ∧ (huangRight 8 2 2).card = 1 := by
  let c₀ : Composition 8 := ⟨[4, 4], by simp, by norm_num⟩
  have hset : huangLeft 8 2 2 = {c₀} := by
    ext c
    simp only [mem_huangLeft, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hcnt⟩
      let p : ℕ → Bool := fun x ↦ decide (¬ x ≡ 1 [MOD 2])
      have h4 : ∀ x ∈ c.blocks, p x = true → 4 ≤ x := fun x hx hpx ↦ by
        simp only [p, decide_eq_true_eq] at hpx
        have hgt := (hmem x hx).resolve_left hpx
        rw [Nat.ModEq] at hpx; omega
      have hbound := sum_ge_of_countP p 4 c.blocks (fun x hx ↦ c.one_le_blocks hx) h4
      rw [c.blocks_sum, show c.blocks.countP p = 2 from hcnt] at hbound
      have hlen := length_eq_countP_add_countP p c.blocks
      rw [show c.blocks.countP p = 2 from hcnt] at hlen
      have hlen2 : c.blocks.length = 2 := by omega
      rcases hbl : c.blocks with - | ⟨a, - | ⟨b, - | ⟨z, zs⟩⟩⟩
      · simp [hbl] at hlen2
      · simp [hbl] at hlen2
      · have hcnt2 : [a, b].countP p = 2 := by simpa [hbl, p] using hcnt
        have hpa : p a = true := by
          by_contra hnot
          cases hb : p b <;> simp_all [List.countP_cons]
        have hpb : p b = true := by
          by_contra hnot
          cases ha : p a <;> simp_all [List.countP_cons]
        have ha4 := h4 a (by simp [hbl]) hpa
        have hb4 := h4 b (by simp [hbl]) hpb
        have hsum := c.blocks_sum
        rw [hbl] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        exact Composition.ext (by simp [hbl, show a = 4 by omega, show b = 4 by omega, c₀])
      · simp [hbl] at hlen2
    · rintro rfl
      refine ⟨fun x hx ↦ ?_, by simp [c₀, Nat.ModEq]⟩
      simp only [c₀, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hcard : (huangLeft 8 2 2).card = 1 := by rw [hset, Finset.card_singleton]
  exact ⟨hcard,
    (card_huangLeft_eq_card_huangRight 8 2 2 (by decide) (by decide)).symm.trans hcard⟩

/-- Sharpness witness for `n = 0`: at `(n = 0, m = 2, k = 0)`, `Composition.huangLeft 0 2 0`
contains the empty composition (`card = 1`), whereas `Composition.huangRight 0 2 0` consists of
compositions of `1` with all parts at least `2` and is therefore empty (`card = 0`). -/
theorem card_huangLeft_ne_card_huangRight_zero_two_zero :
    (huangLeft 0 2 0).card = 1 ∧ (huangRight 0 2 0).card = 0 ∧
      (huangLeft 0 2 0).card ≠ (huangRight 0 2 0).card := by
  have hL : (huangLeft 0 2 0).card = 1 := by
    have huniv : huangLeft 0 2 0 = Finset.univ := by
      ext c; simp only [huangLeft_zero_eq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro x hx; rw [c.blocks_eq_nil.mpr rfl] at hx; simp at hx
    rw [huniv, Finset.card_univ, composition_card 0]; simp
  have hR : (huangRight 0 2 0).card = 0 := by
    have hempty : huangRight 0 2 0 = ∅ := by
      ext c; simp only [huangRight_zero_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hall
      rcases hbl : c.blocks with - | ⟨x, xs⟩
      · have hs := c.blocks_sum; rw [hbl] at hs; simp at hs
      · have hle := c.blocks_le (i := x) (by simp [hbl])
        have hge := hall x (by simp [hbl])
        omega
    rw [hempty, Finset.card_empty]
  exact ⟨hL, hR, by omega⟩

end Composition
