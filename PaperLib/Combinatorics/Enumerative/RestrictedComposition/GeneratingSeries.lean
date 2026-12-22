module

public import PaperLib.Combinatorics.Enumerative.RestrictedComposition.Basic

import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Ring

/-!
# Generating Series for Restricted Compositions

This module develops the generating-function recurrences and closed rational relations in
`PowerSeries ℤ` for the restricted composition sets of Munagi (2012) and Huang (2020), built
on top of the `Composition.generatingSeries` framework in `Basic`.

## Main declarations

- `Composition.AllModEqOne`, `Composition.HuangLeftList`: left-hand block-list predicates.
- `Composition.AllGe`, `Composition.NeNilAndAllGe`, `Composition.HuangRightList`,
  `Composition.HuangTailList`: right-hand block-list predicates and valid tails.
- `Composition.generatingSeries_modEqOne_eq`, `Composition.generatingSeries_specialBlock_eq`,
  `Composition.generatingSeries_huangLeft_zero`, `Composition.generatingSeries_huangLeft_eq`:
  left-hand side generating-series identities.
- `Composition.generatingSeries_neNilAndAllGe_eq`,
  `Composition.generatingSeries_singleBlock_lt_eq`,
  `Composition.generatingSeries_huangRight_zero`, `Composition.generatingSeries_huangRight_succ`,
  `Composition.generatingSeries_huangTail_formula`: right-hand side generating-series identities.

## References

* Hunter Waldron, *A combinatorial proof of a partition perimeter inequality*, arXiv:2302.00645
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Composition

/-! ### Algebraic Power Series Helpers -/

private lemma coeff_one_sub_X_mul (φ : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * φ) =
      if n = 0 then PowerSeries.coeff 0 φ
      else PowerSeries.coeff n φ - PowerSeries.coeff (n - 1) φ := by
  rw [sub_mul, one_mul, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℤ),
    PowerSeries.coeff_X_pow_mul']
  cases n <;> simp

private lemma coeff_one_sub_X_pow_mul (m : ℕ) (φ : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ m) * φ) =
      if m ≤ n then PowerSeries.coeff n φ - PowerSeries.coeff (n - m) φ
      else PowerSeries.coeff n φ := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

private lemma isUnit_one_sub_X : IsUnit (1 - PowerSeries.X : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, PowerSeries.constantCoeff_X,
    sub_zero]
  exact isUnit_one

private lemma coeff_one_sub_X_mul_ge (a : ℕ) (ha : 1 ≤ a) :
    (1 - PowerSeries.X) * generatingSeries (SingleBlock fun x ↦ a ≤ x) =
      PowerSeries.X ^ a := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_one_sub_X_mul, PowerSeries.coeff_X_pow]
  cases n with
  | zero => simp only [coeff_generatingSeries_singleBlock]; simp [show (0 : ℕ) ≠ a by omega]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_generatingSeries_singleBlock]
    split_ifs <;> omega

/-! ### Block-List Predicates -/

/-- Predicate holding when every block of `l` is congruent to `1` modulo `m`. -/
def AllModEqOne (m : ℕ) (l : List ℕ) : Prop :=
  ∀ x ∈ l, x ≡ 1 [MOD m]

/-- Characterization of `Composition.AllModEqOne`. -/
theorem allModEqOne_iff {m : ℕ} {l : List ℕ} :
    AllModEqOne m l ↔ ∀ x ∈ l, x ≡ 1 [MOD m] := by rfl

/-- Decidability instance for `Composition.AllModEqOne`. -/
instance instDecidablePredAllModEqOne (m : ℕ) : DecidablePred (AllModEqOne m) :=
  fun _ ↦ decidable_of_iff _ allModEqOne_iff.symm

/-- Block-list predicate characterizing membership in `Composition.huangLeft`. -/
def HuangLeftList (m k : ℕ) (l : List ℕ) : Prop :=
  (∀ x ∈ l, x ≡ 1 [MOD m] ∨ m < x) ∧ l.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m])) = k

/-- Characterization of `Composition.HuangLeftList`. -/
theorem huangLeftList_iff {m k : ℕ} {l : List ℕ} :
    HuangLeftList m k l ↔
      (∀ x ∈ l, x ≡ 1 [MOD m] ∨ m < x) ∧
        l.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m])) = k := by rfl

/-- Decidability instance for `Composition.HuangLeftList`. -/
instance instDecidablePredHuangLeftList (m k : ℕ) : DecidablePred (HuangLeftList m k) :=
  fun _ ↦ decidable_of_iff _ huangLeftList_iff.symm

private abbrev HuangLeftPos (m k : ℕ) (l : List ℕ) : Prop :=
  HuangLeftList m k l ∧ match l with | [] => False | x :: _ => ¬ x ≡ 1 [MOD m]

private instance decHuangLeftPos (m k : ℕ) : DecidablePred (HuangLeftPos m k) :=
  fun l ↦ match l with
  | [] => isFalse fun ⟨_, h⟩ ↦ h
  | x :: xs => decidable_of_iff (HuangLeftList m k (x :: xs) ∧ ¬ x ≡ 1 [MOD m]) Iff.rfl

/-- Predicate holding when every block of `l` is at least `m`. -/
def AllGe (m : ℕ) (l : List ℕ) : Prop :=
  ∀ x ∈ l, m ≤ x

/-- Characterization of `Composition.AllGe`. -/
theorem allGe_iff {m : ℕ} {l : List ℕ} : AllGe m l ↔ ∀ x ∈ l, m ≤ x := by rfl

/-- Decidability instance for `Composition.AllGe`. -/
instance instDecidablePredAllGe (m : ℕ) : DecidablePred (AllGe m) :=
  fun _ ↦ decidable_of_iff _ allGe_iff.symm

/-- Predicate holding when `l` is nonempty and every block of `l` is at least `m`. -/
def NeNilAndAllGe (m : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧ ∀ x ∈ l, m ≤ x

/-- Characterization of `Composition.NeNilAndAllGe`. -/
theorem neNilAndAllGe_iff {m : ℕ} {l : List ℕ} :
    NeNilAndAllGe m l ↔ l ≠ [] ∧ ∀ x ∈ l, m ≤ x := by rfl

/-- Decidability instance for `Composition.NeNilAndAllGe`. -/
instance instDecidablePredNeNilAndAllGe (m : ℕ) : DecidablePred (NeNilAndAllGe m) :=
  fun _ ↦ decidable_of_iff _ neNilAndAllGe_iff.symm

private abbrev FirstGtAllGe (m : ℕ) (l : List ℕ) : Prop :=
  match l with | [] => False | x :: xs => m < x ∧ ∀ y ∈ xs, m ≤ y

private instance decFirstGtAllGe (m : ℕ) : DecidablePred (FirstGtAllGe m) :=
  fun l ↦ match l with
  | [] => isFalse id
  | x :: xs => decidable_of_iff (m < x ∧ ∀ y ∈ xs, m ≤ y) Iff.rfl

private abbrev FirstGt (m : ℕ) (l : List ℕ) : Prop :=
  match l with | [] => False | x :: _ => m < x

private instance decFirstGt (m : ℕ) : DecidablePred (FirstGt m) :=
  fun l ↦ match l with | [] => isFalse id | x :: _ => decidable_of_iff (m < x) Iff.rfl

private def IsHuangValidSmallIndexList (m : ℕ) (l : List ℕ) (i : ℕ) : Prop :=
  0 < i ∧ i + 1 < l.length ∧ ∃ hprev : i - 1 < l.length, ∃ hnext : i + 1 < l.length,
    m ≤ l[i - 1] ∧ (i + 1 = l.length - 1 ∨ m < l[i + 1])

/-- Block-list predicate characterizing membership in `Composition.huangRight`. -/
def HuangRightList (m k : ℕ) (l : List ℕ) : Prop :=
  l.countP (fun x ↦ decide (x < m)) = k ∧
    ∀ i (hi : i < l.length), l[i] < m → IsHuangValidSmallIndexList m l i

/-- Characterization of `Composition.HuangRightList`. -/
theorem huangRightList_iff {m k : ℕ} {l : List ℕ} :
    HuangRightList m k l ↔
      l.countP (fun x ↦ decide (x < m)) = k ∧
        ∀ i : Fin l.length, l[i.val] < m →
          0 < i.val ∧ i.val + 1 < l.length ∧
            ∃ hprev : i.val - 1 < l.length, ∃ hnext : i.val + 1 < l.length,
              m ≤ l[i.val - 1] ∧ (i.val + 1 = l.length - 1 ∨ m < l[i.val + 1]) :=
  ⟨fun ⟨hc, hv⟩ ↦ ⟨hc, fun i hlt ↦ hv i.val i.isLt hlt⟩,
    fun ⟨hc, hv⟩ ↦ ⟨hc, fun i hi hlt ↦ hv ⟨i, hi⟩ hlt⟩⟩

/-- On the block list of a composition of `n + m - 1`, `Composition.HuangRightList` agrees with
membership in `Composition.huangRight`. -/
theorem huangRightList_blocks_iff_mem_huangRight {n m k : ℕ} {c : Composition (n + m - 1)} :
    HuangRightList m k c.blocks ↔ c ∈ huangRight n m k := by
  rw [mem_huangRight, huangRightList_iff]
  simp only [isHuangValidSmallIndex_iff]
  exact ⟨fun ⟨hc, hv⟩ ↦ ⟨hc, fun i hi hlt ↦ hv ⟨i, hi⟩ hlt⟩,
    fun ⟨hc, hv⟩ ↦ ⟨hc, fun i hlt ↦ hv i.val i.isLt hlt⟩⟩

/-- Decidability instance for `Composition.HuangRightList`. -/
instance instDecidablePredHuangRightList (m k : ℕ) : DecidablePred (HuangRightList m k) :=
  fun _ ↦ decidable_of_iff _ huangRightList_iff.symm

/-- Block-list predicate characterizing valid tails following a small part in
`Composition.huangRight`. -/
def HuangTailList (m k : ℕ) (l : List ℕ) : Prop :=
  match k with
  | 0 => l = [m] ∨ FirstGtAllGe m l
  | _ + 1 => HuangRightList m k l ∧ FirstGt m l

/-- Characterization of `Composition.HuangTailList` at `k = 0`. -/
theorem huangTailList_zero_iff {m : ℕ} {l : List ℕ} :
    HuangTailList m 0 l ↔
      l = [m] ∨ match l with | [] => False | x :: xs => m < x ∧ ∀ y ∈ xs, m ≤ y := by rfl

/-- Characterization of `Composition.HuangTailList` at `k + 1`. -/
theorem huangTailList_succ_iff {m k : ℕ} {l : List ℕ} :
    HuangTailList m (k + 1) l ↔
      HuangRightList m (k + 1) l ∧ match l with | [] => False | x :: _ => m < x := by rfl

/-- Decidability instance for `Composition.HuangTailList`. -/
instance instDecidablePredHuangTailList (m k : ℕ) : DecidablePred (HuangTailList m k) :=
  fun l ↦ match k, l with
  | 0, [] => isFalse fun ht ↦ by
    rcases huangTailList_zero_iff.mp ht with h | h
    · exact List.cons_ne_nil _ _ h.symm
    · exact h
  | 0, x :: xs =>
    if h : (x :: xs) = [m] ∨ m < x ∧ ∀ y ∈ xs, m ≤ y then
      isTrue (huangTailList_zero_iff.mpr h)
    else isFalse fun ht ↦ h (huangTailList_zero_iff.mp ht)
  | _ + 1, [] => isFalse fun ht ↦ (huangTailList_succ_iff.mp ht).2
  | k' + 1, x :: xs =>
    if h : HuangRightList m (k' + 1) (x :: xs) ∧ m < x then
      isTrue (huangTailList_succ_iff.mpr h)
    else isFalse fun ht ↦ h (huangTailList_succ_iff.mp ht)

private def HuangSmallHead (m k : ℕ) (l : List ℕ) : Prop :=
  match l with | [] => False | s :: u => s < m ∧ HuangTailList m k u

private instance decHuangSmallHead (m k : ℕ) : DecidablePred (HuangSmallHead m k) :=
  fun l ↦ match l with
  | [] => isFalse (by simp [HuangSmallHead])
  | s :: u => decidable_of_iff (s < m ∧ HuangTailList m k u) (by simp [HuangSmallHead])

/-! ### Left-Hand Side Generating Series -/

/-- Rational equation satisfied by the generating series of compositions with all parts congruent
to `1` modulo `m` when `2 ≤ m`. -/
theorem generatingSeries_modEqOne_eq (m : ℕ) (hm : 2 ≤ m) :
    generatingSeries (AllModEqOne m) * (1 - PowerSeries.X - PowerSeries.X ^ m) =
      1 - PowerSeries.X ^ m := by
  set G := generatingSeries (AllModEqOne m)
  set F := generatingSeries (SingleBlock fun x ↦ x ≡ 1 [MOD m])
  have hFG : G = 1 + F * G := by
    have hdisj : G = generatingSeries (fun l ↦ l = []) +
        generatingSeries (fun l ↦ l ≠ [] ∧ AllModEqOne m l) := by
      refine generatingSeries_disjoint_union (fun l _ ⟨h1, h2, _⟩ ↦ h2 h1) fun l _ ↦ ?_
      rcases l with - | ⟨x, xs⟩ <;> simp [allModEqOne_iff]
    have h1 : generatingSeries (fun l ↦ l = []) = 1 := generatingSeries_eq_one fun _ _ ↦ Iff.rfl
    have hmul : F * G = generatingSeries (fun l ↦ l ≠ [] ∧ AllModEqOne m l) := by
      refine generatingSeries_cons_mul fun l _ ↦ ?_
      rcases l with - | ⟨x, xs⟩ <;> simp [allModEqOne_iff]
    rw [h1, ← hmul] at hdisj; exact hdisj
  have hXF : (1 - PowerSeries.X ^ m) * F = PowerSeries.X := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_one_sub_X_pow_mul, coeff_generatingSeries_singleBlock,
      coeff_generatingSeries_singleBlock, PowerSeries.coeff_X]
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte]
      by_cases heq : n = m
      · rw [heq]
        have hmmod : ¬ m ≡ 1 [MOD m] := by
          rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; exact Nat.zero_ne_one
        simp [hmmod, show m ≠ 1 by omega]
      · have hmod : n ≡ 1 [MOD m] ↔ n - m ≡ 1 [MOD m] := by
          rw [Nat.ModEq, Nat.ModEq]; nth_rw 1 [← Nat.sub_add_cancel hmn]; rw [Nat.add_mod_right]
        simp only [show 0 < n by omega, show 0 < n - m by omega, true_and, hmod,
          show n ≠ 1 by omega, ↓reduceIte]
        split_ifs <;> ring
    · simp only [hmn, ↓reduceIte]
      rcases n with - | - | k'
      · simp
      · simp [Nat.ModEq.rfl]
      · have hmod : ¬ (k' + 2) ≡ 1 [MOD m] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        simp [hmod]
  have hGmul : (1 - PowerSeries.X ^ m) * G = (1 - PowerSeries.X ^ m) + PowerSeries.X * G := by
    conv_lhs => rw [hFG]
    rw [mul_add, mul_one, ← mul_assoc, hXF]
  rw [show G * (1 - PowerSeries.X - PowerSeries.X ^ m) =
      (1 - PowerSeries.X ^ m) * G - PowerSeries.X * G by ring, hGmul]
  ring

/-- Closed form for the generating series of single exceptional parts `x > m` with
`¬ x ≡ 1 [MOD m]` after clearing `(1 - X) * (1 - X ^ m)`. -/
theorem generatingSeries_specialBlock_eq (m : ℕ) (hm : 2 ≤ m) :
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ m) *
        generatingSeries (SingleBlock fun x ↦ m < x ∧ ¬ x ≡ 1 [MOD m]) =
      PowerSeries.X ^ (m + 2) * (1 - PowerSeries.X ^ (m - 1)) := by
  set H := generatingSeries (SingleBlock fun x ↦ m < x ∧ ¬ x ≡ 1 [MOD m])
  have hMH : ∀ n, PowerSeries.coeff n ((1 - PowerSeries.X ^ m) * H) =
      if m + 2 ≤ n ∧ n ≤ 2 * m then 1 else 0 := by
    intro n
    rw [coeff_one_sub_X_pow_mul, coeff_generatingSeries_singleBlock,
      coeff_generatingSeries_singleBlock]
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte]
      by_cases h2m : n ≤ 2 * m
      · have hsub_le : ¬ m < n - m := by omega
        simp only [hsub_le, false_and, and_false, ↓reduceIte, sub_zero]
        by_cases hlt : m < n
        · by_cases hm1 : n = m + 1
          · rw [hm1]
            have hmod : m + 1 ≡ 1 [MOD m] := by
              rw [Nat.ModEq, Nat.add_comm, Nat.add_mod_right]
            simp [hmod]
          · have hmod : ¬ n ≡ 1 [MOD m] := by
              rw [Nat.ModEq]; nth_rw 1 [← Nat.sub_add_cancel hmn]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < m)]
              rcases eq_or_lt_of_le (show n - m ≤ m by omega) with heq | hltm
              · rw [heq, Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt hltm]; omega
            simp [hlt, hmod, show 0 < n by omega, show m + 2 ≤ n by omega, h2m]
        · simp [hlt, show ¬ (m + 2 ≤ n ∧ n ≤ 2 * m) by omega]
      · have hmod : n ≡ 1 [MOD m] ↔ n - m ≡ 1 [MOD m] := by
          rw [Nat.ModEq, Nat.ModEq]; nth_rw 1 [← Nat.sub_add_cancel hmn]; rw [Nat.add_mod_right]
        simp only [show 0 < n by omega, show m < n by omega, show 0 < n - m by omega,
          show m < n - m by omega, hmod, true_and, show ¬ (m + 2 ≤ n ∧ n ≤ 2 * m) by omega,
          ↓reduceIte]
        split_ifs <;> ring
    · simp only [hmn, ↓reduceIte]
      simp [show ¬ m < n by omega, show ¬ (m + 2 ≤ n ∧ n ≤ 2 * m) by omega]
  have hRHS :
      PowerSeries.X ^ (m + 2) * (1 - PowerSeries.X ^ (m - 1)) =
        (PowerSeries.X : PowerSeries ℤ) ^ (m + 2) - PowerSeries.X ^ (2 * m + 1) := by
    rw [mul_sub, mul_one, ← pow_add, show m + 2 + (m - 1) = 2 * m + 1 by omega]
  rw [hRHS]
  refine PowerSeries.ext fun n ↦ ?_
  rw [mul_assoc, coeff_one_sub_X_mul, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  cases n with
  | zero => simp only [↓reduceIte, hMH 0]; split_ifs <;> omega
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, hMH (k + 1), hMH k, Nat.add_sub_cancel]
    split_ifs <;> omega

/-- At `k = 0`, the generating series of `Composition.HuangLeftList m 0` equals that of
`Composition.AllModEqOne m`. -/
theorem generatingSeries_huangLeft_zero (m : ℕ) :
    generatingSeries (HuangLeftList m 0) = generatingSeries (AllModEqOne m) := by
  refine generatingSeries_congr fun l _ ↦ ?_
  simp only [huangLeftList_iff, allModEqOne_iff, List.countP_eq_zero, decide_eq_true_eq, not_not]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun x hx ↦ Or.inl (h x hx), h⟩⟩

private lemma series_huangLeft_succ (m k : ℕ) :
    generatingSeries (HuangLeftList m (k + 1)) =
      generatingSeries (AllModEqOne m) *
        generatingSeries (SingleBlock fun x ↦ m < x ∧ ¬ x ≡ 1 [MOD m]) *
        generatingSeries (HuangLeftList m k) := by
  have h1 :
      generatingSeries (AllModEqOne m) * generatingSeries (HuangLeftPos m (k + 1)) =
        generatingSeries (HuangLeftList m (k + 1)) := by
    let p : ℕ → Bool := fun x ↦ decide (x ≡ 1 [MOD m])
    refine generatingSeries_takeWhile_mul p (fun l _ h x hx ↦ by simp [p, h x hx]) ?_ ?_ ?_
    · intro l _ h hl
      rcases l with - | ⟨x, xs⟩ <;> [exact (Nat.lt_irrefl 0 hl).elim; simpa [p] using h.2]
    · intro l₁ l₂ _ _ h₁ h₂
      refine ⟨fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ Or.inl (h₁ x h)) (h₂.1.1 x), ?_⟩
      rw [List.countP_append]
      have hz : l₁.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m])) = 0 := by
        rw [List.countP_eq_zero]; intro x hx; simp [h₁ x hx]
      rw [hz, zero_add, h₂.1.2]
    · intro l _ hl
      have hl₁ : ∀ x ∈ l.takeWhile p, x ≡ 1 [MOD m] := fun x hx ↦ by
        simpa [p] using List.mem_takeWhile_imp hx
      have happ := List.takeWhile_append_dropWhile (p := p) (l := l)
      have hsub : ∀ x ∈ l.dropWhile p, x ≡ 1 [MOD m] ∨ m < x := fun x hx ↦
        hl.1 x (happ ▸ List.mem_append_right _ hx)
      have hcnt : (l.dropWhile p).countP (fun x ↦ decide (¬ x ≡ 1 [MOD m])) = k + 1 := by
        have hsum := congrArg (List.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m]))) happ
        rw [List.countP_append, hl.2] at hsum
        have hz : (l.takeWhile p).countP (fun x ↦ decide (¬ x ≡ 1 [MOD m])) = 0 := by
          rw [List.countP_eq_zero]; intro x hx; simp [hl₁ x hx]
        omega
      refine ⟨hl₁, ⟨hsub, hcnt⟩, ?_⟩
      rcases hdw : l.dropWhile p with - | ⟨y, ys⟩
      · simp [hdw] at hcnt
      · simpa [p, hdw] using List.dropWhile_get_zero_not p l (by rw [hdw]; simp)
  have h2 :
      generatingSeries (SingleBlock fun x ↦ m < x ∧ ¬ x ≡ 1 [MOD m]) *
          generatingSeries (HuangLeftList m k) =
        generatingSeries (HuangLeftPos m (k + 1)) := by
    refine generatingSeries_cons_mul fun l _ ↦ ?_
    rcases l with - | ⟨x, xs⟩
    · simp [HuangLeftPos]
    · dsimp [HuangLeftPos, HuangLeftList]
      rw [List.forall_mem_cons, List.countP_cons]
      constructor
      · rintro ⟨⟨⟨hx1, hxs⟩, hcnt⟩, hne⟩
        have hdec : decide (¬ x ≡ 1 [MOD m]) = true := decide_eq_true hne
        simp only [hdec, ↓reduceIte] at hcnt
        exact ⟨⟨hx1.resolve_left hne, hne⟩, hxs, by omega⟩
      · rintro ⟨⟨hgt, hne⟩, hxs, hcnt⟩
        have hdec : decide (¬ x ≡ 1 [MOD m]) = true := decide_eq_true hne
        exact ⟨⟨⟨Or.inr hgt, hxs⟩, by simp only [hdec, ↓reduceIte, hcnt]⟩, hne⟩
  rw [← h1, ← h2, mul_assoc]

/-- Product formula for the generating series of `Composition.HuangLeftList m k`. -/
theorem generatingSeries_huangLeft_eq (m k : ℕ) :
    generatingSeries (HuangLeftList m k) =
      generatingSeries (AllModEqOne m) ^ (k + 1) *
        generatingSeries (SingleBlock fun x ↦ m < x ∧ ¬ x ≡ 1 [MOD m]) ^ k := by
  induction k with
  | zero => simp [generatingSeries_huangLeft_zero]
  | succ k ih => rw [series_huangLeft_succ, ih]; ring

/-! ### Right-Hand Side Generating Series -/

private lemma series_allGe_eq_one_add (m : ℕ) :
    generatingSeries (AllGe m) = 1 + generatingSeries (NeNilAndAllGe m) := by
  have hdisj : generatingSeries (AllGe m) =
      generatingSeries (fun l ↦ l = []) + generatingSeries (NeNilAndAllGe m) := by
    refine generatingSeries_disjoint_union (fun l _ ⟨h1, h2, _⟩ ↦ h2 h1) fun l _ ↦ ?_
    rcases l with - | ⟨x, xs⟩ <;> simp [allGe_iff, neNilAndAllGe_iff]
  rw [hdisj, generatingSeries_eq_one fun _ _ ↦ Iff.rfl]

/-- Rational equation satisfied by the generating series of nonempty compositions with all parts
at least `m` (`1 ≤ m`). -/
theorem generatingSeries_neNilAndAllGe_eq (m : ℕ) (hm : 1 ≤ m) :
    generatingSeries (NeNilAndAllGe m) * (1 - PowerSeries.X - PowerSeries.X ^ m) =
      PowerSeries.X ^ m := by
  set Pge := generatingSeries (NeNilAndAllGe m)
  set Fge := generatingSeries (SingleBlock fun x ↦ m ≤ x)
  have hPge : Pge = Fge * (1 + Pge) := by
    dsimp [Pge, Fge]
    rw [← series_allGe_eq_one_add m]
    symm; refine generatingSeries_cons_mul fun l _ ↦ ?_
    rcases l with - | ⟨x, xs⟩ <;> simp [neNilAndAllGe_iff, allGe_iff]
  have hmul : (1 - PowerSeries.X) * Pge = PowerSeries.X ^ m * (1 + Pge) := by
    conv_lhs => rw [hPge]
    rw [← mul_assoc, coeff_one_sub_X_mul_ge m hm]
  rw [show Pge * (1 - PowerSeries.X - PowerSeries.X ^ m) =
      (1 - PowerSeries.X) * Pge - PowerSeries.X ^ m * Pge by ring, hmul]
  ring

private lemma series_Pgt_eq (m : ℕ) (hm : 1 ≤ m) :
    generatingSeries (FirstGtAllGe m) * (1 - PowerSeries.X - PowerSeries.X ^ m) =
      PowerSeries.X ^ (m + 1) := by
  set Pgt := generatingSeries (FirstGtAllGe m)
  set Pge := generatingSeries (NeNilAndAllGe m)
  set Fgt := generatingSeries (SingleBlock fun x ↦ m + 1 ≤ x)
  have hPgt : Pgt = Fgt * (1 + Pge) := by
    dsimp [Pgt, Pge, Fgt]
    rw [← series_allGe_eq_one_add m]
    symm; refine generatingSeries_cons_mul fun l _ ↦ ?_
    rcases l with - | ⟨x, xs⟩ <;> simp [FirstGtAllGe, allGe_iff]
  have hXF : (1 - PowerSeries.X) * Fgt = PowerSeries.X ^ (m + 1) :=
    coeff_one_sub_X_mul_ge (m + 1) (by omega)
  have hPge1 : (1 + Pge) * (1 - PowerSeries.X - PowerSeries.X ^ m) = 1 - PowerSeries.X := by
    rw [add_mul, one_mul, generatingSeries_neNilAndAllGe_eq m hm]; ring
  refine isUnit_one_sub_X.mul_left_cancel ?_
  rw [show (1 - PowerSeries.X) * (Pgt * (1 - PowerSeries.X - PowerSeries.X ^ m)) =
      ((1 - PowerSeries.X) * Fgt) * ((1 + Pge) * (1 - PowerSeries.X - PowerSeries.X ^ m)) by
      rw [hPgt]; ring, hXF, hPge1]
  ring

/-- Closed form for the generating series of single small blocks `x < m` (`1 ≤ m`) after
multiplying by `1 - X`. -/
theorem generatingSeries_singleBlock_lt_eq (m : ℕ) (hm : 1 ≤ m) :
    (1 - PowerSeries.X) * generatingSeries (SingleBlock fun x ↦ x < m) =
      PowerSeries.X * (1 - PowerSeries.X ^ (m - 1)) := by
  rw [mul_sub, mul_one, ← pow_succ', show m - 1 + 1 = m by omega]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_one_sub_X_mul, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  cases n with
  | zero => simp only [coeff_generatingSeries_singleBlock]; simp [show (0 : ℕ) ≠ m by omega]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_generatingSeries_singleBlock]
    split_ifs <;> omega

private lemma huangTail_ne_nil {m k : ℕ} {u : List ℕ} (hu : HuangTailList m k u) : u ≠ [] := by
  cases k with
  | zero => rcases hu with rfl | hgt <;> [simp; rcases u with - | ⟨_, _⟩ <;> simp_all]
  | succ _ => rcases u with - | ⟨_, _⟩ <;> [exact hu.2.elim; simp]

private lemma huangTail_head_ge {m k : ℕ} {u : List ℕ} (hu : HuangTailList m k u)
    (h0 : 0 < u.length) : m ≤ u[0]'h0 := by
  cases k with
  | zero =>
    rcases hu with rfl | hgt
    · simp
    · rcases u with - | ⟨_, _⟩ <;> [exact hgt.elim; exact le_of_lt hgt.1]
  | succ _ => rcases u with - | ⟨_, _⟩ <;> [exact hu.2.elim; exact le_of_lt hu.2]

private lemma huangTail_tail_cond {m k : ℕ} {u : List ℕ} (hu : HuangTailList m k u) :
    u.length = 1 ∨ ∃ h0 : 0 < u.length, m < u[0]'h0 := by
  cases k with
  | zero =>
    rcases hu with rfl | hgt
    · exact Or.inl rfl
    · rcases u with - | ⟨_, _⟩ <;> [exact hgt.elim; exact Or.inr ⟨by simp, hgt.1⟩]
  | succ _ => rcases u with - | ⟨_, _⟩ <;> [exact hu.2.elim; exact Or.inr ⟨by simp, hu.2⟩]

private lemma huangTail_right {m k : ℕ} {u : List ℕ} (hu : HuangTailList m k u) :
    HuangRightList m k u := by
  cases k with
  | zero =>
    have hall : ∀ x ∈ u, m ≤ x := by
      rcases hu with rfl | hgt
      · simp
      · rcases u with - | ⟨x, xs⟩
        · exact hgt.elim
        · exact List.forall_mem_cons.mpr ⟨le_of_lt hgt.1, hgt.2⟩
    refine ⟨?_, fun i hi hlt ↦ absurd hlt (Nat.not_lt.mpr (hall _ (List.getElem_mem hi)))⟩
    rw [List.countP_eq_zero]; intro x hx; simp [Nat.not_lt.mpr (hall x hx)]
  | succ _ => exact hu.1

private lemma getElem_append_cons {p u : List ℕ} {s i j : ℕ} (hi : i < (p ++ s :: u).length)
    (hj : j < u.length) (hij : i = p.length + 1 + j) :
    (p ++ s :: u)[i]'hi = u[j]'hj := by
  subst hij; rw [List.getElem_append_right (by omega)]
  have hidx : p.length + 1 + j - p.length = j + 1 := by omega
  simp [hidx]

private lemma huangRight_split {m k : ℕ} {l : List ℕ} (hl : HuangRightList m (k + 1) l) :
    NeNilAndAllGe m (l.takeWhile fun x ↦ decide (m ≤ x)) ∧
      HuangSmallHead m k (l.dropWhile fun x ↦ decide (m ≤ x)) := by
  let p : ℕ → Bool := fun x ↦ decide (m ≤ x)
  set l₁ := l.takeWhile p; set v := l.dropWhile p
  have happ : l₁ ++ v = l := List.takeWhile_append_dropWhile (p := p) (l := l)
  have hl₁_ge : ∀ x ∈ l₁, m ≤ x := fun x hx ↦ by simpa [p] using List.mem_takeWhile_imp hx
  have hv_ne : v ≠ [] := by
    intro hnil
    have hall : ∀ x ∈ l, m ≤ x := fun x hx ↦
      hl₁_ge x (by rw [← happ, hnil, List.append_nil] at hx; exact hx)
    have h0 : l.countP (fun x ↦ decide (x < m)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; simp [Nat.not_lt.mpr (hall x hx)]
    have := hl.1; omega
  rcases hv_eq : v with - | ⟨s, u⟩
  · exact (hv_ne hv_eq).elim
  · have hs_lt : s < m := by
      have hdw : l.dropWhile p = s :: u := hv_eq
      have hnot : ¬ m ≤ s := by
        simpa [p, hdw] using List.dropWhile_get_zero_not p l (by rw [hdw]; simp)
      exact Nat.lt_of_not_le hnot
    have hl' : HuangRightList m (k + 1) (l₁ ++ s :: u) := (by rw [← happ, hv_eq] : l = _) ▸ hl
    have hlen : (l₁ ++ s :: u).length = l₁.length + 1 + u.length := by
      rw [List.length_append, List.length_cons]; omega
    have hla_lt : l₁.length < (l₁ ++ s :: u).length := by rw [hlen]; omega
    have hla : (l₁ ++ s :: u)[l₁.length]'hla_lt = s := by
      rw [List.getElem_append_right (le_refl _)]; simp
    have hval := hl'.2 l₁.length hla_lt (by rw [hla]; exact hs_lt)
    have hl₁_ne : l₁ ≠ [] := List.ne_nil_of_length_pos hval.1
    have hu_len_pos : 0 < u.length := by have := hval.2.1; rw [hlen] at this; omega
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos hu_len_pos
    have hu_cnt : u.countP (fun x ↦ decide (x < m)) = k := by
      have hsum := hl'.1; rw [List.countP_append, List.countP_cons] at hsum
      have hz : l₁.countP (fun x ↦ decide (x < m)) = 0 := by
        rw [List.countP_eq_zero]; intro x hx; simp [Nat.not_lt.mpr (hl₁_ge x hx)]
      simp only [hz, zero_add, hs_lt, decide_true, ↓reduceIte] at hsum; omega
    have hu_cond : u.length = 1 ∨ ∃ h0 : 0 < u.length, m < u[0]'h0 := by
      rcases hval.2.2 with ⟨_, hn, _, hlast | hgt⟩
      · left; rw [hlen] at hlast; omega
      · right; exact ⟨hu_len_pos, (getElem_append_cons hn hu_len_pos rfl) ▸ hgt⟩
    have hu_tail : HuangTailList m k u := by
      cases k with
      | zero =>
        have hall_u : ∀ x ∈ u, m ≤ x := fun x hx ↦ by
          by_contra hnot
          have hpos : 0 < u.countP (fun y ↦ decide (y < m)) :=
            List.countP_pos_iff.mpr ⟨x, hx, by simpa using Nat.lt_of_not_le hnot⟩
          omega
        rcases u with - | ⟨y, ys⟩
        · exact (hu_ne rfl).elim
        · rcases hu_cond with hlen1 | ⟨_, hy⟩
          · rcases ys with - | ⟨z, zs⟩
            · rcases eq_or_lt_of_le (hall_u y List.mem_cons_self) with rfl | hgt
              · exact Or.inl rfl
              · exact Or.inr ⟨hgt, by simp⟩
            · simp at hlen1
          · exact Or.inr ⟨hy, fun z hz ↦ hall_u z (List.mem_cons_of_mem y hz)⟩
      | succ k' =>
        have hu_right : HuangRightList m (k' + 1) u := by
          refine ⟨hu_cnt, fun j hj hltj ↦ ?_⟩
          have hj_full : l₁.length + 1 + j < (l₁ ++ s :: u).length := by rw [hlen]; omega
          have hgetj := getElem_append_cons hj_full hj rfl
          have hvalj := hl'.2 (l₁.length + 1 + j) hj_full (by rw [hgetj]; exact hltj)
          have hj_pos : 0 < j := by
            by_contra hnot
            have hj0 : j = 0 := by omega
            subst hj0
            have hval1 := hl'.2 (l₁.length + 1) hj_full (by simpa [hgetj] using hltj)
            rcases hval1.2.2 with ⟨hp1, _, hge1, _⟩
            have hprev1 : (l₁ ++ s :: u)[(l₁.length + 1) - 1]'hp1 =
                (l₁ ++ s :: u)[l₁.length]'hla_lt := by
              have : ∀ {idx} (hidx : idx < (l₁ ++ s :: u).length), idx = l₁.length →
                  (l₁ ++ s :: u)[idx]'hidx = (l₁ ++ s :: u)[l₁.length]'hla_lt := by
                rintro _ _ rfl; rfl
              exact this hp1 (by omega)
            rw [hprev1, hla] at hge1; omega
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj_pos)
          rcases hvalj.2.2 with ⟨hpj, hnj, hgej, hbrj⟩
          have hj1 : j' + 1 + 1 < u.length := by rw [hlen] at hnj; omega
          refine ⟨Nat.succ_pos j', hj1, by omega, hj1, ?_, ?_⟩
          · have hprev := getElem_append_cons hpj (by omega : j' < u.length) (by omega)
            simpa [Nat.add_sub_cancel] using (hprev ▸ hgej)
          · rcases hbrj with hlast | hgt
            · left; rw [hlen] at hlast; omega
            · right; exact (getElem_append_cons hnj hj1 (by omega)) ▸ hgt
        have hu_len_gt : 1 < u.length := by
          obtain ⟨x, hx, hxlt⟩ :=
            List.countP_pos_iff.mp (by omega : 0 < u.countP (fun x ↦ decide (x < m)))
          rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
          have h0j := (hu_right.2 j hj (by simpa using hxlt)).1
          have hj1 := (hu_right.2 j hj (by simpa using hxlt)).2.1
          omega
        rcases hu_cond with hlen1 | ⟨hu0, hgt0⟩
        · omega
        · rcases u with - | ⟨y, ys⟩ <;> [simp at hu0; exact ⟨hu_right, hgt0⟩]
    exact ⟨⟨hl₁_ne, hl₁_ge⟩, hs_lt, hu_tail⟩

private lemma huangRight_append {m k : ℕ} {p u : List ℕ} {s : ℕ}
    (hp_ne : p ≠ []) (hp_ge : ∀ x ∈ p, m ≤ x) (hs_lt : s < m) (hu : HuangTailList m k u) :
    HuangRightList m (k + 1) (p ++ s :: u) := by
  have hu_ne : u ≠ [] := huangTail_ne_nil hu
  have hu_right := huangTail_right hu
  have hu_cond := huangTail_tail_cond hu
  have hlen : (p ++ s :: u).length = p.length + 1 + u.length := by
    rw [List.length_append, List.length_cons]; omega
  refine ⟨?_, fun i hi hlt ↦ ?_⟩
  · rw [List.countP_append, List.countP_cons, hu_right.1]
    have hz : p.countP (fun x ↦ decide (x < m)) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; simp [Nat.not_lt.mpr (hp_ge x hx)]
    simp [hz, hs_lt]
  · by_cases hlt_p : i < p.length
    · have hget : (p ++ s :: u)[i]'hi = p[i]'hlt_p := List.getElem_append_left hlt_p
      exact absurd (hget ▸ hlt) (Nat.not_lt.mpr (hp_ge _ (List.getElem_mem hlt_p)))
    · by_cases heq : i = p.length
      · subst heq
        have hpos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
        have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu_ne
        have hsucc : p.length + 1 < (p ++ s :: u).length := by rw [hlen]; omega
        refine ⟨hpos, hsucc, by rw [hlen]; omega, hsucc, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]
          exact hp_ge _ (List.getElem_mem (by omega))
        · rcases hu_cond with hlen1 | ⟨hu0', hgt0⟩
          · left; rw [hlen]; omega
          · right; exact (getElem_append_cons hsucc hu0' (by omega)) ▸ hgt0
      · have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu_ne
        have hne_s : i ≠ p.length + 1 := by
          intro heq1; have hget := getElem_append_cons hi hu0 heq1
          exact absurd (hget ▸ hlt) (Nat.not_lt.mpr (huangTail_head_ge hu hu0))
        have hj_pos : 0 < i - (p.length + 1) := by omega
        obtain ⟨j', hj'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj_pos)
        have hj_lt : j' + 1 < u.length := by rw [hlen] at hi; omega
        have hget := getElem_append_cons hi hj_lt (by omega)
        have hvalj := hu_right.2 (j' + 1) hj_lt (hget ▸ hlt)
        rcases hvalj.2.2 with ⟨hpj, hnj, hgej, hbrj⟩
        have hi_succ : i + 1 < (p ++ s :: u).length := by rw [hlen]; omega
        have hi_prev : i - 1 < (p ++ s :: u).length := by rw [hlen]; omega
        refine ⟨by omega, hi_succ, hi_prev, hi_succ, ?_, ?_⟩
        · have hget_p := getElem_append_cons hi_prev (by omega : j' < u.length) (by omega)
          simpa [Nat.add_sub_cancel] using (hget_p ▸ hgej)
        · rcases hbrj with hlast | hgt
          · left; rw [hlen]; omega
          · right; exact (getElem_append_cons hi_succ hnj (by omega)) ▸ hgt

private lemma series_Btail_zero (m : ℕ) (hm : 1 ≤ m) :
    generatingSeries (HuangTailList m 0) =
      PowerSeries.X ^ m + generatingSeries (FirstGtAllGe m) := by
  rw [← generatingSeries_single_eq m hm]
  exact generatingSeries_disjoint_union
    (fun l _ ⟨h1, hgt⟩ ↦ by rw [h1] at hgt; exact lt_irrefl m hgt.1)
    fun l _ ↦ Iff.rfl

private lemma series_HuangSmallHead_eq (m k : ℕ) :
    generatingSeries (HuangSmallHead m k) =
      generatingSeries (SingleBlock fun x ↦ x < m) * generatingSeries (HuangTailList m k) := by
  symm; refine generatingSeries_cons_mul fun l _ ↦ ?_
  rcases l with - | ⟨s, u⟩ <;> simp [HuangSmallHead]

private lemma series_Btail_succ (m k : ℕ) :
    generatingSeries (HuangTailList m (k + 1)) =
      generatingSeries (FirstGtAllGe m) *
        generatingSeries (SingleBlock fun x ↦ x < m) *
        generatingSeries (HuangTailList m k) := by
  rw [mul_assoc, ← series_HuangSmallHead_eq m k]; symm
  let p : ℕ → Bool := fun x ↦ decide (m ≤ x)
  refine generatingSeries_takeWhile_mul p ?_ ?_ ?_ ?_
  · intro l _ h x hx
    rcases l with - | ⟨y, ys⟩
    · exact h.elim
    · rcases List.mem_cons.mp hx with rfl | hmem <;> [simp [p, le_of_lt h.1]; simp [p, h.2 x hmem]]
  · intro l _ h hl
    rcases l with - | ⟨s, u⟩ <;> [exact (Nat.lt_irrefl 0 hl).elim; simp [p, Nat.not_le.mpr h.1]]
  · intro l₁ l₂ _ _ h₁ h₂
    rcases l₁ with - | ⟨y, ys⟩
    · exact h₁.elim
    · rcases l₂ with - | ⟨s, u⟩
      · exact h₂.elim
      · exact ⟨huangRight_append (by simp) (List.forall_mem_cons.mpr ⟨le_of_lt h₁.1, h₁.2⟩)
          h₂.1 h₂.2, h₁.1⟩
  · intro l _ ⟨hr, hgt⟩
    have hs := huangRight_split hr
    rcases l with - | ⟨y, ys⟩
    · exact hgt.elim
    · have htw : (y :: ys).takeWhile p = y :: ys.takeWhile p := by simp [p, le_of_lt hgt]
      have hge := hs.1.2; rw [htw] at hge ⊢
      exact ⟨⟨hgt, fun z hz ↦ hge z (List.mem_cons_of_mem y hz)⟩, hs.2⟩

/-- At `k = 0`, the generating series of `Composition.HuangRightList m 0` is
`1 + generatingSeries (NeNilAndAllGe m)`. -/
theorem generatingSeries_huangRight_zero (m : ℕ) :
    generatingSeries (HuangRightList m 0) = 1 + generatingSeries (NeNilAndAllGe m) := by
  rw [← series_allGe_eq_one_add m]
  refine generatingSeries_congr fun l _ ↦ ?_
  simp only [HuangRightList, allGe_iff, List.countP_eq_zero, decide_eq_true_eq, not_lt]
  exact ⟨fun ⟨h, _⟩ ↦ h,
    fun h ↦ ⟨h, fun i hi hlt ↦ absurd hlt (Nat.not_lt.mpr (h _ (List.getElem_mem hi)))⟩⟩

/-- Prefix-splitting recurrence for the generating series of
`Composition.HuangRightList m (k + 1)`. -/
theorem generatingSeries_huangRight_succ (m k : ℕ) :
    generatingSeries (HuangRightList m (k + 1)) =
      generatingSeries (NeNilAndAllGe m) *
        generatingSeries (SingleBlock fun x ↦ x < m) *
        generatingSeries (HuangTailList m k) := by
  rw [mul_assoc, ← series_HuangSmallHead_eq m k]; symm
  let p : ℕ → Bool := fun x ↦ decide (m ≤ x)
  refine generatingSeries_takeWhile_mul p (fun l _ h x hx ↦ by simp [p, h.2 x hx]) ?_ ?_
    (fun l _ hl ↦ huangRight_split hl)
  · intro l _ h hl
    rcases l with - | ⟨s, u⟩ <;> [exact (Nat.lt_irrefl 0 hl).elim; simp [p, Nat.not_le.mpr h.1]]
  · intro l₁ l₂ _ _ h₁ h₂
    rcases l₂ with - | ⟨s, u⟩ <;> [exact h₂.elim; exact huangRight_append h₁.1 h₁.2 h₂.1 h₂.2]

/-- Closed rational equation satisfied by the tail generating series
`generatingSeries (HuangTailList m k)` when `2 ≤ m`. -/
theorem generatingSeries_huangTail_formula (m k : ℕ) (hm : 2 ≤ m) :
    ((1 - PowerSeries.X) ^ k * (1 - PowerSeries.X - PowerSeries.X ^ m) ^ (k + 1)) *
        generatingSeries (HuangTailList m k) =
      PowerSeries.X ^ (m + k * (m + 2)) * (1 - PowerSeries.X ^ m) *
        (1 - PowerSeries.X ^ (m - 1)) ^ k := by
  have hm1 : 1 ≤ m := by omega
  induction k with
  | zero =>
    rw [pow_zero, one_mul, pow_one, pow_zero, mul_one, zero_mul, add_zero,
      series_Btail_zero m hm1, mul_add,
      mul_comm (1 - PowerSeries.X - PowerSeries.X ^ m) (generatingSeries (FirstGtAllGe m)),
      series_Pgt_eq m hm1, pow_succ]
    ring
  | succ k ih =>
    rw [series_Btail_succ]
    have hstep :
        ((1 - PowerSeries.X) ^ (k + 1) * (1 - PowerSeries.X - PowerSeries.X ^ m) ^ (k + 2)) *
            (generatingSeries (FirstGtAllGe m) * generatingSeries (SingleBlock fun x ↦ x < m) *
              generatingSeries (HuangTailList m k)) =
          (generatingSeries (FirstGtAllGe m) * (1 - PowerSeries.X - PowerSeries.X ^ m)) *
            ((1 - PowerSeries.X) * generatingSeries (SingleBlock fun x ↦ x < m)) *
            (((1 - PowerSeries.X) ^ k * (1 - PowerSeries.X - PowerSeries.X ^ m) ^ (k + 1)) *
              generatingSeries (HuangTailList m k)) := by ring
    rw [hstep, series_Pgt_eq m hm1, generatingSeries_singleBlock_lt_eq m hm1, ih]
    have hpow :
        (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X *
            PowerSeries.X ^ (m + k * (m + 2)) =
          PowerSeries.X ^ (m + (k + 1) * (m + 2)) := by
      rw [← pow_succ, ← pow_add]; congr 1; ring
    rw [← hpow]; ring

end Composition
