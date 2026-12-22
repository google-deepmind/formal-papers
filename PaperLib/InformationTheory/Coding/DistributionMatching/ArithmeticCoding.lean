module

public import PaperLib.InformationTheory.Coding.DistributionMatching.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sequential Arithmetic Coding Interval Partitions

This module formalizes sequential arithmetic coding over finite alphabets under standard Lean
axioms:

1. **Sequential width, base, and subinterval (`InformationTheory.acWidth`,
   `InformationTheory.acBase`, `InformationTheory.acInterval`)**: for a sequential probability
   model `prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ` and word `x : Fin N → Fin A`, defines the
   recursive interval width `acWidth prob x t`, lower endpoint `acBase prob x t`, and final
   half-open subinterval
   `acInterval prob x = Set.Ico (acBase prob x N) (acBase prob x N + acWidth prob x N)`.
2. **Chain-rule product and unit-interval partition**: proves nonnegativity of `acWidth` and
   `acBase`, the chain-rule product identity `acWidth_eq_prod`, pairwise disjointness
   `acInterval_pairwiseDisjoint`, full coverage `iUnion_acInterval` of `Set.Ico 0 1`, unique
   interval membership `existsUnique_mem_acInterval`, and variable-length dyadic code-point
   existence `exists_dyadicVal_mem_acInterval` at length `⌈-log₂ (acWidth prob x N)⌉₊`.

## Main declarations

* `InformationTheory.acWidth`, `InformationTheory.acWidth_def`, `InformationTheory.acWidth_zero`,
  `InformationTheory.acWidth_succ`, `InformationTheory.acWidth_nonneg`,
  `InformationTheory.acWidth_eq_prod`.
* `InformationTheory.acBase`, `InformationTheory.acBase_def`, `InformationTheory.acBase_zero`,
  `InformationTheory.acBase_succ`, `InformationTheory.acBase_nonneg`.
* `InformationTheory.acInterval`, `InformationTheory.acInterval_def`,
  `InformationTheory.mem_acInterval`, `InformationTheory.acInterval_pairwiseDisjoint`,
  `InformationTheory.iUnion_acInterval`, `InformationTheory.acInterval_subset_Ico`,
  `InformationTheory.existsUnique_mem_acInterval`,
  `InformationTheory.exists_dyadicVal_mem_acInterval`.

## References

* Yunus Can Gültekin, Frans M. J. Willems, Alex Alvarado, *Log-CCDM: Distribution Matching via
  Multiplication-free Arithmetic Coding*, arXiv:2207.04040 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace InformationTheory

section ArithmeticCoding

/-- Recursive arithmetic coding interval width `w_t(x)` at step `t` for a sequential symbol
probability model `prob` and word `x : Fin N → Fin A`. -/
noncomputable def acWidth {A N : ℕ} (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (x : Fin N → Fin A) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
    if ht : t < N then
      prob t (fun j : Fin t ↦ x ⟨j.val, Nat.lt_trans j.isLt ht⟩) (x ⟨t, ht⟩) * acWidth prob x t
    else acWidth prob x t

/-- Definitional unfolding of `InformationTheory.acWidth`. -/
lemma acWidth_def {A N : ℕ} (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (x : Fin N → Fin A) (t : ℕ) :
    acWidth prob x t = match t with
      | 0 => 1
      | m + 1 =>
        if hm : m < N then
          prob m (fun j : Fin m ↦ x ⟨j.val, Nat.lt_trans j.isLt hm⟩) (x ⟨m, hm⟩) *
            acWidth prob x m
        else acWidth prob x m := by
  cases t <;> rfl

/-- The initial arithmetic coding width at step `0` is `1`. -/
@[simp, grind =] lemma acWidth_zero {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ) (x : Fin N → Fin A) :
    acWidth prob x 0 = 1 := by
  rfl

/-- Recursive step for `InformationTheory.acWidth` at step `t < N`. -/
lemma acWidth_succ {A N : ℕ} (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (x : Fin N → Fin A) {t : ℕ} (ht : t < N) :
    acWidth prob x (t + 1) =
      prob t (fun j : Fin t ↦ x ⟨j.val, Nat.lt_trans j.isLt ht⟩) (x ⟨t, ht⟩) *
        acWidth prob x t := by
  change (if ht : t < N then _ else _) = _
  split_ifs
  rfl

/-- Recursive arithmetic coding interval base `b_t(x)` at step `t` for a sequential symbol
probability model `prob` and word `x : Fin N → Fin A`. -/
noncomputable def acBase {A N : ℕ} (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (x : Fin N → Fin A) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    if ht : t < N then
      acBase prob x t +
        acWidth prob x t *
          ∑ a ∈ Finset.univ.filter (· < x ⟨t, ht⟩),
            prob t (fun j : Fin t ↦ x ⟨j.val, Nat.lt_trans j.isLt ht⟩) a
    else acBase prob x t

/-- Definitional unfolding of `InformationTheory.acBase`. -/
lemma acBase_def {A N : ℕ} (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (x : Fin N → Fin A) (t : ℕ) :
    acBase prob x t = match t with
      | 0 => 0
      | m + 1 =>
        if hm : m < N then
          acBase prob x m +
            acWidth prob x m *
              ∑ a ∈ Finset.univ.filter (· < x ⟨m, hm⟩),
                prob m (fun j : Fin m ↦ x ⟨j.val, Nat.lt_trans j.isLt hm⟩) a
        else acBase prob x m := by
  cases t <;> rfl

/-- The initial arithmetic coding base at step `0` is `0`. -/
@[simp, grind =] lemma acBase_zero {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ) (x : Fin N → Fin A) :
    acBase prob x 0 = 0 := by
  rfl

/-- Recursive step for `InformationTheory.acBase` at step `t < N`. -/
lemma acBase_succ {A N : ℕ} (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (x : Fin N → Fin A) {t : ℕ} (ht : t < N) :
    acBase prob x (t + 1) =
      acBase prob x t +
        acWidth prob x t *
          ∑ a ∈ Finset.univ.filter (· < x ⟨t, ht⟩),
            prob t (fun j : Fin t ↦ x ⟨j.val, Nat.lt_trans j.isLt ht⟩) a := by
  change (if ht : t < N then _ else _) = _
  split_ifs
  rfl

/-- Half-open arithmetic coding subinterval
`Set.Ico (acBase prob x N) (acBase prob x N + acWidth prob x N)` of `[0, 1)`. -/
noncomputable def acInterval {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ) (x : Fin N → Fin A) : Set ℝ :=
  Set.Ico (acBase prob x N) (acBase prob x N + acWidth prob x N)

/-- Definitional unfolding of `InformationTheory.acInterval`. -/
lemma acInterval_def {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ) (x : Fin N → Fin A) :
    acInterval prob x = Set.Ico (acBase prob x N) (acBase prob x N + acWidth prob x N) := by
  rfl

/-- Membership characterization for `InformationTheory.acInterval`. -/
@[simp, grind =] lemma mem_acInterval {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ) (x : Fin N → Fin A) (y : ℝ) :
    y ∈ acInterval prob x ↔ acBase prob x N ≤ y ∧ y < acBase prob x N + acWidth prob x N := by
  rw [acInterval_def, Set.mem_Ico]

/-- When all step probabilities up to `N` are nonnegative, `acWidth prob x t` is nonnegative for
every step `t`. -/
lemma acWidth_nonneg {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (hnonneg : ∀ t < N, ∀ u a, 0 ≤ prob t u a)
    (x : Fin N → Fin A) (t : ℕ) :
    0 ≤ acWidth prob x t := by
  induction t with
  | zero => simp only [acWidth_zero, zero_le_one]
  | succ t ih =>
    by_cases ht : t < N
    · rw [acWidth_succ prob x ht]
      exact mul_nonneg (hnonneg t ht _ _) ih
    · change 0 ≤ if ht : t < N then _ else acWidth prob x t
      split_ifs
      exact ih

/-- When all step probabilities up to `N` are nonnegative, `acBase prob x t` is nonnegative for
every step `t`. -/
lemma acBase_nonneg {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (hnonneg : ∀ t < N, ∀ u a, 0 ≤ prob t u a)
    (x : Fin N → Fin A) (t : ℕ) :
    0 ≤ acBase prob x t := by
  induction t with
  | zero => simp only [acBase_zero, le_refl]
  | succ t ih =>
    by_cases ht : t < N
    · rw [acBase_succ prob x ht]
      exact add_nonneg ih (mul_nonneg (acWidth_nonneg prob hnonneg x t)
        (Finset.sum_nonneg fun a _ ↦ hnonneg t ht _ a))
    · change 0 ≤ if ht : t < N then _ else acBase prob x t
      split_ifs
      exact ih

private lemma acWidth_eq_prod_of_le {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ) (x : Fin N → Fin A)
    {t : ℕ} (ht : t ≤ N) :
    acWidth prob x t =
      ∏ j : Fin t,
        prob j.val (fun i : Fin j.val ↦ x ⟨i.val, Nat.lt_trans i.isLt
            (Nat.lt_of_lt_of_le j.isLt ht)⟩)
          (x ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩) := by
  induction t with
  | zero => simp only [acWidth_zero, Fin.prod_univ_zero]
  | succ t ih =>
    have ht_lt : t < N := ht
    rw [acWidth_succ prob x ht_lt, ih ht_lt.le, Fin.prod_univ_castSucc, mul_comm]
    rfl

/-- Chain-rule product formula for `InformationTheory.acWidth`:
`acWidth prob x N` equals `∏ t : Fin N, prob t.1 (fun j : Fin t.1 ↦ x ⟨j.1, ...⟩) (x t)`. -/
theorem acWidth_eq_prod {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ) (x : Fin N → Fin A) :
    acWidth prob x N =
      ∏ t : Fin N, prob t.val (fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩) (x t) :=
  acWidth_eq_prod_of_le prob x le_rfl

private lemma acWidth_snoc_of_le {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (u : Fin N → Fin A) (a : Fin A) {t : ℕ} (ht : t ≤ N) :
    acWidth prob (Fin.snoc u a) t = acWidth prob u t := by
  induction t with
  | zero => simp only [acWidth_zero]
  | succ t ih =>
    have htN : t < N := ht
    have htN1 : t < N + 1 := Nat.lt_succ_of_lt htN
    rw [acWidth_succ prob (Fin.snoc u a) htN1, acWidth_succ prob u htN, ih htN.le]
    congr 2
    · ext j
      rw [show (⟨j.val, Nat.lt_trans j.isLt htN1⟩ : Fin (N + 1)) =
        (⟨j.val, Nat.lt_trans j.isLt htN⟩ : Fin N).castSucc from rfl, Fin.snoc_castSucc]
    · rw [show (⟨t, htN1⟩ : Fin (N + 1)) = (⟨t, htN⟩ : Fin N).castSucc from rfl,
        Fin.snoc_castSucc]

private lemma acBase_snoc_of_le {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (u : Fin N → Fin A) (a : Fin A) {t : ℕ} (ht : t ≤ N) :
    acBase prob (Fin.snoc u a) t = acBase prob u t := by
  induction t with
  | zero => simp only [acBase_zero]
  | succ t ih =>
    have htN : t < N := ht
    have htN1 : t < N + 1 := Nat.lt_succ_of_lt htN
    rw [acBase_succ prob (Fin.snoc u a) htN1, acBase_succ prob u htN, ih htN.le,
      acWidth_snoc_of_le prob u a htN.le]
    have h1 : (Fin.snoc u a : Fin (N + 1) → Fin A) ⟨t, htN1⟩ = u ⟨t, htN⟩ := by
      rw [show (⟨t, htN1⟩ : Fin (N + 1)) = (⟨t, htN⟩ : Fin N).castSucc from rfl,
        Fin.snoc_castSucc]
    have h2 : (fun j : Fin t ↦ (Fin.snoc u a : Fin (N + 1) → Fin A)
          ⟨j.val, Nat.lt_trans j.isLt htN1⟩) =
        fun j : Fin t ↦ u ⟨j.val, Nat.lt_trans j.isLt htN⟩ := by
      ext j
      rw [show (⟨j.val, Nat.lt_trans j.isLt htN1⟩ : Fin (N + 1)) =
        (⟨j.val, Nat.lt_trans j.isLt htN⟩ : Fin N).castSucc from rfl, Fin.snoc_castSucc]
    rw [h1, h2]

private lemma acWidth_snoc_succ {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (u : Fin N → Fin A) (a : Fin A) :
    acWidth prob (Fin.snoc u a) (N + 1) = prob N u a * acWidth prob u N := by
  rw [acWidth_succ prob (Fin.snoc u a) (Nat.lt_succ_self N),
    acWidth_snoc_of_le prob u a le_rfl]
  congr 2
  · ext j
    rw [show (⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self N)⟩ : Fin (N + 1)) =
        j.castSucc from rfl,
      Fin.snoc_castSucc]
  · rw [show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl, Fin.snoc_last]

private lemma acBase_snoc_succ {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (u : Fin N → Fin A) (a : Fin A) :
    acBase prob (Fin.snoc u a) (N + 1) =
      acBase prob u N +
        acWidth prob u N * ∑ a' ∈ Finset.univ.filter (· < a), prob N u a' := by
  rw [acBase_succ prob (Fin.snoc u a) (Nat.lt_succ_self N),
    acBase_snoc_of_le prob u a le_rfl, acWidth_snoc_of_le prob u a le_rfl]
  have h1 : (Fin.snoc u a : Fin (N + 1) → Fin A) ⟨N, Nat.lt_succ_self N⟩ = a := by
    rw [show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl, Fin.snoc_last]
  have h2 : (fun j : Fin N ↦ (Fin.snoc u a : Fin (N + 1) → Fin A)
        ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self N)⟩) =
      u := by
    ext j
    rw [show (⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self N)⟩ : Fin (N + 1)) =
        j.castSucc from rfl,
      Fin.snoc_castSucc]
  rw [h1, h2]

private noncomputable abbrev subIco {A : ℕ} (b w : ℝ) (p : Fin A → ℝ) (a : Fin A) : Set ℝ :=
  Set.Ico (b + w * ∑ a' ∈ Finset.univ.filter (· < a), p a')
    (b + w * ∑ a' ∈ Finset.univ.filter (· < a), p a' + p a * w)

private lemma acInterval_snoc_eq_subIco {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (u : Fin N → Fin A) (a : Fin A) :
    acInterval prob (Fin.snoc u a) =
      subIco (acBase prob u N) (acWidth prob u N) (prob N u) a := by
  rw [acInterval_def, acBase_snoc_succ, acWidth_snoc_succ, subIco]

private lemma sum_filter_le_eq {A : ℕ} (p : Fin A → ℝ) (a : Fin A) :
    ∑ a' ∈ Finset.univ.filter (· ≤ a), p a' =
      p a + ∑ a' ∈ Finset.univ.filter (· < a), p a' := by
  have hpart : (Finset.univ.filter fun a' : Fin A ↦ a' ≤ a) =
      insert a (Finset.univ.filter fun a' : Fin A ↦ a' < a) := by
    ext a'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  have hnot : a ∉ Finset.univ.filter fun a' : Fin A ↦ a' < a := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  rw [hpart, Finset.sum_insert hnot]

private lemma subIco_subset {A : ℕ} {b w : ℝ} (hw : 0 ≤ w) {p : Fin A → ℝ}
    (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : Fin A, p a = 1) (a : Fin A) :
    subIco b w p a ⊆ Set.Ico b (b + w) := by
  rw [subIco]
  refine Set.Ico_subset_Ico ?_ ?_
  · have h0 : 0 ≤ ∑ a' ∈ Finset.univ.filter (· < a), p a' :=
      Finset.sum_nonneg fun a' _ ↦ hp_nonneg a'
    nlinarith
  · have h1 : (∑ a' ∈ Finset.univ.filter (· < a), p a') + p a ≤ 1 := by
      rw [← hp_sum, add_comm, ← sum_filter_le_eq]
      exact Finset.sum_le_univ_sum_of_nonneg hp_nonneg
    nlinarith

private lemma subIco_pairwiseDisjoint {A : ℕ} {b w : ℝ} (hw : 0 ≤ w) {p : Fin A → ℝ}
    (hp_nonneg : ∀ a, 0 ≤ p a) :
    Pairwise (Function.onFun Disjoint (subIco b w p)) := by
  intro a₁ a₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub : (Finset.univ.filter fun a' : Fin A ↦ a' ≤ a₁) ⊆
        Finset.univ.filter fun a' : Fin A ↦ a' < a₂ := by
      intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
      exact lt_of_le_of_lt ha' hlt
    have hsum_le : (∑ a' ∈ Finset.univ.filter (· < a₁), p a') + p a₁ ≤
        ∑ a' ∈ Finset.univ.filter (· < a₂), p a' := by
      rw [add_comm, ← sum_filter_le_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a' _ _ ↦ hp_nonneg a'
    exact Set.Ico_disjoint_Ico.mpr (min_le_of_left_le (le_trans (by nlinarith) (le_max_right _ _)))
  · have hsub : (Finset.univ.filter fun a' : Fin A ↦ a' ≤ a₂) ⊆
        Finset.univ.filter fun a' : Fin A ↦ a' < a₁ := by
      intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
      exact lt_of_le_of_lt ha' hlt
    have hsum_le : (∑ a' ∈ Finset.univ.filter (· < a₂), p a') + p a₂ ≤
        ∑ a' ∈ Finset.univ.filter (· < a₁), p a' := by
      rw [add_comm, ← sum_filter_le_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a' _ _ ↦ hp_nonneg a'
    exact (Set.Ico_disjoint_Ico.mpr
      (min_le_of_left_le (le_trans (by nlinarith) (le_max_right _ _)))).symm

private lemma iUnion_subIco {A : ℕ} {b w : ℝ} (hw : 0 ≤ w) {p : Fin A → ℝ}
    (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : Fin A, p a = 1) :
    ⋃ a : Fin A, subIco b w p a = Set.Ico b (b + w) := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun a ↦ subIco_subset hw hp_nonneg hp_sum a) ?_
  intro y hy
  rw [Set.mem_Ico] at hy
  rcases hy with ⟨hby, hybw⟩
  have hA : 0 < A := by
    by_contra hA0
    have hA_eq : A = 0 := Nat.eq_zero_of_not_pos hA0
    subst hA_eq
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hp_sum
    norm_num at hp_sum
  let S : Finset (Fin A) :=
    Finset.univ.filter fun a : Fin A ↦ y < b + w * ∑ a' ∈ Finset.univ.filter (· ≤ a), p a'
  let aLast : Fin A := ⟨A - 1, Nat.sub_lt hA Nat.one_pos⟩
  have haLast_mem : aLast ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ aLast, ?_⟩
    have huniv : Finset.univ.filter (· ≤ aLast) = (Finset.univ : Finset (Fin A)) := by
      ext a'
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.le_sub_one_of_lt a'.isLt⟩⟩
    rw [huniv, hp_sum, mul_one]
    exact hybw
  have hS : S.Nonempty := ⟨aLast, haLast_mem⟩
  let a₀ : Fin A := S.min' hS
  have ha₀_mem : a₀ ∈ S := S.min'_mem hS
  have hy_lt : y < b + w * ∑ a' ∈ Finset.univ.filter (· ≤ a₀), p a' :=
    (Finset.mem_filter.mp ha₀_mem).2
  have hle_y : b + w * ∑ a' ∈ Finset.univ.filter (· < a₀), p a' ≤ y := by
    by_cases ha₀_zero : a₀.val = 0
    · have hempty : Finset.univ.filter (· < a₀) = (∅ : Finset (Fin A)) :=
        Finset.filter_eq_empty_iff.mpr fun a' _ ↦
          not_lt_of_ge (show a₀.val ≤ a'.val by omega)
      rw [hempty, Finset.sum_empty, mul_zero, add_zero]
      exact hby
    · have ha₀_pos : 0 < a₀.val := Nat.pos_of_ne_zero ha₀_zero
      let aPrev : Fin A :=
          ⟨a₀.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt ha₀_pos Nat.one_pos) a₀.isLt.le⟩
      have haPrev_lt : aPrev < a₀ := by
        change a₀.val - 1 < a₀.val
        omega
      have haPrev_notMem : aPrev ∉ S := fun haPrev ↦
        not_le_of_gt haPrev_lt (S.min'_le aPrev haPrev)
      rw [Finset.mem_filter, not_and, not_lt] at haPrev_notMem
      have hle_prev := haPrev_notMem (Finset.mem_univ aPrev)
      have hfilt_eq : Finset.univ.filter (· < a₀) = Finset.univ.filter (· ≤ aPrev) := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
        exact Nat.lt_iff_le_pred ha₀_pos
      rw [hfilt_eq]
      exact hle_prev
  refine Set.mem_iUnion.mpr ⟨a₀, ?_⟩
  rw [Set.mem_Ico]
  refine ⟨hle_y, ?_⟩
  have hright : b + w * ∑ a' ∈ Finset.univ.filter (· < a₀), p a' + p a₀ * w =
      b + w * ∑ a' ∈ Finset.univ.filter (· ≤ a₀), p a' := by
    rw [sum_filter_le_eq]
    ring
  rw [hright]
  exact hy_lt

private lemma acInterval_subset_snoc {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (hnonneg : ∀ t < N + 1, ∀ u a, 0 ≤ prob t u a)
    (hsum : ∀ t < N + 1, ∀ u, ∑ a, prob t u a = 1)
    (u : Fin N → Fin A) (a : Fin A) :
    acInterval prob (Fin.snoc u a) ⊆ acInterval prob u := by
  rw [acInterval_snoc_eq_subIco, acInterval_def]
  exact subIco_subset (acWidth_nonneg prob (fun t ht ↦ hnonneg t (Nat.lt_succ_of_lt ht)) u N)
    (hnonneg N (Nat.lt_succ_self N) u) (hsum N (Nat.lt_succ_self N) u) a

private lemma eq_snoc_init_last {A N : ℕ} (x : Fin (N + 1) → Fin A) :
    Fin.snoc (fun i : Fin N ↦ x i.castSucc) (x (Fin.last N)) = x := by
  ext i
  cases i using Fin.lastCases with
  | cast j => exact congrArg Fin.val (Fin.snoc_castSucc _ _ j)
  | last => exact congrArg Fin.val (Fin.snoc_last _ _)

/-- For any sequential probability model on `Fin A` over `N` steps, the arithmetic coding
intervals `{acInterval prob x | x : Fin N → Fin A}` are pairwise disjoint. -/
theorem acInterval_pairwiseDisjoint {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (hnonneg : ∀ t < N, ∀ u a, 0 ≤ prob t u a)
    (hsum : ∀ t < N, ∀ u, ∑ a, prob t u a = 1) :
    Pairwise (Function.onFun Disjoint (acInterval (N := N) prob)) := by
  induction N with
  | zero =>
    intro x₁ x₂ hne
    exact absurd (Subsingleton.elim x₁ x₂) hne
  | succ N ih =>
    have ih' := ih (fun t ht ↦ hnonneg t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hsum t (Nat.lt_succ_of_lt ht))
    intro (x₁ : Fin (N + 1) → Fin A) (x₂ : Fin (N + 1) → Fin A) hne
    let u₁ : Fin N → Fin A := fun i ↦ x₁ i.castSucc
    let u₂ : Fin N → Fin A := fun i ↦ x₂ i.castSucc
    let a₁ : Fin A := x₁ (Fin.last N)
    let a₂ : Fin A := x₂ (Fin.last N)
    have hx₁ : x₁ = Fin.snoc u₁ a₁ := (eq_snoc_init_last x₁).symm
    have hx₂ : x₂ = Fin.snoc u₂ a₂ := (eq_snoc_init_last x₂).symm
    rw [hx₁, hx₂]
    by_cases hu : u₁ = u₂
    · have ha : a₁ ≠ a₂ := fun h ↦ hne (by rw [hx₁, hx₂, hu, h])
      change Disjoint (acInterval prob (Fin.snoc u₁ a₁)) (acInterval prob (Fin.snoc u₂ a₂))
      rw [hu, acInterval_snoc_eq_subIco, acInterval_snoc_eq_subIco]
      exact subIco_pairwiseDisjoint
        (acWidth_nonneg prob (fun t ht ↦ hnonneg t (Nat.lt_succ_of_lt ht)) u₂ N)
        (hnonneg N (Nat.lt_succ_self N) u₂) ha
    · exact Disjoint.mono (acInterval_subset_snoc prob hnonneg hsum u₁ a₁)
        (acInterval_subset_snoc prob hnonneg hsum u₂ a₂) (ih' hu)

/-- For any sequential probability model on `Fin A` over `N` steps, the union of
`acInterval prob x` over all `x : Fin N → Fin A` equals `Set.Ico 0 1`. -/
theorem iUnion_acInterval {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (hnonneg : ∀ t < N, ∀ u a, 0 ≤ prob t u a)
    (hsum : ∀ t < N, ∀ u, ∑ a, prob t u a = 1) :
    ⋃ x : Fin N → Fin A, acInterval prob x = Set.Ico 0 1 := by
  induction N with
  | zero =>
    have hunique : (⋃ x : Fin 0 → Fin A, acInterval prob x) =
        acInterval prob (fun i ↦ Fin.elim0 i) := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun x ↦ ?_) (Set.subset_iUnion _ _)
      have hx : x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
      rw [hx]
    rw [hunique, acInterval_def, acBase_zero, acWidth_zero, zero_add]
  | succ N ih =>
    have ih' := ih (fun t ht ↦ hnonneg t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hsum t (Nat.lt_succ_of_lt ht))
    have hstep : (⋃ x : Fin (N + 1) → Fin A, acInterval prob x) =
        ⋃ u : Fin N → Fin A, ⋃ a : Fin A, acInterval prob (Fin.snoc u a) := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun x ↦ ?_)
        (Set.iUnion_subset fun u ↦ Set.iUnion_subset fun a ↦ Set.subset_iUnion _ _)
      rw [← eq_snoc_init_last x]
      exact Set.subset_iUnion_of_subset (fun i : Fin N ↦ x i.castSucc)
        (Set.subset_iUnion (fun a ↦ acInterval prob (Fin.snoc (fun i : Fin N ↦ x i.castSucc) a))
          (x (Fin.last N)))
    rw [hstep]
    have hinner : ∀ u : Fin N → Fin A,
        (⋃ a : Fin A, acInterval prob (Fin.snoc u a)) = acInterval prob u := fun u ↦ by
      simp_rw [acInterval_snoc_eq_subIco]
      rw [acInterval_def]
      exact iUnion_subIco
        (acWidth_nonneg prob (fun t ht ↦ hnonneg t (Nat.lt_succ_of_lt ht)) u N)
        (hnonneg N (Nat.lt_succ_self N) u) (hsum N (Nat.lt_succ_self N) u)
    simp_rw [hinner]
    exact ih'

/-- Every arithmetic coding interval `acInterval prob x` is contained in `Set.Ico 0 1`. -/
lemma acInterval_subset_Ico {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (hnonneg : ∀ t < N, ∀ u a, 0 ≤ prob t u a)
    (hsum : ∀ t < N, ∀ u, ∑ a, prob t u a = 1)
    (x : Fin N → Fin A) :
    acInterval prob x ⊆ Set.Ico 0 1 := by
  rw [← iUnion_acInterval prob hnonneg hsum]
  exact Set.subset_iUnion _ x

/-- Every point `y ∈ Set.Ico (0 : ℝ) 1` lies in `acInterval prob x` for a unique sequence
`x : Fin N → Fin A`. -/
theorem existsUnique_mem_acInterval {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (hnonneg : ∀ t < N, ∀ u a, 0 ≤ prob t u a)
    (hsum : ∀ t < N, ∀ u, ∑ a, prob t u a = 1)
    {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∃! x : Fin N → Fin A, y ∈ acInterval prob x := by
  have hy_union : y ∈ ⋃ x : Fin N → Fin A, acInterval prob x := by
    rw [iUnion_acInterval prob hnonneg hsum]
    exact hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy_union
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (acInterval_pairwiseDisjoint prob hnonneg hsum hne) hx' hx

/-- Variable-length arithmetic encoding bound: for any sequential probability model `prob` and word
`x : Fin N → Fin A` with `0 < acWidth prob x N`, there exists a binary codeword of length
`⌈-log₂ (acWidth prob x N)⌉₊` whose dyadic value lies in `acInterval prob x`. -/
theorem exists_dyadicVal_mem_acInterval {A N : ℕ}
    (prob : (t : ℕ) → (Fin t → Fin A) → Fin A → ℝ)
    (hnonneg : ∀ t < N, ∀ u a, 0 ≤ prob t u a)
    (hsum : ∀ t < N, ∀ u, ∑ a, prob t u a = 1)
    (x : Fin N → Fin A) (hw : 0 < acWidth prob x N) :
    ∃ v : Fin ⌈-Real.logb 2 (acWidth prob x N)⌉₊ → Fin 2,
      dyadicVal v ∈ acInterval prob x := by
  have hb : 0 ≤ acBase prob x N := acBase_nonneg prob hnonneg x N
  have hsub := acInterval_subset_Ico prob hnonneg hsum x
  have hbw : acBase prob x N + acWidth prob x N ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let y : ℝ := max (acBase prob x N) ((1 + (acBase prob x N + acWidth prob x N)) / 2)
    have hy_mem : y ∈ acInterval prob x := by
      rw [mem_acInterval]
      refine ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
    have hy_lt1 : y < 1 := (hsub hy_mem).2
    have hy_ge : (1 + (acBase prob x N + acWidth prob x N)) / 2 ≤ y := le_max_right _ _
    linarith
  rw [acInterval_def]
  exact exists_dyadicVal_mem_Ico_natCeil_neg_logb hb hw hbw

end ArithmeticCoding

end InformationTheory
