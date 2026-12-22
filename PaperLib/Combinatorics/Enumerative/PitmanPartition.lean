module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.FinpartitionBlockEquiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative-Parameter Pitman Partition Weights and Laws

Algebraic and probabilistic properties of the real-parametrized negative-parameter Pitman partition
weight on finite set partitions `Finpartition s`:

1. **Pitman partition weights**: for `t : ℝ` and `P : Finpartition s`,
   `Finpartition.pitmanWeight t P` evaluates $t^{|s| - |P|} \prod_{j=1}^{|P|-1} (1 - j t)$,
   matching the exchangeable uniform $m$-coloring occupancy distribution at $t = 1/m$.
2. **Nonnegativity, normalization, marginals, and expected block count**:
   - `Finpartition.pitmanWeight_nonneg`: nonnegativity whenever `1 ≤ m`, `s.card ≤ m`, and
     `0 ≤ t ≤ 1 / m`.
   - `Finpartition.sum_pitmanWeight_eq_sum_stirlingSecond`: stratification by `Nat.stirlingSecond`
     via `PaperLib.Combinatorics.Enumerative.FinpartitionBlockEquiv`.
   - `Finpartition.sum_pitmanWeight_eq_one`: unit normalization $\sum_P w_t(P) = 1$ for
     nonempty `s`.
   - `Finpartition.sum_pitmanWeight_filter_mem_parts`: exact block-inclusion marginal
     $t^{|D|-1} (1 - t)^{|s| - |D|}$ for nonempty `D ⊆ s`.
   - `Finpartition.sum_card_parts_mul_pitmanWeight_eq_sum_powerset`,
     `Finpartition.sum_card_parts_mul_pitmanWeight`: powerset double-counting and expected block
     count $(1 - (1 - t)^{|s|}) / t$ for `t ≠ 0`.
3. **Concrete evaluations and threshold sharpness**:
   - `Finpartition.card_filter_card_parts_fin_three_two`: $3$ two-block partitions on `Fin 3`.
   - `Finpartition.pitmanWeight_bot_neg`, `Finpartition.pitmanWeight_bot_fin_two_neg`: discrete
     singleton partition negativity past the reciprocal threshold.

## Main declarations

- `Finpartition.pitmanWeight`, `Finpartition.pitmanWeight_def`, `Finpartition.pitmanWeight_empty`,
  `Finpartition.pitmanWeight_indiscrete`, `Finpartition.pitmanWeight_bot`
- `Finpartition.pitmanWeight_nonneg`, `Finpartition.sum_pitmanWeight_eq_sum_stirlingSecond`,
  `Finpartition.sum_pitmanWeight_eq_one`, `Finpartition.sum_pitmanWeight_filter_mem_parts`,
  `Finpartition.sum_card_parts_mul_pitmanWeight_eq_sum_powerset`,
  `Finpartition.sum_card_parts_mul_pitmanWeight`
- `Finpartition.card_filter_card_parts_fin_three_two`, `Finpartition.pitmanWeight_bot_neg`,
  `Finpartition.pitmanWeight_bot_fin_two_neg`

## References

* Yongjiang Wu, Lihua Feng, *Random partition for Tokushige's $r$-wise intersecting conjecture*,
  arXiv:2606.31075 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Finpartition

section PitmanPartitionLaw

variable {α : Type*} [DecidableEq α]

/-- Negative-parameter Pitman partition weight
$w_t(P) = t^{|s| - |P|} \prod_{j=1}^{|P|-1} (1 - j t)$ of a finite set partition
`P : Finpartition s` at real parameter `t`. -/
def pitmanWeight (t : ℝ) {s : Finset α} (P : Finpartition s) : ℝ :=
  t ^ (s.card - #P.parts) * ∏ j ∈ Finset.Ico 1 #P.parts, (1 - (j : ℝ) * t)

/-- Unfolding identity for `Finpartition.pitmanWeight`. -/
theorem pitmanWeight_def (t : ℝ) {s : Finset α} (P : Finpartition s) :
    pitmanWeight t P =
      t ^ (s.card - #P.parts) * ∏ j ∈ Finset.Ico 1 #P.parts, (1 - (j : ℝ) * t) := by
  rfl

/-- On the empty partition `Finpartition.empty (Finset α)`, the Pitman weight equals `1`. -/
@[simp, grind =]
theorem pitmanWeight_empty (t : ℝ) :
    pitmanWeight t (Finpartition.empty (Finset α)) = 1 := by
  simp [pitmanWeight_def]

/-- On the single-block indiscrete partition `Finpartition.indiscrete hs`, the Pitman weight equals
$t^{|s| - 1}$. -/
@[simp, grind =]
theorem pitmanWeight_indiscrete (t : ℝ) {s : Finset α} (hs : s ≠ ⊥) :
    pitmanWeight t (Finpartition.indiscrete hs) = t ^ (s.card - 1) := by
  simp [pitmanWeight_def]

/-- On the discrete singleton partition `⊥ : Finpartition s`, the Pitman weight evaluates to the
rising-index product $\prod_{j=1}^{|s|-1} (1 - j t)$. -/
@[simp, grind =]
theorem pitmanWeight_bot (t : ℝ) (s : Finset α) :
    pitmanWeight t (⊥ : Finpartition s) = ∏ j ∈ Finset.Ico 1 s.card, (1 - (j : ℝ) * t) := by
  simp [pitmanWeight_def]

/-- Nonnegativity of the Pitman partition weight `pitmanWeight t P` whenever `1 ≤ m`,
`s.card ≤ m`, and `0 ≤ t ≤ 1 / m`. -/
theorem pitmanWeight_nonneg {s : Finset α} {m : ℕ} {t : ℝ} (hm : 1 ≤ m) (hs : s.card ≤ m)
    (ht0 : 0 ≤ t) (htm : t ≤ 1 / (m : ℝ)) (P : Finpartition s) :
    0 ≤ pitmanWeight t P := by
  rw [pitmanWeight_def]
  refine mul_nonneg (pow_nonneg ht0 _) (Finset.prod_nonneg fun j hj ↦ ?_)
  have hj_lt : j < #P.parts := (Finset.mem_Ico.1 hj).2
  have hj_le : j ≤ m := (Nat.le_of_lt hj_lt).trans (P.card_parts_le_card.trans hs)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hjt : (j : ℝ) * t ≤ (m : ℝ) * (1 / (m : ℝ)) :=
    mul_le_mul (by exact_mod_cast hj_le) htm ht0 hm_pos.le
  rw [mul_one_div_cancel hm_pos.ne'] at hjt
  linarith

private lemma prod_Ico_one_succ (ℓ : ℕ) (t : ℝ) :
    (∏ j ∈ Finset.Ico 1 (ℓ + 1), (1 - (j : ℝ) * t)) =
      (1 - (ℓ : ℝ) * t) * ∏ j ∈ Finset.Ico 1 ℓ, (1 - (j : ℝ) * t) := by
  cases ℓ with
  | zero => simp
  | succ r =>
    rw [Nat.Ico_succ_right_eq_insert_Ico (Nat.succ_pos r),
      Finset.prod_insert Finset.right_notMem_Ico]

private lemma pitmanWeight_extendBlockEquiv {s D : Finset α} (hDs : D ⊆ s) (hD : D.Nonempty)
    (t : ℝ) (Q : Finpartition (s \ D)) :
    pitmanWeight t (extendBlockEquiv hDs hD Q).val =
      t ^ (D.card - 1) * ((1 - (#Q.parts : ℝ) * t) * pitmanWeight t Q) := by
  rw [pitmanWeight_def t (extendBlockEquiv hDs hD Q).val, pitmanWeight_def t Q,
    card_parts_extendBlockEquiv, prod_Ico_one_succ]
  have hD_pos : 1 ≤ D.card := Finset.card_pos.2 hD
  have hQ_le : #Q.parts ≤ (s \ D).card := Q.card_parts_le_card
  have hs_card : (s \ D).card = s.card - D.card := Finset.card_sdiff_of_subset hDs
  have hexp : s.card - (#Q.parts + 1) = (D.card - 1) + ((s \ D).card - #Q.parts) := by
    have hDs_card : D.card ≤ s.card := Finset.card_le_card hDs
    omega
  rw [hexp, pow_add]
  ring

private lemma pitmanWeight_extendSingleton {s : Finset α} {x : α} (hx : x ∉ s) (t : ℝ)
    (Q : Finpartition s) :
    pitmanWeight t (extendSingleton hx Q) = (1 - (#Q.parts : ℝ) * t) * pitmanWeight t Q := by
  rw [pitmanWeight_def t (extendSingleton hx Q), pitmanWeight_def t Q, card_parts_extendSingleton,
    Finset.card_insert_of_notMem hx, Nat.succ_sub_succ_eq_sub, prod_Ico_one_succ]
  ring

private lemma pitmanWeight_insertIntoBlock {s : Finset α} {x : α} (hx : x ∉ s) (t : ℝ)
    (Q : Finpartition s) (C : Finset α) (hC : C ∈ Q.parts) :
    pitmanWeight t (insertIntoBlock hx Q C hC) = t * pitmanWeight t Q := by
  rw [pitmanWeight_def t (insertIntoBlock hx Q C hC), pitmanWeight_def t Q,
    card_parts_insertIntoBlock hx Q C hC, Finset.card_insert_of_notMem hx]
  have hle : #Q.parts ≤ s.card := Q.card_parts_le_card
  have hexp : s.card + 1 - #Q.parts = (s.card - #Q.parts) + 1 := by omega
  rw [hexp, pow_succ]
  ring

private lemma sum_apply_card_parts_mul_pitmanWeight_insert {s : Finset α} {x : α} (hx : x ∉ s)
    (t : ℝ) (f : ℕ → ℝ) :
    (∑ P : Finpartition (insert x s), f #P.parts * pitmanWeight t P) =
      ∑ Q : Finpartition s,
        (f (#Q.parts + 1) * (1 - (#Q.parts : ℝ) * t) + (#Q.parts : ℝ) * t * f #Q.parts) *
          pitmanWeight t Q := by
  rw [sum_peelEquiv hx]
  have hleft :
      (∑ Q : Finpartition s,
          f #(extendSingleton hx Q).parts * pitmanWeight t (extendSingleton hx Q)) =
        ∑ Q : Finpartition s,
          (f (#Q.parts + 1) * (1 - (#Q.parts : ℝ) * t)) * pitmanWeight t Q := by
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [card_parts_extendSingleton, pitmanWeight_extendSingleton]
    ring
  have hright :
      (∑ Q : Finpartition s, ∑ C : Q.parts,
          f #(insertIntoBlock hx Q C.val C.property).parts *
            pitmanWeight t (insertIntoBlock hx Q C.val C.property)) =
        ∑ Q : Finpartition s, ((#Q.parts : ℝ) * t * f #Q.parts) * pitmanWeight t Q := by
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have hinner :
        (∑ C : Q.parts,
            f #(insertIntoBlock hx Q C.val C.property).parts *
              pitmanWeight t (insertIntoBlock hx Q C.val C.property)) =
          ∑ _C : Q.parts, (f #Q.parts * (t * pitmanWeight t Q)) := by
      refine Finset.sum_congr rfl fun ⟨C, hC⟩ _ ↦ ?_
      rw [card_parts_insertIntoBlock hx Q C hC, pitmanWeight_insertIntoBlock hx t Q C hC]
    rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  rw [hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  ring

private lemma eq_indiscrete_singleton (a : α) (P : Finpartition ({a} : Finset α)) :
    P = Finpartition.indiscrete (Finset.singleton_nonempty a).ne_empty := by
  ext B
  rw [indiscrete_parts, Finset.mem_singleton]
  refine ⟨fun hBP ↦ ?_, fun hEq ↦ ?_⟩
  · exact (Finset.subset_singleton_iff.1 (P.le hBP)).resolve_left (P.ne_empty hBP)
  · subst hEq
    obtain ⟨C, hCP⟩ := P.parts_nonempty (Finset.singleton_nonempty a).ne_empty
    have hCa : C = {a} := (Finset.subset_singleton_iff.1 (P.le hCP)).resolve_left (P.ne_empty hCP)
    exact hCa ▸ hCP

private lemma sum_finpartition_singleton {β : Type*} [AddCommMonoid β] (a : α)
    (f : Finpartition ({a} : Finset α) → β) :
    (∑ P : Finpartition ({a} : Finset α), f P) =
      f (Finpartition.indiscrete (Finset.singleton_nonempty a).ne_empty) := by
  have huniv : (Finset.univ : Finset (Finpartition ({a} : Finset α))) =
      {Finpartition.indiscrete (Finset.singleton_nonempty a).ne_empty} := by
    ext P
    simp [eq_indiscrete_singleton a P]
  rw [huniv, Finset.sum_singleton]

private lemma card_filter_card_parts_eq_stirlingSecond (s : Finset α) (k : ℕ) :
    #(Finset.univ.filter fun P : Finpartition s ↦ #P.parts = k) = (#s).stirlingSecond k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
    cases k with
    | zero =>
      have hf : (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ #P.parts = 0) =
          Finset.univ := by
        ext P
        simp [parts_eq_empty_iff.2 (rfl : (∅ : Finset α) = ⊥)]
      rw [hf, Finset.card_univ, Fintype.card_unique, Finset.card_empty, Nat.stirlingSecond_zero]
    | succ k =>
      have hf : (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ #P.parts = k + 1) =
          ∅ := by
        ext P
        simp [parts_eq_empty_iff.2 (rfl : (∅ : Finset α) = ⊥)]
      rw [hf, Finset.card_empty, Finset.card_empty, Nat.stirlingSecond_zero_succ]
  | insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx]
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun P _ ↦ (P.parts_nonempty (Finset.insert_nonempty x s).ne_empty).ne_empty ∘
        Finset.card_eq_zero.1
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ, Finset.card_filter,
        sum_peelEquiv hx (fun P ↦ if #P.parts = k + 1 then (1 : ℕ) else 0)]
      have hleft :
          (∑ Q : Finpartition s, if #(extendSingleton hx Q).parts = k + 1 then (1 : ℕ) else 0) =
            (#s).stirlingSecond k := by
        simp only [card_parts_extendSingleton, Nat.add_right_cancel_iff]
        rw [← Finset.card_filter, ih k]
      have hright :
          (∑ Q : Finpartition s, ∑ C : Q.parts,
              if #(insertIntoBlock hx Q C.val C.property).parts = k + 1 then (1 : ℕ) else 0) =
            (k + 1) * (#s).stirlingSecond (k + 1) := by
        have hcongr :
            (∑ Q : Finpartition s, ∑ C : Q.parts,
                if #(insertIntoBlock hx Q C.val C.property).parts = k + 1 then (1 : ℕ) else 0) =
              ∑ Q : Finpartition s, if #Q.parts = k + 1 then k + 1 else 0 := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          have hinner :
              (∑ C : Q.parts,
                  if #(insertIntoBlock hx Q C.val C.property).parts = k + 1 then (1 : ℕ) else 0) =
                ∑ _C : Q.parts, if #Q.parts = k + 1 then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl fun ⟨C, hC⟩ _ ↦ by rw [card_parts_insertIntoBlock hx Q C hC]
          rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
          split_ifs with hQ <;> simp [hQ]
        rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ih (k + 1), mul_comm]
      rw [hleft, hright, add_comm]

/-- Stratification of the total Pitman partition weight over a nonempty finite set `s` by block
count `ℓ ∈ [1, |s|]` in terms of Stirling numbers of the second kind. -/
theorem sum_pitmanWeight_eq_sum_stirlingSecond {s : Finset α} (hs : s.Nonempty) (t : ℝ) :
    ∑ P : Finpartition s, pitmanWeight t P =
      ∑ ℓ ∈ Finset.Icc 1 s.card,
        (s.card.stirlingSecond ℓ : ℝ) *
          (t ^ (s.card - ℓ) * ∏ j ∈ Finset.Ico 1 ℓ, (1 - (j : ℝ) * t)) := by
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)),
      #P.parts ∈ Finset.Icc 1 s.card := fun P _ ↦
    Finset.mem_Icc.2 ⟨Finset.card_pos.2 (P.parts_nonempty hs.ne_empty), P.card_parts_le_card⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hconst :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = ℓ), pitmanWeight t P) =
        ∑ _P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = ℓ),
          (t ^ (s.card - ℓ) * ∏ j ∈ Finset.Ico 1 ℓ, (1 - (j : ℝ) * t)) := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [pitmanWeight_def, (Finset.mem_filter.1 hP).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_card_parts_eq_stirlingSecond]

/-- Exact unit normalization $\sum_P w_t(P) = 1$ of the Pitman partition weights over any nonempty
finite set `s` and any real parameter `t`. -/
theorem sum_pitmanWeight_eq_one {s : Finset α} (hs : s.Nonempty) (t : ℝ) :
    ∑ P : Finpartition s, pitmanWeight t P = 1 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [sum_finpartition_singleton]
    simp
  | cons x s' hx _ ih =>
    rw [Finset.cons_eq_insert]
    have hstep := sum_apply_card_parts_mul_pitmanWeight_insert hx t (fun _ ↦ (1 : ℝ))
    simp only [one_mul, mul_one] at hstep
    rw [hstep]
    have hcongr :
        (∑ Q : Finpartition s',
            (1 - (#Q.parts : ℝ) * t + (#Q.parts : ℝ) * t) * pitmanWeight t Q) =
          ∑ Q : Finpartition s', pitmanWeight t Q :=
      Finset.sum_congr rfl fun Q _ ↦ by ring
    rw [hcongr, ih]

private lemma sum_one_sub_card_parts_mul_pitmanWeight (s : Finset α) (t : ℝ) :
    (∑ Q : Finpartition s, (1 - (#Q.parts : ℝ) * t) * pitmanWeight t Q) = (1 - t) ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
    rw [Fintype.sum_unique, Finset.card_empty, pow_zero]
    simp [pitmanWeight_def, parts_eq_empty_iff.2 (rfl : (∅ : Finset α) = ⊥)]
  | insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx,
      sum_apply_card_parts_mul_pitmanWeight_insert hx t (fun m ↦ 1 - (m : ℝ) * t)]
    have hfactor :
        (∑ Q : Finpartition s,
            ((1 - ((#Q.parts + 1 : ℕ) : ℝ) * t) * (1 - (#Q.parts : ℝ) * t) +
                (#Q.parts : ℝ) * t * (1 - (#Q.parts : ℝ) * t)) *
              pitmanWeight t Q) =
          (1 - t) * ∑ Q : Finpartition s, (1 - (#Q.parts : ℝ) * t) * pitmanWeight t Q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      push_cast
      ring
    rw [hfactor, ih, pow_succ']

/-- Exact block-inclusion marginal of the Pitman partition law: for every nonempty subset `D ⊆ s`
and every `t : ℝ`, the Pitman weights of partitions containing `D` as a block sum to
$t^{|D| - 1} (1 - t)^{|s| - |D|}$. -/
theorem sum_pitmanWeight_filter_mem_parts {s D : Finset α} (hDs : D ⊆ s) (hD : D.Nonempty)
    (t : ℝ) :
    ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ D ∈ P.parts), pitmanWeight t P =
      t ^ (#D - 1) * (1 - t) ^ (#s - #D) := by
  have hbij :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ D ∈ P.parts), pitmanWeight t P) =
        ∑ Q : Finpartition (s \ D), pitmanWeight t (extendBlockEquiv hDs hD Q).val := by
    symm
    refine Finset.sum_bij (fun Q _ ↦ (extendBlockEquiv hDs hD Q).val)
      (fun Q _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (extendBlockEquiv hDs hD Q).property⟩)
      (fun Q₁ _ Q₂ _ h ↦ (extendBlockEquiv hDs hD).injective (Subtype.ext h))
      (fun P hP ↦ ⟨(extendBlockEquiv hDs hD).symm ⟨P, (Finset.mem_filter.1 hP).2⟩,
        Finset.mem_univ _,
        congrArg Subtype.val ((extendBlockEquiv hDs hD).apply_symm_apply _)⟩)
      (fun _ _ ↦ rfl)
  have hcongr :
      (∑ Q : Finpartition (s \ D), pitmanWeight t (extendBlockEquiv hDs hD Q).val) =
        t ^ (#D - 1) * ∑ Q : Finpartition (s \ D), (1 - (#Q.parts : ℝ) * t) * pitmanWeight t Q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Q _ ↦ pitmanWeight_extendBlockEquiv hDs hD t Q
  rw [hbij, hcongr, sum_one_sub_card_parts_mul_pitmanWeight, Finset.card_sdiff_of_subset hDs]

/-- Double-counting expansion of the Pitman block-count moment across all nonempty subsets `D ⊆ s`,
valid for every finite set `s` and every `t : ℝ`. -/
theorem sum_card_parts_mul_pitmanWeight_eq_sum_powerset (s : Finset α) (t : ℝ) :
    (∑ P : Finpartition s, (#P.parts : ℝ) * pitmanWeight t P) =
      ∑ D ∈ s.powerset.filter Finset.Nonempty, t ^ (#D - 1) * (1 - t) ^ (#s - #D) := by
  have hparts : ∀ P : Finpartition s,
      (#P.parts : ℝ) =
        ∑ D ∈ s.powerset.filter Finset.Nonempty, if D ∈ P.parts then (1 : ℝ) else 0 := by
    intro P
    have hsub : P.parts ⊆ s.powerset.filter Finset.Nonempty := fun D hDP ↦
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (P.le hDP), P.nonempty_of_mem_parts hDP⟩
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  calc
    (∑ P : Finpartition s, (#P.parts : ℝ) * pitmanWeight t P)
        = ∑ P : Finpartition s,
            (∑ D ∈ s.powerset.filter Finset.Nonempty,
              if D ∈ P.parts then pitmanWeight t P else 0) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [hparts P, Finset.sum_mul]
          refine Finset.sum_congr rfl fun D _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ D ∈ s.powerset.filter Finset.Nonempty,
          ∑ P : Finpartition s, (if D ∈ P.parts then pitmanWeight t P else 0) :=
        Finset.sum_comm
    _ = ∑ D ∈ s.powerset.filter Finset.Nonempty, t ^ (#D - 1) * (1 - t) ^ (#s - #D) := by
          refine Finset.sum_congr rfl fun D hD ↦ ?_
          obtain ⟨hDs, hDne⟩ := Finset.mem_filter.1 hD
          rw [← Finset.sum_filter, sum_pitmanWeight_filter_mem_parts (Finset.mem_powerset.1 hDs)
            hDne t]

/-- Expected block count under the Pitman partition law: for every nonempty finite set `s` and
nonzero parameter `t ≠ 0`, $\sum_P |P|\, w_t(P) = (1 - (1 - t)^{|s|}) / t$. -/
theorem sum_card_parts_mul_pitmanWeight {s : Finset α} (hs : s.Nonempty) {t : ℝ} (ht : t ≠ 0) :
    ∑ P : Finpartition s, (#P.parts : ℝ) * pitmanWeight t P = (1 - (1 - t) ^ s.card) / t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [sum_finpartition_singleton, Finset.card_singleton, pow_one]
    simp only [indiscrete_parts, Finset.card_singleton, Nat.cast_one, one_mul,
      pitmanWeight_indiscrete, Nat.sub_self, pow_zero]
    exact eq_div_of_mul_eq ht (by ring)
  | cons x s' hx hs' ih =>
    rw [Finset.cons_eq_insert, Finset.card_insert_of_notMem hx,
      sum_apply_card_parts_mul_pitmanWeight_insert hx t (fun m ↦ (m : ℝ))]
    have hsplit :
        (∑ Q : Finpartition s',
            ((((#Q.parts + 1 : ℕ) : ℝ) * (1 - (#Q.parts : ℝ) * t) +
                (#Q.parts : ℝ) * t * (#Q.parts : ℝ)) * pitmanWeight t Q)) =
          (∑ Q : Finpartition s', pitmanWeight t Q) +
            (1 - t) * ∑ Q : Finpartition s', (#Q.parts : ℝ) * pitmanWeight t Q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      push_cast
      ring
    rw [hsplit, sum_pitmanWeight_eq_one hs' t, ih]
    refine eq_div_of_mul_eq ht ?_
    have hmul : (1 - t) * ((1 - (1 - t) ^ s'.card) / t) * t =
        (1 - t) * (1 - (1 - t) ^ s'.card) := by
      rw [mul_assoc, div_mul_cancel₀ _ ht]
    calc
      (1 + (1 - t) * ((1 - (1 - t) ^ s'.card) / t)) * t
          = t + (1 - t) * ((1 - (1 - t) ^ s'.card) / t) * t := by ring
      _ = t + (1 - t) * (1 - (1 - t) ^ s'.card) := by rw [hmul]
      _ = 1 - (1 - t) ^ (s'.card + 1) := by rw [pow_succ']; ring

end PitmanPartitionLaw

section Witnesses

/-- Concrete Stirling evaluation on `Fin 3`: `Finset.univ : Finset (Fin 3)` admits exactly `3` set
partitions into `2` nonempty blocks. -/
theorem card_filter_card_parts_fin_three_two :
    #(Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin 3)) ↦ #P.parts = 2) =
      3 := by
  rw [card_filter_card_parts_eq_stirlingSecond, Finset.card_univ, Fintype.card_fin]
  decide

/-- General discrete-partition negativity: when `2 ≤ s.card` and
`(s.card - 2) * t < 1 < (s.card - 1) * t`, the discrete singleton partition
`⊥ : Finpartition s` has strictly negative Pitman weight. -/
theorem pitmanWeight_bot_neg {α : Type*} [DecidableEq α] {s : Finset α} {t : ℝ}
    (hs : 2 ≤ s.card) (ht_low : 1 < ((s.card - 1 : ℕ) : ℝ) * t)
    (ht_high : ((s.card - 2 : ℕ) : ℝ) * t < 1) :
    pitmanWeight t (⊥ : Finpartition s) < 0 := by
  rw [pitmanWeight_bot]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, s.card = r + 2 := ⟨s.card - 2, by omega⟩
  rw [hr]
  have ht_pos : 0 < t := by
    have hr1_pos : (0 : ℝ) < ((s.card - 1 : ℕ) : ℝ) := by
      have : 1 ≤ s.card - 1 := by omega
      exact_mod_cast this
    nlinarith
  rw [show r + 2 = (r + 1) + 1 by omega, prod_Ico_one_succ (r + 1) t]
  have hlast_neg : 1 - ((r + 1 : ℕ) : ℝ) * t < 0 := by
    have heq : s.card - 1 = r + 1 := by omega
    rw [← heq]
    linarith
  have hrest_pos : 0 < ∏ j ∈ Finset.Ico 1 (r + 1), (1 - (j : ℝ) * t) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_le : j ≤ s.card - 2 := by
      have hj_lt : j < r + 1 := (Finset.mem_Ico.1 hj).2
      omega
    have hjt : (j : ℝ) * t ≤ ((s.card - 2 : ℕ) : ℝ) * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le) ht_pos.le
    linarith
  exact mul_neg_of_neg_of_pos hlast_neg hrest_pos

/-- Sharpness witness on `Fin 2`: for every `t > 1`, the discrete singleton partition
`⊥ : Finpartition (Finset.univ : Finset (Fin 2))` has strictly negative Pitman weight
`pitmanWeight t ⊥ = 1 - t < 0`, demonstrating that the reciprocal upper bound `t ≤ 1 / m` is
necessary for nonnegativity. -/
theorem pitmanWeight_bot_fin_two_neg {t : ℝ} (ht : 1 < t) :
    pitmanWeight t (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) < 0 := by
  refine pitmanWeight_bot_neg (by simp) ?_ ?_
  · simpa using ht
  · simp

end Witnesses

end Finpartition
