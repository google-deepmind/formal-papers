module

public import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.OddCycleBase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Odd-Cycle Base Range via Modular Difference-Pool Lifting

This module completes the odd base range `5 ≤ m < n < 3 * m` of the Alspach–Gavlas cycle
decomposition theorem by constructing explicit modular difference-pool lifts across all four
arithmetic regimes of the factorization `m = a * b` (`a = Nat.gcd m n ≥ 3`, `b = m / a ≥ 3`)
and invoking `PaperLib.SimpleGraph.odd_cycle_decomp_completeGraph_of_pool_lifts`.

## Main results

* `PaperLib.SimpleGraph.odd_cycle_decomp_base_range`: for every finite vertex type `V` of odd
  cardinality `n` and every odd integer `m` satisfying `5 ≤ m < n < 3 * m` and
  `m ∣ n * (n - 1) / 2`, the complete graph `completeGraph V` admits a `C_m`-decomposition.

## References

* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory
  Ser. B **81** (2001), no. 1, 77–99.
* A. Rosa, *On cyclic decompositions of the complete graph into `(4m + 2)`-gons*, Mat.-Fyz.
  Časopis Sloven. Akad. Vied **16** (1966), 349–353.
* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Shared Arithmetic and Base-Sequence Helpers -/

private lemma zmod_natCast_inj_of_lt {b x y : ℕ} (hx : x < b) (hy : y < b)
    (h : (x : ZMod b) = (y : ZMod b)) : x = y := by
  have : NeZero b := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval

private lemma sum_Ico_split {M : Type*} [AddCommMonoid M] {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → M) :
    (Finset.Ico a c).sum f = (Finset.Ico a b).sum f + (Finset.Ico b c).sum f := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

private lemma sum_Ico_alt_zmod {b : ℕ} (k n : ℕ) :
    (Finset.Ico k (k + 2 * n)).sum (fun i ↦ if Even i then (1 : ZMod b) else -1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : k + 2 * (n + 1) = (k + 2 * n) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih]
    by_cases hk : Even (k + 2 * n)
    · have h2 : ¬ Even (k + 2 * n + 1) := by obtain ⟨t, ht⟩ := hk; rw [Nat.even_iff]; omega
      simp only [hk, h2, ↓reduceIte]; ring
    · have h2 : Even (k + 2 * n + 1) := by rw [Nat.even_iff] at hk ⊢; omega
      simp only [hk, h2, ↓reduceIte]; ring

private lemma sum_toList_map {α : Type*} (s : Finset α) (f : α → ℤ) :
    (s.toList.map f).sum = s.sum f := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma oddBaseSign_eq (a : ℕ) (i : Fin a) :
    oddBaseSign a i = if i.val = a - 1 then 1 else if Even i.val then 1 else -1 := rfl

private lemma oddBaseSeqA_eq (a : ℕ) (i : Fin a) :
    oddBaseSeqA a i = if i.val = a - 1 then 2 * (a / 4) + 2
      else if i.val < 2 * (a / 4) + 1 then i.val + 1 else i.val + 2 := rfl

private lemma oddBaseSeqB_eq (a : ℕ) (i : Fin a) :
    oddBaseSeqB a i = if i.val = a - 1 then 2 * (a / 4) + 2 else if i.val = a - 2 then a + 1
      else if i.val < 2 * (a / 4) + 1 then i.val + 1 else i.val + 2 := rfl

private lemma oddBaseSeqC_eq (a : ℕ) (i : Fin a) :
    oddBaseSeqC a i = if i.val = a - 1 then 2 * (a / 4) else i.val + 1 := rfl

private lemma oddBaseSeqA_bounds {a : ℕ} (ha3 : 3 ≤ a) (hmod : a % 4 = 3) (i : Fin a) :
    1 ≤ oddBaseSeqA a i ∧ oddBaseSeqA a i ≤ a := by
  have hi := i.isLt; rw [oddBaseSeqA_eq]; split_ifs <;> omega

private lemma oddBaseSeqA_mono {a : ℕ} (ha3 : 3 ≤ a) (hmod : a % 4 = 3)
    (i j : ℕ) (hij : i < j) (hj : j < a - 1) :
    oddBaseSeqA a ⟨i, by omega⟩ < oddBaseSeqA a ⟨j, by omega⟩ := by
  rw [oddBaseSeqA_eq, oddBaseSeqA_eq]; dsimp only; split_ifs <;> omega

private lemma oddBaseSeqA_inj {a : ℕ} : Function.Injective (oddBaseSeqA a) := by
  intro i₁ i₂ heq; apply Fin.ext; have h1 := i₁.isLt; have h2 := i₂.isLt
  rw [oddBaseSeqA_eq, oddBaseSeqA_eq] at heq; split_ifs at heq <;> omega

private lemma oddBaseSeqB_bounds {a : ℕ} (ha5 : 5 ≤ a) (hmod : a % 4 = 1) (i : Fin a) :
    1 ≤ oddBaseSeqB a i ∧ oddBaseSeqB a i ≤ a + 1 ∧ oddBaseSeqB a i ≠ a := by
  have hi := i.isLt; rw [oddBaseSeqB_eq]; split_ifs <;> omega

private lemma oddBaseSeqB_mono {a : ℕ} (ha5 : 5 ≤ a) (hmod : a % 4 = 1)
    (i j : ℕ) (hij : i < j) (hj : j < a - 1) :
    oddBaseSeqB a ⟨i, by omega⟩ < oddBaseSeqB a ⟨j, by omega⟩ := by
  rw [oddBaseSeqB_eq, oddBaseSeqB_eq]; dsimp only; split_ifs <;> omega

private lemma oddBaseSeqB_inj {a : ℕ} (ha5 : 5 ≤ a) (hmod : a % 4 = 1) :
    Function.Injective (oddBaseSeqB a) := by
  intro i₁ i₂ heq; apply Fin.ext; have h1 := i₁.isLt; have h2 := i₂.isLt
  rw [oddBaseSeqB_eq, oddBaseSeqB_eq] at heq; split_ifs at heq <;> omega

private lemma oddBaseSeqC_bounds {a : ℕ} (ha5 : 5 ≤ a) (hmod : a % 4 = 1) (i : Fin a) :
    1 ≤ oddBaseSeqC a i ∧ oddBaseSeqC a i ≤ a - 1 := by
  have hi := i.isLt; rw [oddBaseSeqC_eq]; split_ifs <;> omega

private lemma oddBaseSeqC_mono {a : ℕ} (ha5 : 5 ≤ a) (hmod : a % 4 = 1)
    (i j : ℕ) (hij : i < j) (hj : j < a - 1) :
    oddBaseSeqC a ⟨i, by omega⟩ < oddBaseSeqC a ⟨j, by omega⟩ := by
  rw [oddBaseSeqC_eq, oddBaseSeqC_eq]; dsimp only; split_ifs <;> omega

/-! ### Case 1: `a ≡ 1 (mod 4)` and `s = a + 1` -/

private lemma odd_base_case1_cap {a b s p : ℕ} (hb_odd : Odd b) (ha5 : 5 ≤ a) (hb3 : 3 ≤ b)
    (hmod : a % 4 = 1) (hs_eq : s = a + 1) (hrel : 2 * a * p = b * (2 * s - a) + 1) :
    min p (b / 2) + 2 * (p - min p (b / 2)) ≤ b := by
  set β := b / 2
  have hb_eq : b = 2 * β + 1 := by obtain ⟨k, rfl⟩ := hb_odd; omega
  have hrel' : 2 * a * p = b * (a + 2) + 1 := by
    rw [hs_eq, show 2 * (a + 1) - a = a + 2 by omega] at hrel; exact hrel
  by_cases hle : p ≤ β
  · rw [min_eq_left hle]; omega
  · rw [min_eq_right (by omega)]
    have hb7 : 7 ≤ b := by
      by_contra hlt7
      have h35 : b = 3 ∨ b = 5 := by omega
      rcases h35 with rfl | rfl
      · have h2p : 3 ≤ 2 * p := by nlinarith
        have hmul : a * (2 * p - 3) = 7 := by zify [h2p] at hrel' ⊢; nlinarith
        have hk : 2 * p - 3 = 1 := by nlinarith
        rw [hk, mul_one] at hmul; omega
      · have h2p : 5 ≤ 2 * p := by nlinarith
        have hmul : a * (2 * p - 5) = 11 := by zify [h2p] at hrel' ⊢; nlinarith
        have hk0 : 0 < 2 * p - 5 := by nlinarith
        have hk : 2 * p - 5 ≤ 2 := by nlinarith
        have hk1 : 2 * p - 5 = 1 ∨ 2 * p - 5 = 2 := by omega
        rcases hk1 with hk' | hk' <;> rw [hk'] at hmul <;> omega
    have hmul_le : a * (4 * p) ≤ a * (3 * b - 1) := by
      have h1 : (a - 4) * 7 ≤ (a - 4) * b := Nat.mul_le_mul_left (a - 4) hb7
      zify [show 4 ≤ a by omega, show 1 ≤ 3 * b by omega] at h1 hrel' ⊢; nlinarith
    have h4p : 4 * p ≤ 3 * b - 1 := Nat.le_of_mul_le_mul_left hmul_le (by omega)
    omega

private lemma odd_base_case1 {m h a b s p : ℕ}
    (hm_odd : Odd m) (hb_odd : Odd b) (hh : 2 ≤ h) (ha5 : 5 ≤ a) (hb3 : 3 ≤ b)
    (hmod : a % 4 = 1) (hs_eq : s = a + 1)
    (hab : a * b = m) (hbs : b * s = h) (hap : a * p = h - 1 - (m - 3) / 2)
    (hm3 : 3 ≤ m) (hmlt : (m - 3) / 2 ≤ h - 1)
    (hpb : p < b) (hrel : 2 * a * p = b * (2 * s - a) + 1) :
    (completeGraph (Option (ZMod (2 * h)))).HasHDecomposition (cycleGraph m) := by
  have hb_pos : 0 < b := by omega
  have h2u : IsUnit (2 : ZMod b) := isUnit_two_zmod_of_odd hb_odd
  set u := a / 4
  set β := b / 2
  set p₁ := min p β
  set p₂ := p - p₁
  have hp_cap : p₁ + 2 * p₂ ≤ b := odd_base_case1_cap hb_odd ha5 hb3 hmod hs_eq hrel
  let x : Fin p → Fin a → ℕ := fun j i ↦
    if j.val < p₁ then oddBaseSeqB a i else oddBaseSeqC a i
  let σ : Fin p → Fin a → ℤ := fun _ i ↦ oddBaseSign a i
  let w : Fin p → Fin a → ℤ := fun j i ↦
    if j.val < p₁ then
      if i.val = a - 2 then (j.val : ℤ)
      else if i.val = 0 then balRep b (2 * (j.val : ZMod b) + 1)
      else if i.val = 2 then balRep b (-(j.val : ZMod b))
      else balRep b (j.val : ZMod b)
    else
      if i.val = 0 then balRep b (2 * (j.val : ZMod b) + 1)
      else if i.val = 2 then balRep b (-(j.val : ZMod b))
      else if i.val = a - 1 then balRep b ((p₁ + 2 * (j.val - p₁) + 1 : ℕ) : ZMod b)
      else if i.val = 2 * u - 1 then balRep b ((p₁ + 2 * (j.val - p₁) : ℕ) : ZMod b)
      else balRep b (j.val : ZMod b)
  have hx_le_s : ∀ j i, x j i ≤ s := fun j i ↦ by
    dsimp only [x]; split_ifs
    · have := (oddBaseSeqB_bounds ha5 hmod i).2.1; omega
    · have := (oddBaseSeqC_bounds ha5 hmod i).2; omega
  have hpool_eq : ∀ j i, min (x j i) (2 * s - x j i) = x j i := fun j i ↦ by
    have := hx_le_s j i; omega
  have hw_cast_lt : ∀ (j : Fin p) (_ : j.val < p₁) (i : Fin a),
      (w j i : ZMod b) =
        if i.val = 0 then 2 * (j.val : ZMod b) + 1
        else if i.val = 2 then -(j.val : ZMod b)
        else (j.val : ZMod b) := by
    intro j hj i; dsimp only [w]; simp only [hj, ↓reduceIte]
    split_ifs <;> first | omega | simp | exact balRep_cast hb_pos _
  have hw_cast_ge : ∀ (j : Fin p) (_ : ¬ j.val < p₁) (i : Fin a),
      (w j i : ZMod b) =
        if i.val = 0 then 2 * (j.val : ZMod b) + 1
        else if i.val = 2 then -(j.val : ZMod b)
        else if i.val = a - 1 then ((p₁ + 2 * (j.val - p₁) + 1 : ℕ) : ZMod b)
        else if i.val = 2 * u - 1 then ((p₁ + 2 * (j.val - p₁) : ℕ) : ZMod b)
        else (j.val : ZMod b) := by
    intro j hj i; dsimp only [w]; simp only [hj, ↓reduceIte]
    split_ifs <;> exact balRep_cast hb_pos _
  apply odd_cycle_decomp_completeGraph_of_pool_lifts hm_odd hb_odd hh (by omega) hb3 (by omega)
    hab hbs hap hm3 hmlt x σ w
  · intro _ i; exact oddBaseSign_pm_one a i
  · intro j i; dsimp only [x]; split_ifs
    · have := oddBaseSeqB_bounds ha5 hmod i; omega
    · have := oddBaseSeqC_bounds ha5 hmod i; omega
  · intro j; dsimp only [x, σ]; split_ifs
    · exact oddBaseSeqB_sum_zero ha5 hmod
    · exact oddBaseSeqC_sum_zero ha5 hmod
  · intro j; dsimp only [x, σ]
    by_cases hj : j.val < p₁
    · simp only [hj, ↓reduceIte]
      exact oddBase_partialSums_inj (by omega) (oddBaseSeqB a)
        (fun i ↦ (oddBaseSeqB_bounds ha5 hmod i).1)
        (fun i ↦ by have := (oddBaseSeqB_bounds ha5 hmod i).2.1; omega)
        (oddBaseSeqB_mono ha5 hmod)
    · simp only [hj, ↓reduceIte]
      exact oddBase_partialSums_inj (by omega) (oddBaseSeqC a)
        (fun i ↦ (oddBaseSeqC_bounds ha5 hmod i).1)
        (fun i ↦ by have := (oddBaseSeqC_bounds ha5 hmod i).2; omega)
        (oddBaseSeqC_mono ha5 hmod)
  · intro j i; rw [hpool_eq]
    by_cases hj : j.val < p₁
    · by_cases hi : i.val = a - 2
      · have hxs : x j i = s := by
          dsimp only [x]; simp only [hj, ↓reduceIte]; rw [oddBaseSeqB_eq]
          simp only [hi, show ¬ a - 2 = a - 1 by omega, ↓reduceIte]; omega
        rw [hxs]; simp only [lt_irrefl, ↓reduceIte]
        dsimp only [w]; simp only [hj, hi, ↓reduceIte]; omega
      · have hxlt : x j i < s := by
          dsimp only [x]; simp only [hj, ↓reduceIte]; rw [oddBaseSeqB_eq]
          have := i.isLt; split_ifs <;> omega
        simp only [hxlt, ↓reduceIte]; dsimp only [w]; simp only [hj, hi, ↓reduceIte]
        split_ifs <;> exact balRep_bounds hb_odd _
    · have hxlt : x j i < s := by
        dsimp only [x]; simp only [hj, ↓reduceIte]
        have := (oddBaseSeqC_bounds ha5 hmod i).2; omega
      simp only [hxlt, ↓reduceIte]; dsimp only [w]; simp only [hj, ↓reduceIte]
      split_ifs <;> exact balRep_bounds hb_odd _
  · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq; dsimp only at heq
    have hxeq : x j₁ i₁ = x j₂ i₂ := by
      have h1 := congrArg Prod.fst heq; rwa [hpool_eq, hpool_eq] at h1
    have hwz : (w j₁ i₁ : ZMod b) = (w j₂ i₂ : ZMod b) :=
      congrArg (Int.cast (R := ZMod b)) (congrArg Prod.snd heq)
    have hx_eq_1 : ∀ j i, x j i = 1 ↔ i.val = 0 := fun j i ↦ by
      have := i.isLt; dsimp only [x]; by_cases hj : j.val < p₁
      · simp only [hj, ↓reduceIte]; rw [oddBaseSeqB_eq]; split_ifs <;> omega
      · simp only [hj, ↓reduceIte]; rw [oddBaseSeqC_eq]; split_ifs <;> omega
    have hx_eq_3 : ∀ j i, x j i = 3 ↔ i.val = 2 := fun j i ↦ by
      have := i.isLt; dsimp only [x]; by_cases hj : j.val < p₁
      · simp only [hj, ↓reduceIte]; rw [oddBaseSeqB_eq]; split_ifs <;> omega
      · simp only [hj, ↓reduceIte]; rw [oddBaseSeqC_eq]; split_ifs <;> omega
    have hx_eq_2u : ∀ j i, x j i = 2 * u ↔
        (j.val < p₁ ∧ i.val = 2 * u - 1) ∨ (¬ j.val < p₁ ∧
            (i.val = 2 * u - 1 ∨ i.val = a - 1)) := by
      intro j i; have := i.isLt; dsimp only [x]; by_cases hj : j.val < p₁
      · simp only [hj, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
        rw [oddBaseSeqB_eq]; split_ifs <;> omega
      · simp only [hj, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
        rw [oddBaseSeqC_eq]; split_ifs <;> omega
    by_cases hr1 : x j₁ i₁ = 1
    · have hi1 : i₁.val = 0 := (hx_eq_1 j₁ i₁).1 hr1
      have hi2 : i₂.val = 0 := (hx_eq_1 j₂ i₂).1 (hxeq ▸ hr1)
      have hw1 : (w j₁ i₁ : ZMod b) = 2 * (j₁.val : ZMod b) + 1 := by
        by_cases hj : j₁.val < p₁
        · simp only [hw_cast_lt j₁ hj, hi1, ↓reduceIte]
        · simp only [hw_cast_ge j₁ hj, hi1, ↓reduceIte]
      have hw2 : (w j₂ i₂ : ZMod b) = 2 * (j₂.val : ZMod b) + 1 := by
        by_cases hj : j₂.val < p₁
        · simp only [hw_cast_lt j₂ hj, hi2, ↓reduceIte]
        · simp only [hw_cast_ge j₂ hj, hi2, ↓reduceIte]
      rw [hw1, hw2] at hwz
      have hjz := h2u.mul_left_cancel (by linear_combination hwz :
        (2 : ZMod b) * (j₁.val : ZMod b) = 2 * (j₂.val : ZMod b))
      have hj : j₁ = j₂ := Fin.ext (zmod_natCast_inj_of_lt (by omega) (by omega) hjz)
      have hi : i₁ = i₂ := Fin.ext (by omega)
      exact Prod.ext hj hi
    · by_cases hr3 : x j₁ i₁ = 3
      · have hi1 : i₁.val = 2 := (hx_eq_3 j₁ i₁).1 hr3
        have hi2 : i₂.val = 2 := (hx_eq_3 j₂ i₂).1 (hxeq ▸ hr3)
        have hw1 : (w j₁ i₁ : ZMod b) = -(j₁.val : ZMod b) := by
          by_cases hj : j₁.val < p₁
          · simp only [hw_cast_lt j₁ hj, hi1, show ¬ (2 : ℕ) = 0 by omega, ↓reduceIte]
          · simp only [hw_cast_ge j₁ hj, hi1, show ¬ (2 : ℕ) = 0 by omega, ↓reduceIte]
        have hw2 : (w j₂ i₂ : ZMod b) = -(j₂.val : ZMod b) := by
          by_cases hj : j₂.val < p₁
          · simp only [hw_cast_lt j₂ hj, hi2, show ¬ (2 : ℕ) = 0 by omega, ↓reduceIte]
          · simp only [hw_cast_ge j₂ hj, hi2, show ¬ (2 : ℕ) = 0 by omega, ↓reduceIte]
        rw [hw1, hw2] at hwz
        have hjz : (j₁.val : ZMod b) = (j₂.val : ZMod b) := by linear_combination -hwz
        have hj : j₁ = j₂ := Fin.ext (zmod_natCast_inj_of_lt (by omega) (by omega) hjz)
        have hi : i₁ = i₂ := Fin.ext (by omega)
        exact Prod.ext hj hi
      · by_cases hr2u : x j₁ i₁ = 2 * u
        · let k : Fin p → Fin a → ℕ := fun j i ↦
            if j.val < p₁ then j.val
            else if i.val = a - 1 then p₁ + 2 * (j.val - p₁) + 1
            else p₁ + 2 * (j.val - p₁)
          have hk_lt : ∀ j i, k j i < b := fun j i ↦ by
            have := j.isLt; dsimp only [k]; split_ifs <;> omega
          have hk_cast : ∀ j i, x j i = 2 * u → (w j i : ZMod b) = (k j i : ZMod b) := by
            intro j i hxu
            rcases (hx_eq_2u j i).1 hxu with ⟨hj, hi⟩ | ⟨hj, hi | hi⟩
            · rw [hw_cast_lt j hj]
              simp only [hi, show ¬ 2 * u - 1 = 0 by omega, show ¬ 2 * u - 1 = 2 by omega,
                ↓reduceIte, k, hj]
            · rw [hw_cast_ge j hj]
              simp only [hi, show ¬ 2 * u - 1 = 0 by omega, show ¬ 2 * u - 1 = 2 by omega,
                show ¬ 2 * u - 1 = a - 1 by omega, ↓reduceIte, k, hj]
            · rw [hw_cast_ge j hj]
              simp only [hi, show ¬ a - 1 = 0 by omega, show ¬ a - 1 = 2 by omega,
                ↓reduceIte, k, hj]
          rw [hk_cast j₁ i₁ hr2u, hk_cast j₂ i₂ (hxeq ▸ hr2u)] at hwz
          have hkeq := zmod_natCast_inj_of_lt (hk_lt j₁ i₁) (hk_lt j₂ i₂) hwz
          have h1 := (hx_eq_2u j₁ i₁).1 hr2u
          have h2 := (hx_eq_2u j₂ i₂).1 (hxeq ▸ hr2u)
          dsimp only [k] at hkeq
          rcases h1 with ⟨hj1, hi1⟩ | ⟨hj1, hi1 | hi1⟩ <;>
            rcases h2 with ⟨hj2, hi2⟩ | ⟨hj2, hi2 | hi2⟩
          all_goals
            simp only [hj1, hj2, hi1, hi2, show ¬ 2 * u - 1 = a - 1 by omega, ↓reduceIte] at hkeq
            exact Prod.ext (show j₁ = j₂ from Fin.ext (by omega))
              (show i₁ = i₂ from Fin.ext (by omega))
        · have hw_plain : ∀ j i, x j i ≠ 1 → x j i ≠ 3 → x j i ≠ 2 * u →
              (w j i : ZMod b) = (j.val : ZMod b) := by
            intro j i h1 h3 h2u'
            have hi0 : i.val ≠ 0 := fun h ↦ h1 ((hx_eq_1 j i).2 h)
            have hi2 : i.val ≠ 2 := fun h ↦ h3 ((hx_eq_3 j i).2 h)
            by_cases hj : j.val < p₁
            · simp only [hw_cast_lt j hj, hi0, hi2, ↓reduceIte]
            · have hne : ¬ (i.val = 2 * u - 1 ∨ i.val = a - 1) := fun h ↦
                h2u' ((hx_eq_2u j i).2 (Or.inr ⟨hj, h⟩))
              simp only [hw_cast_ge j hj, hi0, hi2, show i.val ≠ a - 1 from fun h ↦ hne (Or.inr h),
                show i.val ≠ 2 * u - 1 from fun h ↦ hne (Or.inl h), ↓reduceIte]
          rw [hw_plain j₁ i₁ hr1 hr3 hr2u,
            hw_plain j₂ i₂ (hxeq ▸ hr1) (hxeq ▸ hr3) (hxeq ▸ hr2u)] at hwz
          have hj : j₁ = j₂ := Fin.ext (zmod_natCast_inj_of_lt (by omega) (by omega) hwz)
          subst hj
          have hi : i₁ = i₂ := by
            dsimp only [x] at hxeq hr2u
            by_cases hj1 : j₁.val < p₁
            · simp only [hj1, ↓reduceIte] at hxeq; exact oddBaseSeqB_inj ha5 hmod hxeq
            · simp only [hj1, ↓reduceIte] at hxeq hr2u
              apply Fin.ext; have h1 := i₁.isLt; have h2 := i₂.isLt
              rw [oddBaseSeqC_eq, oddBaseSeqC_eq] at hxeq; rw [oddBaseSeqC_eq] at hr2u
              split_ifs at hxeq hr2u <;> omega
          exact Prod.ext rfl hi
  · intro j
    have hsum_eq : ((Finset.univ.sum fun i : Fin a ↦
        (if x j i ≤ s then σ j i else -σ j i) * w j i +
        (if x j i ≤ s then 0 else -σ j i) : ℤ) : ZMod b) =
        Finset.univ.sum fun i : Fin a ↦ (oddBaseSign a i : ZMod b) * (w j i : ZMod b) := by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hx_le_s j i, ↓reduceIte, add_zero, σ]
    rw [hsum_eq]
    have hsign_sum : (Finset.univ.sum fun i : Fin a ↦ (oddBaseSign a i : ZMod b)) = 1 := by
      simpa using congrArg (Int.cast (R := ZMod b)) (oddBaseSign_sum ⟨2 * u, by omega⟩ (by omega))
    have hσ0 : (oddBaseSign a ⟨0, by omega⟩ : ZMod b) = 1 := by
      rw [oddBaseSign_eq]; simp [show ¬ (0 : ℕ) = a - 1 by omega]
    have hσ2 : (oddBaseSign a ⟨2, by omega⟩ : ZMod b) = 1 := by
      have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
      rw [oddBaseSign_eq]; simp [show ¬ (2 : ℕ) = a - 1 by omega, hev2]
    let i0 : Fin a := ⟨0, by omega⟩
    let i2 : Fin a := ⟨2, by omega⟩
    by_cases hj : j.val < p₁
    · have hdiff : (Finset.univ.sum fun i : Fin a ↦
          (oddBaseSign a i : ZMod b) * (w j i : ZMod b)) -
          (Finset.univ.sum fun i : Fin a ↦ (oddBaseSign a i : ZMod b) * (j.val : ZMod b)) =
          ((j.val : ZMod b) + 1) + (-2 * (j.val : ZMod b)) := by
        rw [← Finset.sum_sub_distrib]
        have hsub : ∀ i : Fin a, (oddBaseSign a i : ZMod b) * (w j i : ZMod b) -
            (oddBaseSign a i : ZMod b) * (j.val : ZMod b) =
            (if i = i0 then (j.val : ZMod b) + 1 else 0) +
            (if i = i2 then -2 * (j.val : ZMod b) else 0) := by
          intro i; rw [hw_cast_lt j hj i]
          by_cases h0 : i = i0
          · subst h0
            simp only [i0, i2, Fin.mk.injEq, show ¬ (0 : ℕ) = 2 by omega, ↓reduceIte, hσ0]; ring
          · by_cases h2 : i = i2
            · subst h2
              simp only [i0, i2, Fin.mk.injEq, show ¬ (2 : ℕ) = 0 by omega, ↓reduceIte, hσ2]; ring
            · simp only [show i.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
                show i.val ≠ 2 from fun h ↦ h2 (Fin.ext h), h0, h2, ↓reduceIte]; ring
        simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_mul, hsign_sum, one_mul] at hdiff
      rw [show (Finset.univ.sum fun i : Fin a ↦
        (oddBaseSign a i : ZMod b) * (w j i : ZMod b)) = 1 by linear_combination hdiff]
      exact isUnit_one
    · have hσ_last : (oddBaseSign a ⟨a - 1, by omega⟩ : ZMod b) = 1 := by
        rw [oddBaseSign_eq]; simp
      have hσ_2u : (oddBaseSign a ⟨2 * u - 1, by omega⟩ : ZMod b) = -1 := by
        have hodd : ¬ Even (2 * u - 1) := by rw [Nat.even_iff]; omega
        rw [oddBaseSign_eq]; simp [show ¬ 2 * u - 1 = a - 1 by omega, hodd]
      let iL : Fin a := ⟨a - 1, by omega⟩
      let iM : Fin a := ⟨2 * u - 1, by omega⟩
      have hdiff : (Finset.univ.sum fun i : Fin a ↦
          (oddBaseSign a i : ZMod b) * (w j i : ZMod b)) -
          (Finset.univ.sum fun i : Fin a ↦ (oddBaseSign a i : ZMod b) * (j.val : ZMod b)) =
          ((j.val : ZMod b) + 1) + (-2 * (j.val : ZMod b)) +
          (((p₁ + 2 * (j.val - p₁) + 1 : ℕ) : ZMod b) - (j.val : ZMod b)) +
          -(((p₁ + 2 * (j.val - p₁) : ℕ) : ZMod b) - (j.val : ZMod b)) := by
        rw [← Finset.sum_sub_distrib]
        have hsub : ∀ i : Fin a, (oddBaseSign a i : ZMod b) * (w j i : ZMod b) -
            (oddBaseSign a i : ZMod b) * (j.val : ZMod b) =
            (if i = i0 then (j.val : ZMod b) + 1 else 0) +
            (if i = i2 then -2 * (j.val : ZMod b) else 0) +
            (if i = iL then ((p₁ + 2 * (j.val - p₁) + 1 : ℕ) : ZMod b) - (j.val : ZMod b) else 0) +
            (if i = iM then -(((p₁ +
                2 * (j.val - p₁) : ℕ) : ZMod b) - (j.val : ZMod b)) else 0) := by
          intro i; rw [hw_cast_ge j hj i]
          by_cases h0 : i = i0
          · subst h0
            simp only [i0, i2, iL, iM, Fin.mk.injEq, show ¬ (0 : ℕ) = 2 by omega,
              show ¬ (0 : ℕ) = a - 1 by omega, show ¬ (0 : ℕ) = 2 * u - 1 by omega,
              ↓reduceIte, hσ0]; ring
          · by_cases h2 : i = i2
            · subst h2
              simp only [i0, i2, iL, iM, Fin.mk.injEq, show ¬ (2 : ℕ) = 0 by omega,
                show ¬ (2 : ℕ) = a - 1 by omega, show ¬ (2 : ℕ) = 2 * u - 1 by omega,
                ↓reduceIte, hσ2]; ring
            · by_cases hL : i = iL
              · subst hL
                simp only [i0, i2, iL, iM, Fin.mk.injEq, show ¬ a - 1 = 0 by omega,
                  show ¬ a - 1 = 2 by omega, show ¬ a - 1 = 2 * u - 1 by omega,
                  ↓reduceIte, hσ_last]; ring
              · by_cases hM : i = iM
                · subst hM
                  simp only [i0, i2, iL, iM, Fin.mk.injEq, show ¬ 2 * u - 1 = 0 by omega,
                    show ¬ 2 * u - 1 = 2 by omega, show ¬ 2 * u - 1 = a - 1 by omega,
                    ↓reduceIte, hσ_2u]; ring
                · simp only [show i.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
                    show i.val ≠ 2 from fun h ↦ h2 (Fin.ext h),
                    show i.val ≠ a - 1 from fun h ↦ hL (Fin.ext h),
                    show i.val ≠ 2 * u - 1 from fun h ↦ hM (Fin.ext h),
                    h0, h2, hL, hM, ↓reduceIte]; ring
        simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_mul, hsign_sum, one_mul] at hdiff; push_cast at hdiff
      rw [show (Finset.univ.sum fun i : Fin a ↦
        (oddBaseSign a i : ZMod b) * (w j i : ZMod b)) = 2 by linear_combination hdiff]
      exact h2u

/-! ### Case 2: `a ≡ 3 (mod 4)` and `2 * s = a + 1` -/

private lemma odd_base_case2 {m h a b s p : ℕ}
    (hm_odd : Odd m) (hb_odd : Odd b) (hh : 2 ≤ h) (ha3 : 3 ≤ a) (hb3 : 3 ≤ b)
    (hmod : a % 4 = 3) (hs_eq : 2 * s = a + 1)
    (hab : a * b = m) (hbs : b * s = h) (hap : a * p = h - 1 - (m - 3) / 2)
    (hm3 : 3 ≤ m) (hmlt : (m - 3) / 2 ≤ h - 1)
    (h2p : 2 * p ≤ b - 1) :
    (completeGraph (Option (ZMod (2 * h)))).HasHDecomposition (cycleGraph m) := by
  have hb_pos : 0 < b := by omega
  have h2u : IsUnit (2 : ZMod b) := isUnit_two_zmod_of_odd hb_odd
  set u := a / 4
  let x : Fin a → ℕ := oddBaseSeqA a
  let σ : Fin a → ℤ := oddBaseSign a
  let c0 : Fin a → ℤ := fun i ↦ if x i ≤ s then 0 else -σ i
  let K : ZMod b := Finset.univ.sum fun i : Fin a ↦ (c0 i : ZMod b)
  let C : ZMod b := (halvingShiftC p : ZMod b)
  let inv2 : ZMod b := ↑(h2u.unit⁻¹)
  let δ : ZMod b := inv2 * (1 - (K - C))
  let w : Fin p → Fin a → ℤ := fun j i ↦
    if i.val = a - 1 then (j.val : ℤ)
    else if i.val = 0 then balRep b (-(halvingShiftF p j.val : ZMod b) + δ)
    else if i.val = a - 2 then balRep b (-(halvingShiftG p j.val : ZMod b) + δ)
    else if i.val < 2 * u + 1 then balRep b (j.val : ZMod b)
    else balRep b ((j.val + p : ℕ) : ZMod b)
  have hpool : ∀ i : Fin a, min (x i) (2 * s - x i) =
      if i.val = a - 1 then s
      else if i.val < 2 * u + 1 then i.val + 1
      else 4 * u + 2 - i.val := fun i ↦ by
    have := i.isLt; dsimp only [x]; rw [oddBaseSeqA_eq]; split_ifs <;> omega
  apply odd_cycle_decomp_completeGraph_of_pool_lifts hm_odd hb_odd hh ha3 hb3 (by omega)
    hab hbs hap hm3 hmlt (fun _ ↦ x) (fun _ ↦ σ) w
  · intro _ i; exact oddBaseSign_pm_one a i
  · intro _ i; dsimp only [x]; have := oddBaseSeqA_bounds ha3 hmod i; omega
  · intro _; exact oddBaseSeqA_sum_zero ha3 hmod
  · intro _
    exact oddBase_partialSums_inj ha3 x
      (fun i ↦ (oddBaseSeqA_bounds ha3 hmod i).1)
      (fun i ↦ by dsimp only [x]; have := (oddBaseSeqA_bounds ha3 hmod i).2; omega)
      (oddBaseSeqA_mono ha3 hmod)
  · intro j i; rw [hpool i]
    by_cases hi : i.val = a - 1
    · simp only [hi, ↓reduceIte, lt_irrefl]; dsimp only [w]; simp only [hi, ↓reduceIte]
      have := j.isLt; omega
    · have hlt : (if i.val = a - 1 then s else if i.val < 2 * u + 1 then i.val + 1
          else 4 * u + 2 - i.val) < s := by have := i.isLt; split_ifs <;> omega
      simp only [hlt, ↓reduceIte]; dsimp only [w]; simp only [hi, ↓reduceIte]
      split_ifs <;> exact balRep_bounds hb_odd _
  · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq; dsimp only at heq
    have hpeq : min (x i₁) (2 * s - x i₁) = min (x i₂) (2 * s - x i₂) := congrArg Prod.fst heq
    have hweq : w j₁ i₁ = w j₂ i₂ := congrArg Prod.snd heq
    have hwz : (w j₁ i₁ : ZMod b) = (w j₂ i₂ : ZMod b) := congrArg (Int.cast (R := ZMod b)) hweq
    rw [hpool i₁, hpool i₂] at hpeq
    have h1 := i₁.isLt; have h2 := i₂.isLt
    by_cases hs1 : i₁.val = a - 1
    · have hs2 : i₂.val = a - 1 := by
        simp only [hs1, ↓reduceIte] at hpeq; split_ifs at hpeq <;> omega
      dsimp only [w] at hweq; simp only [hs1, hs2, ↓reduceIte] at hweq
      exact Prod.ext (show j₁ = j₂ from Fin.ext (by omega)) (show i₁ = i₂ from Fin.ext (by omega))
    · have hs2 : i₂.val ≠ a - 1 := fun h ↦ by
        simp only [hs1, h, ↓reduceIte] at hpeq; split_ifs at hpeq <;> omega
      by_cases h01 : i₁.val = 0 ∨ i₁.val = a - 2
      · have h02 : i₂.val = 0 ∨ i₂.val = a - 2 := by
          rcases h01 with h | h <;> simp only [hs2, h, ↓reduceIte] at hpeq <;>
            split_ifs at hpeq <;> omega
        let fg : Fin p → Fin a → ℕ := fun j i ↦
          Sum.elim (fun t : Fin p ↦ halvingShiftF p t.val) (fun t : Fin p ↦ halvingShiftG p t.val)
            (if i.val = 0 then Sum.inl j else Sum.inr j)
        have hfg : ∀ j i, (i.val = 0 ∨ i.val = a - 2) →
            (w j i : ZMod b) = -(fg j i : ZMod b) + δ := by
          intro j i hi; dsimp only [w, fg]
          rcases hi with h | h
          · simp only [h, show ¬ (0 : ℕ) = a - 1 by omega, ↓reduceIte, Sum.elim_inl]
            exact balRep_cast hb_pos _
          · simp only [h, show ¬ a - 2 = a - 1 by omega, show ¬ a - 2 = 0 by omega,
              ↓reduceIte, Sum.elim_inr]
            exact balRep_cast hb_pos _
        rw [hfg j₁ i₁ h01, hfg j₂ i₂ h02] at hwz
        have hfg_eq : (fg j₁ i₁ : ZMod b) = (fg j₂ i₂ : ZMod b) := by linear_combination -hwz
        have hdisj := halvingShift_disjoint p
        have hfg_lt : ∀ j i, fg j i < b := fun j i ↦ by
          dsimp only [fg]; split_ifs
          · have := (hdisj.2 j).1; simp only [Sum.elim_inl]; omega
          · have := (hdisj.2 j).2; simp only [Sum.elim_inr]; omega
        have hsum_eq := hdisj.1 (zmod_natCast_inj_of_lt (hfg_lt j₁ i₁) (hfg_lt j₂ i₂) hfg_eq)
        by_cases c1 : i₁.val = 0 <;> by_cases c2 : i₂.val = 0
        all_goals simp only [c1, c2, ↓reduceIte] at hsum_eq
        · obtain rfl := Sum.inl.inj hsum_eq
          exact Prod.ext rfl (show i₁ = i₂ from Fin.ext (by omega))
        · cases hsum_eq
        · cases hsum_eq
        · obtain rfl := Sum.inr.inj hsum_eq
          exact Prod.ext rfl (show i₁ = i₂ from Fin.ext (by omega))
      · have h02 : ¬ (i₂.val = 0 ∨ i₂.val = a - 2) := fun h ↦ by
          rcases h with h | h <;> simp only [hs1, h, ↓reduceIte] at hpeq <;>
            split_ifs at hpeq <;> omega
        let k : Fin p → Fin a → ℕ := fun j i ↦ if i.val < 2 * u + 1 then j.val else j.val + p
        have hk_cast : ∀ j i, i.val ≠ a - 1 → ¬ (i.val = 0 ∨ i.val = a - 2) →
            (w j i : ZMod b) = (k j i : ZMod b) := by
          intro j i hne hnot; dsimp only [w, k]
          simp only [hne, show i.val ≠ 0 by omega, show i.val ≠ a - 2 by omega, ↓reduceIte]
          split_ifs <;> exact balRep_cast hb_pos _
        rw [hk_cast j₁ i₁ hs1 h01, hk_cast j₂ i₂ hs2 h02] at hwz
        have hkeq := zmod_natCast_inj_of_lt
          (by have := j₁.isLt; dsimp only [k]; split_ifs <;> omega)
          (by have := j₂.isLt; dsimp only [k]; split_ifs <;> omega) hwz
        dsimp only [k] at hkeq; simp only [hs1, hs2, ↓reduceIte] at hpeq
        have := j₁.isLt; have := j₂.isLt
        split_ifs at hkeq hpeq <;>
          exact Prod.ext (show j₁ = j₂ from Fin.ext (by omega))
            (show i₁ = i₂ from Fin.ext (by omega))
  · intro j
    let eps : Fin a → ℤ := fun i ↦ if x i ≤ s then σ i else -σ i
    have hsplit : ((Finset.univ.sum fun i : Fin a ↦ eps i * w j i + c0 i : ℤ) : ZMod b) =
        (Finset.univ.sum fun i : Fin a ↦ (eps i : ZMod b) * (w j i : ZMod b)) + K := by
      rw [Finset.sum_add_distrib]; push_cast; rfl
    rw [hsplit]
    have heps_val : ∀ i : Fin a, eps i =
        if i.val = a - 1 then 1
        else if i.val < 2 * u + 1 then (if Even i.val then 1 else -1)
        else -(if Even i.val then 1 else -1) := fun i ↦ by
      have := i.isLt; dsimp only [eps, x, σ]; simp only [oddBaseSeqA_eq, oddBaseSign_eq]
      split_ifs <;> omega
    have hsum_eps_w : (Finset.univ.sum fun i : Fin a ↦ (eps i : ZMod b) * (w j i : ZMod b)) =
        2 * δ - C := by
      let g : ℕ → ZMod b := fun i ↦
        if hi : i < a then (eps ⟨i, hi⟩ : ZMod b) * (w j ⟨i, hi⟩ : ZMod b) else 0
      have h1 : (Finset.univ.sum fun i : Fin a ↦ (eps i : ZMod b) * (w j i : ZMod b)) =
          (Finset.Ico 0 a).sum g := by
        rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range g a]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, i.isLt, ↓reduceDIte]
      rw [h1, sum_Ico_split (b := 4 * u + 2) (by omega) (by omega),
        sum_Ico_split (b := 4 * u + 1) (by omega) (by omega),
        sum_Ico_split (b := 2 * u + 1) (by omega) (by omega),
        sum_Ico_split (b := 1) (by omega) (by omega)]
      have hI1 : (Finset.Ico 1 (2 * u + 1)).sum g = 0 := by
        rw [show 2 * u + 1 = 1 + 2 * u by omega]
        have hcongr : (Finset.Ico 1 (1 + 2 * u)).sum g =
            ((Finset.Ico 1 (1 + 2 * u)).sum fun i ↦ if Even i then (1 : ZMod b) else -1) *
            (j.val : ZMod b) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          simp only [g, show i < a by omega, ↓reduceDIte, heps_val,
            show ¬ i = a - 1 by omega, show i < 2 * u + 1 by omega, ↓reduceIte]
          have hw_i : (w j ⟨i, by omega⟩ : ZMod b) = (j.val : ZMod b) := by
            dsimp only [w]
            simp only [show ¬ i = a - 1 by omega, show ¬ i = 0 by omega,
              show ¬ i = a - 2 by omega, show i < 2 * u + 1 by omega, ↓reduceIte]
            exact balRep_cast hb_pos _
          rw [hw_i]; split_ifs <;> simp
        rw [hcongr, sum_Ico_alt_zmod, zero_mul]
      have hI2 : (Finset.Ico (2 * u + 1) (4 * u + 1)).sum g = 0 := by
        rw [show 4 * u + 1 = (2 * u + 1) + 2 * u by omega]
        have hcongr : (Finset.Ico (2 * u + 1) ((2 * u + 1) + 2 * u)).sum g =
            -((Finset.Ico (2 * u + 1) ((2 * u + 1) + 2 * u)).sum
              fun i ↦ if Even i then (1 : ZMod b) else -1) * ((j.val + p : ℕ) : ZMod b) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          simp only [g, show i < a by omega, ↓reduceDIte, heps_val,
            show ¬ i = a - 1 by omega, show ¬ i < 2 * u + 1 by omega, ↓reduceIte, Int.cast_neg]
          have hw_i : (w j ⟨i, by omega⟩ : ZMod b) = ((j.val + p : ℕ) : ZMod b) := by
            dsimp only [w]
            simp only [show ¬ i = a - 1 by omega, show ¬ i = 0 by omega,
              show ¬ i = a - 2 by omega, show ¬ i < 2 * u + 1 by omega, ↓reduceIte]
            exact balRep_cast hb_pos _
          rw [hw_i]; split_ifs <;> simp
        rw [hcongr, sum_Ico_alt_zmod, neg_zero, zero_mul]
      have h0 : (Finset.Ico 0 1).sum g = -(halvingShiftF p j.val : ZMod b) + δ := by
        rw [show Finset.Ico 0 1 = {0} by rfl, Finset.sum_singleton]
        simp only [show 0 < a by omega, ↓reduceDIte, heps_val, show ¬ (0 : ℕ) = a - 1 by omega,
          show 0 < 2 * u + 1 by omega, Even.zero, ↓reduceIte, Int.cast_one, one_mul]
        dsimp only [w]; simp only [show ¬ (0 : ℕ) = a - 1 by omega, ↓reduceIte]
        exact balRep_cast hb_pos _
      have hmid : (Finset.Ico (4 * u + 1) (4 * u + 2)).sum g =
          -(halvingShiftG p j.val : ZMod b) + δ := by
        rw [show Finset.Ico (4 * u + 1) (4 * u + 2) = {4 * u + 1} by
          ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega, Finset.sum_singleton]
        have hodd : ¬ Even (4 * u + 1) := by rw [Nat.even_iff]; omega
        simp only [show 4 * u + 1 < a by omega, ↓reduceDIte, heps_val,
          show ¬ 4 * u + 1 = a - 1 by omega, show ¬ 4 * u + 1 < 2 * u + 1 by omega, hodd,
          ↓reduceIte, neg_neg, Int.cast_one, one_mul]
        dsimp only [w]
        simp only [show ¬ 4 * u + 1 = a - 1 by omega, show ¬ 4 * u + 1 = 0 by omega, ↓reduceIte]
        simp only [show 4 * u + 1 = a - 2 by omega, ↓reduceIte]
        exact balRep_cast hb_pos _
      have hlast : (Finset.Ico (4 * u + 2) a).sum g = (j.val : ZMod b) := by
        rw [show Finset.Ico (4 * u + 2) a = {4 * u + 2} by
          ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega, Finset.sum_singleton]
        simp only [show 4 * u + 2 < a by omega, ↓reduceDIte]
        rw [heps_val]
        simp only [show 4 * u + 2 = a - 1 by omega, ↓reduceIte, Int.cast_one, one_mul]
        dsimp only [w]
        simp only [↓reduceIte, Int.cast_natCast]
      rw [hI1, hI2, h0, hmid, hlast]
      have hfg_sum : ((halvingShiftF p j.val : ZMod b) + (halvingShiftG p j.val : ZMod b)) =
          (j.val : ZMod b) + C := by
        have h := congrArg (Nat.cast (R := ZMod b)) (halvingShift_sum p j.val)
        push_cast at h; exact h
      linear_combination -hfg_sum
    rw [hsum_eps_w]
    have h2inv : (2 : ZMod b) * inv2 = 1 := by simp [inv2]
    have h2δ : (2 : ZMod b) * δ = 1 - (K - C) := by
      dsimp only [δ]; rw [← mul_assoc, h2inv, one_mul]
    rw [show 2 * δ - C + K = 1 by linear_combination h2δ]; exact isUnit_one

/-! ### Case 3: `a ≡ 1 (mod 4)` and `2 * s = a + 1` -/

private lemma odd_base_case3 {m h a b s p : ℕ}
    (hm_odd : Odd m) (hb_odd : Odd b) (hh : 2 ≤ h) (ha5 : 5 ≤ a) (hb3 : 3 ≤ b)
    (hmod : a % 4 = 1) (hs_eq : 2 * s = a + 1)
    (hab : a * b = m) (hbs : b * s = h) (hap : a * p = h - 1 - (m - 3) / 2)
    (hm3 : 3 ≤ m) (hmlt : (m - 3) / 2 ≤ h - 1)
    (hp1 : 1 ≤ p) (h3p : 3 * p < b) :
    (completeGraph (Option (ZMod (2 * h)))).HasHDecomposition (cycleGraph m) := by
  have hb_pos : 0 < b := by omega
  have h2u : IsUnit (2 : ZMod b) := isUnit_two_zmod_of_odd hb_odd
  set u := a / 4
  let x : Fin a → ℕ := oddBaseSeqC a
  let σ : Fin a → ℤ := oddBaseSign a
  let c0 : Fin a → ℤ := fun i ↦ if x i ≤ s then 0 else -σ i
  let K : ZMod b := Finset.univ.sum fun i : Fin a ↦ (c0 i : ZMod b)
  let δ : ZMod b := 1 - (3 * (p : ZMod b) + K)
  let w : Fin p → Fin a → ℤ := fun j i ↦
    if i.val = 2 * u then (j.val : ℤ)
    else if i.val = 0 then balRep b (-2 * (j.val : ZMod b) + δ)
    else if i.val < 2 * u then balRep b (j.val : ZMod b)
    else if i.val < a - 1 then balRep b ((j.val + p : ℕ) : ZMod b)
    else balRep b ((j.val + 2 * p : ℕ) : ZMod b)
  have hpool : ∀ i : Fin a, min (x i) (2 * s - x i) =
      if i.val = a - 1 then 2 * u
      else if i.val ≤ 2 * u then i.val + 1
      else 4 * u + 1 - i.val := fun i ↦ by
    have := i.isLt; dsimp only [x]; rw [oddBaseSeqC_eq]; split_ifs <;> omega
  apply odd_cycle_decomp_completeGraph_of_pool_lifts hm_odd hb_odd hh (by omega) hb3 (by omega)
    hab hbs hap hm3 hmlt (fun _ ↦ x) (fun _ ↦ σ) w
  · intro _ i; exact oddBaseSign_pm_one a i
  · intro _ i; dsimp only [x]; have := oddBaseSeqC_bounds ha5 hmod i; omega
  · intro _; exact oddBaseSeqC_sum_zero ha5 hmod
  · intro _
    exact oddBase_partialSums_inj (by omega) x
      (fun i ↦ (oddBaseSeqC_bounds ha5 hmod i).1)
      (fun i ↦ by dsimp only [x]; have := (oddBaseSeqC_bounds ha5 hmod i).2; omega)
      (oddBaseSeqC_mono ha5 hmod)
  · intro j i; rw [hpool i]
    by_cases hi : i.val = 2 * u
    · simp only [hi, show ¬ 2 * u = a - 1 by omega, le_rfl, ↓reduceIte]
      rw [show 2 * u + 1 = s by omega]; simp only [lt_irrefl, ↓reduceIte]
      dsimp only [w]; simp only [hi, ↓reduceIte]; have := j.isLt; omega
    · have hlt : (if i.val = a - 1 then 2 * u else if i.val ≤ 2 * u then i.val + 1
          else 4 * u + 1 - i.val) < s := by have := i.isLt; split_ifs <;> omega
      simp only [hlt, ↓reduceIte]; dsimp only [w]; simp only [hi, ↓reduceIte]
      split_ifs <;> exact balRep_bounds hb_odd _
  · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq; dsimp only at heq
    have hpeq : min (x i₁) (2 * s - x i₁) = min (x i₂) (2 * s - x i₂) := congrArg Prod.fst heq
    have hweq : w j₁ i₁ = w j₂ i₂ := congrArg Prod.snd heq
    have hwz : (w j₁ i₁ : ZMod b) = (w j₂ i₂ : ZMod b) := congrArg (Int.cast (R := ZMod b)) hweq
    rw [hpool i₁, hpool i₂] at hpeq
    have h1 := i₁.isLt; have h2 := i₂.isLt
    by_cases hs1 : i₁.val = 2 * u
    · have hs2 : i₂.val = 2 * u := by
        simp only [hs1, show ¬ 2 * u = a - 1 by omega, le_rfl, ↓reduceIte] at hpeq
        split_ifs at hpeq <;> omega
      dsimp only [w] at hweq; simp only [hs1, hs2, ↓reduceIte] at hweq
      exact Prod.ext (show j₁ = j₂ from Fin.ext (by omega)) (show i₁ = i₂ from Fin.ext (by omega))
    · have hs2 : i₂.val ≠ 2 * u := fun h ↦ by
        simp only [h, show ¬ 2 * u = a - 1 by omega, le_rfl, ↓reduceIte] at hpeq
        split_ifs at hpeq <;> omega
      by_cases h01 : i₁.val = 0
      · have h02 : i₂.val = 0 := by
          simp only [h01, show ¬ (0 : ℕ) = a - 1 by omega, Nat.zero_le, ↓reduceIte] at hpeq
          split_ifs at hpeq <;> omega
        have hw1 : (w j₁ i₁ : ZMod b) = -2 * (j₁.val : ZMod b) + δ := by
          dsimp only [w]; simp only [h01, show ¬ (0 : ℕ) = 2 * u by omega, ↓reduceIte]
          exact balRep_cast hb_pos _
        have hw2 : (w j₂ i₂ : ZMod b) = -2 * (j₂.val : ZMod b) + δ := by
          dsimp only [w]; simp only [h02, show ¬ (0 : ℕ) = 2 * u by omega, ↓reduceIte]
          exact balRep_cast hb_pos _
        rw [hw1, hw2] at hwz
        have hjz := h2u.mul_left_cancel (by linear_combination -hwz :
          (2 : ZMod b) * (j₁.val : ZMod b) = 2 * (j₂.val : ZMod b))
        exact Prod.ext (show j₁ =
          j₂ from Fin.ext (zmod_natCast_inj_of_lt (by omega) (by omega) hjz))
          (show i₁ = i₂ from Fin.ext (by omega))
      · have h02 : i₂.val ≠ 0 := fun h ↦ by
          simp only [h, show ¬ (0 : ℕ) = a - 1 by omega, Nat.zero_le, ↓reduceIte] at hpeq
          split_ifs at hpeq <;> omega
        let k : Fin p → Fin a → ℕ := fun j i ↦
          if i.val < 2 * u then j.val else if i.val < a - 1 then j.val + p else j.val + 2 * p
        have hk_cast : ∀ j i, i.val ≠ 2 * u → i.val ≠ 0 → (w j i : ZMod b) = (k j i : ZMod b) := by
          intro j i h2u' h0'; dsimp only [w, k]; simp only [h2u', h0', ↓reduceIte]
          split_ifs <;> exact balRep_cast hb_pos _
        rw [hk_cast j₁ i₁ hs1 h01, hk_cast j₂ i₂ hs2 h02] at hwz
        have hkeq := zmod_natCast_inj_of_lt
          (by have := j₁.isLt; dsimp only [k]; split_ifs <;> omega)
          (by have := j₂.isLt; dsimp only [k]; split_ifs <;> omega) hwz
        dsimp only [k] at hkeq; have := j₁.isLt; have := j₂.isLt
        split_ifs at hkeq hpeq <;>
          exact Prod.ext (show j₁ = j₂ from Fin.ext (by omega))
            (show i₁ = i₂ from Fin.ext (by omega))
  · intro j
    let eps : Fin a → ℤ := fun i ↦ if x i ≤ s then σ i else -σ i
    have hsplit : ((Finset.univ.sum fun i : Fin a ↦ eps i * w j i + c0 i : ℤ) : ZMod b) =
        (Finset.univ.sum fun i : Fin a ↦ (eps i : ZMod b) * (w j i : ZMod b)) + K := by
      rw [Finset.sum_add_distrib]; push_cast; rfl
    rw [hsplit]
    have heps_val : ∀ i : Fin a, eps i =
        if i.val = a - 1 then 1
        else if i.val ≤ 2 * u then (if Even i.val then 1 else -1)
        else -(if Even i.val then 1 else -1) := fun i ↦ by
      have := i.isLt
      have hx_le : x i ≤ s ↔ i.val = a - 1 ∨ i.val ≤ 2 * u := by
        dsimp only [x]; rw [oddBaseSeqC_eq]; split_ifs <;> omega
      dsimp only [eps, σ]; rw [oddBaseSign_eq]; split_ifs <;> omega
    have hsum_eps_w : (Finset.univ.sum fun i : Fin a ↦ (eps i : ZMod b) * (w j i : ZMod b)) =
        δ + 3 * (p : ZMod b) := by
      let g : ℕ → ZMod b := fun i ↦
        if hi : i < a then (eps ⟨i, hi⟩ : ZMod b) * (w j ⟨i, hi⟩ : ZMod b) else 0
      have h1 : (Finset.univ.sum fun i : Fin a ↦ (eps i : ZMod b) * (w j i : ZMod b)) =
          (Finset.Ico 0 a).sum g := by
        rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range g a]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, i.isLt, ↓reduceDIte]
      rw [h1, sum_Ico_split (b := 4 * u) (by omega) (by omega),
        sum_Ico_split (b := 2 * u + 2) (by omega) (by omega),
        sum_Ico_split (b := 2 * u + 1) (by omega) (by omega),
        sum_Ico_split (b := 2 * u) (by omega) (by omega),
        sum_Ico_split (b := 2 * u - 1) (by omega) (by omega),
        sum_Ico_split (b := 1) (by omega) (by omega)]
      have hI1 : (Finset.Ico 1 (2 * u - 1)).sum g = 0 := by
        rw [show 2 * u - 1 = 1 + 2 * (u - 1) by omega]
        have hcongr : (Finset.Ico 1 (1 + 2 * (u - 1))).sum g =
            ((Finset.Ico 1 (1 + 2 * (u - 1))).sum fun i ↦ if Even i then (1 : ZMod b) else -1) *
            (j.val : ZMod b) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          simp only [g, show i < a by omega, ↓reduceDIte, heps_val,
            show ¬ i = a - 1 by omega, show i ≤ 2 * u by omega, ↓reduceIte]
          have hw_i : (w j ⟨i, by omega⟩ : ZMod b) = (j.val : ZMod b) := by
            dsimp only [w]
            simp only [show ¬ i = 2 * u by omega, show ¬ i = 0 by omega,
              show i < 2 * u by omega, ↓reduceIte]
            exact balRep_cast hb_pos _
          rw [hw_i]; split_ifs <;> simp
        rw [hcongr, sum_Ico_alt_zmod, zero_mul]
      have hI2 : (Finset.Ico (2 * u + 2) (4 * u)).sum g = 0 := by
        rw [show 4 * u = (2 * u + 2) + 2 * (u - 1) by omega]
        have hcongr : (Finset.Ico (2 * u + 2) ((2 * u + 2) + 2 * (u - 1))).sum g =
            -((Finset.Ico (2 * u + 2) ((2 * u + 2) + 2 * (u - 1))).sum
              fun i ↦ if Even i then (1 : ZMod b) else -1) * ((j.val + p : ℕ) : ZMod b) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          simp only [g, show i < a by omega, ↓reduceDIte, heps_val,
            show ¬ i = a - 1 by omega, show ¬ i ≤ 2 * u by omega, ↓reduceIte, Int.cast_neg]
          have hw_i : (w j ⟨i, by omega⟩ : ZMod b) = ((j.val + p : ℕ) : ZMod b) := by
            dsimp only [w]
            simp only [show ¬ i = 2 * u by omega, show ¬ i = 0 by omega,
              show ¬ i < 2 * u by omega, show i < a - 1 by omega, ↓reduceIte]
            exact balRep_cast hb_pos _
          rw [hw_i]; split_ifs <;> simp
        rw [hcongr, sum_Ico_alt_zmod, neg_zero, zero_mul]
      have h0 : (Finset.Ico 0 1).sum g = -2 * (j.val : ZMod b) + δ := by
        rw [show Finset.Ico 0 1 = {0} by rfl, Finset.sum_singleton]
        simp only [show 0 < a by omega, ↓reduceDIte, heps_val, show ¬ (0 : ℕ) = a - 1 by omega,
          Nat.zero_le, Even.zero, ↓reduceIte, Int.cast_one, one_mul]
        dsimp only [w]; simp only [show ¬ (0 : ℕ) = 2 * u by omega, ↓reduceIte]
        exact balRep_cast hb_pos _
      have hm1 : (Finset.Ico (2 * u - 1) (2 * u)).sum g = -(j.val : ZMod b) := by
        rw [show Finset.Ico (2 * u - 1) (2 * u) = {2 * u - 1} by
          ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega, Finset.sum_singleton]
        have hodd : ¬ Even (2 * u - 1) := by rw [Nat.even_iff]; omega
        simp only [show 2 * u - 1 < a by omega, ↓reduceDIte, heps_val,
          show ¬ 2 * u - 1 = a - 1 by omega, show 2 * u - 1 ≤ 2 * u by omega, hodd, ↓reduceIte,
          Int.cast_neg, Int.cast_one, neg_one_mul]
        congr 1; dsimp only [w]
        simp only [show ¬ 2 * u - 1 = 2 * u by omega, show ¬ 2 * u - 1 = 0 by omega,
          show 2 * u - 1 < 2 * u by omega, ↓reduceIte]
        exact balRep_cast hb_pos _
      have hmid : (Finset.Ico (2 * u) (2 * u + 1)).sum g = (j.val : ZMod b) := by
        rw [show Finset.Ico (2 * u) (2 * u + 1) = {2 * u} by
          ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega, Finset.sum_singleton]
        have hev : Even (2 * u) := ⟨u, by omega⟩
        simp only [show 2 * u < a by omega, ↓reduceDIte, heps_val,
          show ¬ 2 * u = a - 1 by omega, le_rfl, hev, ↓reduceIte, Int.cast_one, one_mul]
        dsimp only [w]; simp only [↓reduceIte]; simp
      have hp1g : (Finset.Ico (2 * u + 1) (2 * u + 2)).sum g = ((j.val + p : ℕ) : ZMod b) := by
        rw [show Finset.Ico (2 * u + 1) (2 * u + 2) = {2 * u + 1} by
          ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega, Finset.sum_singleton]
        have hodd : ¬ Even (2 * u + 1) := by rw [Nat.even_iff]; omega
        simp only [show 2 * u + 1 < a by omega, ↓reduceDIte, heps_val,
          show ¬ 2 * u + 1 = a - 1 by omega, show ¬ 2 * u + 1 ≤ 2 * u by omega, hodd, ↓reduceIte,
          neg_neg, Int.cast_one, one_mul]
        dsimp only [w]
        simp only [show ¬ 2 * u + 1 = 2 * u by omega, show ¬ 2 * u + 1 = 0 by omega,
          show ¬ 2 * u + 1 < 2 * u by omega, show 2 * u + 1 < a - 1 by omega, ↓reduceIte]
        exact balRep_cast hb_pos _
      have hlast : (Finset.Ico (4 * u) a).sum g = ((j.val + 2 * p : ℕ) : ZMod b) := by
        rw [show Finset.Ico (4 * u) a = {4 * u} by
          ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega, Finset.sum_singleton]
        simp only [show 4 * u < a by omega, ↓reduceDIte]
        rw [heps_val]
        simp only [show 4 * u = a - 1 by omega, ↓reduceIte, Int.cast_one, one_mul]
        dsimp only [w]
        split_ifs <;> first | omega | exact balRep_cast hb_pos _
      rw [hI1, hI2, h0, hm1, hmid, hp1g, hlast]; push_cast; ring
    rw [hsum_eps_w, show δ + 3 * (p : ZMod b) + K = 1 by dsimp only [δ]; ring]
    exact isUnit_one

/-! ### Case 4: Greedy Slope Assignment and General Regime `2 * s ≥ a + 3` -/

private lemma greedy_steps (d : ℤ) (E : ℕ → ℤ) :
    ∀ (L : List ℕ), L.Nodup → (∀ r ∈ L, E r = d ∨ E r = -d) →
      ∀ T₀ : ℤ, |T₀| ≤ d →
      ∃ lam : ℕ → ℤ, (∀ r, lam r = 1 ∨ lam r = -1) ∧
        |T₀ + (L.map (fun r ↦ lam r * E r)).sum| ≤ d := by
  intro L; induction L with
  | nil => intro _ _ T₀ hT₀; exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simpa using hT₀⟩
  | cons r tl ih =>
    intro hnd hE T₀ hT₀; rw [List.nodup_cons] at hnd
    have hEr : E r = d ∨ E r = -d := hE r (by simp)
    let c : ℤ := if 0 ≤ T₀ then (if E r = d then -1 else 1) else (if E r = d then 1 else -1)
    have hc : c = 1 ∨ c = -1 := by dsimp only [c]; split_ifs <;> simp
    have hT1 : |T₀ + c * E r| ≤ d := by
      rw [abs_le] at hT₀ ⊢; rcases hEr with hd | hd <;> dsimp only [c] <;>
        (split_ifs <;> rw [hd] <;> constructor <;> linarith)
    obtain ⟨lam₀, hlam₀, hsum⟩ := ih hnd.2 (fun x hx ↦ hE x (by simp [hx])) (T₀ + c * E r) hT1
    refine ⟨fun x ↦ if x = r then c else lam₀ x, fun x ↦ ?_, ?_⟩
    · dsimp only; split_ifs
      · exact hc
      · exact hlam₀ x
    · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
      have hmap : tl.map (fun x ↦ (if x = r then c else lam₀ x) * E x) =
          tl.map (fun x ↦ lam₀ x * E x) :=
        List.map_congr_left fun x hx ↦ by
          simp only [show x ≠ r from fun h ↦ hnd.1 (h ▸ hx), ↓reduceIte]
      rw [hmap, ← add_assoc]; exact hsum

private lemma exists_balanced_slopes {s : ℕ} (E : ℕ → ℤ) {r₀ r₁ : ℕ}
    (hE_vals : ∀ r ∈ Finset.Ico 1 s, E r = 0 ∨ |E r| = 1 ∨ |E r| = 2)
    (hr₀_mem : r₀ ∈ Finset.Ico 1 s) (hr₀_E : |E r₀| = 1)
    (hr₁_mem : r₁ ∈ Finset.Ico 1 s) (hr₁_E : |E r₁| = 1) (hne : r₁ ≠ r₀)
    {F₀ : ℤ} (hF₀ : |F₀| ≤ 1) :
    ∃ lam : ℕ → ℤ,
      lam s = 1 ∧
      (∀ r, r ≠ r₀ → lam r = 1 ∨ lam r = -1) ∧
      (lam r₀ = 1 ∨ lam r₀ = -1 ∨ lam r₀ = 2 ∨ lam r₀ = -2) ∧
      F₀ + (Finset.Ico 1 s).sum (fun r ↦ lam r * E r) = 0 := by
  let S₂ : Finset ℕ := (Finset.Ico 1 s).filter (fun r ↦ |E r| = 2)
  let S₁ : Finset ℕ := ((Finset.Ico 1 s).filter (fun r ↦ |E r| = 1)).erase r₀
  let S₁' : Finset ℕ := S₁.erase r₁
  have hr₁_S₁ : r₁ ∈ S₁ := Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hr₁_mem, hr₁_E⟩⟩
  have hS₂_E : ∀ r ∈ S₂.toList, E r = 2 ∨ E r = -2 := fun r hr ↦ by
    have h := (Finset.mem_filter.1 (Finset.mem_toList.1 hr)).2
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).1 h with h1 | h1 <;> simp [h1]
  obtain ⟨lam₂, hlam₂, hT₂⟩ := greedy_steps 2 E S₂.toList S₂.nodup_toList hS₂_E F₀
    (le_trans hF₀ (by norm_num))
  rw [sum_toList_map] at hT₂
  set T₂ : ℤ := F₀ + S₂.sum (fun r ↦ lam₂ r * E r)
  have hEr₁ : E r₁ = 1 ∨ E r₁ = -1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hr₁_E with h | h <;> simp [h]
  let c₁ : ℤ := if 0 ≤ T₂ then (if E r₁ = 1 then -1 else 1) else (if E r₁ = 1 then 1 else -1)
  have hc₁ : c₁ = 1 ∨ c₁ = -1 := by dsimp only [c₁]; split_ifs <;> simp
  have hT₁_init : |T₂ + c₁ * E r₁| ≤ 1 := by
    rw [abs_le] at hT₂ ⊢; rcases hEr₁ with h | h <;> dsimp only [c₁] <;> split_ifs <;> omega
  have hS₁'_E : ∀ r ∈ S₁'.toList, E r = 1 ∨ E r = -1 := fun r hr ↦ by
    have h3 := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1
      (Finset.mem_toList.1 hr)).2).2).2
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 h3 with h | h <;> simp [h]
  obtain ⟨lam₁, hlam₁, hT_end⟩ := greedy_steps 1 E S₁'.toList S₁'.nodup_toList hS₁'_E
    (T₂ + c₁ * E r₁) hT₁_init
  rw [sum_toList_map] at hT_end
  set T : ℤ := T₂ + c₁ * E r₁ + S₁'.sum (fun r ↦ lam₁ r * E r)
  have hEr₀ : E r₀ = 1 ∨ E r₀ = -1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hr₀_E with h | h <;> simp [h]
  have hEr₀_sq : E r₀ * E r₀ = 1 := by rcases hEr₀ with h | h <;> rw [h] <;> norm_num
  have hsplit_sum : ∀ f : ℕ → ℤ,
      (Finset.Ico 1 s).sum (fun r ↦ f r * E r) =
        S₂.sum (fun r ↦ f r * E r) + f r₁ * E r₁ + S₁'.sum (fun r ↦ f r * E r) +
        f r₀ * E r₀ := by
    intro f
    let S_nz : Finset ℕ := (Finset.Ico 1 s).filter (fun r ↦ E r ≠ 0)
    have h1 : (Finset.Ico 1 s).sum (fun r ↦ f r * E r) = S_nz.sum (fun r ↦ f r * E r) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h
      · rfl
      · simp [not_not.1 h]
    have hSnz_eq : S_nz = S₂ ∪ ((Finset.Ico 1 s).filter (fun r ↦ |E r| = 1)) := by
      ext r; simp only [S_nz, S₂, Finset.mem_union, Finset.mem_filter]; constructor
      · intro ⟨hr, hne0⟩; rcases hE_vals r hr with h0 | h1 | h2
        · exact absurd h0 hne0
        · exact Or.inr ⟨hr, h1⟩
        · exact Or.inl ⟨hr, h2⟩
      · rintro (⟨hr, h2⟩ | ⟨hr, h1⟩)
        · exact ⟨hr, fun h0 ↦ by simp [h0] at h2⟩
        · exact ⟨hr, fun h0 ↦ by simp [h0] at h1⟩
    have hdisj : Disjoint S₂ ((Finset.Ico 1 s).filter (fun r ↦ |E r| = 1)) :=
      Finset.disjoint_left.2 fun r hr2 hr1 ↦ by
        have := (Finset.mem_filter.1 hr2).2; have := (Finset.mem_filter.1 hr1).2; omega
    rw [h1, hSnz_eq, Finset.sum_union hdisj,
      ← Finset.add_sum_erase ((Finset.Ico 1 s).filter (fun r ↦ |E r| = 1))
        (fun r ↦ f r * E r) (Finset.mem_filter.2 ⟨hr₀_mem, hr₀_E⟩)]
    change S₂.sum _ + (f r₀ * E r₀ + S₁.sum _) = _
    rw [← Finset.add_sum_erase _ _ hr₁_S₁]; ring
  have hr₀_not_S₂ : r₀ ∉ S₂ := fun h ↦ by have := (Finset.mem_filter.1 h).2; omega
  have hr₁_not_S₂ : r₁ ∉ S₂ := fun h ↦ by have := (Finset.mem_filter.1 h).2; omega
  have hr₀_not_S₁' : r₀ ∉ S₁' := fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
  have hr₁_not_S₁' : r₁ ∉ S₁' := fun h ↦ (Finset.mem_erase.1 h).1 rfl
  have hS₂_S₁'_disj : Disjoint S₂ S₁' := Finset.disjoint_left.2 fun r hr2 hr1 ↦ by
    have := (Finset.mem_filter.1 hr2).2
    have := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hr1).2).2).2; omega
  have hs_not_Ico : s ∉ Finset.Ico 1 s := by simp
  have hmk : ∀ a₀ a₁ : ℤ,
      (a₁ = 1 ∨ a₁ = -1) → (a₀ = 1 ∨ a₀ = -1 ∨ a₀ = 2 ∨ a₀ = -2) →
      T + (a₁ - c₁) * E r₁ + a₀ * E r₀ = 0 →
      ∃ lam : ℕ → ℤ, lam s = 1 ∧ (∀ r, r ≠ r₀ → lam r = 1 ∨ lam r = -1) ∧
        (lam r₀ = 1 ∨ lam r₀ = -1 ∨ lam r₀ = 2 ∨ lam r₀ = -2) ∧
        F₀ + (Finset.Ico 1 s).sum (fun r ↦ lam r * E r) = 0 := by
    intro a₀ a₁ ha₁ ha₀ hzero
    let lam : ℕ → ℤ := fun r ↦
      if r = r₀ then a₀ else if r = r₁ then a₁
      else if r ∈ S₂ then lam₂ r else if r ∈ S₁' then lam₁ r else 1
    refine ⟨lam, ?_, ?_, by simp [lam, ha₀], ?_⟩
    · dsimp only [lam]
      simp only [show s ≠ r₀ from fun h ↦ hs_not_Ico (h ▸ hr₀_mem),
        show s ≠ r₁ from fun h ↦ hs_not_Ico (h ▸ hr₁_mem),
        show s ∉ S₂ from fun h ↦ hs_not_Ico (Finset.mem_filter.1 h).1,
        show s ∉ S₁' from fun h ↦ hs_not_Ico (Finset.mem_filter.1
          (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2).1, ↓reduceIte]
    · intro r hr; dsimp only [lam]; simp only [hr, ↓reduceIte]
      split_ifs
      · exact ha₁
      · exact hlam₂ r
      · exact hlam₁ r
      · exact Or.inl rfl
    · rw [hsplit_sum lam]
      have hS2 : S₂.sum (fun r ↦ lam r * E r) = S₂.sum (fun r ↦ lam₂ r * E r) :=
        Finset.sum_congr rfl fun r hr ↦ by
          dsimp only [lam]
          simp only [show r ≠ r₀ from fun h ↦ hr₀_not_S₂ (h ▸ hr),
            show r ≠ r₁ from fun h ↦ hr₁_not_S₂ (h ▸ hr), hr, ↓reduceIte]
      have hS1' : S₁'.sum (fun r ↦ lam r * E r) = S₁'.sum (fun r ↦ lam₁ r * E r) :=
        Finset.sum_congr rfl fun r hr ↦ by
          dsimp only [lam]
          simp only [show r ≠ r₀ from fun h ↦ hr₀_not_S₁' (h ▸ hr),
            show r ≠ r₁ from fun h ↦ hr₁_not_S₁' (h ▸ hr),
            show r ∉ S₂ from Finset.disjoint_right.1 hS₂_S₁'_disj hr, hr, ↓reduceIte]
      rw [hS2, hS1', show lam r₀ = a₀ by simp [lam], show lam r₁ = a₁ by simp [lam, hne]]
      linear_combination hzero
  by_cases hT0 : T = 0
  · refine hmk (2 * c₁ * E r₁ * E r₀) (-c₁)
      (by rcases hc₁ with h | h <;> simp [h])
      (by rcases hc₁ with h1 | h1 <;> rcases hEr₁ with h2 | h2 <;>
            rcases hEr₀ with h3 | h3 <;> simp [h1, h2, h3]) ?_
    linear_combination hT0 + 2 * c₁ * E r₁ * hEr₀_sq
  · have hT_pm : T = 1 ∨ T = -1 := by rw [abs_le] at hT_end; omega
    refine hmk (-T * E r₀) c₁ hc₁
      (by rcases hT_pm with h1 | h1 <;> rcases hEr₀ with h2 | h2 <;> simp [h1, h2]) ?_
    linear_combination -T * hEr₀_sq

private lemma odd_base_case4 {m h a b s p : ℕ}
    (hm_odd : Odd m) (ha_odd : Odd a) (hb_odd : Odd b) (hh : 2 ≤ h) (ha3 : 3 ≤ a) (hb3 : 3 ≤ b)
    (hM3 : a + 3 ≤ 2 * s) (hs_ne_a : s ≠ a) (hnot1 : a % 4 = 1 → s ≠ a + 1)
    (hab : a * b = m) (hbs : b * s = h) (hap : a * p = h - 1 - (m - 3) / 2)
    (hm3 : 3 ≤ m) (hmlt : (m - 3) / 2 ≤ h - 1)
    (hpb : p < b) (hs_small : s ≤ a - 1 → 2 * p ≤ b - 1) :
    (completeGraph (Option (ZMod (2 * h)))).HasHDecomposition (cycleGraph m) := by
  have hb_pos : 0 < b := by omega
  have h2u : IsUnit (2 : ZMod b) := isUnit_two_zmod_of_odd hb_odd
  have hmod13 : a % 4 = 3 ∨ a % 4 = 1 := by obtain ⟨k, rfl⟩ := ha_odd; omega
  let x : Fin a → ℕ := fun i ↦ if a % 4 = 3 then oddBaseSeqA a i else oddBaseSeqB a i
  let σ : Fin a → ℤ := oddBaseSign a
  let pool : Fin a → ℕ := fun i ↦ min (x i) (2 * s - x i)
  let eps : Fin a → ℤ := fun i ↦ if x i ≤ s then σ i else -σ i
  let c0 : Fin a → ℤ := fun i ↦ if x i ≤ s then 0 else -σ i
  have hx_bounds : ∀ i : Fin a, 1 ≤ x i ∧ x i < 2 * s := fun i ↦ by
    dsimp only [x]; rcases hmod13 with hm | hm
    · simp only [hm, ↓reduceIte]; have := oddBaseSeqA_bounds ha3 hm i; omega
    · simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
      have := oddBaseSeqB_bounds (by omega) hm i; omega
  have hx_inj : Function.Injective x := by
    dsimp only [x]; rcases hmod13 with hm | hm
    · simp only [hm, ↓reduceIte]; exact oddBaseSeqA_inj
    · simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
      exact oddBaseSeqB_inj (by omega) hm
  have hx_ge_s_imp : ∀ i : Fin a, s ≤ x i → s ≤ a - 1 := fun i hge ↦ by
    dsimp only [x] at hge; rcases hmod13 with hm | hm
    · simp only [hm, ↓reduceIte] at hge; have := (oddBaseSeqA_bounds ha3 hm i).2; omega
    · simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte] at hge
      have := (oddBaseSeqB_bounds (by omega) hm i).2.1; have := hnot1 hm; omega
  have hpool_range : ∀ i : Fin a, pool i ∈ Finset.Icc 1 s := fun i ↦ by
    have := hx_bounds i; simp only [Finset.mem_Icc, pool]; omega
  let F : ℕ → Finset (Fin a) := fun r ↦ Finset.univ.filter (fun i ↦ pool i = r)
  let E : ℕ → ℤ := fun r ↦ (F r).sum eps
  have hcard_le2 : ∀ r ∈ Finset.Ico 1 s, (F r).card ≤ 2 := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    have hsub : (F r).image x ⊆ {r, 2 * s - r} := fun v hv ↦ by
      rcases Finset.mem_image.1 hv with ⟨i, hi, rfl⟩
      have hp := (Finset.mem_filter.1 hi).2; have hxb := hx_bounds i
      simp only [Finset.mem_insert, Finset.mem_singleton]; dsimp only [pool] at hp; omega
    calc (F r).card = ((F r).image x).card := (Finset.card_image_of_injective _ hx_inj).symm
      _ ≤ ({r, 2 * s - r} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hcard_s : (F s).card ≤ 1 := by
    have hsub : (F s).image x ⊆ {s} := fun v hv ↦ by
      rcases Finset.mem_image.1 hv with ⟨i, hi, rfl⟩
      have hp := (Finset.mem_filter.1 hi).2; have hxb := hx_bounds i
      simp only [Finset.mem_singleton]; dsimp only [pool] at hp; omega
    calc (F s).card = ((F s).image x).card := (Finset.card_image_of_injective _ hx_inj).symm
      _ ≤ ({s} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton s
  have heps_pm : ∀ i : Fin a, eps i = 1 ∨ eps i = -1 := fun i ↦ by
    dsimp only [eps, σ]; rcases oddBaseSign_pm_one a i with h | h <;> split_ifs <;> simp [h]
  have hE_vals : ∀ r ∈ Finset.Ico 1 s, E r = 0 ∨ |E r| = 1 ∨ |E r| = 2 := fun r hr ↦ by
    rcases Nat.le_succ_iff.1 (hcard_le2 r hr) with h01 | h2
    · rcases Nat.le_succ_iff.1 h01 with h0 | h1
      · left; simp [E, Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero h0)]
      · rcases Finset.card_eq_one.1 h1 with ⟨i, hi⟩
        right; left; rw [show E r = eps i by simp [E, hi]]
        rcases heps_pm i with h | h <;> simp [h]
    · rcases Finset.card_eq_two.1 h2 with ⟨i, j, hij, hij_eq⟩
      rw [show E r = eps i + eps j by simp [E, hij_eq, Finset.sum_pair hij]]
      rcases heps_pm i with hi | hi <;> rcases heps_pm j with hj | hj <;> simp [hi, hj]
  have hFs_abs : |E s| ≤ 1 := by
    rcases Nat.le_succ_iff.1 hcard_s with h0 | h1
    · simp [E, Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero h0)]
    · rcases Finset.card_eq_one.1 h1 with ⟨i, hi⟩
      rw [show E s = eps i by simp [E, hi]]; rcases heps_pm i with h | h <;> simp [h]
  have hmem_E1 : ∀ r, 1 ≤ r → r < s → (∃ i : Fin a, x i = r) → (∀ i : Fin a, x i ≠ 2 * s - r) →
      r ∈ Finset.Ico 1 s ∧ |E r| = 1 := by
    intro r hr1 hrs ⟨i₀, hi₀⟩ hno
    have hFr : F r = {i₀} := by
      ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp; have hxb := hx_bounds i; dsimp only [pool] at hp
        rcases (by omega : x i = r ∨ x i = 2 * s - r) with h | h
        · exact hx_inj (h.trans hi₀.symm)
        · exact absurd h (hno i)
      · rintro rfl; dsimp only [pool]; rw [hi₀]; omega
    refine ⟨Finset.mem_Ico.2 ⟨hr1, hrs⟩, ?_⟩
    rw [show E r = eps i₀ by simp [E, hFr]]; rcases heps_pm i₀ with h | h <;> simp [h]
  let r₀ : ℕ := 1
  let r₁ : ℕ := if a % 4 = 1 ∧ 2 * s = a + 3 then 3 else 2
  have hrne : r₁ ≠ r₀ := by dsimp only [r₀, r₁]; split_ifs <;> omega
  have hr₀_prop : r₀ ∈ Finset.Ico 1 s ∧ |E r₀| = 1 := by
    refine hmem_E1 1 le_rfl (by omega) ⟨⟨0, by omega⟩, ?_⟩ fun i ↦ ?_
    · dsimp only [x]; rcases hmod13 with hm | hm
      · simp only [hm, ↓reduceIte]; rw [oddBaseSeqA_eq]; dsimp only; split_ifs <;> omega
      · simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
        rw [oddBaseSeqB_eq]; dsimp only; split_ifs <;> omega
    · dsimp only [x]; rcases hmod13 with hm | hm
      · simp only [hm, ↓reduceIte]; have := (oddBaseSeqA_bounds ha3 hm i).2; omega
      · simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
        have := (oddBaseSeqB_bounds (by omega) hm i).2.1; omega
  have hr₁_prop : r₁ ∈ Finset.Ico 1 s ∧ |E r₁| = 1 := by
    rcases hmod13 with hm | hm
    · rw [show r₁ = 2 by dsimp only [r₁]; simp [hm]]
      refine hmem_E1 2 (by omega) (by omega) ?_ fun i ↦ ?_
      · by_cases ha3' : a = 3
        · refine ⟨⟨2, by omega⟩, ?_⟩
          dsimp only [x]; simp only [hm, ↓reduceIte]; rw [oddBaseSeqA_eq]; dsimp only
          split_ifs <;> omega
        · refine ⟨⟨1, by omega⟩, ?_⟩
          dsimp only [x]; simp only [hm, ↓reduceIte]; rw [oddBaseSeqA_eq]; dsimp only
          split_ifs <;> omega
      · dsimp only [x]; simp only [hm, ↓reduceIte]; have := (oddBaseSeqA_bounds ha3 hm i).2; omega
    · by_cases hM3' : 2 * s = a + 3
      · rw [show r₁ = 3 by dsimp only [r₁]; simp [hm, hM3']]
        refine hmem_E1 3 (by omega) (by omega) ⟨⟨2, by omega⟩, ?_⟩ fun i ↦ ?_
        · dsimp only [x]; simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
          rw [oddBaseSeqB_eq]; dsimp only; split_ifs <;> omega
        · dsimp only [x]; simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
          have := (oddBaseSeqB_bounds (by omega) hm i).2.2; omega
      · rw [show r₁ = 2 by dsimp only [r₁]; simp [hm, hM3']]
        refine hmem_E1 2 (by omega) (by omega) ⟨⟨1, by omega⟩, ?_⟩ fun i ↦ ?_
        · dsimp only [x]; simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
          rw [oddBaseSeqB_eq]; dsimp only; split_ifs <;> omega
        · dsimp only [x]; simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
          have := (oddBaseSeqB_bounds (by omega) hm i).2.1; omega
  obtain ⟨lam, hlam_s, hlam_ne, hlam_r₀, hlam_sum⟩ :=
    exists_balanced_slopes E hE_vals hr₀_prop.1 hr₀_prop.2 hr₁_prop.1 hr₁_prop.2 hrne hFs_abs
  have hlam_unit : ∀ r, IsUnit ((lam r : ZMod b)) := fun r ↦ by
    by_cases hr : r = r₀
    · subst hr; rcases hlam_r₀ with h | h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simpa using h2u
      · rw [h]; simpa using h2u.neg
    · rcases hlam_ne r hr with h | h <;> rw [h] <;> simp
  let K : ZMod b := Finset.univ.sum fun i : Fin a ↦
    (eps i : ZMod b) * (if x i ≤ s then 0 else (p : ZMod b)) + (c0 i : ZMod b)
  let δ : ZMod b := (E r₀ : ZMod b) * (1 - K)
  let w : Fin p → Fin a → ℤ := fun j i ↦
    if x i = s then (j.val : ℤ)
    else balRep b ((lam (pool i) : ZMod b) * (j.val : ZMod b) +
      (if x i ≤ s then 0 else (p : ZMod b)) + (if pool i = r₀ then δ else 0))
  have hw_cast : ∀ j i, (w j i : ZMod b) =
      (lam (pool i) : ZMod b) * (j.val : ZMod b) +
      (if x i ≤ s then 0 else (p : ZMod b)) + (if pool i = r₀ then δ else 0) := fun j i ↦ by
    dsimp only [w]; by_cases hxs : x i = s
    · have hps : pool i = s := by dsimp only [pool]; rw [hxs]; omega
      have hs_ne : s ≠ r₀ := by have := (Finset.mem_Ico.1 hr₀_prop.1).2; omega
      simp only [hxs, le_rfl, hps, hlam_s, hs_ne, ↓reduceIte, Int.cast_one, one_mul, add_zero,
        Int.cast_natCast]
    · simp only [hxs, ↓reduceIte]; exact balRep_cast hb_pos _
  apply odd_cycle_decomp_completeGraph_of_pool_lifts hm_odd hb_odd hh ha3 hb3 (by omega)
    hab hbs hap hm3 hmlt (fun _ ↦ x) (fun _ ↦ σ) w
  · intro _ i; exact oddBaseSign_pm_one a i
  · intro _ i; exact hx_bounds i
  · intro _; dsimp only [x, σ]; rcases hmod13 with hm | hm
    · simp only [hm, ↓reduceIte]; exact oddBaseSeqA_sum_zero ha3 hm
    · simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
      exact oddBaseSeqB_sum_zero (by omega) hm
  · intro _
    exact oddBase_partialSums_inj ha3 x (fun i ↦ (hx_bounds i).1) (fun i ↦ (hx_bounds i).2)
      (fun i j hij hj ↦ by
        dsimp only [x]; rcases hmod13 with hm | hm
        · simp only [hm, ↓reduceIte]; exact oddBaseSeqA_mono ha3 hm i j hij hj
        · simp only [hm, show ¬ (1 : ℕ) = 3 by omega, ↓reduceIte]
          exact oddBaseSeqB_mono (by omega) hm i j hij hj)
  · intro j i; change if pool i < s then _ else _
    by_cases hlt : pool i < s
    · have hne : x i ≠ s := fun h ↦ by dsimp only [pool] at hlt; omega
      simp only [hlt, ↓reduceIte]; dsimp only [w]; simp only [hne, ↓reduceIte]
      exact balRep_bounds hb_odd _
    · have hxs : x i = s := by have := hx_bounds i; dsimp only [pool] at hlt; omega
      have h2p := hs_small (hx_ge_s_imp i (by omega))
      simp only [hlt, ↓reduceIte]; dsimp only [w]; simp only [hxs, ↓reduceIte]
      have := j.isLt; omega
  · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq; dsimp only at heq
    have hpeq : pool i₁ = pool i₂ := congrArg Prod.fst heq
    have hweq : w j₁ i₁ = w j₂ i₂ := congrArg Prod.snd heq
    have hwz : (w j₁ i₁ : ZMod b) = (w j₂ i₂ : ZMod b) := congrArg (Int.cast (R := ZMod b)) hweq
    by_cases hps : pool i₁ = s
    · have hxs1 : x i₁ = s := by have := hx_bounds i₁; dsimp only [pool] at hps; omega
      have hxs2 : x i₂ = s := by have := hx_bounds i₂; dsimp only [pool] at hpeq; omega
      dsimp only [w] at hweq; simp only [hxs1, hxs2, ↓reduceIte] at hweq
      exact Prod.ext (show j₁ = j₂ from Fin.ext (by omega)) (hx_inj (hxs1.trans hxs2.symm))
    · rw [hw_cast j₁ i₁, hw_cast j₂ i₂, ← hpeq] at hwz
      have hsimp : (lam (pool i₁) : ZMod b) * (j₁.val : ZMod b) +
          (if x i₁ ≤ s then 0 else (p : ZMod b)) =
          (lam (pool i₁) : ZMod b) * (j₂.val : ZMod b) +
          (if x i₂ ≤ s then 0 else (p : ZMod b)) := by linear_combination hwz
      have hcross : ∀ (ja jb : Fin p) (ia ib : Fin a), pool ia = pool ib → pool ia ≠ s →
          x ia ≤ s → ¬ x ib ≤ s →
          (lam (pool ia) : ZMod b) * (ja.val : ZMod b) =
            (lam (pool ia) : ZMod b) * (jb.val : ZMod b) + (p : ZMod b) → False := by
        intro ja jb ia ib hpab hpa hle hgt heq'
        have h2p := hs_small (hx_ge_s_imp ib (by omega))
        have hne_r0 : pool ia ≠ r₀ := fun hr ↦ by
          have hcard2 : 2 ≤ (F (pool ia)).card := by
            have hsub : {ia, ib} ⊆ F (pool ia) := fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpab.symm⟩
            have hne_ab : ia ≠ ib := fun h ↦ hgt (h ▸ hle)
            calc 2 = ({ia, ib} : Finset (Fin a)).card := (Finset.card_pair hne_ab).symm
              _ ≤ (F (pool ia)).card := Finset.card_le_card hsub
          have hE1 := hr₀_prop.2; rw [← hr] at hE1
          have hp_mem : pool ia ∈ Finset.Ico 1 s := Finset.mem_Ico.2
            ⟨(by have := hx_bounds ia; dsimp only [pool]; omega),
             (by have := hx_bounds ia; dsimp only [pool] at hpa ⊢; omega)⟩
          have hle2 := hcard_le2 (pool ia) hp_mem
          rcases Finset.card_eq_two.1 (by omega : (F (pool ia)).card = 2) with ⟨u₁, u₂, hu, hu_eq⟩
          rw [show E (pool ia) = eps u₁ + eps u₂ by simp [E, hu_eq, Finset.sum_pair hu]] at hE1
          rcases heps_pm u₁ with h | h <;> rcases heps_pm u₂ with h' | h' <;> simp [h, h'] at hE1
        rcases hlam_ne (pool ia) hne_r0 with hl | hl
        · rw [hl, Int.cast_one, one_mul, one_mul] at heq'
          have := zmod_natCast_inj_of_lt (by omega) (by have := jb.isLt; omega)
            (by push_cast; exact heq' : (ja.val : ZMod b) = ((jb.val + p : ℕ) : ZMod b))
          have := ja.isLt; omega
        · rw [hl, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul] at heq'
          have := zmod_natCast_inj_of_lt (by omega) (by have := ja.isLt; omega)
            (by push_cast; linear_combination heq' : (jb.val : ZMod b) =
                ((ja.val + p : ℕ) : ZMod b))
          have := jb.isLt; omega
      have hxb1 := hx_bounds i₁; have hxb2 := hx_bounds i₂
      by_cases h1 : x i₁ ≤ s <;> by_cases h2 : x i₂ ≤ s
      · simp only [h1, h2, ↓reduceIte, add_zero] at hsimp
        have hjz := (hlam_unit (pool i₁)).mul_left_cancel hsimp
        have hxeq : x i₁ = x i₂ := by dsimp only [pool] at hpeq; omega
        exact Prod.ext (show j₁ =
          j₂ from Fin.ext (zmod_natCast_inj_of_lt (by omega) (by omega) hjz))
          (hx_inj hxeq)
      · simp only [h1, h2, ↓reduceIte, add_zero] at hsimp
        exact absurd hsimp (hcross j₁ j₂ i₁ i₂ hpeq hps h1 h2)
      · simp only [h1, h2, ↓reduceIte, add_zero] at hsimp
        exact absurd (by rw [← hpeq]; exact hsimp.symm)
          (hcross j₂ j₁ i₂ i₁ hpeq.symm (hpeq ▸ hps) h2 h1)
      · simp only [h1, h2, ↓reduceIte] at hsimp
        have hjz := (hlam_unit (pool i₁)).mul_left_cancel
          (by linear_combination hsimp :
            (lam (pool i₁) : ZMod b) * (j₁.val : ZMod b) =
            (lam (pool i₁) : ZMod b) * (j₂.val : ZMod b))
        have hxeq : x i₁ = x i₂ := by dsimp only [pool] at hpeq; omega
        exact Prod.ext (show j₁ =
          j₂ from Fin.ext (zmod_natCast_inj_of_lt (by omega) (by omega) hjz))
          (hx_inj hxeq)
  · intro j
    have hrew : ((Finset.univ.sum fun i : Fin a ↦ eps i * w j i + c0 i : ℤ) : ZMod b) =
        ((Finset.univ.sum fun i : Fin a ↦ eps i * lam (pool i) : ℤ) : ZMod b) * (j.val : ZMod b) +
        (Finset.univ.sum fun i : Fin a ↦
          (eps i : ZMod b) * (if pool i = r₀ then δ else 0)) + K := by
      push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hw_cast j i]; ring
    rw [hrew]
    have hslope : (Finset.univ.sum fun i : Fin a ↦ eps i * lam (pool i)) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pool) (t := Finset.Icc 1 s)
        (fun i _ ↦ hpool_range i)]
      have hfib : (Finset.Icc 1 s).sum (fun r ↦ (F r).sum (fun i ↦ eps i * lam (pool i))) =
          (Finset.Icc 1 s).sum (fun r ↦ lam r * E r) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2],
            ← Finset.sum_mul, mul_comm]
      rw [hfib, show Finset.Icc 1 s = insert s (Finset.Ico 1 s) by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), hlam_s, one_mul]
      exact hlam_sum
    have hδ_term : (Finset.univ.sum fun i : Fin a ↦
        (eps i : ZMod b) * (if pool i = r₀ then δ else 0)) = (E r₀ : ZMod b) * δ := by
      rw [show (E r₀ : ZMod b) = (F r₀).sum (fun i ↦ (eps i : ZMod b)) by
          dsimp only [E]; push_cast; rfl,
        Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hEr₀_sq : (E r₀ : ZMod b) * (E r₀ : ZMod b) = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hr₀_prop.2 with h | h <;> simp [h]
    rw [hslope, Int.cast_zero, zero_mul, zero_add, hδ_term,
      show (E r₀ : ZMod b) * δ + K = 1 by dsimp only [δ]; rw [← mul_assoc, hEr₀_sq, one_mul]; ring]
    exact isUnit_one

/-! ### Main Theorem -/

/-- **Alspach–Gavlas odd-cycle decomposition in the base range `5 ≤ m < n < 3 * m`**:
for every finite vertex type `V` of odd cardinality `n` and every odd integer `m` satisfying
`5 ≤ m < n < 3 * m` and `m ∣ n * (n - 1) / 2`, the complete graph `completeGraph V` admits a
`C_m`-decomposition. -/
theorem odd_cycle_decomp_base_range {V : Type*} [Fintype V] {m : ℕ}
    (hm_odd : Odd m) (hn_odd : Odd (Fintype.card V))
    (hm5 : 5 ≤ m) (hmn : m < Fintype.card V) (hlt : Fintype.card V < 3 * m)
    (hdvd : m ∣ Fintype.card V * (Fintype.card V - 1) / 2) :
    (completeGraph V).HasHDecomposition (cycleGraph m) := by
  set n := Fintype.card V
  by_cases h2m1 : n = 2 * m + 1
  · exact odd_cycle_decomp_two_mul_add_one hm_odd (by omega) h2m1
  set a := Nat.gcd m n
  set b := m / a
  set h := (n - 1) / 2
  set q := n / a
  have hn_eq : n = 2 * h + 1 := by obtain ⟨k, hk⟩ := hn_odd; omega
  have ha_dvd_m : a ∣ m := Nat.gcd_dvd_left m n
  have ha_dvd_n : a ∣ n := Nat.gcd_dvd_right m n
  have hab : a * b = m := Nat.mul_div_cancel' ha_dvd_m
  have haq : a * q = n := Nat.mul_div_cancel' ha_dvd_n
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_m (by omega)
  have ha_odd : Odd a := hm_odd.of_dvd_nat ha_dvd_m
  have hb_odd : Odd b := hm_odd.of_dvd_nat ⟨a, by rw [mul_comm, hab]⟩
  have hq_odd : Odd q := hn_odd.of_dvd_nat ⟨a, by rw [mul_comm, haq]⟩
  have hcop_bq : Nat.Coprime b q := by
    have hgcd : Nat.gcd m n = a * Nat.gcd b q := by rw [← hab, ← haq, Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left ha_pos (show a * Nat.gcd b q = a * 1 by omega)
  have hnh : n * (n - 1) / 2 = n * h := by
    rw [show n - 1 = 2 * h by omega, ← mul_assoc, mul_comm n 2, mul_assoc,
      Nat.mul_div_right _ (by omega)]
  rw [hnh] at hdvd
  have hb_dvd_h : b ∣ h := by
    refine hcop_bq.dvd_of_dvd_mul_left ?_
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, Nat.eq_of_mul_eq_mul_left ha_pos ?_⟩
    calc a * (q * h) = a * q * h := by ring
      _ = n * h := by rw [haq]
      _ = m * t := ht
      _ = a * b * t := by rw [hab]
      _ = a * (b * t) := by ring
  set s := h / b
  have hbs : b * s = h := Nat.mul_div_cancel' hb_dvd_h
  have ha3 : 3 ≤ a := by
    by_contra hlt3
    have ha1 : a = 1 := by obtain ⟨k, hk⟩ := ha_odd; omega
    have hbm : b = m := by rw [ha1, one_mul] at hab; exact hab
    rcases (hbm ▸ hb_dvd_h : m ∣ h) with ⟨t, ht⟩
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ by rw [ht0, mul_zero] at ht; omega
    have ht2 : t < 2 := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [← ht]; omega)
    have ht1 : t = 1 := by omega
    rw [ht1, mul_one] at ht; omega
  have hb3 : 3 ≤ b := by
    by_contra hlt3
    have hb1 : b = 1 := by obtain ⟨k, hk⟩ := hb_odd; omega
    have ham : a = m := by rw [hb1, mul_one] at hab; exact hab
    rcases (ham ▸ ha_dvd_n : m ∣ n) with ⟨t, ht⟩
    have ht1 : 1 < t := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [mul_one, ← ht]; exact hmn)
    have ht3 : t < 3 := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [← ht, mul_comm]; exact hlt)
    have ht2 : t = 2 := by omega
    rw [ht2] at ht; obtain ⟨_, _⟩ := hn_odd; omega
  have hqb : b < q := Nat.lt_of_mul_lt_mul_left (a := a) (by rw [hab, haq]; exact hmn)
  have hq3b : q < 3 * b := Nat.lt_of_mul_lt_mul_left (a := a) (by
    rw [haq, ← mul_assoc, mul_comm a 3, mul_assoc, hab]; exact hlt)
  set p := (q - b) / 2
  have h2p_eq : 2 * p = q - b := by
    obtain ⟨k1, hk1⟩ := hq_odd; obtain ⟨k2, hk2⟩ := hb_odd; omega
  have hp1 : 1 ≤ p := by omega
  have hpb : p < b := by omega
  have h2s_gt_a : a + 1 ≤ 2 * s := by
    have hmul : b * a ≤ b * (2 * s) := by
      rw [mul_comm b a, hab, ← mul_assoc, mul_comm b 2, mul_assoc, hbs]; omega
    have hle : a ≤ 2 * s := Nat.le_of_mul_le_mul_left hmul (by omega)
    obtain ⟨k, hk⟩ := ha_odd; omega
  have hnm : 2 * a * p = n - m := by
    calc 2 * a * p = a * (2 * p) := by ring
      _ = a * (q - b) := by rw [h2p_eq]
      _ = a * q - a * b := Nat.mul_sub_left_distrib a q b
      _ = n - m := by rw [haq, hab]
  have hrel : 2 * a * p = b * (2 * s - a) + 1 := by
    have h2 : b * (2 * s - a) = 2 * (b * s) - a * b := by
      rw [Nat.mul_sub_left_distrib, mul_comm b a]; ring_nf
    have : 2 * (b * s) = n - 1 := by rw [hbs]; omega
    omega
  have hs_ne_a : s ≠ a := fun hsa ↦ by
    have hrel' : 2 * a * p = b * a + 1 := by
      rw [hsa, show 2 * a - a = a by omega] at hrel; exact hrel
    have hmul : a * b ≤ a * (2 * p) := by
      rw [mul_comm a b, show a * (2 * p) = 2 * a * p by ring]; omega
    have hge : b ≤ 2 * p := Nat.le_of_mul_le_mul_left hmul ha_pos
    have h1 : a * (2 * p - b) = 1 := by
      have : a * (2 * p - b) + a * b = a * (2 * p) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hge]
      rw [mul_comm a b, show a * (2 * p) = 2 * a * p by ring] at this
      omega
    have : a ≤ 1 := Nat.le_of_dvd one_pos ⟨2 * p - b, h1.symm⟩; omega
  have hs_small : s ≤ a - 1 → 2 * p ≤ b - 1 := fun hsle ↦ by
    have h1 : b * (2 * s - a) ≤ b * (a - 2) := Nat.mul_le_mul_left b (by omega)
    have h2 : a * (2 * p) < a * b := by
      have h3 : b * (a - 2) + 1 < b * a := by
        have hba : b * (a - 2) + b * 2 = b * a := by
          rw [← Nat.mul_add, show a - 2 + 2 = a by omega]
        omega
      rw [mul_comm b a] at h3
      calc a * (2 * p) = 2 * a * p := by ring
        _ = b * (2 * s - a) + 1 := hrel
        _ ≤ b * (a - 2) + 1 := Nat.add_le_add_right h1 1
        _ < a * b := h3
    have h3 : 2 * p < b := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hh2 : 2 ≤ h := by
    calc 2 ≤ 3 * 2 := by omega
      _ ≤ b * s := Nat.mul_le_mul hb3 (by omega)
      _ = h := hbs
  have hm3 : 3 ≤ m := by omega
  have hmlt : (m - 3) / 2 ≤ h - 1 := by omega
  have hap : a * p = h - 1 - (m - 3) / 2 := by
    have h2ap : 2 * (a * p) = n - m := by rw [← mul_assoc]; exact hnm
    obtain ⟨k, hk⟩ := hm_odd; omega
  have : NeZero (2 * h) := ⟨by omega⟩
  have hcard' : Fintype.card (Option (ZMod (2 * h))) = Fintype.card V := by
    rw [Fintype.card_option, ZMod.card]; omega
  let eG : completeGraph (Option (ZMod (2 * h))) ≃g completeGraph V :=
    Iso.completeGraph (Fintype.equivOfCardEq hcard')
  suffices hdecomp : (completeGraph (Option (ZMod (2 * h)))).HasHDecomposition (cycleGraph m) from
    hdecomp.congr eG Iso.refl
  by_cases hM_eq : 2 * s = a + 1
  · by_cases hmod3 : a % 4 = 3
    · exact odd_base_case2 hm_odd hb_odd hh2 ha3 hb3 hmod3 hM_eq hab hbs hap hm3 hmlt
        (hs_small (by omega))
    · have hmod1 : a % 4 = 1 := by obtain ⟨k, hk⟩ := ha_odd; omega
      have h3p : 3 * p < b := by
        have h2ap : 2 * a * p = b + 1 := by rw [hM_eq, show a + 1 - a = 1 by omega] at hrel; omega
        have h10p : 10 * p ≤ 2 * a * p := by
          rw [show 10 * p = 2 * 5 * p by ring]
          exact Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (by omega))
        omega
      exact odd_base_case3 hm_odd hb_odd hh2 (by omega) hb3 hmod1 hM_eq hab hbs hap hm3 hmlt
        hp1 h3p
  · have hM3 : a + 3 ≤ 2 * s := by obtain ⟨k, hk⟩ := ha_odd; omega
    by_cases hcase1 : a % 4 = 1 ∧ s = a + 1
    · exact odd_base_case1 hm_odd hb_odd hh2 (by omega) hb3 hcase1.1 hcase1.2 hab hbs hap
        hm3 hmlt hpb hrel
    · exact odd_base_case4 hm_odd ha_odd hb_odd hh2 ha3 hb3 hM3 hs_ne_a
        (fun hm hs' ↦ hcase1 ⟨hm, hs'⟩) hab hbs hap hm3 hmlt hpb hs_small

end PaperLib.SimpleGraph

end
