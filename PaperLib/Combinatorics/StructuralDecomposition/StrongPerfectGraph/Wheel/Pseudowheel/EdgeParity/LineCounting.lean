/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Lemma

/-!
# The counting step as arithmetic

This file has no graph theory. Think of `0, …, N - 1` as the positions of a path, and of `c k` as
saying that position `k` is `Y`-complete. A line is a stretch between consecutive marked positions
or ends. From parity facts about lines, the number of consecutive marked pairs has the same parity
as the number of marked ends.

## Main results

* `line_count_parity`: the parity of the marked pairs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The number of `Y`-complete edges `{k, k+1}` with `i ≤ k < N - 1`. -/
private def yFrom (N : ℕ) (c : ℕ → Prop) [DecidablePred c] (i : ℕ) : ℕ :=
  ((Finset.Ico i (N - 1)).filter (fun k => c k ∧ c (k + 1))).card

/-- Left boundary correction: `1` exactly when `i` is the left end of the path and that end
is not `Y`-complete. -/
private def zL (c : ℕ → Prop) [DecidablePred c] (i : ℕ) : ℕ :=
  if i = 0 ∧ ¬ c 0 then 1 else 0

/-- Right boundary correction: `1` exactly when `i` is not itself the right end of the path
and that right end is not `Y`-complete. -/
private def zR (N : ℕ) (c : ℕ → Prop) [DecidablePred c] (i : ℕ) : ℕ :=
  if i = N - 1 then 0 else if c (N - 1) then 0 else 1

/-- Splitting the edge count at an intermediate index. -/
private lemma split_count (N : ℕ) (c : ℕ → Prop) [DecidablePred c] {i j : ℕ}
    (hij : i ≤ j) (hjN : j ≤ N - 1) :
    yFrom N c i
      = ((Finset.Ico i j).filter (fun k => c k ∧ c (k + 1))).card + yFrom N c j := by
  unfold yFrom
  rw [← Finset.Ico_union_Ico_eq_Ico hij hjN, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive i j (N - 1)))]

/-- Inside a line there is at most one `Y`-complete edge, and there is one exactly when the
line has length `1` and both its ends are `Y`-complete. -/
private lemma near_count (c : ℕ → Prop) [DecidablePred c] {i j : ℕ}
    (hnone : ∀ k, i < k → k < j → ¬ c k) :
    ((Finset.Ico i j).filter (fun k => c k ∧ c (k + 1))).card
      = if j = i + 1 ∧ c i ∧ c j then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hj, hci, hcj⟩ := h
    rw [hj] at hcj ⊢
    simp [Nat.Ico_succ_singleton, Finset.filter_singleton, hci, hcj]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk hck
    rw [Finset.mem_Ico] at hk
    by_cases hki : i < k
    · exact hnone k hki hk.2 hck.1
    · have hke : k = i := by omega
      rw [hke] at hck
      have hj1 : j = i + 1 := by
        by_contra hne
        exact hnone (i + 1) (by omega) (by omega) hck.2
      exact h ⟨hj1, hck.1, by rw [hj1]; exact hck.2⟩

/-- A predicate holding at two or more indices in `range N` cannot be concentrated at a single
index. -/
private lemma not_all_eq_of_two_le (N : ℕ) (c : ℕ → Prop) [DecidablePred c]
    (h2 : 2 ≤ ((Finset.range N).filter c).card) (a : ℕ)
    (hsub : ∀ x ∈ (Finset.range N).filter c, x = a) : False := by
  have hsub' : ((Finset.range N).filter c) ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (hsub x hx)
  have hcard := Finset.card_le_card hsub'
  rw [Finset.card_singleton] at hcard
  omega

/-- Inductive step of `key` when the next marked point or end is the right endpoint `N - 1`. -/
private lemma key_step_at_end (N : ℕ) (c : ℕ → Prop) [DecidablePred c]
    (h2 : 2 ≤ ((Finset.range N).filter c).card)
    (hEven : ∀ i j : ℕ, i + 2 ≤ j → j ≤ N - 1 →
        (∀ k, i < k → k < j → ¬ c k) → c i → c j → Even (j - i))
    (hOddR : ∀ i : ℕ, 0 < i → i + 2 ≤ N - 1 →
        (∀ k, i < k → k < N - 1 → ¬ c k) → c i → ¬ c (N - 1) → Odd (N - 1 - i))
    {i j : ℕ} (hiN : i ≠ N - 1) (hij : i < j) (hjN : j ≤ N - 1) (hjE : j = N - 1)
    (hT : i = 0 ∨ c i ∨ i = N - 1) (hnone : ∀ k, i < k → k < j → ¬ c k)
    (hsplit : yFrom N c i =
        ((Finset.Ico i j).filter (fun k => c k ∧ c (k + 1))).card + yFrom N c j)
    (hnear : ((Finset.Ico i j).filter (fun k => c k ∧ c (k + 1))).card =
        if j = i + 1 ∧ c i ∧ c j then 1 else 0)
    (hIH : (N - 1 - j) % 2 = (yFrom N c j + zL c j + zR N c j) % 2)
    (hzLj : zL c j = 0) :
    (N - 1 - i) % 2 = (yFrom N c i + zL c i + zR N c i) % 2 := by
  have hzRj : zR N c j = 0 := by unfold zR; rw [ite_eq_left hjE]
  have hzRi : zR N c i = if c (N - 1) then 0 else 1 := by unfold zR; rw [ite_eq_right hiN]
  by_cases hci : c i
  · have hzLi : zL c i = 0 := by
      unfold zL; rw [ite_eq_right (by rintro ⟨h1, hn⟩; rw [h1] at hci; exact hn hci)]
    by_cases hcN : c (N - 1)
    · have hcj : c j := by rw [hjE]; exact hcN
      have hzRi' : zR N c i = 0 := by rw [hzRi, ite_eq_left hcN]
      by_cases hj1 : j = i + 1
      · rw [ite_eq_left ⟨hj1, hci, hcj⟩] at hnear; omega
      · have hev : (j - i) % 2 = 0 := Nat.even_iff.mp (hEven i j (by omega) hjN hnone hci hcj)
        rw [ite_eq_right (by rintro ⟨h1, -, -⟩; exact hj1 h1)] at hnear; omega
    · have hncj : ¬ c j := by rw [hjE]; exact hcN
      have hzRi' : zR N c i = 1 := by rw [hzRi, ite_eq_right hcN]
      rw [ite_eq_right (by rintro ⟨-, -, h1⟩; exact hncj h1)] at hnear
      have hodd : (N - 1 - i) % 2 = 1 := by
        by_cases hj1 : j = i + 1
        · omega
        · by_cases hi0 : i = 0
          · exfalso
            refine not_all_eq_of_two_le N c h2 0 fun x hx => ?_
            rw [Finset.mem_filter, Finset.mem_range] at hx
            by_contra hx0
            rcases lt_trichotomy x (N - 1) with h | h | h
            · exact hnone x (by omega) (by omega) hx.2
            · exact hcN (by rw [← h]; exact hx.2)
            · omega
          · exact Nat.odd_iff.mp
              (hOddR i (by omega) (by omega) (fun k hk1 hk2 => hnone k hk1 (by omega)) hci hcN)
      omega
  · exfalso
    have hi0 : i = 0 := by
      rcases hT with h | h | h
      · exact h
      · exact absurd h hci
      · omega
    have hc0 : ¬ c 0 := by rw [hi0] at hci; exact hci
    refine not_all_eq_of_two_le N c h2 (N - 1) fun x hx => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hx
    by_contra hxn
    rcases Nat.eq_zero_or_pos x with h | h
    · exact hc0 (by rw [← h]; exact hx.2)
    · exact hnone x (by omega) (by omega) hx.2

/-- Inductive step of `key` when the next marked point `j` lies strictly before `N - 1`. -/
private lemma key_step_interior (N : ℕ) (c : ℕ → Prop) [DecidablePred c]
    (hEven : ∀ i j : ℕ, i + 2 ≤ j → j ≤ N - 1 →
        (∀ k, i < k → k < j → ¬ c k) → c i → c j → Even (j - i))
    (hOddL : ∀ j : ℕ, 2 ≤ j → j ≤ N - 1 →
        (∀ k, 0 < k → k < j → ¬ c k) → ¬ c 0 → c j → Odd j)
    {i j : ℕ} (hiN : i ≠ N - 1) (hij : i < j) (hjN : j ≤ N - 1) (hjE : j ≠ N - 1)
    (hT : i = 0 ∨ c i ∨ i = N - 1) (hcj : c j) (hnone : ∀ k, i < k → k < j → ¬ c k)
    (hsplit : yFrom N c i =
        ((Finset.Ico i j).filter (fun k => c k ∧ c (k + 1))).card + yFrom N c j)
    (hnear : ((Finset.Ico i j).filter (fun k => c k ∧ c (k + 1))).card =
        if j = i + 1 ∧ c i ∧ c j then 1 else 0)
    (hIH : (N - 1 - j) % 2 = (yFrom N c j + zL c j + zR N c j) % 2)
    (hzLj : zL c j = 0) :
    (N - 1 - i) % 2 = (yFrom N c i + zL c i + zR N c i) % 2 := by
  have hzR_eq : zR N c i = zR N c j := by unfold zR; rw [ite_eq_right hiN, ite_eq_right hjE]
  by_cases hci : c i
  · have hzLi : zL c i = 0 := by
      unfold zL; rw [ite_eq_right (by rintro ⟨h1, hn⟩; rw [h1] at hci; exact hn hci)]
    by_cases hj1 : j = i + 1
    · rw [ite_eq_left ⟨hj1, hci, hcj⟩] at hnear; omega
    · have hev : (j - i) % 2 = 0 := Nat.even_iff.mp (hEven i j (by omega) hjN hnone hci hcj)
      rw [ite_eq_right (by rintro ⟨h1, -, -⟩; exact hj1 h1)] at hnear; omega
  · have hi0 : i = 0 := by
      rcases hT with h | h | h
      · exact h
      · exact absurd h hci
      · omega
    have hc0 : ¬ c 0 := by rw [hi0] at hci; exact hci
    have hzLi : zL c i = 1 := by unfold zL; rw [ite_eq_left ⟨hi0, hc0⟩]
    rw [ite_eq_right (by rintro ⟨-, h1, -⟩; exact hci h1)] at hnear
    have hodd : (j - i) % 2 = 1 := by
      by_cases hj1 : j = i + 1
      · omega
      · have hoj := hOddL j (by omega) hjN (fun k hk1 hk2 => hnone k (by omega) hk2) hc0 hcj
        rw [Nat.odd_iff] at hoj; omega
    omega

/-- The induction from the right along the marked points and ends. The extra argument `m` is an
upper bound for `N - 1 - i`. -/
private lemma key (N : ℕ) (c : ℕ → Prop) [DecidablePred c] (hN : 5 ≤ N)
    (h2 : 2 ≤ ((Finset.range N).filter c).card)
    (hEven : ∀ i j : ℕ, i + 2 ≤ j → j ≤ N - 1 →
        (∀ k, i < k → k < j → ¬ c k) → c i → c j → Even (j - i))
    (hOddL : ∀ j : ℕ, 2 ≤ j → j ≤ N - 1 →
        (∀ k, 0 < k → k < j → ¬ c k) → ¬ c 0 → c j → Odd j)
    (hOddR : ∀ i : ℕ, 0 < i → i + 2 ≤ N - 1 →
        (∀ k, i < k → k < N - 1 → ¬ c k) → c i → ¬ c (N - 1) → Odd (N - 1 - i)) :
    ∀ m i : ℕ, N - 1 - i ≤ m → i ≤ N - 1 → (i = 0 ∨ c i ∨ i = N - 1) →
      (N - 1 - i) % 2 = (yFrom N c i + zL c i + zR N c i) % 2 := by
  have hend : ∀ i : ℕ, i = N - 1 →
      (N - 1 - i) % 2 = (yFrom N c i + zL c i + zR N c i) % 2 := by
    intro i hi; subst hi
    have h1 : yFrom N c (N - 1) = 0 := by
      unfold yFrom; rw [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
    have h3 : zL c (N - 1) = 0 := by unfold zL; rw [ite_eq_right (by rintro ⟨h, -⟩; omega)]
    have h4 : zR N c (N - 1) = 0 := by unfold zR; rw [ite_eq_left rfl]
    omega
  intro m
  induction m with
  | zero => intro i hm hi _; exact hend i (by omega)
  | succ m ih =>
    intro i hm hi hT
    by_cases hiN : i = N - 1
    · exact hend i hiN
    have hilt : i < N - 1 := by omega
    have hne : ((Finset.Ioc i (N - 1)).filter (fun k => c k ∨ k = N - 1)).Nonempty :=
      ⟨N - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hilt, le_rfl⟩, Or.inr rfl⟩⟩
    obtain ⟨j, hjmem, hjmin⟩ :
        ∃ j, j ∈ ((Finset.Ioc i (N - 1)).filter (fun k => c k ∨ k = N - 1)) ∧
          ∀ k ∈ ((Finset.Ioc i (N - 1)).filter (fun k => c k ∨ k = N - 1)), j ≤ k :=
      ⟨_, Finset.min'_mem _ hne, fun k hk => Finset.min'_le _ k hk⟩
    rw [Finset.mem_filter, Finset.mem_Ioc] at hjmem
    obtain ⟨⟨hij, hjN⟩, hjc⟩ := hjmem
    have hnone : ∀ k, i < k → k < j → ¬ c k := by
      intro k hk1 hk2 hck
      have hle := hjmin k (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk1, by omega⟩, Or.inl hck⟩)
      omega
    have hsplit := split_count N c (le_of_lt hij) hjN
    have hnear := near_count c hnone
    have hIH := ih j (by omega) hjN (Or.inr hjc)
    have hzLj : zL c j = 0 := by unfold zL; rw [ite_eq_right (by rintro ⟨h, -⟩; omega)]
    by_cases hjE : j = N - 1
    · exact key_step_at_end N c h2 hEven hOddR hiN hij hjN hjE hT hnone hsplit hnear hIH hzLj
    · have hcj : c j := hjc.resolve_right hjE
      exact key_step_interior N c hEven hOddL hiN hij hjN hjE hT hcj hnone hsplit hnear hIH hzLj

/-- Let `N ≥ 5` with `N - 1` even, and let `c` mark at least two of the positions `0, …, N - 1`.
Suppose every stretch of length at least two between marked positions with no marked position inside
has even length. Suppose also that a stretch from an unmarked end to the nearest marked position,
with another marked position beyond it, has odd length. Then the number of `k` such that `k` and `k
+ 1` are both marked has the same parity as the number of marked ends. -/
theorem line_count_parity
    (N : ℕ) (hN : 5 ≤ N) (c : ℕ → Prop) [DecidablePred c]
    (hNeven : Even (N - 1))
    (h2 : 2 ≤ ((Finset.range N).filter c).card)
    (hEven : ∀ i j : ℕ, i + 2 ≤ j → j ≤ N - 1 →
        (∀ k, i < k → k < j → ¬ c k) → c i → c j → Even (j - i))
    (hOddL : ∀ j : ℕ, 2 ≤ j → j ≤ N - 1 →
        (∀ k, 0 < k → k < j → ¬ c k) → ¬ c 0 → c j → Odd j)
    (hOddR : ∀ i : ℕ, 0 < i → i + 2 ≤ N - 1 →
        (∀ k, i < k → k < N - 1 → ¬ c k) → c i → ¬ c (N - 1) → Odd (N - 1 - i)) :
    ((Finset.range (N - 1)).filter (fun k => c k ∧ c (k + 1))).card % 2
      = ((if c 0 then 1 else 0) + (if c (N - 1) then 1 else 0)) % 2 := by
  have hk := key N c hN h2 hEven hOddL hOddR (N - 1) 0 (by omega) (by omega) (Or.inl rfl)
  have hy : yFrom N c 0 = ((Finset.range (N - 1)).filter (fun k => c k ∧ c (k + 1))).card := by
    unfold yFrom
    rw [Finset.range_eq_Ico]
  have hzL0 : zL c 0 = if c 0 then 0 else 1 := by
    unfold zL
    by_cases h : c 0
    · rw [ite_eq_right (by rintro ⟨-, hn⟩; exact hn h), ite_eq_left h]
    · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_right h]
  have hzR0 : zR N c 0 = if c (N - 1) then 0 else 1 := by
    unfold zR
    rw [ite_eq_right (by omega : ¬ (0 = N - 1))]
  rw [Nat.even_iff] at hNeven
  rw [hy, hzL0, hzR0] at hk
  split_ifs at hk ⊢ <;> omega

end PaperLib.PerfectGraph
