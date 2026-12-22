/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Iterative Integer Token Splitting and Quadratic Energy Contraction

This module develops deterministic integer token-splitting arithmetic and quadratic sum-of-squares
energy inequalities under standard Lean axioms inside `namespace Optimization` for quantized
mass-splitting consensus protocols:

- **Iterative token-splitting loop**: `Optimization.balancedTokenLoop` and
  `Optimization.balancedToken`, emitting `z - 1` transmitted equal-part tokens `⌊y / z⌋` followed
  by the final retained token `⌈y / z⌉ = -⌊(-y) / z⌋`.
- **Length, mass conservation, and range identities**: `Optimization.length_balancedTokenLoop`,
  `Optimization.sum_balancedTokenLoop`, `Optimization.sum_range_balancedToken`, and
  `Optimization.sum_range_balancedToken_sq`.
- **Two-value containment and endpoint evaluations**: `Optimization.mem_balancedTokenLoop_bounds`,
  `Optimization.balancedToken_bounds`, `Optimization.balancedToken_zero_eq_fdiv`,
  `Optimization.balancedToken_last_eq_neg_fdiv_neg`, `Optimization.fdiv_le_neg_fdiv_neg`, and
  `Optimization.neg_fdiv_neg_le_fdiv_add_one`.
- **Quadratic sum-of-squares potential contraction and sharpness**:
  `Optimization.sum_sq_balancedTokenLoop_le`, `Optimization.sum_sq_balancedTokenLoop_add_two_le`,
  and `Optimization.sum_sq_balancedTokenLoop_unit_gap_witness` (among all `z`-element integer token
  lists summing to `y`, `balancedTokenLoop y z` minimizes the sum of squares, strictly decreases it
  by at least `2` whenever two incoming tokens differ by at least `2`, and preserves it when
  incoming tokens differ by at most `1`).

## Main declarations

- `Optimization.balancedTokenLoop`, `Optimization.balancedToken`, `Optimization.balancedToken_def`
- `Optimization.length_balancedTokenLoop`, `Optimization.sum_balancedTokenLoop`,
  `Optimization.sum_range_balancedToken`, `Optimization.sum_range_balancedToken_sq`
- `Optimization.mem_balancedTokenLoop_bounds`, `Optimization.balancedToken_bounds`
- `Optimization.balancedToken_zero_eq_fdiv`, `Optimization.balancedToken_last_eq_neg_fdiv_neg`,
  `Optimization.fdiv_le_neg_fdiv_neg`, `Optimization.neg_fdiv_neg_le_fdiv_add_one`
- `Optimization.sum_sq_balancedTokenLoop_nonneg`, `Optimization.sum_sq_balancedTokenLoop_le`,
  `Optimization.sum_sq_balancedTokenLoop_add_two_le`,
  `Optimization.sum_sq_balancedTokenLoop_unit_gap_witness`
- `Optimization.list_sum_ge_mul`, `Optimization.list_sum_le_mul`,
  `Optimization.list_sum_ge_mul_add_one_of_mem`, `Optimization.list_sum_le_mul_sub_one_of_mem`

## References

* Ruochen Wu, Xu Du, Mohammadreza Doostmohammadian, Karl H. Johansson, Apostolos I. Rikos,
  *Distributed Optimization with Nesterov Momentum and Finite-Time Quantized Averaging over
  Directed Networks: Extended Version*, arXiv:2604.16906 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace Optimization

section BalancedTokenSplit

/-- Iterative token-splitting loop: given integer mass `y` and positive weight `z`, emits `z - 1`
transmitted equal-part tokens `c = ⌊y / z⌋` followed by the final retained token. -/
def balancedTokenLoop : ℤ → ℕ → List ℤ
  | _, 0 => []
  | y, 1 => [y]
  | y, z + 2 =>
    let c := Int.fdiv y ((z + 2 : ℕ) : ℤ)
    c :: balancedTokenLoop (y - c) (z + 1)

/-- `k`-th token produced by `balancedTokenLoop y z` (`0 ≤ k < z - 1` transmitted; `k = z - 1`
retained). -/
def balancedToken (y : ℤ) (z k : ℕ) : ℤ :=
  (balancedTokenLoop y z).getD k 0

/-- Defining formula for `Optimization.balancedToken`. -/
theorem balancedToken_def (y : ℤ) (z k : ℕ) :
    balancedToken y z k = (balancedTokenLoop y z).getD k 0 := by
  rfl

/-- Empty token list at weight `0`. -/
@[simp, grind =]
theorem balancedTokenLoop_zero (y : ℤ) : balancedTokenLoop y 0 = [] := by
  rfl

/-- Singleton token list `[y]` at weight `1`. -/
@[simp, grind =]
theorem balancedTokenLoop_one (y : ℤ) : balancedTokenLoop y 1 = [y] := by
  rfl

/-- Two-token split `[⌊y / 2⌋, y - ⌊y / 2⌋]` at weight `2`. -/
@[simp]
theorem balancedTokenLoop_two (y : ℤ) :
    balancedTokenLoop y 2 = [Int.fdiv y 2, y - Int.fdiv y 2] := by
  rfl

/-- Evaluation of `balancedToken y 1 0`. -/
@[simp, grind =]
theorem balancedToken_one_zero (y : ℤ) : balancedToken y 1 0 = y := by
  rfl

/-- Recursive step equation for `Optimization.balancedTokenLoop` at weight `z + 2`. -/
theorem balancedTokenLoop_succ_succ (y : ℤ) (z : ℕ) :
    balancedTokenLoop y (z + 2) =
      Int.fdiv y ((z + 2 : ℕ) : ℤ) ::
        balancedTokenLoop (y - Int.fdiv y ((z + 2 : ℕ) : ℤ)) (z + 1) := by
  rfl

/-- Number of tokens emitted by `balancedTokenLoop y z` equals `z`. -/
theorem length_balancedTokenLoop (y : ℤ) (z : ℕ) :
    (balancedTokenLoop y z).length = z := by
  induction z using Nat.strong_induction_on generalizing y with
  | ind z ih =>
    rcases z with _ | _ | z
    · rfl
    · rfl
    · change (balancedTokenLoop y (z + 2)).length = z + 2
      rw [balancedTokenLoop_succ_succ, List.length_cons, ih (z + 1) (by omega)]

/-- Sum of all tokens emitted by `balancedTokenLoop y z` (`1 ≤ z`) equals `y`. -/
theorem sum_balancedTokenLoop (y : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    (balancedTokenLoop y z).sum = y := by
  induction z using Nat.strong_induction_on generalizing y with
  | ind z ih =>
    rcases z with _ | _ | z
    · omega
    · simp
    · change (balancedTokenLoop y (z + 2)).sum = y
      rw [balancedTokenLoop_succ_succ, List.sum_cons, ih (z + 1) (by omega) _ (by omega)]
      ring

/-- Finite-range sum of indexed tokens `balancedToken y z k` over `k < z` equals `y` for `1 ≤ z`. -/
theorem sum_range_balancedToken (y : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    ∑ k ∈ Finset.range z, balancedToken y z k = y := by
  induction z using Nat.strong_induction_on generalizing y with
  | ind z ih =>
    rcases z with _ | _ | z
    · omega
    · simp [balancedToken_def]
    · change ∑ k ∈ Finset.range (z + 2), balancedToken y (z + 2) k = y
      rw [Finset.sum_range_succ', add_comm]
      have htail :
          ∑ k ∈ Finset.range (z + 1), balancedToken y (z + 2) (k + 1) =
            ∑ k ∈ Finset.range (z + 1),
              balancedToken (y - Int.fdiv y ((z + 2 : ℕ) : ℤ)) (z + 1) k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [balancedToken_def, balancedTokenLoop_succ_succ]
        rfl
      have h0 : balancedToken y (z + 2) 0 = Int.fdiv y ((z + 2 : ℕ) : ℤ) := by
        rw [balancedToken_def, balancedTokenLoop_succ_succ]
        rfl
      rw [htail, h0, ih (z + 1) (by omega) (y - Int.fdiv y ((z + 2 : ℕ) : ℤ)) (by omega)]
      ring

/-- Finite-range sum of squared tokens `balancedToken y z k ^ 2` over `k < z` equals the squared
list sum of `balancedTokenLoop y z` for `1 ≤ z`. -/
theorem sum_range_balancedToken_sq (y : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    ∑ k ∈ Finset.range z, balancedToken y z k ^ 2 =
      ((balancedTokenLoop y z).map (fun u ↦ u ^ 2)).sum := by
  induction z using Nat.strong_induction_on generalizing y with
  | ind z ih =>
    rcases z with _ | _ | z
    · omega
    · simp [balancedToken_def]
    · change ∑ k ∈ Finset.range (z + 2), balancedToken y (z + 2) k ^ 2 =
        ((balancedTokenLoop y (z + 2)).map (fun u ↦ u ^ 2)).sum
      rw [Finset.sum_range_succ', balancedTokenLoop_succ_succ, List.map_cons, List.sum_cons,
        add_comm]
      congr 1
      have ih' := ih (z + 1) (by omega) (y - Int.fdiv y ((z + 2 : ℕ) : ℤ)) (by omega)
      simpa [balancedToken_def, balancedTokenLoop_succ_succ] using ih'

private theorem mem_balancedTokenLoop_aux (y : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    ∀ u ∈ balancedTokenLoop y z,
      Int.fdiv y (z : ℤ) ≤ u ∧
        (y % (z : ℤ) = 0 → u = Int.fdiv y (z : ℤ)) ∧
        u ≤ Int.fdiv y (z : ℤ) + 1 := by
  induction z using Nat.strong_induction_on generalizing y with
  | ind z ih =>
    rcases z with _ | _ | z
    · omega
    · intro u hu
      change u ∈ [y] at hu
      rw [List.mem_singleton] at hu
      subst hu
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Nat.cast_one, Int.ediv_one, Int.emod_one]
      exact ⟨le_rfl, fun _ ↦ rfl, by omega⟩
    · have hm_pos : (0 : ℤ) < ((z + 2 : ℕ) : ℤ) := by positivity
      set q : ℤ := Int.fdiv y ((z + 2 : ℕ) : ℤ)
      set r : ℤ := y % ((z + 2 : ℕ) : ℤ)
      have hq_eq : q = y / ((z + 2 : ℕ) : ℤ) := Int.fdiv_eq_ediv_of_nonneg y hm_pos.le
      have hdiv : ((z + 2 : ℕ) : ℤ) * q + r = y := by
        rw [hq_eq]
        exact Int.mul_ediv_add_emod y ((z + 2 : ℕ) : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg y hm_pos.ne'
      have hr_lt : r < ((z + 2 : ℕ) : ℤ) := Int.emod_lt_of_pos y hm_pos
      intro u hu
      change u ∈ balancedTokenLoop y (z + 2) at hu
      rw [balancedTokenLoop_succ_succ] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu_tail
      · refine ⟨le_rfl, fun _ ↦ rfl, by omega⟩
      · have ih_tail := ih (z + 1) (by omega) (y - q) (by omega) u hu_tail
        have hm1_pos : (0 : ℤ) < ((z + 1 : ℕ) : ℤ) := by positivity
        have hlt_or_eq : r < ((z + 1 : ℕ) : ℤ) ∨ r = ((z + 1 : ℕ) : ℤ) := by
          have : r ≤ ((z + 1 : ℕ) : ℤ) := by
            push_cast at hr_lt ⊢
            omega
          exact lt_or_eq_of_le this
        rcases hlt_or_eq with hr_lt' | hr_eq
        · have hy'_eq : y - q = ((z + 1 : ℕ) : ℤ) * q + r := by
            push_cast at hdiv ⊢
            linarith
          have hq' : Int.fdiv (y - q) ((z + 1 : ℕ) : ℤ) = q := by
            rw [Int.fdiv_eq_ediv_of_nonneg _ hm1_pos.le, hy'_eq,
              Int.mul_add_ediv_left _ _ hm1_pos.ne',
              Int.ediv_eq_zero_of_lt hr0 hr_lt', add_zero]
          have hr' : (y - q) % ((z + 1 : ℕ) : ℤ) = r := by
            rw [hy'_eq, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hr_lt']
          rw [hq', hr'] at ih_tail
          exact ⟨ih_tail.1, fun hr0_eq ↦ ih_tail.2.1 hr0_eq, ih_tail.2.2⟩
        · have hy'_eq : y - q = ((z + 1 : ℕ) : ℤ) * (q + 1) := by
            push_cast at hdiv hr_eq ⊢
            linarith
          have hq' : Int.fdiv (y - q) ((z + 1 : ℕ) : ℤ) = q + 1 := by
            rw [Int.fdiv_eq_ediv_of_nonneg _ hm1_pos.le, hy'_eq,
              Int.mul_ediv_cancel_left _ hm1_pos.ne']
          have hr' : (y - q) % ((z + 1 : ℕ) : ℤ) = 0 := by
            rw [hy'_eq, Int.mul_emod_right]
          rw [hq', hr'] at ih_tail
          have hu_eq : u = q + 1 := ih_tail.2.1 rfl
          subst hu_eq
          refine ⟨by omega, fun hr0_eq ↦ by omega, le_rfl⟩

/-- Every token emitted or retained by `balancedTokenLoop y z` (`1 ≤ z`) lies in
`{Int.fdiv y z, Int.fdiv y z + 1}`. -/
theorem mem_balancedTokenLoop_bounds (y : ℤ) {z : ℕ} (hz : 1 ≤ z)
    {u : ℤ} (hu : u ∈ balancedTokenLoop y z) :
    u = Int.fdiv y (z : ℤ) ∨ u = Int.fdiv y (z : ℤ) + 1 := by
  have hb := mem_balancedTokenLoop_aux y hz u hu
  omega

/-- Every indexed token `balancedToken y z k` (`k < z`, `1 ≤ z`) lies in
`{Int.fdiv y z, Int.fdiv y z + 1}`. -/
theorem balancedToken_bounds (y : ℤ) {z : ℕ} (hz : 1 ≤ z) {k : ℕ} (hk : k < z) :
    balancedToken y z k = Int.fdiv y (z : ℤ) ∨
      balancedToken y z k = Int.fdiv y (z : ℤ) + 1 := by
  have hk_len : k < (balancedTokenLoop y z).length := by
    rw [length_balancedTokenLoop]
    exact hk
  rw [balancedToken_def, List.getD_eq_getElem _ _ hk_len]
  exact mem_balancedTokenLoop_bounds y hz (List.getElem_mem hk_len)

/-- Lower floor bound `Int.fdiv y z ≤ balancedToken y z k` for every `k < z` (`1 ≤ z`). -/
theorem fdiv_le_balancedToken (y : ℤ) {z k : ℕ} (hz : 1 ≤ z) (hk : k < z) :
    Int.fdiv y (z : ℤ) ≤ balancedToken y z k := by
  have hk_len : k < (balancedTokenLoop y z).length := by
    rw [length_balancedTokenLoop]
    exact hk
  rw [balancedToken_def, List.getD_eq_getElem _ _ hk_len]
  exact (mem_balancedTokenLoop_aux y hz _ (List.getElem_mem hk_len)).1

/-- Upper ceiling bound `balancedToken y z k ≤ -Int.fdiv (-y) z` for every `k < z` (`1 ≤ z`). -/
theorem balancedToken_le_neg_fdiv_neg (y : ℤ) {z k : ℕ} (hz : 1 ≤ z) (hk : k < z) :
    balancedToken y z k ≤ -Int.fdiv (-y) (z : ℤ) := by
  have hk_len : k < (balancedTokenLoop y z).length := by
    rw [length_balancedTokenLoop]
    exact hk
  have hmem : balancedToken y z k ∈ balancedTokenLoop y z := by
    rw [balancedToken_def, List.getD_eq_getElem _ _ hk_len]
    exact List.getElem_mem hk_len
  have haux := mem_balancedTokenLoop_aux y hz _ hmem
  have hz_pos : (0 : ℤ) < (z : ℤ) := by positivity
  set q : ℤ := Int.fdiv y (z : ℤ)
  set r : ℤ := y % (z : ℤ)
  have hq_eq : q = y / (z : ℤ) := Int.fdiv_eq_ediv_of_nonneg y hz_pos.le
  have hdiv : (z : ℤ) * q + r = y := by
    rw [hq_eq]
    exact Int.mul_ediv_add_emod y (z : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg y hz_pos.ne'
  have hr_lt : r < (z : ℤ) := Int.emod_lt_of_pos y hz_pos
  rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
  · have hu_eq : balancedToken y z k = q := haux.2.1 hr_zero.symm
    have hy_neg : -y = (z : ℤ) * (-q) := by linarith
    have hneg : Int.fdiv (-y) (z : ℤ) = -q := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hz_pos.le, hy_neg,
        Int.mul_ediv_cancel_left _ hz_pos.ne']
    omega
  · have hy_neg : -y = (z : ℤ) * (-(q + 1)) + ((z : ℤ) - r) := by linarith
    have hneg : Int.fdiv (-y) (z : ℤ) = -(q + 1) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hz_pos.le, hy_neg,
        Int.mul_add_ediv_left _ _ hz_pos.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    omega

/-- The first transmitted token `balancedToken y z 0` (`2 ≤ z`) equals `Int.fdiv y z`. -/
theorem balancedToken_zero_eq_fdiv (y : ℤ) {z : ℕ} (hz : 2 ≤ z) :
    balancedToken y z 0 = Int.fdiv y (z : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = k + 2 := ⟨z - 2, by omega⟩
  rw [balancedToken_def, balancedTokenLoop_succ_succ]
  rfl

/-- The final retained token `balancedToken y z (z - 1)` (`1 ≤ z`) equals `-Int.fdiv (-y) z`. -/
theorem balancedToken_last_eq_neg_fdiv_neg (y : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    balancedToken y z (z - 1) = -Int.fdiv (-y) (z : ℤ) := by
  induction z using Nat.strong_induction_on generalizing y with
  | ind z ih =>
    rcases z with _ | _ | z
    · omega
    · simp [balancedToken_def]
    · have hm_pos : (0 : ℤ) < ((z + 2 : ℕ) : ℤ) := by positivity
      have hm1_pos : (0 : ℤ) < ((z + 1 : ℕ) : ℤ) := by positivity
      set q : ℤ := Int.fdiv y ((z + 2 : ℕ) : ℤ)
      set r : ℤ := y % ((z + 2 : ℕ) : ℤ)
      have hq_eq : q = y / ((z + 2 : ℕ) : ℤ) := Int.fdiv_eq_ediv_of_nonneg y hm_pos.le
      have hdiv : ((z + 2 : ℕ) : ℤ) * q + r = y := by
        rw [hq_eq]
        exact Int.mul_ediv_add_emod y ((z + 2 : ℕ) : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg y hm_pos.ne'
      have hr_lt : r < ((z + 2 : ℕ) : ℤ) := Int.emod_lt_of_pos y hm_pos
      have hlast :
          balancedToken y (z + 2) (z + 2 - 1) = balancedToken (y - q) (z + 1) z := by
        rw [balancedToken_def, balancedTokenLoop_succ_succ]
        rfl
      have ih' := ih (z + 1) (by omega) (y - q) (by omega)
      simp only [Nat.add_sub_cancel] at ih'
      change balancedToken y (z + 2) (z + 2 - 1) = -Int.fdiv (-y) ((z + 2 : ℕ) : ℤ)
      rw [hlast, ih']
      congr 1
      rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
      · have hy_neg : -y = ((z + 2 : ℕ) : ℤ) * (-q) := by linarith
        have hy'_neg : -(y - q) = ((z + 1 : ℕ) : ℤ) * (-q) := by
          push_cast at hdiv hr_zero ⊢
          linarith
        rw [Int.fdiv_eq_ediv_of_nonneg _ hm_pos.le,
          Int.fdiv_eq_ediv_of_nonneg _ hm1_pos.le,
          hy_neg, hy'_neg,
          Int.mul_ediv_cancel_left _ hm_pos.ne',
          Int.mul_ediv_cancel_left _ hm1_pos.ne']
      · have hr_le : r ≤ ((z + 1 : ℕ) : ℤ) := by
          push_cast at hr_lt ⊢
          omega
        have hy_neg : -y = ((z + 2 : ℕ) : ℤ) * (-(q + 1)) + (((z + 2 : ℕ) : ℤ) - r) := by
          linarith
        have hy'_neg : -(y - q) = ((z + 1 : ℕ) : ℤ) * (-(q + 1)) +
            (((z + 1 : ℕ) : ℤ) - r) := by
          push_cast at hdiv ⊢
          linarith
        rw [Int.fdiv_eq_ediv_of_nonneg _ hm_pos.le,
          Int.fdiv_eq_ediv_of_nonneg _ hm1_pos.le,
          hy_neg, hy'_neg,
          Int.mul_add_ediv_left _ _ hm_pos.ne',
          Int.mul_add_ediv_left _ _ hm1_pos.ne',
          Int.ediv_eq_zero_of_lt (by omega) (by omega),
          Int.ediv_eq_zero_of_lt (by omega) (by omega)]

/-- Floor-ceiling ordering `Int.fdiv y z ≤ -Int.fdiv (-y) z` for positive natural denominator
`1 ≤ z`. -/
theorem fdiv_le_neg_fdiv_neg (y : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    Int.fdiv y (z : ℤ) ≤ -Int.fdiv (-y) (z : ℤ) := by
  have hlast := balancedToken_last_eq_neg_fdiv_neg y hz
  have hb := balancedToken_bounds y hz (Nat.sub_lt hz zero_lt_one)
  omega

/-- Ceiling-floor unit gap `-Int.fdiv (-y) z ≤ Int.fdiv y z + 1` for positive natural
denominator `1 ≤ z`. -/
theorem neg_fdiv_neg_le_fdiv_add_one (y : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    -Int.fdiv (-y) (z : ℤ) ≤ Int.fdiv y (z : ℤ) + 1 := by
  have hlast := balancedToken_last_eq_neg_fdiv_neg y hz
  have hb := balancedToken_bounds y hz (Nat.sub_lt hz zero_lt_one)
  omega

/-- Nonnegativity of the sum of squared tokens emitted by `balancedTokenLoop y z`. -/
theorem sum_sq_balancedTokenLoop_nonneg (y : ℤ) (z : ℕ) :
    0 ≤ ((balancedTokenLoop y z).map (fun u ↦ u ^ 2)).sum :=
  List.sum_nonneg fun _ hx ↦ by
    rcases List.mem_map.1 hx with ⟨u, _, rfl⟩
    exact sq_nonneg u

private theorem sq_balanced_identity {q u : ℤ} (hu : u = q ∨ u = q + 1) :
    u ^ 2 = (2 * q + 1) * u - q * (q + 1) := by
  rcases hu with rfl | rfl <;> ring

private theorem sum_sq_list_of_mem_two (q : ℤ) (B : List ℤ)
    (hmem : ∀ u ∈ B, u = q ∨ u = q + 1) :
    (B.map (fun u ↦ u ^ 2)).sum = (2 * q + 1) * B.sum - (B.length : ℤ) * (q * (q + 1)) := by
  induction B with
  | nil => simp
  | cons u B ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hu_eq := sq_balanced_identity (hmem u List.mem_cons_self)
    have ih_eq := ih (fun x hx ↦ hmem x (List.mem_cons_of_mem u hx))
    linarith

private theorem sum_sq_balancedTokenLoop_eq (y : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    ((balancedTokenLoop y z).map (fun u ↦ u ^ 2)).sum =
      (2 * Int.fdiv y (z : ℤ) + 1) * y -
        (z : ℤ) * (Int.fdiv y (z : ℤ) * (Int.fdiv y (z : ℤ) + 1)) := by
  have h := sum_sq_list_of_mem_two (Int.fdiv y (z : ℤ)) (balancedTokenLoop y z)
    (fun u hu ↦ mem_balancedTokenLoop_bounds y hz hu)
  rwa [length_balancedTokenLoop y z, sum_balancedTokenLoop y hz] at h

private theorem sq_ge_linear_of_int (q v : ℤ) :
    (2 * q + 1) * v - q * (q + 1) ≤ v ^ 2 := by
  have h : 0 ≤ (v - q) * (v - (q + 1)) := by
    rcases le_or_gt v q with hvq | hqv
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

private theorem sq_ge_linear_add_two_of_ne (q v : ℤ) (hv1 : v ≠ q) (hv2 : v ≠ q + 1) :
    (2 * q + 1) * v - q * (q + 1) + 2 ≤ v ^ 2 := by
  have h : 2 ≤ (v - q) * (v - (q + 1)) := by
    rcases lt_or_gt_of_ne hv1 with hvq | hqv
    · have h1 : 1 ≤ q - v := by omega
      have h2 : 2 ≤ q + 1 - v := by omega
      nlinarith
    · have h1 : 2 ≤ v - q := by omega
      have h2 : 1 ≤ v - (q + 1) := by omega
      nlinarith
  linarith

private theorem sum_sq_list_ge_linear (q : ℤ) (L : List ℤ) :
    (2 * q + 1) * L.sum - (L.length : ℤ) * (q * (q + 1)) ≤
      (L.map (fun v ↦ v ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have hv := sq_ge_linear_of_int q v
    linarith

/-- Quadratic potential non-expansion for `balancedTokenLoop y z`: among all `z`-element integer
lists summing to `y`, `balancedTokenLoop y z` minimizes the sum of squares. -/
theorem sum_sq_balancedTokenLoop_le (y : ℤ) {z : ℕ} (hz : 1 ≤ z)
    (L : List ℤ) (hlen : L.length = z) (hsum : L.sum = y) :
    ((balancedTokenLoop y z).map (fun u ↦ u ^ 2)).sum ≤
      (L.map (fun v ↦ v ^ 2)).sum := by
  have hlin := sum_sq_list_ge_linear (Int.fdiv y (z : ℤ)) L
  rw [hlen, hsum] at hlin
  exact (sum_sq_balancedTokenLoop_eq y hz).trans_le hlin

/-- Strict quadratic potential decrease (`+ 2`) whenever the input token list `L` contains two
tokens differing by at least `2`. -/
theorem sum_sq_balancedTokenLoop_add_two_le (y : ℤ) {z : ℕ} (hz : 1 ≤ z)
    (L : List ℤ) (hlen : L.length = z) (hsum : L.sum = y)
    {a b : ℤ} (ha : a ∈ L) (hb : b ∈ L) (hab : a + 2 ≤ b) :
    ((balancedTokenLoop y z).map (fun u ↦ u ^ 2)).sum + 2 ≤
      (L.map (fun v ↦ v ^ 2)).sum := by
  set q : ℤ := Int.fdiv y (z : ℤ)
  have hbal := sum_sq_balancedTokenLoop_eq y hz
  have hex : ∃ v ∈ L, v ≠ q ∧ v ≠ q + 1 := by
    by_cases haq : a = q ∨ a = q + 1
    · refine ⟨b, hb, ?_, ?_⟩ <;> omega
    · refine ⟨a, ha, ?_, ?_⟩ <;> omega
  rcases hex with ⟨v, hv, hv1, hv2⟩
  have hlist :
      (2 * q + 1) * L.sum - (L.length : ℤ) * (q * (q + 1)) + 2 ≤
        (L.map (fun w ↦ w ^ 2)).sum := by
    clear hlen hsum ha hb hab hbal
    induction L with
    | nil => simp at hv
    | cons x L ih =>
      simp only [List.mem_cons] at hv
      simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
      rcases hv with rfl | hv_tail
      · have hx := sq_ge_linear_add_two_of_ne q v hv1 hv2
        have hl := sum_sq_list_ge_linear q L
        linarith
      · have hx := sq_ge_linear_of_int q x
        have hl := ih hv_tail
        linarith
  rw [hlen, hsum] at hlist
  linarith

/-- Sharpness witness for the gap-`2` condition: at `L = [0, 1]` (gap `1`), rebalancing preserves
the sum of squares (`1 = 1`), whereas at `L = [0, 2]` (gap `2`), rebalancing reduces the sum of
squares from `4` to `2`. -/
theorem sum_sq_balancedTokenLoop_unit_gap_witness :
    ((balancedTokenLoop 1 2).map (fun u ↦ u ^ 2)).sum =
        (([0, 1] : List ℤ).map (fun v ↦ v ^ 2)).sum ∧
      ((balancedTokenLoop 2 2).map (fun u ↦ u ^ 2)).sum + 2 =
        (([0, 2] : List ℤ).map (fun v ↦ v ^ 2)).sum := by
  decide

/-- If every element of an integer list `L` is at least `m`, then `(L.length : ℤ) * m ≤ L.sum`. -/
theorem list_sum_ge_mul (L : List ℤ) (m : ℤ) (h : ∀ x ∈ L, m ≤ x) :
    (L.length : ℤ) * m ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have hx := h x List.mem_cons_self
    have hl := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    nlinarith

/-- If every element of an integer list `L` is at most `M`, then `L.sum ≤ (L.length : ℤ) * M`. -/
theorem list_sum_le_mul (L : List ℤ) (M : ℤ) (h : ∀ x ∈ L, x ≤ M) :
    L.sum ≤ (L.length : ℤ) * M := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have hx := h x List.mem_cons_self
    have hl := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    nlinarith

/-- If every element of `L` is at least `M - 1` and `M ∈ L`, then
`(L.length : ℤ) * (M - 1) + 1 ≤ L.sum`. -/
theorem list_sum_ge_mul_add_one_of_mem {L : List ℤ} {M : ℤ} (hmem : M ∈ L)
    (h : ∀ x ∈ L, M - 1 ≤ x) :
    (L.length : ℤ) * (M - 1) + 1 ≤ L.sum := by
  induction L with
  | nil => simp at hmem
  | cons x L ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    rcases List.mem_cons.1 hmem with rfl | hmem_tail
    · have hl := list_sum_ge_mul L (M - 1) fun y hy ↦ h y (List.mem_cons_of_mem M hy)
      nlinarith
    · have hx := h x List.mem_cons_self
      have hl := ih hmem_tail fun y hy ↦ h y (List.mem_cons_of_mem x hy)
      nlinarith

/-- If every element of `L` is at most `m + 1` and `m ∈ L`, then
`L.sum ≤ (L.length : ℤ) * (m + 1) - 1`. -/
theorem list_sum_le_mul_sub_one_of_mem {L : List ℤ} {m : ℤ} (hmem : m ∈ L)
    (h : ∀ x ∈ L, x ≤ m + 1) :
    L.sum ≤ (L.length : ℤ) * (m + 1) - 1 := by
  induction L with
  | nil => simp at hmem
  | cons x L ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    rcases List.mem_cons.1 hmem with rfl | hmem_tail
    · have hl := list_sum_le_mul L (m + 1) fun y hy ↦ h y (List.mem_cons_of_mem m hy)
      nlinarith
    · have hx := h x List.mem_cons_self
      have hl := ih hmem_tail fun y hy ↦ h y (List.mem_cons_of_mem x hy)
      nlinarith

end BalancedTokenSplit

end Optimization

end
