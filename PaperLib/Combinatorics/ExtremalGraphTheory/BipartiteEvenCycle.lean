module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteCycleLayer

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naor–Verstraëte Asymmetric Bipartite Even-Cycle Theorem

This module proves the sharp Naor–Verstraëte (2005) asymmetric Turán bound for even cycles `C_{2k}`
(`k ≥ 2`) in finite bipartite graphs `G` with displayed finite parts `U, W`:
`e(G) ≤ (2 k - 3) * ((|U| |W|)^((k + 1) / (2k)) + |U| + |W|)`, together with the sharper even-`k`
bound `e(G) ≤ (2 k - 3) * (|U|^((k + 2) / (2k)) |W|^(1/2) + |U| + |W|)`.

The proof has two parts:
1. **The `C_4` case (`k = 2`)**: Kővári–Sós–Turán double counting of ordered `2`-paths with
   Cauchy–Schwarz yields `e(G) ≤ |U| |W|^(1/2) + |W|`, giving leading constant `2 * 2 - 3 = 1`.
2. **The general case (`k ≥ 3`)**: strong induction on `|U| + |W|` for the symmetrized potential
   `nvPotential k m n = (2k - 3) * (nvTerm k m n + m + n)`, where
   `nvTerm k m n = (min m n)^((k+2)/(2k)) (max m n)^(1/2)` for even `k` and `(m n)^((k+1)/(2k))`
   for odd `k`. In a minimal counterexample with `m = |U| ≤ |W| = n`, BFS from a vertex `v₀ ∈ U`
   of above-average degree splits into two regimes:
   - Small `m ≤ (2k - 2)^k`: deleting the BFS balls `S_r = L_0 ∪ ⋯ ∪ L_{r-1}` (`1 ≤ r ≤ k`)
     via `SimpleGraph.card_edgeFinset_le_bfsBall_add_parts` forces the normalized coverage
     `u_r = |S_r ∩ U| / m + |S_r ∩ W| / n` to satisfy `u_{k+1} > 2`, contradiction.
   - Large `m > (2k - 2)^k`: the tight adjacent-layer degree-sum bound
     `SimpleGraph.bfsLayer_deg_sum_le` gives a linear second-order recurrence
     `(k - 1) |L_{i+1}| ≥ (d_i - (2k - 3)) |L_i| - (k - 2) |L_{i-1}|` with `ε = 1 / (2k)`
     yielding `|L_k| > |U|` (for even `k`) or `|L_k| > |W|` (for odd `k`), contradiction.

## Main declarations

* `SimpleGraph.card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul_even`: sharp asymmetric
  even-cycle bound when `k ≥ 2` is even with leading constant `2k - 3`.
* `SimpleGraph.card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul`,
  `SimpleGraph.exists_card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul`: Naor–Verstraëte
  asymmetric bipartite even-cycle theorem (`2 ≤ k`) with sharp leading constant `2k - 3` and in
  existential-constant form.
* `SimpleGraph.isBipartiteWith_completeBipartiteGraph_one_three_free_cycleGraph_four`,
  `SimpleGraph.not_free_cycleGraph_four_completeBipartiteGraph_two_two_isBipartiteWith`: concrete
  positive (`K_{1,3}`) and negative (`K_{2,2}`) witnesses.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Symmetrized Naor–Verstraëte potential and analytic helpers -/

section PotentialAnalytic

private noncomputable def nvTerm (k m n : ℕ) : ℝ :=
  if Even k then
    (min (m : ℝ) (n : ℝ)) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * (max (m : ℝ) (n : ℝ)) ^ (1 / 2 : ℝ)
  else
    ((m : ℝ) * (n : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ)))

private noncomputable def nvPotential (k m n : ℕ) : ℝ :=
  (2 * (k : ℝ) - 3) * (nvTerm k m n + (m : ℝ) + (n : ℝ))

private lemma nvTerm_nonneg (k m n : ℕ) : 0 ≤ nvTerm k m n := by
  dsimp only [nvTerm]; split_ifs <;> positivity

private lemma nvPotential_nonneg {k : ℕ} (hk : 2 ≤ k) (m n : ℕ) : 0 ≤ nvPotential k m n := by
  dsimp only [nvPotential]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : 0 ≤ 2 * (k : ℝ) - 3 := by linarith
  have h2 := nvTerm_nonneg k m n
  positivity

private lemma nvTerm_symm (k m n : ℕ) : nvTerm k m n = nvTerm k n m := by
  dsimp only [nvTerm]
  split_ifs
  · rw [min_comm, max_comm]
  · rw [mul_comm]

private lemma nvPotential_symm (k m n : ℕ) : nvPotential k m n = nvPotential k n m := by
  dsimp only [nvPotential]
  rw [nvTerm_symm k m n]
  ring

private lemma nvTerm_even_of_le {k m n : ℕ} (hkev : Even k) (hmn : m ≤ n) :
    nvTerm k m n = (m : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  simp [nvTerm, hkev, min_eq_left hmnR, max_eq_right hmnR]

private lemma nvTerm_even_le {k m n : ℕ} (hk : 2 ≤ k) (hkev : Even k) :
    nvTerm k m n ≤ (m : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  rcases le_total m n with hmn | hnm
  · rw [nvTerm_even_of_le hkev hmn]
  · have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    simp only [nvTerm, hkev, ↓reduceIte, min_eq_right hnmR, max_eq_left hnmR]
    by_cases hn0 : n = 0
    · have hexp : ((k : ℝ) + 2) / (2 * (k : ℝ)) ≠ 0 := by positivity
      simp [hn0, Real.zero_rpow hexp]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hn_pos hnmR
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hexp1 : ((k : ℝ) + 2) / (2 * (k : ℝ)) = 1 / 2 + 1 / (k : ℝ) := by
        field_simp [hk_ne]
      rw [hexp1, Real.rpow_add hn_pos, Real.rpow_add hm_pos]
      have h1k : (n : ℝ) ^ (1 / (k : ℝ)) ≤ (m : ℝ) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow hn_pos.le hnmR (by positivity)
      calc (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ)
          = ((n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / (k : ℝ)) := by ring
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) * (m : ℝ) ^ (1 / (k : ℝ)) := by
            gcongr
        _ = ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / (k : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ) := by ring

private lemma rpow_mul_rpow_le_half_sum {x y p q : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) :
    x ^ p * y ^ q ≤ (x + y) / 2 := by
  have hxp : x ^ p ≤ x ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hx0 with hx_eq | hxp_pos
    · have hp_ne : p ≠ 0 := by linarith
      rw [← hx_eq, Real.zero_rpow hp_ne]; positivity
    · exact Real.rpow_le_rpow_of_exponent_ge hxp_pos hx1 hp
  have hyq : y ^ q ≤ y ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hy0 with hy_eq | hyq_pos
    · have hq_ne : q ≠ 0 := by linarith
      rw [← hy_eq, Real.zero_rpow hq_ne]; positivity
    · exact Real.rpow_le_rpow_of_exponent_ge hyq_pos hy1 hq
  have hmul : x ^ p * y ^ q ≤ x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
    mul_le_mul hxp hyq (by positivity) (by positivity)
  have hx_sq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx0]; norm_num
  have hy_sq : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
    rw [← Real.rpow_two, ← Real.rpow_mul hy0]; norm_num
  have hsq := sq_nonneg (x ^ (1 / 2 : ℝ) - y ^ (1 / 2 : ℝ))
  have ham : x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) ≤ (x + y) / 2 := by nlinarith
  exact hmul.trans ham

private lemma nvTerm_diff_bound {k m n s t : ℕ} (hk : 2 ≤ k)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n) (hs : s ≤ m) (ht : t ≤ n) :
    (1 / 2 : ℝ) * ((s : ℝ) / (m : ℝ) + (t : ℝ) / (n : ℝ)) * nvTerm k m n ≤
      nvTerm k m n - nvTerm k (m - s) (n - t) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hms_cast : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub hs
  have hnt_cast : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub ht
  set x : ℝ := ((m - s : ℕ) : ℝ) / (m : ℝ)
  set y : ℝ := ((n - t : ℕ) : ℝ) / (n : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hx1 : x ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m s) hm_pos.le
  have hy1 : y ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le n t) hn_pos.le
  have hx_sub : 1 - x = (s : ℝ) / (m : ℝ) := by
    dsimp only [x]; rw [hms_cast]; field_simp [hm_pos.ne']; ring
  have hy_sub : 1 - y = (t : ℝ) / (n : ℝ) := by
    dsimp only [y]; rw [hnt_cast]; field_simp [hn_pos.ne']; ring
  have hmain : nvTerm k (m - s) (n - t) ≤ x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) * nvTerm k m n := by
    by_cases hkev : Even k
    · rw [nvTerm_even_of_le hkev hmn]
      dsimp only [nvTerm]
      simp only [hkev, ↓reduceIte]
      set u : ℝ := min ((m - s : ℕ) : ℝ) ((n - t : ℕ) : ℝ)
      set v : ℝ := max ((m - s : ℕ) : ℝ) ((n - t : ℕ) : ℝ)
      have hu_nonneg : 0 ≤ u := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hv_nonneg : 0 ≤ v := le_max_of_le_left (Nat.cast_nonneg _)
      have hu_le_m : u ≤ (m : ℝ) :=
        (min_le_left _ _).trans (by exact_mod_cast Nat.sub_le m s)
      have huv_mul : u * v = ((m - s : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) := min_mul_max _ _
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hexp : ((k : ℝ) + 2) / (2 * (k : ℝ)) = 1 / 2 + 1 / (k : ℝ) := by
        field_simp [hk_ne]
      have hterm_eq : u ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * v ^ (1 / 2 : ℝ) =
          u ^ (1 / (k : ℝ)) * (u * v) ^ (1 / 2 : ℝ) := by
        rw [hexp, Real.rpow_add_of_nonneg hu_nonneg (by positivity) (by positivity),
          Real.mul_rpow hu_nonneg hv_nonneg]
        ring
      have h1k : u ^ (1 / (k : ℝ)) ≤ (m : ℝ) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow hu_nonneg hu_le_m (by positivity)
      have huv_eq : (u * v) ^ (1 / 2 : ℝ) =
          ((m - s : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((n - t : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [huv_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hm_eq : ((m - s : ℕ) : ℝ) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
        dsimp only [x]
        rw [Real.div_rpow (Nat.cast_nonneg _) hm_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm_pos _).ne']
      have hn_eq : ((n - t : ℕ) : ℝ) ^ (1 / 2 : ℝ) = y ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        dsimp only [y]
        rw [Real.div_rpow (Nat.cast_nonneg _) hn_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos _).ne']
      have hT_eq : (m : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ) =
          (m : ℝ) ^ (1 / (k : ℝ)) * ((m : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [hexp, Real.rpow_add hm_pos]; ring
      calc u ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * v ^ (1 / 2 : ℝ)
          = u ^ (1 / (k : ℝ)) * (u * v) ^ (1 / 2 : ℝ) := hterm_eq
        _ ≤ (m : ℝ) ^ (1 / (k : ℝ)) * (u * v) ^ (1 / 2 : ℝ) := by gcongr
        _ = (m : ℝ) ^ (1 / (k : ℝ)) *
              (x ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) *
                (y ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
            rw [huv_eq, hm_eq, hn_eq]
        _ = x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) *
              ((m : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [hT_eq]; ring
    · dsimp only [nvTerm]
      simp only [hkev, ↓reduceIte]
      have hq : 1 / 2 ≤ ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
        linarith
      have hxy : (((m - s : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) =
          (x ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) * y ^ (((k : ℝ) + 1) / (2 * (k : ℝ)))) *
            ((m : ℝ) * (n : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := by
        have hx_m : ((m - s : ℕ) : ℝ) = x * (m : ℝ) := by
          dsimp only [x]; rw [div_mul_cancel₀ _ hm_pos.ne']
        have hy_n : ((n - t : ℕ) : ℝ) = y * (n : ℝ) := by
          dsimp only [y]; rw [div_mul_cancel₀ _ hn_pos.ne']
        rw [hx_m, hy_n, mul_mul_mul_comm,
          Real.mul_rpow (mul_nonneg hx0 hy0) (mul_nonneg hm_pos.le hn_pos.le),
          Real.mul_rpow hx0 hy0]
      have hxp : x ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) ≤ x ^ (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le hx0 with hx_eq | hxp_pos
        · rw [← hx_eq, Real.zero_rpow (by positivity)]; positivity
        · exact Real.rpow_le_rpow_of_exponent_ge hxp_pos hx1 hq
      have hyq : y ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) ≤ y ^ (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le hy0 with hy_eq | hyq_pos
        · rw [← hy_eq, Real.zero_rpow (by positivity)]; positivity
        · exact Real.rpow_le_rpow_of_exponent_ge hyq_pos hy1 hq
      rw [hxy]
      have hprod : x ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) * y ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) ≤
          x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
        mul_le_mul hxp hyq (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hprod (by positivity)
  have ham : x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) ≤ (x + y) / 2 :=
    rpow_mul_rpow_le_half_sum hx0 hx1 hy0 hy1 le_rfl le_rfl
  have hT_nonneg := nvTerm_nonneg k m n
  have hstep : nvTerm k (m - s) (n - t) ≤ ((x + y) / 2) * nvTerm k m n :=
    hmain.trans (mul_le_mul_of_nonneg_right ham hT_nonneg)
  have hid : (1 / 2 : ℝ) * ((s : ℝ) / (m : ℝ) + (t : ℝ) / (n : ℝ)) = 1 - (x + y) / 2 := by
    rw [← hx_sub, ← hy_sub]; ring
  rw [hid]
  linarith

private lemma nvTerm_ratio_bounds {k m n : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) :
    let T := nvTerm k m n
    let x := (m : ℝ) ^ (1 / (k : ℝ))
    let sy := ((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ)
    1 ≤ x ∧ 1 ≤ sy ∧ x ^ k = (m : ℝ) ∧
      x * sy ≤ T / (m : ℝ) ∧ x / sy ≤ T / (n : ℝ) ∧ x ^ 2 ≤ (T / (m : ℝ)) * (T / (n : ℝ)) := by
  intro T x sy
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm_pos hmnR
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hx1 : 1 ≤ x := Real.one_le_rpow hm1 (by positivity)
  have hnm1 : 1 ≤ (n : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hmnR
  have hsy1 : 1 ≤ sy := Real.one_le_rpow hnm1 (by positivity)
  have hsy_pos : 0 < sy := lt_of_lt_of_le zero_lt_one hsy1
  have hxk : x ^ k = (m : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / (k : ℝ))) k, ← Real.rpow_mul hm_pos.le]
    have : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk_pos.ne'
    rw [this, Real.rpow_one]
  have hsy_sq : sy ^ 2 = (n : ℝ) / (m : ℝ) := by
    dsimp only [sy]
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    norm_num
  have hn_eq : (n : ℝ) = (m : ℝ) * sy ^ 2 := by rw [hsy_sq, mul_div_cancel₀ _ hm_pos.ne']
  have hsy_prod : (n : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) * sy := by
    dsimp only [sy]
    rw [Real.div_rpow hn_pos.le hm_pos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hm_pos _).ne']
  refine ⟨hx1, hsy1, hxk, ?_⟩
  by_cases hkev : Even k
  · have hT_eq : T = (m : ℝ) * (x * sy) := by
      dsimp only [T]
      rw [nvTerm_even_of_le hkev hmn]
      have hexp : ((k : ℝ) + 2) / (2 * (k : ℝ)) = 1 / 2 + 1 / (k : ℝ) := by
        field_simp [hk_pos.ne']
      have h1 : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      rw [hexp, Real.rpow_add hm_pos, hsy_prod]
      calc (m : ℝ) ^ (1 / 2 : ℝ) * x * ((m : ℝ) ^ (1 / 2 : ℝ) * sy)
          = ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) * (x * sy) := by ring
        _ = (m : ℝ) * (x * sy) := by rw [h1]
    have hTm : T / (m : ℝ) = x * sy := by rw [hT_eq, mul_div_cancel_left₀ _ hm_pos.ne']
    have hTn : T / (n : ℝ) = x / sy := by
      rw [hT_eq, hn_eq]
      field_simp [hm_pos.ne', hsy_pos.ne']
    refine ⟨le_of_eq hTm.symm, le_of_eq hTn.symm, ?_⟩
    rw [hTm, hTn]
    have hsq : (x * sy) * (x / sy) = x ^ 2 := by field_simp [hsy_pos.ne']
    exact le_of_eq hsq.symm
  · have hT_eq : T = (m : ℝ) * (x * sy * sy ^ (1 / (k : ℝ))) := by
      dsimp only [T, nvTerm]
      simp only [hkev, ↓reduceIte]
      have hmn_eq : (m : ℝ) * (n : ℝ) = ((m : ℝ) * sy) ^ 2 := by rw [hn_eq]; ring
      rw [hmn_eq, ← Real.rpow_natCast ((m : ℝ) * sy) 2,
        ← Real.rpow_mul (mul_nonneg hm_pos.le hsy_pos.le)]
      have hexp : (2 : ℕ) * (((k : ℝ) + 1) / (2 * (k : ℝ))) = 1 + 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_add (mul_pos hm_pos hsy_pos), Real.rpow_one,
        Real.mul_rpow hm_pos.le hsy_pos.le]
      change (m : ℝ) * sy * (x * sy ^ (1 / (k : ℝ))) = _
      ring
    have hsy_k1 : 1 ≤ sy ^ (1 / (k : ℝ)) := Real.one_le_rpow hsy1 (by positivity)
    have hTm : x * sy ≤ T / (m : ℝ) := by
      rw [hT_eq, mul_div_cancel_left₀ _ hm_pos.ne']
      calc x * sy = x * sy * 1 := (mul_one _).symm
        _ ≤ x * sy * sy ^ (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsy_k1 (mul_nonneg (by linarith) hsy_pos.le)
    have hTn : x / sy ≤ T / (n : ℝ) := by
      rw [hT_eq, hn_eq]
      have heq : (m : ℝ) * (x * sy * sy ^ (1 / (k : ℝ))) / ((m : ℝ) * sy ^ 2) =
          x * sy ^ (1 / (k : ℝ)) / sy := by field_simp [hm_pos.ne', hsy_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by linarith) hsy_k1) hsy_pos.le
    have hprod : x ^ 2 ≤ (T / (m : ℝ)) * (T / (n : ℝ)) := by
      have h1 : x * sy * (x / sy) = x ^ 2 := by field_simp [hsy_pos.ne']
      calc x ^ 2 = (x * sy) * (x / sy) := h1.symm
        _ ≤ (T / (m : ℝ)) * (T / (n : ℝ)) :=
            mul_le_mul hTm hTn (div_nonneg (by linarith) hsy_pos.le)
              (div_nonneg (nvTerm_nonneg k m n) hm_pos.le)
    exact ⟨hTm, hTn, hprod⟩

private lemma case_one_even_alg {k : ℕ} (hk : 3 ≤ k) {x sy u2 uk1 : ℝ}
    (hx1 : 1 ≤ x) (hxk : x ≤ 2 * (k : ℝ) - 2) (hsy : 1 ≤ sy)
    (hu2 : (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) / x ^ k < u2)
    (hstep2 : u2 * (1 + ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))) * (x * sy)) ≤
      uk1 / (1 + ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))) * x) ^ (k - 2)) :
    (2 : ℝ) < uk1 := by
  set c : ℝ := (2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 ≤ x := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have h2k2_pos : (0 : ℝ) < 2 * (k : ℝ) - 2 := by linarith
  have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
  have hc_pos : 0 < c := div_pos h2k3_pos (by linarith)
  have hsy_pos : 0 < sy := lt_of_lt_of_le zero_lt_one hsy
  have hhc : (2 * (k : ℝ) - 2) * c = 2 * (k : ℝ) - 3 := by
    dsimp only [c]; field_simp [hk1_ne]
  have h1cx_ge : x ≤ 1 + c * x := by
    have hmul : 1 + c * x - x = 1 - x / (2 * (k : ℝ) - 2) := by
      dsimp only [c]; field_simp [hk1_ne]; ring
    have hdiv : x / (2 * (k : ℝ) - 2) ≤ 1 := (div_le_one h2k2_pos).mpr hxk
    linarith
  have hsy_sum : 2 ≤ sy + 1 / sy := by
    have hsq := sq_nonneg (sy - 1)
    rw [← mul_le_mul_iff_left₀ hsy_pos]
    calc 2 * sy ≤ sy ^ 2 + 1 := by nlinarith
      _ = (sy + 1 / sy) * sy := by field_simp [hsy_pos.ne']
  have hprod_ge : (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 ≤
      (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) * (1 + c * (x * sy)) := by
    have hleft : (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) * (1 + c * (x * sy)) =
        (2 * (k : ℝ) - 2) + (2 * (k : ℝ) - 3) * x * (sy + 1 / sy) +
          (2 * (k : ℝ) - 2) * c ^ 2 * x ^ 2 := by
      rw [← hhc]; field_simp [hsy_pos.ne', hk1_ne]; ring
    have hright : (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 =
        (2 * (k : ℝ) - 2) + (2 * (k : ℝ) - 3) * x * 2 +
          (2 * (k : ℝ) - 2) * c ^ 2 * x ^ 2 := by
      calc (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2
          = (2 * (k : ℝ) - 2) + 2 * ((2 * (k : ℝ) - 2) * c) * x +
              (2 * (k : ℝ) - 2) * c ^ 2 * x ^ 2 := by ring
        _ = (2 * (k : ℝ) - 2) + (2 * (k : ℝ) - 3) * x * 2 +
              (2 * (k : ℝ) - 2) * c ^ 2 * x ^ 2 := by rw [hhc]; ring
    have hcx_nonneg : 0 ≤ (2 * (k : ℝ) - 3) * x := mul_nonneg h2k3_pos.le hx0
    nlinarith
  have hpow_ge : x ^ (k - 2) ≤ (1 + c * x) ^ (k - 2) := pow_le_pow_left₀ hx0 h1cx_ge (k - 2)
  have hpow2_ge : x ^ 2 ≤ (1 + c * x) ^ 2 := pow_le_pow_left₀ hx0 h1cx_ge 2
  have hxk_pos : 0 < x ^ k := pow_pos (by linarith) k
  have h1csy_pos : 0 < 1 + c * (x * sy) := by positivity
  have h1cx_pos : 0 < (1 + c * x) ^ (k - 2) := by positivity
  have h1 : (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 / x ^ k < u2 * (1 + c * (x * sy)) := by
    have hdiv : (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 / x ^ k ≤
        (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) / x ^ k * (1 + c * (x * sy)) := by
      calc (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 / x ^ k
          ≤ (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) * (1 + c * (x * sy)) / x ^ k :=
            div_le_div_of_nonneg_right hprod_ge hxk_pos.le
        _ = (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) / x ^ k * (1 + c * (x * sy)) := by
            ring
    exact lt_of_le_of_lt hdiv (mul_lt_mul_of_pos_right hu2 h1csy_pos)
  have h2 : (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 * (1 + c * x) ^ (k - 2) / x ^ k < uk1 := by
    have hmul := mul_lt_mul_of_pos_right h1 h1cx_pos
    rw [div_mul_eq_mul_div] at hmul
    exact hmul.trans_le ((le_div_iff₀ h1cx_pos).mp hstep2)
  have hnum : (2 * (k : ℝ) - 2) * x ^ k ≤
      (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 * (1 + c * x) ^ (k - 2) := by
    have hpowk : x ^ k = x ^ 2 * x ^ (k - 2) := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    rw [hpowk]
    calc (2 * (k : ℝ) - 2) * (x ^ 2 * x ^ (k - 2))
        = (2 * (k : ℝ) - 2) * x ^ 2 * x ^ (k - 2) := by ring
      _ ≤ (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 * (1 + c * x) ^ (k - 2) := by gcongr
  have hdiv_ge : (2 * (k : ℝ) - 2) ≤
      (2 * (k : ℝ) - 2) * (1 + c * x) ^ 2 * (1 + c * x) ^ (k - 2) / x ^ k := by
    rw [le_div_iff₀ hxk_pos]; exact hnum
  linarith

private lemma case_one_odd_alg {k : ℕ} (hk : 3 ≤ k) {x sy u2 uk1 : ℝ}
    (hx1 : 1 ≤ x) (hxk : x ≤ 2 * (k : ℝ) - 2) (hsy : 1 ≤ sy)
    (hu2 : (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) / x ^ k < u2)
    (hstep3 :
      u2 * (1 + ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))) * (x * sy)) *
        (1 + ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))) * (x / sy)) ≤
      uk1 / (1 + ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))) * x) ^ (k - 3)) :
    (2 : ℝ) < uk1 := by
  set c : ℝ := (2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 ≤ x := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have h2k2_pos : (0 : ℝ) < 2 * (k : ℝ) - 2 := by linarith
  have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
  have hc_pos : 0 < c := div_pos h2k3_pos (by linarith)
  have hsy_pos : 0 < sy := lt_of_lt_of_le zero_lt_one hsy
  have hhc : (2 * (k : ℝ) - 2) * c = 2 * (k : ℝ) - 3 := by
    dsimp only [c]; field_simp [hk1_ne]
  have h1cx_ge : x ≤ 1 + c * x := by
    have hmul : 1 + c * x - x = 1 - x / (2 * (k : ℝ) - 2) := by
      dsimp only [c]; field_simp [hk1_ne]; ring
    have hdiv : x / (2 * (k : ℝ) - 2) ≤ 1 := (div_le_one h2k2_pos).mpr hxk
    linarith
  have hfact : 2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy =
      (2 * (k : ℝ) - 2) * (1 + c * (x / sy)) := by
    rw [← hhc]; ring
  have hsq_ge : 4 * (c * (x / sy)) ≤ (1 + c * (x / sy)) ^ 2 := by
    have := sq_nonneg (1 - c * (x / sy)); linarith
  have hsy_cancel : 4 * c ^ 2 * x ^ 2 ≤
      (1 + c * (x * sy)) * (1 + c * (x / sy)) ^ 2 := by
    have h1 : c * (x * sy) ≤ 1 + c * (x * sy) := by linarith
    have h2 : (c * (x * sy)) * (4 * (c * (x / sy))) = 4 * c ^ 2 * x ^ 2 := by
      field_simp [hsy_pos.ne']
    calc 4 * c ^ 2 * x ^ 2 = (c * (x * sy)) * (4 * (c * (x / sy))) := h2.symm
      _ ≤ (1 + c * (x * sy)) * (1 + c * (x / sy)) ^ 2 :=
          mul_le_mul h1 hsq_ge (by positivity) (by positivity)
  have hconst_gt : 2 * x < 4 * (2 * (k : ℝ) - 2) * c ^ 2 := by
    have hpoly : (2 * (k : ℝ) - 2) ^ 2 < 2 * (2 * (k : ℝ) - 3) ^ 2 := by nlinarith
    have h4c : 4 * (2 * (k : ℝ) - 2) * c ^ 2 =
        2 * (2 * (k : ℝ) - 3) ^ 2 / ((k : ℝ) - 1) := by
      dsimp only [c]; field_simp [hk1_ne]; ring
    have h2x : 2 * x ≤ 4 * ((k : ℝ) - 1) := by linarith
    rw [h4c, lt_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) - 1)]
    calc 2 * x * ((k : ℝ) - 1) ≤ 4 * ((k : ℝ) - 1) * ((k : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right h2x (by linarith)
      _ = (2 * (k : ℝ) - 2) ^ 2 := by ring
      _ < 2 * (2 * (k : ℝ) - 3) ^ 2 := hpoly
  have h1csy_pos : 0 < 1 + c * (x * sy) := by positivity
  have h1cdsy_pos : 0 < 1 + c * (x / sy) := by positivity
  have h1cx_pos : 0 < (1 + c * x) ^ (k - 3) := by positivity
  have hxk_pos : 0 < x ^ k := pow_pos (by linarith) k
  have hpow_ge : x ^ (k - 3) ≤ (1 + c * x) ^ (k - 3) := pow_le_pow_left₀ hx0 h1cx_ge (k - 3)
  have hprod_lt : (2 * (k : ℝ) - 2) * (4 * c ^ 2 * x ^ 2) / x ^ k <
      u2 * (1 + c * (x * sy)) * (1 + c * (x / sy)) := by
    have h0 : (2 * (k : ℝ) - 2) * (1 + c * (x * sy)) * (1 + c * (x / sy)) ^ 2 / x ^ k <
        u2 * (1 + c * (x * sy)) * (1 + c * (x / sy)) := by
      have hlt1 := mul_lt_mul_of_pos_right hu2 (mul_pos h1csy_pos h1cdsy_pos)
      rw [hfact] at hlt1
      have heq : (2 * (k : ℝ) - 2) * (1 + c * (x / sy)) / x ^ k *
          ((1 + c * (x * sy)) * (1 + c * (x / sy))) =
          (2 * (k : ℝ) - 2) * (1 + c * (x * sy)) * (1 + c * (x / sy)) ^ 2 / x ^ k := by ring
      linarith
    have hle : (2 * (k : ℝ) - 2) * (4 * c ^ 2 * x ^ 2) / x ^ k ≤
        (2 * (k : ℝ) - 2) * (1 + c * (x * sy)) * (1 + c * (x / sy)) ^ 2 / x ^ k := by
      refine div_le_div_of_nonneg_right ?_ hxk_pos.le
      calc (2 * (k : ℝ) - 2) * (4 * c ^ 2 * x ^ 2)
          ≤ (2 * (k : ℝ) - 2) * ((1 + c * (x * sy)) * (1 + c * (x / sy)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsy_cancel h2k2_pos.le
        _ = (2 * (k : ℝ) - 2) * (1 + c * (x * sy)) * (1 + c * (x / sy)) ^ 2 := by ring
    exact lt_of_le_of_lt hle h0
  have hmul_lt := mul_lt_mul_of_pos_right hprod_lt h1cx_pos
  have hst : u2 * (1 + c * (x * sy)) * (1 + c * (x / sy)) * (1 + c * x) ^ (k - 3) ≤ uk1 :=
    (le_div_iff₀ h1cx_pos).mp hstep3
  have hleft_ge : (2 * x ^ k) / x ^ k <
      (2 * (k : ℝ) - 2) * (4 * c ^ 2 * x ^ 2) / x ^ k * (1 + c * x) ^ (k - 3) := by
    have hpowk : x ^ k = x ^ 2 * x ^ (k - 3) * x := by
      rw [← pow_add, ← pow_succ, show 2 + (k - 3) + 1 = k by omega]
    have h1 : 2 * x * x ^ 2 < 4 * (2 * (k : ℝ) - 2) * c ^ 2 * x ^ 2 :=
      mul_lt_mul_of_pos_right hconst_gt (pow_pos (by linarith) 2)
    have h2 : 2 * x ^ k < (2 * (k : ℝ) - 2) * (4 * c ^ 2 * x ^ 2) * x ^ (k - 3) := by
      rw [hpowk]
      have hx3_pos : 0 < x ^ (k - 3) := pow_pos (by linarith) (k - 3)
      have := mul_lt_mul_of_pos_right h1 hx3_pos
      linarith
    have h3 : (2 * (k : ℝ) - 2) * (4 * c ^ 2 * x ^ 2) * x ^ (k - 3) ≤
        (2 * (k : ℝ) - 2) * (4 * c ^ 2 * x ^ 2) * (1 + c * x) ^ (k - 3) :=
      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (lt_of_lt_of_le h2 h3) hxk_pos
  have h2_eq : 2 * x ^ k / x ^ k = (2 : ℝ) := mul_div_cancel_right₀ 2 hxk_pos.ne'
  linarith

private lemma case_two_prefactor_gt_one {k : ℕ} (hk : 3 ≤ k) :
    (1 : ℝ) < (2 * (k : ℝ) - 3) *
      ((1 - 1 / (2 * (k : ℝ))) * ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1)))) ^ (k - 1) := by
  by_cases hk3 : k = 3
  · subst hk3; norm_num
  · have hk4 : 4 ≤ k := by omega
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    have h1 : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (k : ℝ))) ^ (k - 1) := by
      have ha : (-2 : ℝ) ≤ -1 / (2 * (k : ℝ)) := by
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (k : ℝ))]
        linarith
      have hbern := one_add_mul_le_pow ha (k - 1)
      have hsub_eq : 1 + -1 / (2 * (k : ℝ)) = 1 - 1 / (2 * (k : ℝ)) := by ring
      rw [hsub_eq] at hbern
      have hhalf : (1 / 2 : ℝ) ≤ 1 + ((k - 1 : ℕ) : ℝ) * (-1 / (2 * (k : ℝ))) := by
        have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
        rw [hkm]
        have heq : 1 + ((k : ℝ) - 1) * (-1 / (2 * (k : ℝ))) = ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
          field_simp [hk_ne]; ring
        rw [heq, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (k : ℝ))]
        linarith
      exact hhalf.trans hbern
    have h2 : (1 / 2 : ℝ) ≤ ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))) ^ (k - 1) := by
      have hid : (2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1)) = 1 + (-1 / (2 * ((k : ℝ) - 1))) := by
        field_simp [hk1_ne]; ring
      have ha : (-2 : ℝ) ≤ -1 / (2 * ((k : ℝ) - 1)) := by
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ((k : ℝ) - 1))]
        linarith
      have hbern := one_add_mul_le_pow ha (k - 1)
      rw [← hid] at hbern
      have hhalf : (1 / 2 : ℝ) ≤ 1 + ((k - 1 : ℕ) : ℝ) * (-1 / (2 * ((k : ℝ) - 1))) := by
        have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
        rw [hkm]
        have heq : 1 + ((k : ℝ) - 1) * (-1 / (2 * ((k : ℝ) - 1))) = (1 / 2 : ℝ) := by
          field_simp [hk1_ne]; ring
        linarith
      exact hhalf.trans hbern
    have hpow : (1 / 4 : ℝ) ≤
        ((1 - 1 / (2 * (k : ℝ))) * ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1)))) ^ (k - 1) := by
      rw [mul_pow]
      nlinarith
    nlinarith

end PotentialAnalytic

/-! ### Two-regime contradiction and strong induction (`k ≥ 3`) -/

section GeneralBound

private lemma case_one_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {k : ℕ} (hk : 3 ≤ k)
    (hm : 1 ≤ U.card) (hmn : U.card ≤ W.card)
    (hm_small : (U.card : ℝ) ≤ (2 * (k : ℝ) - 2) ^ k)
    (hfree : (cycleGraph (2 * k)).Free G)
    (hlt : nvPotential k U.card W.card < (G.edgeFinset.card : ℝ))
    {v₀ : V} (hv₀U : v₀ ∈ U)
    (hv₀_deg : nvPotential k U.card W.card / (U.card : ℝ) < (G.degree v₀ : ℝ))
    (hih_ball : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      let L : ℕ → Finset V := fun t ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)
      let S : Finset V := (Finset.range r).biUnion L
      ((G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset.card : ℝ) ≤
        nvPotential k (U.card - (S ∩ U).card) (W.card - (S ∩ W).card)) :
    False := by
  classical
  set m : ℕ := U.card
  set n : ℕ := W.card
  have hn : 1 ≤ n := hm.trans hmn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
  set T : ℝ := nvTerm k m n
  obtain ⟨hx1, hsy1, hxk, hTm, hTn, hprod⟩ := nvTerm_ratio_bounds hk hm hmn
  set x : ℝ := (m : ℝ) ^ (1 / (k : ℝ))
  set sy : ℝ := ((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ)
  set c : ℝ := (2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))
  let L : ℕ → Finset V := fun t ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)
  let S : ℕ → Finset V := fun r ↦ (Finset.range r).biUnion L
  let s : ℕ → ℕ := fun r ↦ (S r ∩ U).card
  let t : ℕ → ℕ := fun r ↦ (S r ∩ W).card
  let u : ℕ → ℝ := fun r ↦ (s r : ℝ) / (m : ℝ) + (t r : ℝ) / (n : ℝ)
  have hL0 : L 0 = {v₀} := by
    ext v; simp only [L, mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero,
      edist_eq_zero_iff]; exact eq_comm
  have hL1 : L 1 = G.neighborFinset v₀ := by ext v; simp [L, mem_neighborFinset]
  have hL1_card : nvPotential k m n / (m : ℝ) < ((L 1).card : ℝ) := by
    simpa [hL1, card_neighborFinset_eq_degree] using hv₀_deg
  have hLdisj : ∀ a b : ℕ, a ≠ b → Disjoint (L a) (L b) := fun a b hab ↦
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [L, mem_filter, mem_univ, true_and] at hv1 hv2
      exact hab (Nat.cast_injective (hv1.symm.trans hv2))
  have hL_parts : ∀ q : ℕ, (Even q → L q ⊆ U) ∧ (Odd q → L q ⊆ W) := fun q ↦ by
    have hp := card_edgeFinset_le_bfsBall_add_parts G hUW (by omega)
      (by omega : 1 ≤ 1) (by omega : 1 ≤ k) hv₀U hfree
    exact ⟨hp.1 q, hp.2.1 q⟩
  have hS_step : ∀ r : ℕ, S (r + 1) = S r ∪ L r ∧ Disjoint (S r) (L r) := fun r ↦ by
    refine ⟨by simp [S, Finset.range_add_one, Finset.biUnion_insert, union_comm], ?_⟩
    exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv1
      rw [mem_range] at hj
      exact Finset.disjoint_left.mp (hLdisj j r (by omega)) hvj hv2
  have hL_lb : ∀ r : ℕ, 1 ≤ r → r ≤ k → c * u r * T < ((L r).card : ℝ) := by
    intro r hr1 hrk
    obtain ⟨_, _, _, hScard, _, _, _, _, hball⟩ :=
      card_edgeFinset_le_bfsBall_add_parts G hUW (by omega) hr1 hrk hv₀U hfree
    have hH_le := hih_ball r hr1 hrk
    have h2k3_eq : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 2 * k)]; push_cast; ring
    have hballR : (G.edgeFinset.card : ℝ) ≤
        (2 * (k : ℝ) - 3) * ((S r).card : ℝ) +
          ((k - 1 : ℕ) : ℝ) * ((L r).card : ℝ) + nvPotential k (m - s r) (n - t r) := by
      have h1 : (G.edgeFinset.card : ℝ) ≤
          ((2 * k - 3 : ℕ) : ℝ) * ((S r).card : ℝ) +
            ((k - 1 : ℕ) : ℝ) * ((L r).card : ℝ) +
            ((G.induce ((Finset.univ \ S r : Finset V) : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast hball
      rw [h2k3_eq] at h1; linarith [h1, hH_le]
    have hdiff_pot : nvPotential k m n - nvPotential k (m - s r) (n - t r) =
        (2 * (k : ℝ) - 3) * (T - nvTerm k (m - s r) (n - t r)) +
          (2 * (k : ℝ) - 3) * ((S r).card : ℝ) := by
      have hms : ((m - s r : ℕ) : ℝ) = (m : ℝ) - (s r : ℝ) :=
        Nat.cast_sub (card_le_card inter_subset_right)
      have hnt : ((n - t r : ℕ) : ℝ) = (n : ℝ) - (t r : ℝ) :=
        Nat.cast_sub (card_le_card inter_subset_right)
      have hSc : ((S r).card : ℝ) = (s r : ℝ) + (t r : ℝ) := by exact_mod_cast hScard
      dsimp only [nvPotential, T]; rw [hms, hnt, hSc]; ring
    have hL_gt : (2 * (k : ℝ) - 3) * (T - nvTerm k (m - s r) (n - t r)) <
        ((k - 1 : ℕ) : ℝ) * ((L r).card : ℝ) := by linarith [hlt, hballR, hdiff_pot]
    have hterm_diff := nvTerm_diff_bound (k := k) (s := s r) (t := t r) (by omega) hm hn hmn
      (card_le_card inter_subset_right) (card_le_card inter_subset_right)
    have hmul : (2 * (k : ℝ) - 3) / 2 * u r * T ≤
        (2 * (k : ℝ) - 3) * (T - nvTerm k (m - s r) (n - t r)) := by
      calc (2 * (k : ℝ) - 3) / 2 * u r * T
          = (2 * (k : ℝ) - 3) * ((1 / 2 : ℝ) * u r * T) := by ring
        _ ≤ (2 * (k : ℝ) - 3) * (T - nvTerm k (m - s r) (n - t r)) :=
            mul_le_mul_of_nonneg_left (by simpa [u, T, mul_assoc] using hterm_diff) h2k3_pos.le
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hdiv_lt : (2 * (k : ℝ) - 3) / 2 * u r * T < ((L r).card : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      linarith [hL_gt, hmul]
    have hdiv : (2 * (k : ℝ) - 3) / 2 * u r * T / ((k - 1 : ℕ) : ℝ) < ((L r).card : ℝ) :=
      (div_lt_iff₀ hk1_pos).mpr hdiv_lt
    have hc_eq : (2 * (k : ℝ) - 3) / 2 * u r * T / ((k - 1 : ℕ) : ℝ) = c * u r * T := by
      rw [hk1_cast]; dsimp only [c]; field_simp [show (k : ℝ) - 1 ≠ 0 by linarith]
    linarith [hdiv, hc_eq]
  have hu_step : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      u r * (1 + c * (T / (if Even r then (m : ℝ) else (n : ℝ)))) ≤ u (r + 1) := by
    intro r hr1 hrk
    obtain ⟨heq_r, hdisj_r⟩ := hS_step r
    have hdisjUW : Disjoint U W := disjoint_coe.mp hUW.disjoint
    have hLb := hL_lb r hr1 hrk
    by_cases hrev : Even r
    · have hLrU : L r ⊆ U := (hL_parts r).1 hrev
      have hs_succ : s (r + 1) = s r + (L r).card := by
        dsimp only [s]; rw [heq_r, union_inter_distrib_right,
          card_union_of_disjoint (hdisj_r.mono inter_subset_left inter_subset_left),
          inter_eq_left.mpr hLrU]
      have ht_succ : t (r + 1) = t r := by
        dsimp only [t]; rw [heq_r, union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisjUW.mono hLrU Subset.rfl), union_empty]
      have hu_eq : u (r + 1) = u r + ((L r).card : ℝ) / (m : ℝ) := by
        dsimp only [u]; rw [hs_succ, ht_succ, Nat.cast_add]; ring
      have hdiv : c * u r * (T / (m : ℝ)) < ((L r).card : ℝ) / (m : ℝ) := by
        simpa [mul_div_assoc] using div_lt_div_of_pos_right hLb hmR
      simp only [hrev, ↓reduceIte]; linarith [hu_eq, hdiv]
    · have hLrW : L r ⊆ W := (hL_parts r).2 (Nat.not_even_iff_odd.mp hrev)
      have hs_succ : s (r + 1) = s r := by
        dsimp only [s]; rw [heq_r, union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisjUW.symm.mono hLrW Subset.rfl), union_empty]
      have ht_succ : t (r + 1) = t r + (L r).card := by
        dsimp only [t]; rw [heq_r, union_inter_distrib_right,
          card_union_of_disjoint (hdisj_r.mono inter_subset_left inter_subset_left),
          inter_eq_left.mpr hLrW]
      have hu_eq : u (r + 1) = u r + ((L r).card : ℝ) / (n : ℝ) := by
        dsimp only [u]; rw [hs_succ, ht_succ, Nat.cast_add]; ring
      have hdiv : c * u r * (T / (n : ℝ)) < ((L r).card : ℝ) / (n : ℝ) := by
        simpa [mul_div_assoc] using div_lt_div_of_pos_right hLb hnR
      simp only [hrev, ↓reduceIte]; linarith [hu_eq, hdiv]
  have hc_pos : 0 < c := div_pos h2k3_pos (by linarith)
  have hu_nonneg : ∀ r : ℕ, 0 ≤ u r := fun r ↦
    add_nonneg (div_nonneg (Nat.cast_nonneg _) hmR.le) (div_nonneg (Nat.cast_nonneg _) hnR.le)
  have hu_pair : ∀ r : ℕ, 1 ≤ r → r + 1 ≤ k → u r * (1 + c * x) ^ 2 ≤ u (r + 2) := by
    intro r hr1 hrk1
    have hstep1 := hu_step r hr1 (by omega)
    have hstep2 := hu_step (r + 1) (by omega) hrk1
    have hT0 : 0 ≤ T := nvTerm_nonneg k m n
    have hTm0 : 0 ≤ T / (m : ℝ) := div_nonneg hT0 hmR.le
    have hTn0 : 0 ≤ T / (n : ℝ) := div_nonneg hT0 hnR.le
    have hsum_ge : 2 * x ≤ T / (m : ℝ) + T / (n : ℝ) := by
      have hsq : 0 ≤ (T / (m : ℝ) - T / (n : ℝ)) ^ 2 := sq_nonneg _
      have hsum_sq : (2 * x) ^ 2 ≤ (T / (m : ℝ) + T / (n : ℝ)) ^ 2 := by
        calc (2 * x) ^ 2 = 4 * x ^ 2 := by ring
          _ ≤ 4 * ((T / (m : ℝ)) * (T / (n : ℝ))) := mul_le_mul_of_nonneg_left hprod (by norm_num)
          _ ≤ (T / (m : ℝ) + T / (n : ℝ)) ^ 2 := by linarith [hsq]
      exact le_of_sq_le_sq hsum_sq (add_nonneg hTm0 hTn0)
    have hprod_alg : (1 + c * x) ^ 2 ≤
        (1 + c * (T / (m : ℝ))) * (1 + c * (T / (n : ℝ))) := by
      have h1 : c * (2 * x) ≤ c * (T / (m : ℝ) + T / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_ge hc_pos.le
      have h2 : c ^ 2 * x ^ 2 ≤ c ^ 2 * ((T / (m : ℝ)) * (T / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod (sq_nonneg c)
      linarith [show (1 + c * x) ^ 2 = 1 + c * (2 * x) + c ^ 2 * x ^ 2 by ring,
        show (1 + c * (T / (m : ℝ))) * (1 + c * (T / (n : ℝ))) =
          1 + c * (T / (m : ℝ) + T / (n : ℝ)) + c ^ 2 * ((T / (m : ℝ)) * (T / (n : ℝ))) by ring]
    have hprod_ge : (1 + c * x) ^ 2 ≤
        (1 + c * (T / (if Even r then (m : ℝ) else (n : ℝ)))) *
          (1 + c * (T / (if Even (r + 1) then (m : ℝ) else (n : ℝ)))) := by
      by_cases hrev : Even r
      · simp only [hrev, Nat.not_even_iff_odd.mpr hrev.add_one, ↓reduceIte]; exact hprod_alg
      · simp only [hrev, (Nat.not_even_iff_odd.mp hrev).add_one, ↓reduceIte]
        exact hprod_alg.trans_eq (mul_comm _ _)
    have hpos2 : 0 ≤ 1 + c * (T / (if Even (r + 1) then (m : ℝ) else (n : ℝ))) := by
      by_cases hrev1 : Even (r + 1)
      · simp only [hrev1, ↓reduceIte]; exact add_nonneg zero_le_one (mul_nonneg hc_pos.le hTm0)
      · simp only [hrev1, ↓reduceIte]; exact add_nonneg zero_le_one (mul_nonneg hc_pos.le hTn0)
    calc u r * (1 + c * x) ^ 2
        ≤ u r * ((1 + c * (T / (if Even r then (m : ℝ) else (n : ℝ)))) *
            (1 + c * (T / (if Even (r + 1) then (m : ℝ) else (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left hprod_ge (hu_nonneg r)
      _ = u r * (1 + c * (T / (if Even r then (m : ℝ) else (n : ℝ)))) *
            (1 + c * (T / (if Even (r + 1) then (m : ℝ) else (n : ℝ)))) := by ring
      _ ≤ u (r + 1) * (1 + c * (T / (if Even (r + 1) then (m : ℝ) else (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hstep1 hpos2
      _ ≤ u (r + 2) := hstep2
  have hu_iter : ∀ q r : ℕ, 1 ≤ r → r + 2 * q ≤ k + 1 →
      u r * (1 + c * x) ^ (2 * q) ≤ u (r + 2 * q) := by
    intro q
    induction q with
    | zero => intro r _ _; simp
    | succ q ihq =>
      intro r hr1 hle
      have h1 := ihq r hr1 (by omega)
      have h2 := hu_pair (r + 2 * q) (by omega) (by omega)
      calc u r * (1 + c * x) ^ (2 * (q + 1))
          = u r * (1 + c * x) ^ (2 * q) * (1 + c * x) ^ 2 := by rw [mul_add, pow_add]; ring
        _ ≤ u (r + 2 * q) * (1 + c * x) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ u (r + 2 * (q + 1)) := by simpa [Nat.mul_add, add_assoc] using h2
  have hu2_gt : (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) / x ^ k < u 2 := by
    have hS2 : S 2 = {v₀} ∪ L 1 := by
      change (Finset.range 2).biUnion L = _
      rw [show Finset.range 2 = {0, 1} from rfl, Finset.biUnion_insert,
        Finset.singleton_biUnion, hL0]
    have hL1W : L 1 ⊆ W := (hL_parts 1).2 odd_one
    have hdisjUW : Disjoint U W := disjoint_coe.mp hUW.disjoint
    have hs2 : s 2 = 1 := by
      dsimp only [s]
      rw [hS2, union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisjUW.symm.mono hL1W Subset.rfl),
        union_empty, singleton_inter_of_mem hv₀U, card_singleton]
    have ht2 : t 2 = (L 1).card := by
      dsimp only [t]
      rw [hS2, union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp
        (hdisjUW.mono (singleton_subset_iff.mpr hv₀U) Subset.rfl), empty_union,
        inter_eq_left.mpr hL1W]
    have hu2_eq : u 2 = 1 / (m : ℝ) + ((L 1).card : ℝ) / (n : ℝ) := by
      dsimp only [u]; rw [hs2, ht2, Nat.cast_one]
    have hL1_div : nvPotential k m n / ((m : ℝ) * (n : ℝ)) < ((L 1).card : ℝ) / (n : ℝ) := by
      have := div_lt_div_of_pos_right hL1_card hnR; rwa [div_div] at this
    have hpot_div : (2 * (k : ℝ) - 3) * (1 / (m : ℝ) + (x / sy) / (m : ℝ)) ≤
        nvPotential k m n / ((m : ℝ) * (n : ℝ)) := by
      dsimp only [nvPotential, T]
      calc (2 * (k : ℝ) - 3) * (1 / (m : ℝ) + (x / sy) / (m : ℝ))
          ≤ (2 * (k : ℝ) - 3) * (1 / (m : ℝ) + (T / (n : ℝ)) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (by gcongr) h2k3_pos.le
        _ = (2 * (k : ℝ) - 3) * (T + (n : ℝ)) / ((m : ℝ) * (n : ℝ)) := by
            field_simp [hmR.ne', hnR.ne']; ring
        _ ≤ (2 * (k : ℝ) - 3) * (T + (m : ℝ) + (n : ℝ)) / ((m : ℝ) * (n : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h2k3_pos.le)
              (mul_pos hmR hnR).le
    rw [hu2_eq, hxk]
    have heq_lhs : (2 * (k : ℝ) - 2 + (2 * (k : ℝ) - 3) * x / sy) / (m : ℝ) =
        1 / (m : ℝ) + (2 * (k : ℝ) - 3) * (1 / (m : ℝ) + (x / sy) / (m : ℝ)) := by ring
    linarith [hL1_div, hpot_div, heq_lhs]
  have hxk_le : x ≤ 2 * (k : ℝ) - 2 := by
    rw [← pow_le_pow_iff_left₀ (by linarith : 0 ≤ x) (by linarith : 0 ≤ 2 * (k : ℝ) - 2)
      (by omega : k ≠ 0), hxk]
    exact hm_small
  have h1cx_pos : 0 < 1 + c * x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc_pos.le (by linarith))
  have hu_k1_gt_2 : 2 < u (k + 1) := by
    by_cases hkev : Even k
    · obtain ⟨r, _⟩ := hkev
      have h3step := hu_step 2 (by omega) (by omega)
      simp only [show Even 2 by decide, ↓reduceIte] at h3step
      have hiter := hu_iter (r - 1) 3 (by omega) (by omega)
      rw [show 3 + 2 * (r - 1) = k + 1 by omega, show 2 * (r - 1) = k - 2 by omega] at hiter
      have hstep2 : u 2 * (1 + c * (x * sy)) ≤ u (k + 1) / (1 + c * x) ^ (k - 2) := by
        rw [le_div_iff₀ (pow_pos h1cx_pos _)]
        have h1 : u 2 * (1 + c * (x * sy)) ≤ u 2 * (1 + c * (T / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (by gcongr) (hu_nonneg 2)
        exact (mul_le_mul_of_nonneg_right (h1.trans h3step) (pow_nonneg h1cx_pos.le _)).trans hiter
      exact case_one_even_alg hk hx1 hxk_le hsy1 hu2_gt hstep2
    · obtain ⟨r, _⟩ := Nat.not_even_iff_odd.mp hkev
      have h2step := hu_step 2 (by omega) (by omega)
      simp only [show Even 2 by decide, ↓reduceIte] at h2step
      have h3step := hu_step 3 (by omega) (by omega)
      simp only [show ¬ Even 3 by decide, ↓reduceIte] at h3step
      have hiter := hu_iter (r - 1) 4 (by omega) (by omega)
      rw [show 4 + 2 * (r - 1) = k + 1 by omega, show 2 * (r - 1) = k - 3 by omega] at hiter
      have hstep3 : u 2 * (1 + c * (x * sy)) * (1 + c * (x / sy)) ≤
          u (k + 1) / (1 + c * x) ^ (k - 3) := by
        rw [le_div_iff₀ (pow_pos h1cx_pos _)]
        have h1 : u 2 * (1 + c * (x * sy)) ≤ u 2 * (1 + c * (T / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (by gcongr) (hu_nonneg 2)
        have h2 : u 2 * (1 + c * (x * sy)) * (1 + c * (x / sy)) ≤
            u 3 * (1 + c * (T / (n : ℝ))) :=
          mul_le_mul (h1.trans h2step) (by gcongr)
            (add_nonneg zero_le_one (mul_nonneg hc_pos.le
              (div_nonneg (by linarith) (lt_of_lt_of_le zero_lt_one hsy1).le)))
            (hu_nonneg 3)
        exact (mul_le_mul_of_nonneg_right (h2.trans h3step) (pow_nonneg h1cx_pos.le _)).trans hiter
      exact case_one_odd_alg hk hx1 hxk_le hsy1 hu2_gt hstep3
  have hu_k1_le_2 : u (k + 1) ≤ 2 := by
    have hs_le : (s (k + 1) : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hmR).mpr (by exact_mod_cast card_le_card inter_subset_right)
    have ht_le : (t (k + 1) : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hnR).mpr (by exact_mod_cast card_le_card inter_subset_right)
    dsimp only [u]; linarith [hs_le, ht_le]
  linarith [hu_k1_gt_2, hu_k1_le_2]

private lemma case_two_contradiction {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {k : ℕ} (hk : 3 ≤ k)
    (hm : 1 ≤ U.card) (hmn : U.card ≤ W.card)
    (hm_large : (2 * (k : ℝ) - 2) ^ k < (U.card : ℝ))
    (hfree : (cycleGraph (2 * k)).Free G)
    (hdegU : ∀ u ∈ U, nvPotential k U.card W.card - nvPotential k (U.card - 1) W.card <
      (G.degree u : ℝ))
    (hdegW : ∀ w ∈ W, nvPotential k U.card W.card - nvPotential k U.card (W.card - 1) <
      (G.degree w : ℝ))
    {v₀ : V} (hv₀U : v₀ ∈ U)
    (hv₀_deg : nvPotential k U.card W.card / (U.card : ℝ) < (G.degree v₀ : ℝ)) :
    False := by
  classical
  set m : ℕ := U.card
  set n : ℕ := W.card
  have hn : 1 ≤ n := hm.trans hmn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  set T : ℝ := nvTerm k m n
  have hT_nonneg : 0 ≤ T := nvTerm_nonneg k m n
  let L : ℕ → Finset V := fun t ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)
  have hL0 : L 0 = {v₀} := by
    ext v; simp only [L, mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero,
      edist_eq_zero_iff]; exact eq_comm
  have hL1 : L 1 = G.neighborFinset v₀ := by ext v; simp [L, mem_neighborFinset]
  have hL1_card : nvPotential k m n / (m : ℝ) < ((L 1).card : ℝ) := by
    simpa [hL1, card_neighborFinset_eq_degree] using hv₀_deg
  have hL_parts : ∀ q : ℕ, (Even q → L q ⊆ U) ∧ (Odd q → L q ⊆ W) := fun q ↦ by
    have hp := card_edgeFinset_le_bfsBall_add_parts G hUW (by omega)
      (by omega : 1 ≤ 1) (by omega : 1 ≤ k) hv₀U hfree
    exact ⟨hp.1 q, hp.2.1 q⟩
  have hTn_ge : (2 * (k : ℝ) - 2) ^ 2 < T ^ 2 / ((m : ℝ) * (n : ℝ)) := by
    have hm2k : (2 * (k : ℝ) - 2) ^ 2 < (m : ℝ) ^ (2 / (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have h2k2_nonneg : 0 ≤ 2 * (k : ℝ) - 2 := by linarith
      have h1 : ((2 * (k : ℝ) - 2) ^ 2) ^ (k : ℝ) = ((2 * (k : ℝ) - 2) ^ k) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2k2_nonneg,
          ← Real.rpow_natCast, ← Real.rpow_mul h2k2_nonneg]
        ring_nf
      have h2 : ((m : ℝ) ^ (2 / (k : ℝ))) ^ (k : ℝ) = (m : ℝ) ^ 2 := by
        rw [← Real.rpow_mul hmR.le]
        have he : 2 / (k : ℝ) * (k : ℝ) = 2 := by field_simp [hk_ne]
        rw [he, Real.rpow_two]
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) hk_pos, h1, h2]
      exact pow_lt_pow_left₀ hm_large (pow_nonneg h2k2_nonneg _) (by omega)
    have hT2_ge : (m : ℝ) ^ (2 / (k : ℝ)) ≤ T ^ 2 / ((m : ℝ) * (n : ℝ)) := by
      obtain ⟨_, _, _, _, _, hprod⟩ := nvTerm_ratio_bounds hk hm hmn
      have hxk2 : (m : ℝ) ^ (2 / (k : ℝ)) = ((m : ℝ) ^ (1 / (k : ℝ))) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_mul hmR.le]; ring_nf
      rw [hxk2]
      calc ((m : ℝ) ^ (1 / (k : ℝ))) ^ 2 ≤ (T / (m : ℝ)) * (T / (n : ℝ)) := hprod
        _ = T ^ 2 / ((m : ℝ) * (n : ℝ)) := by ring
    exact lt_of_lt_of_le hm2k hT2_ge
  let side : ℕ → ℝ := fun i ↦ if Even i then (m : ℝ) else (n : ℝ)
  let eps : ℝ := 1 / (2 * (k : ℝ))
  let c : ℝ := (2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))
  let rho : ℕ → ℝ := fun i ↦ (1 - eps) * c * (T / side i)
  have hdeg_layer : ∀ i : ℕ, ∀ v ∈ L i,
      (2 * (k : ℝ) - 3) / 2 * (T / side i) + (2 * (k : ℝ) - 3) < (G.degree v : ℝ) := by
    intro i v hv
    by_cases hiev : Even i
    · have hdv := hdegU v ((hL_parts i).1 hiev hv)
      have hdiff : nvPotential k m n - nvPotential k (m - 1) n =
          (2 * (k : ℝ) - 3) * (T - nvTerm k (m - 1) n) + (2 * (k : ℝ) - 3) := by
        have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
        dsimp only [nvPotential, T]; rw [hm1]; ring
      have hterm := nvTerm_diff_bound (k := k) (s := 1) (t := 0)
        (by omega) hm hn hmn (by omega : 1 ≤ m) (by omega : 0 ≤ n)
      simp only [Nat.sub_zero, Nat.cast_one, Nat.cast_zero, zero_div, add_zero] at hterm
      have hmul : (2 * (k : ℝ) - 3) / 2 * (T / (m : ℝ)) ≤
          (2 * (k : ℝ) - 3) * (T - nvTerm k (m - 1) n) := by
        calc (2 * (k : ℝ) - 3) / 2 * (T / (m : ℝ))
            = (2 * (k : ℝ) - 3) * (1 / 2 * (1 / (m : ℝ)) * T) := by ring
          _ ≤ (2 * (k : ℝ) - 3) * (T - nvTerm k (m - 1) n) :=
              mul_le_mul_of_nonneg_left hterm h2k3_pos.le
      simp only [side, hiev, ↓reduceIte]; linarith [hdv, hdiff, hmul]
    · have hdv := hdegW v ((hL_parts i).2 (Nat.not_even_iff_odd.mp hiev) hv)
      have hdiff : nvPotential k m n - nvPotential k m (n - 1) =
          (2 * (k : ℝ) - 3) * (T - nvTerm k m (n - 1)) + (2 * (k : ℝ) - 3) := by
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
        dsimp only [nvPotential, T]; rw [hn1]; ring
      have hterm := nvTerm_diff_bound (k := k) (s := 0) (t := 1)
        (by omega) hm hn hmn (by omega : 0 ≤ m) (by omega : 1 ≤ n)
      simp only [Nat.sub_zero, Nat.cast_zero, zero_div, zero_add, Nat.cast_one] at hterm
      have hmul : (2 * (k : ℝ) - 3) / 2 * (T / (n : ℝ)) ≤
          (2 * (k : ℝ) - 3) * (T - nvTerm k m (n - 1)) := by
        calc (2 * (k : ℝ) - 3) / 2 * (T / (n : ℝ))
            = (2 * (k : ℝ) - 3) * (1 / 2 * (1 / (n : ℝ)) * T) := by ring
          _ ≤ (2 * (k : ℝ) - 3) * (T - nvTerm k m (n - 1)) :=
              mul_le_mul_of_nonneg_left hterm h2k3_pos.le
      simp only [side, hiev, ↓reduceIte]; linarith [hdv, hdiff, hmul]
  have hrec : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
      ((k - 1 : ℕ) : ℝ) * ((L (i + 1)).card : ℝ) ≥
        (2 * (k : ℝ) - 3) / 2 * (T / side i) * ((L i).card : ℝ) -
          ((k - 2 : ℕ) : ℝ) * ((L (i - 1)).card : ℝ) := by
    intro i hi1 hik
    have hnat := bfsLayer_deg_sum_le G hUW.isBipartite hk hi1 hik v₀ hfree
    have hcast : (∑ v ∈ L i, (G.degree v : ℝ)) ≤
        ((k - 2 : ℕ) : ℝ) * ((L (i - 1)).card : ℝ) +
          ((2 * k - 3 : ℕ) : ℝ) * ((L i).card : ℝ) +
          ((k - 1 : ℕ) : ℝ) * ((L (i + 1)).card : ℝ) := by exact_mod_cast hnat
    have h2k3 : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
      exact_mod_cast Nat.cast_sub (by omega : 3 ≤ 2 * k)
    rw [h2k3] at hcast
    have hsum_lb : ((2 * (k : ℝ) - 3) / 2 * (T / side i) + (2 * (k : ℝ) - 3)) *
        ((L i).card : ℝ) ≤ ∑ v ∈ L i, (G.degree v : ℝ) := by
      calc ((2 * (k : ℝ) - 3) / 2 * (T / side i) + (2 * (k : ℝ) - 3)) * ((L i).card : ℝ)
          = ∑ _v ∈ L i, ((2 * (k : ℝ) - 3) / 2 * (T / side i) + (2 * (k : ℝ) - 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ L i, (G.degree v : ℝ) := Finset.sum_le_sum fun v hv ↦ (hdeg_layer i v hv).le
    linarith [hcast, hsum_lb]
  have heps_nonneg : 0 ≤ eps := div_nonneg zero_le_one (by linarith)
  have heps1_pos : 0 < 1 - eps := by
    dsimp only [eps]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hcoef_step :
      ((k - 2 : ℕ) : ℝ) ≤
        eps * ((2 * (k : ℝ) - 3) / 2) * (T / side 1) * ((2 * (k : ℝ) - 3) * (T / (m : ℝ))) ∧
      ∀ i : ℕ, 1 ≤ i →
        ((k - 2 : ℕ) : ℝ) ≤
          eps * ((2 * (k : ℝ) - 3) / 2) * (T / side (i + 1)) * rho i := by
    have hside1 : (T / side 1) * (T / (m : ℝ)) = T ^ 2 / ((m : ℝ) * (n : ℝ)) := by
      simp only [side, show ¬ Even 1 by decide, ↓reduceIte]; ring
    have hside_pair : ∀ i : ℕ, (T / side (i + 1)) * (T / side i) =
        T ^ 2 / ((m : ℝ) * (n : ℝ)) := fun i ↦ by
      by_cases hiev : Even i
      · simp only [side, hiev, Nat.not_even_iff_odd.mpr hiev.add_one, ↓reduceIte]; ring
      · simp only [side, hiev, (Nat.not_even_iff_odd.mp hiev).add_one, ↓reduceIte]; ring
    have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    have hbase_poly :
        (k : ℝ) - 2 ≤ eps * ((2 * (k : ℝ) - 3) ^ 2 / 2) * (2 * (k : ℝ) - 2) ^ 2 := by
      dsimp only [eps]; rw [← sub_nonneg]
      have hcalc : 1 / (2 * (k : ℝ)) * ((2 * (k : ℝ) - 3) ^ 2 / 2) * (2 * (k : ℝ) - 2) ^ 2 -
          ((k : ℝ) - 2) =
          ((2 * (k : ℝ) - 3) ^ 2 * ((k : ℝ) - 1) ^ 2 - (k : ℝ) * ((k : ℝ) - 2)) / (k : ℝ) := by
        field_simp [hk_ne]
      rw [hcalc]; refine div_nonneg ?_ (by linarith); nlinarith
    have hstep_poly : (k : ℝ) - 2 ≤
        eps * (1 - eps) * ((2 * (k : ℝ) - 3) ^ 2 / (4 * ((k : ℝ) - 1))) *
          (2 * (k : ℝ) - 2) ^ 2 := by
      dsimp only [eps]; rw [← sub_nonneg]
      have hcalc : 1 / (2 * (k : ℝ)) * (1 - 1 / (2 * (k : ℝ))) *
          ((2 * (k : ℝ) - 3) ^ 2 / (4 * ((k : ℝ) - 1))) * (2 * (k : ℝ) - 2) ^ 2 -
          ((k : ℝ) - 2) =
          ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3) ^ 2 * ((k : ℝ) - 1) -
            4 * (k : ℝ) ^ 2 * ((k : ℝ) - 2)) / (4 * (k : ℝ) ^ 2) := by
        field_simp [hk_ne, hk1_ne]
      rw [hcalc]; refine div_nonneg ?_ (by positivity)
      have hshift : (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3) ^ 2 * ((k : ℝ) - 1) -
          4 * (k : ℝ) ^ 2 * ((k : ℝ) - 2) =
          8 * ((k : ℝ) - 3) ^ 4 + 56 * ((k : ℝ) - 3) ^ 3 +
            138 * ((k : ℝ) - 3) ^ 2 + 141 * ((k : ℝ) - 3) + 54 := by ring
      rw [hshift]
      have hk3' : 0 ≤ (k : ℝ) - 3 := by linarith
      positivity
    refine ⟨?_, fun i _ ↦ ?_⟩
    · have hid : eps * ((2 * (k : ℝ) - 3) / 2) * (T / side 1) *
          ((2 * (k : ℝ) - 3) * (T / (m : ℝ))) =
          eps * ((2 * (k : ℝ) - 3) ^ 2 / 2) * (T ^ 2 / ((m : ℝ) * (n : ℝ))) := by
        calc eps * ((2 * (k : ℝ) - 3) / 2) * (T / side 1) * ((2 * (k : ℝ) - 3) * (T / (m : ℝ)))
            = eps * ((2 * (k : ℝ) - 3) ^ 2 / 2) * ((T / side 1) * (T / (m : ℝ))) := by ring
          _ = eps * ((2 * (k : ℝ) - 3) ^ 2 / 2) * (T ^ 2 / ((m : ℝ) * (n : ℝ))) := by rw [hside1]
      rw [hid, hk2_cast]
      exact hbase_poly.trans (mul_le_mul_of_nonneg_left hTn_ge.le (by positivity))
    · have hid : eps * ((2 * (k : ℝ) - 3) / 2) * (T / side (i + 1)) * rho i =
          eps * (1 - eps) * ((2 * (k : ℝ) - 3) ^ 2 / (4 * ((k : ℝ) - 1))) *
            (T ^ 2 / ((m : ℝ) * (n : ℝ))) := by
        dsimp only [rho, c]
        calc eps * ((2 * (k : ℝ) - 3) / 2) * (T / side (i + 1)) *
              ((1 - eps) * ((2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))) * (T / side i))
            = eps * (1 - eps) * ((2 * (k : ℝ) - 3) ^ 2 / (4 * ((k : ℝ) - 1))) *
                ((T / side (i + 1)) * (T / side i)) := by field_simp [hk1_ne]; ring
          _ = eps * (1 - eps) * ((2 * (k : ℝ) - 3) ^ 2 / (4 * ((k : ℝ) - 1))) *
                (T ^ 2 / ((m : ℝ) * (n : ℝ))) := by rw [hside_pair i]
      rw [hid, hk2_cast]
      exact hstep_poly.trans
        (mul_le_mul_of_nonneg_left hTn_ge.le (mul_nonneg (mul_nonneg heps_nonneg heps1_pos.le)
          (div_nonneg (sq_nonneg _) (by linarith))))
  have hL1_gt : (2 * (k : ℝ) - 3) * (T / (m : ℝ)) < ((L 1).card : ℝ) := by
    have h1 : (2 * (k : ℝ) - 3) * T < nvPotential k m n := by dsimp only [nvPotential, T]; nlinarith
    have h2 := div_lt_div_of_pos_right h1 hmR
    rw [mul_div_assoc] at h2; exact h2.trans hL1_card
  have hT_pos : 0 < T := by
    by_contra hle
    have hT0 : T = 0 := le_antisymm (not_lt.mp hle) hT_nonneg
    rw [hT0] at hTn_ge
    have : 0 ≤ (2 * (k : ℝ) - 2) ^ 2 := sq_nonneg _
    nlinarith [show (0 : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ)) = 0 by simp]
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have h2k3_half_nonneg : (0 : ℝ) ≤ (2 * (k : ℝ) - 3) / 2 := by linarith
  have hgrowth : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ((L i).card : ℝ) > (2 * (k : ℝ) - 3) * (T / (m : ℝ)) * ∏ j ∈ Finset.Ico 1 i, rho j ∧
      (i ≤ k - 1 → rho i * ((L i).card : ℝ) ≤ ((L (i + 1)).card : ℝ)) := by
    intro i hi1 hik
    induction i, hi1 using Nat.le_induction with
    | base =>
      refine ⟨by simpa using hL1_gt, fun hk1 ↦ ?_⟩
      have hrec1 := hrec 1 le_rfl hk1
      have hL0_card : ((L (1 - 1)).card : ℝ) = 1 := by simp [hL0]
      rw [hL0_card, mul_one] at hrec1
      have hside1_pos : 0 < T / side 1 := by
        simp only [side, show ¬ Even 1 by decide, ↓reduceIte]; exact div_pos hT_pos hnR
      have hk2_le : ((k - 2 : ℕ) : ℝ) ≤
          eps * ((2 * (k : ℝ) - 3) / 2) * (T / side 1) * ((L 1).card : ℝ) :=
        hcoef_step.1.trans (mul_le_mul_of_nonneg_left hL1_gt.le
          (mul_nonneg (mul_nonneg heps_nonneg h2k3_half_nonneg) hside1_pos.le))
      have hmul_eq : ((k - 1 : ℕ) : ℝ) * rho 1 =
          (1 - eps) * ((2 * (k : ℝ) - 3) / 2) * (T / side 1) := by
        rw [hk1_cast]; dsimp only [rho, c]; field_simp [hk1_ne]
      have hstep : ((k - 1 : ℕ) : ℝ) * (rho 1 * ((L 1).card : ℝ)) ≤
          ((k - 1 : ℕ) : ℝ) * ((L 2).card : ℝ) := by
        calc ((k - 1 : ℕ) : ℝ) * (rho 1 * ((L 1).card : ℝ))
            = ((k - 1 : ℕ) : ℝ) * rho 1 * ((L 1).card : ℝ) := by ring
          _ = (1 - eps) * ((2 * (k : ℝ) - 3) / 2) * (T / side 1) * ((L 1).card : ℝ) := by
              rw [hmul_eq]
          _ = (2 * (k : ℝ) - 3) / 2 * (T / side 1) * ((L 1).card : ℝ) -
                eps * ((2 * (k : ℝ) - 3) / 2) * (T / side 1) * ((L 1).card : ℝ) := by ring
          _ ≤ (2 * (k : ℝ) - 3) / 2 * (T / side 1) * ((L 1).card : ℝ) - ((k - 2 : ℕ) : ℝ) := by
                linarith [hk2_le]
          _ ≤ ((k - 1 : ℕ) : ℝ) * ((L 2).card : ℝ) := hrec1
      exact le_of_mul_le_mul_left hstep (by rw [hk1_cast]; linarith)
    | succ s hs1 ihs =>
      obtain ⟨hs_gt, hs_step⟩ := ihs (by omega)
      have hs_le := hs_step (by omega)
      have hrho_pos_s : 0 < rho s := by
        have hs_pos : 0 < side s := by dsimp only [side]; split_ifs <;> [exact hmR; exact hnR]
        dsimp only [rho, c]
        exact mul_pos (mul_pos heps1_pos (div_pos h2k3_pos (by linarith))) (div_pos hT_pos hs_pos)
      have hs_prod_gt :
          (2 * (k : ℝ) - 3) * (T / (m : ℝ)) * ∏ j ∈ Finset.Ico 1 (s + 1), rho j <
            ((L (s + 1)).card : ℝ) := by
        rw [Finset.prod_Ico_succ_top hs1]
        calc (2 * (k : ℝ) - 3) * (T / (m : ℝ)) * ((∏ j ∈ Finset.Ico 1 s, rho j) * rho s)
            = rho s * ((2 * (k : ℝ) - 3) * (T / (m : ℝ)) * ∏ j ∈ Finset.Ico 1 s, rho j) := by ring
          _ < rho s * ((L s).card : ℝ) := mul_lt_mul_of_pos_left hs_gt hrho_pos_s
          _ ≤ ((L (s + 1)).card : ℝ) := hs_le
      refine ⟨hs_prod_gt, fun hs_k1 ↦ ?_⟩
      have hrec_s := hrec (s + 1) (by omega) hs_k1
      rw [show s + 1 - 1 = s by omega] at hrec_s
      have hside_s1 : 0 ≤ T / side (s + 1) := div_nonneg hT_pos.le
        (by dsimp only [side]; split_ifs <;> [exact hmR.le; exact hnR.le])
      have hk2_le : ((k - 2 : ℕ) : ℝ) * ((L s).card : ℝ) ≤
          eps * ((2 * (k : ℝ) - 3) / 2) * (T / side (s + 1)) * ((L (s + 1)).card : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right (hcoef_step.2 s hs1) (Nat.cast_nonneg (L s).card)
        have h2 := mul_le_mul_of_nonneg_left hs_le
          (mul_nonneg (mul_nonneg heps_nonneg h2k3_half_nonneg) hside_s1)
        calc ((k - 2 : ℕ) : ℝ) * ((L s).card : ℝ)
            ≤ eps * ((2 * (k : ℝ) - 3) / 2) * (T / side (s + 1)) * rho s * ((L s).card : ℝ) := h1
          _ = eps * ((2 * (k : ℝ) - 3) / 2) * (T / side (s + 1)) *
                (rho s * ((L s).card : ℝ)) := by ring
          _ ≤ eps * ((2 * (k : ℝ) - 3) / 2) * (T / side (s + 1)) * ((L (s + 1)).card : ℝ) := h2
      have hmul_eq : ((k - 1 : ℕ) : ℝ) * rho (s + 1) =
          (1 - eps) * ((2 * (k : ℝ) - 3) / 2) * (T / side (s + 1)) := by
        rw [hk1_cast]; dsimp only [rho, c]; field_simp [hk1_ne]
      have hstep : ((k - 1 : ℕ) : ℝ) * (rho (s + 1) * ((L (s + 1)).card : ℝ)) ≤
          ((k - 1 : ℕ) : ℝ) * ((L (s + 1 + 1)).card : ℝ) := by
        calc ((k - 1 : ℕ) : ℝ) * (rho (s + 1) * ((L (s + 1)).card : ℝ))
            = ((k - 1 : ℕ) : ℝ) * rho (s + 1) * ((L (s + 1)).card : ℝ) := by ring
          _ = (1 - eps) * ((2 * (k : ℝ) - 3) / 2) * (T / side (s + 1)) *
                ((L (s + 1)).card : ℝ) := by rw [hmul_eq]
          _ = (2 * (k : ℝ) - 3) / 2 * (T / side (s + 1)) * ((L (s + 1)).card : ℝ) -
                eps * ((2 * (k : ℝ) - 3) / 2) * (T / side (s + 1)) *
                  ((L (s + 1)).card : ℝ) := by ring
          _ ≤ (2 * (k : ℝ) - 3) / 2 * (T / side (s + 1)) * ((L (s + 1)).card : ℝ) -
                ((k - 2 : ℕ) : ℝ) * ((L s).card : ℝ) := by linarith [hk2_le]
          _ ≤ ((k - 1 : ℕ) : ℝ) * ((L (s + 1 + 1)).card : ℝ) := hrec_s
      exact le_of_mul_le_mul_left hstep (by rw [hk1_cast]; linarith)
  have hLk_gt := (hgrowth k (by omega) le_rfl).1
  have hprod_eval : (2 * (k : ℝ) - 3) * (T / (m : ℝ)) * ∏ j ∈ Finset.Ico 1 k, rho j =
      (2 * (k : ℝ) - 3) * ((1 - eps) * c) ^ (k - 1) * side k := by
    have hconst : ∀ j ∈ Finset.Ico 1 k, rho j = ((1 - eps) * c) * (T / side j) := fun _ _ ↦ rfl
    rw [Finset.prod_congr rfl hconst, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Ico, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
    have hcount : ∀ r : ℕ, 1 ≤ r →
        (m : ℝ) * ∏ j ∈ Finset.Ico 1 r, side j =
          (m : ℝ) ^ (1 + (r - 1) / 2) * (n : ℝ) ^ (r / 2) := by
      intro r hr1
      induction r, hr1 using Nat.le_induction with
      | base => simp
      | succ r hr1 ihr =>
        rw [Finset.prod_Ico_succ_top hr1]
        calc (m : ℝ) * ((∏ j ∈ Finset.Ico 1 r, side j) * side r)
            = ((m : ℝ) * ∏ j ∈ Finset.Ico 1 r, side j) * side r := by ring
          _ = (m : ℝ) ^ (1 + (r - 1) / 2) * (n : ℝ) ^ (r / 2) * side r := by rw [ihr]
          _ = (m : ℝ) ^ (1 + (r + 1 - 1) / 2) * (n : ℝ) ^ ((r + 1) / 2) := by
              by_cases hrev : Even r
              · have ⟨q, _⟩ := hrev
                simp only [side, hrev, ↓reduceIte,
                  show 1 + (r + 1 - 1) / 2 = 1 + (r - 1) / 2 + 1 by omega,
                  show (r + 1) / 2 = r / 2 by omega, pow_succ]; ring
              · have ⟨q, _⟩ := Nat.not_even_iff_odd.mp hrev
                simp only [side, hrev, ↓reduceIte,
                  show 1 + (r + 1 - 1) / 2 = 1 + (r - 1) / 2 by omega,
                  show (r + 1) / 2 = r / 2 + 1 by omega, pow_succ]; ring
    have hT_div_side : T * T ^ (k - 1) / ((m : ℝ) * ∏ j ∈ Finset.Ico 1 k, side j) = side k := by
      rw [← pow_succ', show k - 1 + 1 = k by omega, hcount k (by omega)]
      by_cases hkev : Even k
      · have ⟨r, _⟩ := hkev
        have hTk : T ^ k = (m : ℝ) ^ (k / 2 + 1) * (n : ℝ) ^ (k / 2) := by
          dsimp only [T]
          rw [nvTerm_even_of_le hkev hmn, mul_pow,
            ← Real.rpow_natCast ((m : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ)))) k,
            ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) k,
            ← Real.rpow_mul hmR.le, ← Real.rpow_mul hnR.le]
          have hkc : (k : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (by omega : k = 2 * r)
          have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          rw [show ((k : ℝ) + 2) / (2 * (k : ℝ)) * (k : ℝ) = ((r + 1 : ℕ) : ℝ) by
              rw [hkc]; push_cast; field_simp [hr_ne],
            show (1 / 2 : ℝ) * (k : ℝ) = (r : ℝ) by rw [hkc]; ring,
            Real.rpow_natCast, Real.rpow_natCast, show k / 2 = r by omega]
        rw [hTk, show 1 + (k - 1) / 2 = k / 2 by omega]
        simp only [side, hkev, ↓reduceIte, pow_succ']
        have hden : (m : ℝ) ^ (k / 2) * (n : ℝ) ^ (k / 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ hmR.ne') (pow_ne_zero _ hnR.ne')
        rw [show (m : ℝ) * (m : ℝ) ^ (k / 2) * (n : ℝ) ^ (k / 2) =
          (m : ℝ) * ((m : ℝ) ^ (k / 2) * (n : ℝ) ^ (k / 2)) by ring, mul_div_cancel_right₀ _ hden]
      · have ⟨r, _⟩ := Nat.not_even_iff_odd.mp hkev
        have hTk : T ^ k = (m : ℝ) ^ ((k + 1) / 2) * (n : ℝ) ^ ((k - 1) / 2 + 1) := by
          dsimp only [T, nvTerm]
          simp only [hkev, ↓reduceIte]
          rw [← Real.rpow_natCast (((m : ℝ) * (n : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ)))) k,
            ← Real.rpow_mul (mul_nonneg hmR.le hnR.le)]
          have he : ((k : ℝ) + 1) / (2 * (k : ℝ)) * (k : ℝ) = ((r + 1 : ℕ) : ℝ) := by
            have hkc : (k : ℝ) + 1 = 2 * ((r + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k + 1 = 2 * (r + 1))
            field_simp [hk_ne]; linarith
          rw [he, Real.rpow_natCast, mul_pow, show (k + 1) / 2 = r + 1 by omega,
            show (k - 1) / 2 = r by omega]
        rw [hTk, show 1 + (k - 1) / 2 = (k + 1) / 2 by omega, show k / 2 = (k - 1) / 2 by omega]
        simp only [side, hkev, ↓reduceIte, pow_succ']
        have hden : (m : ℝ) ^ ((k + 1) / 2) * (n : ℝ) ^ ((k - 1) / 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ hmR.ne') (pow_ne_zero _ hnR.ne')
        rw [show (m : ℝ) ^ ((k + 1) / 2) * ((n : ℝ) * (n : ℝ) ^ ((k - 1) / 2)) =
          (n : ℝ) * ((m : ℝ) ^ ((k + 1) / 2) * (n : ℝ) ^ ((k - 1) / 2)) by ring,
          mul_div_cancel_right₀ _ hden]
    calc (2 * (k : ℝ) - 3) * (T / (m : ℝ)) *
          (((1 - eps) * c) ^ (k - 1) * (T ^ (k - 1) / ∏ j ∈ Finset.Ico 1 k, side j))
        = (2 * (k : ℝ) - 3) * ((1 - eps) * c) ^ (k - 1) *
            (T * T ^ (k - 1) / ((m : ℝ) * ∏ j ∈ Finset.Ico 1 k, side j)) := by ring
      _ = (2 * (k : ℝ) - 3) * ((1 - eps) * c) ^ (k - 1) * side k := by rw [hT_div_side]
  have hLk_le : ((L k).card : ℝ) ≤ side k := by
    by_cases hkev : Even k
    · simp only [side, hkev, ↓reduceIte]; exact_mod_cast card_le_card ((hL_parts k).1 hkev)
    · simp only [side, hkev, ↓reduceIte]
      exact_mod_cast card_le_card ((hL_parts k).2 (Nat.not_even_iff_odd.mp hkev))
  have hpref := case_two_prefactor_gt_one hk
  have hside_pos : 0 < side k := by dsimp only [side]; split_ifs <;> [exact hmR; exact hnR]
  have hgt_side : side k < ((L k).card : ℝ) := by
    have h1 : side k < (2 * (k : ℝ) - 3) * ((1 - eps) * c) ^ (k - 1) * side k := by
      have := mul_lt_mul_of_pos_right hpref hside_pos
      simpa [eps, c] using this
    linarith [hLk_gt, hprod_eval, h1]
  linarith [hLk_le, hgt_side]

private lemma erase_vertex_induce_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {m : ℕ}
    (hfree : (cycleGraph m).Free G) {u : V} (hu : u ∈ U) :
    let G'' := G.induce ((Finset.univ.erase u : Finset V) : Set V)
    let U'' : Finset (Finset.univ.erase u : Finset V) :=
        Finset.univ.filter fun x ↦ x.val ∈ U.erase u
    let W'' : Finset (Finset.univ.erase u : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ W
    G''.IsBipartiteWith (U'' : Set _) (W'' : Set _) ∧
      U''.card = U.card - 1 ∧ W''.card = W.card ∧
      (cycleGraph m).Free G'' ∧
      (G''.edgeFinset.card : ℝ) + (G.degree u : ℝ) = (G.edgeFinset.card : ℝ) := by
  classical
  intro G'' U'' W''
  have hdisj : Disjoint U W := disjoint_coe.mp hUW.disjoint
  refine ⟨⟨Set.disjoint_left.mpr fun x hxU hxW ↦ ?_, fun x y hadj ↦ ?_⟩, ?_, ?_, fun ⟨f⟩ ↦ ?_, ?_⟩
  · simp only [U'', W'', mem_coe, mem_filter, mem_univ, true_and] at hxU hxW
    exact Finset.disjoint_left.mp hdisj (mem_of_mem_erase hxU) hxW
  · have hxne : x.val ≠ u := (mem_erase.mp x.property).1
    have hyne : y.val ≠ u := (mem_erase.mp y.property).1
    rcases hUW.mem_of_adj hadj with ⟨hxU, hyW⟩ | ⟨hxW, hyU⟩
    · exact Or.inl ⟨mem_coe.mpr (mem_filter.mpr ⟨mem_univ x, mem_erase.mpr ⟨hxne, hxU⟩⟩),
        mem_coe.mpr (mem_filter.mpr ⟨mem_univ y, hyW⟩)⟩
    · exact Or.inr ⟨mem_coe.mpr (mem_filter.mpr ⟨mem_univ x, hxW⟩),
        mem_coe.mpr (mem_filter.mpr ⟨mem_univ y, mem_erase.mpr ⟨hyne, hyU⟩⟩)⟩
  · rw [← card_erase_of_mem hu]
    exact card_bij (fun x _ ↦ x.val) (fun _ hx ↦ (mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, mem_erase.mpr ⟨ne_of_mem_erase hx, mem_univ x⟩⟩,
        mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)
  · exact card_bij (fun x _ ↦ x.val) (fun _ hx ↦ (mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, mem_erase.mpr ⟨fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hw),
        mem_univ w⟩⟩, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩)
  · exact hfree ⟨(Copy.induce G ((Finset.univ.erase u : Finset V) : Set V)).comp f⟩
  · exact_mod_cast card_edgeFinset_erase_add_degree G u

private lemma card_edgeFinset_le_nvPotential_of_le {k : ℕ} (hk : 3 ≤ k) :
    ∀ (N : ℕ) {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V),
      U.card + W.card ≤ N →
      G.IsBipartiteWith (U : Set V) (W : Set V) →
      (cycleGraph (2 * k)).Free G →
      (G.edgeFinset.card : ℝ) ≤ nvPotential k U.card W.card := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro V _ G _ U W hN hUW hfree
    have hordered : ∀ (A B : Finset V), A.card + B.card ≤ N → A.card ≤ B.card →
        G.IsBipartiteWith (A : Set V) (B : Set V) → (cycleGraph (2 * k)).Free G →
        (G.edgeFinset.card : ℝ) ≤ nvPotential k A.card B.card := by
      intro A B hN' hmn hAB hfree'
      classical
      by_cases hA0 : A.card = 0
      · rw [card_edgeFinset_eq_zero_of_left_empty hAB (Finset.card_eq_zero.mp hA0), Nat.cast_zero]
        exact nvPotential_nonneg (by omega) _ _
      by_cases hB0 : B.card = 0
      · rw [card_edgeFinset_eq_zero_of_right_empty hAB (Finset.card_eq_zero.mp hB0), Nat.cast_zero]
        exact nvPotential_nonneg (by omega) _ _
      have hm : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
      have hn : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
      by_contra hlt
      push Not at hlt
      have hdegA : ∀ u ∈ A, nvPotential k A.card B.card -
          nvPotential k (A.card - 1) B.card < (G.degree u : ℝ) := fun u hu ↦ by
        obtain ⟨hA''B'', hA''_card, hB''_card, hG''_free, hsplit⟩ :=
          erase_vertex_induce_bipartite G hAB hfree' hu
        have hih := ih _ (by rw [hA''_card, hB''_card]; omega) _ _ _ le_rfl hA''B'' hG''_free
        rw [hA''_card, hB''_card] at hih
        linarith
      have hdegB : ∀ w ∈ B, nvPotential k A.card B.card -
          nvPotential k A.card (B.card - 1) < (G.degree w : ℝ) := fun w hw ↦ by
        obtain ⟨hB''A'', hB''_card, hA''_card, hG''_free, hsplit⟩ :=
          erase_vertex_induce_bipartite G hAB.symm hfree' hw
        have hih := ih _ (by rw [hB''_card, hA''_card]; omega) _ _ _ le_rfl hB''A''.symm hG''_free
        rw [hB''_card, hA''_card] at hih
        linarith
      obtain ⟨v₀, hv₀A, hv₀_deg⟩ :=
        exists_vertex_degree_gt_of_sum_gt G hAB (card_pos.mp hm) hlt
      by_cases hm_small : (A.card : ℝ) ≤ (2 * (k : ℝ) - 2) ^ k
      · refine case_one_contradiction hAB hk hm hmn hm_small hfree' hlt hv₀A hv₀_deg ?_
        intro r hr1 hrk
        dsimp only
        let S : Finset V := (Finset.range r).biUnion fun t ↦
          Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)
        obtain ⟨_, _, hSA_pos, _, hApart, hBpart, hHbip, hHfree, _⟩ :=
          card_edgeFinset_le_bfsBall_add_parts G hAB (by omega) hr1 hrk hv₀A hfree'
        let H := G.induce ((Finset.univ \ S : Finset V) : Set V)
        let A'' : Finset (Finset.univ \ S : Finset V) := Finset.univ.filter fun z ↦ z.val ∈ A \ S
        let B'' : Finset (Finset.univ \ S : Finset V) := Finset.univ.filter fun z ↦ z.val ∈ B \ S
        have hA''_eq : A''.card = A.card - (S ∩ A).card := Nat.eq_sub_of_add_eq hApart
        have hB''_eq : B''.card = B.card - (S ∩ B).card := Nat.eq_sub_of_add_eq hBpart
        have hlt_N : A''.card + B''.card < N := by
          calc A''.card + B''.card
              = (A.card - (S ∩ A).card) + (B.card - (S ∩ B).card) := by rw [hA''_eq, hB''_eq]
            _ < A.card + B.card :=
                Nat.add_lt_add_of_lt_of_le (Nat.sub_lt hm hSA_pos) (Nat.sub_le _ _)
            _ ≤ N := hN'
        have hih := ih (A''.card + B''.card) hlt_N H A'' B'' le_rfl hHbip hHfree
        rwa [hA''_eq, hB''_eq] at hih
      · exact case_two_contradiction hAB hk hm hmn (lt_of_not_ge hm_small) hfree' hdegA hdegB
          hv₀A hv₀_deg
    rcases le_total U.card W.card with hmn | hnm
    · exact hordered U W hN hmn hUW hfree
    · rw [nvPotential_symm k U.card W.card]
      exact hordered W U (by omega) hnm hUW.symm hfree

end GeneralBound

/-! ### Main Naor–Verstraëte Theorems -/

section NaorVerstraete

/-- **Naor–Verstraëte asymmetric even-cycle theorem (sharp even-`k` form)**: for even `k ≥ 2`,
disjoint finite parts `U, W`, and any `C_{2k}`-free graph `G` with
`G.IsBipartiteWith (U : Set V) (W : Set V)`,
`e(G) ≤ (2 k - 3) * (|U|^((k + 2) / (2k)) * |W|^(1/2) + |U| + |W|)`. -/
theorem card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul_even {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {k : ℕ} (hk : 2 ≤ k) (hkeven : Even k)
    (hfree : (cycleGraph (2 * k)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (2 * (k : ℝ) - 3) *
        ((U.card : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * (W.card : ℝ) ^ (1 / 2 : ℝ) +
          (U.card : ℝ) + (W.card : ℝ)) := by
  classical
  obtain ⟨hAB, hA_card, hB_card, hE_card, hH_free⟩ := exists_fintype_bipartite_eq_edgeFinset hUW
  set H := G.induce ((U ∪ W : Finset V) : Set V)
  set A : Finset (U ∪ W : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ U
  set B : Finset (U ∪ W : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ W
  rw [← hE_card, ← hA_card, ← hB_card]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hkst := card_edgeFinset_le_of_free_cycleGraph_four hAB (hH_free hfree)
    push_cast
    have hpow1 : (A.card : ℝ) ^ (((2 : ℝ) + 2) / (2 * 2)) = (A.card : ℝ) := by
      have : ((2 : ℝ) + 2) / (2 * 2) = 1 := by norm_num
      rw [this, Real.rpow_one]
    rw [hpow1]
    linarith [Nat.cast_nonneg (α := ℝ) A.card]
  · have hbd := card_edgeFinset_le_nvPotential_of_le hk3 (A.card + B.card) H A B le_rfl
      hAB (hH_free hfree)
    have hterm := nvTerm_even_le (k := k) (m := A.card) (n := B.card) hk hkeven
    have h2k3_nonneg : 0 ≤ 2 * (k : ℝ) - 3 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    dsimp only [nvPotential] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (by linarith) h2k3_nonneg)

/-- **Naor–Verstraëte asymmetric bipartite even-cycle theorem**: for `k ≥ 2`, finite disjoint
parts `U, W`, and any `C_{2k}`-free bipartite graph `G` with
`G.IsBipartiteWith (U : Set V) (W : Set V)`,
`e(G) ≤ (2 k - 3) * ((|U| * |W|)^((k + 1) / (2k)) + |U| + |W|)`. -/
theorem card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {k : ℕ} (hk : 2 ≤ k)
    (hfree : (cycleGraph (2 * k)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (2 * (k : ℝ) - 3) *
        (((U.card : ℝ) * (W.card : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) +
          (U.card : ℝ) + (W.card : ℝ)) := by
  classical
  by_cases hkeven : Even k
  · have hmono : ∀ A B : Finset V, A.card ≤ B.card →
        (A.card : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * (B.card : ℝ) ^ (1 / 2 : ℝ) ≤
          ((A.card : ℝ) * (B.card : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := by
      intro A B hAB_card
      by_cases hA0 : A.card = 0
      · simp [hA0, Real.zero_rpow (by positivity : (((k : ℝ) + 2) / (2 * (k : ℝ))) ≠ 0),
          Real.zero_rpow (by positivity : (((k : ℝ) + 1) / (2 * (k : ℝ))) ≠ 0)]
      · have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
        have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le hA_pos (by exact_mod_cast hAB_card)
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        have hr1 : (A.card : ℝ) ^ (1 / (k : ℝ)) ≤
            ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / (2 * (k : ℝ))) := by
          have hsq : (A.card : ℝ) ^ (2 : ℕ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
            rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hAB_card) hA_pos.le
          have hr := Real.rpow_le_rpow (by positivity) hsq (by positivity : 0 ≤ 1 / (2 * (k : ℝ)))
          rwa [← Real.rpow_natCast (A.card : ℝ) 2, ← Real.rpow_mul hA_pos.le,
            show (2 : ℕ) * (1 / (2 * (k : ℝ))) = 1 / (k : ℝ) by push_cast; field_simp [hk_ne]] at hr
        have hexp1 : (A.card : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) =
            (A.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_add hA_pos,
            show (1 / 2 : ℝ) + 1 / (k : ℝ) = ((k : ℝ) + 2) / (2 * (k : ℝ)) by field_simp [hk_ne]]
        have hexp2 : ((A.card : ℝ) * (B.card : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) =
            ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / 2 : ℝ) *
              ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / (2 * (k : ℝ))) := by
          rw [← Real.rpow_add (mul_pos hA_pos hB_pos),
            show (1 / 2 : ℝ) + 1 / (2 * (k : ℝ)) = ((k : ℝ) + 1) / (2 * (k : ℝ)) by
              field_simp [hk_ne]]
        calc (A.card : ℝ) ^ (((k : ℝ) + 2) / (2 * (k : ℝ))) * (B.card : ℝ) ^ (1 / 2 : ℝ)
            = ((A.card : ℝ) ^ (1 / 2 : ℝ) * (B.card : ℝ) ^ (1 / 2 : ℝ)) *
                (A.card : ℝ) ^ (1 / (k : ℝ)) := by rw [hexp1]; ring
          _ = ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 / (k : ℝ)) := by
              rw [Real.mul_rpow hA_pos.le hB_pos.le]
          _ ≤ ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / 2 : ℝ) *
                ((A.card : ℝ) * (B.card : ℝ)) ^ (1 / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hr1 (by positivity)
          _ = ((A.card : ℝ) * (B.card : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := hexp2.symm
    have h2k3_nonneg : 0 ≤ 2 * (k : ℝ) - 3 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rcases le_total U.card W.card with hle | hle
    · have hbd := card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul_even
        hUW hk hkeven hfree
      have hterm := hmono U W hle
      exact hbd.trans (mul_le_mul_of_nonneg_left (by linarith) h2k3_nonneg)
    · have hbd := card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul_even
        hUW.symm hk hkeven hfree
      have hterm := hmono W U hle
      rw [mul_comm (W.card : ℝ) (U.card : ℝ)] at hterm
      exact hbd.trans (mul_le_mul_of_nonneg_left (by linarith) h2k3_nonneg)
  · have hk3 : 3 ≤ k := by
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact False.elim (hkeven (by decide))
      · exact hgt
    obtain ⟨hAB, hA_card, hB_card, hE_card, hH_free⟩ := exists_fintype_bipartite_eq_edgeFinset hUW
    set H := G.induce ((U ∪ W : Finset V) : Set V)
    set A : Finset (U ∪ W : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ U
    set B : Finset (U ∪ W : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ W
    rw [← hE_card, ← hA_card, ← hB_card]
    have hbd := card_edgeFinset_le_nvPotential_of_le hk3 (A.card + B.card) H A B le_rfl
      hAB (hH_free hfree)
    simpa [nvPotential, nvTerm, hkeven] using hbd

/-- **Naor–Verstraëte asymmetric bipartite even-cycle theorem** (existential constant form):
for every `k ≥ 2`, there exists `C > 0` such that every finite `C_{2k}`-free bipartite graph `G`
with `G.IsBipartiteWith (U : Set V) (W : Set V)` satisfies
`e(G) ≤ C * ((|U| * |W|)^((k + 1) / (2k)) + |U| + |W|)`. -/
theorem exists_card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul.{u} {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} (G : SimpleGraph V) [Fintype G.edgeSet] (U W : Finset V),
        G.IsBipartiteWith (U : Set V) (W : Set V) →
        (cycleGraph (2 * k)).Free G →
        (G.edgeFinset.card : ℝ) ≤
          C * (((U.card : ℝ) * (W.card : ℝ)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) +
            (U.card : ℝ) + (W.card : ℝ)) :=
  ⟨2 * (k : ℝ) - 3, by linarith [show (2 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk],
    fun _ _ _ _ hUW hfree ↦ card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul hUW hk hfree⟩

end NaorVerstraete

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: `K_{1,3}` is bipartite with displayed parts of sizes `1` and `3`,
nonempty (`≠ ⊥`), and `C_4`-free. -/
theorem isBipartiteWith_completeBipartiteGraph_one_three_free_cycleGraph_four :
    let U : Finset (Fin 1 ⊕ Fin 3) := Finset.univ.map ⟨.inl, Sum.inl_injective⟩
    let W : Finset (Fin 1 ⊕ Fin 3) := Finset.univ.map ⟨.inr, Sum.inr_injective⟩
    (completeBipartiteGraph (Fin 1) (Fin 3)).IsBipartiteWith (U : Set _) (W : Set _) ∧
      (cycleGraph 4).Free (completeBipartiteGraph (Fin 1) (Fin 3)) ∧
      completeBipartiteGraph (Fin 1) (Fin 3) ≠ ⊥ := by
  intro U W
  have hU : (U : Set (Fin 1 ⊕ Fin 3)) = Set.range Sum.inl := by
    ext x; cases x with | inl val => simp [U, Fin.eq_zero val] | inr _ => simp [U]
  have hW : (W : Set (Fin 1 ⊕ Fin 3)) = Set.range Sum.inr := by ext x; cases x <;> simp [W]
  refine ⟨by rw [hU, hW]; exact IsBipartiteWith.completeBipartiteGraph (Fin 1) (Fin 3),
    fun ⟨f⟩ ↦ ?_, fun hbot ↦ ?_⟩
  · have hstep : ∀ {a b : Fin 1 ⊕ Fin 3},
        (completeBipartiteGraph (Fin 1) (Fin 3)).Adj a b → a.isLeft ≠ b.isLeft := by
      rintro (a | a) (b | b) h <;> simp at h ⊢
    have h01 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
    have h12 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2))
    have h23 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
    have hleft : ∀ {i j : Fin 4}, (f i).isLeft → (f j).isLeft → i = j := fun {i j} hi hj ↦ by
      apply f.injective
      rcases hfi : f i with a | a <;> rcases hfj : f j with b | b
      · exact congrArg Sum.inl (Subsingleton.elim a b)
      all_goals simp_all
    by_cases h0 : (f 0).isLeft
    · have h2 : (f 2).isLeft := by cases (f 1).isLeft <;> cases h2 : (f 2).isLeft <;> simp_all
      exact absurd (hleft h0 h2) (by decide)
    · have h1 : (f 1).isLeft := by cases hb : (f 1).isLeft <;> simp_all
      have h3 : (f 3).isLeft := by cases (f 2).isLeft <;> cases hb : (f 3).isLeft <;> simp_all
      exact absurd (hleft h1 h3) (by decide)
  · simpa [hbot] using (by simp : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (.inl 0) (.inr 0))

/-- Negative witness: `K_{2,2}` is bipartite with displayed parts of sizes `2` and `2`, and
contains a copy of `C_4`. -/
theorem not_free_cycleGraph_four_completeBipartiteGraph_two_two_isBipartiteWith :
    let U : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map ⟨.inl, Sum.inl_injective⟩
    let W : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map ⟨.inr, Sum.inr_injective⟩
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsBipartiteWith (U : Set _) (W : Set _) ∧
      ¬ (cycleGraph 4).Free (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  intro U W
  have hU : (U : Set (Fin 2 ⊕ Fin 2)) = Set.range Sum.inl := by ext x; cases x <;> simp [U]
  have hW : (W : Set (Fin 2 ⊕ Fin 2)) = Set.range Sum.inr := by ext x; cases x <;> simp [W]
  refine ⟨by rw [hU, hW]; exact IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 2),
    fun hfree ↦ ?_⟩
  let g : Fin 4 → Fin 2 ⊕ Fin 2
    | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  have hg_adj : ∀ {u v : Fin 4}, (cycleGraph 4).Adj u v →
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (g u) (g v) := by
    have hpar : ∀ u v : Fin 4, (cycleGraph 4).Adj u v → (u.val + v.val) % 2 = 1 := by decide
    intro u v huv; have := hpar u v huv; fin_cases u <;> fin_cases v <;> simp_all [g]
  have hg_inj : Function.Injective g := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [g]
  exact hfree ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩

end Witnesses

end SimpleGraph
