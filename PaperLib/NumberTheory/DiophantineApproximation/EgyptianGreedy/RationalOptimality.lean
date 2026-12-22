/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EgyptianGreedy.Underapprox

import Mathlib.Algebra.BigOperators.Fin

/-!
# All-Length Greedy Optimality for Rational Fractions $p / q$ with $p \mid q + 1$

This module establishes Nathanson's explicit product-plus-one greedy expansion for rational
fractions $p / q \in (0, 1]$ with $p \mid q + 1$ and his all-length unique best Egyptian
underapproximation theorem for $p / q \in (0, 1)$ satisfying $p \mid q + 1$ (Nathanson 2023),
generalizing Soundararajan's optimality theorem for Sylvester's sequence at $\theta = 1$.

Every declaration in this module is proved unconditionally under standard Lean axioms.

## Main results

- `Real.egyptianGreedy_div_add_one_zero`, `Real.egyptianGreedyRem_div_add_one`,
  `Real.egyptianGreedy_div_add_one_eq_prod_add_one`: explicit initial denominator, closed-form
  remainder formula, and product-plus-one denominator recurrence for `p / q` when `0 < p ≤ q` and
  `p ∣ q + 1`.
- `Real.isUniqueBestEgyptianUnderapprox_of_dvd_add_one`,
  `Real.isUniqueBestEgyptianUnderapprox_two_fifths`: Nathanson's all-length unique best
  underapproximation theorem for `0 < p < q` with `p ∣ q + 1`, and its `2 / 5` specialization.

## References

- M. B. Nathanson, *"Underapproximation by Egyptian fractions"*, *J. Number Theory* **242**
  (2023), 208–234, `doi:10.1016/j.jnt.2022.07.005`.
- D. R. Curtiss, *"On Kellogg's Diophantine Problem"*, *Amer. Math. Monthly* **29** (1922),
  no. 10, 380–387, `doi:10.1080/00029890.1922.11986179`.
- K. Soundararajan (2005).
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University
  Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
- R. K. Guy, *Unsolved Problems in Number Theory*, Problem Books in Mathematics, Springer, 2004,
  `doi:10.1007/978-0-387-26677-0`.
* Hung Viet Chu, *A Threshold for the Best Two-term Underapproximation by Egyptian Fractions*,
  arXiv:2306.12564 (2023) (source licensed under CC BY 4.0).

## Tags

Egyptian fractions, greedy algorithm, Nathanson theorem, underapproximation
-/

public section

namespace Real

/-! ### 1. Explicit Greedy Expansion When $p \mid q + 1$ -/

/-- When `0 < p ≤ q` and `p ∣ q + 1`, the initial greedy denominator of `p / q` is
`(q + 1) / p`. -/
theorem egyptianGreedy_div_add_one_zero {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hdvd : p ∣ q + 1) :
    egyptianGreedy ((p : ℝ) / q) 0 = (q + 1) / p := by
  set u : ℕ := (q + 1) / p
  have hpu : p * u = q + 1 := Nat.mul_div_cancel' hdvd
  have hu2 : 2 ≤ u := by
    have : p < p * u := by omega
    nlinarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hu_pos : (0 : ℝ) < u := by positivity
  have hu_sub_pos : (0 : ℝ) < (u : ℝ) - 1 := by
    have : (2 : ℝ) ≤ u := by exact_mod_cast hu2
    linarith
  have hpu_real : (p : ℝ) * u = (q : ℝ) + 1 := by exact_mod_cast hpu
  have hlow : 1 / (u : ℝ) < (p : ℝ) / q := by
    rw [div_lt_div_iff₀ hu_pos hq_pos]
    linarith
  have hhigh : (p : ℝ) / q ≤ 1 / ((u : ℝ) - 1) := by
    rw [div_le_div_iff₀ hq_pos hu_sub_pos]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [egyptianGreedy_zero]
  exact (egyptianGreedyStep_eq_iff (div_pos hp_pos hq_pos) hu2).mpr ⟨hlow, hhigh⟩

/-- When `0 < p ≤ q` and `p ∣ q + 1`, for every `n : ℕ` the `(n + 1)`-st greedy remainder of
`p / q` equals `1 / (q * ∏ i ∈ Finset.range (n + 1), a_i)`. -/
theorem egyptianGreedyRem_div_add_one {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hdvd : p ∣ q + 1) (n : ℕ) :
    egyptianGreedyRem ((p : ℝ) / q) (n + 1) =
      1 / ((q : ℝ) * ∏ i ∈ Finset.range (n + 1), (egyptianGreedy ((p : ℝ) / q) i : ℝ)) := by
  have ha0 : egyptianGreedy ((p : ℝ) / q) 0 = (q + 1) / p :=
    egyptianGreedy_div_add_one_zero hp hpq hdvd
  have hpa0 : p * egyptianGreedy ((p : ℝ) / q) 0 = q + 1 := by
    rw [ha0]
    exact Nat.mul_div_cancel' hdvd
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have ha0_pos : (0 : ℝ) < egyptianGreedy ((p : ℝ) / q) 0 :=
    Nat.cast_pos.mpr (egyptianGreedy_pos _ 0)
  have hrem1 : egyptianGreedyRem ((p : ℝ) / q) 1 =
      1 / ((q * egyptianGreedy ((p : ℝ) / q) 0 : ℕ) : ℝ) := by
    rw [egyptianGreedyRem_succ, egyptianGreedyRem_zero, Nat.cast_mul]
    have hpa0_real : (p : ℝ) * (egyptianGreedy ((p : ℝ) / q) 0 : ℝ) = (q : ℝ) + 1 := by
      exact_mod_cast hpa0
    field_simp
    linarith
  have hshift : egyptianGreedyRem ((p : ℝ) / q) (n + 1) =
      egyptianGreedyRem (1 / ((q * egyptianGreedy ((p : ℝ) / q) 0 : ℕ) : ℝ)) n := by
    rw [Nat.add_comm n 1, egyptianGreedyRem_add, hrem1]
  have hqa0_pos : 0 < q * egyptianGreedy ((p : ℝ) / q) 0 :=
    Nat.mul_pos (by omega) (egyptianGreedy_pos _ 0)
  rw [hshift, egyptianGreedyRem_one_div_nat hqa0_pos n, Nat.cast_mul]
  have htail :
      ∏ i ∈ Finset.range n,
        (egyptianGreedy (1 / ((q : ℝ) * (egyptianGreedy ((p : ℝ) / q) 0 : ℝ))) i : ℝ) =
      ∏ i ∈ Finset.range n, (egyptianGreedy ((p : ℝ) / q) (i + 1) : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.add_comm i 1, egyptianGreedy_add, hrem1, Nat.cast_mul]
  rw [htail, Finset.prod_range_succ']
  ring

/-- When `0 < p ≤ q` and `p ∣ q + 1`, for every `n : ℕ` the `(n + 1)`-st greedy denominator of
`p / q` satisfies the product-plus-one recurrence
`a_{n + 1} = q * (∏ i ∈ Finset.range (n + 1), a_i) + 1`. -/
theorem egyptianGreedy_div_add_one_eq_prod_add_one {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hdvd : p ∣ q + 1) (n : ℕ) :
    egyptianGreedy ((p : ℝ) / q) (n + 1) =
      q * (∏ i ∈ Finset.range (n + 1), egyptianGreedy ((p : ℝ) / q) i) + 1 := by
  set P : ℕ := q * ∏ i ∈ Finset.range (n + 1), egyptianGreedy ((p : ℝ) / q) i
  have hP_pos : 0 < P :=
    Nat.mul_pos (by omega) (Finset.prod_pos fun i _ ↦ egyptianGreedy_pos _ i)
  have hP_cast : (P : ℝ) =
      (q : ℝ) * ∏ i ∈ Finset.range (n + 1), (egyptianGreedy ((p : ℝ) / q) i : ℝ) := by
    simp only [P, Nat.cast_mul, Nat.cast_prod]
  rw [egyptianGreedy_def, egyptianGreedyRem_div_add_one hp hpq hdvd n, ← hP_cast,
    egyptianGreedyStep_one_div_nat hP_pos]

/-! ### 2. All-Length Unique Best Underapproximations When $p \mid q + 1$ -/

private lemma one_div_mul_prod_le_sub_sum {p q d : ℕ} (hpq : p < q)
    {x : Fin d → ℕ} (hx_pos : ∀ i, 0 < x i)
    (hlt : (∑ i : Fin d, 1 / (x i : ℝ)) < (p : ℝ) / q) :
    1 / ((q : ℝ) * ∏ i : Fin d, (x i : ℝ)) ≤ (p : ℝ) / q - ∑ i : Fin d, 1 / (x i : ℝ) := by
  set P : ℕ := ∏ i : Fin d, x i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ hx_pos i
  have hP_real : (P : ℝ) = ∏ i : Fin d, (x i : ℝ) := by simp [P]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hP_real_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
  have hx_dvd : ∀ i : Fin d, x i ∣ P := fun i ↦
    Finset.dvd_prod_of_mem x (Finset.mem_univ i)
  let N : ℤ := (p : ℤ) * P - (q : ℤ) * ∑ i : Fin d, (P / x i : ℕ)
  have hsum_eq : ∑ i : Fin d, 1 / (x i : ℝ) =
      ((∑ i : Fin d, (P / x i : ℕ) : ℕ) : ℝ) / P := by
    rw [eq_div_iff hP_real_pos.ne', Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hx_ne : (x i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hx_pos i).ne'
    have hmul : ((P / x i : ℕ) : ℝ) * (x i : ℝ) = (P : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hx_dvd i)
    rw [one_div, inv_mul_eq_div, div_eq_iff hx_ne]
    exact hmul.symm
  have hdiff_eq : (p : ℝ) / q - ∑ i : Fin d, 1 / (x i : ℝ) = (N : ℝ) / ((q : ℝ) * P) := by
    rw [hsum_eq, div_sub_div _ _ hq_pos.ne' hP_real_pos.ne']
    dsimp only [N]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast]
  have hN_pos : 0 < N := by
    have hdiff_pos : 0 < (N : ℝ) / ((q : ℝ) * P) := by
      rw [← hdiff_eq]
      exact sub_pos.mpr hlt
    have hdenom_pos : 0 < (q : ℝ) * P := mul_pos hq_pos hP_real_pos
    have hN_real_pos : (0 : ℝ) < N := by
      have := mul_pos hdiff_pos hdenom_pos
      rwa [div_mul_cancel₀ _ hdenom_pos.ne'] at this
    exact_mod_cast hN_real_pos
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
  rw [← hP_real, hdiff_eq]
  exact div_le_div_of_nonneg_right h1_le_N (mul_pos hq_pos hP_real_pos).le

private lemma prod_Iic_shift_lt_of_max_suffix {m s : ℕ} {a x : Fin (m + 1) → ℕ}
    (hx_pos : ∀ i, 0 < x i) (hs_lt : s < m)
    (hs_prod : ∏ i ∈ Finset.Ici ⟨s, by omega⟩, a i ≤ ∏ i ∈ Finset.Ici ⟨s, by omega⟩, x i)
    (hmax : ∀ t : Fin (m + 1),
      ∏ i ∈ Finset.Ici t, a i ≤ ∏ i ∈ Finset.Ici t, x i → t.val ≤ s)
    {j : ℕ} (hj_lt : j < m - s) :
    ∏ i : Fin (j + 1), a ⟨s + i.val, by omega⟩ <
      ∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩ := by
  by_contra! hge
  let t : Fin (m + 1) := ⟨s + j + 1, by omega⟩
  have split_Ici : ∀ f : Fin (m + 1) → ℕ,
      ∏ i ∈ Finset.Ici ⟨s, by omega⟩, f i =
        (∏ i : Fin (j + 1), f ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, f i := fun f ↦ by
    have hdisj : Disjoint (Finset.Ico ⟨s, by omega⟩ t) (Finset.Ici t) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Ico] at hi1
      rw [Finset.mem_Ici] at hi2
      exact (lt_of_lt_of_le hi1.2 hi2).false
    have hunion : Finset.Ico ⟨s, by omega⟩ t ∪ Finset.Ici t = Finset.Ici ⟨s, by omega⟩ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ici, Fin.le_def, Fin.lt_def, t]
      omega
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_bij
      (fun (i : Fin (m + 1)) (hi : i ∈ Finset.Ico ⟨s, by omega⟩ t) ↦
        (⟨i.val - s, by
          simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hi
          dsimp only [t] at hi
          omega⟩ : Fin (j + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_Ico, Fin.le_def] at hi₁ hi₂
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun (k : Fin (j + 1)) _ ↦ by
        refine ⟨⟨s + k.val, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_Ico, Fin.le_def, Fin.lt_def]
          exact ⟨by simp, by dsimp only [t]; omega⟩
        · exact Fin.ext (by simp))
      (fun i hi ↦ by
        simp only [Finset.mem_Ico, Fin.le_def] at hi
        congr 1
        exact Fin.ext (by dsimp only; omega))
  have hmul : (∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, a i ≤
      (∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, x i := by
    calc (∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, a i
        ≤ (∏ i : Fin (j + 1), a ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, a i :=
          Nat.mul_le_mul_right _ hge
      _ = ∏ i ∈ Finset.Ici ⟨s, by omega⟩, a i := (split_Ici a).symm
      _ ≤ ∏ i ∈ Finset.Ici ⟨s, by omega⟩, x i := hs_prod
      _ = (∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, x i :=
          split_Ici x
  have hpx_pos : 0 < ∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩ :=
    Finset.prod_pos fun _ _ ↦ hx_pos _
  have ht_le := hmax t (Nat.le_of_mul_le_mul_left hmul hpx_pos)
  simp only [t] at ht_le
  omega

private lemma prod_Iic_shift_eq_prod_Ici {m s : ℕ} (hs : s ≤ m) (f : Fin (m + 1) → ℕ) :
    ∏ i : Fin (m - s + 1), f ⟨s + i.val, by omega⟩ =
      ∏ i ∈ Finset.Ici ⟨s, by omega⟩, f i := by
  refine Finset.prod_bij (fun i _ ↦ ⟨s + i.val, by omega⟩)
    (fun i _ ↦ Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (Nat.le_add_right s i.val)))
    (fun i₁ _ i₂ _ heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega))
    (fun t ht ↦ by
      simp only [Finset.mem_Ici, Fin.le_def] at ht
      refine ⟨⟨t.val - s, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ t.isLt) s)⟩,
        Finset.mem_univ _, ?_⟩
      exact Fin.ext (by dsimp only; omega))
    (fun _ _ ↦ rfl)

private lemma prod_Iic_shift_eq_prod_fin {m s v : ℕ} (hvs : s + v ≤ m + 1)
    (f : Fin (m + 1) → ℕ) (k : Fin v) :
    ∏ i ∈ Finset.Iic k, f ⟨s + i.val, by omega⟩ =
      ∏ i : Fin (k.val + 1), f ⟨s + i.val, by omega⟩ :=
  Finset.prod_bij
    (fun i hi ↦ ⟨i.val, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_Iic.mpr (by simp [Fin.le_def]; omega), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_split_at {n s : ℕ} (hs : s ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ i : Fin s, f ⟨i.val, by omega⟩) + ∑ i : Fin (n - s), f ⟨s + i.val, by omega⟩ := by
  have hle :
      (∑ i : Fin (s + (n - s)), f ⟨i.val, by omega⟩) =
        (∑ i : Fin s, f ⟨i.val, by omega⟩) + ∑ i : Fin (n - s), f ⟨s + i.val, by omega⟩ := by
    rw [Fin.sum_univ_add]
    simp
  rw [← hle]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_fin_shift_congr {a b n s : ℕ} (hab : a = b)
    (hs_a : s + a ≤ n) (hs_b : s + b ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin a, f ⟨s + i.val, by omega⟩ = ∑ i : Fin b, f ⟨s + i.val, by omega⟩ := by
  subst hab
  rfl

/-- Nathanson's optimality theorem for `p ∣ q + 1`: if `0 < p < q` and `p ∣ q + 1`, then for
every `m : ℕ` the greedy algorithm gives the unique best `m`-term underapproximation of `p / q`. -/
theorem isUniqueBestEgyptianUnderapprox_of_dvd_add_one {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hdvd : p ∣ q + 1) (m : ℕ) :
    IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) m := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h0 : 0 < (p : ℝ) / q := div_pos hp_pos hq_pos
  have h1 : (p : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hpq.le)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | d
    · exact isUniqueBestEgyptianUnderapprox_zero h0
    refine isUniqueBestEgyptianUnderapprox_of_monotone h0 h1 fun x hx_pos hx_mono hle hlt ↦ ?_
    let a : Fin (d + 1) → ℕ := fun i ↦ egyptianGreedy ((p : ℝ) / q) i
    have ha_pos : ∀ i, 0 < a i := fun i ↦ egyptianGreedy_pos _ i
    -- Step 1: Compare remainders to bound the total product `∏ a ≤ ∏ x`.
    have hx_sub_ge : 1 / ((q : ℝ) * ∏ i : Fin (d + 1), (x i : ℝ)) ≤
        (p : ℝ) / q - ∑ i : Fin (d + 1), 1 / (x i : ℝ) :=
      one_div_mul_prod_le_sub_sum hpq hx_pos hlt
    have ha_sub_eq : (p : ℝ) / q - ∑ i : Fin (d + 1), 1 / (a i : ℝ) =
        1 / ((q : ℝ) * ∏ i : Fin (d + 1), (a i : ℝ)) := by
      have hr := egyptianGreedyRem_div_add_one hp hpq.le hdvd d
      rw [egyptianGreedyRem_eq_sub_sum, ← Fin.sum_univ_eq_sum_range,
        ← Fin.prod_univ_eq_prod_range] at hr
      exact hr
    have hprod_total : ∏ i : Fin (d + 1), a i ≤ ∏ i : Fin (d + 1), x i := by
      have hdiv_le : 1 / ((q : ℝ) * ∏ i : Fin (d + 1), (x i : ℝ)) ≤
          1 / ((q : ℝ) * ∏ i : Fin (d + 1), (a i : ℝ)) := by
        linarith only [hle, hx_sub_ge, ha_sub_eq]
      have ha_prod_pos : (0 : ℝ) < ∏ i : Fin (d + 1), (a i : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (ha_pos i)
      have hx_prod_pos : (0 : ℝ) < ∏ i : Fin (d + 1), (x i : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hx_pos i)
      have hmul_le := (one_div_le_one_div (mul_pos hq_pos hx_prod_pos)
        (mul_pos hq_pos ha_prod_pos)).mp hdiv_le
      have hle_real : ∏ i : Fin (d + 1), (a i : ℝ) ≤ ∏ i : Fin (d + 1), (x i : ℝ) :=
        le_of_mul_le_mul_left hmul_le hq_pos
      rw [← Nat.cast_prod, ← Nat.cast_prod] at hle_real
      exact Nat.cast_le.mp hle_real
    -- Step 2: Choose the maximal index `s` with suffix product `∏_{i ≥ s} a_i ≤ ∏_{i ≥ s} x_i`.
    let S_set : Finset (Fin (d + 1)) :=
      Finset.univ.filter fun t ↦ ∏ i ∈ Finset.Ici t, a i ≤ ∏ i ∈ Finset.Ici t, x i
    have h0_mem : (0 : Fin (d + 1)) ∈ S_set := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hIci0 : Finset.Ici (0 : Fin (d + 1)) = Finset.univ := by
        ext i
        simp
      rw [hIci0]
      exact hprod_total
    let s : Fin (d + 1) := S_set.max' ⟨0, h0_mem⟩
    have hs_mem : s ∈ S_set := S_set.max'_mem ⟨0, h0_mem⟩
    have hs_prod : ∏ i ∈ Finset.Ici s, a i ≤ ∏ i ∈ Finset.Ici s, x i :=
      (Finset.mem_filter.mp hs_mem).2
    have hmax : ∀ t : Fin (d + 1),
        ∏ i ∈ Finset.Ici t, a i ≤ ∏ i ∈ Finset.Ici t, x i → t.val ≤ s.val := fun t ht ↦
      Fin.le_def.mp (S_set.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
    -- Step 3: If `s = d`, apply induction on the length-`d` prefix and match the last term.
    by_cases hs_last : s.val = d
    · have hs_eq : s = Fin.last d := Fin.ext hs_last
      have hIci_last : Finset.Ici (Fin.last d) = {Fin.last d} := by
        ext i
        simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.val_last, Fin.ext_iff]
        have hi_lt : i.val < d + 1 := i.isLt
        omega
      have hlast_le : a (Fin.last d) ≤ x (Fin.last d) := by
        rw [hs_eq, hIci_last, Finset.prod_singleton, Finset.prod_singleton] at hs_prod
        exact hs_prod
      have hlast_inv_le : 1 / (x (Fin.last d) : ℝ) ≤ 1 / (a (Fin.last d) : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (ha_pos _)) (Nat.cast_le.mpr hlast_le)
      have ha_split : ∑ i : Fin (d + 1), 1 / (a i : ℝ) =
          (∑ i : Fin d, 1 / (a i.castSucc : ℝ)) + 1 / (a (Fin.last d) : ℝ) :=
        Fin.sum_univ_castSucc _
      have hx_split : ∑ i : Fin (d + 1), 1 / (x i : ℝ) =
          (∑ i : Fin d, 1 / (x i.castSucc : ℝ)) + 1 / (x (Fin.last d) : ℝ) :=
        Fin.sum_univ_castSucc _
      have hprefix_le : ∑ i : Fin d, 1 / (a i.castSucc : ℝ) ≤
          ∑ i : Fin d, 1 / (x i.castSucc : ℝ) := by
        linarith only [ha_split, hx_split, hle, hlast_inv_le]
      have hprefix_lt : (∑ i : Fin d, 1 / (x i.castSucc : ℝ)) < (p : ℝ) / q := by
        have hpos_last : (0 : ℝ) < 1 / (x (Fin.last d) : ℝ) :=
          one_div_pos.mpr (Nat.cast_pos.mpr (hx_pos _))
        linarith only [hx_split, hlt, hpos_last]
      have ih_prefix := ih d (Nat.lt_succ_self d)
      have hx_prefix : (fun i : Fin d ↦ x i.castSucc) = fun i ↦ a i.castSucc :=
        ih_prefix.eq_egyptianGreedy_of_monotone (fun i ↦ hx_pos i.castSucc)
          (fun i j hij ↦ hx_mono (Fin.castSucc_le_castSucc_iff.mpr hij)) hprefix_lt hprefix_le
      have hlast_inv_ge : 1 / (a (Fin.last d) : ℝ) ≤ 1 / (x (Fin.last d) : ℝ) := by
        have hsum_eq : ∑ i : Fin d, 1 / (x i.castSucc : ℝ) =
            ∑ i : Fin d, 1 / (a i.castSucc : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [congrFun hx_prefix i]
        linarith only [ha_split, hx_split, hle, hsum_eq]
      have hx_last : x (Fin.last d) = a (Fin.last d) := by
        have heq_inv : 1 / (x (Fin.last d) : ℝ) = 1 / (a (Fin.last d) : ℝ) :=
          hlast_inv_le.antisymm hlast_inv_ge
        simp only [one_div] at heq_inv
        exact_mod_cast inv_injective heq_inv
      ext i
      exact Fin.lastCases hx_last (fun j ↦ congrFun hx_prefix j) i
    -- Step 4: If `s < d`, Ambro–Barcău–Muirhead on the suffix contradicts bestness of `s`.
    · exfalso
      have hs_lt : s.val < d := by omega
      let v : ℕ := d - s.val + 1
      let a' : Fin v → ℕ := fun i ↦ a ⟨s.val + i.val, by omega⟩
      let x' : Fin v → ℕ := fun i ↦ x ⟨s.val + i.val, by omega⟩
      have hprod_k : ∀ k : Fin v, ∏ i ∈ Finset.Iic k, a' i ≤ ∏ i ∈ Finset.Iic k, x' i := by
        intro k
        by_cases hk_last : k.val = d - s.val
        · have hIic_eq : Finset.Iic k = Finset.univ := by
            ext i
            simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
            omega
          rw [hIic_eq]
          change ∏ i : Fin (d - s.val + 1), a ⟨s.val + i.val, by omega⟩ ≤
            ∏ i : Fin (d - s.val + 1), x ⟨s.val + i.val, by omega⟩
          rw [prod_Iic_shift_eq_prod_Ici (m := d) (s := s.val) (by omega) a,
            prod_Iic_shift_eq_prod_Ici (m := d) (s := s.val) (by omega) x]
          exact hs_prod
        · have hlt_j := prod_Iic_shift_lt_of_max_suffix (m := d) (s := s.val)
            hx_pos hs_lt hs_prod hmax (j := k.val) (by omega)
          change ∏ i ∈ Finset.Iic k, a ⟨s.val + i.val, by omega⟩ ≤
            ∏ i ∈ Finset.Iic k, x ⟨s.val + i.val, by omega⟩
          rw [prod_Iic_shift_eq_prod_fin (by omega) a k,
            prod_Iic_shift_eq_prod_fin (by omega) x k]
          exact hlt_j.le
      have hne_a'x' : x' ≠ a' := by
        intro heq
        have h0_lt := prod_Iic_shift_lt_of_max_suffix (m := d) (s := s.val)
          hx_pos hs_lt hs_prod hmax (j := 0) (by omega)
        rw [Fin.prod_univ_one] at h0_lt
        have heq0 := congrFun heq ⟨0, by omega⟩
        dsimp only [a', x'] at heq0
        have heq0' : x ⟨s.val, by omega⟩ = a ⟨s.val, by omega⟩ := by simpa using heq0
        have h0_lt' : a ⟨s.val, by omega⟩ < x ⟨s.val, by omega⟩ := by simpa using h0_lt
        omega
      have htail_lt : ∑ i : Fin v, 1 / (x' i : ℝ) < ∑ i : Fin v, 1 / (a' i : ℝ) :=
        sum_inv_lt_sum_inv_of_prod_le_nat (fun i ↦ ha_pos _) (fun i ↦ hx_pos _)
          (fun i j hij ↦ hx_mono (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij s.val)))
          hne_a'x' hprod_k
      have hsplit_a := sum_split_at (n := d + 1) (s := s.val) (by omega) fun i ↦ 1 / (a i : ℝ)
      have hsplit_x := sum_split_at (n := d + 1) (s := s.val) (by omega) fun i ↦ 1 / (x i : ℝ)
      have htail_eq_a : ∑ i : Fin (d + 1 - s.val), 1 / (a ⟨s.val + i.val, by omega⟩ : ℝ) =
          ∑ i : Fin v, 1 / (a' i : ℝ) :=
        sum_fin_shift_congr (by omega) (by omega) (by omega) fun i ↦ 1 / (a i : ℝ)
      have htail_eq_x : ∑ i : Fin (d + 1 - s.val), 1 / (x ⟨s.val + i.val, by omega⟩ : ℝ) =
          ∑ i : Fin v, 1 / (x' i : ℝ) :=
        sum_fin_shift_congr (by omega) (by omega) (by omega) fun i ↦ 1 / (x i : ℝ)
      have hpref_strict : ∑ i : Fin s.val, 1 / (a ⟨i.val, by omega⟩ : ℝ) <
          ∑ i : Fin s.val, 1 / (x ⟨i.val, by omega⟩ : ℝ) := by
        linarith only [hle, hsplit_a, hsplit_x, htail_eq_a, htail_eq_x, htail_lt]
      have hpref_under : (∑ i : Fin s.val, 1 / (x ⟨i.val, by omega⟩ : ℝ)) < (p : ℝ) / q := by
        have htail_nonneg : 0 ≤ ∑ i : Fin v, 1 / (x' i : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith only [hlt, hsplit_x, htail_eq_x, htail_nonneg]
      have hbest_s := ((isBestEgyptianUnderapprox_iff _ _).mp (ih s.val (by omega)).isBest).2
        (fun i ↦ x ⟨i.val, by omega⟩) (fun i ↦ hx_pos _) hpref_under
      change ∑ i : Fin s.val, 1 / (x ⟨i.val, by omega⟩ : ℝ) ≤
        ∑ i : Fin s.val, 1 / (a ⟨i.val, by omega⟩ : ℝ) at hbest_s
      exact not_lt_of_ge hbest_s hpref_strict

/-- Concrete instance at `2 / 5` (`2 ∣ 5 + 1`): every `m`-term greedy underapproximation of `2 / 5`
is uniquely best. -/
theorem isUniqueBestEgyptianUnderapprox_two_fifths (m : ℕ) :
    IsUniqueBestEgyptianUnderapprox ((2 : ℝ) / 5) m := by
  simpa only [Nat.cast_ofNat] using isUniqueBestEgyptianUnderapprox_of_dvd_add_one (p := 2) (q := 5)
    (by decide) (by decide) (by decide) m

end Real
