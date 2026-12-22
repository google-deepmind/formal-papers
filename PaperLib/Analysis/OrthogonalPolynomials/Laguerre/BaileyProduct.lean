module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Bailey's Generalized Laguerre Product Identity

This module establishes Bailey's multiplication formula for generalized Laguerre polynomials
`Polynomial.genLaguerre` over any characteristic-zero field and its Gamma-normalized real
specialization, together with explicit low-degree specializations at `n = 1` and `n = 2`.

1. **Bailey's Laguerre product identity**: over any field `K` of characteristic zero,
   `L_n^{(α)}(x) * L_n^{(α)}(y)` expands as a sum over `0 ≤ k ≤ n` of
   `((n - k)! / n!) * choose (α + n) (n - k) / k! * (x * y)^k * L_{n - k}^{(α + 2k)}(x + y)`,
   with a Gamma-function form for real `α > -1`.
2. **Low-degree specializations**: explicit formulas for `L_1^{(α)}(x) * L_1^{(α)}(y)` and
   `L_2^{(α)}(x) * L_2^{(α)}(y)` over any characteristic-zero field.

## Main declarations

* `Polynomial.genLaguerre_mul_genLaguerre_eq_sum`: Bailey's product identity over any field `K`
  of characteristic zero.
* `Polynomial.genLaguerre_mul_genLaguerre_gamma_eq_sum`: Gamma-normalized real Bailey identity
  for `-1 < α`.
* `Polynomial.genLaguerre_mul_genLaguerre_one`,
  `Polynomial.genLaguerre_mul_genLaguerre_two`: explicit specializations at `n = 1` and `n = 2`.

## References

* S. M. Nagiyev, A. M. Jafarova, E. I. Jafarov, *The Wigner function of a semiconfined harmonic
  oscillator model with a position-dependent effective mass*, arXiv:2302.12673 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

/-! ### 1. Bailey's Laguerre Product Identity -/

section BaileyAlgebra

private lemma sum_choose_coeff_eq_choose_mul (n i j A : ℕ) (hi : i ≤ n) (hj : j ≤ n)
    (hA : n ≤ A) :
    ∑ k ∈ (Finset.range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
        i.choose k * (n - i).choose (n + k - i - j) * (A + k).choose n =
      A.choose (n - j) * (A - n + i + j).choose j := by
  let Y : ℕ[X] := X
  let Z : (ℕ[X])[X] := X
  let P : (ℕ[X])[X] := (1 + Z) ^ A * C ((1 + Y) ^ (n - i)) * (C (1 + Y) + Z) ^ i
  have hway1 : (P.coeff n).coeff (n - j) = A.choose (n - j) * (A - n + i + j).choose j := by
    have hP1 : P = ∑ k ∈ range (i + 1),
        C ((i.choose k : ℕ[X]) * (1 + Y) ^ (n - k)) * ((1 + Z) ^ A * Z ^ k) := by
      dsimp only [P]
      rw [add_comm (C (1 + Y)) Z, add_pow Z (C (1 + Y)) i, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hki : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hsub : n - i + (i - k) = n - k := by omega
      rw [← C_pow, ← map_natCast C (i.choose k)]
      calc _ = (C ((1 + Y) ^ (n - i)) * C ((1 + Y) ^ (i - k)) * C (i.choose k : ℕ[X])) *
              ((1 + Z) ^ A * Z ^ k) := by ring
        _ = C ((i.choose k : ℕ[X]) * ((1 + Y) ^ (n - i) * (1 + Y) ^ (i - k))) *
              ((1 + Z) ^ A * Z ^ k) := by simp only [← map_mul]; congr 2; ring
        _ = _ := by rw [← pow_add, hsub]
    have hcoeffZ : P.coeff n = ∑ k ∈ range (i + 1),
        (i.choose k : ℕ[X]) * (1 + Y) ^ (n - k) * ((A.choose (n - k) : ℕ) : ℕ[X]) := by
      rw [hP1, finsetSum_coeff]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hi
      rw [coeff_C_mul, coeff_mul_X_pow', ite_eq_left_iff.mpr fun h ↦ (h hkn).elim,
        coeff_one_add_X_pow]
    have hcoeffY : (P.coeff n).coeff (n - j) =
        ∑ k ∈ range (i + 1), i.choose k * A.choose (n - k) * (n - k).choose (n - j) := by
      rw [hcoeffZ, finsetSum_coeff]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_right_comm, ← C_eq_natCast, ← C_eq_natCast, ← map_mul, coeff_C_mul,
        coeff_one_add_X_pow]
      simp only [Nat.cast_id]
    rw [hcoeffY]
    have hrestrict : ∑ k ∈ range (i + 1), i.choose k * A.choose (n - k) * (n - k).choose (n - j) =
        ∑ k ∈ range (min i j + 1), i.choose k * A.choose (n - k) * (n - k).choose (n - j) := by
      refine (sum_subset (range_mono (Nat.succ_le_succ (min_le_left i j))) ?_).symm
      intro k hk hknot
      rw [mem_range] at hk hknot
      rw [Nat.choose_eq_zero_of_lt (by omega : n - k < n - j), mul_zero]
    rw [hrestrict]
    have hterm : ∀ k ∈ range (min i j + 1),
        i.choose k * A.choose (n - k) * (n - k).choose (n - j) =
          A.choose (n - j) * (i.choose k * (A - n + j).choose (j - k)) := by
      intro k hk
      rw [mem_range] at hk
      have h1 := Nat.choose_mul (n := A) (k := n - k) (s := n - j) (by omega)
      rw [show A - (n - j) = A - n + j by omega, show (n - k) - (n - j) = j - k by omega] at h1
      linear_combination i.choose k * h1
    rw [sum_congr rfl hterm, ← mul_sum]
    have hext : ∑ k ∈ range (min i j + 1), i.choose k * (A - n + j).choose (j - k) =
        ∑ k ∈ range (j + 1), i.choose k * (A - n + j).choose (j - k) := by
      refine sum_subset (range_mono (Nat.succ_le_succ (min_le_right i j))) fun k hk hknot ↦ ?_
      rw [mem_range] at hk hknot
      rw [Nat.choose_eq_zero_of_lt (by omega : i < k), zero_mul]
    rw [hext, ← Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ i.choose a * (A - n + j).choose b), ← Nat.add_choose_eq]
    congr 2; omega
  have hway2 : (P.coeff n).coeff (n - j) =
      ∑ k ∈ (Finset.range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
        i.choose k * (n - i).choose (n + k - i - j) * (A + k).choose n := by
    have hP2 : P = ∑ r ∈ range (i + 1),
        C ((i.choose r : ℕ[X]) * (1 + Y) ^ (n - i) * Y ^ r) * (1 + Z) ^ (A + (i - r)) := by
      dsimp only [P]
      have hsplit : C (1 + Y) + Z = (1 + Z) + C Y := by rw [map_add, map_one]; ring
      rw [hsplit, add_comm (1 + Z) (C Y), add_pow (C Y) (1 + Z) i, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← C_pow, ← map_natCast C (i.choose r)]
      calc _ = (C (i.choose r : ℕ[X]) * C ((1 + Y) ^ (n - i)) * C (Y ^ r)) *
              ((1 + Z) ^ A * (1 + Z) ^ (i - r)) := by ring
        _ = _ := by simp only [← map_mul, ← pow_add]
    have hcoeffZ : P.coeff n = ∑ r ∈ range (i + 1),
        ((i.choose r * (A + (i - r)).choose n : ℕ) : ℕ[X]) * ((1 + Y) ^ (n - i) * Y ^ r) := by
      rw [hP2, finsetSum_coeff]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [coeff_C_mul, coeff_one_add_X_pow]; push_cast; ring
    have hcoeffY : (P.coeff n).coeff (n - j) = ∑ r ∈ range (i + 1),
        i.choose r * (A + (i - r)).choose n *
          (if r ≤ n - j then (n - i).choose (n - j - r) else 0) := by
      rw [hcoeffZ, finsetSum_coeff]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← C_eq_natCast, coeff_C_mul, coeff_mul_X_pow']
      split_ifs with hr
      · rw [coeff_one_add_X_pow]; simp
      · simp
    rw [hcoeffY, ← sum_range_reflect]
    have href : ∑ r ∈ range (i + 1),
        i.choose (i + 1 - 1 - r) * (A + (i - (i + 1 - 1 - r))).choose n *
          (if i + 1 - 1 - r ≤ n - j then (n - i).choose (n - j - (i + 1 - 1 - r)) else 0) =
        ∑ k ∈ range (i + 1),
          if i + j ≤ n + k then
            i.choose k * (n - i).choose (n + k - i - j) * (A + k).choose n
          else 0 := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hki : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show i + 1 - 1 - k = i - k by omega, show i - (i - k) = k by omega,
        Nat.choose_symm hki]
      by_cases hcond : i + j ≤ n + k
      · have hle : i - k ≤ n - j := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
          show n - j - (i - k) = n + k - i - j by omega]
        ring
      · have hgt : ¬ i - k ≤ n - j := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hgt h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, mul_zero]
    rw [href, ← sum_filter]
    refine (sum_subset (filter_subset_filter _
      (range_mono (Nat.succ_le_succ (min_le_left i j)))) ?_).symm
    intro k hk hknot
    rw [mem_filter, mem_range] at hk hknot
    rw [Nat.choose_eq_zero_of_lt (by omega : n - i < n + k - i - j), mul_zero, zero_mul]
  exact hway2.symm.trans hway1

private lemma nat_bailey_coeff_identity (n i j A : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hA : n ≤ A) :
    n ! * A.choose (n - i) * A.choose (n - j) =
      ∑ k ∈ (Finset.range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
        i.choose k * j.choose k * k ! * (n - k)! * A.choose (n - k) *
          (A + k).choose (n + k - i - j) := by
  have hbase := congrArg ((j ! * n ! * A !) * ·) (sum_choose_coeff_eq_choose_mul n i j A hi hj hA)
  rw [mul_sum] at hbase
  have hlhs : j ! * n ! * A ! * (A.choose (n - j) * (A - n + i + j).choose j) =
      (n - i)! * (A - n + i + j)! * (n ! * A.choose (n - i) * A.choose (n - j)) := by
    refine Nat.mul_right_cancel (Nat.factorial_pos (A - n + i)) ?_
    have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ A - n + i + j)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : n - i ≤ A)
    rw [show A - n + i + j - j = A - n + i by omega] at hc1
    rw [show A - (n - i) = A - n + i by omega] at hc2
    calc _ = n ! * A ! * A.choose (n - j) *
            ((A - n + i + j).choose j * j ! * (A - n + i)!) := by ring
      _ = n ! * (A.choose (n - i) * (n - i)! * (A - n + i)!) * A.choose (n - j) *
            (A - n + i + j)! := by rw [hc1, hc2]
      _ = _ := by ring
  have hrhs : ∑ k ∈ (Finset.range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
        j ! * n ! * A ! * (i.choose k * (n - i).choose (n + k - i - j) * (A + k).choose n) =
      (n - i)! * (A - n + i + j)! *
        ∑ k ∈ (Finset.range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
          i.choose k * j.choose k * k ! * (n - k)! * A.choose (n - k) *
            (A + k).choose (n + k - i - j) := by
    rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_; rw [mem_filter, mem_range] at hk
    refine Nat.mul_right_cancel (by positivity :
        0 < (n + k - i - j)! * (j - k)! * n ! * (A - n + k)!) ?_
    have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : n + k - i - j ≤ n - i)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ A + k)
    have hc3 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ j)
    have hc4 := Nat.choose_mul_factorial_mul_factorial (by omega : n - k ≤ A)
    have hc5 := Nat.choose_mul_factorial_mul_factorial (by omega : n + k - i - j ≤ A + k)
    rw [show n - i - (n + k - i - j) = j - k by omega] at hc1
    rw [show A + k - n = A - n + k by omega] at hc2
    rw [show A - (n - k) = A - n + k by omega] at hc4
    rw [show A + k - (n + k - i - j) = A - n + i + j by omega] at hc5
    calc _ = i.choose k * j ! * A ! * n ! *
            ((n - i).choose (n + k - i - j) * (n + k - i - j)! * (j - k)!) *
            ((A + k).choose n * n ! * (A - n + k)!) := by ring
      _ = i.choose k * (j.choose k * k ! * (j - k)!) *
            (A.choose (n - k) * (n - k)! * (A - n + k)!) * n ! * (n - i)! *
            ((A + k).choose (n + k - i - j) * (n + k - i - j)! * (A - n + i + j)!) := by
          rw [hc1, hc2, hc3, hc4, hc5]
      _ = _ := by ring
  rw [hlhs, hrhs] at hbase
  exact (Nat.mul_left_cancel (by positivity : 0 < (n - i)! * (A - n + i + j)!) hbase).symm

private def choosePoly (K : Type*) [Field K] (m : ℕ) : K[X] :=
  C ((m ! : K)⁻¹) * descPochhammer K m

private lemma eval_choosePoly (K : Type*) [Field K] [CharZero K] (m : ℕ) (a : K) :
    (choosePoly K m).eval a = Ring.choose a m := by
  have hm : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h1 : (m ! : K) * Ring.multichoose (a - m + 1) m =
      (ascPochhammer ℕ m).smeval (a - m + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (a - m + 1) m
  rw [← Ring.choose, ascPochhammer_smeval_eq_eval, ← descPochhammer_eval_eq_ascPochhammer] at h1
  rw [choosePoly, eval_mul, eval_C, ← h1, inv_mul_cancel_left₀ hm]

private lemma poly_eq_of_forall_natCast_ge_eval_eq {K : Type*} [Field K] [CharZero K]
    {P Q : K[X]} (n : ℕ) (h : ∀ A : ℕ, n ≤ A → P.eval (A : K) = Q.eval (A : K)) : P = Q := by
  classical
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let d := (P - Q).natDegree
  let pts : Finset K := (Finset.Ico n (n + d + 1)).image (fun A : ℕ ↦ (A : K))
  have hcard : pts.card = d + 1 := by
    rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]; omega
  have hsub_fin : pts ⊆ (P - Q).roots.toFinset := by
    intro x hx; obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, h A (mem_Ico.mp hA).1,
      sub_self]
  have hle : pts.card ≤ (P - Q).roots.card :=
    (card_le_card hsub_fin).trans (Multiset.toFinset_card_le _)
  have hdeg : (P - Q).roots.card ≤ d := card_roots' (P - Q)
  omega

private lemma ring_choose_bailey_coeff_identity {K : Type*} [Field K] [CharZero K]
    (α : K) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (n ! : K) * Ring.choose (α + n) (n - i) * Ring.choose (α + n) (n - j) =
      ∑ k ∈ (Finset.range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
        ((i.choose k * j.choose k * k ! * (n - k)! : ℕ) : K) *
          Ring.choose (α + n) (n - k) * Ring.choose (α + n + k) (n + k - i - j) := by
  let P : K[X] := C (n ! : K) * choosePoly K (n - i) * choosePoly K (n - j)
  let Q : K[X] := ∑ k ∈ (Finset.range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
    C ((i.choose k * j.choose k * k ! * (n - k)! : ℕ) : K) *
      choosePoly K (n - k) * (choosePoly K (n + k - i - j)).comp (X + C (k : K))
  have hpoly : P = Q := poly_eq_of_forall_natCast_ge_eval_eq n fun A hA ↦ by
    simp only [P, Q, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X,
      eval_choosePoly, Ring.choose_natCast]
    have hnat := congrArg (Nat.cast (R := K)) (nat_bailey_coeff_identity n i j A hi hj hA)
    push_cast at hnat
    refine hnat.trans (sum_congr rfl fun k _ ↦ ?_)
    have hadd : n + k - i - j = k + n - i - j := by omega
    rw [← Nat.cast_add, Ring.choose_natCast, hadd]; push_cast; ring
  have hα := congrArg (eval (α + n)) hpoly
  simp only [P, Q, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    eval_choosePoly] at hα
  exact hα

private lemma bailey_rhs_reindex {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) (x y : K) :
    ∑ k ∈ range (n + 1), ∑ m ∈ range (n - k + 1), ∑ p ∈ range (m + 1),
        (((n - k)! : K) / (n ! : K) * Ring.choose (α + n) (n - k) / (k ! : K)) *
          ((-1 : K) ^ m * Ring.choose (α + n + k) (n - k - m) / (m ! : K)) *
          (m.choose p : K) * x ^ (k + p) * y ^ (k + m - p) =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        ∑ k ∈ (range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
          (((n - k)! : K) / (n ! : K) * Ring.choose (α + n) (n - k) / (k ! : K)) *
            ((-1 : K) ^ (i + j - 2 * k) *
              Ring.choose (α + n + k) (n + k - i - j) / ((i + j - 2 * k)! : K)) *
            ((i + j - 2 * k).choose (i - k) : K) * x ^ i * y ^ j := by
  let s₁ := (range (n + 1)).sigma fun k ↦ (range (n - k + 1)).sigma fun m ↦ range (m + 1)
  let s₂ := (range (n + 1)).sigma fun i ↦ (range (n + 1)).sigma fun j ↦
    (range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k)
  have hbij :
      ∑ t ∈ s₁,
          (((n - t.1)! : K) / (n ! : K) * Ring.choose (α + n) (n - t.1) / (t.1 ! : K)) *
            ((-1 : K) ^ t.2.1 * Ring.choose (α + n + t.1) (n - t.1 - t.2.1) / (t.2.1 ! : K)) *
            (t.2.1.choose t.2.2 : K) * x ^ (t.1 + t.2.2) * y ^ (t.1 + t.2.1 - t.2.2) =
        ∑ u ∈ s₂,
          (((n - u.2.2)! : K) / (n ! : K) * Ring.choose (α + n) (n - u.2.2) / (u.2.2 ! : K)) *
            ((-1 : K) ^ (u.1 + u.2.1 - 2 * u.2.2) *
              Ring.choose (α + n + u.2.2) (n + u.2.2 - u.1 - u.2.1) /
              ((u.1 + u.2.1 - 2 * u.2.2)! : K)) *
            ((u.1 + u.2.1 - 2 * u.2.2).choose (u.1 - u.2.2) : K) * x ^ u.1 * y ^ u.2.1 := by
    refine Finset.sum_bij (fun t _ ↦ ⟨t.1 + t.2.2, ⟨t.1 + t.2.1 - t.2.2, t.1⟩⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, m, p⟩ ht
      simp only [s₁, mem_sigma, mem_range] at ht
      simp only [s₂, mem_sigma, mem_filter, mem_range]; omega
    · intro ⟨k₁, m₁, p₁⟩ ht₁ ⟨k₂, m₂, p₂⟩ ht₂ heq
      simp only [s₁, mem_sigma, mem_range] at ht₁ ht₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      have h2' : (⟨k₁ + m₁ - p₁, k₁⟩ : Σ _ : ℕ, ℕ) = ⟨k₂ + m₂ - p₂, k₂⟩ := by simpa using heq.2
      have hk : k₁ = k₂ := eq_of_heq (Sigma.mk.inj_iff.mp h2').2
      subst hk
      have hp : p₁ = p₂ := by omega
      have hm : m₁ = m₂ := by omega
      subst hp hm; rfl
    · intro ⟨i, j, k⟩ hu; simp only [s₂, mem_sigma, mem_filter, mem_range] at hu
      exact ⟨⟨k, i + j - 2 * k, i - k⟩, by simp only [s₁, mem_sigma, mem_range]; omega,
        by ext <;> simp <;> omega⟩
    · intro ⟨k, m, p⟩ ht; simp only [s₁, mem_sigma, mem_range] at ht
      have hp : p ≤ m := Nat.lt_succ_iff.mp ht.2.2
      have hm : m ≤ n - k := Nat.lt_succ_iff.mp ht.2.1
      have hk : k ≤ n := Nat.lt_succ_iff.mp ht.1
      rw [show (k + p) + (k + m - p) - 2 * k = m by omega,
        show n + k - (k + p) - (k + m - p) = n - k - m by omega,
        show k + p - k = p by omega]
  calc ∑ k ∈ range (n + 1), ∑ m ∈ range (n - k + 1), ∑ p ∈ range (m + 1), _
      = ∑ t ∈ s₁, _ := by simp only [s₁, sum_sigma']
    _ = ∑ u ∈ s₂, _ := hbij
    _ = _ := by simp only [s₂, sum_sigma']

/-- **Bailey's Laguerre product identity** over any characteristic-zero field `K`:
`L_n^{(α)}(x) * L_n^{(α)}(y)` equals a sum over `0 ≤ k ≤ n` of
`((n - k)! / n!) * choose (α + n) (n - k) / k! * (x * y)^k * L_{n - k}^{(α + 2k)}(x + y)`. -/
theorem genLaguerre_mul_genLaguerre_eq_sum {K : Type*} [Field K] [CharZero K]
    (α : K) (n : ℕ) (x y : K) :
    (genLaguerre K α n).eval x * (genLaguerre K α n).eval y =
      ∑ k ∈ Finset.range (n + 1),
        (((n - k)! : K) / (n ! : K) * Ring.choose (α + n) (n - k) / (k ! : K)) *
          (x * y) ^ k * (genLaguerre K (α + 2 * (k : K)) (n - k)).eval (x + y) := by
  have hlhs : (genLaguerre K α n).eval x * (genLaguerre K α n).eval y =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        ((-1 : K) ^ (i + j) * Ring.choose (α + n) (n - i) * Ring.choose (α + n) (n - j) /
          ((i ! : K) * (j ! : K))) * x ^ i * y ^ j := by
    rw [genLaguerre_def, eval_finsetSum, eval_finsetSum, sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, pow_add]; ring
  have hrhs_expand :
      ∑ k ∈ range (n + 1),
          (((n - k)! : K) / (n ! : K) * Ring.choose (α + n) (n - k) / (k ! : K)) *
            (x * y) ^ k * (genLaguerre K (α + 2 * (k : K)) (n - k)).eval (x + y) =
        ∑ k ∈ range (n + 1), ∑ m ∈ range (n - k + 1), ∑ p ∈ range (m + 1),
          (((n - k)! : K) / (n ! : K) * Ring.choose (α + n) (n - k) / (k ! : K)) *
            ((-1 : K) ^ m * Ring.choose (α + n + k) (n - k - m) / (m ! : K)) *
            (m.choose p : K) * x ^ (k + p) * y ^ (k + m - p) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [genLaguerre_def, eval_finsetSum, mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    simp only [eval_mul, eval_C, eval_pow, eval_X]; rw [add_pow, mul_sum, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    have hpm : p ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [show α + 2 * (k : K) + ((n - k : ℕ) : K) = α + (n : K) + (k : K) by
      rw [Nat.cast_sub hkn]; ring]
    have hxy : (x * y) ^ k * (x ^ p * y ^ (m - p)) = x ^ (k + p) * y ^ (k + m - p) := by
      rw [mul_pow, pow_add, show k + m - p = k + (m - p) by omega, pow_add]; ring
    linear_combination (((n - k)! : K) / (n ! : K) * Ring.choose (α + n) (n - k) / (k ! : K)) *
      ((-1 : K) ^ m * Ring.choose (α + n + k) (n - k - m) / (m ! : K)) * (m.choose p : K) * hxy
  rw [hlhs, hrhs_expand, bailey_rhs_reindex]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hfac_ne : ∀ m : ℕ, (m ! : K) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hterm : ∀ k ∈ (range (min i j + 1)).filter (fun k ↦ i + j ≤ n + k),
      (((n - k)! : K) / (n ! : K) * Ring.choose (α + n) (n - k) / (k ! : K)) *
        ((-1 : K) ^ (i + j - 2 * k) *
          Ring.choose (α + n + k) (n + k - i - j) / ((i + j - 2 * k)! : K)) *
        ((i + j - 2 * k).choose (i - k) : K) * x ^ i * y ^ j =
      ((-1 : K) ^ (i + j) / ((n ! : K) * (i ! : K) * (j ! : K)) * x ^ i * y ^ j) *
        (((i.choose k * j.choose k * k ! * (n - k)! : ℕ) : K) *
          Ring.choose (α + n) (n - k) * Ring.choose (α + n + k) (n + k - i - j)) := by
    intro k hk; rw [mem_filter, mem_range] at hk
    have hpow : (-1 : K) ^ (i + j - 2 * k) = (-1 : K) ^ (i + j) := by
      conv_rhs => rw [show i + j = (i + j - 2 * k) + 2 * k by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hch_m : ((i + j - 2 * k).choose (i - k) : K) * ((i - k)! : K) * ((j - k)! : K) =
        ((i + j - 2 * k)! : K) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : i - k ≤ i + j - 2 * k)
      rw [show i + j - 2 * k - (i - k) = j - k by omega] at h; exact_mod_cast h
    have hch_i : (i.choose k : K) * (k ! : K) * ((i - k)! : K) = (i ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ i)
    have hch_j : (j.choose k : K) * (k ! : K) * ((j - k)! : K) = (j ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ j)
    have hfrac : ((i + j - 2 * k).choose (i - k) : K) / ((k ! : K) * ((i + j - 2 * k)! : K)) =
        (i.choose k * j.choose k * k ! : K) / ((i ! : K) * (j ! : K)) := by
      have h1 := hfac_ne k; have h2 := hfac_ne (i + j - 2 * k)
      have h3 := hfac_ne i; have h4 := hfac_ne j
      field_simp; rw [← hch_i, ← hch_j, ← hch_m]; ring
    rw [hpow]; push_cast
    calc _ = (-1 : K) ^ (i + j) / (n ! : K) * ((n - k)! : K) *
            Ring.choose (α + n) (n - k) * Ring.choose (α + n + k) (n + k - i - j) *
            (((i + j - 2 * k).choose (i - k) : K) /
              ((k ! : K) * ((i + j - 2 * k)! : K))) * x ^ i * y ^ j := by ring
      _ = _ := by rw [hfrac]; ring
  rw [sum_congr rfl hterm, ← mul_sum, ← ring_choose_bailey_coeff_identity α hin hjn]
  have hne_n := hfac_ne n; field_simp

/-- **Gamma-normalized Bailey product identity** for real parameters `-1 < α`:
`L_n^{(α)}(x) * L_n^{(α)}(y) = (Γ(n + α + 1) / n!) *
∑ k, (xy)^k / (k! Γ(k + α + 1)) * L_{n-k}^{(α+2k)}(x+y)`. -/
theorem genLaguerre_mul_genLaguerre_gamma_eq_sum {α : ℝ} (hα : -1 < α)
    (n : ℕ) (x y : ℝ) :
    (genLaguerre ℝ α n).eval x * (genLaguerre ℝ α n).eval y =
      (Real.Gamma (n + α + 1) / (n ! : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          ((x * y) ^ k / ((k ! : ℝ) * Real.Gamma (k + α + 1))) *
            (genLaguerre ℝ (α + 2 * (k : ℝ)) (n - k)).eval (x + y) := by
  rw [genLaguerre_mul_genLaguerre_eq_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hαk : -1 < α + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓid := Gamma_add_nat_add_one_div_factorial hαk (n - k)
  rw [show (α + (k : ℝ)) + ((n - k : ℕ) : ℝ) + 1 = (n : ℝ) + α + 1 by rw [Nat.cast_sub hkn]; ring,
    show (α + (k : ℝ)) + ((n - k : ℕ) : ℝ) = α + (n : ℝ) by rw [Nat.cast_sub hkn]; ring,
    show (α + (k : ℝ)) + 1 = (k : ℝ) + α + 1 by ring] at hΓid
  have hΓpos : 0 < Real.Gamma ((k : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hchoose : ((n - k)! : ℝ) * Ring.choose (α + n) (n - k) =
      Real.Gamma (n + α + 1) / Real.Gamma (k + α + 1) := by
    rw [eq_div_iff hΓpos.ne']
    have h1 := congrArg (((n - k)! : ℝ) * ·) hΓid
    rw [mul_div_cancel₀ _ hnk_ne] at h1; linarith
  calc _ = (((n - k)! : ℝ) * Ring.choose (α + n) (n - k)) / ((n ! : ℝ) * (k ! : ℝ)) *
          (x * y) ^ k * (genLaguerre ℝ (α + 2 * (k : ℝ)) (n - k)).eval (x + y) := by ring
    _ = _ := by rw [hchoose]; field_simp

end BaileyAlgebra

/-! ### 2. Low-Degree Specializations -/

section LowDegree

/-- Specialization of Bailey's Laguerre product identity at `n = 1`:
`L_1^{(α)}(x) * L_1^{(α)}(y) = (α + 1) * L_1^{(α)}(x + y) + (x * y) * L_0^{(α + 2)}(x + y)`. -/
theorem genLaguerre_mul_genLaguerre_one {K : Type*} [Field K] [CharZero K] (α x y : K) :
    (genLaguerre K α 1).eval x * (genLaguerre K α 1).eval y =
      (α + 1) * (genLaguerre K α 1).eval (x + y) +
        (x * y) * (genLaguerre K (α + 2) 0).eval (x + y) := by
  have h := genLaguerre_mul_genLaguerre_eq_sum α 1 x y
  rw [sum_range_succ, sum_range_one] at h; simpa using h

/-- Specialization of Bailey's Laguerre product identity at `n = 2`:
`L_2^{(α)}(x) * L_2^{(α)}(y) = choose (α + 2) 2 * L_2^{(α)}(x + y) +
((α + 2) / 2) * (x * y) * L_1^{(α + 2)}(x + y) + (1 / 4) * (x * y)^2 * L_0^{(α + 4)}(x + y)`. -/
theorem genLaguerre_mul_genLaguerre_two {K : Type*} [Field K] [CharZero K] (α x y : K) :
    (genLaguerre K α 2).eval x * (genLaguerre K α 2).eval y =
      Ring.choose (α + 2) 2 * (genLaguerre K α 2).eval (x + y) +
        ((α + 2) / 2) * (x * y) * (genLaguerre K (α + 2) 1).eval (x + y) +
        (1 / 4 : K) * (x * y) ^ 2 * (genLaguerre K (α + 4) 0).eval (x + y) := by
  have h := genLaguerre_mul_genLaguerre_eq_sum α 2 x y
  rw [sum_range_succ, sum_range_succ, sum_range_one] at h
  simp only [Nat.sub_zero, Nat.factorial_two, Nat.cast_ofNat, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_zero, Nat.reduceSub, Nat.factorial_one, Ring.choose_one_right, pow_one,
    Nat.sub_self, Ring.choose_zero_right] at h
  rw [h]; simp only [Nat.cast_zero, mul_zero, add_zero, mul_one]
  rw [show (2 : K) * 2 = 4 by norm_num]
  have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp; ring

end LowDegree

end Polynomial
