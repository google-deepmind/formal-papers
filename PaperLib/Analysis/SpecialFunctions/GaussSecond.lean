module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Pfaff Transformation, Terminating Evaluation at `2`, and Gauss's Second Summation Theorem

This module proves Pfaff's terminating transformation, terminating Gauss second evaluations at
`z = 2` and `z = 1 / 2`, the real quadratic transformation on `(-1 / 5, 1 / 2)`, and Gauss's
second summation theorem `₂F₁(a, b; (a + b + 1) / 2; 1 / 2)` over `ℝ` and `ℂ` (via the
hypergeometric ODE on `ℝ` and two-step 1D analytic continuation on `ℂ`, then polynomial
clearing to general characteristic-zero topological fields `K`).

## Main declarations

* `Hypergeometric.ordinaryHypergeometric_neg_natCast_pfaff`,
  `Hypergeometric.ordinaryHypergeometric_neg_two_mul_add_one_two`,
  `Hypergeometric.ascPochhammer_two_mul_ne_zero_imp`,
  `Hypergeometric.ordinaryHypergeometric_neg_two_mul_two`.
* `Real.ordinaryHypergeometric_quadratic_half`, `Real.ordinaryHypergeometric_gaussSecond`.
* `Complex.ordinaryHypergeometric_gaussSecond`.
* `Hypergeometric.ordinaryHypergeometric_neg_two_mul_half`,
  `Hypergeometric.ordinaryHypergeometric_neg_two_mul_add_one_half`.
* `Hypergeometric.ordinaryHypergeometric_neg_two_two_witness`,
  `Hypergeometric.ordinaryHypergeometric_neg_two_mul_half_witness`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_pfaff_one_ne`,
  `Real.ordinaryHypergeometric_gaussSecond_one_one`,
  `Real.ordinaryHypergeometric_gaussSecond_pole_sharpness`,
  `Complex.ordinaryHypergeometric_gaussSecond_I`.

## References

* Arjun K. Rathie, John M. Campbell, *Generalizations and variants of Knuth's old sum*,
  arXiv:2205.05905 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Hypergeometric

/-! ### 1. Terminating Pfaff Transformation and `z = 2` Evaluations -/

section TerminatingTwo

/-- **Pochhammer duplication nonvanishing**: if `(2 * a)_{2n} ≠ 0`, then `(a + 1 / 2)_n ≠ 0`. -/
theorem ascPochhammer_two_mul_ne_zero_imp {K : Type*} [Field K] [CharZero K] {n : ℕ} {a : K}
    (h : (ascPochhammer K (2 * n)).eval (2 * a) ≠ 0) :
    (ascPochhammer K n).eval (a + 1 / 2) ≠ 0 := by
  rw [TauCeti.ascPochhammer_eval_two_mul] at h
  exact right_ne_zero_of_mul h

/-- **Pfaff's linear transformation for terminating `₂F₁(-n, b; c; z)`**: whenever `z ≠ 1` and
`(c)_n ≠ 0`, `₂F₁(-n, b; c; z) = (1 - z) ^ n * ₂F₁(-n, c - b; c; z / (z - 1))`. -/
theorem ordinaryHypergeometric_neg_natCast_pfaff {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (b c z : K) (hz : z ≠ 1)
    (hc : (ascPochhammer K n).eval c ≠ 0) :
    ordinaryHypergeometric (-(n : K)) b c z =
      (1 - z) ^ n * ordinaryHypergeometric (-(n : K)) (c - b) c (z / (z - 1)) := by
  rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose,
    ordinaryHypergeometric_neg_natCast_eq_sum_choose, mul_sum]
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hrhs_expand :
      ∑ k ∈ range (n + 1), (1 - z) ^ n * ((-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval (c - b) / (ascPochhammer K k).eval c) * (z / (z - 1)) ^ k) =
        ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
          (n.choose k : K) * ((n - k).choose j : K) * (-1 : K) ^ j *
            ((ascPochhammer K k).eval (c - b) / (ascPochhammer K k).eval c) * z ^ (k + j) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpow : (1 - z) ^ n * ((-1 : K) ^ k * (z / (z - 1)) ^ k) =
        (1 - z) ^ (n - k) * z ^ k := by
      have hratio : (1 - z) ^ k * ((-1 : K) ^ k * (z / (z - 1)) ^ k) = z ^ k := by
        rw [show 1 - z = (-1 : K) * (z - 1) by ring, mul_pow, div_pow]
        field_simp [pow_ne_zero k hz1]; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      conv_lhs => rw [← Nat.sub_add_cancel hkn, pow_add, mul_assoc, hratio]
    have hbin : (1 - z) ^ (n - k) =
        ∑ j ∈ range (n - k + 1), ((n - k).choose j : K) * (-1 : K) ^ j * z ^ j := by
      rw [show 1 - z = -z + 1 by ring, add_pow (-z) (1 : K) (n - k)]
      exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    calc _ = (n.choose k : K) * ((ascPochhammer K k).eval (c - b) / (ascPochhammer K k).eval c) *
            ((1 - z) ^ (n - k) * z ^ k) := by rw [← hpow]; ring
      _ = _ := by rw [hbin, sum_mul, mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [hrhs_expand]
  have hshift : ∀ k ∈ range (n + 1),
      (∑ j ∈ range (n - k + 1), (n.choose k : K) * ((n - k).choose j : K) * (-1 : K) ^ j *
          ((ascPochhammer K k).eval (c - b) / (ascPochhammer K k).eval c) * z ^ (k + j)) =
        ∑ m ∈ Ico k (n + 1), (n.choose k : K) * ((n - k).choose (m - k) : K) * (-1 : K) ^ (m - k) *
            ((ascPochhammer K k).eval (c - b) / (ascPochhammer K k).eval c) * z ^ m := by
    intro k hk; have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
    exact sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel_left]
  rw [sum_congr rfl hshift]; simp_rw [range_eq_Ico]; rw [sum_Ico_Ico_comm]; simp_rw [← range_eq_Ico]
  refine sum_congr rfl fun m hm ↦ ?_
  have hcm : (ascPochhammer K m).eval c ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm)) hc
  have hinner :
      ∑ k ∈ range (m + 1), (n.choose k : K) * ((n - k).choose (m - k) : K) * (-1 : K) ^ (m - k) *
          ((ascPochhammer K k).eval (c - b) / (ascPochhammer K k).eval c) * z ^ m =
        ((-1 : K) ^ m * (n.choose m : K) / (ascPochhammer K m).eval c * z ^ m) *
          ∑ k ∈ range (m + 1), (-1 : K) ^ k * (m.choose k : K) *
            (ascPochhammer K k).eval (c - b) * (ascPochhammer K (m - k)).eval (c + k) := by
    rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hck : (ascPochhammer K k).eval c ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkm hcm
    have hcomb : (n.choose k : K) * ((n - k).choose (m - k) : K) =
        (n.choose m : K) * (m.choose k : K) := by
      exact_mod_cast (Nat.choose_mul (n := n) (k := m) (s := k) hkm).symm
    have hpoch : (ascPochhammer K m).eval c =
        (ascPochhammer K k).eval c * (ascPochhammer K (m - k)).eval (c + k) := by
      have h := TauCeti.ascPochhammer_add_eval c k (m - k); rwa [Nat.add_sub_of_le hkm] at h
    have hsign : (-1 : K) ^ (m - k) = (-1 : K) ^ m * (-1 : K) ^ k := by
      calc (-1 : K) ^ (m - k) = (-1 : K) ^ (m - k) * ((-1 : K) ^ k * (-1 : K) ^ k) := by
            rw [← mul_pow]; norm_num
        _ = (-1 : K) ^ m * (-1 : K) ^ k := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkm]
    have hinv : ((ascPochhammer K k).eval c)⁻¹ =
        (ascPochhammer K (m - k)).eval (c + k) / (ascPochhammer K m).eval c := by
      rw [eq_div_iff hcm, hpoch]; field_simp [hck]
    rw [hcomb, hsign, div_eq_mul_inv, hinv]; ring
  rw [hinner, TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer, sub_sub_cancel]; ring

/-- **Odd-degree terminating Gauss second evaluation at `z = 2`**: for every `n : ℕ` and `a : K`
with `(2 * a)_{2n + 1} ≠ 0`, `₂F₁(-(2n + 1), a; 2a; 2) = 0`. -/
theorem ordinaryHypergeometric_neg_two_mul_add_one_two {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (a : K)
    (hc : (ascPochhammer K (2 * n + 1)).eval (2 * a) ≠ 0) :
    ordinaryHypergeometric (-((2 * n + 1 : ℕ) : K)) a (2 * a) (2 : K) = 0 := by
  have h := ordinaryHypergeometric_neg_natCast_pfaff (K := K) (2 * n + 1) a (2 * a) 2
    (by norm_num) hc
  have hpow : (1 - (2 : K)) ^ (2 * n + 1) = -1 := by
    rw [show (1 - (2 : K)) = -1 by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hpow, show (2 * a - a : K) = a by ring, show (2 : K) / (2 - 1) = 2 by norm_num] at h
  have h2 : (2 : K) * ordinaryHypergeometric (-((2 * n + 1 : ℕ) : K)) a (2 * a) (2 : K) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma wz_summand_telescope {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    [IsTopologicalRing K] {n : ℕ} {a : K}
    (hc : (ascPochhammer K (2 * n + 2)).eval (2 * a) ≠ 0) :
    (2 * a + 2 * (n : K) + 1) *
        ordinaryHypergeometric (-((2 * (n + 1) : ℕ) : K)) a (2 * a) (2 : K) =
      (2 * (n : K) + 1) * ordinaryHypergeometric (-((2 * n : ℕ) : K)) a (2 * a) (2 : K) := by
  let T : ℕ → ℕ → K := fun m k ↦ (-1 : K) ^ k * ((2 * m).choose k : K) *
    ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (2 * a)) * (2 : K) ^ k
  let B : ℕ → K := fun k ↦ (-1 : K) ^ k * ((2 * n + 1)! : K) /
    (((2 * n + 2 - k)! : K) * (k ! : K)) *
    ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (2 * a)) * (2 : K) ^ k
  let G : ℕ → K := fun k ↦
    if k = 0 ∨ k = 2 * n + 3 then 0 else -((k : K) * (2 * a + (k : K) - 1) * B k)
  have hT_n1 : ordinaryHypergeometric (-((2 * (n + 1) : ℕ) : K)) a (2 * a) (2 : K) =
      ∑ k ∈ range (2 * n + 3), T (n + 1) k := by
    rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose, show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  have hT_n : ordinaryHypergeometric (-((2 * n : ℕ) : K)) a (2 * a) (2 : K) =
      ∑ k ∈ range (2 * n + 3), T n k := by
    rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose,
      ← sum_subset (range_mono (by omega : 2 * n + 1 ≤ 2 * n + 3))]
    intro k _ hk_not
    dsimp only [T]; rw [Nat.choose_eq_zero_of_lt (by rw [mem_range, not_lt] at hk_not; omega)]; simp
  have hstep : ∀ k ∈ range (2 * n + 3),
      (2 * a + 2 * (n : K) + 1) * T (n + 1) k - (2 * (n : K) + 1) * T n k = G (k + 1) - G k := by
    intro k hk
    have hk_le : k ≤ 2 * n + 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hk_fac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2nk_fac : ((2 * n + 2 - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2ak : (ascPochhammer K k).eval (2 * a) ≠ 0 :=
      TauCeti.ascPochhammer_eval_ne_zero_of_le hk_le hc
    have hTn1_eq : T (n + 1) k = (2 * (n : K) + 2) * B k := by
      have hnat : ((2 * (n + 1)).choose k : K) * (((2 * n + 2 - k)! : K) * (k ! : K)) =
          (2 * (n : K) + 2) * ((2 * n + 1)! : K) := by
        exact_mod_cast (by
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, mul_comm ((2 * n + 2 - k)!), ← mul_assoc,
            Nat.choose_mul_factorial_mul_factorial hk_le,
            show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ] :
          (2 * (n + 1)).choose k * ((2 * n + 2 - k)! * k !) = (2 * n + 2) * (2 * n + 1)!)
      have hch := (eq_div_iff (mul_ne_zero h2nk_fac hk_fac)).2 hnat
      dsimp only [T, B]; rw [hch]; field_simp [h2nk_fac, hk_fac, h2ak]
    have hTn_eq : (2 * (n : K) + 1) * T n k =
        (2 * (n : K) + 2 - (k : K)) * (2 * (n : K) + 1 - (k : K)) * B k := by
      by_cases hkn : k ≤ 2 * n
      · have hch : (2 * (n : K) + 1) * ((2 * n).choose k : K) =
            (2 * (n : K) + 2 - (k : K)) * (2 * (n : K) + 1 - (k : K)) *
              (((2 * n + 1)! : K) / (((2 * n + 2 - k)! : K) * (k ! : K))) := by
          rw [mul_div_assoc', eq_div_iff (mul_ne_zero h2nk_fac hk_fac)]
          have hs1 : 2 * n + 2 - k = (2 * n + 1 - k) + 1 := by omega
          have hs2 : 2 * n + 1 - k = (2 * n - k) + 1 := by omega
          have hnat : (2 * n + 1) * (2 * n).choose k * ((2 * n + 2 - k)! * k !) =
              (2 * n + 2 - k) * (2 * n + 1 - k) * (2 * n + 1)! := by
            have hch0 := Nat.choose_mul_factorial_mul_factorial hkn
            rw [hs1, Nat.factorial_succ, hs2, Nat.factorial_succ, ← hs2,
              show (2 * n + 1)! = (2 * n + 1) * (2 * n)! from Nat.factorial_succ (2 * n)]
            calc _ = (2 * n + 1) * (2 * n + 1 - k + 1) * (2 * n + 1 - k) *
                    ((2 * n).choose k * k ! * (2 * n - k)!) := by ring
              _ = _ := by rw [hch0, ← hs1, hs2]; ring
          have hcast := congrArg (Nat.cast : ℕ → K) hnat
          push_cast [Nat.cast_sub (by omega : k ≤ 2 * n + 2),
            Nat.cast_sub (by omega : k ≤ 2 * n + 1)] at hcast
          exact hcast
        dsimp only [T, B]
        rw [show (2 * (n : K) + 1) * ((-1 : K) ^ k * ((2 * n).choose k : K) *
              ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (2 * a)) * (2 : K) ^ k) =
            (-1 : K) ^ k * ((2 * (n : K) + 1) * ((2 * n).choose k : K)) *
              ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (2 * a)) * (2 : K) ^ k by
            ring, hch]; ring
      · have hgt : 2 * n < k := Nat.lt_of_not_ge hkn
        rcases (by omega : k = 2 * n + 1 ∨ k = 2 * n + 2) with rfl | rfl <;>
          simp [T, Nat.choose_eq_zero_of_lt hgt]
    have hGk1 : G (k + 1) = 2 * (2 * (n : K) + 2 - (k : K)) * (a + (k : K)) * B k := by
      by_cases hk2 : k = 2 * n + 2
      · subst hk2; simp [G]
      · have h2ak1_ne : (2 * a + (k : K)) ≠ 0 := by
          have h := TauCeti.ascPochhammer_eval_ne_zero_of_le (by omega : k + 1 ≤ 2 * n + 2) hc
          rw [ascPochhammer_succ_eval] at h; exact right_ne_zero_of_mul h
        have hsub : ((2 * n + 2 - k : ℕ) : K) = 2 * (n : K) + 2 - (k : K) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hfac2 : ((2 * n + 2 - k)! : K) =
            (2 * (n : K) + 2 - (k : K)) * ((2 * n + 2 - (k + 1))! : K) := by
          have hnat : (2 * n + 2 - k)! = (2 * n + 2 - k) * (2 * n + 2 - (k + 1))! := by
            rw [show 2 * n + 2 - k = (2 * n + 2 - (k + 1)) + 1 by omega, Nat.factorial_succ,
              show 2 * n + 2 - (k + 1) + 1 = 2 * n + 2 - k by omega]
          rw [← hsub, ← Nat.cast_mul, hnat]
        have h1 : ((k : K) + 1) * ((k + 1)! : K)⁻¹ = (k ! : K)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          field_simp [hk_fac, (by exact_mod_cast (by omega : k + 1 ≠ 0) : ((k : K) + 1) ≠ 0)]
        have h2 : (2 * a + (k : K)) * ((ascPochhammer K (k + 1)).eval (2 * a))⁻¹ =
            ((ascPochhammer K k).eval (2 * a))⁻¹ := by
          rw [ascPochhammer_succ_eval]; field_simp [h2ak, h2ak1_ne]
        have h3 : ((2 * n + 2 - (k + 1))! : K)⁻¹ =
            (2 * (n : K) + 2 - (k : K)) * ((2 * n + 2 - k)! : K)⁻¹ := by
          have h2nk_sub : 2 * (n : K) + 2 - (k : K) ≠ 0 := by
            rw [← hsub]; exact Nat.cast_ne_zero.mpr (by omega)
          rw [hfac2, mul_inv, mul_inv_cancel_left₀ h2nk_sub]
        have hB_succ : ((k : K) + 1) * (2 * a + (k : K)) * B (k + 1) =
            -2 * (2 * (n : K) + 2 - (k : K)) * (a + (k : K)) * B k := by
          dsimp only [B]; simp only [div_eq_mul_inv, mul_inv_rev, pow_succ (-1 : K),
            pow_succ (2 : K), ascPochhammer_succ_eval k a]
          have hrearr : ∀ (p₁ p₂ q₁ q₂ q₃ s₁ s₂ : K),
              p₁ * p₂ * ((-1 : K) ^ k * (-1) * s₁ * (q₁ * q₂) * (s₂ * q₃) * ((2 : K) ^ k * 2)) =
                (-1 : K) ^ k * (-1) * s₁ * (p₁ * q₁) * q₂ * (s₂ * (p₂ * q₃)) * ((2 : K) ^ k * 2) :=
            fun _ _ _ _ _ _ _ ↦ by ring
          rw [hrearr, h1, h2, h3]; ring
        dsimp only [G]
        rw [ite_eq_right_iff.mpr fun h ↦ by rcases h with h0 | h23 <;> omega,
          show ((k + 1 : ℕ) : K) = (k : K) + 1 by push_cast; ring,
          show 2 * a + ((k : K) + 1) - 1 = 2 * a + (k : K) by ring]
        linear_combination -hB_succ
    have hGk : G k = if k = 0 then 0 else -((k : K) * (2 * a + (k : K) - 1) * B k) := by
      dsimp only [G]; exact ite_congr (propext (by omega : (k = 0 ∨ k = 2 * n + 3) ↔ k = 0))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hTn1_eq, hTn_eq, hGk1, hGk]
    by_cases hk0 : k = 0
    · subst hk0; simp; ring
    · simp only [hk0, ↓reduceIte]; ring
  have hsum_eq : (2 * a + 2 * (n : K) + 1) * ∑ k ∈ range (2 * n + 3), T (n + 1) k -
      (2 * (n : K) + 1) * ∑ k ∈ range (2 * n + 3), T n k = G (2 * n + 3) - G 0 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_congr rfl hstep, sum_range_sub G (2 * n + 3)]
  have hG0 : G 0 = 0 := by simp [G]
  have hG23 : G (2 * n + 3) = 0 := by simp [G]
  rw [hT_n1, hT_n]; linear_combination hsum_eq + hG23 - hG0

/-- **Even-degree terminating Gauss second evaluation at `z = 2`**: for every `n : ℕ` and `a : K`
with `(2 * a)_{2n} ≠ 0`, `₂F₁(-2n, a; 2a; 2) = (1 / 2)_n / (a + 1 / 2)_n`. -/
theorem ordinaryHypergeometric_neg_two_mul_two {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (a : K)
    (hc : (ascPochhammer K (2 * n)).eval (2 * a) ≠ 0) :
    ordinaryHypergeometric (-((2 * n : ℕ) : K)) a (2 * a) (2 : K) =
      (ascPochhammer K n).eval (1 / 2) / (ascPochhammer K n).eval (a + 1 / 2) := by
  induction n with
  | zero => rw [mul_zero, ordinaryHypergeometric_neg_natCast_eq_sum_choose]; simp
  | succ n ih =>
    have hc_prev : (ascPochhammer K (2 * n)).eval (2 * a) ≠ 0 :=
      TauCeti.ascPochhammer_eval_ne_zero_of_le (by omega : 2 * n ≤ 2 * (n + 1)) hc
    have h2an1_ne : (2 * a + 2 * (n : K) + 1) ≠ 0 := by
      have h := hc; rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, ascPochhammer_succ_eval] at h
      exact fun h0 ↦ right_ne_zero_of_mul h (by push_cast; linear_combination h0)
    have ha12_ne : (ascPochhammer K (n + 1)).eval (a + 1 / 2) ≠ 0 :=
      ascPochhammer_two_mul_ne_zero_imp hc
    have htel := wz_summand_telescope (K := K) (n := n) (a := a)
      (by rwa [show 2 * n + 2 = 2 * (n + 1) by omega])
    rw [ih hc_prev] at htel
    have ha_prev_ne : (ascPochhammer K n).eval (a + 1 / 2) ≠ 0 :=
      ascPochhammer_two_mul_ne_zero_imp hc_prev
    have hden_ne : (a + 1 / 2 + (n : K)) ≠ 0 := by
      rw [ascPochhammer_succ_eval] at ha12_ne; exact right_ne_zero_of_mul ha12_ne
    rw [ascPochhammer_succ_eval n (1 / 2), ascPochhammer_succ_eval n (a + 1 / 2),
      eq_div_iff (mul_ne_zero ha_prev_ne hden_ne)]
    have htel' := congrArg (· * (ascPochhammer K n).eval (a + 1 / 2)) htel
    rw [mul_div_assoc', div_mul_cancel₀ _ ha_prev_ne] at htel'
    apply mul_left_cancel₀ h2an1_ne; have h2 : (2 : K) ≠ 0 := two_ne_zero
    calc _ = ((2 * a + 2 * (n : K) + 1) *
            ordinaryHypergeometric (-((2 * (n + 1) : ℕ) : K)) a (2 * a) (2 : K) *
            (ascPochhammer K n).eval (a + 1 / 2)) * (a + 1 / 2 + (n : K)) := by ring
      _ = (2 * (n : K) + 1) * (ascPochhammer K n).eval (1 / 2) * (a + 1 / 2 + (n : K)) := by
          rw [htel']
      _ = _ := by field_simp [h2]; ring

end TerminatingTwo

end Hypergeometric

/-! ### 2. Real Quadratic Transformation and Gauss's Second Summation Theorem -/

namespace Real

private lemma q_mem_ball {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 5 : ℝ) (1 / 2)) :
    4 * x * (1 - x) ∈ Metric.ball (0 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  have h1 : 0 < 1 - 4 * x * (1 - x) := by
    rw [show 1 - 4 * x * (1 - x) = (1 - 2 * x) ^ 2 by ring]
    exact sq_pos_of_pos (by linarith [hx.2])
  have h2 : 0 < 4 * x * (1 - x) + 1 := by
    rw [show 4 * x * (1 - x) + 1 = 1 / 25 + (x + 1 / 5) * (24 / 5 - 4 * x) by ring]
    have hx1 : 0 < x + 1 / 5 := by linarith [hx.1]
    have hx2 : 0 < 24 / 5 - 4 * x := by linarith [hx.2]
    positivity
  constructor <;> linarith

private lemma ball_mem_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 5 : ℝ) (1 / 2)) :
    x ∈ Metric.ball (0 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

private lemma quadratic_half_ode (a b : ℝ) (hc : ∀ k : ℕ, (a + b + 1) / 2 + (k : ℝ) ≠ 0) :
    let c := (a + b + 1) / 2
    let g : ℝ → ℝ := fun t ↦
      ordinaryHypergeometric (a / 2) (b / 2) c (4 * t * (1 - t)) - ordinaryHypergeometric a b c t
    ∀ t ∈ Set.Ioo (-1 / 5 : ℝ) (1 / 2),
      t * (1 - t) * iteratedDeriv 2 g t + (c - (a + b + 1) * t) * deriv g t -
        a * b * g t = 0 := by
  intro c g t ht
  let q : ℝ → ℝ := fun s ↦ 4 * s * (1 - s)
  let F₁ : ℝ → ℝ := ordinaryHypergeometric a b c
  let F₂ : ℝ → ℝ := ordinaryHypergeometric (a / 2) (b / 2) c
  have ht_ball : ‖t‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using ball_mem_of_Ioo ht
  have hqt_ball : ‖q t‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using q_mem_ball ht
  have hc1 : ∀ k : ℕ, c + 1 + (k : ℝ) ≠ 0 :=
    fun k hk ↦ hc (k + 1) (by push_cast; linear_combination hk)
  have hF₁_cd : ContDiffAt ℝ 2 F₁ t := (Hypergeometric.contDiffOn_ordinaryHypergeometric a b c
    (n := 2) t (ball_mem_of_Ioo ht)).contDiffAt (Metric.isOpen_ball.mem_nhds (ball_mem_of_Ioo ht))
  have hF₂_cd : ContDiffAt ℝ 2 F₂ (q t) := (Hypergeometric.contDiffOn_ordinaryHypergeometric
    (a / 2) (b / 2) c (n := 2) (q t) (q_mem_ball ht)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (q_mem_ball ht))
  have hcomp_cd : ContDiffAt ℝ 2 (F₂ ∘ q) t :=
    hF₂_cd.comp t (by fun_prop : ContDiff ℝ 2 q).contDiffAt
  have hdq_fn : ∀ s : ℝ, HasDerivAt q (4 * (1 - 2 * s)) s := fun s ↦
    (((hasDerivAt_id' s).const_mul 4).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv (by ring)
  have hF₂_nhd : ∀ᶠ s in 𝓝 t, deriv (F₂ ∘ q) s = (4 * (1 - 2 * s)) * deriv F₂ (q s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hqs : ‖q s‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using q_mem_ball hs
    rw [((hasDerivAt_ordinaryHypergeometric (a / 2) (b / 2) hc hqs).comp s (hdq_fn s)).deriv,
      deriv_ordinaryHypergeometric (a / 2) (b / 2) hc hqs]; ring
  have hd_F₂q : HasDerivAt (deriv (F₂ ∘ q))
      (-8 * deriv F₂ (q t) + 16 * (1 - 2 * t) ^ 2 * deriv (deriv F₂) (q t)) t := by
    have hd1 : deriv F₂ =ᶠ[𝓝 (q t)] fun w ↦
        (a / 2) * (b / 2) / c * ordinaryHypergeometric (a / 2 + 1) (b / 2 + 1) (c + 1) w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (q_mem_ball ht)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact deriv_ordinaryHypergeometric (a / 2) (b / 2) hc hw
    have hdF₂' : HasDerivAt (deriv F₂) (deriv (deriv F₂) (q t)) (q t) := by
      refine (((hasDerivAt_ordinaryHypergeometric (a / 2 + 1) (b / 2 + 1) hc1 hqt_ball).const_mul
        ((a / 2) * (b / 2) / c)).congr_of_eventuallyEq hd1).congr_deriv ?_
      rw [Filter.EventuallyEq.deriv_eq hd1, ((hasDerivAt_ordinaryHypergeometric (a / 2 + 1)
        (b / 2 + 1) hc1 hqt_ball).const_mul ((a / 2) * (b / 2) / c)).deriv]
    have hlin : HasDerivAt (fun s ↦ 4 * (1 - 2 * s)) (-8) t :=
      ((((hasDerivAt_id' t).const_mul 2).const_sub 1).const_mul 4).congr_deriv (by ring)
    exact ((hlin.mul (hdF₂'.comp t (hdq_fn t))).congr_of_eventuallyEq hF₂_nhd).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  have hg_d1 : deriv g t = 4 * (1 - 2 * t) * deriv F₂ (q t) - deriv F₁ t := by
    rw [show g = (F₂ ∘ q) - F₁ from rfl, ((hcomp_cd.differentiableAt (by norm_num)).hasDerivAt.sub
      (hF₁_cd.differentiableAt (by norm_num)).hasDerivAt).deriv, hF₂_nhd.self_of_nhds]
  have hg_d2 : iteratedDeriv 2 g t =
      -8 * deriv F₂ (q t) + 16 * (1 - 2 * t) ^ 2 * deriv (deriv F₂) (q t) - deriv (deriv F₁) t := by
    rw [show g = (F₂ ∘ q) - F₁ from rfl, iteratedDeriv_sub hcomp_cd hF₁_cd,
      iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one, hd_F₂q.deriv]
  have hode1 := ordinaryHypergeometric_ode a b hc ht_ball
  have hode2 := ordinaryHypergeometric_ode (a / 2) (b / 2) hc hqt_ball
  rw [hg_d1, hg_d2]; dsimp only [g, F₁, F₂, q, c] at hode1 hode2 ⊢
  linear_combination 4 * hode2 - hode1

/-- **Real quadratic transformation** on `(-1 / 5, 1 / 2)`:
`₂F₁(a, b; (a + b + 1) / 2; x) = ₂F₁(a / 2, b / 2; (a + b + 1) / 2; 4 * x * (1 - x))`. -/
theorem ordinaryHypergeometric_quadratic_half (a b : ℝ)
    (hc : ∀ k : ℕ, (a + b + 1) / 2 + (k : ℝ) ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 / 5 : ℝ) (1 / 2)) :
    ordinaryHypergeometric a b ((a + b + 1) / 2) x =
      ordinaryHypergeometric (a / 2) (b / 2) ((a + b + 1) / 2) (4 * x * (1 - x)) := by
  let c : ℝ := (a + b + 1) / 2; let U : Set ℝ := Set.Ioo (-1 / 5 : ℝ) (1 / 2)
  let q : ℝ → ℝ := fun t ↦ 4 * t * (1 - t)
  let g : ℝ → ℝ := fun t ↦
    ordinaryHypergeometric (a / 2) (b / 2) c (q t) - ordinaryHypergeometric a b c t
  have hg_an : AnalyticOnNhd ℝ g U := by
    have hq : AnalyticOnNhd ℝ q Set.univ := fun t _ ↦
      (analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)
    exact ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (a / 2) (b / 2) c).comp
      (hq.mono (Set.subset_univ U)) (fun _ ht ↦ q_mem_ball ht)).sub
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).mono fun _ ht ↦ ball_mem_of_Ioo ht)
  have h0U : (0 : ℝ) ∈ U := by norm_num [U]
  have hiter : ∀ n : ℕ, iteratedDeriv n g 0 = 0 := fun n ↦ by
    refine Nat.strong_induction_on n fun n ih ↦ ?_
    rcases n with _ | k
    · simp [g, q]
    · have h_ev : (fun t ↦ t * (1 - t) * iteratedDeriv 2 g t +
          (c - (a + b + 1) * t) * deriv g t - a * b * g t) =ᶠ[𝓝 0] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds h0U] with t ht using quadratic_half_ode a b hc t ht
      have hdk : iteratedDeriv k (fun t ↦ t * (1 - t) * iteratedDeriv 2 g t +
          (c - (a + b + 1) * t) * deriv g t - a * b * g t) 0 = 0 := by
        rw [h_ev.iteratedDeriv_eq]; simp
      have hcd_g : ContDiffAt ℝ ⊤ g 0 := (hg_an 0 h0U).contDiffAt
      have hcd_dg : ContDiffAt ℝ k (deriv g) 0 := (hg_an 0 h0U).deriv.contDiffAt.of_le le_top
      have hcd_ddg : ContDiffAt ℝ k (iteratedDeriv 2 g) 0 := by
        rw [show iteratedDeriv 2 g = deriv (deriv g) from
          funext fun t ↦ by rw [iteratedDeriv_succ', iteratedDeriv_one]]
        exact (hg_an 0 h0U).deriv.deriv.contDiffAt.of_le le_top
      let p₁ : ℝ → ℝ := fun t ↦ t * (1 - t); let p₂ : ℝ → ℝ := fun t ↦ c - (a + b + 1) * t
      have hp₁ : ContDiffAt ℝ k p₁ 0 := (by fun_prop : ContDiff ℝ k p₁).contDiffAt
      have hp₂ : ContDiffAt ℝ k p₂ 0 := (by fun_prop : ContDiff ℝ k p₂).contDiffAt
      rw [iteratedDeriv_fun_sub ((hp₁.mul hcd_ddg).add (hp₂.mul hcd_dg))
          (contDiffAt_const.mul (hcd_g.of_le le_top)),
        iteratedDeriv_fun_add (hp₁.mul hcd_ddg) (hp₂.mul hcd_dg),
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hp₁ hcd_ddg,
        iteratedDeriv_fun_mul hp₂ hcd_dg] at hdk
      have hiter_two : ∀ m : ℕ, iteratedDeriv m (iteratedDeriv 2 g) 0 = iteratedDeriv (m + 2) g 0 :=
        fun m ↦ by simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
      have hterm1 : (∑ i ∈ range (k + 1), (k.choose i : ℝ) * iteratedDeriv i p₁ 0 *
          iteratedDeriv (k - i) (iteratedDeriv 2 g) 0) = (k : ℝ) * iteratedDeriv (k + 1) g 0 := by
        have hp₁0 : iteratedDeriv 0 p₁ 0 = 0 := by simp [p₁]
        have hp₁1 : iteratedDeriv 1 p₁ 0 = 1 := by
          rw [iteratedDeriv_one]
          exact (((hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_id' (0 : ℝ)).const_sub 1)).congr_deriv
            (by ring)).deriv
        rcases k with _ | k'
        · simp [hp₁0]
        · rw [Finset.sum_eq_single 1]
          · rw [Nat.choose_one_right, hp₁1, show k' + 1 - 1 = k' by omega, hiter_two]
            push_cast; ring
          · intro i hi hi1; have hi_le : i ≤ k' + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
            rcases Nat.lt_trichotomy i 1 with hi0 | rfl | _
            · simp [show i = 0 by omega, hp₁0]
            · exact absurd rfl hi1
            · rw [hiter_two, ih (k' + 1 - i + 2) (by omega)]; simp
          · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
      have hterm2 : (∑ i ∈ range (k + 1), (k.choose i : ℝ) * iteratedDeriv i p₂ 0 *
          iteratedDeriv (k - i) (deriv g) 0) = c * iteratedDeriv (k + 1) g 0 := by
        rw [Finset.sum_eq_single 0]
        · simp [p₂, ← iteratedDeriv_succ']
        · intro i hi _; have hi_le : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
          rw [← iteratedDeriv_succ', ih (k - i + 1) (by omega)]; simp
        · intro hnot; exact absurd (mem_range.mpr (Nat.zero_lt_succ k)) hnot
      rw [hterm1, hterm2, ih k (Nat.lt_succ_self k), mul_zero, sub_zero] at hdk
      exact (mul_eq_zero.mp (by linear_combination hdk : (c + (k : ℝ)) * _ = 0)).resolve_left (hc k)
  have htop : analyticOrderAt g 0 = ⊤ := by
    by_contra hne; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt g 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg_an 0 h0U)).mpr (fun i _ ↦ hiter i)
    rw [← hm] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  have hzero := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0U
    (analyticOrderAt_eq_top.mp htop) hx
  dsimp only [g, Pi.zero_apply] at hzero; linarith

/-- **Gauss's second summation theorem over `ℝ`**: for all `a, b : ℝ` with
`(a + b + 1) / 2 + k ≠ 0` (`∀ k : ℕ`), `₂F₁(a, b; (a + b + 1) / 2; 1 / 2)` equals
`Γ((a + b + 1) / 2) * Γ(1 / 2) / (Γ((a + 1) / 2) * Γ((b + 1) / 2))`. -/
theorem ordinaryHypergeometric_gaussSecond (a b : ℝ)
    (hc : ∀ k : ℕ, (a + b + 1) / 2 + (k : ℝ) ≠ 0) :
    ordinaryHypergeometric a b ((a + b + 1) / 2) (1 / 2) =
      Real.Gamma ((a + b + 1) / 2) * Real.Gamma (1 / 2) /
        (Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2)) := by
  let c : ℝ := (a + b + 1) / 2; let q : ℝ → ℝ := fun x ↦ 4 * x * (1 - x)
  have hF_cont : ContinuousAt (ordinaryHypergeometric a b c : ℝ → ℝ) (1 / 2) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c (1 / 2) (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; norm_num)).continuousAt
  have hL : Tendsto (ordinaryHypergeometric a b c : ℝ → ℝ) (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (ordinaryHypergeometric a b c (1 / 2 : ℝ))) :=
    hF_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hq_tendsto : Tendsto q (𝓝[<] (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hq12 : q (1 / 2) = 1 := by dsimp [q]; norm_num
      conv_rhs => rw [← hq12]
      exact (by fun_prop : Continuous q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1 / 2)
      have hsq : 1 - q x = (1 - 2 * x) ^ 2 := by dsimp [q]; ring
      rw [Set.mem_Iio]; linarith [sq_pos_of_pos (by linarith : 0 < 1 - 2 * x)]
  have hR_lim := (Real.tendsto_ordinaryHypergeometric_one_left (a := a / 2) (b := b / 2) hc
    (by ring_nf; norm_num)).comp hq_tendsto
  have h_ev : (ordinaryHypergeometric a b c : ℝ → ℝ) =ᶠ[𝓝[<] (1 / 2 : ℝ)]
      fun x ↦ ordinaryHypergeometric (a / 2) (b / 2) c (q x) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 5 : ℝ) < 1 / 2)] with x hx
    exact ordinaryHypergeometric_quadratic_half a b hc hx
  rw [tendsto_nhds_unique (hL.congr' h_ev) hR_lim,
    show (a + b + 1) / 2 - a / 2 - b / 2 = 1 / 2 by ring,
    show (a + b + 1) / 2 - a / 2 = (b + 1) / 2 by ring,
    show (a + b + 1) / 2 - b / 2 = (a + 1) / 2 by ring,
    mul_comm (Real.Gamma ((b + 1) / 2)) (Real.Gamma ((a + 1) / 2))]

end Real

/-! ### 3. Complex Gauss's Second Summation Theorem and Polynomial Specializations -/

namespace Complex

private lemma ascPochhammer_eval_ofReal (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    simp

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) (hx : |x| < 1) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have hxR : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hR := (TauCeti.hasSum_ordinaryHypergeometric a b c hxR).map Complex.ofRealCLM
    Complex.continuous_ofReal
  have hC := TauCeti.hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) hxC
  refine hR.unique (hC.congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    ordinaryHypergeometricCoefficient, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_pow, ascPochhammer_eval_ofReal]

private lemma differentiable_ascPochhammer_eval (k : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun z ↦ (ascPochhammer ℂ k).eval (g z)) := by
  induction k with
  | zero => simp [differentiable_const]
  | succ k ih => simp_rw [ascPochhammer_succ_eval]; exact ih.mul (hg.add_const (k : ℂ))

private lemma isOpen_gaussSecond_domain (w : ℂ) :
    IsOpen {z : ℂ | ∀ k : ℕ, (z + w + 1) / 2 + (k : ℂ) ≠ 0} := by
  rw [Metric.isOpen_iff]; intro z₀ hz₀
  let K₀ : ℕ := 2 * ⌈‖z₀‖ + ‖w‖⌉₊ + 4
  have hK₀ : (Finset.range K₀).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let d : ℝ := (Finset.range K₀).inf' hK₀ fun k ↦ ‖(z₀ + w + 1) / 2 + (k : ℂ)‖
  refine ⟨min d 1, lt_min ((Finset.lt_inf'_iff hK₀).mpr fun k _ ↦
    norm_pos_iff.mpr (hz₀ k)) zero_lt_one, fun z hz k hk ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzd : ‖z - z₀‖ < d := hz.trans_le (min_le_left _ _)
  have hz1 : ‖z - z₀‖ < 1 := hz.trans_le (min_le_right _ _)
  by_cases hkk : k < K₀
  · have hinf : d ≤ ‖(z₀ + w + 1) / 2 + (k : ℂ)‖ := Finset.inf'_le _ (Finset.mem_range.mpr hkk)
    have hnorm := congrArg norm (show ((z₀ + w + 1) / 2 + (k : ℂ)) -
      ((z + w + 1) / 2 + (k : ℂ)) = (z₀ - z) / 2 by ring)
    rw [hk, sub_zero, norm_div, norm_sub_rev, Complex.norm_ofNat] at hnorm
    linarith [norm_nonneg (z - z₀)]
  · have hkK : (2 : ℝ) * ⌈‖z₀‖ + ‖w‖⌉₊ + 4 ≤ k := by exact_mod_cast le_of_not_gt hkk
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have htri := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at htri; linarith
    have hzw : ‖z + w + 1‖ ≤ ‖z₀‖ + ‖w‖ + 2 := by
      have h1 := norm_add_le (z + w) 1; have h2 := norm_add_le z w; rw [norm_one] at h1; linarith
    have hceil : ‖z₀‖ + ‖w‖ ≤ ⌈‖z₀‖ + ‖w‖⌉₊ := Nat.le_ceil _
    have hlow : (k : ℝ) - ‖(z + w + 1) / 2‖ ≤ ‖(z + w + 1) / 2 + (k : ℂ)‖ := by
      simpa only [Complex.norm_natCast, add_comm] using
        norm_sub_le_norm_add (k : ℂ) ((z + w + 1) / 2)
    rw [hk, norm_zero, norm_div, Complex.norm_ofNat] at hlow; linarith

private lemma complex_ratio_bound_aux {z₀ w z : ℂ} {j : ℕ} (hz : ‖z - z₀‖ ≤ 1 / 2)
    (hj : 20 * (⌈‖z₀‖ + ‖w‖⌉₊ + 2) ≤ j) (hc_step : (z + w + 1) / 2 + (j : ℂ) ≠ 0) :
    ‖(z + (j : ℂ)) * (w + (j : ℂ)) /
        (((z + w + 1) / 2 + (j : ℂ)) * ((j : ℂ) + 1) * 2)‖ ≤ 9 / 10 := by
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 / 2 := by
    have htri := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at htri; linarith
  have hceil : ‖z₀‖ + ‖w‖ ≤ ⌈‖z₀‖ + ‖w‖⌉₊ := Nat.le_ceil _
  have hjR : (20 : ℝ) * (⌈‖z₀‖ + ‖w‖⌉₊ + 2) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌈‖z₀‖ + ‖w‖⌉₊]
  have hzn : ‖z + (j : ℂ)‖ ≤ (6 / 5 : ℝ) * (j : ℝ) :=
    (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith [norm_nonneg w])
  have hwn : ‖w + (j : ℂ)‖ ≤ (6 / 5 : ℝ) * (j : ℝ) :=
    (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith [norm_nonneg z₀])
  have hzw : ‖(z + w + 1) / 2‖ ≤ (‖z₀‖ + ‖w‖ + 3 / 2) / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le (z + w) 1; have h2 := norm_add_le z w; rw [norm_one] at h1; linarith
  have hcn : (4 / 5 : ℝ) * (j : ℝ) ≤ ‖(z + w + 1) / 2 + (j : ℂ)‖ := by
    have htri : (j : ℝ) - ‖(z + w + 1) / 2‖ ≤ ‖(z + w + 1) / 2 + (j : ℂ)‖ := by
      simpa only [Complex.norm_natCast, add_comm] using
        norm_sub_le_norm_add (j : ℂ) ((z + w + 1) / 2)
    linarith
  have hj1n : (j : ℝ) ≤ ‖(j : ℂ) + 1‖ := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by push_cast; linarith).trans
        (Complex.norm_natCast (j + 1)).ge
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc _ ≤ ((6 / 5 : ℝ) * (j : ℝ)) * ((6 / 5 : ℝ) * (j : ℝ)) /
          ((4 / 5 : ℝ) * (j : ℝ) * (j : ℝ) * 2) := by gcongr
    _ = 9 / 10 := by field_simp [hj_pos.ne']; norm_num

private lemma analyticOnNhd_gaussSecond_left (w : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ordinaryHypergeometric z w ((z + w + 1) / 2) (1 / 2 : ℂ))
      {z : ℂ | ∀ k : ℕ, (z + w + 1) / 2 + (k : ℂ) ≠ 0} := by
  let U : Set ℂ := {z : ℂ | ∀ k : ℕ, (z + w + 1) / 2 + (k : ℂ) ≠ 0}
  let term : ℕ → ℂ → ℂ := fun j z ↦
    ordinaryHypergeometricCoefficient z w ((z + w + 1) / 2) j * (1 / 2 : ℂ) ^ j
  have hU_open : IsOpen U := isOpen_gaussSecond_domain w
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hU_open
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (by norm_num)
  have hcl_sub : Metric.closedBall z₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith [min_le_left (r₀ / 2) (1 / 2)])).trans hr₀_sub
  let J : ℕ := 20 * (⌈‖z₀‖ + ‖w‖⌉₊ + 2)
  have hterm_diff₀ : ∀ j : ℕ, DifferentiableOn ℂ (term j) (Metric.ball z₀ r₀) := fun j z hz ↦ by
    have hc_ne : (ascPochhammer ℂ j).eval ((z + w + 1) / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩; exact hr₀_sub hz k (by rw [hk]; ring)
    have hd1 : Differentiable ℂ (fun u ↦
        ((j ! : ℂ)⁻¹ * (ascPochhammer ℂ j).eval u * (ascPochhammer ℂ j).eval w) *
          (1 / 2 : ℂ) ^ j) :=
      (((differentiable_const _).mul (differentiable_ascPochhammer_eval j differentiable_id)).mul
        (differentiable_const _)).mul (differentiable_const _)
    have hd2 := differentiable_ascPochhammer_eval j
      (((differentiable_id.add_const w).add_const 1).div_const 2)
    refine (((hd1 z).div (hd2 z) hc_ne).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_))
      |>.differentiableWithinAt
    simp only [Pi.div_apply, term, ordinaryHypergeometricCoefficient, div_eq_mul_inv]; ac_rfl
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ J, ∀ z ∈ Metric.closedBall z₀ r, ‖term j z‖ ≤ M := by
    have h_each : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.closedBall z₀ r, ‖term j z‖ ≤ C :=
      fun j ↦
        let ⟨C, hC⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
          ((hterm_diff₀ j).continuousOn.mono
            (Metric.closedBall_subset_ball (by linarith [min_le_left (r₀ / 2) (1 / 2)])))
        ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩
    choose C hC_nn hC_le using h_each
    exact ⟨∑ i ∈ range (J + 1), C i, sum_nonneg fun i _ ↦ hC_nn i, fun j hj z hz ↦
      (hC_le j z hz).trans (single_le_sum (fun i _ ↦ hC_nn i) (mem_range.mpr (by omega)))⟩
  obtain ⟨M, _, hM_le⟩ := hM_exists
  have hratio : ∀ j : ℕ, J ≤ j → ∀ z ∈ Metric.closedBall z₀ r,
      ‖term (j + 1) z‖ ≤ (9 / 10 : ℝ) * ‖term j z‖ := fun j hj z hz ↦ by
    have hzU : z ∈ U := hcl_sub hz
    have hcj : (ascPochhammer ℂ j).eval ((z + w + 1) / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩; exact hzU k (by rw [hk]; ring)
    have hstep_eq : term (j + 1) z = term j z * ((z + (j : ℂ)) * (w + (j : ℂ)) /
        (((z + w + 1) / 2 + (j : ℂ)) * ((j : ℂ) + 1) * 2)) := by
      dsimp only [term, ordinaryHypergeometricCoefficient]
      rw [Nat.factorial_succ, ascPochhammer_succ_eval j z, ascPochhammer_succ_eval j w,
        ascPochhammer_succ_eval j ((z + w + 1) / 2), pow_succ]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
        (by exact_mod_cast Nat.succ_ne_zero j : (j : ℂ) + 1 ≠ 0), hcj, hzU j]
    rw [hstep_eq, norm_mul, mul_comm ‖term j z‖]
    exact mul_le_mul_of_nonneg_right (complex_ratio_bound_aux
      ((by simpa [Metric.mem_closedBall, dist_eq_norm] using hz :
        ‖z - z₀‖ ≤ r).trans (min_le_right _ _)) hj (hzU j)) (norm_nonneg _)
  let u : ℕ → ℝ := fun j ↦ if j < J then M else M * (9 / 10 : ℝ) ^ (j - J)
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff J]
    have heq : (fun m ↦ u (m + J)) = fun m ↦ M * (9 / 10 : ℝ) ^ m := by ext m; simp [u]
    rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  have hbound : ∀ (j : ℕ) (z : ℂ), z ∈ Metric.ball z₀ r → ‖term j z‖ ≤ u j := fun j z hz ↦ by
    have hzcl : z ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hz
    by_cases hlt : j < J
    · simpa [u, hlt] using hM_le j hlt.le z hzcl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hlt); clear hlt
      simp only [u, not_lt.mpr (Nat.le_add_right J m), ↓reduceIte, Nat.add_sub_cancel_left]
      induction m with
      | zero => simpa using hM_le J le_rfl z hzcl
      | succ m ihm =>
        calc _ = ‖term (J + m + 1) z‖ := by rw [add_assoc]
          _ ≤ (9 / 10 : ℝ) * ‖term (J + m) z‖ := hratio (J + m) (by omega) z hzcl
          _ ≤ (9 / 10 : ℝ) * (M * (9 / 10 : ℝ) ^ m) := by gcongr
          _ = M * (9 / 10 : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
  have hdiff_tsum := Complex.differentiableOn_tsum_of_summable_norm hu_sum
    (fun j ↦ (hterm_diff₀ j).mono (Metric.ball_subset_ball
      (by linarith [min_le_left (r₀ / 2) (1 / 2)]))) Metric.isOpen_ball hbound
  exact (((hdiff_tsum.congr fun z _ ↦ by
    rw [ordinaryHypergeometric_eq_tsum]; simp only [smul_eq_mul, term]).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)))).differentiableWithinAt

private lemma gaussSecond_complex_of_forall_real (w : ℂ)
    (hreal : ∀ x : ℝ, (∀ k : ℕ, ((x : ℂ) + w + 1) / 2 + (k : ℂ) ≠ 0) →
      ordinaryHypergeometric (x : ℂ) w (((x : ℂ) + w + 1) / 2) (1 / 2 : ℂ) =
        Complex.Gamma (((x : ℂ) + w + 1) / 2) * Complex.Gamma (1 / 2) /
          (Complex.Gamma (((x : ℂ) + 1) / 2) * Complex.Gamma ((w + 1) / 2))) :
    ∀ z : ℂ, (∀ k : ℕ, (z + w + 1) / 2 + (k : ℂ) ≠ 0) →
      ordinaryHypergeometric z w ((z + w + 1) / 2) (1 / 2 : ℂ) =
        Complex.Gamma ((z + w + 1) / 2) * Complex.Gamma (1 / 2) /
          (Complex.Gamma ((z + 1) / 2) * Complex.Gamma ((w + 1) / 2)) := by
  let U : Set ℂ := {z : ℂ | ∀ k : ℕ, (z + w + 1) / 2 + (k : ℂ) ≠ 0}
  let L : ℂ → ℂ := fun z ↦ ordinaryHypergeometric z w ((z + w + 1) / 2) (1 / 2 : ℂ)
  let R : ℂ → ℂ := fun z ↦ Complex.Gamma ((z + w + 1) / 2) * Complex.Gamma (1 / 2) *
    (Complex.Gamma ((z + 1) / 2))⁻¹ * (Complex.Gamma ((w + 1) / 2))⁻¹
  have hU_eq : U = (Set.range fun k : ℕ ↦ -(w + 1 + 2 * (k : ℂ)))ᶜ := by
    ext z; simp only [U, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_range, not_exists]
    exact ⟨fun hz k hzk ↦ hz k (by linear_combination -hzk / 2),
      fun hz k hzk ↦ hz k (by linear_combination -2 * hzk)⟩
  have hU_conn : IsPreconnected U := by
    rw [hU_eq]; exact (Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Set.countable_range _)).isPreconnected
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) (isOpen_gaussSecond_domain w)
    have hG_diff := (Complex.differentiableAt_Gamma _
      (fun k hk ↦ hz k (by dsimp at hk; linear_combination hk))).comp z
      (((differentiableAt_id (x := z)).add_const w).add_const 1 |>.div_const 2)
    have hG_inv :=
      (Complex.differentiable_one_div_Gamma.comp ((differentiable_id.add_const 1).div_const 2)) z
    exact (((hG_diff.mul (differentiableAt_const _)).mul hG_inv).mul
      (differentiableAt_const _)).differentiableWithinAt
  let x₀ : ℝ := (⌈‖w‖⌉₊ : ℝ) + 2
  have hx_mem : ∀ x : ℝ, x₀ ≤ x → (x : ℂ) ∈ U := fun x hx k hk ↦ by
    have hre := congrArg Complex.re hk
    have hwr : -‖w‖ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
    have hceil : ‖w‖ ≤ ⌈‖w‖⌉₊ := Nat.le_ceil _; have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [add_re, div_ofNat_re, ofReal_re, one_re, natCast_re, zero_re] at hre; linarith
  let seq : ℕ → ℂ := fun n ↦ ((x₀ + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq_tendsto : Tendsto seq atTop (𝓝[≠] (x₀ : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun n h ↦ ?_⟩
    · have hR : Tendsto (fun n : ℕ ↦ x₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x₀ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hR; exact Complex.continuous_ofReal.continuousAt.tendsto.comp hR
    · have hre := congrArg Complex.re h; simp only [seq, ofReal_re] at hre
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), L z = R z := by
    refine hseq_tendsto.frequently (Eventually.frequently (Eventually.of_forall fun n ↦ ?_))
    have heq := hreal (x₀ + 1 / ((n : ℝ) + 1)) (hx_mem _ (by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    dsimp only [L, R, seq]; rw [heq]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hEq := (analyticOnNhd_gaussSecond_left w).eqOn_of_preconnected_of_frequently_eq hR_an
    hU_conn (hx_mem x₀ le_rfl) hfreq
  intro z hz; have hz' := hEq hz; dsimp only [L, R] at hz'
  rw [hz']; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- **Gauss's second summation theorem over `ℂ`**: for all `a, b : ℂ` with
`(a + b + 1) / 2 + k ≠ 0` (`∀ k : ℕ`), `₂F₁(a, b; (a + b + 1) / 2; 1 / 2)` equals
`Γ((a + b + 1) / 2) * Γ(1 / 2) / (Γ((a + 1) / 2) * Γ((b + 1) / 2))`. -/
theorem ordinaryHypergeometric_gaussSecond (a b : ℂ)
    (hc : ∀ k : ℕ, (a + b + 1) / 2 + (k : ℂ) ≠ 0) :
    ordinaryHypergeometric a b ((a + b + 1) / 2) (1 / 2 : ℂ) =
      Complex.Gamma ((a + b + 1) / 2) * Complex.Gamma (1 / 2) /
        (Complex.Gamma ((a + 1) / 2) * Complex.Gamma ((b + 1) / 2)) := by
  have h_real_right : ∀ (z : ℂ) (x : ℝ), (∀ k : ℕ, (z + (x : ℂ) + 1) / 2 + (k : ℂ) ≠ 0) →
      ordinaryHypergeometric z (x : ℂ) ((z + (x : ℂ) + 1) / 2) (1 / 2 : ℂ) =
        Complex.Gamma ((z + (x : ℂ) + 1) / 2) * Complex.Gamma (1 / 2) /
          (Complex.Gamma ((z + 1) / 2) * Complex.Gamma (((x : ℂ) + 1) / 2)) := fun z x ↦
    gaussSecond_complex_of_forall_real (x : ℂ) (fun y hy ↦ by
      have hcast := congrArg Complex.ofReal
        (Real.ordinaryHypergeometric_gaussSecond y x (fun k hk ↦ hy k (by exact_mod_cast hk)))
      rw [ofReal_ordinaryHypergeometric y x ((y + x + 1) / 2) (1 / 2) (by norm_num)] at hcast
      push_cast at hcast
      simpa only [← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] using hcast) z
  have hsym := gaussSecond_complex_of_forall_real a (fun x hx ↦ by
    have h := h_real_right a x (fun k hk ↦ hx k (by linear_combination hk))
    rw [TauCeti.ordinaryHypergeometric_symm,
      show (a + (x : ℂ) + 1) / 2 = ((x : ℂ) + a + 1) / 2 by ring,
      mul_comm (Complex.Gamma ((a + 1) / 2)) (Complex.Gamma (((x : ℂ) + 1) / 2))] at h
    exact h) b (fun k hk ↦ hc k (by linear_combination hk))
  rw [TauCeti.ordinaryHypergeometric_symm, show (a + b + 1) / 2 = (b + a + 1) / 2 by ring,
    mul_comm (Complex.Gamma ((a + 1) / 2)) (Complex.Gamma ((b + 1) / 2))]
  exact hsym

end Complex

/-! ### 4. Terminating Gauss Second Evaluations at `z = 1 / 2` over General Fields -/

namespace Hypergeometric

section TerminatingHalf

private lemma ascPochhammer_eval_natCast_add_ne_zero {K : Type*} [Field K] [CharZero K]
    (n m k : ℕ) (hn : 1 ≤ n) : (ascPochhammer K k).eval ((n : K) + (m : K)) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
  have h0 : n + m + j = 0 := by
    exact_mod_cast (by push_cast; linear_combination hj : ((n + m + j : ℕ) : K) = 0)
  omega

private lemma ascPochhammer_two_mul_shift_eval {K : Type*} [Field K] [CharZero K] (m : ℕ) (b : K) :
    (ascPochhammer K (2 * m)).eval ((b + 1) / 2 - (m : K)) =
      (-1 : K) ^ m * (ascPochhammer K m).eval ((1 - b) / 2) *
        (ascPochhammer K m).eval ((b + 1) / 2) := by
  have hsplit := TauCeti.ascPochhammer_add_eval ((b + 1) / 2 - (m : K)) m m
  rw [show m + m = 2 * m by omega,
    show (b + 1) / 2 - (m : K) + (m : K) = (b + 1) / 2 by ring] at hsplit
  have href := TauCeti.ascPochhammer_eval_neg_sub_add_one ((1 - b) / 2) m
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [show -((1 - b) / 2) - (m : K) + 1 = (b + 1) / 2 - (m : K) by field_simp [h2]; ring] at href
  rw [hsplit, href]

private lemma eval_poly_cleared_hypergeom {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (c : K[X]) (x : K)
    (hc : (ascPochhammer K n).eval (c.eval x) ≠ 0) :
    (∑ k ∈ range (n + 1), C ((-1 : K) ^ k * (n.choose k : K) * (1 / 2 : K) ^ k) *
      (ascPochhammer K k).comp X * (ascPochhammer K (n - k)).comp (c + C (k : K))).eval x =
      (ascPochhammer K n).eval (c.eval x) *
        ordinaryHypergeometric (-(n : K)) x (c.eval x) (1 / 2 : K) := by
  rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose, mul_sum,
    show eval x (∑ k ∈ range (n + 1), _) = ∑ k ∈ range (n + 1), eval x _ from
      map_sum (Polynomial.evalRingHom x) _ _]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hck : (ascPochhammer K k).eval (c.eval x) ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero_of_le hkm hc
  have hsplit : (ascPochhammer K n).eval (c.eval x) = (ascPochhammer K k).eval (c.eval x) *
      (ascPochhammer K (n - k)).eval (c.eval x + (k : K)) := by
    have h := TauCeti.ascPochhammer_add_eval (c.eval x) k (n - k); rwa [Nat.add_sub_of_le hkm] at h
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X]; rw [hsplit]
  calc _ = (ascPochhammer K (n - k)).eval (c.eval x + (k : K)) *
          ((-1 : K) ^ k * (n.choose k : K) * (1 / 2 : K) ^ k *
            ((ascPochhammer K k).eval (c.eval x) *
              ((ascPochhammer K k).eval x / (ascPochhammer K k).eval (c.eval x)))) := by
          rw [mul_div_cancel₀ _ hck]; ring
    _ = _ := by ring

private lemma ascPochhammer_eval_neg_two_mul_add_ne_zero {K : Type*} [Field K] [CharZero K]
    (n N : ℕ) (hN : 1 ≤ N) : (ascPochhammer K n).eval (1 - (N : K) - (n : K)) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkn⟩
  have hnat' : N + n = 1 + k := by exact_mod_cast (by push_cast; linear_combination -hkn :
    ((N + n : ℕ) : K) = ((1 + k : ℕ) : K))
  omega

private lemma inj_neg_two_mul_shift {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Function.Injective (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : K) - (n : K)) := by
  intro i j hij
  have hij_nat : i + 1 = j + 1 := by
    exact_mod_cast mul_left_cancel₀ two_ne_zero
      (by linear_combination -hij : (2 : K) * ((i + 1 : ℕ) : K) = (2 : K) * ((j + 1 : ℕ) : K))
  omega

private lemma rev_neg_two_mul_shift_eval {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n N : ℕ) (hN : 1 ≤ N)
    (h2N : (ascPochhammer K n).eval (2 * (N : K)) ≠ 0) :
    ordinaryHypergeometric (-(n : K)) (N : K) (2 * (N : K)) (2 : K) =
      (2 : K) ^ n * ((ascPochhammer K n).eval (N : K) / (ascPochhammer K n).eval (2 * (N : K))) *
        ordinaryHypergeometric (-(n : K)) (1 - 2 * (N : K) - (n : K))
          (1 - (N : K) - (n : K)) (1 / 2 : K) := by
  have hN_ne : (ascPochhammer K n).eval (N : K) ≠ 0 := by
    simpa using ascPochhammer_eval_natCast_add_ne_zero (K := K) N 0 n hN
  have hrev := ordinaryHypergeometric_neg_natCast_reversal (K := K) n (N : K) (2 * (N : K)) (2 : K)
    (by norm_num) h2N (by rwa [show 2 * (N : K) - (N : K) = (N : K) by ring])
  rw [TauCeti.ordinaryHypergeometric_symm] at hrev
  simpa only [show 2 * (N : K) - (N : K) = (N : K) by ring,
    show 1 + (N : K) - 2 * (N : K) - (n : K) = 1 - (N : K) - (n : K) by ring,
    show -((1 - (2 : K)) / (2 : K)) = (1 / 2 : K) by norm_num] using hrev

/-- **Even-degree terminating Gauss second evaluation at `z = 1 / 2`**: over any topological field
`K` of characteristic zero, whenever `((b + 1) / 2 - m)_{2m} ≠ 0`,
`₂F₁(-2m, b; (b + 1) / 2 - m; 1 / 2) = (1 / 2)_m / ((1 - b) / 2)_m`. -/
theorem ordinaryHypergeometric_neg_two_mul_half {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) (b : K)
    (hc : (ascPochhammer K (2 * m)).eval ((b + 1) / 2 - (m : K)) ≠ 0) :
    ordinaryHypergeometric (-((2 * m : ℕ) : K)) b ((b + 1) / 2 - (m : K)) (1 / 2 : K) =
      (ascPochhammer K m).eval (1 / 2) / (ascPochhammer K m).eval ((1 - b) / 2) := by
  let c : K[X] := (X + 1) * C (1 / 2) - C (m : K)
  let P : K[X] := ∑ k ∈ range (2 * m + 1),
    C ((-1 : K) ^ k * ((2 * m).choose k : K) * (1 / 2 : K) ^ k) *
      (ascPochhammer K k).comp X * (ascPochhammer K (2 * m - k)).comp (c + C (k : K))
  let Q : K[X] := C ((-1 : K) ^ m * (ascPochhammer K m).eval (1 / 2)) *
    (ascPochhammer K m).comp ((X + 1) * C (1 / 2))
  have hc_eval : ∀ x : K, c.eval x = (x + 1) / 2 - (m : K) := fun x ↦ by simp [c]; ring
  have hP_eval : ∀ x : K, (ascPochhammer K (2 * m)).eval ((x + 1) / 2 - (m : K)) ≠ 0 →
      P.eval x = (ascPochhammer K (2 * m)).eval ((x + 1) / 2 - (m : K)) *
        ordinaryHypergeometric (-((2 * m : ℕ) : K)) x ((x + 1) / 2 - (m : K)) (1 / 2 : K) :=
    fun x hcx ↦ by
      simpa only [hc_eval] using eval_poly_cleared_hypergeom (2 * m) c x (by rwa [hc_eval])
  have hQ_eval : ∀ x : K,
      Q.eval x = (ascPochhammer K (2 * m)).eval ((x + 1) / 2 - (m : K)) *
        ((ascPochhammer K m).eval (1 / 2) / (ascPochhammer K m).eval ((1 - x) / 2)) ∨
        (ascPochhammer K (2 * m)).eval ((x + 1) / 2 - (m : K)) = 0 := fun x ↦ by
    by_cases hcx : (ascPochhammer K (2 * m)).eval ((x + 1) / 2 - (m : K)) = 0
    · exact Or.inr hcx
    · left; have hfac := ascPochhammer_two_mul_shift_eval m x
      have hne1 : (ascPochhammer K m).eval ((1 - x) / 2) ≠ 0 :=
        fun h0 ↦ hcx (by rw [hfac, h0, mul_zero, zero_mul])
      simp only [Q, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one,
        show (x + 1) * (1 / 2) = (x + 1) / 2 by ring, hfac]; field_simp [hne1]
  have hinf : {x : K | P.eval x = Q.eval x}.Infinite := by
    let f : ℕ → K := fun j ↦ 1 - 2 * ((j + 1 : ℕ) : K) - ((2 * m : ℕ) : K)
    refine Set.infinite_of_injective_forall_mem (inj_neg_two_mul_shift (2 * m)) fun j ↦ ?_
    let N : ℕ := j + 1; have hN : 1 ≤ N := by dsimp [N]; omega
    have h2N : (ascPochhammer K (2 * m)).eval (2 * (N : K)) ≠ 0 := by
      simpa [two_mul] using
        ascPochhammer_eval_natCast_add_ne_zero (K := K) (2 * N) 0 (2 * m) (by omega)
    have hN_ne : (ascPochhammer K m).eval (N : K) ≠ 0 := by
      simpa using ascPochhammer_eval_natCast_add_ne_zero (K := K) N 0 m hN
    have hNm := ascPochhammer_eval_natCast_add_ne_zero (K := K) N m m hN
    have hN12 := ascPochhammer_two_mul_ne_zero_imp h2N
    have hf_sub : (f j + 1) / 2 - (m : K) = 1 - (N : K) - ((2 * m : ℕ) : K) := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero; dsimp [f, N]; push_cast; field_simp [h2]; ring
    have hcf : (ascPochhammer K (2 * m)).eval ((f j + 1) / 2 - (m : K)) ≠ 0 := by
      rw [hf_sub]; exact ascPochhammer_eval_neg_two_mul_add_ne_zero (2 * m) N hN
    have hsplit_N : (ascPochhammer K (2 * m)).eval (N : K) =
        (ascPochhammer K m).eval (N : K) * (ascPochhammer K m).eval ((N : K) + (m : K)) := by
      simpa [two_mul] using TauCeti.ascPochhammer_add_eval (N : K) m m
    have hrev := rev_neg_two_mul_shift_eval (2 * m) N hN h2N
    rw [ordinaryHypergeometric_neg_two_mul_two (K := K) m (N : K) h2N,
      show 1 - 2 * (N : K) - ((2 * m : ℕ) : K) = f j from rfl, ← hf_sub,
      TauCeti.ascPochhammer_eval_two_mul,
      show (4 : K) ^ m = (2 : K) ^ (2 * m) by rw [pow_mul]; norm_num, hsplit_N] at hrev
    have hcancel : (2 : K) ^ (2 * m) * ((ascPochhammer K m).eval (N : K) *
        (ascPochhammer K m).eval ((N : K) + (m : K)) / ((2 : K) ^ (2 * m) *
          (ascPochhammer K m).eval (N : K) * (ascPochhammer K m).eval ((N : K) + 1 / 2))) =
        (ascPochhammer K m).eval ((N : K) + (m : K)) /
          (ascPochhammer K m).eval ((N : K) + 1 / 2) := by
      rw [mul_div_assoc', ← mul_assoc ((2 : K) ^ (2 * m)),
        mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero (2 * m) two_ne_zero) hN_ne)]
    rw [hcancel] at hrev
    have hrev_mul := congrArg (· * (ascPochhammer K m).eval ((N : K) + 1 / 2)) hrev
    rw [div_mul_cancel₀ _ hN12, mul_right_comm, div_mul_cancel₀ _ hN12] at hrev_mul
    have hval : ordinaryHypergeometric (-((2 * m : ℕ) : K)) (f j) ((f j + 1) / 2 - (m : K))
        (1 / 2 : K) =
        (ascPochhammer K m).eval (1 / 2) / (ascPochhammer K m).eval ((N : K) + (m : K)) :=
      (eq_div_iff hNm).2 (by rw [mul_comm]; exact hrev_mul.symm)
    have h1f : (1 - f j) / 2 = (N : K) + (m : K) := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero; dsimp [f, N]; push_cast; field_simp [h2]; ring
    rw [Set.mem_ofPred_eq, hP_eval (f j) hcf, hval]
    rcases hQ_eval (f j) with hQ_ok | h_bad
    · rw [hQ_ok, h1f]
    · exact absurd h_bad hcf
  have hPb : P.eval b = Q.eval b := congrArg (eval b) (Polynomial.eq_of_infinite_eval_eq P Q hinf)
  rw [hP_eval b hc] at hPb
  rcases hQ_eval b with hQ_ok | h_bad
  · rw [hQ_ok] at hPb; exact mul_left_cancel₀ hc hPb
  · exact absurd h_bad hc

/-- **Odd-degree terminating Gauss second evaluation at `z = 1 / 2`**: over any topological field
`K` of characteristic zero, whenever `(b / 2 - m)_{2m + 1} ≠ 0`,
`₂F₁(-(2m + 1), b; b / 2 - m; 1 / 2) = 0`. -/
theorem ordinaryHypergeometric_neg_two_mul_add_one_half {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) (b : K)
    (hc : (ascPochhammer K (2 * m + 1)).eval (b / 2 - (m : K)) ≠ 0) :
    ordinaryHypergeometric (-((2 * m + 1 : ℕ) : K)) b (b / 2 - (m : K)) (1 / 2 : K) = 0 := by
  let c : K[X] := X * C (1 / 2) - C (m : K)
  let P : K[X] := ∑ k ∈ range (2 * m + 2),
    C ((-1 : K) ^ k * ((2 * m + 1).choose k : K) * (1 / 2 : K) ^ k) *
      (ascPochhammer K k).comp X * (ascPochhammer K (2 * m + 1 - k)).comp (c + C (k : K))
  have hc_eval : ∀ x : K, c.eval x = x / 2 - (m : K) := fun x ↦ by simp [c]; ring
  have hP_eval : ∀ x : K, (ascPochhammer K (2 * m + 1)).eval (x / 2 - (m : K)) ≠ 0 →
      P.eval x = (ascPochhammer K (2 * m + 1)).eval (x / 2 - (m : K)) *
        ordinaryHypergeometric (-((2 * m + 1 : ℕ) : K)) x (x / 2 - (m : K)) (1 / 2 : K) :=
    fun x hcx ↦ by
      simpa only [hc_eval] using eval_poly_cleared_hypergeom (2 * m + 1) c x (by rwa [hc_eval])
  have hinf : {x : K | P.eval x = (0 : K[X]).eval x}.Infinite := by
    let f : ℕ → K := fun j ↦ 1 - 2 * ((j + 1 : ℕ) : K) - ((2 * m + 1 : ℕ) : K)
    refine Set.infinite_of_injective_forall_mem (inj_neg_two_mul_shift (2 * m + 1)) fun j ↦ ?_
    let N : ℕ := j + 1; have hN : 1 ≤ N := by dsimp [N]; omega
    have h2N : (ascPochhammer K (2 * m + 1)).eval (2 * (N : K)) ≠ 0 := by
      simpa [two_mul] using
        ascPochhammer_eval_natCast_add_ne_zero (K := K) (2 * N) 0 (2 * m + 1) (by omega)
    have hN_ne : (ascPochhammer K (2 * m + 1)).eval (N : K) ≠ 0 := by
      simpa using ascPochhammer_eval_natCast_add_ne_zero (K := K) N 0 (2 * m + 1) hN
    have hf_sub : f j / 2 - (m : K) = 1 - (N : K) - ((2 * m + 1 : ℕ) : K) := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero; dsimp [f, N]; push_cast; field_simp [h2]; ring
    have hcf : (ascPochhammer K (2 * m + 1)).eval (f j / 2 - (m : K)) ≠ 0 := by
      rw [hf_sub]; exact ascPochhammer_eval_neg_two_mul_add_ne_zero (2 * m + 1) N hN
    have hrev := rev_neg_two_mul_shift_eval (2 * m + 1) N hN h2N
    rw [ordinaryHypergeometric_neg_two_mul_add_one_two (K := K) m (N : K) h2N,
      show 1 - 2 * (N : K) - ((2 * m + 1 : ℕ) : K) = f j from rfl, ← hf_sub] at hrev
    have hzero := (mul_eq_zero.mp hrev.symm).resolve_left
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (div_ne_zero hN_ne h2N))
    rw [Set.mem_ofPred_eq, eval_zero, hP_eval (f j) hcf, hzero, mul_zero]
  have hPb : P.eval b = 0 := by rw [Polynomial.eq_of_infinite_eval_eq P 0 hinf, eval_zero]
  rw [hP_eval b hc] at hPb; exact (mul_eq_zero.mp hPb).resolve_left hc

end TerminatingHalf

/-! ### 5. Concrete Evaluation and Sharpness Witnesses -/

/-- Rational witness for `Hypergeometric.ordinaryHypergeometric_neg_two_mul_two`:
`₂F₁(-2, 1; 2; 2) = 1 / 3`. -/
theorem ordinaryHypergeometric_neg_two_two_witness :
    ordinaryHypergeometric (-((2 : ℕ) : ℚ)) 1 2 (2 : ℚ) = 1 / 3 := by
  have h := ordinaryHypergeometric_neg_two_mul_two (K := ℚ) 1 1
    (by norm_num [ascPochhammer_succ_eval])
  norm_num [ascPochhammer_succ_eval] at h; exact h

/-- Rational witness for `Hypergeometric.ordinaryHypergeometric_neg_two_mul_half`:
`₂F₁(-2, 2; 1 / 2; 1 / 2) = -1`. -/
theorem ordinaryHypergeometric_neg_two_mul_half_witness :
    ordinaryHypergeometric (-((2 : ℕ) : ℚ)) 2 (1 / 2) (1 / 2 : ℚ) = -1 := by
  have h := ordinaryHypergeometric_neg_two_mul_half (K := ℚ) 1 2
    (by norm_num [ascPochhammer_succ_eval])
  norm_num [ascPochhammer_succ_eval] at h; exact h

/-- Sharpness witness for `Hypergeometric.ordinaryHypergeometric_neg_natCast_pfaff`:
at `z = 1`, `₂F₁(-1, 1; 2; 1) = 1 / 2 ≠ 0`, showing `z ≠ 1` cannot be omitted. -/
theorem ordinaryHypergeometric_neg_natCast_pfaff_one_ne :
    ordinaryHypergeometric (-((1 : ℕ) : ℚ)) 1 2 (1 : ℚ) ≠
      (1 - (1 : ℚ)) ^ 1 *
        ordinaryHypergeometric (-((1 : ℕ) : ℚ)) (2 - 1) 2 ((1 : ℚ) / (1 - 1)) := by
  rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose]
  norm_num [Finset.sum_range_succ, ascPochhammer_succ_eval]

end Hypergeometric

namespace Real

/-- Concrete evaluation of `Real.ordinaryHypergeometric_gaussSecond`:
`₂F₁(1, 1; 3 / 2; 1 / 2) = π / 2`. -/
theorem ordinaryHypergeometric_gaussSecond_one_one :
    ordinaryHypergeometric (1 : ℝ) 1 (3 / 2) (1 / 2 : ℝ) = Real.pi / 2 := by
  have h := ordinaryHypergeometric_gaussSecond 1 1 (fun k ↦ by positivity)
  rw [show ((1 : ℝ) + 1 + 1) / 2 = 3 / 2 by norm_num,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one] at h
  rw [h, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, mul_assoc, Real.mul_self_sqrt Real.pi_nonneg]; ring

/-- Sharpness witness for `Real.ordinaryHypergeometric_gaussSecond`: at `a = -1, b = 0`,
`(a + b + 1) / 2 = 0` violates the non-pole hypothesis, and `₂F₁(-1, 0; 0; 1 / 2) = 1 ≠ 0`. -/
theorem ordinaryHypergeometric_gaussSecond_pole_sharpness :
    ordinaryHypergeometric (-1 : ℝ) 0 0 (1 / 2 : ℝ) ≠
      Real.Gamma ((-1 + 0 + 1) / 2) * Real.Gamma (1 / 2) /
        (Real.Gamma ((-1 + 1) / 2) * Real.Gamma ((0 + 1) / 2)) := by
  have hlhs : ordinaryHypergeometric (-1 : ℝ) 0 0 (1 / 2 : ℝ) = 1 := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose]
    norm_num [Finset.sum_range_succ, ascPochhammer_succ_eval]
  have hrhs : Real.Gamma ((-1 + 0 + 1) / 2) * Real.Gamma (1 / 2) /
      (Real.Gamma ((-1 + 1) / 2) * Real.Gamma ((0 + 1) / 2)) = 0 := by norm_num [Real.Gamma_zero]
  rw [hlhs, hrhs]; norm_num

end Real

namespace Complex

/-- Non-real complex evaluation of `Complex.ordinaryHypergeometric_gaussSecond` at `a = I, b = -I`:
`₂F₁(I, -I; 1 / 2; 1 / 2) = Γ(1 / 2) ^ 2 / (Γ((I + 1) / 2) * Γ((-I + 1) / 2))`. -/
theorem ordinaryHypergeometric_gaussSecond_I :
    ordinaryHypergeometric Complex.I (-Complex.I) (1 / 2) (1 / 2 : ℂ) =
      Complex.Gamma (1 / 2) ^ 2 /
        (Complex.Gamma ((Complex.I + 1) / 2) * Complex.Gamma ((-Complex.I + 1) / 2)) := by
  have hc : ∀ k : ℕ, (Complex.I + -Complex.I + 1) / 2 + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa only [add_neg_cancel, zero_add, sq] using
    ordinaryHypergeometric_gaussSecond Complex.I (-Complex.I) hc

end Complex
