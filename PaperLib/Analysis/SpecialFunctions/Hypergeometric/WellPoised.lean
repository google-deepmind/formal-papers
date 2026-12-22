module

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Very-Well-Poised Hypergeometric Transformations: Dougall and Whipple

Algebraic transformation and summation theory for terminating very-well-poised generalized
hypergeometric series over characteristic-zero fields `K`, built on
`Hypergeometric.generalizedCoeff`, `Hypergeometric.terminatingGeneralized`,
`Hypergeometric.generalized`, and `(ascPochhammer K n).eval`:

1. **Telescoping very-well-poised `₃F₂(1)` and Dougall's terminating `₅F₄(1)` summation**:
   - exact closed-form partial sums for `₃F₂(A, 1 + A / 2, -M; A / 2, 1 + A + M; 1)` (`0 ≤ N ≤ M`)
     and full evaluation `if M = 0 then 1 else 0`;
   - Dougall's terminating `₅F₄(1)` summation obtained from a Pfaff–Saalschütz double-sum
     reduction to the telescoping `₃F₂(1)` sum.
2. **Whipple's well-poised `₇F₆(1)` transformation**:
   - reduction of terminating very-well-poised `₇F₆(1)` to balanced `₄F₃(1)` via the shared
     Pfaff–Saalschütz double-sum identity and Dougall's `₅F₄(1)` summation, in both
     `terminatingGeneralized` and topological-field `generalized` forms.
3. **Concrete `ℚ` benchmark witness**:
   - explicit rational parameter witness verifying non-vacuity and exact evaluation of Whipple's
     `₇F₆` transformation.

## Main declarations

* `Hypergeometric.sum_veryWellPoised_three_two_partial`,
  `Hypergeometric.terminatingGeneralized_veryWellPoised_three_two`,
  `Hypergeometric.terminatingGeneralized_dougall_five_four`,
  `Hypergeometric.generalized_dougall_five_four`.
* `Hypergeometric.terminatingGeneralized_whipple_seven_six`,
  `Hypergeometric.generalized_whipple_seven_six`.
* `Hypergeometric.terminatingGeneralized_whipple_seven_six_witness_rat`.

## References

* Victor J. W. Guo, Ji-Cai Liu, Michael J. Schlosser, *An extension of a supercongruence of Long
  and Ramakrishna*, arXiv:2012.13672 (2020) (source licensed under CC0 1.0).
-/

public section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

/-! ### 1. Telescoping Very-Well-Poised `₃F₂(1)` and Dougall's `₅F₄(1)` Summation -/
section VeryWellPoisedAndDougall

private lemma ascPochhammer_eval_one_add_div {K : Type*} [Field K] (a : K) (k : ℕ)
    (ha : a ≠ 0) (hak : (ascPochhammer K k).eval a ≠ 0) :
    (ascPochhammer K k).eval (1 + a) / (ascPochhammer K k).eval a = (a + k) / a := by
  rw [div_eq_div_iff hak ha]
  calc (ascPochhammer K k).eval (1 + a) * a
      = a * (ascPochhammer K k).eval (a + 1) := by rw [mul_comm, add_comm]
    _ = (ascPochhammer K (k + 1)).eval a := (TauCeti.ascPochhammer_succ_eval_left k a).symm
    _ = (a + k) * (ascPochhammer K k).eval a := by rw [ascPochhammer_succ_eval, mul_comm]

/-- Closed-form partial sums (`0 ≤ N ≤ M`) of the terminating very-well-poised `₃F₂(1)` series
`₃F₂(A, 1 + A / 2, -M; A / 2, 1 + A + M; 1)`. -/
theorem sum_veryWellPoised_three_two_partial {K : Type*} [Field K] [CharZero K]
    (M N : ℕ) (A : K) (hNM : N ≤ M)
    (hA2 : (ascPochhammer K M).eval (A / 2) ≠ 0)
    (hAM : (ascPochhammer K M).eval (1 + A + M) ≠ 0) :
    ∑ k ∈ range (N + 1),
        generalizedCoeff ![A, 1 + A / 2, -(M : K)] ![A / 2, 1 + A + M] 1 k =
      ((ascPochhammer K N).eval (A + 1) * (ascPochhammer K N).eval (1 - (M : K))) /
        ((N ! : K) * (ascPochhammer K N).eval (1 + A + M)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih (Nat.le_of_succ_le hNM)]
    have hA2_N1 := TauCeti.ascPochhammer_eval_ne_zero_of_le hNM hA2
    have hA2_ne : A / 2 ≠ 0 := by
      simpa [ascPochhammer_one] using
        TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le N)) hA2_N1
    have hA_ne : A ≠ 0 := fun h0 ↦ hA2_ne (by simp [h0])
    have hAM_N1 := TauCeti.ascPochhammer_eval_ne_zero_of_le hNM hAM
    have hAM_N := TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.le_succ N) hAM_N1
    have hAM_s : 1 + A + M + (N : K) ≠ 0 :=
      right_ne_zero_of_mul (ascPochhammer_succ_eval N (1 + A + M) ▸ hAM_N1)
    have hNf : (N ! : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hN1 : (N + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hcoeff : generalizedCoeff ![A, 1 + A / 2, -(M : K)] ![A / 2, 1 + A + M] 1 (N + 1) =
        ((ascPochhammer K (N + 1)).eval A * (ascPochhammer K (N + 1)).eval (-(M : K)) *
          ((A / 2 + ((N + 1 : ℕ) : K)) / (A / 2))) /
        (((N + 1)! : K) * (ascPochhammer K (N + 1)).eval (1 + A + M)) := by
      rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two, one_pow, mul_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [(div_eq_iff hA2_N1).mp (ascPochhammer_eval_one_add_div (A / 2) (N + 1) hA2_ne hA2_N1)]
      field_simp [hA2_N1, hA2_ne, hAM_N1]
    have hfac : (((N + 1)! : ℕ) : K) = (N + 1 : K) * (N ! : K) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hM_left : (ascPochhammer K (N + 1)).eval (-(M : K)) =
        -(M : K) * (ascPochhammer K N).eval (1 - (M : K)) := by
      rw [TauCeti.ascPochhammer_succ_eval_left, show -(M : K) + 1 = 1 - (M : K) by ring]
    rw [hcoeff, TauCeti.ascPochhammer_succ_eval_left N A, hM_left,
      ascPochhammer_succ_eval N (A + 1), ascPochhammer_succ_eval N (1 - (M : K)),
      ascPochhammer_succ_eval N (1 + A + M), hfac]
    set pA := (ascPochhammer K N).eval (A + 1); set pM := (ascPochhammer K N).eval (1 - (M : K))
    set pD := (ascPochhammer K N).eval (1 + A + M)
    push_cast; field_simp [hA_ne, hA2_ne, hAM_N, hAM_s, hNf, hN1]; ring

/-- Evaluation of the terminating very-well-poised `₃F₂(1)` series:
`₃F₂(A, 1 + A / 2, -M; A / 2, 1 + A + M; 1) = if M = 0 then 1 else 0`. -/
theorem terminatingGeneralized_veryWellPoised_three_two {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (A : K)
    (hA2 : (ascPochhammer K M).eval (A / 2) ≠ 0)
    (hAM : (ascPochhammer K M).eval (1 + A + M) ≠ 0) :
    terminatingGeneralized M ![A, 1 + A / 2, -(M : K)] ![A / 2, 1 + A + M] 1 =
      if M = 0 then 1 else 0 := by
  cases M with
  | zero => simp
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), terminatingGeneralized_def,
      sum_veryWellPoised_three_two_partial (m + 1) (m + 1) A le_rfl hA2 hAM]
    have hzero : (ascPochhammer K (m + 1)).eval (1 - ((m + 1 : ℕ) : K)) = 0 := by
      rw [show (1 : K) - ((m + 1 : ℕ) : K) = -(m : K) by push_cast; ring]
      exact ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self m)
    rw [hzero, mul_zero, zero_div]

private lemma pfaffSaalschutz_wellPoised_pair {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (a b c : K)
    (hab : (ascPochhammer K m).eval (1 + a - b) ≠ 0)
    (hac : (ascPochhammer K m).eval (1 + a - c) ≠ 0) :
    ((ascPochhammer K m).eval b * (ascPochhammer K m).eval c) /
      ((ascPochhammer K m).eval (1 + a - b) * (ascPochhammer K m).eval (1 + a - c)) =
      ∑ k ∈ range (m + 1),
        ((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval (1 + a - b - c) *
          (ascPochhammer K k).eval (a + m)) /
        ((k ! : K) * (ascPochhammer K k).eval (1 + a - b) *
          (ascPochhammer K k).eval (1 + a - c)) := by
  have hEAB_arg : (1 + a - b) - (1 + a - b - c) - (a + (m : K)) = -(1 + a - c) - m + 1 := by ring
  have hEAB : (ascPochhammer K m).eval ((1 + a - b) - (1 + a - b - c) - (a + m)) ≠ 0 := by
    rw [hEAB_arg, TauCeti.ascPochhammer_eval_neg_sub_add_one]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) hac
  have hps := terminatingGeneralized_pfaffSaalschutz m (1 + a - b - c) (a + m) (1 + a - b) hab hEAB
  rw [hEAB_arg, show 1 + (1 + a - b - c) + (a + (m : K)) - (1 + a - b) - m = 1 + a - c by ring,
    show (1 + a - b) - (1 + a - b - c) = c by ring,
    show (1 + a - b) - (a + (m : K)) = -b - m + 1 by ring,
    TauCeti.ascPochhammer_eval_neg_sub_add_one b m,
    TauCeti.ascPochhammer_eval_neg_sub_add_one (1 + a - c) m] at hps
  have hsign : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  calc ((ascPochhammer K m).eval b * (ascPochhammer K m).eval c) /
        ((ascPochhammer K m).eval (1 + a - b) * (ascPochhammer K m).eval (1 + a - c))
      = ((ascPochhammer K m).eval c * ((-1 : K) ^ m * (ascPochhammer K m).eval b)) /
        ((ascPochhammer K m).eval (1 + a - b) *
          ((-1 : K) ^ m * (ascPochhammer K m).eval (1 + a - c))) := by
        field_simp [hsign, hab, hac]
    _ = terminatingGeneralized m ![-(m : K), 1 + a - b - c, a + m] ![1 + a - b, 1 + a - c] 1 :=
        hps.symm
    _ = _ := by
        rw [terminatingGeneralized_def]; refine sum_congr rfl fun k _ ↦ ?_
        rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two, one_pow, mul_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; ring

private lemma ascPochhammer_eval_neg_add_div_factorial {K : Type*} [Field K] [CharZero K]
    (k j : ℕ) :
    (ascPochhammer K k).eval (-((k + j : ℕ) : K)) / (((k + j)! : ℕ) : K) =
      (-1 : K) ^ k / (j ! : K) := by
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hkjf : (((k + j)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + j).factorial_ne_zero
  have hchoose : (((k + j).choose k : ℕ) : K) * (k ! : K) * (j ! : K) = (((k + j)! : ℕ) : K) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
    rw [Nat.add_sub_cancel_left] at hnat; exact_mod_cast hnat
  have hpoch := (div_eq_iff hkf).mp
    (ascPochhammer_eval_neg_natCast_div_factorial (K := K) (k + j) k)
  rw [hpoch, div_eq_div_iff hkjf hjf, ← hchoose]; ring

private lemma ascPochhammer_wellPoised_shift {K : Type*} [Field K] [CharZero K]
    {n k j : ℕ} {a : K} (hn : 0 < n) (hkj : k + j ≤ n)
    (ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0) :
    (ascPochhammer K (k + j)).eval a *
        ((ascPochhammer K (k + j)).eval (1 + a / 2) / (ascPochhammer K (k + j)).eval (a / 2)) *
        (ascPochhammer K k).eval (a + ((k + j : ℕ) : K)) =
      (ascPochhammer K (2 * k)).eval (a + 1) * (ascPochhammer K j).eval (a + 2 * k) *
        ((ascPochhammer K j).eval (1 + (a + 2 * k) / 2) /
          (ascPochhammer K j).eval ((a + 2 * k) / 2)) := by
  have ha2_ne : a / 2 ≠ 0 := by
    simpa [ascPochhammer_one] using TauCeti.ascPochhammer_eval_ne_zero_of_le hn ha2
  have ha_ne : a ≠ 0 := fun h0 ↦ ha2_ne (by simp [h0])
  have hleft := ascPochhammer_eval_one_add_div (a / 2) (k + j) ha2_ne
    (TauCeti.ascPochhammer_eval_ne_zero_of_le hkj ha2)
  have hpoch_lhs : (ascPochhammer K (k + j)).eval a *
      (ascPochhammer K k).eval (a + ((k + j : ℕ) : K)) = (ascPochhammer K (2 * k + j)).eval a := by
    rw [← TauCeti.ascPochhammer_add_eval, show k + j + k = 2 * k + j by omega]
  have h2k_rel : a * (ascPochhammer K (2 * k)).eval (a + 1) =
      (ascPochhammer K (2 * k)).eval a * (a + 2 * k) := by
    rw [← TauCeti.ascPochhammer_succ_eval_left, ascPochhammer_succ_eval]; push_cast; ring
  cases j with
  | zero =>
    simp only [Nat.add_zero, ascPochhammer_zero, eval_one, div_one, mul_one] at hleft ⊢
    rw [hleft]
    have h1 : (ascPochhammer K k).eval a * (ascPochhammer K k).eval (a + k) =
        (ascPochhammer K (2 * k)).eval a := by rw [← TauCeti.ascPochhammer_add_eval, two_mul]
    calc (ascPochhammer K k).eval a * ((a / 2 + k) / (a / 2)) * (ascPochhammer K k).eval (a + k)
        = (ascPochhammer K (2 * k)).eval a * ((a / 2 + k) / (a / 2)) := by rw [← h1]; ring
      _ = ((ascPochhammer K (2 * k)).eval a * (a + 2 * k)) / a := by field_simp [ha2_ne, ha_ne]
      _ = (a * (ascPochhammer K (2 * k)).eval (a + 1)) / a := by rw [h2k_rel]
      _ = (ascPochhammer K (2 * k)).eval (a + 1) := mul_div_cancel_left₀ _ ha_ne
  | succ j =>
    have ha2k_j : (ascPochhammer K (j + 1)).eval ((a + 2 * k) / 2) ≠ 0 := by
      rw [show (a + 2 * (k : K)) / 2 = a / 2 + k by ring]
      exact TauCeti.ascPochhammer_eval_ne_zero_of_le (show j + 1 ≤ n - k by omega)
        (ascPochhammer_eval_shift_ne_zero_of_le (by omega) ha2)
    have ha2k_ne : (a + 2 * (k : K)) / 2 ≠ 0 := by
      simpa [ascPochhammer_one] using
        TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.succ_pos j) ha2k_j
    have ha2k_full : a + 2 * (k : K) ≠ 0 := fun h0 ↦ ha2k_ne (by simp [h0])
    rw [hleft, ascPochhammer_eval_one_add_div ((a + 2 * k) / 2) (j + 1) ha2k_ne ha2k_j]
    have hsplit : (ascPochhammer K (2 * k + (j + 1))).eval a =
        (ascPochhammer K (2 * k)).eval a * (ascPochhammer K (j + 1)).eval (a + 2 * k) := by
      rw [TauCeti.ascPochhammer_add_eval]; push_cast; rfl
    have hdiv : (ascPochhammer K (2 * k)).eval a =
        (a * (ascPochhammer K (2 * k)).eval (a + 1)) / (a + 2 * k) :=
      (eq_div_iff ha2k_full).mpr h2k_rel.symm
    calc (ascPochhammer K (k + (j + 1))).eval a *
            ((a / 2 + ((k + (j + 1) : ℕ) : K)) / (a / 2)) *
            (ascPochhammer K k).eval (a + ((k + (j + 1) : ℕ) : K))
        = (ascPochhammer K (2 * k)).eval a * (ascPochhammer K (j + 1)).eval (a + 2 * k) *
            ((a / 2 + ((k + (j + 1) : ℕ) : K)) / (a / 2)) := by rw [← hsplit, ← hpoch_lhs]; ring
      _ = ((a * (ascPochhammer K (2 * k)).eval (a + 1)) / (a + 2 * k)) *
            (ascPochhammer K (j + 1)).eval (a + 2 * k) *
            ((a / 2 + ((k + (j + 1) : ℕ) : K)) / (a / 2)) := by rw [hdiv]
      _ = _ := by
          set p1 := (ascPochhammer K (2 * k)).eval (a + 1)
          set p2 := (ascPochhammer K (j + 1)).eval (a + 2 * k)
          push_cast; field_simp [ha2_ne, ha2k_ne, ha2k_full, ha_ne]; ring

private lemma wellPoised_double_sum_term {K : Type*} [Field K] [CharZero K]
    {n k j : ℕ} (hn : 0 < n) (hkj : k + j ≤ n) (a b c : K)
    (ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0) (hab : (ascPochhammer K n).eval (1 + a - b) ≠ 0)
    (hac : (ascPochhammer K n).eval (1 + a - c) ≠ 0)
    (han : (ascPochhammer K n).eval (1 + a + n) ≠ 0) :
    ((ascPochhammer K (k + j)).eval a *
        ((ascPochhammer K (k + j)).eval (1 + a / 2) / (ascPochhammer K (k + j)).eval (a / 2)) *
        (ascPochhammer K (k + j)).eval (-(n : K)) /
        ((((k + j)! : ℕ) : K) * (ascPochhammer K (k + j)).eval (1 + a + n))) *
      (((ascPochhammer K k).eval (-((k + j : ℕ) : K)) *
        (ascPochhammer K k).eval (1 + a - b - c) *
        (ascPochhammer K k).eval (a + ((k + j : ℕ) : K))) /
        ((k ! : K) * (ascPochhammer K k).eval (1 + a - b) *
          (ascPochhammer K k).eval (1 + a - c))) =
    ((-1 : K) ^ k * (ascPochhammer K (2 * k)).eval (a + 1) *
      (ascPochhammer K k).eval (1 + a - b - c) * (ascPochhammer K k).eval (-(n : K))) /
      ((k ! : K) * (ascPochhammer K k).eval (1 + a - b) *
        (ascPochhammer K k).eval (1 + a - c) * (ascPochhammer K k).eval (1 + a + n)) *
      generalizedCoeff ![a + 2 * k, 1 + (a + 2 * k) / 2, -((n - k : ℕ) : K)]
        ![(a + 2 * k) / 2, 1 + (a + 2 * k) + ((n - k : ℕ) : K)] 1 j := by
  have hkn : k ≤ n := by omega
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hkjf : (((k + j)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + j).factorial_ne_zero
  have habk := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hab
  have hack := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hac
  have hank := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn han
  have han_kj : (ascPochhammer K (k + j)).eval (1 + a + n) =
      (ascPochhammer K k).eval (1 + a + n) *
        (ascPochhammer K j).eval (1 + (a + 2 * k) + ((n - k : ℕ) : K)) := by
    rw [TauCeti.ascPochhammer_add_eval]; congr 2; rw [Nat.cast_sub hkn]; ring
  have han_j := right_ne_zero_of_mul (han_kj ▸ TauCeti.ascPochhammer_eval_ne_zero_of_le hkj han)
  have hneg_kj : (ascPochhammer K (k + j)).eval (-(n : K)) =
      (ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K j).eval (-((n - k : ℕ) : K)) := by
    rw [TauCeti.ascPochhammer_add_eval]; congr 2; rw [Nat.cast_sub hkn]; ring
  have ha2_j : (ascPochhammer K j).eval ((a + 2 * k) / 2) ≠ 0 := by
    rw [show (a + 2 * (k : K)) / 2 = a / 2 + k by ring]
    exact TauCeti.ascPochhammer_eval_ne_zero_of_le (show j ≤ n - k by omega)
      (ascPochhammer_eval_shift_ne_zero_of_le hkn ha2)
  have hinner :
      generalizedCoeff ![a + 2 * k, 1 + (a + 2 * k) / 2, -((n - k : ℕ) : K)]
          ![(a + 2 * k) / 2, 1 + (a + 2 * k) + ((n - k : ℕ) : K)] 1 j =
        ((ascPochhammer K j).eval (a + 2 * k) *
          ((ascPochhammer K j).eval (1 + (a + 2 * k) / 2) /
            (ascPochhammer K j).eval ((a + 2 * k) / 2)) *
          (ascPochhammer K j).eval (-((n - k : ℕ) : K))) /
        ((j ! : K) * (ascPochhammer K j).eval (1 + (a + 2 * k) + ((n - k : ℕ) : K))) := by
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two, one_pow, mul_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [ha2_j, han_j, hjf]
  rw [hinner, han_kj, hneg_kj]
  have hwp := ascPochhammer_wellPoised_shift hn hkj ha2
  have hfn := ascPochhammer_eval_neg_add_div_factorial (K := K) k j
  set A1 := (ascPochhammer K (k + j)).eval a *
    ((ascPochhammer K (k + j)).eval (1 + a / 2) / (ascPochhammer K (k + j)).eval (a / 2))
  set A2 := (ascPochhammer K k).eval (a + ((k + j : ℕ) : K))
  set B1 := (ascPochhammer K (2 * k)).eval (a + 1) * (ascPochhammer K j).eval (a + 2 * k) *
    ((ascPochhammer K j).eval (1 + (a + 2 * k) / 2) / (ascPochhammer K j).eval ((a + 2 * k) / 2))
  set F1 := (ascPochhammer K k).eval (-((k + j : ℕ) : K))
  set N1 := (ascPochhammer K k).eval (-(n : K))
  set N2 := (ascPochhammer K j).eval (-((n - k : ℕ) : K))
  set C1 := (ascPochhammer K k).eval (1 + a - b - c)
  set Db := (ascPochhammer K k).eval (1 + a - b); set Dc := (ascPochhammer K k).eval (1 + a - c)
  set Dn1 := (ascPochhammer K k).eval (1 + a + n)
  set Dn2 := (ascPochhammer K j).eval (1 + (a + 2 * k) + ((n - k : ℕ) : K))
  calc (A1 * (N1 * N2) / ((((k + j)! : ℕ) : K) * (Dn1 * Dn2))) *
        ((F1 * C1 * A2) / ((k ! : K) * Db * Dc))
      = (A1 * A2) * (F1 / (((k + j)! : ℕ) : K)) *
          ((C1 * N1 * N2) / ((k ! : K) * Db * Dc * Dn1 * Dn2)) := by
        field_simp [hkjf, hank, han_j, hkf, habk, hack]
    _ = B1 * ((-1 : K) ^ k / (j ! : K)) *
          ((C1 * N1 * N2) / ((k ! : K) * Db * Dc * Dn1 * Dn2)) := by rw [hwp, hfn]
    _ = _ := by simp only [B1]; field_simp [hkf, hjf, habk, hack, hank, han_j]

private lemma wellPoised_double_sum_reduction {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) (a b c : K) (w : ℕ → K)
    (ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0) (hab : (ascPochhammer K n).eval (1 + a - b) ≠ 0)
    (hac : (ascPochhammer K n).eval (1 + a - c) ≠ 0)
    (han : (ascPochhammer K n).eval (1 + a + n) ≠ 0) :
    ∑ m ∈ range (n + 1),
        generalizedCoeff ![a, 1 + a / 2, b, c, -(n : K)]
          ![a / 2, 1 + a - b, 1 + a - c, 1 + a + n] 1 m * w m =
      ∑ k ∈ range (n + 1),
        ((-1 : K) ^ k * (ascPochhammer K (2 * k)).eval (a + 1) *
          (ascPochhammer K k).eval (1 + a - b - c) * (ascPochhammer K k).eval (-(n : K))) /
          ((k ! : K) * (ascPochhammer K k).eval (1 + a - b) *
            (ascPochhammer K k).eval (1 + a - c) * (ascPochhammer K k).eval (1 + a + n)) *
        ∑ j ∈ range (n - k + 1),
          generalizedCoeff ![a + 2 * k, 1 + (a + 2 * k) / 2, -((n - k : ℕ) : K)]
            ![(a + 2 * k) / 2, 1 + (a + 2 * k) + ((n - k : ℕ) : K)] 1 j * w (k + j) := by
  have hexpand : ∀ m ∈ range (n + 1),
      generalizedCoeff ![a, 1 + a / 2, b, c, -(n : K)]
          ![a / 2, 1 + a - b, 1 + a - c, 1 + a + n] 1 m * w m =
        ∑ k ∈ range (m + 1),
          ((ascPochhammer K m).eval a *
            ((ascPochhammer K m).eval (1 + a / 2) / (ascPochhammer K m).eval (a / 2)) *
            (ascPochhammer K m).eval (-(n : K)) /
            ((m ! : K) * (ascPochhammer K m).eval (1 + a + n))) *
          (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval (1 + a - b - c) *
            (ascPochhammer K k).eval (a + m)) /
            ((k ! : K) * (ascPochhammer K k).eval (1 + a - b) *
              (ascPochhammer K k).eval (1 + a - c))) * w m := fun m hm ↦ by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have ha2m := TauCeti.ascPochhammer_eval_ne_zero_of_le hmn ha2
    have habm := TauCeti.ascPochhammer_eval_ne_zero_of_le hmn hab
    have hacm := TauCeti.ascPochhammer_eval_ne_zero_of_le hmn hac
    have hanm := TauCeti.ascPochhammer_eval_ne_zero_of_le hmn han
    have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hsplit :
        generalizedCoeff ![a, 1 + a / 2, b, c, -(n : K)]
            ![a / 2, 1 + a - b, 1 + a - c, 1 + a + n] 1 m =
          ((ascPochhammer K m).eval a *
            ((ascPochhammer K m).eval (1 + a / 2) / (ascPochhammer K m).eval (a / 2)) *
            (ascPochhammer K m).eval (-(n : K)) /
            ((m ! : K) * (ascPochhammer K m).eval (1 + a + n))) *
          (((ascPochhammer K m).eval b * (ascPochhammer K m).eval c) /
            ((ascPochhammer K m).eval (1 + a - b) * (ascPochhammer K m).eval (1 + a - c))) := by
      rw [generalizedCoeff_def, Fin.prod_univ_five, Fin.prod_univ_four, one_pow, mul_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      field_simp [ha2m, habm, hacm, hanm, hmf]
    rw [hsplit, pfaffSaalschutz_wellPoised_pair m a b c habm hacm, mul_sum, sum_mul]
  rw [sum_congr rfl hexpand]
  calc ∑ m ∈ range (n + 1), ∑ k ∈ range (m + 1), _
      = ∑ k ∈ range (n + 1), ∑ m ∈ Ico k (n + 1), _ := by
        simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), _ :=
        sum_congr rfl fun k hk ↦ by
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          rw [sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
    _ = _ := sum_congr rfl fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [mul_sum]
        exact sum_congr rfl fun j hj ↦ by
          have hkj : k + j ≤ n := by have := Nat.lt_succ_iff.mp (mem_range.mp hj); omega
          rw [wellPoised_double_sum_term hn hkj a b c ha2 hab hac han, mul_assoc]

/-- **Dougall's terminating `₅F₄(1)` summation theorem** for
`Hypergeometric.terminatingGeneralized`: over any field `K` of characteristic zero, assuming
`(a / 2)_n`, `(1 + a - d)_n`, `(1 + a - e)_n`, and `(1 + a + n)_n` are nonzero,
`₅F₄(a, 1 + a / 2, d, e, -n; a / 2, 1 + a - d, 1 + a - e, 1 + a + n; 1) =`
`((a + 1)_n * (a - d - e + 1)_n) / ((a - d + 1)_n * (a - e + 1)_n)`. -/
theorem terminatingGeneralized_dougall_five_four {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a d e : K)
    (ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0)
    (had : (ascPochhammer K n).eval (1 + a - d) ≠ 0)
    (hae : (ascPochhammer K n).eval (1 + a - e) ≠ 0)
    (han : (ascPochhammer K n).eval (1 + a + n) ≠ 0) :
    terminatingGeneralized n ![a, 1 + a / 2, d, e, -(n : K)]
        ![a / 2, 1 + a - d, 1 + a - e, 1 + a + n] 1 =
      ((ascPochhammer K n).eval (a + 1) * (ascPochhammer K n).eval (a - d - e + 1)) /
        ((ascPochhammer K n).eval (a - d + 1) * (ascPochhammer K n).eval (a - e + 1)) := by
  cases n with
  | zero => simp
  | succ m =>
    have hred := wellPoised_double_sum_reduction (Nat.succ_pos m) a d e (fun _ ↦ 1) ha2 had hae han
    simp only [mul_one] at hred
    rw [terminatingGeneralized_def, hred]
    have hinner : ∀ k ∈ range (m + 1 + 1),
        ∑ j ∈ range (m + 1 - k + 1),
            generalizedCoeff ![a + 2 * k, 1 + (a + 2 * k) / 2, -((m + 1 - k : ℕ) : K)]
              ![(a + 2 * k) / 2, 1 + (a + 2 * k) + ((m + 1 - k : ℕ) : K)] 1 j =
          if m + 1 - k = 0 then 1 else 0 := fun k hk ↦ by
      have hkn : k ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [← terminatingGeneralized_def]
      refine terminatingGeneralized_veryWellPoised_three_two (m + 1 - k) (a + 2 * k)
        (by rw [show (a + 2 * (k : K)) / 2 = a / 2 + k by ring]
            exact ascPochhammer_eval_shift_ne_zero_of_le hkn ha2)
        (by rw [show 1 + (a + 2 * (k : K)) + ((m + 1 - k : ℕ) : K) =
              1 + a + ((m + 1 : ℕ) : K) + k by rw [Nat.cast_sub hkn]; ring]
            exact ascPochhammer_eval_shift_ne_zero_of_le hkn han)
    rw [sum_congr rfl fun k hk ↦ by rw [hinner k hk],
      sum_eq_single (m + 1)
        (fun k hk hne ↦ by
          have hkn : k ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero])
        (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self (m + 1))) hnot),
      Nat.sub_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    have h2n : (ascPochhammer K (2 * (m + 1))).eval (a + 1) =
        (ascPochhammer K (m + 1)).eval (a + 1) *
          (ascPochhammer K (m + 1)).eval (1 + a + ((m + 1 : ℕ) : K)) := by
      rw [two_mul, TauCeti.ascPochhammer_add_eval]; congr 2; ring
    have hnf : (((m + 1)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    have hneg_mul : (ascPochhammer K (m + 1)).eval (-((m + 1 : ℕ) : K)) =
        (-1 : K) ^ (m + 1) * (((m + 1)! : ℕ) : K) :=
      (div_eq_iff hnf).mp (by
        simpa using ascPochhammer_eval_neg_natCast_div_factorial (K := K) (m + 1) (m + 1))
    have hsq : ((-1 : K) ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have had' : (ascPochhammer K (m + 1)).eval (a - d + 1) ≠ 0 := by convert had using 2; ring
    have hae' : (ascPochhammer K (m + 1)).eval (a - e + 1) ≠ 0 := by convert hae using 2; ring
    rw [h2n, hneg_mul, show 1 + a - d - e = a - d - e + 1 by ring,
      show 1 + a - d = a - d + 1 by ring, show 1 + a - e = a - e + 1 by ring]
    set pa := (ascPochhammer K (m + 1)).eval (a + 1)
    set pade := (ascPochhammer K (m + 1)).eval (a - d - e + 1)
    field_simp [hnf, had', hae', han]; rw [hsq, one_mul]

/-- **Dougall's terminating `₅F₄(1)` summation theorem** for `Hypergeometric.generalized` over a
topological field of characteristic zero. -/
theorem generalized_dougall_five_four {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (n : ℕ) (a d e : K)
    (ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0)
    (had : (ascPochhammer K n).eval (1 + a - d) ≠ 0)
    (hae : (ascPochhammer K n).eval (1 + a - e) ≠ 0)
    (han : (ascPochhammer K n).eval (1 + a + n) ≠ 0) :
    generalized ![a, 1 + a / 2, d, e, -(n : K)] ![a / 2, 1 + a - d, 1 + a - e, 1 + a + n] 1 =
      ((ascPochhammer K n).eval (a + 1) * (ascPochhammer K n).eval (a - d - e + 1)) /
        ((ascPochhammer K n).eval (a - d + 1) * (ascPochhammer K n).eval (a - e + 1)) := by
  rw [← terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 4) rfl]
  exact terminatingGeneralized_dougall_five_four n a d e ha2 had hae han

end VeryWellPoisedAndDougall

/-! ### 2. Whipple's Well-Poised `₇F₆(1)` Transformation -/
section WhippleSevenSix

private lemma whipple_seven_six_inner_sum {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hkn : k ≤ n) (a d e : K)
    (ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0) (had : (ascPochhammer K n).eval (1 + a - d) ≠ 0)
    (hae : (ascPochhammer K n).eval (1 + a - e) ≠ 0)
    (han : (ascPochhammer K n).eval (1 + a + n) ≠ 0) :
    ∑ j ∈ range (n - k + 1),
        generalizedCoeff ![a + 2 * k, 1 + (a + 2 * k) / 2, -((n - k : ℕ) : K)]
          ![(a + 2 * k) / 2, 1 + (a + 2 * k) + ((n - k : ℕ) : K)] 1 j *
        (((ascPochhammer K (k + j)).eval d * (ascPochhammer K (k + j)).eval e) /
          ((ascPochhammer K (k + j)).eval (1 + a - d) *
            (ascPochhammer K (k + j)).eval (1 + a - e))) =
      (((ascPochhammer K k).eval d * (ascPochhammer K k).eval e) /
        ((ascPochhammer K k).eval (1 + a - d) * (ascPochhammer K k).eval (1 + a - e))) *
      (((ascPochhammer K (n - k)).eval (a + 2 * k + 1) *
          (ascPochhammer K (n - k)).eval (a - d - e + 1)) /
        ((ascPochhammer K (n - k)).eval (a + 2 * k - (d + k) + 1) *
          (ascPochhammer K (n - k)).eval (a + 2 * k - (e + k) + 1))) := by
  have hadk := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn had
  have haek := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hae
  have ha2s : (ascPochhammer K (n - k)).eval ((a + 2 * k) / 2) ≠ 0 := by
    convert ascPochhammer_eval_shift_ne_zero_of_le hkn ha2 using 2; ring
  have hads : (ascPochhammer K (n - k)).eval (1 + (a + 2 * k) - (d + k)) ≠ 0 := by
    convert ascPochhammer_eval_shift_ne_zero_of_le hkn had using 2; ring
  have haes : (ascPochhammer K (n - k)).eval (1 + (a + 2 * k) - (e + k)) ≠ 0 := by
    convert ascPochhammer_eval_shift_ne_zero_of_le hkn hae using 2; ring
  have hans : (ascPochhammer K (n - k)).eval (1 + (a + 2 * k) + ((n - k : ℕ) : K)) ≠ 0 := by
    convert ascPochhammer_eval_shift_ne_zero_of_le hkn han using 2; rw [Nat.cast_sub hkn]; ring
  have h54 := terminatingGeneralized_dougall_five_four (n - k) (a + 2 * k) (d + k) (e + k)
    ha2s hads haes hans
  rw [show a + 2 * (k : K) - (d + k) - (e + k) + 1 = a - d - e + 1 by ring] at h54
  rw [← h54, terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have ha2j := TauCeti.ascPochhammer_eval_ne_zero_of_le hjle ha2s
  have hadj := TauCeti.ascPochhammer_eval_ne_zero_of_le hjle hads
  have haej := TauCeti.ascPochhammer_eval_ne_zero_of_le hjle haes
  have hanj := TauCeti.ascPochhammer_eval_ne_zero_of_le hjle hans
  rw [TauCeti.ascPochhammer_add_eval d k j, TauCeti.ascPochhammer_add_eval e k j,
    TauCeti.ascPochhammer_add_eval (1 + a - d) k j, TauCeti.ascPochhammer_add_eval (1 + a - e) k j,
    show 1 + a - d + (k : K) = 1 + (a + 2 * k) - (d + k) by ring,
    show 1 + a - e + (k : K) = 1 + (a + 2 * k) - (e + k) by ring,
    generalizedCoeff_def, generalizedCoeff_def, Fin.prod_univ_five, Fin.prod_univ_four,
    Fin.prod_univ_three, Fin.prod_univ_two, one_pow, mul_one, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hjf, ha2j, hadk, haek, hadj, haej, hanj]

private lemma whipple_seven_six_outer_term {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hkn : k ≤ n) (a b c d e : K)
    (hab : (ascPochhammer K n).eval (1 + a - b) ≠ 0)
    (hac : (ascPochhammer K n).eval (1 + a - c) ≠ 0)
    (had : (ascPochhammer K n).eval (1 + a - d) ≠ 0)
    (hae : (ascPochhammer K n).eval (1 + a - e) ≠ 0)
    (han : (ascPochhammer K n).eval (1 + a + n) ≠ 0)
    (hade : (ascPochhammer K n).eval (a - d - e + 1) ≠ 0) :
    ((-1 : K) ^ k * (ascPochhammer K (2 * k)).eval (a + 1) *
      (ascPochhammer K k).eval (1 + a - b - c) * (ascPochhammer K k).eval (-(n : K))) /
      ((k ! : K) * (ascPochhammer K k).eval (1 + a - b) *
        (ascPochhammer K k).eval (1 + a - c) * (ascPochhammer K k).eval (1 + a + n)) *
    ((((ascPochhammer K k).eval d * (ascPochhammer K k).eval e) /
      ((ascPochhammer K k).eval (1 + a - d) * (ascPochhammer K k).eval (1 + a - e))) *
    (((ascPochhammer K (n - k)).eval (a + 2 * k + 1) *
        (ascPochhammer K (n - k)).eval (a - d - e + 1)) /
      ((ascPochhammer K (n - k)).eval (a + 2 * k - (d + k) + 1) *
        (ascPochhammer K (n - k)).eval (a + 2 * k - (e + k) + 1)))) =
    ((ascPochhammer K n).eval (a + 1) * (ascPochhammer K n).eval (a - d - e + 1)) /
      ((ascPochhammer K n).eval (a - d + 1) * (ascPochhammer K n).eval (a - e + 1)) *
      generalizedCoeff ![1 + a - b - c, d, e, -(n : K)]
        ![d + e - a - n, 1 + a - b, 1 + a - c] 1 k := by
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have habk := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hab
  have hack := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hac
  have hadk := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn had
  have haek := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hae
  have hank := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn han
  have ha_comb : (ascPochhammer K (2 * k)).eval (a + 1) *
      (ascPochhammer K (n - k)).eval (a + 2 * k + 1) =
      (ascPochhammer K n).eval (a + 1) * (ascPochhammer K k).eval (1 + a + n) := by
    have h1 := TauCeti.ascPochhammer_add_eval (a + 1) (2 * k) (n - k)
    have h2 := TauCeti.ascPochhammer_add_eval (a + 1) n k
    rw [show 2 * k + (n - k) = n + k by omega,
      show a + 1 + ((2 * k : ℕ) : K) = a + 2 * k + 1 by push_cast; ring] at h1
    rw [show a + 1 + (n : K) = 1 + a + n by ring] at h2; rw [← h1, h2]
  have hd_comb : (ascPochhammer K k).eval (1 + a - d) *
      (ascPochhammer K (n - k)).eval (a + 2 * k - (d + k) + 1) =
      (ascPochhammer K n).eval (a - d + 1) := by
    rw [show a + 2 * (k : K) - (d + k) + 1 = (1 + a - d) + k by ring,
      ← TauCeti.ascPochhammer_add_eval, Nat.add_sub_of_le hkn, show 1 + a - d = a - d + 1 by ring]
  have he_comb : (ascPochhammer K k).eval (1 + a - e) *
      (ascPochhammer K (n - k)).eval (a + 2 * k - (e + k) + 1) =
      (ascPochhammer K n).eval (a - e + 1) := by
    rw [show a + 2 * (k : K) - (e + k) + 1 = (1 + a - e) + k by ring,
      ← TauCeti.ascPochhammer_add_eval, Nat.add_sub_of_le hkn, show 1 + a - e = a - e + 1 by ring]
  have hrefl : (ascPochhammer K k).eval (d + e - a - n) *
      (ascPochhammer K (n - k)).eval (a - d - e + 1) =
      (-1 : K) ^ k * (ascPochhammer K n).eval (a - d - e + 1) := by
    have h := TauCeti.ascPochhammer_eval_neg_sub_add_one (a - d - e + 1 + ((n - k : ℕ) : K)) k
    rw [show -(a - d - e + 1 + ((n - k : ℕ) : K)) - (k : K) + 1 = d + e - a - n by
      rw [Nat.cast_sub hkn]; ring] at h
    rw [h, mul_comm _ ((ascPochhammer K (n - k)).eval (a - d - e + 1)), ← mul_assoc,
      mul_comm _ ((-1 : K) ^ k), mul_assoc, ← TauCeti.ascPochhammer_add_eval _ (n - k) k,
      Nat.sub_add_cancel hkn]
  have hde_k := left_ne_zero_of_mul (hrefl.symm ▸ mul_ne_zero (pow_ne_zero k (by norm_num)) hade)
  have hde_solve : (-1 : K) ^ k * (ascPochhammer K (n - k)).eval (a - d - e + 1) =
      (ascPochhammer K n).eval (a - d - e + 1) / (ascPochhammer K k).eval (d + e - a - n) := by
    rw [eq_div_iff hde_k]
    have hsq : ((-1 : K) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc (-1 : K) ^ k * (ascPochhammer K (n - k)).eval (a - d - e + 1) *
          (ascPochhammer K k).eval (d + e - a - n)
        = ((-1 : K) ^ k) ^ 2 * (ascPochhammer K n).eval (a - d - e + 1) := by
          rw [mul_comm _ ((ascPochhammer K k).eval _), ← mul_assoc, mul_comm _ ((-1 : K) ^ k),
            mul_assoc, hrefl]; ring
      _ = _ := by rw [hsq, one_mul]
  have had_n : (ascPochhammer K n).eval (a - d + 1) ≠ 0 := by convert had using 2; ring
  have hae_n : (ascPochhammer K n).eval (a - e + 1) ≠ 0 := by convert hae using 2; ring
  have had_t := right_ne_zero_of_mul (hd_comb.symm ▸ had_n)
  have hae_t := right_ne_zero_of_mul (he_comb.symm ▸ hae_n)
  rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three, one_pow, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  set p2k := (ascPochhammer K (2 * k)).eval (a + 1)
  set pa_t := (ascPochhammer K (n - k)).eval (a + 2 * k + 1)
  set pade_t := (ascPochhammer K (n - k)).eval (a - d - e + 1)
  set pbc := (ascPochhammer K k).eval (1 + a - b - c)
  set pd := (ascPochhammer K k).eval d; set pe := (ascPochhammer K k).eval e
  set pn := (ascPochhammer K k).eval (-(n : K))
  set Db := (ascPochhammer K k).eval (1 + a - b); set Dc := (ascPochhammer K k).eval (1 + a - c)
  set Dn := (ascPochhammer K k).eval (1 + a + n)
  set Dd := (ascPochhammer K k).eval (1 + a - d); set De := (ascPochhammer K k).eval (1 + a - e)
  set Dd_t := (ascPochhammer K (n - k)).eval (a + 2 * k - (d + k) + 1)
  set De_t := (ascPochhammer K (n - k)).eval (a + 2 * k - (e + k) + 1)
  calc ((-1 : K) ^ k * p2k * pbc * pn) / ((k ! : K) * Db * Dc * Dn) *
        ((pd * pe) / (Dd * De) * ((pa_t * pade_t) / (Dd_t * De_t)))
      = ((p2k * pa_t) * ((-1 : K) ^ k * pade_t) * (pbc * pd * pe * pn)) /
        ((Dd * Dd_t) * (De * De_t) * ((k ! : K) * Db * Dc * Dn)) := by
        field_simp [hkf, habk, hack, hank, hadk, haek, had_t, hae_t]
    _ = _ := by
        rw [ha_comb, hd_comb, he_comb, hde_solve]
        field_simp [hkf, habk, hack, hank, had_n, hae_n, hde_k]

/-- **Whipple's well-poised `₇F₆(1)` transformation** for `Hypergeometric.terminatingGeneralized`:
over any field `K` of characteristic zero, assuming the lower-parameter Pochhammer symbols
`(a / 2)_n`, `(1 + a - b)_n`, `(1 + a - c)_n`, `(1 + a - d)_n`, `(1 + a - e)_n`, `(1 + a + n)_n`,
and `(a - d - e + 1)_n` are nonzero,
`₇F₆(a, 1 + a / 2, b, c, d, e, -n; a / 2, 1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a + n; 1)`
equals `((a + 1)_n * (a - d - e + 1)_n) / ((a - d + 1)_n * (a - e + 1)_n)` times
`₄F₃(1 + a - b - c, d, e, -n; d + e - a - n, 1 + a - b, 1 + a - c; 1)`. -/
theorem terminatingGeneralized_whipple_seven_six {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a b c d e : K)
    (ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0)
    (hab : (ascPochhammer K n).eval (1 + a - b) ≠ 0)
    (hac : (ascPochhammer K n).eval (1 + a - c) ≠ 0)
    (had : (ascPochhammer K n).eval (1 + a - d) ≠ 0)
    (hae : (ascPochhammer K n).eval (1 + a - e) ≠ 0)
    (han : (ascPochhammer K n).eval (1 + a + n) ≠ 0)
    (hade : (ascPochhammer K n).eval (a - d - e + 1) ≠ 0) :
    terminatingGeneralized n ![a, 1 + a / 2, b, c, d, e, -(n : K)]
        ![a / 2, 1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a + n] 1 =
      ((ascPochhammer K n).eval (a + 1) * (ascPochhammer K n).eval (a - d - e + 1)) /
        ((ascPochhammer K n).eval (a - d + 1) * (ascPochhammer K n).eval (a - e + 1)) *
      terminatingGeneralized n ![1 + a - b - c, d, e, -(n : K)]
        ![d + e - a - n, 1 + a - b, 1 + a - c] 1 := by
  cases n with
  | zero => simp
  | succ m =>
    let w : ℕ → K := fun r ↦
      ((ascPochhammer K r).eval d * (ascPochhammer K r).eval e) /
        ((ascPochhammer K r).eval (1 + a - d) * (ascPochhammer K r).eval (1 + a - e))
    have hcoeff7 : ∀ r ∈ range (m + 1 + 1),
        generalizedCoeff ![a, 1 + a / 2, b, c, d, e, -((m + 1 : ℕ) : K)]
            ![a / 2, 1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a + ((m + 1 : ℕ) : K)] 1 r =
          generalizedCoeff ![a, 1 + a / 2, b, c, -((m + 1 : ℕ) : K)]
            ![a / 2, 1 + a - b, 1 + a - c, 1 + a + ((m + 1 : ℕ) : K)] 1 r * w r := fun r hr ↦ by
      have hrn : r ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hrf : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have ha2r := TauCeti.ascPochhammer_eval_ne_zero_of_le hrn ha2
      have habr := TauCeti.ascPochhammer_eval_ne_zero_of_le hrn hab
      have hacr := TauCeti.ascPochhammer_eval_ne_zero_of_le hrn hac
      have hadr := TauCeti.ascPochhammer_eval_ne_zero_of_le hrn had
      have haer := TauCeti.ascPochhammer_eval_ne_zero_of_le hrn hae
      have hanr := TauCeti.ascPochhammer_eval_ne_zero_of_le hrn han
      rw [generalizedCoeff_def, generalizedCoeff_def, one_pow, mul_one, mul_one]
      simp only [w, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, mul_one]
      field_simp [hrf, ha2r, habr, hacr, hadr, haer, hanr]
    rw [terminatingGeneralized_def, sum_congr rfl hcoeff7,
      wellPoised_double_sum_reduction (Nat.succ_pos m) a b c w ha2 hab hac han,
      terminatingGeneralized_def, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [whipple_seven_six_inner_sum hkn a d e ha2 had hae han]
    exact whipple_seven_six_outer_term hkn a b c d e hab hac had hae han hade

/-- **Whipple's well-poised `₇F₆(1)` transformation** for `Hypergeometric.generalized` over a
topological field of characteristic zero. -/
theorem generalized_whipple_seven_six {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (n : ℕ) (a b c d e : K)
    (ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0)
    (hab : (ascPochhammer K n).eval (1 + a - b) ≠ 0)
    (hac : (ascPochhammer K n).eval (1 + a - c) ≠ 0)
    (had : (ascPochhammer K n).eval (1 + a - d) ≠ 0)
    (hae : (ascPochhammer K n).eval (1 + a - e) ≠ 0)
    (han : (ascPochhammer K n).eval (1 + a + n) ≠ 0)
    (hade : (ascPochhammer K n).eval (a - d - e + 1) ≠ 0) :
    generalized ![a, 1 + a / 2, b, c, d, e, -(n : K)]
        ![a / 2, 1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a + n] 1 =
      ((ascPochhammer K n).eval (a + 1) * (ascPochhammer K n).eval (a - d - e + 1)) /
        ((ascPochhammer K n).eval (a - d + 1) * (ascPochhammer K n).eval (a - e + 1)) *
      generalized ![1 + a - b - c, d, e, -(n : K)] ![d + e - a - n, 1 + a - b, 1 + a - c] 1 := by
  rw [← terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 6) rfl,
    ← terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 3) rfl]
  exact terminatingGeneralized_whipple_seven_six n a b c d e ha2 hab hac had hae han hade

/-- Concrete `ℚ` witness for `Hypergeometric.terminatingGeneralized_whipple_seven_six` at
`(n, a, b, c, d, e) = (2, 4, 1, 2, 1, 2)`, where both sides evaluate to `229 / 240`. -/
theorem terminatingGeneralized_whipple_seven_six_witness_rat :
    terminatingGeneralized 2 ![(4 : ℚ), 1 + 4 / 2, 1, 2, 1, 2, -(2 : ℚ)]
        ![(4 : ℚ) / 2, 1 + 4 - 1, 1 + 4 - 2, 1 + 4 - 1, 1 + 4 - 2, 1 + 4 + 2] 1 =
      229 / 240 ∧
    ((ascPochhammer ℚ 2).eval (4 + 1) * (ascPochhammer ℚ 2).eval (4 - 1 - 2 + 1)) /
        ((ascPochhammer ℚ 2).eval (4 - 1 + 1) * (ascPochhammer ℚ 2).eval (4 - 2 + 1)) *
      terminatingGeneralized 2 ![1 + (4 : ℚ) - 1 - 2, 1, 2, -(2 : ℚ)]
        ![(1 : ℚ) + 2 - 4 - 2, 1 + 4 - 1, 1 + 4 - 2] 1 =
      229 / 240 := by
  have hwhip := terminatingGeneralized_whipple_seven_six (K := ℚ) 2 4 1 2 1 2
    (by simp [ascPochhammer_succ_eval]; norm_num) (by simp [ascPochhammer_succ_eval]; norm_num)
    (by simp [ascPochhammer_succ_eval]; norm_num) (by simp [ascPochhammer_succ_eval]; norm_num)
    (by simp [ascPochhammer_succ_eval]; norm_num) (by simp [ascPochhammer_succ_eval]; norm_num)
    (by simp [ascPochhammer_succ_eval]; norm_num)
  have hrhs :
      ((ascPochhammer ℚ 2).eval (4 + 1) * (ascPochhammer ℚ 2).eval (4 - 1 - 2 + 1)) /
          ((ascPochhammer ℚ 2).eval (4 - 1 + 1) * (ascPochhammer ℚ 2).eval (4 - 2 + 1)) *
        terminatingGeneralized 2 ![1 + (4 : ℚ) - 1 - 2, 1, 2, -(2 : ℚ)]
          ![(1 : ℚ) + 2 - 4 - 2, 1 + 4 - 1, 1 + 4 - 2] 1 = 229 / 240 := by
    simp [terminatingGeneralized_def, generalizedCoeff_def, Finset.sum_range_succ,
      Fin.prod_univ_four, Fin.prod_univ_three, ascPochhammer_succ_eval]; norm_num
  exact ⟨by rw [← hrhs]; simpa using hwhip, hrhs⟩

end WhippleSevenSix

end Hypergeometric
