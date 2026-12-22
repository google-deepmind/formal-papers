module

public import PaperLib.NumberTheory.Diophantine.QuarticPadePolynomials
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Quantitative Archimedean Bounds for Diagonal Quartic Padé Approximations

This module derives explicit archimedean upper bounds on the diagonal `(r, r)` Padé denominator
`NumberTheory.QuarticPade.padeDenQ` and approximation remainder
`aeval z (padeNumQ r) - fourthRootSeries z * aeval z (padeDenQ r)` for `(1 - z) ^ (1 / 4)` on
`‖z‖ ≤ 1 / 2`, using exact polynomial interpolation of the remainder Taylor coefficients.

## Main declarations

- `NumberTheory.QuarticPade.norm_aeval_padeDenQ_le`: explicit archimedean bound
  `‖aeval z (padeDenQ r)‖ ≤ 4 ^ r * (1 + ‖z‖) ^ r` for every `r : ℕ` and `z : ℂ`.
- `NumberTheory.QuarticPade.norm_pade_remainder_le`: explicit archimedean remainder bound
  `‖aeval z (padeNumQ r) - fourthRootSeries z * aeval z (padeDenQ r)‖ ≤
    ((2 * r + 1) / (4 * (1 - ‖z‖))) * (‖z‖ ^ 2 / (4 * (1 - ‖z‖))) ^ r * ‖z‖`
  for every `r : ℕ` and `‖z‖ ≤ 1 / 2`.
-/

public section

open Finset
open scoped Polynomial

namespace NumberTheory.QuarticPade

/-! ### Exact remainder coefficient formula and quantitative bounds -/

/-- Upper bound `‖aeval z (padeDenQ r)‖ ≤ 4 ^ r * (1 + ‖z‖) ^ r` for every `r : ℕ` and `z : ℂ`. -/
theorem norm_aeval_padeDenQ_le (r : ℕ) (z : ℂ) :
    ‖Polynomial.aeval z (padeDenQ r)‖ ≤ (4 : ℝ) ^ r * (1 + ‖z‖) ^ r := by
  rw [aeval_eq_sum_range_of_natDegree_le (natDegree_padeDenQ_le r)]
  have hterm : ∀ k ∈ range (r + 1),
      ‖((padeDenQ r).coeff k : ℂ) * z ^ k‖ ≤ (4 : ℝ) ^ r * (r.choose k : ℝ) * ‖z‖ ^ k := by
    intro k hk
    have hkr : k ≤ r := by rw [mem_range] at hk; omega
    rw [norm_mul, norm_pow, Complex.norm_ratCast, coeff_padeDenQ]
    simp only [hkr, ↓reduceIte]
    have hc1 : ((2 * r - k).choose r : ℚ) ≤ (4 : ℚ) ^ r := by
      have h3 : (2 * r - k).choose r ≤ 4 ^ r := by
        calc (2 * r - k).choose r ≤ (2 * r).choose r := Nat.choose_le_choose r (by omega)
          _ ≤ 2 ^ (2 * r) := Nat.choose_le_two_pow (2 * r) r
          _ = 4 ^ r := by rw [pow_mul]; norm_num
      exact_mod_cast h3
    have hc2 : Ring.choose ((r : ℚ) - 1 / 4) k ≤ (r.choose k : ℚ) := by
      rw [ringChoose_eq_prod, ← Ring.choose_natCast (R := ℚ), ringChoose_eq_prod]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_))
        (inv_nonneg.mpr (by positivity))
      · have : (j : ℚ) + 1 ≤ (r : ℚ) := by
          exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le (mem_range.mp hj) hkr)
        linarith
      · linarith
    have hc2_pos : 0 ≤ Ring.choose ((r : ℚ) - 1 / 4) k := (ringChoose_sub_quarter_pos r k hkr).le
    have habsQ : |(-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) - 1 / 4) k| ≤
        (4 : ℚ) ^ r * (r.choose k : ℚ) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hc2_pos]
      exact mul_le_mul hc1 hc2 hc2_pos (by positivity)
    have habsR : |(((-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) *
        Ring.choose ((r : ℚ) - 1 / 4) k : ℚ) : ℝ)| ≤ (4 : ℝ) ^ r * (r.choose k : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr habsQ
      rw [Rat.cast_abs] at h
      exact h.trans_eq (by push_cast; rfl)
    exact mul_le_mul_of_nonneg_right habsR (by positivity)
  calc ‖∑ k ∈ range (r + 1), ((padeDenQ r).coeff k : ℂ) * z ^ k‖
      ≤ ∑ k ∈ range (r + 1), ‖((padeDenQ r).coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (r + 1), (4 : ℝ) ^ r * (r.choose k : ℝ) * ‖z‖ ^ k := sum_le_sum hterm
    _ = (4 : ℝ) ^ r * ∑ k ∈ range (r + 1), ‖z‖ ^ k * 1 ^ (r - k) * (r.choose k : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
    _ = (4 : ℝ) ^ r * (1 + ‖z‖) ^ r := by rw [add_comm 1 ‖z‖, add_pow]

private noncomputable def remCoeff (r n : ℕ) : ℚ :=
  (padeNumQ r).coeff n -
    ∑ k ∈ range (r + 1),
      if k ≤ n then (-1 : ℚ) ^ (n - k) * Ring.choose (1 / 4 : ℚ) (n - k) * (padeDenQ r).coeff k
      else 0

private lemma remCoeff_eq_zero_of_lt (r : ℕ) {n : ℕ} (hn : n < 2 * r + 1) :
    remCoeff r n = 0 := by
  set T : Polynomial ℚ :=
    ∑ m ∈ range (2 * r + 1),
      Polynomial.C ((-1 : ℚ) ^ m * Ring.choose (1 / 4 : ℚ) m) * Polynomial.X ^ m
  have hT_coeff (j : ℕ) (hj : j ≤ 2 * r) :
      T.coeff j = (-1 : ℚ) ^ j * Ring.choose (1 / 4 : ℚ) j := by
    dsimp only [T]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hmem : j ∈ range (2 * r + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (fun h ↦ (h hmem).elim)]
    simp
  have hzero := (Polynomial.X_pow_dvd_iff.mp (pade_order r)) n hn
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul] at hzero
  have hsum : (∑ ij ∈ antidiagonal n, T.coeff ij.1 * (padeDenQ r).coeff ij.2) =
      ∑ k ∈ range (r + 1),
        if k ≤ n then
          (-1 : ℚ) ^ (n - k) * Ring.choose (1 / 4 : ℚ) (n - k) * (padeDenQ r).coeff k
        else 0 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    have href : (∑ j ∈ range (n + 1), T.coeff j * (padeDenQ r).coeff (n - j)) =
        ∑ k ∈ range (n + 1), T.coeff (n - k) * (padeDenQ r).coeff k := by
      rw [← Finset.sum_range_reflect (fun j ↦ T.coeff j * (padeDenQ r).coeff (n - j))]
      exact sum_congr rfl fun k hk ↦ by
        have hkn : k ≤ n := by rw [mem_range] at hk; omega
        simp [Nat.sub_sub_self hkn]
    rw [href, ← Finset.sum_filter]
    symm
    refine Finset.sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [mem_filter, mem_range] at hk; exact mem_range.mpr (by omega)
    · rw [mem_sdiff, mem_range, mem_filter, mem_range] at hk
      rw [coeff_padeDenQ]; simp [show ¬ k ≤ r by omega]
    · rw [mem_filter, mem_range] at hk
      rw [hT_coeff (n - k) (by omega)]
  dsimp [remCoeff]
  rw [← hsum]
  exact hzero

private lemma remCoeff_closed_form_general (r m : ℕ) (x : ℚ) :
    -(-1 : ℚ) ^ (2 * r + 1 + m) *
        (∑ k ∈ range (r + 1),
          ((2 * r - k).choose r : ℚ) * Ring.choose x (2 * r + 1 + m - k) *
            Ring.choose ((r : ℚ) - x) k) =
      (((r + m).factorial : ℚ) /
          ((m.factorial : ℚ) * ((2 * r + 1 + m).factorial : ℚ) * (r.factorial : ℚ))) *
        (∏ i ∈ range (r + 1), (x + (i : ℚ))) *
        (∏ j ∈ range (r + m), (((j + 1 : ℕ) : ℚ) - x)) := by
  set n : ℕ := 2 * r + 1 + m
  let L : Polynomial ℚ :=
    Polynomial.C (-(-1 : ℚ) ^ n) *
      ∑ k ∈ range (r + 1),
        Polynomial.C (((2 * r - k).choose r : ℚ)) *
          (Ring.choose Polynomial.X (n - k) *
            (Ring.choose Polynomial.X k).comp
              (Polynomial.C (-1) * Polynomial.X + Polynomial.C (r : ℚ)))
  let R : Polynomial ℚ :=
    Polynomial.C (((r + m).factorial : ℚ) /
        ((m.factorial : ℚ) * (n.factorial : ℚ) * (r.factorial : ℚ))) *
      (∏ i ∈ range (r + 1), (Polynomial.X + Polynomial.C (i : ℚ))) *
      (∏ j ∈ range (r + m), (Polynomial.C ((j + 1 : ℕ) : ℚ) - Polynomial.X))
  have heval_choose (y : ℚ) (k : ℕ) :
      (Ring.choose (Polynomial.X : Polynomial ℚ) k).eval y = Ring.choose y k := by
    simpa using Ring.map_choose (Polynomial.evalRingHom y) Polynomial.X k
  have hnatDegree_choose (k : ℕ) :
      (Ring.choose (Polynomial.X : Polynomial ℚ) k).natDegree = k := by
    have hsmeval : (descPochhammer ℤ k).smeval (Polynomial.X : Polynomial ℚ) =
        descPochhammer ℚ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul, ih,
          Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
          nsmul_eq_mul, mul_one]
    have hfac := Ring.descPochhammer_eq_factorial_smul_choose (Polynomial.X : Polynomial ℚ) k
    rw [hsmeval, nsmul_eq_mul, ← Polynomial.C_eq_natCast] at hfac
    have hdeg := congrArg Polynomial.natDegree hfac
    rwa [descPochhammer_natDegree,
      Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr k.factorial_ne_zero), eq_comm] at hdeg
  have hL_eval (y : ℚ) : L.eval y =
      -(-1 : ℚ) ^ n * ∑ k ∈ range (r + 1),
        ((2 * r - k).choose r : ℚ) * Ring.choose y (n - k) * Ring.choose ((r : ℚ) - y) k := by
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, heval_choose]
    congr 1; exact sum_congr rfl fun k _ ↦ by rw [show -1 * y + (r : ℚ) =
      (r : ℚ) - y by ring, mul_assoc]
  have hR_eval (y : ℚ) : R.eval y =
      (((r + m).factorial : ℚ) /
          ((m.factorial : ℚ) * (n.factorial : ℚ) * (r.factorial : ℚ))) *
        (∏ i ∈ range (r + 1), (y + (i : ℚ))) *
        (∏ j ∈ range (r + m), (((j + 1 : ℕ) : ℚ) - y)) := by
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X]
  have hL_deg : L.natDegree ≤ n := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkr : k ≤ r := by rw [mem_range] at hk; omega
    dsimp only [Function.comp_apply]
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
    have hd1 := hnatDegree_choose (n - k)
    have hd2 :=
      (natDegree_comp_linear_le (Ring.choose (Polynomial.X : Polynomial ℚ) k) (-1) (r : ℚ)).trans
        (hnatDegree_choose k).le
    omega
  have hR_deg : R.natDegree ≤ n := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hd1 : (Polynomial.C (((r + m).factorial : ℚ) /
          ((m.factorial : ℚ) * (n.factorial : ℚ) * (r.factorial : ℚ))) *
        ∏ i ∈ range (r + 1), (Polynomial.X + Polynomial.C (i : ℚ))).natDegree ≤ r + 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans
        ((sum_le_card_nsmul _ _ 1 fun i _ ↦ (Polynomial.natDegree_add_le _ _).trans (by simp)).trans
          (by simp)))
    have hd2 : (∏ j ∈ range (r + m), (Polynomial.C ((j + 1 : ℕ) : ℚ) - Polynomial.X)).natDegree ≤
        r + m :=
      (Polynomial.natDegree_prod_le _ _).trans
        ((sum_le_card_nsmul _ _ 1 fun j _ ↦ (Polynomial.natDegree_sub_le _ _).trans (by simp)).trans
          (by simp))
    omega
  have hdeg : (L - R).natDegree ≤ n :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hL_deg hR_deg)
  let Z : Finset ℚ := (Finset.Icc (-(r : ℤ)) ((r + m + 1 : ℕ) : ℤ)).image Int.cast
  have hZ_card : Z.card = n + 1 := by
    rw [card_image_of_injective _ Int.cast_injective, Int.card_Icc]; omega
  have hzero : ∀ y ∈ Z, (L - R).eval y = 0 := by
    intro y hy
    rcases mem_image.mp hy with ⟨z, hz, rfl⟩
    rcases mem_Icc.mp hz with ⟨hz_lo, hz_hi⟩
    rw [Polynomial.eval_sub, sub_eq_zero, hL_eval, hR_eval]
    by_cases hz_top : z = ((r + m + 1 : ℕ) : ℤ)
    · subst hz_top; rw [Int.cast_natCast]
      have hsum_single : (∑ k ∈ range (r + 1),
          ((2 * r - k).choose r : ℚ) * Ring.choose ((r + m + 1 : ℕ) : ℚ) (n - k) *
            Ring.choose ((r : ℚ) - ((r + m + 1 : ℕ) : ℚ)) k) =
          Ring.choose (-((m + 1 : ℕ) : ℚ)) r := by
        rw [sum_eq_single r]
        · rw [show n - r = r + m + 1 by omega, show 2 * r - r = r by omega,
            show (r : ℚ) - ((r + m + 1 : ℕ) : ℚ) = -((m + 1 : ℕ) : ℚ) by push_cast; ring,
            Nat.choose_self, Ring.choose_natCast, Nat.choose_self]; simp
        · intro k hk hkr
          have hlt : k < r := by rw [mem_range] at hk; omega
          have hgt : r + m + 1 < n - k := by dsimp [n]; omega
          rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt]; simp
        · intro hr; exact absurd (self_mem_range_succ r) hr
      rw [hsum_single, ringChoose_eq_prod]
      have hprod_lhs : (∏ j ∈ range r, (-((m + 1 : ℕ) : ℚ) - (j : ℚ))) =
          (-1 : ℚ) ^ r * (((r + m).factorial : ℚ) / (m.factorial : ℚ)) := by
        have hneg : (∏ j ∈ range r, (-((m + 1 : ℕ) : ℚ) - (j : ℚ))) =
            (-1 : ℚ) ^ r * ∏ j ∈ range r, (((m + 1 + j : ℕ) : ℚ)) := by
          have hterm : ∀ j ∈ range r,
              (-((m + 1 : ℕ) : ℚ) - (j : ℚ)) = (-1 : ℚ) * (((m + 1 + j : ℕ) : ℚ)) := fun j _ ↦ by
            push_cast; ring
          rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range]
        rw [hneg]; congr 1
        have hfac : ∀ t : ℕ, ((m + t).factorial : ℚ) =
            (m.factorial : ℚ) * ∏ j ∈ range t, (((m + 1 + j : ℕ) : ℚ)) := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [show m + (t + 1) = (m + t) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, iht,
              prod_range_succ, show ((m + 1 + t : ℕ) : ℚ) =
                ((m + t + 1 : ℕ) : ℚ) by push_cast; ring]
            ring
        rw [eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero), mul_comm, ← hfac r, add_comm]
      have hprod_rhs1 : (∏ i ∈ range (r + 1), (((r + m + 1 : ℕ) : ℚ) + (i : ℚ))) =
          (n.factorial : ℚ) / ((r + m).factorial : ℚ) := by
        have hfac : ∀ t : ℕ, (((r + m) + t).factorial : ℚ) =
            ((r + m).factorial : ℚ) * ∏ i ∈ range t, (((r + m + 1 : ℕ) : ℚ) + (i : ℚ)) := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [show r + m + (t + 1) = (r + m + t) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
              iht, prod_range_succ]; push_cast; ring
        rw [eq_div_iff (Nat.cast_ne_zero.mpr (r + m).factorial_ne_zero), mul_comm, ← hfac (r + 1),
          show r + m + (r + 1) = n by omega]
      have hprod_rhs2 : (∏ j ∈ range (r + m), (((j + 1 : ℕ) : ℚ) - ((r + m + 1 : ℕ) : ℚ))) =
          (-1 : ℚ) ^ (r + m) * ((r + m).factorial : ℚ) := by
        have hneg : (∏ j ∈ range (r + m), (((j + 1 : ℕ) : ℚ) - ((r + m + 1 : ℕ) : ℚ))) =
            (-1 : ℚ) ^ (r + m) * ∏ j ∈ range (r + m), (((r + m - j : ℕ) : ℚ)) := by
          have hterm : ∀ j ∈ range (r + m),
              (((j + 1 : ℕ) : ℚ) - ((r + m + 1 : ℕ) : ℚ)) =
                (-1 : ℚ) * (((r + m - j : ℕ) : ℚ)) := by
            intro j hj
            have hle : j ≤ r + m := by rw [mem_range] at hj; omega
            rw [Nat.cast_sub hle]; push_cast; ring
          rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range]
        rw [hneg]; congr 1
        have hrev : ∀ s : ℕ, (∏ j ∈ range s, (((s - j : ℕ) : ℚ))) = (s.factorial : ℚ) := by
          intro s; induction s with
          | zero => simp
          | succ s ihs =>
            have hcongr : (∏ k ∈ range s, (((s + 1 - (k + 1) : ℕ) : ℚ))) =
                ∏ k ∈ range s, (((s - k : ℕ) : ℚ)) := prod_congr rfl fun k _ ↦ by simp
            rw [prod_range_succ', Nat.factorial_succ, Nat.cast_mul, Nat.sub_zero, hcongr, ihs,
              mul_comm]
        exact hrev (r + m)
      have hsgn : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ m) := by
        dsimp [n]; rw [pow_add, pow_add, pow_mul]; norm_num
      rw [hprod_lhs, hprod_rhs1, hprod_rhs2, hsgn, neg_neg, pow_add]
      have hne_m : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hne_r : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hne_rm : ((r + m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r + m).factorial_ne_zero
      have hne_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hne_m, hne_r, hne_rm, hne_n]
    · by_cases hz0 : 0 ≤ z
      · lift z to ℕ using hz0
        have hz_le : z ≤ r + m := by omega
        rw [Int.cast_natCast]
        have hL0 : ∑ k ∈ range (r + 1),
            ((2 * r - k).choose r : ℚ) * Ring.choose (z : ℚ) (n - k) *
              Ring.choose ((r : ℚ) - (z : ℚ)) k = 0 :=
          sum_eq_zero fun k hk ↦ by
            have hkr : k ≤ r := by rw [mem_range] at hk; omega
            have hgt : z < n - k := by dsimp [n]; omega
            rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt]; simp
        rw [hL0, mul_zero]
        rcases eq_or_ne z 0 with rfl | hz_pos
        · rw [Finset.prod_eq_zero (mem_range.mpr (by omega : 0 < r + 1)) (by simp),
            mul_zero, zero_mul]
        · have h0 : (((z - 1 + 1 : ℕ) : ℚ) - (z : ℚ)) = 0 := by
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz_pos), sub_self]
          rw [Finset.prod_eq_zero (mem_range.mpr (by omega : z - 1 < r + m)) h0, mul_zero]
      · push Not at hz0
        set s : ℕ := (-z).toNat
        have hs_eq : z = -(s : ℤ) := by omega
        have hs_le : s ≤ r := by omega
        rw [hs_eq, Int.cast_neg, Int.cast_natCast]
        have hR0 : ∏ i ∈ range (r + 1), (-(s : ℚ) + (i : ℚ)) = 0 :=
          Finset.prod_eq_zero (mem_range.mpr (by omega : s < r + 1)) (by ring)
        rw [hR0, mul_zero, zero_mul, sum_diagPade_neg_int_eq_zero r m s hs_le, mul_zero]
  have hLR : L - R = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (L - R) Z hzero (by omega)
  have hev := congrArg (fun p : Polynomial ℚ ↦ p.eval x) (sub_eq_zero.mp hLR)
  rwa [hL_eval, hR_eval] at hev

private lemma remCoeff_closed_form (r m : ℕ) :
    remCoeff r (2 * r + 1 + m) =
      (((r + m).factorial : ℚ) /
          ((m.factorial : ℚ) * ((2 * r + 1 + m).factorial : ℚ) * (r.factorial : ℚ))) *
        (∏ i ∈ range (r + 1), ((i : ℚ) + 1 / 4)) *
        (∏ j ∈ range (r + m), ((j : ℚ) + 3 / 4)) := by
  have hgen := remCoeff_closed_form_general r m (1 / 4 : ℚ)
  set n : ℕ := 2 * r + 1 + m
  have h1 : remCoeff r n = -(-1 : ℚ) ^ n *
      ∑ k ∈ range (r + 1),
        ((2 * r - k).choose r : ℚ) * Ring.choose (1 / 4 : ℚ) (n - k) *
          Ring.choose ((r : ℚ) - 1 / 4) k := by
    dsimp [remCoeff]
    rw [coeff_padeNumQ]; simp only [show ¬ n ≤ r by omega, ↓reduceIte, zero_sub]
    rw [neg_mul]; congr 1; rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := by rw [mem_range] at hk; omega
    have hkn : k ≤ n := by omega
    simp only [hkn, ↓reduceIte, coeff_padeDenQ, hkr]
    have hpow : (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k = (-1 : ℚ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    calc (-1 : ℚ) ^ (n - k) * Ring.choose (1 / 4 : ℚ) (n - k) *
          ((-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) - 1 / 4) k)
        = ((-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k) *
          (((2 * r - k).choose r : ℚ) * Ring.choose (1 / 4 : ℚ) (n - k) *
            Ring.choose ((r : ℚ) - 1 / 4) k) := by ring
      _ = _ := by rw [hpow]
  rw [h1, hgen]
  congr 1
  · congr 1; exact prod_congr rfl fun i _ ↦ by ring
  · exact prod_congr rfl fun j _ ↦ by push_cast; ring

private lemma remCoeff_nonneg (r m : ℕ) : 0 ≤ remCoeff r (2 * r + 1 + m) := by
  rw [remCoeff_closed_form]
  exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ by positivity))
    (prod_nonneg fun j _ ↦ by positivity)

private lemma remCoeff_zero_le (r : ℕ) :
    remCoeff r (2 * r + 1) ≤ 1 / (4 * (4 : ℚ) ^ r) := by
  have hcf := remCoeff_closed_form r 0
  simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at hcf
  set P₁ : ℚ := ∏ i ∈ range (r + 1), ((i : ℚ) + 1 / 4)
  set P₂ : ℚ := ∏ j ∈ range r, ((j : ℚ) + 3 / 4)
  have hprod_bound : P₁ * P₂ ≤ (1 / 4 : ℚ) * (r.factorial : ℚ) ^ 2 := by
    dsimp only [P₁, P₂]
    rw [prod_range_succ', mul_right_comm, ← prod_mul_distrib]
    simp only [Nat.cast_zero, zero_add]
    rw [mul_comm _ (1 / 4 : ℚ)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hfac_sq : (r.factorial : ℚ) ^ 2 = ∏ k ∈ range r, (((k + 1 : ℕ) : ℚ) ^ 2) := by
      rw [prod_pow]; congr 1
      clear hcf P₁ P₂
      induction r with
      | zero => simp
      | succ r ihr => rw [Nat.factorial_succ, Nat.cast_mul, prod_range_succ, ihr, mul_comm]
    rw [hfac_sq]
    exact Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ by push_cast; nlinarith
  have hfac_le : (4 : ℚ) ^ r * (r.factorial : ℚ) ^ 2 ≤ ((2 * r + 1).factorial : ℚ) := by
    have h4 : 4 ^ r ≤ (2 * r + 1) * (2 * r).choose r := by
      rw [show 4 ^ r = ∑ k ∈ range (2 * r + 1), (2 * r).choose k by
        rw [Nat.sum_range_choose, pow_mul]; norm_num]
      exact (sum_le_card_nsmul _ _ _ fun k _ ↦ by
        simpa [Nat.mul_div_cancel_left r (by norm_num : 0 < 2)] using
          Nat.choose_le_middle k (2 * r)).trans (by simp)
    have hcb : (2 * r).choose r * r.factorial * r.factorial = (2 * r).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      rwa [show 2 * r - r = r by omega] at h
    have hnat : 4 ^ r * r.factorial ^ 2 ≤ (2 * r + 1).factorial := by
      calc 4 ^ r * r.factorial ^ 2
          ≤ ((2 * r + 1) * (2 * r).choose r) * (r.factorial * r.factorial) := by
            rw [sq]; exact Nat.mul_le_mul_right _ h4
        _ = (2 * r + 1) * ((2 * r).choose r * r.factorial * r.factorial) := by ring
        _ = (2 * r + 1).factorial := by rw [hcb, Nat.factorial_succ]
    exact_mod_cast hnat
  have hne_r : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hpos_2r1 : (0 : ℚ) < ((2 * r + 1).factorial : ℚ) := by positivity
  rw [hcf, show ((r.factorial : ℚ) / (((2 * r + 1).factorial : ℚ) * (r.factorial : ℚ))) * P₁ * P₂ =
      (P₁ * P₂) / ((2 * r + 1).factorial : ℚ) by field_simp [hne_r, hpos_2r1.ne']]
  calc (P₁ * P₂) / ((2 * r + 1).factorial : ℚ)
      ≤ ((1 / 4 : ℚ) * (r.factorial : ℚ) ^ 2) / ((2 * r + 1).factorial : ℚ) :=
        div_le_div_of_nonneg_right hprod_bound hpos_2r1.le
    _ ≤ 1 / (4 * (4 : ℚ) ^ r) := by rw [div_le_div_iff₀ hpos_2r1 (by positivity)]; linarith

private lemma remCoeff_le_choose (r : ℕ) :
    ∀ m : ℕ, remCoeff r (2 * r + 1 + m) ≤ (1 / (4 * (4 : ℚ) ^ r)) * ((r + m).choose m : ℚ)
  | 0 => by simpa using remCoeff_zero_le r
  | m + 1 => by
    have ih := remCoeff_le_choose r m
    have hratio : remCoeff r (2 * r + 1 + (m + 1)) =
        remCoeff r (2 * r + 1 + m) *
          ((((r + m : ℕ) : ℚ) + 3 / 4) * ((r + m + 1 : ℕ) : ℚ) /
            (((m + 1 : ℕ) : ℚ) * ((2 * r + 2 + m : ℕ) : ℚ))) := by
      rw [remCoeff_closed_form, remCoeff_closed_form]
      rw [show r + (m + 1) = (r + m) + 1 by omega,
        show 2 * r + 1 + (m + 1) = (2 * r + 1 + m) + 1 by omega,
        show 2 * r + 2 + m = (2 * r + 1 + m) + 1 by omega,
        prod_range_succ (f := fun j ↦ (j : ℚ) + 3 / 4),
        Nat.factorial_succ (r + m), Nat.factorial_succ m, Nat.factorial_succ (2 * r + 1 + m)]
      set P₁ : ℚ := ∏ i ∈ range (r + 1), ((i : ℚ) + 1 / 4)
      set P₂ : ℚ := ∏ j ∈ range (r + m), ((j : ℚ) + 3 / 4)
      push_cast
      have hne1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hne2 : ((2 * r + 1 + m).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (2 * r + 1 + m).factorial_ne_zero
      have hne3 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      field_simp [hne1, hne2, hne3]
    have hfrac_le :
        (((r + m : ℕ) : ℚ) + 3 / 4) * ((r + m + 1 : ℕ) : ℚ) /
            (((m + 1 : ℕ) : ℚ) * ((2 * r + 2 + m : ℕ) : ℚ)) ≤
          ((r + m + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlt : ((r + m : ℕ) : ℚ) + 3 / 4 ≤ ((2 * r + 2 + m : ℕ) : ℚ) := by push_cast; linarith
      have hpos : (0 : ℚ) ≤ ((r + m + 1 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) := by positivity
      nlinarith
    have hchoose : ((r + m).choose m : ℚ) * (((r + m + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) =
        ((r + (m + 1)).choose (m + 1) : ℚ) := by
      have hnat : (r + m + 1) * (r + m).choose m = (r + (m + 1)).choose (m + 1) * (m + 1) := by
        simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (r + m) m
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      have hq : ((r + m + 1 : ℕ) : ℚ) * ((r + m).choose m : ℚ) =
          ((r + (m + 1)).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      linarith
    calc remCoeff r (2 * r + 1 + (m + 1))
        = remCoeff r (2 * r + 1 + m) *
            ((((r + m : ℕ) : ℚ) + 3 / 4) * ((r + m + 1 : ℕ) : ℚ) /
              (((m + 1 : ℕ) : ℚ) * ((2 * r + 2 + m : ℕ) : ℚ))) := hratio
      _ ≤ remCoeff r (2 * r + 1 + m) * (((r + m + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_left hfrac_le (remCoeff_nonneg r m)
      _ ≤ ((1 / (4 * (4 : ℚ) ^ r)) * ((r + m).choose m : ℚ)) *
            (((r + m + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (1 / (4 * (4 : ℚ) ^ r)) * ((r + (m + 1)).choose (m + 1) : ℚ) := by rw [mul_assoc, hchoose]

private lemma hasSum_choose_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ r : ℕ, HasSum (fun m : ℕ ↦ ((r + m).choose m : ℝ) * t ^ m) (((1 - t)⁻¹) ^ (r + 1))
  | 0 => by simpa using hasSum_geometric_of_lt_one ht0 ht1
  | r + 1 => by
    have ih := hasSum_choose_mul_pow ht0 ht1 r
    have hg := hasSum_geometric_of_lt_one ht0 ht1
    have hnorm1 : Summable fun m : ℕ ↦ ‖((r + m).choose m : ℝ) * t ^ m‖ := by
      simpa [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))]
        using ih.summable
    have hnorm2 : Summable fun k : ℕ ↦ ‖t ^ k‖ := by
      simpa [Real.norm_of_nonneg (pow_nonneg ht0 _)] using hg.summable
    have hterm_eq : ∀ n : ℕ,
        (∑ k ∈ range (n + 1), (((r + k).choose k : ℝ) * t ^ k) * t ^ (n - k)) =
          ((r + 1 + n).choose n : ℝ) * t ^ n := by
      intro n
      have hpow : ∀ k ∈ range (n + 1),
          (((r + k).choose k : ℝ) * t ^ k) * t ^ (n - k) = ((k + r).choose r : ℝ) * t ^ n := by
        intro k hk
        have hkn : k ≤ n := by rw [mem_range] at hk; omega
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
        congr 1
        exact_mod_cast (by rw [Nat.add_comm r k, Nat.choose_symm_of_eq_add (Nat.add_comm k r)] :
          (r + k).choose k = (k + r).choose r)
      rw [sum_congr rfl hpow, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_add_choose n r]
      congr 1
      exact_mod_cast (by
        rw [show n + r + 1 = r + 1 + n by omega,
          Nat.choose_symm_of_eq_add (by omega : r + 1 + n = (r + 1) + n)] :
        (n + r + 1).choose (r + 1) = (r + 1 + n).choose n)
    have hsumm : Summable fun n : ℕ ↦ ((r + 1 + n).choose n : ℝ) * t ^ n := by
      have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hnorm1 hnorm2
      refine hs.of_norm.congr fun n ↦ ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      dsimp only
      exact hterm_eq n
    have htsum : (∑' n : ℕ, ((r + 1 + n).choose n : ℝ) * t ^ n) = ((1 - t)⁻¹) ^ (r + 2) := by
      rw [pow_succ, ← ih.tsum_eq, ← hg.tsum_eq,
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm1 hnorm2]
      exact tsum_congr fun n ↦ (hterm_eq n).symm
    rw [← htsum]
    exact hsumm.hasSum

private lemma hasSum_pade_remainder (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (remCoeff r n : ℂ) * z ^ n)
      (Polynomial.aeval z (padeNumQ r) - fourthRootSeries z * Polynomial.aeval z (padeDenQ r)) := by
  have hnum : HasSum (fun n : ℕ ↦ ((padeNumQ r).coeff n : ℂ) * z ^ n)
      (Polynomial.aeval z (padeNumQ r)) := by
    rw [aeval_eq_sum_range_of_natDegree_le (natDegree_padeNumQ_le r)]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [mem_range] at hn
    rw [coeff_padeNumQ]; simp [show ¬ n ≤ r by omega]
  have hden_term : ∀ k ∈ range (r + 1),
      HasSum (fun n : ℕ ↦
        if k ≤ n then
          ((-1 : ℚ) ^ (n - k) * Ring.choose (1 / 4 : ℚ) (n - k) * (padeDenQ r).coeff k : ℂ) * z ^ n
        else 0)
        (fourthRootSeries z * (((padeDenQ r).coeff k : ℂ) * z ^ k)) := by
    intro k _
    have hf : HasSum (fun j : ℕ ↦
        ((-1 : ℂ) ^ j * ((Ring.choose (1 / 4 : ℚ) j : ℚ) : ℂ) * z ^ j) *
          (((padeDenQ r).coeff k : ℂ) * z ^ k))
        (fourthRootSeries z * (((padeDenQ r).coeff k : ℂ) * z ^ k)) := by
      rw [fourthRootSeries_def]
      exact ((summable_norm_fourthRoot_term hz).of_norm.hasSum).mul_right _
    rw [← hasSum_nat_add_iff' k]
    have hinit : (∑ i ∈ range k,
        if k ≤ i then
          ((-1 : ℚ) ^ (i - k) * Ring.choose (1 / 4 : ℚ) (i - k) * (padeDenQ r).coeff k : ℂ) * z ^ i
        else 0) = 0 :=
      sum_eq_zero fun i hi ↦ by simp [show ¬ k ≤ i by rw [mem_range] at hi; omega]
    rw [hinit, sub_zero]
    refine hf.congr_fun fun j ↦ ?_
    simp only [show k ≤ j + k by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [Rat.cast_neg, Rat.cast_one, pow_add]
    ring
  have hden : HasSum (fun n : ℕ ↦
      ∑ k ∈ range (r + 1),
        if k ≤ n then
          ((-1 : ℚ) ^ (n - k) * Ring.choose (1 / 4 : ℚ) (n - k) * (padeDenQ r).coeff k : ℂ) * z ^ n
        else 0)
      (fourthRootSeries z * Polynomial.aeval z (padeDenQ r)) := by
    rw [aeval_eq_sum_range_of_natDegree_le (natDegree_padeDenQ_le r), mul_sum]
    exact hasSum_sum hden_term
  refine (hnum.sub hden).congr_fun fun n ↦ ?_
  dsimp [remCoeff]
  rw [Rat.cast_sub, sub_mul, Rat.cast_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · simp only [Rat.cast_mul, Rat.cast_pow]
  · simp only [Rat.cast_zero, zero_mul]

/-- Explicit archimedean upper bound on the diagonal `(r, r)` Padé approximation remainder for
`(1 - z) ^ (1 / 4)` on `‖z‖ ≤ 1 / 2`. -/
theorem norm_pade_remainder_le (r : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Polynomial.aeval z (padeNumQ r) - fourthRootSeries z * Polynomial.aeval z (padeDenQ r)‖ ≤
      ((2 * r + 1 : ℝ) / (4 * (1 - ‖z‖))) * (‖z‖ ^ 2 / (4 * (1 - ‖z‖))) ^ r * ‖z‖ := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hrem := hasSum_pade_remainder r hz1
  have hshift : HasSum (fun m : ℕ ↦ (remCoeff r (2 * r + 1 + m) : ℂ) * z ^ (2 * r + 1 + m))
      (Polynomial.aeval z (padeNumQ r) - fourthRootSeries z * Polynomial.aeval z (padeDenQ r)) := by
    have hinit : (∑ i ∈ range (2 * r + 1), (remCoeff r i : ℂ) * z ^ i) = 0 :=
      sum_eq_zero fun i hi ↦ by
        rw [remCoeff_eq_zero_of_lt r (mem_range.mp hi), Rat.cast_zero, zero_mul]
    have hsub := (hasSum_nat_add_iff' (2 * r + 1)
      (f := fun n : ℕ ↦ (remCoeff r n : ℂ) * z ^ n)).mpr hrem
    rw [hinit, sub_zero] at hsub
    exact hsub.congr_fun fun m ↦ by rw [Nat.add_comm]
  have hdom_hasSum : HasSum
      (fun m : ℕ ↦ ((1 / (4 * (4 : ℝ) ^ r)) * ‖z‖ ^ (2 * r + 1)) *
        (((r + m).choose m : ℝ) * ‖z‖ ^ m))
      (((1 / (4 * (4 : ℝ) ^ r)) * ‖z‖ ^ (2 * r + 1)) * ((1 - ‖z‖)⁻¹) ^ (r + 1)) :=
    (hasSum_choose_mul_pow (norm_nonneg z) hz1 r).mul_left _
  have hterm_le : ∀ m : ℕ,
      ‖(remCoeff r (2 * r + 1 + m) : ℂ) * z ^ (2 * r + 1 + m)‖ ≤
        ((1 / (4 * (4 : ℝ) ^ r)) * ‖z‖ ^ (2 * r + 1)) * (((r + m).choose m : ℝ) * ‖z‖ ^ m) := by
    intro m
    rw [norm_mul, norm_pow, Complex.norm_ratCast, pow_add]
    have hc_nonneg : (0 : ℝ) ≤ (remCoeff r (2 * r + 1 + m) : ℝ) := by
      exact_mod_cast remCoeff_nonneg r m
    have hc_le : (remCoeff r (2 * r + 1 + m) : ℝ) ≤
        (1 / (4 * (4 : ℝ) ^ r)) * ((r + m).choose m : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr (remCoeff_le_choose r m)
      simpa using h
    rw [abs_of_nonneg hc_nonneg]
    calc (remCoeff r (2 * r + 1 + m) : ℝ) * (‖z‖ ^ (2 * r + 1) * ‖z‖ ^ m)
        ≤ ((1 / (4 * (4 : ℝ) ^ r)) * ((r + m).choose m : ℝ)) *
            (‖z‖ ^ (2 * r + 1) * ‖z‖ ^ m) :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = ((1 / (4 * (4 : ℝ) ^ r)) * ‖z‖ ^ (2 * r + 1)) * (((r + m).choose m : ℝ) * ‖z‖ ^ m) := by
          ring
  have hnorm_sum : Summable fun m : ℕ ↦ ‖(remCoeff r (2 * r + 1 + m) : ℂ) * z ^ (2 * r + 1 + m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_hasSum.summable
  have h1mz : (0 : ℝ) < 1 - ‖z‖ := by linarith
  have hsharp :
      ((1 / (4 * (4 : ℝ) ^ r)) * ‖z‖ ^ (2 * r + 1)) * ((1 - ‖z‖)⁻¹) ^ (r + 1) =
        (1 / (4 * (1 - ‖z‖))) * (‖z‖ ^ 2 / (4 * (1 - ‖z‖))) ^ r * ‖z‖ := by
    rw [pow_succ, pow_add, pow_mul, div_pow, mul_pow, inv_pow]
    field_simp [h1mz.ne']
  calc ‖Polynomial.aeval z (padeNumQ r) - fourthRootSeries z * Polynomial.aeval z (padeDenQ r)‖
      = ‖∑' m : ℕ, (remCoeff r (2 * r + 1 + m) : ℂ) * z ^ (2 * r + 1 + m)‖ := by
        rw [hshift.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖(remCoeff r (2 * r + 1 + m) : ℂ) * z ^ (2 * r + 1 + m)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, ((1 / (4 * (4 : ℝ) ^ r)) * ‖z‖ ^ (2 * r + 1)) *
          (((r + m).choose m : ℝ) * ‖z‖ ^ m) :=
        hnorm_sum.tsum_le_tsum hterm_le hdom_hasSum.summable
    _ = ((1 / (4 * (4 : ℝ) ^ r)) * ‖z‖ ^ (2 * r + 1)) * ((1 - ‖z‖)⁻¹) ^ (r + 1) :=
        hdom_hasSum.tsum_eq
    _ = (1 / (4 * (1 - ‖z‖))) * (‖z‖ ^ 2 / (4 * (1 - ‖z‖))) ^ r * ‖z‖ := hsharp
    _ ≤ ((2 * r + 1 : ℝ) / (4 * (1 - ‖z‖))) * (‖z‖ ^ 2 / (4 * (1 - ‖z‖))) ^ r * ‖z‖ := by
        have h1_le : (1 : ℝ) ≤ (2 * r + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
        have hdiv : 1 / (4 * (1 - ‖z‖)) ≤ (2 * r + 1 : ℝ) / (4 * (1 - ‖z‖)) :=
          div_le_div_of_nonneg_right h1_le (by positivity)
        have hfac : (0 : ℝ) ≤ (‖z‖ ^ 2 / (4 * (1 - ‖z‖))) ^ r * ‖z‖ := by positivity
        nlinarith

end NumberTheory.QuarticPade
