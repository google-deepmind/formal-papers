module

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.ShellConcentration

/-!
# Intermediate Outer-Shell Dyadic Level Concentration

This module establishes the dyadic level concentration estimate on intermediate outer shells
($n > n_0$ with $u_{\mathrm{far}}(n) < p_n$) in the Fournier–Guillin (2015) empirical
$1$-Wasserstein concentration proof on
$(\mathrm{Fin}\,p \to \mathbb{R}, \lVert \cdot \rVert_\infty)$ ($p \ne 2$).

## Main declarations

- `MeasureTheory.fg_mid_level_prob_le`: Bernstein $\ell_1$ concentration across the $2^{p(m+1)}$
  dyadic subcells of an intermediate outer shell $B_n$ at refinement level $m < L + 1$, splitting
  into the variance-dominated regime $t_{3, n, m} / 4 \le p_b$ and the linear regime
  $p_b < t_{3, n, m} / 4$.

## References

* Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Data-Driven Distributionally Robust
  System Level Synthesis*, arXiv:2405.18142 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section MidLevelConcentration

private lemma fg_mid_exp_bern_ge_one {n L K m : ℕ} {ε pb q_mid : ℝ}
    (hε0 : 0 < ε) (hpb_pos : 0 < pb)
    (hpb_3n : (2 : ℝ) ^ (3 * n) * ((n + 1 : ℝ) ^ 4) * pb ≤ 1)
    (hpb_poly' : (2 : ℝ) ^ ((1 + 6) * n) * ((n + 1 : ℝ) ^ 4) * pb ≤ 1)
    (hε2_L : ε ^ 2 * (2 : ℝ) ^ (m + 1) ≤ 96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb)
    (hq_nonneg : 0 ≤ q_mid)
    (hq_le1 : q_mid ≤ (1 / 384 : ℝ) ^ 2 / 8)
    (_hq_le2 : q_mid ≤ (1 / 1536 : ℝ) / 32) :
    q_mid * ((K : ℝ) * ε ^ max 1 2) * (2 : ℝ) ^ (1 * (m + 1)) * (2 : ℝ) ^ n ≤
      (K : ℝ) * (fgMidTol 1 ε (L + 1) n m / 2) ^ 2 /
        (8 * max pb (fgMidTol 1 ε (L + 1) n m / 4)) := by
  have hcancel_n : (2 : ℝ) ^ (-(2 : ℝ) * n) * (2 : ℝ) ^ (2 * n) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n), ← Real.rpow_add zero_lt_two,
      show -(2 : ℝ) * n + ((2 * n : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  have hcancel_n4 : ((n + 1 : ℝ) ^ (-4 : ℝ)) * ((n + 1 : ℝ) ^ 4) = 1 := by
    rw [← Real.rpow_natCast (n + 1 : ℝ) 4, ← Real.rpow_add (by positivity)]; norm_num
  have hd_eq : max 1 2 = 2 := rfl
  rw [fgMidTol_one, hd_eq]
  rcases le_total
      ((1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ)) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        (2 : ℝ) ^ ((m + 1 : ℝ) / 2) / 4) pb with hbr | hbr
  · rw [max_eq_left hbr, le_div_iff₀ (by positivity)]
    have hsq1 : ((2 : ℝ) ^ (-(n : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) * n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
    have hsq2 : ((n + 1 : ℝ) ^ (-2 : ℝ)) ^ 2 = (n + 1 : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hsq3 : ((2 : ℝ) ^ ((m + 1 : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (1 * (m + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    have hpow_comb : (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (3 * n) := by
      rw [← pow_add]; congr 1; ring
    have hq8 : 8 * q_mid ≤ (1 / 384 : ℝ) ^ 2 := by linarith
    calc q_mid * ((K : ℝ) * ε ^ 2) * (2 : ℝ) ^ (1 * (m + 1)) * (2 : ℝ) ^ n * (8 * pb)
        = (8 * q_mid) * ((K : ℝ) * ε ^ 2) * (2 : ℝ) ^ (1 * (m + 1)) *
            (((2 : ℝ) ^ (-(2 : ℝ) * n) * (2 : ℝ) ^ (2 * n)) *
              (((n + 1 : ℝ) ^ (-4 : ℝ)) * ((n + 1 : ℝ) ^ 4))) *
            (2 : ℝ) ^ n * pb := by rw [hcancel_n, hcancel_n4, mul_one, mul_one]; ring
      _ = ((8 * q_mid) * ((K : ℝ) * ε ^ 2) * (2 : ℝ) ^ (1 * (m + 1)) *
            (2 : ℝ) ^ (-(2 : ℝ) * n) * ((n + 1 : ℝ) ^ (-4 : ℝ))) *
            ((2 : ℝ) ^ (3 * n) * ((n + 1 : ℝ) ^ 4) * pb) := by rw [← hpow_comb]; ring
      _ ≤ ((1 / 384 : ℝ) ^ 2 * ((K : ℝ) * ε ^ 2) * (2 : ℝ) ^ (1 * (m + 1)) *
            (2 : ℝ) ^ (-(2 : ℝ) * n) * ((n + 1 : ℝ) ^ (-4 : ℝ))) * 1 := by gcongr
      _ = (K : ℝ) * ((1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ)) *
            ((n + 1 : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) / 2) ^ 2 := by
          rw [← hsq1, ← hsq2, ← hsq3]; ring
  · rw [max_eq_right hbr]
    have ht_pos : 0 < (1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ)) *
        ((n + 1 : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) := by positivity
    have hrhs_eq : (K : ℝ) * (((1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ)) *
        ((n + 1 : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)) / 2) ^ 2 /
        (8 * (((1 / 192 : ℝ) * ε * (2 : ℝ) ^ (-(n : ℝ)) *
          ((n + 1 : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)) / 4)) =
        (K : ℝ) * ((1 / 1536 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) *
          ((n + 1 : ℝ) ^ (-2 : ℝ))) * (ε * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)) := by
      field_simp [ht_pos.ne']; ring
    rw [hrhs_eq]
    have hm_split : (2 : ℝ) ^ (1 * (m + 1)) =
        (2 : ℝ) ^ ((m + 1 : ℝ) / 2) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
    have h2n2 : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
    have hn_sq_le : (n + 1 : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * n) := by
      have hr : (n + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
        exact_mod_cast (show n + 1 ≤ 2 * 2 ^ n by have := Nat.lt_two_pow_self (n := n); omega)
      exact (pow_le_pow_left₀ (by positivity) hr 2).trans_eq (by rw [mul_pow, h2n2]; ring)
    have hpoly7 : (2 : ℝ) ^ (5 * n) * ((n + 1 : ℝ) ^ 6) * pb ≤ 4 := by
      have h7 : (2 : ℝ) ^ (5 * n) * (4 * (2 : ℝ) ^ (2 * n)) = 4 * (2 : ℝ) ^ (7 * n) := by
        have : (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (7 * n) := by
          rw [← pow_add]; congr 1; ring
        linarith
      have h7_le : (2 : ℝ) ^ (7 * n) ≤ (2 : ℝ) ^ ((1 + 6) * n) :=
        pow_le_pow_right₀ one_le_two (by nlinarith)
      calc (2 : ℝ) ^ (5 * n) * ((n + 1 : ℝ) ^ 6) * pb
          = ((2 : ℝ) ^ (5 * n) * (n + 1 : ℝ) ^ 2) * ((n + 1 : ℝ) ^ 4) * pb := by ring
        _ ≤ ((2 : ℝ) ^ (5 * n) * (4 * (2 : ℝ) ^ (2 * n))) * ((n + 1 : ℝ) ^ 4) * pb := by gcongr
        _ = 4 * ((2 : ℝ) ^ (7 * n) * ((n + 1 : ℝ) ^ 4) * pb) := by rw [h7]; ring
        _ ≤ 4 * ((2 : ℝ) ^ ((1 + 6) * n) * ((n + 1 : ℝ) ^ 4) * pb) := by gcongr
        _ ≤ 4 := by linarith
    have hsq_goal :
        (q_mid * ε * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) * (2 : ℝ) ^ n) ^ 2 ≤
          ((1 / 1536 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * ((n + 1 : ℝ) ^ (-2 : ℝ))) ^ 2 := by
      have hsq1 : ((2 : ℝ) ^ ((m + 1 : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (m + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      have hsq2 : ((2 : ℝ) ^ (-(n : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) * n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have hsq3 : ((n + 1 : ℝ) ^ (-2 : ℝ)) ^ 2 = (n + 1 : ℝ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hpow5 : (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (5 * n) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hq_sq : 384 * q_mid ^ 2 ≤ (1 / 1536 : ℝ) ^ 2 := by
        have hq_bound : q_mid ≤ 1 / 49152 := by linarith
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_nonneg hq_bound 2)
          (by norm_num)).trans (by norm_num)
      calc (q_mid * ε * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) * (2 : ℝ) ^ n) ^ 2
          = q_mid ^ 2 * (ε ^ 2 * (2 : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (2 * n) := by
              rw [← hsq1, ← h2n2]; ring
        _ ≤ q_mid ^ 2 * (96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb) * (2 : ℝ) ^ (2 * n) := by
              gcongr
        _ = (96 * q_mid ^ 2) *
              (((2 : ℝ) ^ (-(2 : ℝ) * n) * (2 : ℝ) ^ (2 * n)) *
                (((n + 1 : ℝ) ^ (-4 : ℝ)) * ((n + 1 : ℝ) ^ 4))) *
              ((n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb) * (2 : ℝ) ^ (2 * n) := by
              rw [hcancel_n, hcancel_n4, mul_one, mul_one]; ring
        _ = ((384 * q_mid ^ 2) * (2 : ℝ) ^ (-(2 : ℝ) * n) * ((n + 1 : ℝ) ^ (-4 : ℝ))) *
              (((2 : ℝ) ^ (5 * n) * ((n + 1 : ℝ) ^ 6) * pb) / 4) := by
              rw [← hpow5]; ring
        _ ≤ ((1 / 1536 : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 : ℝ) * n) * ((n + 1 : ℝ) ^ (-4 : ℝ))) * 1 := by
              gcongr; linarith
        _ = ((1 / 1536 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * ((n + 1 : ℝ) ^ (-2 : ℝ))) ^ 2 := by
              rw [← hsq2, ← hsq3]; ring
    have hlin_goal := le_of_sq_le_sq hsq_goal (by positivity)
    rw [hm_split]
    calc q_mid * ((K : ℝ) * ε ^ 2) *
          ((2 : ℝ) ^ ((m + 1 : ℝ) / 2) * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)) * (2 : ℝ) ^ n
        = (K : ℝ) * (q_mid * ε * (2 : ℝ) ^ ((m + 1 : ℝ) / 2) * (2 : ℝ) ^ n) *
            (ε * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)) := by ring
      _ ≤ (K : ℝ) * ((1 / 1536 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * ((n + 1 : ℝ) ^ (-2 : ℝ))) *
            (ε * (2 : ℝ) ^ ((m + 1 : ℝ) / 2)) := by gcongr

private lemma fg_mid_exp_bern_ge_gt_one {p n L K m : ℕ} (hp1 : p ≠ 1) (hp3 : 3 ≤ p)
    (hm_le_L : m + 1 ≤ L + 1) {ε pb q_mid : ℝ} (hε0 : 0 < ε) (hpb_pos : 0 < pb)
    (hpb_3n : (2 : ℝ) ^ (3 * n) * ((n + 1 : ℝ) ^ 4) * pb ≤ 1)
    (hpb_poly' : (2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4) * pb ≤ 1)
    (hL3 : (2 : ℝ) ^ (L + 1) ≤ 96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb / ε)
    (hq_nonneg : 0 ≤ q_mid)
    (hq_le1 : q_mid ≤ (1 / 896 : ℝ) ^ 2 / (8 * (128 : ℝ) ^ (p + 1)))
    (hq_le2 : q_mid ≤ (1 / 3584 : ℝ) / (128 : ℝ) ^ (p + 1)) :
    q_mid * ((K : ℝ) * ε ^ max p 2) * (2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n ≤
      (K : ℝ) * (fgMidTol p ε (L + 1) n m / 2) ^ 2 /
        (8 * max pb (fgMidTol p ε (L + 1) n m / 4)) := by
  have hcancel_n : (2 : ℝ) ^ (-(2 : ℝ) * n) * (2 : ℝ) ^ (2 * n) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n), ← Real.rpow_add zero_lt_two,
      show -(2 : ℝ) * n + ((2 * n : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  have hcancel_n4 : ((n + 1 : ℝ) ^ (-4 : ℝ)) * ((n + 1 : ℝ) ^ 4) = 1 := by
    rw [← Real.rpow_natCast (n + 1 : ℝ) 4, ← Real.rpow_add (by positivity)]; norm_num
  have hd_eq : max p 2 = p := by omega
  rw [fgMidTol_of_ne_one hp1, hd_eq]
  have hεL_le128 : ε * (2 : ℝ) ^ (L + 1) ≤ 128 := by
    have hLmul := (le_div_iff₀ hε0).1 hL3
    have hn2_le : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((p + 6) * n) :=
      pow_le_pow_right₀ one_le_two (by nlinarith)
    have h1 : (2 : ℝ) ^ n * (n + 1 : ℝ) ^ 2 * pb ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul h2n_le hn2_le (by positivity) (by positivity))
        hpb_pos.le).trans hpb_poly'
    linarith
  have hmL_nonpos : (m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ) ≤ 0 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := Nat.cast_le.2 hm_le_L
    push_cast at this ⊢; linarith
  rcases le_total
      ((1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4) / 4) pb with hbr | hbr
  · rw [max_eq_left hbr, le_div_iff₀ (by positivity)]
    have hεL_pow : (ε * (2 : ℝ) ^ (L + 1)) ^ p ≤
        (128 : ℝ) ^ (p - 2) * (ε * (2 : ℝ) ^ (L + 1)) ^ 2 := by
      rw [show (ε * (2 : ℝ) ^ (L + 1)) ^ p =
        (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 2) * (ε * (2 : ℝ) ^ (L + 1)) ^ 2 by
        rw [← pow_add]; congr 1; omega]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hεL_le128 (p - 2))
        (sq_nonneg _)
    have hsmall_pow :
        (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) ≤
          (2 : ℝ) ^ ((5 / 2 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hp_ge : (5 / 2 : ℝ) ≤ (p : ℝ) := by
        have : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.2 hp3; linarith
      have hprod_nonneg : 0 ≤ ((p : ℝ) - 5 / 2) * (-((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hsplit_pm : ε ^ p * (2 : ℝ) ^ (p * (m + 1)) =
        (ε * (2 : ℝ) ^ (L + 1)) ^ p *
          (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (L + 1)) p,
        ← Real.rpow_natCast (2 : ℝ) (L + 1), ← Real.rpow_mul zero_le_two,
        mul_assoc (ε ^ p), ← Real.rpow_add zero_lt_two,
        ← Real.rpow_natCast (2 : ℝ) (p * (m + 1))]
      congr 1; congr 1; push_cast; ring
    have hsq_t :
        ((1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
          (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4) / 2) ^ 2 =
          (1 / 896 : ℝ) ^ 2 * (ε * (2 : ℝ) ^ (L + 1)) ^ 2 *
            (2 : ℝ) ^ (-(2 : ℝ) * n) * ((n + 1 : ℝ) ^ (-4 : ℝ)) *
            (2 : ℝ) ^ ((5 / 2 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) := by
      have h1 : ((2 : ℝ) ^ ((m + 1 : ℝ) - n) *
          (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4)) ^ 2 =
          ((2 : ℝ) ^ (L + 1)) ^ 2 * (2 : ℝ) ^ (-(2 : ℝ) * n) *
            (2 : ℝ) ^ ((5 / 2 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (L + 1)) 2,
          ← Real.rpow_natCast (2 : ℝ) (L + 1),
          ← Real.rpow_natCast ((2 : ℝ) ^ ((m + 1 : ℝ) - n)) 2,
          ← Real.rpow_natCast ((2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4)) 2,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
          ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1; push_cast; ring
      have h2 : ((n + 1 : ℝ) ^ (-2 : ℝ)) ^ 2 = (n + 1 : ℝ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      calc _ = (1 / 896 : ℝ) ^ 2 * ε ^ 2 *
            ((2 : ℝ) ^ ((m + 1 : ℝ) - n) *
              (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4)) ^ 2 *
            ((n + 1 : ℝ) ^ (-2 : ℝ)) ^ 2 := by ring
        _ = _ := by rw [h1, h2, mul_pow]; ring
    have hq_const : 8 * q_mid * (128 : ℝ) ^ (p - 2) ≤ (1 / 896 : ℝ) ^ 2 := by
      have h1 : 8 * q_mid * (128 : ℝ) ^ (p + 1) ≤ (1 / 896 : ℝ) ^ 2 := by
        have hle1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (128 : ℝ) ^ (p + 1))).1 hq_le1
        calc 8 * q_mid * (128 : ℝ) ^ (p + 1)
            = q_mid * (8 * (128 : ℝ) ^ (p + 1)) := by ring
          _ ≤ (1 / 896) ^ 2 := hle1
      have hpow : (128 : ℝ) ^ (p - 2) ≤ (128 : ℝ) ^ (p + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc 8 * q_mid * (128 : ℝ) ^ (p - 2)
          = 8 * (q_mid * (128 : ℝ) ^ (p - 2)) := by ring
        _ ≤ 8 * (q_mid * (128 : ℝ) ^ (p + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hq_nonneg) (by norm_num)
        _ = 8 * q_mid * (128 : ℝ) ^ (p + 1) := by ring
        _ ≤ (1 / 896 : ℝ) ^ 2 := h1
    have hpow3 : (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (3 * n) := by
      rw [← pow_add]; congr 1; ring
    have h128_cancel :
        (128 : ℝ) ^ (p - 2) * ((ε * (2 : ℝ) ^ (L + 1)) ^ p / (128 : ℝ) ^ (p - 2)) =
          (ε * (2 : ℝ) ^ (L + 1)) ^ p :=
      mul_div_cancel₀ _ (by positivity)
    rw [hsq_t]
    calc q_mid * ((K : ℝ) * ε ^ p) * (2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n * (8 * pb)
        = (8 * q_mid * (128 : ℝ) ^ (p - 2)) * (K : ℝ) *
            (((ε * (2 : ℝ) ^ (L + 1)) ^ p / (128 : ℝ) ^ (p - 2)) *
              (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) *
            (2 : ℝ) ^ (-(2 : ℝ) * n) * ((n + 1 : ℝ) ^ (-4 : ℝ)) *
            ((2 : ℝ) ^ (3 * n) * ((n + 1 : ℝ) ^ 4) * pb) := by
          rw [← hpow3]
          calc q_mid * ((K : ℝ) * ε ^ p) * (2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n * (8 * pb)
              = 8 * q_mid * (K : ℝ) * (ε ^ p * (2 : ℝ) ^ (p * (m + 1))) *
                  ((2 : ℝ) ^ (-(2 : ℝ) * n) * (2 : ℝ) ^ (2 * n)) *
                  (((n + 1 : ℝ) ^ (-4 : ℝ)) * ((n + 1 : ℝ) ^ 4)) * (2 : ℝ) ^ n * pb := by
                rw [hcancel_n, hcancel_n4]; ring
            _ = (8 * q_mid * (128 : ℝ) ^ (p - 2)) * (K : ℝ) *
                  (((ε * (2 : ℝ) ^ (L + 1)) ^ p / (128 : ℝ) ^ (p - 2)) *
                    (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) *
                  (2 : ℝ) ^ (-(2 : ℝ) * n) * ((n + 1 : ℝ) ^ (-4 : ℝ)) *
                  (((2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n)) * ((n + 1 : ℝ) ^ 4) * pb) := by
                have h128' : (8 * q_mid * (128 : ℝ) ^ (p - 2)) * (K : ℝ) *
                    (((ε * (2 : ℝ) ^ (L + 1)) ^ p / (128 : ℝ) ^ (p - 2)) *
                      (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) =
                    8 * q_mid * (K : ℝ) *
                      ((ε * (2 : ℝ) ^ (L + 1)) ^ p *
                        (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) := by
                  calc _ = 8 * q_mid * (K : ℝ) *
                        (((128 : ℝ) ^ (p - 2) *
                          ((ε * (2 : ℝ) ^ (L + 1)) ^ p / (128 : ℝ) ^ (p - 2))) *
                          (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) := by ring
                    _ = _ := by rw [h128_cancel]
                rw [h128', ← hsplit_pm]; ring
      _ ≤ (1 / 896 : ℝ) ^ 2 * (K : ℝ) *
            ((ε * (2 : ℝ) ^ (L + 1)) ^ 2 *
              (2 : ℝ) ^ ((5 / 2 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) *
            (2 : ℝ) ^ (-(2 : ℝ) * n) * ((n + 1 : ℝ) ^ (-4 : ℝ)) * 1 := by
          have hdiv_le : (ε * (2 : ℝ) ^ (L + 1)) ^ p / (128 : ℝ) ^ (p - 2) ≤
              (ε * (2 : ℝ) ^ (L + 1)) ^ 2 := by
            rw [div_le_iff₀ (by positivity), mul_comm ((ε * (2 : ℝ) ^ (L + 1)) ^ 2)]
            exact hεL_pow
          gcongr
      _ = _ := by ring
  · rw [max_eq_right hbr]
    have ht_pos : 0 < (1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
        ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4) := by positivity
    have hrhs_eq : (K : ℝ) * (((1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
        ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4)) / 2) ^ 2 /
        (8 * (((1 / 448 : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
          ((n + 1 : ℝ) ^ (-2 : ℝ)) *
          (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4)) / 4)) =
        (1 / 3584 : ℝ) * ((K : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
          ((n + 1 : ℝ) ^ (-2 : ℝ)) *
          (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4)) := by
      field_simp [ht_pos.ne']; ring
    rw [hrhs_eq]
    have hsplit_pm : ε ^ p * (2 : ℝ) ^ (p * (m + 1)) =
        (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) * (ε * (2 : ℝ) ^ (L + 1)) *
          (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) := by
      have hsp1 : (ε * (2 : ℝ) ^ (L + 1)) ^ p =
          (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) * (ε * (2 : ℝ) ^ (L + 1)) := by
        rw [← pow_succ]; congr 1; omega
      rw [← hsp1, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (L + 1)) p,
        ← Real.rpow_natCast (2 : ℝ) (L + 1), ← Real.rpow_mul zero_le_two,
        mul_assoc (ε ^ p), ← Real.rpow_add zero_lt_two,
        ← Real.rpow_natCast (2 : ℝ) (p * (m + 1))]
      congr 1; congr 1; push_cast; ring
    have hsmall_pow :
        (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) ≤
          (2 : ℝ) ^ ((5 / 4 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hp_ge : (5 / 4 : ℝ) ≤ (p : ℝ) := by
        have : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.2 hp3; linarith
      have hprod_nonneg : 0 ≤ ((p : ℝ) - 5 / 4) * (-((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hmid_id : (ε * (2 : ℝ) ^ (L + 1)) *
        (2 : ℝ) ^ ((5 / 4 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ n =
        ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
          (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4) * (2 : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast 2 (L + 1), ← Real.rpow_natCast 2 n,
        ← Real.rpow_natCast 2 (2 * n)]
      have hL_id : (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ ((5 / 4 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (n : ℝ) =
          (2 : ℝ) ^ ((m + 1 : ℝ) - n) *
            (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4) *
            (2 : ℝ) ^ ((2 * n : ℕ) : ℝ) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
          ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1; push_cast; ring
      calc _ = ε * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ ((5 / 4 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) *
            (2 : ℝ) ^ (n : ℝ)) := by ring
        _ = _ := by rw [hL_id]; ring
    have hcancel_n2 : ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((n + 1 : ℝ) ^ 2) = 1 := by
      rw [← Real.rpow_natCast (n + 1 : ℝ) 2, ← Real.rpow_add (by positivity)]; norm_num
    have hfront_le : (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) *
        (2 : ℝ) ^ (2 * n) * ((n + 1 : ℝ) ^ 2) ≤ (128 : ℝ) ^ (p - 1) := by
      have hsp1 : (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) =
          (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 2) * (ε * (2 : ℝ) ^ (L + 1)) := by
        rw [← pow_succ]; congr 1; omega
      have hpow3 : (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (3 * n) := by
        rw [← pow_add]; congr 1; ring
      have hεL_le : ε * (2 : ℝ) ^ (L + 1) ≤ 96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb := by
        have := (le_div_iff₀ hε0).1 hL3; linarith
      calc (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) * (2 : ℝ) ^ (2 * n) * ((n + 1 : ℝ) ^ 2)
          = (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 2) *
              (((ε * (2 : ℝ) ^ (L + 1)) * (2 : ℝ) ^ (2 * n)) * ((n + 1 : ℝ) ^ 2)) := by
              rw [hsp1]; ring
        _ ≤ (128 : ℝ) ^ (p - 2) *
              (((96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb) * (2 : ℝ) ^ (2 * n)) *
                ((n + 1 : ℝ) ^ 2)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hεL_le128 (p - 2))
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hεL_le (by positivity)) (by positivity))
                (by positivity) (by positivity)
        _ = (128 : ℝ) ^ (p - 2) *
              (96 * ((2 : ℝ) ^ (3 * n) * ((n + 1 : ℝ) ^ 4) * pb)) := by rw [← hpow3]; ring
        _ ≤ (128 : ℝ) ^ (p - 2) * 128 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith
        _ = (128 : ℝ) ^ (p - 1) := by rw [← pow_succ]; congr 1; omega
    have hq_const : q_mid * (128 : ℝ) ^ (p - 1) ≤ 1 / 3584 := by
      have h1 : q_mid * (128 : ℝ) ^ (p + 1) ≤ 1 / 3584 :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (128 : ℝ) ^ (p + 1))).1 hq_le2
      have hpow : (128 : ℝ) ^ (p - 1) ≤ (128 : ℝ) ^ (p + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_left hpow hq_nonneg).trans h1
    calc q_mid * ((K : ℝ) * ε ^ p) * (2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n
        = q_mid * (K : ℝ) * (ε ^ p * (2 : ℝ) ^ (p * (m + 1))) * (2 : ℝ) ^ n := by ring
      _ = q_mid * (K : ℝ) *
            ((ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) * (ε * (2 : ℝ) ^ (L + 1)) *
              (2 : ℝ) ^ ((p : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) * (2 : ℝ) ^ n := by
            rw [hsplit_pm]
      _ ≤ q_mid * (K : ℝ) *
            ((ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) * (ε * (2 : ℝ) ^ (L + 1)) *
              (2 : ℝ) ^ ((5 / 4 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) *
            (2 : ℝ) ^ n := by gcongr
      _ = (q_mid * ((ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) *
            (2 : ℝ) ^ (2 * n) * ((n + 1 : ℝ) ^ 2))) *
            ((K : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
              (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4)) := by
            calc q_mid * (K : ℝ) *
                  ((ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) * (ε * (2 : ℝ) ^ (L + 1)) *
                    (2 : ℝ) ^ ((5 / 4 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)))) *
                  (2 : ℝ) ^ n
                = q_mid * (K : ℝ) * (ε * (2 : ℝ) ^ (L + 1)) ^ (p - 1) *
                    ((ε * (2 : ℝ) ^ (L + 1)) *
                      (2 : ℝ) ^ ((5 / 4 : ℝ) * ((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ))) *
                      (2 : ℝ) ^ n) *
                    (((n + 1 : ℝ) ^ (-2 : ℝ)) * ((n + 1 : ℝ) ^ 2)) := by
                    rw [hcancel_n2]; ring
              _ = _ := by rw [hmid_id]; ring
      _ ≤ (1 / 3584 : ℝ) *
            ((K : ℝ) * ε * (2 : ℝ) ^ ((m + 1 : ℝ) - n) * ((n + 1 : ℝ) ^ (-2 : ℝ)) *
              (2 : ℝ) ^ (((m + 1 : ℝ) - ((L + 1 : ℕ) : ℝ)) / 4)) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hfront_le hq_nonneg).trans hq_const) (by positivity)

/-- **Intermediate outer-shell dyadic level concentration.**
For $p \ge 1$ ($p \ne 2$), $0 < \varepsilon \le 1$, shell mass bound $p_b > 0$ satisfying
$p_b \cdot 2^{(p + 6) n} (n + 1)^4 \le 1$, and refinement depth $L + 1$ with
$2^{L + 1} \le 96 (n + 1)^2 2^n p_b / \varepsilon$, the probability that
`dyadicCellL1Err μ n m ω` exceeds `fgMidTol p ε (L + 1) n m` is at most
$2 \exp(-q_A K \varepsilon^{\max(p, 2)}) (1 / 2)^{n + 1} (1 / 2)^{m + 1}$. -/
theorem fg_mid_level_prob_le {p n L K m : ℕ} (hp0 : p ≠ 0) (hp : p ≠ 2)
    (hm : m < L + 1) {ε pb q_A : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpb_pos : 0 < pb) (hpb_poly : pb * (2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4) ≤ 1)
    (hL3 : (2 : ℝ) ^ (L + 1) ≤ 96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb / ε)
    (hK : 0 < K)
    (hqA : 2 * q_A ≤ if p = 1 then min ((1 / 384 : ℝ) ^ 2 / 8) ((1 / 1536 : ℝ) / 32)
      else min ((1 / 896 : ℝ) ^ 2 / (8 * (128 : ℝ) ^ (p + 1)))
        ((1 / 3584 : ℝ) / (128 : ℝ) ^ (p + 1)))
    (hqAX : 4 * Real.log 2 ≤ q_A * ((K : ℝ) * ε ^ max p 2))
    (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ]
    (hμ_le : μ.real (fgDyadicShell p n) ≤ pb) :
    (Measure.pi fun _ : Fin K ↦ μ).real
      {ω | fgMidTol p ε (L + 1) n m < dyadicCellL1Err μ n m ω} ≤
      (2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) * ((1 / 2 : ℝ) ^ (n + 1))) *
        ((1 / 2 : ℝ) ^ (m + 1)) := by
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp0
  let X : ℝ := (K : ℝ) * ε ^ max p 2
  have hX_pos : 0 < X := mul_pos (Nat.cast_pos.2 hK) (pow_pos hε0 _)
  have hqA_pos : 0 < q_A := by have : 0 < Real.log 2 := Real.log_pos one_lt_two; nlinarith
  let q_mid : ℝ := if p = 1 then min ((1 / 384 : ℝ) ^ 2 / 8) ((1 / 1536 : ℝ) / 32)
    else min ((1 / 896 : ℝ) ^ 2 / (8 * (128 : ℝ) ^ (p + 1)))
      ((1 / 3584 : ℝ) / (128 : ℝ) ^ (p + 1))
  have hsum_cells :
      ∑ u : DyadicCellIdx p (m + 1),
        μ.real (fgDyadicShell p n ∩ fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u) ≤ pb := by
    have hdisj : ((Finset.univ : Finset (DyadicCellIdx p (m + 1))) :
        Set (DyadicCellIdx p (m + 1))).Pairwise
        (Disjoint on fun u ↦ fgDyadicShell p n ∩ fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u) :=
      fun _ _ _ _ huv ↦ (pairwise_disjoint_fgDyadicCube p _ (m + 1) huv).mono
        Set.inter_subset_right Set.inter_subset_right
    rw [← measureReal_biUnion_finset hdisj (fun u _ ↦
      (measurableSet_fgDyadicShell p n).inter (measurableSet_fgDyadicCube p _ (m + 1) u))]
    exact (measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)).trans hμ_le
  have hbern := measureReal_sum_abs_empiricalFreq_sub_gt_le_bernstein μ
    (fun u : DyadicCellIdx p (m + 1) ↦
      (measurableSet_fgDyadicShell p n).inter
        (measurableSet_fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) u))
    (fun _ _ huv ↦ (pairwise_disjoint_fgDyadicCube p ((2 : ℝ) ^ n) (m + 1) huv).mono
      Set.inter_subset_right Set.inter_subset_right)
    hsum_cells hK (fgMidTol_pos (p := p) (L₃ := L + 1) (n := n) (m := m) hε0)
  have hm_le_L : m + 1 ≤ L + 1 := Nat.succ_le_of_lt hm
  have h2m_le_L3 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (L + 1) := pow_le_pow_right₀ one_le_two hm_le_L
  have hpb_poly' : (2 : ℝ) ^ ((p + 6) * n) * ((n + 1 : ℝ) ^ 4) * pb ≤ 1 := by linarith
  have hpb_3n : (2 : ℝ) ^ (3 * n) * ((n + 1 : ℝ) ^ 4) * pb ≤ 1 := by
    have h2n_le : (2 : ℝ) ^ (3 * n) ≤ (2 : ℝ) ^ ((p + 6) * n) :=
      pow_le_pow_right₀ one_le_two (by nlinarith)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2n_le (by positivity)) hpb_pos.le).trans hpb_poly'
  have hε2_L : ε ^ 2 * (2 : ℝ) ^ (m + 1) ≤ 96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb := by
    have hLmul := (le_div_iff₀ hε0).1 hL3
    have h2 : ε ^ 2 * (2 : ℝ) ^ (L + 1) ≤ ε * (96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb) := by
      calc ε ^ 2 * (2 : ℝ) ^ (L + 1) = ε * ((2 : ℝ) ^ (L + 1) * ε) := by ring
        _ ≤ ε * (96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb) := mul_le_mul_of_nonneg_left hLmul hε0.le
    nlinarith [mul_le_mul_of_nonneg_right h2m_le_L3 (sq_nonneg ε),
      mul_le_mul_of_nonneg_right hε1
        (show 0 ≤ 96 * (n + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n * pb by positivity)]
  have hq_nonneg : 0 ≤ q_mid := by dsimp only [q_mid]; split_ifs <;> positivity
  have hexp_bern_ge :
      q_mid * X * (2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n ≤
        (K : ℝ) * (fgMidTol p ε (L + 1) n m / 2) ^ 2 /
          (8 * max pb (fgMidTol p ε (L + 1) n m / 4)) := by
    by_cases hp1 : p = 1
    · have hq_le1 : q_mid ≤ (1 / 384 : ℝ) ^ 2 / 8 := by
        simp only [q_mid, ite_eq_left hp1, min_le_left]
      have hq_le2 : q_mid ≤ (1 / 1536 : ℝ) / 32 := by
        simp only [q_mid, ite_eq_left hp1, min_le_right]
      subst hp1
      exact fg_mid_exp_bern_ge_one hε0 hpb_pos hpb_3n hpb_poly' hε2_L hq_nonneg hq_le1 hq_le2
    · have hp3 : 3 ≤ p := by omega
      have hq_le1 : q_mid ≤ (1 / 896 : ℝ) ^ 2 / (8 * (128 : ℝ) ^ (p + 1)) := by
        simp only [q_mid, ite_eq_right hp1, min_le_left]
      have hq_le2 : q_mid ≤ (1 / 3584 : ℝ) / (128 : ℝ) ^ (p + 1) := by
        simp only [q_mid, ite_eq_right hp1, min_le_right]
      exact fg_mid_exp_bern_ge_gt_one hp1 hp3 hm_le_L hε0 hpb_pos hpb_3n hpb_poly' hL3
        hq_nonneg hq_le1 hq_le2
  have hexp_dom :
      (Real.log 2) * (2 : ℝ) ^ (p * (m + 1)) -
        (K : ℝ) * (fgMidTol p ε (L + 1) n m / 2) ^ 2 /
          (8 * max pb (fgMidTol p ε (L + 1) n m / 4)) ≤
        -q_A * X - ((n + 1 : ℕ) : ℝ) * Real.log 2 - ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h2pm_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (p * (m + 1)) := one_le_pow₀ one_le_two
    have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
    have h2pm_ge_m : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (p * (m + 1)) := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ hp_pos).trans (Nat.lt_two_pow_self).le
    have h2n_ge_n1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
      exact_mod_cast (show n + 1 ≤ 2 * 2 ^ n by have := Nat.lt_two_pow_self (n := n); omega)
    have hq_ge : 2 * q_A ≤ q_mid := hqA
    have hsplit_q :
        (4 * Real.log 2 + q_A * X) * ((2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n) ≤
          q_mid * X * (2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n := by
      have hcoeff : 4 * Real.log 2 + q_A * X ≤ q_mid * X := by
        have h1 : (2 * q_A) * X ≤ q_mid * X := mul_le_mul_of_nonneg_right hq_ge hX_pos.le
        have h2 : 4 * Real.log 2 ≤ q_A * X := hqAX
        linarith
      exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (Real.log 2) * (2 : ℝ) ^ (p * (m + 1)) ≤
        (Real.log 2) * ((2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h2n_ge1) hlog2.le
    have h2 : q_A * X ≤ (q_A * X) * ((2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h2pm_ge1 h2n_ge1)
    have h3 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤
        (2 * Real.log 2) * ((2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n) := by
      have h3a : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * Real.log 2) * (2 : ℝ) ^ n :=
        (mul_le_mul_of_nonneg_right h2n_ge_n1 hlog2.le).trans_eq (by ring)
      exact h3a.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) h2pm_ge1) (by positivity))
    have h4 : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤
        (Real.log 2) * ((2 : ℝ) ^ (p * (m + 1)) * (2 : ℝ) ^ n) := by
      have h4a : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (Real.log 2) * (2 : ℝ) ^ (p * (m + 1)) :=
        (mul_le_mul_of_nonneg_right h2pm_ge_m hlog2.le).trans_eq (by ring)
      exact h4a.trans h1
    linarith
  rw [card_dyadicCellIdx] at hbern
  have hbern' :
      (Measure.pi fun _ : Fin K ↦ μ).real
        {ω | fgMidTol p ε (L + 1) n m < dyadicCellL1Err μ n m ω} ≤
        2 * (2 : ℝ) ^ (2 ^ (p * (m + 1))) *
          Real.exp (-((K : ℝ) * (fgMidTol p ε (L + 1) n m / 2) ^ 2 /
            (8 * max pb (fgMidTol p ε (L + 1) n m / 4)))) := by
    refine hbern.trans_eq ?_
    congr 2; ring
  rw [two_mul_two_pow_mul_exp_eq] at hbern'
  have hexp_eq :
      2 * Real.exp (-q_A * X - ((n + 1 : ℕ) : ℝ) * Real.log 2 -
        ((m + 1 : ℕ) : ℝ) * Real.log 2) =
      2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) * ((1 / 2 : ℝ) ^ (n + 1)) *
        ((1 / 2 : ℝ) ^ (m + 1)) := by
    dsimp only [X]
    rw [show -q_A * ((K : ℝ) * ε ^ max p 2) - ((n + 1 : ℕ) : ℝ) * Real.log 2 -
      ((m + 1 : ℕ) : ℝ) * Real.log 2 =
      -(q_A * ((K : ℝ) * ε ^ max p 2) + ((n + 1 : ℕ) : ℝ) * Real.log 2) -
        ((m + 1 : ℕ) : ℝ) * Real.log 2 by ring,
      exp_sub_mul_log_two,
      show -(q_A * ((K : ℝ) * ε ^ max p 2) + ((n + 1 : ℕ) : ℝ) * Real.log 2) =
      -(q_A * ((K : ℝ) * ε ^ max p 2)) - ((n + 1 : ℕ) : ℝ) * Real.log 2 by ring,
      exp_sub_mul_log_two,
      show -(q_A * ((K : ℝ) * ε ^ max p 2)) = -q_A * ((K : ℝ) * ε ^ max p 2) by ring,
      ← mul_assoc, ← mul_assoc]
  rw [Nat.cast_pow, Nat.cast_ofNat] at hbern'
  exact hbern'.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_dom) zero_le_two).trans_eq
    hexp_eq)

end MidLevelConcentration

end MeasureTheory
