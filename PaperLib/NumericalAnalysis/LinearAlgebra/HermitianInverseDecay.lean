module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Exponential Entry Decay for Inverses of Positive Definite Graph-Structured Matrices

This module proves the Demko–Moss–Smith exponential off-diagonal decay theorem for the inverse
of a real symmetric positive definite matrix whose sparsity pattern is supported on a simple graph.

## Main declarations

* `Matrix.IsHermitian.abs_inv_entry_le_decay_of_ne`: for a real symmetric positive definite matrix
  `H` with eigenvalues in `[a, b]` (`0 < a ≤ b`) supported on a simple graph `G`, every pair of
  distinct reachable vertices `i ≠ j` satisfies
  `|(H⁻¹) i j| ≤ ((1 + √(b / a)) ^ 2 / (2 * b)) * λ ^ (G.dist i j)`, where
  `λ = (√(b / a) - 1) / (√(b / a) + 1)`.
* `Matrix.IsHermitian.abs_inv_entry_le_decay`: uniform Demko–Moss–Smith bound across all
  reachable vertex pairs (including the diagonal `i = j`) with constant
  `max (1 / a) ((1 + √(b / a)) ^ 2 / (2 * b))`.
* `Matrix.IsHermitian.inv_entry_eq_zero_of_not_reachable`: vanishing of `(H⁻¹) i j` when `i` and
  `j` lie in distinct connected components of `G`.

## References

* Kai Bergermann, Francesco Gravili, Valeria Simoncini, Martin Stoll, *Edge-based Katz
  centralities for spatio-temporal multiplex networks*, arXiv:2609.24638 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

open Polynomial Polynomial.Chebyshev

section ChebyshevApprox

private lemma chebyshevT_eval_cos (n : ℕ) (θ : ℝ) :
    (T ℝ (n : ℤ)).eval (Real.cos θ) = Real.cos (n * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hstep : (T ℝ ((k + 2 : ℕ) : ℤ)) = 2 * X * T ℝ ((k + 1 : ℕ) : ℤ) - T ℝ (k : ℤ) := by
      simp [Nat.cast_add, T_add_two]
    rw [hstep]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ih0, ih1]
    have h1 : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    have h2 : ((k + 2 : ℕ) : ℝ) * θ = ((k : ℝ) * θ + θ) + θ := by push_cast; ring
    simp only [h1, h2, Real.cos_add, Real.sin_add]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination Real.cos ((k : ℝ) * θ) * hcs

private lemma chebyshevT_eval_int_cos (n : ℤ) (θ : ℝ) :
    (T ℝ n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  cases n with
  | ofNat m =>
    simpa using chebyshevT_eval_cos m θ
  | negSucc m =>
    have hneg : T ℝ (Int.negSucc m) = T ℝ ((m + 1 : ℕ) : ℤ) := by
      have h1 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [h1, Polynomial.Chebyshev.T_neg]
    rw [hneg, chebyshevT_eval_cos]
    have hcast : ((Int.negSucc m : ℤ) : ℝ) * θ = -(((m + 1 : ℕ) : ℝ) * θ) := by
      push_cast; ring
    rw [hcast, Real.cos_neg]

private lemma chebyshevT_eval_half_add_inv (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (T ℝ (n : ℤ)).eval ((z + z⁻¹) / 2) = (z ^ n + (z⁻¹) ^ n) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hstep : (T ℝ ((k + 2 : ℕ) : ℤ)) = 2 * X * T ℝ ((k + 1 : ℕ) : ℤ) - T ℝ (k : ℤ) := by
      simp [Nat.cast_add, T_add_two]
    rw [hstep]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ih0, ih1]
    have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    calc
      2 * ((z + z⁻¹) / 2) * ((z ^ (k + 1) + (z⁻¹) ^ (k + 1)) / 2) - (z ^ k + (z⁻¹) ^ k) / 2
          = ((z ^ (k + 2) + (z⁻¹) ^ (k + 2)) +
              (z * z⁻¹) * (z ^ k + (z⁻¹) ^ k) - (z ^ k + (z⁻¹) ^ k)) / 2 := by
            simp only [pow_succ']
            ring
      _ = (z ^ (k + 2) + (z⁻¹) ^ (k + 2)) / 2 := by rw [hz1]; ring

private lemma abs_chebyshevCombination_le_of_mem_Icc (m : ℕ) {lam t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(T ℝ ((m + 1 : ℕ) : ℤ)).eval t -
      2 * lam * (T ℝ (m : ℤ)).eval t +
      lam ^ 2 * (T ℝ ((m : ℤ) - 1)).eval t| ≤ 1 - 2 * lam * t + lam ^ 2 := by
  set θ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
  rw [← hcos, chebyshevT_eval_int_cos, chebyshevT_eval_int_cos, chebyshevT_eval_int_cos]
  set c := Real.cos θ
  set s := Real.sin θ
  set u := Real.cos ((m : ℝ) * θ)
  set v := Real.sin ((m : ℝ) * θ)
  have hm0 : (((m : ℕ) : ℤ) : ℝ) * θ = (m : ℝ) * θ := by norm_cast
  have hm1 : (((m + 1 : ℕ) : ℤ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
  have hmm1 : (((m : ℤ) - 1 : ℤ) : ℝ) * θ = (m : ℝ) * θ - θ := by push_cast; ring
  have hcosm1 : Real.cos ((((m + 1 : ℕ) : ℤ) : ℝ) * θ) = c * u - s * v := by
    rw [hm1, Real.cos_add]; ring
  have hcosmm1 : Real.cos ((((m : ℤ) - 1 : ℤ) : ℝ) * θ) = c * u + s * v := by
    rw [hmm1, Real.cos_sub]; ring
  rw [hcosm1, hcosmm1, hm0]
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have huv : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq ((m : ℝ) * θ)
  set A := (1 + lam ^ 2) * c - 2 * lam
  set B := -(1 - lam ^ 2) * s
  have hlin : (c * u - s * v) - 2 * lam * u + lam ^ 2 * (c * u + s * v) = A * u + B * v := by
    dsimp [A, B]; ring
  rw [hlin]
  have hcs_ineq : (A * u + B * v) ^ 2 ≤ (A ^ 2 + B ^ 2) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (A * v - B * u)]
  have hAB : A ^ 2 + B ^ 2 = (1 - 2 * lam * c + lam ^ 2) ^ 2 := by
    dsimp [A, B]
    linear_combination (1 - lam ^ 2) ^ 2 * hcs
  have hrhs_nonneg : 0 ≤ 1 - 2 * lam * c + lam ^ 2 := by
    nlinarith [sq_nonneg (lam - c), sq_nonneg s]
  rw [huv, mul_one, hAB] at hcs_ineq
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs_ineq hrhs_nonneg)

private lemma exists_chebyshev_inv_approx (m : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧
      ∀ x ∈ Set.Icc a b,
        |x⁻¹ - p.eval x| ≤
          ((1 + Real.sqrt (b / a)) ^ 2 / (2 * b)) *
            ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ (m + 1) := by
  have hb : 0 < b := lt_trans ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  set κ := b / a
  have hκ1 : 1 < κ := (one_lt_div ha).mpr hab
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ1
  set sκ := Real.sqrt κ
  have hsκ1 : 1 < sκ := Real.lt_sqrt_of_sq_lt (by simpa using hκ1)
  have hsκ_pos : 0 < sκ := lt_trans zero_lt_one hsκ1
  set lam := (sκ - 1) / (sκ + 1)
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hsκ1) (by linarith)
  have hlam_lt1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hsκ_sq : sκ ^ 2 = κ := Real.sq_sqrt (le_of_lt hκ_pos)
  have hlam_sum : (lam + lam⁻¹) / 2 = (b + a) / (b - a) := by
    have h1 : sκ + 1 ≠ 0 := by linarith
    have h2 : sκ - 1 ≠ 0 := by linarith
    have h3 : κ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hκ1)
    have hlam_inv : lam⁻¹ = (sκ + 1) / (sκ - 1) := inv_div _ _
    rw [hlam_inv]
    have hκ_ba : (b + a) / (b - a) = (κ + 1) / (κ - 1) := by
      dsimp [κ]; field_simp [ne_of_gt ha, ne_of_gt hba]
    rw [hκ_ba]
    dsimp [lam]
    field_simp [h1, h2, h3]
    rw [← hsκ_sq]
    ring
  have hlam_affine : ∀ x : ℝ,
      1 - 2 * lam * (((b + a) - 2 * x) / (b - a)) + lam ^ 2 = (4 * lam / (b - a)) * x := by
    intro x
    have h2lam : 1 + lam ^ 2 = 2 * lam * ((b + a) / (b - a)) := by
      have : (lam + lam⁻¹) / 2 = (b + a) / (b - a) := hlam_sum
      field_simp [hlam_ne, ne_of_gt hba] at this ⊢
      linarith
    have hsplit :
        1 - 2 * lam * (((b + a) - 2 * x) / (b - a)) + lam ^ 2 =
          (1 + lam ^ 2) - 2 * lam * ((b + a) / (b - a)) + (4 * lam / (b - a)) * x := by
      field_simp [ne_of_gt hba]; ring
    rw [hsplit, h2lam]
    ring
  set tPoly : ℝ[X] := Polynomial.C ((b + a) / (b - a)) - Polynomial.C (2 / (b - a)) * X
  have htPoly_eval : ∀ x : ℝ, tPoly.eval x = ((b + a) - 2 * x) / (b - a) := by
    intro x; simp [tPoly, div_eq_mul_inv]; ring
  have htPoly_natDeg : tPoly.natDegree ≤ 1 := by
    dsimp [tPoly]
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
  set Q : ℝ[X] :=
    T ℝ ((m + 1 : ℕ) : ℤ) - Polynomial.C (2 * lam) * T ℝ (m : ℤ) +
      Polynomial.C (lam ^ 2) * T ℝ ((m : ℤ) - 1)
  have hQ_eval : ∀ t : ℝ,
      Q.eval t = (T ℝ ((m + 1 : ℕ) : ℤ)).eval t -
        2 * lam * (T ℝ (m : ℤ)).eval t +
        lam ^ 2 * (T ℝ ((m : ℤ) - 1)).eval t := by
    intro t; simp [Q]
  have hQ_natDeg : Q.natDegree ≤ m + 1 := by
    dsimp [Q]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [natDegree_T]; exact le_rfl
      · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [natDegree_T]; simp
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [natDegree_T]
      omega
  set t0 := (b + a) / (b - a)
  have ht0_eq : tPoly.eval 0 = t0 := by
    rw [htPoly_eval]; simp [t0]
  have hQ0_formula :
      Q.eval t0 = ((1 - lam ^ 2) ^ 2 / 2) * lam⁻¹ ^ (m + 1) := by
    have ht0_pos : t0 = (lam + lam⁻¹) / 2 := hlam_sum.symm
    have h1inv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne
    cases m with
    | zero =>
      have hTm1 : T ℝ (((0 : ℕ) : ℤ) - 1) = X := by
        norm_num [Polynomial.Chebyshev.T_neg_one]
      rw [hQ_eval, hTm1, ht0_pos]
      simp only [Nat.zero_add, Nat.cast_one, T_one, Nat.cast_zero, T_zero, eval_X, eval_one,
        pow_one]
      field_simp [hlam_ne]
      ring
    | succ k =>
      have hk_sub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [hQ_eval, hk_sub, ht0_pos,
        chebyshevT_eval_half_add_inv (k + 2) hlam_ne,
        chebyshevT_eval_half_add_inv (k + 1) hlam_ne,
        chebyshevT_eval_half_add_inv k hlam_ne]
      have hpow1 : lam * lam ^ (k + 1) = lam ^ (k + 2) := by rw [← pow_succ']
      have hpow2 : lam ^ 2 * lam ^ k = lam ^ (k + 2) := by
        calc
          lam ^ 2 * lam ^ k = lam * (lam * lam ^ k) := by ring
          _ = lam * lam ^ (k + 1) := by rw [← pow_succ']
          _ = lam ^ (k + 2) := hpow1
      have hinv1 : lam * lam⁻¹ ^ (k + 1) = lam⁻¹ ^ (k + 2) * lam ^ 2 := by
        calc
          lam * lam⁻¹ ^ (k + 1) = (lam * lam⁻¹) * (lam * lam⁻¹ ^ (k + 1)) := by rw [h1inv, one_mul]
          _ = (lam⁻¹ * lam⁻¹ ^ (k + 1)) * lam ^ 2 := by ring
          _ = lam⁻¹ ^ (k + 2) * lam ^ 2 := by rw [← pow_succ']
      have hinv2 : lam ^ 2 * lam⁻¹ ^ k = lam⁻¹ ^ (k + 2) * lam ^ 4 := by
        calc
          lam ^ 2 * lam⁻¹ ^ k = lam * (lam * lam⁻¹ ^ k) := by ring
          _ = lam * (lam⁻¹ ^ (k + 1) * lam ^ 2) := by
              have : lam * lam⁻¹ ^ k = lam⁻¹ ^ (k + 1) * lam ^ 2 := by
                calc
                  lam * lam⁻¹ ^ k = (lam * lam⁻¹) * (lam * lam⁻¹ ^ k) := by rw [h1inv, one_mul]
                  _ = (lam⁻¹ * lam⁻¹ ^ k) * lam ^ 2 := by ring
                  _ = lam⁻¹ ^ (k + 1) * lam ^ 2 := by rw [← pow_succ']
              rw [this]
          _ = (lam * lam⁻¹ ^ (k + 1)) * lam ^ 2 := by ring
          _ = (lam⁻¹ ^ (k + 2) * lam ^ 2) * lam ^ 2 := by rw [hinv1]
          _ = lam⁻¹ ^ (k + 2) * lam ^ 4 := by ring
      calc
        (lam ^ (k + 2) + lam⁻¹ ^ (k + 2)) / 2 -
            2 * lam * ((lam ^ (k + 1) + lam⁻¹ ^ (k + 1)) / 2) +
            lam ^ 2 * ((lam ^ k + lam⁻¹ ^ k) / 2)
            = ((lam ^ (k + 2) - 2 * (lam * lam ^ (k + 1)) + lam ^ 2 * lam ^ k) +
                (lam⁻¹ ^ (k + 2) - 2 * (lam * lam⁻¹ ^ (k + 1)) + lam ^ 2 * lam⁻¹ ^ k)) / 2 := by
              ring
        _ = ((lam ^ (k + 2) - 2 * lam ^ (k + 2) + lam ^ (k + 2)) +
              (lam⁻¹ ^ (k + 2) - 2 * (lam⁻¹ ^ (k + 2) * lam ^ 2) +
                lam⁻¹ ^ (k + 2) * lam ^ 4)) / 2 := by
              rw [hpow1, hpow2, hinv1, hinv2]
        _ = ((1 - lam ^ 2) ^ 2 / 2) * lam⁻¹ ^ (k + 2) := by ring
  have h1mlam2 : 0 < 1 - lam ^ 2 := by nlinarith
  have hQ0_pos_val : 0 < Q.eval t0 := by
    rw [hQ0_formula]; positivity
  have hQ0_abs : |Q.eval t0| = ((1 - lam ^ 2) ^ 2 / 2) * lam⁻¹ ^ (m + 1) := by
    rw [abs_of_pos hQ0_pos_val, hQ0_formula]
  have hQ0_ne : Q.eval t0 ≠ 0 := ne_of_gt hQ0_pos_val
  set R : ℝ[X] := 1 - Polynomial.C ((Q.eval t0)⁻¹) * Q.comp tPoly
  set p : ℝ[X] := R.divX
  refine ⟨p, ?_, ?_⟩
  · have hR_natDeg : R.natDegree ≤ m + 1 := by
      dsimp [R]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans Polynomial.natDegree_comp_le ?_
      calc
        Q.natDegree * tPoly.natDegree ≤ (m + 1) * 1 := Nat.mul_le_mul hQ_natDeg htPoly_natDeg
        _ = m + 1 := Nat.mul_one _
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    dsimp [p]
    rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR_natDeg (by omega))
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hR0 : R.eval 0 = 0 := by
      simp [R, ht0_eq, inv_mul_cancel₀ hQ0_ne]
    have hXp : X * p = R := by
      have hdiv := Polynomial.X_mul_divX_add R
      rw [Polynomial.coeff_zero_eq_eval_zero, hR0, map_zero, add_zero] at hdiv
      exact hdiv
    have h1xp : 1 - x * p.eval x = Q.eval (tPoly.eval x) / Q.eval t0 := by
      have hev := congrArg (fun q : ℝ[X] ↦ q.eval x) hXp
      simp only [eval_mul, eval_X, R, eval_sub, eval_one, eval_C, eval_comp] at hev
      linarith [div_eq_inv_mul (Q.eval (tPoly.eval x)) (Q.eval t0)]
    have htx_mem : tPoly.eval x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [htPoly_eval]
      constructor
      · rw [le_div_iff₀ hba]; linarith [hx.2]
      · rw [div_le_iff₀ hba]; linarith [hx.1]
    have hQ_num : |Q.eval (tPoly.eval x)| ≤ (4 * lam / (b - a)) * x := by
      rw [hQ_eval]
      refine le_trans (abs_chebyshevCombination_le_of_mem_Icc m htx_mem) ?_
      have haff := hlam_affine x
      rw [← htPoly_eval] at haff
      rw [haff]
    have hconst : (4 * lam / (b - a)) / (((1 - lam ^ 2) ^ 2 / 2) * lam⁻¹ ^ (m + 1)) =
        ((1 + sκ) ^ 2 / (2 * b)) * lam ^ (m + 1) := by
      have h1 : sκ + 1 ≠ 0 := by linarith
      have hsκ_ne : sκ ≠ 0 := ne_of_gt hsκ_pos
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hsm1 : sκ - 1 ≠ 0 := by linarith
      have hs2m1 : sκ ^ 2 - 1 ≠ 0 := by nlinarith
      have hba_eq : b - a = a * (sκ ^ 2 - 1) := by
        rw [hsκ_sq]; dsimp [κ]; field_simp [ha_ne]
      have hb_eq : b = a * sκ ^ 2 := by
        rw [hsκ_sq]; dsimp [κ]; field_simp [ha_ne]
      have hinv_pow : (lam⁻¹ ^ (m + 1))⁻¹ = lam ^ (m + 1) := by
        rw [← inv_pow, inv_inv]
      have hpref : (4 * lam / (b - a)) / ((1 - lam ^ 2) ^ 2 / 2) = (1 + sκ) ^ 2 / (2 * b) := by
        rw [hba_eq, hb_eq]
        dsimp [lam]
        have hsκ_inv : sκ * sκ⁻¹ = 1 := mul_inv_cancel₀ hsκ_ne
        field_simp [h1, hsκ_ne, ha_ne, hsm1, hs2m1]
        have hsq_inv : sκ ^ 2 * sκ⁻¹ ^ 2 = 1 := by
          calc
            sκ ^ 2 * sκ⁻¹ ^ 2 = (sκ * sκ⁻¹) ^ 2 := by ring
            _ = 1 := by rw [hsκ_inv, one_pow]
        linear_combination (sκ ^ 4 + 2 * sκ ^ 3 - 2 * sκ - 1) * hsq_inv
      calc
        (4 * lam / (b - a)) / (((1 - lam ^ 2) ^ 2 / 2) * lam⁻¹ ^ (m + 1))
            = ((4 * lam / (b - a)) / ((1 - lam ^ 2) ^ 2 / 2)) * (lam⁻¹ ^ (m + 1))⁻¹ := by
              rw [div_mul_eq_div_div, div_eq_mul_inv]
        _ = ((1 + sκ) ^ 2 / (2 * b)) * lam ^ (m + 1) := by rw [hpref, hinv_pow]
    have hx_sub : x⁻¹ - p.eval x = (1 - x * p.eval x) / x := by
      field_simp [ne_of_gt hx_pos]
    rw [hx_sub, abs_div, abs_of_pos hx_pos, h1xp, abs_div, hQ0_abs]
    have hnum_nonneg : 0 ≤ (4 * lam / (b - a)) * x := by positivity
    have hden_pos : 0 < ((1 - lam ^ 2) ^ 2 / 2) * lam⁻¹ ^ (m + 1) := by positivity
    refine le_trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hQ_num (le_of_lt hden_pos)) (le_of_lt hx_pos)) ?_
    have hcancel :
        ((4 * lam / (b - a)) * x / (((1 - lam ^ 2) ^ 2 / 2) * lam⁻¹ ^ (m + 1))) / x =
          (4 * lam / (b - a)) / (((1 - lam ^ 2) ^ 2 / 2) * lam⁻¹ ^ (m + 1)) := by
      field_simp [ne_of_gt hx_pos]
    rw [hcancel, hconst]

end ChebyshevApprox

section GraphSparsity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pow_entry_eq_zero_of_not_reachable {G : SimpleGraph V} {H : Matrix V V ℝ}
    (hsupp : ∀ u v : V, u ≠ v → ¬G.Adj u v → H u v = 0)
    (k : ℕ) {i j : V} (hreach : ¬G.Reachable i j) :
    (H ^ k) i j = 0 := by
  induction k generalizing i with
  | zero =>
    have hij : i ≠ j := fun h ↦ hreach (h ▸ SimpleGraph.Reachable.refl i)
    simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hiu : i = u
    · subst hiu; rw [ih hreach, mul_zero]
    · by_cases hadj : G.Adj i u
      · have hu_not : ¬G.Reachable u j :=
          fun hu ↦ hreach ((SimpleGraph.Adj.reachable hadj).trans hu)
        rw [ih hu_not, mul_zero]
      · rw [hsupp i u hiu hadj, zero_mul]

private lemma pow_entry_eq_zero_of_lt_dist {G : SimpleGraph V} {H : Matrix V V ℝ}
    (hsupp : ∀ u v : V, u ≠ v → ¬G.Adj u v → H u v = 0)
    (k : ℕ) {i j : V} (hreach : G.Reachable i j) (hk : k < G.dist i j) :
    (H ^ k) i j = 0 := by
  induction k generalizing i with
  | zero =>
    have hij : i ≠ j := by
      intro h; subst h; simp at hk
    simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hiu : i = u
    · subst hiu
      rw [ih hreach (Nat.lt_of_succ_lt hk), mul_zero]
    · by_cases hadj : G.Adj i u
      · have hureach : G.Reachable u j := (SimpleGraph.Adj.reachable hadj).symm.trans hreach
        have htri : G.dist i j ≤ 1 + G.dist u j := by
          have hle := (SimpleGraph.Adj.reachable hadj).dist_triangle_left j
          have hdist1 : G.dist i u ≤ 1 := by
            simpa using G.dist_le (SimpleGraph.Adj.toWalk hadj)
          omega
        have hk' : k < G.dist u j := by omega
        rw [ih hureach hk', mul_zero]
      · rw [hsupp i u hiu hadj, zero_mul]

private lemma aeval_entry_eq_zero_of_not_reachable {G : SimpleGraph V} {H : Matrix V V ℝ}
    (hsupp : ∀ u v : V, u ≠ v → ¬G.Adj u v → H u v = 0)
    (p : ℝ[X]) {i j : V} (hreach : ¬G.Reachable i j) :
    (Polynomial.aeval H p) i j = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul,
    pow_entry_eq_zero_of_not_reachable hsupp k hreach, mul_zero]

private lemma aeval_entry_eq_zero_of_natDegree_lt_dist {G : SimpleGraph V} {H : Matrix V V ℝ}
    (hsupp : ∀ u v : V, u ≠ v → ¬G.Adj u v → H u v = 0)
    (p : ℝ[X]) {i j : V} (hreach : G.Reachable i j) (hdeg : p.natDegree < G.dist i j) :
    (Polynomial.aeval H p) i j = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_lt : k < G.dist i j := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hk) hdeg
  rw [← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul,
    pow_entry_eq_zero_of_lt_dist hsupp k hreach hk_lt, mul_zero]

end GraphSparsity

section SpectralBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma abs_entry_sub_aeval_le_of_spectrum_Icc {H : Matrix V V ℝ}
    (hH : H.IsHermitian) {a b : ℝ} (ha : 0 < a)
    (hspec : ∀ k : V, hH.eigenvalues k ∈ Set.Icc a b)
    (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ x ∈ Set.Icc a b, |x⁻¹ - p.eval x| ≤ M)
    (i j : V) :
    |(H⁻¹ - Polynomial.aeval H p) i j| ≤ M := by
  let b := hH.eigenvectorBasis
  have hH_pos : H.PosDef := by
    rw [hH.posDef_iff_eigenvalues_pos]
    intro k; exact lt_of_lt_of_le ha (hspec k).1
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pos.isUnit
  have hinv_mul_H : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul _ hH_det
  have heig_vec : ∀ k : V, H *ᵥ (b k).ofLp = hH.eigenvalues k • (b k).ofLp :=
    hH.mulVec_eigenvectorBasis
  have hpow_vec : ∀ (m : ℕ) (k : V),
      (H ^ m) *ᵥ (b k).ofLp = (hH.eigenvalues k ^ m) • (b k).ofLp := by
    intro m k
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, heig_vec, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ']
  have haeval_vec : ∀ k : V,
      (Polynomial.aeval H p) *ᵥ (b k).ofLp = (p.eval (hH.eigenvalues k)) • (b k).ofLp := by
    intro k
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Matrix.sum_mulVec,
      Polynomial.eval_eq_sum_range, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Algebra.smul_def, Matrix.smul_mulVec, hpow_vec, smul_smul]
  have hinv_vec : ∀ k : V,
      H⁻¹ *ᵥ (b k).ofLp = ((hH.eigenvalues k)⁻¹) • (b k).ofLp := by
    intro k
    have hk_ne : hH.eigenvalues k ≠ 0 := ne_of_gt (lt_of_lt_of_le ha (hspec k).1)
    have h2 : H *ᵥ (((hH.eigenvalues k)⁻¹) • (b k).ofLp) = (b k).ofLp := by
      rw [Matrix.mulVec_smul, heig_vec, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
    calc
      H⁻¹ *ᵥ (b k).ofLp = H⁻¹ *ᵥ (H *ᵥ (((hH.eigenvalues k)⁻¹) • (b k).ofLp)) := by rw [h2]
      _ = (H⁻¹ * H) *ᵥ (((hH.eigenvalues k)⁻¹) • (b k).ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = ((hH.eigenvalues k)⁻¹) • (b k).ofLp := by rw [hinv_mul_H, Matrix.one_mulVec]
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single j 1)
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single i 1)
  have hy_repr : y = ∑ k : V, b.repr y k • b k := (b.sum_repr y).symm
  have hy_norm : ∑ k : V, (b.repr y k) ^ 2 = 1 := by
    have h := b.repr.norm_map y
    have hy1 : ‖y‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [y, Pi.single_apply]
    rw [hy1, EuclideanSpace.norm_eq] at h
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] using hsq
  have hx_norm : ∑ k : V, (b.repr x k) ^ 2 = 1 := by
    have h := b.repr.norm_map x
    have hx1 : ‖x‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x, Pi.single_apply]
    rw [hx1, EuclideanSpace.norm_eq] at h
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] using hsq
  have hentry : (H⁻¹ - Polynomial.aeval H p) i j =
      ∑ k : V,
        ((hH.eigenvalues k)⁻¹ - p.eval (hH.eigenvalues k)) * (b.repr x k) * (b.repr y k) := by
    have hsingle_j : (Pi.single j (1 : ℝ) : V → ℝ) = ∑ k : V, b.repr y k • (b k).ofLp := by
      have := congrArg WithLp.ofLp hy_repr
      simpa [y] using this
    have hmul : (H⁻¹ - Polynomial.aeval H p) *ᵥ Pi.single j 1 =
        ∑ k : V,
          (((hH.eigenvalues k)⁻¹ - p.eval (hH.eigenvalues k)) * b.repr y k) • (b k).ofLp := by
      rw [hsingle_j, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.sub_mulVec, hinv_vec, haeval_vec, ← sub_smul, smul_smul,
        mul_comm]
    have hcoord : ((H⁻¹ - Polynomial.aeval H p) *ᵥ Pi.single j 1) i =
        (H⁻¹ - Polynomial.aeval H p) i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hcoord, hmul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have hrepr_x : b.repr x k = (b k).ofLp i := by
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [x, dotProduct, Pi.single_apply]
    rw [hrepr_x]
    ring
  rw [hentry]
  calc
    |∑ k : V, ((hH.eigenvalues k)⁻¹ - p.eval (hH.eigenvalues k)) * b.repr x k * b.repr y k|
        ≤ ∑ k : V, |((hH.eigenvalues k)⁻¹ - p.eval (hH.eigenvalues k)) * b.repr x k * b.repr y k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : V, M * (|b.repr x k| * |b.repr y k|) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hk_bound := hp (hH.eigenvalues k) (hspec k)
        have hnonneg : 0 ≤ |b.repr x k| * |b.repr y k| := by positivity
        nlinarith
    _ = M * ∑ k : V, |b.repr x k| * |b.repr y k| := by rw [← Finset.mul_sum]
    _ ≤ M * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        have hsum_sq : ∑ k : V, (|b.repr x k| - |b.repr y k|) ^ 2 ≥ 0 :=
          Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        have hexp : ∑ k : V, (|b.repr x k| - |b.repr y k|) ^ 2 =
            ∑ k : V, (b.repr x k) ^ 2 + ∑ k : V, (b.repr y k) ^ 2 -
              2 * ∑ k : V, |b.repr x k| * |b.repr y k| := by
          have hterm : ∀ k : V, (|b.repr x k| - |b.repr y k|) ^ 2 =
              (b.repr x k) ^ 2 + (b.repr y k) ^ 2 - 2 * (|b.repr x k| * |b.repr y k|) := by
            intro k
            have hsqx : |b.repr x k| ^ 2 = (b.repr x k) ^ 2 := sq_abs _
            have hsqy : |b.repr y k| ^ 2 = (b.repr y k) ^ 2 := sq_abs _
            linear_combination hsqx + hsqy
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        linarith
    _ = M := mul_one M

private lemma inv_eq_inv_smul_one_of_eigenvalues_eq {H : Matrix V V ℝ}
    (hH : H.IsHermitian) {a : ℝ} (ha : a ≠ 0)
    (heig_eq : ∀ k : V, hH.eigenvalues k = a) :
    H⁻¹ = a⁻¹ • 1 := by
  have hH_eq : H = a • 1 := by
    ext u v
    have hcol : (H - a • 1) *ᵥ Pi.single v 1 = 0 := by
      let y : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single v 1)
      let eig := hH.eigenvectorBasis
      have hy : (Pi.single v (1 : ℝ) : V → ℝ) = ∑ k : V, eig.repr y k • (eig k).ofLp := by
        simpa [y] using congrArg WithLp.ofLp (eig.sum_repr y).symm
      rw [hy, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have heig : H *ᵥ (eig k).ofLp = a • (eig k).ofLp := by
        rw [← heig_eq k]; exact hH.mulVec_eigenvectorBasis k
      rw [Matrix.mulVec_smul, Matrix.sub_mulVec, heig, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_self, smul_zero]
    have := congrFun hcol u
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, sub_eq_zero] using this
  refine Matrix.inv_eq_right_inv ?_
  rw [hH_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ ha, one_smul]

end SpectralBounds

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Vanishing of inverse entries across disconnected graph components**: if `H` is a real
symmetric positive definite matrix supported on a simple graph `G` and `i`, `j` are not
reachable from each other in `G`, then `(H⁻¹) i j = 0`. -/
theorem IsHermitian.inv_entry_eq_zero_of_not_reachable {H : Matrix V V ℝ}
    (hH : H.IsHermitian) {a b : ℝ} (ha : 0 < a)
    (hspec : ∀ k : V, hH.eigenvalues k ∈ Set.Icc a b)
    {G : SimpleGraph V} (hsupp : ∀ u v : V, u ≠ v → ¬G.Adj u v → H u v = 0)
    {i j : V} (hreach : ¬G.Reachable i j) :
    H⁻¹ i j = 0 := by
  have hab : a ≤ b := le_trans (hspec i).1 (hspec i).2
  by_cases heq : a = b
  · subst heq
    have hH_inv : H⁻¹ = a⁻¹ • 1 :=
      inv_eq_inv_smul_one_of_eigenvalues_eq hH (ne_of_gt ha) fun k ↦
        le_antisymm (hspec k).2 (hspec k).1
    have hij : i ≠ j := fun h ↦ hreach (h ▸ SimpleGraph.Reachable.refl i)
    simp [hH_inv, hij]
  · have hab_lt : a < b := lt_of_le_of_ne hab heq
    have hb : 0 < b := lt_trans ha hab_lt
    set lam := (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)
    set C0 := (1 + Real.sqrt (b / a)) ^ 2 / (2 * b)
    have hC0_nonneg : 0 ≤ C0 := by positivity
    have htends : Filter.Tendsto
        (fun m : ℕ ↦ C0 * lam ^ (m + 1)) Filter.atTop (nhds 0) := by
      have hκ1 : 1 < b / a := (one_lt_div ha).mpr hab_lt
      have hs1 : 1 < Real.sqrt (b / a) := Real.lt_sqrt_of_sq_lt (by simpa using hκ1)
      have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
      have hlam_lt1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hpow : Filter.Tendsto (fun m : ℕ ↦ lam ^ (m + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hlam_pos) hlam_lt1).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa using hpow.const_mul C0
    have hall : ∀ m : ℕ, |H⁻¹ i j| ≤ C0 * lam ^ (m + 1) := by
      intro m
      obtain ⟨pm, _, hpm⟩ := exists_chebyshev_inv_approx m ha hab_lt
      have hMm : 0 ≤ C0 * lam ^ (m + 1) := by
        have hκ1 : 1 < b / a := (one_lt_div ha).mpr hab_lt
        have hs1 : 1 < Real.sqrt (b / a) := Real.lt_sqrt_of_sq_lt (by simpa using hκ1)
        have hlam_nonneg : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        positivity
      have hb_m := abs_entry_sub_aeval_le_of_spectrum_Icc hH ha hspec pm hMm hpm i j
      rwa [Matrix.sub_apply, aeval_entry_eq_zero_of_not_reachable hsupp pm hreach, sub_zero] at hb_m
    have hle0 : |H⁻¹ i j| ≤ 0 := ge_of_tendsto' htends hall
    exact abs_nonpos_iff.mp hle0

/-- **Demko–Moss–Smith exponential off-diagonal decay (1984)**: if `H` is a real symmetric
positive definite matrix with spectrum contained in `[a, b]` (`0 < a ≤ b`) supported on a simple
graph `G`, then for any two distinct reachable vertices `i ≠ j`,
`|(H⁻¹) i j| ≤ ((1 + √(b / a)) ^ 2 / (2 * b)) * λ ^ (G.dist i j)`, where
`λ = (√(b / a) - 1) / (√(b / a) + 1)`. -/
theorem IsHermitian.abs_inv_entry_le_decay_of_ne {H : Matrix V V ℝ}
    (hH : H.IsHermitian) {a b : ℝ} (ha : 0 < a)
    (hspec : ∀ k : V, hH.eigenvalues k ∈ Set.Icc a b)
    {G : SimpleGraph V} (hsupp : ∀ u v : V, u ≠ v → ¬G.Adj u v → H u v = 0)
    {i j : V} (hreach : G.Reachable i j) (hij : i ≠ j) :
    |H⁻¹ i j| ≤
      ((1 + Real.sqrt (b / a)) ^ 2 / (2 * b)) *
        ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ (G.dist i j) := by
  have hab : a ≤ b := le_trans (hspec i).1 (hspec i).2
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hd_pos : 0 < G.dist i j := Nat.pos_of_ne_zero fun h ↦ hij (hreach.dist_eq_zero_iff.mp h)
  set d := G.dist i j
  set lam := (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)
  have hlam_nonneg : 0 ≤ lam := by
    have hκ1 : 1 ≤ b / a := (one_le_div ha).mpr hab
    have hs1 : 1 ≤ Real.sqrt (b / a) := Real.one_le_sqrt.mpr hκ1
    exact div_nonneg (by linarith) (by linarith)
  by_cases heq : a = b
  · subst heq
    have hlam0 : lam = 0 := by simp [lam, div_self (ne_of_gt ha)]
    have hpow0 : lam ^ d = 0 := by rw [hlam0]; exact zero_pow (Nat.ne_of_gt hd_pos)
    rw [hpow0, mul_zero]
    have hH_inv : H⁻¹ = a⁻¹ • 1 :=
      inv_eq_inv_smul_one_of_eigenvalues_eq hH (ne_of_gt ha) fun k ↦
        le_antisymm (hspec k).2 (hspec k).1
    simp [hH_inv, hij]
  · have hab_lt : a < b := lt_of_le_of_ne hab heq
    set m := d - 1
    have hm1 : m + 1 = d := Nat.sub_add_cancel hd_pos
    obtain ⟨p, hp_deg, hp⟩ := exists_chebyshev_inv_approx m ha hab_lt
    have hM : 0 ≤ ((1 + Real.sqrt (b / a)) ^ 2 / (2 * b)) * lam ^ (m + 1) := by positivity
    have hbound := abs_entry_sub_aeval_le_of_spectrum_Icc hH ha hspec p hM hp i j
    have hdeg_lt : p.natDegree < d := lt_of_le_of_lt hp_deg (Nat.sub_lt hd_pos Nat.zero_lt_one)
    rw [Matrix.sub_apply, aeval_entry_eq_zero_of_natDegree_lt_dist hsupp p hreach hdeg_lt,
      sub_zero, hm1] at hbound
    exact hbound

/-- **Demko–Moss–Smith uniform entry decay (1984, Theorem 2.4)**: for a real symmetric positive
definite matrix `H` with eigenvalues in `[a, b]` (`0 < a ≤ b`) supported on a simple graph `G`,
every reachable pair `(i, j)` satisfies
`|(H⁻¹) i j| ≤ max (1 / a) ((1 + √(b / a)) ^ 2 / (2 * b)) * λ ^ (G.dist i j)`. -/
theorem IsHermitian.abs_inv_entry_le_decay {H : Matrix V V ℝ}
    (hH : H.IsHermitian) {a b : ℝ} (ha : 0 < a)
    (hspec : ∀ k : V, hH.eigenvalues k ∈ Set.Icc a b)
    {G : SimpleGraph V} (hsupp : ∀ u v : V, u ≠ v → ¬G.Adj u v → H u v = 0)
    {i j : V} (hreach : G.Reachable i j) :
    |H⁻¹ i j| ≤
      max (1 / a) ((1 + Real.sqrt (b / a)) ^ 2 / (2 * b)) *
        ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ (G.dist i j) := by
  have hab : a ≤ b := le_trans (hspec i).1 (hspec i).2
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set lam := (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)
  have hlam_nonneg : 0 ≤ lam := by
    have hκ1 : 1 ≤ b / a := (one_le_div ha).mpr hab
    have hs1 : 1 ≤ Real.sqrt (b / a) := Real.one_le_sqrt.mpr hκ1
    exact div_nonneg (by linarith) (by linarith)
  by_cases hij : i = j
  · subst hij
    simp only [SimpleGraph.dist_self, pow_zero, mul_one]
    have h0 : |H⁻¹ i i - (0 : ℝ[X]).eval 0| ≤ 1 / a := by
      have hp0 : ∀ x ∈ Set.Icc a b, |x⁻¹ - (0 : ℝ[X]).eval x| ≤ 1 / a := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
        simp only [Polynomial.eval_zero, sub_zero, abs_of_pos (inv_pos.mpr hx_pos)]
        rw [one_div]
        exact inv_anti₀ ha hx.1
      simpa using abs_entry_sub_aeval_le_of_spectrum_Icc hH ha hspec 0 (by positivity) hp0 i i
    simp only [Polynomial.eval_zero, sub_zero] at h0
    exact le_trans h0 (le_max_left _ _)
  · refine le_trans (hH.abs_inv_entry_le_decay_of_ne ha hspec hsupp hreach hij) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlam_nonneg _)

end MainTheorems

end Matrix
