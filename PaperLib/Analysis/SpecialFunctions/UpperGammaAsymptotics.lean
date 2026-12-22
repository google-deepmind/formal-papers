module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Asymptotics and Chernoff Bounds for Regularized Upper Incomplete Gamma Functions

This module develops shape-parameter monotonicity, median lower bounds, sub-Gaussian and
right-tail Chernoff bounds, and the central-limit complementary-error-function lower bound for the
integer-shape regularized upper incomplete Gamma function
`Real.regularizedUpperGamma (n + 1 : ℕ) x` ($Q(n + 1, x)$).

## Main declarations

* `Real.monotone_regularizedUpperGamma_nat_left`: for fixed `x ≥ 0`, `k ↦ Q(k + 1, x)` is monotone
  in `k : ℕ`.
* `Real.half_lt_regularizedUpperGamma_self`: strict median lower bound `1 / 2 < Q(n + 1, n)` for
  all `n : ℕ`.
* `Real.one_sub_regularizedUpperGamma_le_exp_sq_div`, `Real.one_sub_regularizedUpperGamma_le_exp`,
  `Real.one_sub_regularizedUpperGamma_le_exp_of_le`,
  `Real.tendstoUniformlyOn_regularizedUpperGamma_nat_left`: sub-Gaussian lower-tail Chernoff
  estimates to the left of `n` and uniform convergence of `Q(n + 1, x)` to `1` on `[0, R]`.
* `Real.regularizedUpperGamma_add_sqrt_mul_le_exp`, `Real.exists_tau_regularizedUpperGamma_lt`:
  right-tail exponential Chernoff bound `Q(n + 1, n + √n * τ) ≤ exp (-τ ^ 2 / 4)` for
  `0 ≤ τ ≤ √n` and arbitrarily small tail threshold.
* `Real.quarter_erfc_le_regularizedUpperGamma`, `Real.erfc_mul_le_regularizedUpperGamma`:
  uniform complementary-error-function lower bound `(1 / 4) * erfc (τ / √2) ≤ Q(n + 1, n + √n * τ)`.
* `Real.regularizedUpperGamma_one_one_eq`, `Real.regularizedUpperGamma_two_one_eq`,
  `Real.regularizedUpperGamma_three_two_eq`, `Real.regularizedUpperGamma_one_one_lt_two_one`,
  `Real.regularizedUpperGamma_two_one_lt_three_one`,
  `Real.regularizedUpperGamma_add_sqrt_mul_lt_quarter_erf_witness`: concrete evaluations at
  `n = 0, 1, 2` and a sharpness counterexample showing `TauCeti.Real.erfc` cannot be replaced by
  `TauCeti.Real.erf` in the asymptotic lower bound.

## References

* Karlheinz Gröchenig, Joaquim Ortega-Cerdà, *Marcinkiewicz-Zygmund Inequalities for Polynomials
  in Fock Space*, arXiv:2109.11825 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Integer-shape monotonicity -/

/-- For every fixed `x ≥ 0`, `k ↦ Real.regularizedUpperGamma (k + 1 : ℕ) x` is monotone in
`k : ℕ`. -/
theorem monotone_regularizedUpperGamma_nat_left {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun k : ℕ ↦ regularizedUpperGamma (k + 1 : ℕ) x) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
  have hrec := regularizedUpperGamma_add_one hk hx
  have hcast : (((k + 1) + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have hG : 0 < Gamma (((k + 1 : ℕ) : ℝ) + 1) := Gamma_pos_of_pos (by positivity)
  have hterm : 0 ≤ x ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-x) / Gamma (((k + 1 : ℕ) : ℝ) + 1) :=
    div_nonneg (mul_nonneg (rpow_nonneg hx _) (exp_nonneg _)) hG.le
  rw [hcast, hrec]
  linarith

/-! ### Median lower bound `1 / 2 < Q(n + 1, n)` -/

private lemma two_mul_le_log_one_add_sub_log_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    2 * s ≤ Real.log (1 + s) - Real.log (1 - s) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt g (1 / (1 + t) - (-1) / (1 - t) - 2) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log (by linarith [ht.1] : (1 + t) ≠ 0)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log (by linarith [ht.2] : (1 - t) ≠ 0)
    have h3 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact (h1.sub h2).sub h3
  have hmono : MonotoneOn g (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Ioo_subset_Ico_self (by rwa [interior_Ico] at ht))).differentiableAt
        |>.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    rw [(hderiv t (Ioo_subset_Ico_self ht)).deriv]
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hrew : 1 / (1 + t) - (-1) / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
      field_simp [h1p.ne', h1m.ne']
      ring
    rw [hrew]
    positivity
  have h0 : g 0 ≤ g s := hmono (left_mem_Ico.2 zero_lt_one) ⟨hs0, hs1⟩ hs0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma one_sub_mul_exp_le_one_add_mul_exp_neg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (1 - s) * Real.exp s ≤ (1 + s) * Real.exp (-s) := by
  have hlog := two_mul_le_log_one_add_sub_log_one_sub hs0 hs1
  have hexp : Real.exp (2 * s) ≤ Real.exp (Real.log (1 + s) - Real.log (1 - s)) :=
    exp_le_exp.2 hlog
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  rw [exp_sub, exp_log h1p, exp_log h1m] at hexp
  have hmul : Real.exp (2 * s) * ((1 - s) * Real.exp (-s)) ≤
      (1 + s) / (1 - s) * ((1 - s) * Real.exp (-s)) :=
    mul_le_mul_of_nonneg_right hexp (mul_nonneg h1m.le (exp_nonneg _))
  have hlhs : Real.exp (2 * s) * ((1 - s) * Real.exp (-s)) = (1 - s) * Real.exp s := by
    rw [mul_left_comm, ← exp_add, show 2 * s + -s = s by ring]
  have hrhs : (1 + s) / (1 - s) * ((1 - s) * Real.exp (-s)) = (1 + s) * Real.exp (-s) := by
    field_simp [h1m.ne']
  linarith

private lemma sub_pow_mul_exp_neg_le_add_pow_mul_exp_neg {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu0 : 0 ≤ u) (hun : u ≤ n) :
    ((n : ℝ) - u) ^ n * Real.exp (-((n : ℝ) - u)) ≤
      ((n : ℝ) + u) ^ n * Real.exp (-((n : ℝ) + u)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rcases eq_or_lt_of_le hun with rfl | hult
  · rw [sub_self, zero_pow (Nat.ne_of_gt hn), zero_mul]
    positivity
  · have hs0 : 0 ≤ u / (n : ℝ) := div_nonneg hu0 hn_pos.le
    have hs1 : u / (n : ℝ) < 1 := (div_lt_one hn_pos).2 hult
    have hbase := one_sub_mul_exp_le_one_add_mul_exp_neg hs0 hs1
    have hpow : ((1 - u / (n : ℝ)) * Real.exp (u / (n : ℝ))) ^ n ≤
        ((1 + u / (n : ℝ)) * Real.exp (-(u / (n : ℝ)))) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (exp_nonneg _)) hbase n
    rw [mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul,
      mul_div_cancel₀ u hn_pos.ne', mul_neg, mul_div_cancel₀ u hn_pos.ne'] at hpow
    have hscale := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (pow_nonneg hn_pos.le n) (exp_nonneg (- (n : ℝ))))
    have hlhs : (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
        ((1 - u / (n : ℝ)) ^ n * Real.exp u) =
        ((n : ℝ) - u) ^ n * Real.exp (-((n : ℝ) - u)) := by
      have hpow1 : (n : ℝ) ^ n * (1 - u / (n : ℝ)) ^ n = ((n : ℝ) - u) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [hn_pos.ne']
      have hexp1 : Real.exp (-(n : ℝ)) * Real.exp u = Real.exp (-((n : ℝ) - u)) := by
        rw [← exp_add]; congr 1; ring
      calc
        (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * ((1 - u / (n : ℝ)) ^ n * Real.exp u) =
            ((n : ℝ) ^ n * (1 - u / (n : ℝ)) ^ n) * (Real.exp (-(n : ℝ)) * Real.exp u) := by
          ring
        _ = ((n : ℝ) - u) ^ n * Real.exp (-((n : ℝ) - u)) := by rw [hpow1, hexp1]
    have hrhs : (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
        ((1 + u / (n : ℝ)) ^ n * Real.exp (-u)) =
        ((n : ℝ) + u) ^ n * Real.exp (-((n : ℝ) + u)) := by
      have hpow2 : (n : ℝ) ^ n * (1 + u / (n : ℝ)) ^ n = ((n : ℝ) + u) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [hn_pos.ne']
      have hexp2 : Real.exp (-(n : ℝ)) * Real.exp (-u) = Real.exp (-((n : ℝ) + u)) := by
        rw [← exp_add]; congr 1; ring
      calc
        (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * ((1 + u / (n : ℝ)) ^ n * Real.exp (-u)) =
            ((n : ℝ) ^ n * (1 + u / (n : ℝ)) ^ n) * (Real.exp (-(n : ℝ)) * Real.exp (-u)) := by
          ring
        _ = ((n : ℝ) + u) ^ n * Real.exp (-((n : ℝ) + u)) := by rw [hpow2, hexp2]
    linarith

/-- Strict median lower bound: for every `n : ℕ`,
`(1 / 2 : ℝ) < regularizedUpperGamma (n + 1 : ℕ) n`. -/
theorem half_lt_regularizedUpperGamma_self (n : ℕ) :
    (1 / 2 : ℝ) < regularizedUpperGamma (n + 1 : ℕ) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, Nat.cast_one, regularizedUpperGamma_zero_right zero_lt_one]
    norm_num
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hs_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    have hexp_shift : ∀ t : ℝ, t ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-t) =
        t ^ n * Real.exp (-t) := fun t ↦ by
      rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, rpow_natCast]
    have hlow_eq : TauCeti.lowerIncompleteGamma (n + 1 : ℕ) n =
        ∫ u in (0 : ℝ)..n, ((n : ℝ) - u) ^ n * Real.exp (-((n : ℝ) - u)) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral hn_pos.le]
      simp_rw [hexp_shift]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (n : ℝ) (a := (0 : ℝ)) (b := (n : ℝ))
      simpa only [sub_self, sub_zero] using hsub.symm
    have hup_split : upperIncompleteGamma (n + 1 : ℕ) n =
        (∫ t in (n : ℝ)..(2 * n), t ^ n * Real.exp (-t)) +
          upperIncompleteGamma (n + 1 : ℕ) (2 * n) := by
      rw [upperIncompleteGamma_eq_integral hn_pos.le,
        upperIncompleteGamma_eq_integral (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
      have hint := integrableOn_rpow_mul_exp_neg_Ioi (s := ((n + 1 : ℕ) : ℝ)) hn_pos
      have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self)
        (hint.mono_set (Ioi_subset_Ioi (by linarith : (n : ℝ) ≤ 2 * (n : ℝ))))
      rw [Ioc_union_Ioi_eq_Ioi (by linarith : (n : ℝ) ≤ 2 * (n : ℝ))] at hu
      rw [hu, intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ 2 * (n : ℝ))]
      simp_rw [hexp_shift]
    have hint_mid : ∫ t in (n : ℝ)..(2 * n), t ^ n * Real.exp (-t) =
        ∫ u in (0 : ℝ)..n, ((n : ℝ) + u) ^ n * Real.exp (-((n : ℝ) + u)) := by
      have hadd := intervalIntegral.integral_comp_add_left
        (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (n : ℝ) (a := (0 : ℝ)) (b := (n : ℝ))
      simpa only [add_zero, show (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) by ring] using hadd.symm
    have hle_int : ∫ u in (0 : ℝ)..n, ((n : ℝ) - u) ^ n * Real.exp (-((n : ℝ) - u)) ≤
        ∫ u in (0 : ℝ)..n, ((n : ℝ) + u) ^ n * Real.exp (-((n : ℝ) + u)) := by
      refine intervalIntegral.integral_mono_on hn_pos.le
        ((by fun_prop : Continuous fun u : ℝ ↦
          ((n : ℝ) - u) ^ n * Real.exp (-((n : ℝ) - u))).intervalIntegrable 0 n)
        ((by fun_prop : Continuous fun u : ℝ ↦
          ((n : ℝ) + u) ^ n * Real.exp (-((n : ℝ) + u))).intervalIntegrable 0 n)
        fun u hu ↦ sub_pow_mul_exp_neg_le_add_pow_mul_exp_neg hn hu.1 hu.2
    have htail_pos : 0 < upperIncompleteGamma (n + 1 : ℕ) (2 * n) :=
      upperIncompleteGamma_pos hs_pos (2 * n)
    have hlt_gamma : TauCeti.lowerIncompleteGamma (n + 1 : ℕ) n <
        upperIncompleteGamma (n + 1 : ℕ) n := by
      linarith [hlow_eq, hup_split, hint_mid, hle_int, htail_pos]
    have hsum : TauCeti.lowerIncompleteGamma (n + 1 : ℕ) n +
        upperIncompleteGamma (n + 1 : ℕ) n = Gamma ((n + 1 : ℕ) : ℝ) :=
      lowerIncompleteGamma_add_upperIncompleteGamma hs_pos n
    have hG_pos : 0 < Gamma ((n + 1 : ℕ) : ℝ) := Gamma_pos_of_pos hs_pos
    rw [regularizedUpperGamma_of_pos_left hs_pos, lt_div_iff₀ hG_pos]
    linarith

/-! ### Sub-Gaussian lower-tail Chernoff bounds -/

private lemma log_one_sub_add_le_neg_sq_div_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) + u ≤ -(u ^ 2 / 2) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt h (-1 / (1 - t) + 1 + t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log (by linarith [ht.2] : (1 - t) ≠ 0)
    have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const 2
      simpa using hp
    exact (h1.add (hasDerivAt_id t)).add h2
  have hanti : AntitoneOn h (Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Ioo_subset_Ico_self (by rwa [interior_Ico] at ht))).differentiableAt
        |>.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    rw [(hderiv t (Ioo_subset_Ico_self ht)).deriv]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hrew : -1 / (1 - t) + 1 + t = -(t ^ 2 / (1 - t)) := by
      field_simp [h1m.ne']
      ring
    rw [hrew]
    exact neg_nonpos.2 (div_nonneg (sq_nonneg t) h1m.le)
  have hu_le : h u ≤ h 0 := hanti (left_mem_Ico.2 zero_lt_one) ⟨hu0, hu1⟩ hu0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at hu_le
  dsimp [h] at hu_le
  linarith

private lemma one_sub_regularizedUpperGamma_eq_tsum (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - regularizedUpperGamma (n + 1 : ℕ) x =
      Real.exp (-x) * ∑' j : ℕ, x ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) := by
  rw [regularizedUpperGamma_natCast (Nat.succ_ne_zero n) hx]
  have hsum : Summable (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hexp : Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
  rw [← hexp] at hsplit
  have hdiff : ∑' j : ℕ, x ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) =
      Real.exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
    linarith
  rw [hdiff, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Sub-Gaussian lower-tail Chernoff bound left of `n`: for all `n : ℕ` and `x ≤ n`,
`1 - Q(n + 1, x) ≤ (1 / 2) * exp (-((n - x) ^ 2) / (2 * n))`. -/
theorem one_sub_regularizedUpperGamma_le_exp_sq_div {n : ℕ} {x : ℝ} (hx : x ≤ n) :
    1 - regularizedUpperGamma (n + 1 : ℕ) x ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) - x) ^ 2 / (2 * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 : x ≤ 0 := by simpa using hx
    rw [Nat.cast_zero, zero_add, Nat.cast_one,
      regularizedUpperGamma_of_nonpos_right zero_lt_one hx0, sub_self]
    positivity
  rcases le_or_gt x 0 with hx0 | hx0
  · have hs_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    rw [regularizedUpperGamma_of_nonpos_right hs_pos hx0, sub_self]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hxn_nonneg : 0 ≤ x / (n : ℝ) := div_nonneg hx0.le hn_pos.le
    have hxn_le_one : x / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hx
    have hterm : ∀ j : ℕ,
        x ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) ≤
          (x / (n : ℝ)) ^ n * ((n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) := by
      intro j
      have hpow : (x / (n : ℝ)) ^ (j + (n + 1)) ≤ (x / (n : ℝ)) ^ n :=
        pow_le_pow_of_le_one hxn_nonneg hxn_le_one (Nat.le_add_left n j |>.trans (Nat.le_succ _))
      have hfac_pos : (0 : ℝ) < ((j + (n + 1)).factorial : ℝ) :=
        Nat.cast_pos.2 (Nat.factorial_pos _)
      have hlhs : x ^ (j + (n + 1)) = (x / (n : ℝ)) ^ (j + (n + 1)) * (n : ℝ) ^ (j + (n + 1)) := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn_pos.ne')]
      calc
        x ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) =
            (x / (n : ℝ)) ^ (j + (n + 1)) *
              ((n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) := by
          rw [hlhs, mul_div_assoc]
        _ ≤ (x / (n : ℝ)) ^ n * ((n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
    have hsum_x : Summable (fun j : ℕ ↦ x ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) :=
      (summable_nat_add_iff (n + 1)).2 (Real.summable_pow_div_factorial x)
    have hsum_n : Summable
        (fun j : ℕ ↦ (x / (n : ℝ)) ^ n *
          ((n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ))) :=
      ((summable_nat_add_iff (n + 1)).2 (Real.summable_pow_div_factorial n)).mul_left _
    have htsum : ∑' j : ℕ, x ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) ≤
        (x / (n : ℝ)) ^ n *
          ∑' j : ℕ, (n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) :=
      (hsum_x.tsum_le_tsum hterm hsum_n).trans_eq (tsum_mul_left)
    have hmul := mul_le_mul_of_nonneg_left htsum (exp_nonneg (-x))
    rw [← one_sub_regularizedUpperGamma_eq_tsum n hx0.le] at hmul
    have hsplit_exp : Real.exp (-x) * ((x / (n : ℝ)) ^ n *
        ∑' j : ℕ, (n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) =
        (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) *
          (1 - regularizedUpperGamma (n + 1 : ℕ) n) := by
      rw [one_sub_regularizedUpperGamma_eq_tsum n hn_pos.le]
      have hexp_eq : Real.exp (-x) = Real.exp ((n : ℝ) - x) * Real.exp (-(n : ℝ)) := by
        rw [← exp_add]; congr 1; ring
      rw [hexp_eq]
      ring
    rw [hsplit_exp] at hmul
    have hmed : 1 - regularizedUpperGamma (n + 1 : ℕ) n ≤ 1 / 2 := by
      linarith [half_lt_regularizedUpperGamma_self n]
    have hpref_nonneg : 0 ≤ (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) :=
      mul_nonneg (pow_nonneg hxn_nonneg n) (exp_nonneg _)
    have hhalf := hmul.trans (mul_le_mul_of_nonneg_left hmed hpref_nonneg)
    let u : ℝ := ((n : ℝ) - x) / (n : ℝ)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 hx) hn_pos.le
    have hu1 : u < 1 := by
      dsimp [u]
      rw [div_lt_one hn_pos]
      linarith
    have h1mu : 1 - u = x / (n : ℝ) := by
      dsimp [u]
      field_simp [hn_pos.ne']
      ring
    have hlog := log_one_sub_add_le_neg_sq_div_two hu0 hu1
    have hpow_exp : (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) =
        Real.exp ((n : ℝ) * (Real.log (1 - u) + u)) := by
      have hxnp : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      have h1 : (x / (n : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (1 - u)) := by
        rw [← rpow_natCast, rpow_def_of_pos hxnp, h1mu, mul_comm]
      have h2 : (n : ℝ) - x = (n : ℝ) * u := by
        dsimp [u]; field_simp [hn_pos.ne']
      rw [h1, h2, ← exp_add, ← mul_add]
    have hexp_bound : (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) ≤
        Real.exp (-((n : ℝ) - x) ^ 2 / (2 * n)) := by
      rw [hpow_exp]
      refine exp_le_exp.2 ?_
      have hmul_log := mul_le_mul_of_nonneg_left hlog hn_pos.le
      have hrhs : (n : ℝ) * -(u ^ 2 / 2) = -((n : ℝ) - x) ^ 2 / (2 * n) := by
        dsimp [u]
        field_simp [hn_pos.ne']
      linarith
    calc
      1 - regularizedUpperGamma (n + 1 : ℕ) x ≤
          (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) * (1 / 2) := hhalf
      _ ≤ Real.exp (-((n : ℝ) - x) ^ 2 / (2 * n)) * (1 / 2) :=
          mul_le_mul_of_nonneg_right hexp_bound (by norm_num)
      _ = (1 / 2 : ℝ) * Real.exp (-((n : ℝ) - x) ^ 2 / (2 * n)) := mul_comm _ _

/-- Centered sub-Gaussian lower-tail bound: for every `n : ℕ` and `τ ≥ 0`,
`1 - Q(n + 1, n - √n * τ) ≤ (1 / 2) * exp (-τ ^ 2 / 2)`. -/
theorem one_sub_regularizedUpperGamma_le_exp (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - regularizedUpperGamma (n + 1 : ℕ) (n - Real.sqrt n * τ) ≤
      (1 / 2 : ℝ) * Real.exp (-τ ^ 2 / 2) := by
  have hx : (n : ℝ) - Real.sqrt n * τ ≤ n := sub_le_self _ (mul_nonneg (sqrt_nonneg n) hτ)
  have h := one_sub_regularizedUpperGamma_le_exp_sq_div hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, Nat.cast_one, sqrt_zero, zero_mul,
      regularizedUpperGamma_zero_right zero_lt_one, sub_self]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have harg : -((n : ℝ) - ((n : ℝ) - Real.sqrt n * τ)) ^ 2 / (2 * (n : ℝ)) = -τ ^ 2 / 2 := by
      have hsub : (n : ℝ) - ((n : ℝ) - Real.sqrt n * τ) = Real.sqrt n * τ := by ring
      rw [hsub, mul_pow, sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    rwa [harg] at h

/-- Uniform compact-interval bound: for `0 ≤ R`, `0 ≤ x ≤ R`, and `2 * R ≤ n`,
`1 - Q(n + 1, x) ≤ (1 / 2) * exp (-(n / 8))`. -/
theorem one_sub_regularizedUpperGamma_le_exp_of_le {n : ℕ} {R x : ℝ} (hR : 0 ≤ R)
    (hx₀ : 0 ≤ x) (hxR : x ≤ R) (hnR : 2 * R ≤ n) :
    1 - regularizedUpperGamma (n + 1 : ℕ) x ≤ (1 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8)) := by
  have hx_le_n : x ≤ (n : ℝ) :=
    hxR.trans ((le_mul_of_one_le_left hR one_le_two).trans hnR)
  have h := one_sub_regularizedUpperGamma_le_exp_sq_div hx_le_n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero] at hnR
    have hR0 : R = 0 := by linarith
    have hx0 : x = 0 := by linarith
    subst hx0
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hgap : (n : ℝ) / 2 ≤ (n : ℝ) - x := by linarith
    have hsq : ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) - x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have hexp_arg : -((n : ℝ) - x) ^ 2 / (2 * (n : ℝ)) ≤ -((n : ℝ) / 8) := by
      have hle : ((n : ℝ) ^ 2 / 4) / (2 * (n : ℝ)) ≤ ((n : ℝ) - x) ^ 2 / (2 * (n : ℝ)) := by
        gcongr
        linarith [show ((n : ℝ) / 2) ^ 2 = (n : ℝ) ^ 2 / 4 by ring]
      have heq : ((n : ℝ) ^ 2 / 4) / (2 * (n : ℝ)) = (n : ℝ) / 8 := by
        field_simp [hn_pos.ne']
        ring
      rw [neg_div]
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp_arg) (by norm_num))

/-- Uniform convergence on compact nonnegative intervals: for every `R : ℝ`,
`n ↦ Q(n + 1, x)` converges uniformly to `1` on `[0, R]`. -/
theorem tendstoUniformlyOn_regularizedUpperGamma_nat_left (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun x : ℝ ↦ regularizedUpperGamma (n + 1 : ℕ) x)
      (fun _ ↦ (1 : ℝ)) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases lt_or_ge R 0 with hR | hR
  · exact eventually_atTop.2 ⟨0, fun _ _ x hx ↦ absurd (hx.1.trans hx.2) (not_le.2 hR)⟩
  · refine eventually_atTop.2
      ⟨max (Nat.ceil (2 * R)) (Nat.ceil (4 / ε) + 1), fun n hn x hx ↦ ?_⟩
    have hnR : 2 * R ≤ (n : ℝ) :=
      (Nat.le_ceil (2 * R)).trans (Nat.cast_le.2 (le_of_max_le_left hn))
    have hn_eps : 4 / ε < (n : ℝ) := by
      have h1 : (Nat.ceil (4 / ε) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast le_of_max_le_right hn
      linarith [Nat.le_ceil (4 / ε)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn_eps
    have hbound := one_sub_regularizedUpperGamma_le_exp_of_le hR hx.1 hx.2 hnR
    have hle_one : regularizedUpperGamma (n + 1 : ℕ) x ≤ 1 :=
      regularizedUpperGamma_le_one _ _
    have hdist : dist 1 (regularizedUpperGamma (n + 1 : ℕ) x) =
        1 - regularizedUpperGamma (n + 1 : ℕ) x := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle_one)]
    have hexp_inv : Real.exp (-((n : ℝ) / 8)) < 8 / (n : ℝ) := by
      have hlin : (n : ℝ) / 8 < Real.exp ((n : ℝ) / 8) := by
        linarith [add_one_le_exp ((n : ℝ) / 8)]
      rw [exp_neg, ← one_div]
      calc
        1 / Real.exp ((n : ℝ) / 8) < 1 / ((n : ℝ) / 8) :=
          one_div_lt_one_div_of_lt (by positivity) hlin
        _ = 8 / (n : ℝ) := by ring
    have hhalf_eps : (1 / 2 : ℝ) * (8 / (n : ℝ)) < ε := by
      rw [show (1 / 2 : ℝ) * (8 / (n : ℝ)) = 4 / (n : ℝ) by ring, div_lt_iff₀ hn_pos]
      linarith [(div_lt_iff₀ hε).1 hn_eps]
    rw [hdist]
    exact hbound.trans_lt (lt_trans (mul_lt_mul_of_pos_left hexp_inv (by norm_num)) hhalf_eps)

/-! ### Right-tail upper Chernoff bound -/

private lemma log_one_add_sub_le_neg_sq_div_four {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.log (1 + u) - u ≤ -(u ^ 2 / 4) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 4
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (1 / (1 + t) - 1 + t / 2) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log (by linarith [ht.1] : (1 + t) ≠ 0)
    have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 4) (t / 2) t := by
      have hp := (hasDerivAt_pow 2 t).div_const 4
      exact hp.congr_deriv (by ring)
    exact (h1.sub (hasDerivAt_id t)).add h2
  have hanti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht))).differentiableAt
        |>.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have hrew : 1 / (1 + t) - 1 + t / 2 = t * (t - 1) / (2 * (1 + t)) := by
      field_simp [h1p.ne']
      ring
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht.1.le (by linarith [ht.2])) (by positivity)
  have hu_le : g u ≤ g 0 := hanti (left_mem_Icc.2 zero_le_one) ⟨hu0, hu1⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hu_le
  dsimp [g] at hu_le
  linarith

/-- Right-tail upper Chernoff bound: for `1 ≤ n` and `0 ≤ τ ≤ √n`,
`Q(n + 1, n + √n * τ) ≤ exp (-τ ^ 2 / 4)`. -/
theorem regularizedUpperGamma_add_sqrt_mul_le_exp {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτn : τ ≤ Real.sqrt n) :
    regularizedUpperGamma (n + 1 : ℕ) (n + Real.sqrt n * τ) ≤ Real.exp (-τ ^ 2 / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt n := sqrt_pos.2 hn_pos
  let x : ℝ := (n : ℝ) + Real.sqrt n * τ
  have hx_ge : (n : ℝ) ≤ x := le_add_of_nonneg_right (mul_nonneg hsqrt_pos.le hτ₀)
  have hx_pos : 0 < x := hn_pos.trans_le hx_ge
  rw [show (n : ℝ) + Real.sqrt n * τ = x from rfl,
    regularizedUpperGamma_natCast (Nat.succ_ne_zero n) hx_pos.le]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      x ^ k / (k.factorial : ℝ) ≤ (x / (n : ℝ)) ^ n * ((n : ℝ) ^ k / (k.factorial : ℝ)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpow : (x / (n : ℝ)) ^ k ≤ (x / (n : ℝ)) ^ n :=
      pow_le_pow_right₀ ((one_le_div hn_pos).2 hx_ge) hkn
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    have hlhs : x ^ k = (x / (n : ℝ)) ^ k * (n : ℝ) ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hn_pos.ne')]
    calc
      x ^ k / (k.factorial : ℝ) = (x / (n : ℝ)) ^ k * ((n : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [hlhs, mul_div_assoc]
      _ ≤ (x / (n : ℝ)) ^ n * ((n : ℝ) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsum : ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) ≤
      (x / (n : ℝ)) ^ n * ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hmul := mul_le_mul_of_nonneg_left hsum (exp_nonneg (-x))
  have hsplit : Real.exp (-x) *
      ((x / (n : ℝ)) ^ n * ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) =
      (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) * regularizedUpperGamma (n + 1 : ℕ) n := by
    rw [regularizedUpperGamma_natCast (Nat.succ_ne_zero n) hn_pos.le]
    have hexp_eq : Real.exp (-x) = Real.exp ((n : ℝ) - x) * Real.exp (-(n : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp_eq]
    ring
  rw [hsplit] at hmul
  have hpref_nonneg : 0 ≤ (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) :=
    mul_nonneg (pow_nonneg (div_nonneg hx_pos.le hn_pos.le) n) (exp_nonneg _)
  have hle_one : (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) *
      regularizedUpperGamma (n + 1 : ℕ) n ≤
      (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) :=
    mul_le_of_le_one_right hpref_nonneg (regularizedUpperGamma_le_one _ _)
  let u : ℝ := τ / Real.sqrt n
  have hu0 : 0 ≤ u := div_nonneg hτ₀ hsqrt_pos.le
  have hu1 : u ≤ 1 := (div_le_one hsqrt_pos).2 hτn
  have h1pu : 1 + u = x / (n : ℝ) := by
    dsimp [u, x]
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := mul_self_sqrt hn_pos.le
    field_simp [hn_pos.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  have hnx : (n : ℝ) - x = -((n : ℝ) * u) := by
    dsimp [u, x]
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := mul_self_sqrt hn_pos.le
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq]
  have hpow_exp : (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) =
      Real.exp ((n : ℝ) * (Real.log (1 + u) - u)) := by
    have hxnp : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
    rw [← rpow_natCast, rpow_def_of_pos hxnp, h1pu, hnx, ← exp_add]
    congr 1
    ring
  have hexp_bound : (x / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - x) ≤ Real.exp (-τ ^ 2 / 4) := by
    rw [hpow_exp]
    refine exp_le_exp.2 ?_
    have hlog := log_one_add_sub_le_neg_sq_div_four hu0 hu1
    have hmul_log := mul_le_mul_of_nonneg_left hlog hn_pos.le
    have hrhs : (n : ℝ) * -(u ^ 2 / 4) = -τ ^ 2 / 4 := by
      dsimp [u]
      rw [div_pow, sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    linarith
  exact (hmul.trans hle_one).trans hexp_bound

/-- Arbitrary small right-tail threshold: for every `ε > 0`, there exist `τ > 0` and `n₀ : ℕ`
such that `Q(n + 1, n + √n * τ) < ε` for all `n ≥ n₀`. -/
theorem exists_tau_regularizedUpperGamma_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      regularizedUpperGamma (n + 1 : ℕ) (n + Real.sqrt n * τ) < ε := by
  let A : ℝ := max 1 (Real.log (2 / ε))
  have hA : 1 ≤ A := le_max_left 1 _
  let τ : ℝ := Real.sqrt (4 * A)
  have hτ_pos : 0 < τ := sqrt_pos.2 (by positivity)
  have hτ_sq : τ ^ 2 = 4 * A := sq_sqrt (by positivity)
  refine ⟨τ, hτ_pos, Nat.ceil (τ ^ 2) + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hτn : τ ≤ Real.sqrt n := by
    refine le_sqrt_of_sq_le ?_
    have hceil : τ ^ 2 ≤ (Nat.ceil (τ ^ 2) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (τ ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hn
    exact hceil.trans hle
  have hbound := regularizedUpperGamma_add_sqrt_mul_le_exp hn1 hτ_pos.le hτn
  have hexp_lt : Real.exp (-τ ^ 2 / 4) < ε := by
    have hlog_le : Real.log (2 / ε) ≤ τ ^ 2 / 4 := by
      rw [hτ_sq]
      linarith [le_max_right 1 (Real.log (2 / ε))]
    have hexp_le : Real.exp (-τ ^ 2 / 4) ≤ Real.exp (-Real.log (2 / ε)) :=
      exp_le_exp.2 (by linarith)
    rw [exp_neg, exp_log (div_pos zero_lt_two hε), inv_div] at hexp_le
    linarith
  exact hbound.trans_lt hexp_lt

/-! ### CLT / complementary error function lower bound -/

private lemma neg_sq_div_two_le_log_one_add_sub {u : ℝ} (hu : 0 ≤ u) :
    -(u ^ 2 / 2) ≤ Real.log (1 + u) - u := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (1 / (1 + t) - 1 + t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log (by linarith [mem_Ici.1 ht] : (1 + t) ≠ 0)
    have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    exact (h1.sub (hasDerivAt_id t)).add h2
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Ioi_subset_Ici_self (by rwa [interior_Ici] at ht))).differentiableAt
        |>.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t (Ioi_subset_Ici_self ht)).deriv]
    have h1p : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
    have hrew : 1 / (1 + t) - 1 + t = t ^ 2 / (1 + t) := by
      field_simp [h1p.ne']
      ring
    rw [hrew]
    positivity
  have h0 : f 0 ≤ f u := hmono (mem_Ici.2 le_rfl) hu hu
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp [f] at h0
  linarith

private lemma erfc_eq_limit_intervalIntegral (y : ℝ) :
    Tendsto (fun B : ℝ ↦ (2 / Real.sqrt Real.pi) * ∫ t in y..B, Real.exp (-t ^ 2))
      atTop (𝓝 (TauCeti.Real.erfc y)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have hgauss : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have htend : Tendsto (fun B : ℝ ↦ ∫ t in (0 : ℝ)..B, Real.exp (-t ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    simpa [hgauss] using intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 hint tendsto_id
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume a b :=
    fun a b ↦ (continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).intervalIntegrable a b
  have hsub : Tendsto (fun B : ℝ ↦ ∫ t in y..B, Real.exp (-t ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2))) := by
    refine (htend.sub_const (∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2))).congr fun B ↦ ?_
    exact intervalIntegral.integral_interval_sub_left (hint_all 0 B) (hint_all 0 y)
  have hmul := hsub.const_mul (2 / Real.sqrt Real.pi)
  have hlim : (2 / Real.sqrt Real.pi) *
      (Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2)) =
      TauCeti.Real.erfc y := by
    have hpi : Real.sqrt Real.pi ≠ 0 := (sqrt_pos.2 pi_pos).ne'
    rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
    field_simp [hpi]
  rwa [hlim] at hmul

/-- Uniform complementary error function lower bound: for every `n : ℕ` and `τ : ℝ`,
`(1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2) ≤`
`regularizedUpperGamma (n + 1 : ℕ) (n + Real.sqrt n * τ)`. -/
theorem quarter_erfc_le_regularizedUpperGamma (n : ℕ) (τ : ℝ) :
    (1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2) ≤
      regularizedUpperGamma (n + 1 : ℕ) (n + Real.sqrt n * τ) := by
  rcases le_or_gt τ 0 with hτ | hτ
  · have herfc : (1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2) < 1 / 2 := by
      linarith [TauCeti.Real.erfc_lt_two (τ / Real.sqrt 2)]
    have hle_n : (n : ℝ) + Real.sqrt n * τ ≤ (n : ℝ) :=
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg n) hτ)
    have hanti := antitone_regularizedUpperGamma ((n + 1 : ℕ) : ℝ) hle_n
    exact herfc.le.trans ((half_lt_regularizedUpperGamma_self n).le.trans hanti)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have herfc : (1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2) < 1 := by
        linarith [TauCeti.Real.erfc_lt_two (τ / Real.sqrt 2)]
      simpa [regularizedUpperGamma_zero_right zero_lt_one] using herfc.le
    · let y : ℝ := τ / Real.sqrt 2
      have hy_pos : 0 < y := div_pos hτ (sqrt_pos.2 zero_lt_two)
      have htend := erfc_eq_limit_intervalIntegral y
      have hlt_lim : (3 / 4 : ℝ) * TauCeti.Real.erfc y < TauCeti.Real.erfc y := by
        linarith [TauCeti.Real.erfc_pos y]
      obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 (htend.eventually (lt_mem_nhds hlt_lim))
      let B : ℝ := max B₀ (y + 1)
      have hyB : y < B := lt_of_lt_of_le (lt_add_one y) (le_max_right B₀ (y + 1))
      have hB_est : (3 / 4 : ℝ) * TauCeti.Real.erfc y ≤
          (2 / Real.sqrt Real.pi) * ∫ t in y..B, Real.exp (-t ^ 2) :=
        (hB₀ B (le_max_left B₀ (y + 1))).le
      let M : ℝ := Real.sqrt 2 * B
      have hτM : τ < M := by
        have h1 : τ = Real.sqrt 2 * y := by
          dsimp [y]
          field_simp [(sqrt_pos.2 zero_lt_two).ne']
        rw [h1]
        exact mul_lt_mul_of_pos_left hyB (sqrt_pos.2 zero_lt_two)
      have hsub_gauss : ∫ s in τ..M, Real.exp (-s ^ 2 / 2) =
          Real.sqrt 2 * ∫ t in y..B, Real.exp (-t ^ 2) := by
        have hsqrt2_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.2 zero_lt_two).ne'
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun t : ℝ ↦ Real.exp (-t ^ 2)) hsqrt2_ne (a := τ) (b := M)
        have hcongr : ∫ s in τ..M, Real.exp (-((Real.sqrt 2)⁻¹ * s) ^ 2) =
            ∫ s in τ..M, Real.exp (-s ^ 2 / 2) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          congr 1
          rw [mul_pow, inv_pow, sq_sqrt zero_le_two]
          ring
        rw [hcongr] at hcomp
        have ha : (Real.sqrt 2)⁻¹ * τ = y := by
          dsimp [y]; ring
        have hb : (Real.sqrt 2)⁻¹ * M = B := by
          dsimp [M]; field_simp [(sqrt_pos.2 zero_lt_two).ne']
        rw [ha, hb, inv_inv] at hcomp
        exact hcomp
      have hgauss_est : (3 / 8 : ℝ) * TauCeti.Real.erfc y ≤
          (1 / Real.sqrt (2 * Real.pi)) * ∫ s in τ..M, Real.exp (-s ^ 2 / 2) := by
        have hsq_pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
          sqrt_mul zero_le_two Real.pi
        rw [hsub_gauss, hsq_pi]
        have heq : (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) *
            (Real.sqrt 2 * ∫ t in y..B, Real.exp (-t ^ 2)) =
            (1 / 2 : ℝ) * ((2 / Real.sqrt Real.pi) * ∫ t in y..B, Real.exp (-t ^ 2)) := by
          field_simp [(sqrt_pos.2 zero_lt_two).ne', (sqrt_pos.2 pi_pos).ne']
        rw [heq]
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hsqrt_pos : 0 < Real.sqrt n := sqrt_pos.2 hn_pos
      let a : ℝ := (n : ℝ) + Real.sqrt n * τ
      let b : ℝ := (n : ℝ) + Real.sqrt n * M
      have ha_pos : 0 < a := by positivity
      have hab : a ≤ b := add_le_add_right (mul_le_mul_of_nonneg_left hτM.le hsqrt_pos.le) _
      have hexp_shift : ∀ t : ℝ, t ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-t) =
          t ^ n * Real.exp (-t) := fun t ↦ by
        rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, rpow_natCast]
      have hup_ge_int : ∫ t in a..b, t ^ n * Real.exp (-t) ≤
          upperIncompleteGamma (n + 1 : ℕ) a := by
        rw [upperIncompleteGamma_eq_integral ha_pos.le]
        have hint := integrableOn_rpow_mul_exp_neg_Ioi (s := ((n + 1 : ℕ) : ℝ)) ha_pos
        have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hab))
        rw [Ioc_union_Ioi_eq_Ioi hab] at hu
        have htail_nn : 0 ≤ upperIncompleteGamma (n + 1 : ℕ) b :=
          upperIncompleteGamma_nonneg _ _
        rw [upperIncompleteGamma_eq_integral (ha_pos.le.trans hab)] at htail_nn
        rw [hu, intervalIntegral.integral_of_le hab]
        simp_rw [hexp_shift]
        simp_rw [hexp_shift] at htail_nn
        linarith
      have hchange : ∫ t in a..b, t ^ n * Real.exp (-t) =
          Real.sqrt n * ∫ s in τ..M,
            ((n : ℝ) + Real.sqrt n * s) ^ n * Real.exp (-((n : ℝ) + Real.sqrt n * s)) := by
        have h1 := intervalIntegral.integral_comp_mul_left
          (fun t : ℝ ↦ ((n : ℝ) + t) ^ n * Real.exp (-((n : ℝ) + t))) hsqrt_pos.ne'
          (a := τ) (b := M)
        have h2 := intervalIntegral.integral_comp_add_left
          (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (n : ℝ)
          (a := Real.sqrt n * τ) (b := Real.sqrt n * M)
        have h3 := congr_arg (Real.sqrt n * ·) h1
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul, h2] at h3
        exact h3.symm
      have hkern : ∀ s ∈ Icc τ M,
          (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.exp (-s ^ 2 / 2) ≤
            ((n : ℝ) + Real.sqrt n * s) ^ n * Real.exp (-((n : ℝ) + Real.sqrt n * s)) := by
        intro s hs
        have hs0 : 0 ≤ s := hτ.le.trans hs.1
        let u : ℝ := s / Real.sqrt n
        have hu0 : 0 ≤ u := div_nonneg hs0 hsqrt_pos.le
        have hlog := neg_sq_div_two_le_log_one_add_sub hu0
        have h1pu : 0 < 1 + u := by positivity
        have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := mul_self_sqrt hn_pos.le
        have hfac : ((n : ℝ) + Real.sqrt n * s) ^ n * Real.exp (-((n : ℝ) + Real.sqrt n * s)) =
            (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) * (Real.log (1 + u) - u)) := by
          have hadd_eq : (n : ℝ) + Real.sqrt n * s = (n : ℝ) * (1 + u) := by
            dsimp [u]; field_simp [hsqrt_pos.ne']; nlinarith [hsq_n]
          have hexp_eq : -((n : ℝ) + Real.sqrt n * s) = -(n : ℝ) + -((n : ℝ) * u) := by
            dsimp [u]; field_simp [hsqrt_pos.ne']; nlinarith [hsq_n]
          rw [hexp_eq, hadd_eq, mul_pow, ← rpow_natCast (1 + u) n, rpow_def_of_pos h1pu, exp_add]
          have harg_eq : Real.exp (Real.log (1 + u) * (n : ℝ)) * Real.exp (-((n : ℝ) * u)) =
              Real.exp ((n : ℝ) * (Real.log (1 + u) - u)) := by
            rw [← exp_add]; congr 1; ring
          calc
            (n : ℝ) ^ n * Real.exp (Real.log (1 + u) * (n : ℝ)) *
                (Real.exp (-(n : ℝ)) * Real.exp (-((n : ℝ) * u))) =
                (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
                  (Real.exp (Real.log (1 + u) * (n : ℝ)) * Real.exp (-((n : ℝ) * u))) := by ring
            _ = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
                Real.exp ((n : ℝ) * (Real.log (1 + u) - u)) := by rw [harg_eq]
        rw [hfac]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_)
          (mul_nonneg (pow_nonneg hn_pos.le n) (exp_nonneg _))
        have hmul_log := mul_le_mul_of_nonneg_left hlog hn_pos.le
        have hlhs_eq : (n : ℝ) * -(u ^ 2 / 2) = -s ^ 2 / 2 := by
          dsimp [u]; rw [div_pow, sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
        linarith
      have hint_low : (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * ∫ s in τ..M, Real.exp (-s ^ 2 / 2) ≤
          ∫ s in τ..M,
            ((n : ℝ) + Real.sqrt n * s) ^ n * Real.exp (-((n : ℝ) + Real.sqrt n * s)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hτM.le
          ((by fun_prop : Continuous fun s : ℝ ↦
            (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.exp (-s ^ 2 / 2)).intervalIntegrable τ M)
          ((by fun_prop : Continuous fun s : ℝ ↦
            ((n : ℝ) + Real.sqrt n * s) ^ n *
              Real.exp (-((n : ℝ) + Real.sqrt n * s))).intervalIntegrable τ M)
          hkern
      have hup_low : Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
          ∫ s in τ..M, Real.exp (-s ^ 2 / 2) ≤ upperIncompleteGamma (n + 1 : ℕ) a := by
        have h1 := mul_le_mul_of_nonneg_left hint_low hsqrt_pos.le
        linarith [hup_ge_int, hchange, h1]
      have hstir : Gamma ((n + 1 : ℕ) : ℝ) <
          Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
            Real.exp (1 / (12 * (n : ℝ))) := by
        have hG_rec : Gamma ((n + 1 : ℕ) : ℝ) = (n : ℝ) * Gamma (n : ℝ) := by
          rw [Nat.cast_succ, Gamma_add_one hn_pos.ne']
        have hG_lt := Gamma_lt_sqrt_two_pi_mul_rpow_exp hn_pos
        have hrpow_id : (n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) =
            Real.sqrt n * (n : ℝ) ^ n := by
          calc
            (n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) =
                (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) := by rw [rpow_one]
            _ = (n : ℝ) ^ (1 / 2 + (n : ℝ)) := by
                rw [← rpow_add hn_pos]; congr 1; ring
            _ = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (n : ℝ) := rpow_add hn_pos _ _
            _ = Real.sqrt n * (n : ℝ) ^ n := by rw [← sqrt_eq_rpow, rpow_natCast]
        calc
          Gamma ((n + 1 : ℕ) : ℝ) = (n : ℝ) * Gamma (n : ℝ) := hG_rec
          _ < (n : ℝ) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) *
                Real.exp (-(n : ℝ)) * Real.exp (1 / (12 * (n : ℝ)))) :=
              mul_lt_mul_of_pos_left hG_lt hn_pos
          _ = Real.sqrt (2 * Real.pi) * ((n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2)) *
                Real.exp (-(n : ℝ)) * Real.exp (1 / (12 * (n : ℝ))) := by ring
          _ = Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n *
                Real.exp (-(n : ℝ)) * Real.exp (1 / (12 * (n : ℝ))) := by
              rw [hrpow_id]; ring
      have hs_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
      have hG_pos : 0 < Gamma ((n + 1 : ℕ) : ℝ) := Gamma_pos_of_pos hs_pos
      have hexp_tail : (11 / 12 : ℝ) ≤ Real.exp (-(1 / (12 * (n : ℝ)))) := by
        have h1 : -(1 / (12 : ℝ)) ≤ -(1 / (12 * (n : ℝ))) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h12 : (12 : ℝ) ≤ 12 * (n : ℝ) := by linarith
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12) h12]
        have h2 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
          linarith [add_one_le_exp (-(1 / 12 : ℝ))]
        exact h2.trans (exp_le_exp.2 h1)
      have hden_pos : 0 < Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n *
          Real.exp (-(n : ℝ)) * Real.exp (1 / (12 * (n : ℝ))) := by positivity
      have hint_gauss_nn : 0 ≤ ∫ s in τ..M, Real.exp (-s ^ 2 / 2) :=
        intervalIntegral.integral_nonneg hτM.le fun s _ ↦ exp_nonneg _
      have hdiv_num_nn : 0 ≤ Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
          ∫ s in τ..M, Real.exp (-s ^ 2 / 2) := by positivity
      have hreg_ge : (Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
          ∫ s in τ..M, Real.exp (-s ^ 2 / 2)) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
            Real.exp (1 / (12 * (n : ℝ)))) ≤ regularizedUpperGamma (n + 1 : ℕ) a := by
        rw [regularizedUpperGamma_of_pos_left hs_pos]
        exact (div_le_div_of_nonneg_left hdiv_num_nn hG_pos hstir.le).trans
          (div_le_div_of_nonneg_right hup_low hG_pos.le)
      have hsimp : (Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
          ∫ s in τ..M, Real.exp (-s ^ 2 / 2)) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
            Real.exp (1 / (12 * (n : ℝ)))) =
          Real.exp (-(1 / (12 * (n : ℝ)))) *
            ((1 / Real.sqrt (2 * Real.pi)) * ∫ s in τ..M, Real.exp (-s ^ 2 / 2)) := by
        have hpi2_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
        have hn_pow_ne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn_pos.ne'
        have hexp_inv : Real.exp (-(1 / (12 * (n : ℝ)))) =
            (Real.exp (1 / (12 * (n : ℝ))))⁻¹ := exp_neg _
        rw [hexp_inv]
        field_simp [hpi2_ne, hsqrt_pos.ne', hn_pow_ne, (exp_pos _).ne']
      rw [hsimp] at hreg_ge
      have hprod : (11 / 12 : ℝ) * ((3 / 8 : ℝ) * TauCeti.Real.erfc y) ≤
          Real.exp (-(1 / (12 * (n : ℝ)))) *
            ((1 / Real.sqrt (2 * Real.pi)) * ∫ s in τ..M, Real.exp (-s ^ 2 / 2)) :=
        mul_le_mul hexp_tail hgauss_est
          (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos y).le) (exp_nonneg _)
      have hquarter : (1 / 4 : ℝ) * TauCeti.Real.erfc y ≤
          (11 / 12 : ℝ) * ((3 / 8 : ℝ) * TauCeti.Real.erfc y) := by
        linarith [TauCeti.Real.erfc_pos y]
      exact (hquarter.trans hprod).trans hreg_ge

/-- Asymptotic complementary error function lower bound: for every `τ : ℝ`, there exists `n₀ : ℕ`
such that `(1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2) ≤ Q(n + 1, n + √n * τ)` for all
`n ≥ n₀`. -/
theorem erfc_mul_le_regularizedUpperGamma (τ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2) ≤
        regularizedUpperGamma (n + 1 : ℕ) (n + Real.sqrt n * τ) :=
  ⟨0, fun n _ ↦ quarter_erfc_le_regularizedUpperGamma n τ⟩

/-! ### Concrete evaluations, monotonicity checks, and sharpness witness -/

/-- Concrete evaluation at `n = 0, x = 1`: `regularizedUpperGamma (0 + 1 : ℕ) 1 = exp (-1)`. -/
theorem regularizedUpperGamma_one_one_eq :
    regularizedUpperGamma (0 + 1 : ℕ) 1 = Real.exp (-1) := by
  norm_num

/-- Concrete evaluation at `n = 1, x = 1`: `regularizedUpperGamma (1 + 1 : ℕ) 1 = 2 * exp (-1)`. -/
theorem regularizedUpperGamma_two_one_eq :
    regularizedUpperGamma (1 + 1 : ℕ) 1 = 2 * Real.exp (-1) := by
  rw [regularizedUpperGamma_natCast (by norm_num) zero_le_one]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  ring

/-- Concrete evaluation at `n = 2, x = 2`: `regularizedUpperGamma (2 + 1 : ℕ) 2 = 5 * exp (-2)`. -/
theorem regularizedUpperGamma_three_two_eq :
    regularizedUpperGamma (2 + 1 : ℕ) 2 = 5 * Real.exp (-2) := by
  rw [regularizedUpperGamma_natCast (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  norm_num
  ring

/-- Strict shape-monotonicity witness at `x = 1`: `Q(1, 1) < Q(2, 1)`. -/
theorem regularizedUpperGamma_one_one_lt_two_one :
    regularizedUpperGamma (0 + 1 : ℕ) 1 < regularizedUpperGamma (1 + 1 : ℕ) 1 := by
  rw [regularizedUpperGamma_one_one_eq, regularizedUpperGamma_two_one_eq]
  linarith [exp_pos (-1 : ℝ)]

/-- Strict shape-monotonicity witness at `x = 1`: `Q(2, 1) < Q(3, 1)`. -/
theorem regularizedUpperGamma_two_one_lt_three_one :
    regularizedUpperGamma (1 + 1 : ℕ) 1 < regularizedUpperGamma (2 + 1 : ℕ) 1 := by
  have h1 := regularizedUpperGamma_add_one (by norm_num : (0 : ℝ) < 2) zero_le_one
  have hG3 : 0 < Gamma 3 := Gamma_pos_of_pos (by norm_num)
  have h2 : 0 < (1 : ℝ) ^ (2 : ℝ) * Real.exp (-1) / Gamma 3 := by positivity
  have hcast1 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  have hcast2 : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hcast1, hcast2]
  linarith [show (2 : ℝ) + 1 = 3 by norm_num]

/-- Sharpness witness: `TauCeti.Real.erfc` cannot be replaced by `TauCeti.Real.erf` in
`Real.erfc_mul_le_regularizedUpperGamma`, since at `n = 36, τ = 6` one has
`Q(37, 72) ≤ exp (-9) < 1 / 512 < 1 / 12 < (1 / 4) * erf (3 * √2)`. -/
theorem regularizedUpperGamma_add_sqrt_mul_lt_quarter_erf_witness :
    regularizedUpperGamma (36 + 1 : ℕ) (36 + Real.sqrt 36 * 6) <
      (1 / 4 : ℝ) * TauCeti.Real.erf (6 / Real.sqrt 2) := by
  have hupper : regularizedUpperGamma (36 + 1 : ℕ) (36 + Real.sqrt 36 * 6) ≤
      Real.exp (-9) := by
    have hsqrt36 : Real.sqrt (36 : ℕ) = 6 := by
      rw [show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    have h := regularizedUpperGamma_add_sqrt_mul_le_exp (n := 36) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 6) (by rw [hsqrt36])
    simpa [show -((6 : ℝ) ^ 2) / 4 = -9 by norm_num] using h
  have hexp9 : Real.exp (-9) < 1 / 512 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [add_one_lt_exp (one_ne_zero)]
    have hpow : (512 : ℝ) < Real.exp 9 := by
      have h9 : Real.exp 9 = Real.exp 1 ^ 9 := by simp [← exp_natCast_mul]
      rw [h9]
      nlinarith [pow_lt_pow_left₀ h2 zero_le_two (by norm_num : 9 ≠ 0)]
    rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hpow
  have herf1 : (1 / 3 : ℝ) < TauCeti.Real.erf 1 := by
    rw [TauCeti.Real.erf_def]
    have hint : (∫ t in (0 : ℝ)..1, Real.exp (-1)) ≤
        ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 1)
        fun t ht ↦ ?_
      exact exp_le_exp.2 (by nlinarith [ht.1, ht.2])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint
    have hpi : Real.sqrt Real.pi < 2 := by
      rw [sqrt_lt' (by norm_num)]
      linarith [pi_lt_four]
    have hcoeff : 1 < 2 / Real.sqrt Real.pi :=
      (one_lt_div (sqrt_pos.2 pi_pos)).2 hpi
    have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
      have he3 : Real.exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
      rw [exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (exp_pos 1) he3
    nlinarith [exp_pos (-1 : ℝ)]
  have hmono_erf : TauCeti.Real.erf 1 < TauCeti.Real.erf (6 / Real.sqrt 2) := by
    refine TauCeti.Real.strictMono_erf ?_
    rw [one_lt_div (sqrt_pos.2 zero_lt_two), sqrt_lt' (by norm_num)]
    norm_num
  have h1 : regularizedUpperGamma (36 + 1 : ℕ) (36 + Real.sqrt 36 * 6) < (1 / 12 : ℝ) :=
    lt_of_le_of_lt hupper (lt_trans hexp9 (by norm_num))
  linarith

end Real

end
