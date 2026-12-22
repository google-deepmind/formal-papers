module

public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.Recurrence
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Degree Derivatives of Associated Legendre Functions: `m ≥ p + 1`, Mixed Partials, and Base Case

This module proves Szmytkowski's degree-derivative formula for associated Legendre functions of the
first kind in the regime $m \ge p + 1$, together with the mixed partial commutation in degree and
argument on $(1, \infty)$ and the base case $p = m = 0$:

* In the regime $p < m$ ($m \ge p + 1$), the derivative on $\{\mathrm{Re}\,z > 0,\ z \neq 1\}$ is
  given by $(-1)^{p + m + 1} (p + m)!\,(m - p - 1)!\,P_p^{-m}(z)$
  (`Complex.deriv_assocLegendreFirst_degree_natCast_of_lt` and
  `Real.deriv_assocLegendreFirst_degree_natCast_of_lt`).
* Mixed partial derivatives in degree and argument commute on $(1, \infty)$
  (`Real.deriv_comm_assocLegendreFirst`).
* At $p = m = 0$ on $(1, \infty)$, the derivative equals $\log \frac{x + 1}{2}$ and matches the
  Gauss hypergeometric formula $\frac{x - 1}{2}\,{}_2F_1(1, 1; 2; \frac{1 - x}{2})$ on $(1, 3)$.
* The regime $0 \le m \le p$ is proved in
  `PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.Szmytkowski`.

## Main declarations

* `Complex.deriv_assocLegendreFirst_degree_natCast_of_lt`,
  `Real.deriv_assocLegendreFirst_degree_natCast_of_lt`: degree derivative for $m \ge p + 1$.
* `Real.deriv_comm_assocLegendreFirst`: mixed partial commutation
  $\partial_x \partial_\nu P_\nu^\mu(x) = \partial_\nu \partial_x P_\nu^\mu(x)$ on $(1, \infty)$.
* `Real.deriv_assocLegendreFirst_degree_zero_zero`,
  `Real.deriv_assocLegendreFirst_degree_zero_zero_eq_ordinaryHypergeometric`: degree-$0$, order-$0$
  derivative evaluations.

## References

* Howard S. Cohl, *Fourier expansions for a logarithmic fundamental solution of the polyharmonic
  equation*, arXiv:1202.1811 (2012) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Real Topology

namespace Complex

/-! ### 1. Degree Derivative in the Regime `m ≥ p + 1` -/

private lemma ascPochhammer_eval_eq_prod' (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ n).eval a = ∏ j ∈ range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ascPochhammer_eval_neg_eq' (n : ℕ) (ν : ℂ) :
    (ascPochhammer ℂ n).eval (-ν) = (-1 : ℂ) ^ n * ∏ j ∈ range n, (ν - (j : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ, pow_succ]; ring

private lemma deriv_ascPochhammer_eval_neg_natCast_of_lt {p n : ℕ} (hpn : p < n) :
    deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t)) (p : ℂ) =
      (-1 : ℂ) ^ (p + 1) * (p ! : ℂ) * ((n - p - 1)! : ℂ) := by
  have hfun : (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t)) =
      fun t : ℂ ↦ (-1 : ℂ) ^ n * ((t - (p : ℂ)) *
        ∏ j ∈ (range n).erase p, (t - (j : ℂ))) := by
    ext t
    rw [ascPochhammer_eval_neg_eq', ← mul_prod_erase (range n) (fun j : ℕ ↦ t - (j : ℂ))
      (mem_range.mpr hpn)]
  rw [hfun, deriv_const_mul_field']
  dsimp only
  have hd_lin : HasDerivAt (fun t : ℂ ↦ t - (p : ℂ)) (1 : ℂ) (p : ℂ) :=
    (hasDerivAt_id (p : ℂ)).sub_const (p : ℂ)
  have hprod_diff : DifferentiableAt ℂ
      (fun t : ℂ ↦ ∏ j ∈ (range n).erase p, (t - (j : ℂ))) (p : ℂ) :=
    DifferentiableAt.fun_finsetProd fun j _ ↦ (differentiableAt_id.sub_const (j : ℂ))
  have hd_mul := hd_lin.mul hprod_diff.hasDerivAt
  have hderiv_mul :
      deriv (fun t : ℂ ↦ (t - (p : ℂ)) * ∏ j ∈ (range n).erase p, (t - (j : ℂ))) (p : ℂ) =
        1 * ∏ j ∈ (range n).erase p, ((p : ℂ) - (j : ℂ)) +
          ((p : ℂ) - (p : ℂ)) * deriv (fun t : ℂ ↦ ∏ j ∈ (range n).erase p, (t - (j : ℂ)))
            (p : ℂ) :=
    hd_mul.deriv
  rw [hderiv_mul, sub_self, zero_mul, add_zero, one_mul]
  have herase : (range n).erase p = range p ∪ Ico (p + 1) n := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range p) (Ico (p + 1) n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_range] at hj1
    rw [mem_Ico] at hj2
    omega
  rw [herase, prod_union hdisj]
  have hleft : (∏ j ∈ range p, ((p : ℂ) - (j : ℂ))) = (p ! : ℂ) := by
    clear hfun hd_lin hprod_diff hd_mul hderiv_mul herase hdisj hpn
    induction p with
    | zero => simp
    | succ q ih =>
      rw [prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
      have hshift : (∏ k ∈ range q, ((q : ℂ) + 1 - ((k : ℂ) + 1))) =
          ∏ k ∈ range q, ((q : ℂ) - (k : ℂ)) := by
        refine prod_congr rfl fun k _ ↦ by ring
      rw [hshift, ih, Nat.factorial_succ]
      push_cast
      ring
  have hright : (∏ j ∈ Ico (p + 1) n, ((p : ℂ) - (j : ℂ))) =
      (-1 : ℂ) ^ (n - p - 1) * ((n - p - 1)! : ℂ) := by
    have hbij : (∏ j ∈ Ico (p + 1) n, ((p : ℂ) - (j : ℂ))) =
        ∏ k ∈ range (n - p - 1), (-((k : ℂ) + 1)) := by
      refine prod_bij (fun j _ ↦ j - (p + 1)) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega
      · intro j1 hj1 j2 hj2 h; rw [mem_Ico] at hj1 hj2; omega
      · intro k hk; rw [mem_range] at hk; refine ⟨k + (p + 1), ?_, by omega⟩
        rw [mem_Ico]; omega
      · intro j hj; rw [mem_Ico] at hj; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        ring
    have hprod_eq : (∏ k ∈ range (n - p - 1), (-((k : ℂ) + 1))) =
        ∏ k ∈ range (n - p - 1), (-1 : ℂ) * ((k : ℂ) + 1) :=
      prod_congr rfl fun k _ ↦ by ring
    rw [hbij, hprod_eq, prod_mul_distrib, prod_const, card_range]
    congr 1
    clear hbij hprod_eq hleft hfun hd_lin hprod_diff hd_mul hderiv_mul herase hdisj hpn
    generalize n - p - 1 = m
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [hleft, hright]
  have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - p - 1) = (-1 : ℂ) ^ (p + 1) := by
    rw [← pow_add]
    have hexp : n + (n - p - 1) = 2 * (n - p - 1) + (p + 1) := by omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  linear_combination ((p ! : ℂ) * ((n - p - 1)! : ℂ)) * hpow

private lemma ascPochhammer_neg_natCast_mul_add' (p j : ℕ) (hjp : j ≤ p) :
    (ascPochhammer ℂ j).eval (-(p : ℂ)) * (((p - j)! : ℕ) : ℂ) =
      (-1 : ℂ) ^ j * (p ! : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjp' : j ≤ p := Nat.le_of_succ_le hjp
    have hfac : ((p - j)! : ℂ) = ((p - j : ℕ) : ℂ) * (((p - (j + 1))! : ℕ) : ℂ) := by
      have hsub : p - j = (p - (j + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]; push_cast; ring
    have ih' := ih hjp'
    rw [ascPochhammer_succ_eval, mul_assoc]
    have hmul : (-(p : ℂ) + (j : ℂ)) * (((p - (j + 1))! : ℕ) : ℂ) = -(((p - j)! : ℕ) : ℂ) := by
      rw [hfac, Nat.cast_sub hjp']; ring
    calc (ascPochhammer ℂ j).eval (-(p : ℂ)) * ((-(p : ℂ) + j) * (((p - (j + 1))! : ℕ) : ℂ))
        = -((ascPochhammer ℂ j).eval (-(p : ℂ)) * (((p - j)! : ℕ) : ℂ)) := by rw [hmul]; ring
      _ = (-1 : ℂ) ^ (j + 1) * (p ! : ℂ) := by rw [ih', pow_succ]; ring

private lemma ascPochhammer_eval_natCast_mul_factorial (a k : ℕ) (ha : 1 ≤ a) :
    (ascPochhammer ℂ k).eval (a : ℂ) * ((a - 1)! : ℂ) = ((a + k - 1)! : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : (a + k - 1) + 1 = a + (k + 1) - 1 := by omega
    have hcast : (a : ℂ) + (k : ℂ) = ((a + k - 1 : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; ring
    rw [ascPochhammer_succ_eval, mul_assoc, mul_comm ((a : ℂ) + k), ← mul_assoc, ih,
      ← hsub, Nat.factorial_succ, hcast]
    push_cast
    ring

/-- Szmytkowski degree derivative in the regime `p < m` (`m ≥ p + 1`): for `0 < z.re` and `z ≠ 1`,
$$\left[\frac{\partial}{\partial \nu} P_\nu^m(z)\right]_{\nu = p} =
(-1)^{p + m + 1} (p + m)!\,(m - p - 1)!\,P_p^{-m}(z).$$ -/
theorem deriv_assocLegendreFirst_degree_natCast_of_lt {p m : ℕ} (hpm : p < m)
    {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    deriv (fun ν : ℂ ↦ assocLegendreFirst ν (m : ℂ) z) (p : ℂ) =
      (-1 : ℂ) ^ (p + m + 1) * ((p + m)! : ℂ) * ((m - p - 1)! : ℂ) *
        assocLegendreFirst (p : ℂ) (-(m : ℂ)) z := by
  have hzm1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzp1_ne : z + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [add_re, one_re, zero_re] at this; linarith
  have hcp_ne : ((z + 1) / (z - 1)) ^ ((m : ℂ) / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    rintro ⟨h, _⟩
    exact hzp1_ne (div_eq_zero_iff.mp h |>.resolve_right hzm1_ne)
  have h2_ne : ((z + 1) / 2) ^ (p : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    rintro ⟨h, _⟩
    exact hzp1_ne (div_eq_zero_iff.mp h |>.resolve_right two_ne_zero)
  have hP0 : assocLegendreFirst (p : ℂ) (m : ℂ) z = 0 :=
    assocLegendreFirst_natCast_eq_zero_of_lt hpm hz
  have hF0 : regularizedGaussHGFun (-(p : ℂ)) (-(p : ℂ) - m) (1 - m) ((z - 1) / (z + 1)) = 0 := by
    rw [assocLegendreFirst_def] at hP0
    exact (mul_eq_zero.mp hP0).resolve_left (mul_ne_zero hcp_ne h2_ne)
  rw [(hasDerivAt_assocLegendreFirst_degree (p : ℂ) (m : ℂ) hz).deriv, hF0, mul_zero, zero_add]
  let w : ℂ := (z - 1) / (z + 1)
  have hw : ‖w‖ < 1 := norm_sub_one_div_add_one_lt_one hz
  have hsum_L :
      ∑' n : ℕ, deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t) *
          (ascPochhammer ℂ n).eval (-t - m)) (p : ℂ) / (n ! * Gamma (1 - m + n)) * w ^ n =
        ∑ k ∈ range (p + 1),
          ((-1 : ℂ) ^ (p + 1 + m + k) * (p ! : ℂ) * ((m + k - p - 1)! : ℂ) *
            ((p + m)! : ℂ) / (((p - k)! : ℂ) * ((m + k)! : ℂ) * (k ! : ℂ))) *
            w ^ (m + k) := by
    have hzero_outside : ∀ n ∉ range (m + (p + 1)),
        deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t) *
          (ascPochhammer ℂ n).eval (-t - m)) (p : ℂ) / (n ! * Gamma (1 - m + n)) * w ^ n = 0 := by
      intro n hn
      rw [mem_range, not_lt] at hn
      have hp1 : (ascPochhammer ℂ n).eval (-(p : ℂ)) = 0 :=
        (ascPochhammer_eval_eq_zero_iff n (-(p : ℂ))).mpr ⟨p, by omega, by ring⟩
      have hp2 : (ascPochhammer ℂ n).eval (-(p : ℂ) - m) = 0 :=
        (ascPochhammer_eval_eq_zero_iff n (-(p : ℂ) - m)).mpr ⟨p + m, by omega, by push_cast; ring⟩
      have hd1 : DifferentiableAt ℂ (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t)) (p : ℂ) :=
        (ascPochhammer ℂ n).differentiable.comp differentiable_neg (p : ℂ)
      have hd2 : DifferentiableAt ℂ (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t - m)) (p : ℂ) :=
        (ascPochhammer ℂ n).differentiable.comp (differentiable_neg.sub_const (m : ℂ)) (p : ℂ)
      rw [deriv_fun_mul hd1 hd2, hp1, hp2, mul_zero, zero_mul, add_zero, zero_div, zero_mul]
    rw [tsum_eq_sum hzero_outside, sum_range_add]
    have hhead : ∑ x ∈ range m, deriv (fun t : ℂ ↦ (ascPochhammer ℂ x).eval (-t) *
        (ascPochhammer ℂ x).eval (-t - m)) (p : ℂ) / (x ! * Gamma (1 - m + x)) * w ^ x = 0 := by
      refine sum_eq_zero fun n hn ↦ ?_
      have hnm : n < m := mem_range.mp hn
      have hG : Gamma (1 - (m : ℂ) + n) = 0 := by
        have hk : 1 - (m : ℂ) + n = -((m - n - 1 : ℕ) : ℂ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [hk, Gamma_neg_nat_eq_zero]
      simp [hG]
    rw [hhead, zero_add]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpmk : p < m + k := by omega
    have hp1 : (ascPochhammer ℂ (m + k)).eval (-(p : ℂ)) = 0 :=
      (ascPochhammer_eval_eq_zero_iff (m + k) (-(p : ℂ))).mpr ⟨p, hpmk, by ring⟩
    have hd1 : DifferentiableAt ℂ (fun t : ℂ ↦ (ascPochhammer ℂ (m + k)).eval (-t)) (p : ℂ) :=
      (ascPochhammer ℂ (m + k)).differentiable.comp differentiable_neg (p : ℂ)
    have hd2 : DifferentiableAt ℂ
        (fun t : ℂ ↦ (ascPochhammer ℂ (m + k)).eval (-t - m)) (p : ℂ) :=
      (ascPochhammer ℂ (m + k)).differentiable.comp (differentiable_neg.sub_const (m : ℂ)) (p : ℂ)
    rw [deriv_fun_mul hd1 hd2, hp1, zero_mul, add_zero,
      deriv_ascPochhammer_eval_neg_natCast_of_lt hpmk]
    have h2_mul := ascPochhammer_neg_natCast_mul_add' (p + m) (m + k) (by omega)
    rw [show p + m - (m + k) = p - k by omega, Nat.cast_add,
      show -((p : ℂ) + m) = -(p : ℂ) - m by ring] at h2_mul
    have hpk_ne : ((p - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p - k).factorial_ne_zero
    have h2 : (ascPochhammer ℂ (m + k)).eval (-(p : ℂ) - m) =
        (-1 : ℂ) ^ (m + k) * ((p + m)! : ℂ) / ((p - k)! : ℂ) :=
      eq_div_of_mul_eq hpk_ne h2_mul
    have hG : Gamma (1 - (m : ℂ) + ((m + k : ℕ) : ℂ)) = (k ! : ℂ) := by
      rw [show 1 - (m : ℂ) + ((m + k : ℕ) : ℂ) = ((k : ℂ) + 1) by push_cast; ring,
        Gamma_nat_eq_factorial]
    rw [h2, hG]
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hmk_ne : ((m + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + k).factorial_ne_zero
    rw [show (-1 : ℂ) ^ (p + 1 + m + k) = (-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (m + k) by
      rw [← pow_add]; congr 1; omega]
    congr 1
    field_simp [hpk_ne, hk_ne, hmk_ne]
  rw [hsum_L]
  have hsR := (Complex.hasSum_regularizedGaussHGFun (-(p : ℂ)) (-(p : ℂ) - (-(m : ℂ)))
    (1 - (-(m : ℂ))) hw).congr_fun fun n ↦ by rw [coeff_regularizedGaussHGFunSeries]
  have hsum_R :
      regularizedGaussHGFun (-(p : ℂ)) (-(p : ℂ) - (-(m : ℂ))) (1 - (-(m : ℂ))) w =
        ∑ k ∈ range (p + 1),
          ((-1 : ℂ) ^ k * (p ! : ℂ) * ((m + k - p - 1)! : ℂ) /
            (((p - k)! : ℂ) * ((m - p - 1)! : ℂ) * (k ! : ℂ) * ((m + k)! : ℂ))) * w ^ k := by
    rw [← hsR.tsum_eq, tsum_eq_sum (s := range (p + 1))]
    · refine sum_congr rfl fun k hk ↦ ?_
      have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have h1_mul := ascPochhammer_neg_natCast_mul_add' p k hkp
      have hpk_ne : ((p - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p - k).factorial_ne_zero
      have h1 : (ascPochhammer ℂ k).eval (-(p : ℂ)) =
          (-1 : ℂ) ^ k * (p ! : ℂ) / ((p - k)! : ℂ) := eq_div_of_mul_eq hpk_ne h1_mul
      have h2_mul := ascPochhammer_eval_natCast_mul_factorial (m - p) k (by omega)
      rw [Nat.cast_sub hpm.le, show (m : ℂ) - p = -(p : ℂ) - (-(m : ℂ)) by ring] at h2_mul
      have hmp1_ne : ((m - p - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - p - 1).factorial_ne_zero
      have h2 : (ascPochhammer ℂ k).eval (-(p : ℂ) - (-(m : ℂ))) =
          ((m - p + k - 1)! : ℂ) / ((m - p - 1)! : ℂ) := eq_div_of_mul_eq hmp1_ne h2_mul
      rw [show m - p + k - 1 = m + k - p - 1 by omega] at h2
      have hG : Gamma (1 - (-(m : ℂ)) + k) = ((m + k)! : ℂ) := by
        rw [show 1 - (-(m : ℂ)) + (k : ℂ) = (((m + k : ℕ) : ℂ) + 1) by push_cast; ring,
          Gamma_nat_eq_factorial]
      rw [h1, h2, hG]
      have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hmk_ne : ((m + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + k).factorial_ne_zero
      congr 1
      field_simp [hpk_ne, hmp1_ne, hk_ne, hmk_ne]
    · intro k hk
      rw [mem_range, not_lt] at hk
      have hp0 : (ascPochhammer ℂ k).eval (-(p : ℂ)) = 0 :=
        (ascPochhammer_eval_eq_zero_iff k (-(p : ℂ))).mpr ⟨p, hk, by ring⟩
      simp [hp0]
  rw [assocLegendreFirst_def, show ((z - 1) / (z + 1)) = w from rfl, hsum_R]
  have hu_ne : (z + 1) / (z - 1) ≠ 0 := div_ne_zero hzp1_ne hzm1_ne
  have hcp_rel : ((z + 1) / (z - 1)) ^ ((m : ℂ) / 2) * w ^ m =
      ((z + 1) / (z - 1)) ^ (-(m : ℂ) / 2) := by
    have hpow : w ^ m = ((z + 1) / (z - 1)) ^ (-(m : ℂ)) := by
      rw [cpow_neg, cpow_natCast, ← inv_pow, inv_div]
    rw [hpow, ← cpow_add _ _ hu_ne]
    congr 1; ring
  have hLHS_pull :
      ∑ k ∈ range (p + 1),
        ((-1 : ℂ) ^ (p + 1 + m + k) * (p ! : ℂ) * ((m + k - p - 1)! : ℂ) *
          ((p + m)! : ℂ) / (((p - k)! : ℂ) * ((m + k)! : ℂ) * (k ! : ℂ))) * w ^ (m + k) =
      w ^ m * ∑ k ∈ range (p + 1),
        ((-1 : ℂ) ^ (p + 1 + m + k) * (p ! : ℂ) * ((m + k - p - 1)! : ℂ) *
          ((p + m)! : ℂ) / (((p - k)! : ℂ) * ((m + k)! : ℂ) * (k ! : ℂ))) * w ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]; ring
  have hsum_eq :
      ∑ k ∈ range (p + 1),
          ((-1 : ℂ) ^ (p + 1 + m + k) * (p ! : ℂ) * ((m + k - p - 1)! : ℂ) *
            ((p + m)! : ℂ) / (((p - k)! : ℂ) * ((m + k)! : ℂ) * (k ! : ℂ))) * w ^ k =
        (-1 : ℂ) ^ (p + m + 1) * ((p + m)! : ℂ) * ((m - p - 1)! : ℂ) *
          ∑ k ∈ range (p + 1),
            ((-1 : ℂ) ^ k * (p ! : ℂ) * ((m + k - p - 1)! : ℂ) /
              (((p - k)! : ℂ) * ((m - p - 1)! : ℂ) * (k ! : ℂ) * ((m + k)! : ℂ))) * w ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hmp1_ne : ((m - p - 1)! : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (m - p - 1).factorial_ne_zero
    have hpow : (-1 : ℂ) ^ (p + 1 + m + k) = (-1 : ℂ) ^ (p + m + 1) * (-1 : ℂ) ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc]
    congr 1
    field_simp [hmp1_ne]
  rw [hLHS_pull, hsum_eq]
  have hrearr :
      ((z + 1) / (z - 1)) ^ ((m : ℂ) / 2) * ((z + 1) / 2) ^ (p : ℂ) *
          (w ^ m * ((-1 : ℂ) ^ (p + m + 1) * ((p + m)! : ℂ) * ((m - p - 1)! : ℂ) *
            ∑ k ∈ range (p + 1),
              ((-1 : ℂ) ^ k * (p ! : ℂ) * ((m + k - p - 1)! : ℂ) /
                (((p - k)! : ℂ) * ((m - p - 1)! : ℂ) * (k ! : ℂ) * ((m + k)! : ℂ))) * w ^ k)) =
        (-1 : ℂ) ^ (p + m + 1) * ((p + m)! : ℂ) * ((m - p - 1)! : ℂ) *
          ((((z + 1) / (z - 1)) ^ ((m : ℂ) / 2) * w ^ m) * ((z + 1) / 2) ^ (p : ℂ) *
            ∑ k ∈ range (p + 1),
              ((-1 : ℂ) ^ k * (p ! : ℂ) * ((m + k - p - 1)! : ℂ) /
                (((p - k)! : ℂ) * ((m - p - 1)! : ℂ) * (k ! : ℂ) * ((m + k)! : ℂ))) * w ^ k) := by
    ring
  rw [hrearr, hcp_rel]

end Complex

namespace Real

private lemma ofReal_deriv_assocLegendreFirst_degree (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    ((deriv (fun t : ℝ ↦ assocLegendreFirst t μ x) ν : ℝ) : ℂ) =
      deriv (fun t : ℂ ↦ Complex.assocLegendreFirst t (μ : ℂ) (x : ℂ)) (ν : ℂ) := by
  have hr : HasDerivAt (fun t : ℝ ↦ assocLegendreFirst t μ x)
      (deriv (fun t : ℝ ↦ assocLegendreFirst t μ x) ν) ν :=
    ((contDiff_assocLegendreFirst_degree μ hx).differentiable (by simp) ν).hasDerivAt
  have hrC : HasDerivAt (fun t : ℝ ↦ ((assocLegendreFirst t μ x : ℝ) : ℂ))
      ((deriv (fun t : ℝ ↦ assocLegendreFirst t μ x) ν : ℝ) : ℂ) ν := hr.ofReal_comp
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.assocLegendreFirst (t : ℂ) (μ : ℂ) (x : ℂ))
      (deriv (fun t : ℂ ↦ Complex.assocLegendreFirst t (μ : ℂ) (x : ℂ)) (ν : ℂ)) ν := by
    have hx0 : (0 : ℝ) < (x : ℂ).re := by simpa using (by linarith : (0 : ℝ) < x)
    have hC := ((Complex.hasDerivAt_assocLegendreFirst_degree (ν : ℂ) (μ : ℂ) hx0
      ).differentiableAt.hasDerivAt)
    rw [← hC.deriv]
    exact hC.comp_ofReal
  have heq : (fun t : ℝ ↦ ((assocLegendreFirst t μ x : ℝ) : ℂ)) =
      fun t : ℝ ↦ Complex.assocLegendreFirst (t : ℂ) (μ : ℂ) (x : ℂ) :=
    funext fun t ↦ ofReal_assocLegendreFirst t μ hx
  rw [heq] at hrC
  exact hrC.unique hc

/-- Szmytkowski degree derivative in the regime `p < m` (`m ≥ p + 1`) on `(1, ∞)`:
$$\left[\frac{\partial}{\partial \nu} P_\nu^m(x)\right]_{\nu = p} =
(-1)^{p + m + 1} (p + m)!\,(m - p - 1)!\,P_p^{-m}(x).$$ -/
theorem deriv_assocLegendreFirst_degree_natCast_of_lt {p m : ℕ} (hpm : p < m)
    {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ assocLegendreFirst ν (m : ℝ) x) (p : ℝ) =
      (-1 : ℝ) ^ (p + m + 1) * ((p + m)! : ℝ) * ((m - p - 1)! : ℝ) *
        assocLegendreFirst (p : ℝ) (-(m : ℝ)) x := by
  apply Complex.ofReal_injective
  have h1 := ofReal_deriv_assocLegendreFirst_degree (p : ℝ) (m : ℝ) hx
  have hC := Complex.deriv_assocLegendreFirst_degree_natCast_of_lt hpm (z := (x : ℂ))
    (by simpa using (by linarith : (0 : ℝ) < x)) (by exact_mod_cast hx.ne')
  have hP := ofReal_assocLegendreFirst (p : ℝ) (-(m : ℝ)) hx
  push_cast at h1 hP ⊢
  rw [h1, hC, hP]

/-! ### 2. Mixed Partial Commutation on `(1, ∞)` -/

end Real

namespace Complex

private lemma ascPochhammer_eval_eq_prod_real (n : ℕ) (r : ℝ) :
    (ascPochhammer ℝ n).eval r = ∏ j ∈ range n, (r + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ascPochhammer_eval_nonneg_real (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (ascPochhammer ℝ n).eval r := by
  rw [ascPochhammer_eval_eq_prod_real]; exact prod_nonneg fun j _ ↦ by positivity

private lemma ascPochhammer_eval_mono_real (n : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (ascPochhammer ℝ n).eval r ≤ (ascPochhammer ℝ n).eval R := by
  rw [ascPochhammer_eval_eq_prod_real, ascPochhammer_eval_eq_prod_real]
  gcongr with j _

private lemma ascPochhammer_ofReal'' (n : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma norm_ascPochhammer_eval_le' (n : ℕ) (a : ℂ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval ‖a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hnorm : ‖a + (n : ℂ)‖ ≤ ‖a‖ + n := by
      simpa [Complex.norm_natCast] using norm_add_le a (n : ℂ)
    exact mul_le_mul ih hnorm (norm_nonneg _) (ascPochhammer_eval_nonneg_real n (norm_nonneg a))

private lemma norm_deriv_ascPochhammer_eval_neg_le' {R : ℝ} (hR : 1 ≤ R) (n : ℕ) {ν : ℂ}
    (hν : ‖ν‖ ≤ R) :
    ‖deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t)) ν‖ ≤
      (n : ℝ) * (ascPochhammer ℝ n).eval R := by
  have hfun : (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t)) =
      fun t : ℂ ↦ (-1 : ℂ) ^ n * ∏ j ∈ range n, (t - (j : ℂ)) :=
    funext (ascPochhammer_eval_neg_eq' n)
  rw [hfun, deriv_const_mul_field', norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hd : HasDerivAt (fun t : ℂ ↦ ∏ j ∈ range n, (t - (j : ℂ)))
      (∑ j ∈ range n, ∏ i ∈ (range n).erase j, (ν - (i : ℂ))) ν := by
    simpa using HasDerivAt.fun_finsetProd (u := range n) (f := fun j (t : ℂ) ↦ t - (j : ℂ))
      (f' := fun _ ↦ (1 : ℂ)) (fun j _ ↦ (hasDerivAt_id ν).sub_const (j : ℂ))
  rw [hd.deriv]
  calc ‖∑ j ∈ range n, ∏ i ∈ (range n).erase j, (ν - (i : ℂ))‖
      ≤ ∑ j ∈ range n, ∏ i ∈ (range n).erase j, ‖ν - (i : ℂ)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ norm_prod_le _ _)
    _ ≤ ∑ _j ∈ range n, (ascPochhammer ℝ n).eval R := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [ascPochhammer_eval_eq_prod_real,
          ← mul_prod_erase (range n) (fun i : ℕ ↦ R + i) hj]
        calc ∏ i ∈ (range n).erase j, ‖ν - (i : ℂ)‖
            ≤ ∏ i ∈ (range n).erase j, (R + i) := by
              gcongr with i _
              calc ‖ν - (i : ℂ)‖ ≤ ‖ν‖ + ‖(i : ℂ)‖ := norm_sub_le _ _
                _ ≤ R + i := by rw [Complex.norm_natCast]; exact add_le_add hν le_rfl
          _ ≤ (R + j) * ∏ i ∈ (range n).erase j, (R + i) :=
              le_mul_of_one_le_left (prod_nonneg fun i _ ↦ by positivity) (by linarith)
    _ = (n : ℝ) * (ascPochhammer ℝ n).eval R := by simp

private lemma summable_regularizedGaussHGFun_majorant' (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (c : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + M) /
      (n ! * ‖Gamma (c + n)‖) * r ^ n) := by
  have hc : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  have hs := (((Complex.hasSum_regularizedGaussHGFun (R : ℂ) (R + M : ℂ) c hc).congr_fun
    fun n ↦ by rw [coeff_regularizedGaussHGFunSeries]).summable).norm
  refine hs.congr fun n ↦ ?_
  have h1 : (ascPochhammer ℂ n).eval (R : ℂ) = (((ascPochhammer ℝ n).eval R : ℝ) : ℂ) :=
    (ascPochhammer_ofReal'' n R).symm
  have h2 : (ascPochhammer ℂ n).eval ((R : ℂ) + (M : ℂ)) =
      (((ascPochhammer ℝ n).eval (R + M) : ℝ) : ℂ) := by rw [← ofReal_add, ascPochhammer_ofReal'']
  have hR_nn : 0 ≤ (ascPochhammer ℝ n).eval R := ascPochhammer_eval_nonneg_real n hR
  have hRM_nn : 0 ≤ (ascPochhammer ℝ n).eval (R + M) :=
    ascPochhammer_eval_nonneg_real n (add_nonneg hR hM)
  rw [h1, h2, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hR_nn,
    Real.norm_of_nonneg hRM_nn, Real.norm_of_nonneg hr0]

private lemma norm_deriv_poly_pair_le {R : ℝ} (hR : 1 ≤ R) (μ : ℂ) (n : ℕ) {ν : ℂ}
    (hν : ‖ν‖ ≤ R) :
    ‖deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t) *
        (ascPochhammer ℂ n).eval (-t - μ)) ν‖ ≤
      2 * (n : ℝ) * (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) := by
  have hR0 : 0 ≤ R := by linarith
  have htmR : ‖ν + μ‖ ≤ R + ‖μ‖ := (norm_add_le ν μ).trans (by linarith)
  have hd1_poly (z : ℂ) : HasDerivAt (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s))
      (-(ascPochhammer ℂ n).derivative.eval (-z)) z := by
    have hneg : HasDerivAt (fun s : ℂ ↦ -s) (-1 : ℂ) z := (hasDerivAt_id z).neg
    have hp := (ascPochhammer ℂ n).hasDerivAt (-z)
    exact (hp.comp z hneg).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s))
      (deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s)) ν) ν := by
    rw [(hd1_poly ν).deriv]; exact hd1_poly ν
  have hd2 : HasDerivAt (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s - μ))
      (deriv (fun s : ℂ ↦ (ascPochhammer ℂ n).eval (-s)) (ν + μ)) ν := by
    rw [(hd1_poly (ν + μ)).deriv]
    have hsub : HasDerivAt (fun s : ℂ ↦ -s - μ) (-1 : ℂ) ν := (hasDerivAt_id ν).neg.sub_const μ
    have hp := (ascPochhammer ℂ n).hasDerivAt (-ν - μ)
    refine (hp.comp ν hsub).congr_deriv ?_
    rw [show -(ν + μ) = -ν - μ by ring]; ring
  have hdm :
      deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t) * (ascPochhammer ℂ n).eval (-t - μ)) ν =
        deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) ν * (ascPochhammer ℂ n).eval (-ν - μ) +
        (ascPochhammer ℂ n).eval (-ν) *
          deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) (ν + μ) :=
    (hd1.mul hd2).deriv
  rw [hdm]
  have hA1 := norm_deriv_ascPochhammer_eval_neg_le' hR n hν
  have hA2 : ‖(ascPochhammer ℂ n).eval (-ν - μ)‖ ≤ (ascPochhammer ℝ n).eval (R + ‖μ‖) :=
    (norm_ascPochhammer_eval_le' n _).trans (ascPochhammer_eval_mono_real n (norm_nonneg _)
      (by rw [show -ν - μ = -(ν + μ) by ring, norm_neg]; exact htmR))
  have hB1 : ‖(ascPochhammer ℂ n).eval (-ν)‖ ≤ (ascPochhammer ℝ n).eval R :=
    (norm_ascPochhammer_eval_le' n _).trans
      (by rw [norm_neg]; exact ascPochhammer_eval_mono_real n (norm_nonneg _) hν)
  have hB2 := norm_deriv_ascPochhammer_eval_neg_le' (le_add_of_le_of_nonneg hR (norm_nonneg μ))
    n htmR
  have hR_nn : 0 ≤ (ascPochhammer ℝ n).eval R := ascPochhammer_eval_nonneg_real n hR0
  have hRM_nn : 0 ≤ (ascPochhammer ℝ n).eval (R + ‖μ‖) :=
    ascPochhammer_eval_nonneg_real n (add_nonneg hR0 (norm_nonneg μ))
  calc ‖deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) ν * (ascPochhammer ℂ n).eval (-ν - μ) +
        (ascPochhammer ℂ n).eval (-ν) * deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) (ν + μ)‖
      ≤ ‖deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) ν‖ * ‖(ascPochhammer ℂ n).eval (-ν - μ)‖ +
          ‖(ascPochhammer ℂ n).eval (-ν)‖ *
            ‖deriv (fun s ↦ (ascPochhammer ℂ n).eval (-s)) (ν + μ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ((n : ℝ) * (ascPochhammer ℝ n).eval R) * (ascPochhammer ℝ n).eval (R + ‖μ‖) +
          (ascPochhammer ℝ n).eval R * ((n : ℝ) * (ascPochhammer ℝ n).eval (R + ‖μ‖)) := by gcongr
    _ = 2 * (n : ℝ) * (ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) := by ring

private lemma summable_geom_pow_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * q ^ n) := by
  have hq : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  exact summable_pow_mul_geometric_of_norm_lt_one 2 hq

private lemma add_one_div_two_re_pos' {z : ℂ} (hz : 0 < z.re) :
    0 < ((z + 1) / 2).re := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re, add_re, one_re]; linarith

private lemma mixed_partial_regularizedGaussHGFun (ν₀ μ c : ℂ) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    HasDerivAt
      (fun w : ℂ ↦ deriv (fun t : ℂ ↦ regularizedGaussHGFun (-t) (-t - μ) c w) ν₀)
      (deriv (fun t : ℂ ↦ deriv (fun w : ℂ ↦ regularizedGaussHGFun (-t) (-t - μ) c w) w₀) ν₀)
      w₀ := by
  let R : ℝ := max 1 (‖ν₀‖ + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  let r : ℝ := (‖w₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hw₀_lt_r : ‖w₀‖ < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let s : ℝ := (r + 1) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hr_lt_s : r < s := by dsimp [s]; linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hq_norm : r / s < 1 := (div_lt_one hs_pos).mpr hr_lt_s
  have hsum_q := summable_geom_pow_two_mul (div_nonneg hr0 hs_pos.le) hq_norm
  let C2 : ℝ := 2 * ∑' k : ℕ, (k : ℝ) ^ 2 * (r / s) ^ k
  have hC2_bd : ∀ n : ℕ, 2 * (n : ℝ) * (n : ℝ) * r ^ n ≤ C2 * s ^ n := fun n ↦ by
    have hle : (n : ℝ) ^ 2 * (r / s) ^ n ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * (r / s) ^ k :=
      hsum_q.le_tsum n (fun k _ ↦ by positivity)
    have hdiv : (r / s) ^ n * s ^ n = r ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hs_pos.ne']
    calc 2 * (n : ℝ) * (n : ℝ) * r ^ n
        = 2 * ((n : ℝ) ^ 2 * ((r / s) ^ n * s ^ n)) := by rw [hdiv]; ring
      _ = 2 * ((n : ℝ) ^ 2 * (r / s) ^ n) * s ^ n := by ring
      _ ≤ C2 * s ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle' := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
          simpa [C2] using hle'
  let a : ℕ → ℂ → ℂ := fun n t ↦
    deriv (fun τ : ℂ ↦ (ascPochhammer ℂ n).eval (-τ) *
      (ascPochhammer ℂ n).eval (-τ - μ)) t / (n ! * Gamma (c + n))
  let f1 : ℕ → ℂ → ℂ := fun n w ↦ a n ν₀ * w ^ n
  let f1' : ℕ → ℂ → ℂ := fun n w ↦ a n ν₀ * ((n : ℂ) * w ^ (n - 1))
  let u1 : ℕ → ℝ := fun n ↦
    (C2 / r) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval (R + ‖μ‖) /
      (n ! * ‖Gamma (c + n)‖) * s ^ n)
  have hu1 : Summable u1 :=
    (summable_regularizedGaussHGFun_majorant' R ‖μ‖ hR0 (norm_nonneg μ) c hs0 hs1).mul_left
      (C2 / r)
  have hf1_deriv : ∀ n w, w ∈ Metric.ball (0 : ℂ) r → HasDerivAt (f1 n) (f1' n w) w := by
    intro n w _
    exact ((hasDerivAt_pow n w).const_mul (a n ν₀))
  have hf1_bd : ∀ n w, w ∈ Metric.ball (0 : ℂ) r → ‖f1' n w‖ ≤ u1 n := by
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    cases n with
    | zero =>
      simp only [f1', u1, Nat.cast_zero, zero_mul, mul_zero, norm_zero, ascPochhammer_zero,
        eval_one, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul, add_zero, pow_zero]
      have hC2_nn : 0 ≤ C2 := mul_nonneg (by norm_num) (tsum_nonneg fun k ↦ by positivity)
      exact mul_nonneg (div_nonneg hC2_nn hr0) (div_nonneg zero_le_one (by positivity))
    | succ n =>
      have hν₀ : ‖ν₀‖ ≤ R := by dsimp [R]; linarith [le_max_right (1 : ℝ) (‖ν₀‖ + 1)]
      have hpoly := norm_deriv_poly_pair_le hR1 μ (n + 1) hν₀
      have hR_nn : 0 ≤ (ascPochhammer ℝ (n + 1)).eval R :=
        ascPochhammer_eval_nonneg_real (n + 1) hR0
      have hRM_nn : 0 ≤ (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) :=
        ascPochhammer_eval_nonneg_real (n + 1) (add_nonneg hR0 (norm_nonneg μ))
      dsimp only [f1', u1, a]
      rw [Nat.add_sub_cancel, norm_mul, norm_mul, norm_div, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast]
      have hwn : ‖w‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg w) hw.le n
      have hpow_r : r ^ (n + 1) = r * r ^ n := by ring
      have hC2' : 2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n ≤
          (C2 / r) * s ^ (n + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
        calc (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n) * r
            = 2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by rw [hpow_r]; ring
          _ ≤ C2 * s ^ (n + 1) := hC2_bd (n + 1)
      have hpoly' :
          ‖deriv (fun τ : ℂ ↦ eval (-τ) (ascPochhammer ℂ (n + 1)) *
              eval (-τ - μ) (ascPochhammer ℂ (n + 1))) ν₀‖ ≤
            2 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R *
              (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) := hpoly
      calc ‖deriv (fun τ : ℂ ↦ eval (-τ) (ascPochhammer ℂ (n + 1)) *
              eval (-τ - μ) (ascPochhammer ℂ (n + 1))) ν₀‖ /
            ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖) * (((n + 1 : ℕ) : ℝ) * ‖w‖ ^ n)
          ≤ (2 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R *
                (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖)) /
              ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖) *
              (((n + 1 : ℕ) : ℝ) * r ^ n) := by gcongr
        _ = ((ascPochhammer ℝ (n + 1)).eval R * (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
                ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖)) *
              (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
        _ ≤ ((ascPochhammer ℝ (n + 1)).eval R * (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
                ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖)) *
              ((C2 / r) * s ^ (n + 1)) := by gcongr
        _ = (C2 / r) * ((ascPochhammer ℝ (n + 1)).eval R *
              (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
              ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖) * s ^ (n + 1)) := by ring
  have hf1_0 : Summable (fun n ↦ f1 n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [mem_singleton] at hn
    simp [f1, zero_pow hn]
  have hd_w := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) r) (y₀ := 0) hu1
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected hf1_deriv hf1_bd
    (Metric.mem_ball_self hr_pos) hf1_0 (by rw [Metric.mem_ball, dist_zero_right]; exact hw₀_lt_r)
  have hfun1 : (fun w : ℂ ↦ deriv (fun t : ℂ ↦ regularizedGaussHGFun (-t) (-t - μ) c w) ν₀) =ᶠ[𝓝 w₀]
      fun w : ℂ ↦ ∑' n, f1 n w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by rw [Metric.mem_ball, dist_zero_right]; exact hw₀_lt_r : w₀ ∈ Metric.ball (0 : ℂ) r)]
      with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_regularizedGaussHGFun_degree ν₀ μ c (lt_trans hw hr1)).deriv
  have hd_left : HasDerivAt
      (fun w : ℂ ↦ deriv (fun t : ℂ ↦ regularizedGaussHGFun (-t) (-t - μ) c w) ν₀)
      (∑' n : ℕ, f1' n w₀) w₀ := hd_w.congr_of_eventuallyEq hfun1
  let b : ℕ → ℂ → ℂ := fun n t ↦
    ((ascPochhammer ℂ (n + 1)).eval (-t) * (ascPochhammer ℂ (n + 1)).eval (-t - μ)) /
      ((n + 1 : ℕ)! * Gamma (c + ((n + 1 : ℕ) : ℂ))) * ((n + 1 : ℂ) * w₀ ^ n)
  let b' : ℕ → ℂ → ℂ := fun n t ↦
    a (n + 1) t * ((n + 1 : ℂ) * w₀ ^ n)
  have hdiff_poly_succ : ∀ n : ℕ, Differentiable ℂ
      (fun τ : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval (-τ) *
        (ascPochhammer ℂ (n + 1)).eval (-τ - μ)) := fun n ↦
    ((ascPochhammer ℂ (n + 1)).differentiable.comp differentiable_neg).mul
      ((ascPochhammer ℂ (n + 1)).differentiable.comp (differentiable_neg.sub_const μ))
  have hb_deriv : ∀ n t, t ∈ Metric.ball (0 : ℂ) R → HasDerivAt (b n) (b' n t) t := fun n t _ ↦
    (((hdiff_poly_succ n t).hasDerivAt.div_const _).mul_const _)
  have hb_bd : ∀ n t, t ∈ Metric.ball (0 : ℂ) R → ‖b' n t‖ ≤ u1 (n + 1) := by
    intro n t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have hpoly := norm_deriv_poly_pair_le hR1 μ (n + 1) ht.le
    have hR_nn : 0 ≤ (ascPochhammer ℝ (n + 1)).eval R :=
      ascPochhammer_eval_nonneg_real (n + 1) hR0
    have hRM_nn : 0 ≤ (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) :=
      ascPochhammer_eval_nonneg_real (n + 1) (add_nonneg hR0 (norm_nonneg μ))
    dsimp only [b', u1, a]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    have hwn : ‖w₀‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg w₀) hw₀_lt_r.le n
    have hpow_r : r ^ (n + 1) = r * r ^ n := by ring
    have hC2' : 2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n ≤
        (C2 / r) * s ^ (n + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
      calc (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n) * r
          = 2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by rw [hpow_r]; ring
        _ ≤ C2 * s ^ (n + 1) := hC2_bd (n + 1)
    calc ‖deriv (fun τ : ℂ ↦ eval (-τ) (ascPochhammer ℂ (n + 1)) *
            eval (-τ - μ) (ascPochhammer ℂ (n + 1))) t‖ /
          ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖) * ((n + 1 : ℕ) * ‖w₀‖ ^ n)
        ≤ (2 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R *
              (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖)) /
            ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖) *
            (((n + 1 : ℕ) : ℝ) * r ^ n) := by gcongr
      _ = ((ascPochhammer ℝ (n + 1)).eval R * (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
              ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖)) *
            (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
      _ ≤ ((ascPochhammer ℝ (n + 1)).eval R * (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
              ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖)) *
            ((C2 / r) * s ^ (n + 1)) := by gcongr
      _ = (C2 / r) * ((ascPochhammer ℝ (n + 1)).eval R *
            (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
            ((n + 1 : ℕ)! * ‖Gamma (c + ((n + 1 : ℕ) : ℂ))‖) * s ^ (n + 1)) := by ring
  have hb0 : Summable (fun n ↦ b n 0) :=
    (hasSum_deriv_regularizedGaussHGFun_arg (-0) (-0 - μ) c hw₀).summable.congr fun n ↦ by
      simp only [b]; push_cast; ring
  have hν₀R : ν₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (lt_add_one ‖ν₀‖) (le_max_right _ _)
  have hd_ν := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0)
    (hu1.comp_injective Nat.succ_injective) Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hb_deriv hb_bd (Metric.mem_ball_self (by linarith))
    hb0 hν₀R
  have hfun2 : (fun t : ℂ ↦ deriv (fun w : ℂ ↦ regularizedGaussHGFun (-t) (-t - μ) c w) w₀) =
      fun t : ℂ ↦ ∑' n, b n t := by
    ext t
    rw [(hasDerivAt_regularizedGaussHGFun_arg (-t) (-t - μ) c hw₀).deriv]
    refine tsum_congr fun n ↦ ?_
    simp only [b]; push_cast; ring
  rw [hfun2, hd_ν.deriv]
  have htsum_eq : ∑' n : ℕ, f1' n w₀ = ∑' n : ℕ, b' n ν₀ := by
    have hsum_f1' : Summable (fun n ↦ f1' n w₀) :=
      .of_norm_bounded hu1 fun n ↦ hf1_bd n w₀ (by
        rw [Metric.mem_ball, dist_zero_right]; exact hw₀_lt_r)
    rw [← hsum_f1'.sum_add_tsum_nat_add 1]
    have hf0 : f1' 0 w₀ = 0 := by simp [f1']
    rw [Finset.sum_range_one, hf0, zero_add]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f1', b']
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rwa [← htsum_eq]

private lemma hasDerivAt_comm_assocLegendreFirst (ν₀ μ : ℂ) {z₀ : ℂ} (hz₀ : 1 < z₀.re) :
    DifferentiableAt ℂ
        (fun z : ℂ ↦ deriv (fun ν : ℂ ↦ assocLegendreFirst ν μ z) ν₀) z₀ ∧
      DifferentiableAt ℂ
        (fun ν : ℂ ↦ deriv (fun z : ℂ ↦ assocLegendreFirst ν μ z) z₀) ν₀ ∧
      deriv (fun z : ℂ ↦ deriv (fun ν : ℂ ↦ assocLegendreFirst ν μ z) ν₀) z₀ =
        deriv (fun ν : ℂ ↦ deriv (fun z : ℂ ↦ assocLegendreFirst ν μ z) z₀) ν₀ := by
  have hz_pos : 0 < z₀.re := by linarith
  have hzm1_ne : z₀ - 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have hzp1_ne : z₀ + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [add_re, one_re, zero_re] at this; linarith
  have h2_ne : (z₀ + 1) / 2 ≠ 0 := div_ne_zero hzp1_ne two_ne_zero
  let A : ℂ → ℂ := fun z ↦ ((z + 1) / (z - 1)) ^ (μ / 2)
  let B : ℂ → ℂ → ℂ := fun ν z ↦ ((z + 1) / 2) ^ ν
  let F : ℂ → ℂ → ℂ := fun ν z ↦
    regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) ((z - 1) / (z + 1))
  let w : ℂ → ℂ := fun z ↦ (z - 1) / (z + 1)
  have hw0 : ‖w z₀‖ < 1 := norm_sub_one_div_add_one_lt_one hz_pos
  have hw_deriv : HasDerivAt w (2 / (z₀ + 1) ^ 2) z₀ := by
    have h := ((hasDerivAt_id z₀).sub_const 1).div ((hasDerivAt_id z₀).add_const 1) hzp1_ne
    refine h.congr_deriv ?_; dsimp; ring
  have hA_an : AnalyticAt ℂ A z₀ :=
    ((analyticAt_id.add analyticAt_const).div (analyticAt_id.sub analyticAt_const) hzm1_ne).cpow
      (analyticAt_const (v := μ / 2)) (Or.inl (add_one_div_sub_one_re_pos hz₀))
  have hA_diff : DifferentiableAt ℂ A z₀ := hA_an.differentiableAt
  have hB_z (ν : ℂ) : HasDerivAt (fun z ↦ B ν z)
      (ν * ((z₀ + 1) / 2) ^ (ν - 1) * (1 / 2)) z₀ := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (z + 1) / 2) (1 / 2) z₀ :=
      ((hasDerivAt_id z₀).add_const 1).div_const 2
    exact (hlin.cpow_const (Or.inl (add_one_div_two_re_pos' hz_pos))).congr_deriv (by ring)
  have hB_ν (ν z : ℂ) (hz : 0 < z.re) : HasDerivAt (fun t ↦ B t z)
      (B ν z * log ((z + 1) / 2)) ν := by
    have hz2_ne : (z + 1) / 2 ≠ 0 := fun h ↦ by
      have := add_one_div_two_re_pos' hz; rw [h, zero_re] at this; exact this.false
    simpa [mul_comm] using (hasDerivAt_id ν).const_cpow (Or.inl hz2_ne)
  have hF_w (ν : ℂ) : HasDerivAt (fun w' ↦ regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w')
      (deriv (fun w' ↦ regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w') (w z₀)) (w z₀) :=
    (hasDerivAt_regularizedGaussHGFun_arg (-ν) (-ν - μ) (1 - μ) hw0).differentiableAt.hasDerivAt
  have hF_z (ν : ℂ) : HasDerivAt (fun z ↦ F ν z)
      (deriv (fun w' ↦ regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w') (w z₀) *
        (2 / (z₀ + 1) ^ 2)) z₀ :=
    (hF_w ν).comp z₀ hw_deriv
  have hF_ν (ν z : ℂ) (hz : 0 < z.re) : HasDerivAt (fun t ↦ F t z)
      (deriv (fun t ↦ regularizedGaussHGFun (-t) (-t - μ) (1 - μ) (w z)) ν) ν :=
    (hasDerivAt_regularizedGaussHGFun_degree ν μ (1 - μ)
      (norm_sub_one_div_add_one_lt_one hz)).differentiableAt.hasDerivAt
  have hF_z_deriv_ν : HasDerivAt
      (fun ν ↦ deriv (fun w' ↦ regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w') (w z₀))
      (deriv (fun t ↦ deriv (fun w' ↦ regularizedGaussHGFun (-t) (-t - μ) (1 - μ) w') (w z₀))
        ν₀) ν₀ := by
    let b : ℕ → ℂ → ℂ := fun n t ↦
      ((ascPochhammer ℂ (n + 1)).eval (-t) * (ascPochhammer ℂ (n + 1)).eval (-t - μ)) /
        ((n + 1 : ℕ)! * Gamma (1 - μ + ((n + 1 : ℕ) : ℂ))) * ((n + 1 : ℂ) * (w z₀) ^ n)
    have hfun : (fun ν ↦ deriv (fun w' ↦ regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w') (w z₀)) =
        fun ν ↦ ∑' n, b n ν := by
      ext ν
      rw [(hasDerivAt_regularizedGaussHGFun_arg (-ν) (-ν - μ) (1 - μ) hw0).deriv]
      refine tsum_congr fun n ↦ ?_
      simp only [b]; push_cast; ring
    let R : ℝ := max 1 (‖ν₀‖ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR0 : 0 ≤ R := by linarith
    let r : ℝ := (‖w z₀‖ + 1) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hw_lt_r : ‖w z₀‖ < r := by dsimp [r]; linarith
    have hr_pos : 0 < r := by dsimp [r]; positivity
    let s : ℝ := (r + 1) / 2
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hsum_q := summable_geom_pow_two_mul (div_nonneg hr0 hs_pos.le) ((div_lt_one hs_pos).mpr
      (by dsimp [s]; linarith))
    let C2 : ℝ := 2 * ∑' k : ℕ, (k : ℝ) ^ 2 * (r / s) ^ k
    have hC2_bd : ∀ n : ℕ, 2 * (n : ℝ) * (n : ℝ) * r ^ n ≤ C2 * s ^ n := fun n ↦ by
      have hle := hsum_q.le_tsum n (fun k _ ↦ by positivity)
      have hdiv : (r / s) ^ n * s ^ n = r ^ n := by
        rw [← mul_pow, div_mul_cancel₀ _ hs_pos.ne']
      calc 2 * (n : ℝ) * (n : ℝ) * r ^ n
          = 2 * ((n : ℝ) ^ 2 * ((r / s) ^ n * s ^ n)) := by rw [hdiv]; ring
        _ = 2 * ((n : ℝ) ^ 2 * (r / s) ^ n) * s ^ n := by ring
        _ ≤ C2 * s ^ n := mul_le_mul_of_nonneg_right
            (by simpa [C2] using mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
            (by positivity)
    let u : ℕ → ℝ := fun n ↦ (C2 / r) * ((ascPochhammer ℝ (n + 1)).eval R *
      (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
      ((n + 1 : ℕ)! * ‖Gamma (1 - μ + ((n + 1 : ℕ) : ℂ))‖) * s ^ (n + 1))
    have hu : Summable u :=
      ((summable_regularizedGaussHGFun_majorant' R ‖μ‖ hR0 (norm_nonneg μ) (1 - μ) hs0 hs1
        ).comp_injective Nat.succ_injective).mul_left (C2 / r)
    have hdiff_poly_succ : ∀ n : ℕ, Differentiable ℂ
        (fun τ : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval (-τ) *
          (ascPochhammer ℂ (n + 1)).eval (-τ - μ)) := fun n ↦
      ((ascPochhammer ℂ (n + 1)).differentiable.comp differentiable_neg).mul
        ((ascPochhammer ℂ (n + 1)).differentiable.comp (differentiable_neg.sub_const μ))
    have hb0 : Summable (fun n ↦ b n 0) :=
      (hasSum_deriv_regularizedGaussHGFun_arg (-0) (-0 - μ) (1 - μ) hw0).summable.congr
        fun n ↦ by simp only [b]; push_cast; ring
    have hν₀R : ν₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le (lt_add_one ‖ν₀‖) (le_max_right _ _)
    have hdiff_at : DifferentiableAt ℂ (fun ν ↦ ∑' n, b n ν) ν₀ := by
      refine (hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu
        Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
        (fun n t _ ↦ ((hdiff_poly_succ n t).hasDerivAt.div_const _).mul_const _)
        (fun n t ht ↦ ?_) (Metric.mem_ball_self (by linarith)) hb0 hν₀R).differentiableAt
      rw [Metric.mem_ball, dist_zero_right] at ht
      have hpoly := norm_deriv_poly_pair_le hR1 μ (n + 1) ht.le
      have hR_nn := ascPochhammer_eval_nonneg_real (n + 1) hR0
      have hRM_nn := ascPochhammer_eval_nonneg_real (n + 1) (add_nonneg hR0 (norm_nonneg μ))
      dsimp only [u]
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
        show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      have hwn : ‖w z₀‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hw_lt_r.le n
      have hpow_r : r ^ (n + 1) = r * r ^ n := by ring
      have hC2' : 2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n ≤
          (C2 / r) * s ^ (n + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
        calc (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n) * r
            = 2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by rw [hpow_r]; ring
          _ ≤ C2 * s ^ (n + 1) := hC2_bd (n + 1)
      calc ‖deriv (fun τ : ℂ ↦ eval (-τ) (ascPochhammer ℂ (n + 1)) *
              eval (-τ - μ) (ascPochhammer ℂ (n + 1))) t‖ /
            ((n + 1 : ℕ)! * ‖Gamma (1 - μ + ((n + 1 : ℕ) : ℂ))‖) * ((n + 1 : ℕ) * ‖w z₀‖ ^ n)
          ≤ (2 * ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval R *
                (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖)) /
              ((n + 1 : ℕ)! * ‖Gamma (1 - μ + ((n + 1 : ℕ) : ℂ))‖) *
              (((n + 1 : ℕ) : ℝ) * r ^ n) := by gcongr
        _ = ((ascPochhammer ℝ (n + 1)).eval R * (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
                ((n + 1 : ℕ)! * ‖Gamma (1 - μ + ((n + 1 : ℕ) : ℂ))‖)) *
              (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
        _ ≤ ((ascPochhammer ℝ (n + 1)).eval R * (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
                ((n + 1 : ℕ)! * ‖Gamma (1 - μ + ((n + 1 : ℕ) : ℂ))‖)) *
              ((C2 / r) * s ^ (n + 1)) := by gcongr
        _ = (C2 / r) * ((ascPochhammer ℝ (n + 1)).eval R *
              (ascPochhammer ℝ (n + 1)).eval (R + ‖μ‖) /
              ((n + 1 : ℕ)! * ‖Gamma (1 - μ + ((n + 1 : ℕ) : ℂ))‖) * s ^ (n + 1)) := by ring
    rw [hfun]
    exact hdiff_at.hasDerivAt
  have hF_ν_z : HasDerivAt (fun z ↦ deriv (fun t ↦ F t z) ν₀)
      (deriv (fun t ↦ deriv (fun w' ↦ regularizedGaussHGFun (-t) (-t - μ) (1 - μ) w') (w z₀)) ν₀ *
        (2 / (z₀ + 1) ^ 2)) z₀ :=
    (mixed_partial_regularizedGaussHGFun ν₀ μ (1 - μ) hw0).comp z₀ hw_deriv
  have hpow : ((z₀ + 1) / 2) ^ (ν₀ - 1) * ((z₀ + 1) / 2) = B ν₀ z₀ := by
    dsimp only [B]; rw [sub_eq_add_neg, cpow_add _ _ h2_ne, cpow_neg, cpow_one]
    field_simp [h2_ne]
  have hhalf : (1 / 2 : ℂ) = ((z₀ + 1) / 2) / (z₀ + 1) := by field_simp [hzp1_ne]
  have hB_z_ν : HasDerivAt (fun ν ↦ deriv (fun z ↦ B ν z) z₀)
      (deriv (fun ν ↦ B ν z₀) ν₀ * ν₀ / (z₀ + 1) + B ν₀ z₀ / (z₀ + 1)) ν₀ := by
    have hfn : (fun ν ↦ deriv (fun z ↦ B ν z) z₀) =
        fun ν ↦ ν * ((z₀ + 1) / 2) ^ (ν - 1) * (1 / 2) :=
      funext fun ν ↦ (hB_z ν).deriv
    rw [hfn]
    have hB_m1 : HasDerivAt (fun ν ↦ ((z₀ + 1) / 2) ^ (ν - 1))
        (((z₀ + 1) / 2) ^ (ν₀ - 1) * log ((z₀ + 1) / 2)) ν₀ := by
      simpa [mul_comm] using ((hasDerivAt_id ν₀).sub_const 1).const_cpow (Or.inl h2_ne)
    have hd := (((hasDerivAt_id ν₀).mul hB_m1).mul_const (1 / 2))
    refine hd.congr_deriv ?_
    rw [(hB_ν ν₀ z₀ hz_pos).deriv]
    calc (1 * ((z₀ + 1) / 2) ^ (ν₀ - 1) + ν₀ * (((z₀ + 1) / 2) ^ (ν₀ - 1) * log ((z₀ + 1) / 2))) *
          (1 / 2)
        = (1 * (((z₀ + 1) / 2) ^ (ν₀ - 1) * (1 / 2)) +
            ν₀ * ((((z₀ + 1) / 2) ^ (ν₀ - 1) * (1 / 2)) * log ((z₀ + 1) / 2))) := by ring
      _ = (((z₀ + 1) / 2) ^ (ν₀ - 1) * ((z₀ + 1) / 2) / (z₀ + 1) +
            ν₀ * ((((z₀ + 1) / 2) ^ (ν₀ - 1) * ((z₀ + 1) / 2) / (z₀ + 1)) *
              log ((z₀ + 1) / 2))) := by rw [hhalf]; ring
      _ = (B ν₀ z₀ / (z₀ + 1) + ν₀ * (B ν₀ z₀ / (z₀ + 1) * log ((z₀ + 1) / 2))) := by rw [hpow]
      _ = B ν₀ z₀ * log ((z₀ + 1) / 2) * ν₀ / (z₀ + 1) + B ν₀ z₀ / (z₀ + 1) := by ring
  have hB_ν_z : HasDerivAt (fun z ↦ deriv (fun ν ↦ B ν z) ν₀)
      (deriv (fun ν ↦ B ν z₀) ν₀ * ν₀ / (z₀ + 1) + B ν₀ z₀ / (z₀ + 1)) z₀ := by
    have hfn : (fun z ↦ deriv (fun ν ↦ B ν z) ν₀) =ᶠ[𝓝 z₀]
        fun z ↦ B ν₀ z * log ((z + 1) / 2) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_pos]
        with z hz
      exact (hB_ν ν₀ z hz).deriv
    have hlog : HasDerivAt (fun z ↦ log ((z + 1) / 2)) (1 / (z₀ + 1)) z₀ := by
      have hlin : HasDerivAt (fun z : ℂ ↦ (z + 1) / 2) (1 / 2) z₀ :=
        ((hasDerivAt_id z₀).add_const 1).div_const 2
      have hd := HasDerivAt.clog hlin (Or.inl (add_one_div_two_re_pos' hz_pos))
      refine hd.congr_deriv ?_; field_simp [hzp1_ne]
    have hd := (hB_z ν₀).mul hlog
    refine (hd.congr_of_eventuallyEq hfn).congr_deriv ?_
    rw [(hB_ν ν₀ z₀ hz_pos).deriv]
    calc ν₀ * ((z₀ + 1) / 2) ^ (ν₀ - 1) * (1 / 2) * log ((z₀ + 1) / 2) + B ν₀ z₀ * (1 / (z₀ + 1))
        = ν₀ * (((z₀ + 1) / 2) ^ (ν₀ - 1) * ((z₀ + 1) / 2)) * log ((z₀ + 1) / 2) / (z₀ + 1) +
            B ν₀ z₀ / (z₀ + 1) := by rw [hhalf]; ring
      _ = B ν₀ z₀ * log ((z₀ + 1) / 2) * ν₀ / (z₀ + 1) + B ν₀ z₀ / (z₀ + 1) := by
          rw [hpow]; ring
  have hP_z (ν : ℂ) : HasDerivAt (fun z ↦ assocLegendreFirst ν μ z)
      (deriv A z₀ * (B ν z₀ * F ν z₀) +
        A z₀ * (deriv (fun z ↦ B ν z) z₀ * F ν z₀ + B ν z₀ * deriv (fun z ↦ F ν z) z₀)) z₀ := by
    have hd := hA_diff.hasDerivAt.mul ((hB_z ν).mul (hF_z ν))
    rw [← (hB_z ν).deriv, ← (hF_z ν).deriv] at hd
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [assocLegendreFirst_def, A, B, F, mul_assoc]
  have hP_ν (ν z : ℂ) (hz : 0 < z.re) : HasDerivAt (fun t ↦ assocLegendreFirst t μ z)
      (A z * (deriv (fun t ↦ B t z) ν * F ν z + B ν z * deriv (fun t ↦ F t z) ν)) ν := by
    have hd := ((hB_ν ν z hz).mul (hF_ν ν z hz)).const_mul (A z)
    rw [← (hB_ν ν z hz).deriv, ← (hF_ν ν z hz).deriv] at hd
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [assocLegendreFirst_def, A, B, F, mul_assoc]
  have hLHS_fn : (fun z ↦ deriv (fun ν ↦ assocLegendreFirst ν μ z) ν₀) =ᶠ[𝓝 z₀]
      fun z ↦ A z * (deriv (fun ν ↦ B ν z) ν₀ * F ν₀ z + B ν₀ z * deriv (fun ν ↦ F ν z) ν₀) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_pos] with z hz
    exact (hP_ν ν₀ z hz).deriv
  have hLHS : HasDerivAt (fun z ↦ deriv (fun ν ↦ assocLegendreFirst ν μ z) ν₀)
      (deriv A z₀ * (deriv (fun ν ↦ B ν z₀) ν₀ * F ν₀ z₀ + B ν₀ z₀ * deriv (fun ν ↦ F ν z₀) ν₀) +
        A z₀ * ((deriv (fun ν ↦ B ν z₀) ν₀ * ν₀ / (z₀ + 1) + B ν₀ z₀ / (z₀ + 1)) * F ν₀ z₀ +
          deriv (fun ν ↦ B ν z₀) ν₀ * deriv (fun z ↦ F ν₀ z) z₀ +
          deriv (fun z ↦ B ν₀ z) z₀ * deriv (fun ν ↦ F ν z₀) ν₀ +
          B ν₀ z₀ * (deriv (fun t ↦ deriv (fun w' ↦ regularizedGaussHGFun (-t) (-t - μ) (1 - μ) w')
            (w z₀)) ν₀ * (2 / (z₀ + 1) ^ 2)))) z₀ := by
    have h1 := hB_ν_z.mul (hF_z ν₀)
    have h2 := (hB_z ν₀).mul hF_ν_z
    rw [← (hF_z ν₀).deriv] at h1
    rw [← (hB_z ν₀).deriv] at h2
    have hsum := hA_diff.hasDerivAt.mul (h1.add h2)
    refine (hsum.congr_of_eventuallyEq hLHS_fn).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.mul_apply, F, w]
    ring
  have hRHS_fn : (fun ν ↦ deriv (fun z ↦ assocLegendreFirst ν μ z) z₀) =
      fun ν ↦ deriv A z₀ * (B ν z₀ * F ν z₀) +
        A z₀ * (deriv (fun z ↦ B ν z) z₀ * F ν z₀ + B ν z₀ * deriv (fun z ↦ F ν z) z₀) :=
    funext fun ν ↦ (hP_z ν).deriv
  have hRHS : HasDerivAt (fun ν ↦ deriv (fun z ↦ assocLegendreFirst ν μ z) z₀)
      (deriv A z₀ * (deriv (fun ν ↦ B ν z₀) ν₀ * F ν₀ z₀ + B ν₀ z₀ * deriv (fun ν ↦ F ν z₀) ν₀) +
        A z₀ * ((deriv (fun ν ↦ B ν z₀) ν₀ * ν₀ / (z₀ + 1) + B ν₀ z₀ / (z₀ + 1)) * F ν₀ z₀ +
          deriv (fun z ↦ B ν₀ z) z₀ * deriv (fun ν ↦ F ν z₀) ν₀ +
          deriv (fun ν ↦ B ν z₀) ν₀ * deriv (fun z ↦ F ν₀ z) z₀ +
          B ν₀ z₀ * (deriv (fun t ↦ deriv (fun w' ↦ regularizedGaussHGFun (-t) (-t - μ) (1 - μ) w')
            (w z₀)) ν₀ * (2 / (z₀ + 1) ^ 2)))) ν₀ := by
    rw [hRHS_fn]
    have hF_z_full : HasDerivAt (fun ν ↦ deriv (fun z ↦ F ν z) z₀)
        (deriv (fun t ↦ deriv (fun w' ↦ regularizedGaussHGFun (-t) (-t - μ) (1 - μ) w') (w z₀))
          ν₀ * (2 / (z₀ + 1) ^ 2)) ν₀ := by
      have hfn : (fun ν ↦ deriv (fun z ↦ F ν z) z₀) =
          fun ν ↦ deriv (fun w' ↦ regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w') (w z₀) *
            (2 / (z₀ + 1) ^ 2) := funext fun ν ↦ (hF_z ν).deriv
      rw [hfn]
      exact hF_z_deriv_ν.mul_const _
    have hd1 := ((hB_ν ν₀ z₀ hz_pos).mul (hF_ν ν₀ z₀ hz_pos)).const_mul (deriv A z₀)
    have hd2 := ((hB_z_ν.mul (hF_ν ν₀ z₀ hz_pos)).add
      ((hB_ν ν₀ z₀ hz_pos).mul hF_z_full)).const_mul (A z₀)
    refine (hd1.add hd2).congr_deriv ?_
    rw [← (hB_ν ν₀ z₀ hz_pos).deriv]
    dsimp only [F, w]
    ring
  refine ⟨hLHS.differentiableAt, hRHS.differentiableAt, ?_⟩
  rw [hLHS.deriv, hRHS.deriv]
  ring

end Complex

namespace Real

private lemma ofReal_deriv_assocLegendreFirst_right (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    ((deriv (fun y : ℝ ↦ assocLegendreFirst ν μ y) x : ℝ) : ℂ) =
      deriv (fun z : ℂ ↦ Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) z) (x : ℂ) := by
  have hr : HasDerivAt (fun y : ℝ ↦ assocLegendreFirst ν μ y)
      (deriv (fun y : ℝ ↦ assocLegendreFirst ν μ y) x) x :=
    ((contDiffOn_assocLegendreFirst_right ν μ x hx).differentiableWithinAt (by simp)
      |>.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hrC : HasDerivAt (fun y : ℝ ↦ ((assocLegendreFirst ν μ y : ℝ) : ℂ))
      ((deriv (fun y : ℝ ↦ assocLegendreFirst ν μ y) x : ℝ) : ℂ) x := hr.ofReal_comp
  have hc : HasDerivAt (fun y : ℝ ↦ Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (y : ℂ))
      (deriv (fun z : ℂ ↦ Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) z) (x : ℂ)) x := by
    have hC := (Complex.analyticOnNhd_assocLegendreFirst_right (ν : ℂ) (μ : ℂ) (x : ℂ)
      (by simpa using hx)).differentiableAt.hasDerivAt
    rw [← hC.deriv]
    exact hC.comp_ofReal
  have heq : (fun y : ℝ ↦ Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (y : ℂ)) =ᶠ[𝓝 x]
      fun y : ℝ ↦ ((assocLegendreFirst ν μ y : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (ofReal_assocLegendreFirst ν μ hy).symm
  exact (hrC.congr_of_eventuallyEq heq).unique hc

/-- Mixed partial derivatives in degree and argument commute for `Real.assocLegendreFirst` on
`(1, ∞)`. -/
theorem deriv_comm_assocLegendreFirst (ν₀ μ : ℝ) {x₀ : ℝ} (hx₀ : 1 < x₀) :
    deriv (fun x : ℝ ↦ deriv (fun ν : ℝ ↦ assocLegendreFirst ν μ x) ν₀) x₀ =
      deriv (fun ν : ℝ ↦ deriv (fun x : ℝ ↦ assocLegendreFirst ν μ x) x₀) ν₀ := by
  have hxC : (1 : ℝ) < (x₀ : ℂ).re := by simpa using hx₀
  obtain ⟨hd1, hd2, hC⟩ := Complex.hasDerivAt_comm_assocLegendreFirst (ν₀ : ℂ) (μ : ℂ) hxC
  have h1_eq : (fun x : ℝ ↦ ((deriv (fun ν : ℝ ↦ assocLegendreFirst ν μ x) ν₀ : ℝ) : ℂ)) =ᶠ[𝓝 x₀]
      fun x : ℝ ↦ deriv (fun ν : ℂ ↦ Complex.assocLegendreFirst ν (μ : ℂ) (x : ℂ)) (ν₀ : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx₀] with x hx
    exact ofReal_deriv_assocLegendreFirst_degree ν₀ μ hx
  have h2_eq : (fun ν : ℝ ↦ ((deriv (fun x : ℝ ↦ assocLegendreFirst ν μ x) x₀ : ℝ) : ℂ)) =
      fun ν : ℝ ↦ deriv (fun z : ℂ ↦ Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) z) (x₀ : ℂ) :=
    funext fun ν ↦ ofReal_deriv_assocLegendreFirst_right ν μ hx₀
  have hd_LHS : HasDerivAt (fun x : ℝ ↦ deriv (fun ν : ℝ ↦ assocLegendreFirst ν μ x) ν₀)
      (deriv (fun z : ℂ ↦ deriv (fun ν : ℂ ↦ Complex.assocLegendreFirst ν (μ : ℂ) z) (ν₀ : ℂ))
        (x₀ : ℂ)).re x₀ := by
    have hcomp := (hd1.hasDerivAt.comp_ofReal).congr_of_eventuallyEq h1_eq
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ hcomp |>.congr_deriv rfl
  have hd_RHS : HasDerivAt (fun ν : ℝ ↦ deriv (fun x : ℝ ↦ assocLegendreFirst ν μ x) x₀)
      (deriv (fun ν : ℂ ↦ deriv (fun z : ℂ ↦ Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) z)
        (x₀ : ℂ)) (ν₀ : ℂ)).re ν₀ := by
    have hcomp := hd2.hasDerivAt.comp_ofReal
    rw [← h2_eq] at hcomp
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt ν₀ hcomp |>.congr_deriv rfl
  rw [hd_LHS.deriv, hd_RHS.deriv, hC]

/-! ### 3. Base Case `p = m = 0` -/

/-- Degree derivative at `ν = 0` and `μ = 0` on `(1, ∞)`:
$\left[\frac{\partial}{\partial \nu} P_\nu^0(x)\right]_{\nu = 0} = \log \frac{x + 1}{2}$. -/
theorem deriv_assocLegendreFirst_degree_zero_zero {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) 0 = Real.log ((x + 1) / 2) := by
  have hx0 : (0 : ℝ) < (x : ℂ).re := by simpa using (by linarith : (0 : ℝ) < x)
  have hC := (Complex.hasDerivAt_assocLegendreFirst_degree 0 0 hx0).deriv
  have hterm0 : ∀ n : ℕ, deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t) *
      (ascPochhammer ℂ n).eval (-t - 0)) 0 / (n ! * Complex.Gamma (1 - 0 + n)) *
      (((x : ℂ) - 1) / ((x : ℂ) + 1)) ^ n = 0 := fun n ↦ by
    cases n with
    | zero => simp
    | succ n =>
      have hp : (ascPochhammer ℂ (n + 1)).eval (-0 : ℂ) = 0 := by
        rw [neg_zero, ascPochhammer_eval_eq_zero_iff]; exact ⟨0, Nat.succ_pos n, by simp⟩
      have hp2 : (ascPochhammer ℂ (n + 1)).eval (-0 - 0 : ℂ) = 0 := by simp
      have hd1 : DifferentiableAt ℂ (fun t : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval (-t)) 0 :=
        (ascPochhammer ℂ (n + 1)).differentiable.comp differentiable_neg 0
      have hd2 : DifferentiableAt ℂ (fun t : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval (-t - 0)) 0 :=
        (ascPochhammer ℂ (n + 1)).differentiable.comp (differentiable_neg.sub_const 0) 0
      have hprod0 : deriv (fun t : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval (-t) *
          (ascPochhammer ℂ (n + 1)).eval (-t - 0)) 0 = 0 := by
        rw [deriv_fun_mul hd1 hd2, hp, hp2, zero_mul, mul_zero, add_zero]
      rw [hprod0, zero_div, zero_mul]
  have hsum0 : ∑' n : ℕ, deriv (fun t : ℂ ↦ (ascPochhammer ℂ n).eval (-t) *
      (ascPochhammer ℂ n).eval (-t - 0)) 0 / (n ! * Complex.Gamma (1 - 0 + n)) *
      (((x : ℂ) - 1) / ((x : ℂ) + 1)) ^ n = 0 := by
    simp_rw [hterm0]; exact tsum_zero
  have hF0 : Complex.regularizedGaussHGFun (-0) (-0 - 0) (1 - 0)
      (((x : ℂ) - 1) / ((x : ℂ) + 1)) = 1 := by
    simp
  rw [hsum0, hF0] at hC
  simp only [Complex.cpow_zero, mul_one, add_zero] at hC
  have hreal := ofReal_deriv_assocLegendreFirst_degree 0 0 hx
  push_cast at hreal
  rw [hC, show (0 : ℂ) / 2 = 0 by ring, Complex.cpow_zero, one_mul,
    show ((x : ℂ) + 1) / 2 = (((x + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log (by linarith)] at hreal
  exact Complex.ofReal_injective hreal

/-- Hypergeometric representation of the degree-$0$ degree derivative on `1 < x < 3`:
$\left[\frac{\partial}{\partial \nu} P_\nu^0(x)\right]_{\nu = 0} =
\frac{x - 1}{2}\,{}_2F_1\!\left(1, 1; 2; \frac{1 - x}{2}\right)$. -/
theorem deriv_assocLegendreFirst_degree_zero_zero_eq_ordinaryHypergeometric
    {x : ℝ} (hx1 : 1 < x) (hx3 : x < 3) :
    deriv (fun ν : ℝ ↦ assocLegendreFirst ν 0 x) 0 =
      (x - 1) / 2 *
        (ordinaryHypergeometric (1 : ℂ) (1 : ℂ) (2 : ℂ) (((1 - x) / 2 : ℝ) : ℂ)).re := by
  rw [deriv_assocLegendreFirst_degree_zero_zero hx1]
  let w : ℝ := (1 - x) / 2
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hw_abs
  have hw_ball : ‖(w : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hw_abs
  have hF := hasSum_ordinaryHypergeometric (1 : ℂ) (1 : ℂ) (2 : ℂ) hw_ball
  have hFre := Complex.hasSum_re hF
  have hterm : ∀ n : ℕ,
      (ordinaryHypergeometricCoefficient (1 : ℂ) (1 : ℂ) (2 : ℂ) n * (w : ℂ) ^ n).re =
        w ^ n / (n + 1 : ℝ) := fun n ↦ by
    have hpoch1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
    have hpoch2 : (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
      have h := Complex.ascPochhammer_eval_natCast_mul_factorial 2 n (by norm_num)
      simpa [Nat.add_comm] using h
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have heq : ordinaryHypergeometricCoefficient (1 : ℂ) (1 : ℂ) (2 : ℂ) n * (w : ℂ) ^ n =
        (((w ^ n / (n + 1 : ℝ) : ℝ)) : ℂ) := by
      simp only [ordinaryHypergeometricCoefficient, hpoch1, hpoch2]
      rw [Nat.factorial_succ]
      push_cast
      have hn1R_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      field_simp [hn_ne, hn1R_ne]
    rw [heq, Complex.ofReal_re]
  have hFre' : HasSum (fun n : ℕ ↦ w ^ n / (n + 1 : ℝ))
      (ordinaryHypergeometric (1 : ℂ) (1 : ℂ) (2 : ℂ) (w : ℂ)).re :=
    hFre.congr_fun fun n ↦ (hterm n).symm
  have hmul : HasSum (fun n : ℕ ↦ w ^ (n + 1) / (n + 1 : ℝ))
      (w * (ordinaryHypergeometric (1 : ℂ) (1 : ℂ) (2 : ℂ) (w : ℂ)).re) :=
    (hFre'.mul_left w).congr_fun fun n ↦ by rw [pow_succ']; ring
  have heq_sum := hmul.unique hlog
  have h1mw : 1 - w = (x + 1) / 2 := by dsimp [w]; ring
  dsimp only [w] at heq_sum h1mw
  rw [h1mw] at heq_sum
  linear_combination heq_sum

end Real

