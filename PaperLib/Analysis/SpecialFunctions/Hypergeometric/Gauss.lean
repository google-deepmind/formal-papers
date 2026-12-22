module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Gauss's Ordinary Hypergeometric Function: ODE, Euler Integral, and Euler Transformation

This module develops classical analytic and algebraic properties of Gauss's ordinary hypergeometric
function `ordinaryHypergeometric` (`₂F₁`):

1. **General algebraic identities**: upper-parameter symmetry `ordinaryHypergeometric_symm` and
   the Chu–Vandermonde polynomial evaluation at `z = 1` over topological fields of characteristic
   zero (`ordinaryHypergeometric_neg_natCast_one`).
2. **Unit-ball calculus and differential equation**: power-series convergence on `‖z‖ < 1`,
   termwise differentiation (`hasDerivAt_ordinaryHypergeometric`, `deriv_ordinaryHypergeometric`),
   and Gauss's second-order hypergeometric differential equation (`ordinaryHypergeometric_ode`).
3. **Euler's integral representation and transformation**: on `|x| < 1`, Euler's Beta integral
   representation (`0 < a < c`) and Euler's transformation
   `₂F₁(a, b; c; x) = (1 - x) ^ (c - a - b) * ₂F₁(c - a, c - b; c; x)`.

## Main declarations

* `ordinaryHypergeometric_symm`, `ordinaryHypergeometric_neg_natCast_one`.
* `hasSum_ordinaryHypergeometric`, `hasDerivAt_ordinaryHypergeometric`,
  `deriv_ordinaryHypergeometric`, `ordinaryHypergeometric_ode`.
* `Real.ordinaryHypergeometric_eq_euler_integral`, `Real.ordinaryHypergeometric_euler_transform`.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

section Helpers

private lemma ascPochhammer_eval_rev {R : Type*} [CommRing R] (k : ℕ) (u : R) :
    (-1 : R) ^ k * (ascPochhammer R k).eval (1 - u - k) = (ascPochhammer R k).eval u := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer R (-u) k
  rw [neg_neg] at h1; rw [h1, descPochhammer_eval_eq_ascPochhammer]; congr 2; ring

private lemma sum_choose_euler_ascPochhammer {R : Type*} [CommRing R] (a b c : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) *
      (ascPochhammer R (n - k)).eval (a + b - c) * (ascPochhammer R (n - k)).eval (c + k) *
      (ascPochhammer R k).eval (c - a) * (ascPochhammer R k).eval (c - b) =
      (ascPochhammer R n).eval a * (ascPochhammer R n).eval b := by
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : R) * (ascPochhammer R (n - k)).eval (a + b - c) *
        (ascPochhammer R (n - k)).eval (c + k) * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R k).eval (c - b) =
      ∑ i ∈ range (k + 1), (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hcb : (ascPochhammer R k).eval (c - b) =
        (-1 : R) ^ k * ∑ i ∈ range (k + 1), (k.choose i : R) *
          (ascPochhammer R i).eval (1 - a - n) *
          (ascPochhammer R (k - i)).eval (a + b - c + (n - k : ℕ)) := by
      rw [← ascPochhammer_eval_rev k (c - b),
        show 1 - (c - b) - (k : R) = (1 - a - n) + (a + b - c + ((n - k : ℕ) : R)) by
          rw [Nat.cast_sub hkn]; ring, ascPochhammer_eval_add_eq_sum]
    rw [hcb, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcomb : (n.choose k : R) * (k.choose i : R) =
        (n.choose i : R) * ((n - i).choose (k - i) : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := n) (k := k) (s := i) hik)
    have hpoch : (ascPochhammer R (n - k)).eval (a + b - c) *
        (ascPochhammer R (k - i)).eval (a + b - c + (n - k : ℕ)) =
        (ascPochhammer R (n - i)).eval (a + b - c) := by
      rw [← TauCeti.ascPochhammer_add_eval, show (n - k) + (k - i) = n - i by omega]
    linear_combination ((ascPochhammer R (n - i)).eval (a + b - c) *
      (ascPochhammer R i).eval (1 - a - n) * (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
      (ascPochhammer R (n - k)).eval (c + k)) * hcomb +
      ((n.choose k : R) * (k.choose i : R) * (ascPochhammer R i).eval (1 - a - n) * (-1 : R) ^ k *
      (ascPochhammer R k).eval (c - a) * (ascPochhammer R (n - k)).eval (c + k)) * hpoch
  rw [sum_congr rfl hterm]; simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm]; simp_rw [← range_eq_Ico]
  have houter : ∀ i ∈ range (n + 1),
      ∑ k ∈ Ico i (n + 1), (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) =
      (ascPochhammer R n).eval a *
        ((n.choose i : R) * (ascPochhammer R i).eval (c - a) *
          (ascPochhammer R (n - i)).eval (a + b - c)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [sum_Ico_eq_sum_range, show n + 1 - i = (n - i) + 1 by omega]
    have hfactor : ∑ m ∈ range (n - i + 1), (n.choose i : R) * ((n - i).choose (i + m - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ (i + m) * (ascPochhammer R (i + m)).eval (c - a) *
        (ascPochhammer R (n - (i + m))).eval (c + ↑(i + m)) =
        (n.choose i : R) * (ascPochhammer R (n - i)).eval (a + b - c) *
          ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
          (ascPochhammer R i).eval (c - a) *
          ∑ m ∈ range (n - i + 1), (-1 : R) ^ m * ((n - i).choose m : R) *
            (ascPochhammer R m).eval ((c + i) - a) *
            (ascPochhammer R (n - i - m)).eval ((c + i) + m) := by
      rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_sub_cancel_left, show n - (i + m) = n - i - m by omega, pow_add,
        TauCeti.ascPochhammer_add_eval (c - a) i m, show c - a + (i : R) = (c + i) - a by ring,
        Nat.cast_add, show c + ((i : R) + m) = (c + i) + m by ring]; ring
    have ha : ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
        (ascPochhammer R (n - i)).eval a = (ascPochhammer R n).eval a := by
      have hrev := ascPochhammer_eval_rev i (a + (n - i : ℕ))
      rw [show 1 - (a + ((n - i : ℕ) : R)) - (i : R) = 1 - a - n by rw [Nat.cast_sub hin]; ring]
        at hrev
      rw [hrev, mul_comm, ← TauCeti.ascPochhammer_add_eval a (n - i) i, Nat.sub_add_cancel hin]
    rw [hfactor, TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer (n - i) ((c + i) - a) (c + i),
      sub_sub_cancel]
    linear_combination (n.choose i : R) * (ascPochhammer R i).eval (c - a) *
      (ascPochhammer R (n - i)).eval (a + b - c) * ha
  rw [sum_congr rfl houter, ← mul_sum, ← ascPochhammer_eval_add_eq_sum (c - a) (a + b - c) n,
    show (c - a) + (a + b - c) = b by ring]

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma choose_eq_factorial_mul_inv {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hkn : k ≤ n) : (n.choose k : K) = (n ! : K) * ((k ! : K)⁻¹ * ((n - k)! : K)⁻¹) := by
  have hcast : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hcast
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [← hcast]; field_simp [hk_ne, hnk_ne]

private lemma sum_range_mul_swap {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) :
    ∑ j ∈ range (n + 1), f j * g (n - j) = ∑ k ∈ range (n + 1), f (n - k) * g k := by
  rw [← sum_range_reflect (fun k ↦ f (n - k) * g k) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  exact sum_congr rfl fun j hj ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hj))]

end Helpers

section GaussGeneral

/-- Upper-parameter symmetry `ordinaryHypergeometric a b c x = ordinaryHypergeometric b a c x`. -/
theorem ordinaryHypergeometric_symm {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) (x : 𝔸) :
    ordinaryHypergeometric a b c x = ordinaryHypergeometric b a c x :=
  TauCeti.ordinaryHypergeometric_symm a b c x

/-- **Chu–Vandermonde polynomial evaluation of `₂F₁` at `z = 1`**: over any topological field
`𝕂` of characteristic zero, if `c + k ≠ 0` for all `k < m`, then
`ordinaryHypergeometric (-(m : 𝕂)) b c 1 = (c - b)_m / (c)_m`. -/
theorem ordinaryHypergeometric_neg_natCast_one {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    [TopologicalSpace 𝕂] [IsTopologicalRing 𝕂] (m : ℕ) (b : 𝕂) {c : 𝕂}
    (hc : ∀ k < m, c + k ≠ 0) :
    ordinaryHypergeometric (-(m : 𝕂)) b c (1 : 𝕂) =
      (ascPochhammer 𝕂 m).eval (c - b) / (ascPochhammer 𝕂 m).eval c := by
  have hcm : (ascPochhammer 𝕂 m).eval c ≠ 0 := ascPochhammer_eval_ne_zero hc
  rw [TauCeti.ordinaryHypergeometric_neg_nat_eq_sum, eq_div_iff hcm, sum_mul,
    ← TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hadd := TauCeti.ascPochhammer_add_eval c k (m - k)
  rw [Nat.add_sub_of_le hkm] at hadd
  have hck : (ascPochhammer 𝕂 k).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero fun j hj ↦ hc j (lt_of_lt_of_le hj hkm)
  have hkf : (k ! : 𝕂) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [hadd, TauCeti.ascPochhammer_eval_neg_natCast, one_pow, smul_eq_mul, mul_one]
  field_simp [hck, hkf]

end GaussGeneral

section GaussAnalytic

variable {𝕂 : Type*} [RCLike 𝕂]

/-- On `‖z‖ < 1`, the Gauss hypergeometric series converges to `ordinaryHypergeometric a b c z`. -/
theorem hasSum_ordinaryHypergeometric (a b c : 𝕂) {z : 𝕂} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (ordinaryHypergeometric a b c z) := by
  simpa only [smul_eq_mul] using TauCeti.hasSum_ordinaryHypergeometric a b c hz

private lemma summable_norm_ordinaryHypergeometric (a b c : 𝕂) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n‖ * r ^ n) := by
  refine (TauCeti.summable_norm_ordinaryHypergeometricCoefficient_smul_pow a b c (x := (r : 𝕂))
    (by simpa [RCLike.norm_ofReal, abs_of_nonneg hr0] using hr1)).congr fun n ↦ ?_
  rw [smul_eq_mul, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hr0]

private lemma mul_succ_ordinaryHypergeometricCoefficient (a b : 𝕂) {c : 𝕂} (hc : c ≠ 0) (n : ℕ) :
    ((n : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  simp only [ordinaryHypergeometricCoefficient, TauCeti.ascPochhammer_succ_eval_left,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_inv, mul_inv]; field_simp [hc, hn1]

/-- **Termwise derivative of Gauss's hypergeometric function** on `‖z‖ < 1` when
`c + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_ordinaryHypergeometric (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) {z : 𝕂}
    (hz : ‖z‖ < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  set R : ℝ := (‖z‖ + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hzR : z ∈ Metric.ball (0 : 𝕂) R := by rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  let g : ℕ → 𝕂 → 𝕂 := fun m w ↦ ordinaryHypergeometricCoefficient a b c m * w ^ m
  let g' : ℕ → 𝕂 → 𝕂 := fun m w ↦
    (m : 𝕂) * ordinaryHypergeometricCoefficient a b c m * w ^ (m - 1)
  let u : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | n + 1 => ‖a * b / c‖ *
        (‖ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n‖ * R ^ n)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_norm_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hR0.le hR1).mul_left _
  have hg_deriv : ∀ m w, w ∈ Metric.ball (0 : 𝕂) R → HasDerivAt (g m) (g' m w) w := fun m w _ ↦
    ((hasDerivAt_pow m w).const_mul (ordinaryHypergeometricCoefficient a b c m)).congr_deriv
      (by dsimp only [g']; ring)
  have hg_bound : ∀ m w, w ∈ Metric.ball (0 : 𝕂) R → ‖g' m w‖ ≤ u m := by
    intro m w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    cases m with
    | zero => simp [g', u]
    | succ n =>
      dsimp only [g', u]; rw [Nat.add_sub_cancel, Nat.cast_succ,
        mul_succ_ordinaryHypergeometricCoefficient a b hc0 n, norm_mul, norm_mul, norm_pow,
        mul_assoc]; gcongr
  have hg0 : Summable (fun m ↦ g m 0) :=
    (hasSum_ordinaryHypergeometric a b c (z := (0 : 𝕂)) (by simp)).summable
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : 𝕂) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : 𝕂) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) hg0 hzR
  have hfun : ordinaryHypergeometric a b c = fun w : 𝕂 ↦ ∑' m, g m w := by
    rw [ordinaryHypergeometric_eq_tsum]; ext w; simp [g]
  rw [hfun]; refine hd.congr_deriv ?_
  have hsum_rhs : HasSum (fun m : ℕ ↦ g' m z)
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ i ∈ range 1, g' i z = 0 := by simp [g']
    rw [h0, sub_zero]
    refine ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b / c)).congr_fun fun n ↦ ?_
    dsimp only [g']; rw [Nat.add_sub_cancel, Nat.cast_succ,
      mul_succ_ordinaryHypergeometricCoefficient a b hc0 n, mul_assoc]
  exact hsum_rhs.tsum_eq

/-- Derivative formula
`deriv (ordinaryHypergeometric a b c) z =`
`a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z`
on `‖z‖ < 1` when `c + n ≠ 0` for all `n : ℕ`. -/
theorem deriv_ordinaryHypergeometric (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) {z : 𝕂}
    (hz : ‖z‖ < 1) :
    deriv (ordinaryHypergeometric a b c) z =
      a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z :=
  (hasDerivAt_ordinaryHypergeometric a b hc hz).deriv

/-- **Gauss's hypergeometric differential equation** on `‖z‖ < 1` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem ordinaryHypergeometric_ode (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) {z : 𝕂}
    (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (ordinaryHypergeometric a b c)) z +
      (c - (a + b + 1) * z) * deriv (ordinaryHypergeometric a b c) z -
      a * b * ordinaryHypergeometric a b c z = 0 :=
  TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one a b c
    (fun k hk ↦ hc k (by linear_combination hk)) hz

end GaussAnalytic

namespace Real

private lemma neg_one_pow_mul_ringChoose_neg (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (b : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval b / (n ! : ℝ) * x ^ n‖) := by
  refine (summable_norm_ordinaryHypergeometric b (1 : ℝ) (1 : ℝ) (abs_nonneg x) hx).congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  simp only [Real.norm_eq_abs, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, abs_mul,
    abs_inv, abs_div, abs_pow, abs_of_pos hn_pos]
  field_simp [hn_pos.ne']

/-- **Euler's integral representation for Gauss's hypergeometric function**:
for real `0 < a`, `a < c`, and `|x| < 1`,
`ordinaryHypergeometric a b c x =`
`Γ(c) / (Γ(a) * Γ(c - a)) * ∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)`.
-/
theorem ordinaryHypergeometric_eq_euler_integral {a : ℝ} (b : ℝ) {c x : ℝ}
    (ha : 0 < a) (hac : a < c) (hx : |x| < 1) :
    ordinaryHypergeometric a b c x =
      Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)) *
        ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b) := by
  have hca : 0 < c - a := sub_pos.mpr hac
  have hc_pos : 0 < c := ha.trans hac
  have hc_norm := summable_norm_ascPochhammer_div_factorial_mul_pow b hx
  have hbeta := hasSum_beta_power_series ha hca hc_norm
    (f := fun t ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b))
    fun t ⟨ht0, ht1⟩ ↦ by
      have hxt : |x * t| < 1 := by
        rw [abs_mul, abs_of_pos ht0]
        exact (mul_le_of_le_one_right (abs_nonneg x) ht1.le).trans_lt hx
      refine ((hasSum_one_sub_rpow_neg b hxt).mul_left
        (t ^ (a - 1) * (1 - t) ^ (c - a - 1))).congr_fun fun n ↦ ?_
      simp only [smul_eq_mul, mul_pow]; ring
  refine (hasSum_ordinaryHypergeometric a b c
    (by simpa [Real.norm_eq_abs] using hx)).unique
    ((hbeta.mul_left (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)))).congr_fun fun n ↦ ?_)
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGca : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos hca).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc_pos).ne'
  have hGan : Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
    (div_eq_iff hGa).mp
      (Real.Gamma_add_nat_div_Gamma_eq a fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGcn : Real.Gamma (c + n) = (ascPochhammer ℝ n).eval c * Real.Gamma c :=
    (div_eq_iff hGc).mp
      (Real.Gamma_add_nat_div_Gamma_eq c fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpoch_c : (ascPochhammer ℝ n).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero fun k _ ↦ by positivity
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [smul_eq_mul, ProbabilityTheory.beta, ordinaryHypergeometricCoefficient]
  rw [show a + (n : ℝ) + (c - a) = c + n by ring, hGan, hGcn]
  field_simp [hGa, hGca, hGc, hpoch_c, hn_ne]

/-- **Euler's transformation**: for `|x| < 1` and `c + n ≠ 0` (`∀ n : ℕ`),
`ordinaryHypergeometric a b c x =`
`(1 - x) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c x`. -/
theorem ordinaryHypergeometric_euler_transform (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c x := by
  let f : ℕ → ℝ := fun j ↦ (ascPochhammer ℝ j).eval (a + b - c) / (j ! : ℝ) * x ^ j
  let g : ℕ → ℝ := fun k ↦ ordinaryHypergeometricCoefficient (c - a) (c - b) c k * x ^ k
  have hf_sum : HasSum f ((1 - x) ^ (c - a - b)) := by
    simpa only [f, show -(a + b - c) = c - a - b by ring] using
      hasSum_one_sub_rpow_neg (a + b - c) hx
  have hf_norm : Summable (fun j ↦ ‖f j‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow (a + b - c) hx
  have hg_norm : Summable (fun k ↦ ‖g k‖) :=
    (summable_norm_ordinaryHypergeometric (c - a) (c - b) c (abs_nonneg x) hx).congr
      fun k ↦ by simp [g]
  rw [(hasSum_ordinaryHypergeometric a b c (by simpa [Real.norm_eq_abs] using hx)).tsum_eq.symm,
    ← hf_sum.tsum_eq,
    (hasSum_ordinaryHypergeometric (c - a) (c - b) c
      (by simpa [Real.norm_eq_abs] using hx)).tsum_eq.symm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
  refine tsum_congr fun n ↦ ?_
  rw [sum_range_mul_swap]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hterm : ∀ k ∈ range (n + 1), f (n - k) * g k =
      ((n ! : ℝ)⁻¹ * ((ascPochhammer ℝ n).eval c)⁻¹ * x ^ n) *
        ((n.choose k : ℝ) * (ascPochhammer ℝ (n - k)).eval (a + b - c) *
          (ascPochhammer ℝ (n - k)).eval (c + k) *
          (ascPochhammer ℝ k).eval (c - a) * (ascPochhammer ℝ k).eval (c - b)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hck_ne : (ascPochhammer ℝ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero fun j _ ↦ hc j
    have hcn_nk_ne : (ascPochhammer ℝ (n - k)).eval (c + k) ≠ 0 :=
      ascPochhammer_eval_ne_zero fun j _ ↦ by
        simpa [add_assoc, ← Nat.cast_add] using hc (k + j)
    have hcn_split : (ascPochhammer ℝ n).eval c =
        (ascPochhammer ℝ k).eval c * (ascPochhammer ℝ (n - k)).eval (c + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    have hxpow : x ^ (n - k) * x ^ k = x ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
    simp only [f, g, ordinaryHypergeometricCoefficient, div_eq_mul_inv]
    calc (ascPochhammer ℝ (n - k)).eval (a + b - c) * ((n - k)! : ℝ)⁻¹ * x ^ (n - k) *
          (((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (c - a) *
            (ascPochhammer ℝ k).eval (c - b) * ((ascPochhammer ℝ k).eval c)⁻¹) * x ^ k)
        = (x ^ (n - k) * x ^ k) * (((k ! : ℝ)⁻¹ * ((n - k)! : ℝ)⁻¹) *
            ((ascPochhammer ℝ k).eval c)⁻¹ *
            (ascPochhammer ℝ (n - k)).eval (a + b - c) *
            (ascPochhammer ℝ k).eval (c - a) * (ascPochhammer ℝ k).eval (c - b)) := by ring
      _ = _ := by
          rw [hxpow, choose_eq_factorial_mul_inv hkn, hcn_split]
          field_simp [hn_ne, hck_ne, hcn_nk_ne]
  rw [sum_congr rfl hterm, ← mul_sum, sum_choose_euler_ascPochhammer a b c n,
    ordinaryHypergeometricCoefficient]; ring

end Real

end
