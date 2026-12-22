module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Power Integrals and Binomial Power ODEs

This module develops reusable real-variable hypergeometric power-integral evaluations and the
canonical solution theory of the first-order binomial power ODE
`y * g'(y) - g(y) = (1 - y ^ p) ^ (-α)` on `[0, 1)`:

1. **Pochhammer ratio identities**: closed-form evaluation of `(-1 / p)_k / (1 - 1 / p)_k` for
   `1 < p` (`Real.ascPochhammer_one_sub_inv_ne_zero`,
   `Real.ascPochhammer_neg_inv_div_one_sub_inv`, `Real.ascPochhammer_neg_inv_div_one_sub_inv_eq`)
   and its `p = 2` specialization `Real.ascPochhammer_neg_half_div_half`.
2. **Reciprocal-square binomial power integral**: derivative of
   `t ↦ t * ₂F₁(-1 / 2, β; 1 / 2; t ^ (-2))` on `(1, ∞)`
   (`Real.hasDerivAt_mul_ordinaryHypergeometric_neg_half`), right boundary limit at `1⁺`
   (`Real.tendsto_mul_ordinaryHypergeometric_neg_half_one_right`), integrability
   (`Real.intervalIntegrable_one_sub_inv_sq_rpow_neg`), exact definite integral evaluation
   (`Real.integral_one_sub_inv_sq_rpow_neg`), strict monotonicity
   (`Real.strictMonoOn_integral_one_sub_inv_sq_rpow_neg`), and divergence at `∞`
   (`Real.tendsto_integral_one_sub_inv_sq_rpow_neg_atTop`) across the sharp range `β < 1`.
3. **Binomial power ODE profile (`Real.binomialPowerODEProfile`)**: definition
   `g(y) = -₂F₁(α, -1 / p; 1 - 1 / p; y ^ p)`, regularity on `[0, 1)` and `(0, 1)`, zero
   derivative at `0` for `1 < p`, first-order ODE `y * g'(y) - g(y) = (1 - y ^ p) ^ (-α)` and
   quotient/second-derivative forms, uniqueness of solutions on `[0, 1)` up to a linear term
   `C * y`, exact Gamma left limit at `1⁻`, positivity of the `α = 1 / 2` Gamma ratio for `2 < p`,
   and the sharp boundary witness at `(p, α) = (2, 1 / 2)`.

## Main declarations

* `Real.ascPochhammer_one_sub_inv_ne_zero`, `Real.ascPochhammer_neg_inv_div_one_sub_inv`,
  `Real.ascPochhammer_neg_inv_div_one_sub_inv_eq`, `Real.ascPochhammer_neg_half_div_half`.
* `Real.hasDerivAt_mul_ordinaryHypergeometric_neg_half`,
  `Real.tendsto_mul_ordinaryHypergeometric_neg_half_one_right`,
  `Real.intervalIntegrable_one_sub_inv_sq_rpow_neg`,
  `Real.integral_one_sub_inv_sq_rpow_neg`,
  `Real.strictMonoOn_integral_one_sub_inv_sq_rpow_neg`,
  `Real.tendsto_integral_one_sub_inv_sq_rpow_neg_atTop`.
* `Real.binomialPowerODEProfile`, `Real.binomialPowerODEProfile_def`,
  `Real.binomialPowerODEProfile_apply`, `Real.binomialPowerODEProfile_zero`,
  `Real.continuousOn_binomialPowerODEProfile`, `Real.contDiffOn_binomialPowerODEProfile`,
  `Real.hasDerivAt_binomialPowerODEProfile_zero`, `Real.hasDerivAt_binomialPowerODEProfile`,
  `Real.binomialPowerODEProfile_ode`, `Real.hasDerivAt_binomialPowerODEProfile_div_self`,
  `Real.hasDerivAt_deriv_binomialPowerODEProfile`, `Real.eq_binomialPowerODEProfile_add_mul`,
  `Real.eq_binomialPowerODEProfile_add_deriv_zero_mul`,
  `Real.tendsto_binomialPowerODEProfile_one_left`,
  `Real.tendsto_binomialPowerODEProfile_half_one_left`, `Real.gamma_ratio_half_pos`,
  `Real.binomialPowerODEProfile_two_half`,
  `Real.tendsto_binomialPowerODEProfile_two_half_one_left`.

## References

* Tristan C. Collins, Yang Li, *Complete Calabi-Yau metrics in the complement of two divisors*,
  arXiv:2203.10656 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped Nat

namespace Real

/-! ### 1. Pochhammer Ratio Identities -/
section PochhammerRatio

/-- For `1 < p`, the ascending Pochhammer symbol `(1 - 1 / p)_k` is nonzero for every `k : ℕ`. -/
theorem ascPochhammer_one_sub_inv_ne_zero {p : ℝ} (hp : 1 < p) (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 - 1 / p) ≠ 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpos : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  exact (ascPochhammer_pos k (1 - 1 / p) hpos).ne'

/-- For `1 < p` and every `k : ℕ`,
`(-1 / p)_k / (1 - 1 / p)_k = -(1 / p) / (k - 1 / p)`. -/
theorem ascPochhammer_neg_inv_div_one_sub_inv {p : ℝ} (hp : 1 < p) (k : ℕ) :
    (ascPochhammer ℝ k).eval (-1 / p) / (ascPochhammer ℝ k).eval (1 - 1 / p) =
      -(1 / p) / ((k : ℝ) - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hne_c : (ascPochhammer ℝ k).eval (1 - 1 / p) ≠ 0 :=
    ascPochhammer_one_sub_inv_ne_zero hp k
  have hne_den : (k : ℝ) - 1 / p ≠ 0 := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, neg_ne_zero]
      exact div_ne_zero one_ne_zero hp0.ne'
    | succ m =>
      have h1 : (1 / p : ℝ) < 1 := (div_lt_one hp0).mpr hp
      have h2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
  have hsucc := ascPochhammer_eval_succ k (-1 / p)
  rw [show (-1 / p : ℝ) + 1 = 1 - 1 / p by ring,
    show (-1 / p : ℝ) + (k : ℝ) = (k : ℝ) - 1 / p by ring] at hsucc
  rw [div_eq_div_iff hne_c hne_den]
  linear_combination -hsucc

/-- Equivalent cleared-denominator form of `Real.ascPochhammer_neg_inv_div_one_sub_inv`:
`(-1 / p)_k / (1 - 1 / p)_k = -1 / (p * k - 1)`. -/
theorem ascPochhammer_neg_inv_div_one_sub_inv_eq {p : ℝ} (hp : 1 < p) (k : ℕ) :
    (ascPochhammer ℝ k).eval (-1 / p) / (ascPochhammer ℝ k).eval (1 - 1 / p) =
      -1 / (p * (k : ℝ) - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [ascPochhammer_neg_inv_div_one_sub_inv hp k]
  have hne_den : p * (k : ℝ) - 1 ≠ 0 := by
    cases k with
    | zero => norm_num
    | succ m =>
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  have hne_sub : (k : ℝ) - 1 / p ≠ 0 := by
    intro h
    apply hne_den
    have hmul := congrArg (p * ·) h
    simp only [mul_sub, mul_zero] at hmul
    rw [mul_div_cancel₀ _ hp0.ne'] at hmul
    exact hmul
  field_simp [hp0.ne', hne_den, hne_sub]

/-- Specialization of `Real.ascPochhammer_neg_inv_div_one_sub_inv_eq` at `p = 2`:
`(-1 / 2)_k / (1 / 2)_k = -1 / (2 * k - 1)`. -/
theorem ascPochhammer_neg_half_div_half (k : ℕ) :
    (ascPochhammer ℝ k).eval (-1 / 2) / (ascPochhammer ℝ k).eval (1 / 2) =
      -1 / (2 * (k : ℝ) - 1) := by
  have h := ascPochhammer_neg_inv_div_one_sub_inv_eq (p := 2) (by norm_num) k
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  exact h

end PochhammerRatio

/-! ### 2. Internal Hypergeometric Euler-Operator Identity -/
section EulerOperatorHelpers

private lemma eval_ascPochhammer_succ_left (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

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

private lemma hasSum_one_sub_rpow_neg (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * z ^ n) ((1 - z) ^ (-b)) := by
  have hz_ball : -z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hz
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hz_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma one_sub_inv_add_nat_ne_zero {p : ℝ} (hp : 1 < p) (n : ℕ) :
    (1 - 1 / p) + (n : ℝ) ≠ 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpos : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  positivity

private lemma hasSum_mul_deriv_ordinaryHypergeometric (a b : ℝ) {c z : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (z * deriv (ordinaryHypergeometric a b c) z) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hz_norm : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  rw [deriv_ordinaryHypergeometric a b hc hz_norm]
  have hbase :=
    ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz_norm).mul_left
      (a * b / c)).mul_left z
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  refine hbase.congr_fun fun m ↦ ?_
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [mul_inv, mul_inv]
  field_simp [hc0, hm1]

/-- Key Euler-operator reduction on `|z| < 1`: for `1 < p` and any `α : ℝ`,
`₂F₁(α, -1 / p; 1 - 1 / p; z) - p * z * (d/dz) ₂F₁(α, -1 / p; 1 - 1 / p; z) = (1 - z) ^ (-α)`. -/
private lemma ordinaryHypergeometric_sub_mul_deriv_eq_one_sub_rpow {p α z : ℝ} (hp : 1 < p)
    (hz : |z| < 1) :
    ordinaryHypergeometric α (-1 / p) (1 - 1 / p) z -
      p * z * deriv (ordinaryHypergeometric α (-1 / p) (1 - 1 / p)) z = (1 - z) ^ (-α) := by
  have hc := one_sub_inv_add_nat_ne_zero hp
  have hz_norm : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have h0 := hasSum_ordinaryHypergeometric α (-1 / p) (1 - 1 / p) hz_norm
  have h1 := (hasSum_mul_deriv_ordinaryHypergeometric α (-1 / p) hc hz).mul_left p
  have hcomb := h0.sub h1
  rw [← mul_assoc] at hcomb
  refine hcomb.unique ((hasSum_one_sub_rpow_neg α hz).congr_fun fun n ↦ ?_)
  have hratio := ascPochhammer_neg_inv_div_one_sub_inv_eq hp n
  have hne_den : p * (n : ℝ) - 1 ≠ 0 := by
    cases n with
    | zero => norm_num
    | succ m =>
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  have hcoef : ordinaryHypergeometricCoefficient α (-1 / p) (1 - 1 / p) n =
      ((ascPochhammer ℝ n).eval α / (n ! : ℝ)) * (-1 / (p * (n : ℝ) - 1)) := by
    rw [← hratio, ordinaryHypergeometricCoefficient]
    ring
  rw [hcoef]
  field_simp [hne_den]
  ring

end EulerOperatorHelpers

/-! ### 3. Reciprocal-Square Binomial Power Integral -/
section PowerIntegral

/-- For `1 < x` and any `β : ℝ`, `t ↦ t * ₂F₁(-1 / 2, β; 1 / 2; t ^ (-2))` has derivative
`(1 - x ^ (-2)) ^ (-β)` at `x`. -/
theorem hasDerivAt_mul_ordinaryHypergeometric_neg_half {β x : ℝ} (hx : 1 < x) :
    HasDerivAt
      (fun t : ℝ ↦ t * ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2) (t ^ (-2 : ℝ)))
      ((1 - x ^ (-2 : ℝ)) ^ (-β)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hz_pos : 0 < x ^ (-2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hz_lt : x ^ (-2 : ℝ) < 1 := by
    rw [Real.rpow_neg hx0.le, Real.rpow_two, inv_lt_one_iff₀]
    right; nlinarith
  have hz_abs : |x ^ (-2 : ℝ)| < 1 := by rwa [abs_of_pos hz_pos]
  have hz_norm : ‖x ^ (-2 : ℝ)‖ < 1 := by simpa [Real.norm_eq_abs] using hz_abs
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-2 : ℝ)) (-2 * x ^ (-2 - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hF : HasDerivAt (ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2))
      (deriv (ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2)) (x ^ (-2 : ℝ))) (x ^ (-2 : ℝ)) :=
    (hasDerivAt_ordinaryHypergeometric (-1 / 2 : ℝ) β hc hz_norm).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2) (t ^ (-2 : ℝ)))
      (deriv (ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2)) (x ^ (-2 : ℝ)) *
        (-2 * x ^ (-2 - 1 : ℝ))) x :=
    hF.comp x hpow
  refine ((hasDerivAt_id x).mul hcomp).congr_deriv ?_
  have hsymm : (ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2) : ℝ → ℝ) =
      (ordinaryHypergeometric β (-1 / 2 : ℝ) (1 - 1 / 2) : ℝ → ℝ) := by
    ext t
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ordinaryHypergeometric_symm]
  have hkey := ordinaryHypergeometric_sub_mul_deriv_eq_one_sub_rpow (p := 2) (α := β)
    (by norm_num) hz_abs
  rw [← hsymm] at hkey
  have hmul : x * x ^ (-2 - 1 : ℝ) = x ^ (-2 : ℝ) := by
    calc x * x ^ (-2 - 1 : ℝ) = x ^ (1 : ℝ) * x ^ (-2 - 1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (1 + (-2 - 1 : ℝ)) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ (-2 : ℝ) := by norm_num
  calc 1 * ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2) (x ^ (-2 : ℝ)) +
        x * (deriv (ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2)) (x ^ (-2 : ℝ)) *
          (-2 * x ^ (-2 - 1 : ℝ)))
      = ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2) (x ^ (-2 : ℝ)) -
          2 * (x * x ^ (-2 - 1 : ℝ)) *
            deriv (ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2)) (x ^ (-2 : ℝ)) := by ring
    _ = (1 - x ^ (-2 : ℝ)) ^ (-β) := by rw [hmul, hkey]

/-- Right boundary limit of `x ↦ x * ₂F₁(-1 / 2, β; 1 / 2; x ^ (-2))` as `x → 1⁺` for `β < 1`. -/
theorem tendsto_mul_ordinaryHypergeometric_neg_half_one_right {β : ℝ} (hβ₁ : β < 1) :
    Tendsto (fun x : ℝ ↦ x * ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2) (x ^ (-2 : ℝ)))
      (𝓝[>] 1)
      (𝓝 (∑' k : ℕ, ordinaryHypergeometricCoefficient (-1 / 2 : ℝ) β (1 / 2) k)) := by
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < (1 / 2 : ℝ) - (-1 / 2) - β := by linarith
  have hF := Real.tendsto_ordinaryHypergeometric_one_left hc hcab
  rw [← Real.tsum_ordinaryHypergeometricCoefficient hc hcab] at hF
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (-2 : ℝ)) (𝓝[>] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont := (Real.continuousAt_rpow_const (1 : ℝ) (-2 : ℝ) (Or.inl one_ne_zero)).tendsto
      simpa using hcont.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 1)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx1 : (1 : ℝ) < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := zero_lt_one.trans hx1
      change x ^ (-2 : ℝ) < 1
      rw [Real.rpow_neg hx0.le, Real.rpow_two, inv_lt_one_iff₀]
      right; nlinarith
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [one_mul, Function.comp_def] using hid.mul (hF.comp hpow)

/-- For `β < 1` and `1 ≤ a`, `1 ≤ b`, the reciprocal-square binomial power
`y ↦ (1 - y ^ (-2)) ^ (-β)` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_one_sub_inv_sq_rpow_neg {β : ℝ} (hβ₁ : β < 1) {a b : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ (1 - y ^ (-2 : ℝ)) ^ (-β)) volume a b := by
  set M : ℝ := max a b
  have hM1 : 1 ≤ M := ha.trans (le_max_left a b)
  have hsub : Set.uIcc a b ⊆ Set.uIcc 1 M := by
    rw [Set.uIcc_of_le hM1]
    intro y hy
    rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.trans h1, h2.trans (le_max_right a b)⟩
    · exact ⟨hb.trans h1, h2.trans (le_max_left a b)⟩
  suffices h1M : IntervalIntegrable (fun y : ℝ ↦ (1 - y ^ (-2 : ℝ)) ^ (-β)) volume 1 M from
    h1M.mono_set hsub
  by_cases hβ0 : β ≤ 0
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hM1]
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by linarith))
    refine continuousOn_const.sub ?_
    exact continuousOn_id.rpow_const fun y hy ↦ Or.inl (by change y ≠ 0; linarith [hy.1])
  · push Not at hβ0
    have hM0 : 0 < M := zero_lt_one.trans_le hM1
    have hbase : IntervalIntegrable
        (fun y : ℝ ↦ (M ^ (2 : ℝ)) ^ β * (y - 1) ^ (-β)) volume 1 M := by
      have hr : IntervalIntegrable (fun x : ℝ ↦ x ^ (-β)) volume (1 - 1) (M - 1) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa only [sub_add_cancel] using (hr.comp_sub_right 1).const_mul ((M ^ (2 : ℝ)) ^ β)
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (1 - y ^ (-2 : ℝ)) ^ (-β))
        (volume.restrict (Set.uIoc 1 M)) :=
      ((measurable_const.sub
        (measurable_id.pow_const (-2 : ℝ))).pow_const (-β)).aestronglyMeasurable
    refine hbase.mono_fun' hmeas ?_
    rw [Set.uIoc_of_le hM1]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy ↦ ?_)
    have hy1 : 1 < y := hy.1
    have hyM : y ≤ M := hy.2
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have hbase_le : (y - 1) / M ^ 2 ≤ 1 - y ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hy0.le, Real.rpow_two]
      have h1 : 1 - (y ^ 2)⁻¹ = (y - 1) * (y + 1) / y ^ 2 := by
        field_simp [hy0.ne']; ring
      rw [h1, div_le_div_iff₀ (sq_pos_of_pos hM0) (sq_pos_of_pos hy0)]
      have hy_sq : y ^ 2 ≤ M ^ 2 := by nlinarith
      have hmul : (y - 1) * y ^ 2 ≤ (y - 1) * M ^ 2 :=
        mul_le_mul_of_nonneg_left hy_sq (sub_pos.mpr hy1).le
      have hmul2 : (y - 1) * 1 * M ^ 2 ≤ (y - 1) * (y + 1) * M ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hy1).le) (sq_nonneg M)
      linarith
    have hpos_lhs : 0 < (y - 1) / M ^ 2 := div_pos (sub_pos.mpr hy1) (sq_pos_of_pos hM0)
    have hpos_rhs : 0 < 1 - y ^ (-2 : ℝ) := hpos_lhs.trans_le hbase_le
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos_rhs.le _)]
    calc (1 - y ^ (-2 : ℝ)) ^ (-β)
        ≤ ((y - 1) / M ^ 2) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hpos_lhs hbase_le (by linarith)
      _ = (y - 1) ^ (-β) / (M ^ 2) ^ (-β) :=
          Real.div_rpow (sub_pos.mpr hy1).le (sq_nonneg M) (-β)
      _ = (M ^ (2 : ℝ)) ^ β * (y - 1) ^ (-β) := by
          rw [Real.rpow_two, Real.rpow_neg (sq_nonneg M), div_inv_eq_mul, mul_comm]

/-- Exact evaluation of the reciprocal-square binomial power integral on `[1, x]` for `β < 1` and
`1 ≤ x`:
`∫ y in 1..x, (1 - y ^ (-2)) ^ (-β) = x * ₂F₁(-1 / 2, β; 1 / 2; x ^ (-2)) - ∑' k, d_k`. -/
theorem integral_one_sub_inv_sq_rpow_neg {β x : ℝ} (hβ₁ : β < 1) (hx : 1 ≤ x) :
    ∫ y in (1 : ℝ)..x, (1 - y ^ (-2 : ℝ)) ^ (-β) =
      x * ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2) (x ^ (-2 : ℝ)) -
        ∑' k : ℕ, ordinaryHypergeometricCoefficient (-1 / 2 : ℝ) β (1 / 2) k := by
  rcases eq_or_lt_of_le hx with rfl | hx1
  · simp only [intervalIntegral.integral_same, Real.one_rpow, one_mul, ordinaryHypergeometric,
      ordinaryHypergeometric_sum_eq, one_pow, smul_eq_mul, mul_one,
      ordinaryHypergeometricCoefficient, sub_self]
  · set f : ℝ → ℝ := fun y ↦ (1 - y ^ (-2 : ℝ)) ^ (-β)
    set F : ℝ → ℝ := fun t ↦ t * ordinaryHypergeometric (-1 / 2 : ℝ) β (1 / 2) (t ^ (-2 : ℝ))
    set L : ℝ := ∑' k : ℕ, ordinaryHypergeometricCoefficient (-1 / 2 : ℝ) β (1 / 2) k
    have hint : IntervalIntegrable f volume 1 x :=
      intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ le_rfl hx
    have hftc : ∀ t ∈ Set.Ioo (1 : ℝ) x, ∫ y in t..x, f y = F x - F t := fun t ht ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_)
        (intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ ht.1.le hx)
      rw [Set.uIcc_of_le ht.2.le] at hy
      exact hasDerivAt_mul_ordinaryHypergeometric_neg_half (ht.1.trans_le hy.1)
    have hlim_rhs : Tendsto (fun t : ℝ ↦ F x - F t) (𝓝[>] 1) (𝓝 (F x - L)) :=
      (tendsto_mul_ordinaryHypergeometric_neg_half_one_right hβ₁).const_sub (F x)
    have hlim_lhs : Tendsto (fun t : ℝ ↦ ∫ y in t..x, f y) (𝓝[>] 1)
        (𝓝 (∫ y in (1 : ℝ)..x, f y)) := by
      have hprim : ContinuousOn (fun t : ℝ ↦ ∫ y in (1 : ℝ)..t, f y) (Set.Icc 1 x) := by
        simpa only [Set.uIcc_of_le hx] using
          intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      have hprim_lim : Tendsto (fun t : ℝ ↦ ∫ y in (1 : ℝ)..t, f y) (𝓝[>] 1) (𝓝 0) := by
        have h1 := (hprim 1 ⟨le_rfl, hx⟩).mono_left
          (le_inf nhdsWithin_le_nhds
            (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hx1) Set.Ioo_subset_Icc_self)))
        simpa only [intervalIntegral.integral_same] using h1
      have hsub := hprim_lim.const_sub (∫ y in (1 : ℝ)..x, f y)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx1] with t ht
      have h1t : IntervalIntegrable f volume 1 t :=
        intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ le_rfl ht.1.le
      have htx : IntervalIntegrable f volume t x :=
        intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ ht.1.le hx
      linarith [intervalIntegral.integral_add_adjacent_intervals h1t htx]
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hx1] with t ht using (hftc t ht).symm))

/-- For `β < 1`, the map `x ↦ ∫ y in 1..x, (1 - y ^ (-2)) ^ (-β)` is strictly increasing on
`[1, ∞)`. -/
theorem strictMonoOn_integral_one_sub_inv_sq_rpow_neg {β : ℝ} (hβ₁ : β < 1) :
    StrictMonoOn (fun x : ℝ ↦ ∫ y in (1 : ℝ)..x, (1 - y ^ (-2 : ℝ)) ^ (-β)) (Set.Ici 1) := by
  intro a ha b hb hab
  set f : ℝ → ℝ := fun y ↦ (1 - y ^ (-2 : ℝ)) ^ (-β)
  have hint_a : IntervalIntegrable f volume 1 a :=
    intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ le_rfl ha
  have hint_ab : IntervalIntegrable f volume a b :=
    intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ ha hb
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab, lt_add_iff_pos_right]
  set m : ℝ := (a + b) / 2
  have hm_gt_a : a < m := by dsimp only [m]; linarith
  have hm_lt_b : m < b := by dsimp only [m]; linarith
  have hm1 : 1 < m := lt_of_le_of_lt ha hm_gt_a
  have hint_am : IntervalIntegrable f volume a m :=
    intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ ha hm1.le
  have hint_mb : IntervalIntegrable f volume m b :=
    intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ hm1.le hb
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb]
  have hnonneg : 0 ≤ ∫ y in a..m, f y := by
    refine intervalIntegral.integral_nonneg hm_gt_a.le fun y hy ↦ ?_
    exact Real.rpow_nonneg (by
      have hy1 : 1 ≤ y := ha.trans hy.1
      have hy0 : 0 < y := zero_lt_one.trans_le hy1
      rw [sub_nonneg, Real.rpow_neg hy0.le, Real.rpow_two, inv_le_one_iff₀]
      right; nlinarith) _
  have hpos : 0 < ∫ y in m..b, f y := by
    refine intervalIntegral.integral_pos hm_lt_b ?_ (fun y hy ↦ ?_) ⟨b, ⟨hm_lt_b.le, le_rfl⟩, ?_⟩
    · refine ContinuousOn.rpow_const ?_ (fun y hy ↦ Or.inl ?_)
      · refine continuousOn_const.sub ?_
        exact continuousOn_id.rpow_const fun y hy ↦
          Or.inl (by change y ≠ 0; linarith [hm1.trans_le hy.1])
      · have hy1 : 1 < y := hm1.trans_le hy.1
        have hy0 : 0 < y := zero_lt_one.trans hy1
        rw [sub_ne_zero]
        refine ne_of_gt ?_
        rw [Real.rpow_neg hy0.le, Real.rpow_two, inv_lt_one_iff₀]
        right; nlinarith
    · have hy1 : 1 < y := hm1.trans hy.1
      have hy0 : 0 < y := zero_lt_one.trans hy1
      exact (Real.rpow_pos_of_pos (by
        rw [sub_pos, Real.rpow_neg hy0.le, Real.rpow_two, inv_lt_one_iff₀]
        right; nlinarith) _).le
    · have hb1 : 1 < b := hm1.trans hm_lt_b
      have hb0 : 0 < b := zero_lt_one.trans hb1
      exact Real.rpow_pos_of_pos (by
        rw [sub_pos, Real.rpow_neg hb0.le, Real.rpow_two, inv_lt_one_iff₀]
        right; nlinarith) _
  linarith

/-- For every `β < 1`, the reciprocal-square binomial power integral diverges to `+∞` as
`x → +∞`. -/
theorem tendsto_integral_one_sub_inv_sq_rpow_neg_atTop {β : ℝ} (hβ₁ : β < 1) :
    Tendsto (fun x : ℝ ↦ ∫ y in (1 : ℝ)..x, (1 - y ^ (-2 : ℝ)) ^ (-β)) atTop atTop := by
  set f : ℝ → ℝ := fun y ↦ (1 - y ^ (-2 : ℝ)) ^ (-β)
  set c : ℝ := min 1 ((3 / 4 : ℝ) ^ (-β))
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  have hlin : Tendsto (fun x : ℝ ↦ (∫ y in (1 : ℝ)..2, f y) + c * (x - 2)) atTop atTop :=
    tendsto_atTop_add_const_left atTop _
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hc_pos)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hint12 : IntervalIntegrable f volume 1 2 :=
    intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ le_rfl (by norm_num)
  have hint2x : IntervalIntegrable f volume 2 x :=
    intervalIntegrable_one_sub_inv_sq_rpow_neg hβ₁ (by norm_num) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hint2x]
  have hbound : c * (x - 2) ≤ ∫ y in (2 : ℝ)..x, f y := by
    have hconst : ∫ _ in (2 : ℝ)..x, c = c * (x - 2) := by
      simp [intervalIntegral.integral_const, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hx intervalIntegrable_const hint2x fun y hy ↦ ?_
    have hy2 : 2 ≤ y := hy.1
    have hy0 : 0 < y := by linarith
    have hlo : (3 / 4 : ℝ) ≤ 1 - y ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hy0.le, Real.rpow_two]
      have hsq : (4 : ℝ) ≤ y ^ 2 := by nlinarith
      have hinv : (y ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
      linarith
    have hhi : 1 - y ^ (-2 : ℝ) ≤ 1 := by
      linarith [Real.rpow_nonneg hy0.le (-2 : ℝ)]
    by_cases hβ0 : 0 ≤ β
    · exact (min_le_left _ _).trans (by
        calc (1 : ℝ) = (1 : ℝ) ^ (-β) := (Real.one_rpow _).symm
          _ ≤ (1 - y ^ (-2 : ℝ)) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hhi (by linarith))
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow (by norm_num) hlo (by linarith))
  linarith

end PowerIntegral

/-! ### 4. Binomial Power ODE Profile -/
section BinomialPowerODE

/-- Canonical hypergeometric solution profile of the first-order binomial power ODE
`y * g'(y) - g(y) = (1 - y ^ p) ^ (-α)` with initial data `g(0) = -1` and `g'(0) = 0`:
`binomialPowerODEProfile p α y = -₂F₁(α, -1 / p; 1 - 1 / p; y ^ p)`. -/
def binomialPowerODEProfile (p α y : ℝ) : ℝ :=
  -ordinaryHypergeometric α (-1 / p) (1 - 1 / p) (y ^ p)

/-- Function-level defining formula for `Real.binomialPowerODEProfile`. -/
theorem binomialPowerODEProfile_def (p α : ℝ) :
    binomialPowerODEProfile p α = fun y ↦ -ordinaryHypergeometric α (-1 / p) (1 - 1 / p) (y ^ p) :=
  by rfl

/-- Pointwise defining formula for `Real.binomialPowerODEProfile`. -/
theorem binomialPowerODEProfile_apply (p α y : ℝ) :
    binomialPowerODEProfile p α y = -ordinaryHypergeometric α (-1 / p) (1 - 1 / p) (y ^ p) :=
  by rfl

/-- Initial value at `y = 0`: `binomialPowerODEProfile p α 0 = -1` for `0 < p`. -/
@[simp]
theorem binomialPowerODEProfile_zero {p α : ℝ} (hp : 0 < p) :
    binomialPowerODEProfile p α 0 = -1 := by
  simp [binomialPowerODEProfile_apply, Real.zero_rpow hp.ne']

/-- For `0 < p`, `binomialPowerODEProfile p α` is continuous on `[0, 1)`. -/
theorem continuousOn_binomialPowerODEProfile {p α : ℝ} (hp : 0 < p) :
    ContinuousOn (binomialPowerODEProfile p α) (Set.Ico 0 1) := by
  rw [binomialPowerODEProfile_def]
  have hhg : ContinuousOn (ordinaryHypergeometric α (-1 / p) (1 - 1 / p) : ℝ → ℝ)
      (Metric.ball 0 1) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ α (-1 / p) (1 - 1 / p)).continuousOn
  have hpow : ContinuousOn (fun y : ℝ ↦ y ^ p) (Set.Ico 0 1) :=
    (Real.continuous_rpow_const hp.le).continuousOn
  have hmaps : Set.MapsTo (fun y : ℝ ↦ y ^ p) (Set.Ico 0 1) (Metric.ball (0 : ℝ) 1) := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hy.1 p)]
    exact Real.rpow_lt_one hy.1 hy.2 hp
  exact (hhg.comp hpow hmaps).neg

/-- For `0 < p`, `binomialPowerODEProfile p α` is `C^∞` on `(0, 1)`. -/
theorem contDiffOn_binomialPowerODEProfile {p α : ℝ} (hp : 0 < p) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (binomialPowerODEProfile p α) (Set.Ioo 0 1) := by
  rw [binomialPowerODEProfile_def]
  have hhg : ContDiffOn ℝ n (ordinaryHypergeometric α (-1 / p) (1 - 1 / p) : ℝ → ℝ)
      (Metric.ball 0 1) :=
    Hypergeometric.contDiffOn_ordinaryHypergeometric α (-1 / p) (1 - 1 / p)
  have hpow : ContDiffOn ℝ n (fun y : ℝ ↦ y ^ p) (Set.Ioo 0 1) :=
    contDiffOn_id.rpow_const_of_ne fun y hy ↦ hy.1.ne'
  have hmaps : Set.MapsTo (fun y : ℝ ↦ y ^ p) (Set.Ioo 0 1) (Metric.ball (0 : ℝ) 1) := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hy.1 p)]
    exact Real.rpow_lt_one hy.1.le hy.2 hp
  exact (hhg.comp hpow hmaps).neg

/-- For `1 < p`, `binomialPowerODEProfile p α` has two-sided derivative `0` at `y = 0`. -/
theorem hasDerivAt_binomialPowerODEProfile_zero {p α : ℝ} (hp : 1 < p) :
    HasDerivAt (binomialPowerODEProfile p α) 0 0 := by
  rw [binomialPowerODEProfile_def]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ p) 0 0 := by
    have h := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := p) (Or.inr hp.le)
    rw [Real.zero_rpow (by linarith), mul_zero] at h
    exact h
  have hhg := hasDerivAt_ordinaryHypergeometric α (-1 / p) (one_sub_inv_add_nat_ne_zero hp)
    (z := (0 : ℝ)) (by simp)
  rw [← Real.zero_rpow hp0.ne'] at hhg
  exact ((hhg.comp (0 : ℝ) hpow).neg).congr_deriv (by ring)

/-- Exact first derivative of `binomialPowerODEProfile p α` on `(0, 1)` for `1 < p`. -/
theorem hasDerivAt_binomialPowerODEProfile {p α y : ℝ} (hp : 1 < p) (hy₀ : 0 < y) (hy₁ : y < 1) :
    HasDerivAt (binomialPowerODEProfile p α)
      (α / (1 - 1 / p) * y ^ (p - 1) *
        ordinaryHypergeometric (α + 1) (1 - 1 / p) (2 - 1 / p) (y ^ p)) y := by
  rw [binomialPowerODEProfile_def]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnorm : ‖y ^ p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy₀ p)]
    exact Real.rpow_lt_one hy₀.le hy₁ hp0
  have hhg := hasDerivAt_ordinaryHypergeometric α (-1 / p) (one_sub_inv_add_nat_ne_zero hp) hnorm
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * y ^ (p - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy₀.ne')
  refine ((hhg.comp y hpow).neg).congr_deriv ?_
  have h1 : (-1 / p : ℝ) + 1 = 1 - 1 / p := by ring
  have h2 : (1 - 1 / p : ℝ) + 1 = 2 - 1 / p := by ring
  rw [h1, h2]
  field_simp [hp0.ne']

/-- First-order binomial power ODE on `(0, 1)`: for `1 < p` and `0 < y < 1`,
`y * g'(y) - g(y) = (1 - y ^ p) ^ (-α)`. -/
theorem binomialPowerODEProfile_ode {p α y : ℝ} (hp : 1 < p) (hy₀ : 0 < y) (hy₁ : y < 1) :
    y * deriv (binomialPowerODEProfile p α) y - binomialPowerODEProfile p α y =
      (1 - y ^ p) ^ (-α) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hz_pos : 0 < y ^ p := Real.rpow_pos_of_pos hy₀ p
  have hz_lt : y ^ p < 1 := Real.rpow_lt_one hy₀.le hy₁ hp0
  have hz_abs : |y ^ p| < 1 := by rwa [abs_of_pos hz_pos]
  have hz_norm : ‖y ^ p‖ < 1 := by simpa [Real.norm_eq_abs] using hz_abs
  have hd_hg := deriv_ordinaryHypergeometric α (-1 / p) (one_sub_inv_add_nat_ne_zero hp) hz_norm
  have h1 : (-1 / p : ℝ) + 1 = 1 - 1 / p := by ring
  have h2 : (1 - 1 / p : ℝ) + 1 = 2 - 1 / p := by ring
  rw [h1, h2] at hd_hg
  have hd_g := (hasDerivAt_binomialPowerODEProfile (α := α) hp hy₀ hy₁).deriv
  have hmul : y * y ^ (p - 1) = y ^ p := by
    calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
      _ = y ^ (1 + (p - 1)) := (Real.rpow_add hy₀ _ _).symm
      _ = y ^ p := by ring_nf
  have hkey := ordinaryHypergeometric_sub_mul_deriv_eq_one_sub_rpow (p := p) (α := α) hp hz_abs
  rw [hd_g, binomialPowerODEProfile_apply]
  rw [hd_hg] at hkey
  have hterm : y * (α / (1 - 1 / p) * y ^ (p - 1) *
      ordinaryHypergeometric (α + 1) (1 - 1 / p) (2 - 1 / p) (y ^ p)) =
      -(p * y ^ p * (α * (-1 / p) / (1 - 1 / p) *
        ordinaryHypergeometric (α + 1) (1 - 1 / p) (2 - 1 / p) (y ^ p))) := by
    calc y * (α / (1 - 1 / p) * y ^ (p - 1) *
            ordinaryHypergeometric (α + 1) (1 - 1 / p) (2 - 1 / p) (y ^ p))
        = (y * y ^ (p - 1)) * (α / (1 - 1 / p) *
            ordinaryHypergeometric (α + 1) (1 - 1 / p) (2 - 1 / p) (y ^ p)) := by ring
      _ = y ^ p * (α / (1 - 1 / p) *
            ordinaryHypergeometric (α + 1) (1 - 1 / p) (2 - 1 / p) (y ^ p)) := by rw [hmul]
      _ = -(p * y ^ p * (α * (-1 / p) / (1 - 1 / p) *
            ordinaryHypergeometric (α + 1) (1 - 1 / p) (2 - 1 / p) (y ^ p))) := by
          field_simp [hp0.ne']
  rw [hterm]
  linear_combination hkey

/-- Integrating-factor form of the binomial power ODE on `(0, 1)`:
`d/dy (g(y) / y) = y ^ (-2) * (1 - y ^ p) ^ (-α)`. -/
theorem hasDerivAt_binomialPowerODEProfile_div_self {p α y : ℝ} (hp : 1 < p) (hy₀ : 0 < y)
    (hy₁ : y < 1) :
    HasDerivAt (fun t : ℝ ↦ binomialPowerODEProfile p α t / t)
      (y ^ (-2 : ℝ) * (1 - y ^ p) ^ (-α)) y := by
  have hd := (hasDerivAt_binomialPowerODEProfile (α := α) hp hy₀ hy₁).differentiableAt.hasDerivAt
  refine (hd.div (hasDerivAt_id y) hy₀.ne').congr_deriv ?_
  have hode := binomialPowerODEProfile_ode (α := α) hp hy₀ hy₁
  rw [Real.rpow_neg hy₀.le, Real.rpow_two]
  dsimp only [id_eq]
  rw [show deriv (binomialPowerODEProfile p α) y * y - binomialPowerODEProfile p α y * 1 =
      y * deriv (binomialPowerODEProfile p α) y - binomialPowerODEProfile p α y by ring, hode]
  ring

/-- Exact second derivative of `binomialPowerODEProfile p α` on `(0, 1)` for `1 < p`:
`g''(y) = α * p * y ^ (p - 2) * (1 - y ^ p) ^ (-α - 1)`. -/
theorem hasDerivAt_deriv_binomialPowerODEProfile {p α y : ℝ} (hp : 1 < p) (hy₀ : 0 < y)
    (hy₁ : y < 1) :
    HasDerivAt (deriv (binomialPowerODEProfile p α))
      (α * p * y ^ (p - 2) * (1 - y ^ p) ^ (-α - 1)) y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have heq : deriv (binomialPowerODEProfile p α) =ᶠ[𝓝 y]
      fun t : ℝ ↦ (binomialPowerODEProfile p α t + (1 - t ^ p) ^ (-α)) / t := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hy₀, hy₁⟩] with t ht
    have hode := binomialPowerODEProfile_ode (α := α) hp ht.1 ht.2
    rw [eq_div_iff ht.1.ne']
    linear_combination hode
  have hg := (hasDerivAt_binomialPowerODEProfile (α := α) hp hy₀ hy₁).differentiableAt.hasDerivAt
  have h1yp : 0 < 1 - y ^ p := sub_pos.mpr (Real.rpow_lt_one hy₀.le hy₁ hp0)
  have hpow : HasDerivAt (fun t : ℝ ↦ 1 - t ^ p) (-(p * y ^ (p - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy₀.ne')).const_sub 1
  have hbin : HasDerivAt (fun t : ℝ ↦ (1 - t ^ p) ^ (-α))
      (α * p * y ^ (p - 1) * (1 - y ^ p) ^ (-α - 1)) y :=
    (hpow.rpow_const (Or.inl h1yp.ne')).congr_deriv (by ring)
  refine (((hg.add hbin).div (hasDerivAt_id y) hy₀.ne').congr_of_eventuallyEq heq).congr_deriv ?_
  have hode := binomialPowerODEProfile_ode (α := α) hp hy₀ hy₁
  have hrp : y ^ (p - 1) * y / y ^ 2 = y ^ (p - 2) := by
    have h1 : y ^ (p - 1) * y = y ^ p := by
      calc y ^ (p - 1) * y = y ^ (p - 1) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = y ^ (p - 1 + 1) := (Real.rpow_add hy₀ _ _).symm
        _ = y ^ p := by ring_nf
    rw [h1, ← Real.rpow_two y, ← Real.rpow_sub hy₀]
  dsimp only [id_eq]
  calc ((deriv (binomialPowerODEProfile p α) y + α * p * y ^ (p - 1) * (1 - y ^ p) ^ (-α - 1)) * y -
          (binomialPowerODEProfile p α y + (1 - y ^ p) ^ (-α)) * 1) / y ^ 2
      = ((y * deriv (binomialPowerODEProfile p α) y - binomialPowerODEProfile p α y -
          (1 - y ^ p) ^ (-α)) + α * p * (y ^ (p - 1) * y) * (1 - y ^ p) ^ (-α - 1)) / y ^ 2 := by
        ring
    _ = α * p * (y ^ (p - 1) * y / y ^ 2) * (1 - y ^ p) ^ (-α - 1) := by
        rw [hode, sub_self, zero_add]; ring
    _ = α * p * y ^ (p - 2) * (1 - y ^ p) ^ (-α - 1) := by rw [hrp]

/-- Uniqueness up to a linear term `C * y`: any function `f` with `f 0 = -1` solving
`(f(t) / t)' = y ^ (-2) * (1 - y ^ p) ^ (-α)` on `(0, 1)` differs from
`binomialPowerODEProfile p α` by `C * y` on `[0, 1)`. -/
theorem eq_binomialPowerODEProfile_add_mul {p α : ℝ} {f : ℝ → ℝ} (hp : 1 < p) (hf0 : f 0 = -1)
    (hode : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f t / t) (y ^ (-2 : ℝ) * (1 - y ^ p) ^ (-α)) y) :
    ∃ C : ℝ, ∀ y ∈ Set.Ico (0 : ℝ) 1, f y = binomialPowerODEProfile p α y + C * y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let h : ℝ → ℝ := fun t ↦ f t / t - binomialPowerODEProfile p α t / t
  have hh : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h 0 y := fun y hy ↦
    ((hode y hy).sub
      (hasDerivAt_binomialPowerODEProfile_div_self (α := α) hp hy.1 hy.2)).congr_deriv (sub_self _)
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy ↦ (hh y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hh y hy).deriv)
  refine ⟨C, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [hf0, binomialPowerODEProfile_zero hp0]
  · have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy0, hy.2⟩
    have heq := hC y hy_mem
    dsimp only [h] at heq
    have hmul := congrArg (· * y) heq
    rw [sub_mul, div_mul_cancel₀ _ hy0.ne', div_mul_cancel₀ _ hy0.ne'] at hmul
    linarith

/-- Full uniqueness with right-derivative normalization at `0`: if `f 0 = -1`,
`HasDerivWithinAt f c (Set.Ici 0) 0`, and `(f(t) / t)' = y ^ (-2) * (1 - y ^ p) ^ (-α)` on `(0, 1)`,
then `f y = binomialPowerODEProfile p α y + c * y` on `[0, 1)`. -/
theorem eq_binomialPowerODEProfile_add_deriv_zero_mul {p α c : ℝ} {f : ℝ → ℝ} (hp : 1 < p)
    (hf0 : f 0 = -1) (hf0' : HasDerivWithinAt f c (Set.Ici 0) 0)
    (hode : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f t / t) (y ^ (-2 : ℝ) * (1 - y ^ p) ^ (-α)) y) :
    ∀ y ∈ Set.Ico (0 : ℝ) 1, f y = binomialPowerODEProfile p α y + c * y := by
  obtain ⟨C, hC⟩ := eq_binomialPowerODEProfile_add_mul hp hf0 hode
  have hev : f =ᶠ[𝓝[≥] (0 : ℝ)] fun y ↦ binomialPowerODEProfile p α y + C * y := by
    filter_upwards [Ico_mem_nhdsGE zero_lt_one] with y hy using hC y hy
  have hg_d : HasDerivWithinAt (fun y : ℝ ↦ binomialPowerODEProfile p α y + C * y) C
      (Set.Ici 0) 0 := by
    have h1 := (hasDerivAt_binomialPowerODEProfile_zero (α := α) hp).hasDerivWithinAt
      (s := Set.Ici 0)
    have h2 : HasDerivWithinAt (fun y : ℝ ↦ C * y) C (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul C).hasDerivWithinAt (s := Set.Ici 0)
    exact (h1.add h2).congr_deriv (zero_add C)
  have hf_d : HasDerivWithinAt f C (Set.Ici 0) 0 :=
    hg_d.congr_of_eventuallyEq hev (hC 0 ⟨le_rfl, zero_lt_one⟩)
  have hCc : C = c :=
    (hf_d.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hf0'.derivWithin (uniqueDiffWithinAt_Ici 0))
  subst hCc
  exact hC

/-- Exact Gamma left boundary limit of `binomialPowerODEProfile p α` at `y = 1⁻` for `1 < p` and
`α < 1`. -/
theorem tendsto_binomialPowerODEProfile_one_left {p α : ℝ} (hp : 1 < p) (hα : α < 1) :
    Tendsto (binomialPowerODEProfile p α) (𝓝[<] 1)
      (𝓝 (-(Real.Gamma (1 - 1 / p) * Real.Gamma (1 - α) / Real.Gamma (1 - α - 1 / p)))) := by
  rw [binomialPowerODEProfile_def]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcab : 0 < (1 - 1 / p) - α - (-1 / p) := by rw [neg_div]; linarith
  have hhg := Real.tendsto_ordinaryHypergeometric_one_left (one_sub_inv_add_nat_ne_zero hp) hcab
  rw [show (1 - 1 / p) - α - (-1 / p) = 1 - α by ring,
    show (1 - 1 / p) - α = 1 - α - 1 / p by ring,
    show (1 - 1 / p) - (-1 / p) = 1 by ring, Real.Gamma_one, mul_one] at hhg
  have hpow : Tendsto (fun y : ℝ ↦ y ^ p) (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont := (Real.continuousAt_rpow_const (1 : ℝ) p (Or.inl one_ne_zero)).tendsto
      simpa using hcont.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
      exact Real.rpow_lt_one hy.1.le hy.2 hp0
  exact (hhg.comp hpow).neg

/-- Left boundary limit of `binomialPowerODEProfile p (1 / 2)` at `y = 1⁻` for `1 < p`. -/
theorem tendsto_binomialPowerODEProfile_half_one_left {p : ℝ} (hp : 1 < p) :
    Tendsto (binomialPowerODEProfile p (1 / 2)) (𝓝[<] 1)
      (𝓝 (-(Real.Gamma (1 - 1 / p) * Real.sqrt Real.pi / Real.Gamma (1 / 2 - 1 / p)))) := by
  have h := tendsto_binomialPowerODEProfile_one_left (α := 1 / 2) hp (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  exact h

/-- For `2 < p`, the limiting Gamma ratio `Γ(1 - 1 / p) * √π / Γ(1 / 2 - 1 / p)` is strictly
positive (so `binomialPowerODEProfile p (1 / 2)` has a strictly negative limit at `1⁻`). -/
theorem gamma_ratio_half_pos {p : ℝ} (hp : 2 < p) :
    0 < Real.Gamma (1 - 1 / p) * Real.sqrt Real.pi / Real.Gamma (1 / 2 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]
    linarith
  have h2 : 0 < 1 / 2 - 1 / p := by
    rw [sub_pos, div_lt_div_iff₀ hp0 two_pos]
    linarith
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos h1) (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.Gamma_pos_of_pos h2)

/-- Boundary sharpness and closed-form witness at `(p, α) = (2, 1 / 2)`:
`binomialPowerODEProfile 2 (1 / 2) y = -√(1 - y ^ 2)` on `|y| < 1`. -/
theorem binomialPowerODEProfile_two_half {y : ℝ} (hy : |y| < 1) :
    binomialPowerODEProfile 2 (1 / 2) y = -Real.sqrt (1 - y ^ 2) := by
  rw [binomialPowerODEProfile_apply, Real.rpow_two, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hy2 : |y ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg y]
  have hy2_norm : ‖y ^ 2‖ < 1 := by simpa [Real.norm_eq_abs] using hy2
  have hsum1 := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (-1 / 2) (1 / 2) hy2_norm
  have hsum2 := hasSum_one_sub_rpow_neg (-1 / 2 : ℝ) hy2
  have heq : ordinaryHypergeometric (1 / 2 : ℝ) (-1 / 2) (1 / 2) (y ^ 2) =
      (1 - y ^ 2) ^ (1 / 2 : ℝ) := by
    have h := hsum1.unique (hsum2.congr_fun fun n ↦ ?_)
    · rw [show -(-1 / 2 : ℝ) = 1 / 2 by ring] at h
      exact h
    · have hne : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 :=
        (ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)).ne'
      simp only [ordinaryHypergeometricCoefficient]
      field_simp [hne]
  rw [heq, ← Real.sqrt_eq_rpow]

/-- At the critical threshold `p = 2`, the `α = 1 / 2` profile vanishes as `y → 1⁻`. -/
theorem tendsto_binomialPowerODEProfile_two_half_one_left :
    Tendsto (binomialPowerODEProfile 2 (1 / 2)) (𝓝[<] 1) (𝓝 0) := by
  have h := tendsto_binomialPowerODEProfile_half_one_left (p := 2) (by norm_num)
  norm_num [Real.Gamma_zero] at h
  exact h

end BinomialPowerODE

end Real

end
