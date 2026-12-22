module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.AbelSummation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Iterated Logarithms, Iterated Exponentials, and Abel Summation Integrals

This module develops reusable infrastructure for iterated logarithms `Real.iterLog`,
iterated exponentials `Real.iterExp`, quantitative iterated-logarithm growth/decay bounds, and
Abel summation transfer identities and asymptotic integrals of `1 / (Real.iterLog 3 t) ^ k`:

1. **Iterated logarithms and exponentials**: defines `Real.iterLog k x = Real.log^[k] x` and
   `Real.iterExp k x = Real.exp^[k] x`, establishes exact inverse identities, strict positivity and
   monotonicity on `[iterExp k 1, ∞)`, and asymptotic domination
   `Real.tendsto_iterLog_three_pow_div_log_rpow` showing
   `(Real.iterLog 3 x) ^ m / (Real.log x) ^ α → 0` for any `α > 0`, together with
   `Real.tendsto_id_div_pow_log_atTop`.
2. **Derivatives and Abel summation integrals**: proves `Real.hasDerivAt_iterLog_three`,
   `Real.hasDerivAt_inv_iterLog_three_pow`, `Real.exists_integral_inv_log_iterLog_three_le`, and
   the integration-by-parts asymptotic `Real.exists_abs_integral_inv_iterLog_three_pow_sub_le`,
   `∫ t in a..x, 1 / (iterLog 3 t) ^ k = x / (iterLog 3 x) ^ k +`
   `O(x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * log x))`.
3. **Abel summation transfer**: applies Mathlib's `sum_mul_eq_sub_sub_integral_mul` to prove
   `Real.sum_Ioc_div_eq_abel` and the quantitative sum-to-reciprocal transfer theorem
   `Real.exists_abs_sum_div_sub_abel_iterLog_le` together with an unconditional model witness.

## Main declarations

- `Real.iterLog`, `Real.iterExp`: `k`-fold iterated logarithm and exponential on `ℝ`.
- `Real.iterLog_iterExp`, `Real.iterExp_iterLog_of_le`, `Real.le_iterLog_of_iterExp_le`,
  `Real.lt_iterLog_of_iterExp_lt`, `Real.one_le_iterLog_of_iterExp_one_le`,
  `Real.one_le_log_of_iterExp_one_le`, `Real.iterLog_pos_of_iterExp_zero_lt`,
  `Real.iterLog_le_iterLog_of_iterExp_zero_lt`, `Real.iterLog_two_le_log`,
  `Real.iterLog_three_le_log`: domain-safe iterated logarithm and exponential API.
- `Real.tendsto_pow_log_div_rpow_atTop`, `Real.tendsto_iterLog_three_pow_div_log_rpow`,
  `Real.tendsto_id_div_pow_log_atTop`: iterated-logarithm versus power-logarithm growth bounds.
- `Real.hasDerivAt_iterLog_two`, `Real.hasDerivAt_iterLog_three`,
  `Real.hasDerivAt_inv_iterLog_three_pow`, `Real.continuousOn_inv_iterLog_three_pow`,
  `Real.intervalIntegrable_inv_iterLog_three_pow`, `Real.continuousOn_inv_log_iterLog_three_mul`,
  `Real.exists_integral_inv_log_iterLog_three_le`,
  `Real.exists_abs_integral_inv_iterLog_three_pow_sub_le`: iterated-logarithm derivatives and
  integration-by-parts asymptotics.
- `Real.sum_Ioc_div_eq_abel`, `Real.exists_abs_sum_div_sub_abel_iterLog_le`,
  `Real.exists_model_sum_div_abel_iterLog`: exact Abel summation identity and quantitative transfer
  bound.

## References

* Pei Gao, Qiyu Yang, *An improved upper bound for the distribution of iterated Euler totient
  functions*, arXiv:2506.23882 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Real

section IteratedLogExp

/-- The `k`-fold iterated real logarithm `Real.log^[k] x`. -/
noncomputable def iterLog (k : ℕ) (x : ℝ) : ℝ := Real.log^[k] x

/-- The `k`-fold iterated real exponential `Real.exp^[k] x`. -/
noncomputable def iterExp (k : ℕ) (x : ℝ) : ℝ := Real.exp^[k] x

/-- Zero-fold iterated logarithm is the identity. -/
@[simp, grind =]
lemma iterLog_zero (x : ℝ) : iterLog 0 x = x := rfl

/-- Step recurrence `iterLog (k + 1) x = Real.log (iterLog k x)`. -/
@[simp]
lemma iterLog_succ (k : ℕ) (x : ℝ) : iterLog (k + 1) x = Real.log (iterLog k x) :=
  Function.iterate_succ_apply' Real.log k x

/-- Shifted step recurrence `iterLog (k + 1) x = iterLog k (Real.log x)`. -/
lemma iterLog_succ' (k : ℕ) (x : ℝ) : iterLog (k + 1) x = iterLog k (Real.log x) :=
  Function.iterate_succ_apply Real.log k x

/-- One-fold iterated logarithm equals `Real.log`. -/
@[simp, grind =]
lemma iterLog_one (x : ℝ) : iterLog 1 x = Real.log x := rfl

/-- Two-fold iterated logarithm `Real.log (Real.log x)`. -/
@[simp, grind =]
lemma iterLog_two (x : ℝ) : iterLog 2 x = Real.log (Real.log x) := rfl

/-- Three-fold iterated logarithm `Real.log (Real.log (Real.log x))`. -/
@[simp, grind =]
lemma iterLog_three (x : ℝ) : iterLog 3 x = Real.log (Real.log (Real.log x)) := rfl

/-- Four-fold iterated logarithm `Real.log (Real.log (Real.log (Real.log x)))`. -/
@[simp, grind =]
lemma iterLog_four (x : ℝ) : iterLog 4 x = Real.log (Real.log (Real.log (Real.log x))) := rfl

/-- Zero-fold iterated exponential is the identity. -/
@[simp, grind =]
lemma iterExp_zero (x : ℝ) : iterExp 0 x = x := rfl

/-- Step recurrence `iterExp (k + 1) x = Real.exp (iterExp k x)`. -/
@[simp]
lemma iterExp_succ (k : ℕ) (x : ℝ) : iterExp (k + 1) x = Real.exp (iterExp k x) :=
  Function.iterate_succ_apply' Real.exp k x

/-- Shifted step recurrence `iterExp (k + 1) x = iterExp k (Real.exp x)`. -/
lemma iterExp_succ' (k : ℕ) (x : ℝ) : iterExp (k + 1) x = iterExp k (Real.exp x) :=
  Function.iterate_succ_apply Real.exp k x

/-- Additive composition law for `Real.iterExp`. -/
lemma iterExp_add (j k : ℕ) (x : ℝ) : iterExp (j + k) x = iterExp j (iterExp k x) :=
  Function.iterate_add_apply Real.exp j k x

/-- Additive composition law for `Real.iterLog`. -/
lemma iterLog_add (j k : ℕ) (x : ℝ) : iterLog (j + k) x = iterLog j (iterLog k x) :=
  Function.iterate_add_apply Real.log j k x

/-- Positivity of `Real.iterExp k x` whenever `k ≥ 1`. -/
@[simp]
lemma iterExp_pos {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : 0 < iterExp k x := by
  cases k with
  | zero => omega
  | succ m =>
    rw [iterExp_succ]
    exact Real.exp_pos _

/-- Strict monotonicity of `Real.iterExp k`. -/
theorem iterExp_strictMono (k : ℕ) : StrictMono (iterExp k) :=
  Real.exp_strictMono.iterate k

/-- Monotonicity of `Real.iterExp k`. -/
theorem iterExp_mono (k : ℕ) : Monotone (iterExp k) :=
  (iterExp_strictMono k).monotone

/-- Elementary growth `x ≤ Real.iterExp m x` for all `m : ℕ` and `x : ℝ`. -/
theorem le_iterExp_self (m : ℕ) (x : ℝ) : x ≤ iterExp m x := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterExp_succ]
    exact ih.trans (by linarith [Real.add_one_le_exp (iterExp k x)])

/-- Strict growth `x < Real.iterExp m x` for all `m ≥ 1` and `x : ℝ`. -/
theorem lt_iterExp_self {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : x < iterExp m x := by
  cases m with
  | zero => omega
  | succ k =>
    rw [iterExp_succ]
    exact (le_iterExp_self k x).trans_lt (by linarith [Real.add_one_le_exp (iterExp k x)])

/-- Left-inverse identity `Real.iterLog k (Real.iterExp k x) = x`. -/
@[simp]
theorem iterLog_iterExp (k : ℕ) (x : ℝ) : iterLog k (iterExp k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterLog_succ', iterExp_succ, Real.log_exp]
    exact ih x

/-- Lower bound transfer `iterExp k a ≤ x → a ≤ iterLog k x`. -/
theorem le_iterLog_of_iterExp_le {k : ℕ} {a x : ℝ} (h : iterExp k a ≤ x) :
    a ≤ iterLog k x := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [iterLog_succ']
    have hlog : iterExp k a ≤ Real.log x := by
      rw [← Real.log_exp (iterExp k a)]
      exact Real.log_le_log (Real.exp_pos _) (by simpa only [iterExp_succ] using h)
    exact ih hlog

/-- Strict lower bound transfer `iterExp k a < x → a < iterLog k x`. -/
theorem lt_iterLog_of_iterExp_lt {k : ℕ} {a x : ℝ} (h : iterExp k a < x) :
    a < iterLog k x := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [iterLog_succ']
    have hlog : iterExp k a < Real.log x := by
      rw [← Real.log_exp (iterExp k a)]
      exact Real.log_lt_log (Real.exp_pos _) (by simpa only [iterExp_succ] using h)
    exact ih hlog

/-- Right-inverse identity `Real.iterExp k (Real.iterLog k x) = x` whenever `iterExp k a ≤ x`. -/
theorem iterExp_iterLog_of_le {k : ℕ} {a x : ℝ} (h : iterExp k a ≤ x) :
    iterExp k (iterLog k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterExp_succ, iterLog_succ']
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) (by simpa only [iterExp_succ] using h)
    have hlog : iterExp k a ≤ Real.log x := by
      rw [← Real.log_exp (iterExp k a)]
      exact Real.log_le_log (Real.exp_pos _) (by simpa only [iterExp_succ] using h)
    rw [ih hlog, Real.exp_log hx_pos]

/-- On `[iterExp k 1, ∞)`, every intermediate iterated logarithm `iterLog j x` (`j ≤ k`) satisfies
`1 ≤ iterLog j x`. -/
theorem one_le_iterLog_of_iterExp_one_le {j k : ℕ} (hjk : j ≤ k) {x : ℝ}
    (hx : iterExp k 1 ≤ x) : 1 ≤ iterLog j x := by
  have h1 : 1 ≤ iterExp (k - j) 1 := le_iterExp_self (k - j) 1
  have hx' : iterExp j (iterExp (k - j) 1) ≤ x := by
    rwa [← iterExp_add, Nat.add_sub_cancel' hjk]
  exact h1.trans (le_iterLog_of_iterExp_le hx')

/-- Specialization of `Real.one_le_iterLog_of_iterExp_one_le` at depth `j = 1`:
if `iterExp k 1 ≤ x` with `1 ≤ k`, then `1 ≤ Real.log x`. -/
theorem one_le_log_of_iterExp_one_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : iterExp k 1 ≤ x) : 1 ≤ Real.log x :=
  one_le_iterLog_of_iterExp_one_le (j := 1) hk hx

/-- If `iterExp k 0 < x` and `j ≤ k`, then `0 < iterLog j x`. -/
theorem iterLog_pos_of_iterExp_zero_lt {j k : ℕ} (hjk : j ≤ k) {x : ℝ}
    (hx : iterExp k 0 < x) : 0 < iterLog j x := by
  have h0 : 0 ≤ iterExp (k - j) 0 := le_iterExp_self (k - j) 0
  have hx' : iterExp j (iterExp (k - j) 0) < x := by
    rwa [← iterExp_add, Nat.add_sub_cancel' hjk]
  exact h0.trans_lt (lt_iterLog_of_iterExp_lt hx')

/-- Monotonicity of `Real.iterLog k` on the domain `(iterExp k 0, ∞)`. -/
theorem iterLog_le_iterLog_of_iterExp_zero_lt {k : ℕ} {x y : ℝ}
    (hx : iterExp k 0 < x) (hxy : x ≤ y) : iterLog k x ≤ iterLog k y := by
  induction k generalizing x y with
  | zero => exact hxy
  | succ k ih =>
    rw [iterLog_succ', iterLog_succ']
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) (by simpa only [iterExp_succ] using hx)
    have hx_log : iterExp k 0 < Real.log x := by
      rw [← Real.log_exp (iterExp k 0)]
      exact Real.log_lt_log (Real.exp_pos _) (by simpa only [iterExp_succ] using hx)
    exact ih hx_log (Real.log_le_log hx_pos hxy)

/-- For `1 < x`, `Real.iterLog 2 x ≤ Real.log x`. -/
theorem iterLog_two_le_log {x : ℝ} (hx : 1 < x) : iterLog 2 x ≤ Real.log x := by
  rw [iterLog_two]
  exact (Real.log_le_sub_one_of_pos (Real.log_pos hx)).trans (by linarith)

/-- For `Real.exp 1 < x`, `Real.iterLog 3 x ≤ Real.log x`. -/
theorem iterLog_three_le_log {x : ℝ} (hx : Real.exp 1 < x) :
    iterLog 3 x ≤ Real.log x := by
  have hx1 : 1 < x :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) < Real.exp 1).trans hx
  have hl1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt (zero_lt_one.trans hx1)).mpr hx
  calc iterLog 3 x = Real.log (Real.log (Real.log x)) := iterLog_three x
    _ ≤ Real.log (Real.log x) - 1 := Real.log_le_sub_one_of_pos (Real.log_pos hl1)
    _ ≤ Real.log (Real.log x) := by linarith
    _ = iterLog 2 x := (iterLog_two x).symm
    _ ≤ Real.log x := iterLog_two_le_log hx1

private lemma iterExp_two_zero_lt_three_zero : iterExp 2 0 < iterExp 3 0 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, iterExp_add]
  exact iterExp_strictMono 2 (lt_iterExp_self (m := 1) le_rfl 0)

private lemma iterExp_three_one_lt_four_one : iterExp 3 1 < iterExp 4 1 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, iterExp_add]
  exact iterExp_strictMono 3 (lt_iterExp_self (m := 1) le_rfl 1)

private lemma iterExp_three_zero_lt_four_one : iterExp 3 0 < iterExp 4 1 :=
  (iterExp_strictMono 3 zero_lt_one).trans iterExp_three_one_lt_four_one

private lemma iterLog_prod_le_log_pow (k : ℕ) {x : ℝ} (hx : iterExp 3 1 ≤ x) :
    (iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x ≤ (Real.log x) ^ (k + 3) := by
  have hl2 : 1 ≤ iterLog 2 x := one_le_iterLog_of_iterExp_one_le (j := 2) (by omega) hx
  have hl3 : 1 ≤ iterLog 3 x := one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) hx
  have h1_lt : Real.exp 1 < x := by
    have hlt : iterExp 1 1 < iterExp 3 1 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, iterExp_add]
      exact iterExp_strictMono 1 (lt_iterExp_self (m := 2) (by omega) 1)
    rw [iterExp_succ, iterExp_zero] at hlt
    exact hlt.trans_le hx
  have hx1 : 1 < x :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) < Real.exp 1).trans h1_lt
  have hl1_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
  have hl2_le : iterLog 2 x ≤ Real.log x := iterLog_two_le_log hx1
  have hl3_le : iterLog 3 x ≤ Real.log x := iterLog_three_le_log h1_lt
  have hpow_le : (iterLog 3 x) ^ (k + 1) ≤ (Real.log x) ^ (k + 1) :=
    pow_le_pow_left₀ (zero_le_one.trans hl3) hl3_le (k + 1)
  have hmul12 : (iterLog 3 x) ^ (k + 1) * iterLog 2 x ≤ (Real.log x) ^ (k + 1) * Real.log x :=
    mul_le_mul hpow_le hl2_le (zero_le_one.trans hl2) (pow_nonneg hl1_nn _)
  calc (iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x
      ≤ (Real.log x) ^ (k + 1) * Real.log x * Real.log x :=
        mul_le_mul_of_nonneg_right hmul12 hl1_nn
    _ = (Real.log x) ^ (k + 3) := by ring

/-- Power-logarithmic decay `(Real.log u) ^ m / u ^ α → 0` for any `m : ℕ` and `α > 0`. -/
theorem tendsto_pow_log_div_rpow_atTop (m : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ (Real.log u) ^ m / u ^ α) atTop (𝓝 0) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [pow_zero]
    refine (tendsto_rpow_neg_atTop hα).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.rpow_neg hu.le, one_div]
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have ho : (fun u : ℝ ↦ Real.log u) =o[atTop] (fun u : ℝ ↦ u ^ (α / (m : ℝ))) :=
      _root_.isLittleO_log_rpow_atTop (div_pos hα hm_pos)
    have hop := ho.pow (Nat.pos_of_ne_zero hm)
    have ht := hop.tendsto_div_nhds_zero
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [← Real.rpow_natCast (u ^ (α / (m : ℝ))) m, ← Real.rpow_mul hu.le,
      div_mul_cancel₀ _ hm_pos.ne']

/-- Iterated-logarithm versus power-logarithm decay `(iterLog 3 x) ^ m / (Real.log x) ^ α → 0`
for any `m : ℕ` and `α > 0`. -/
theorem tendsto_iterLog_three_pow_div_log_rpow (m : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ (iterLog 3 x) ^ m / (Real.log x) ^ α) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun x : ℝ ↦ (Real.log (Real.log x)) ^ m / (Real.log x) ^ α)
      atTop (𝓝 0) :=
    (tendsto_pow_log_div_rpow_atTop m hα).comp Real.tendsto_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
  · filter_upwards [eventually_ge_atTop (iterExp 3 1)] with x hx
    have hl1 : 0 < Real.log x := iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 3) (by omega)
      (lt_of_lt_of_le (iterExp_strictMono 3 zero_lt_one) hx)
    have hl3 : 0 ≤ iterLog 3 x :=
      zero_le_one.trans (one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) hx)
    exact div_nonneg (pow_nonneg hl3 m) (Real.rpow_nonneg hl1.le α)
  · filter_upwards [eventually_ge_atTop (iterExp 3 1)] with x hx
    have hl1 : 0 < Real.log x := iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 3) (by omega)
      (lt_of_lt_of_le (iterExp_strictMono 3 zero_lt_one) hx)
    have hl2 : 0 < Real.log (Real.log x) :=
      iterLog_pos_of_iterExp_zero_lt (j := 2) (k := 3) (by omega)
        (lt_of_lt_of_le (iterExp_strictMono 3 zero_lt_one) hx)
    have hl3 : 0 ≤ iterLog 3 x :=
      zero_le_one.trans (one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) hx)
    have hle : iterLog 3 x ≤ Real.log (Real.log x) := by
      rw [iterLog_three]
      exact (Real.log_le_sub_one_of_pos hl2).trans (by linarith)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hl3 hle m) (Real.rpow_nonneg hl1.le α)

/-- Divergence `x / (Real.log x) ^ m → ∞` as `x → ∞` for any `m : ℕ`. -/
theorem tendsto_id_div_pow_log_atTop (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x / (Real.log x) ^ m) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  have h0 := tendsto_pow_log_div_rpow_atTop m zero_lt_one
  have hM : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hev : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ m / x ^ (1 : ℝ) < (max C 1)⁻¹ :=
    h0.eventually (gt_mem_nhds (inv_pos.mpr hM))
  filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with x hx h1
  have hx_pos : 0 < x := zero_lt_one.trans h1
  have hpow_pos : 0 < (Real.log x) ^ m := pow_pos (Real.log_pos h1) m
  rw [Real.rpow_one] at hx
  have hlt : max C 1 < x / (Real.log x) ^ m := by
    rw [lt_div_iff₀ hpow_pos]
    have h1' : (Real.log x) ^ m < (max C 1)⁻¹ * x := (div_lt_iff₀ hx_pos).mp hx
    have h2 := mul_lt_mul_of_pos_left h1' hM
    rwa [mul_inv_cancel_left₀ hM.ne'] at h2
  exact (le_max_left C 1).trans hlt.le

end IteratedLogExp

section DerivAndIntegrals

/-- Derivative of `Real.iterLog 2` on `(iterExp 2 0, ∞)`. -/
theorem hasDerivAt_iterLog_two {t : ℝ} (ht : iterExp 2 0 < t) :
    HasDerivAt (iterLog 2) (1 / (t * Real.log t)) t := by
  have ht0 : t ≠ 0 := (iterLog_pos_of_iterExp_zero_lt (j := 0) (k := 2) (by omega) ht).ne'
  have hl1 : Real.log t ≠ 0 :=
    (iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 2) (by omega) ht).ne'
  have hcomp := (Real.hasDerivAt_log hl1).comp t (Real.hasDerivAt_log ht0)
  have hfn : Real.log ∘ Real.log = iterLog 2 := rfl
  rw [hfn] at hcomp
  convert hcomp using 1
  field_simp [ht0, hl1]

private lemma iterLog_three_ne_zeros {t : ℝ} (ht : iterExp 3 0 < t) :
    t ≠ 0 ∧ Real.log t ≠ 0 ∧ iterLog 2 t ≠ 0 ∧ iterLog 3 t ≠ 0 :=
  ⟨(iterLog_pos_of_iterExp_zero_lt (j := 0) (k := 3) (by omega) ht).ne',
   (iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 3) (by omega) ht).ne',
   (iterLog_pos_of_iterExp_zero_lt (j := 2) (k := 3) (by omega) ht).ne',
   (iterLog_pos_of_iterExp_zero_lt (j := 3) (k := 3) (by omega) ht).ne'⟩

/-- Derivative of `Real.iterLog 3` on `(iterExp 3 0, ∞)`. -/
theorem hasDerivAt_iterLog_three {t : ℝ} (ht : iterExp 3 0 < t) :
    HasDerivAt (iterLog 3) (1 / (t * Real.log t * iterLog 2 t)) t := by
  have ht2 : iterExp 2 0 < t := iterExp_two_zero_lt_three_zero.trans ht
  obtain ⟨ht0, hl1, hl2, _⟩ := iterLog_three_ne_zeros ht
  have hcomp := (Real.hasDerivAt_log hl2).comp t (hasDerivAt_iterLog_two ht2)
  have hfn : Real.log ∘ iterLog 2 = iterLog 3 := rfl
  rw [hfn] at hcomp
  convert hcomp using 1
  field_simp [ht0, hl1, hl2]

/-- Derivative of `t ↦ 1 / (Real.iterLog 3 t) ^ k` on `(iterExp 3 0, ∞)`. -/
theorem hasDerivAt_inv_iterLog_three_pow {k : ℕ} {t : ℝ} (ht : iterExp 3 0 < t) :
    HasDerivAt (fun u : ℝ ↦ 1 / (iterLog 3 u) ^ k)
      (-(k : ℝ) / (t * Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) t := by
  cases k with
  | zero =>
    simp only [pow_zero, div_one, Nat.cast_zero, neg_zero, zero_div]
    exact hasDerivAt_const t (1 : ℝ)
  | succ m =>
    obtain ⟨ht0, hl1, hl2, hl3⟩ := iterLog_three_ne_zeros ht
    have hpow := (hasDerivAt_iterLog_three ht).pow (m + 1)
    have hinv := hpow.inv (pow_ne_zero (m + 1) hl3)
    simp only [one_div, Pi.pow_apply, Nat.add_sub_cancel] at hinv ⊢
    convert hinv using 1
    have hsq : (iterLog 3 t ^ (m + 1)) ^ 2 = iterLog 3 t ^ m * iterLog 3 t ^ (m + 1 + 1) := by
      ring
    rw [hsq]
    field_simp [ht0, hl1, hl2, pow_ne_zero m hl3, pow_ne_zero (m + 1 + 1) hl3]

/-- Continuity of `t ↦ 1 / (Real.iterLog 3 t) ^ k` on `[a, b]` whenever `iterExp 3 0 < a`. -/
theorem continuousOn_inv_iterLog_three_pow (k : ℕ) {a b : ℝ} (ha : iterExp 3 0 < a) :
    ContinuousOn (fun t : ℝ ↦ 1 / (iterLog 3 t) ^ k) (Set.Icc a b) :=
  fun _ ht ↦
    (hasDerivAt_inv_iterLog_three_pow (ha.trans_le ht.1)).continuousAt.continuousWithinAt

/-- Interval integrability of `t ↦ 1 / (Real.iterLog 3 t) ^ k` on `[a, b]` for
`iterExp 3 0 < a ≤ b`. -/
theorem intervalIntegrable_inv_iterLog_three_pow (k : ℕ) {a b : ℝ}
    (ha : iterExp 3 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (iterLog 3 t) ^ k) volume a b := by
  have hcon : ContinuousOn (fun t : ℝ ↦ 1 / (iterLog 3 t) ^ k) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_inv_iterLog_three_pow k ha
  exact hcon.intervalIntegrable

/-- Continuity of `t ↦ 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))` on `[a, b]`
whenever `iterExp 3 0 < a`. -/
theorem continuousOn_inv_log_iterLog_three_mul (k : ℕ) {a b : ℝ} (ha : iterExp 3 0 < a) :
    ContinuousOn
      (fun t : ℝ ↦ 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) (Set.Icc a b) := by
  intro t ht
  have ht3 : iterExp 3 0 < t := ha.trans_le ht.1
  have ht2 : iterExp 2 0 < t := iterExp_two_zero_lt_three_zero.trans ht3
  obtain ⟨ht0, hl1, hl2, hl3⟩ := iterLog_three_ne_zeros ht3
  have hc1 : ContinuousAt Real.log t := (Real.hasDerivAt_log ht0).continuousAt
  have hc2 : ContinuousAt (iterLog 2) t := (hasDerivAt_iterLog_two ht2).continuousAt
  have hc3 : ContinuousAt (iterLog 3) t := (hasDerivAt_iterLog_three ht3).continuousAt
  have hc : ContinuousAt
      (fun u : ℝ ↦ 1 / (Real.log u * iterLog 2 u * (iterLog 3 u) ^ (k + 1))) t :=
    continuousAt_const.div ((hc1.mul hc2).mul (hc3.pow (k + 1)))
      (mul_ne_zero (mul_ne_zero hl1 hl2) (pow_ne_zero (k + 1) hl3))
  exact hc.continuousWithinAt

private lemma iterExp_three_zero_sq_le_iterExp_three_two :
    (iterExp 3 0) ^ 2 ≤ iterExp 3 2 := by
  have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 2 * Real.exp 1 ≤ Real.exp 2 := by
    calc 2 * Real.exp 1 ≤ Real.exp 1 * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos 1).le
      _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
      _ = Real.exp 2 := by norm_num
  have h2 : 2 * Real.exp 1 ≤ Real.exp (Real.exp 2) :=
    h1.trans (by linarith [Real.add_one_le_exp (Real.exp 2)])
  have hsq : (iterExp 3 0) ^ 2 = Real.exp (2 * Real.exp 1) := by
    simp [iterExp, Function.iterate_succ_apply', sq, ← Real.exp_add]
    ring_nf
  rw [hsq]
  simpa [iterExp, Function.iterate_succ_apply'] using Real.exp_le_exp.mpr h2

private lemma sqrt_gt_iterExp_three_zero {x : ℝ} (hx : iterExp 3 2 < x) :
    iterExp 3 0 < Real.sqrt x := by
  rw [Real.lt_sqrt (iterExp_pos (by omega) 0).le]
  exact iterExp_three_zero_sq_le_iterExp_three_two.trans_lt hx

private lemma one_le_iterLog_of_sqrt_iterExp_three_two {x : ℝ} (hx : iterExp 3 2 ≤ x) :
    1 / 2 * iterLog 2 x ≤ iterLog 2 (Real.sqrt x) ∧
      1 / 2 * iterLog 3 x ≤ iterLog 3 (Real.sqrt x) ∧
        1 ≤ iterLog 3 (Real.sqrt x) := by
  have hx_pos : 0 < x := (iterExp_pos (by omega) 2).trans_le hx
  have hlogx_pos : 0 < Real.log x := iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 3) (by omega)
    ((iterExp_strictMono 3 (by norm_num : (0 : ℝ) < 2)).trans_le hx)
  have hl2x_ge4 : 4 ≤ iterLog 2 x := by
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : 4 ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul hexp1 hexp1 (by positivity) (by positivity)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    exact hexp2.trans (le_iterLog_of_iterExp_le (by simpa [iterExp_add] using hx))
  have hl3x_ge2 : 2 ≤ iterLog 3 x := le_iterLog_of_iterExp_le hx
  have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]
    ring
  have hlog_two_le : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hl2_sqrt : 1 / 2 * iterLog 2 x ≤ iterLog 2 (Real.sqrt x) := by
    rw [iterLog_two] at hl2x_ge4
    rw [iterLog_two, iterLog_two, hlog_sqrt, Real.log_div hlogx_pos.ne' (by norm_num)]
    linarith
  have hl2_sqrt_pos : 0 < iterLog 2 (Real.sqrt x) := by linarith
  have hl3_sqrt : 1 / 2 * iterLog 3 x ≤ iterLog 3 (Real.sqrt x) := by
    have hmono := Real.log_le_log (by linarith : 0 < 1 / 2 * iterLog 2 x) hl2_sqrt
    rw [Real.log_mul (by norm_num) (by linarith)] at hmono
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h1 : Real.log (1 / 2 : ℝ) + iterLog 3 x ≤ iterLog 3 (Real.sqrt x) := by
      rw [iterLog_succ 2 x, iterLog_succ 2 (Real.sqrt x)]
      exact hmono
    rw [hlog_half] at h1
    linarith
  exact ⟨hl2_sqrt, hl3_sqrt, by linarith⟩

private lemma iterLog_four_setup (k : ℕ) {a x : ℝ} (ha : iterExp 3 1 < a)
    (hx : max a (iterExp 4 1) ≤ x) :
    iterExp 3 0 < a ∧ 0 < a ∧ a ≤ x ∧ iterExp 4 1 ≤ x ∧ iterExp 3 1 ≤ x ∧ 0 < x ∧
      1 ≤ Real.log x ∧ 1 ≤ iterLog 2 x ∧ 1 ≤ iterLog 3 x ∧
      0 < (iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x := by
  have hx4 : iterExp 4 1 ≤ x := (le_max_right _ _).trans hx
  have hl1x : 1 ≤ Real.log x := one_le_log_of_iterExp_one_le (by omega) hx4
  have hl2x : 1 ≤ iterLog 2 x := one_le_iterLog_of_iterExp_one_le (j := 2) (by omega) hx4
  have hl3x : 1 ≤ iterLog 3 x := one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) hx4
  exact ⟨lt_trans (iterExp_strictMono 3 zero_lt_one) ha,
    (iterExp_pos (by omega : 1 ≤ 3) 1).trans ha,
    (le_max_left _ _).trans hx, hx4, iterExp_three_one_lt_four_one.le.trans hx4,
    (iterExp_pos (by omega) 1).trans_le hx4, hl1x, hl2x, hl3x, by positivity⟩

/-- Upper bound for the remainder integral
`∫ t in a..x, 1 / (log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))` for `x ≥ max a (iterExp 4 1)`. -/
theorem exists_integral_inv_log_iterLog_three_le (k : ℕ) {a : ℝ} (ha : iterExp 3 1 < a) :
    ∃ C > 0, ∀ x : ℝ, max a (iterExp 4 1) ≤ x →
      (∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) ≤
        C * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
  have hdec := tendsto_pow_log_div_rpow_atTop (k + 3) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hdec.eventually (gt_mem_nhds zero_lt_one))
  let x₀ : ℝ := max (a ^ 2 + 1) (max (iterExp 3 2 + 1) (max (iterExp 4 1) X₁))
  let C_small : ℝ := (Real.log x₀) ^ (k + 3) + 1
  let C : ℝ := max C_small (2 + (2 : ℝ) ^ (k + 3))
  have hC_pos : 0 < C := by
    have hx₀_ge : iterExp 4 1 ≤ x₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hlogx₀_nn : 0 ≤ Real.log x₀ :=
      zero_le_one.trans (one_le_log_of_iterExp_one_le (by omega) hx₀_ge)
    have : 0 < C_small := by positivity
    exact lt_max_of_lt_left this
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  obtain ⟨ha0, ha_pos, hax, hx4, hx31, hx_pos, hl1x, hl2x, hl3x, hdenx_pos⟩ :=
    iterLog_four_setup k ha hx
  have hcon : ContinuousOn
      (fun t : ℝ ↦ 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) (Set.Icc a x) :=
    continuousOn_inv_log_iterLog_three_mul k ha0
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) volume a x :=
    (hcon.mono (by rw [Set.uIcc_of_le hax])).intervalIntegrable
  have hbd_one : ∀ t ∈ Set.Icc a x,
      1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1)) ≤ 1 := by
    intro t ht
    have ht31 : iterExp 3 1 ≤ t := ha.le.trans ht.1
    have ht_l1 : 1 ≤ Real.log t := one_le_log_of_iterExp_one_le (by omega) ht31
    have ht_l2 : 1 ≤ iterLog 2 t := one_le_iterLog_of_iterExp_one_le (j := 2) (by omega) ht31
    have ht_l3 : 1 ≤ iterLog 3 t := one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) ht31
    have h12 : 1 ≤ Real.log t * iterLog 2 t := by nlinarith
    have hpow3 : 1 ≤ (iterLog 3 t) ^ (k + 1) := one_le_pow₀ ht_l3
    have hprod1 : 1 ≤ Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1) := by nlinarith
    exact div_le_one_of_le₀ hprod1 (by linarith)
  by_cases hsmall : x ≤ x₀
  · have h_int_le :
        (∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) ≤ x := by
      have hm := intervalIntegral.integral_mono_on hax hint intervalIntegrable_const hbd_one
      have ha_nn : 0 ≤ a := ha_pos.le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
      linarith
    have hden_le : (iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x ≤ C_small := by
      have hlog_mono : Real.log x ≤ Real.log x₀ := Real.log_le_log hx_pos hsmall
      have h1 := iterLog_prod_le_log_pow k hx31
      have h2 : (Real.log x) ^ (k + 3) ≤ (Real.log x₀) ^ (k + 3) :=
        pow_le_pow_left₀ (by linarith) hlog_mono (k + 3)
      dsimp [C_small]
      exact (h1.trans h2).trans (le_add_of_nonneg_right zero_le_one)
    have hC_ge : C_small ≤ C := le_max_left _ _
    rw [le_div_iff₀ hdenx_pos]
    calc (∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) *
            ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)
        ≤ x * C_small := mul_le_mul h_int_le hden_le hdenx_pos.le hx_pos.le
      _ ≤ x * C := mul_le_mul_of_nonneg_left hC_ge hx_pos.le
      _ = C * x := mul_comm _ _
  · have hx_ge : x₀ ≤ x := (not_le.mp hsmall).le
    have ha2_lt : a ^ 2 < x := by
      have : a ^ 2 + 1 ≤ x := (le_max_left _ _).trans hx_ge
      linarith
    have hx32_lt : iterExp 3 2 < x := by
      have : iterExp 3 2 + 1 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge
      linarith
    have hx_X1 : X₁ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans hx_ge)
    set s := Real.sqrt x
    have ha_lt_s : a < s := (Real.lt_sqrt ha_pos.le).mpr ha2_lt
    have hs_le_x : s ≤ x := by
      have hx1 : 1 ≤ x := (le_iterExp_self 4 1).trans hx4
      exact Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩
    have hs30 : iterExp 3 0 < s := sqrt_gt_iterExp_three_zero hx32_lt
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) volume a s :=
      hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha_lt_s.le hs_le_x))
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) volume s x :=
      hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha_lt_s.le hs_le_x))
    have hsplit : (∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) =
        (∫ t in a..s, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) +
          (∫ t in s..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have h_part1 :
        (∫ t in a..s, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) ≤ s := by
      have hm := intervalIntegral.integral_mono_on ha_lt_s.le hint1 intervalIntegrable_const
        fun t ht ↦ hbd_one t ⟨ht.1, ht.2.trans hs_le_x⟩
      have ha_nn : 0 ≤ a := ha_pos.le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
      linarith
    have hs_dom : s ≤ x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      have hX := hX₁ x hx_X1
      have hxs : x ^ (1 / 2 : ℝ) = s := (Real.sqrt_eq_rpow x).symm
      rw [hxs] at hX
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
      have hlpow_le : (Real.log x) ^ (k + 3) < s := (div_lt_one hs_pos).mp hX
      have hden_le_s : (iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x ≤ s :=
        (iterLog_prod_le_log_pow k hx31).trans hlpow_le.le
      rw [le_div_iff₀ hdenx_pos]
      calc s * ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)
          ≤ s * s := mul_le_mul_of_nonneg_left hden_le_s hs_pos.le
        _ = x := Real.mul_self_sqrt hx_pos.le
    obtain ⟨hl2_sqrt, hl3_sqrt, _⟩ := one_le_iterLog_of_sqrt_iterExp_three_two hx32_lt.le
    have hlog_sqrt : 1 / 2 * Real.log x ≤ Real.log s := by
      rw [show s = x ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow x, Real.log_rpow hx_pos]
    have h_part2_bd : ∀ t ∈ Set.Icc s x,
        1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1)) ≤
          (2 : ℝ) ^ (k + 3) / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      intro t ht
      have hlt_l1 : 1 / 2 * Real.log x ≤ Real.log t :=
        hlog_sqrt.trans (Real.log_le_log (Real.sqrt_pos.mpr hx_pos) ht.1)
      have ht20 : iterExp 2 0 < s := iterExp_two_zero_lt_three_zero.trans hs30
      have hlt_l2 : 1 / 2 * iterLog 2 x ≤ iterLog 2 t :=
        hl2_sqrt.trans (iterLog_le_iterLog_of_iterExp_zero_lt ht20 ht.1)
      have hlt_l3 : 1 / 2 * iterLog 3 x ≤ iterLog 3 t :=
        hl3_sqrt.trans (iterLog_le_iterLog_of_iterExp_zero_lt hs30 ht.1)
      have hpow_l3 : (1 / 2 * iterLog 3 x) ^ (k + 1) ≤ (iterLog 3 t) ^ (k + 1) :=
        pow_le_pow_left₀ (by linarith) hlt_l3 (k + 1)
      have hprod_lb :
          (1 / 2 : ℝ) ^ (k + 3) * ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) ≤
            Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1) := by
        have hp1 : 0 < 1 / 2 * Real.log x := by linarith
        have hp2 : 0 < 1 / 2 * iterLog 2 x := by linarith
        have hmul := mul_le_mul (mul_le_mul hlt_l1 hlt_l2 hp2.le (by linarith))
          hpow_l3 (pow_nonneg (by linarith) _) (mul_nonneg (by linarith) (by linarith))
        have heq :
            (1 / 2 * Real.log x) * (1 / 2 * iterLog 2 x) * (1 / 2 * iterLog 3 x) ^ (k + 1) =
              (1 / 2 : ℝ) ^ (k + 3) * ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
          ring
        linarith
      have hl_pos :
          0 < (1 / 2 : ℝ) ^ (k + 3) * ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
        positivity
      calc 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))
          ≤ 1 / ((1 / 2 : ℝ) ^ (k + 3) * ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) :=
            one_div_le_one_div_of_le hl_pos hprod_lb
        _ = (2 : ℝ) ^ (k + 3) / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
            field_simp [hdenx_pos.ne']
            rw [← mul_pow]
            norm_num
    have h_part2 : (∫ t in s..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) ≤
        (2 : ℝ) ^ (k + 3) * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      have hm := intervalIntegral.integral_mono_on hs_le_x hint2 intervalIntegrable_const
        h_part2_bd
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hxs_le :
          (x - s) * ((2 : ℝ) ^ (k + 3) / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) ≤
            x * ((2 : ℝ) ^ (k + 3) / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
      have hmul_eq :
          x * ((2 : ℝ) ^ (k + 3) / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) =
            (2 : ℝ) ^ (k + 3) * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
        ring
      linarith
    have hC_ge : 2 + (2 : ℝ) ^ (k + 3) ≤ C := le_max_right _ _
    have hsum_le : (∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) ≤
        (1 + (2 : ℝ) ^ (k + 3)) * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      rw [hsplit]
      have h12 := add_le_add (h_part1.trans hs_dom) h_part2
      linarith [show x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) +
          (2 : ℝ) ^ (k + 3) * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) =
        (1 + (2 : ℝ) ^ (k + 3)) * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) by ring]
    exact hsum_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hx_pos.le) hdenx_pos.le)

/-- Integration-by-parts asymptotic for `∫ t in a..x, 1 / (iterLog 3 t) ^ k`:
for `a > iterExp 3 1` and `x ≥ max a (iterExp 4 1)`,
`|∫ t in a..x, 1 / (iterLog 3 t) ^ k - x / (iterLog 3 x) ^ k| ≤`
`C * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * log x)`. -/
theorem exists_abs_integral_inv_iterLog_three_pow_sub_le (k : ℕ) {a : ℝ} (ha : iterExp 3 1 < a) :
    ∃ C > 0, ∀ x : ℝ, max a (iterExp 4 1) ≤ x →
      |(∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k| ≤
        C * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
  obtain ⟨C_int, hC_int, hbd_int⟩ := exists_integral_inv_log_iterLog_three_le k ha
  have hdec := tendsto_pow_log_div_rpow_atTop (k + 3) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hdec.eventually (gt_mem_nhds zero_lt_one))
  let x₀ : ℝ := max (a ^ 2 + 1) (max (iterExp 4 1) X₁)
  let C_small : ℝ := (Real.log x₀) ^ (k + 3) + 1
  let C : ℝ := max C_small (1 + (k : ℝ) * C_int)
  have hC_pos : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  obtain ⟨ha0, ha_pos, hax, hx4, hx31, hx_pos, hl1x, hl2x, hl3x, hdenx_pos⟩ :=
    iterLog_four_setup k ha hx
  have hint_u := intervalIntegrable_inv_iterLog_three_pow k ha0 hax
  by_cases hsmall : x ≤ x₀
  · have htriv1 : 0 ≤ ∫ t in a..x, 1 / (iterLog 3 t) ^ k :=
      intervalIntegral.integral_nonneg hax fun t ht ↦
        div_nonneg zero_le_one
          (pow_nonneg (zero_le_one.trans
            (one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) (ha.le.trans ht.1))) _)
    have htriv2 : (∫ t in a..x, 1 / (iterLog 3 t) ^ k) ≤ x := by
      have hm := intervalIntegral.integral_mono_on hax hint_u intervalIntegrable_const fun t ht ↦ by
        have ht31 : iterExp 3 1 ≤ t := ha.le.trans ht.1
        have hl3t : 1 ≤ iterLog 3 t := one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) ht31
        exact div_le_one_of_le₀ (one_le_pow₀ hl3t) (pow_nonneg (zero_le_one.trans hl3t) _)
      have ha_nn : 0 ≤ a := ha_pos.le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
      linarith
    have hterm_nn : 0 ≤ x / (iterLog 3 x) ^ k := by positivity
    have hterm_le : x / (iterLog 3 x) ^ k ≤ x := div_le_self hx_pos.le (one_le_pow₀ hl3x)
    have habs_le : |(∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k| ≤ x := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hden_le : (iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x ≤ C_small := by
      have hlog_mono : Real.log x ≤ Real.log x₀ := Real.log_le_log hx_pos hsmall
      have h1 := iterLog_prod_le_log_pow k hx31
      have h2 : (Real.log x) ^ (k + 3) ≤ (Real.log x₀) ^ (k + 3) :=
        pow_le_pow_left₀ (by linarith) hlog_mono (k + 3)
      dsimp [C_small]
      exact (h1.trans h2).trans (le_add_of_nonneg_right zero_le_one)
    have hC_ge : C_small ≤ C := le_max_left _ _
    rw [le_div_iff₀ hdenx_pos]
    calc |(∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k| *
            ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)
        ≤ x * C_small := mul_le_mul habs_le hden_le hdenx_pos.le hx_pos.le
      _ ≤ x * C := mul_le_mul_of_nonneg_left hC_ge hx_pos.le
      _ = C * x := mul_comm _ _
  · have hx_ge : x₀ ≤ x := (not_le.mp hsmall).le
    have ha2_lt : a ^ 2 < x := by
      have : a ^ 2 + 1 ≤ x := (le_max_left _ _).trans hx_ge
      linarith
    have hx_X1 : X₁ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge
    let u : ℝ → ℝ := fun t ↦ 1 / (iterLog 3 t) ^ k
    let u' : ℝ → ℝ := fun t ↦
      -(k : ℝ) / (t * Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))
    let v : ℝ → ℝ := id
    let v' : ℝ → ℝ := fun _ ↦ 1
    have hu_cont : ContinuousOn u (Set.uIcc a x) := by
      rw [Set.uIcc_of_le hax]
      exact continuousOn_inv_iterLog_three_pow k ha0
    have hv_cont : ContinuousOn v (Set.uIcc a x) := continuous_id.continuousOn
    have hu_deriv : ∀ t ∈ Set.Ioo (min a x) (max a x), HasDerivAt u (u' t) t := fun t ht ↦
      hasDerivAt_inv_iterLog_three_pow (ha0.trans ((min_eq_left hax ▸ ht.1)))
    have hv_deriv : ∀ t ∈ Set.Ioo (min a x) (max a x), HasDerivAt v (v' t) t := fun t _ ↦
      hasDerivAt_id t
    have hu'_int : IntervalIntegrable u' volume a x := by
      have hcu : ContinuousOn u' (Set.Icc a x) := by
        intro t ht
        have ht3 : iterExp 3 0 < t := ha0.trans_le ht.1
        have ht2 : iterExp 2 0 < t := iterExp_two_zero_lt_three_zero.trans ht3
        obtain ⟨ht0, hl1, hl2, hl3⟩ := iterLog_three_ne_zeros ht3
        have hc : ContinuousAt u' t :=
          continuousAt_const.div
            ((((continuousAt_id.mul (Real.hasDerivAt_log ht0).continuousAt).mul
              (hasDerivAt_iterLog_two ht2).continuousAt)).mul
              ((hasDerivAt_iterLog_three ht3).continuousAt.pow (k + 1)))
            (mul_ne_zero (mul_ne_zero (mul_ne_zero ht0 hl1) hl2) (pow_ne_zero (k + 1) hl3))
        exact hc.continuousWithinAt
      rw [← Set.uIcc_of_le hax] at hcu
      exact hcu.intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int intervalIntegrable_const
    have h_lhs : (∫ t in a..x, u t * v' t) = ∫ t in a..x, 1 / (iterLog 3 t) ^ k := by
      simp [u, v']
    have h_uv_bd : (∫ t in a..x, u' t * v t) =
        -(k : ℝ) * ∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hax] at ht
      have ht0 : t ≠ 0 :=
        (iterLog_pos_of_iterExp_zero_lt (j := 0) (k := 3) (by omega) (ha0.trans_le ht.1)).ne'
      dsimp only [u', v, id_eq]
      field_simp [ht0]
    rw [h_lhs, h_uv_bd] at hibp
    have h_sub_eq : (∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k =
        -(a / (iterLog 3 a) ^ k) +
          (k : ℝ) * ∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1)) := by
      have hu_eq : u x * v x - u a * v a = x / (iterLog 3 x) ^ k - a / (iterLog 3 a) ^ k := by
        dsimp [u, v]; ring
      rw [hibp, hu_eq]; ring
    have ha_le_sqrt : a ≤ Real.sqrt x := (Real.lt_sqrt ha_pos.le).mpr ha2_lt |>.le
    have h_sqrt_dom :
        Real.sqrt x ≤ x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      have hX := hX₁ x hx_X1
      rw [← Real.sqrt_eq_rpow] at hX
      have hlpow_le : (Real.log x) ^ (k + 3) < Real.sqrt x :=
        (div_lt_one (Real.sqrt_pos.mpr hx_pos)).mp hX
      have hden_le_s : (iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x ≤ Real.sqrt x :=
        (iterLog_prod_le_log_pow k hx31).trans hlpow_le.le
      rw [le_div_iff₀ hdenx_pos]
      calc Real.sqrt x * ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)
          ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hden_le_s (Real.sqrt_nonneg _)
        _ = x := Real.mul_self_sqrt hx_pos.le
    have hl3a : 1 ≤ iterLog 3 a := one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) ha.le
    have ha_div_le :
        |-(a / (iterLog 3 a) ^ k)| ≤ x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      rw [abs_neg, abs_of_nonneg (div_nonneg ha_pos.le (pow_nonneg (zero_le_one.trans hl3a) _))]
      exact (div_le_self ha_pos.le (one_le_pow₀ hl3a)).trans (ha_le_sqrt.trans h_sqrt_dom)
    have hint_nn : 0 ≤ ∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1)) :=
      intervalIntegral.integral_nonneg hax fun t ht ↦ by
        have ht3 : iterExp 3 0 < t := ha0.trans_le ht.1
        have hl1 : 0 ≤ Real.log t :=
          (iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 3) (by omega) ht3).le
        have hl2 : 0 ≤ iterLog 2 t :=
          (iterLog_pos_of_iterExp_zero_lt (j := 2) (k := 3) (by omega) ht3).le
        have hl3 : 0 ≤ iterLog 3 t :=
          (iterLog_pos_of_iterExp_zero_lt (j := 3) (k := 3) (by omega) ht3).le
        positivity
    have hint_bd := hbd_int x hx
    have htri := abs_add_le (-(a / (iterLog 3 a) ^ k))
      ((k : ℝ) * ∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1)))
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hint_nn), ← h_sub_eq] at htri
    have hmul_int :
        (k : ℝ) * ∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1)) ≤
          (k : ℝ) * C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      have := mul_le_mul_of_nonneg_left hint_bd (Nat.cast_nonneg k)
      linarith [show (k : ℝ) * (C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) =
        (k : ℝ) * C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) by ring]
    have hC_ge : 1 + (k : ℝ) * C_int ≤ C := le_max_right _ _
    have hcomb : |(∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k| ≤
        (1 + (k : ℝ) * C_int) * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      have heq :
          (1 + (k : ℝ) * C_int) * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) =
            x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) +
              (k : ℝ) * C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
        ring
      linarith
    exact hcomb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_ge hx_pos.le) hdenx_pos.le)

end DerivAndIntegrals

section AbelSummationTransfer

/-- Exact Abel summation identity for reciprocal-weighted partial sums `∑_{a < n ≤ b} f n / n`. -/
theorem sum_Ioc_div_eq_abel (f : ℕ → ℝ) (hf0 : f 0 = 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 ⌊b⌋₊, f n) / b - (∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n) / a +
        ∫ t in a..b, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) / t ^ 2 := by
  have hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun u : ℝ ↦ 1 / u) t := fun t ht ↦
    ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) (ha.trans_le ht.1).ne').differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Icc a b, deriv (fun u : ℝ ↦ 1 / u) t = -(1 / t ^ 2) := fun t ht ↦ by
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    have hd := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0
    rw [show (fun u : ℝ ↦ 1 / u) = (fun _ : ℝ ↦ (1 : ℝ)) / id from rfl, hd.deriv]
    dsimp only [id]
    ring
  have hf_int : IntegrableOn (deriv (fun u : ℝ ↦ 1 / u)) (Set.Icc a b) := by
    have hcon : ContinuousOn (fun t : ℝ ↦ -(1 / t ^ 2)) (Set.Icc a b) := fun t ht ↦
      (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (ha.trans_le ht.1).ne')).neg.continuousWithinAt
    exact (hcon.integrableOn_Icc).congr_fun (fun t ht ↦ (hderiv_eq t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul f ha.le hab hf_diff hf_int
  have hsum_icc : ∀ M : ℕ, ∑ k ∈ Finset.Icc 0 M, f k = ∑ k ∈ Finset.Icc 1 M, f k := fun M ↦ by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le M), Finset.sum_cons, hf0, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have h_lhs : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1 / (k : ℝ)) * f k =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k / (k : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [one_div_mul_eq_div]
  have h_int_eq :
      (∫ t in Set.Ioc a b, deriv (fun u : ℝ ↦ 1 / u) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, f k) =
        - ∫ t in a..b, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) / t ^ 2 := by
    rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hab] at ht
    have htc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
    rw [hderiv_eq t htc, hsum_icc]
    ring
  rw [h_lhs, hsum_icc, hsum_icc, h_int_eq] at habel
  rw [habel]
  ring

/-- Quantitative Abel summation transfer theorem: if `∑_{1 ≤ n ≤ t} f(n)` satisfies
`|∑_{1 ≤ n ≤ t} f(n) - α * t ^ 2 / (iterLog 3 t) ^ k| ≤`
`E * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * log t)` for all `t ≥ a` (`a > iterExp 3 1`),
then `|∑_{1 ≤ n ≤ x} f(n) / n - 2 * α * x / (iterLog 3 x) ^ k| ≤`
`C * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * log x)` for all `x ≥ max a (iterExp 4 1)`. -/
theorem exists_abs_sum_div_sub_abel_iterLog_le (f : ℕ → ℝ) (hf0 : f 0 = 0) {k : ℕ}
    {α E a : ℝ} (ha : iterExp 3 1 < a) (hE : 0 ≤ E)
    (hf : ∀ t : ℝ, a ≤ t →
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) - α * t ^ 2 / (iterLog 3 t) ^ k| ≤
        E * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t)) :
    ∃ C > 0, ∀ x : ℝ, max a (iterExp 4 1) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 2 * α * x / (iterLog 3 x) ^ k| ≤
        C * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
  obtain ⟨C_ibp, hC_ibp, hibp⟩ := exists_abs_integral_inv_iterLog_three_pow_sub_le k ha
  obtain ⟨C_int, hC_int, hint_bd⟩ := exists_integral_inv_log_iterLog_three_le k ha
  have hdec := tendsto_pow_log_div_rpow_atTop (k + 3) zero_lt_one
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hdec.eventually (gt_mem_nhds zero_lt_one))
  let K₀ : ℝ := |(∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - (∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n) / a|
  let x₀ : ℝ := max (iterExp 4 1) X₁
  let C_const : ℝ := K₀ * ((Real.log x₀) ^ (k + 3) + 1)
  let C : ℝ := C_const + E + |α| * C_ibp + E * C_int + 1
  have hC_pos : 0 < C := by
    have hx₀4 : iterExp 4 1 ≤ x₀ := le_max_left _ _
    have hlx₀ : 0 ≤ Real.log x₀ :=
      zero_le_one.trans (one_le_log_of_iterExp_one_le (by omega) hx₀4)
    have hK0_nn : 0 ≤ K₀ := abs_nonneg _
    have hCc_nn : 0 ≤ C_const := mul_nonneg hK0_nn (by positivity)
    positivity
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  obtain ⟨ha0, ha_pos, hax, hx4, hx31, hx_pos, hl1x, hl2x, hl3x, hdenx_pos⟩ :=
    iterLog_four_setup k ha hx
  have hsplit_sum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) + ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊, f n / (n : ℝ) := by
    have hdisj : Disjoint (Finset.Icc 1 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊x⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦
        by linarith [(Finset.mem_Icc.mp h1).2, (Finset.mem_Ioc.mp h2).1]
    have hunion : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊ := by
      have hfloor := Nat.floor_mono hax
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    rw [hunion, Finset.sum_union hdisj]
  have habel := sum_Ioc_div_eq_abel f hf0 ha_pos hax
  let S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n
  let R : ℝ → ℝ := fun t ↦ S t - α * t ^ 2 / (iterLog 3 t) ^ k
  have hS_int : IntervalIntegrable (fun t : ℝ ↦ S t / t ^ 2) volume a x := by
    have hcon_g : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) (Set.Icc a x) := fun t ht ↦
      (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (ha_pos.trans_le ht.1).ne')).continuousWithinAt
    have hint_on := integrableOn_mul_sum_Icc (m := 1) f ha_pos.le hcon_g.integrableOn_Icc
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
    refine hint_on.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    dsimp [S]
    ring
  have hM_int : IntervalIntegrable (fun t : ℝ ↦ α / (iterLog 3 t) ^ k) volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
    have h1 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hax).mp
      ((intervalIntegrable_inv_iterLog_three_pow k ha0 hax).const_mul α))
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    dsimp only
    ring
  have hR_int : IntervalIntegrable (fun t : ℝ ↦ R t / t ^ 2) volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
    have h1 : IntegrableOn (fun t : ℝ ↦ S t / t ^ 2 - α / (iterLog 3 t) ^ k) (Set.Icc a x) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hax).mp hS_int).sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hax).mp hM_int)
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    have ht0 : t ≠ 0 := (ha_pos.trans_le ht.1).ne'
    dsimp [R, S]
    field_simp [ht0]
  have h_int_split : (∫ t in a..x, S t / t ^ 2) =
      α * (∫ t in a..x, 1 / (iterLog 3 t) ^ k) + (∫ t in a..x, R t / t ^ 2) := by
    have heq : (∫ t in a..x, S t / t ^ 2) =
        ∫ t in a..x, (α / (iterLog 3 t) ^ k + R t / t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hax] at ht
      have ht0 : t ≠ 0 := (ha_pos.trans_le ht.1).ne'
      dsimp [R, S]
      field_simp [ht0]
      ring
    rw [heq, intervalIntegral.integral_add hM_int hR_int]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have h_diff_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 2 * α * x / (iterLog 3 x) ^ k =
      ((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - S a / a) +
        (R x / x) +
        (α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k)) +
        (∫ t in a..x, R t / t ^ 2) := by
    have hSx : S x / x = α * x / (iterLog 3 x) ^ k + R x / x := by
      dsimp [R, S]
      field_simp [hx_pos.ne']
      ring
    rw [hsplit_sum, habel]
    change ((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) +
        (S x / x - S a / a + ∫ t in a..x, S t / t ^ 2)) - 2 * α * x / (iterLog 3 x) ^ k = _
    rw [hSx, h_int_split]
    ring
  have hK0_bd : |(∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - S a / a| ≤
      C_const * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
    change K₀ ≤ C_const * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)
    have hK0_nn : 0 ≤ K₀ := abs_nonneg _
    have hx₀4 : iterExp 4 1 ≤ x₀ := le_max_left _ _
    have hlx₀ : 1 ≤ Real.log x₀ := one_le_log_of_iterExp_one_le (by omega) hx₀4
    have hlx₀_nn : 0 ≤ Real.log x₀ := zero_le_one.trans hlx₀
    have hCc_nn : 0 ≤ C_const := mul_nonneg hK0_nn (by positivity)
    have hden_le_pow := iterLog_prod_le_log_pow k hx31
    by_cases hsmall : x ≤ x₀
    · have hlog_mono : Real.log x ≤ Real.log x₀ := Real.log_le_log hx_pos hsmall
      have hpow_mono : (Real.log x) ^ (k + 3) ≤ (Real.log x₀) ^ (k + 3) + 1 :=
        (pow_le_pow_left₀ (by linarith) hlog_mono (k + 3)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hx1 : 1 ≤ x := (le_iterExp_self 4 1).trans hx4
      rw [le_div_iff₀ hdenx_pos]
      calc K₀ * ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)
          ≤ K₀ * ((Real.log x₀) ^ (k + 3) + 1) :=
            mul_le_mul_of_nonneg_left (hden_le_pow.trans hpow_mono) hK0_nn
        _ = C_const := rfl
        _ ≤ C_const * x := le_mul_of_one_le_right hCc_nn hx1
    · have hx_ge : x₀ ≤ x := (not_le.mp hsmall).le
      have hx_X1 : X₁ ≤ x := (le_max_right _ _).trans hx_ge
      have hX := hX₁ x hx_X1
      rw [Real.rpow_one] at hX
      have hpow_lt_x : (Real.log x) ^ (k + 3) < x := (div_lt_one hx_pos).mp hX
      have hC_ge : K₀ ≤ C_const := by
        have h1 : 1 ≤ (Real.log x₀) ^ (k + 3) + 1 := by
          have : 0 ≤ (Real.log x₀) ^ (k + 3) := by positivity
          linarith
        exact le_mul_of_one_le_right hK0_nn h1
      rw [le_div_iff₀ hdenx_pos]
      calc K₀ * ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)
          ≤ K₀ * x := mul_le_mul_of_nonneg_left (hden_le_pow.trans hpow_lt_x.le) hK0_nn
        _ ≤ C_const * x := mul_le_mul_of_nonneg_right hC_ge hx_pos.le
  have hRx_bd : |R x / x| ≤ E * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
    rw [abs_div, abs_of_pos hx_pos]
    calc |R x| / x
        ≤ (E * x ^ 2 / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) / x :=
          div_le_div_of_nonneg_right (hf x hax) hx_pos.le
      _ = E * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
          field_simp [hx_pos.ne']
  have hibp_bd : |α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k)| ≤
      |α| * C_ibp * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
    rw [abs_mul]
    calc |α| * |(∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k|
        ≤ |α| * (C_ibp * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) :=
          mul_le_mul_of_nonneg_left (hibp x hx) (abs_nonneg α)
      _ = |α| * C_ibp * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by ring
  have hRint_bd : |∫ t in a..x, R t / t ^ 2| ≤
      E * C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
    have hcon_err : ContinuousOn
        (fun t : ℝ ↦ E * (1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))))
        (Set.Icc a x) :=
      continuousOn_const.mul (continuousOn_inv_log_iterLog_three_mul k ha0)
    have hint_err : IntervalIntegrable
        (fun t : ℝ ↦ E * (1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))))
        volume a x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
      exact hcon_err.integrableOn_Icc
    have hpt : ∀ t ∈ Set.Icc a x,
        |R t / t ^ 2| ≤ E * (1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) := by
      intro t ht
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
      calc |R t| / t ^ 2
          ≤ (E * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t)) / t ^ 2 :=
            div_le_div_of_nonneg_right (hf t ht.1) (sq_nonneg t)
        _ = E * (1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))) := by
            field_simp [ht_pos.ne']
    have hmono := intervalIntegral.integral_mono_on hax hR_int.abs hint_err hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have h1 := (intervalIntegral.abs_integral_le_integral_abs hax).trans hmono
    have h2 : E * ∫ t in a..x, 1 / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1)) ≤
        E * (C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) :=
      mul_le_mul_of_nonneg_left (hint_bd x hx) hE
    linarith [show E * (C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) =
      E * C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) by ring]
  rw [h_diff_eq]
  have htri1 := abs_add_le
    (((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - S a / a) + R x / x +
      α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k))
    (∫ t in a..x, R t / t ^ 2)
  have htri2 := abs_add_le
    (((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - S a / a) + R x / x)
    (α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k))
  have htri3 := abs_add_le
    ((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - S a / a) (R x / x)
  have hcomb : |(∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - S a / a + R x / x +
        α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k) +
        ∫ t in a..x, R t / t ^ 2| ≤
      (C_const + E + |α| * C_ibp + E * C_int) * x /
        ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
    linarith [show (C_const + E + |α| * C_ibp + E * C_int) * x /
        ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) =
      C_const * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) +
        E * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) +
        |α| * C_ibp * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) +
        E * C_int * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) by ring]
  exact hcomb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hx_pos.le) hdenx_pos.le)

/-- Non-vacuity witness for `Real.exists_abs_sum_div_sub_abel_iterLog_le`: for every `k : ℕ`, there
exists an arithmetic sequence `f : ℕ → ℝ` (not eventually zero) with `f 0 = 0`, satisfying the
partial-sum hypothesis at `α = 1` and the resulting Abel summation asymptotic. -/
theorem exists_model_sum_div_abel_iterLog (k : ℕ) :
    ∃ (f : ℕ → ℝ) (a E C : ℝ),
      f 0 = 0 ∧ iterExp 3 1 < a ∧ 0 ≤ E ∧ 0 < C ∧
      (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ≠ 0) ∧
      (∀ t : ℝ, a ≤ t →
        |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) - t ^ 2 / (iterLog 3 t) ^ k| ≤
          E * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t)) ∧
      (∀ x : ℝ, max a (iterExp 4 1) ≤ x →
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 2 * x / (iterLog 3 x) ^ k| ≤
          C * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) := by
  let N₀ : ℕ := ⌈iterExp 4 1⌉₊ + 1
  let G : ℝ → ℝ := fun t ↦ t ^ 2 / (iterLog 3 t) ^ k
  let G' : ℝ → ℝ := fun t ↦
    2 * t / (iterLog 3 t) ^ k -
      (k : ℝ) * t / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (k + 1))
  let gNat : ℕ → ℝ := fun n ↦ if n < N₀ then 0 else G (n : ℝ)
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else gNat n - gNat (n - 1)
  have hf0 : f 0 = 0 := by simp [f]
  have htel : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, f n = gNat M := by
    intro M
    induction M with
    | zero =>
      simp [gNat, N₀]
    | succ m ih =>
      have hdisj : Disjoint (Finset.Icc 1 m) {m + 1} :=
        Finset.disjoint_singleton_right.mpr (fun h ↦ by linarith [(Finset.mem_Icc.mp h).2])
      have hunion : Finset.Icc 1 (m + 1) = Finset.Icc 1 m ∪ {m + 1} := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton, ih]
      simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hG_deriv : ∀ t : ℝ, iterExp 3 0 < t → HasDerivAt G (G' t) t := by
    intro t ht
    obtain ⟨ht0, hl1, hl2, hl3⟩ := iterLog_three_ne_zeros ht
    have hmul := (hasDerivAt_pow 2 t).mul (hasDerivAt_inv_iterLog_three_pow (k := k) ht)
    have hG_eq : G =ᶠ[𝓝 t] ((fun u : ℝ ↦ u ^ 2) * fun u : ℝ ↦ 1 / (iterLog 3 u) ^ k) :=
      Eventually.of_forall fun u ↦ (div_eq_mul_one_div (u ^ 2) ((iterLog 3 u) ^ k))
    refine (hmul.congr_of_eventuallyEq hG_eq).congr_deriv ?_
    dsimp [G']
    field_simp [ht0, hl1, hl2, hl3]
    ring
  have hf_nontriv : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ≠ 0 := by
    intro N
    let n : ℕ := max N (max (N₀ + 1) (⌈Real.exp (k : ℝ)⌉₊ + 2))
    refine ⟨n, le_max_left _ _, ?_⟩
    have hn_ge_N0 : N₀ + 1 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hn_ge_exp : ⌈Real.exp (k : ℝ)⌉₊ + 2 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have hn_ne : n ≠ 0 := by omega
    have hf_eq : f n = G (n : ℝ) - G ((n - 1 : ℕ) : ℝ) := by
      dsimp only [f, gNat]
      split_ifs <;> first | rfl | omega
    have hm_ge4 : iterExp 4 1 ≤ ((n - 1 : ℕ) : ℝ) := by
      have hceil : iterExp 4 1 ≤ (⌈iterExp 4 1⌉₊ : ℝ) := Nat.le_ceil _
      have hm : ⌈iterExp 4 1⌉₊ ≤ n - 1 := by dsimp [N₀] at hn_ge_N0; omega
      exact hceil.trans (by exact_mod_cast hm)
    have hm_lt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
    have hcont : ContinuousOn G (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := fun t ht ↦
      (hG_deriv t (iterExp_three_zero_lt_four_one.trans_le (hm_ge4.trans ht.1))).continuousAt
        |>.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ), HasDerivAt G (G' t) t := fun t ht ↦
      hG_deriv t (iterExp_three_zero_lt_four_one.trans_le (hm_ge4.trans ht.1.le))
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G G' hm_lt_n hcont hdiff
    have hc4 : iterExp 4 1 ≤ c := hm_ge4.trans hc_mem.1.le
    have hc_pos : 0 < c := (iterExp_pos (by omega) 1).trans_le hc4
    have hl1c : 1 ≤ Real.log c := one_le_log_of_iterExp_one_le (by omega) hc4
    have hl2c : 1 ≤ iterLog 2 c := one_le_iterLog_of_iterExp_one_le (j := 2) (by omega) hc4
    have hl3c : 1 ≤ iterLog 3 c := one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) hc4
    have h_exp_lt : Real.exp (k : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have hc1 : Real.exp (k : ℝ) ≤ (⌈Real.exp (k : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hm_lt : ⌈Real.exp (k : ℝ)⌉₊ < n - 1 := by omega
      have hc2 : (⌈Real.exp (k : ℝ)⌉₊ : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm_lt
      exact hc1.trans_lt hc2
    have hk_lt_log : (k : ℝ) < Real.log c := by
      rw [← Real.log_exp (k : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) (h_exp_lt.trans hc_mem.1)
    have hnum_pos : 0 < 2 * Real.log c * iterLog 2 c * iterLog 3 c - (k : ℝ) := by
      have h1 : 2 * Real.log c ≤ 2 * Real.log c * iterLog 2 c * iterLog 3 c := by
        calc 2 * Real.log c = 2 * Real.log c * 1 * 1 := by ring
          _ ≤ 2 * Real.log c * iterLog 2 c * iterLog 3 c := by gcongr
      linarith
    have hGc_pos : 0 < G' c := by
      have hl1_ne : Real.log c ≠ 0 := by linarith
      have hl2_ne : iterLog 2 c ≠ 0 := by linarith
      have hl3_ne : iterLog 3 c ≠ 0 := by linarith
      have heq : G' c = (2 * Real.log c * iterLog 2 c * iterLog 3 c - (k : ℝ)) * c /
          (Real.log c * iterLog 2 c * (iterLog 3 c) ^ (k + 1)) := by
        dsimp [G']
        rw [sub_mul, sub_div]
        congr 1
        · rw [pow_succ]
          have hden : Real.log c * iterLog 2 c * iterLog 3 c ≠ 0 :=
            mul_ne_zero (mul_ne_zero hl1_ne hl2_ne) hl3_ne
          calc 2 * c / (iterLog 3 c) ^ k
              = (2 * c) * (Real.log c * iterLog 2 c * iterLog 3 c) /
                  ((iterLog 3 c) ^ k * (Real.log c * iterLog 2 c * iterLog 3 c)) :=
                  (mul_div_mul_right _ _ hden).symm
            _ = 2 * Real.log c * iterLog 2 c * iterLog 3 c * c /
                  (Real.log c * iterLog 2 c * ((iterLog 3 c) ^ k * iterLog 3 c)) := by ring
      rw [heq]
      exact div_pos (mul_pos hnum_pos hc_pos) (by positivity)
    rw [hf_eq]
    have hsub_eq : G (n : ℝ) - G ((n - 1 : ℕ) : ℝ) = G' c * ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) :=
      ((eq_div_iff (sub_pos.mpr hm_lt_n).ne').mp hc_eq).symm
    rw [hsub_eq]
    exact (mul_pos hGc_pos (sub_pos.mpr hm_lt_n)).ne'
  have hdec := tendsto_pow_log_div_rpow_atTop (k + 3) zero_lt_one
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hdec.eventually (gt_mem_nhds zero_lt_one))
  let a : ℝ := max (N₀ : ℝ) X₁
  have h4_lt_N0 : iterExp 4 1 < (N₀ : ℝ) := by
    have hceil : iterExp 4 1 ≤ (⌈iterExp 4 1⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (⌈iterExp 4 1⌉₊ : ℝ) < ((⌈iterExp 4 1⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    exact hceil.trans_lt hlt
  have ha3 : iterExp 3 1 < a :=
    iterExp_three_one_lt_four_one.trans (h4_lt_N0.trans_le (le_max_left _ _))
  have ha4 : iterExp 4 1 ≤ a := (h4_lt_N0.trans_le (le_max_left _ _)).le
  let E : ℝ := (2 : ℝ) + (k : ℝ)
  have hE_nn : 0 ≤ E := by positivity
  have hf_bd : ∀ t : ℝ, a ≤ t →
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) - 1 * t ^ 2 / (iterLog 3 t) ^ k| ≤
        E * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t) := by
    intro t ht
    rw [one_mul, htel]
    have ht_ge_N0 : (N₀ : ℝ) ≤ t := (le_max_left _ _).trans ht
    have ht_ge_X1 : X₁ ≤ t := (le_max_right _ _).trans ht
    have hm_ge_N0 : N₀ ≤ ⌊t⌋₊ := Nat.le_floor ht_ge_N0
    have hm_eq : gNat ⌊t⌋₊ = G (⌊t⌋₊ : ℝ) := by
      dsimp only [gNat]
      split_ifs <;> first | rfl | omega
    rw [hm_eq]
    change |G (⌊t⌋₊ : ℝ) - G t| ≤
      E * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t)
    have ht4 : iterExp 4 1 ≤ t := ha4.trans ht
    have ht31 : iterExp 3 1 ≤ t := iterExp_three_one_lt_four_one.le.trans ht4
    have ht_pos : 0 < t := (iterExp_pos (by omega) 1).trans_le ht4
    have hl1t : 1 ≤ Real.log t := one_le_log_of_iterExp_one_le (by omega) ht4
    have hl2t : 1 ≤ iterLog 2 t := one_le_iterLog_of_iterExp_one_le (j := 2) (by omega) ht4
    have hl3t : 1 ≤ iterLog 3 t := one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) ht4
    have hdent_pos : 0 < (iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t := by positivity
    have h_abs_le : |G (⌊t⌋₊ : ℝ) - G t| ≤ E * t := by
      have hm_le_t : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_pos.le
      rcases eq_or_lt_of_le hm_le_t with hmeq | hmlt
      · rw [hmeq, sub_self, abs_zero]
        exact mul_nonneg hE_nn ht_pos.le
      · have hm_ge4 : iterExp 4 1 ≤ (⌊t⌋₊ : ℝ) := by
          have hceil : iterExp 4 1 ≤ (⌈iterExp 4 1⌉₊ : ℝ) := Nat.le_ceil _
          have hcm : ⌈iterExp 4 1⌉₊ ≤ ⌊t⌋₊ := by dsimp [N₀] at hm_ge_N0; omega
          exact hceil.trans (by exact_mod_cast hcm)
        have hcont : ContinuousOn G (Set.Icc (⌊t⌋₊ : ℝ) t) := fun u hu ↦
          (hG_deriv u (iterExp_three_zero_lt_four_one.trans_le (hm_ge4.trans hu.1))).continuousAt
            |>.continuousWithinAt
        have hdiff : ∀ u ∈ Set.Ioo (⌊t⌋₊ : ℝ) t, HasDerivAt G (G' u) u := fun u hu ↦
          hG_deriv u (iterExp_three_zero_lt_four_one.trans_le (hm_ge4.trans hu.1.le))
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G G' hmlt hcont hdiff
        have hsub : G (⌊t⌋₊ : ℝ) - G t = -(G' c * (t - (⌊t⌋₊ : ℝ))) := by
          have h1 := ((eq_div_iff (sub_pos.mpr hmlt).ne').mp hc_eq).symm
          linarith
        have hc4 : iterExp 4 1 ≤ c := hm_ge4.trans hc_mem.1.le
        have hc_pos : 0 < c := (iterExp_pos (by omega) 1).trans_le hc4
        have hc_le_t : c ≤ t := hc_mem.2.le
        have hl1c : 1 ≤ Real.log c := one_le_log_of_iterExp_one_le (by omega) hc4
        have hl2c : 1 ≤ iterLog 2 c := one_le_iterLog_of_iterExp_one_le (j := 2) (by omega) hc4
        have hl3c : 1 ≤ iterLog 3 c := one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) hc4
        have hGc_abs : |G' c| ≤ E * t := by
          have hterm1 : |2 * c / (iterLog 3 c) ^ k| ≤ 2 * t := by
            rw [abs_of_nonneg (div_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hl3c) _))]
            exact (div_le_self (by positivity) (one_le_pow₀ hl3c)).trans (by linarith)
          have hterm2 : |(k : ℝ) * c / (Real.log c * iterLog 2 c * (iterLog 3 c) ^ (k + 1))| ≤
              (k : ℝ) * t := by
            rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
            have h12c : 1 ≤ Real.log c * iterLog 2 c := by nlinarith
            have hpow3c : 1 ≤ (iterLog 3 c) ^ (k + 1) := one_le_pow₀ hl3c
            have hden1 : 1 ≤ Real.log c * iterLog 2 c * (iterLog 3 c) ^ (k + 1) := by nlinarith
            exact (div_le_self (by positivity) hden1).trans
              (mul_le_mul_of_nonneg_left hc_le_t (Nat.cast_nonneg k))
          calc |G' c|
              = |2 * c / (iterLog 3 c) ^ k -
                  (k : ℝ) * c / (Real.log c * iterLog 2 c * (iterLog 3 c) ^ (k + 1))| := rfl
            _ ≤ |2 * c / (iterLog 3 c) ^ k| +
                  |(k : ℝ) * c / (Real.log c * iterLog 2 c * (iterLog 3 c) ^ (k + 1))| :=
                abs_sub _ _
            _ ≤ 2 * t + (k : ℝ) * t := add_le_add hterm1 hterm2
            _ = E * t := by dsimp [E]; ring
        have htm : 0 ≤ t - (⌊t⌋₊ : ℝ) ∧ t - (⌊t⌋₊ : ℝ) ≤ 1 := by
          have := Nat.lt_floor_add_one t
          exact ⟨sub_nonneg.mpr hm_le_t, by linarith⟩
        rw [hsub, abs_neg, abs_mul, abs_of_nonneg htm.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) htm.2).trans hGc_abs
    have hden_le_pow := iterLog_prod_le_log_pow k ht31
    have hX := hX₁ t ht_ge_X1
    rw [Real.rpow_one] at hX
    have hpow_lt_t : (Real.log t) ^ (k + 3) < t := (div_lt_one ht_pos).mp hX
    have ht_dom : t ≤ t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t) := by
      rw [le_div_iff₀ hdent_pos]
      calc t * ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t)
          ≤ t * t := mul_le_mul_of_nonneg_left (hden_le_pow.trans hpow_lt_t.le) ht_pos.le
        _ = t ^ 2 := by ring
    calc |G (⌊t⌋₊ : ℝ) - G t|
        ≤ E * t := h_abs_le
      _ ≤ E * (t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t)) :=
          mul_le_mul_of_nonneg_left ht_dom hE_nn
      _ = E * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t) := by ring
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_abs_sum_div_sub_abel_iterLog_le f hf0 ha3 hE_nn hf_bd
  refine ⟨f, a, E, C, hf0, ha3, hE_nn, hC_pos, hf_nontriv, ?_, ?_⟩
  · intro t ht
    simpa only [one_mul] using hf_bd t ht
  · intro x hx
    simpa only [mul_one] using hC_bd x hx

end AbelSummationTransfer

end Real
